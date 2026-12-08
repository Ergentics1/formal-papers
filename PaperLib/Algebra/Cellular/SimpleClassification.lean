module

public import PaperLib.Algebra.Cellular.Graded
public import PaperLib.RepresentationTheory.BrauerBlock.SchurSplit
public import PaperLib.RingTheory.QuasiFrobenius.Nakayama
public import TauCeti.Algebra.Cellular.BaseChange
public import TauCeti.Algebra.Cellular.Semisimple

import TauCeti.RingTheory.Semisimple.HomDimension
import TauCeti.RingTheory.Semisimple.Multiplicity

/-!
# Cellular Base Change, Simple Module Classification, and Semisimplicity

Scalar extension of cellular bases and cell modules along commutative algebra homomorphisms,
faithful center intersection, Graham--Lehrer absolute simplicity (`Module.IsSchurSplit`) without
algebraic closure, the Graham--Lehrer classification of simple modules over an arbitrary field for
finite cell posets, and the four-way Graham--Lehrer semisimplicity criterion on top of
`TauCeti.CellularBasis`.

## Main declarations

* `TauCeti.CellularBasis.cellRep_baseChange_includeRight`,
  `TauCeti.CellularBasis.cellModuleBaseChangeEquiv`,
  `TauCeti.CellularBasis.includeRight_injective_of_algebraMap_injective`,
  `TauCeti.CellularBasis.tmul_one_mem_center_iff`: scalar extension and center intersection.
* `TauCeti.CellularBasis.SimpleQuotient`, `TauCeti.CellularBasis.isSchurSplit_quotient_cellRadical`,
  `TauCeti.CellularBasis.isSchurSplit_quotient_cellRadical_iff`: canonical radical quotients and
  Graham--Lehrer absolute simplicity.
* `TauCeti.CellularBasis.nonempty_quotient_cellRadical_linearEquiv_iff`,
  `TauCeti.CellularBasis.existsUnique_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule`,
  `TauCeti.CellularBasis.isSchurSplit_of_finite`,
  `TauCeti.CellularBasis.simpleModuleIsoClassEquiv`,
  `TauCeti.CellularBasis.natCard_simpleModuleIsoClass_eq`: Graham--Lehrer simple-module
  classification, algebra Schur splitting, and bijection with `Ring.SimpleModuleIsoClass`.
* `TauCeti.CellularBasis.finrank_eq_sum_sq_finrank_quotient_cellRadical_of_isSemisimpleRing`,
  `TauCeti.CellularBasis.isSemisimpleRing_tfae`,
  `TauCeti.CellularBasis.isSchurSplit_cellModule_of_isSemisimpleRing`,
  `TauCeti.CellularBasis.existsUnique_nonempty_cellModule_linearEquiv_of_isSemisimpleRing`:
  Graham--Lehrer semisimplicity criterion and separating benchmarks.
-/

public section

open Module Submodule
open scoped Matrix TensorProduct

namespace TauCeti.CellularBasis

/-! ### 1. Scalar Extension of Cellular Bases, Cell Modules, and Center Intersection -/

section BaseChange
variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] (c : CellularBasis R A M)

@[grind =] theorem baseChange_basis_apply (S : Type*) [CommRing S] [Algebra R S] (μ : Λ)
    (s t : M μ) : (c.baseChange S).basis ⟨μ, s, t⟩ = 1 ⊗ₜ[R] c.basis ⟨μ, s, t⟩ :=
  c.baseChange_basis S ⟨μ, s, t⟩

/-- Because `A` is free over `R` via `c.basis`, `Algebra.TensorProduct.includeRight` (`a ↦ 1 ⊗ₜ a`)
is injective whenever `algebraMap R S` is injective. -/
theorem includeRight_injective_of_algebraMap_injective (c : CellularBasis R A M)
    {S : Type*} [CommRing S] [Algebra R S] (hS : Function.Injective (algebraMap R S)) :
    Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) := fun a₁ a₂ h ↦ by
  have h0 : (1 : S) ⊗ₜ[R] (a₁ - a₂) = 0 := by rwa [TensorProduct.tmul_sub, sub_eq_zero]
  refine sub_eq_zero.mp (LinearEquiv.injective c.basis.repr (Finsupp.ext fun i ↦ ?_))
  rw [map_zero, Finsupp.zero_apply]
  exact hS (by
    simpa [Algebra.smul_def] using congrArg (fun z ↦ (c.baseChange S).basis.repr z i) h0)

/-- Faithful center intersection under injective scalar extension: `(1 : S) ⊗ₜ[R] a` lies in the
center of `S ⊗[R] A` if and only if `a` lies in the center of `A`. -/
theorem tmul_one_mem_center_iff (c : CellularBasis R A M) {S : Type*} [CommRing S] [Algebra R S]
    (hS : Function.Injective (algebraMap R S)) {a : A} :
    (1 : S) ⊗ₜ[R] a ∈ Subalgebra.center S (S ⊗[R] A) ↔ a ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff, Subalgebra.mem_center_iff]
  refine ⟨fun hz b ↦ c.includeRight_injective_of_algebraMap_injective hS ?_, fun ha z ↦ ?_⟩
  · simpa [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul] using
      hz (1 ⊗ₜ[R] b)
  · induction z using TensorProduct.inductionOn with
    | tmul s b => simp [Algebra.TensorProduct.tmul_mul_tmul, ha b]
    | add z₁ z₂ hz₁ hz₂ => rw [add_mul, mul_add, hz₁, hz₂]

section DecidableBaseChange
variable [∀ μ, DecidableEq (M μ)]

/-- Evaluation of the base-changed cell representation on `1 ⊗ₜ[R] a`. -/
theorem cellRep_baseChange_includeRight (S : Type*) [CommRing S] [Algebra R S] (μ : Λ) (a : A) :
    (c.baseChange S).cellRep μ (1 ⊗ₜ[R] a) = (c.cellRep μ a).map (algebraMap R S) := by
  simp

attribute [local instance low] TauCeti.CentralBaseChange.module

/-- Canonical `(S ⊗[R] A)`-linear isomorphism `S ⊗[R] W(μ) ≃ W_S(μ)` identifying `1 ⊗ₜ C_s^μ` with
the standard basis vector `C_s^{μ, S}` of `(c.baseChange S).CellModule μ`. -/
noncomputable def cellModuleBaseChangeEquiv (S : Type*) [CommRing S] [Algebra R S] (μ : Λ) :
    S ⊗[R] c.CellModule μ ≃ₗ[S ⊗[R] A] (c.baseChange S).CellModule μ :=
  let eS : S ⊗[R] c.CellModule μ ≃ₗ[S] (c.baseChange S).CellModule μ :=
    ((c.cellBasis μ).baseChange S).equiv ((c.baseChange S).cellBasis μ) (Equiv.refl (M μ))
  have heS_tmul : ∀ (s : S) (u : M μ),
      eS (s ⊗ₜ[R] c.cellBasis μ u) = s • (c.baseChange S).cellBasis μ u := fun s u ↦ by
    rw [show s ⊗ₜ[R] c.cellBasis μ u = s • ((c.cellBasis μ).baseChange S u) by
      simp [TensorProduct.smul_tmul'], map_smul, Basis.equiv_apply, Equiv.refl_apply]
  have hsmul : ∀ (z : S ⊗[R] A) (w : S ⊗[R] c.CellModule μ),
      eS (z • w) = z • eS w := fun z w ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x a =>
      induction w using TensorProduct.inductionOn with
      | tmul y v =>
        conv_lhs => rw [← (c.cellBasis μ).sum_repr v]
        conv_rhs => rw [← (c.cellBasis μ).sum_repr v]
        rw [TensorProduct.tmul_sum, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [TensorProduct.tmul_smul, ← algebraMap_smul S ((c.cellBasis μ).repr v s),
          smul_comm (x ⊗ₜ[R] a), eS.map_smul, eS.map_smul, smul_comm (x ⊗ₜ[R] a)]
        congr 1
        rw [TauCeti.CentralBaseChange.tmul_smul_tmul, heS_tmul,
          ← (c.cellBasis μ).sum_repr (a • c.cellBasis μ s), TensorProduct.tmul_sum, map_sum]
        have hterm : ∀ w : M μ,
            eS ((x * y) ⊗ₜ[R] ((c.cellBasis μ).repr (a • c.cellBasis μ s) w • c.cellBasis μ w)) =
              (x * y * algebraMap R S (c.cellRep μ a w s)) • (c.baseChange S).cellBasis μ w :=
          fun w ↦ by
            have hrep : (c.cellBasis μ).repr (a • c.cellBasis μ s) w = c.cellRep μ a w s := by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
            rw [hrep, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
              mul_comm (algebraMap R S _), heS_tmul]
        simp_rw [hterm]
        exact ((c.baseChange S).cellModuleEquiv μ).injective (funext fun u ↦ by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_assoc, mul_left_comm, mul_comm])
      | add w₁ w₂ hw₁ hw₂ => rw [smul_add, map_add, map_add, smul_add, hw₁, hw₂]
    | add z₁ z₂ hz₁ hz₂ => rw [add_smul, map_add, hz₁, hz₂, add_smul]
  { toFun := eS, invFun := eS.symm, left_inv := eS.left_inv, right_inv := eS.right_inv
    map_add' := eS.map_add', map_smul' := hsmul }

@[simp, grind =]
theorem cellModuleBaseChangeEquiv_tmul_cellBasis (S : Type*) [CommRing S] [Algebra R S] (μ : Λ)
    (x : S) (s : M μ) :
    c.cellModuleBaseChangeEquiv S μ (x ⊗ₜ[R] c.cellBasis μ s) =
      x • (c.baseChange S).cellBasis μ s := by
  change (((c.cellBasis μ).baseChange S).equiv ((c.baseChange S).cellBasis μ) (Equiv.refl (M μ)))
    (x ⊗ₜ[R] c.cellBasis μ s) = _
  rw [show x ⊗ₜ[R] c.cellBasis μ s = x • ((c.cellBasis μ).baseChange S s) by
    simp [TensorProduct.smul_tmul'], map_smul, Basis.equiv_apply, Equiv.refl_apply]

/-- Compatibility of `cellModuleBaseChangeEquiv` with the canonical cell bilinear forms. -/
theorem cellForm_cellModuleBaseChangeEquiv_tmul (S : Type*) [CommRing S] [Algebra R S] (μ : Λ)
    (x₁ x₂ : S) (v₁ v₂ : c.CellModule μ) :
    (c.baseChange S).cellForm μ (c.cellModuleBaseChangeEquiv S μ (x₁ ⊗ₜ[R] v₁))
      (c.cellModuleBaseChangeEquiv S μ (x₂ ⊗ₜ[R] v₂)) =
      x₁ * x₂ * algebraMap R S (c.cellForm μ v₁ v₂) := by
  conv_lhs => rw [← (c.cellBasis μ).sum_repr v₁, ← (c.cellBasis μ).sum_repr v₂]
  conv_rhs => rw [← (c.cellBasis μ).sum_repr v₁, ← (c.cellBasis μ).sum_repr v₂]
  simp only [TensorProduct.tmul_sum, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', cellModuleBaseChangeEquiv_tmul_cellBasis,
    cellModuleBaseChangeEquiv_tmul_cellBasis]
  simp [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm]

end DecidableBaseChange
end BaseChange

/-! ### 2. Canonical Simple Quotients and Graham--Lehrer Absolute Simplicity -/

section SimpleQuotientAndSchurSplit

/-- The canonical Graham--Lehrer quotient $L(\mu) = W(\mu) / \mathrm{rad}(\varphi_\mu)$ of the cell
module at $\mu$ by the radical of its contravariant bilinear form. -/
abbrev SimpleQuotient {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
    {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) (μ : Λ) : Type _ :=
  c.CellModule μ ⧸ c.cellRadical μ

/-- Over any commutative ring `R`, `c.CellModule μ ⧸ c.cellRadical μ` is finitely generated over
`R` (hence finite-dimensional when `R` is a field). -/
scoped instance instModuleFiniteQuotientCellRadical {R A Λ : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Preorder Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) (μ : Λ) : Module.Finite R (c.CellModule μ ⧸ c.cellRadical μ) :=
  Module.Finite.of_surjective (((c.cellRadical μ).mkQ).restrictScalars R)
    (Submodule.mkQ_surjective _)

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis K A M)

/-- **Graham--Lehrer absolute simplicity**: over an arbitrary field `K` (without algebraic closure),
whenever `c.cellForm μ ≠ 0`, the simple quotient `c.CellModule μ ⧸ c.cellRadical μ` is Schur-split
over `K` (`End_A(L(μ)) = K · id`). -/
theorem isSchurSplit_quotient_cellRadical {μ : Λ} (hμ : c.cellForm μ ≠ 0) :
    Module.IsSchurSplit K A (c.CellModule μ ⧸ c.cellRadical μ) := by
  refine Module.isSchurSplit_iff_forall_exists_smul.mpr
    ⟨(c.isSimpleModule_cellModule_quotient_iff μ).mpr hμ, fun f ↦ ?_⟩
  have hnot_top : c.cellRadical μ ≠ ⊤ := mt (c.cellRadical_eq_top_iff μ).mp hμ
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : c.CellModule μ, x₀ ∉ c.cellRadical μ := by
    by_contra! hall; exact hnot_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : M μ, c.cellForm μ (c.cellBasis μ t₀) x₀ ≠ 0 := by
    by_contra! hzero; exact hx₀ ((c.mem_cellRadical_iff_cellBasis μ x₀).mpr hzero)
  let π : c.CellModule μ →ₗ[A] c.CellModule μ ⧸ c.cellRadical μ := (c.cellRadical μ).mkQ
  obtain ⟨y₀, hy₀⟩ := Submodule.mkQ_surjective (c.cellRadical μ) (f (π x₀))
  let α : K := c.cellForm μ (c.cellBasis μ t₀) x₀
  have : SMulCommClass A K (c.CellModule μ ⧸ c.cellRadical μ) := SMulCommClass.symm K A _
  let fK := f.restrictScalars K; let πK := π.restrictScalars K
  refine ⟨α⁻¹ * c.cellForm μ (c.cellBasis μ t₀) y₀, fun z ↦ ?_⟩
  have hbasis : ∀ s : M μ,
      f (π (c.cellBasis μ s)) =
        (α⁻¹ * c.cellForm μ (c.cellBasis μ t₀) y₀) • π (c.cellBasis μ s) := fun s ↦ by
    have hsmul : c.cellBasis μ s = α⁻¹ • (c.basis ⟨μ, s, t₀⟩ • x₀) := by
      rw [c.basis_smul, smul_smul, inv_mul_cancel₀ ht₀, one_smul]
    calc f (π (c.cellBasis μ s))
        = fK (πK (α⁻¹ • (c.basis ⟨μ, s, t₀⟩ • x₀))) := by rw [← hsmul]; rfl
      _ = α⁻¹ • f (c.basis ⟨μ, s, t₀⟩ • π x₀) := by
          rw [πK.map_smul, fK.map_smul]; change α⁻¹ • f (π (c.basis ⟨μ, s, t₀⟩ • x₀)) = _
          rw [π.map_smul]
      _ = α⁻¹ • π (c.basis ⟨μ, s, t₀⟩ • y₀) := by rw [f.map_smul, ← hy₀, π.map_smul]
      _ = (α⁻¹ * c.cellForm μ (c.cellBasis μ t₀) y₀) • π (c.cellBasis μ s) := by
          rw [c.basis_smul]; change α⁻¹ • πK (_ • c.cellBasis μ s) = _
          rw [πK.map_smul, smul_smul]; rfl
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (c.cellRadical μ) z
  have heq : fK ∘ₗ πK = (α⁻¹ * c.cellForm μ (c.cellBasis μ t₀) y₀) • πK :=
    (c.cellBasis μ).ext hbasis
  exact LinearMap.congr_fun heq x

theorem isSchurSplit_quotient_cellRadical_iff (μ : Λ) :
    Module.IsSchurSplit K A (c.CellModule μ ⧸ c.cellRadical μ) ↔ c.cellForm μ ≠ 0 :=
  ⟨fun h ↦ (c.isSimpleModule_cellModule_quotient_iff μ).mp h.isSimpleModule,
    c.isSchurSplit_quotient_cellRadical⟩

end SimpleQuotientAndSchurSplit

/-! ### 3. Annihilator Separation and Graham--Lehrer Simple Module Classification -/

section AnnihilatorSeparation
variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis R A M)

/-- The open cell ideal `c.lowerSpan μ` annihilates the cell module `c.CellModule μ`. -/
theorem smul_cellModule_eq_zero_of_mem_lowerSpan {μ : Λ} {a : A} (ha : a ∈ c.lowerSpan μ)
    (x : c.CellModule μ) : a • x = 0 :=
  (c.cellModuleEquiv μ).injective (by simp [c.cellRep_eq_zero_of_mem_lowerSpan ha])

/-- The open cell ideal `c.lowerSpan μ` annihilates `c.CellModule μ ⧸ c.cellRadical μ`. -/
theorem smul_quotient_cellRadical_eq_zero_of_mem_lowerSpan {μ : Λ} {a : A}
    (ha : a ∈ c.lowerSpan μ) (z : c.CellModule μ ⧸ c.cellRadical μ) : a • z = 0 :=
  Submodule.Quotient.induction_on _ z fun x ↦ by
    rw [← Submodule.Quotient.mk_smul, c.smul_cellModule_eq_zero_of_mem_lowerSpan ha,
      Submodule.Quotient.mk_zero]

/-- Whenever `¬ μ ≤ ν`, `c.upperSpan ν` lies in the kernel of `c.cellRep μ`. -/
theorem cellRep_eq_zero_of_mem_upperSpan_of_not_le {ν μ : Λ} (h : ¬ μ ≤ ν) {a : A}
    (ha : a ∈ c.upperSpan ν) : c.cellRep μ a = 0 :=
  Matrix.ext fun u s ↦ by
    rw [c.cellRep_apply, Matrix.zero_apply]
    exact c.mem_upperSpan_iff.mp (c.mem_upperSpan_mul _ ha) ⟨μ, u, s⟩ h

/-- Whenever `¬ μ ≤ ν`, `c.upperSpan ν` annihilates `c.CellModule μ`. -/
theorem smul_cellModule_eq_zero_of_mem_upperSpan_of_not_le {ν μ : Λ} (h : ¬ μ ≤ ν) {a : A}
    (ha : a ∈ c.upperSpan ν) (x : c.CellModule μ) : a • x = 0 :=
  (c.cellModuleEquiv μ).injective (by simp [c.cellRep_eq_zero_of_mem_upperSpan_of_not_le h ha])

/-- Whenever `¬ μ ≤ ν`, `c.upperSpan ν` annihilates `c.CellModule μ ⧸ c.cellRadical μ`. -/
theorem smul_quotient_cellRadical_eq_zero_of_mem_upperSpan_of_not_le {ν μ : Λ} (h : ¬ μ ≤ ν)
    {a : A} (ha : a ∈ c.upperSpan ν) (z : c.CellModule μ ⧸ c.cellRadical μ) : a • z = 0 :=
  Submodule.Quotient.induction_on _ z fun x ↦ by
    rw [← Submodule.Quotient.mk_smul, c.smul_cellModule_eq_zero_of_mem_upperSpan_of_not_le h ha,
      Submodule.Quotient.mk_zero]

/-- Nontrivial action of `c.upperSpan ν` on `c.CellModule μ ⧸ c.cellRadical μ` forces `μ ≤ ν`. -/
theorem le_of_exists_mem_upperSpan_smul_quotient_ne_zero {ν μ : Λ}
    (h : ∃ a ∈ c.upperSpan ν, ∃ z : c.CellModule μ ⧸ c.cellRadical μ, a • z ≠ 0) : μ ≤ ν := by
  obtain ⟨a, ha, z, hz⟩ := h; by_contra hnot
  exact hz (c.smul_quotient_cellRadical_eq_zero_of_mem_upperSpan_of_not_le hnot ha z)
end AnnihilatorSeparation

section SimpleClassificationPreorder
variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis K A M)

/-- Over a field `K`, whenever `c.cellForm μ ≠ 0`, the closed cell ideal `c.upperSpan μ` acts
nontrivially on `c.CellModule μ ⧸ c.cellRadical μ`. -/
theorem exists_mem_upperSpan_smul_quotient_ne_zero {μ : Λ} (hμ : c.cellForm μ ≠ 0) :
    ∃ a ∈ c.upperSpan μ, ∃ z : c.CellModule μ ⧸ c.cellRadical μ, a • z ≠ 0 := by
  have hg : c.gramMatrix μ ≠ 0 := mt (c.cellForm_eq_zero_iff_gramMatrix_eq_zero μ).mpr hμ
  obtain ⟨t, s, hts⟩ : ∃ t s : M μ, c.gramMatrix μ t s ≠ 0 := by
    by_contra! hall; exact hg (Matrix.ext hall)
  let z : c.CellModule μ ⧸ c.cellRadical μ := (c.cellRadical μ).mkQ (c.cellBasis μ s)
  have hz : z ≠ 0 := fun h0 ↦ by
    have hrad := (Submodule.Quotient.mk_eq_zero (c.cellRadical μ)).mp h0
    have hform := (c.mem_cellRadical μ (c.cellBasis μ s)).mp hrad (c.cellBasis μ t)
    rw [(c.isSymm_cellForm μ).eq, c.cellForm_cellBasis] at hform
    exact hts hform
  refine ⟨c.basis ⟨μ, s, t⟩, c.basis_mem_upperSpan_self μ s t, z, ?_⟩
  have hsmul : c.basis ⟨μ, s, t⟩ • z = c.gramMatrix μ t s • z := by
    change (c.cellRadical μ).mkQ (c.basis ⟨μ, s, t⟩ • c.cellBasis μ s) = _
    rw [c.basis_smul, c.cellForm_cellBasis]
    exact (((c.cellRadical μ).mkQ).restrictScalars K).map_smul _ _
  rw [hsmul]; exact smul_ne_zero hts hz

end SimpleClassificationPreorder

section SimpleClassificationPartialOrder
variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [PartialOrder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis K A M)

/-- **Pairwise non-isomorphism of Graham--Lehrer simple quotients**: over a partial order `Λ`,
for `ν, μ : Λ` with nonvanishing cell forms, `L(ν) ≃ₗ[A] L(μ)` if and only if `ν = μ`. -/
theorem nonempty_quotient_cellRadical_linearEquiv_iff {ν μ : Λ}
    (hν : c.cellForm ν ≠ 0) (hμ : c.cellForm μ ≠ 0) :
    Nonempty ((c.CellModule ν ⧸ c.cellRadical ν) ≃ₗ[A] (c.CellModule μ ⧸ c.cellRadical μ)) ↔
      ν = μ := by
  refine ⟨fun ⟨e⟩ ↦ le_antisymm ?_ ?_, fun h ↦ h ▸ ⟨LinearEquiv.refl A _⟩⟩
  · obtain ⟨a, ha, z, hz⟩ := c.exists_mem_upperSpan_smul_quotient_ne_zero hμ
    exact c.le_of_exists_mem_upperSpan_smul_quotient_ne_zero
      ⟨a, ha, e.symm z, by rw [← map_smul]; exact e.symm.map_ne_zero_iff.mpr hz⟩
  · obtain ⟨a, ha, z, hz⟩ := c.exists_mem_upperSpan_smul_quotient_ne_zero hν
    exact c.le_of_exists_mem_upperSpan_smul_quotient_ne_zero
      ⟨a, ha, e z, by rw [← map_smul]; exact e.map_ne_zero_iff.mpr hz⟩

private theorem exists_cyclic_quotient_of_cellForm_ne_zero (μ : {μ : Λ // c.cellForm μ ≠ 0}) :
    ∃ (𝔪 : Ideal A) (_ : IsSimpleModule A (A ⧸ 𝔪)),
      Nonempty ((A ⧸ 𝔪) ≃ₗ[A] (c.CellModule μ.1 ⧸ c.cellRadical μ.1)) := by
  let L := c.CellModule μ.1 ⧸ c.cellRadical μ.1
  have : IsSimpleModule A L := (c.isSimpleModule_cellModule_quotient_iff μ.1).mpr μ.2
  have := IsSimpleModule.nontrivial A L
  obtain ⟨v, hv⟩ := exists_ne (0 : L)
  let φ : A →ₗ[A] L := LinearMap.toSpanSingleton A L v
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot ↦ hv ?_
    have hmem : φ 1 ∈ LinearMap.range φ := ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem; simpa [φ] using hmem
  let e := φ.quotKerEquivOfSurjective hsurj
  exact ⟨LinearMap.ker φ, IsSimpleModule.congr e, ⟨e⟩⟩

private noncomputable def simpleModuleIsoClassMap (μ : {μ : Λ // c.cellForm μ ≠ 0}) :
    Ring.SimpleModuleIsoClass A :=
  let h := c.exists_cyclic_quotient_of_cellForm_ne_zero μ
  let _ : IsSimpleModule A (A ⧸ h.choose) := h.choose_spec.choose
  Ring.SimpleModuleIsoClass.mk A (A ⧸ h.choose)

private theorem simpleModuleIsoClassMap_eq_mk_iff (μ : {μ : Λ // c.cellForm μ ≠ 0})
    (S : Type _) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    c.simpleModuleIsoClassMap μ = Ring.SimpleModuleIsoClass.mk A S ↔
      Nonempty (S ≃ₗ[A] (c.CellModule μ.1 ⧸ c.cellRadical μ.1)) := by
  let h := c.exists_cyclic_quotient_of_cellForm_ne_zero μ
  let _ : IsSimpleModule A (A ⧸ h.choose) := h.choose_spec.choose
  obtain ⟨eQ⟩ := h.choose_spec.choose_spec
  change Ring.SimpleModuleIsoClass.mk A (A ⧸ h.choose) = Ring.SimpleModuleIsoClass.mk A S ↔ _
  rw [Ring.SimpleModuleIsoClass.mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.symm.trans eQ⟩, fun ⟨e⟩ ↦ ⟨eQ.trans e.symm⟩⟩

section FinitePoset

variable [Finite Λ]

/-- **Graham--Lehrer exhaustion of simple modules**: over a field `K` and a finite cell poset `Λ`,
every simple left `A`-module `S` (in any universe) is `A`-linearly isomorphic to
`c.CellModule μ ⧸ c.cellRadical μ` for some cell `μ : Λ` with `c.cellForm μ ≠ 0`. -/
theorem exists_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃ μ : Λ, c.cellForm μ ≠ 0 ∧ Nonempty (S ≃ₗ[A] (c.CellModule μ ⧸ c.cellRadical μ)) := by
  let _ : Module K S := Module.compHom S (algebraMap K A)
  have _ : IsScalarTower K A S := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let P : Set Λ := {μ : Λ | ∃ a ∈ c.upperSpan μ, ∃ x : S, a • x ≠ 0}
  have hP_nonempty : P.Nonempty := by
    have := IsSimpleModule.nontrivial A S
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : S)
    have hex : ∃ i : Σ μ, M μ × M μ, c.basis i • x₀ ≠ 0 := by
      by_contra! hall
      have h1 : (1 : A) • x₀ = 0 := by
        rw [← c.basis.linearCombination_repr (1 : A), Finsupp.linearCombination_apply,
          Finsupp.sum, Finset.sum_smul]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [IsScalarTower.smul_assoc, hall i, smul_zero]
      exact hx₀ (by simpa using h1)
    obtain ⟨⟨μ₀, s₀, t₀⟩, hne⟩ := hex
    exact ⟨μ₀, c.basis ⟨μ₀, s₀, t₀⟩, c.basis_mem_upperSpan_self μ₀ s₀ t₀, x₀, hne⟩
  obtain ⟨μ, hμP⟩ := P.toFinite.exists_minimal hP_nonempty
  have hann : ∀ y ∈ c.lowerSpan μ, ∀ x : S, y • x = 0 := fun y hy x ↦ by
    rw [c.lowerSpan_def] at hy
    induction hy using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨⟨ν, u, v⟩, hν : ν < μ, rfl⟩ := hw
      by_contra hne
      exact hν.ne (hμP.eq_of_le ⟨c.basis ⟨ν, u, v⟩, c.basis_mem_upperSpan_self ν u v, x, hne⟩ hν.le)
    | zero => exact zero_smul A x
    | add _ _ _ _ hy₁ hy₂ => rw [add_smul, hy₁, hy₂, add_zero]
    | smul r _ _ hy => rw [IsScalarTower.smul_assoc, hy, smul_zero]
  obtain ⟨a₀, ha₀_mem, x₀, hx₀⟩ := hμP.prop
  obtain ⟨s₀, t₀, hst₀⟩ : ∃ s₀ t₀ : M μ, c.basis ⟨μ, s₀, t₀⟩ • x₀ ≠ 0 := by
    by_contra! hall
    have hall_upper : ∀ b ∈ c.upperSpan μ, b • x₀ = 0 := fun b hb ↦ by
      rw [c.upperSpan_def] at hb
      induction hb using Submodule.span_induction with
      | mem _ hw =>
        obtain ⟨⟨ν, u, v⟩, hν : ν ≤ μ, rfl⟩ := hw
        rcases eq_or_lt_of_le hν with rfl | hlt
        · exact hall u v
        · exact hann _ (c.basis_mem_lowerSpan hlt u v) x₀
      | zero => exact zero_smul A x₀
      | add _ _ _ _ h₁ h₂ => rw [add_smul, h₁, h₂, add_zero]
      | smul r _ _ h₁ => rw [IsScalarTower.smul_assoc, h₁, smul_zero]
    exact hx₀ (hall_upper a₀ ha₀_mem)
  let φK : c.CellModule μ →ₗ[K] S := (c.cellBasis μ).constr K fun u ↦ c.basis ⟨μ, u, t₀⟩ • x₀
  have hφK_basis : ∀ u : M μ, φK (c.cellBasis μ u) = c.basis ⟨μ, u, t₀⟩ • x₀ :=
    fun u ↦ (c.cellBasis μ).constr_basis K _ u
  have hφ_smul : ∀ (a : A) (y : c.CellModule μ), φK (a • y) = a • φK y := fun a y ↦ by
    let lhs : c.CellModule μ →ₗ[K] S := φK ∘ₗ Algebra.lsmul K K (c.CellModule μ) a
    let rhs : c.CellModule μ →ₗ[K] S := Algebra.lsmul K K S a ∘ₗ φK
    have heq : lhs = rhs := (c.cellBasis μ).ext fun s ↦ by
      change φK (a • c.cellBasis μ s) = a • φK (c.cellBasis μ s)
      have hrep : ∀ u : M μ, (c.cellBasis μ).repr (a • c.cellBasis μ s) u = c.cellRep μ a u s :=
        fun u ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      conv_lhs => rw [← (c.cellBasis μ).sum_repr (a • c.cellBasis μ s)]
      rw [map_sum]
      have hterm : ∀ u : M μ,
          φK ((c.cellBasis μ).repr (a • c.cellBasis μ s) u • c.cellBasis μ u) =
            (c.cellRep μ a u s • c.basis ⟨μ, u, t₀⟩) • x₀ := fun u ↦ by
        rw [hrep u, map_smul, hφK_basis, IsScalarTower.smul_assoc]
      simp_rw [hterm]
      rw [← Finset.sum_smul, hφK_basis, ← mul_smul, ← sub_eq_zero, ← sub_smul,
        ← neg_sub (a * c.basis ⟨μ, s, t₀⟩), neg_smul,
        hann _ (c.mul_basis_sub_sum_mem a μ s t₀) x₀, neg_zero]
    exact LinearMap.congr_fun heq y
  let φ : c.CellModule μ →ₗ[A] S := { φK with map_smul' := hφ_smul }
  have hφ_ne : φ (c.cellBasis μ s₀) ≠ 0 := by simpa [φ, hφK_basis] using hst₀
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot ↦ hφ_ne ?_
    have hmem : φ (c.cellBasis μ s₀) ∈ LinearMap.range φ := ⟨c.cellBasis μ s₀, rfl⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  have hform : c.cellForm μ ≠ 0 := fun h0 ↦ by
    obtain ⟨y, hy⟩ := hsurj x₀
    exact hst₀ (by rw [← hy, ← φ.map_smul, c.basis_smul, h0]; simp)
  have hCoatom : IsCoatom (LinearMap.ker φ) :=
    isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr (φ.quotKerEquivOfSurjective hsurj))
  have hrad_ne_top : c.cellRadical μ ≠ ⊤ := mt (c.cellRadical_eq_top_iff μ).mp hform
  have hker_eq : LinearMap.ker φ = c.cellRadical μ :=
    ((hCoatom.le_iff.mp (c.le_cellRadical_of_ne_top μ _ hCoatom.1)).resolve_left hrad_ne_top).symm
  exact ⟨μ, hform, ⟨(φ.quotKerEquivOfSurjective hsurj).symm.trans
    (Submodule.quotEquivOfEq _ _ hker_eq)⟩⟩

/-- **Graham--Lehrer classification of simple modules**: over a field `K` and a finite cell poset
`Λ`, every simple left `A`-module `S` (in any universe) is isomorphic to `L(μ)` for a unique cell
`μ : Λ` with `c.cellForm μ ≠ 0`. -/
theorem existsUnique_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃! μ : Λ, c.cellForm μ ≠ 0 ∧ Nonempty (S ≃ₗ[A] (c.CellModule μ ⧸ c.cellRadical μ)) := by
  obtain ⟨μ, hμ, ⟨e⟩⟩ := c.exists_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule S
  exact ⟨μ, ⟨hμ, ⟨e⟩⟩, fun ν ⟨hν, ⟨e'⟩⟩ ↦
    (c.nonempty_quotient_cellRadical_linearEquiv_iff hν hμ).mp ⟨e'.symm.trans e⟩⟩

/-- Canonical bijection between `{μ : Λ // c.cellForm μ ≠ 0}` and `Ring.SimpleModuleIsoClass A`
sending each cell `μ` with nonzero bilinear form to the isomorphism class of `L(μ)`. -/
noncomputable def simpleModuleIsoClassEquiv :
    {μ : Λ // c.cellForm μ ≠ 0} ≃ Ring.SimpleModuleIsoClass A :=
  Equiv.ofBijective c.simpleModuleIsoClassMap ⟨fun μ₁ μ₂ hEq ↦ Subtype.ext <| by
    let h₂ := c.exists_cyclic_quotient_of_cellForm_ne_zero μ₂
    let _ : IsSimpleModule A (A ⧸ h₂.choose) := h₂.choose_spec.choose
    obtain ⟨e₂⟩ := h₂.choose_spec.choose_spec
    obtain ⟨e₁⟩ := (c.simpleModuleIsoClassMap_eq_mk_iff μ₁ (A ⧸ h₂.choose)).mp hEq
    exact (c.nonempty_quotient_cellRadical_linearEquiv_iff μ₁.2 μ₂.2).mp ⟨e₁.symm.trans e₂⟩,
    Quotient.ind fun S ↦ by
      have : IsSimpleModule A S.1 := S.2
      obtain ⟨μ, hμ, ⟨eS⟩⟩ :=
        c.exists_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule S.1
      let h := c.exists_cyclic_quotient_of_cellForm_ne_zero ⟨μ, hμ⟩
      let _ : IsSimpleModule A (A ⧸ h.choose) := h.choose_spec.choose
      obtain ⟨eQ⟩ := h.choose_spec.choose_spec
      refine ⟨⟨μ, hμ⟩, ?_⟩
      change Ring.SimpleModuleIsoClass.mk A (A ⧸ h.choose) = Quotient.mk'' S
      rw [Ring.SimpleModuleIsoClass.mk_def]
      exact Quotient.sound ⟨(eQ.trans eS.symm).toModuleIso⟩⟩

/-- Characterization of `c.simpleModuleIsoClassEquiv` against `Ring.SimpleModuleIsoClass.mk`. -/
@[simp, grind =]
theorem simpleModuleIsoClassEquiv_eq_mk_iff (μ : {μ : Λ // c.cellForm μ ≠ 0})
    (S : Type _) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    c.simpleModuleIsoClassEquiv μ = Ring.SimpleModuleIsoClass.mk A S ↔
      Nonempty (S ≃ₗ[A] (c.CellModule μ.1 ⧸ c.cellRadical μ.1)) :=
  c.simpleModuleIsoClassMap_eq_mk_iff μ S

/-- Cardinality of `Ring.SimpleModuleIsoClass A` equals the number of cells with nonzero form. -/
theorem natCard_simpleModuleIsoClass_eq :
    Nat.card (Ring.SimpleModuleIsoClass A) = Nat.card {μ : Λ // c.cellForm μ ≠ 0} :=
  Nat.card_congr c.simpleModuleIsoClassEquiv.symm

end FinitePoset
end SimpleClassificationPartialOrder

section AlgebraSchurSplit
/-- **Every cellular algebra with finite cell poset over an arbitrary field is Schur-split.** -/
theorem isSchurSplit_of_finite {K A Λ : Type*} [Field K] [Ring A] [Algebra K A]
    [PartialOrder Λ] [Finite Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)]
    (c : CellularBasis K A M) : Algebra.IsSchurSplit K A where
  isSchurSplit_quotient 𝔪 h𝔪 := by
    classical
    have : IsSimpleModule A (A ⧸ 𝔪) := h𝔪
    obtain ⟨μ, hμ, ⟨e⟩⟩ :=
      c.exists_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule (A ⧸ 𝔪)
    exact (c.isSchurSplit_quotient_cellRadical hμ).congr e.symm
end AlgebraSchurSplit

/-! ### 4. Graham--Lehrer Semisimplicity Criterion -/

section SemisimplicityCriterion
variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

section PreorderNondegenerate
variable [Preorder Λ] (c : CellularBasis K A M)

/-- Over a field `K`, `c.cellRadical μ = ⊥` if and only if `c.cellForm μ` is nondegenerate. -/
theorem cellRadical_eq_bot_iff_nondegenerate (μ : Λ) :
    c.cellRadical μ = ⊥ ↔ (c.cellForm μ).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, ← c.restrictScalars_cellRadical μ]
  exact ⟨fun h ↦ by rw [h, Submodule.restrictScalars_bot],
    fun h ↦ Submodule.restrictScalars_injective K _ _ (by rw [h, Submodule.restrictScalars_bot])⟩

/-- Over a field `K`, `c.cellForm μ` is nondegenerate if and only if `(c.gramMatrix μ).det ≠ 0`. -/
theorem nondegenerate_cellForm_iff_det_gramMatrix_ne_zero_simple_classification (μ : Λ) :
    (c.cellForm μ).Nondegenerate ↔ (c.gramMatrix μ).det ≠ 0 := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (c.cellBasis μ),
    c.toMatrix_cellBasis_cellForm μ]

/-- Over a field `K`, `c.cellRadical μ = ⊥` if and only if `(c.gramMatrix μ).det ≠ 0`. -/
theorem cellRadical_eq_bot_iff_det_gramMatrix_ne_zero_simple_classification (μ : Λ) :
    c.cellRadical μ = ⊥ ↔ (c.gramMatrix μ).det ≠ 0 :=
  (c.cellRadical_eq_bot_iff_nondegenerate μ).trans
    (c.nondegenerate_cellForm_iff_det_gramMatrix_ne_zero_simple_classification μ)
end PreorderNondegenerate

section FinitePartialOrder
variable [PartialOrder Λ] (c : CellularBasis K A M)

/-- **Wedderburn dimension decomposition of a semisimple cellular algebra**: over a field `K` and a
finite cell poset `Λ`, `finrank K A = ∑ μ : Λ, (finrank K L(μ)) ^ 2`. -/
theorem finrank_eq_sum_sq_finrank_quotient_cellRadical_of_isSemisimpleRing
    [Fintype Λ] [IsSemisimpleRing A] :
    Module.finrank K A = ∑ μ : Λ, Module.finrank K (c.CellModule μ ⧸ c.cellRadical μ) ^ 2 := by
  classical
  have : FiniteDimensional K A := Module.Finite.of_basis c.basis
  have : Module.Finite A A := Module.Finite.of_restrictScalars_finite K A A
  obtain ⟨m, T, eA, hT⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A A
  let _ (j : Fin m) : IsSimpleModule A (T j) := hT j
  let _ (j : Fin m) : FiniteDimensional K (T j) :=
    Module.Finite.of_injective ((T j).subtype.restrictScalars K) Subtype.val_injective
  let epA : A ≃ₗ[A] ∀ j : Fin m, T j := eA.trans DFinsupp.linearEquivFunOnFintype
  choose idx hidx_form hidx_iso using fun j : Fin m ↦
    c.exists_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule (T j)
  have hcard_fiber : ∀ μ : Λ, c.cellForm μ ≠ 0 →
      (Finset.univ.filter (fun j : Fin m ↦ idx j = μ)).card =
        Module.finrank K (c.CellModule μ ⧸ c.cellRadical μ) := fun μ hμ ↦ by
    have hsplit := c.isSchurSplit_quotient_cellRadical hμ
    have : IsSimpleModule A (c.CellModule μ ⧸ c.cellRadical μ) := hsplit.isSimpleModule
    have hend : Module.finrank K (Module.End A (c.CellModule μ ⧸ c.cellRadical μ)) = 1 :=
      ((IsSimpleModule.isSchurSplit_iff_finite_and_finrank_end_eq_one (k := K) (A := A)
        (V := c.CellModule μ ⧸ c.cellRadical μ)).mp hsplit).2
    have hmult := epA.finrank_linearMap_eq_natCard_mul_finrank_end (k := K)
      (S := c.CellModule μ ⧸ c.cellRadical μ)
    have : SMulCommClass A K (c.CellModule μ ⧸ c.cellRadical μ) := SMulCommClass.symm K A _
    rw [hend, mul_one, TauCeti.finrank_linearMap_comm_of_isSemisimpleModule (k := K) (A := A)
      (c.CellModule μ ⧸ c.cellRadical μ) A,
      (LinearMap.ringLmapEquivSelf A K (c.CellModule μ ⧸ c.cellRadical μ)).finrank_eq] at hmult
    have hiff : ∀ j : Fin m,
        Nonempty ((c.CellModule μ ⧸ c.cellRadical μ) ≃ₗ[A] T j) ↔ idx j = μ := fun j ↦
      ⟨fun ⟨f⟩ ↦ (c.nonempty_quotient_cellRadical_linearEquiv_iff (hidx_form j) hμ).mp
        ⟨(hidx_iso j).some.symm.trans f.symm⟩,
        fun hj ↦ by subst hj; exact ⟨(hidx_iso j).some.symm⟩⟩
    rw [hmult, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun j ↦ by simp [hiff j])
  have hdimA : Module.finrank K A =
      ∑ j : Fin m, Module.finrank K (c.CellModule (idx j) ⧸ c.cellRadical (idx j)) := by
    rw [(epA.restrictScalars K).finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun j _ ↦ ((hidx_iso j).some.restrictScalars K).finrank_eq
  rw [hdimA, ← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases hμ : c.cellForm μ = 0
  · have : Subsingleton (c.CellModule μ ⧸ c.cellRadical μ) :=
      Submodule.Quotient.subsingleton_iff.mpr ((c.cellRadical_eq_top_iff μ).mpr hμ)
    have hemp : Finset.univ.filter (fun j : Fin m ↦ idx j = μ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ hj ↦ hidx_form j (hj ▸ hμ)
    simp [hemp, Module.finrank_zero_of_subsingleton]
  · rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
      Finset.sum_const, smul_eq_mul, hcard_fiber μ hμ, sq]

section FiniteAssumption

variable [Finite Λ]

/-- **Graham--Lehrer semisimplicity sufficiency**: over a field `K` and a finite poset `Λ`, if
every cell radical vanishes (`∀ μ, c.cellRadical μ = ⊥`), then `A` is a semisimple ring. -/
theorem isSemisimpleRing_of_forall_cellRadical_eq_bot (h : ∀ μ : Λ, c.cellRadical μ = ⊥) :
    IsSemisimpleRing A := by
  let _ := Fintype.ofFinite Λ
  have : FiniteDimensional K A := Module.Finite.of_basis c.basis
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro j hj; rw [Submodule.mem_bot]
  have hrep_zero : ∀ μ : Λ, c.cellRep μ j = 0 := fun μ ↦ by
    rcases isEmpty_or_nonempty (M μ) with hemp | ⟨⟨s₀⟩⟩
    · exact Matrix.ext fun u _ ↦ hemp.elim u
    · have : Nontrivial (c.CellModule μ) := ⟨c.cellBasis μ s₀, 0, (c.cellBasis μ).ne_zero s₀⟩
      have hform : c.cellForm μ ≠ 0 :=
        mt (c.cellRadical_eq_top_iff μ).mpr (by rw [h μ]; exact bot_ne_top)
      have := (c.isSimpleModule_cellModule_quotient_iff μ).mpr hform
      have : IsSimpleModule A (c.CellModule μ) :=
        IsSimpleModule.congr (Submodule.quotEquivOfEqBot (c.cellRadical μ) (h μ)).symm
      have hsmul_zero : ∀ x : c.CellModule μ, j • x = 0 := fun x ↦ by
        let f : A →ₗ[A] c.CellModule μ := LinearMap.toSpanSingleton A (c.CellModule μ) x
        have hmem := Module.le_comap_jacobson f hj
        rw [IsSimpleModule.jacobson_eq_bot A (c.CellModule μ)] at hmem; simpa [f] using hmem
      ext u s
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
        congrFun (congrArg (c.cellModuleEquiv μ) (hsmul_zero (c.cellBasis μ s))) u
  by_contra hj_ne
  let S : Set Λ := {ν : Λ | ∃ s t : M ν, c.basis.repr j ⟨ν, s, t⟩ ≠ 0}
  have hS_ne : S.Nonempty := by
    by_contra! hemp
    refine hj_ne (LinearEquiv.injective c.basis.repr (Finsupp.ext fun ⟨ν, s, t⟩ ↦ ?_))
    rw [map_zero, Finsupp.zero_apply]; by_contra hcoord
    exact Set.eq_empty_iff_forall_notMem.mp hemp ν ⟨s, t, hcoord⟩
  obtain ⟨μ, hμ_max⟩ := S.toFinite.exists_maximal hS_ne
  obtain ⟨s₀, t₀, hst₀⟩ := hμ_max.prop
  have hsum_j : j = ∑ i : Σ ν, M ν × M ν, c.basis.repr j i • c.basis i := by
    conv_lhs => rw [← c.basis.linearCombination_repr j]
    simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hj_rep : c.cellRep μ j =
      ∑ s : M μ, ∑ t : M μ, c.basis.repr j ⟨μ, s, t⟩ • c.cellRep μ (c.basis ⟨μ, s, t⟩) := by
    conv_lhs => rw [hsum_j]
    rw [map_sum, Fintype.sum_sigma]
    have hmap : ∀ (ν : Λ) (p : M ν × M ν),
        c.cellRep μ (c.basis.repr j ⟨ν, p⟩ • c.basis ⟨ν, p⟩) =
          c.basis.repr j ⟨ν, p.1, p.2⟩ • c.cellRep μ (c.basis ⟨ν, p.1, p.2⟩) := fun ν ⟨s, t⟩ ↦
      (c.cellRep μ).toLinearMap.map_smul _ _
    simp_rw [hmap]
    have hvanish : ∀ ν : Λ, ν ≠ μ →
        ∑ p : M ν × M ν, c.basis.repr j ⟨ν, p.1, p.2⟩ • c.cellRep μ (c.basis ⟨ν, p.1, p.2⟩) = 0 :=
      fun ν hν ↦ Finset.sum_eq_zero fun ⟨s, t⟩ _ ↦ by
        by_cases hcoord : c.basis.repr j ⟨ν, s, t⟩ = 0
        · rw [hcoord, zero_smul]
        · rw [c.cellRep_eq_zero_of_mem_upperSpan_of_not_le
            (fun hle ↦ hν (hμ_max.eq_of_ge ⟨s, t, hcoord⟩ hle))
            (c.basis_mem_upperSpan_self ν s t), smul_zero]
    rw [Fintype.sum_eq_single μ hvanish, Fintype.sum_prod_type]
  let x : c.CellModule μ := ∑ t : M μ, c.basis.repr j ⟨μ, s₀, t⟩ • c.cellBasis μ t
  have hx_rad : x ∈ c.cellRadical μ := (c.mem_cellRadical_iff_cellBasis μ x).mpr fun u ↦ by
    have hentry := congrFun (congrFun hj_rep s₀) u
    rw [hrep_zero μ, Matrix.zero_apply] at hentry
    have hcalc : (∑ s : M μ, ∑ t : M μ,
        c.basis.repr j ⟨μ, s, t⟩ • c.cellRep μ (c.basis ⟨μ, s, t⟩)) s₀ u =
        ∑ t : M μ, c.basis.repr j ⟨μ, s₀, t⟩ * c.gramMatrix μ u t := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, c.cellRep_basis, smul_eq_mul, mul_ite,
        mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ s₀) h,
        (c.isSymm_gramMatrix μ).apply]
    have hform_x : c.cellForm μ (c.cellBasis μ u) x =
        ∑ t : M μ, c.basis.repr j ⟨μ, s₀, t⟩ * c.gramMatrix μ u t := by simp [x, map_sum]
    rw [hform_x, ← hcalc, ← hentry]
  rw [h μ, Submodule.mem_bot] at hx_rad
  have hcoord_zero := congrArg (fun z ↦ (c.cellBasis μ).repr z t₀) hx_rad
  rw [map_zero, Finsupp.zero_apply] at hcoord_zero
  simp only [x, map_sum, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finset.sum_apply', Finsupp.single_apply] at hcoord_zero
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ t₀) h] at hcoord_zero
  exact hst₀ hcoord_zero

/-- **Four-way Graham--Lehrer semisimplicity criterion**: over a field `K` and a finite cell poset
`Λ`, semisimplicity of `A`, vanishing of all cell radicals, nondegeneracy of all cell bilinear
forms, and nonvanishing of all Gram determinants are equivalent. -/
theorem isSemisimpleRing_tfae :
    [IsSemisimpleRing A, ∀ μ : Λ, c.cellRadical μ = ⊥,
      ∀ μ : Λ, (c.cellForm μ).Nondegenerate, ∀ μ : Λ, (c.gramMatrix μ).det ≠ 0].TFAE := by
  tfae_have 1 → 2 := fun _ μ ↦ c.cellRadical_eq_bot_of_isSemisimpleRing μ
  tfae_have 2 → 1 := c.isSemisimpleRing_of_forall_cellRadical_eq_bot
  tfae_have 2 ↔ 3 := forall_congr' fun μ ↦ c.cellRadical_eq_bot_iff_nondegenerate μ
  tfae_have 3 ↔ 4 := forall_congr' fun μ ↦
    c.nondegenerate_cellForm_iff_det_gramMatrix_ne_zero_simple_classification μ
  tfae_finish

/-- Over a semisimple cellular algebra with finite cell poset `Λ`, every simple left `A`-module `S`
(in any universe) is isomorphic to `c.CellModule μ` for a unique cell `μ : Λ`. -/
theorem existsUnique_nonempty_cellModule_linearEquiv_of_isSemisimpleRing [IsSemisimpleRing A]
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃! μ : Λ, Nonempty (S ≃ₗ[A] c.CellModule μ) := by
  obtain ⟨μ, hμ, ⟨e⟩⟩ := c.exists_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule S
  let eqv (ν : Λ) : (c.CellModule ν ⧸ c.cellRadical ν) ≃ₗ[A] c.CellModule ν :=
    Submodule.quotEquivOfEqBot (c.cellRadical ν) (c.cellRadical_eq_bot_of_isSemisimpleRing ν)
  refine ⟨μ, ⟨e.trans (eqv μ)⟩, fun ν ⟨e'⟩ ↦ ?_⟩
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  have : Nontrivial (c.CellModule ν) := e'.symm.nontrivial
  have hν : c.cellForm ν ≠ 0 := mt (c.cellRadical_eq_top_iff ν).mpr
    (by rw [c.cellRadical_eq_bot_of_isSemisimpleRing ν]; exact bot_ne_top)
  exact (c.nonempty_quotient_cellRadical_linearEquiv_iff hν hμ).mp
    ⟨(eqv ν).trans (e'.symm.trans e)⟩

end FiniteAssumption

section SemisimpleNonempty
variable [IsSemisimpleRing A] [∀ μ, Nonempty (M μ)]

/-- Over a semisimple cellular algebra with nonempty index sets, `W(μ)` is Schur-split over `K`. -/
theorem isSchurSplit_cellModule_of_isSemisimpleRing (μ : Λ) :
    Module.IsSchurSplit K A (c.CellModule μ) :=
  (c.isSchurSplit_quotient_cellRadical (c.cellForm_ne_zero_of_isSemisimpleRing μ)).congr
    (Submodule.quotEquivOfEqBot (c.cellRadical μ) (c.cellRadical_eq_bot_of_isSemisimpleRing μ))
end SemisimpleNonempty
end FinitePartialOrder
end SemisimplicityCriterion

end TauCeti.CellularBasis

/-! ### 5. Concrete Semisimple and Non-Semisimple Separating Witnesses -/

section BenchmarkWitnesses
open TauCeti
variable (K : Type*) [Field K]

namespace Matrix

/-- Positive semisimple witness: on `Matrix (Fin 2) (Fin 2) K`, the single cell radical vanishes. -/
theorem cellRadical_matrix_fin_two_eq_bot :
    (CellularBasis.matrix K (Fin 2)).cellRadical () = ⊥ := by
  rw [(CellularBasis.matrix K (Fin 2)
      ).cellRadical_eq_bot_iff_det_gramMatrix_ne_zero_simple_classification,
    CellularBasis.gramMatrix_matrix, det_one]; exact one_ne_zero

/-- Positive semisimple witness: `Matrix (Fin 2) (Fin 2) K` has `1` simple isomorphism class. -/
theorem natCard_simpleModuleIsoClass_matrix_fin_two :
    Nat.card (Ring.SimpleModuleIsoClass (Matrix (Fin 2) (Fin 2) K)) = 1 := by
  rw [(CellularBasis.matrix K (Fin 2)).natCard_simpleModuleIsoClass_eq]
  have hform : (CellularBasis.matrix K (Fin 2)).cellForm () ≠ 0 := by
    rw [Ne, CellularBasis.cellForm_eq_zero_iff_gramMatrix_eq_zero, CellularBasis.gramMatrix_matrix]
    exact fun h0 ↦ one_ne_zero (congrFun (congrFun h0 0) 0)
  have : Unique {μ : Unit // (CellularBasis.matrix K (Fin 2)).cellForm μ ≠ 0} :=
    { default := ⟨(), hform⟩, uniq := fun ⟨⟨⟩, _⟩ ↦ rfl }
  exact Nat.card_unique

end Matrix

namespace DualNumber

/-- Over any field `K`, `DualNumber K = K[ε]/(ε²)` is not semisimple (`cellRadical 0 = ⊤ ≠ ⊥`). -/
theorem not_isSemisimpleRing_dualNumber : ¬ IsSemisimpleRing (DualNumber K) := by
  let d := (GradedCellularBasis.dualNumber K).toCellularBasis
  rw [d.isSemisimpleRing_iff_forall_det_gramMatrix_ne_zero]; intro hall; have h0 := hall 0
  change ((GradedCellularBasis.dualNumber K).gramMatrix 0).det ≠ 0 at h0
  rw [GradedCellularBasis.gramMatrix_dualNumber_zero, Matrix.det_unique, Matrix.zero_apply] at h0
  exact h0 rfl

/-- Sharpness witness: on `DualNumber K`, both cell modules `W(0)` and `W(1)` are simple, showing
that simplicity of all cell modules does not imply semisimplicity when a cell form vanishes. -/
theorem isSimpleModule_cellModule_dualNumber :
    ∀ μ : Fin 2, IsSimpleModule (DualNumber K) ((GradedCellularBasis.dualNumber K).CellModule μ) :=
  fun μ ↦ by
    let d := (GradedCellularBasis.dualNumber K).toCellularBasis
    change IsSimpleModule (DualNumber K) (d.CellModule μ)
    have hdim : Module.finrank K (d.CellModule μ) = 1 := by
      rw [Module.finrank_eq_card_basis (d.cellBasis μ), Fintype.card_unique]
    have : Nontrivial (d.CellModule μ) := ⟨d.cellBasis μ (), 0, (d.cellBasis μ).ne_zero ()⟩
    have : Nontrivial (Submodule (DualNumber K) (d.CellModule μ)) := ⟨⊥, ⊤, bot_ne_top⟩
    rw [isSimpleModule_iff]; refine IsSimpleOrder.mk fun N ↦ ?_
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · refine Or.inr (Submodule.restrictScalars_injective K _ _ ?_)
      have hle : Module.finrank K (N.restrictScalars K) ≤ Module.finrank K (d.CellModule μ) :=
        (N.restrictScalars K).finrank_le
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have : Nontrivial (N.restrictScalars K) :=
        ⟨⟨x, hx⟩, ⟨0, N.zero_mem⟩, Subtype.coe_ne_coe.mp hx0⟩
      have hpos : 0 < Module.finrank K (N.restrictScalars K) := Module.finrank_pos
      rw [Submodule.restrictScalars_top]; exact Submodule.eq_top_of_finrank_eq (by omega)

/-- Non-semisimple simple-count witness: `DualNumber K` has `1` simple isomorphism class. -/
theorem natCard_simpleModuleIsoClass_dualNumber :
    Nat.card (Ring.SimpleModuleIsoClass (DualNumber K)) = 1 := by
  let d := (GradedCellularBasis.dualNumber K).toCellularBasis
  rw [d.natCard_simpleModuleIsoClass_eq]
  have h0 : d.cellForm 0 = 0 := (d.cellForm_eq_zero_iff_gramMatrix_eq_zero 0).mpr
    (GradedCellularBasis.gramMatrix_dualNumber_zero K)
  have : IsSimpleModule (DualNumber K) (d.CellModule 0) := isSimpleModule_cellModule_dualNumber K 0
  obtain ⟨μ₀, hμ₀, -⟩ :=
    d.exists_cellForm_ne_zero_and_nonempty_linearEquiv_of_isSimpleModule (d.CellModule 0)
  have h1 : d.cellForm 1 ≠ 0 := by fin_cases μ₀ <;> [exact (hμ₀ h0).elim; exact hμ₀]
  have : Unique {μ : Fin 2 // d.cellForm μ ≠ 0} :=
    { default := ⟨1, h1⟩
      uniq := fun ⟨μ, hμ⟩ ↦ Subtype.ext <| by fin_cases μ <;> [exact (hμ h0).elim; rfl] }
  exact Nat.card_unique

/-- Strict separation `|Λ₀| = 1 < 2 = |Λ|` on `DualNumber K`. -/
theorem natCard_simpleModuleIsoClass_dualNumber_lt_card :
    Nat.card (Ring.SimpleModuleIsoClass (DualNumber K)) < Fintype.card (Fin 2) := by
  rw [natCard_simpleModuleIsoClass_dualNumber, Fintype.card_fin]; decide

end DualNumber

end BenchmarkWitnesses
