/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.MvPowerSeries.Derivative

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Length

/-!
# Jacobian Ideals, Milnor Algebras, and Tjurina Algebras

This module develops the commutative-algebraic theory of hypersurface singularities attached to a
derivation frame $\partial = (\partial_i)_{i \in \sigma}$ on a commutative $k$-algebra $A$, with
specializations to $k[z_i]$ and $k\llbracket z_i \rrbracket$, Nakayama finiteness criteria,
Euler / weighted-homogeneous Tjurina--Milnor isomorphisms, and Brieskorn--Pham monomial bases.

## Main declarations
- `RingTheory.jacobianIdeal`, `RingTheory.MilnorAlgebra`, `RingTheory.mkMilnor`,
  `RingTheory.milnorNumber`, `RingTheory.HasFiniteMilnorNumber`, `RingTheory.tjurinaIdeal`,
  `RingTheory.TjurinaAlgebra`, `RingTheory.milnorToTjurina`, `RingTheory.tjurinaNumber`.
- `RingTheory.milnorNumber_lt_top_iff_exists_maximalIdeal_pow_le`,
  `RingTheory.milnorNumber_lt_top_iff_maximalIdeal_le_radical`,
  `RingTheory.milnorNumber_lt_top_iff_radical_eq_maximalIdeal`: Nakayama finiteness criteria.
- `RingTheory.tjurinaNumber_le_milnorNumber`, `RingTheory.milnorEquivTjurinaOfEuler`,
  `MvPolynomial.milnorEquivTjurinaOfWeightedHomogeneous`: Tjurina--Milnor inequality & Euler iso.
- `MvPolynomial.brieskornPham`, `MvPolynomial.brieskornPhamMilnorBasis`,
  `MvPolynomial.milnorNumber_brieskornPham`, `MvPowerSeries.brieskornPham`,
  `MvPowerSeries.brieskornPhamMilnorBasis`, `MvPowerSeries.milnorNumber_brieskornPham`.
-/

public section

namespace RingTheory
section CommRing
variable {k A σ : Type*} [CommRing k] [CommRing A] [Algebra k A]
/-- The Jacobian ideal $J_D(f) = (D_i f : i \in \sigma) \subseteq A$ of $f \in A$. -/
def jacobianIdeal (D : σ → Derivation k A A) (f : A) : Ideal A :=
  Ideal.span (Set.range fun i ↦ D i f)

/-- Definitional unfolding of `jacobianIdeal`. -/
theorem jacobianIdeal_def (D : σ → Derivation k A A) (f : A) :
    jacobianIdeal D f = Ideal.span (Set.range fun i ↦ D i f) := by rfl

/-- Every partial derivative $D_i f$ lies in the Jacobian ideal $J_D(f)$. -/
@[simp] theorem derivation_mem_jacobianIdeal (D : σ → Derivation k A A) (f : A) (i : σ) :
    D i f ∈ jacobianIdeal D f := Ideal.subset_span ⟨i, rfl⟩

/-- Containment of $J_D(f)$ in an ideal $I$ holds iff every $D_i f \in I$. -/
@[grind =] theorem jacobianIdeal_le_iff {D : σ → Derivation k A A} {f : A} {I : Ideal A} :
    jacobianIdeal D f ≤ I ↔ ∀ i, D i f ∈ I := by
  rw [jacobianIdeal, Ideal.span_le, Set.range_subset_iff]; rfl

/-- The Jacobian ideal of $0$ is the zero ideal. -/
@[simp] theorem jacobianIdeal_zero (D : σ → Derivation k A A) : jacobianIdeal D (0 : A) = ⊥ :=
  le_bot_iff.mp (jacobianIdeal_le_iff.mpr fun i ↦ by simp)

/-- The Jacobian ideal of any scalar from $k$ is the zero ideal. -/
@[simp] theorem jacobianIdeal_algebraMap (D : σ → Derivation k A A) (c : k) :
    jacobianIdeal D (algebraMap k A c) = ⊥ :=
  le_bot_iff.mp (jacobianIdeal_le_iff.mpr fun i ↦ by simp)

/-- If $f \in I^2$ for an ideal $I \subseteq A$, then $J_D(f) \subseteq I$. -/
theorem jacobianIdeal_le_of_mem_sq (D : σ → Derivation k A A) {I : Ideal A} {f : A}
    (hf : f ∈ I ^ 2) : jacobianIdeal D f ≤ I :=
  jacobianIdeal_le_iff.mpr fun i ↦ (D i).apply_mem_of_mem_sq hf

/-- The Milnor algebra $M_D(f) = A / J_D(f)$ of $f \in A$ with respect to $D$. -/
def MilnorAlgebra (D : σ → Derivation k A A) (f : A) : Type _ := A ⧸ jacobianIdeal D f

/-- Commutative ring structure on `MilnorAlgebra D f`. -/
instance instCommRingMilnorAlgebra (D : σ → Derivation k A A) (f : A) :
    CommRing (MilnorAlgebra D f) := inferInstanceAs (CommRing (A ⧸ jacobianIdeal D f))

/-- Base $k$-algebra structure on `MilnorAlgebra D f`. -/
instance instAlgebraMilnorAlgebra (D : σ → Derivation k A A) (f : A) :
    Algebra k (MilnorAlgebra D f) := inferInstanceAs (Algebra k (A ⧸ jacobianIdeal D f))

/-- Ambient $A$-algebra structure on `MilnorAlgebra D f`. -/
instance instAlgebraSelfMilnorAlgebra (D : σ → Derivation k A A) (f : A) :
    Algebra A (MilnorAlgebra D f) := inferInstanceAs (Algebra A (A ⧸ jacobianIdeal D f))

/-- Scalar tower `k → A → MilnorAlgebra D f`. -/
instance instIsScalarTowerMilnorAlgebra (D : σ → Derivation k A A) (f : A) :
    IsScalarTower k A (MilnorAlgebra D f) :=
  inferInstanceAs (IsScalarTower k A (A ⧸ jacobianIdeal D f))

/-- The canonical $k$-algebra quotient map $A \twoheadrightarrow M_D(f)$. -/
def mkMilnor (D : σ → Derivation k A A) (f : A) : A →ₐ[k] MilnorAlgebra D f :=
  Ideal.Quotient.mkₐ k (jacobianIdeal D f)

/-- Surjectivity of the quotient map `mkMilnor D f`. -/
theorem mkMilnor_surjective (D : σ → Derivation k A A) (f : A) :
    Function.Surjective (mkMilnor D f) := Ideal.Quotient.mk_surjective

/-- Vanishing of `mkMilnor D f a` is equivalent to membership in $J_D(f)$. -/
@[simp, grind =] theorem mkMilnor_eq_zero_iff {D : σ → Derivation k A A} {f a : A} :
    mkMilnor D f a = 0 ↔ a ∈ jacobianIdeal D f := Ideal.Quotient.eq_zero_iff_mem

/-- Equality in $M_D(f)$ is equivalent to difference membership in $J_D(f)$. -/
theorem mkMilnor_eq_iff {D : σ → Derivation k A A} {f a b : A} :
    mkMilnor D f a = mkMilnor D f b ↔ a - b ∈ jacobianIdeal D f := Ideal.Quotient.eq

/-- The ring-homomorphism kernel of `mkMilnor D f` is $J_D(f)$. -/
@[simp] theorem ker_mkMilnor (D : σ → Derivation k A A) (f : A) :
    RingHom.ker (mkMilnor D f : A →+* MilnorAlgebra D f) = jacobianIdeal D f := by
  ext; exact mkMilnor_eq_zero_iff

/-- Every partial derivative $D_i f$ vanishes in the Milnor algebra $M_D(f)$. -/
@[simp] theorem mkMilnor_derivation (D : σ → Derivation k A A) (f : A) (i : σ) :
    mkMilnor D f (D i f) = 0 := mkMilnor_eq_zero_iff.mpr (derivation_mem_jacobianIdeal D f i)

/-- Extensionality for $k$-algebra homomorphisms out of `MilnorAlgebra D f`. -/
@[ext] theorem milnorAlgebra_algHom_ext {B : Type*} [Semiring B] [Algebra k B]
    {D : σ → Derivation k A A} {f : A} {φ ψ : MilnorAlgebra D f →ₐ[k] B}
    (h : φ.comp (mkMilnor D f) = ψ.comp (mkMilnor D f)) : φ = ψ :=
  AlgHom.ext fun x ↦ by obtain ⟨a, rfl⟩ := mkMilnor_surjective D f x; exact AlgHom.congr_fun h a

/-- Extensionality for $k$-linear maps out of `MilnorAlgebra D f`. -/
theorem milnorAlgebra_linearMap_ext {M : Type*} [AddCommMonoid M] [Module k M]
    {D : σ → Derivation k A A} {f : A} {φ ψ : MilnorAlgebra D f →ₗ[k] M}
    (h : φ.comp (mkMilnor D f).toLinearMap = ψ.comp (mkMilnor D f).toLinearMap) : φ = ψ :=
  LinearMap.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := mkMilnor_surjective D f x; exact LinearMap.congr_fun h a

/-- Universal property lifting a $k$-algebra map $A \to B$ killing every $D_i f$ to $M_D(f)$. -/
def liftMilnor {B : Type*} [CommRing B] [Algebra k B] (D : σ → Derivation k A A) (f : A)
    (φ : A →ₐ[k] B) (hφ : ∀ i, φ (D i f) = 0) : MilnorAlgebra D f →ₐ[k] B :=
  Ideal.Quotient.liftₐ (jacobianIdeal D f) φ fun _ ha ↦
    (jacobianIdeal_le_iff (I := RingHom.ker φ.toRingHom)).mpr hφ ha

/-- Evaluation of `liftMilnor` on quotient classes `mkMilnor D f a`. -/
@[simp, grind =] theorem liftMilnor_mkMilnor {B : Type*} [CommRing B] [Algebra k B]
    (D : σ → Derivation k A A) (f : A) (φ : A →ₐ[k] B) (hφ : ∀ i, φ (D i f) = 0) (a : A) :
    liftMilnor D f φ hφ (mkMilnor D f a) = φ a := by rfl

/-- Universal property lifting a $k$-linear map $A \to M$ vanishing on $J_D(f)$ to $M_D(f)$. -/
def liftMilnorLinear {M : Type*} [AddCommGroup M] [Module k M] (D : σ → Derivation k A A) (f : A)
    (φ : A →ₗ[k] M) (hφ : ∀ a ∈ jacobianIdeal D f, φ a = 0) : MilnorAlgebra D f →ₗ[k] M :=
  Submodule.liftQ ((jacobianIdeal D f).restrictScalars k) φ hφ

/-- Evaluation of `liftMilnorLinear` on quotient classes `mkMilnor D f a`. -/
@[simp, grind =] theorem liftMilnorLinear_mkMilnor {M : Type*} [AddCommGroup M] [Module k M]
    (D : σ → Derivation k A A) (f : A) (φ : A →ₗ[k] M)
    (hφ : ∀ a ∈ jacobianIdeal D f, φ a = 0) (a : A) :
    liftMilnorLinear D f φ hφ (mkMilnor D f a) = φ a := by rfl

/-- The Tjurina ideal $I^{\mathrm{Tj}}_D(f) = (f) + J_D(f) \subseteq A$ of $f \in A$. -/
def tjurinaIdeal (D : σ → Derivation k A A) (f : A) : Ideal A :=
  Ideal.span {f} ⊔ jacobianIdeal D f

/-- Definitional unfolding of `tjurinaIdeal`. -/
theorem tjurinaIdeal_def (D : σ → Derivation k A A) (f : A) :
    tjurinaIdeal D f = Ideal.span {f} ⊔ jacobianIdeal D f := by rfl

/-- The Jacobian ideal is contained in the Tjurina ideal. -/
theorem jacobianIdeal_le_tjurinaIdeal (D : σ → Derivation k A A) (f : A) :
    jacobianIdeal D f ≤ tjurinaIdeal D f := le_sup_right

/-- The element $f$ belongs to its Tjurina ideal $I^{\mathrm{Tj}}_D(f)$. -/
@[simp] theorem self_mem_tjurinaIdeal (D : σ → Derivation k A A) (f : A) :
    f ∈ tjurinaIdeal D f := Ideal.mem_sup_left (Ideal.subset_span rfl)

/-- Every partial derivative $D_i f$ belongs to the Tjurina ideal $I^{\mathrm{Tj}}_D(f)$. -/
@[simp] theorem derivation_mem_tjurinaIdeal (D : σ → Derivation k A A) (f : A) (i : σ) :
    D i f ∈ tjurinaIdeal D f := Ideal.mem_sup_right (derivation_mem_jacobianIdeal D f i)

/-- Containment of $I^{\mathrm{Tj}}_D(f)$ in an ideal $I$ holds iff $f \in I$ and $D_i f \in I$. -/
@[grind =] theorem tjurinaIdeal_le_iff {D : σ → Derivation k A A} {f : A} {I : Ideal A} :
    tjurinaIdeal D f ≤ I ↔ f ∈ I ∧ ∀ i, D i f ∈ I := by
  rw [tjurinaIdeal, sup_le_iff, Ideal.span_singleton_le_iff_mem, jacobianIdeal_le_iff]

/-- The Tjurina and Jacobian ideals coincide iff $f \in J_D(f)$. -/
theorem tjurinaIdeal_eq_jacobianIdeal_iff {D : σ → Derivation k A A} {f : A} :
    tjurinaIdeal D f = jacobianIdeal D f ↔ f ∈ jacobianIdeal D f := by
  rw [tjurinaIdeal, sup_eq_right, Ideal.span_singleton_le_iff_mem]

/-- The Tjurina algebra $T_D(f) = A / ((f) + J_D(f))$ of $f \in A$. -/
def TjurinaAlgebra (D : σ → Derivation k A A) (f : A) : Type _ := A ⧸ tjurinaIdeal D f

/-- Commutative ring structure on `TjurinaAlgebra D f`. -/
instance instCommRingTjurinaAlgebra (D : σ → Derivation k A A) (f : A) :
    CommRing (TjurinaAlgebra D f) := inferInstanceAs (CommRing (A ⧸ tjurinaIdeal D f))

/-- Base $k$-algebra structure on `TjurinaAlgebra D f`. -/
instance instAlgebraTjurinaAlgebra (D : σ → Derivation k A A) (f : A) :
    Algebra k (TjurinaAlgebra D f) := inferInstanceAs (Algebra k (A ⧸ tjurinaIdeal D f))

/-- Ambient $A$-algebra structure on `TjurinaAlgebra D f`. -/
instance instAlgebraSelfTjurinaAlgebra (D : σ → Derivation k A A) (f : A) :
    Algebra A (TjurinaAlgebra D f) := inferInstanceAs (Algebra A (A ⧸ tjurinaIdeal D f))

/-- Scalar tower `k → A → TjurinaAlgebra D f`. -/
instance instIsScalarTowerTjurinaAlgebra (D : σ → Derivation k A A) (f : A) :
    IsScalarTower k A (TjurinaAlgebra D f) :=
  inferInstanceAs (IsScalarTower k A (A ⧸ tjurinaIdeal D f))

/-- The canonical $k$-algebra quotient map $A \twoheadrightarrow T_D(f)$. -/
def mkTjurina (D : σ → Derivation k A A) (f : A) : A →ₐ[k] TjurinaAlgebra D f :=
  Ideal.Quotient.mkₐ k (tjurinaIdeal D f)

/-- Surjectivity of the quotient map `mkTjurina D f`. -/
theorem mkTjurina_surjective (D : σ → Derivation k A A) (f : A) :
    Function.Surjective (mkTjurina D f) := Ideal.Quotient.mk_surjective

/-- Vanishing of `mkTjurina D f a` is equivalent to membership in $I^{\mathrm{Tj}}_D(f)$. -/
@[simp, grind =] theorem mkTjurina_eq_zero_iff {D : σ → Derivation k A A} {f a : A} :
    mkTjurina D f a = 0 ↔ a ∈ tjurinaIdeal D f := Ideal.Quotient.eq_zero_iff_mem

/-- The ring-homomorphism kernel of `mkTjurina D f` is $I^{\mathrm{Tj}}_D(f)$. -/
@[simp] theorem ker_mkTjurina (D : σ → Derivation k A A) (f : A) :
    RingHom.ker (mkTjurina D f : A →+* TjurinaAlgebra D f) = tjurinaIdeal D f := by
  ext; exact mkTjurina_eq_zero_iff

/-- The element $f$ vanishes in its Tjurina algebra $T_D(f)$. -/
@[simp, grind =] theorem mkTjurina_self (D : σ → Derivation k A A) (f : A) :
    mkTjurina D f f = 0 := mkTjurina_eq_zero_iff.mpr (self_mem_tjurinaIdeal D f)

/-- Every partial derivative $D_i f$ vanishes in the Tjurina algebra $T_D(f)$. -/
@[simp] theorem mkTjurina_derivation (D : σ → Derivation k A A) (f : A) (i : σ) :
    mkTjurina D f (D i f) = 0 := mkTjurina_eq_zero_iff.mpr (derivation_mem_tjurinaIdeal D f i)

/-- Extensionality for $k$-algebra homomorphisms out of `TjurinaAlgebra D f`. -/
@[ext] theorem tjurinaAlgebra_algHom_ext {B : Type*} [Semiring B] [Algebra k B]
    {D : σ → Derivation k A A} {f : A} {φ ψ : TjurinaAlgebra D f →ₐ[k] B}
    (h : φ.comp (mkTjurina D f) = ψ.comp (mkTjurina D f)) : φ = ψ :=
  AlgHom.ext fun x ↦ by obtain ⟨a, rfl⟩ := mkTjurina_surjective D f x; exact AlgHom.congr_fun h a

/-- The canonical surjective $k$-algebra projection $M_D(f) \twoheadrightarrow T_D(f)$. -/
def milnorToTjurina (D : σ → Derivation k A A) (f : A) :
    MilnorAlgebra D f →ₐ[k] TjurinaAlgebra D f :=
  liftMilnor D f (mkTjurina D f) (mkTjurina_derivation D f)

/-- Action of `milnorToTjurina` on quotient classes `mkMilnor D f a`. -/
@[simp, grind =] theorem milnorToTjurina_mkMilnor (D : σ → Derivation k A A) (f a : A) :
    milnorToTjurina D f (mkMilnor D f a) = mkTjurina D f a := by rfl

/-- Surjectivity of the canonical projection `milnorToTjurina D f`. -/
theorem milnorToTjurina_surjective (D : σ → Derivation k A A) (f : A) :
    Function.Surjective (milnorToTjurina D f) := fun y ↦ by
  obtain ⟨a, rfl⟩ := mkTjurina_surjective D f y; exact ⟨mkMilnor D f a, by rfl⟩

/-- Under a generalized Euler relation $\sum_{i \in s} c_i D_i f = u f$ with $u \in A^\times$, the
element $f$ lies in its Jacobian ideal $J_D(f)$. -/
theorem mem_jacobianIdeal_of_euler {D : σ → Derivation k A A} {f u : A} {s : Finset σ}
    {c : σ → A} (hu : IsUnit u) (heuler : ∑ i ∈ s, c i * D i f = u * f) :
    f ∈ jacobianIdeal D f := by
  obtain ⟨u₀, rfl⟩ := hu
  have hmem : ∑ i ∈ s, (↑u₀⁻¹ * c i) * D i f ∈ jacobianIdeal D f :=
    Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (derivation_mem_jacobianIdeal D f i)
  have hf : f = ∑ i ∈ s, (↑u₀⁻¹ * c i) * D i f := by
    calc f = ↑u₀⁻¹ * (↑u₀ * f) := by simp [← mul_assoc]
      _ = ↑u₀⁻¹ * ∑ i ∈ s, c i * D i f := by rw [heuler]
      _ = ∑ i ∈ s, (↑u₀⁻¹ * c i) * D i f := by simp [Finset.mul_sum, mul_assoc]
  exact Set.mem_of_eq_of_mem hf hmem

/-- Under a generalized Euler relation, the Tjurina and Jacobian ideals coincide. -/
theorem tjurinaIdeal_eq_jacobianIdeal_of_euler {D : σ → Derivation k A A} {f u : A} {s : Finset σ}
    {c : σ → A} (hu : IsUnit u) (heuler : ∑ i ∈ s, c i * D i f = u * f) :
    tjurinaIdeal D f = jacobianIdeal D f :=
  tjurinaIdeal_eq_jacobianIdeal_iff.mpr (mem_jacobianIdeal_of_euler hu heuler)

/-- Under a generalized Euler relation, `milnorToTjurina D f` is bijective. -/
theorem bijective_milnorToTjurina_of_euler {D : σ → Derivation k A A} {f u : A} {s : Finset σ}
    {c : σ → A} (hu : IsUnit u) (heuler : ∑ i ∈ s, c i * D i f = u * f) :
    Function.Bijective (milnorToTjurina D f) := by
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, milnorToTjurina_surjective D f⟩
  ext x; obtain ⟨a, rfl⟩ := mkMilnor_surjective D f x
  change milnorToTjurina D f (mkMilnor D f a) = 0 ↔ mkMilnor D f a = 0
  rw [milnorToTjurina_mkMilnor, mkTjurina_eq_zero_iff, mkMilnor_eq_zero_iff,
    tjurinaIdeal_eq_jacobianIdeal_of_euler hu heuler]

/-- The canonical $k$-algebra isomorphism $M_D(f) \simeq_k T_D(f)$ induced by a generalized Euler
relation $\sum_{i \in s} c_i D_i f = u f$ with $u \in A^\times$. -/
noncomputable def milnorEquivTjurinaOfEuler {D : σ → Derivation k A A} {f u : A} {s : Finset σ}
    {c : σ → A} (hu : IsUnit u) (heuler : ∑ i ∈ s, c i * D i f = u * f) :
    MilnorAlgebra D f ≃ₐ[k] TjurinaAlgebra D f :=
  AlgEquiv.ofBijective (milnorToTjurina D f) (bijective_milnorToTjurina_of_euler hu heuler)

/-- Forward action of `milnorEquivTjurinaOfEuler` equals `milnorToTjurina`. -/
@[simp] theorem milnorEquivTjurinaOfEuler_apply {D : σ → Derivation k A A} {f u : A}
    {s : Finset σ} {c : σ → A} (hu : IsUnit u) (heuler : ∑ i ∈ s, c i * D i f = u * f)
    (x : MilnorAlgebra D f) :
    milnorEquivTjurinaOfEuler hu heuler x = milnorToTjurina D f x := by rfl

/-- Inverse action of `milnorEquivTjurinaOfEuler` on Tjurina quotient classes. -/
@[simp] theorem milnorEquivTjurinaOfEuler_symm_mkTjurina {D : σ → Derivation k A A} {f u : A}
    {s : Finset σ} {c : σ → A} (hu : IsUnit u) (heuler : ∑ i ∈ s, c i * D i f = u * f) (a : A) :
    (milnorEquivTjurinaOfEuler hu heuler).symm (mkTjurina D f a) = mkMilnor D f a :=
  (milnorEquivTjurinaOfEuler hu heuler).injective (by simp)
end CommRing

section Field
variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]
/-- The Milnor number $\mu_D(f) = \mathrm{length}_k\, M_D(f) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def milnorNumber (D : σ → Derivation k A A) (f : A) : ℕ∞ :=
  Module.length k (MilnorAlgebra D f)

/-- Definitional unfolding of `milnorNumber` as $k$-module length. -/
theorem milnorNumber_def (D : σ → Derivation k A A) (f : A) :
    milnorNumber D f = Module.length k (MilnorAlgebra D f) := by rfl

/-- The Tjurina number $\tau_D(f) = \mathrm{length}_k\, T_D(f) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def tjurinaNumber (D : σ → Derivation k A A) (f : A) : ℕ∞ :=
  Module.length k (TjurinaAlgebra D f)

/-- Definitional unfolding of `tjurinaNumber` as $k$-module length. -/
theorem tjurinaNumber_def (D : σ → Derivation k A A) (f : A) :
    tjurinaNumber D f = Module.length k (TjurinaAlgebra D f) := by rfl

/-- Predicate asserting that $f \in A$ has finite Milnor number $\mu_D(f) < \infty$. -/
def HasFiniteMilnorNumber (D : σ → Derivation k A A) (f : A) : Prop := milnorNumber D f < ⊤

/-- Definitional unfolding of `HasFiniteMilnorNumber`. -/
theorem hasFiniteMilnorNumber_def (D : σ → Derivation k A A) (f : A) :
    HasFiniteMilnorNumber D f ↔ milnorNumber D f < ⊤ := by rfl

/-- Over a field $k$, $\mu_D(f) < \infty$ iff $M_D(f)$ is finite-dimensional over $k$. -/
theorem milnorNumber_lt_top_iff (D : σ → Derivation k A A) (f : A) :
    milnorNumber D f < ⊤ ↔ Module.Finite k (MilnorAlgebra D f) := by
  rw [milnorNumber, lt_top_iff_ne_top, Module.length_ne_top_iff,
    isFiniteLength_iff_isNoetherian_isArtinian]
  refine ⟨fun h ↦ ?_, fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
  have := h.1; infer_instance

/-- Over a field $k$, `HasFiniteMilnorNumber D f` iff $M_D(f)$ is finite-dimensional over $k$. -/
@[grind =] theorem hasFiniteMilnorNumber_iff_finite (D : σ → Derivation k A A) (f : A) :
    HasFiniteMilnorNumber D f ↔ Module.Finite k (MilnorAlgebra D f) :=
  milnorNumber_lt_top_iff D f

/-- The Tjurina number never exceeds the Milnor number in $\mathbb{N} \cup \{\infty\}$. -/
theorem tjurinaNumber_le_milnorNumber (D : σ → Derivation k A A) (f : A) :
    tjurinaNumber D f ≤ milnorNumber D f :=
  Module.length_le_of_surjective (milnorToTjurina D f).toLinearMap (milnorToTjurina_surjective D f)

/-- Under a generalized Euler relation, $\tau_D(f) = \mu_D(f)$ in $\mathbb{N} \cup \{\infty\}$. -/
theorem tjurinaNumber_eq_milnorNumber_of_euler {D : σ → Derivation k A A} {f u : A} {s : Finset σ}
    {c : σ → A} (hu : IsUnit u) (heuler : ∑ i ∈ s, c i * D i f = u * f) :
    tjurinaNumber D f = milnorNumber D f :=
  (milnorEquivTjurinaOfEuler hu heuler).toLinearEquiv.symm.length_eq
end Field

section LocalNakayama
variable {k A σ : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [Module.Finite k (IsLocalRing.ResidueField A)]
private lemma length_over_base_lt_top_iff (D : σ → Derivation k A A) (f : A) :
    milnorNumber D f < ⊤ ↔ Module.length A (MilnorAlgebra D f) < ⊤ := by
  have : IsLocalHom (algebraMap k A) := ⟨fun a ha ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, map_zero] at ha; exact not_isUnit_zero ha⟩
  have hlen := IsLocalRing.length_restrictScalars k A (MilnorAlgebra D f)
  have hres_eq : Module.length (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField A) =
      Module.length k (IsLocalRing.ResidueField A) :=
    (Module.length_eq_of_surjective (IsLocalRing.residue_surjective (R := k))).symm
  have hres_pos : 0 < Module.length k (IsLocalRing.ResidueField A) := Module.length_pos
  have hres_top : Module.length k (IsLocalRing.ResidueField A) < ⊤ := by
    rw [lt_top_iff_ne_top, Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
    exact ⟨inferInstance, inferInstance⟩
  rw [milnorNumber, hlen, hres_eq]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ lt_top_iff_ne_top.mpr (WithTop.mul_ne_top hlt.ne hres_top.ne)⟩
  by_contra htop
  rw [not_lt_top_iff] at htop; rw [htop, ENat.top_mul hres_pos.ne'] at hlt
  exact lt_irrefl ⊤ hlt
variable [IsNoetherianRing A]
/-- **Nakayama finiteness criterion (ideal power form)**: over a Noetherian local $k$-algebra
$(A, \mathfrak{m})$ with $\dim_k(A/\mathfrak{m}) < \infty$, $\mu_D(f) < \infty$ if and only if
$\mathfrak{m}^N \subseteq J_D(f)$ for some $N \ge 1$. -/
theorem milnorNumber_lt_top_iff_exists_maximalIdeal_pow_le (D : σ → Derivation k A A) (f : A) :
    milnorNumber D f < ⊤ ↔ ∃ N ≥ 1, IsLocalRing.maximalIdeal A ^ N ≤ jacobianIdeal D f := by
  rw [length_over_base_lt_top_iff]
  refine ⟨fun hlt ↦ ?_, fun ⟨N, _, hN⟩ ↦ lt_of_le_of_lt (TauCeti.length_quotient_anti hN)
    (Module.length_ne_top_iff.mpr (TauCeti.isFiniteLength_quotient_maximalIdeal_pow N)).lt_top⟩
  have : IsArtinian A (A ⧸ jacobianIdeal D f) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hlt.ne)).2
  let W : ℕ →o (Submodule A (A ⧸ jacobianIdeal D f))ᵒᵈ :=
    ⟨fun r ↦ OrderDual.toDual (Submodule.map (jacobianIdeal D f).mkQ
      (IsLocalRing.maximalIdeal A ^ (r + 1))), fun a b hab ↦
        Submodule.map_mono (Ideal.pow_le_pow_right (Nat.add_le_add_right hab 1))⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes W
  refine ⟨n + 1, Nat.le_add_left 1 n, ?_⟩
  have heq : Submodule.map (jacobianIdeal D f).mkQ (IsLocalRing.maximalIdeal A ^ (n + 1)) ≤
      IsLocalRing.maximalIdeal A •
        Submodule.map (jacobianIdeal D f).mkQ (IsLocalRing.maximalIdeal A ^ (n + 1)) := by
    have hmap : Submodule.map (jacobianIdeal D f).mkQ (IsLocalRing.maximalIdeal A ^ (n + 1)) =
        Submodule.map (jacobianIdeal D f).mkQ (IsLocalRing.maximalIdeal A ^ (n + 2)) :=
      hn (n + 1) (Nat.le_succ n)
    intro y hy; rw [hmap] at hy; obtain ⟨x, hx, rfl⟩ := hy; rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
    · have hsmul : (jacobianIdeal D f).mkQ (a * b) = a • (jacobianIdeal D f).mkQ b := by
        rw [← smul_eq_mul, LinearMap.map_smul]
      rw [hsmul]; exact Submodule.smul_mem_smul ha ⟨b, hb, rfl⟩
    · rw [map_add]; exact add_mem hu hv
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal A) _
    (IsNoetherian.noetherian _) heq
    (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal A))
  intro x hx
  have hx0 : (jacobianIdeal D f).mkQ x = 0 := by
    rw [← Submodule.mem_bot (R := A), ← hbot]; exact ⟨x, hx, rfl⟩
  exact (Submodule.ker_mkQ (jacobianIdeal D f)) ▸ LinearMap.mem_ker.mpr hx0

/-- **Nakayama finiteness criterion (radical containment form)**: over a Noetherian local
$k$-algebra $(A, \mathfrak{m})$ over a field $k$ with $\dim_k(A/\mathfrak{m}) < \infty$,
$\mu_D(f) < \infty$ if and only if $\mathfrak{m} \subseteq \sqrt{J_D(f)}$. -/
theorem milnorNumber_lt_top_iff_maximalIdeal_le_radical (D : σ → Derivation k A A) (f : A) :
    milnorNumber D f < ⊤ ↔ IsLocalRing.maximalIdeal A ≤ (jacobianIdeal D f).radical := by
  rw [milnorNumber_lt_top_iff_exists_maximalIdeal_pow_le]
  refine ⟨fun ⟨N, _, hN⟩ x hx ↦ ⟨N, hN (Ideal.pow_mem_pow hx N)⟩, fun hrad ↦ ?_⟩
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  exact ⟨max m 1, le_max_right m 1, (Ideal.pow_le_pow_right (le_max_left m 1)).trans hm⟩

/-- Over a Noetherian local $k$-algebra $(A, \mathfrak{m})$ over a field $k$ with
$\dim_k(A/\mathfrak{m}) < \infty$, when $J_D(f) \subseteq \mathfrak{m}$ we have
$\mu_D(f) < \infty$ iff $\sqrt{J_D(f)} = \mathfrak{m}$. -/
theorem milnorNumber_lt_top_iff_radical_eq_maximalIdeal {D : σ → Derivation k A A} {f : A}
    (hJ : jacobianIdeal D f ≤ IsLocalRing.maximalIdeal A) :
    milnorNumber D f < ⊤ ↔ (jacobianIdeal D f).radical = IsLocalRing.maximalIdeal A := by
  rw [milnorNumber_lt_top_iff_maximalIdeal_le_radical]
  refine ⟨fun h ↦ le_antisymm ?_ h, fun h ↦ h.ge⟩
  exact (Ideal.radical_mono hJ).trans (IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical.le

/-- Over a Noetherian local $k$-algebra $(A, \mathfrak{m})$ over a field $k$ with
$\dim_k(A/\mathfrak{m}) < \infty$, when $f \in \mathfrak{m}^2$ we have $\mu_D(f) < \infty$ iff
$\sqrt{J_D(f)} = \mathfrak{m}$. -/
theorem milnorNumber_lt_top_iff_radical_eq_maximalIdeal_of_mem_sq {D : σ → Derivation k A A}
    {f : A} (hf : f ∈ IsLocalRing.maximalIdeal A ^ 2) :
    milnorNumber D f < ⊤ ↔ (jacobianIdeal D f).radical = IsLocalRing.maximalIdeal A :=
  milnorNumber_lt_top_iff_radical_eq_maximalIdeal (jacobianIdeal_le_of_mem_sq D hf)
end LocalNakayama
end RingTheory

section SharedHelpers
private noncomputable def boxExp {σ : Type*} [Finite σ] {b : σ → ℕ}
    (m : ∀ i : σ, Fin (b i)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (m i : ℕ)

private lemma boxExp_apply {σ : Type*} [Finite σ] {b : σ → ℕ}
    (m : ∀ i : σ, Fin (b i)) (i : σ) : boxExp m i = m i := by simp [boxExp]

private lemma boxExp_injective {σ : Type*} [Finite σ] {b : σ → ℕ} :
    Function.Injective (boxExp (σ := σ) (b := b)) :=
  fun m₁ m₂ h ↦ funext fun i ↦ Fin.ext (by simpa [boxExp_apply] using DFunLike.congr_fun h i)

private lemma euler_sum_pow {k A σ : Type*} [Fintype σ] [Field k] [CommRing A] [Algebra k A]
    (x : σ → A) (a : σ → ℕ) (ha₁ : ∀ i, 1 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0)
    (D : σ → Derivation k A A) (hD : ∀ i, D i (∑ j : σ, x j ^ a j) =
      algebraMap k A (a i : k) * x i ^ (a i - 1)) :
    ∑ i : σ, (algebraMap k A (a i : k)⁻¹ * x i) * D i (∑ j : σ, x j ^ a j) =
      1 * ∑ j : σ, x j ^ a j := by
  rw [one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hD i, mul_assoc, ← mul_assoc (x i), mul_comm (x i) (algebraMap k A (a i : k)),
    mul_assoc (algebraMap k A (a i : k)), ← mul_assoc, ← map_mul, inv_mul_cancel₀ (ha₀ i),
    map_one, one_mul, ← pow_succ', Nat.sub_add_cancel (ha₁ i)]

private lemma span_algebraMap_mul_eq_span {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]
    (c : σ → k) (hc : ∀ i, c i ≠ 0) (x : σ → A) :
    Ideal.span (Set.range fun i ↦ algebraMap k A (c i) * x i) = Ideal.span (Set.range x) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have hmem : algebraMap k A (c i) * x i ∈
        Ideal.span (Set.range fun j ↦ algebraMap k A (c j) * x j) :=
      Ideal.subset_span (Set.mem_range_self i)
    have hmul := Ideal.mul_mem_left _ (algebraMap k A (c i)⁻¹) hmem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc i), map_one, one_mul] at hmul

private noncomputable def basisMilnorOfSection {k A σ ι : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [Fintype ι] (D : σ → Derivation k A A) (f : A) (c : A → ι → k) (v : ι → A)
    (hc_add : ∀ x y m, c (x + y) m = c x m + c y m)
    (hc_smul : ∀ (r : k) x m, c (r • x) m = r * c x m)
    (hc_ker : ∀ x ∈ RingTheory.jacobianIdeal D f, ∀ m, c x m = 0)
    (hcv_same : ∀ m, c (v m) m = 1) (hcv_ne : ∀ m m', m ≠ m' → c (v m) m' = 0)
    (hspan : ∀ x, x - ∑ m : ι, c x m • v m ∈ RingTheory.jacobianIdeal D f) :
    Module.Basis ι k (RingTheory.MilnorAlgebra D f) := by
  classical
  let proj : A →ₗ[k] (ι →₀ k) :=
    { toFun := fun x ↦ Finsupp.equivFunOnFinite.symm (c x)
      map_add' := fun x y ↦ by ext m; simp [Finsupp.equivFunOnFinite, hc_add]
      map_smul' := fun r x ↦ by ext m; simp [Finsupp.equivFunOnFinite, hc_smul] }
  let desc : RingTheory.MilnorAlgebra D f →ₗ[k] (ι →₀ k) :=
    RingTheory.liftMilnorLinear D f proj fun x hx ↦ by
      ext m; simp [proj, Finsupp.equivFunOnFinite, hc_ker x hx m]
  let inv : (ι →₀ k) →ₗ[k] RingTheory.MilnorAlgebra D f :=
    Finsupp.lsum k fun m ↦ LinearMap.toSpanSingleton k _ (RingTheory.mkMilnor D f (v m))
  refine Module.Basis.ofRepr (LinearEquiv.ofLinearMap desc inv (LinearMap.ext fun p ↦ ?_) ?_)
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single m r =>
      ext m'
      have hlhs : desc (inv (Finsupp.single m r)) = r • proj (v m) := by
        simp only [inv, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, map_smul, desc,
          RingTheory.liftMilnorLinear_mkMilnor]
      rw [hlhs, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      change r * (Finsupp.equivFunOnFinite.symm (c (v m))) m' = (Finsupp.single m r) m'
      simp only [Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk, Finsupp.single_apply]
      by_cases hm : m = m'
      · subst hm; simp [hcv_same]
      · simp [hcv_ne m m' hm, hm]
  · refine RingTheory.milnorAlgebra_linearMap_ext (LinearMap.ext fun x ↦ ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.id_coe, id_eq, desc, RingTheory.liftMilnorLinear_mkMilnor]
    have hsub : inv (proj x) = RingTheory.mkMilnor D f (∑ m : ι, c x m • v m) := by
      simp [inv, Finsupp.lsum, Finsupp.sum_fintype, map_sum, map_smul, proj,
        Finsupp.equivFunOnFinite]
    rw [hsub, eq_comm, RingTheory.mkMilnor_eq_iff]; exact hspan x

private lemma basisMilnorOfSection_apply {k A σ ι : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [Fintype ι] {D : σ → Derivation k A A} {f : A} {c : A → ι → k} {v : ι → A}
    {hc_add : ∀ x y m, c (x + y) m = c x m + c y m}
    {hc_smul : ∀ (r : k) x m, c (r • x) m = r * c x m}
    {hc_ker : ∀ x ∈ RingTheory.jacobianIdeal D f, ∀ m, c x m = 0}
    {hcv_same : ∀ m, c (v m) m = 1} {hcv_ne : ∀ m m', m ≠ m' → c (v m) m' = 0}
    {hspan : ∀ x, x - ∑ m : ι, c x m • v m ∈ RingTheory.jacobianIdeal D f} (m : ι) :
    basisMilnorOfSection D f c v hc_add hc_smul hc_ker hcv_same hcv_ne hspan m =
      RingTheory.mkMilnor D f (v m) := by
  classical simp [basisMilnorOfSection]

private lemma length_eq_prod_of_basis {k M σ : Type*} [Field k] [AddCommGroup M] [Module k M]
    [Fintype σ] {d : σ → ℕ} (b : Module.Basis (∀ i : σ, Fin (d i)) k M) :
    Module.length k M = ∏ i : σ, ((d i : ℕ) : ℕ∞) := by
  classical
  rw [b.repr.length_eq, Module.length_finsupp, Module.length_eq_one, mul_one,
    ENat.card_eq_coe_fintype_card, Fintype.card_pi]; simp [Nat.cast_prod]
end SharedHelpers

namespace MvPolynomial
section CommRing
variable {k σ : Type*} [CommRing k]
/-- Coordinate Jacobian ideal $J_f$ in $k[z_i]$. -/
noncomputable abbrev jacobianIdeal (f : MvPolynomial σ k) : Ideal (MvPolynomial σ k) :=
  RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) f

/-- Polynomial Milnor algebra $M_{\mathrm{poly}}(f) = k[z_i] / J_f$. -/
abbrev MilnorAlgebra (f : MvPolynomial σ k) : Type _ :=
  RingTheory.MilnorAlgebra (MvPolynomial.pderiv (R := k)) f

/-- Canonical quotient map $k[z_i] \twoheadrightarrow M_{\mathrm{poly}}(f)$. -/
noncomputable abbrev mkMilnor (f : MvPolynomial σ k) : MvPolynomial σ k →ₐ[k] MilnorAlgebra f :=
  RingTheory.mkMilnor (MvPolynomial.pderiv (R := k)) f

/-- Coordinate Tjurina ideal $(f) + J_f$ in $k[z_i]$. -/
noncomputable abbrev tjurinaIdeal (f : MvPolynomial σ k) : Ideal (MvPolynomial σ k) :=
  RingTheory.tjurinaIdeal (MvPolynomial.pderiv (R := k)) f

/-- Polynomial Tjurina algebra $T_{\mathrm{poly}}(f) = k[z_i] / ((f) + J_f)$. -/
abbrev TjurinaAlgebra (f : MvPolynomial σ k) : Type _ :=
  RingTheory.TjurinaAlgebra (MvPolynomial.pderiv (R := k)) f

/-- Canonical quotient map $k[z_i] \twoheadrightarrow T_{\mathrm{poly}}(f)$. -/
noncomputable abbrev mkTjurina (f : MvPolynomial σ k) : MvPolynomial σ k →ₐ[k] TjurinaAlgebra f :=
  RingTheory.mkTjurina (MvPolynomial.pderiv (R := k)) f

/-- Canonical surjection $M_{\mathrm{poly}}(f) \twoheadrightarrow T_{\mathrm{poly}}(f)$. -/
noncomputable abbrev milnorToTjurina (f : MvPolynomial σ k) :
    MilnorAlgebra f →ₐ[k] TjurinaAlgebra f :=
  RingTheory.milnorToTjurina (MvPolynomial.pderiv (R := k)) f

/-- If $f \in k[z_i]$ is weighted homogeneous of weight $d \in k^\times$, then $f \in J_f$. -/
theorem mem_jacobianIdeal_of_isWeightedHomogeneous [Finite σ] {w : σ → ℕ} {d : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d) (hd : IsUnit (d : k)) :
    f ∈ jacobianIdeal f := by
  cases nonempty_fintype σ
  have heuler : ∑ i ∈ (Finset.univ : Finset σ),
      ((w i : MvPolynomial σ k) * X i) * pderiv i f = C (d : k) * f := by
    simpa [nsmul_eq_mul, mul_assoc] using hf.sum_weight_X_mul_pderiv
  exact RingTheory.mem_jacobianIdeal_of_euler (hd.map C) heuler

/-- Weighted-homogeneous polynomials of degree $d \in k^\times$ have canonically isomorphic Milnor
and Tjurina algebras. -/
noncomputable def milnorEquivTjurinaOfWeightedHomogeneous [Finite σ] {w : σ → ℕ} {d : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d) (hd : IsUnit (d : k)) :
    MilnorAlgebra f ≃ₐ[k] TjurinaAlgebra f := by
  let := Fintype.ofFinite σ
  exact RingTheory.milnorEquivTjurinaOfEuler (s := Finset.univ)
    (c := fun i ↦ (w i : MvPolynomial σ k) * X i) (hd.map C)
    (by simpa [nsmul_eq_mul, mul_assoc] using hf.sum_weight_X_mul_pderiv)

/-- Forward action of `milnorEquivTjurinaOfWeightedHomogeneous` equals `milnorToTjurina`. -/
@[simp] theorem milnorEquivTjurinaOfWeightedHomogeneous_apply [Finite σ] {w : σ → ℕ} {d : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d) (hd : IsUnit (d : k))
    (x : MilnorAlgebra f) :
    milnorEquivTjurinaOfWeightedHomogeneous hf hd x = milnorToTjurina f x := by rfl
end CommRing

section Field
variable {k σ : Type*} [Field k]
/-- The polynomial Milnor number $\mu_{\mathrm{poly}}(f) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable abbrev milnorNumber (f : MvPolynomial σ k) : ℕ∞ :=
  RingTheory.milnorNumber (MvPolynomial.pderiv (R := k)) f

/-- Definitional unfolding of `MvPolynomial.milnorNumber` as $k$-module length. -/
theorem milnorNumber_def (f : MvPolynomial σ k) :
    milnorNumber f = Module.length k (MilnorAlgebra f) := by rfl

/-- The polynomial Tjurina number $\tau_{\mathrm{poly}}(f) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable abbrev tjurinaNumber (f : MvPolynomial σ k) : ℕ∞ :=
  RingTheory.tjurinaNumber (MvPolynomial.pderiv (R := k)) f

/-- Definitional unfolding of `MvPolynomial.tjurinaNumber` as $k$-module length. -/
theorem tjurinaNumber_def (f : MvPolynomial σ k) :
    tjurinaNumber f = Module.length k (TjurinaAlgebra f) := by rfl

/-- Predicate asserting $\mu_{\mathrm{poly}}(f) < \infty$. -/
abbrev HasFiniteMilnorNumber (f : MvPolynomial σ k) : Prop :=
  RingTheory.HasFiniteMilnorNumber (MvPolynomial.pderiv (R := k)) f

/-- Definitional unfolding of `MvPolynomial.HasFiniteMilnorNumber`. -/
theorem hasFiniteMilnorNumber_def (f : MvPolynomial σ k) :
    HasFiniteMilnorNumber f ↔ milnorNumber f < ⊤ := by rfl

/-- If $(X_i : i \in \sigma)^N \subseteq J_P$ ($N \ge 1$) in $k[X_i]$, then $0$ is the unique
common zero of $(\partial_{X_i} P)_{i \in \sigma}$ in $k^\sigma$. -/
theorem eq_zero_of_pow_span_X_le_jacobianIdeal {P : MvPolynomial σ k} {N : ℕ} (hN : 1 ≤ N)
    (hpow : Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ^ N ≤ jacobianIdeal P)
    {v : σ → k} (hv : ∀ j, eval v (pderiv j P) = 0) : v = 0 := by
  have hker : jacobianIdeal P ≤ RingHom.ker (eval v) := RingTheory.jacobianIdeal_le_iff.mpr hv
  funext i
  have hXi_mem : (X i : MvPolynomial σ k) ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ k)) :=
    Ideal.subset_span (Set.mem_range_self i)
  have hvN : v i ^ N = 0 := by
    simpa [map_pow, eval_X] using hker (hpow (Ideal.pow_mem_pow hXi_mem N))
  exact (pow_eq_zero_iff (by omega : N ≠ 0)).mp hvN

/-- For weighted-homogeneous $f$ of degree $d$ with $(d : k) \ne 0$,
$\tau_{\mathrm{poly}}(f) = \mu_{\mathrm{poly}}(f)$. -/
theorem tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous [Finite σ] {w : σ → ℕ} {d : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d) (hd : (d : k) ≠ 0) :
    tjurinaNumber f = milnorNumber f :=
  (milnorEquivTjurinaOfWeightedHomogeneous hf
    (isUnit_iff_ne_zero.mpr hd)).toLinearEquiv.symm.length_eq
end Field

section BrieskornPham
/-- The Brieskorn--Pham polynomial $\sum_{i \in \sigma} X_i^{a_i} \in k[X_i : i \in \sigma]$. -/
noncomputable def brieskornPham {σ k : Type*} [Fintype σ] [CommSemiring k] (a : σ → ℕ) :
    MvPolynomial σ k := ∑ i : σ, X i ^ a i

/-- Definitional unfolding of `MvPolynomial.brieskornPham`. -/
theorem brieskornPham_def {σ k : Type*} [Fintype σ] [CommSemiring k] (a : σ → ℕ) :
    brieskornPham a = ∑ i : σ, (X i : MvPolynomial σ k) ^ a i := by rfl

/-- Partial derivative of a Brieskorn--Pham polynomial. -/
@[simp] theorem pderiv_brieskornPham {σ k : Type*} [Fintype σ] [CommSemiring k]
    (a : σ → ℕ) (i : σ) :
    pderiv i (brieskornPham a : MvPolynomial σ k) = C (a i : k) * X i ^ (a i - 1) := by
  classical
  rw [brieskornPham, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one, C_eq_natCast]
  · intro j _ hji; rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- For $f = \sum_{i \in \sigma} X_i^{a_i} \in k[X_i]$ with $(a_i : k) \ne 0$, the Jacobian ideal
$J_f$ equals $(X_i^{a_i - 1} : i \in \sigma)$. -/
theorem jacobianIdeal_brieskornPham {σ k : Type*} [Fintype σ] [Field k] {a : σ → ℕ}
    (ha₀ : ∀ i, (a i : k) ≠ 0) :
    jacobianIdeal (brieskornPham a : MvPolynomial σ k) =
      Ideal.span (Set.range fun i : σ ↦ (X i : MvPolynomial σ k) ^ (a i - 1)) := by
  rw [jacobianIdeal, RingTheory.jacobianIdeal_def]
  have hrng : (fun i : σ ↦ pderiv i (brieskornPham a : MvPolynomial σ k)) =
      fun i : σ ↦ algebraMap k (MvPolynomial σ k) (a i : k) * X i ^ (a i - 1) := by
    funext i; rw [pderiv_brieskornPham, algebraMap_eq]
  rw [hrng]; exact span_algebraMap_mul_eq_span (fun i ↦ (a i : k)) ha₀ _

private lemma brieskornPham_euler {σ k : Type*} [Fintype σ] [Field k] {a : σ → ℕ}
    (ha₁ : ∀ i, 1 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    ∑ i : σ, (algebraMap k (MvPolynomial σ k) (a i : k)⁻¹ * X i) *
      pderiv i (brieskornPham a : MvPolynomial σ k) = 1 * brieskornPham a :=
  euler_sum_pow X a ha₁ ha₀ _ fun i ↦ by
    rw [← brieskornPham_def, pderiv_brieskornPham, algebraMap_eq]

private lemma prod_X_pow_eq_monomial_boxExp {σ k : Type*} [Fintype σ] [CommSemiring k]
    {b : σ → ℕ} (m : ∀ i : σ, Fin (b i)) :
    (∏ i : σ, (X i : MvPolynomial σ k) ^ (m i : ℕ)) = monomial (boxExp m) 1 := by
  classical
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero (X i))]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [boxExp_apply]

private lemma mem_span_X_pow_iff {σ k : Type*} [CommRing k] {b : σ → ℕ} {P : MvPolynomial σ k} :
    P ∈ Ideal.span (Set.range fun i : σ ↦ (X i : MvPolynomial σ k) ^ b i) ↔
      ∀ d : σ →₀ ℕ, (∀ i, d i < b i) → P.coeff d = 0 := by
  classical
  let J : Ideal (MvPolynomial σ k) :=
    { carrier := {Q | ∀ d : σ →₀ ℕ, (∀ i, d i < b i) → Q.coeff d = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun {p q} hp hq d hd ↦ by simp [hp d hd, hq d hd]
      smul_mem' := fun c {q} hq d hd ↦ by
        rw [smul_eq_mul, coeff_mul]
        exact Finset.sum_eq_zero fun x hx ↦ by
          rw [hq x.2 (fun i ↦ lt_of_le_of_lt
            (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_left _ _) (hd i)), mul_zero] }
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · have hle : Ideal.span (Set.range fun i : σ ↦ (X i : MvPolynomial σ k) ^ b i) ≤ J := by
      rw [Ideal.span_le, Set.range_subset_iff]
      intro i d hd; rw [X_pow_eq_monomial, coeff_monomial]
      exact ite_eq_right_iff.mpr fun heq ↦
        absurd (by simpa using DFunLike.congr_fun heq i) (hd i).ne'
    exact hle hP
  · rw [P.as_sum]; refine Ideal.sum_mem _ fun d hd ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i, b i ≤ d i := by
      by_contra! hall; exact mem_support_iff.mp hd (hP d hall)
    have hle : Finsupp.single i (b i) ≤ d := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hi
      · simp [Ne.symm hji]
    rw [show monomial d (P.coeff d) = monomial (d - Finsupp.single i (b i)) (P.coeff d) * X i ^ b i
      by rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The canonical monomial box $k$-basis of $M_{\mathrm{poly}}(\sum_i X_i^{a_i})$. -/
noncomputable def brieskornPhamMilnorBasis {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₀ : ∀ i, (a i : k) ≠ 0) :
    Module.Basis (∀ i : σ, Fin (a i - 1)) k
      (MilnorAlgebra (brieskornPham a : MvPolynomial σ k)) := by
  classical
  have hJ := jacobianIdeal_brieskornPham (σ := σ) (k := k) (a := a) ha₀
  refine basisMilnorOfSection (MvPolynomial.pderiv (R := k))
    (brieskornPham a : MvPolynomial σ k) (fun P m ↦ P.coeff (boxExp m))
    (fun m ↦ ∏ i : σ, X i ^ (m i : ℕ))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun P hP m ↦ ?_)
    (fun m ↦ by simp [prod_X_pow_eq_monomial_boxExp])
    (fun m m' hne ↦ by
      rw [prod_X_pow_eq_monomial_boxExp, coeff_monomial]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (boxExp_injective h) hne)
    (fun P ↦ ?_)
  · change P ∈ jacobianIdeal (brieskornPham a) at hP
    rw [hJ, mem_span_X_pow_iff] at hP
    exact hP (boxExp m) fun i ↦ by simp [boxExp_apply]
  · change _ ∈ jacobianIdeal (brieskornPham a)
    rw [hJ, mem_span_X_pow_iff]
    intro d hd
    let m₀ : ∀ i : σ, Fin (a i - 1) := fun i ↦ ⟨d i, hd i⟩
    have hm₀ : boxExp m₀ = d := by ext i; simp [boxExp_apply, m₀]
    rw [MvPolynomial.coeff_sub, coeff_sum, Finset.sum_eq_single m₀]
    · simp [prod_X_pow_eq_monomial_boxExp, hm₀]
    · intro m _ hne
      rw [coeff_smul, prod_X_pow_eq_monomial_boxExp, coeff_monomial, smul_eq_mul]
      have hite : (if boxExp m = d then (1 : k) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd (boxExp_injective (h.trans hm₀.symm)) hne
      rw [hite, mul_zero]
    · exact fun hm ↦ absurd (Finset.mem_univ m₀) hm

/-- Evaluation of `MvPolynomial.brieskornPhamMilnorBasis` on a box multi-index. -/
@[simp] theorem brieskornPhamMilnorBasis_apply {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₀ : ∀ i, (a i : k) ≠ 0) (m : ∀ i : σ, Fin (a i - 1)) :
    brieskornPhamMilnorBasis a ha₀ m =
      mkMilnor (brieskornPham a : MvPolynomial σ k) (∏ i : σ, X i ^ (m i : ℕ)) := by
  classical
  dsimp only [brieskornPhamMilnorBasis]
  exact basisMilnorOfSection_apply m

/-- The canonical monomial box $k$-basis of $T_{\mathrm{poly}}(\sum_i X_i^{a_i})$. -/
noncomputable def brieskornPhamTjurinaBasis {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₁ : ∀ i, 1 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    Module.Basis (∀ i : σ, Fin (a i - 1)) k
      (TjurinaAlgebra (brieskornPham a : MvPolynomial σ k)) :=
  (brieskornPhamMilnorBasis a ha₀).map
    (RingTheory.milnorEquivTjurinaOfEuler isUnit_one (brieskornPham_euler ha₁ ha₀)).toLinearEquiv

/-- Evaluation of `MvPolynomial.brieskornPhamTjurinaBasis` on a box multi-index. -/
@[simp] theorem brieskornPhamTjurinaBasis_apply {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₁ : ∀ i, 1 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) (m : ∀ i : σ, Fin (a i - 1)) :
    brieskornPhamTjurinaBasis a ha₁ ha₀ m =
      mkTjurina (brieskornPham a : MvPolynomial σ k) (∏ i : σ, X i ^ (m i : ℕ)) := by
  simp [brieskornPhamTjurinaBasis]

/-- **Brieskorn--Pham Milnor number formula (polynomials)**:
$\mu_{\mathrm{poly}}(\sum_i X_i^{a_i}) = \prod_{i \in \sigma} (a_i - 1)$. -/
theorem milnorNumber_brieskornPham {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₀ : ∀ i, (a i : k) ≠ 0) :
    milnorNumber (brieskornPham a : MvPolynomial σ k) = ∏ i : σ, ((a i - 1 : ℕ) : ℕ∞) :=
  length_eq_prod_of_basis (brieskornPhamMilnorBasis a ha₀)

/-- **Brieskorn--Pham Tjurina number formula (polynomials)**:
$\tau_{\mathrm{poly}}(\sum_i X_i^{a_i}) = \prod_{i \in \sigma} (a_i - 1)$. -/
theorem tjurinaNumber_brieskornPham {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₁ : ∀ i, 1 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    tjurinaNumber (brieskornPham a : MvPolynomial σ k) = ∏ i : σ, ((a i - 1 : ℕ) : ℕ∞) :=
  length_eq_prod_of_basis (brieskornPhamTjurinaBasis a ha₁ ha₀)
end BrieskornPham
end MvPolynomial

namespace PaperLib.SingularityTheory

/-- Over a field $k$, the maximal ideal of $k\llbracket z_i \rrbracket$ is the kernel of
`constantCoeff`. -/
theorem maximalIdeal_eq_ker_constantCoeff {k σ : Type*} [Field k] :
    IsLocalRing.maximalIdeal (MvPowerSeries σ k) =
      RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := k)) := by
  ext φ
  simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]

end PaperLib.SingularityTheory

namespace MvPowerSeries
section CommRing
variable {k σ : Type*} [CommRing k]
/-- Coordinate Jacobian ideal $J_f$ in $k\llbracket z_i \rrbracket$. -/
noncomputable abbrev jacobianIdeal (f : MvPowerSeries σ k) : Ideal (MvPowerSeries σ k) :=
  RingTheory.jacobianIdeal (MvPowerSeries.pderiv (R := k)) f

/-- Formal power series Milnor algebra $M(f) = k\llbracket z_i \rrbracket / J_f$. -/
abbrev MilnorAlgebra (f : MvPowerSeries σ k) : Type _ :=
  RingTheory.MilnorAlgebra (MvPowerSeries.pderiv (R := k)) f

/-- Canonical quotient map $k\llbracket z_i \rrbracket \twoheadrightarrow M(f)$. -/
noncomputable abbrev mkMilnor (f : MvPowerSeries σ k) : MvPowerSeries σ k →ₐ[k] MilnorAlgebra f :=
  RingTheory.mkMilnor (MvPowerSeries.pderiv (R := k)) f

/-- Coordinate Tjurina ideal $(f) + J_f$ in $k\llbracket z_i \rrbracket$. -/
noncomputable abbrev tjurinaIdeal (f : MvPowerSeries σ k) : Ideal (MvPowerSeries σ k) :=
  RingTheory.tjurinaIdeal (MvPowerSeries.pderiv (R := k)) f

/-- Formal power series Tjurina algebra $T(f) = k\llbracket z_i \rrbracket / ((f) + J_f)$. -/
abbrev TjurinaAlgebra (f : MvPowerSeries σ k) : Type _ :=
  RingTheory.TjurinaAlgebra (MvPowerSeries.pderiv (R := k)) f

/-- Canonical quotient map $k\llbracket z_i \rrbracket \twoheadrightarrow T(f)$. -/
noncomputable abbrev mkTjurina (f : MvPowerSeries σ k) : MvPowerSeries σ k →ₐ[k] TjurinaAlgebra f :=
  RingTheory.mkTjurina (MvPowerSeries.pderiv (R := k)) f

/-- Canonical surjection $M(f) \twoheadrightarrow T(f)$. -/
noncomputable abbrev milnorToTjurina (f : MvPowerSeries σ k) :
    MilnorAlgebra f →ₐ[k] TjurinaAlgebra f :=
  RingTheory.milnorToTjurina (MvPowerSeries.pderiv (R := k)) f
end CommRing

section FieldLocal
variable {k σ : Type*} [Field k]
/-- The formal power series Milnor number $\mu(f) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable abbrev milnorNumber (f : MvPowerSeries σ k) : ℕ∞ :=
  RingTheory.milnorNumber (MvPowerSeries.pderiv (R := k)) f

/-- Definitional unfolding of `MvPowerSeries.milnorNumber` as $k$-module length. -/
theorem milnorNumber_def (f : MvPowerSeries σ k) :
    milnorNumber f = Module.length k (MilnorAlgebra f) := by rfl

/-- The formal power series Tjurina number $\tau(f) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable abbrev tjurinaNumber (f : MvPowerSeries σ k) : ℕ∞ :=
  RingTheory.tjurinaNumber (MvPowerSeries.pderiv (R := k)) f

/-- Definitional unfolding of `MvPowerSeries.tjurinaNumber` as $k$-module length. -/
theorem tjurinaNumber_def (f : MvPowerSeries σ k) :
    tjurinaNumber f = Module.length k (TjurinaAlgebra f) := by rfl

/-- Predicate asserting $\mu(f) < \infty$ in $k\llbracket z_i \rrbracket$. -/
abbrev HasFiniteMilnorNumber (f : MvPowerSeries σ k) : Prop :=
  RingTheory.HasFiniteMilnorNumber (MvPowerSeries.pderiv (R := k)) f

/-- Definitional unfolding of `MvPowerSeries.HasFiniteMilnorNumber`. -/
theorem hasFiniteMilnorNumber_def (f : MvPowerSeries σ k) :
    HasFiniteMilnorNumber f ↔ milnorNumber f < ⊤ := by rfl

/-- Over a field $k$, the residue field of $k\llbracket z_i : i \in \sigma \rrbracket$ is spanned
by $1$ over $k$, hence automatically finite-dimensional over $k$. -/
scoped instance instModuleFiniteResidueField :
    Module.Finite k (IsLocalRing.ResidueField (MvPowerSeries σ k)) := by
  refine ⟨⟨{1}, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  obtain ⟨φ, rfl⟩ := IsLocalRing.residue_surjective x
  have hmem : φ - C (constantCoeff φ) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) := by
    rw [PaperLib.SingularityTheory.maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, map_sub,
      constantCoeff_C, sub_self]
  have hzero : IsLocalRing.residue (MvPowerSeries σ k) (φ - C (constantCoeff φ)) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr hmem
  have hsub : IsLocalRing.residue (MvPowerSeries σ k) φ =
      IsLocalRing.residue (MvPowerSeries σ k) (C (constantCoeff φ)) :=
    sub_eq_zero.mp (by rwa [map_sub] at hzero)
  have hsmul : IsLocalRing.residue (MvPowerSeries σ k) (C (constantCoeff φ)) =
      constantCoeff φ • (1 : IsLocalRing.ResidueField (MvPowerSeries σ k)) := by
    let rAlg : MvPowerSeries σ k →ₐ[k] IsLocalRing.ResidueField (MvPowerSeries σ k) :=
      Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal (MvPowerSeries σ k))
    change rAlg (C (constantCoeff φ)) = constantCoeff φ • 1
    have hC : (C (constantCoeff φ) : MvPowerSeries σ k) = constantCoeff φ • 1 := by
      rw [smul_eq_C_mul, mul_one]
    rw [hC, map_smul rAlg]; rfl
  rw [hsub, hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_singleton_self 1))

/-- If $f \in \mathfrak{m}^2$ in $k\llbracket z_i \rrbracket$, then $J_f \subseteq \mathfrak{m}$. -/
theorem jacobianIdeal_le_maximalIdeal_of_mem_sq {f : MvPowerSeries σ k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ 2) :
    jacobianIdeal f ≤ IsLocalRing.maximalIdeal (MvPowerSeries σ k) :=
  RingTheory.jacobianIdeal_le_of_mem_sq (MvPowerSeries.pderiv (R := k)) hf
end FieldLocal

section BrieskornPham
/-- The Brieskorn--Pham series $\sum_{i \in \sigma} X_i^{a_i} \in k\llbracket X_i \rrbracket$. -/
noncomputable def brieskornPham {σ k : Type*} [Fintype σ] [CommSemiring k] (a : σ → ℕ) :
    MvPowerSeries σ k := ∑ i : σ, X i ^ a i

/-- Definitional unfolding of `MvPowerSeries.brieskornPham`. -/
theorem brieskornPham_def {σ k : Type*} [Fintype σ] [CommSemiring k] (a : σ → ℕ) :
    brieskornPham a = ∑ i : σ, (X i : MvPowerSeries σ k) ^ a i := by rfl

/-- Coercion from polynomials to formal power series preserves Brieskorn--Pham elements. -/
@[simp, norm_cast] theorem coe_brieskornPham {σ k : Type*} [Fintype σ] [CommSemiring k]
    (a : σ → ℕ) :
    ((MvPolynomial.brieskornPham a : MvPolynomial σ k) : MvPowerSeries σ k) = brieskornPham a := by
  change MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.brieskornPham a) = brieskornPham a
  rw [MvPolynomial.brieskornPham_def, brieskornPham_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Partial derivative of a Brieskorn--Pham formal power series. -/
@[simp] theorem pderiv_brieskornPham {σ k : Type*} [Fintype σ] [CommSemiring k]
    (a : σ → ℕ) (i : σ) :
    pderiv i (brieskornPham a : MvPowerSeries σ k) = C (a i : k) * X i ^ (a i - 1) := by
  classical
  rw [brieskornPham_def, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one, map_natCast]
  · intro j _ hji; rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- For $f = \sum_{i \in \sigma} X_i^{a_i} \in k\llbracket X_i \rrbracket$ with $(a_i : k) \ne 0$,
the Jacobian ideal $J_f$ equals $(X_i^{a_i - 1} : i \in \sigma)$. -/
theorem jacobianIdeal_brieskornPham {σ k : Type*} [Fintype σ] [Field k] {a : σ → ℕ}
    (ha₀ : ∀ i, (a i : k) ≠ 0) :
    jacobianIdeal (brieskornPham a : MvPowerSeries σ k) =
      Ideal.span (Set.range fun i : σ ↦ (X i : MvPowerSeries σ k) ^ (a i - 1)) := by
  rw [jacobianIdeal, RingTheory.jacobianIdeal_def]
  have hrng : (fun i : σ ↦ pderiv i (brieskornPham a : MvPowerSeries σ k)) =
      fun i : σ ↦ algebraMap k (MvPowerSeries σ k) (a i : k) * X i ^ (a i - 1) := by
    funext i; rw [pderiv_brieskornPham, algebraMap_apply]; simp
  rw [hrng]; exact span_algebraMap_mul_eq_span (fun i ↦ (a i : k)) ha₀ _

private lemma brieskornPham_euler {σ k : Type*} [Fintype σ] [Field k] {a : σ → ℕ}
    (ha₁ : ∀ i, 1 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    ∑ i : σ, (algebraMap k (MvPowerSeries σ k) (a i : k)⁻¹ * X i) *
      pderiv i (brieskornPham a : MvPowerSeries σ k) = 1 * brieskornPham a :=
  euler_sum_pow X a ha₁ ha₀ _ fun i ↦ by
    rw [← brieskornPham_def, pderiv_brieskornPham, algebraMap_apply]; simp

private lemma ps_prod_X_pow_eq_monomial {σ k : Type*} [Fintype σ] [CommSemiring k]
    {b : σ → ℕ} (m : ∀ i : σ, Fin (b i)) :
    (∏ i : σ, (X i : MvPowerSeries σ k) ^ (m i : ℕ)) = monomial (boxExp m) 1 := by
  simpa using congrArg (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := k))
    (MvPolynomial.prod_X_pow_eq_monomial_boxExp (k := k) m)

private lemma mem_span_X_pow_iff {σ k : Type*} [Finite σ] [Field k] {b : σ → ℕ}
    {φ : MvPowerSeries σ k} :
    φ ∈ Ideal.span (Set.range fun i : σ ↦ (X i : MvPowerSeries σ k) ^ b i) ↔
      ∀ d : σ →₀ ℕ, (∀ i, d i < b i) → coeff d φ = 0 := by
  classical
  cases nonempty_fintype σ
  let J : Ideal (MvPowerSeries σ k) :=
    { carrier := {ψ | ∀ d : σ →₀ ℕ, (∀ i, d i < b i) → coeff d ψ = 0}
      zero_mem' := fun _ _ ↦ map_zero _
      add_mem' := fun {p q} hp hq d hd ↦ by simp [hp d hd, hq d hd]
      smul_mem' := fun c {q} hq d hd ↦ by
        rw [smul_eq_mul, coeff_mul]
        exact Finset.sum_eq_zero fun x hx ↦ by
          rw [hq x.2 (fun i ↦ lt_of_le_of_lt
            (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_left _ _) (hd i)), mul_zero] }
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩
  · have hle : Ideal.span (Set.range fun i : σ ↦ (X i : MvPowerSeries σ k) ^ b i) ≤ J := by
      rw [Ideal.span_le, Set.range_subset_iff]
      exact fun i d hd ↦ X_pow_dvd_iff.mp (dvd_refl _) d (hd i)
    exact hle hφ
  · let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
    let part (i : σ) : MvPowerSeries σ k := fun d ↦
      if b i ≤ d i ∧ ∀ j, e j < e i → d j < b j then coeff d φ else 0
    have hsum : φ = ∑ i : σ, part i := by
      ext d; rw [map_sum]
      by_cases hall : ∀ i, d i < b i
      · rw [hφ d hall, eq_comm]
        exact Finset.sum_eq_zero fun i _ ↦ by
          change (if b i ≤ d i ∧ _ then _ else 0) = 0; simp [not_le.mpr (hall i)]
      · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
        let S : Finset (Fin (Fintype.card σ)) :=
          Finset.univ.filter fun t ↦ b (e.symm t) ≤ d (e.symm t)
        have hS : S.Nonempty :=
          ⟨e i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi₀⟩⟩
        let i_min : σ := e.symm (S.min' hS)
        have hi_min_le : b i_min ≤ d i_min := (Finset.mem_filter.mp (S.min'_mem hS)).2
        have he_imin : e i_min = S.min' hS := Equiv.apply_symm_apply e _
        have hi_min_lt : ∀ j, e j < e i_min → d j < b j := fun j hj ↦ by
          by_contra hge
          exact not_le_of_gt (he_imin ▸ hj) (S.min'_le (e j)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using not_lt.mp hge⟩))
        rw [Finset.sum_eq_single i_min]
        · change coeff d φ = if b i_min ≤ d i_min ∧ _ then coeff d φ else 0
          split_ifs with hcond
          · rfl
          · exact absurd ⟨hi_min_le, hi_min_lt⟩ hcond
        · intro i _ hne
          change (if b i ≤ d i ∧ ∀ j, e j < e i → d j < b j then coeff d φ else 0) = 0
          split_ifs with hcond
          · exfalso
            rcases lt_trichotomy (e i) (e i_min) with h1 | h2 | h3
            · exact (hi_min_lt i h1).not_ge hcond.1
            · exact hne (e.injective h2)
            · exact (hcond.2 i_min h3).not_ge hi_min_le
          · rfl
        · exact fun hi ↦ absurd (Finset.mem_univ i_min) hi
    rw [hsum]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    obtain ⟨q, hq⟩ : (X i : MvPowerSeries σ k) ^ b i ∣ part i :=
      X_pow_dvd_iff.mpr fun d hd ↦ by
        change (if b i ≤ d i ∧ _ then coeff d φ else 0) = 0; simp [not_le.mpr hd]
    rw [hq, mul_comm]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Decomposition of any formal power series modulo $(X_i^{b_i} : i \in \sigma)$ into its box
component $\sum_{\forall i,\, m_i < b_i} \varphi_m \prod_i X_i^{m_i}$. -/
theorem sub_sum_box_mem_span_X_pow {σ k : Type*} [Fintype σ] [DecidableEq σ]
    [Field k] (b : σ → ℕ) (φ : MvPowerSeries σ k) :
    φ - ∑ m : ∀ i : σ, Fin (b i),
        coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (m i : ℕ)) φ • ∏ i : σ, X i ^ (m i : ℕ) ∈
      Ideal.span (Set.range fun i : σ ↦ (X i : MvPowerSeries σ k) ^ b i) := by
  rw [mem_span_X_pow_iff]
  intro d hd
  let m₀ : ∀ i : σ, Fin (b i) := fun i ↦ ⟨d i, hd i⟩
  have hm₀ : boxExp m₀ = d := by ext i; simp [boxExp_apply, m₀]
  have hbox_eq (m : ∀ i : σ, Fin (b i)) :
      (Finsupp.equivFunOnFinite.symm fun i ↦ (m i : ℕ)) = boxExp m := rfl
  simp_rw [hbox_eq]
  rw [map_sub, map_sum, Finset.sum_eq_single m₀]
  · simp [ps_prod_X_pow_eq_monomial, hm₀]
  · intro m _ hne
    rw [map_smul, ps_prod_X_pow_eq_monomial, coeff_monomial, smul_eq_mul]
    have hite : (if d = boxExp m then (1 : k) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd (boxExp_injective (h.symm.trans hm₀.symm)) hne
    rw [hite, mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ m₀) hm

/-- Monomial box $k$-basis of $M(\sum_i X_i^{a_i})$ in $k\llbracket X_i \rrbracket$. -/
noncomputable def brieskornPhamMilnorBasis {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₀ : ∀ i, (a i : k) ≠ 0) :
    Module.Basis (∀ i : σ, Fin (a i - 1)) k
      (MilnorAlgebra (brieskornPham a : MvPowerSeries σ k)) := by
  classical
  have hJ := jacobianIdeal_brieskornPham (σ := σ) (k := k) (a := a) ha₀
  refine basisMilnorOfSection (MvPowerSeries.pderiv (R := k))
    (brieskornPham a : MvPowerSeries σ k) (fun φ m ↦ coeff (boxExp m) φ)
    (fun m ↦ ∏ i : σ, X i ^ (m i : ℕ))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun φ hφ m ↦ ?_)
    (fun m ↦ by simp [ps_prod_X_pow_eq_monomial])
    (fun m m' hne ↦ by
      rw [ps_prod_X_pow_eq_monomial, coeff_monomial]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (boxExp_injective h.symm) hne)
    (fun φ ↦ ?_)
  · change φ ∈ jacobianIdeal (brieskornPham a) at hφ
    rw [hJ, mem_span_X_pow_iff] at hφ
    exact hφ (boxExp m) fun i ↦ by simp [boxExp_apply]
  · change _ ∈ jacobianIdeal (brieskornPham a)
    rw [hJ]; exact sub_sum_box_mem_span_X_pow (fun i ↦ a i - 1) φ

/-- Evaluation of `MvPowerSeries.brieskornPhamMilnorBasis` on a box multi-index. -/
@[simp] theorem brieskornPhamMilnorBasis_apply {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₀ : ∀ i, (a i : k) ≠ 0) (m : ∀ i : σ, Fin (a i - 1)) :
    brieskornPhamMilnorBasis a ha₀ m =
      mkMilnor (brieskornPham a : MvPowerSeries σ k) (∏ i : σ, X i ^ (m i : ℕ)) := by
  classical
  dsimp only [brieskornPhamMilnorBasis]
  exact basisMilnorOfSection_apply m

/-- Monomial box $k$-basis of $T(\sum_i X_i^{a_i})$ in $k\llbracket X_i \rrbracket$. -/
noncomputable def brieskornPhamTjurinaBasis {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₁ : ∀ i, 1 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    Module.Basis (∀ i : σ, Fin (a i - 1)) k
      (TjurinaAlgebra (brieskornPham a : MvPowerSeries σ k)) :=
  (brieskornPhamMilnorBasis a ha₀).map
    (RingTheory.milnorEquivTjurinaOfEuler isUnit_one (brieskornPham_euler ha₁ ha₀)).toLinearEquiv

/-- Evaluation of `MvPowerSeries.brieskornPhamTjurinaBasis` on a box multi-index. -/
@[simp] theorem brieskornPhamTjurinaBasis_apply {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₁ : ∀ i, 1 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) (m : ∀ i : σ, Fin (a i - 1)) :
    brieskornPhamTjurinaBasis a ha₁ ha₀ m =
      mkTjurina (brieskornPham a : MvPowerSeries σ k) (∏ i : σ, X i ^ (m i : ℕ)) := by
  simp [brieskornPhamTjurinaBasis]

/-- **Brieskorn--Pham Milnor number formula (formal power series)**:
$\mu(\sum_i X_i^{a_i}) = \prod_{i \in \sigma} (a_i - 1)$. -/
theorem milnorNumber_brieskornPham {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₀ : ∀ i, (a i : k) ≠ 0) :
    milnorNumber (brieskornPham a : MvPowerSeries σ k) = ∏ i : σ, ((a i - 1 : ℕ) : ℕ∞) :=
  length_eq_prod_of_basis (brieskornPhamMilnorBasis a ha₀)

/-- **Brieskorn--Pham Tjurina number formula (formal power series)**:
$\tau(\sum_i X_i^{a_i}) = \prod_{i \in \sigma} (a_i - 1)$. -/
theorem tjurinaNumber_brieskornPham {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₁ : ∀ i, 1 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    tjurinaNumber (brieskornPham a : MvPowerSeries σ k) = ∏ i : σ, ((a i - 1 : ℕ) : ℕ∞) :=
  length_eq_prod_of_basis (brieskornPhamTjurinaBasis a ha₁ ha₀)
end BrieskornPham
end MvPowerSeries

namespace RingTheory
/-- Concrete positive witness over $\mathbb{Q}$: $f(x, y) = x^3 + y^4 \in \mathbb{Q}[x, y]$ has a
nontrivial Milnor algebra and finite Milnor and Tjurina numbers $\mu(f) = \tau(f) = 6$ in both
$\mathbb{Q}[x, y]$ and $\mathbb{Q}\llbracket x, y \rrbracket$. -/
theorem exists_nontrivial_milnorAlgebra_witness :
    ∃ f : MvPolynomial (Fin 2) ℚ,
      Nontrivial (MvPolynomial.MilnorAlgebra f) ∧
      MvPolynomial.HasFiniteMilnorNumber f ∧
      MvPolynomial.milnorNumber f = 6 ∧
      MvPolynomial.tjurinaNumber f = 6 ∧
      MvPowerSeries.milnorNumber (f : MvPowerSeries (Fin 2) ℚ) = 6 := by
  have ha₀ : ∀ i : Fin 2, ((![3, 4] i : ℕ) : ℚ) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have ha₁ : ∀ i : Fin 2, 1 ≤ (![3, 4] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> norm_num
  have hμ : MvPolynomial.milnorNumber (MvPolynomial.brieskornPham ![3, 4] :
      MvPolynomial (Fin 2) ℚ) = 6 := by
    rw [MvPolynomial.milnorNumber_brieskornPham ![3, 4] ha₀, Fin.prod_univ_two]; norm_num
  refine ⟨MvPolynomial.brieskornPham ![3, 4], ?_, ?_, hμ, ?_, ?_⟩
  · refine Module.length_pos_iff (R := ℚ) |>.mp ?_
    change 0 < MvPolynomial.milnorNumber (MvPolynomial.brieskornPham ![3, 4] :
      MvPolynomial (Fin 2) ℚ)
    rw [hμ]; norm_num
  · change MvPolynomial.milnorNumber (MvPolynomial.brieskornPham ![3, 4] :
      MvPolynomial (Fin 2) ℚ) < ⊤
    rw [hμ]; exact ENat.natCast_lt_top 6
  · rw [MvPolynomial.tjurinaNumber_brieskornPham ![3, 4] ha₁ ha₀, Fin.prod_univ_two]; norm_num
  · rw [MvPowerSeries.coe_brieskornPham, MvPowerSeries.milnorNumber_brieskornPham ![3, 4] ha₀,
      Fin.prod_univ_two]; norm_num

/-- Concrete smooth and infinite-Milnor-number witnesses over $\mathbb{Q}$: $f(x) = x$ has
$\mu(f) = 0$, whereas $g(x, y) = 0$ satisfies $\neg \mathrm{HasFiniteMilnorNumber}(g)$. -/
theorem exists_smooth_and_infinite_milnorNumber_witnesses :
    (∃ f : MvPolynomial (Fin 1) ℚ, MvPolynomial.milnorNumber f = 0) ∧
    (∃ g : MvPolynomial (Fin 2) ℚ, ¬ MvPolynomial.HasFiniteMilnorNumber g) := by
  refine ⟨⟨MvPolynomial.brieskornPham ![1], ?_⟩, ⟨0, ?_⟩⟩
  · rw [MvPolynomial.milnorNumber_brieskornPham ![1] (fun i ↦ by fin_cases i; norm_num),
      Fin.prod_univ_one]; norm_num
  · intro hfin
    have hfin' : Module.Finite ℚ (MvPolynomial.MilnorAlgebra (0 : MvPolynomial (Fin 2) ℚ)) :=
      (hasFiniteMilnorNumber_iff_finite _ _).mp hfin
    have heq : RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := ℚ))
        (0 : MvPolynomial (Fin 2) ℚ) = ⊥ := jacobianIdeal_zero _
    let eqv : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ]
        MvPolynomial.MilnorAlgebra (0 : MvPolynomial (Fin 2) ℚ) :=
      (AlgEquiv.quotientBot ℚ (MvPolynomial (Fin 2) ℚ)).symm.trans
        (Ideal.quotientEquivAlgOfEq ℚ heq.symm)
    have : Module.Finite ℚ (MvPolynomial (Fin 2) ℚ) := Module.Finite.equiv eqv.symm.toLinearEquiv
    exact Infinite.not_finite (Module.Finite.finite_basis (MvPolynomial.basisMonomials (Fin 2) ℚ))
end RingTheory
