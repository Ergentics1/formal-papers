module

public import PaperLib.Algebra.Vertex.Hasse
public import PaperLib.Algebra.Vertex.Morphism.Basic

import PaperLib.Algebra.Vertex.Borcherds.Basic

/-!
# Modules over Formal Vertex Algebras, Borcherds Identities, Constructions, and Homomorphisms

Core representation theory of formal vertex algebras (`TauCeti.FormalVertexAxioms`) over any
commutative ring $R$:

- **Vertex modules and linear-map constructors**: `PaperLib.Algebra.Vertex.FormalVertexModule`
  bundles an $R$-linear state--field action $Y_M : V \to_R \mathrm{VertexOperator}\,R\,M$
  satisfying vacuum normalization $Y_M(\lvert 0 \rangle, z) = 1_M(z)$, derivative compatibility
  $Y_M(T a, z) = \partial_z Y_M(a, z)$, pairwise locality, and field-product associativity
  $Y_M(a_{(n)} b, z) = Y_M(a, z)_{(n)} Y_M(b, z)$, together with linear-map constructors
  `PaperLib.Algebra.Vertex.FormalVertexModule.ofInjectiveLinearMap` and
  `PaperLib.Algebra.Vertex.FormalVertexModule.ofSurjectiveLinearMap`.
- **Module Borcherds identities**: Characteristic-free finite-support lemmas, the module Borcherds
  iterate formula, Cauchy--Jacobi identity, commutator formulas, and $0$-mode Lie action over an
  arbitrary commutative ring $R$.
- **Canonical constructions**: The adjoint module
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule` over $\mathbb{Q}$-algebras, the unique
  module `PaperLib.Algebra.Vertex.FormalVertexModule.zero` on subsingleton carriers, pullback
  `PaperLib.Algebra.Vertex.FormalVertexModule.comap`, and direct product
  `PaperLib.Algebra.Vertex.FormalVertexModule.prod`.
- **Homomorphisms, equivalences, and linear transport**:
  `PaperLib.Algebra.Vertex.FormalVertexModuleHom`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleEquiv`, and transport along linear equivalences
  (`PaperLib.Algebra.Vertex.FormalVertexModule.congr`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.congrEquiv`).

## Main declarations

- `PaperLib.Algebra.Vertex.FormalVertexModule`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.ext_ncoeff`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.ofInjectiveLinearMap`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.ofSurjectiveLinearMap`.
- `PaperLib.Algebra.Vertex.FormalVertexModule.borcherds_iterate`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.borcherds_identity`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.lie_ncoeff_eq_sum_of_isLocalOfOrder`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.lie_ncoeff_natCast`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.lie_ncoeff_apply_eq_finsum`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.lie_ncoeff_zero`.
- `PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.zero`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.comap`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.prod`.
- `PaperLib.Algebra.Vertex.FormalVertexModuleHom`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleHom.id`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleHom.comp`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleEquiv`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleEquiv.refl`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleEquiv.symm`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleEquiv.trans`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleEquiv.ofBijective`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.congr`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.congrEquiv`.
-/

public section

noncomputable section

open Finset TauCeti VertexOperator
open scoped VertexOperator

namespace PaperLib.Algebra.Vertex
open PaperLib.Algebra.Vertex.VertexOperator
attribute [local instance 100] LieRing.ofAssociativeRing

section InternalHelpers
private lemma finsum_eq_sum_range_of_vanish {M : Type*} [AddCommGroup M] (f : ℕ → M) {K : ℕ}
    (hf : ∀ i : ℕ, K ≤ i → f i = 0) : ∑ᶠ i : ℕ, f i = ∑ i ∈ range K, f i :=
  finsum_eq_sum_of_support_subset f fun i hi ↦ by
    rw [mem_coe, mem_range]; by_contra! hge; exact hi (hf i hge)

section Intertwining
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
private lemma map_nthProduct_ncoeff_apply (f : M →ₗ[R] N)
    {A₁ A₂ : VertexOperator R M} {B₁ B₂ : VertexOperator R N}
    (h₁ : ∀ (n : ℤ) (u : M), f ((A₁[[n]]) u) = (B₁[[n]]) (f u))
    (h₂ : ∀ (n : ℤ) (u : M), f ((A₂[[n]]) u) = (B₂[[n]]) (f u))
    (n m : ℤ) (u : M) :
    f (((nthProduct n A₁ A₂)[[m]]) u) = ((nthProduct n B₁ B₂)[[m]]) (f u) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, nthProduct_natCast, nthProduct_natCast,
      ncoeff_nonnegResidueProduct, ncoeff_nonnegResidueProduct]
    simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_nsmul, map_zsmul,
      LinearMap.sub_apply, map_sub, mul_apply_eq_comp, h₁, h₂]
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega, nthProduct_neg_succ, nthProduct_neg_succ,
      ncoeff_normalOrder, ncoeff_normalOrder]
    obtain ⟨P₁, hP₁⟩ := A₂.exists_forall_ncoeff_apply_eq_zero u
    obtain ⟨P₂, hP₂⟩ := B₂.exists_forall_ncoeff_apply_eq_zero (f u)
    obtain ⟨Q₁, hQ₁⟩ := (hasseDeriv k A₁).exists_forall_ncoeff_apply_eq_zero u
    obtain ⟨Q₂, hQ₂⟩ := (hasseDeriv k B₁).exists_forall_ncoeff_apply_eq_zero (f u)
    rw [normalOrderCoeff_eq_sum (hasseDeriv k A₁) A₂ m u (P := max P₁ P₂ + m.natAbs)
        (Q := max Q₁ Q₂) (fun _ _ ↦ hP₁ _ (by omega)) (fun _ _ ↦ hQ₁ _ (by omega)),
      normalOrderCoeff_eq_sum (hasseDeriv k B₁) B₂ m (f u) (P := max P₁ P₂ + m.natAbs)
        (Q := max Q₁ Q₂) (fun _ _ ↦ hP₂ _ (by omega)) (fun _ _ ↦ hQ₂ _ (by omega)),
      map_add, map_sum, map_sum]
    have hhd : ∀ (s : ℤ) (x : M),
        f (((hasseDeriv k A₁)[[s]]) x) = ((hasseDeriv k B₁)[[s]]) (f x) := fun s x ↦ by
      simp only [ncoeff_hasseDeriv, LinearMap.smul_apply, map_zsmul, h₁]
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ by rw [hhd, h₂])
      (sum_congr rfl fun _ _ ↦ by rw [h₂, hhd])
end Intertwining
end InternalHelpers

/-! ### 1. Modules over formal vertex algebras (`PaperLib.Algebra.Vertex.FormalVertexModule`) -/

/-- A module over a formal vertex algebra `A : FormalVertexAxioms R V` on an `R`-module `M`,
consisting of `field : V →ₗ[R] VertexOperator R M` satisfying vacuum normalization, derivative
compatibility, pairwise locality, and field-product associativity. -/
structure FormalVertexModule {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (A : FormalVertexAxioms R V) (M : Type*) [AddCommGroup M] [Module R M] where
  /-- The `R`-linear state--field action `a ↦ Y_M(a, z)` on `M`. -/
  field : V →ₗ[R] VertexOperator R M
  /-- Vacuum axiom (VM1): `Y_M(|0⟩, z) = 1_M(z)`. -/
  field_vacuum : field A.vacuum = scalarField 1
  /-- Derivative axiom (VM2): `Y_M(T a, z) = ∂_z Y_M(a, z)`. -/
  field_translation : ∀ a : V, field (A.translation a) = derivative (field a)
  /-- Pairwise locality axiom (VM3): any two module fields are mutually local of some order `N`. -/
  exists_isLocalOfOrder : ∀ a b : V, ∃ N : ℕ, (field a).IsLocalOfOrder (field b) N
  /-- Field-product associativity (VM4): `Y_M(a_{(n)} b, z) = Y_M(a, z)_{(n)} Y_M(b, z)`. -/
  field_ncoeff_apply : ∀ (a b : V) (n : ℤ),
    field (((A.field a)[[n]]) b) = nthProduct n (field a) (field b)
attribute [grind =] FormalVertexModule.field_vacuum FormalVertexModule.field_translation

namespace FormalVertexModule
section Basic
variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] (W : FormalVertexModule A M)

/-- Extensionality for `FormalVertexModule` by underlying state--field map `field`. -/
@[ext] theorem ext {W₁ W₂ : FormalVertexModule A M} (h : W₁.field = W₂.field) : W₁ = W₂ := by
  cases W₁; cases W₂; congr

/-- Extensionality for `FormalVertexModule` by normalized mode endomorphisms. -/
theorem ext_ncoeff {W₁ W₂ : FormalVertexModule A M}
    (h : ∀ (a : V) (n : ℤ), (W₁.field a)[[n]] = (W₂.field a)[[n]]) : W₁ = W₂ :=
  ext <| LinearMap.ext fun a ↦ VertexOperator.ext_ncoeff (h a)

/-- Modes of the vacuum field on a vertex module: `|0⟩^M_{(n)} = δ_{n, -1} id_M`. -/
theorem ncoeff_field_vacuum (n : ℤ) : (W.field A.vacuum)[[n]] = if n = -1 then 1 else 0 := by
  simp [W.field_vacuum]

/-- The `(-1)`-mode of the vacuum vector acts as the identity endomorphism on `M`. -/
@[simp, grind =] theorem ncoeff_neg_one_field_vacuum : (W.field A.vacuum)[[-1]] = 1 := by
  simp [W.field_vacuum]

/-- Every mode `n ≠ -1` of the vacuum vector acts as zero on `M`. -/
@[simp, grind =] theorem ncoeff_field_vacuum_of_ne {n : ℤ} (hn : n ≠ -1) :
    (W.field A.vacuum)[[n]] = 0 := by
  simp [W.field_vacuum, hn]

/-- Modes of a translated state on a vertex module: `(T a)^M_{(n)} = (-n) • a^M_{(n - 1)}`. -/
@[simp, grind =] theorem ncoeff_field_translation (a : V) (n : ℤ) :
    (W.field (A.translation a))[[n]] = (-n) • (W.field a)[[n - 1]] := by
  rw [W.field_translation, ncoeff_derivative]

/-- The `0`-mode of every translated state `T a` vanishes on `M`. -/
theorem ncoeff_zero_field_translation (a : V) : (W.field (A.translation a))[[0]] = 0 := by
  simp

/-- Module field of `a_{(k)} b` (`k : ℕ`) as `nonnegResidueProduct k (W.field a) (W.field b)`. -/
theorem field_ncoeff_natCast_apply (a b : V) (k : ℕ) :
    W.field (((A.field a)[[k]]) b) = nonnegResidueProduct k (W.field a) (W.field b) := by
  rw [W.field_ncoeff_apply, nthProduct_natCast]

/-- Module field of `a_{(0)} b` as `nonnegResidueProduct 0 (W.field a) (W.field b)`. -/
theorem field_ncoeff_zero_apply (a b : V) :
    W.field (((A.field a)[[0]]) b) = nonnegResidueProduct 0 (W.field a) (W.field b) := by
  simpa using W.field_ncoeff_natCast_apply a b 0

/-- Module field of `a_{(-1)} b` as `normalOrder (W.field a) (W.field b)`. -/
theorem field_ncoeff_neg_one_apply (a b : V) :
    W.field (((A.field a)[[-1]]) b) = normalOrder (W.field a) (W.field b) := by
  rw [W.field_ncoeff_apply, nthProduct_neg_one]

/-- Module field of `a_{(-k-1)} b` (`k : ℕ`) via `hasseDeriv k` and `normalOrder`. -/
theorem field_ncoeff_neg_succ_apply (a b : V) (k : ℕ) :
    W.field (((A.field a)[[-(k : ℤ) - 1]]) b) =
      normalOrder (hasseDeriv k (W.field a)) (W.field b) := by
  rw [W.field_ncoeff_apply, nthProduct_neg_succ]

/-- Construct a formal vertex module structure on `N` by pulling back `W` along an injective
$R$-linear map $i : N \to_R M$ that intertwines all normalized field modes. -/
def ofInjectiveLinearMap {N : Type*} [AddCommGroup N] [Module R N]
    (i : N →ₗ[R] M) (hi : Function.Injective i) (fieldN : V →ₗ[R] VertexOperator R N)
    (hncoeff : ∀ (a : V) (n : ℤ) (x : N), i (((fieldN a)[[n]]) x) = ((W.field a)[[n]]) (i x)) :
    FormalVertexModule A N where
  field := fieldN
  field_vacuum := VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun x ↦ hi <| by
    rw [hncoeff, W.ncoeff_field_vacuum, ncoeff_scalarField, map_one]; split_ifs <;> simp
  field_translation a := VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun x ↦ hi <| by
    rw [hncoeff, W.ncoeff_field_translation, ncoeff_derivative, LinearMap.smul_apply,
      LinearMap.smul_apply, map_zsmul, hncoeff]
  exists_isLocalOfOrder a b :=
    let ⟨K, hK⟩ := W.exists_isLocalOfOrder a b
    ⟨K, VertexOperator.IsLocalOfOrder.of_injective hi (hncoeff a) (hncoeff b) hK⟩
  field_ncoeff_apply a b n := VertexOperator.ext_ncoeff fun m ↦ LinearMap.ext fun x ↦ hi <| by
    rw [hncoeff, W.field_ncoeff_apply,
      ← map_nthProduct_ncoeff_apply i (hncoeff a) (hncoeff b) n m x]

/-- The state--field map of `W.ofInjectiveLinearMap i hi fieldN hncoeff` is `fieldN`. -/
@[simp, grind =] theorem ofInjectiveLinearMap_field {N : Type*} [AddCommGroup N] [Module R N]
    (i : N →ₗ[R] M) (hi : Function.Injective i) (fieldN : V →ₗ[R] VertexOperator R N)
    (hncoeff : ∀ (a : V) (n : ℤ) (x : N), i (((fieldN a)[[n]]) x) = ((W.field a)[[n]]) (i x)) :
    (W.ofInjectiveLinearMap i hi fieldN hncoeff).field = fieldN := by rfl

/-- Construct a formal vertex module structure on `N` by descending `W` along a surjective
$R$-linear map $q : M \to_R N$ that intertwines all normalized field modes. -/
def ofSurjectiveLinearMap {N : Type*} [AddCommGroup N] [Module R N]
    (q : M →ₗ[R] N) (hq : Function.Surjective q) (fieldN : V →ₗ[R] VertexOperator R N)
    (hncoeff : ∀ (a : V) (n : ℤ) (u : M), ((fieldN a)[[n]]) (q u) = q (((W.field a)[[n]]) u)) :
    FormalVertexModule A N where
  field := fieldN
  field_vacuum := VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hq y
    rw [hncoeff, W.ncoeff_field_vacuum, ncoeff_scalarField, map_one]; split_ifs <;> simp
  field_translation a := VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hq y
    rw [hncoeff, W.ncoeff_field_translation, ncoeff_derivative, LinearMap.smul_apply,
      LinearMap.smul_apply, map_zsmul, hncoeff]
  exists_isLocalOfOrder a b :=
    let ⟨K, hK⟩ := W.exists_isLocalOfOrder a b
    ⟨K, VertexOperator.IsLocalOfOrder.of_surjective hq (fun n u ↦ (hncoeff a n u).symm)
      (fun n u ↦ (hncoeff b n u).symm) hK⟩
  field_ncoeff_apply a b n := VertexOperator.ext_ncoeff fun m ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hq y
    rw [hncoeff, W.field_ncoeff_apply, map_nthProduct_ncoeff_apply q
      (fun s x ↦ (hncoeff a s x).symm) (fun s x ↦ (hncoeff b s x).symm) n m u]

/-- The state--field map of `W.ofSurjectiveLinearMap q hq fieldN hncoeff` is `fieldN`. -/
@[simp, grind =] theorem ofSurjectiveLinearMap_field {N : Type*} [AddCommGroup N] [Module R N]
    (q : M →ₗ[R] N) (hq : Function.Surjective q) (fieldN : V →ₗ[R] VertexOperator R N)
    (hncoeff : ∀ (a : V) (n : ℤ) (u : M), ((fieldN a)[[n]]) (q u) = q (((W.field a)[[n]]) u)) :
    (W.ofSurjectiveLinearMap q hq fieldN hncoeff).field = fieldN := by rfl
end Basic

/-! ### 2. Module Borcherds identities over arbitrary commutative rings -/

section BorcherdsIdentities
variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] (W : FormalVertexModule A M)

private lemma finite_support_of_vanish {f : ℕ → M} {K : ℕ} (hf : ∀ i : ℕ, K ≤ i → f i = 0) :
    (Function.support f).Finite :=
  (finite_toSet (range K)).subset fun i hi ↦ by
    rw [mem_coe, mem_range]; by_contra! hge; exact hi (hf i hge)

/-- Pointwise finite support of `(a_{(q+i)} b)^M_{(m+n-i)} u` over any commutative ring `R`. -/
theorem finite_support_borcherds_lhs (a b : V) (u : M) (m n q : ℤ) :
    (Function.support fun i : ℕ ↦
      ((W.field (((A.field a)[[q + i]]) b))[[m + n - i]]) u).Finite := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  exact finite_support_of_vanish (K := N + q.natAbs) fun _ _ ↦ by
    rw [hN _ (by omega), map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply]

/-- Pointwise finite support of `Ring.choose m i • (a_{(q+i)} b)^M_{(m+n-i)} u`. -/
theorem finite_support_borcherds_choose_lhs (a b : V) (u : M) (m n q : ℤ) :
    (Function.support fun i : ℕ ↦
      Ring.choose m i • ((W.field (((A.field a)[[q + i]]) b))[[m + n - i]]) u).Finite :=
  (W.finite_support_borcherds_lhs a b u m n q).subset fun _ hi h0 ↦
    hi (by dsimp only at h0 ⊢; rw [h0, smul_zero])

/-- Pointwise finite support of `(-1)^i \binom{q}{i} a^M_{(m+q-i)}(b^M_{(n+i)} u)`. -/
theorem finite_support_borcherds_rhs_first (a b : V) (u : M) (m n q : ℤ) :
    (Function.support fun i : ℕ ↦ (-1 : ℤ) ^ i • Ring.choose q i •
      ((W.field a)[[m + q - i]]) (((W.field b)[[n + i]]) u)).Finite := by
  obtain ⟨N, hN⟩ := (W.field b).exists_forall_ncoeff_apply_eq_zero u
  exact finite_support_of_vanish (K := N + n.natAbs) fun _ _ ↦ by
    rw [hN _ (by omega), map_zero, smul_zero, smul_zero]

/-- Pointwise finite support of `(-1)^i \binom{q}{i} (-1)^q b^M_{(n+q-i)}(a^M_{(m+i)} u)`. -/
theorem finite_support_borcherds_rhs_second (a b : V) (u : M) (m n q : ℤ) :
    (Function.support fun i : ℕ ↦ (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
      ((W.field b)[[n + q - i]]) (((W.field a)[[m + i]]) u)).Finite := by
  obtain ⟨N, hN⟩ := (W.field a).exists_forall_ncoeff_apply_eq_zero u
  exact finite_support_of_vanish (K := N + m.natAbs) fun _ _ ↦ by
    rw [hN _ (by omega), map_zero, smul_zero, smul_zero, smul_zero]

/-- **Module Borcherds Iterate Formula**: over any commutative ring `R`, for every `A`-module `W`,
`(a_{(q)} b)^M_{(n)} u` expands into the two `finsum` iterate series on `M`. -/
theorem borcherds_iterate (a b : V) (u : M) (q n : ℤ) :
    (((W.field (((A.field a)[[q]]) b))[[n]]) u) =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i •
        ((W.field a)[[q - i]]) (((W.field b)[[n + i]]) u)) -
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        ((W.field b)[[n + q - i]]) (((W.field a)[[(i : ℤ)]]) u) := by
  rw [W.field_ncoeff_apply, ncoeff_nthProduct_apply]

/-- Finite-cutoff form of the **Module Borcherds Iterate Formula** over `Finset.range K`. -/
theorem borcherds_iterate_eq_sum (a b : V) (u : M) (q n : ℤ)
    {K : ℕ} (hb : ∀ i : ℕ, K ≤ i → ((W.field b)[[n + i]]) u = 0)
    (ha : ∀ i : ℕ, K ≤ i → ((W.field a)[[(i : ℤ)]]) u = 0) :
    (((W.field (((A.field a)[[q]]) b))[[n]]) u) =
      ∑ i ∈ range K, (-1 : ℤ) ^ i • Ring.choose q i •
        (((W.field a)[[q - i]]) (((W.field b)[[n + i]]) u) -
          (q.negOnePow : ℤ) • ((W.field b)[[n + q - i]]) (((W.field a)[[(i : ℤ)]]) u)) := by
  rw [W.borcherds_iterate a b u q n,
    finsum_eq_sum_range_of_vanish (K := K) _ (fun i hi ↦ by
      rw [hb i hi, map_zero, smul_zero, smul_zero]),
    finsum_eq_sum_range_of_vanish (K := K) _ (fun i hi ↦ by
      rw [ha i hi, map_zero, smul_zero, smul_zero, smul_zero]), ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [smul_sub, smul_sub]

/-- **Module Borcherds / Cauchy--Jacobi Identity**: over any commutative ring `R`, holds for every
`A`-module `W`, all `a, b ∈ V`, `u ∈ M`, and `m, n, q ∈ ℤ`. -/
theorem borcherds_identity (a b : V) (u : M) (m n q : ℤ) :
    ∑ᶠ i : ℕ, Ring.choose m i • (((W.field (((A.field a)[[q + i]]) b))[[m + n - i]]) u) =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i •
        ((W.field a)[[m + q - i]]) (((W.field b)[[n + i]]) u)) -
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        ((W.field b)[[n + q - i]]) (((W.field a)[[m + i]]) u) := by
  obtain ⟨N, hN⟩ := W.exists_isLocalOfOrder a b
  simpa only [W.field_ncoeff_apply] using VertexOperator.borcherds_identity hN u m n q

/-- Finite-cutoff form of the **Module Borcherds / Cauchy--Jacobi Identity**. -/
theorem borcherds_identity_eq_sum (a b : V) (u : M) (m n q : ℤ)
    {L K : ℕ} (hab : ∀ i : ℕ, L ≤ i → ((A.field a)[[q + i]]) b = 0)
    (hb : ∀ i : ℕ, K ≤ i → ((W.field b)[[n + i]]) u = 0)
    (ha : ∀ i : ℕ, K ≤ i → ((W.field a)[[m + i]]) u = 0) :
    ∑ i ∈ range L, Ring.choose m i • (((W.field (((A.field a)[[q + i]]) b))[[m + n - i]]) u) =
      ∑ i ∈ range K, (-1 : ℤ) ^ i • Ring.choose q i •
        (((W.field a)[[m + q - i]]) (((W.field b)[[n + i]]) u) -
          (q.negOnePow : ℤ) • ((W.field b)[[n + q - i]]) (((W.field a)[[m + i]]) u)) := by
  rw [← finsum_eq_sum_range_of_vanish (K := L) _ (fun i hi ↦ by
      rw [hab i hi, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]),
    W.borcherds_identity a b u m n q,
    finsum_eq_sum_range_of_vanish (K := K) _ (fun i hi ↦ by
      rw [hb i hi, map_zero, smul_zero, smul_zero]),
    finsum_eq_sum_range_of_vanish (K := K) _ (fun i hi ↦ by
      rw [ha i hi, map_zero, smul_zero, smul_zero, smul_zero]), ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [smul_sub, smul_sub]

/-- **Module Borcherds Commutator Formula (local-order bound)** over any commutative ring `R`. -/
theorem lie_ncoeff_eq_sum_of_isLocalOfOrder {a b : V} {N : ℕ}
    (h : (W.field a).IsLocalOfOrder (W.field b) N) (m n : ℤ) :
    ⁅(W.field a)[[m]], (W.field b)[[n]]⁆ =
      ∑ j ∈ range N, Ring.choose m j • (W.field (((A.field a)[[j]]) b))[[m + n - j]] := by
  have hdelta := congrFun (congrFun h.commutatorDistribution_eq_sum_deltaTerm m) n
  rw [Ring.lie_def, ← commutatorDistribution_apply, hdelta, Finset.sum_apply m, Finset.sum_apply n]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [FormalDistribution.deltaTerm_apply, residue_mulSub_pow_commutatorDistribution,
    ← W.field_ncoeff_natCast_apply]

/-- **Module Borcherds Commutator Formula (nonnegative modes)** over any commutative ring `R`. -/
theorem lie_ncoeff_natCast (a b : V) (m : ℕ) (n : ℤ) :
    ⁅(W.field a)[[m]], (W.field b)[[n]]⁆ =
      ∑ j ∈ range (m + 1), m.choose j • (W.field (((A.field a)[[j]]) b))[[(m : ℤ) + n - j]] := by
  obtain ⟨N, hN⟩ := W.exists_isLocalOfOrder a b
  have hsub : ∑ j ∈ range (m + 1), Ring.choose (m : ℤ) j •
        (W.field (((A.field a)[[j]]) b))[[(m : ℤ) + n - j]] =
      ∑ j ∈ range (max N (m + 1)), Ring.choose (m : ℤ) j •
        (W.field (((A.field a)[[j]]) b))[[(m : ℤ) + n - j]] :=
    sum_subset (range_mono (le_max_right N (m + 1))) fun j _ hj ↦ by
      rw [mem_range, not_lt] at hj
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_smul]
  rw [W.lie_ncoeff_eq_sum_of_isLocalOfOrder (hN.mono (le_max_left N (m + 1))) m n, ← hsub]
  exact sum_congr rfl fun _ _ ↦ by rw [Ring.choose_natCast, natCast_zsmul]

/-- **Module Borcherds Commutator Formula (`finsum` form)** over any commutative ring `R`. -/
theorem lie_ncoeff_apply_eq_finsum (a b : V) (u : M) (m n : ℤ) :
    (⁅(W.field a)[[m]], (W.field b)[[n]]⁆) u =
      ∑ᶠ j : ℕ, Ring.choose m j • (((W.field (((A.field a)[[j]]) b))[[m + n - j]]) u) := by
  obtain ⟨N, hN⟩ := W.exists_isLocalOfOrder a b
  rw [W.lie_ncoeff_eq_sum_of_isLocalOfOrder hN m n, LinearMap.sum_apply,
    finsum_eq_sum_range_of_vanish (K := N) _ fun j hj ↦ by
      rw [W.field_ncoeff_natCast_apply, hN.nonnegResidueProduct_eq_zero hj, map_zero,
        Pi.zero_apply, LinearMap.zero_apply, smul_zero] ]
  exact sum_congr rfl fun _ _ ↦ LinearMap.smul_apply _ _ _

/-- **$0$-Mode Lie Action on Modules**: `[a^M_{(0)}, b^M_{(n)}] = (a_{(0)} b)^M_{(n)}`. -/
theorem lie_ncoeff_zero (a b : V) (n : ℤ) :
    ⁅(W.field a)[[0]], (W.field b)[[n]]⁆ = (W.field (((A.field a)[[0]]) b))[[n]] := by
  simpa using W.lie_ncoeff_natCast a b 0 n

/-- Pointwise $0$-mode derivation law on a vertex module. -/
theorem ncoeff_zero_ncoeff_apply (a b : V) (u : M) (n : ℤ) :
    ((W.field a)[[0]]) (((W.field b)[[n]]) u) =
      ((W.field (((A.field a)[[0]]) b))[[n]]) u + ((W.field b)[[n]]) (((W.field a)[[0]]) u) := by
  have h := LinearMap.congr_fun (W.lie_ncoeff_zero a b n) u
  rwa [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    sub_eq_iff_eq_add] at h
end BorcherdsIdentities
end FormalVertexModule

/-! ### Canonical adjoint module, zero module, pullback, and direct products -/

section SelfModule
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Algebra ℚ R]
/-- Canonical adjoint module `(V, Y)` of a formal vertex algebra over a `ℚ`-algebra `R`. -/
def FormalVertexAxioms.selfModule (A : FormalVertexAxioms R V) : FormalVertexModule A V where
  field := A.field
  field_vacuum := VertexOperator.ext_ncoeff fun n ↦ by
    rw [A.ncoeff_field_vacuum, ncoeff_scalarField, map_one]
  field_translation := A.field_translation
  exists_isLocalOfOrder := A.exists_isLocalOfOrder
  field_ncoeff_apply := FormalVertexAxioms.field_ncoeff_apply A

/-- The state--field map of `FormalVertexAxioms.selfModule A` is `A.field`. -/
@[simp, grind =] theorem FormalVertexAxioms.selfModule_field (A : FormalVertexAxioms R V) :
    (FormalVertexAxioms.selfModule A).field = A.field := by rfl
end SelfModule

namespace FormalVertexModule
section Zero
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- The canonical module structure on a subsingleton `R`-module `M`, where all fields vanish. -/
def zero (A : FormalVertexAxioms R V) (M : Type*) [AddCommGroup M] [Module R M]
    [Subsingleton M] : FormalVertexModule A M where
  field := 0
  field_vacuum := VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  field_translation _ :=
    VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  exists_isLocalOfOrder _ _ := ⟨0, isLocalOfOrder_iff.mpr fun _ _ ↦
    LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  field_ncoeff_apply _ _ _ :=
    VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- The state--field map of the zero module `zero A M` vanishes identically. -/
@[simp, grind =] theorem zero_field (A : FormalVertexAxioms R V) (M : Type*) [AddCommGroup M]
    [Module R M] [Subsingleton M] : (zero A M).field = 0 := by rfl

/-- Over a subsingleton module `M`, `FormalVertexModule A M` has a unique inhabitant. -/
instance instUniqueOfSubsingleton (A : FormalVertexAxioms R V) {M : Type*} [AddCommGroup M]
    [Module R M] [Subsingleton M] : Unique (FormalVertexModule A M) where
  default := zero A M
  uniq _ := ext_ncoeff fun _ _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _
end Zero

section Constructions
variable {R V V' V'' M M₁ M₂ : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [AddCommGroup V''] [Module R V'']
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
/-- Pullback (restriction of scalars) of an `A`-module `W` along `f : FormalVertexHom A' A`. -/
def comap {A : FormalVertexAxioms R V} {A' : FormalVertexAxioms R V'}
    (f : FormalVertexHom A' A) (W : FormalVertexModule A M) : FormalVertexModule A' M where
  field := W.field ∘ₗ f.toLinearMap
  field_vacuum := by simp [W.field_vacuum]
  field_translation a := by simp [W.field_translation]
  exists_isLocalOfOrder a b := W.exists_isLocalOfOrder (f a) (f b)
  field_ncoeff_apply a b n := by simp [W.field_ncoeff_apply]

/-- Definitional state--field map of the pullback module `W.comap f`. -/
lemma comap_def {A : FormalVertexAxioms R V} {A' : FormalVertexAxioms R V'}
    (f : FormalVertexHom A' A) (W : FormalVertexModule A M) :
    (W.comap f).field = W.field ∘ₗ f.toLinearMap := by rfl

/-- Evaluating the state--field map of `W.comap f` at `a` returns `W.field (f a)`. -/
@[simp, grind =] theorem comap_field_apply {A : FormalVertexAxioms R V}
    {A' : FormalVertexAxioms R V'} (f : FormalVertexHom A' A) (W : FormalVertexModule A M)
    (a : V') : (W.comap f).field a = W.field (f a) := by rfl

/-- Pulling back a vertex module along the identity homomorphism `FormalVertexHom.id A` gives the
same module. -/
@[simp] theorem comap_id {A : FormalVertexAxioms R V} (W : FormalVertexModule A M) :
    W.comap (FormalVertexHom.id A) = W := ext <| LinearMap.ext fun _ ↦ by simp

/-- Pulling back a vertex module along a composition of algebra homomorphisms factors through
iterated pullback. -/
@[simp] theorem comap_comp {A : FormalVertexAxioms R V} {A' : FormalVertexAxioms R V'}
    {A'' : FormalVertexAxioms R V''} (f : FormalVertexHom A' A) (g : FormalVertexHom A'' A')
    (W : FormalVertexModule A M) : W.comap (f.comp g) = (W.comap f).comap g :=
  ext <| LinearMap.ext fun _ ↦ by simp

private def prodFieldAux {A : FormalVertexAxioms R V}
    (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) (a : V) :
    VertexOperator R (M₁ × M₂) :=
  VertexOperator.ofNcoeff (fun n ↦ ((W₁.field a)[[n]]).prodMap ((W₂.field a)[[n]])) fun u ↦ by
    obtain ⟨K₁, hK₁⟩ := (W₁.field a).exists_forall_ncoeff_apply_eq_zero u.1
    obtain ⟨K₂, hK₂⟩ := (W₂.field a).exists_forall_ncoeff_apply_eq_zero u.2
    exact ⟨max K₁ K₂, fun n hn ↦ Prod.ext (hK₁ n (by omega)) (hK₂ n (by omega))⟩

private lemma fst_ncoeff_prodFieldAux {A : FormalVertexAxioms R V}
    (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) (a : V) (n : ℤ) (u : M₁ × M₂) :
    LinearMap.fst R M₁ M₂ (((prodFieldAux W₁ W₂ a)[[n]]) u) =
      ((W₁.field a)[[n]]) (LinearMap.fst R M₁ M₂ u) := by simp [prodFieldAux]

private lemma snd_ncoeff_prodFieldAux {A : FormalVertexAxioms R V}
    (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) (a : V) (n : ℤ) (u : M₁ × M₂) :
    LinearMap.snd R M₁ M₂ (((prodFieldAux W₁ W₂ a)[[n]]) u) =
      ((W₂.field a)[[n]]) (LinearMap.snd R M₁ M₂ u) := by simp [prodFieldAux]

private def prodFieldLinear {A : FormalVertexAxioms R V}
    (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) :
    V →ₗ[R] VertexOperator R (M₁ × M₂) where
  toFun := prodFieldAux W₁ W₂
  map_add' _ _ := VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦ by simp [prodFieldAux]
  map_smul' _ _ := VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦ by simp [prodFieldAux]

/-- Direct product `M₁ × M₂` of two modules over a formal vertex algebra `A`, with diagonal mode
action `a^{M₁ × M₂}_{(n)} (u₁, u₂) = (a^{M₁}_{(n)} u₁, a^{M₂}_{(n)} u₂)`. -/
def prod {A : FormalVertexAxioms R V}
    (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) :
    FormalVertexModule A (M₁ × M₂) where
  field := prodFieldLinear W₁ W₂
  field_vacuum := VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun u ↦ by
    change (((prodFieldAux W₁ W₂ A.vacuum)[[n]]) u) = _
    simp only [prodFieldAux, VertexOperator.ncoeff_ofNcoeff, W₁.ncoeff_field_vacuum,
      W₂.ncoeff_field_vacuum, ncoeff_scalarField, map_one]; split_ifs <;> rfl
  field_translation a := VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun u ↦ by
    simp [prodFieldLinear, prodFieldAux]
  exists_isLocalOfOrder a b := by
    obtain ⟨N₁, hN₁⟩ := W₁.exists_isLocalOfOrder a b
    obtain ⟨N₂, hN₂⟩ := W₂.exists_isLocalOfOrder a b
    refine ⟨max N₁ N₂, isLocalOfOrder_iff.mpr fun m n ↦ LinearMap.ext fun u ↦ Prod.ext ?_ ?_⟩
    · have hf := VertexOperator.map_localitySum_apply (LinearMap.fst R M₁ M₂)
        (fst_ncoeff_prodFieldAux W₁ W₂ a) (fst_ncoeff_prodFieldAux W₁ W₂ b) (max N₁ N₂) m n u
      rwa [isLocalOfOrder_iff.mp (hN₁.mono (le_max_left N₁ N₂)) m n, LinearMap.zero_apply] at hf
    · have hs := VertexOperator.map_localitySum_apply (LinearMap.snd R M₁ M₂)
        (snd_ncoeff_prodFieldAux W₁ W₂ a) (snd_ncoeff_prodFieldAux W₁ W₂ b) (max N₁ N₂) m n u
      rwa [isLocalOfOrder_iff.mp (hN₂.mono (le_max_right N₁ N₂)) m n, LinearMap.zero_apply] at hs
  field_ncoeff_apply a b n := VertexOperator.ext_ncoeff fun m ↦ LinearMap.ext fun u ↦ Prod.ext
    (by simpa [prodFieldLinear, prodFieldAux, W₁.field_ncoeff_apply] using
      (map_nthProduct_ncoeff_apply (LinearMap.fst R M₁ M₂)
        (fst_ncoeff_prodFieldAux W₁ W₂ a) (fst_ncoeff_prodFieldAux W₁ W₂ b) n m u).symm)
    (by simpa [prodFieldLinear, prodFieldAux, W₂.field_ncoeff_apply] using
      (map_nthProduct_ncoeff_apply (LinearMap.snd R M₁ M₂)
        (snd_ncoeff_prodFieldAux W₁ W₂ a) (snd_ncoeff_prodFieldAux W₁ W₂ b) n m u).symm)

/-- Normalized mode endomorphisms on `W₁.prod W₂` act as the product of componentwise modes. -/
lemma prod_def {A : FormalVertexAxioms R V}
    (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) (a : V) (n : ℤ) :
    ((W₁.prod W₂).field a)[[n]] = ((W₁.field a)[[n]]).prodMap ((W₂.field a)[[n]]) := by
  simp [prod, prodFieldLinear, prodFieldAux]

/-- Pointwise evaluation of a normalized mode on the direct product module `W₁.prod W₂`. -/
@[simp, grind =] theorem ncoeff_prod_field_apply {A : FormalVertexAxioms R V}
    (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) (a : V) (n : ℤ) (u : M₁ × M₂) :
    (((W₁.prod W₂).field a)[[n]]) u = (((W₁.field a)[[n]]) u.1, ((W₂.field a)[[n]]) u.2) := by
  simp [prod_def]
end Constructions
end FormalVertexModule

/-! ### 3. Homomorphisms, equivalences, and linear transport -/

/-- An `R`-linear homomorphism `φ : M₁ → M₂` between modules over a formal vertex algebra `A`,
intertwining all normalized field modes `φ(a^{M₁}_{(n)} u) = a^{M₂}_{(n)} φ(u)`. -/
structure FormalVertexModuleHom {R V M₁ M₂ : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {A : FormalVertexAxioms R V} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) extends M₁ →ₗ[R] M₂ where
  /-- Mode-intertwining law `φ(a^{M₁}_{(n)} u) = a^{M₂}_{(n)} φ(u)`. -/
  map_ncoeff' : ∀ (a : V) (n : ℤ) (u : M₁),
    toLinearMap (((W₁.field a)[[n]]) u) = ((W₂.field a)[[n]]) (toLinearMap u)

namespace FormalVertexModuleHom
section Basic
variable {R V M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V}
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  {W₁ : FormalVertexModule A M₁} {W₂ : FormalVertexModule A M₂} {W₃ : FormalVertexModule A M₃}

/-- Coercion of `PaperLib.Algebra.Vertex.FormalVertexModuleHom` to a function on underlying
modules. -/
instance instFunLike : FunLike (FormalVertexModuleHom W₁ W₂) M₁ M₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `R`-linear map class instance for `PaperLib.Algebra.Vertex.FormalVertexModuleHom`. -/
instance instLinearMapClass : LinearMapClass (FormalVertexModuleHom W₁ W₂) R M₁ M₂ where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Coercing `f.toLinearMap` to a function agrees with coercing `f` directly. -/
@[simp, grind =] theorem coe_toLinearMap (f : FormalVertexModuleHom W₁ W₂) : ⇑f.toLinearMap = f :=
  rfl

/-- Applying `⟨f, hnc⟩ : FormalVertexModuleHom W₁ W₂` agrees with `f`. -/
@[simp, grind =] theorem coe_mk (f : M₁ →ₗ[R] M₂) (hnc) :
    ⇑(⟨f, hnc⟩ : FormalVertexModuleHom W₁ W₂) = f := rfl

/-- Two module homomorphisms with the same underlying linear map are equal. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : FormalVertexModuleHom W₁ W₂ → M₁ →ₗ[R] M₂) :=
  fun _ _ h ↦ DFunLike.ext _ _ (LinearMap.congr_fun h)

/-- Extensionality for formal vertex module homomorphisms by pointwise evaluation. -/
@[ext] theorem ext {f g : FormalVertexModuleHom W₁ W₂} (h : ∀ u : M₁, f u = g u) : f = g :=
  DFunLike.ext f g h

/-- Formal vertex module homomorphisms intertwine all normalized field modes. -/
@[simp, grind =] theorem map_ncoeff (f : FormalVertexModuleHom W₁ W₂) (a : V) (n : ℤ) (u : M₁) :
    f (((W₁.field a)[[n]]) u) = ((W₂.field a)[[n]]) (f u) := f.map_ncoeff' a n u

/-- Linear-map composition form of mode intertwining for `FormalVertexModuleHom`. -/
theorem toLinearMap_comp_ncoeff (f : FormalVertexModuleHom W₁ W₂) (a : V) (n : ℤ) :
    f.toLinearMap ∘ₗ (W₁.field a)[[n]] = (W₂.field a)[[n]] ∘ₗ f.toLinearMap := by
  ext u; exact f.map_ncoeff a n u

/-- Zero homomorphism between modules over a formal vertex algebra. -/
instance instZero : Zero (FormalVertexModuleHom W₁ W₂) := ⟨⟨0, fun _ _ _ ↦ by simp⟩⟩

/-- Evaluating the zero module homomorphism at any element yields `0`. -/
@[simp, grind =] theorem zero_apply (u : M₁) : (0 : FormalVertexModuleHom W₁ W₂) u = 0 := by rfl

/-- The underlying linear map of the zero module homomorphism is `0`. -/
@[simp] theorem toLinearMap_zero : (0 : FormalVertexModuleHom W₁ W₂).toLinearMap = 0 := by rfl

variable (W₁) in
/-- Identity homomorphism on a vertex module `W₁`. -/
def id : FormalVertexModuleHom W₁ W₁ := ⟨LinearMap.id, fun _ _ _ ↦ rfl⟩

/-- The underlying linear map of `FormalVertexModuleHom.id W₁` is `LinearMap.id`. -/
lemma id_def (W₁ : FormalVertexModule A M₁) :
    (FormalVertexModuleHom.id W₁).toLinearMap = LinearMap.id := by rfl

/-- Evaluating `FormalVertexModuleHom.id W₁` on `u` returns `u`. -/
@[simp, grind =] theorem id_apply (u : M₁) : FormalVertexModuleHom.id W₁ u = u := by rfl

/-- Composition of formal vertex module homomorphisms. -/
def comp (g : FormalVertexModuleHom W₂ W₃) (f : FormalVertexModuleHom W₁ W₂) :
    FormalVertexModuleHom W₁ W₃ := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun _ _ _ ↦ by simp⟩

/-- The underlying linear map of `g.comp f` is `g.toLinearMap ∘ₗ f.toLinearMap`. -/
lemma comp_def (g : FormalVertexModuleHom W₂ W₃) (f : FormalVertexModuleHom W₁ W₂) :
    (g.comp f).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := by rfl

/-- Evaluating `g.comp f` at `u` yields `g (f u)`. -/
@[simp, grind =] theorem comp_apply (g : FormalVertexModuleHom W₂ W₃)
    (f : FormalVertexModuleHom W₁ W₂) (u : M₁) : g.comp f u = g (f u) := by rfl

/-- Right identity law for composition of formal vertex module homomorphisms. -/
@[simp] theorem comp_id (f : FormalVertexModuleHom W₁ W₂) :
    f.comp (FormalVertexModuleHom.id W₁) = f := by ext u; rfl

/-- Left identity law for composition of formal vertex module homomorphisms. -/
@[simp] theorem id_comp (f : FormalVertexModuleHom W₁ W₂) :
    (FormalVertexModuleHom.id W₂).comp f = f := by ext u; rfl

/-- Composition of formal vertex module homomorphisms is associative. -/
theorem comp_assoc {M₄ : Type*} [AddCommGroup M₄] [Module R M₄]
    {W₄ : FormalVertexModule A M₄} (h : FormalVertexModuleHom W₃ W₄)
    (g : FormalVertexModuleHom W₂ W₃) (f : FormalVertexModuleHom W₁ W₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext u; rfl

variable (W₁ W₂) in
/-- First projection `W₁.prod W₂ → W₁` as a `FormalVertexModuleHom`. -/
def fst : FormalVertexModuleHom (W₁.prod W₂) W₁ := ⟨LinearMap.fst R M₁ M₂, fun _ _ _ ↦ by simp⟩

/-- The underlying linear map of `fst W₁ W₂` is `LinearMap.fst R M₁ M₂`. -/
lemma fst_def (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) :
    (fst W₁ W₂).toLinearMap = LinearMap.fst R M₁ M₂ := by rfl

/-- Evaluating `fst W₁ W₂` at `(u₁, u₂)` yields `u₁`. -/
@[simp, grind =] theorem fst_apply (u : M₁ × M₂) : fst W₁ W₂ u = u.1 := by rfl

variable (W₁ W₂) in
/-- Second projection `W₁.prod W₂ → W₂` as a `FormalVertexModuleHom`. -/
def snd : FormalVertexModuleHom (W₁.prod W₂) W₂ := ⟨LinearMap.snd R M₁ M₂, fun _ _ _ ↦ by simp⟩

/-- The underlying linear map of `snd W₁ W₂` is `LinearMap.snd R M₁ M₂`. -/
lemma snd_def (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) :
    (snd W₁ W₂).toLinearMap = LinearMap.snd R M₁ M₂ := by rfl

/-- Evaluating `snd W₁ W₂` at `(u₁, u₂)` yields `u₂`. -/
@[simp, grind =] theorem snd_apply (u : M₁ × M₂) : snd W₁ W₂ u = u.2 := by rfl

variable (W₁ W₂) in
/-- Left inclusion `W₁ → W₁.prod W₂` as a `FormalVertexModuleHom`. -/
def inl : FormalVertexModuleHom W₁ (W₁.prod W₂) := ⟨LinearMap.inl R M₁ M₂, fun _ _ _ ↦ by simp⟩

/-- The underlying linear map of `inl W₁ W₂` is `LinearMap.inl R M₁ M₂`. -/
lemma inl_def (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) :
    (inl W₁ W₂).toLinearMap = LinearMap.inl R M₁ M₂ := by rfl

/-- Evaluating `inl W₁ W₂` at `u` yields `(u, 0)`. -/
@[simp, grind =] theorem inl_apply (u : M₁) : inl W₁ W₂ u = (u, 0) := by rfl

variable (W₁ W₂) in
/-- Right inclusion `W₂ → W₁.prod W₂` as a `FormalVertexModuleHom`. -/
def inr : FormalVertexModuleHom W₂ (W₁.prod W₂) := ⟨LinearMap.inr R M₁ M₂, fun _ _ _ ↦ by simp⟩

/-- The underlying linear map of `inr W₁ W₂` is `LinearMap.inr R M₁ M₂`. -/
lemma inr_def (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) :
    (inr W₁ W₂).toLinearMap = LinearMap.inr R M₁ M₂ := by rfl

/-- Evaluating `inr W₁ W₂` at `u` yields `(0, u)`. -/
@[simp, grind =] theorem inr_apply (u : M₂) : inr W₁ W₂ u = (0, u) := by rfl

/-- Universal product morphism into `W₂.prod W₃` built from a pair of module homomorphisms. -/
def prod (f : FormalVertexModuleHom W₁ W₂) (g : FormalVertexModuleHom W₁ W₃) :
    FormalVertexModuleHom W₁ (W₂.prod W₃) :=
  ⟨f.toLinearMap.prod g.toLinearMap, fun _ _ _ ↦ by simp [f.map_ncoeff, g.map_ncoeff]⟩

/-- The underlying linear map of `f.prod g` is `f.toLinearMap.prod g.toLinearMap`. -/
lemma prod_def (f : FormalVertexModuleHom W₁ W₂) (g : FormalVertexModuleHom W₁ W₃) :
    (f.prod g).toLinearMap = f.toLinearMap.prod g.toLinearMap := by rfl

/-- Evaluating `f.prod g` at `u` yields `(f u, g u)`. -/
@[simp, grind =] theorem prod_apply (f : FormalVertexModuleHom W₁ W₂)
    (g : FormalVertexModuleHom W₁ W₃) (u : M₁) : f.prod g u = (f u, g u) := by rfl
end Basic
end FormalVertexModuleHom

/-- An `R`-linear isomorphism `M₁ ≃ₗ[R] M₂` between modules over a formal vertex algebra `A`,
intertwining all normalized field modes. -/
structure FormalVertexModuleEquiv {R V M₁ M₂ : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {A : FormalVertexAxioms R V} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (W₁ : FormalVertexModule A M₁) (W₂ : FormalVertexModule A M₂) extends M₁ ≃ₗ[R] M₂ where
  /-- Mode-intertwining law `e(a^{M₁}_{(n)} u) = a^{M₂}_{(n)} e(u)`. -/
  map_ncoeff' : ∀ (a : V) (n : ℤ) (u : M₁),
    toLinearEquiv (((W₁.field a)[[n]]) u) = ((W₂.field a)[[n]]) (toLinearEquiv u)

namespace FormalVertexModuleEquiv
section Basic
variable {R V M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V}
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  {W₁ : FormalVertexModule A M₁} {W₂ : FormalVertexModule A M₂} {W₃ : FormalVertexModule A M₃}

/-- `EquivLike` instance for `PaperLib.Algebra.Vertex.FormalVertexModuleEquiv`. -/
instance instEquivLike : EquivLike (FormalVertexModuleEquiv W₁ W₂) M₁ M₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `R`-linear equivalence class instance for `PaperLib.Algebra.Vertex.FormalVertexModuleEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (FormalVertexModuleEquiv W₁ W₂) R M₁ M₂ where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

/-- Coercing `e.toLinearEquiv` to a function agrees with coercing `e` directly. -/
@[simp, grind =] theorem coe_toLinearEquiv (e : FormalVertexModuleEquiv W₁ W₂) :
    ⇑e.toLinearEquiv = e := rfl

/-- Applying `⟨e, hnc⟩ : FormalVertexModuleEquiv W₁ W₂` agrees with `e`. -/
@[simp, grind =] theorem coe_mk (e : M₁ ≃ₗ[R] M₂) (hnc) :
    ⇑(⟨e, hnc⟩ : FormalVertexModuleEquiv W₁ W₂) = e := rfl

/-- Two module equivalences with the same underlying linear equivalence are equal. -/
theorem toLinearEquiv_injective :
    Function.Injective (toLinearEquiv : FormalVertexModuleEquiv W₁ W₂ → M₁ ≃ₗ[R] M₂) :=
  fun _ _ h ↦ DFunLike.ext _ _ (LinearEquiv.congr_fun h)

/-- Extensionality for formal vertex module equivalences by pointwise evaluation. -/
@[ext] theorem ext {e₁ e₂ : FormalVertexModuleEquiv W₁ W₂} (h : ∀ u : M₁, e₁ u = e₂ u) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- View a `FormalVertexModuleEquiv` as a `FormalVertexModuleHom`. -/
def toFormalVertexModuleHom (e : FormalVertexModuleEquiv W₁ W₂) : FormalVertexModuleHom W₁ W₂ :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_ncoeff'⟩

/-- The underlying linear map of `e.toFormalVertexModuleHom` is `e.toLinearEquiv.toLinearMap`. -/
lemma toFormalVertexModuleHom_def (e : FormalVertexModuleEquiv W₁ W₂) :
    e.toFormalVertexModuleHom.toLinearMap = e.toLinearEquiv.toLinearMap := by rfl

/-- Coercing `e.toFormalVertexModuleHom` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toFormalVertexModuleHom (e : FormalVertexModuleEquiv W₁ W₂) :
    ⇑e.toFormalVertexModuleHom = e := by rfl

/-- Formal vertex module equivalences intertwine all normalized field modes. -/
@[simp, grind =] theorem map_ncoeff (e : FormalVertexModuleEquiv W₁ W₂) (a : V) (n : ℤ) (u : M₁) :
    e (((W₁.field a)[[n]]) u) = ((W₂.field a)[[n]]) (e u) := e.map_ncoeff' a n u

variable (W₁) in
/-- Identity equivalence on a vertex module `W₁`. -/
def refl : FormalVertexModuleEquiv W₁ W₁ := ⟨LinearEquiv.refl R M₁, fun _ _ _ ↦ rfl⟩

/-- The underlying linear equivalence of `FormalVertexModuleEquiv.refl W₁` is
`LinearEquiv.refl R M₁`. -/
lemma refl_def (W₁ : FormalVertexModule A M₁) :
    (FormalVertexModuleEquiv.refl W₁).toLinearEquiv = LinearEquiv.refl R M₁ := by rfl

/-- Evaluating `FormalVertexModuleEquiv.refl W₁` on `u` returns `u`. -/
@[simp, grind =] theorem refl_apply (u : M₁) : FormalVertexModuleEquiv.refl W₁ u = u := by rfl

/-- Inverse of a formal vertex module equivalence. -/
def symm (e : FormalVertexModuleEquiv W₁ W₂) : FormalVertexModuleEquiv W₂ W₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_ncoeff' a n w := e.toLinearEquiv.injective <| by
    rw [LinearEquiv.apply_symm_apply, coe_toLinearEquiv, e.map_ncoeff,
      ← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]

/-- The underlying linear equivalence of `e.symm` is `e.toLinearEquiv.symm`. -/
lemma symm_def (e : FormalVertexModuleEquiv W₁ W₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := by rfl

/-- Left inverse cancellation for a formal vertex module equivalence. -/
@[simp, grind =] theorem symm_apply_apply (e : FormalVertexModuleEquiv W₁ W₂) (u : M₁) :
    e.symm (e u) = u := e.toLinearEquiv.symm_apply_apply u

/-- Right inverse cancellation for a formal vertex module equivalence. -/
@[simp, grind =] theorem apply_symm_apply (e : FormalVertexModuleEquiv W₁ W₂) (w : M₂) :
    e (e.symm w) = w := e.toLinearEquiv.apply_symm_apply w

/-- Taking the inverse of a formal vertex module equivalence twice recovers the original. -/
@[simp] theorem symm_symm (e : FormalVertexModuleEquiv W₁ W₂) : e.symm.symm = e := by ext u; rfl

/-- The inverse of the identity formal vertex module equivalence is itself. -/
@[simp] theorem symm_refl :
    (FormalVertexModuleEquiv.refl W₁).symm = FormalVertexModuleEquiv.refl W₁ := by ext u; rfl

/-- Composition of formal vertex module equivalences in diagrammatic order. -/
def trans (e₁ : FormalVertexModuleEquiv W₁ W₂) (e₂ : FormalVertexModuleEquiv W₂ W₃) :
    FormalVertexModuleEquiv W₁ W₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ _ ↦ by simp⟩

/-- The underlying linear equivalence of `e₁.trans e₂` is
`e₁.toLinearEquiv.trans e₂.toLinearEquiv`. -/
lemma trans_def (e₁ : FormalVertexModuleEquiv W₁ W₂) (e₂ : FormalVertexModuleEquiv W₂ W₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := by rfl

/-- Evaluating `e₁.trans e₂` at `u` yields `e₂ (e₁ u)`. -/
@[simp, grind =] theorem trans_apply (e₁ : FormalVertexModuleEquiv W₁ W₂)
    (e₂ : FormalVertexModuleEquiv W₂ W₃) (u : M₁) : e₁.trans e₂ u = e₂ (e₁ u) := by rfl

/-- Left identity law for diagrammatic composition of formal vertex module equivalences. -/
@[simp] theorem refl_trans (e : FormalVertexModuleEquiv W₁ W₂) :
    (FormalVertexModuleEquiv.refl W₁).trans e = e := by ext u; rfl

/-- Right identity law for diagrammatic composition of formal vertex module equivalences. -/
@[simp] theorem trans_refl (e : FormalVertexModuleEquiv W₁ W₂) :
    e.trans (FormalVertexModuleEquiv.refl W₂) = e := by ext u; rfl

/-- Composition of formal vertex module equivalences is associative. -/
theorem trans_assoc {M₄ : Type*} [AddCommGroup M₄] [Module R M₄]
    {W₄ : FormalVertexModule A M₄} (e₁ : FormalVertexModuleEquiv W₁ W₂)
    (e₂ : FormalVertexModuleEquiv W₂ W₃) (e₃ : FormalVertexModuleEquiv W₃ W₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext u; rfl

/-- Composing a formal vertex module equivalence with its inverse yields the identity. -/
@[simp] theorem self_trans_symm (e : FormalVertexModuleEquiv W₁ W₂) :
    e.trans e.symm = FormalVertexModuleEquiv.refl W₁ := by ext u; simp

/-- Composing the inverse of a formal vertex module equivalence with itself yields the identity. -/
@[simp] theorem symm_trans_self (e : FormalVertexModuleEquiv W₁ W₂) :
    e.symm.trans e = FormalVertexModuleEquiv.refl W₂ := by ext w; simp

/-- Upgrade any bijective `FormalVertexModuleHom` to a `FormalVertexModuleEquiv`. -/
def ofBijective (f : FormalVertexModuleHom W₁ W₂) (hf : Function.Bijective f) :
    FormalVertexModuleEquiv W₁ W₂ := ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_ncoeff⟩

/-- The underlying linear equivalence of `ofBijective f hf` is
`LinearEquiv.ofBijective f.toLinearMap hf`. -/
lemma ofBijective_def (f : FormalVertexModuleHom W₁ W₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toLinearEquiv = LinearEquiv.ofBijective f.toLinearMap hf := by rfl

/-- Applying `ofBijective f hf` agrees pointwise with `f`. -/
@[simp, grind =] theorem ofBijective_apply (f : FormalVertexModuleHom W₁ W₂)
    (hf : Function.Bijective f) (u : M₁) : ofBijective f hf u = f u := by rfl

/-- Forgetting invertibility of `ofBijective f hf` recovers `f`. -/
@[simp] theorem toFormalVertexModuleHom_ofBijective (f : FormalVertexModuleHom W₁ W₂)
    (hf : Function.Bijective f) : (ofBijective f hf).toFormalVertexModuleHom = f := by ext u; rfl

/-- Left inverse cancellation for `ofBijective f hf`. -/
@[simp, grind =] theorem ofBijective_symm_apply_apply (f : FormalVertexModuleHom W₁ W₂)
    (hf : Function.Bijective f) (u : M₁) : (ofBijective f hf).symm (f u) = u :=
  (ofBijective f hf).symm_apply_apply u

/-- Right inverse cancellation for `ofBijective f hf`. -/
@[simp, grind =] theorem apply_ofBijective_symm_apply (f : FormalVertexModuleHom W₁ W₂)
    (hf : Function.Bijective f) (w : M₂) : f ((ofBijective f hf).symm w) = w :=
  (ofBijective f hf).apply_symm_apply w
end Basic
end FormalVertexModuleEquiv

namespace FormalVertexModule
section Congr
variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private def congrFieldLinear (W : FormalVertexModule A M) (e : M ≃ₗ[R] N) :
    V →ₗ[R] VertexOperator R N where
  toFun a := VertexOperator.ofNcoeff
    (fun n ↦ e.toLinearMap ∘ₗ (W.field a)[[n]] ∘ₗ e.symm.toLinearMap) fun x ↦ by
      obtain ⟨K, hK⟩ := (W.field a).exists_forall_ncoeff_apply_eq_zero (e.symm x)
      exact ⟨K, fun n hn ↦ by simp [hK n hn]⟩
  map_add' _ _ := VertexOperator.ext_ncoeff fun _ ↦ by ext; simp
  map_smul' _ _ := VertexOperator.ext_ncoeff fun _ ↦ by ext; simp

/-- Transport a vertex module structure `W` on `M` across `e : M ≃ₗ[R] N`. -/
def congr (W : FormalVertexModule A M) (e : M ≃ₗ[R] N) : FormalVertexModule A N :=
  W.ofSurjectiveLinearMap e.toLinearMap e.surjective (congrFieldLinear W e) fun _ _ _ ↦ by
    simp [congrFieldLinear]

/-- Definitional mode formula for the transported vertex module `W.congr e`. -/
lemma congr_def (W : FormalVertexModule A M) (e : M ≃ₗ[R] N) (a : V) (n : ℤ) :
    ((W.congr e).field a)[[n]] = e.toLinearMap ∘ₗ (W.field a)[[n]] ∘ₗ e.symm.toLinearMap := by
  simp [congr, congrFieldLinear]

/-- Normalized field modes of `W.congr e` conjugate those of `W` by `e`. -/
@[simp, grind =] theorem ncoeff_congr_field_apply (W : FormalVertexModule A M) (e : M ≃ₗ[R] N)
    (a : V) (n : ℤ) (x : N) :
    (((W.congr e).field a)[[n]]) x = e (((W.field a)[[n]]) (e.symm x)) := by simp [congr_def]

/-- Canonical `FormalVertexModuleEquiv` between `W` and its linear transport `W.congr e`. -/
def congrEquiv (W : FormalVertexModule A M) (e : M ≃ₗ[R] N) :
    FormalVertexModuleEquiv W (W.congr e) := ⟨e, fun _ _ _ ↦ by simp⟩

/-- The underlying linear equivalence of `W.congrEquiv e` is `e`. -/
lemma congrEquiv_def (W : FormalVertexModule A M) (e : M ≃ₗ[R] N) :
    (W.congrEquiv e).toLinearEquiv = e := by rfl

/-- Applying `W.congrEquiv e` to `u` returns `e u`. -/
@[simp, grind =] theorem congrEquiv_apply (W : FormalVertexModule A M) (e : M ≃ₗ[R] N) (u : M) :
    W.congrEquiv e u = e u := by rfl

/-- Applying `(W.congrEquiv e).symm` to `x` returns `e.symm x`. -/
@[simp, grind =] theorem congrEquiv_symm_apply (W : FormalVertexModule A M) (e : M ≃ₗ[R] N)
    (x : N) : (W.congrEquiv e).symm x = e.symm x := by rfl
end Congr
end FormalVertexModule

end PaperLib.Algebra.Vertex
