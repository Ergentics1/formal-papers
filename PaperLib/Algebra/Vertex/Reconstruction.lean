module

public import PaperLib.Algebra.Vertex.Hasse
public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.Algebra.Vertex.Commutative

import PaperLib.Algebra.Vertex.Dong

/-!
# Existence and Reconstruction of Formal Vertex Algebras

This module establishes the Existence and Reconstruction Theorem of Frenkel--Kac--Segal and Kac for
formal vertex algebras (`TauCeti.FormalVertexAxioms`) over a $\mathbb{Q}$-algebra $R$, extending
`PaperLib.Algebra.Vertex.Dong` and `TauCeti.Algebra.Vertex`:

1. **Negative-mode monomial span (`VertexOperator.negModeSpan`)**: over an arbitrary commutative
   ring $R$, defines the smallest $R$-submodule of $V$ containing a distinguished vector
   $\lvert 0 \rangle \in V$ and closed under all negative field modes $F^i_{(-k-1)}$
   ($i \in \iota$, $k \in \mathbb{N}$), together with its structural induction principle,
   upper-bound characterizations, and identification with the $R$-linear span of iterated
   negative-mode monomials (`VertexOperator.negModeSpan_eq_span_monomials`).
2. **Creation identity over $\mathbb{Q}$-algebras**:
   `TauCeti.FormalVertexAxioms.ncoeff_field_apply_vacuum_neg_succ` expresses
   $a_{(-k-1)} \lvert 0 \rangle = \frac{1}{k!} T^k a$ over any $\mathbb{Q}$-algebra $R$ directly
   via `algebraMap ℚ R`.
3. **Existence, monomial formula, and uniqueness
   (`TauCeti.FormalVertexAxioms.ofGeneratingFields`)**: constructs a formal vertex algebra
   $(V, \lvert 0 \rangle, T, Y)$ over a $\mathbb{Q}$-algebra $R$ from an indexed family of
   $T$-translation-covariant, vacuum-regular, pairwise mutually local formal fields whose
   negative-mode monomials on $\lvert 0 \rangle$ span $V$. Proves generator recovery
   $Y(F^i_{(-1)} \lvert 0 \rangle, z) = F^i(z)$, recursive negative-mode action
   $Y(F^i_{(-k-1)} v, z) = F^i_{(-k-1)} Y(v, z)$, the iterated $n$-th product formula on spanning
   monomials (`TauCeti.FormalVertexAxioms.ofGeneratingFields_field_foldr`), and uniqueness
   (`TauCeti.FormalVertexAxioms.eq_ofGeneratingFields`,
   `TauCeti.FormalVertexAxioms.existsUnique_ofGeneratingFields`) via Dong's Lemma and Goddard's
   uniqueness theorem.
4. **Differential polynomial reconstruction witness**: reconstructs the commutative differential
   formal vertex algebra $(\mathbb{Q}[X], 1, \mathrm{d}/\mathrm{d}X)$ from the single generating
   field $Y(X, z) = (X + z) \cdot$ (`TauCeti.FormalVertexAxioms.polynomialGenField`), paired with
   nontrivial positive and negative spanning witnesses on $\mathbb{Q}[X]$.

## Main declarations

- `VertexOperator.negModeSpan`, `VertexOperator.negModeSpan_le`,
  `VertexOperator.negModeSpan_le_iff`, `VertexOperator.negModeSpan_induction`,
  `VertexOperator.negModeSpan_eq_top_iff`, `VertexOperator.negModeSpan_eq_span_monomials`,
  `VertexOperator.negModeSpan_zero`
- `TauCeti.FormalVertexAxioms.ncoeff_field_apply_vacuum_neg_succ`
- `TauCeti.FormalVertexAxioms.ofGeneratingFields`,
  `TauCeti.FormalVertexAxioms.ofGeneratingFields_vacuum`,
  `TauCeti.FormalVertexAxioms.ofGeneratingFields_translation`,
  `TauCeti.FormalVertexAxioms.ofGeneratingFields_field_vacuum`,
  `TauCeti.FormalVertexAxioms.ofGeneratingFields_field_gen`,
  `TauCeti.FormalVertexAxioms.ofGeneratingFields_field_ncoeff_neg_succ`,
  `TauCeti.FormalVertexAxioms.ofGeneratingFields_field_ncoeff_neg_one`,
  `TauCeti.FormalVertexAxioms.ofGeneratingFields_field_foldr`,
  `TauCeti.FormalVertexAxioms.eq_ofGeneratingFields`,
  `TauCeti.FormalVertexAxioms.existsUnique_ofGeneratingFields`
- `TauCeti.FormalVertexAxioms.polynomialGenField`,
  `TauCeti.FormalVertexAxioms.negModeSpan_polynomialGenField`,
  `TauCeti.FormalVertexAxioms.polynomial_X_notMem_negModeSpan_zero`,
  `TauCeti.FormalVertexAxioms.ofGeneratingFields_polynomialGenField`
-/

public section

noncomputable section

open Finset
open scoped VertexOperator

namespace VertexOperator

/-! ### 1. Negative-mode monomial span (`VertexOperator.negModeSpan`) -/

section NegModeSpan

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The smallest $R$-submodule of $V$ containing `vacuum` and closed under all negative modes
`(F i)[[-(k : ℤ) - 1]]` for `i : ι` and `k : ℕ`. -/
def negModeSpan (vacuum : V) (F : ι → VertexOperator R V) : Submodule R V :=
  sInf {W : Submodule R V |
    vacuum ∈ W ∧ ∀ (i : ι) (k : ℕ) ⦃v : V⦄, v ∈ W → ((F i)[[-(k : ℤ) - 1]]) v ∈ W}

/-- Unfolding lemma expressing `VertexOperator.negModeSpan vacuum F` as the infimum of all
$R$-submodules containing `vacuum` and closed under negative modes of `F`. -/
theorem negModeSpan_def (vacuum : V) (F : ι → VertexOperator R V) :
    negModeSpan vacuum F = sInf {W : Submodule R V |
      vacuum ∈ W ∧ ∀ (i : ι) (k : ℕ) ⦃v : V⦄, v ∈ W → ((F i)[[-(k : ℤ) - 1]]) v ∈ W} := by
  rfl

/-- The distinguished vector `vacuum` belongs to `VertexOperator.negModeSpan vacuum F`. -/
@[simp]
theorem vacuum_mem_negModeSpan (vacuum : V) (F : ι → VertexOperator R V) :
    vacuum ∈ negModeSpan vacuum F :=
  Submodule.mem_sInf.mpr fun _ hW ↦ hW.1

/-- `VertexOperator.negModeSpan` is closed under every negative mode `(F i)[[-(k : ℤ) - 1]]`. -/
theorem ncoeff_neg_succ_mem_negModeSpan {vacuum : V} {F : ι → VertexOperator R V}
    (i : ι) (k : ℕ) {v : V} (hv : v ∈ negModeSpan vacuum F) :
    ((F i)[[-(k : ℤ) - 1]]) v ∈ negModeSpan vacuum F :=
  Submodule.mem_sInf.mpr fun W hW ↦ hW.2 i k (Submodule.mem_sInf.mp hv W hW)

/-- `VertexOperator.negModeSpan` is closed under `(F i)[[n]]` for every negative integer `n < 0`. -/
theorem ncoeff_mem_negModeSpan_of_neg {vacuum : V} {F : ι → VertexOperator R V}
    (i : ι) {n : ℤ} (hn : n < 0) {v : V} (hv : v ∈ negModeSpan vacuum F) :
    ((F i)[[n]]) v ∈ negModeSpan vacuum F := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast] at hn; omega
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega]
    exact ncoeff_neg_succ_mem_negModeSpan i k hv

/-- Any $R$-submodule containing `vacuum` and closed under negative modes of `F` contains
`VertexOperator.negModeSpan vacuum F`. -/
theorem negModeSpan_le {vacuum : V} {F : ι → VertexOperator R V} {W : Submodule R V}
    (hvac : vacuum ∈ W)
    (hmode : ∀ (i : ι) (k : ℕ) ⦃v : V⦄, v ∈ W → ((F i)[[-(k : ℤ) - 1]]) v ∈ W) :
    negModeSpan vacuum F ≤ W :=
  sInf_le ⟨hvac, hmode⟩

/-- Structural induction principle for `VertexOperator.negModeSpan`. -/
@[elab_as_elim]
theorem negModeSpan_induction {vacuum : V} {F : ι → VertexOperator R V} {v : V}
    (hv : v ∈ negModeSpan vacuum F) {p : V → Prop}
    (hvac : p vacuum) (hzero : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (r : R) (x : V), p x → p (r • x))
    (hmode : ∀ (i : ι) (k : ℕ) (x : V), p x → p (((F i)[[-(k : ℤ) - 1]]) x)) :
    p v :=
  let W : Submodule R V :=
    { carrier := {x | p x}
      zero_mem' := hzero
      add_mem' := fun hx hy ↦ hadd _ _ hx hy
      smul_mem' := fun r {x} hx ↦ hsmul r x hx }
  show v ∈ W from negModeSpan_le hvac (fun i k x hx ↦ hmode i k x hx) hv

/-- `VertexOperator.negModeSpan vacuum F` equals `⊤` if and only if every negative-mode-closed
$R$-submodule containing `vacuum` equals `⊤`. -/
theorem negModeSpan_eq_top_iff {vacuum : V} {F : ι → VertexOperator R V} :
    negModeSpan vacuum F = ⊤ ↔
      ∀ W : Submodule R V, vacuum ∈ W →
        (∀ (i : ι) (k : ℕ) ⦃v : V⦄, v ∈ W → ((F i)[[-(k : ℤ) - 1]]) v ∈ W) → W = ⊤ :=
  ⟨fun h _ hvac hmode ↦ top_unique (h ▸ negModeSpan_le hvac hmode),
    fun h ↦ h (negModeSpan vacuum F) (vacuum_mem_negModeSpan vacuum F)
      fun i k _ hv ↦ ncoeff_neg_succ_mem_negModeSpan i k hv⟩

/-- Every iterated negative-mode monomial
$F^{i_1}_{(-k_1-1)} \cdots F^{i_r}_{(-k_r-1)} \lvert 0 \rangle$ belongs to
`VertexOperator.negModeSpan vacuum F`. -/
@[simp]
theorem foldr_ncoeff_neg_succ_mem_negModeSpan (vacuum : V) (F : ι → VertexOperator R V)
    (L : List (ι × ℕ)) :
    L.foldr (fun ik v ↦ ((F ik.1)[[-(ik.2 : ℤ) - 1]]) v) vacuum ∈ negModeSpan vacuum F := by
  induction L with
  | nil => exact vacuum_mem_negModeSpan vacuum F
  | cons ik L ih => exact ncoeff_neg_succ_mem_negModeSpan ik.1 ik.2 ih

/-- `VertexOperator.negModeSpan vacuum F` equals the $R$-linear span of all iterated negative-mode
monomial vectors $F^{i_1}_{(-k_1-1)} \cdots F^{i_r}_{(-k_r-1)} \lvert 0 \rangle$. -/
theorem negModeSpan_eq_span_monomials (vacuum : V) (F : ι → VertexOperator R V) :
    negModeSpan vacuum F = Submodule.span R (Set.range fun L : List (ι × ℕ) ↦
      L.foldr (fun ik v ↦ ((F ik.1)[[-(ik.2 : ℤ) - 1]]) v) vacuum) := by
  let mon : List (ι × ℕ) → V :=
    fun L ↦ L.foldr (fun ik v ↦ ((F ik.1)[[-(ik.2 : ℤ) - 1]]) v) vacuum
  refine le_antisymm (negModeSpan_le (Submodule.subset_span ⟨[], rfl⟩) fun i k ↦ ?_)
    (Submodule.span_le.mpr ?_)
  · change Submodule.span R (Set.range mon) ≤
      (Submodule.span R (Set.range mon)).comap ((F i)[[-(k : ℤ) - 1]])
    rw [Submodule.span_le]
    rintro _ ⟨L, rfl⟩
    exact Submodule.subset_span ⟨(i, k) :: L, rfl⟩
  · rintro _ ⟨L, rfl⟩
    exact foldr_ncoeff_neg_succ_mem_negModeSpan vacuum F L

/-- `VertexOperator.negModeSpan vacuum F` is contained in an $R$-submodule `W` if and only if
every iterated negative-mode monomial on `vacuum` lies in `W`. -/
@[simp, grind =]
theorem negModeSpan_le_iff {vacuum : V} {F : ι → VertexOperator R V} {W : Submodule R V} :
    negModeSpan vacuum F ≤ W ↔ ∀ L : List (ι × ℕ),
      L.foldr (fun ik v ↦ ((F ik.1)[[-(ik.2 : ℤ) - 1]]) v) vacuum ∈ W := by
  rw [negModeSpan_eq_span_monomials, Submodule.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe]

/-- The negative-mode span of the zero family of vertex operators is the $R$-linear span of
`vacuum`. -/
@[simp]
theorem negModeSpan_zero (vacuum : V) :
    negModeSpan vacuum (0 : ι → VertexOperator R V) = Submodule.span R {vacuum} := by
  refine le_antisymm (negModeSpan_le (Submodule.mem_span_singleton_self vacuum)
    fun _ _ _ _ ↦ by simp) ?_
  rw [Submodule.span_singleton_le_iff_mem]
  exact vacuum_mem_negModeSpan vacuum 0

end NegModeSpan

end VertexOperator

namespace TauCeti.FormalVertexAxioms

open VertexOperator PaperLib.Algebra.Vertex.VertexOperator

/-! ### 2. Creation over `ℚ`-algebras and internal generated field submodule -/

section CreationRatAlgebra

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

/-- The creation identity $a_{(-k-1)} \lvert 0 \rangle = \frac{1}{k!} T^k a$ in a formal vertex
algebra over any $\mathbb{Q}$-algebra $R$. -/
theorem ncoeff_field_apply_vacuum_neg_succ (A : FormalVertexAxioms R V) (a : V) (k : ℕ) :
    ((A.field a)[[-(k : ℤ) - 1]]) A.vacuum =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (A.translation ^ k) a := by
  rw [← A.factorial_smul_ncoeff_field_apply_vacuum a k, ← Nat.cast_smul_eq_nsmul R,
    ← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), map_one, one_smul]

end CreationRatAlgebra

section GeneratedSubmodule

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private def genFieldSubmodule (F : ι → VertexOperator R V) : Submodule R (VertexOperator R V) :=
  sInf {𝒜 : Submodule R (VertexOperator R V) |
    scalarField 1 ∈ 𝒜 ∧ ∀ (i : ι) (k : ℕ) ⦃B : VertexOperator R V⦄,
      B ∈ 𝒜 → nthProduct (-(k : ℤ) - 1) (F i) B ∈ 𝒜}

private theorem scalarField_one_mem_genFieldSubmodule (F : ι → VertexOperator R V) :
    scalarField 1 ∈ genFieldSubmodule F :=
  Submodule.mem_sInf.mpr fun _ h𝒜 ↦ h𝒜.1

private theorem nthProduct_neg_succ_mem_genFieldSubmodule {F : ι → VertexOperator R V}
    (i : ι) (k : ℕ) {B : VertexOperator R V} (hB : B ∈ genFieldSubmodule F) :
    nthProduct (-(k : ℤ) - 1) (F i) B ∈ genFieldSubmodule F :=
  Submodule.mem_sInf.mpr fun 𝒜 h𝒜 ↦ h𝒜.2 i k (Submodule.mem_sInf.mp hB 𝒜 h𝒜)

private theorem field_mem_genFieldSubmodule (F : ι → VertexOperator R V) (i : ι) :
    F i ∈ genFieldSubmodule F := by
  have h := nthProduct_neg_succ_mem_genFieldSubmodule i 0
    (scalarField_one_mem_genFieldSubmodule F)
  rwa [nthProduct_neg_succ_scalarField_right, hasseDeriv_zero, one_smul] at h

private theorem genFieldSubmodule_induction {F : ι → VertexOperator R V}
    {B : VertexOperator R V} (hB : B ∈ genFieldSubmodule F) {p : VertexOperator R V → Prop}
    (h1 : p (scalarField 1)) (h0 : p 0) (hadd : ∀ A C, p A → p C → p (A + C))
    (hsmul : ∀ (r : R) (A : VertexOperator R V), p A → p (r • A))
    (hstep : ∀ (i : ι) (k : ℕ) (X : VertexOperator R V),
      p X → p (nthProduct (-(k : ℤ) - 1) (F i) X)) :
    p B :=
  let W : Submodule R (VertexOperator R V) :=
    { carrier := {X | p X}
      zero_mem' := h0
      add_mem' := fun hA hC ↦ hadd _ _ hA hC
      smul_mem' := fun r {A} hA ↦ hsmul r A hA }
  show B ∈ W from (sInf_le ⟨h1, fun i k X hX ↦ hstep i k X hX⟩ : genFieldSubmodule F ≤ W) hB

private theorem derivative_mem_genFieldSubmodule {F : ι → VertexOperator R V}
    {B : VertexOperator R V} (hB : B ∈ genFieldSubmodule F) :
    derivative B ∈ genFieldSubmodule F := by
  refine (genFieldSubmodule_induction hB
    (p := fun X ↦ X ∈ genFieldSubmodule F ∧ derivative X ∈ genFieldSubmodule F)
    ⟨scalarField_one_mem_genFieldSubmodule F, by
      rw [derivative_scalarField]; exact Submodule.zero_mem _⟩
    ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _⟩
    (fun _ _ hA hC ↦ ⟨Submodule.add_mem _ hA.1 hC.1, by
      rw [map_add]; exact Submodule.add_mem _ hA.2 hC.2⟩)
    (fun r _ hA ↦ ⟨Submodule.smul_mem _ r hA.1, by
      rw [map_smul]; exact Submodule.smul_mem _ r hA.2⟩)
    fun i k _ hX ↦ ⟨nthProduct_neg_succ_mem_genFieldSubmodule i k hX.1, ?_⟩).2
  rw [derivative_nthProduct, nthProduct_derivative_left,
    show -(-(k : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by omega,
    show -(k : ℤ) - 1 - 1 = -((k + 1 : ℕ) : ℤ) - 1 by omega, natCast_zsmul]
  exact Submodule.add_mem _
    (nsmul_mem (nthProduct_neg_succ_mem_genFieldSubmodule i (k + 1) hX.1) (k + 1))
    (nthProduct_neg_succ_mem_genFieldSubmodule i k hX.2)

private theorem exists_isLocalOfOrder_add_left {A₁ A₂ C : VertexOperator R V}
    (h₁ : ∃ N : ℕ, A₁.IsLocalOfOrder C N) (h₂ : ∃ N : ℕ, A₂.IsLocalOfOrder C N) :
    ∃ N : ℕ, (A₁ + A₂).IsLocalOfOrder C N := by
  rcases h₁, h₂ with ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩
  exact ⟨max N₁ N₂, (hN₁.mono (le_max_left N₁ N₂)).add_left (hN₂.mono (le_max_right N₁ N₂))⟩

private theorem exists_isLocalOfOrder_gen_of_mem_genFieldSubmodule {F : ι → VertexOperator R V}
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N)
    {B : VertexOperator R V} (hB : B ∈ genFieldSubmodule F) (j : ι) :
    ∃ N : ℕ, (F j).IsLocalOfOrder B N := by
  suffices ∀ s, ∃ N : ℕ, B.IsLocalOfOrder (F s) N from (this j).imp fun _ hN ↦ hN.symm
  exact genFieldSubmodule_induction hB
    (p := fun X ↦ ∀ s, ∃ N : ℕ, X.IsLocalOfOrder (F s) N)
    (fun s ↦ ⟨0, isLocalOfOrder_scalarField_left 1 (F s)⟩)
    (fun s ↦ ⟨0, IsLocalOfOrder.zero_left (F s) 0⟩)
    (fun _ _ h₁ h₂ s ↦ exists_isLocalOfOrder_add_left (h₁ s) (h₂ s))
    (fun r _ h s ↦ (h s).imp fun _ hN ↦ hN.smul_left r)
    (fun i k _ h s ↦ by
      rcases h i, hloc i s, h s with ⟨⟨_, h12⟩, ⟨_, h13⟩, ⟨_, h23⟩⟩
      exact ⟨_, PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.nthProduct_left
        h12.symm h13 h23 (-(k : ℤ) - 1)⟩)

private theorem exists_isLocalOfOrder_of_mem_genFieldSubmodule {F : ι → VertexOperator R V}
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N)
    {C : VertexOperator R V} (hC : ∀ i, ∃ N : ℕ, (F i).IsLocalOfOrder C N)
    {B : VertexOperator R V} (hB : B ∈ genFieldSubmodule F) :
    ∃ N : ℕ, B.IsLocalOfOrder C N := by
  refine (genFieldSubmodule_induction hB
    (p := fun X ↦ X ∈ genFieldSubmodule F ∧ ∃ N : ℕ, X.IsLocalOfOrder C N)
    ⟨scalarField_one_mem_genFieldSubmodule F, 0, isLocalOfOrder_scalarField_left 1 C⟩
    ⟨Submodule.zero_mem _, 0, IsLocalOfOrder.zero_left C 0⟩
    (fun _ _ h₁ h₂ ↦ ⟨Submodule.add_mem _ h₁.1 h₂.1, exists_isLocalOfOrder_add_left h₁.2 h₂.2⟩)
    (fun r _ h ↦ ⟨Submodule.smul_mem _ r h.1, h.2.imp fun _ hN ↦ hN.smul_left r⟩)
    fun i k _ h ↦ ⟨nthProduct_neg_succ_mem_genFieldSubmodule i k h.1, ?_⟩).2
  rcases exists_isLocalOfOrder_gen_of_mem_genFieldSubmodule hloc h.1 i, hC i, h.2 with
    ⟨⟨_, h12⟩, ⟨_, h13⟩, ⟨_, h23⟩⟩
  exact ⟨_, PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.nthProduct_left
    h12 h13 h23 (-(k : ℤ) - 1)⟩

private theorem ncoeff_apply_vacuum_eq_zero_of_nonneg {vacuum : V} {F : ι → VertexOperator R V}
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    {B : VertexOperator R V} (hB : B ∈ genFieldSubmodule F) {n : ℤ} (hn : 0 ≤ n) :
    (B[[n]]) vacuum = 0 := by
  refine genFieldSubmodule_induction hB
    (p := fun X ↦ ∀ m : ℤ, 0 ≤ m → (X[[m]]) vacuum = 0)
    (fun m hm ↦ by rw [ncoeff_scalarField_of_ne 1 (by omega), LinearMap.zero_apply])
    (fun _ _ ↦ by simp)
    (fun _ _ h₁ h₂ m hm ↦ by simp [h₁ m hm, h₂ m hm])
    (fun r _ h m hm ↦ by simp [h m hm])
    (fun i k _ h m hm ↦
      ncoeff_nthProduct_apply_eq_zero_of_nonneg (hvac i) h (-(k : ℤ) - 1) m hm) n hn

private def evVacuumSubmodule (vacuum : V) (F : ι → VertexOperator R V) :
    genFieldSubmodule F →ₗ[R] V where
  toFun B := (B.1[[-1]]) vacuum
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp]
private theorem evVacuumSubmodule_apply (vacuum : V) (F : ι → VertexOperator R V)
    (B : genFieldSubmodule F) :
    evVacuumSubmodule vacuum F B = (B.1[[-1]]) vacuum :=
  rfl

private theorem negModeSpan_le_range_evVacuumSubmodule {vacuum : V} {F : ι → VertexOperator R V}
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0) :
    negModeSpan vacuum F ≤ LinearMap.range (evVacuumSubmodule vacuum F) := by
  refine negModeSpan_le ⟨⟨scalarField 1, scalarField_one_mem_genFieldSubmodule F⟩,
    by simp [Algebra.algebraMap_eq_smul_one]⟩ fun i k _ hv ↦ ?_
  rcases hv with ⟨⟨B, hB⟩, rfl⟩
  exact ⟨⟨nthProduct (-(k : ℤ) - 1) (F i) B, nthProduct_neg_succ_mem_genFieldSubmodule i k hB⟩,
    ncoeff_neg_one_nthProduct_apply_of_nonneg (hvac i)
      (fun _ hn ↦ ncoeff_apply_vacuum_eq_zero_of_nonneg hvac hB hn) (-(k : ℤ) - 1)⟩

private theorem isTranslationCovariant_of_mem_genFieldSubmodule
    {T : Module.End R V} {F : ι → VertexOperator R V}
    (hcov : ∀ i, IsTranslationCovariant T (F i))
    {B : VertexOperator R V} (hB : B ∈ genFieldSubmodule F) :
    IsTranslationCovariant T B :=
  genFieldSubmodule_induction hB (IsTranslationCovariant.scalarField T 1)
    (IsTranslationCovariant.zero T) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    (fun r _ h ↦ IsTranslationCovariant.smul r h)
    (fun i k _ h ↦ (hcov i).nthProduct h (-(k : ℤ) - 1))

end GeneratedSubmodule

/-! ### 3. Existence, monomial formula, and uniqueness (`ofGeneratingFields`) -/

section Reconstruction

variable {R V ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

private theorem ncoeff_apply_vacuum_neg_succ_of_isTranslationCovariant
    {vacuum : V} {T : Module.End R V} (hT₀ : T vacuum = 0)
    {B : VertexOperator R V} (hB : IsTranslationCovariant T B) (r : ℕ) :
    (B[[-(r : ℤ) - 1]]) vacuum =
      algebraMap ℚ R (r.factorial : ℚ)⁻¹ • (T ^ r) ((B[[-1]]) vacuum) := by
  rw [← hB.factorial_smul_ncoeff_apply_eq hT₀ r,
    ← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr r.factorial_ne_zero), map_one, one_smul]

private theorem eq_zero_of_mem_genFieldSubmodule_of_ev_eq_zero
    {vacuum : V} {T : Module.End R V} {F : ι → VertexOperator R V}
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤)
    {B : VertexOperator R V} (hB : B ∈ genFieldSubmodule F) (hev : (B[[-1]]) vacuum = 0) :
    B = 0 := by
  have hBcov : IsTranslationCovariant T B :=
    isTranslationCovariant_of_mem_genFieldSubmodule hcov hB
  have hBvac : ∀ s : ℤ, (B[[s]]) vacuum = 0 := fun s ↦ by
    cases s with
    | ofNat k => exact ncoeff_apply_vacuum_eq_zero_of_nonneg hvac hB (Int.natCast_nonneg k)
    | negSucc r =>
      rw [show Int.negSucc r = -(r : ℤ) - 1 by omega,
        ncoeff_apply_vacuum_neg_succ_of_isTranslationCovariant hT₀ hBcov r, hev,
        map_zero, smul_zero]
  refine ext_ncoeff fun n ↦ LinearMap.ext fun v ↦ ?_
  rcases negModeSpan_le_range_evVacuumSubmodule hvac (by rw [hspan]; trivial : v ∈ _) with
    ⟨⟨C, hC⟩, rfl⟩
  change (B[[n]]) ((C[[-1]]) vacuum) = 0
  obtain ⟨N, hBC⟩ := exists_isLocalOfOrder_of_mem_genFieldSubmodule hloc
    (exists_isLocalOfOrder_gen_of_mem_genFieldSubmodule hloc hC) hB
  have h₀ := LinearMap.congr_fun (isLocalOfOrder_iff.mp hBC (n - N) (-1)) vacuum
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, LinearMap.zero_apply, hBvac, map_zero, sub_zero] at h₀
  rw [sum_eq_single (N, 0) (fun ij hij hne ↦ ?_)
    (fun hN ↦ absurd (mem_antidiagonal.mpr (add_zero N)) hN)] at h₀
  · simpa [show n - (N : ℤ) + N = n by omega] using h₀
  · have hj : ij.2 ≠ 0 := fun hj ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hij; omega) hj)
    rw [ncoeff_apply_vacuum_eq_zero_of_nonneg hvac hC (by omega), map_zero, smul_zero, smul_zero]

private def genFieldEquiv (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤) :
    genFieldSubmodule F ≃ₗ[R] V :=
  LinearEquiv.ofBijective (evVacuumSubmodule vacuum F)
    ⟨fun B₁ B₂ h ↦ Subtype.ext <| sub_eq_zero.mp <|
        eq_zero_of_mem_genFieldSubmodule_of_ev_eq_zero hT₀ hcov hvac hloc hspan
          (B₁ - B₂).2 (by simp only [evVacuumSubmodule_apply] at h; simp [h]),
      fun _ ↦ negModeSpan_le_range_evVacuumSubmodule hvac (by rw [hspan]; trivial)⟩

private theorem genFieldEquiv_symm_ncoeff_neg_one
    {vacuum : V} {T : Module.End R V} {F : ι → VertexOperator R V}
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤)
    (a : V) :
    (((genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm a :
      VertexOperator R V)[[-1]]) vacuum = a :=
  (genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).apply_symm_apply a

private theorem genFieldEquiv_symm_eq_of_mem
    {vacuum : V} {T : Module.End R V} {F : ι → VertexOperator R V}
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤)
    {B : VertexOperator R V} (hB : B ∈ genFieldSubmodule F) {a : V}
    (ha : (B[[-1]]) vacuum = a) :
    ((genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm a : VertexOperator R V) = B :=
  have heq : a = genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan ⟨B, hB⟩ := ha.symm
  congrArg Subtype.val ((genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm_apply_eq.mpr heq)

/-- **Frenkel--Kac--Segal / Kac Existence and Reconstruction.** Constructs a formal vertex algebra
structure `(V, vacuum, T, Y)` over a $\mathbb{Q}$-algebra $R$ from an indexed family `F` of
$T$-translation-covariant, vacuum-regular, pairwise mutually local fields whose negative-mode
monomials on `vacuum` span $V$. -/
def ofGeneratingFields (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤) :
    FormalVertexAxioms R V where
  field := (genFieldSubmodule F).subtype.comp
    (genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm.toLinearMap
  vacuum := vacuum
  translation := T
  translation_vacuum := hT₀
  ncoeff_field_vacuum n := by
    have hvac_field :
        ((genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm vacuum :
          VertexOperator R V) = scalarField 1 :=
      genFieldEquiv_symm_eq_of_mem hT₀ hcov hvac hloc hspan
        (scalarField_one_mem_genFieldSubmodule F) (by simp [Algebra.algebraMap_eq_smul_one])
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      hvac_field, ncoeff_scalarField]
    split_ifs <;> simp
  ncoeff_field_apply_vacuum_of_nonneg a n hn :=
    ncoeff_apply_vacuum_eq_zero_of_nonneg hvac
      ((genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm a).2 hn
  ncoeff_neg_one_field_apply_vacuum a :=
    genFieldEquiv_symm_ncoeff_neg_one hT₀ hcov hvac hloc hspan a
  field_translation a := by
    let e := genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan
    have hB : (e.symm a : VertexOperator R V) ∈ genFieldSubmodule F := (e.symm a).2
    have hBcov := isTranslationCovariant_of_mem_genFieldSubmodule hcov hB
    have hdB : ((derivative (e.symm a : VertexOperator R V))[[-1]]) vacuum = T a := by
      have h := hBcov.apply_ncoeff_apply (-1) vacuum
      rwa [hT₀, map_zero, add_zero, genFieldEquiv_symm_ncoeff_neg_one hT₀ hcov hvac hloc hspan a,
        eq_comm] at h
    exact genFieldEquiv_symm_eq_of_mem hT₀ hcov hvac hloc hspan
      (derivative_mem_genFieldSubmodule hB) hdB
  lie_translation_ncoeff a n :=
    isTranslationCovariant_iff.mp
      (isTranslationCovariant_of_mem_genFieldSubmodule hcov
        ((genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm a).2) n
  exists_isLocalOfOrder a b :=
    exists_isLocalOfOrder_of_mem_genFieldSubmodule hloc
      (exists_isLocalOfOrder_gen_of_mem_genFieldSubmodule hloc
        ((genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm b).2)
      ((genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm a).2

/-- Unfolding lemma identifying the `vacuum` and `translation` fields of `ofGeneratingFields`. -/
theorem ofGeneratingFields_def (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤) :
    (ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).vacuum = vacuum ∧
      (ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).translation = T :=
  ⟨by rfl, by rfl⟩

/-- The vacuum vector of `ofGeneratingFields` is `vacuum`. -/
@[simp, grind =]
theorem ofGeneratingFields_vacuum (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤) :
    (ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).vacuum = vacuum := by
  rfl

/-- The translation operator of `ofGeneratingFields` is `T`. -/
@[simp, grind =]
theorem ofGeneratingFields_translation
    (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤) :
    (ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).translation = T := by
  rfl

/-- The state--field map of `ofGeneratingFields` sends `vacuum` to `scalarField 1`. -/
@[simp, grind =]
theorem ofGeneratingFields_field_vacuum
    (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤) :
    (ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).field vacuum = scalarField 1 :=
  genFieldEquiv_symm_eq_of_mem hT₀ hcov hvac hloc hspan
    (scalarField_one_mem_genFieldSubmodule F) (by simp [Algebra.algebraMap_eq_smul_one])

/-- Each generating field `F i` is recovered as the state--field image of `((F i)[[-1]]) vacuum`. -/
@[simp]
theorem ofGeneratingFields_field_gen
    (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤)
    (i : ι) :
    (ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).field (((F i)[[-1]]) vacuum) =
      F i :=
  genFieldEquiv_symm_eq_of_mem hT₀ hcov hvac hloc hspan (field_mem_genFieldSubmodule F i) rfl

/-- Recursive negative-mode identity `Y(F^i_{(-k-1)} v, z) = F^i_{(-k-1)} Y(v, z)` for the
reconstructed state--field map. -/
theorem ofGeneratingFields_field_ncoeff_neg_succ
    (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤)
    (i : ι) (k : ℕ) (v : V) :
    (ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).field
        (((F i)[[-(k : ℤ) - 1]]) v) =
      nthProduct (-(k : ℤ) - 1) (F i)
        ((ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).field v) := by
  let A := ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan
  have hmem : A.field v ∈ genFieldSubmodule F :=
    ((genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm v).2
  refine genFieldEquiv_symm_eq_of_mem hT₀ hcov hvac hloc hspan
    (nthProduct_neg_succ_mem_genFieldSubmodule i k hmem) ?_
  rw [ncoeff_neg_one_nthProduct_apply_of_nonneg (hvac i)
      (fun _ hn ↦ ncoeff_apply_vacuum_eq_zero_of_nonneg hvac hmem hn) (-(k : ℤ) - 1),
    show ((A.field v)[[-1]]) vacuum = v from by
      simpa [A] using A.ncoeff_neg_one_field_apply_vacuum v]

/-- Normal-ordered `(-1)`-mode specialization `Y(F^i_{(-1)} v, z) = :F^i(z) Y(v, z):` for the
reconstructed state--field map. -/
theorem ofGeneratingFields_field_ncoeff_neg_one
    (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤)
    (i : ι) (v : V) :
    (ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).field (((F i)[[-1]]) v) =
      normalOrder (F i) ((ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).field v) := by
  simpa using ofGeneratingFields_field_ncoeff_neg_succ vacuum T F hT₀ hcov hvac hloc hspan i 0 v

/-- Explicit monomial reconstruction formula: on every iterated negative-mode monomial vector
$F^{i_1}_{(-k_1-1)} \cdots F^{i_r}_{(-k_r-1)} \lvert 0 \rangle$, the reconstructed state--field
map equals the right-nested $n$-th field product acting on `scalarField 1`. -/
theorem ofGeneratingFields_field_foldr
    (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤)
    (L : List (ι × ℕ)) :
    (ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan).field
        (L.foldr (fun ik v ↦ ((F ik.1)[[-(ik.2 : ℤ) - 1]]) v) vacuum) =
      L.foldr (fun ik B ↦ nthProduct (-(ik.2 : ℤ) - 1) (F ik.1) B) (scalarField 1) := by
  induction L with
  | nil => exact ofGeneratingFields_field_vacuum vacuum T F hT₀ hcov hvac hloc hspan
  | cons ik L ih =>
    rw [List.foldr_cons, List.foldr_cons,
      ofGeneratingFields_field_ncoeff_neg_succ vacuum T F hT₀ hcov hvac hloc hspan ik.1 ik.2 _, ih]

/-- **Uniqueness in the Reconstruction Theorem.** Any formal vertex algebra `A'` on `V` over a
$\mathbb{Q}$-algebra $R$ with vacuum `vacuum` satisfying `A'.field (((F i)[[-1]]) vacuum) = F i`
for all `i : ι` coincides with `ofGeneratingFields` (including automatic agreement
`A'.translation = T`). -/
theorem eq_ofGeneratingFields
    {vacuum : V} {T : Module.End R V} {F : ι → VertexOperator R V}
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤)
    {A' : FormalVertexAxioms R V} (hvac' : A'.vacuum = vacuum)
    (hgen' : ∀ i, A'.field (((F i)[[-1]]) vacuum) = F i) :
    A' = ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan := by
  let A := ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan
  have hA'cov : ∀ i, IsTranslationCovariant A'.translation (F i) := fun i ↦
    isTranslationCovariant_iff.mpr fun n ↦ by rw [← hgen' i]; exact A'.lie_translation_ncoeff _ n
  have hT_eq : A'.translation = T := LinearMap.ext fun v ↦
    negModeSpan_induction (by rw [hspan]; trivial : v ∈ negModeSpan vacuum F)
      (p := fun x ↦ A'.translation x = T x)
      (by rw [hT₀, ← hvac', A'.translation_vacuum]) (by simp)
      (fun _ _ hx hy ↦ by simp [hx, hy]) (fun r _ hx ↦ by simp [hx])
      (fun i k _ hx ↦ by rw [(hA'cov i).apply_ncoeff_apply, (hcov i).apply_ncoeff_apply, hx])
  refine FormalVertexAxioms.ext (LinearMap.ext fun a ↦ (A'.eq_field_of_ncoeff_apply_vacuum_eq
    (fun c ↦ exists_isLocalOfOrder_of_mem_genFieldSubmodule hloc
      (fun i ↦ by rw [← hgen' i]; exact A'.exists_isLocalOfOrder _ c)
      ((genFieldEquiv vacuum T F hT₀ hcov hvac hloc hspan).symm a).2)
    fun n ↦ ?_).symm)
  rw [hvac']
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast]
    have h₁ : ((A.field a)[[(k : ℤ)]]) vacuum = 0 := by
      simpa [A] using A.ncoeff_field_apply_vacuum_of_nonneg a k (Int.natCast_nonneg k)
    have h₂ : ((A'.field a)[[(k : ℤ)]]) vacuum = 0 := by
      simpa [hvac'] using A'.ncoeff_field_apply_vacuum_of_nonneg a k (Int.natCast_nonneg k)
    exact h₁.trans h₂.symm
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega]
    have h₁ : ((A.field a)[[-(k : ℤ) - 1]]) vacuum =
        algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (T ^ k) a := by
      simpa [A] using A.ncoeff_field_apply_vacuum_neg_succ a k
    have h₂ : ((A'.field a)[[-(k : ℤ) - 1]]) vacuum =
        algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (T ^ k) a := by
      simpa [hvac', hT_eq] using A'.ncoeff_field_apply_vacuum_neg_succ a k
    exact h₁.trans h₂.symm

/-- Packaged existence and uniqueness form of the Reconstruction Theorem: there exists a unique
formal vertex algebra structure `A` on `V` with `A.vacuum = vacuum`, `A.translation = T`, and
`A.field (((F i)[[-1]]) vacuum) = F i` for every `i : ι`. -/
theorem existsUnique_ofGeneratingFields
    (vacuum : V) (T : Module.End R V) (F : ι → VertexOperator R V)
    (hT₀ : T vacuum = 0) (hcov : ∀ i, IsTranslationCovariant T (F i))
    (hvac : ∀ (i : ι) (n : ℤ), 0 ≤ n → ((F i)[[n]]) vacuum = 0)
    (hloc : ∀ i j, ∃ N : ℕ, (F i).IsLocalOfOrder (F j) N) (hspan : negModeSpan vacuum F = ⊤) :
    ∃! A : FormalVertexAxioms R V,
      A.vacuum = vacuum ∧ A.translation = T ∧ ∀ i, A.field (((F i)[[-1]]) vacuum) = F i :=
  ⟨ofGeneratingFields vacuum T F hT₀ hcov hvac hloc hspan,
    ⟨by rfl, by rfl, ofGeneratingFields_field_gen vacuum T F hT₀ hcov hvac hloc hspan⟩,
    fun _ hA' ↦ eq_ofGeneratingFields hT₀ hcov hvac hloc hspan hA'.1 hA'.2.2⟩

end Reconstruction

/-! ### 4. Differential polynomial reconstruction and non-vacuity witnesses -/

section PolynomialWitness

open Polynomial

/-- Single generating field `Y(X, z) = (X + z) ·` of the differential polynomial formal vertex
algebra `(ℚ[X], 1, d/dX)`, indexed by `Unit`. -/
def polynomialGenField : Unit → VertexOperator ℚ ℚ[X] :=
  Function.const Unit
    ((Derivation.formalVertexAxioms (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])).field
      Polynomial.X)

/-- Unfolding lemma for the single generating field `polynomialGenField` on $\mathbb{Q}[X]$. -/
theorem polynomialGenField_def :
    polynomialGenField = Function.const Unit
      ((Derivation.formalVertexAxioms (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])).field
        Polynomial.X) := by
  rfl

/-- Evaluation of `polynomialGenField` at any index `u : Unit`. -/
@[simp, grind =]
theorem polynomialGenField_apply (u : Unit) :
    polynomialGenField u =
      (Derivation.formalVertexAxioms (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])).field
        Polynomial.X := by
  rfl

/-- `polynomialGenField` is translation-covariant with respect to `Polynomial.derivative'`. -/
theorem isTranslationCovariant_polynomialGenField (u : Unit) :
    IsTranslationCovariant
      (↑(Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) : Module.End ℚ ℚ[X])
      (polynomialGenField u) := by
  rw [isTranslationCovariant_iff, polynomialGenField_apply]
  intro n
  simpa [Derivation.formalVertexAxioms_translation] using
    (Derivation.formalVertexAxioms
      (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])).lie_translation_ncoeff Polynomial.X n

/-- Nonnegative modes of `polynomialGenField` annihilate the vacuum `1 : ℚ[X]`. -/
theorem ncoeff_polynomialGenField_apply_one_of_nonneg (u : Unit) {n : ℤ} (hn : 0 ≤ n) :
    ((polynomialGenField u)[[n]]) 1 = 0 := by
  rw [polynomialGenField_apply, Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ hn,
    LinearMap.zero_apply]

/-- `polynomialGenField` is pairwise mutually local of order `0`. -/
theorem exists_isLocalOfOrder_polynomialGenField (u v : Unit) :
    ∃ N : ℕ, (polynomialGenField u).IsLocalOfOrder (polynomialGenField v) N := by
  simp only [polynomialGenField_apply]
  exact (Derivation.formalVertexAxioms
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])).exists_isLocalOfOrder
      Polynomial.X Polynomial.X

/-- Positive spanning witness: negative modes of `polynomialGenField` acting on `1 : ℚ[X]` span
all of `ℚ[X]`. -/
theorem negModeSpan_polynomialGenField :
    negModeSpan (1 : ℚ[X]) polynomialGenField = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro p
  refine Polynomial.induction_on p (fun a ↦ ?_) (fun f g hf hg ↦ Submodule.add_mem _ hf hg)
    fun d a hd ↦ ?_
  · have ha : Polynomial.C a = a • (1 : ℚ[X]) := by rw [smul_eq_C_mul, mul_one]
    rw [ha]
    exact Submodule.smul_mem _ a (vacuum_mem_negModeSpan 1 polynomialGenField)
  · have hmul : Polynomial.C a * Polynomial.X ^ (d + 1) =
        ((polynomialGenField ())[[-(0 : ℤ) - 1]]) (Polynomial.C a * Polynomial.X ^ d) := by
      rw [polynomialGenField_apply, show -(0 : ℤ) - 1 = -1 by omega,
        Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply]
      ring
    rw [hmul]
    exact ncoeff_neg_succ_mem_negModeSpan () 0 hd

/-- Negative spanning witness: `Polynomial.X` does not lie in `negModeSpan 1 0` on `ℚ[X]`, so
`negModeSpan 1 0 ≠ ⊤`. -/
theorem polynomial_X_notMem_negModeSpan_zero :
    Polynomial.X ∉ negModeSpan (1 : ℚ[X]) (0 : Unit → VertexOperator ℚ ℚ[X]) ∧
      negModeSpan (1 : ℚ[X]) (0 : Unit → VertexOperator ℚ ℚ[X]) ≠ ⊤ := by
  have hnot : Polynomial.X ∉ negModeSpan (1 : ℚ[X]) (0 : Unit → VertexOperator ℚ ℚ[X]) := by
    rw [negModeSpan_zero, Submodule.mem_span_singleton]
    rintro ⟨r, hr⟩
    have hc := congrArg (fun q : ℚ[X] ↦ q.coeff 1) hr
    simp [smul_eq_C_mul] at hc
  exact ⟨hnot, fun htop ↦ hnot (by rw [htop]; trivial)⟩

/-- **Non-vacuity reconstruction witness.** Reconstructing `(ℚ[X], 1, d/dX)` from the single
generating field `polynomialGenField` recovers `Derivation.formalVertexAxioms derivative'`. -/
theorem ofGeneratingFields_polynomialGenField :
    ofGeneratingFields (1 : ℚ[X])
      (↑(Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) : Module.End ℚ ℚ[X])
      polynomialGenField
      (Derivation.map_one_eq_zero _)
      isTranslationCovariant_polynomialGenField
      (fun u _ hn ↦ ncoeff_polynomialGenField_apply_one_of_nonneg u hn)
      exists_isLocalOfOrder_polynomialGenField
      negModeSpan_polynomialGenField =
    Derivation.formalVertexAxioms (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) := by
  refine (eq_ofGeneratingFields (Derivation.map_one_eq_zero _)
    isTranslationCovariant_polynomialGenField
    (fun u _ hn ↦ ncoeff_polynomialGenField_apply_one_of_nonneg u hn)
    exists_isLocalOfOrder_polynomialGenField
    negModeSpan_polynomialGenField
    (Derivation.formalVertexAxioms_vacuum _) fun u ↦ ?_).symm
  rw [polynomialGenField_apply, Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply, mul_one]

end PolynomialWitness

end TauCeti.FormalVertexAxioms
