module

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.FieldTheory.FiniteDirection.Theorem
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import PaperLib.LinearAlgebra.LinearSet.AffineSliceCount
import PaperLib.LinearAlgebra.LinearSet.AffineSpaceGlue
import PaperLib.LinearAlgebra.LinearSet.SubfieldSetSlice
import PaperLib.LinearAlgebra.LinearSet.WeightRedeiProj
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Storme–Sziklai Rédei-Type Direction Theorem in Higher-Dimensional Affine Spaces

Let `F` be a finite field of characteristic `p = ringChar F`, prime-field degree `h`
(`Nat.card F = p ^ h`), and cardinality `q = Nat.card F = p ^ h`, and let `V` be a
finite-dimensional `F`-vector space of dimension `n = Module.finrank F V ≥ 2` (modeling the
affine space `AG(n, q)` with hyperplane at infinity `ℙ F V`).

Given a subset `S ⊆ V` of size `S.ncard = q ^ (n - 1)`, let `D = affineDirectionSet F S ⊆ ℙ F V`
denote the set of projective directions determined by `S`. Extending the planar
Ball–Blokhuis–Brouwer–Storme–Szőnyi (1999) and Ball (2003) direction theorem (`n = 2`),
Storme and Sziklai (2001, Theorem 9 and Corollary 10) established in `PaperLib` under standard
Lean axioms that whenever `D` satisfies the strict Rédei-type direction bound
`2 * D.ncard < (q + 3) * q ^ (n - 2) + 2 * qSum q (n - 2)`:

1. Every affine line `affineLine F v P` (`v : V`, `P : ℙ F V`) meets `S` in `1` point if and only
   if `P ∉ D`, whereas there exists a unique maximal positive exponent `e ≥ 1` (`1 ≤ e` and
   `e ∣ h`) such that every affine line in direction `P ∈ D` meets `S` in a multiple of `p ^ e`
   points (`HasAffineLineMultiplicityDvd F (p ^ e) S`).
2. Whenever `2 < p ^ e`, `S` is the underlying point set of an affine subspace over the unique
   subfield `K : Subfield F` of cardinality `p ^ e`.

## Main declarations

* `Projectivization.affineLine`: the affine line `{w : V | w - v ∈ P.submodule}` through `v : V`
  in direction `P : ℙ F V`.
* `Projectivization.HasAffineLineMultiplicityDvd`, `Projectivization.IsMaxAffineDirectionPrimePow`:
  divisibility of all affine-line intersection sizes along determined directions and maximality of
  the prime-power exponent `e`.
* `Projectivization.storme_sziklai_line_multiplicity`: Storme–Sziklai (2001, Theorem 9) theorem on
  non-determined directions (`ncard = 1`) and `1 ≤ e`, `e ∣ h` for the maximal prime-power
  multiplicity exponent `e`.
* `Projectivization.storme_sziklai_subfield_affineSubspace`: Storme–Sziklai (2001, Corollary 10)
  theorem establishing `K`-affine-subspace structure when `2 < p ^ e`.
* `Projectivization.storme_sziklai_submodule_of_zero_mem`,
  `Projectivization.storme_sziklai_isLinearOver_frobeniusPow`: submodule (`0 ∈ S`) and
  intermediate-field linearity consequences over `E / F` (`2 < Nat.card F`).
* `Projectivization.storme_sziklai_planar_graph`,
  `Projectivization.exists_affineSubspace_of_natCard_eq_two`,
  `Projectivization.storme_sziklai_affineSubspace_of_natCard_eq_two`,
  `Projectivization.exists_not_affineSubspace_at_threshold_fin_three_zmod_three`,
  `Projectivization.exists_not_affineSubspace_char_two_fin_three`,
  `Projectivization.exists_not_affineSubspace_maxPrimePow_one_galoisField_two_three`:
  planar (`n = 2`) base case, characteristic-`2` (`q = 2`) affine-subspace closure, and
  hypothesis-sharpness counterexamples.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### 1. Affine Lines by Projective Direction and Multiplicity Predicates -/

section AffineLineDefs

variable (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- The affine line in `V` passing through `v : V` in the projective direction `P : ℙ F V`,
defined canonically as the coset `{w : V | w - v ∈ P.submodule}`. -/
def affineLine (v : V) (P : ℙ F V) : Set V :=
  {w : V | w - v ∈ P.submodule}

/-- Definitional unfolding of `Projectivization.affineLine`. -/
theorem affineLine_def (v : V) (P : ℙ F V) :
    affineLine F v P = {w : V | w - v ∈ P.submodule} := rfl

/-- Membership characterization for `Projectivization.affineLine`. -/
@[scoped simp]
theorem mem_affineLine_iff {v w : V} {P : ℙ F V} :
    w ∈ affineLine F v P ↔ w - v ∈ P.submodule := Iff.rfl

/-- Parameterization of `affineLine F v (mk F u hu)` as `{v + c • u | c : F}`. -/
theorem mem_affineLine_mk_iff {v w u : V} (hu : u ≠ 0) :
    w ∈ affineLine F v (mk F u hu) ↔ ∃ c : F, v + c • u = w := by
  rw [mem_affineLine_iff, submodule_mk, Submodule.mem_span_singleton]
  refine exists_congr fun c ↦ ?_
  constructor
  · intro hc
    rw [hc, add_sub_cancel]
  · intro hc
    rw [← hc, add_sub_cancel_left]

/-- Every affine line contains its basepoint `v`. -/
theorem self_mem_affineLine (v : V) (P : ℙ F V) : v ∈ affineLine F v P := by
  rw [mem_affineLine_iff, sub_self]
  exact P.submodule.zero_mem

/-- Moving the basepoint along `affineLine F v P` leaves the affine line unchanged. -/
theorem affineLine_eq_of_mem {v v' : V} {P : ℙ F V} (hv' : v' ∈ affineLine F v P) :
    affineLine F v' P = affineLine F v P := by
  ext w
  simp only [mem_affineLine_iff]
  rw [mem_affineLine_iff] at hv'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadd := P.submodule.add_mem h hv'
    rwa [sub_add_sub_cancel] at hadd
  · have hsub := P.submodule.sub_mem h hv'
    rwa [sub_sub_sub_cancel_right] at hsub

/-- Distinct parallel affine lines in direction `P` are disjoint. -/
theorem disjoint_affineLine_of_ne {v₁ v₂ : V} {P : ℙ F V}
    (hne : affineLine F v₁ P ≠ affineLine F v₂ P) :
    Disjoint (affineLine F v₁ P) (affineLine F v₂ P) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  exact hne ((affineLine_eq_of_mem F hw₁).symm.trans (affineLine_eq_of_mem F hw₂))

/-- A direction `P : ℙ F V` is not in `affineDirectionSet F S` iff every affine line in direction
`P` meets `S` in at most one point. -/
theorem ncard_inter_affineLine_le_one_iff_notMem [Finite V] {S : Set V} {P : ℙ F V} :
    (∀ v : V, (S ∩ affineLine F v P).ncard ≤ 1) ↔ P ∉ affineDirectionSet F S :=
  LinearAlgebra.LinearSet.AffineSliceCount.ncard_inter_coset_le_one_iff_notMem

/-- `HasAffineLineMultiplicityDvd F s S` holds when every affine line in a direction
`P ∈ affineDirectionSet F S` intersects `S` in a number of points divisible by `s`. -/
def HasAffineLineMultiplicityDvd (s : ℕ) (S : Set V) : Prop :=
  ∀ P ∈ affineDirectionSet F S, ∀ v : V, s ∣ (S ∩ affineLine F v P).ncard

/-- Definitional unfolding of `Projectivization.HasAffineLineMultiplicityDvd`. -/
theorem hasAffineLineMultiplicityDvd_def (s : ℕ) (S : Set V) :
    HasAffineLineMultiplicityDvd F s S =
      ∀ P ∈ affineDirectionSet F S, ∀ v : V, s ∣ (S ∩ affineLine F v P).ncard := rfl

/-- Membership/quantifier equivalence for `Projectivization.HasAffineLineMultiplicityDvd`. -/
@[scoped simp]
theorem hasAffineLineMultiplicityDvd_iff {s : ℕ} {S : Set V} :
    HasAffineLineMultiplicityDvd F s S ↔
      ∀ P ∈ affineDirectionSet F S, ∀ v : V, s ∣ (S ∩ affineLine F v P).ncard := Iff.rfl

/-- `IsMaxAffineDirectionPrimePow F e S` states that `e` is the largest natural number such that
`ringChar F ^ e` divides every affine line intersection count along `affineDirectionSet F S`. -/
def IsMaxAffineDirectionPrimePow (e : ℕ) (S : Set V) : Prop :=
  HasAffineLineMultiplicityDvd F (ringChar F ^ e) S ∧
    ∀ e' : ℕ, HasAffineLineMultiplicityDvd F (ringChar F ^ e') S → e' ≤ e

/-- Definitional unfolding of `Projectivization.IsMaxAffineDirectionPrimePow`. -/
theorem isMaxAffineDirectionPrimePow_def (e : ℕ) (S : Set V) :
    IsMaxAffineDirectionPrimePow F e S =
      (HasAffineLineMultiplicityDvd F (ringChar F ^ e) S ∧
        ∀ e' : ℕ, HasAffineLineMultiplicityDvd F (ringChar F ^ e') S → e' ≤ e) := rfl

/-- Conjunction equivalence for `Projectivization.IsMaxAffineDirectionPrimePow`. -/
@[scoped simp]
theorem isMaxAffineDirectionPrimePow_iff {e : ℕ} {S : Set V} :
    IsMaxAffineDirectionPrimePow F e S ↔
      HasAffineLineMultiplicityDvd F (ringChar F ^ e) S ∧
        ∀ e' : ℕ, HasAffineLineMultiplicityDvd F (ringChar F ^ e') S → e' ≤ e := Iff.rfl

end AffineLineDefs

/-- Uniqueness of the maximal prime-power exponent in `IsMaxAffineDirectionPrimePow`. -/
theorem IsMaxAffineDirectionPrimePow.unique {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {e₁ e₂ : ℕ} {S : Set V}
    (h₁ : IsMaxAffineDirectionPrimePow F e₁ S) (h₂ : IsMaxAffineDirectionPrimePow F e₂ S) :
    e₁ = e₂ :=
  le_antisymm (h₂.2 e₁ h₁.1) (h₁.2 e₂ h₂.1)

section ExistenceMaxPrimePow

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- For any subset `S ⊆ V` determining at least one direction (`(affineDirectionSet F S).Nonempty`),
there exists a unique maximal exponent `e` satisfying `IsMaxAffineDirectionPrimePow F e S`. -/
theorem existsUnique_isMaxAffineDirectionPrimePow {S : Set V}
    (hD : (affineDirectionSet F S).Nonempty) :
    ∃! e : ℕ, IsMaxAffineDirectionPrimePow F e S := by
  classical
  have : Finite V := Module.finite_of_finite F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨P₀, hP₀⟩ := hD
  obtain ⟨u₁, hu₁, _, _, _, _⟩ := mem_affineDirectionSet_iff.mp hP₀
  have hu₁_mem : u₁ ∈ S ∩ affineLine F u₁ P₀ := ⟨hu₁, self_mem_affineLine F u₁ P₀⟩
  have hpos : 0 < (S ∩ affineLine F u₁ P₀).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨u₁, hu₁_mem⟩
  have hbdd : ∀ e' : ℕ, HasAffineLineMultiplicityDvd F (ringChar F ^ e') S →
      e' ≤ Nat.card V := by
    intro e' he'
    have hdvd := he' P₀ hP₀ u₁
    have hle : ringChar F ^ e' ≤ (S ∩ affineLine F u₁ P₀).ncard := Nat.le_of_dvd hpos hdvd
    have hsub : (S ∩ affineLine F u₁ P₀).ncard ≤ Nat.card V := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have hlt : e' < ringChar F ^ e' := Nat.lt_pow_self hp.one_lt
    omega
  let A : Finset ℕ := (Finset.range (Nat.card V + 1)).filter fun e' ↦
    HasAffineLineMultiplicityDvd F (ringChar F ^ e') S
  have h0 : 0 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun _ _ _ ↦ ?_⟩
    simp
  let e := A.max' ⟨0, h0⟩
  have heA : e ∈ A := Finset.max'_mem A ⟨0, h0⟩
  have he_max : IsMaxAffineDirectionPrimePow F e S := by
    refine ⟨(Finset.mem_filter.mp heA).2, fun e' he' ↦ ?_⟩
    have he'_bdd : e' ≤ Nat.card V := hbdd e' he'
    exact Finset.le_max' A e' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he'⟩)
  exact ⟨e, he_max, fun e' he' ↦ IsMaxAffineDirectionPrimePow.unique he' he_max⟩

end ExistenceMaxPrimePow

/-! ### 2. Storme–Sziklai (2001) Rédei-Type Direction Theorems and Corollaries -/

section StormeSziklaiTheorems

universe u v w

/-- **Storme–Sziklai Rédei-Type Line-Multiplicity Theorem** (Storme and Sziklai 2001,
*J. Algebraic Combin.* 14(3), 221–228, Theorem 9): let `F` be a finite field of characteristic
`p = ringChar F` and cardinality `q = Nat.card F`, let `V` be a finite-dimensional `F`-vector
space of dimension `n = Module.finrank F V ≥ 2`, and let `S ⊆ V` have cardinality
`S.ncard = q ^ (n - 1)`. Suppose the projective direction set `D = affineDirectionSet F S ⊆ ℙ F V`
satisfies the strict Rédei-type bound
`2 * D.ncard < (q + 3) * q ^ (n - 2) + 2 * qSum q (n - 2)`. Then:
1. Every affine line `affineLine F v P` with `P ∉ D` meets `S` in `1` point (`ncard = 1`); and
2. `D` is nonempty, and the maximal exponent `e` with `IsMaxAffineDirectionPrimePow F e S`
   satisfies `1 ≤ e` and `e ∣ h` where `Nat.card F = p ^ h`. -/
theorem storme_sziklai_line_multiplicity
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]
    (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    (hD : 2 * (affineDirectionSet F S).ncard <
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * qSum (Nat.card F) (Module.finrank F V - 2)) :
    (∀ P : ℙ F V, P ∉ affineDirectionSet F S →
      ∀ v : V, (S ∩ affineLine F v P).ncard = 1) ∧
    ∃ e : ℕ, IsMaxAffineDirectionPrimePow F e S ∧
      1 ≤ e ∧ ∃ h : ℕ, Nat.card F = ringChar F ^ h ∧ e ∣ h := by
  refine ⟨fun P hP v ↦
    LinearAlgebra.LinearSet.AffineSliceCount.ncard_inter_coset_eq_one_of_notMem hS hP v, ?_⟩
  obtain ⟨hDne, hp_dvd⟩ :=
    LinearAlgebra.LinearSet.WeightRedeiProj.hasAffineLineMultiplicityDvd_ringChar_of_direction_bound
      hn hS hD
  obtain ⟨e, hmax, _⟩ := existsUnique_isMaxAffineDirectionPrimePow hDne
  have hp_dvd1 : HasAffineLineMultiplicityDvd F (ringChar F ^ 1) S := by
    rw [pow_one]
    exact hp_dvd
  have he1 : 1 ≤ e := hmax.2 1 hp_dvd1
  refine ⟨e, hmax, he1,
    LinearAlgebra.LinearSet.AffineSpaceGlue.exists_natCard_eq_pow_and_dvd_of_maxPrimePow he1 ?_⟩
  intro hs2
  obtain ⟨K, _, hKcard, _⟩ :=
    LinearAlgebra.LinearSet.SubfieldSetSlice.exists_subfield_affineSubspace_of_primePow_dvd
      hn hS hmax.1 hmax.2 hs2
  exact ⟨K, hKcard⟩

/-- **Storme–Sziklai Rédei-Type Subfield-Linearity Theorem** (Storme and Sziklai 2001,
*J. Algebraic Combin.* 14(3), 221–228, Corollary 10; see also Ball 2008, *Des. Codes Cryptogr.*
47(1), 159–164): under the hypotheses of `storme_sziklai_line_multiplicity`, if the maximal
prime-power multiplicity `s = ringChar F ^ e` satisfies `2 < ringChar F ^ e`, then there exist a
subfield `K : Subfield F` of cardinality `ringChar F ^ e` and a `K`-affine subspace
`A : AffineSubspace K V` whose point set `(A : Set V)` equals `S`. -/
theorem storme_sziklai_subfield_affineSubspace
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]
    (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    (hD : 2 * (affineDirectionSet F S).ncard <
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * qSum (Nat.card F) (Module.finrank F V - 2))
    {e : ℕ} (hmax : IsMaxAffineDirectionPrimePow F e S)
    (hs2 : 2 < ringChar F ^ e) :
    ∃ (K : Subfield F) (A : AffineSubspace K V),
      Nat.card K = ringChar F ^ e ∧ (A : Set V) = S :=
  LinearAlgebra.LinearSet.SubfieldSetSlice.exists_subfield_affineSubspace_of_two_lt_primePow hn hS
    (LinearAlgebra.LinearSet.AffineSliceCount.exists_notMem_affineDirectionSet hn hD)
    hmax.1 hmax.2 hs2

/-- When `0 ∈ S` under the hypotheses of `storme_sziklai_subfield_affineSubspace`, `S` is a
`K`-submodule (`Submodule K V`) over the subfield `K : Subfield F` of cardinality
`ringChar F ^ e`. -/
theorem storme_sziklai_submodule_of_zero_mem
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]
    (hn : 2 ≤ Module.finrank F V) {S : Set V} (h0 : (0 : V) ∈ S)
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    (hD : 2 * (affineDirectionSet F S).ncard <
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * qSum (Nat.card F) (Module.finrank F V - 2))
    {e : ℕ} (hmax : IsMaxAffineDirectionPrimePow F e S)
    (hs2 : 2 < ringChar F ^ e) :
    ∃ (K : Subfield F) (W : Submodule K V),
      Nat.card K = ringChar F ^ e ∧ (W : Set V) = S := by
  obtain ⟨K, A, hKcard, hAS⟩ := storme_sziklai_subfield_affineSubspace hn hS hD hmax hs2
  have h0A : (0 : V) ∈ A := by
    have hmem : (0 : V) ∈ (A : Set V) := hAS.symm ▸ h0
    exact hmem
  refine ⟨K, A.direction, hKcard, ?_⟩
  rw [← hAS]
  ext x
  change x ∈ A.direction ↔ x ∈ A
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hv := AffineSubspace.vadd_mem_of_mem_direction hx h0A
    simpa using hv
  · have hv := AffineSubspace.vsub_mem_direction hx h0A
    simpa using hv

/-- **Intermediate-field linearity corollary for `F`-linear sets of codimension `1` over `E / F`**:
let `E / F` be a finite extension of finite fields with `2 < Nat.card F`, let `V` be an `E`-vector
space of dimension `n = Module.finrank E V ≥ 2`, and let `U : Submodule F V` have `F`-dimension
`(n - 1) * [E : F]`. If `1 ≤ d` divides every point weight `linearSetWeight E U P`
(`P ∈ linearSet E U`) and `linearSet E U` satisfies the Storme–Sziklai direction bound over `E`,
then `d ∣ Module.finrank F E` and `IsLinearOver (IntermediateField.frobeniusPow F E d) U`. -/
theorem storme_sziklai_isLinearOver_frobeniusPow
    {F : Type u} {E : Type v} {V : Type w} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [FiniteDimensional E V]
    (hq2 : 2 < Nat.card F) (hn : 2 ≤ Module.finrank E V)
    {U : Submodule F V}
    (hUdim : Module.finrank F U = (Module.finrank E V - 1) * Module.finrank F E)
    (hD : 2 * (linearSet E U).ncard <
      (Nat.card E + 3) * Nat.card E ^ (Module.finrank E V - 2) +
        2 * qSum (Nat.card E) (Module.finrank E V - 2))
    {d : ℕ} (hd1 : 1 ≤ d)
    (hdvd : ∀ P ∈ linearSet E U, d ∣ linearSetWeight E U P) :
    d ∣ Module.finrank F E ∧ IsLinearOver (IntermediateField.frobeniusPow F E d) U := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : FiniteDimensional F V := FiniteDimensional.trans F E V
  have : Finite V := Module.finite_of_finite E
  set p := ringChar E
  have hp : p.Prime := CharP.char_is_prime E p
  have : CharP F p := (RingHom.charP_iff_charP (algebraMap F E) p).mpr inferInstance
  have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let : Algebra (ZMod p) E := ZMod.algebra E p
  set r := Module.finrank (ZMod p) F
  set m := Module.finrank F E
  have hr_pos : 0 < r := Module.finrank_pos
  have hm_pos : 0 < m := Module.finrank_pos
  have hcardF : Nat.card F = p ^ r := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
  have hcardE : Nat.card E = Nat.card F ^ m :=
    Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hUne : (linearSet E U).Nonempty := by
    have hUpos : 0 < Module.finrank F U := by
      rw [hUdim]
      exact Nat.mul_pos (by omega) hm_pos
    have hne_bot : U ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at hUpos
      omega
    exact Set.nonempty_iff_ne_empty.mpr (mt linearSet_eq_empty_iff.mp hne_bot)
  obtain ⟨P₀, hP₀⟩ := hUne
  have hwP₀_pos : 0 < linearSetWeight E U P₀ := by
    by_contra h0
    have hzero : linearSetWeight E U P₀ = 0 := by omega
    rw [linearSetWeight_def, Submodule.finrank_eq_zero] at hzero
    exact mem_linearSet_iff_inf_ne_bot.mp hP₀ hzero
  have hwP₀_le : linearSetWeight E U P₀ ≤ m := by
    rw [linearSetWeight_def]
    calc Module.finrank F ↥((P₀.submodule.restrictScalars F) ⊓ U)
        ≤ Module.finrank F ↥(P₀.submodule.restrictScalars F) := Submodule.finrank_mono inf_le_left
      _ = Module.finrank F ↥P₀.submodule := rfl
      _ = m * Module.finrank E ↥P₀.submodule := (Module.finrank_mul_finrank F E ↥P₀.submodule).symm
      _ = m := by rw [P₀.finrank_submodule, mul_one]
  let Dset : Finset ℕ := (Finset.range (m + 1)).filter fun k ↦
    1 ≤ k ∧ ∀ P ∈ linearSet E U, k ∣ linearSetWeight E U P
  have hd_mem : d ∈ Dset := by
    simp only [Dset, Finset.mem_filter, Finset.mem_range]
    have hd_le : d ≤ m := (Nat.le_of_dvd hwP₀_pos (hdvd P₀ hP₀)).trans hwP₀_le
    exact ⟨by omega, hd1, hdvd⟩
  let dstar := Dset.max' ⟨d, hd_mem⟩
  have hdstar_mem : dstar ∈ Dset := Finset.max'_mem Dset ⟨d, hd_mem⟩
  obtain ⟨_, hdstar1, hdstar_dvd⟩ := Finset.mem_filter.mp hdstar_mem
  have hd_dvd_dstar : d ∣ dstar := by
    have hlcm_pos : 1 ≤ Nat.lcm d dstar := by
      have hlpos := Nat.lcm_pos (by omega : 0 < d) (by omega : 0 < dstar)
      omega
    have hlcm_dvd : ∀ P ∈ linearSet E U, Nat.lcm d dstar ∣ linearSetWeight E U P :=
      fun P hP ↦ Nat.lcm_dvd (hdvd P hP) (hdstar_dvd P hP)
    have hlcm_le_m : Nat.lcm d dstar ≤ m :=
      (Nat.le_of_dvd hwP₀_pos (hlcm_dvd P₀ hP₀)).trans hwP₀_le
    have hlcm_le : Nat.lcm d dstar ≤ dstar :=
      Finset.le_max' Dset _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hlcm_pos, hlcm_dvd⟩)
    have hdstar_le_lcm : dstar ≤ Nat.lcm d dstar :=
      Nat.le_of_dvd (by omega) (Nat.dvd_lcm_right d dstar)
    have heq : Nat.lcm d dstar = dstar := le_antisymm hlcm_le hdstar_le_lcm
    rw [← heq]
    exact Nat.dvd_lcm_left d dstar
  have hUcard : (U : Set V).ncard = Nat.card E ^ (Module.finrank E V - 1) := by
    have h1 : (U : Set V).ncard = Nat.card U := Nat.card_coe_set_eq (U : Set V)
    rw [h1, Module.natCard_eq_pow_finrank (K := F) (V := U), hUdim, mul_comm, pow_mul, ← hcardE]
  have hD' : 2 * (affineDirectionSet E (U : Set V)).ncard <
      (Nat.card E + 3) * Nat.card E ^ (Module.finrank E V - 2) +
        2 * qSum (Nat.card E) (Module.finrank E V - 2) := by
    rwa [affineDirectionSet_eq_linearSet]
  obtain ⟨_, e, hmax, _, _⟩ := storme_sziklai_line_multiplicity hn hUcard hD'
  have hmult_rdstar : HasAffineLineMultiplicityDvd E (p ^ (r * dstar)) (U : Set V) := by
    intro P hP v
    rw [affineDirectionSet_eq_linearSet] at hP
    by_cases hne : ((U : Set V) ∩ affineLine E v P).Nonempty
    · obtain ⟨u₀, hu₀U, hu₀L⟩ := hne
      rw [← affineLine_eq_of_mem E hu₀L]
      have hbij : ((U : Set V) ∩ affineLine E u₀ P).ncard =
          ((P.submodule : Set V) ∩ (U : Set V)).ncard := by
        refine Set.ncard_congr (fun x _ ↦ x - u₀)
          (fun x ⟨hxU, hxL⟩ ↦ ⟨hxL, U.sub_mem hxU hu₀U⟩)
          (fun x₁ x₂ _ _ h ↦ sub_left_injective h)
          (fun z ⟨hzP, hzU⟩ ↦ ⟨z + u₀, ⟨U.add_mem hzU hu₀U, ?_⟩, add_sub_cancel_right z u₀⟩)
        rw [mem_affineLine_iff, add_sub_cancel_right]
        exact hzP
      rw [hbij, ncard_submodule_inter_eq_pow_linearSetWeight, hcardF, ← pow_mul]
      obtain ⟨k, hk⟩ := hdstar_dvd P hP
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
        rw [hk0, mul_zero] at hk
        have hposP : 0 < linearSetWeight E U P := by
          by_contra h0
          have hzero : linearSetWeight E U P = 0 := by omega
          rw [linearSetWeight_def, Submodule.finrank_eq_zero] at hzero
          exact mem_linearSet_iff_inf_ne_bot.mp hP hzero
        omega
      rw [hk, ← mul_assoc]
      exact pow_dvd_pow p (Nat.le_mul_of_pos_right _ hk_pos)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
      exact dvd_zero _
  have hrdstar_le_e : r * dstar ≤ e := hmax.2 (r * dstar) hmult_rdstar
  have hs2 : 2 < p ^ e := by
    calc 2 < Nat.card F := hq2
      _ = p ^ r := hcardF
      _ ≤ p ^ (r * dstar) := Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_right r hdstar1)
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos hrdstar_le_e
  obtain ⟨K, W, hKcard, hWU⟩ :=
    storme_sziklai_submodule_of_zero_mem hn U.zero_mem hUcard hD' hmax hs2
  let L : IntermediateField F E :=
    { carrier := {x : E | ∀ u ∈ U, x • u ∈ U}
      add_mem' := fun {a b} ha hb u hu ↦ by
        rw [add_smul]
        exact U.add_mem (ha u hu) (hb u hu)
      mul_mem' := fun {a b} ha hb u hu ↦ by
        rw [mul_smul]
        exact ha _ (hb u hu)
      algebraMap_mem' := fun c u hu ↦ by
        rw [algebraMap_smul]
        exact U.smul_mem c hu
      inv_mem' := fun {a} ha u hu ↦ by
        by_cases ha0 : a = 0
        · subst ha0
          rw [inv_zero, zero_smul]
          exact U.zero_mem
        · let fU : U → U := fun x ↦ ⟨a • x.1, ha x.1 x.2⟩
          have hfU_inj : Function.Injective fU := fun x₁ x₂ h ↦
            Subtype.ext (smul_right_injective V ha0 (congrArg Subtype.val h))
          obtain ⟨y, hy⟩ := Finite.surjective_of_injective hfU_inj ⟨u, hu⟩
          have hay : a • y.1 = u := congrArg Subtype.val hy
          rw [← hay, inv_smul_smul₀ ha0]
          exact y.2 }
  have hK_le_L : ∀ c ∈ K, c ∈ L := by
    intro c hc u hu
    have huW : u ∈ W := by
      have hmem : u ∈ (W : Set V) := hWU.symm ▸ hu
      exact hmem
    have hcuW : (⟨c, hc⟩ : K) • u ∈ W := W.smul_mem ⟨c, hc⟩ huW
    have hcuU : c • u ∈ (U : Set V) := by
      rw [← hWU]
      exact hcuW
    exact hcuU
  have hUL : IsLinearOver L U := fun c hc u hu ↦ hc u hu
  set t := Module.finrank F L
  have ht_pos : 1 ≤ t := Module.finrank_pos
  have ht_dvd_m : t ∣ m := by
    have hmul := Module.finrank_mul_finrank F L E
    exact ⟨Module.finrank L E, hmul.symm⟩
  have ht_dvd_weights : ∀ P ∈ linearSet E U, t ∣ linearSetWeight E U P :=
    fun P _ ↦ finrank_dvd_linearSetWeight_of_isLinearOver hUL P
  have ht_le_dstar : t ≤ dstar := by
    have ht_le_m : t ≤ m := Nat.le_of_dvd hm_pos ht_dvd_m
    exact Finset.le_max' Dset t (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ht_pos, ht_dvd_weights⟩)
  have hcardL : Nat.card L = p ^ (r * t) := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := L), hcardF, ← pow_mul]
  have he_le_rt : e ≤ r * t := by
    have hsub : (K : Set E) ⊆ (L : Set E) := fun c hc ↦ hK_le_L c hc
    have hle_card : Nat.card K ≤ Nat.card L := by
      have h1 : Nat.card K = (K : Set E).ncard := (Nat.card_coe_set_eq (K : Set E)).symm
      have h2 : Nat.card L = (L : Set E).ncard := (Nat.card_coe_set_eq (L : Set E)).symm
      rw [h1, h2]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hKcard, hcardL] at hle_card
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_card
  have hdstar_eq_t : dstar = t := by nlinarith
  have hd_dvd_t : d ∣ t := hdstar_eq_t ▸ hd_dvd_dstar
  refine ⟨dvd_trans hd_dvd_t ht_dvd_m, ?_⟩
  have hL_eq : IntermediateField.frobeniusPow F E t = L :=
    IntermediateField.frobeniusPow_finrank L
  have hle_frob : IntermediateField.frobeniusPow F E d ≤ L := by
    rw [← hL_eq]
    exact IntermediateField.frobeniusPow_le_of_dvd hd_dvd_t
  exact fun c hc u hu ↦ hUL c (hle_frob hc) u hu

end StormeSziklaiTheorems

/-! ### 3. Planar Base Case (`n = 2`) and Hypothesis-Sharpness Counterexamples -/

section PlanarBaseCaseAndSharpness

/-- **Planar base case (`n = 2`)**: for the graph `S = {(x, f x) | x : F} ⊆ F × F`
(`Module.finrank F (F × F) = 2`) of any function `f : F → F` over a finite field `F` with
`f 0 = 0`, if `2 * (affineDirectionSet F S).ncard < Nat.card F + 3`, then there exists `e ≥ 1`
with `e ∣ h` (`Nat.card F = ringChar F ^ h`) and `HasLineMultiplicityDvd (ringChar F ^ e) f`;
moreover, if `2 < ringChar F ^ e`, `S` is a `K`-submodule of `F × F` over a subfield `K ≤ F` of
cardinality `ringChar F ^ e`. -/
theorem storme_sziklai_planar_graph {F : Type*} [Field F] [Finite F]
    {f : F → F} (hf0 : f 0 = 0)
    (hD : 2 * (affineDirectionSet F {P : F × F | P.2 = f P.1}).ncard < Nat.card F + 3) :
    ∃ e : ℕ, FiniteField.IsMaxDirectionPrimePow e f ∧
      1 ≤ e ∧ (∃ h : ℕ, Nat.card F = ringChar F ^ h ∧ e ∣ h) ∧
      (2 < ringChar F ^ e →
        ∃ (K : Subfield F) (W : Submodule K (F × F)),
          Nat.card K = ringChar F ^ e ∧ (W : Set (F × F)) = {P : F × F | P.2 = f P.1}) := by
  classical
  have : Finite (F × F) := inferInstance
  have : Finite (ℙ F (F × F)) := by
    have : FiniteDimensional F (F × F) := inferInstance
    exact Finite.of_surjective
      (fun u : {v : F × F // v ≠ 0} ↦ mk F u.1 u.2)
      fun P ↦ ⟨⟨P.rep, P.rep_ne_zero⟩, P.mk_rep⟩
  set S : Set (F × F) := {P : F × F | P.2 = f P.1}
  have hinj_slope : Function.Injective
      (fun d : F ↦ mk F ((1 : F), d) (by simp : ((1 : F), d) ≠ 0)) := by
    intro d₁ d₂ h
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F ((1 : F), d₁) ((1 : F), d₂) (by simp) (by simp)).mp h
    have hc1 : (c : F) = 1 := by
      have h1 := congrArg Prod.fst hc
      simpa [Units.smul_def] using h1
    have hcd : (c : F) * d₂ = d₁ := by
      have h2 := congrArg Prod.snd hc
      simpa [Units.smul_def] using h2
    rw [hc1, one_mul] at hcd
    exact hcd.symm
  have hdir_sub :
      (fun d : F ↦ mk F ((1 : F), d) (by simp)) '' FiniteField.directionSet f ⊆
        affineDirectionSet F S := by
    rintro _ ⟨d, ⟨x, y, hxy, rfl⟩, rfl⟩
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hvec : ((x, f x) : F × F) - (y, f y) ≠ 0 := fun h0 ↦ hsub (congrArg Prod.fst h0)
    refine ⟨(x, f x), rfl, (y, f y), rfl, hvec, ?_⟩
    refine (mk_eq_mk_iff F ((x, f x) - (y, f y)) (1, (f x - f y) / (x - y)) hvec (by simp)).mpr
      ⟨Units.mk0 (x - y) hsub, ?_⟩
    ext
    · simp [Units.smul_def]
    · simp [Units.smul_def, mul_div_cancel₀ _ hsub]
  have hN_le : (FiniteField.directionSet f).ncard ≤ (affineDirectionSet F S).ncard := by
    rw [← Set.ncard_image_of_injective _ hinj_slope]
    exact Set.ncard_le_ncard hdir_sub (Set.toFinite _)
  obtain ⟨e, he, _⟩ := FiniteField.existsUnique_isMaxDirectionPrimePow f
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have hcardF : Nat.card F = ringChar F ^ Module.finrank (ZMod (ringChar F)) F := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod (ringChar F)) (V := F), Nat.card_zmod]
  have he1 : 1 ≤ e := by
    rcases FiniteField.directionSet_trichotomy (e := e) (f := f) he with h1 | h2 | h3
    · have hb := h1.2.1
      omega
    · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      rw [h0, pow_zero] at h2
      have hb := h2.2.1
      omega
    · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      have hgt1 : 1 < Nat.card F := Finite.one_lt_card
      rw [h0, pow_zero] at h3
      omega
  have he_dvd : ∃ h : ℕ, Nat.card F = ringChar F ^ h ∧ e ∣ h := by
    refine ⟨Module.finrank (ZMod (ringChar F)) F, hcardF, ?_⟩
    rcases FiniteField.directionSet_trichotomy (e := e) (f := f) he with h1 | h2 | h3
    · have hb := h1.2.1
      omega
    · exact h2.1
    · have heq_e : e = Module.finrank (ZMod (ringChar F)) F :=
        Nat.pow_right_injective hp.two_le (h3.1.trans hcardF)
      rw [heq_e]
  refine ⟨e, he, he1, he_dvd, fun hs2 ↦ ?_⟩
  obtain ⟨K, hKcard, hKlin⟩ :=
    FiniteField.isSubfieldLinearGraph_of_two_lt_maxDirectionPrimePow he hs2 hf0
  obtain ⟨W, hW⟩ := (FiniteField.isSubfieldLinearGraph_iff_exists_submodule K f).mp hKlin
  exact ⟨K, W, hKcard, hW⟩

/-- **Sharpness of the Storme–Sziklai direction bound (`n = 3`, `q = 3`)**: in
`V = Fin 3 → ZMod 3` (`n = 3`, `q = 3`), there exists a subset `S ⊆ Fin 3 → ZMod 3` containing `0`
of size `3 ^ 2 = 9` attaining equality `2 * D.ncard = 20` in the Storme–Sziklai bound such that `S`
is **not** an affine subspace over `ZMod 3`. -/
theorem exists_not_affineSubspace_at_threshold_fin_three_zmod_three :
    ∃ S : Set (Fin 3 → ZMod 3),
      (0 : Fin 3 → ZMod 3) ∈ S ∧
      S.ncard = Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 3 → ZMod 3) - 1) ∧
      2 * (affineDirectionSet (ZMod 3) S).ncard =
        (Nat.card (ZMod 3) + 3) *
          Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 3 → ZMod 3) - 2) +
          2 * qSum (Nat.card (ZMod 3)) (Module.finrank (ZMod 3) (Fin 3 → ZMod 3) - 2) ∧
      ¬ ∃ A : AffineSubspace (ZMod 3) (Fin 3 → ZMod 3), (A : Set (Fin 3 → ZMod 3)) = S := by
  obtain ⟨hcard, hbound, _⟩ :=
    LinearAlgebra.LinearSet.AffineSliceCount.sharpness_direction_bound_zmod_three
  have h0S : (0 : Fin 3 → ZMod 3) ∈
      LinearAlgebra.LinearSet.AffineSliceCount.parabolicSetZMod3 := by
    change (0 : Fin 3 → ZMod 3) 2 = ((0 : Fin 3 → ZMod 3) 0) ^ 2
    norm_num
  refine ⟨LinearAlgebra.LinearSet.AffineSliceCount.parabolicSetZMod3, h0S, ?_, ?_, ?_⟩
  · rw [hcard, Nat.card_zmod, Module.finrank_fin_fun]
    norm_num
  · rw [Module.finrank_fin_fun]
    exact hbound
  · rintro ⟨A, hAS⟩
    have h0A : (0 : Fin 3 → ZMod 3) ∈ A := SetLike.mem_coe.mp (hAS.symm ▸ h0S)
    let p1 : Fin 3 → ZMod 3 := ![1, 0, 1]
    have hp1S : p1 ∈ LinearAlgebra.LinearSet.AffineSliceCount.parabolicSetZMod3 := by
      change p1 2 = (p1 0) ^ 2
      simp [p1]
    have hp1A : p1 ∈ A := SetLike.mem_coe.mp (hAS.symm ▸ hp1S)
    have hvsub : p1 -ᵥ (0 : Fin 3 → ZMod 3) ∈ A.direction :=
      AffineSubspace.vsub_mem_direction hp1A h0A
    have h2v : (2 : ZMod 3) • (p1 -ᵥ (0 : Fin 3 → ZMod 3)) +ᵥ (0 : Fin 3 → ZMod 3) ∈ A :=
      AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem 2 hvsub) h0A
    have h2S : ((2 : ZMod 3) • (p1 -ᵥ (0 : Fin 3 → ZMod 3)) +ᵥ (0 : Fin 3 → ZMod 3)) ∈
        LinearAlgebra.LinearSet.AffineSliceCount.parabolicSetZMod3 :=
      hAS ▸ SetLike.mem_coe.mpr h2v
    change ((2 : ZMod 3) • (p1 - 0) + 0) 2 = (((2 : ZMod 3) • (p1 - 0) + 0) 0) ^ 2 at h2S
    simp only [sub_zero, add_zero, p1, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val] at h2S
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    have h10 : (1 : ZMod 3) = 0 := by
      calc (1 : ZMod 3) = 3 - ((2 * 1) ^ 2 - 2 * 1) := by ring
        _ = 0 - ((2 * 1) ^ 2 - (2 * 1) ^ 2) := by rw [h3, ← h2S]
        _ = 0 := by ring
    exact one_ne_zero h10

/-- Over a finite field `F` of cardinality `2` (in particular `ZMod 2`), every affine line has
only `2` points, so `HasAffineLineMultiplicityDvd F 2 S` already forces `S` to be an `F`-affine
subspace. Consequently, no counterexample to `2 < ringChar F ^ e` can exist over `ZMod 2`. -/
theorem exists_affineSubspace_of_natCard_eq_two {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hF2 : Nat.card F = 2) {S : Set V}
    (hdvd : HasAffineLineMultiplicityDvd F 2 S) :
    ∃ A : AffineSubspace F V, (A : Set V) = S := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype F := Fintype.ofFinite F
  have hF01 : ∀ c : F, c = 0 ∨ c = 1 := by
    have hcard : ({0, 1} : Finset F).card = Fintype.card F := by
      rw [Finset.card_pair zero_ne_one, ← Nat.card_eq_fintype_card, hF2]
    have huniv : ({0, 1} : Finset F) = Finset.univ := Finset.eq_univ_of_card _ hcard
    intro c
    have hc : c ∈ ({0, 1} : Finset F) := huniv ▸ Finset.mem_univ c
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hc
  refine ⟨⟨S, fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ ?_⟩, rfl⟩
  rcases hF01 c with rfl | rfl
  · simpa using hp₃
  · by_cases h12 : p₁ = p₂
    · subst h12
      simpa using hp₃
    · have hne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr h12
      set P : ℙ F V := mk F (p₁ - p₂) hne
      have hP : P ∈ affineDirectionSet F S := ⟨p₁, hp₁, p₂, hp₂, hne, rfl⟩
      let q : V := (1 : F) • (p₁ -ᵥ p₂) +ᵥ p₃
      have hq_eq : q = p₃ + (p₁ - p₂) := by
        simp [q, vsub_eq_sub, vadd_eq_add, add_comm]
      have hL_eq : affineLine F p₃ P = {p₃, q} := by
        ext w
        rw [mem_affineLine_mk_iff F hne, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨t, rfl⟩
          rcases hF01 t with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp [hq_eq])
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp [hq_eq]⟩
      have hp3_ne_q : p₃ ≠ q := fun h ↦ hne (by
        have h' : p₃ + 0 = p₃ + (p₁ - p₂) := by simpa [hq_eq] using h
        exact (add_left_cancel h').symm)
      have hL_card : (affineLine F p₃ P).ncard = 2 := by
        rw [hL_eq, Set.ncard_pair hp3_ne_q]
      have hp3_mem : p₃ ∈ S ∩ affineLine F p₃ P := ⟨hp₃, self_mem_affineLine F p₃ P⟩
      have hpos : 0 < (S ∩ affineLine F p₃ P).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨p₃, hp3_mem⟩
      have hge2 : 2 ≤ (S ∩ affineLine F p₃ P).ncard := Nat.le_of_dvd hpos (hdvd P hP p₃)
      have hinter_eq : S ∩ affineLine F p₃ P = affineLine F p₃ P :=
        Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega) (Set.toFinite _)
      have hq_mem : q ∈ S ∩ affineLine F p₃ P := by
        rw [hinter_eq, hL_eq]
        exact Set.mem_insert_of_mem p₃ (Set.mem_singleton q)
      exact hq_mem.1

/-- Under the Storme–Sziklai hypotheses over a field `F` of cardinality `2`, `S` is automatically
an `F`-affine subspace (the hypothesis `2 < ringChar F ^ e` is unnecessary when `Nat.card F = 2`).
-/
theorem storme_sziklai_affineSubspace_of_natCard_eq_two {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hF2 : Nat.card F = 2) (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    (hD : 2 * (affineDirectionSet F S).ncard <
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * qSum (Nat.card F) (Module.finrank F V - 2)) :
    ∃ A : AffineSubspace F V, (A : Set V) = S := by
  obtain ⟨_, e, hmax, he1, h, hcard, hedvd⟩ := storme_sziklai_line_multiplicity hn hS hD
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hcard2 : ringChar F ^ h = 2 := hcard.symm.trans hF2
  have hh_ne : h ≠ 0 := fun h0 ↦ by simp [h0] at hcard2
  have hp_dvd : ringChar F ∣ 2 := hcard2 ▸ dvd_pow_self _ hh_ne
  have hp2 : ringChar F = 2 := ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd)
  rw [hp2] at hcard2
  have hh1 : h = 1 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (hcard2.trans (pow_one 2).symm)
  rw [hh1] at hedvd
  have he_eq : e = 1 := Nat.eq_one_of_dvd_one hedvd
  have hdvd2 : HasAffineLineMultiplicityDvd F 2 S := by
    have h1 := hmax.1
    rw [hp2, he_eq, pow_one] at h1
    exact h1
  exact exists_affineSubspace_of_natCard_eq_two hF2 hdvd2

/-- **Sharpness of the Storme–Sziklai direction bound in characteristic `2` (`n = 3`, `q = 2`)**:
in `V = Fin 3 → ZMod 2` (`p = 2`, `q = 2`), the subset `S = {0, e₀, e₁, e₂}` contains `0`, has
size `4 = 2 ^ (3 - 1)`, attains equality `2 * D.ncard = 12` in the Storme–Sziklai bound
`(2 + 3) * 2 ^ 1 + 2 * qSum 2 1 = 12`, has maximal prime-power multiplicity exponent `e = 0`
(so `1 ≤ e` in `storme_sziklai_line_multiplicity` fails at threshold equality), and is **not** an
affine subspace over `ZMod 2`. -/
theorem exists_not_affineSubspace_char_two_fin_three :
    ∃ S : Set (Fin 3 → ZMod 2),
      (0 : Fin 3 → ZMod 2) ∈ S ∧
      S.ncard = Nat.card (ZMod 2) ^ (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1) ∧
      2 * (affineDirectionSet (ZMod 2) S).ncard =
        (Nat.card (ZMod 2) + 3) *
          Nat.card (ZMod 2) ^ (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 2) +
          2 * qSum (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 2) ∧
      IsMaxAffineDirectionPrimePow (ZMod 2) 0 S ∧
      ¬ ∃ A : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2), (A : Set (Fin 3 → ZMod 2)) = S := by
  let v0 : Fin 3 → ZMod 2 := ![0, 0, 0]
  let v1 : Fin 3 → ZMod 2 := ![1, 0, 0]
  let v2 : Fin 3 → ZMod 2 := ![0, 1, 0]
  let v3 : Fin 3 → ZMod 2 := ![0, 0, 1]
  let v111 : Fin 3 → ZMod 2 := ![1, 1, 1]
  let S : Set (Fin 3 → ZMod 2) := {v0, v1, v2, v3}
  have hv0_eq : (0 : Fin 3 → ZMod 2) = v0 := by
    ext i
    fin_cases i <;> rfl
  have h01 : v0 ≠ v1 := fun h ↦
    zero_ne_one (α := ZMod 2) (by simpa [v0, v1] using congr_fun h (0 : Fin 3))
  have h02 : v0 ≠ v2 := fun h ↦
    zero_ne_one (α := ZMod 2) (by simpa [v0, v2] using congr_fun h (1 : Fin 3))
  have h03 : v0 ≠ v3 := fun h ↦
    zero_ne_one (α := ZMod 2) (by simpa [v0, v3] using congr_fun h (2 : Fin 3))
  have h12 : v1 ≠ v2 := fun h ↦
    one_ne_zero (α := ZMod 2) (by simpa [v1, v2] using congr_fun h (0 : Fin 3))
  have h13 : v1 ≠ v3 := fun h ↦
    one_ne_zero (α := ZMod 2) (by simpa [v1, v3] using congr_fun h (0 : Fin 3))
  have h23 : v2 ≠ v3 := fun h ↦
    one_ne_zero (α := ZMod 2) (by simpa [v2, v3] using congr_fun h (1 : Fin 3))
  have hv111_ne : v111 ≠ 0 := fun h ↦
    one_ne_zero (α := ZMod 2) (by simpa [v111] using congr_fun h (0 : Fin 3))
  let P111 : ℙ (ZMod 2) (Fin 3 → ZMod 2) := mk (ZMod 2) v111 hv111_ne
  have h110_notMem : (![1, 1, 0] : Fin 3 → ZMod 2) ∉ S := by
    rintro (h | h | h | h)
    · exact one_ne_zero (α := ZMod 2) (by simpa [v0] using congr_fun h (0 : Fin 3))
    · exact one_ne_zero (α := ZMod 2) (by simpa [v1] using congr_fun h (1 : Fin 3))
    · exact one_ne_zero (α := ZMod 2) (by simpa [v2] using congr_fun h (0 : Fin 3))
    · exact one_ne_zero (α := ZMod 2) (by simpa [v3] using congr_fun h (0 : Fin 3))
  have hunit1 : ∀ c : (ZMod 2)ˣ, (c : ZMod 2) = 1 := fun c ↦ by
    have hne0 : (c : ZMod 2) ≠ 0 := c.ne_zero
    generalize hc : (c : ZMod 2) = x at hne0 ⊢
    fin_cases x
    · exact absurd rfl hne0
    · rfl
  have hdir_eq : affineDirectionSet (ZMod 2) S =
      (Set.univ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) \ {P111} := by
    ext P
    induction P using Projectivization.ind with | h w hw =>
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨u₁, hu₁, u₂, hu₂, hne, hmk⟩ hP111
      rw [hP111] at hmk
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff (ZMod 2) (u₁ - u₂) v111 hne hv111_ne).mp hmk
      have hdiff : u₁ - u₂ = v111 := by
        simpa [Units.smul_def, hunit1 c] using hc.symm
      rcases hu₁ with rfl | rfl | rfl | rfl <;>
        rcases hu₂ with rfl | rfl | rfl | rfl <;>
        revert hdiff <;> decide
    · intro hneP
      have hmem_pair : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ - u₂ = w →
          mk (ZMod 2) w hw ∈ affineDirectionSet (ZMod 2) S :=
        fun u₁ hu₁ u₂ hu₂ heq ↦ ⟨u₁, hu₁, u₂, hu₂, heq ▸ hw, by simp [heq]⟩
      have hv0S : v0 ∈ S := Set.mem_insert v0 _
      have hv1S : v1 ∈ S := Set.mem_insert_of_mem v0 (Set.mem_insert v1 _)
      have hv2S : v2 ∈ S :=
        Set.mem_insert_of_mem v0 (Set.mem_insert_of_mem v1 (Set.mem_insert v2 _))
      have hv3S : v3 ∈ S := Set.mem_insert_of_mem v0
        (Set.mem_insert_of_mem v1 (Set.mem_insert_of_mem v2 (Set.mem_singleton v3)))
      have hw_eq : w = ![w 0, w 1, w 2] := by
        ext i
        fin_cases i <;> rfl
      generalize h0 : w 0 = a0
      generalize h1 : w 1 = a1
      generalize h2 : w 2 = a2
      rw [h0, h1, h2] at hw_eq
      fin_cases a0 <;> fin_cases a1 <;> fin_cases a2
      · exact absurd (by rw [hw_eq]; ext i; fin_cases i <;> rfl) hw
      · exact hmem_pair v3 hv3S v0 hv0S (by rw [hw_eq]; decide)
      · exact hmem_pair v2 hv2S v0 hv0S (by rw [hw_eq]; decide)
      · exact hmem_pair v2 hv2S v3 hv3S (by rw [hw_eq]; decide)
      · exact hmem_pair v1 hv1S v0 hv0S (by rw [hw_eq]; decide)
      · exact hmem_pair v1 hv1S v3 hv3S (by rw [hw_eq]; decide)
      · exact hmem_pair v1 hv1S v2 hv2S (by rw [hw_eq]; decide)
      · exact absurd (by
          have hweq : w = v111 := hw_eq
          simp [P111, hweq]) hneP
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv0_eq]
    exact Set.mem_insert v0 _
  · have hnot0 : v0 ∉ ({v1, v2, v3} : Set (Fin 3 → ZMod 2)) := by simp [h01, h02, h03]
    have hnot1 : v1 ∉ ({v2, v3} : Set (Fin 3 → ZMod 2)) := by simp [h12, h13]
    rw [show S = insert v0 (insert v1 {v2, v3}) from rfl,
      Set.ncard_insert_of_notMem hnot0 (Set.toFinite _),
      Set.ncard_insert_of_notMem hnot1 (Set.toFinite _),
      Set.ncard_pair h23, Nat.card_zmod, Module.finrank_fin_fun]
    norm_num
  · have hDcard : (affineDirectionSet (ZMod 2) S).ncard = 6 := by
      rw [hdir_eq, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _),
        ncard_univ_eq_qSum, Set.ncard_singleton, Nat.card_zmod, Module.finrank_fin_fun]
      norm_num [qSum, Finset.sum_range_succ]
    rw [hDcard, Nat.card_zmod, Module.finrank_fin_fun]
    norm_num [qSum, Finset.sum_range_succ]
  · refine ⟨fun _ _ _ ↦ by simp, fun e' he' ↦ ?_⟩
    have h10_ne : v1 - v0 ≠ 0 := sub_ne_zero.mpr h01.symm
    let P1 : ℙ (ZMod 2) (Fin 3 → ZMod 2) := mk (ZMod 2) (v1 - v0) h10_ne
    have hP1 : P1 ∈ affineDirectionSet (ZMod 2) S :=
      ⟨v1, Set.mem_insert_of_mem v0 (Set.mem_insert v1 _), v0, Set.mem_insert v0 _, h10_ne, rfl⟩
    have hinter : S ∩ affineLine (ZMod 2) v2 P1 = {v2} := by
      ext w
      simp only [P1, Set.mem_inter_iff, mem_affineLine_mk_iff (ZMod 2) h10_ne,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hwS, c, rfl⟩
        fin_cases c
        · decide
        · exfalso
          have h110 : v2 + (1 : ZMod 2) • (v1 - v0) = ![1, 1, 0] := by decide
          exact h110_notMem (h110 ▸ hwS)
      · rintro rfl
        exact ⟨Set.mem_insert_of_mem v0 (Set.mem_insert_of_mem v1 (Set.mem_insert v2 _)),
          0, by simp⟩
    have hdvd1 := he' P1 hP1 v2
    rw [hinter, Set.ncard_singleton, ZMod.ringChar_zmod_n] at hdvd1
    have hpow1 : 2 ^ e' = 1 := Nat.eq_one_of_dvd_one hdvd1
    by_contra hne0
    have hge2 : 2 ≤ 2 ^ e' := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rintro ⟨A, hAS⟩
    have h0 : v0 ∈ A := SetLike.mem_coe.mp (hAS.symm ▸ Set.mem_insert v0 _)
    have h1 : v1 ∈ A :=
      SetLike.mem_coe.mp (hAS.symm ▸ Set.mem_insert_of_mem v0 (Set.mem_insert v1 _))
    have h2 : v2 ∈ A := SetLike.mem_coe.mp
      (hAS.symm ▸ Set.mem_insert_of_mem v0 (Set.mem_insert_of_mem v1 (Set.mem_insert v2 _)))
    have hd1 := AffineSubspace.vsub_mem_direction h1 h0
    have hd2 := AffineSubspace.vsub_mem_direction h2 h0
    have hsum : ((v1 -ᵥ v0) + (v2 -ᵥ v0)) +ᵥ v0 ∈ S :=
      hAS ▸ SetLike.mem_coe.mpr (AffineSubspace.vadd_mem_of_mem_direction
        (A.direction.add_mem hd1 hd2) h0)
    have hsum_eq : ((v1 -ᵥ v0) + (v2 -ᵥ v0)) +ᵥ v0 = ![1, 1, 0] := by
      ext i
      fin_cases i <;> simp [v0, v1, v2]
    exact h110_notMem (hsum_eq ▸ hsum)

/-- **Necessity of `2 < ringChar F ^ e` in characteristic `2` (`n = 2`, `q = 8`, `p = 2`,
`e = 1`)**: in `V = GaloisField 2 3 × GaloisField 2 3`, the hyperoval-minus-two-points graph
`S = {(x, x ^ 6) | x : GaloisField 2 3}` contains `0`, has size `8 = 8 ^ (2 - 1)`, omits a
projective direction (`∃ P₀, P₀ ∉ affineDirectionSet (GaloisField 2 3) S`), and satisfies
`IsMaxAffineDirectionPrimePow (GaloisField 2 3) 1 S` (`ringChar F ^ 1 = 2`), yet is **not** an
affine subspace over any subfield `K : Subfield (GaloisField 2 3)`.

This witnesses necessity of `2 < ringChar F ^ e` for the direction-omitting subfield-linearity
theorem (`SubfieldSetSlice.exists_subfield_affineSubspace_of_two_lt_primePow`) invoked in
`storme_sziklai_subfield_affineSubspace` (for this witness `D.ncard = 7`, so `2 * D.ncard = 14`;
over `ZMod 2`, `storme_sziklai_affineSubspace_of_natCard_eq_two` shows `2 < ringChar F ^ e` is not
needed). -/
theorem exists_not_affineSubspace_maxPrimePow_one_galoisField_two_three :
    ∃ S : Set (GaloisField 2 3 × GaloisField 2 3),
      (0 : GaloisField 2 3 × GaloisField 2 3) ∈ S ∧
      S.ncard =
        Nat.card (GaloisField 2 3) ^
          (Module.finrank (GaloisField 2 3) (GaloisField 2 3 × GaloisField 2 3) - 1) ∧
      (∃ P₀ : ℙ (GaloisField 2 3) (GaloisField 2 3 × GaloisField 2 3),
        P₀ ∉ affineDirectionSet (GaloisField 2 3) S) ∧
      IsMaxAffineDirectionPrimePow (GaloisField 2 3) 1 S ∧
      ¬ ∃ (K : Subfield (GaloisField 2 3))
          (A : AffineSubspace K (GaloisField 2 3 × GaloisField 2 3)),
          (A : Set (GaloisField 2 3 × GaloisField 2 3)) = S := by
  set F := GaloisField 2 3
  set S : Set (F × F) := {p : F × F | p.2 = p.1 ^ 6}
  obtain ⟨hdvd, hmax, hnotAff⟩ := LinearAlgebra.LinearSet.SubfieldSetSlice.sharpness_two_lt_primePow
  refine ⟨S, ?_, ?_, ?_, ⟨hdvd, hmax⟩, hnotAff⟩
  · change (0 : F) = (0 : F) ^ 6
    norm_num
  · have hS_img : S = (fun x : F ↦ (x, x ^ 6)) '' Set.univ := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, fun ⟨_, hx⟩ ↦ hx ▸ rfl⟩
    have hfin : Module.finrank F (F × F) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    rw [hS_img, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Set.ncard_univ,
      hfin]
    simp [F]
  · have hv01 : ((0 : F), (1 : F)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
    refine ⟨mk F (0, 1) hv01, ?_⟩
    rintro ⟨u, hu, w, hw, hne, hmk⟩
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F (u - w) (0, 1) hne hv01).mp hmk
    have hx_eq : u.1 = w.1 :=
      sub_eq_zero.mp (by simpa [Units.smul_def] using (congrArg Prod.fst hc).symm)
    change u.2 = u.1 ^ 6 at hu
    change w.2 = w.1 ^ 6 at hw
    exact hne (Prod.ext (sub_eq_zero.mpr hx_eq) (by simp [hu, hw, hx_eq]))


/-- **Closed ground witness for `HasAffineLineMultiplicityDvd` (`n = 3`, `q = 3`, `s = 3`)**: in
`V = Fin 3 → ZMod 3`, the coordinate plane `ker (proj 2)` determines a nonempty projective
direction set and every affine line along a determined direction meets it in a multiple of `3`
points. -/
theorem hasAffineLineMultiplicityDvd_coordPlaneZMod3 :
    (affineDirectionSet (ZMod 3)
        (LinearMap.ker (LinearMap.proj (2 : Fin 3) :
          (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3) : Set (Fin 3 → ZMod 3))).Nonempty ∧
      HasAffineLineMultiplicityDvd (ZMod 3) 3
        (LinearMap.ker (LinearMap.proj (2 : Fin 3) :
          (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3) : Set (Fin 3 → ZMod 3)) := by
  set H₀ : Submodule (ZMod 3) (Fin 3 → ZMod 3) :=
    LinearMap.ker (LinearMap.proj (2 : Fin 3) : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3)
  have hu₁ : (![1, 0, 0] : Fin 3 → ZMod 3) ∈ H₀ := by simp [H₀]
  have hne : (![1, 0, 0] : Fin 3 → ZMod 3) - 0 ≠ 0 := fun h ↦
    one_ne_zero (α := ZMod 3) (by simpa using congr_fun h (0 : Fin 3))
  refine ⟨⟨mk (ZMod 3) (![1, 0, 0] - 0) hne, ![1, 0, 0], hu₁, 0, H₀.zero_mem, hne, rfl⟩, ?_⟩
  intro P hP v
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne, rfl⟩ := mem_affineDirectionSet_iff.mp hP
  set P₀ := mk (ZMod 3) (x₁ - x₂) hxne
  have hle : P₀.submodule ≤ H₀ := by
    rw [submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact H₀.sub_mem hx₁ hx₂
  by_cases hv : v ∈ H₀
  · have hinter : (H₀ : Set (Fin 3 → ZMod 3)) ∩ affineLine (ZMod 3) v P₀ =
        affineLine (ZMod 3) v P₀ :=
      Set.inter_eq_right.mpr fun w hw ↦ by
        have hadd := H₀.add_mem (hle hw) hv
        rwa [sub_add_cancel] at hadd
    let φ : P₀.submodule → Fin 3 → ZMod 3 := fun x ↦ x.1 + v
    have hφ_inj : Function.Injective φ := fun a b h ↦ Subtype.ext (add_right_cancel h)
    have hrange : Set.range φ = affineLine (ZMod 3) v P₀ := by
      ext w
      simp only [Set.mem_range, mem_affineLine_iff, φ]
      exact ⟨fun ⟨x, hx⟩ ↦ by
        rw [← hx, add_sub_cancel_right]
        exact x.2, fun hw ↦ ⟨⟨w - v, hw⟩, sub_add_cancel w v⟩⟩
    rw [hinter, ← hrange, Set.ncard_range_of_injective hφ_inj,
      Module.natCard_eq_pow_finrank (K := ZMod 3), P₀.finrank_submodule, Nat.card_zmod, pow_one]
  · have hemp : (H₀ : Set (Fin 3 → ZMod 3)) ∩ affineLine (ZMod 3) v P₀ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hwH, hwL⟩ ↦ hv (by
        have hsub := H₀.sub_mem hwH (hle hwL)
        rwa [sub_sub_cancel] at hsub)
    rw [hemp, Set.ncard_empty]
    exact dvd_zero 3

end PlanarBaseCaseAndSharpness

end Projectivization
