module

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import PaperLib.RingTheory.StanleyReisner.HypergraphEdgeIdeal
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

import PaperLib.RingTheory.GradedResolution.DisjointSum
import PaperLib.RingTheory.GradedResolution.MinimalResolution
import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# The $v$-Number of Graded Ideals and Jaramillo–Villarreal Regularity Bounds

Over a commutative ring `K` and variable type `V`, this module defines the local and global
$v$-numbers of an ideal `I : Ideal (MvPolynomial V K)` and proves the Jaramillo–Villarreal upper
bounds on Castelnuovo–Mumford regularity and the $v$-number of edge ideals:

1. **Local and global $v$-numbers (`Ideal.vNumberAt`, `Ideal.vNumberAtNat`, `Ideal.vNumber`,
   `Ideal.vNumberNat`)**: for `I, p : Ideal (MvPolynomial V K)`,
   `I.vNumberAt p` is the infimum in `ℕ∞` of homogeneous degrees `n` admitting `f ∈ S_n` with
   `(I : f) = p`, and `I.vNumber` is the infimum over associated primes `p ∈ I.associatedPrimes`
   of `I.vNumberAt p` (with natural-number counterparts `vNumberAtNat` and `vNumberNat` via
   `sInf`, agreeing with `vNumber` on proper monomial ideals over `[Field K] [Finite V]`).
2. **Jaramillo–Villarreal regularity bound (`Ideal.polyReg_quotientIdealObj_le_ringKrullDim`,
   `SimpleGraph.polyReg_quotientIdealObj_edgeIdeal_le_indepNum`)**: for every squarefree monomial
   ideal `I` in `MvPolynomial V k` (`[Field k]`, `[Finite V]`),
   `\mathrm{reg}(S / I) \le \dim(S / I)`; specializing to the edge ideal of a finite simple graph
   `G` yields `\mathrm{reg}(S / I(G)) \le \beta_0(G)`, where `\beta_0(G)` is the independence
   number of `G`.
3. **Hypergraph independent sets and $v$-number bound (`Hypergraph.IsIndepSet`,
   `Hypergraph.vNumber_edgeIdeal_le_of_maximal_isIndepSet`,
   `Hypergraph.vNumber_edgeIdeal_le_of_isIndepSet_ncard_le`,
   `SimpleGraph.vNumber_edgeIdeal_le_indepNum`)**: for every hypergraph `H` on a finite vertex
   type `V` and every maximal independent set `A` of `H`, `\mathrm{v}(I(H)) \le |A|`, yielding
   `\mathrm{v}(I(H)) \le d` whenever `|A| \le d` for all independent sets `A` (assuming
   nonempty hyperedges) and `\mathrm{v}(I(G)) \le \beta_0(G)` for every finite simple graph `G`.
4. **Concrete witnesses on `Fin 3` over `ℚ`**: sharpness (`vNumberNat = 1 = indepNum` and
   `polyReg = 1 = dim`) on `K_3`, strict inequality (`vNumberNat = 1 < 2 = indepNum` and
   `polyReg = 1 < 2 = dim`) on the path graph `P_3`, and boundary behavior when `∅ ∈ E(H)`.

## Main declarations

* `Ideal.vNumberAt`, `Ideal.vNumberAt_def`, `Ideal.vNumberAtNat`, `Ideal.vNumberAtNat_def`,
  `Ideal.vNumber`, `Ideal.vNumber_def`, `Ideal.vNumberNat`, `Ideal.vNumberNat_def`,
  `Ideal.vNumber_eq_iInf_vNumberAt`, `Ideal.vNumberAt_le_of_colon`, `Ideal.vNumber_le_of_colon`,
  `Ideal.vNumberNat_le_of_colon`, `Ideal.coe_vNumberNat_eq_vNumber`.
* `Ideal.polyReg_quotientIdealObj_le_of_ringKrullDim_le`,
  `Ideal.polyReg_quotientIdealObj_le_ringKrullDim`,
  `SimpleGraph.polyReg_quotientIdealObj_edgeIdeal_le_indepNum`,
  `SimpleGraph.polyReg_quotientIdealObj_edgeIdeal_le_of_indepNum_le`.
* `Hypergraph.IsIndepSet`, `Hypergraph.isIndepSet_def`, `Hypergraph.isIndepSet_iff`,
  `Hypergraph.vNumber_edgeIdeal_le_of_maximal_isIndepSet`,
  `Hypergraph.vNumberNat_edgeIdeal_le_of_maximal_isIndepSet`,
  `Hypergraph.vNumber_edgeIdeal_le_of_isIndepSet_ncard_le`,
  `Hypergraph.vNumberNat_edgeIdeal_le_of_isIndepSet_ncard_le`,
  `SimpleGraph.vNumber_edgeIdeal_le_indepNum`, `SimpleGraph.vNumberNat_edgeIdeal_le_indepNum`.
* `SimpleGraph.witness_top_finThree_vNumber_and_polyReg`,
  `SimpleGraph.witness_pathGraph_finThree_vNumber_and_polyReg`,
  `Hypergraph.witness_emptyEdge_finThree_vNumber_eq_top`.
-/

@[expose] public section

open scoped BigOperators DirectSum

/-! ### 1. Local and global $v$-numbers of ideals in polynomial rings -/

namespace Ideal

section VNumberDefs

variable {V K : Type*} [CommRing K]

/-- The local $v$-number `\mathrm{v}_p(I)` in `ℕ∞`: the infimum of degrees `n : ℕ` for which
there exists a homogeneous polynomial `f ∈ MvPolynomial.homogeneousSubmodule V K n` satisfying
`I.colon {f} = p` (taking the value `⊤` if no such `f` exists). -/
noncomputable def vNumberAt (I p : Ideal (MvPolynomial V K)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ f ∈ MvPolynomial.homogeneousSubmodule V K n, I.colon {f} = p), (n : ℕ∞)

/-- Definitional unfolding of `Ideal.vNumberAt`. -/
lemma vNumberAt_def (I p : Ideal (MvPolynomial V K)) :
    I.vNumberAt p = ⨅ (n : ℕ) (_ : ∃ f ∈ MvPolynomial.homogeneousSubmodule V K n,
      I.colon {f} = p), (n : ℕ∞) := rfl

/-- The natural-number local $v$-number of `I` at `p`, defined via `sInf` (`0` if empty). -/
noncomputable def vNumberAtNat (I p : Ideal (MvPolynomial V K)) : ℕ :=
  sInf {n : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K n, I.colon {f} = p}

/-- Definitional unfolding of `Ideal.vNumberAtNat`. -/
lemma vNumberAtNat_def (I p : Ideal (MvPolynomial V K)) :
    I.vNumberAtNat p =
      sInf {n : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K n, I.colon {f} = p} := rfl

/-- The global $v$-number `\mathrm{v}(I)` in `ℕ∞`: the infimum of degrees `n : ℕ` for which
there exist `f ∈ MvPolynomial.homogeneousSubmodule V K n` and `p ∈ I.associatedPrimes` with
`I.colon {f} = p` (taking the value `⊤` when `I = ⊤` or no homogeneous colon witness exists). -/
noncomputable def vNumber (I : Ideal (MvPolynomial V K)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ f ∈ MvPolynomial.homogeneousSubmodule V K n,
    ∃ p ∈ I.associatedPrimes, I.colon {f} = p), (n : ℕ∞)

/-- Definitional unfolding of `Ideal.vNumber`. -/
lemma vNumber_def (I : Ideal (MvPolynomial V K)) :
    I.vNumber = ⨅ (n : ℕ) (_ : ∃ f ∈ MvPolynomial.homogeneousSubmodule V K n,
      ∃ p ∈ I.associatedPrimes, I.colon {f} = p), (n : ℕ∞) := rfl

/-- The natural-number global $v$-number of `I`, defined via `sInf` (`0` if empty). -/
noncomputable def vNumberNat (I : Ideal (MvPolynomial V K)) : ℕ :=
  sInf {n : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K n,
    ∃ p ∈ I.associatedPrimes, I.colon {f} = p}

/-- Definitional unfolding of `Ideal.vNumberNat`. -/
lemma vNumberNat_def (I : Ideal (MvPolynomial V K)) :
    I.vNumberNat = sInf {n : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K n,
      ∃ p ∈ I.associatedPrimes, I.colon {f} = p} := rfl

/-- The global $v$-number `I.vNumber` equals the infimum of `I.vNumberAt p` over all associated
primes `p ∈ I.associatedPrimes`. -/
theorem vNumber_eq_iInf_vNumberAt (I : Ideal (MvPolynomial V K)) :
    I.vNumber = ⨅ p ∈ I.associatedPrimes, I.vNumberAt p := by
  rw [vNumber_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun p hp ↦ ?_
    rw [vNumberAt_def]
    exact le_iInf₂ fun n ⟨f, hf, hcol⟩ ↦ iInf₂_le n ⟨f, hf, p, hp, hcol⟩
  · exact le_iInf₂ fun n ⟨f, hf, p, hp, hcol⟩ ↦
      (iInf₂_le p hp).trans (by rw [vNumberAt_def]; exact iInf₂_le n ⟨f, hf, hcol⟩)

/-- Upper bound `I.vNumberAt p ≤ n` from a degree-`n` homogeneous colon witness `I.colon {f} = p`.
-/
theorem vNumberAt_le_of_colon {I p : Ideal (MvPolynomial V K)} {n : ℕ}
    {f : MvPolynomial V K} (hf : f ∈ MvPolynomial.homogeneousSubmodule V K n)
    (hcol : I.colon {f} = p) : I.vNumberAt p ≤ n :=
  iInf₂_le n ⟨f, hf, hcol⟩

/-- Upper bound `I.vNumber ≤ n` from a degree-`n` homogeneous colon witness
`I.colon {f} = p` with `p ∈ I.associatedPrimes`. -/
theorem vNumber_le_of_colon {I p : Ideal (MvPolynomial V K)} {n : ℕ}
    {f : MvPolynomial V K} (hf : f ∈ MvPolynomial.homogeneousSubmodule V K n)
    (hp : p ∈ I.associatedPrimes) (hcol : I.colon {f} = p) : I.vNumber ≤ n :=
  iInf₂_le n ⟨f, hf, p, hp, hcol⟩

/-- Upper bound `I.vNumberNat ≤ n` from a degree-`n` homogeneous colon witness
`I.colon {f} = p` with `p ∈ I.associatedPrimes`. -/
theorem vNumberNat_le_of_colon {I p : Ideal (MvPolynomial V K)} {n : ℕ}
    {f : MvPolynomial V K} (hf : f ∈ MvPolynomial.homogeneousSubmodule V K n)
    (hp : p ∈ I.associatedPrimes) (hcol : I.colon {f} = p) : I.vNumberNat ≤ n :=
  Nat.sInf_le ⟨f, hf, p, hp, hcol⟩

private lemma colon_singleton_zero_ideal (I : Ideal (MvPolynomial V K)) :
    I.colon {(0 : MvPolynomial V K)} = ⊤ := by ext x; simp [Submodule.mem_colon_singleton]

/-- The local $v$-number of any ideal `I` at `⊤` is `0` (witnessed by `f = 0` of degree `0`). -/
@[simp, grind =]
theorem vNumberAt_top (I : Ideal (MvPolynomial V K)) : I.vNumberAt ⊤ = 0 :=
  le_antisymm (vNumberAt_le_of_colon (Submodule.zero_mem _) (colon_singleton_zero_ideal I)) bot_le

/-- The natural-number local $v$-number of any ideal `I` at `⊤` is `0`. -/
@[simp, grind =]
theorem vNumberAtNat_top (I : Ideal (MvPolynomial V K)) : I.vNumberAtNat ⊤ = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨0, Submodule.zero_mem _, colon_singleton_zero_ideal I⟩)

/-- The global $v$-number of the unit ideal `⊤` is `⊤`. -/
@[simp, grind =]
theorem vNumber_top : (⊤ : Ideal (MvPolynomial V K)).vNumber = ⊤ := by
  have hass : (⊤ : Ideal (MvPolynomial V K)).associatedPrimes = ∅ := by
    rw [Ideal.ideal_associatedPrimes_eq_quotient]; exact associatedPrimes.eq_empty_of_subsingleton
  rw [vNumber_eq_iInf_vNumberAt, hass]; simp

/-- The natural-number global $v$-number of the unit ideal `⊤` is `0`. -/
@[simp, grind =]
theorem vNumberNat_top : (⊤ : Ideal (MvPolynomial V K)).vNumberNat = 0 := by
  have hass : (⊤ : Ideal (MvPolynomial V K)).associatedPrimes = ∅ := by
    rw [Ideal.ideal_associatedPrimes_eq_quotient]; exact associatedPrimes.eq_empty_of_subsingleton
  rw [vNumberNat_def, hass]; simp

end VNumberDefs

section MonomialVNumber

private lemma coe_sInf_eq_iInf {S : Set ℕ} (hne : S.Nonempty) :
    ((sInf S : ℕ) : ℕ∞) = ⨅ (n : ℕ) (_ : n ∈ S), (n : ℕ∞) :=
  le_antisymm (le_iInf₂ fun _ hn ↦ Nat.cast_le.mpr (Nat.sInf_le hn))
    (iInf₂_le (sInf S) (Nat.sInf_mem hne))

private lemma exists_vNumber_witness_of_isMonomialIdeal {V K : Type*} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hne : I ≠ ⊤) :
    ∃ (n : ℕ) (f : MvPolynomial V K) (p : Ideal (MvPolynomial V K)),
      f ∈ MvPolynomial.homogeneousSubmodule V K n ∧ p ∈ I.associatedPrimes ∧
        I.colon {f} = p := by
  have hnt : Nontrivial (MvPolynomial V K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty (MvPolynomial V K) (MvPolynomial V K ⧸ I)
  have hp_ideal : p ∈ I.associatedPrimes := (Ideal.ideal_associatedPrimes_eq_quotient I).symm ▸ hp
  obtain ⟨_, α, hα⟩ := hI.exists_monomial_colon_eq_of_mem_associatedPrimes hp_ideal
  exact ⟨α.degree, MvPolynomial.monomial α (1 : K), p,
    (MvPolynomial.mem_homogeneousSubmodule α.degree _).mpr
      (MvPolynomial.isHomogeneous_monomial 1 rfl), hp_ideal, hα⟩

/-- Over `[Field K] [Finite V]`, for any proper monomial ideal `I ≠ ⊤`, `(I.vNumberNat : ℕ∞)`
coincides with `I.vNumber` (as `I.associatedPrimes` is nonempty and every associated prime is
realized as the colon ideal of a homogeneous monomial). -/
theorem coe_vNumberNat_eq_vNumber {V K : Type*} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hne : I ≠ ⊤) :
    (I.vNumberNat : ℕ∞) = I.vNumber := by
  obtain ⟨n, f, p, hf, hp, hcol⟩ := exists_vNumber_witness_of_isMonomialIdeal hI hne
  rw [vNumberNat_def, vNumber_def]
  exact coe_sInf_eq_iInf ⟨n, f, hf, p, hp, hcol⟩

/-- Over `[Field K] [Finite V]`, any proper monomial ideal `I ≠ ⊤` admits a homogeneous element `f`
of degree `I.vNumberNat` and an associated prime `p ∈ I.associatedPrimes` with `I.colon {f} = p`.
-/
theorem exists_homogeneous_colon_eq_of_vNumberNat {V K : Type*} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hne : I ≠ ⊤) :
    ∃ f ∈ MvPolynomial.homogeneousSubmodule V K I.vNumberNat,
      ∃ p ∈ I.associatedPrimes, I.colon {f} = p := by
  obtain ⟨n, f, p, hf, hp, hcol⟩ := exists_vNumber_witness_of_isMonomialIdeal hI hne
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ g ∈ MvPolynomial.homogeneousSubmodule V K m,
      ∃ q ∈ I.associatedPrimes, I.colon {g} = q})
    ⟨n, f, hf, p, hp, hcol⟩

end MonomialVNumber

end Ideal

/-! ### 2. Jaramillo–Villarreal regularity bound for squarefree monomial ideals -/

namespace SimpleGraph

private theorem isSquarefreeMonomialIdeal_edgeIdeal {V : Type*} (G : SimpleGraph V)
    (R : Type*) [CommSemiring R] :
    MvPolynomial.IsSquarefreeMonomialIdeal (G.edgeIdeal R) := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
  exact MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal R G.indepLowerSet

end SimpleGraph

namespace Ideal

section SquarefreeRegBound

open CategoryTheory TauCeti

universe u

attribute [local instance] mvPolynomialGradedAlgebra

private theorem isHomogeneous_bot_ideal {V : Type u} {k : Type u} [CommRing k] :
    (⊥ : Ideal (MvPolynomial V k)).IsHomogeneous (mvPolynomialGrade V k) := fun _ _ hx ↦ by
  rw [Submodule.mem_bot] at hx; subst hx; simp

private noncomputable def quotientBotIsoRegular {V : Type u} {k : Type u} [CommRing k] :
    quotientIdealObj V k ⊥ isHomogeneous_bot_ideal ≅
      GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k) := by
  let e := RingEquiv.quotientBot (MvPolynomial V k)
  refine GradedModuleCat.isoMk
    { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply,
      right_inv := e.apply_symm_apply, map_add' := e.map_add,
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := ⊥) x
        exact map_mul e (Ideal.Quotient.mk ⊥ r) (Ideal.Quotient.mk ⊥ a) } fun p x ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := ⊥) x
  change Ideal.Quotient.mk ⊥ a ∈
      (quotientIdealObj V k ⊥ isHomogeneous_bot_ideal).grading.piece p ↔
    a ∈ (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).grading.piece p
  rw [mem_quotientIdealGrading_piece_iff, InternalGrading.ofDecomposition_piece]
  exact ⟨fun ⟨b, hb, hmk⟩ ↦ (sub_eq_zero.mp (Ideal.Quotient.eq.mp hmk)) ▸ hb,
    fun ha ↦ ⟨a, ha, rfl⟩⟩

private noncomputable def quotientIdealObjIsoOfEq {V k : Type u} [CommRing k]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V k))
    (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V k)) (heq : I₁ = I₂) :
    quotientIdealObj V k I₁ hI₁ ≅ quotientIdealObj V k I₂ hI₂ :=
  eqToIso (by subst heq; rfl)

private theorem polyReg_quotientIdealObj_of_eq_bot {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hbot : I = ⊥) : polyReg (quotientIdealObj V k I hI) = 0 := by
  rw [polyReg_of_iso (quotientIdealObjIsoOfEq hI isHomogeneous_bot_ideal hbot),
    polyReg_of_iso quotientBotIsoRegular, polyReg_regular]

private theorem polyReg_quotientIdealObj_of_eq_top {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (htop : I = ⊤) : polyReg (quotientIdealObj V k I hI) = ⊥ :=
  (polyReg_eq_bot_iff _).mpr (Ideal.Quotient.subsingleton_iff.mpr htop)

private lemma mem_ideal_span_squarefreeMonomial_iff {V k : Type*} [CommSemiring k]
    [Nontrivial k] (s : Set (Finset V)) (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : k) ∈
        Ideal.span ((MvPolynomial.squarefreeMonomial k) '' s) ↔
      ∃ σ ∈ s, (σ : Set V) ⊆ β.support := by
  classical
  have himg : (MvPolynomial.squarefreeMonomial k) '' s =
      (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) ''
        ((fun σ : Finset V ↦ σ.sum fun i ↦ Finsupp.single i 1) '' s) := by
    ext p; simp only [Set.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.sum fun i ↦ Finsupp.single i 1, ⟨σ, hσ, rfl⟩,
        (MvPolynomial.squarefreeMonomial_eq_monomial k σ).symm⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, hσ, MvPolynomial.squarefreeMonomial_eq_monomial k σ⟩
  rw [himg, MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun σ ↦ and_congr_right fun _ ↦
    MvPolynomial.finset_sum_single_one_le_iff

private lemma monomial_one_mem_iff_squarefreeMonomial_support_mem {V k : Type*}
    [CommSemiring k] [Nontrivial k] {I : Ideal (MvPolynomial V k)}
    (hIsq : MvPolynomial.IsSquarefreeMonomialIdeal I) (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : k) ∈ I ↔
      MvPolynomial.squarefreeMonomial k β.support ∈ I := by
  rw [MvPolynomial.isSquarefreeMonomialIdeal_iff] at hIsq
  obtain ⟨s, rfl⟩ := hIsq
  rw [mem_ideal_span_squarefreeMonomial_iff, MvPolynomial.squarefreeMonomial_eq_monomial,
    mem_ideal_span_squarefreeMonomial_iff, MvPolynomial.support_finset_sum_single_one]

private lemma map_rename_subtype_val_span_squarefreeMonomial {V k : Type*} [CommSemiring k]
    (v : V) (S : Set (Finset {u : V // u ≠ v})) :
    Ideal.map (MvPolynomial.rename (R := k) (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
        (Ideal.span ((MvPolynomial.squarefreeMonomial k) '' S)) =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) ''
        ((Finset.map ⟨Subtype.val, Subtype.val_injective⟩) '' S)) := by
  rw [Ideal.map_span]; congr 1; ext p
  simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    refine ⟨s'.map ⟨Subtype.val, Subtype.val_injective⟩, ⟨s', hs', rfl⟩, ?_⟩
    rw [MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def, map_prod,
      Finset.prod_map]; simp
  · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    refine ⟨MvPolynomial.squarefreeMonomial k s', ⟨s', hs', rfl⟩, ?_⟩
    rw [MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def, map_prod,
      Finset.prod_map]; simp

private lemma colon_X_eq_map_rename_subtype_val_of_isSquarefree {V k : Type*} [CommSemiring k]
    [Nontrivial k] [DecidableEq V] {I : Ideal (MvPolynomial V k)}
    (hIsq : MvPolynomial.IsSquarefreeMonomialIdeal I) (v : V) :
    let ι : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let S₁ : Set (Finset {u : V // u ≠ v}) :=
      {s' | MvPolynomial.squarefreeMonomial k (insert v (s'.map ι)) ∈ I}
    I.colon {MvPolynomial.X v} =
      Ideal.map (MvPolynomial.rename (R := k) (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
        (Ideal.span ((MvPolynomial.squarefreeMonomial k) '' S₁)) := by
  intro ι S₁
  set J₁' : Ideal (MvPolynomial {u : V // u ≠ v} k) :=
    Ideal.span ((MvPolynomial.squarefreeMonomial k) '' S₁)
  set renameHom := (MvPolynomial.rename (R := k) (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
  have hcol_mon : MvPolynomial.IsMonomialIdeal (I.colon {MvPolynomial.X v}) := by
    rw [show (MvPolynomial.X v : MvPolynomial V k) =
      MvPolynomial.monomial (Finsupp.single v 1) 1 from rfl]
    exact hIsq.isMonomialIdeal.isMonomialIdeal_colon_singleton_monomial _
  have hmap_eq : Ideal.map renameHom J₁' =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) '' ((Finset.map ι) '' S₁)) :=
    map_rename_subtype_val_span_squarefreeMonomial v S₁
  have hmap_mon : MvPolynomial.IsMonomialIdeal (Ideal.map renameHom J₁') :=
    hmap_eq ▸ (MvPolynomial.isSquarefreeMonomialIdeal_span_image
      ((Finset.map ι) '' S₁)).isMonomialIdeal
  refine (hcol_mon.ext_iff hmap_mon).mpr fun α ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul,
    monomial_one_mem_iff_squarefreeMonomial_support_mem hIsq, hmap_eq,
    mem_ideal_span_squarefreeMonomial_iff]
  have hsupp_eq : (α + Finsupp.single v 1).support = insert v α.support := by
    ext u; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert]
    by_cases huv : u = v <;> simp [huv, Ne.symm]
  rw [hsupp_eq]
  let s' : Finset {u : V // u ≠ v} :=
    (α.support.erase v).preimage Subtype.val Subtype.val_injective.injOn
  have hs'_map : s'.map ι = α.support.erase v := by
    ext u
    simp only [Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, Function.Embedding.coeFn_mk,
      ι, s']
    constructor
    · rintro ⟨⟨w, hw⟩, ⟨_, hwu⟩, rfl⟩; exact ⟨hw, hwu⟩
    · rintro ⟨huv, hu⟩; exact ⟨⟨u, huv⟩, ⟨huv, hu⟩, rfl⟩
  have hins_eq : insert v (s'.map ι) = insert v α.support := by
    rw [hs'_map]; ext u; by_cases huv : u = v <;> simp [huv]
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine ⟨fun hmem ↦ ⟨s', by rw [Set.mem_ofPred_eq, hins_eq]; exact hmem,
      by rw [hs'_map]; exact Finset.coe_subset.mpr (Finset.erase_subset v α.support)⟩,
    fun ⟨t', ht'S, ht'sub⟩ ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at ht'S
  have hv_notMem : v ∉ t'.map ι := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and, ι]
    rintro ⟨u, hu⟩ _ huv; exact hu huv
  have ht'_sub_s' : t'.map ι ⊆ s'.map ι := by
    rw [hs'_map]
    exact fun u hu ↦ Finset.mem_erase.mpr ⟨fun huv ↦ hv_notMem (huv ▸ hu),
      Finset.coe_subset.mp ht'sub hu⟩
  obtain ⟨q, hq⟩ := MvPolynomial.squarefreeMonomial_dvd_of_subset k
    (Finset.insert_subset_insert v ht'_sub_s')
  rw [← hins_eq, hq]; exact Ideal.mul_mem_right q I ht'S

private lemma sup_X_eq_map_rename_subtype_val_sup_X_of_isSquarefree {V k : Type*}
    [CommSemiring k] [Nontrivial k] {I : Ideal (MvPolynomial V k)}
    (hIsq : MvPolynomial.IsSquarefreeMonomialIdeal I) (v : V) :
    let ι : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let S₂ : Set (Finset {u : V // u ≠ v}) :=
      {s' | MvPolynomial.squarefreeMonomial k (s'.map ι) ∈ I}
    I ⊔ Ideal.span {MvPolynomial.X v} =
      Ideal.map (MvPolynomial.rename (R := k) (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
          (Ideal.span ((MvPolynomial.squarefreeMonomial k) '' S₂)) ⊔
        Ideal.span {MvPolynomial.X v} := by
  classical
  intro ι S₂
  set J₂' : Ideal (MvPolynomial {u : V // u ≠ v} k) :=
    Ideal.span ((MvPolynomial.squarefreeMonomial k) '' S₂)
  set renameHom := (MvPolynomial.rename (R := k) (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
  have hspanX_mon : MvPolynomial.IsMonomialIdeal
      (Ideal.span {(MvPolynomial.X v : MvPolynomial V k)}) := by
    rw [← Set.image_singleton (f := MvPolynomial.X), ← MvPolynomial.coordVarIdeal_def]
    exact MvPolynomial.isMonomialIdeal_coordVarIdeal k {v}
  have hmap_eq : Ideal.map renameHom J₂' =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) '' ((Finset.map ι) '' S₂)) :=
    map_rename_subtype_val_span_squarefreeMonomial v S₂
  have hmap_mon : MvPolynomial.IsMonomialIdeal (Ideal.map renameHom J₂') :=
    hmap_eq ▸ (MvPolynomial.isSquarefreeMonomialIdeal_span_image
      ((Finset.map ι) '' S₂)).isMonomialIdeal
  refine ((hIsq.isMonomialIdeal.sup hspanX_mon).ext_iff
    (hmap_mon.sup hspanX_mon)).mpr fun α ↦ ?_
  rw [hIsq.isMonomialIdeal.monomial_mem_sup_iff hspanX_mon,
    hmap_mon.monomial_mem_sup_iff hspanX_mon]
  by_cases hαv : α v = 0
  · have hv_notMem : v ∉ α.support := Finsupp.notMem_support_iff.mpr hαv
    let s' : Finset {u : V // u ≠ v} :=
      α.support.preimage Subtype.val Subtype.val_injective.injOn
    have hs'_map : s'.map ι = α.support := by
      ext u; simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk, ι, s']
      constructor
      · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
      · intro hu; exact ⟨⟨u, fun huv ↦ hv_notMem (huv ▸ hu)⟩, hu, rfl⟩
    refine or_congr_left ?_
    rw [monomial_one_mem_iff_squarefreeMonomial_support_mem hIsq, hmap_eq,
      mem_ideal_span_squarefreeMonomial_iff]
    simp only [Set.mem_image, exists_exists_and_eq_and]
    refine ⟨fun hmem ↦ ⟨s', by rw [Set.mem_ofPred_eq, hs'_map]; exact hmem, by rw [hs'_map]⟩,
      fun ⟨t', ht'S, ht'sub⟩ ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at ht'S
    obtain ⟨q, hq⟩ := MvPolynomial.squarefreeMonomial_dvd_of_subset k (Finset.coe_subset.mp ht'sub)
    exact hq ▸ Ideal.mul_mem_right q I ht'S
  · have hmemX : MvPolynomial.monomial α (1 : k) ∈
        Ideal.span {(MvPolynomial.X v : MvPolynomial V k)} :=
      MvPolynomial.monomial_one_mem_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hαv)) (Ideal.subset_span rfl)
    simp [hmemX]

private noncomputable def evNe {V k : Type*} [CommRing k] (v : V) :
    MvPolynomial V k →+* MvPolynomial {u : V // u ≠ v} k :=
  (MvPolynomial.aeval fun u : V ↦
    by classical exact if h : u = v then 0 else MvPolynomial.X ⟨u, h⟩).toRingHom

private lemma evNe_comp_rename {V k : Type*} [CommRing k] (v : V) :
    (evNe (V := V) (k := k) v).comp
        (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom =
      RingHom.id (MvPolynomial {u : V // u ≠ v} k) := by
  classical
  exact MvPolynomial.ringHom_ext (fun c ↦ by simp [evNe])
    fun ⟨u, hu⟩ ↦ by simp [evNe, hu]

private lemma ringKrullDim_quotient_le_of_sup_X_eq {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} (v : V) {J' : Ideal (MvPolynomial {u : V // u ≠ v} k)}
    (hsup : I ⊔ Ideal.span {MvPolynomial.X v} =
      Ideal.map (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom J' ⊔
        Ideal.span {MvPolynomial.X v}) :
    ringKrullDim (MvPolynomial {u : V // u ≠ v} k ⧸ J') ≤
      ringKrullDim (MvPolynomial V k ⧸ I) := by
  classical
  let ψ : MvPolynomial V k →+* MvPolynomial {u : V // u ≠ v} k ⧸ J' :=
    (Ideal.Quotient.mk J').comp (evNe (V := V) (k := k) v)
  have hcomp : ∀ g' : MvPolynomial {u : V // u ≠ v} k,
      evNe (V := V) (k := k) v (MvPolynomial.rename Subtype.val g') = g' :=
    fun g' ↦ RingHom.congr_fun (evNe_comp_rename (V := V) (k := k) v) g'
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨MvPolynomial.rename Subtype.val g', by simp [ψ, hcomp g']⟩
  have hI_ker : I ≤ RingHom.ker ψ := fun f hf ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Ideal.mem_sup_left hf)
    rw [RingHom.mem_ker, map_add]
    have ha0 : ψ a = 0 := RingHom.mem_ker.mp ((Ideal.map_le_iff_le_comap.mpr fun g' hg' ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker]
      simp [ψ, hcomp g', Ideal.Quotient.eq_zero_iff_mem.mpr hg']) ha)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have hX : evNe (V := V) (k := k) v (MvPolynomial.X v) = 0 := by simp [evNe]
    simp [ψ, ha0, hX]
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.lift I ψ hI_ker)
    (Ideal.Quotient.lift_surjective_of_surjective I hI_ker hψ_surj)

private lemma ringKrullDim_quotient_colon_X_eq {V k : Type*} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (v : V) {J' : Ideal (MvPolynomial {u : V // u ≠ v} k)}
    (hcol : I.colon {MvPolynomial.X v} =
      Ideal.map (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom J') :
    ringKrullDim (MvPolynomial V k ⧸ I.colon {MvPolynomial.X v}) =
      ringKrullDim (MvPolynomial {u : V // u ≠ v} k ⧸ J') + 1 := by
  classical
  let V' := {u : V // u ≠ v}
  let φ : MvPolynomial V k ≃+* Polynomial (MvPolynomial V' k) :=
    ((MvPolynomial.renameEquiv k (Equiv.optionSubtypeNe v).symm).trans
      (MvPolynomial.optionEquivLeft k V')).toRingEquiv
  have hcomp_C : φ.toRingHom.comp
      (MvPolynomial.rename (Subtype.val : V' → V)).toRingHom = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φ]
    · intro u'; simp [φ, Equiv.optionSubtypeNe_symm_of_ne u'.2]
  have hmap_col : (I.colon {MvPolynomial.X v}).map φ.toRingHom = J'.map Polynomial.C := by
    rw [hcol, Ideal.map_map, hcomp_C]
  let e : (MvPolynomial V k ⧸ I.colon {MvPolynomial.X v}) ≃+*
      Polynomial (MvPolynomial V' k ⧸ J') :=
    (Ideal.quotientEquiv (I.colon {MvPolynomial.X v}) (J'.map Polynomial.C) φ hmap_col.symm).trans
      J'.polynomialQuotientEquivQuotientPolynomial.symm
  exact (ringKrullDim_eq_of_ringEquiv e).trans Polynomial.ringKrullDim_of_isNoetherianRing

private lemma le_of_add_one_le_succ {x : WithBot ℕ∞} {d' : ℕ}
    (hx : 0 ≤ x) (hx1 : x + 1 ≤ ((d' + 1 : ℕ) : WithBot ℕ∞)) :
    x ≤ (d' : WithBot ℕ∞) := by
  cases x with
  | bot => exact absurd hx (not_le_of_gt (WithBot.bot_lt_coe 0))
  | coe a =>
      cases a with
      | top =>
          exfalso
          have htop : (((⊤ : ℕ∞) : WithBot ℕ∞) + 1) = (⊤ : WithBot ℕ∞) := rfl
          rw [htop] at hx1
          exact not_le_of_gt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (d' + 1))) hx1
      | coe n =>
          have hx1' : (n : ℕ∞) + 1 ≤ ((d' + 1 : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp hx1
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at hx1'
          exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))

private theorem polyReg_quotientIdealObj_le_of_ringKrullDim_le_aux {k : Type u} [Field k] :
    ∀ (n : ℕ) {V : Type u} [Fintype V], Fintype.card V = n →
      ∀ {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k)),
        MvPolynomial.IsSquarefreeMonomialIdeal I → ∀ {d : ℕ},
        ringKrullDim (MvPolynomial V k ⧸ I) ≤ (d : WithBot ℕ∞) →
        polyReg (quotientIdealObj V k I hI) ≤ ((d : ℤ) : WithBot ℤ) := by
  intro n
  induction n with
  | zero =>
      intro V _ hcard I hI hIsq d _
      by_cases hItop : I = ⊤
      · rw [polyReg_quotientIdealObj_of_eq_top hI hItop]; exact bot_le
      · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
        rw [MvPolynomial.isSquarefreeMonomialIdeal_iff] at hIsq
        obtain ⟨s, rfl⟩ := hIsq
        have hs_emp : s = ∅ := by
          ext σ; simp only [Set.mem_empty_iff_false, iff_false]; intro hσ
          have hσ_emp : σ = ∅ := Finset.eq_empty_of_isEmpty σ
          subst hσ_emp
          have h1 : (1 : MvPolynomial V k) ∈
              Ideal.span ((MvPolynomial.squarefreeMonomial k) '' s) := by
            rw [← MvPolynomial.squarefreeMonomial_empty k]; exact Ideal.subset_span ⟨∅, hσ, rfl⟩
          exact hItop (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        have hbot : Ideal.span ((MvPolynomial.squarefreeMonomial k) '' s) = ⊥ := by
          rw [hs_emp, Set.image_empty, Ideal.span_empty]
        rw [polyReg_quotientIdealObj_of_eq_bot hI hbot]
        exact WithBot.coe_le_coe.mpr (Nat.cast_nonneg d)
  | succ m ih =>
      intro V _ hcard I hI hIsq d hdim
      classical
      by_cases hItop : I = ⊤
      · rw [polyReg_quotientIdealObj_of_eq_top hI hItop]; exact bot_le
      · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
        let V' : Type u := {u : V // u ≠ v}
        have hcard' : Fintype.card V' = m := by
          have hc := Fintype.card_subtype_compl (fun u : V ↦ u = v)
          have hc1 : Fintype.card {u : V // u = v} = 1 := Fintype.card_unique
          rw [hc1, hcard] at hc; exact hc
        let ι : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        let S₁ : Set (Finset V') :=
          {s' | MvPolynomial.squarefreeMonomial k (insert v (s'.map ι)) ∈ I}
        let S₂ : Set (Finset V') := {s' | MvPolynomial.squarefreeMonomial k (s'.map ι) ∈ I}
        let J₁' := Ideal.span ((MvPolynomial.squarefreeMonomial k) '' S₁)
        let J₂' := Ideal.span ((MvPolynomial.squarefreeMonomial k) '' S₂)
        have hJ₁'_sq := MvPolynomial.isSquarefreeMonomialIdeal_span_image (R := k) S₁
        have hJ₂'_sq := MvPolynomial.isSquarefreeMonomialIdeal_span_image (R := k) S₂
        have hJ₁' := isHomogeneous_ideal_of_isMonomialIdeal V' k hJ₁'_sq.isMonomialIdeal
        have hJ₂' := isHomogeneous_ideal_of_isMonomialIdeal V' k hJ₂'_sq.isMonomialIdeal
        have hcol_eq := colon_X_eq_map_rename_subtype_val_of_isSquarefree hIsq v
        have hsup_eq := sup_X_eq_map_rename_subtype_val_sup_X_of_isSquarefree hIsq v
        have hreg_le : polyReg (quotientIdealObj V k I hI) ≤
            max (polyReg (quotientIdealObj V' k J₁' hJ₁') + (1 : WithBot ℤ))
              (polyReg (quotientIdealObj V' k J₂' hJ₂')) := by
          have hcs := polyReg_quotientIdealObj_le_colon_sup
            (X_mem_mvPolynomialGrade_one V k v) hI
          have h1 : polyReg (quotientIdealObj V k (I.colon {MvPolynomial.X v})
              (hI.colon_singleton ⟨1, X_mem_mvPolynomialGrade_one V k v⟩)) =
              polyReg (quotientIdealObj V' k J₁' hJ₁') :=
            (polyReg_of_iso (quotientIdealObjIsoOfEq _
              (isHomogeneous_map_rename Subtype.val hJ₁') hcol_eq)).trans
              (polyReg_quotientIdealObj_rename_subtype_val v J₁' hJ₁')
          have h2 : polyReg (quotientIdealObj V k (I ⊔ Ideal.span {MvPolynomial.X v})
              (hI.sup (Ideal.homogeneous_span _ _
                (by rintro _ rfl; exact ⟨1, X_mem_mvPolynomialGrade_one V k v⟩)))) =
              polyReg (quotientIdealObj V' k J₂' hJ₂') :=
            (polyReg_of_iso (quotientIdealObjIsoOfEq _
              ((isHomogeneous_map_rename Subtype.val hJ₂').sup (isHomogeneous_span_X v))
              hsup_eq)).trans
              (polyReg_quotientIdealObj_rename_subtype_val_sup_X v J₂' hJ₂')
          simpa only [h1, h2, WithBot.coe_one] using hcs
        have hbranch₂ : polyReg (quotientIdealObj V' k J₂' hJ₂') ≤ ((d : ℤ) : WithBot ℤ) :=
          ih hcard' hJ₂' hJ₂'_sq ((ringKrullDim_quotient_le_of_sup_X_eq v hsup_eq).trans hdim)
        have hbranch₁ :
            polyReg (quotientIdealObj V' k J₁' hJ₁') + (1 : WithBot ℤ) ≤
              ((d : ℤ) : WithBot ℤ) := by
          by_cases hJ₁'_top : J₁' = ⊤
          · rw [polyReg_quotientIdealObj_of_eq_top hJ₁' hJ₁'_top]; exact bot_le
          · have hnt' : Nontrivial (MvPolynomial V' k ⧸ J₁') :=
              Ideal.Quotient.nontrivial_iff.mpr hJ₁'_top
            have h0le : 0 ≤ ringKrullDim (MvPolynomial V' k ⧸ J₁') :=
              ringKrullDim_nonneg_of_nontrivial
            have hfac_surj : Function.Surjective
                (Ideal.Quotient.factor (Ideal.le_colon : I ≤ I.colon {MvPolynomial.X v})) :=
              fun y ↦ let ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y
                ⟨Ideal.Quotient.mk I x, hx⟩
            have hdim_succ :
                ringKrullDim (MvPolynomial V' k ⧸ J₁') + 1 ≤ (d : WithBot ℕ∞) :=
              (ringKrullDim_quotient_colon_X_eq v hcol_eq).symm.trans_le
                ((ringKrullDim_le_of_surjective _ hfac_surj).trans hdim)
            cases d with
            | zero =>
                exfalso
                have h1_le : (1 : WithBot ℕ∞) ≤
                    ringKrullDim (MvPolynomial V' k ⧸ J₁') + 1 :=
                  by simpa using add_le_add_left h0le 1
                exact not_le_of_gt (WithBot.coe_lt_coe.mpr (by decide : (0 : ℕ∞) < 1))
                  (h1_le.trans hdim_succ)
            | succ d' =>
                have ih₁ := ih hcard' hJ₁' hJ₁'_sq (le_of_add_one_le_succ h0le hdim_succ)
                simpa [Nat.cast_add, Nat.cast_one, WithBot.coe_add] using
                  add_le_add_left ih₁ (1 : WithBot ℤ)
        exact hreg_le.trans (max_le hbranch₁ hbranch₂)

/-- **Jaramillo–Villarreal regularity bound (bounded-dimension form).** Over a field `k` and
finite variable type `V`, if `I` is a squarefree monomial ideal in `MvPolynomial V k` with
`ringKrullDim (MvPolynomial V k ⧸ I) ≤ d`, then
`polyReg (quotientIdealObj V k I hI) ≤ d`. -/
theorem polyReg_quotientIdealObj_le_of_ringKrullDim_le {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hIsq : MvPolynomial.IsSquarefreeMonomialIdeal I) {d : ℕ}
    (hdim : ringKrullDim (MvPolynomial V k ⧸ I) ≤ (d : WithBot ℕ∞)) :
    polyReg (quotientIdealObj V k I hI) ≤ ((d : ℤ) : WithBot ℤ) := by
  have hFin : Fintype V := Fintype.ofFinite V
  exact polyReg_quotientIdealObj_le_of_ringKrullDim_le_aux
    (Fintype.card V) rfl hI hIsq hdim

/-- **Jaramillo–Villarreal regularity bound.** Over a field `k` and finite variable type `V`, for
every squarefree monomial ideal `I` in `MvPolynomial V k`,
`\mathrm{reg}(S / I) \le \dim(S / I)`. -/
theorem polyReg_quotientIdealObj_le_ringKrullDim {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hIsq : MvPolynomial.IsSquarefreeMonomialIdeal I) :
    polyReg (quotientIdealObj V k I hI) ≤
      WithBot.map (fun n : ℕ∞ ↦ (n.toNat : ℤ)) (ringKrullDim (MvPolynomial V k ⧸ I)) := by
  have hFin : Fintype V := Fintype.ofFinite V
  cases hdim : ringKrullDim (MvPolynomial V k ⧸ I) with
  | bot =>
      have : Subsingleton (quotientIdealObj V k I hI) :=
        ringKrullDim_eq_bot_iff_subsingleton.mp hdim
      rw [(polyReg_eq_bot_iff _).mpr inferInstance, WithBot.map_bot]
  | coe a =>
      cases a with
      | top =>
          exfalso
          have hle : ringKrullDim (MvPolynomial V k ⧸ I) ≤ (Fintype.card V : WithBot ℕ∞) := by
            refine (ringKrullDim_quotient_le I).trans_eq ?_
            rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
              ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card]
          rw [hdim] at hle
          exact not_le_of_gt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (Fintype.card V))) hle
      | coe d => simpa using polyReg_quotientIdealObj_le_of_ringKrullDim_le hI hIsq hdim.le

end SquarefreeRegBound

end Ideal

section GraphKrullAndReg

private noncomputable def evCompl (V k : Type*) [CommRing k] (S : Set V) :
    MvPolynomial V k →+* MvPolynomial {v : V // v ∉ S} k :=
  (MvPolynomial.aeval fun v : V ↦
    by classical exact if hv : v ∈ S then 0 else MvPolynomial.X ⟨v, hv⟩).toRingHom

private lemma evCompl_comp_rename (V k : Type*) [CommRing k] (S : Set V) :
    (evCompl V k S).comp
        (MvPolynomial.rename (Subtype.val : {v : V // v ∉ S} → V)).toRingHom =
      RingHom.id (MvPolynomial {v : V // v ∉ S} k) := by
  classical
  exact MvPolynomial.ringHom_ext (fun c ↦ by simp [evCompl])
    fun ⟨v, hv⟩ ↦ by simp [evCompl, hv]

private lemma ker_evCompl (V k : Type*) [CommRing k] (S : Set V) :
    RingHom.ker (evCompl V k S) = MvPolynomial.coordVarIdeal k S := by
  classical
  let ιRing := (MvPolynomial.rename (R := k) (Subtype.val : {v : V // v ∉ S} → V)).toRingHom
  have hsub : ∀ f : MvPolynomial V k,
      f - ιRing (evCompl V k S f) ∈ MvPolynomial.coordVarIdeal k S := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c =>
        have hc : ιRing (evCompl V k S (MvPolynomial.C c)) = MvPolynomial.C c := by
          simp [evCompl, ιRing]
        rw [hc, sub_self]; exact Submodule.zero_mem _
    | add p q hp hq =>
        rw [map_add, map_add, add_sub_add_comm]; exact Submodule.add_mem _ hp hq
    | mul_X p u hp =>
        by_cases hu : u ∈ S
        · have h0 : evCompl V k S (p * MvPolynomial.X u) = 0 := by simp [evCompl, hu]
          rw [h0, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ p
            (by rw [MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span ⟨u, hu, rfl⟩)
        · have hx : ιRing (evCompl V k S (p * MvPolynomial.X u)) =
              ιRing (evCompl V k S p) * MvPolynomial.X u := by
            have hX : evCompl V k S (MvPolynomial.X u) = MvPolynomial.X ⟨u, hu⟩ := by
              simp [evCompl, hu]
            rw [map_mul, map_mul, hX]; simp [ιRing]
          rw [hx, ← sub_mul]; exact (MvPolynomial.coordVarIdeal k S).mul_mem_right _ hp
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · rw [RingHom.mem_ker] at hf; have h := hsub f; rwa [hf, map_zero, sub_zero] at h
  · rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hv, rfl⟩; simp [RingHom.mem_ker, evCompl, hv]

private noncomputable def quotientCoordVarIdealEquiv (V k : Type*) [CommRing k] (S : Set V) :
    (MvPolynomial V k ⧸ MvPolynomial.coordVarIdeal k S) ≃+*
      MvPolynomial {v : V // v ∉ S} k :=
  (Ideal.quotEquivOfEq (ker_evCompl V k S).symm).trans
    (RingHom.quotientKerEquivOfRightInverse (f := evCompl V k S)
      (g := (MvPolynomial.rename (Subtype.val : {v : V // v ∉ S} → V)).toRingHom)
      fun x ↦ RingHom.congr_fun (evCompl_comp_rename V k S) x)

private theorem ringKrullDim_quotient_coordVarIdeal (V k : Type*) [Field k] [Finite V]
    (S : Set V) :
    ringKrullDim (MvPolynomial V k ⧸ MvPolynomial.coordVarIdeal k S) =
      (Nat.card {v : V // v ∉ S} : WithBot ℕ∞) := by
  rw [ringKrullDim_eq_of_ringEquiv (quotientCoordVarIdealEquiv V k S),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add]

private theorem ringKrullDim_quotient_coordVarIdeal_le_of_le {V k : Type*} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} {C : Set V} (hle : I ≤ MvPolynomial.coordVarIdeal k C) :
    (Nat.card {v : V // v ∉ C} : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial V k ⧸ I) := by
  have hfac_surj : Function.Surjective (Ideal.Quotient.factor hle) :=
    fun y ↦ let ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y; ⟨Ideal.Quotient.mk I x, hx⟩
  rw [← ringKrullDim_quotient_coordVarIdeal V k C]
  exact ringKrullDim_le_of_surjective _ hfac_surj

private theorem ringKrullDim_quotient_edgeIdeal_le_indepNum {V k : Type*} [Field k] [Finite V]
    (G : SimpleGraph V) :
    ringKrullDim (MvPolynomial V k ⧸ G.edgeIdeal k) ≤ (G.indepNum : WithBot ℕ∞) := by
  classical
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun c ↦ ?_
  let π := Ideal.Quotient.mk (G.edgeIdeal k)
  let P : Fin (c.length + 1) → Ideal (MvPolynomial V k) :=
    fun i ↦ Ideal.comap π (c i).asIdeal
  have hP_prime : ∀ i, (P i).IsPrime := fun i ↦ Ideal.comap_isPrime π (c i).asIdeal
  have hG_le : G.edgeIdeal k ≤ P 0 := fun f hf ↦ by
    rw [Ideal.mem_comap]
    have h0 : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
    rw [h0]; exact (c 0).asIdeal.zero_mem
  let A : Set V := {v : V | MvPolynomial.X v ∉ P 0}
  have hA_indep : G.IsIndepSet A := fun u hu v hv _ hadj ↦
    (hP_prime 0).mem_or_mem (hG_le (G.mul_X_mem_edgeIdeal_of_adj k hadj)) |>.elim hu hv
  let Q : Ideal (MvPolynomial V k) := MvPolynomial.coordVarIdeal k Aᶜ
  have hQ_le : ∀ i, Q ≤ P i := fun i ↦ by
    dsimp only [Q]; rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact Ideal.comap_mono (c.monotone (Fin.zero_le i)) (by_contra fun hnot ↦ hv hnot)
  let c' : LTSeries (PrimeSpectrum (MvPolynomial V k ⧸ Q)) :=
    { length := c.length
      toFun := fun i ↦
        ⟨(P i).map (Ideal.Quotient.mk Q),
          @Ideal.isPrime_map_quotientMk_of_isPrime _ _ Q _ (P i) (hP_prime i) (hQ_le i)⟩
      step := fun i ↦ by
        change (P i.castSucc).map (Ideal.Quotient.mk Q) < (P i.succ).map (Ideal.Quotient.mk Q)
        have hlt : Ideal.comap π (c i.castSucc).asIdeal < Ideal.comap π (c i.succ).asIdeal :=
          lt_of_le_of_ne (Ideal.comap_mono (c.step i).le) fun heq ↦
            (c.step i).ne (Ideal.comap_injective_of_surjective π Ideal.Quotient.mk_surjective heq)
        refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq ↦ hlt.ne ?_
        have h1 := Ideal.comap_map_mk (hQ_le i.castSucc)
        have h2 := Ideal.comap_map_mk (hQ_le i.succ)
        rw [heq] at h1; exact h1.symm.trans h2 }
  have hc_le : (c.length : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial V k ⧸ Q) :=
    le_iSup (fun p : LTSeries (PrimeSpectrum (MvPolynomial V k ⧸ Q)) ↦ (p.length : WithBot ℕ∞)) c'
  have hQ_dim : ringKrullDim (MvPolynomial V k ⧸ Q) ≤ (G.indepNum : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient_coordVarIdeal]
    have heq_card : Nat.card {v : V // v ∉ Aᶜ} = Nat.card A :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_not)
    have hAfin : A.Finite := Set.toFinite A
    let Af : Finset V := hAfin.toFinset
    have hAf_card : Af.card = Nat.card A := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset Af, hAfin.coe_toFinset]
    have hAf_indep : G.IsIndepSet (Af : Set V) := by
      simpa [Af, hAfin.coe_toFinset] using hA_indep
    rw [heq_card, ← hAf_card]
    exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hAf_indep.card_le_indepNum)
  exact hc_le.trans hQ_dim

end GraphKrullAndReg

namespace SimpleGraph
open TauCeti
universe u
attribute [local instance] mvPolynomialGradedAlgebra

/-- **Jaramillo–Villarreal regularity bound for graph edge ideals.** Over a field `k` and finite
vertex type `V`, for every simple graph `G : SimpleGraph V`,
`\mathrm{reg}(S / I(G)) \le \beta_0(G)`, where `\beta_0(G) = G.indepNum` is the independence
number of `G`. -/
theorem polyReg_quotientIdealObj_edgeIdeal_le_indepNum {V k : Type u} [Field k] [Finite V]
    (G : SimpleGraph V) :
    polyReg (quotientIdealObj V k (G.edgeIdeal k)
        (isHomogeneous_ideal_of_isMonomialIdeal V k
          ((G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet k).symm ▸
            MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal k
              G.indepLowerSet).isMonomialIdeal)) ≤
      ((G.indepNum : ℤ) : WithBot ℤ) :=
  Ideal.polyReg_quotientIdealObj_le_of_ringKrullDim_le
    (isHomogeneous_ideal_of_isMonomialIdeal V k
      (G.isSquarefreeMonomialIdeal_edgeIdeal k).isMonomialIdeal)
    (G.isSquarefreeMonomialIdeal_edgeIdeal k)
    (ringKrullDim_quotient_edgeIdeal_le_indepNum G)

/-- **Bounded-independence form of Jaramillo–Villarreal regularity for graph edge ideals.** Over a
field `k` and finite vertex type `V`, if `G.indepNum ≤ d`, then
`\mathrm{reg}(S / I(G)) \le d`. -/
theorem polyReg_quotientIdealObj_edgeIdeal_le_of_indepNum_le {V k : Type u} [Field k] [Finite V]
    (G : SimpleGraph V) {d : ℕ} (hd : G.indepNum ≤ d) :
    polyReg (quotientIdealObj V k (G.edgeIdeal k)
        (isHomogeneous_ideal_of_isMonomialIdeal V k
          ((G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet k).symm ▸
            MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal k
              G.indepLowerSet).isMonomialIdeal)) ≤
      ((d : ℤ) : WithBot ℤ) :=
  (polyReg_quotientIdealObj_edgeIdeal_le_indepNum G).trans
    (WithBot.coe_le_coe.mpr (Int.ofNat_le.mpr hd))
end SimpleGraph

/-! ### 3. Hypergraph independent sets and Jaramillo–Villarreal $v$-number bound -/

namespace Hypergraph

section IndepAndVNumber

/-- A vertex subset `A : Set V` is an *independent set* of `H : Hypergraph V` if `A ⊆ V(H)` and
`A` contains no hyperedge of `H` (`H.IsWeakIndep A`). -/
def IsIndepSet {V : Type*} (H : Hypergraph V) (A : Set V) : Prop :=
  A ⊆ V(H) ∧ H.IsWeakIndep A

/-- Definitional unfolding of `Hypergraph.IsIndepSet`. -/
lemma isIndepSet_def {V : Type*} (H : Hypergraph V) (A : Set V) :
    H.IsIndepSet A = (A ⊆ V(H) ∧ H.IsWeakIndep A) := rfl

/-- Characterization of `Hypergraph.IsIndepSet`. -/
@[simp, grind =]
theorem isIndepSet_iff {V : Type*} {H : Hypergraph V} {A : Set V} :
    H.IsIndepSet A ↔ A ⊆ V(H) ∧ H.IsWeakIndep A := Iff.rfl

private theorem exists_maximal_isIndepSet {V : Type*} [Finite V] (H : Hypergraph V)
    (hne : H.HasNonemptyEdges) : ∃ A : Set V, Maximal H.IsIndepSet A := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset V) := Finset.univ.filter fun s ↦ H.IsIndepSet (s : Set V)
  have hS_ne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
    fun e he hsub ↦ (hne e he).ne_empty (Set.eq_empty_of_subset hsub Finset.coe_empty)⟩⟩
  obtain ⟨s, hsS, hs_max⟩ := S.exists_max_image Finset.card hS_ne
  refine ⟨(s : Set V), (Finset.mem_filter.mp hsS).2, fun B hB hsub ↦ ?_⟩
  have hB_fin : B.Finite := Set.toFinite B
  have hB_mem : hB_fin.toFinset ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [Set.Finite.coe_toFinset] using hB⟩
  have heq : s = hB_fin.toFinset := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ hB_fin.mem_toFinset.mpr (hsub hx)) (hs_max _ hB_mem)
  rw [← Set.Finite.coe_toFinset hB_fin, ← heq]

private theorem exists_homogeneous_colon_witness_of_maximal_isIndepSet {V K : Type*} [Field K]
    [Finite V] {H : Hypergraph V} {A : Set V} (hA : Maximal H.IsIndepSet A) :
    ∃ f ∈ MvPolynomial.homogeneousSubmodule V K A.ncard,
      ∃ p ∈ (H.edgeIdeal K).associatedPrimes, (H.edgeIdeal K).colon {f} = p := by
  classical
  have hA_indep : H.IsIndepSet A := hA.prop
  have hA_fin : A.Finite := Set.toFinite A
  let Af : Finset V := hA_fin.toFinset
  have hAf_coe : (Af : Set V) = A := Set.Finite.coe_toFinset hA_fin
  have hAf_card : Af.card = A.ncard := (Set.ncard_coe_finset Af).symm.trans (hAf_coe ▸ rfl)
  let γ : V →₀ ℕ := Af.sum fun i ↦ Finsupp.single i 1
  let f : MvPolynomial V K := MvPolynomial.monomial γ (1 : K)
  let C : Set V := V(H) \ A
  let p : Ideal (MvPolynomial V K) := MvPolynomial.coordVarIdeal K C
  have hf_hom : f ∈ MvPolynomial.homogeneousSubmodule V K A.ncard := by
    have hdeg : γ.degree = A.ncard := by simp [γ, map_sum, Finsupp.degree_single, hAf_card]
    exact (MvPolynomial.mem_homogeneousSubmodule A.ncard f).mpr
      (MvPolynomial.isHomogeneous_monomial 1 hdeg)
  have hcol : (H.edgeIdeal K).colon {f} = p := by
    have hcol_mon : MvPolynomial.IsMonomialIdeal ((H.edgeIdeal K).colon {f}) :=
      (H.isMonomialIdeal_edgeIdeal K).isMonomialIdeal_colon_singleton_monomial γ
    refine (hcol_mon.ext_iff (MvPolynomial.isMonomialIdeal_coordVarIdeal K C)).mpr fun α ↦ ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul,
      H.monomial_mem_edgeIdeal_iff, MvPolynomial.mem_coordVarIdeal_iff,
      MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_sdiff, C]
    have hsupp_eq : ((α + γ).support : Set V) = A ∪ (α.support : Set V) := by
      ext u; simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply, Set.mem_union,
        ← hAf_coe, γ]
      rw [Finset.sum_apply']; simp only [Finsupp.single_apply, Finset.sum_ite_eq']
      by_cases hu : u ∈ Af <;> simp [hu]
    constructor
    · rintro ⟨e, heE, he_sub⟩
      obtain ⟨v, hve, hvA⟩ := Set.not_subset.mp (hA_indep.2 (e : Set V) heE)
      have hv_union : v ∈ A ∪ (α.support : Set V) :=
        hsupp_eq ▸ Finset.coe_subset.mpr he_sub hve
      exact ⟨v, ⟨H.mem_vertexSet_of_mem_edgeSet heE hve, hvA⟩,
        Finsupp.mem_support_iff.mp (hv_union.resolve_left hvA)⟩
    · rintro ⟨v, ⟨hvV, hvA⟩, hαv⟩
      have hnot_weak : ¬ H.IsWeakIndep (insert v A) := fun hw ↦
        hA.not_prop_of_gt (Set.ssubset_insert hvA) ⟨Set.insert_subset hvV hA_indep.1, hw⟩
      rw [isWeakIndep_iff] at hnot_weak; push Not at hnot_weak
      obtain ⟨E₀, hE₀E, hE₀_sub⟩ := hnot_weak
      have hE₀_fin : E₀.Finite := Set.toFinite E₀
      refine ⟨hE₀_fin.toFinset, by simpa [Set.Finite.coe_toFinset] using hE₀E, ?_⟩
      rw [← Finset.coe_subset, hsupp_eq, Set.Finite.coe_toFinset]
      exact hE₀_sub.trans (Set.insert_subset_iff.mpr
        ⟨Or.inr (Finsupp.mem_support_iff.mpr hαv), Set.subset_union_left⟩)
  exact ⟨f, hf_hom, p,
    ((H.isMonomialIdeal_edgeIdeal K).mem_associatedPrimes_iff_exists_monomial_colon C).mpr
      ⟨γ, hcol⟩, hcol⟩

/-- **Jaramillo–Villarreal $v$-number bound via maximal independent sets.** For every hypergraph
`H : Hypergraph V` on a finite vertex type `V`, every field `K`, and every maximal independent set
`A` of `H`, `(H.edgeIdeal K).vNumber ≤ (A.ncard : ℕ∞)`. -/
theorem vNumber_edgeIdeal_le_of_maximal_isIndepSet {V K : Type*} [Field K] [Finite V]
    {H : Hypergraph V} {A : Set V} (hA : Maximal H.IsIndepSet A) :
    (H.edgeIdeal K).vNumber ≤ (A.ncard : ℕ∞) := by
  obtain ⟨_, hf, _, hp, hcol⟩ := exists_homogeneous_colon_witness_of_maximal_isIndepSet (K := K) hA
  exact Ideal.vNumber_le_of_colon hf hp hcol

/-- **Natural-number Jaramillo–Villarreal $v$-number bound via maximal independent sets.** For every
hypergraph `H : Hypergraph V` on a finite vertex type `V`, every field `K`, and every maximal
independent set `A` of `H`, `(H.edgeIdeal K).vNumberNat ≤ A.ncard`. -/
theorem vNumberNat_edgeIdeal_le_of_maximal_isIndepSet {V K : Type*} [Field K] [Finite V]
    {H : Hypergraph V} {A : Set V} (hA : Maximal H.IsIndepSet A) :
    (H.edgeIdeal K).vNumberNat ≤ A.ncard := by
  obtain ⟨_, hf, _, hp, hcol⟩ := exists_homogeneous_colon_witness_of_maximal_isIndepSet (K := K) hA
  exact Ideal.vNumberNat_le_of_colon hf hp hcol

/-- **Jaramillo–Villarreal $v$-number bound for hypergraphs.** For every hypergraph `H` on a finite
vertex type `V` with nonempty hyperedges (`H.HasNonemptyEdges`) and every field `K`, if every
independent set `A` of `H` satisfies `A.ncard ≤ d`, then `(H.edgeIdeal K).vNumber ≤ (d : ℕ∞)`. -/
theorem vNumber_edgeIdeal_le_of_isIndepSet_ncard_le {V K : Type*} [Field K] [Finite V]
    (H : Hypergraph V) (hne : H.HasNonemptyEdges) {d : ℕ}
    (hd : ∀ A : Set V, H.IsIndepSet A → A.ncard ≤ d) :
    (H.edgeIdeal K).vNumber ≤ (d : ℕ∞) := by
  obtain ⟨A, hA⟩ := H.exists_maximal_isIndepSet hne
  exact (vNumber_edgeIdeal_le_of_maximal_isIndepSet hA).trans (Nat.cast_le.mpr (hd A hA.prop))

/-- **Jaramillo–Villarreal $v$-number bound for hypergraphs (natural-number form).** For every
hypergraph `H : Hypergraph V` on a finite vertex type `V` and every field `K`, if every independent
set `A` of `H` satisfies `A.ncard ≤ d`, then `(H.edgeIdeal K).vNumberNat ≤ d`. -/
theorem vNumberNat_edgeIdeal_le_of_isIndepSet_ncard_le {V K : Type*} [Field K] [Finite V]
    (H : Hypergraph V) {d : ℕ} (hd : ∀ A : Set V, H.IsIndepSet A → A.ncard ≤ d) :
    (H.edgeIdeal K).vNumberNat ≤ d := by
  by_cases hne : H.HasNonemptyEdges
  · obtain ⟨A, hA⟩ := H.exists_maximal_isIndepSet hne
    exact (vNumberNat_edgeIdeal_le_of_maximal_isIndepSet hA).trans (hd A hA.prop)
  · rw [hasNonemptyEdges_iff_empty_notMem, not_not] at hne
    have h1 : (1 : MvPolynomial V K) ∈ H.edgeIdeal K := by
      rw [H.edgeIdeal_def K, ← MvPolynomial.squarefreeMonomial_empty K]
      exact Ideal.subset_span ⟨∅, by simpa using hne, rfl⟩
    rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one, Ideal.vNumberNat_top]; exact Nat.zero_le _

end IndepAndVNumber

end Hypergraph

namespace SimpleGraph

section GraphVNumber

private theorem toHypergraph_hasNonemptyEdges {V : Type*} (G : SimpleGraph V) :
    G.toHypergraph.HasNonemptyEdges := by
  rintro e ⟨u, v, -, rfl⟩; exact ⟨u, Set.mem_insert u _⟩

private theorem isIndepSet_toHypergraph_iff {V : Type*} (G : SimpleGraph V) (A : Set V) :
    G.toHypergraph.IsIndepSet A ↔ G.IsIndepSet A := by
  rw [Hypergraph.isIndepSet_iff, Hypergraph.isWeakIndep_iff, SimpleGraph.isIndepSet_iff]
  simp only [SimpleGraph.toHypergraph_vertexSet, Set.subset_univ, true_and,
    SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
  constructor
  · intro h u hu v hv _ hadj
    exact h {u, v} ⟨u, v, hadj, rfl⟩ (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))
  · rintro h e ⟨u, v, hadj, rfl⟩ hsub
    exact h (hsub (Set.mem_insert u {v})) (hsub (Set.mem_insert_of_mem u (Set.mem_singleton v)))
      hadj.ne hadj

private theorem edgeIdeal_toHypergraph {V R : Type*} [CommSemiring R] (G : SimpleGraph V) :
    G.toHypergraph.edgeIdeal R = G.edgeIdeal R := by
  classical
  rw [Hypergraph.edgeIdeal_def, SimpleGraph.edgeIdeal_def]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.toHypergraph_edgeSet]
  constructor
  · rintro ⟨s, ⟨u, v, huv, hs⟩, rfl⟩
    have hs_eq : s = {u, v} := Finset.coe_injective (by simpa using hs)
    rw [hs_eq, MvPolynomial.squarefreeMonomial_def, Finset.prod_pair huv.ne]
    exact ⟨u, v, huv, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨{u, v}, ⟨u, v, huv, by simp⟩, ?_⟩
    rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_pair huv.ne]

private theorem isIndepSet_ncard_le_indepNum {V : Type*} [Finite V] (G : SimpleGraph V)
    {A : Set V} (hA : G.toHypergraph.IsIndepSet A) : A.ncard ≤ G.indepNum := by
  have hG : G.IsIndepSet A := (G.isIndepSet_toHypergraph_iff A).mp hA
  have hfin : A.Finite := Set.toFinite A
  have hfin_ind : G.IsIndepSet (hfin.toFinset : Set V) := by
    simpa [Set.Finite.coe_toFinset] using hG
  rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]; exact hfin_ind.card_le_indepNum

/-- **Jaramillo–Villarreal $v$-number bound for simple graphs.** For every simple graph `G` on a
finite vertex type `V` and every field `K`,
`(G.edgeIdeal K).vNumber ≤ (G.indepNum : ℕ∞)`. -/
theorem vNumber_edgeIdeal_le_indepNum {V K : Type*} [Field K] [Finite V]
    (G : SimpleGraph V) :
    (G.edgeIdeal K).vNumber ≤ (G.indepNum : ℕ∞) := by
  rw [← edgeIdeal_toHypergraph]
  exact G.toHypergraph.vNumber_edgeIdeal_le_of_isIndepSet_ncard_le
    G.toHypergraph_hasNonemptyEdges fun _ hA ↦ G.isIndepSet_ncard_le_indepNum hA

/-- **Jaramillo–Villarreal $v$-number bound for simple graphs (natural-number form).** For every
simple graph `G` on a finite vertex type `V` and every field `K`,
`(G.edgeIdeal K).vNumberNat ≤ G.indepNum`. -/
theorem vNumberNat_edgeIdeal_le_indepNum {V K : Type*} [Field K] [Finite V]
    (G : SimpleGraph V) :
    (G.edgeIdeal K).vNumberNat ≤ G.indepNum := by
  rw [← edgeIdeal_toHypergraph]
  exact G.toHypergraph.vNumberNat_edgeIdeal_le_of_isIndepSet_ncard_le
    fun _ hA ↦ G.isIndepSet_ncard_le_indepNum hA

end GraphVNumber

end SimpleGraph

/-! ### 4. Domain-authentic positive and negative witnesses on `Fin 3` over `ℚ` -/

section ConcreteWitnesses

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

universe u

private theorem one_le_vNumberNat_edgeIdeal_of_adj {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    1 ≤ (G.edgeIdeal K).vNumberNat := by
  have hI_mon : MvPolynomial.IsMonomialIdeal (G.edgeIdeal K) :=
    (G.isSquarefreeMonomialIdeal_edgeIdeal K).isMonomialIdeal
  obtain ⟨f, hf_hom, p, hp_ass, hcol⟩ :=
    Ideal.exists_homogeneous_colon_eq_of_vNumberNat hI_mon (G.edgeIdeal_ne_top K)
  rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff] at hp_ass
  obtain ⟨hp_prime, -⟩ := hp_ass
  by_contra! hlt
  have h0 : (G.edgeIdeal K).vNumberNat = 0 := by omega
  rw [h0] at hf_hom
  have hc_eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := f)).mpr
      ((MvPolynomial.mem_homogeneousSubmodule 0 f).mp hf_hom))
  rw [hc_eq] at hcol
  by_cases hc : f.coeff 0 = 0
  · rw [hc, map_zero] at hcol
    exact hp_prime.ne_top (hcol.symm.trans (by ext x; simp [Submodule.mem_colon_singleton]))
  · have hunit : IsUnit (MvPolynomial.C (f.coeff 0) : MvPolynomial V K) :=
      IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc)
    have hcol_self : (G.edgeIdeal K).colon {MvPolynomial.C (f.coeff 0)} = G.edgeIdeal K := by
      ext x; rw [Submodule.mem_colon_singleton, smul_eq_mul]
      refine ⟨fun hx ↦ ?_, fun hx ↦ (G.edgeIdeal K).mul_mem_right _ hx⟩
      obtain ⟨q, hq⟩ := hunit.exists_left_inv
      have hmul := (G.edgeIdeal K).mul_mem_left q hx
      rwa [← mul_assoc, mul_comm q x, mul_assoc, hq, mul_one] at hmul
    rw [hcol_self] at hcol
    have hnot_sing : ∀ w : V, MvPolynomial.X w ∉ G.edgeIdeal K := fun w hw ↦ by
      classical
      have hnot := (G.mem_edgeIdeal_iff.mp hw) (Finsupp.single w 1)
        (by rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
      refine hnot fun a ha b hb hab _ ↦ hab ?_
      rw [Finset.mem_coe, Finsupp.mem_support_single] at ha hb
      exact ha.1.trans hb.1.symm
    exact ((hcol ▸ hp_prime).mem_or_mem (G.mul_X_mem_edgeIdeal_of_adj K hadj)).elim
      (hnot_sing u) (hnot_sing v)

private theorem one_le_polyReg_quotientIdealObj_edgeIdeal_of_adj {V k : Type u} [Field k]
    [Finite V] {G : SimpleGraph V}
    (hI : (G.edgeIdeal k).IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {u v : V} (hadj : G.Adj u v) :
    (1 : WithBot ℤ) ≤ TauCeti.polyReg (TauCeti.quotientIdealObj V k (G.edgeIdeal k) hI) := by
  classical
  let α : V →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
  have hα_deg : α.degree = 2 := by rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  let M := TauCeti.ofIdealObj V k (G.edgeIdeal k) hI
  let K := TauCeti.mvPolynomialResidueObj V k
  let φ0 : M →ₗ[k] K :=
    { toFun := fun x ↦
        Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) (MvPolynomial.C (x.1.coeff α))
      map_add' := fun x y ↦ by
        change Ideal.Quotient.mk (MvPolynomial.idealOfVars V k)
            (MvPolynomial.C ((x.1 + y.1).coeff α)) = _; simp
      map_smul' := fun c x ↦ by
        have h1 : ((c • x : M) : MvPolynomial V k) = c • x.1 := rfl
        have h2 : (RingHom.id k) c •
            Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) (MvPolynomial.C (x.1.coeff α)) =
            Ideal.Quotient.mk (MvPolynomial.idealOfVars V k)
              (c • MvPolynomial.C (x.1.coeff α)) := rfl
        rw [h1, h2, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
          MvPolynomial.coeff_C_mul, map_mul] }
  have hsmul : ∀ (r : MvPolynomial V k) (x : M), φ0 (r • x) = r • φ0 x := fun r x ↦ by
    induction r using MvPolynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, hp, hq, ← add_smul]
    | monomial β c =>
        by_cases hβ : β = 0
        · subst hβ
          have h0 : (MvPolynomial.monomial (0 : V →₀ ℕ) c : MvPolynomial V k) =
              algebraMap k (MvPolynomial V k) c := by simp [MvPolynomial.algebraMap_eq]
          rw [h0, algebraMap_smul, algebraMap_smul]; exact φ0.map_smul c x
        · have hβ_pos : 1 ≤ β.degree := by
            obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hβ
            exact (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw)).trans
              (Finsupp.le_degree w β)
          have hcoeff0 : ((MvPolynomial.monomial β c : MvPolynomial V k) * x.1).coeff α = 0 := by
            by_contra hne
            obtain ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩ := Finset.mem_add.mp
              (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hne))
            obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
            have hnot_indep : ¬ G.IsIndepSet (m₂.support : Set V) :=
              (G.mem_edgeIdeal_iff.mp x.2) m₂ hm₂
            rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot_indep; push Not at hnot_indep
            obtain ⟨a, ha, b, hb, hab, _⟩ := hnot_indep
            have hm₂_deg : 2 ≤ m₂.degree := by
              rw [Finsupp.degree_apply]
              have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ m₂ i)
                (Finset.insert_subset (Finset.mem_coe.mp ha)
                  (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hb)))
              rw [Finset.sum_pair hab] at hle
              have ha' := Nat.one_le_iff_ne_zero.mpr
                (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp ha))
              have hb' := Nat.one_le_iff_ne_zero.mpr
                (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hb))
              omega
            have hdeg_sum : (m₁ + m₂).degree = m₁.degree + m₂.degree := map_add _ m₁ m₂
            rw [hm_eq, hα_deg] at hdeg_sum; omega
          have hleft : φ0 ((MvPolynomial.monomial β c : MvPolynomial V k) • x) = 0 := by
            change Ideal.Quotient.mk (MvPolynomial.idealOfVars V k)
              (MvPolynomial.C (((MvPolynomial.monomial β c : MvPolynomial V k) * x.1).coeff α)) = 0
            rw [hcoeff0, map_zero, map_zero]
          have hmem_m : (MvPolynomial.monomial β c : MvPolynomial V k) ∈
              MvPolynomial.idealOfVars V k := by
            by_cases hc0 : c = 0
            · subst hc0; simp
            · rw [← pow_one (MvPolynomial.idealOfVars V k),
                MvPolynomial.monomial_mem_pow_idealOfVars_iff 1 β hc0]; exact hβ_pos
          have hright : (MvPolynomial.monomial β c : MvPolynomial V k) • φ0 x = 0 := by
            obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ0 x); rw [← hy]
            change Ideal.Quotient.mk (MvPolynomial.idealOfVars V k)
              (MvPolynomial.monomial β c * y) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              ((MvPolynomial.idealOfVars V k).mul_mem_right y hmem_m)
          exact hleft.trans hright.symm
  let φ : M ⟶ K.shiftObj 2 :=
    TauCeti.GradedModuleCat.ofHom { toFun := φ0, map_add' := φ0.map_add, map_smul' := hsmul }
      (TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero]
        by_cases hp2 : p = 2
        · subst hp2; rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff, sub_self]
          change Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) (MvPolynomial.C (x.1.coeff α)) ∈
            K.grading.piece 0
          rw [TauCeti.mem_quotientIdealGrading_piece_iff]
          refine ⟨MvPolynomial.C (x.1.coeff α), ?_, rfl⟩
          rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, TauCeti.mvPolynomialGrade_natCast]
          exact (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_C _ _)
        · have hx_piece : x.1 ∈ TauCeti.mvPolynomialGrade V k p :=
            (TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff hI).mp hx
          have hcoeff0 : x.1.coeff α = 0 := by
            by_cases hp_neg : p < 0
            · rw [TauCeti.mvPolynomialGrade_of_neg V k hp_neg, Submodule.mem_bot] at hx_piece
              simp [hx_piece]
            · lift p to ℕ using (not_lt.mp hp_neg)
              rw [TauCeti.mvPolynomialGrade_natCast] at hx_piece
              exact ((MvPolynomial.mem_homogeneousSubmodule p x.1).mp hx_piece).coeff_eq_zero
                (by rw [hα_deg]; exact fun h ↦ hp2 (by omega))
          have hzero : φ0 x = 0 := by
            change Ideal.Quotient.mk (MvPolynomial.idealOfVars V k)
              (MvPolynomial.C (x.1.coeff α)) = 0
            rw [hcoeff0, map_zero, map_zero]
          change φ0 x ∈ (K.shiftObj 2).grading.piece p
          rw [hzero]; exact Submodule.zero_mem _)
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    let x0 : M := ⟨MvPolynomial.X u * MvPolynomial.X v, G.mul_X_mem_edgeIdeal_of_adj k hadj⟩
    have hval := LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom h0) x0
    have hcoeff1 : x0.1.coeff α = 1 := by
      have hmul_eq : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V k) =
          MvPolynomial.monomial α 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      change (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V k).coeff α = 1
      rw [hmul_eq, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    change Ideal.Quotient.mk (MvPolynomial.idealOfVars V k)
      (MvPolynomial.C (x0.1.coeff α)) = 0 at hval
    rw [hcoeff1, map_one, Ideal.Quotient.eq_zero_iff_mem] at hval
    exact (TauCeti.idealOfVars_isMaximal V k).ne_top (Ideal.eq_top_of_isUnit_mem _ hval isUnit_one)
  have hb12_ne : TauCeti.polyBetti (TauCeti.quotientIdealObj V k (G.edgeIdeal k) hI) 1 2 ≠ 0 := by
    rw [← TauCeti.polyBetti_ofIdealObj_eq_succ_quotient hI (G.edgeIdeal_ne_top k) 0 2]
    intro h0
    have hsub : Subsingleton (CategoryTheory.Abelian.Ext.{u} M
        (((TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k)) ^
          (2 : ℤ)).functor.obj K) 0) := (TauCeti.polyBetti_eq_zero_iff M 0 2).mp h0
    have hequiv := (CategoryTheory.Abelian.Ext.linearEquiv₀ (R := k) (X := M)
      (Y := ((TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k)) ^
        (2 : ℤ)).functor.obj K)).trans
      (TauCeti.GradedModuleCat.homShiftPowEquiv (TauCeti.mvPolynomialGrade V k) M K 2)
    exact hφ_ne (@Subsingleton.elim _ (@Equiv.subsingleton _ _ hequiv.symm.toEquiv hsub) φ 0)
  simpa using TauCeti.le_polyReg_of_polyBetti_ne_zero hb12_ne

/-- **Concrete sharpness witness on `K_3` (`⊤ : SimpleGraph (Fin 3)`) over `ℚ`.**
For `G = ⊤` on `Fin 3`, the edge ideal `I(K_3) = (X_0 X_1, X_0 X_2, X_1 X_2)` attains equality
in both Jaramillo–Villarreal bounds:
`vNumberNat = 1 = indepNum`, `vNumber = 1`, and `polyReg = 1 = dim`. -/
theorem SimpleGraph.witness_top_finThree_vNumber_and_polyReg :
    let G : SimpleGraph (Fin 3) := ⊤
    let S := MvPolynomial (Fin 3) ℚ
    have hI : (G.edgeIdeal ℚ).IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 3) ℚ) :=
      TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) ℚ
        ((G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet ℚ).symm ▸
          MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal ℚ
            G.indepLowerSet).isMonomialIdeal
    (G.edgeIdeal ℚ).vNumberNat = 1 ∧ G.indepNum = 1 ∧ (G.edgeIdeal ℚ).vNumber = 1 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 3) ℚ (G.edgeIdeal ℚ) hI) = 1 ∧
      ringKrullDim (S ⧸ G.edgeIdeal ℚ) = 1 := by
  intro G S hI
  have hindep : G.indepNum = 1 := by
    rw [← SimpleGraph.cliqueNum_compl, compl_top, SimpleGraph.cliqueNum_bot]
  have hadj01 : G.Adj 0 1 := by decide
  have hv_nat : (G.edgeIdeal ℚ).vNumberNat = 1 :=
    le_antisymm ((G.vNumberNat_edgeIdeal_le_indepNum (K := ℚ)).trans_eq hindep)
      (one_le_vNumberNat_edgeIdeal_of_adj hadj01)
  have hv : (G.edgeIdeal ℚ).vNumber = 1 := by
    rw [← Ideal.coe_vNumberNat_eq_vNumber
      (G.isSquarefreeMonomialIdeal_edgeIdeal ℚ).isMonomialIdeal (G.edgeIdeal_ne_top ℚ), hv_nat]; rfl
  have hreg : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 3) ℚ (G.edgeIdeal ℚ) hI) = 1 :=
    le_antisymm ((SimpleGraph.polyReg_quotientIdealObj_edgeIdeal_le_indepNum G).trans_eq
      (by rw [hindep]; rfl)) (one_le_polyReg_quotientIdealObj_edgeIdeal_of_adj hI hadj01)
  have hdim : ringKrullDim (S ⧸ G.edgeIdeal ℚ) = 1 := by
    refine le_antisymm
      ((ringKrullDim_quotient_edgeIdeal_le_indepNum G).trans_eq (by rw [hindep]; rfl)) ?_
    let C : Set (Fin 3) := {0, 1}
    have hle_coord : G.edgeIdeal ℚ ≤ MvPolynomial.coordVarIdeal ℚ C := by
      rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
      rintro _ ⟨u, v, huv, rfl⟩
      have hmem_or : u ∈ C ∨ v ∈ C := by fin_cases u <;> fin_cases v <;> simp_all [C]
      rcases hmem_or with hu | hv
      · exact (MvPolynomial.coordVarIdeal ℚ C).mul_mem_right (MvPolynomial.X v)
          (by rw [MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span ⟨u, hu, rfl⟩)
      · exact (MvPolynomial.coordVarIdeal ℚ C).mul_mem_left (MvPolynomial.X u)
          (by rw [MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span ⟨v, hv, rfl⟩)
    have hcard : Nat.card {v : Fin 3 // v ∉ C} = 1 := by
      have heq : {v : Fin 3 // v ∉ C} ≃ Unit :=
        { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨2, by simp [C]⟩,
          left_inv := fun ⟨x, hx⟩ ↦
            Subtype.ext (by fin_cases x <;> first | exact absurd (by decide) hx | rfl),
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, Nat.card_unique]
    simpa [hcard] using ringKrullDim_quotient_coordVarIdeal_le_of_le hle_coord
  exact ⟨hv_nat, hindep, hv, hreg, hdim⟩

private lemma pathGraph3_mem_edgeIdeal_iff (α : Fin 3 →₀ ℕ) :
    MvPolynomial.monomial α (1 : ℚ) ∈ (SimpleGraph.pathGraph 3).edgeIdeal ℚ ↔
      (1 ≤ α 0 ∧ 1 ≤ α 1) ∨ (1 ≤ α 1 ∧ 1 ≤ α 2) := by
  rw [(SimpleGraph.pathGraph 3).mem_edgeIdeal_iff, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, SimpleGraph.isIndepSet_iff, Set.Pairwise,
    Finset.mem_coe, Finsupp.mem_support_iff, not_forall, not_not, exists_prop]
  constructor
  · rintro ⟨u, hu, v, hv, -, hadj⟩
    fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj] <;> omega
  · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
    · exact ⟨0, by omega, 1, by omega, by decide, by simp [SimpleGraph.pathGraph_adj]⟩
    · exact ⟨1, by omega, 2, by omega, by decide, by simp [SimpleGraph.pathGraph_adj]⟩

private lemma pathGraph3_colon_X_eq (i : Fin 3) (C : Set (Fin 3))
    (h : ∀ α : Fin 3 →₀ ℕ,
      ((1 ≤ α 0 + (if i = 0 then 1 else 0) ∧ 1 ≤ α 1 + (if i = 1 then 1 else 0)) ∨
        (1 ≤ α 1 + (if i = 1 then 1 else 0) ∧ 1 ≤ α 2 + (if i = 2 then 1 else 0))) ↔
      ∃ j ∈ C, α j ≠ 0) :
    ((SimpleGraph.pathGraph 3).edgeIdeal ℚ).colon {MvPolynomial.X i} =
      MvPolynomial.coordVarIdeal ℚ C := by
  have hmon : MvPolynomial.IsMonomialIdeal
      (((SimpleGraph.pathGraph 3).edgeIdeal ℚ).colon {MvPolynomial.X i}) := by
    rw [show (MvPolynomial.X i : MvPolynomial (Fin 3) ℚ) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl]
    exact ((SimpleGraph.pathGraph 3).isSquarefreeMonomialIdeal_edgeIdeal
      ℚ).isMonomialIdeal.isMonomialIdeal_colon_singleton_monomial _
  refine (hmon.ext_iff (MvPolynomial.isMonomialIdeal_coordVarIdeal ℚ C)).mpr fun α ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, pathGraph3_mem_edgeIdeal_iff,
    MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Finsupp.add_apply, Finsupp.single_apply]
  exact h α

/-- **Concrete strict-inequality witness on `P_3` (`SimpleGraph.pathGraph 3`) over `ℚ`.**
For `G = SimpleGraph.pathGraph 3` on `Fin 3`, the edge ideal `I(P_3) = (X_0 X_1, X_1 X_2)`
satisfies strict inequality in both Jaramillo–Villarreal bounds:
`vNumberNat = 1 < 2 = indepNum`, `vNumber = 1`, and `polyReg = 1 < 2 = dim`. -/
theorem SimpleGraph.witness_pathGraph_finThree_vNumber_and_polyReg :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let S := MvPolynomial (Fin 3) ℚ
    have hI : (G.edgeIdeal ℚ).IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 3) ℚ) :=
      TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) ℚ
        ((G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet ℚ).symm ▸
          MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal ℚ
            G.indepLowerSet).isMonomialIdeal
    (G.edgeIdeal ℚ).vNumberNat = 1 ∧ G.indepNum = 2 ∧ (G.edgeIdeal ℚ).vNumberNat < G.indepNum ∧
      (G.edgeIdeal ℚ).vNumber = 1 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 3) ℚ (G.edgeIdeal ℚ) hI) = 1 ∧
      ringKrullDim (S ⧸ G.edgeIdeal ℚ) = 2 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 3) ℚ (G.edgeIdeal ℚ) hI) < 2 := by
  intro G S hI
  have hadj01 : G.Adj 0 1 := by simp [G, SimpleGraph.pathGraph_adj]
  have hindep : G.indepNum = 2 := by
    refine le_antisymm ?_ ?_
    · rw [SimpleGraph.indepNum]
      refine csSup_le' fun n ⟨s, hs, hcard⟩ ↦ ?_
      by_contra! hlt
      have hs_card : s.card ≤ 3 := Finset.card_le_univ s
      have hcard3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
      have hs3 : s = Finset.univ := Finset.eq_univ_of_card s (by omega)
      exact hs (hs3 ▸ Finset.mem_univ 0) (hs3 ▸ Finset.mem_univ 1) (by decide) hadj01
    · have hs02 : G.IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
        intro u hu v hv huv hadj
        rw [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          simp_all [G, SimpleGraph.pathGraph_adj]
      simpa using hs02.card_le_indepNum
  have hI_mon : MvPolynomial.IsMonomialIdeal (G.edgeIdeal ℚ) :=
    (G.isSquarefreeMonomialIdeal_edgeIdeal ℚ).isMonomialIdeal
  have hcol0 : (G.edgeIdeal ℚ).colon {MvPolynomial.X 0} = MvPolynomial.coordVarIdeal ℚ {1} :=
    pathGraph3_colon_X_eq 0 {1} fun α ↦ by simp; omega
  have hp_ass : MvPolynomial.coordVarIdeal ℚ ({1} : Set (Fin 3)) ∈
      (G.edgeIdeal ℚ).associatedPrimes :=
    (hI_mon.mem_associatedPrimes_iff_exists_monomial_colon ({1} : Set (Fin 3))).mpr
      ⟨Finsupp.single 0 1, hcol0⟩
  have hv_nat : (G.edgeIdeal ℚ).vNumberNat = 1 :=
    le_antisymm (Ideal.vNumberNat_le_of_colon
      ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X (0 : Fin 3))).mpr
        (MvPolynomial.isHomogeneous_X ℚ 0))
      hp_ass hcol0) (one_le_vNumberNat_edgeIdeal_of_adj hadj01)
  have hv : (G.edgeIdeal ℚ).vNumber = 1 := by
    rw [← Ideal.coe_vNumberNat_eq_vNumber hI_mon (G.edgeIdeal_ne_top ℚ), hv_nat]; rfl
  have hreg : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 3) ℚ (G.edgeIdeal ℚ) hI) = 1 := by
    refine le_antisymm ?_ (one_le_polyReg_quotientIdealObj_edgeIdeal_of_adj hI hadj01)
    let V₁ := {u : Fin 3 // u ≠ (1 : Fin 3)}
    let K₁ : Ideal (MvPolynomial V₁ ℚ) := MvPolynomial.coordVarIdeal ℚ (Set.univ : Set V₁)
    have hK₁ : K₁.IsHomogeneous (TauCeti.mvPolynomialGrade V₁ ℚ) :=
      TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V₁ ℚ
        (MvPolynomial.isSquarefreeMonomialIdeal_coordVarIdeal ℚ Set.univ).isMonomialIdeal
    have hcol1 : (G.edgeIdeal ℚ).colon {MvPolynomial.X 1} =
        Ideal.map (MvPolynomial.rename (Subtype.val : V₁ → Fin 3)).toRingHom K₁ := by
      have hmap_eq : Ideal.map (MvPolynomial.rename (Subtype.val : V₁ → Fin 3)).toRingHom K₁ =
          MvPolynomial.coordVarIdeal ℚ ({0, 2} : Set (Fin 3)) := by
        dsimp only [K₁]
        rw [MvPolynomial.coordVarIdeal_def, MvPolynomial.coordVarIdeal_def, Ideal.map_span,
          Set.image_univ, ← Set.range_comp]
        congr 1; ext p
        simp only [Set.mem_range, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨⟨x, hx⟩, hpx⟩ ↦ ⟨x, ?_, hpx⟩, ?_⟩
        · fin_cases x <;> first | exact absurd rfl hx | exact Or.inl rfl | exact Or.inr rfl
        · rintro ⟨i, rfl | rfl, rfl⟩ <;> [exact ⟨⟨0, by decide⟩, rfl⟩; exact ⟨⟨2, by decide⟩, rfl⟩]
      rw [hmap_eq]; exact pathGraph3_colon_X_eq 1 {0, 2} fun α ↦ by simp; omega
    have hsup1 : G.edgeIdeal ℚ ⊔ Ideal.span {MvPolynomial.X 1} =
        Ideal.map (MvPolynomial.rename (Subtype.val : V₁ → Fin 3)).toRingHom
            (⊥ : Ideal (MvPolynomial V₁ ℚ)) ⊔
          Ideal.span {MvPolynomial.X 1} := by
      rw [Ideal.map_bot, bot_sup_eq, sup_eq_right, SimpleGraph.edgeIdeal_def, Ideal.span_le]
      rintro _ ⟨u, v, huv, rfl⟩
      have huv1 : u = 1 ∨ v = 1 := by
        fin_cases u <;> fin_cases v <;> simp_all [G, SimpleGraph.pathGraph_adj]
      rcases huv1 with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hreg_K₁ : TauCeti.polyReg (TauCeti.quotientIdealObj V₁ ℚ K₁ hK₁) ≤ 0 := by
      have hdim_K₁ : ringKrullDim (MvPolynomial V₁ ℚ ⧸ K₁) ≤ (0 : WithBot ℕ∞) := by
        dsimp only [K₁]; rw [ringKrullDim_quotient_coordVarIdeal]; simp
      exact Ideal.polyReg_quotientIdealObj_le_of_ringKrullDim_le hK₁
        (MvPolynomial.isSquarefreeMonomialIdeal_coordVarIdeal ℚ Set.univ) hdim_K₁
    have hcs := TauCeti.polyReg_quotientIdealObj_le_colon_sup
      (TauCeti.X_mem_mvPolynomialGrade_one (Fin 3) ℚ 1) hI
    have hbranch1 : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 3) ℚ
        ((G.edgeIdeal ℚ).colon {MvPolynomial.X 1})
        (hI.colon_singleton ⟨1, TauCeti.X_mem_mvPolynomialGrade_one (Fin 3) ℚ 1⟩)) ≤ 0 :=
      (TauCeti.polyReg_of_iso (Ideal.quotientIdealObjIsoOfEq _
        (TauCeti.isHomogeneous_map_rename Subtype.val hK₁) hcol1)).trans_le
        ((TauCeti.polyReg_quotientIdealObj_rename_subtype_val 1 K₁ hK₁).trans_le hreg_K₁)
    have hbranch2 : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 3) ℚ
        (G.edgeIdeal ℚ ⊔ Ideal.span {MvPolynomial.X 1})
        (hI.sup (Ideal.homogeneous_span _ _
          (by rintro _ rfl; exact ⟨1, TauCeti.X_mem_mvPolynomialGrade_one (Fin 3) ℚ 1⟩)))) = 0 :=
      (TauCeti.polyReg_of_iso (Ideal.quotientIdealObjIsoOfEq _
        ((TauCeti.isHomogeneous_map_rename Subtype.val Ideal.isHomogeneous_bot_ideal).sup
          (TauCeti.isHomogeneous_span_X 1)) hsup1)).trans
        ((TauCeti.polyReg_quotientIdealObj_rename_subtype_val_sup_X 1
          (⊥ : Ideal (MvPolynomial V₁ ℚ)) Ideal.isHomogeneous_bot_ideal).trans
          (Ideal.polyReg_quotientIdealObj_of_eq_bot Ideal.isHomogeneous_bot_ideal rfl))
    rw [hbranch2] at hcs
    exact hcs.trans (max_le (by simpa using add_le_add_left hbranch1 (1 : WithBot ℤ)) (by decide))
  have hdim : ringKrullDim (S ⧸ G.edgeIdeal ℚ) = 2 := by
    refine le_antisymm
      ((ringKrullDim_quotient_edgeIdeal_le_indepNum G).trans_eq (by rw [hindep]; rfl)) ?_
    have hle_coord : G.edgeIdeal ℚ ≤ MvPolynomial.coordVarIdeal ℚ ({1} : Set (Fin 3)) := by
      rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
      rintro _ ⟨u, v, huv, rfl⟩
      have huv1 : u = 1 ∨ v = 1 := by
        fin_cases u <;> fin_cases v <;> simp_all [G, SimpleGraph.pathGraph_adj]
      rcases huv1 with rfl | rfl
      · exact (MvPolynomial.coordVarIdeal ℚ ({1} : Set (Fin 3))).mul_mem_right _
          (by rw [MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span ⟨1, rfl, rfl⟩)
      · exact (MvPolynomial.coordVarIdeal ℚ ({1} : Set (Fin 3))).mul_mem_left _
          (by rw [MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span ⟨1, rfl, rfl⟩)
    have hcard : Nat.card {v : Fin 3 // v ∉ ({1} : Set (Fin 3))} = 2 := by
      have heq : {v : Fin 3 // v ∉ ({1} : Set (Fin 3))} ≃ Fin 2 :=
        { toFun := fun ⟨x, _⟩ ↦ if x = 0 then 0 else 1,
          invFun := ![⟨0, by decide⟩, ⟨2, by decide⟩],
          left_inv := fun ⟨x, hx⟩ ↦
            Subtype.ext (by fin_cases x <;> first | exact absurd rfl hx | rfl),
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
    simpa [hcard] using ringKrullDim_quotient_coordVarIdeal_le_of_le hle_coord
  refine ⟨hv_nat, hindep, by rw [hv_nat, hindep]; decide, hv, hreg, hdim, ?_⟩
  rw [hreg]; decide

/-- **Negative boundary witness on `Fin 3` over `ℚ` when `∅ ∈ E(H)`.**
For `H` on `Fin 3` containing the empty hyperedge `∅`, `¬ H.HasNonemptyEdges`,
`H.edgeIdeal ℚ = ⊤`, `(H.edgeIdeal ℚ).vNumber = ⊤`, and `H` has no independent sets (showing why
`H.HasNonemptyEdges` is required in `Hypergraph.vNumber_edgeIdeal_le_of_isIndepSet_ncard_le`),
while `(H.edgeIdeal ℚ).vNumberNat = 0`. -/
theorem Hypergraph.witness_emptyEdge_finThree_vNumber_eq_top :
    let H : Hypergraph (Fin 3) :=
      { vertexSet := Set.univ, edgeSet := {∅},
        subset_vertexSet_of_mem_edgeSet' := fun _ h ↦ h ▸ Set.empty_subset _ }
    ¬ H.HasNonemptyEdges ∧ H.edgeIdeal ℚ = ⊤ ∧ (H.edgeIdeal ℚ).vNumber = ⊤ ∧
      (H.edgeIdeal ℚ).vNumberNat = 0 ∧ ∀ A : Set (Fin 3), ¬ H.IsIndepSet A := by
  intro H
  have hnot : ¬ H.HasNonemptyEdges :=
    fun h ↦ (Hypergraph.hasNonemptyEdges_iff_empty_notMem.mp h) rfl
  have htop : H.edgeIdeal ℚ = ⊤ := by
    have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ H.edgeIdeal ℚ := by
      rw [H.edgeIdeal_def ℚ, ← MvPolynomial.squarefreeMonomial_empty ℚ]
      exact Ideal.subset_span ⟨∅, by simp [H], rfl⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  exact ⟨hnot, htop, by rw [htop, Ideal.vNumber_top], by rw [htop, Ideal.vNumberNat_top],
    fun A hA ↦ hA.2 ∅ rfl (Set.empty_subset A)⟩

end ConcreteWitnesses
