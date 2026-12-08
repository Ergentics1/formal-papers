module

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.Algebra.Order.QuadraticModule.RealRadical
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.Geometry.RealAnalytic.AnalyticSet
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import PaperLib.Algebra.Order.RealNullstellensatz
import PaperLib.Geometry.RealAnalytic.OneDim
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

/-!
# Real Algebraic Sets, Sum-of-Squares Presentations, and the Real Ideal Correspondence

This module develops affine algebraic subsets `MvPolynomial.IsAlgebraicSet K V` of coordinate spaces
`σ → K` over fields, linearly ordered fields, and real closed fields:

- **Ideal, subset, finite-system, and sum-of-squares presentations**
  (`MvPolynomial.IsAlgebraicSet`, `MvPolynomial.isAlgebraicSet_iff_exists_set`,
  `MvPolynomial.isAlgebraicSet_iff_zariskiClosure_eq_self`,
  `MvPolynomial.isAlgebraicSet_iff_exists_fin_eval_eq_zero`,
  `MvPolynomial.setOf_forall_eval_eq_zero_eq_setOf_eval_sum_sq_eq_zero`,
  `MvPolynomial.isAlgebraicSet_tfae`): Zariski-closure fixed-point characterization, Hilbert-basis
  reduction to finite polynomial systems when `[Finite σ]`, and reduction of finite systems over
  linearly ordered fields to a single nonnegative sum-of-squares polynomial equation.
- **Lattice, Zariski-topology, product, and polynomial-pullback closure**
  (`MvPolynomial.IsAlgebraicSet.iInter`, `MvPolynomial.IsAlgebraicSet.sInter`,
  `MvPolynomial.isAlgebraicSet_singleton`, `MvPolynomial.IsAlgebraicSet.union`,
  `MvPolynomial.IsAlgebraicSet.biUnion`, `MvPolynomial.zariskiTopology`,
  `MvPolynomial.IsAlgebraicSet.preimage_eval`,
  `MvPolynomial.IsAlgebraicSet.preimage_sumArrowEquivProdArrow_prod`, reusing the zero-locus,
  vanishing-ideal, and Zariski-closure lattice identities from
  `PaperLib.AlgebraicGeometry.Variety.AffineZariski`).
- **Real ideal Galois correspondence and geometric hierarchy**
  (`MvPolynomial.vanishingIdeal_isReal`, `MvPolynomial.zeroLocus_realRadical`,
  `MvPolynomial.realIdealOrderIsoAlgebraicSet`, `MvPolynomial.IsAlgebraicSet.isSemialgebraic`,
  `MvPolynomial.IsAlgebraicSet.isRealAnalyticSet`, `MvPolynomial.IsAlgebraicSet.isClosed`):
  order-reversing bijection between real ideals of `MvPolynomial σ R` and algebraic subsets of
  `σ → R` over `[IsRealClosed R] [Finite σ]`, inclusions into semialgebraic sets and (over `ℝ`)
  closed real-analytic sets, and strict separation witnesses via the projected parabola ray
  `{z : Fin 1 → R | 0 ≤ z 0}` and the integer locus `{z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k}`.

## Main declarations

- `MvPolynomial.IsAlgebraicSet`: affine algebraic subsets `V ⊆ σ → K` cut out by ideals of
  `MvPolynomial σ K`.
- `MvPolynomial.isAlgebraicSet_iff_zariskiClosure_eq_self`, `MvPolynomial.subset_zariskiClosure`,
  `MvPolynomial.zariskiClosure_mono`, `MvPolynomial.zariskiClosure_idem`: closure-operator API and
  fixed-point characterization for `MvPolynomial.zariskiClosure`.
- `MvPolynomial.setOf_forall_eval_eq_zero_eq_setOf_eval_sum_sq_eq_zero`,
  `MvPolynomial.isAlgebraicSet_tfae`, `MvPolynomial.isAlgebraicSet_iff_exists_isSumSq_eval_eq_zero`,
  `MvPolynomial.isAlgebraicSet_iff_exists_eval_eq_zero`: sum-of-squares reduction and four-way
  `List.TFAE` equivalence over linearly ordered fields with `[Finite σ]`.
- `MvPolynomial.zariskiTopology`, `MvPolynomial.isClosed_iff_isAlgebraicSet`,
  `MvPolynomial.t1Space`, `MvPolynomial.closure_eq_zariskiClosure`,
  `MvPolynomial.continuous_zariskiTopology_eval`: bundled Zariski topology on `σ → K` and
  continuity of polynomial maps.
- `MvPolynomial.vanishingIdeal_isReal`, `MvPolynomial.zeroLocus_realRadical`,
  `MvPolynomial.realIdealOrderIsoAlgebraicSet`: real vanishing ideals and the Dubois–Risler
  order-reversing Galois isomorphism `{I : Ideal (MvPolynomial σ R) // I.IsReal} ≃o
  {V : Set (σ → R) // IsAlgebraicSet R V}ᵒᵈ`.
- `MvPolynomial.IsAlgebraicSet.isSemialgebraic`, `MvPolynomial.IsAlgebraicSet.isRealAnalyticSet`,
  `MvPolynomial.IsAlgebraicSet.isClosed`, `MvPolynomial.image_snd_parabola_eq_nonneg`,
  `MvPolynomial.notMem_generateSetAlgebra_isAlgebraicSet_setOf_nonneg_fin_one`,
  `TauCeti.isRealAnalyticSet_setOf_exists_int_fin_one`,
  `TauCeti.not_isSemialgebraic_setOf_exists_int_fin_one`: bridges and strict separation witnesses.
-/

@[expose] public section

open MeasureTheory MvPolynomial Set

namespace MvPolynomial

/-! ### Affine algebraic sets, Zariski closure, and polynomial system presentations -/

section Field

variable {k K σ τ : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- A subset `V ⊆ σ → K` is an *algebraic set* over `k` if it is the common zero locus
`MvPolynomial.zeroLocus K I` of some ideal `I` of `MvPolynomial σ k`. When `k = K`,
`IsAlgebraicSet K V` characterizes affine algebraic subsets of `σ → K`. -/
def IsAlgebraicSet (V : Set (σ → K)) : Prop :=
  ∃ I : Ideal (MvPolynomial σ k), V = zeroLocus K I

variable (k) in
/-- Explicit definitional formula for `MvPolynomial.IsAlgebraicSet`. -/
theorem isAlgebraicSet_def (V : Set (σ → K)) :
    IsAlgebraicSet k V = ∃ I : Ideal (MvPolynomial σ k), V = zeroLocus K I :=
  rfl

/-- Unfolding characterization of `MvPolynomial.IsAlgebraicSet`. -/
@[grind =]
theorem isAlgebraicSet_iff {V : Set (σ → K)} :
    IsAlgebraicSet k V ↔ ∃ I : Ideal (MvPolynomial σ k), V = zeroLocus K I :=
  Iff.rfl

/-- Every ideal zero locus `MvPolynomial.zeroLocus K I` is an algebraic set over `k`. -/
theorem IsAlgebraicSet.zeroLocus (I : Ideal (MvPolynomial σ k)) :
    IsAlgebraicSet k (zeroLocus K I) :=
  ⟨I, rfl⟩

variable (k) in
/-- Explicit definitional formula for `MvPolynomial.zariskiClosure k S` as
`MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal k S)`. -/
theorem zariskiClosure_def (S : Set (σ → K)) :
    zariskiClosure k S = zeroLocus K (vanishingIdeal k S) :=
  zariskiClosure_apply S

attribute [grind =] mem_zariskiClosure_iff

/-- Subset presentation: `V ⊆ σ → K` is an algebraic set over `k` if and only if it is the common
zero locus `{x | ∀ p ∈ F, aeval x p = 0}` of a subset `F ⊆ MvPolynomial σ k`. -/
theorem isAlgebraicSet_iff_exists_set {V : Set (σ → K)} :
    IsAlgebraicSet k V ↔
      ∃ F : Set (MvPolynomial σ k), V = {x : σ → K | ∀ p ∈ F, aeval x p = 0} := by
  refine ⟨fun ⟨I, hI⟩ ↦ ⟨(I : Set (MvPolynomial σ k)), ?_⟩,
    fun ⟨F, hF⟩ ↦ ⟨Ideal.span F, hF.trans (zeroLocus_span F).symm⟩⟩
  rw [hI]
  ext x
  simp [mem_zeroLocus_iff]

/-- Over a single field `K`, `V ⊆ σ → K` is an algebraic set if and only if it is cut out by the
evaluations `eval x p = 0` of a subset `F ⊆ MvPolynomial σ K`. -/
theorem isAlgebraicSet_iff_exists_set_eval {V : Set (σ → K)} :
    IsAlgebraicSet K V ↔ ∃ F : Set (MvPolynomial σ K), V = {x : σ → K | ∀ p ∈ F, eval x p = 0} := by
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
    isAlgebraicSet_iff_exists_set (k := K) (K := K) (V := V)

/-- Compatibility with `ClosureOperator.IsClosed` for `MvPolynomial.zariskiClosure`. -/
theorem isAlgebraicSet_iff_zariskiClosure_isClosed {V : Set (σ → K)} :
    IsAlgebraicSet k V ↔ (zariskiClosure k).IsClosed V := by
  rw [isAlgebraicSet_iff, zariskiClosure_isClosed_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- Extensivity of the Zariski closure: every subset `S ⊆ σ → K` is contained in
`MvPolynomial.zariskiClosure k S`. -/
theorem subset_zariskiClosure (S : Set (σ → K)) : S ⊆ zariskiClosure k S :=
  (zariskiClosure k).le_closure S

/-- Monotonicity of `MvPolynomial.zariskiClosure` with respect to set inclusion. -/
@[gcongr]
theorem zariskiClosure_mono {S T : Set (σ → K)} (h : S ⊆ T) :
    zariskiClosure k S ⊆ zariskiClosure k T :=
  (zariskiClosure k).monotone h

/-- Idempotence of `MvPolynomial.zariskiClosure`. -/
theorem zariskiClosure_idem (S : Set (σ → K)) :
    zariskiClosure k (zariskiClosure k S) = zariskiClosure k S :=
  (zariskiClosure k).idempotent S

/-- Fixed-point characterization: `V ⊆ σ → K` is an algebraic set over `k` if and only if it
equals its Zariski closure `MvPolynomial.zariskiClosure k V`. -/
theorem isAlgebraicSet_iff_zariskiClosure_eq_self {V : Set (σ → K)} :
    IsAlgebraicSet k V ↔ zariskiClosure k V = V :=
  isAlgebraicSet_iff_zariskiClosure_isClosed.trans (zariskiClosure k).isClosed_iff

/-- Every algebraic set equals its Zariski closure. -/
theorem IsAlgebraicSet.zariskiClosure_eq {V : Set (σ → K)} (hV : IsAlgebraicSet k V) :
    zariskiClosure k V = V :=
  isAlgebraicSet_iff_zariskiClosure_eq_self.mp hV

/-- The Zariski closure of any subset `S ⊆ σ → K` is an algebraic set over `k`. -/
theorem isAlgebraicSet_zariskiClosure (S : Set (σ → K)) :
    IsAlgebraicSet k (zariskiClosure k S) :=
  isAlgebraicSet_iff_zariskiClosure_eq_self.mpr (zariskiClosure_idem S)

/-- Finite-system presentation: when `σ` is finite, a subset `V ⊆ σ → K` is an algebraic set over
`k` if and only if it is cut out by finitely many polynomial equations `aeval x (f j) = 0`
(`j : Fin m`). -/
theorem isAlgebraicSet_iff_exists_fin_aeval_eq_zero [Finite σ] {V : Set (σ → K)} :
    IsAlgebraicSet k V ↔
      ∃ (m : ℕ) (f : Fin m → MvPolynomial σ k),
        V = {x : σ → K | ∀ j : Fin m, aeval x (f j) = 0} := by
  classical
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun ⟨m, f, hf⟩ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := IsNoetherian.noetherian I
    let e : Fin B.card ≃ B := B.equivFin.symm
    refine ⟨B.card, fun j ↦ (e j).1, ?_⟩
    rw [hI, ← hB, zeroLocus_span]
    ext x
    simp only [mem_ofPred_eq]
    exact ⟨fun hx j ↦ hx (e j).1 (e j).2, fun hx p hp ↦ by
      have hpB : p ∈ B := hp
      simpa using hx (e.symm ⟨p, hpB⟩)⟩
  · refine isAlgebraicSet_iff_exists_set.mpr ⟨range f, ?_⟩
    rw [hf]
    ext x
    simp

/-- Over a single field `K` and finite index set `σ`, `V ⊆ σ → K` is an algebraic set if and only
if `V = {x | ∀ j : Fin m, eval x (f j) = 0}` for some `m : ℕ` and `f : Fin m → MvPolynomial σ K`. -/
theorem isAlgebraicSet_iff_exists_fin_eval_eq_zero [Finite σ] {V : Set (σ → K)} :
    IsAlgebraicSet K V ↔
      ∃ (m : ℕ) (f : Fin m → MvPolynomial σ K),
        V = {x : σ → K | ∀ j : Fin m, eval x (f j) = 0} := by
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
    isAlgebraicSet_iff_exists_fin_aeval_eq_zero (k := K) (K := K) (V := V)

end Field

/-! ### Sum-of-squares reduction over linearly ordered fields -/

section OrderedField

variable {K σ : Type*}

/-- Any finite sum of squared polynomials `∑ j : Fin m, f j ^ 2` is a sum of squares in
`MvPolynomial σ R`. -/
theorem isSumSq_sum_sq {R : Type*} [CommSemiring R] {m : ℕ} (f : Fin m → MvPolynomial σ R) :
    IsSumSq (∑ j : Fin m, f j ^ 2) :=
  IsSumSq.sum fun j _ ↦ (IsSquare.sq (f j)).isSumSq

/-- Over a linearly ordered commutative ring, `∑ j : Fin m, f j ^ 2` evaluates nonnegatively at
every point `x : σ → R`. -/
theorem eval_sum_sq_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {m : ℕ} (f : Fin m → MvPolynomial σ R) (x : σ → R) :
    0 ≤ eval x (∑ j : Fin m, f j ^ 2) := by
  rw [map_sum]
  exact Finset.sum_nonneg fun j _ ↦ by rw [map_pow]; exact sq_nonneg (eval x (f j))

/-- Over a linearly ordered commutative ring, the simultaneous zero locus of `f₁, …, fₘ`
coincides with the zero locus of the single sum-of-squares polynomial `∑ j : Fin m, f j ^ 2`. -/
theorem setOf_forall_eval_eq_zero_eq_setOf_eval_sum_sq_eq_zero {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {m : ℕ} (f : Fin m → MvPolynomial σ R) :
    {x : σ → R | ∀ j : Fin m, eval x (f j) = 0} =
      {x : σ → R | eval x (∑ j : Fin m, f j ^ 2) = 0} := by
  ext x
  simp only [mem_ofPred_eq, map_sum, map_pow,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (eval x (f j)),
    Finset.mem_univ, sq_eq_zero_iff, true_implies]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over a linearly ordered field `K` with `[Finite σ]`, `V ⊆ σ → K` is an algebraic set if and
only if `V = {x | eval x g = 0}` for a single sum-of-squares polynomial `g`. -/
theorem isAlgebraicSet_iff_exists_isSumSq_eval_eq_zero [Finite σ] {V : Set (σ → K)} :
    IsAlgebraicSet K V ↔ ∃ g : MvPolynomial σ K, IsSumSq g ∧ V = {x : σ → K | eval x g = 0} := by
  rw [isAlgebraicSet_iff_exists_fin_eval_eq_zero]
  refine ⟨fun ⟨m, f, hf⟩ ↦ ⟨∑ j : Fin m, f j ^ 2, isSumSq_sum_sq f,
      hf.trans (setOf_forall_eval_eq_zero_eq_setOf_eval_sum_sq_eq_zero f)⟩,
    fun ⟨g, _, hg⟩ ↦ ⟨1, fun _ ↦ g, by simpa only [Fin.forall_fin_one] using hg⟩⟩

/-- Over a linearly ordered field `K` with `[Finite σ]`, `V ⊆ σ → K` is an algebraic set if and
only if `V = {x | eval x p = 0}` for a single polynomial `p : MvPolynomial σ K`. -/
theorem isAlgebraicSet_iff_exists_eval_eq_zero [Finite σ] {V : Set (σ → K)} :
    IsAlgebraicSet K V ↔ ∃ p : MvPolynomial σ K, V = {x : σ → K | eval x p = 0} :=
  ⟨fun hV ↦ let ⟨g, _, hg⟩ := isAlgebraicSet_iff_exists_isSumSq_eval_eq_zero.mp hV; ⟨g, hg⟩,
    fun ⟨p, hp⟩ ↦ isAlgebraicSet_iff_exists_set_eval.mpr ⟨{p}, hp.trans (by ext x; simp)⟩⟩

/-- Four-way equivalence (`List.TFAE`) for subsets `V ⊆ σ → K` over a linearly ordered field `K`
with `[Finite σ]`:
1. `IsAlgebraicSet K V`;
2. `V` is cut out by a finite polynomial system `f : Fin m → MvPolynomial σ K`;
3. `V` is cut out by a single sum-of-squares polynomial `g : MvPolynomial σ K`;
4. `V` is cut out by a single polynomial `p : MvPolynomial σ K`. -/
theorem isAlgebraicSet_tfae [Finite σ] (V : Set (σ → K)) :
    List.TFAE [IsAlgebraicSet K V,
      ∃ (m : ℕ) (f : Fin m → MvPolynomial σ K), V = {x : σ → K | ∀ j : Fin m, eval x (f j) = 0},
      ∃ g : MvPolynomial σ K, IsSumSq g ∧ V = {x : σ → K | eval x g = 0},
      ∃ p : MvPolynomial σ K, V = {x : σ → K | eval x p = 0}] := by
  tfae_have 1 ↔ 2 := isAlgebraicSet_iff_exists_fin_eval_eq_zero
  tfae_have 1 ↔ 3 := isAlgebraicSet_iff_exists_isSumSq_eval_eq_zero
  tfae_have 1 ↔ 4 := isAlgebraicSet_iff_exists_eval_eq_zero
  tfae_finish

end OrderedField

/-! ### Lattice, Zariski-topology, polynomial-pullback, and product closure -/

section ClosureProperties

variable {k K σ τ : Type*} [Field k] [Field K] [Algebra k K]

/-- The empty subset of `σ → K` is an algebraic set over `k`. -/
@[simp]
theorem isAlgebraicSet_empty : IsAlgebraicSet k (∅ : Set (σ → K)) :=
  ⟨⊤, by simp⟩

/-- The whole coordinate space `σ → K` is an algebraic set over `k`. -/
@[simp]
theorem isAlgebraicSet_univ : IsAlgebraicSet k (univ : Set (σ → K)) :=
  ⟨⊥, by simp⟩

/-- Binary intersections of algebraic sets are algebraic sets. -/
protected theorem IsAlgebraicSet.inter {V W : Set (σ → K)} (hV : IsAlgebraicSet k V)
    (hW : IsAlgebraicSet k W) : IsAlgebraicSet k (V ∩ W) := by
  obtain ⟨I, rfl⟩ := hV
  obtain ⟨J, rfl⟩ := hW
  exact ⟨I ⊔ J, (zeroLocus_sup I J).symm⟩

/-- Arbitrary indexed intersections of algebraic sets are algebraic sets. -/
protected theorem IsAlgebraicSet.iInter {ι : Sort*} {V : ι → Set (σ → K)}
    (hV : ∀ i, IsAlgebraicSet k (V i)) : IsAlgebraicSet k (⋂ i, V i) := by
  choose I hI using hV
  refine ⟨⨆ i, I i, ?_⟩
  rw [zeroLocus_iSup]
  exact iInter_congr hI

/-- Set-indexed intersections of algebraic sets are algebraic sets. -/
protected theorem IsAlgebraicSet.biInter {ι : Type*} {A : Set ι} {V : ι → Set (σ → K)}
    (hV : ∀ i ∈ A, IsAlgebraicSet k (V i)) : IsAlgebraicSet k (⋂ i ∈ A, V i) := by
  rw [biInter_eq_iInter]
  exact .iInter fun i ↦ hV i.1 i.2

/-- Arbitrary family intersections `⋂₀ 𝒜` of algebraic sets are algebraic sets. -/
protected theorem IsAlgebraicSet.sInter {𝒜 : Set (Set (σ → K))}
    (h𝒜 : ∀ V ∈ 𝒜, IsAlgebraicSet k V) : IsAlgebraicSet k (⋂₀ 𝒜) := by
  rw [sInter_eq_biInter]
  exact .biInter h𝒜

/-- Every singleton `{a} ⊆ σ → K` is cut out by the coordinate polynomials `X i - C (a i)`. -/
theorem zeroLocus_span_range_X_sub_C_eq_singleton (a : σ → K) :
    zeroLocus K (Ideal.span (range fun i : σ ↦ (X i - C (a i) : MvPolynomial σ K))) = {a} := by
  rw [zeroLocus_span]
  ext x
  simp [funext_iff, sub_eq_zero]

/-- Every singleton `{a} ⊆ σ → K` is an algebraic set over `K`. -/
@[simp]
theorem isAlgebraicSet_singleton (a : σ → K) : IsAlgebraicSet K ({a} : Set (σ → K)) :=
  ⟨Ideal.span (range fun i : σ ↦ X i - C (a i)), (zeroLocus_span_range_X_sub_C_eq_singleton a).symm⟩

/-- Binary unions of algebraic sets are algebraic sets. -/
protected theorem IsAlgebraicSet.union {V W : Set (σ → K)} (hV : IsAlgebraicSet k V)
    (hW : IsAlgebraicSet k W) : IsAlgebraicSet k (V ∪ W) := by
  obtain ⟨I, rfl⟩ := hV
  obtain ⟨J, rfl⟩ := hW
  exact ⟨I * J, (zeroLocus_mul I J).symm⟩

/-- Finite set-indexed unions of algebraic sets are algebraic sets. -/
protected theorem IsAlgebraicSet.biUnion {ι : Type*} {A : Set ι} (hA : A.Finite)
    {V : ι → Set (σ → K)} (hV : ∀ i ∈ A, IsAlgebraicSet k (V i)) :
    IsAlgebraicSet k (⋃ i ∈ A, V i) := by
  induction A, hA using Set.Finite.induction_on with
  | empty => simpa only [biUnion_empty] using isAlgebraicSet_empty
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact (hV _ (mem_insert _ _)).union (ih fun i hi ↦ hV i (mem_insert_of_mem _ hi))

/-- Finite indexed unions of algebraic sets are algebraic sets. -/
protected theorem IsAlgebraicSet.iUnion {ι : Sort*} [Finite ι] {V : ι → Set (σ → K)}
    (hV : ∀ i, IsAlgebraicSet k (V i)) : IsAlgebraicSet k (⋃ i, V i) := by
  cases nonempty_fintype (PLift ι)
  have heq : (⋃ i, V i) = ⋃ j ∈ (univ : Set (PLift ι)), V j.down := by ext; simp [PLift.exists]
  rw [heq]
  exact .biUnion finite_univ fun j _ ↦ hV j.down

/-- Every finite subset of `σ → K` is an algebraic set over `K`. -/
theorem _root_.Set.Finite.isAlgebraicSet {S : Set (σ → K)} (hS : S.Finite) :
    IsAlgebraicSet K S := by
  simpa only [biUnion_of_singleton] using
    IsAlgebraicSet.biUnion hS fun a _ ↦ isAlgebraicSet_singleton a

variable (K σ) in
/-- The *Zariski topology* on `σ → K`, defined as a bundled `TopologicalSpace (σ → K)` (not a
global instance, avoiding diamond conflicts with the product topology when `K` is a topological
field) whose closed sets are precisely the algebraic subsets `IsAlgebraicSet K V`. -/
@[instance_reducible]
def zariskiTopology : TopologicalSpace (σ → K) :=
  TopologicalSpace.ofClosed {V : Set (σ → K) | IsAlgebraicSet K V}
    isAlgebraicSet_empty
    (fun _ hA ↦ IsAlgebraicSet.sInter hA)
    (fun _ hA _ hB ↦ hA.union hB)

variable (K σ) in
/-- Explicit definitional formula for `MvPolynomial.zariskiTopology`. -/
theorem zariskiTopology_def :
    zariskiTopology K σ = TopologicalSpace.ofClosed {V : Set (σ → K) | IsAlgebraicSet K V}
      isAlgebraicSet_empty
      (fun _ hA ↦ IsAlgebraicSet.sInter hA)
      (fun _ hA _ hB ↦ hA.union hB) :=
  rfl

/-- A subset `U ⊆ σ → K` is open in `zariskiTopology K σ` if and only if its complement is an
algebraic set. -/
theorem isOpen_zariskiTopology_iff {U : Set (σ → K)} :
    @IsOpen (σ → K) (zariskiTopology K σ) U ↔ IsAlgebraicSet K Uᶜ :=
  Iff.rfl

/-- A subset `V ⊆ σ → K` is closed in `zariskiTopology K σ` if and only if `IsAlgebraicSet K V`. -/
@[simp]
theorem isClosed_iff_isAlgebraicSet {V : Set (σ → K)} :
    @IsClosed (σ → K) (zariskiTopology K σ) V ↔ IsAlgebraicSet K V := by
  let _ : TopologicalSpace (σ → K) := zariskiTopology K σ
  rw [← isOpen_compl_iff, isOpen_zariskiTopology_iff, compl_compl]

variable (K σ) in
/-- The Zariski topology `zariskiTopology K σ` on `σ → K` is a `T₁` space (every singleton is
closed). -/
theorem t1Space : @T1Space (σ → K) (zariskiTopology K σ) := by
  let _ : TopologicalSpace (σ → K) := zariskiTopology K σ
  exact ⟨fun a ↦ isClosed_iff_isAlgebraicSet.mpr (isAlgebraicSet_singleton a)⟩

/-- Closure in `zariskiTopology K σ` coincides with `MvPolynomial.zariskiClosure K S`. -/
theorem closure_eq_zariskiClosure (S : Set (σ → K)) :
    @closure (σ → K) (zariskiTopology K σ) S = zariskiClosure K S := by
  let _ : TopologicalSpace (σ → K) := zariskiTopology K σ
  refine Subset.antisymm
    (closure_minimal (subset_zariskiClosure S)
      (isClosed_iff_isAlgebraicSet.mpr (isAlgebraicSet_zariskiClosure S))) ?_
  have hcl : IsAlgebraicSet K (closure S) := isClosed_iff_isAlgebraicSet.mp isClosed_closure
  rw [← hcl.zariskiClosure_eq]
  exact zariskiClosure_mono subset_closure

/-- Pulling back `zeroLocus K J` along a polynomial map `x ↦ fun j ↦ aeval x (q j)` cuts out the
zero locus of the ideal generated by `(bind₁ q) '' J`. -/
theorem preimage_aeval_zeroLocus (q : τ → MvPolynomial σ k) (J : Ideal (MvPolynomial τ k)) :
    (fun (x : σ → K) (j : τ) ↦ aeval x (q j)) ⁻¹' zeroLocus K J =
      zeroLocus K (Ideal.span (bind₁ q '' (J : Set (MvPolynomial τ k)))) := by
  rw [zeroLocus_span]
  ext x
  simp [aeval_bind₁]

/-- Over a single field `K`, pulling back `zeroLocus K J` along `x ↦ fun j ↦ eval x (q j)` cuts out
the zero locus of `Ideal.span (bind₁ q '' J)`. -/
theorem preimage_eval_zeroLocus (q : τ → MvPolynomial σ K) (J : Ideal (MvPolynomial τ K)) :
    (fun (x : σ → K) (j : τ) ↦ eval x (q j)) ⁻¹' zeroLocus K J =
      zeroLocus K (Ideal.span (bind₁ q '' (J : Set (MvPolynomial τ K)))) := by
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
    preimage_aeval_zeroLocus (K := K) q J

/-- Preimages of algebraic sets under polynomial maps `x ↦ fun j ↦ aeval x (q j)` are algebraic. -/
theorem IsAlgebraicSet.preimage_aeval {W : Set (τ → K)} (hW : IsAlgebraicSet k W)
    (q : τ → MvPolynomial σ k) :
    IsAlgebraicSet k ((fun (x : σ → K) (j : τ) ↦ aeval x (q j)) ⁻¹' W) := by
  obtain ⟨J, rfl⟩ := hW
  exact ⟨Ideal.span (bind₁ q '' (J : Set (MvPolynomial τ k))), preimage_aeval_zeroLocus q J⟩

/-- Preimages of algebraic sets under polynomial maps `x ↦ fun j ↦ eval x (q j)` are algebraic. -/
theorem IsAlgebraicSet.preimage_eval {W : Set (τ → K)} (hW : IsAlgebraicSet K W)
    (q : τ → MvPolynomial σ K) :
    IsAlgebraicSet K ((fun (x : σ → K) (j : τ) ↦ eval x (q j)) ⁻¹' W) := by
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hW.preimage_aeval q

/-- Preimages of algebraic sets under coordinate reindexing `x ↦ x ∘ f` are algebraic. -/
theorem IsAlgebraicSet.preimage_comp {W : Set (τ → K)} (hW : IsAlgebraicSet k W) (f : τ → σ) :
    IsAlgebraicSet k ((fun x : σ → K ↦ x ∘ f) ⁻¹' W) := by
  simpa [Function.comp_def] using hW.preimage_aeval fun j ↦ X (f j)

/-- Algebraic sets are invariant under bijective coordinate reindexing. -/
@[simp]
theorem isAlgebraicSet_preimage_comp_equiv {W : Set (τ → K)} (e : τ ≃ σ) :
    IsAlgebraicSet k ((fun x : σ → K ↦ x ∘ e) ⁻¹' W) ↔ IsAlgebraicSet k W := by
  refine ⟨fun hW ↦ ?_, fun hW ↦ hW.preimage_comp e⟩
  convert hW.preimage_comp e.symm
  ext x
  simp [Function.comp_def]

/-- Every polynomial map `x ↦ fun j ↦ eval x (q j)` is continuous with respect to the Zariski
topologies `zariskiTopology K σ` and `zariskiTopology K τ`. -/
theorem continuous_zariskiTopology_eval (q : τ → MvPolynomial σ K) :
    @Continuous (σ → K) (τ → K) (zariskiTopology K σ) (zariskiTopology K τ)
      (fun x j ↦ eval x (q j)) := by
  let _ : TopologicalSpace (σ → K) := zariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := zariskiTopology K τ
  rw [continuous_iff_isClosed]
  intro W hW
  exact isClosed_iff_isAlgebraicSet.mpr
    ((isClosed_iff_isAlgebraicSet.mp hW).preimage_eval q)

/-- Product closure: if `V ⊆ σ → K` and `W ⊆ τ → K` are algebraic sets over `k`, then `V ×ˢ W`
pulled back along `Equiv.sumArrowEquivProdArrow σ τ K` is an algebraic set in `σ ⊕ τ → K`. -/
theorem IsAlgebraicSet.preimage_sumArrowEquivProdArrow_prod {V : Set (σ → K)} {W : Set (τ → K)}
    (hV : IsAlgebraicSet k V) (hW : IsAlgebraicSet k W) :
    IsAlgebraicSet k (Equiv.sumArrowEquivProdArrow σ τ K ⁻¹' V ×ˢ W) :=
  (hV.preimage_comp Sum.inl).inter (hW.preimage_comp Sum.inr)

/-- Fin-coordinate product closure: if `V ⊆ Fin m → K` and `W ⊆ Fin n → K` are algebraic sets over
`k`, then `Fin.appendEquiv m n '' V ×ˢ W` is an algebraic set in `Fin (m + n) → K`. -/
theorem IsAlgebraicSet.image_appendEquiv_prod {m n : ℕ} {V : Set (Fin m → K)} {W : Set (Fin n → K)}
    (hV : IsAlgebraicSet k V) (hW : IsAlgebraicSet k W) :
    IsAlgebraicSet k (Fin.appendEquiv m n '' V ×ˢ W) := by
  rw [Equiv.image_eq_preimage_symm]
  exact (hV.preimage_comp (Fin.castAdd n)).inter (hW.preimage_comp (Fin.natAdd m))

end ClosureProperties

/-! ### Real ideal Galois bijection and semialgebraic / real-analytic bridges -/

section RealGaloisAndBridges

/-- Over any linearly ordered field `R` and arbitrary index set `σ`, the vanishing ideal
`MvPolynomial.vanishingIdeal R S` of any subset `S ⊆ σ → R` is a real ideal (`Ideal.IsReal`). -/
theorem vanishingIdeal_isReal {R σ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (S : Set (σ → R)) : (vanishingIdeal R S).IsReal := by
  rw [Ideal.isReal_iff]
  intro p s hs hmem
  rw [mem_vanishingIdeal_iff] at hmem ⊢
  intro x hx
  have hsum : eval x (p ^ 2 + s) = 0 := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hmem x hx
  have hs0 : 0 ≤ eval x s := isSumSq_eval_nonneg hs x
  rw [map_add, map_pow] at hsum
  have hp2 : eval x p ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg (eval x p))
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using sq_eq_zero_iff.mp hp2

/-- Over any linearly ordered field `R` and arbitrary index set `σ`, `MvPolynomial.zeroLocus R` is
unchanged upon passing to the real radical `I.realRadical`. -/
@[simp]
theorem zeroLocus_realRadical {R σ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (I : Ideal (MvPolynomial σ R)) :
    zeroLocus R I.realRadical = zeroLocus R I := by
  refine Subset.antisymm (zeroLocus_anti_mono I.le_realRadical) fun x hx ↦ ?_
  rw [mem_zeroLocus_iff] at hx ⊢
  intro p hp
  obtain ⟨m, s, hs, hmem⟩ := Ideal.mem_realRadical_iff.mp hp
  have h0 : eval x (p ^ (2 * m) + s) = 0 := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hx _ hmem
  have hs0 : 0 ≤ eval x s := isSumSq_eval_nonneg hs x
  rw [map_add, map_pow, pow_mul] at h0
  suffices eval x p = 0 by simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using this
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [pow_zero] at h0
    linarith
  · have hpow0 : (eval x p ^ 2) ^ m = 0 :=
      le_antisymm (by linarith) (pow_nonneg (sq_nonneg (eval x p)) m)
    exact sq_eq_zero_iff.mp ((pow_eq_zero_iff hm0).mp hpow0)

section RealClosedGalois

variable {R σ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Finite σ]

/-- **Real Ideal Galois Correspondence**: over an ordered real closed field `R` and finite variable
set `σ`, `I ↦ zeroLocus R I` and `V ↦ vanishingIdeal R V` restrict to an explicit order-reversing
isomorphism (`≃o`) between real ideals of `MvPolynomial σ R` and algebraic subsets of `σ → R`. -/
noncomputable def realIdealOrderIsoAlgebraicSet :
    {I : Ideal (MvPolynomial σ R) // I.IsReal} ≃o
      {V : Set (σ → R) // IsAlgebraicSet R V}ᵒᵈ where
  toFun I := OrderDual.toDual ⟨zeroLocus R I.1, IsAlgebraicSet.zeroLocus I.1⟩
  invFun V := ⟨vanishingIdeal R (OrderDual.ofDual V).1,
    vanishingIdeal_isReal (OrderDual.ofDual V).1⟩
  left_inv I := Subtype.ext <| by
    simpa only [OrderDual.ofDual_toDual] using
      (vanishingIdeal_zeroLocus_eq_realRadical I.1).trans
        (Ideal.isReal_iff_realRadical_eq_self.mp I.2)
  right_inv V := by
    refine OrderDual.toDual_inj.mpr (Subtype.ext ?_)
    change zeroLocus R (vanishingIdeal R (OrderDual.ofDual V).1) = (OrderDual.ofDual V).1
    rw [← zariskiClosure_apply]
    exact (OrderDual.ofDual V).2.zariskiClosure_eq
  map_rel_iff' {I J} := by
    change zeroLocus R J.1 ≤ zeroLocus R I.1 ↔ I.1 ≤ J.1
    rw [le_zeroLocus_iff_le_vanishingIdeal, vanishingIdeal_zeroLocus_eq_realRadical,
      Ideal.isReal_iff_realRadical_eq_self.mp J.2]

/-- Forward evaluation of `MvPolynomial.realIdealOrderIsoAlgebraicSet` on a real ideal `I`. -/
@[simp]
theorem realIdealOrderIsoAlgebraicSet_apply
    (I : {I : Ideal (MvPolynomial σ R) // I.IsReal}) :
    realIdealOrderIsoAlgebraicSet I =
      OrderDual.toDual ⟨zeroLocus R I.1, IsAlgebraicSet.zeroLocus I.1⟩ :=
  rfl

/-- Underlying set assigned to a real ideal `I` by `MvPolynomial.realIdealOrderIsoAlgebraicSet`. -/
theorem coe_realIdealOrderIsoAlgebraicSet
    (I : {I : Ideal (MvPolynomial σ R) // I.IsReal}) :
    ((OrderDual.ofDual (realIdealOrderIsoAlgebraicSet I)).1 : Set (σ → R)) = zeroLocus R I.1 :=
  rfl

/-- Inverse evaluation of `MvPolynomial.realIdealOrderIsoAlgebraicSet` on an algebraic set `V`. -/
@[simp]
theorem realIdealOrderIsoAlgebraicSet_symm_apply
    (V : {V : Set (σ → R) // IsAlgebraicSet R V}ᵒᵈ) :
    realIdealOrderIsoAlgebraicSet.symm V =
      ⟨vanishingIdeal R (OrderDual.ofDual V).1, vanishingIdeal_isReal (OrderDual.ofDual V).1⟩ :=
  rfl

/-- Underlying ideal assigned to an algebraic set `V` by
`MvPolynomial.realIdealOrderIsoAlgebraicSet.symm`. -/
theorem coe_realIdealOrderIsoAlgebraicSet_symm
    (V : {V : Set (σ → R) // IsAlgebraicSet R V}ᵒᵈ) :
    (realIdealOrderIsoAlgebraicSet.symm V : Ideal (MvPolynomial σ R)) =
      vanishingIdeal R (OrderDual.ofDual V).1 :=
  rfl

end RealClosedGalois

/-- Over any linearly ordered field `R` and finite variable set `σ`, every algebraic subset
`V ⊆ σ → R` is semialgebraic (`TauCeti.IsSemialgebraic V`). -/
theorem IsAlgebraicSet.isSemialgebraic {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] {V : Set (σ → R)} (hV : IsAlgebraicSet R V) :
    TauCeti.IsSemialgebraic V := by
  obtain ⟨p, rfl⟩ := isAlgebraicSet_iff_exists_eval_eq_zero.mp hV
  exact TauCeti.isSemialgebraic_eval_eq_zero p

/-- Over `ℝ` and any finite variable type `σ` (`[Fintype σ]`, which provides the product norm on
`σ → ℝ`), every algebraic subset `V ⊆ σ → ℝ` is a global real-analytic set
(`TauCeti.IsRealAnalyticSet V`). -/
theorem IsAlgebraicSet.isRealAnalyticSet {σ : Type*} [Fintype σ] {V : Set (σ → ℝ)}
    (hV : IsAlgebraicSet ℝ V) : TauCeti.IsRealAnalyticSet V := by
  obtain ⟨p, rfl⟩ := isAlgebraicSet_iff_exists_eval_eq_zero.mp hV
  exact (AnalyticOnNhd.eval_mvPolynomial p).isRealAnalyticSet_setOf_eq_zero

/-- Over any topological field `K` with `T₁` topology and continuous ring operations (in particular
`K = ℝ`), every algebraic subset `V ⊆ σ → K` is closed in the product topology on `σ → K`. -/
theorem IsAlgebraicSet.isClosed {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] {V : Set (σ → K)}
    (hV : IsAlgebraicSet k V) : IsClosed V := by
  obtain ⟨I, rfl⟩ := hV
  exact isClosed_zeroLocus I

end RealGaloisAndBridges

/-! ### Strict geometric hierarchy and `[Nontrivial]` witnesses -/

section HierarchyAndWitnesses

/-- On a one-coordinate space `σ → K` (`[Unique σ]`) over any field `K`, every algebraic set is
either finite or equal to `univ` (hence finite or cofinite). -/
theorem IsAlgebraicSet.finite_or_eq_univ_of_unique {K σ : Type*} [Field K] [Unique σ]
    {V : Set (σ → K)} (hV : IsAlgebraicSet K V) : V.Finite ∨ V = univ := by
  obtain ⟨I, rfl⟩ := hV
  by_cases hI : I = ⊥
  · exact Or.inr (by simp [hI])
  · obtain ⟨f, hfI, hf0⟩ := (Submodule.ne_bot_iff I).mp hI
    let q : Polynomial K := uniqueAlgEquiv K σ f
    have hq0 : q ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv K σ).injective).mpr hf0
    refine Or.inl (((Polynomial.finite_setOfPred_isRoot hq0).image fun t (_ : σ) ↦ t).subset ?_)
    intro x hx
    refine ⟨x default, ?_, funext fun i ↦ congrArg x (Unique.eq_default i).symm⟩
    have hxf : eval x f = 0 := by
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using mem_zeroLocus_iff.mp hx f hfI
    have hev := eval₂_uniqueAlgEquiv (R := K) (σ := σ) (f := f) (φ := RingHom.id K) (a := x)
    rw [Polynomial.eval₂_id, MvPolynomial.eval₂_id] at hev
    exact Polynomial.IsRoot.def.mpr (hev.trans hxf)

/-- On a one-coordinate space `σ → K` (`[Unique σ]`) over any field `K`, every algebraic set is
finite or cofinite. -/
theorem IsAlgebraicSet.finite_or_cofinite_of_unique {K σ : Type*} [Field K] [Unique σ]
    {V : Set (σ → K)} (hV : IsAlgebraicSet K V) : V.Finite ∨ Vᶜ.Finite :=
  (hV.finite_or_eq_univ_of_unique).imp id fun h ↦ by simp [h]

private lemma isSetAlgebra_finite_or_cofinite (α : Type*) :
    IsSetAlgebra {S : Set α | S.Finite ∨ Sᶜ.Finite} where
  empty_mem := Or.inl finite_empty
  compl_mem _ hS := by simpa only [mem_ofPred_eq, compl_compl] using hS.symm
  union_mem s t hs ht := by
    rcases hs with hs | hsc
    · rcases ht with ht | htc
      · exact Or.inl (hs.union ht)
      · exact Or.inr (by rw [compl_union]; exact htc.subset inter_subset_right)
    · exact Or.inr (by rw [compl_union]; exact hsc.subset inter_subset_left)

/-- Every subset in the Boolean algebra `MeasureTheory.generateSetAlgebra` generated by the
algebraic subsets of a one-coordinate space `σ → K` (`[Unique σ]`) is either finite or cofinite. -/
theorem mem_generateSetAlgebra_isAlgebraicSet_finite_or_cofinite {K σ : Type*} [Field K] [Unique σ]
    {S : Set (σ → K)} (hS : S ∈ generateSetAlgebra {V : Set (σ → K) | IsAlgebraicSet K V}) :
    S.Finite ∨ Sᶜ.Finite :=
  (isSetAlgebra_finite_or_cofinite (σ → K)).generateSetAlgebra_subset
    (fun _ hV ↦ IsAlgebraicSet.finite_or_cofinite_of_unique hV) hS

/-- The parabola `{x : Fin 2 → K | x 1 - x 0 ^ 2 = 0}` is an algebraic set over any field `K`. -/
theorem isAlgebraicSet_parabola (K : Type*) [Field K] :
    IsAlgebraicSet K {x : Fin 2 → K | x 1 - x 0 ^ 2 = 0} :=
  isAlgebraicSet_iff_exists_set_eval.mpr ⟨{X 1 - X 0 ^ 2}, by ext x; simp⟩

/-- Over any real closed ordered field `R`, projecting the algebraic parabola
`{x : Fin 2 → R | x 1 - x 0 ^ 2 = 0}` onto its second coordinate in `Fin 1 → R` yields the
nonnegative ray `{z : Fin 1 → R | 0 ≤ z 0}`. -/
theorem image_snd_parabola_eq_nonneg (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] :
    (fun (x : Fin 2 → R) (_ : Fin 1) ↦ x 1) '' {x : Fin 2 → R | x 1 - x 0 ^ 2 = 0} =
      {z : Fin 1 → R | 0 ≤ z 0} := by
  ext z
  simp only [mem_image, mem_ofPred_eq, sub_eq_zero]
  refine ⟨fun ⟨x, hx, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · have hz0 : z 0 = x 1 := (congrFun hz 0).symm
    rw [hz0, hx]
    exact sq_nonneg (x 0)
  · obtain ⟨r, hr⟩ := IsRealClosed.nonneg_iff_isSquare.mp hz
    refine ⟨![r, z 0], by simp [hr, sq], ?_⟩
    ext i
    rw [Subsingleton.elim i 0]
    simp

/-- The nonnegative ray `{z : Fin 1 → R | 0 ≤ z 0}` is semialgebraic over any linearly ordered
commutative ring `R`. -/
theorem _root_.TauCeti.isSemialgebraic_setOf_nonneg_fin_one (R : Type*) [CommRing R]
    [LinearOrder R] : TauCeti.IsSemialgebraic {z : Fin 1 → R | 0 ≤ z 0} := by
  simpa using TauCeti.isSemialgebraic_eval_nonneg (X 0 : MvPolynomial (Fin 1) R)

/-- Over any ordered topological space `R` with order-closed topology (in particular `ℝ`), the
nonnegative ray `{z : Fin 1 → R | 0 ≤ z 0}` is closed in `Fin 1 → R`. -/
theorem isClosed_setOf_nonneg_fin_one (R : Type*) [Zero R] [Preorder R] [TopologicalSpace R]
    [OrderClosedTopology R] : IsClosed {z : Fin 1 → R | 0 ≤ z 0} :=
  isClosed_le continuous_const (continuous_apply 0)

/-- Over any linearly ordered field `R`, the nonnegative ray `{z : Fin 1 → R | 0 ≤ z 0}` has
Zariski closure equal to the entire space `univ`. -/
@[simp]
theorem zariskiClosure_setOf_nonneg_fin_one (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    zariskiClosure R {z : Fin 1 → R | 0 ≤ z 0} = univ := by
  have heq : {z : Fin 1 → R | 0 ≤ z 0} = univ.pi fun _ : Fin 1 ↦ Ici (0 : R) := by
    ext z
    simp only [mem_ofPred_eq, mem_pi, mem_univ, mem_Ici, forall_const, Fin.forall_fin_one]
  rw [heq]
  exact zariskiClosure_pi_eq_univ fun _ ↦ Ici_infinite 0

/-- Over any linearly ordered field `R`, the nonnegative ray `{z : Fin 1 → R | 0 ≤ z 0}` does not
belong to the Boolean algebra `MeasureTheory.generateSetAlgebra` generated by the algebraic subsets
of `Fin 1 → R` (i.e., it is not Zariski-constructible). -/
theorem notMem_generateSetAlgebra_isAlgebraicSet_setOf_nonneg_fin_one (R : Type*) [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] :
    {z : Fin 1 → R | 0 ≤ z 0} ∉
      generateSetAlgebra {V : Set (Fin 1 → R) | IsAlgebraicSet R V} := by
  intro hmem
  rcases mem_generateSetAlgebra_isAlgebraicSet_finite_or_cofinite hmem with hfin | hcofin
  · refine hfin.not_infinite (infinite_of_injective_forall_mem
      (f := fun (n : ℕ) (_ : Fin 1) ↦ (n : R))
      (fun m n hmn ↦ Nat.cast_injective (congrFun hmn 0)) fun n ↦ ?_)
    simp [Nat.cast_nonneg]
  · refine hcofin.not_infinite (infinite_of_injective_forall_mem
      (f := fun (n : ℕ) (_ : Fin 1) ↦ -(n : R) - 1)
      (fun m n hmn ↦ ?_) fun n ↦ ?_)
    · have h0 : -(m : R) - 1 = -(n : R) - 1 := congrFun hmn 0
      exact Nat.cast_injective (by linear_combination -h0)
    · simp only [mem_compl_iff, mem_ofPred_eq, not_le]
      have hn : (0 : R) ≤ n := Nat.cast_nonneg n
      linarith

/-- Over any linearly ordered field `R`, `{z : Fin 1 → R | 0 ≤ z 0}` is not an algebraic set. -/
theorem not_isAlgebraicSet_setOf_nonneg_fin_one (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ¬ IsAlgebraicSet R {z : Fin 1 → R | 0 ≤ z 0} :=
  fun h ↦ notMem_generateSetAlgebra_isAlgebraicSet_setOf_nonneg_fin_one R
    (self_subset_generateSetAlgebra h)

/-- The integer locus `{z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k}` is a global real-analytic subset of
`Fin 1 → ℝ`, cut out by the entire real-analytic function `z ↦ Real.sin (Real.pi * z 0)`. -/
theorem _root_.TauCeti.isRealAnalyticSet_setOf_exists_int_fin_one :
    TauCeti.IsRealAnalyticSet {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k} := by
  have han : AnalyticOnNhd ℝ (fun z : Fin 1 → ℝ ↦ Real.sin (Real.pi * z 0)) univ := fun z _ ↦
    Real.analyticAt_sin.comp
      (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℝ) 0).analyticAt z))
  have hset : {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k} =
      {z : Fin 1 → ℝ | Real.sin (Real.pi * z 0) = 0} := by
    ext z
    simp only [mem_ofPred_eq, Real.sin_eq_zero_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, mul_comm]⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  rw [hset]
  exact han.isRealAnalyticSet_setOf_eq_zero

/-- The integer locus `{z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k}` is closed in `Fin 1 → ℝ`. -/
theorem _root_.TauCeti.isClosed_setOf_exists_int_fin_one :
    IsClosed {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k} :=
  TauCeti.isRealAnalyticSet_setOf_exists_int_fin_one.isClosed

/-- The integer locus `{z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k}` is not semialgebraic in `Fin 1 → ℝ`. -/
theorem _root_.TauCeti.not_isSemialgebraic_setOf_exists_int_fin_one :
    ¬ TauCeti.IsSemialgebraic {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k} := by
  intro hs
  let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  let S : Set (Fin 1 → ℝ) := {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k}
  let Z : Set ℝ := range ((↑) : ℤ → ℝ)
  have heS : e '' S = Z := by
    ext r
    simp only [S, Z, e, Homeomorph.funUnique_apply, Fin.default_eq_zero, mem_image, mem_ofPred_eq,
      mem_range]
    exact ⟨fun ⟨z, ⟨k, hk⟩, hzr⟩ ↦ ⟨k, hk.symm.trans hzr⟩,
      fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ r, ⟨k, hk.symm⟩, rfl⟩⟩
  have hfin : (connectedComponentIn S '' S).Finite := hs.finite_image_connectedComponentIn
  have hZfin : (connectedComponentIn Z '' Z).Finite := by
    refine (hfin.image fun C ↦ e '' C).subset ?_
    rintro _ ⟨r, hrZ, rfl⟩
    obtain ⟨z, hzS, rfl⟩ : r ∈ e '' S := heS.symm ▸ hrZ
    refine ⟨connectedComponentIn S z, ⟨z, hzS, rfl⟩, ?_⟩
    simpa only [heS] using e.image_connectedComponentIn hzS
  exact TauCeti.infinite_connectedComponentIn_intCast_range hZfin

/-- The integer locus `{z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k}` is not an algebraic subset of
`Fin 1 → ℝ`. -/
theorem not_isAlgebraicSet_setOf_exists_int_fin_one :
    ¬ IsAlgebraicSet ℝ {z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k} :=
  fun h ↦ TauCeti.not_isSemialgebraic_setOf_exists_int_fin_one h.isSemialgebraic

/-- Positive `[Nontrivial]` non-vacuity witness for `MvPolynomial.IsAlgebraicSet`: on any nonempty
coordinate space `σ → K` (`[Nontrivial (σ → K)]`) over a field `K`, there exists a nonempty proper
algebraic subset (witnessed by `{0}`). -/
theorem exists_nonempty_ne_univ_isAlgebraicSet (K σ : Type*) [Field K] [Nonempty σ] :
    ∃ V : Set (σ → K), V.Nonempty ∧ V ≠ univ ∧ IsAlgebraicSet K V := by
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  refine ⟨{0}, singleton_nonempty 0, fun h ↦ ?_, isAlgebraicSet_singleton 0⟩
  have h1 : (1 : σ → K) = 0 := mem_singleton_iff.mp (h ▸ mem_univ 1)
  exact one_ne_zero (congrFun h1 i₀)

/-- Concrete positive `[Nontrivial]` witness on the nontrivial affine plane `Fin 2 → ℝ`: the
parabola `{x : Fin 2 → ℝ | x 1 - x 0 ^ 2 = 0}` is a nonempty proper algebraic set. -/
theorem exists_nonempty_ne_univ_isAlgebraicSet_fin_two_real :
    ∃ V : Set (Fin 2 → ℝ), V.Nonempty ∧ V ≠ univ ∧ IsAlgebraicSet ℝ V := by
  refine ⟨{x : Fin 2 → ℝ | x 1 - x 0 ^ 2 = 0}, ⟨0, by simp⟩, fun h ↦ ?_,
    isAlgebraicSet_parabola ℝ⟩
  have hmem : (![0, 1] : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | x 1 - x 0 ^ 2 = 0} := h ▸ mem_univ _
  norm_num at hmem

/-- Negative `[Nontrivial]` non-tautology witness for `MvPolynomial.IsAlgebraicSet`: on the
nontrivial space `Fin 1 → ℝ`, there exists a closed real-analytic subset that is not algebraic. -/
theorem exists_not_isAlgebraicSet :
    ∃ V : Set (Fin 1 → ℝ), IsClosed V ∧ TauCeti.IsRealAnalyticSet V ∧ ¬ IsAlgebraicSet ℝ V :=
  ⟨{z : Fin 1 → ℝ | ∃ k : ℤ, z 0 = k}, TauCeti.isClosed_setOf_exists_int_fin_one,
    TauCeti.isRealAnalyticSet_setOf_exists_int_fin_one,
    not_isAlgebraicSet_setOf_exists_int_fin_one⟩

end HierarchyAndWitnesses

end MvPolynomial
