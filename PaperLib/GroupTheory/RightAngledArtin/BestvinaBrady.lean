module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import PaperLib.Topology.SurfaceMappingClass.WalkHomotopy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.GroupTheory.FinitelyPresentedGroup

import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Bestvina--Brady Subgroups, Dicks--Leary Presentations, and Non-Finite-Presentability of $H_{C_4}$

Given a simple graph `Γ : SimpleGraph V`, the canonical diagonal character
`SimpleGraph.RightAngledArtinGroup.canonicalChar Γ : Γ.RightAngledArtinGroup →* Multiplicative ℤ`
sends every standard generator `Γ.raagGen v` to `Multiplicative.ofAdd 1`. Its kernel
`SimpleGraph.RightAngledArtinGroup.bestvinaBradySubgroup Γ` is the *Bestvina--Brady subgroup*
$H_\Gamma = \ker(\chi_\Gamma) \trianglelefteq A(\Gamma)$.

Building on `SimpleGraph.RightAngledArtinGroup` from
`PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic`, combinatorial $2$-complex walk
homotopy `SimpleGraph.IsRelSimplyConnected` from
`PaperLib.Topology.SurfaceMappingClass.WalkHomotopy`, and B. H. Neumann's theorem
`Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker` from
`TauCeti.GroupTheory.FinitelyPresentedGroup` (re-exported via
`PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic`), we establish:

1. **Canonical character and Bestvina--Brady subgroup**: `canonicalChar`,
   `canonicalChar_surjective` for `[Nonempty V]`, `bestvinaBradySubgroup`, edge elements
   `edgeElem Γ u v = Γ.raagGen u * (Γ.raagGen v)⁻¹ ∈ bestvinaBradySubgroup Γ`, and nontriviality
   whenever `[Nontrivial V]`.
2. **Dicks--Leary cycle presentation for connected graphs**: for connected `Γ` and any base vertex
   `v₀ : V`, an explicit isomorphism `dicksLearyCycleEquiv` between
   `PresentedGroup (dicksLearyCycleRelators Γ v₀)` and `bestvinaBradySubgroup Γ`, proved via the
   semidirect product splitting $K \rtimes_\psi \mathbb{Z} \simeq A(\Gamma)$, yielding finite
   generation `fg_bestvinaBradySubgroup_of_connected` for finite connected graphs.
3. **Dicks--Leary triangle presentation and finite-presentability criterion**: when the triangle
   $2$-complex of `Γ` is simply connected
   (`Γ.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)`), all cycle relators follow from
   the directed $3$-cycle relators at exponents `q ∈ {1, -1}` (`dicksLearyTriangleEquiv`), giving
   `isFinitelyPresented_bestvinaBradySubgroup_of_isRelSimplyConnected` for finite `V`.
4. **Non-finite-presentability of $H_{C_4}$ and concrete witnesses**: for
   `SimpleGraph.cycleGraph 4`, $H_{C_4}$ is finitely generated
   (`fg_bestvinaBradySubgroup_cycleGraph_four`) yet not finitely presented
   (`not_isFinitelyPresented_bestvinaBradySubgroup_cycleGraph_four`), proved via B. H. Neumann's
   theorem and a shift-invariant $2$-step nilpotent central extension $G_f$ of the lamplighter
   quotient; complemented by the positive witness on `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

In namespace `SimpleGraph.RightAngledArtinGroup`:

* `canonicalChar`, `canonicalChar_surjective`, `bestvinaBradySubgroup`, `edgeElem`,
  `edgeElem_mem_bestvinaBradySubgroup`, `instNontrivialBestvinaBradySubgroup`:
  canonical character, Bestvina--Brady subgroup, and edge generators.
* `walkCycleWord`, `dicksLearyCycleRelators`, `dicksLearyCycleEquiv`,
  `fg_bestvinaBradySubgroup_of_connected`:
  Dicks--Leary infinite cycle presentation and finite generation for connected graphs.
* `dicksLearyTriangleRelators`, `dicksLearyTriangleEquiv`,
  `isFinitelyPresented_bestvinaBradySubgroup_of_isRelSimplyConnected`:
  Dicks--Leary triangle presentation and finite presentability for triangle-simply-connected graphs.
* `fg_bestvinaBradySubgroup_cycleGraph_four`,
  `not_isFinitelyPresented_bestvinaBradySubgroup_cycleGraph_four`,
  `isRelSimplyConnected_top`, `isFinitelyPresented_bestvinaBradySubgroup_top`,
  `isFinitelyPresented_bestvinaBradySubgroup_top_fin_three`,
  `nontrivial_bestvinaBradySubgroup_top_fin_three`,
  `nontrivial_bestvinaBradySubgroup_cycleGraph_four`:
  Stallings/Bestvina--Brady non-finite-presentability of $H_{C_4}$ and concrete witnesses.

*
  (`\label{sec:raag-bestvina-brady}`):
  - `\label{def:raag-bb-defs}`: `canonicalChar`, `bestvinaBradySubgroup`, `edgeElem`,
    `walkCycleWord`, `dicksLearyCycleRelators`, `dicksLearyTriangleRelators`.
  - `\label{thm:raag-bb-dicks-leary}`: `dicksLearyCycleEquiv`,
    `fg_bestvinaBradySubgroup_of_connected`, `dicksLearyTriangleEquiv`,
    `isFinitelyPresented_bestvinaBradySubgroup_of_isRelSimplyConnected`,
    `fg_bestvinaBradySubgroup_cycleGraph_four`,
    `not_isFinitelyPresented_bestvinaBradySubgroup_cycleGraph_four`,
    `isFinitelyPresented_bestvinaBradySubgroup_top`,
    `isFinitelyPresented_bestvinaBradySubgroup_top_fin_three` (following M. Bestvina and N. Brady,
    *Morse theory and finiteness properties of groups*, Invent. Math. 129 (1997), 445--470, and
    W. Dicks and I. J. Leary, *Presentations for subgroups of Artin groups*, Proc. Amer. Math. Soc.
    127 (1999), 343--348).
-/

public section

namespace SimpleGraph

namespace RightAngledArtinGroup

/-! ### 1. Canonical Character and Bestvina--Brady Subgroup -/

section BestvinaBradyDef

variable {V : Type*}

/-- The canonical diagonal character `A(Γ) →* Multiplicative ℤ` sending every standard generator
`Γ.raagGen v` to `Multiplicative.ofAdd 1`. -/
noncomputable def canonicalChar (Γ : SimpleGraph V) :
    Γ.RightAngledArtinGroup →* Multiplicative ℤ :=
  Γ.raagLift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) fun _ ↦ Commute.all _ _

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.canonicalChar`. -/
theorem canonicalChar_def (Γ : SimpleGraph V) :
    canonicalChar Γ =
      Γ.raagLift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) (fun _ ↦ Commute.all _ _) := by
  rfl

/-- `canonicalChar Γ` evaluates to `Multiplicative.ofAdd 1` on every standard generator. -/
@[simp, grind =]
theorem canonicalChar_raagGen (Γ : SimpleGraph V) (v : V) :
    canonicalChar Γ (Γ.raagGen v) = Multiplicative.ofAdd (1 : ℤ) :=
  Γ.raagLift_raagGen _ (fun _ ↦ Commute.all _ _) v

/-- On any graph with nonempty vertex type, `canonicalChar Γ` is surjective onto
`Multiplicative ℤ`. -/
theorem canonicalChar_surjective (Γ : SimpleGraph V) [Nonempty V] :
    Function.Surjective (canonicalChar Γ) := fun y ↦ by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨Γ.raagGen v₀ ^ Multiplicative.toAdd y, ?_⟩
  rw [map_zpow, canonicalChar_raagGen]
  change Multiplicative.ofAdd (Multiplicative.toAdd y • (1 : ℤ)) = y
  simp

/-- The Bestvina--Brady subgroup `H_Γ = ker(canonicalChar Γ)` of `Γ.RightAngledArtinGroup`. -/
noncomputable def bestvinaBradySubgroup (Γ : SimpleGraph V) :
    Subgroup Γ.RightAngledArtinGroup :=
  (canonicalChar Γ).ker

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.bestvinaBradySubgroup`. -/
theorem bestvinaBradySubgroup_def (Γ : SimpleGraph V) :
    bestvinaBradySubgroup Γ = (canonicalChar Γ).ker := by
  rfl

/-- `bestvinaBradySubgroup Γ` is a normal subgroup of `Γ.RightAngledArtinGroup`. -/
instance instNormalBestvinaBradySubgroup (Γ : SimpleGraph V) :
    (bestvinaBradySubgroup Γ).Normal :=
  (canonicalChar Γ).normal_ker

/-- Membership characterization for `SimpleGraph.RightAngledArtinGroup.bestvinaBradySubgroup`. -/
@[simp, grind =]
theorem mem_bestvinaBradySubgroup_iff {Γ : SimpleGraph V} {x : Γ.RightAngledArtinGroup} :
    x ∈ bestvinaBradySubgroup Γ ↔ canonicalChar Γ x = 1 := by
  rfl

/-- The oriented edge element `Γ.raagGen u * (Γ.raagGen v)⁻¹` in `Γ.RightAngledArtinGroup`. -/
noncomputable def edgeElem (Γ : SimpleGraph V) (u v : V) : Γ.RightAngledArtinGroup :=
  Γ.raagGen u * (Γ.raagGen v)⁻¹

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.edgeElem`. -/
theorem edgeElem_def (Γ : SimpleGraph V) (u v : V) :
    edgeElem Γ u v = Γ.raagGen u * (Γ.raagGen v)⁻¹ := by
  rfl

@[simp, grind =]
theorem edgeElem_self (Γ : SimpleGraph V) (u : V) : edgeElem Γ u u = 1 := by
  rw [edgeElem_def, mul_inv_cancel]

@[simp, grind =]
theorem edgeElem_inv (Γ : SimpleGraph V) (u v : V) : (edgeElem Γ u v)⁻¹ = edgeElem Γ v u := by
  rw [edgeElem_def, edgeElem_def, mul_inv_rev, inv_inv]

/-- Edge elements compose multiplicatively along shared endpoints. -/
theorem edgeElem_mul_edgeElem (Γ : SimpleGraph V) (u v w : V) :
    edgeElem Γ u v * edgeElem Γ v w = edgeElem Γ u w := by
  rw [edgeElem_def, edgeElem_def, edgeElem_def]; group

@[simp, grind =]
theorem edgeElem_eq_one_iff {Γ : SimpleGraph V} {u v : V} : edgeElem Γ u v = 1 ↔ u = v := by
  rw [edgeElem_def, mul_inv_eq_one, Γ.raagGen_injective.eq_iff]

/-- Every edge element `edgeElem Γ u v` lies in the Bestvina--Brady subgroup. -/
theorem edgeElem_mem_bestvinaBradySubgroup (Γ : SimpleGraph V) (u v : V) :
    edgeElem Γ u v ∈ bestvinaBradySubgroup Γ := by
  rw [mem_bestvinaBradySubgroup_iff, edgeElem_def, map_mul, map_inv, canonicalChar_raagGen,
    canonicalChar_raagGen, mul_inv_cancel]

/-- Whenever the vertex type `V` is nontrivial, the Bestvina--Brady subgroup
`bestvinaBradySubgroup Γ` is nontrivial. -/
instance instNontrivialBestvinaBradySubgroup [Nontrivial V] (Γ : SimpleGraph V) :
    Nontrivial (bestvinaBradySubgroup Γ) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨⟨edgeElem Γ u v, edgeElem_mem_bestvinaBradySubgroup Γ u v⟩, 1, fun h ↦
    huv (edgeElem_eq_one_iff.mp (congrArg Subtype.val h))⟩

end BestvinaBradyDef

/-! ### 2. Dicks--Leary Cycle Presentation for Connected Graphs -/

section DicksLearyCycle

variable {V : Type*}

/-- The free-group word associated to a walk `w` at integer exponent `q`: the ordered product
`∏ d ∈ w.darts, (FreeGroup.of d.fst * (FreeGroup.of d.snd)⁻¹) ^ q`. -/
def walkCycleWord {Γ : SimpleGraph V} {u v : V} (w : Γ.Walk u v) (q : ℤ) : FreeGroup V :=
  (w.darts.map fun d ↦ (FreeGroup.of d.fst * (FreeGroup.of d.snd)⁻¹) ^ q).prod

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.walkCycleWord`. -/
theorem walkCycleWord_def {Γ : SimpleGraph V} {u v : V} (w : Γ.Walk u v) (q : ℤ) :
    walkCycleWord w q =
      (w.darts.map fun d ↦ (FreeGroup.of d.fst * (FreeGroup.of d.snd)⁻¹) ^ q).prod := by
  rfl

@[simp, grind =]
theorem walkCycleWord_nil {Γ : SimpleGraph V} (u : V) (q : ℤ) :
    walkCycleWord (SimpleGraph.Walk.nil : Γ.Walk u u) q = 1 := by
  rfl

@[simp, grind =]
theorem walkCycleWord_cons {Γ : SimpleGraph V} {u v w : V} (h : Γ.Adj u v) (p : Γ.Walk v w)
    (q : ℤ) :
    walkCycleWord (SimpleGraph.Walk.cons h p) q =
      (FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ q * walkCycleWord p q := by
  simp [walkCycleWord]

@[simp, grind =]
theorem walkCycleWord_append {Γ : SimpleGraph V} {u v w : V} (p : Γ.Walk u v) (p' : Γ.Walk v w)
    (q : ℤ) :
    walkCycleWord (p.append p') q = walkCycleWord p q * walkCycleWord p' q := by
  simp [walkCycleWord, SimpleGraph.Walk.darts_append]

@[simp, grind =]
theorem walkCycleWord_reverse {Γ : SimpleGraph V} {u v : V} (p : Γ.Walk u v) (q : ℤ) :
    walkCycleWord p.reverse q = (walkCycleWord p q)⁻¹ := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkCycleWord_append, walkCycleWord_cons, walkCycleWord_nil,
      mul_one, walkCycleWord_cons, mul_inv_rev, ih]
    congr 1; rw [← inv_zpow, mul_inv_rev, inv_inv]

@[simp, grind =]
theorem walkCycleWord_zero {Γ : SimpleGraph V} {u v : V} (p : Γ.Walk u v) :
    walkCycleWord p 0 = 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp, grind =]
theorem walkCycleWord_one {Γ : SimpleGraph V} {u v : V} (p : Γ.Walk u v) :
    walkCycleWord p 1 = FreeGroup.of u * (FreeGroup.of v)⁻¹ := by
  induction p with
  | nil => simp
  | cons _ _ ih => rw [walkCycleWord_cons, zpow_one, ih]; group

/-- The Dicks--Leary cycle relator set in `FreeGroup V` based at `v₀`: the basepoint relator
`FreeGroup.of v₀` together with `walkCycleWord w q` for every closed walk `w : Γ.Walk u u` and
every integer `q : ℤ`. -/
def dicksLearyCycleRelators (Γ : SimpleGraph V) (v₀ : V) : Set (FreeGroup V) :=
  insert (FreeGroup.of v₀) {r | ∃ (u : V) (w : Γ.Walk u u) (q : ℤ), r = walkCycleWord w q}

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.dicksLearyCycleRelators`. -/
theorem dicksLearyCycleRelators_def (Γ : SimpleGraph V) (v₀ : V) :
    dicksLearyCycleRelators Γ v₀ =
      insert (FreeGroup.of v₀) {r | ∃ (u : V) (w : Γ.Walk u u) (q : ℤ), r = walkCycleWord w q} := by
  rfl

@[simp, grind =]
theorem mem_dicksLearyCycleRelators_iff {Γ : SimpleGraph V} {v₀ : V} {r : FreeGroup V} :
    r ∈ dicksLearyCycleRelators Γ v₀ ↔
      r = FreeGroup.of v₀ ∨ ∃ (u : V) (w : Γ.Walk u u) (q : ℤ), r = walkCycleWord w q := by
  rfl

@[simp, grind =]
theorem dicksLearyCycleRelators_of_base (Γ : SimpleGraph V) (v₀ : V) :
    PresentedGroup.of (rels := dicksLearyCycleRelators Γ v₀) v₀ = 1 :=
  PresentedGroup.one_of_mem (mem_dicksLearyCycleRelators_iff.mpr (Or.inl rfl))

private lemma lift_edgeElem_walkCycleWord {Γ : SimpleGraph V} (v₀ : V) {u v : V}
    (w : Γ.Walk u v) (q : ℤ) :
    FreeGroup.lift (fun x ↦ edgeElem Γ x v₀) (walkCycleWord w q) =
      Γ.raagGen u ^ q * (Γ.raagGen v ^ q)⁻¹ := by
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
    rw [walkCycleWord_cons, map_mul, map_zpow, map_mul, map_inv, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, ih]
    have hstep : edgeElem Γ a v₀ * (edgeElem Γ b v₀)⁻¹ = Γ.raagGen a * (Γ.raagGen b)⁻¹ := by
      rw [edgeElem_inv, edgeElem_mul_edgeElem, edgeElem_def]
    rw [hstep, (Γ.commute_raagGen_of_adj h).inv_right.mul_zpow, inv_zpow]; group

private lemma lift_edgeElemSub_cycleRelators {Γ : SimpleGraph V} (v₀ : V) :
    ∀ r ∈ dicksLearyCycleRelators Γ v₀,
      FreeGroup.lift (fun x : V ↦
        (⟨edgeElem Γ x v₀, edgeElem_mem_bestvinaBradySubgroup Γ x v₀⟩ :
          bestvinaBradySubgroup Γ)) r = 1 := by
  intro r hr
  apply Subtype.ext
  have hcomp : (bestvinaBradySubgroup Γ).subtype.comp
      (FreeGroup.lift (fun x : V ↦
        (⟨edgeElem Γ x v₀, edgeElem_mem_bestvinaBradySubgroup Γ x v₀⟩ :
          bestvinaBradySubgroup Γ))) =
      FreeGroup.lift (fun x ↦ edgeElem Γ x v₀) :=
    FreeGroup.ext_hom _ _ fun _ ↦ by simp
  change ((bestvinaBradySubgroup Γ).subtype.comp _) r = 1
  rw [hcomp]
  rcases mem_dicksLearyCycleRelators_iff.mp hr with rfl | ⟨u, w, q, rfl⟩
  · simp
  · rw [lift_edgeElem_walkCycleWord, mul_inv_cancel]

private noncomputable def dicksLearyCycleToBB (Γ : SimpleGraph V) (v₀ : V) :
    PresentedGroup (dicksLearyCycleRelators Γ v₀) →* bestvinaBradySubgroup Γ :=
  PresentedGroup.toGroup (lift_edgeElemSub_cycleRelators v₀)

private lemma dicksLearyCycleToBB_of (Γ : SimpleGraph V) (v₀ v : V) :
    dicksLearyCycleToBB Γ v₀ (PresentedGroup.of v) =
      ⟨edgeElem Γ v v₀, edgeElem_mem_bestvinaBradySubgroup Γ v v₀⟩ :=
  PresentedGroup.toGroup.of _

private def cycleEdge {Γ : SimpleGraph V} (v₀ : V) (u v : V) :
    PresentedGroup (dicksLearyCycleRelators Γ v₀) :=
  PresentedGroup.of u * (PresentedGroup.of v)⁻¹

private def cycleWalkPow {Γ : SimpleGraph V} (v₀ : V) {u v : V} (p : Γ.Walk u v) (q : ℤ) :
    PresentedGroup (dicksLearyCycleRelators Γ v₀) :=
  PresentedGroup.mk (dicksLearyCycleRelators Γ v₀) (walkCycleWord p q)

private lemma cycleWalkPow_cons {Γ : SimpleGraph V} (v₀ : V) {u v w : V} (h : Γ.Adj u v)
    (p : Γ.Walk v w) (q : ℤ) :
    cycleWalkPow v₀ (SimpleGraph.Walk.cons h p) q =
      cycleEdge (Γ := Γ) v₀ u v ^ q * cycleWalkPow v₀ p q := by
  simp [cycleWalkPow, cycleEdge, PresentedGroup.of]

private lemma cycleWalkPow_closed {Γ : SimpleGraph V} (v₀ : V) {u : V} (w : Γ.Walk u u) (q : ℤ) :
    cycleWalkPow v₀ w q = 1 :=
  PresentedGroup.one_of_mem (mem_dicksLearyCycleRelators_iff.mpr (Or.inr ⟨u, w, q, rfl⟩))

private noncomputable def cyclePathPow {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ u : V)
    (q : ℤ) : PresentedGroup (dicksLearyCycleRelators Γ v₀) :=
  cycleWalkPow v₀ (hconn u v₀).some q

private lemma cyclePathPow_eq_walkPow {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) {u : V}
    (p : Γ.Walk u v₀) (q : ℤ) :
    cyclePathPow hconn v₀ u q = cycleWalkPow v₀ p q := by
  have hclosed := cycleWalkPow_closed v₀ ((hconn u v₀).some.append p.reverse) q
  simp only [cycleWalkPow, walkCycleWord_append, walkCycleWord_reverse, map_mul, map_inv] at hclosed
  exact mul_inv_eq_one.mp hclosed

private lemma cyclePathPow_base {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) (q : ℤ) :
    cyclePathPow hconn v₀ v₀ q = 1 := by
  rw [cyclePathPow_eq_walkPow hconn v₀ .nil q]; simp [cycleWalkPow]

private lemma cyclePathPow_adj {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) {a b : V}
    (h : Γ.Adj a b) (q : ℤ) :
    cyclePathPow hconn v₀ a q = cycleEdge (Γ := Γ) v₀ a b ^ q * cyclePathPow hconn v₀ b q := by
  rw [cyclePathPow_eq_walkPow hconn v₀ (.cons h (hconn b v₀).some) q, cycleWalkPow_cons,
    cyclePathPow]

private noncomputable def cycleConjFwdGen {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ u : V) :
    PresentedGroup (dicksLearyCycleRelators Γ v₀) :=
  (PresentedGroup.of u)⁻¹ * cyclePathPow hconn v₀ u 2

private lemma cycleConjFwdGen_edge {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) {a b : V}
    (h : Γ.Adj a b) :
    cycleConjFwdGen hconn v₀ a * (cycleConjFwdGen hconn v₀ b)⁻¹ =
      (PresentedGroup.of a)⁻¹ * cycleEdge (Γ := Γ) v₀ a b * PresentedGroup.of a := by
  rw [cycleConjFwdGen, cycleConjFwdGen, mul_inv_rev, inv_inv, cyclePathPow_adj hconn v₀ h 2]
  have he : cycleEdge (Γ := Γ) v₀ a b * PresentedGroup.of b = PresentedGroup.of a := by
    simp [cycleEdge]
  calc
    _ = (PresentedGroup.of a)⁻¹ * cycleEdge (Γ := Γ) v₀ a b *
          (cycleEdge (Γ := Γ) v₀ a b * PresentedGroup.of b) := by
          rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one]; group
    _ = _ := by rw [he]

private lemma lift_cycleConjFwdGen_walkCycleWord {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (v₀ : V) {u v : V} (w : Γ.Walk u v) (q : ℤ) :
    FreeGroup.lift (cycleConjFwdGen hconn v₀) (walkCycleWord w q) =
      (PresentedGroup.of u)⁻¹ * cycleWalkPow v₀ w (q + 1) * PresentedGroup.of v := by
  induction w with
  | nil => simp [cycleWalkPow]
  | @cons a b c h p ih =>
    rw [walkCycleWord_cons, map_mul, map_zpow, map_mul, map_inv, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, ih, cycleConjFwdGen_edge hconn v₀ h, cycleWalkPow_cons]
    have hconj :
        ((PresentedGroup.of a)⁻¹ * cycleEdge (Γ := Γ) v₀ a b * PresentedGroup.of a) ^ q =
          (PresentedGroup.of a)⁻¹ * cycleEdge (Γ := Γ) v₀ a b ^ q * PresentedGroup.of a := by
      have hc := conj_zpow (a := (PresentedGroup.of a)⁻¹) (b := cycleEdge (Γ := Γ) v₀ a b) (i := q)
      simpa using hc
    rw [hconj, zpow_add_one]
    have hmul : PresentedGroup.of a * (PresentedGroup.of b)⁻¹ = cycleEdge (Γ := Γ) v₀ a b := rfl
    calc
      _ = (PresentedGroup.of a)⁻¹ * cycleEdge (Γ := Γ) v₀ a b ^ q *
            (PresentedGroup.of a * (PresentedGroup.of b)⁻¹) *
            cycleWalkPow v₀ p (q + 1) * PresentedGroup.of c := by group
      _ = _ := by rw [hmul]; group

private noncomputable def cycleConjFwd {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) :
    PresentedGroup (dicksLearyCycleRelators Γ v₀) →*
      PresentedGroup (dicksLearyCycleRelators Γ v₀) :=
  PresentedGroup.toGroup (f := cycleConjFwdGen hconn v₀) fun r hr ↦ by
    rcases mem_dicksLearyCycleRelators_iff.mp hr with rfl | ⟨u, w, q, rfl⟩
    · simp [cycleConjFwdGen, cyclePathPow_base]
    · rw [lift_cycleConjFwdGen_walkCycleWord hconn v₀ w q, cycleWalkPow_closed, mul_one,
        inv_mul_cancel]

private lemma cycleConjFwd_pathPow {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ u : V) (q : ℤ) :
    cycleConjFwd hconn v₀ (cyclePathPow hconn v₀ u q) =
      (PresentedGroup.of u)⁻¹ * cyclePathPow hconn v₀ u (q + 1) := by
  change FreeGroup.lift (cycleConjFwdGen hconn v₀) (walkCycleWord (hconn u v₀).some q) = _
  rw [lift_cycleConjFwdGen_walkCycleWord hconn v₀, dicksLearyCycleRelators_of_base, mul_one]
  rfl

private noncomputable def cycleConjInvGen {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ u : V) :
    PresentedGroup (dicksLearyCycleRelators Γ v₀) :=
  (cyclePathPow hconn v₀ u (-1))⁻¹

private lemma cycleConjInvGen_adj {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) {a b : V}
    (h : Γ.Adj a b) :
    cycleConjInvGen hconn v₀ a = cycleConjInvGen hconn v₀ b * cycleEdge (Γ := Γ) v₀ a b := by
  rw [cycleConjInvGen, cycleConjInvGen, cyclePathPow_adj hconn v₀ h (-1), mul_inv_rev, zpow_neg_one,
    inv_inv]

private lemma lift_cycleConjInvGen_walkCycleWord {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (v₀ : V) {u v : V} (w : Γ.Walk u v) (q : ℤ) :
    FreeGroup.lift (cycleConjInvGen hconn v₀) (walkCycleWord w q) =
      cycleConjInvGen hconn v₀ u * cycleWalkPow v₀ w (q - 1) * (cycleConjInvGen hconn v₀ v)⁻¹ := by
  induction w with
  | nil => simp [cycleWalkPow]
  | @cons a b c h p ih =>
    rw [walkCycleWord_cons, map_mul, map_zpow, map_mul, map_inv, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, ih, cycleWalkPow_cons]
    have hab := cycleConjInvGen_adj hconn v₀ h
    have hedge : cycleConjInvGen hconn v₀ a * (cycleConjInvGen hconn v₀ b)⁻¹ =
        cycleConjInvGen hconn v₀ a * cycleEdge (Γ := Γ) v₀ a b *
          (cycleConjInvGen hconn v₀ a)⁻¹ := by
      rw [hab]; group
    have hinv : (cycleConjInvGen hconn v₀ a)⁻¹ * cycleConjInvGen hconn v₀ b =
        (cycleEdge (Γ := Γ) v₀ a b)⁻¹ := by rw [hab]; group
    rw [hedge, conj_zpow, zpow_sub_one]
    calc
      _ = cycleConjInvGen hconn v₀ a * cycleEdge (Γ := Γ) v₀ a b ^ q *
            ((cycleConjInvGen hconn v₀ a)⁻¹ * cycleConjInvGen hconn v₀ b) *
            cycleWalkPow v₀ p (q - 1) * (cycleConjInvGen hconn v₀ c)⁻¹ := by group
      _ = _ := by rw [hinv]; group

private noncomputable def cycleConjInv {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) :
    PresentedGroup (dicksLearyCycleRelators Γ v₀) →*
      PresentedGroup (dicksLearyCycleRelators Γ v₀) :=
  PresentedGroup.toGroup (f := cycleConjInvGen hconn v₀) fun r hr ↦ by
    rcases mem_dicksLearyCycleRelators_iff.mp hr with rfl | ⟨u, w, q, rfl⟩
    · simp [cycleConjInvGen, cyclePathPow_base]
    · rw [lift_cycleConjInvGen_walkCycleWord hconn v₀ w q, cycleWalkPow_closed, mul_one,
        mul_inv_cancel]

private lemma cycleConjInv_pathPow {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ u : V) (q : ℤ) :
    cycleConjInv hconn v₀ (cyclePathPow hconn v₀ u q) =
      cycleConjInvGen hconn v₀ u * cyclePathPow hconn v₀ u (q - 1) := by
  change FreeGroup.lift (cycleConjInvGen hconn v₀) (walkCycleWord (hconn u v₀).some q) = _
  rw [lift_cycleConjInvGen_walkCycleWord hconn v₀]
  have hb : cycleConjInvGen hconn v₀ v₀ = 1 := by simp [cycleConjInvGen, cyclePathPow_base]
  rw [hb, inv_one, mul_one]; rfl

private noncomputable def cycleConjAut {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) :
    MulAut (PresentedGroup (dicksLearyCycleRelators Γ v₀)) :=
  MonoidHom.toMulEquiv (cycleConjFwd hconn v₀) (cycleConjInv hconn v₀)
    (PresentedGroup.ext fun u ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have hf : cycleConjFwd hconn v₀ (PresentedGroup.of u) = cycleConjFwdGen hconn v₀ u :=
        PresentedGroup.toGroup.of _
      have hi : cycleConjInv hconn v₀ (PresentedGroup.of u) = cycleConjInvGen hconn v₀ u :=
        PresentedGroup.toGroup.of _
      rw [hf, cycleConjFwdGen, map_mul, map_inv, hi, cycleConjInv_pathPow, inv_mul_cancel_left]
      have h1 : (2 : ℤ) - 1 = 1 := rfl
      rw [h1, cyclePathPow, cycleWalkPow, walkCycleWord_one, map_mul, map_inv]
      change PresentedGroup.of u * (PresentedGroup.of v₀)⁻¹ = PresentedGroup.of u
      rw [dicksLearyCycleRelators_of_base, inv_one, mul_one])
    (PresentedGroup.ext fun u ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have hi : cycleConjInv hconn v₀ (PresentedGroup.of u) = cycleConjInvGen hconn v₀ u :=
        PresentedGroup.toGroup.of _
      rw [hi, cycleConjInvGen, map_inv, cycleConjFwd_pathPow]
      have h0 : (-1 : ℤ) + 1 = 0 := by omega
      rw [h0, cyclePathPow, cycleWalkPow, walkCycleWord_zero, map_one, mul_one, inv_inv])

private lemma cycleConjAut_of {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ u : V) :
    cycleConjAut hconn v₀ (PresentedGroup.of u) = cycleConjFwdGen hconn v₀ u := by
  change cycleConjFwd hconn v₀ (PresentedGroup.of u) = cycleConjFwdGen hconn v₀ u
  exact PresentedGroup.toGroup.of _

private noncomputable def cycleSemidirectAction {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (v₀ : V) :
    Multiplicative ℤ →* MulAut (PresentedGroup (dicksLearyCycleRelators Γ v₀)) where
  toFun n := cycleConjAut hconn v₀ ^ Multiplicative.toAdd n
  map_one' := by simp
  map_mul' a b := by simp [zpow_add]

private lemma raagToCycleSemidirect_comm {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V)
    {u v : V} (h : Γ.Adj u v) :
    Commute
      ((⟨PresentedGroup.of u, Multiplicative.ofAdd (1 : ℤ)⟩ :
        PresentedGroup (dicksLearyCycleRelators Γ v₀) ⋊[cycleSemidirectAction hconn v₀]
          Multiplicative ℤ))
      ⟨PresentedGroup.of v, Multiplicative.ofAdd (1 : ℤ)⟩ := by
  rw [commute_iff_eq]; ext
  · change PresentedGroup.of u * cycleSemidirectAction hconn v₀ (Multiplicative.ofAdd 1)
        (PresentedGroup.of v) =
      PresentedGroup.of v * cycleSemidirectAction hconn v₀ (Multiplicative.ofAdd 1)
        (PresentedGroup.of u)
    have hact : ∀ x, cycleSemidirectAction hconn v₀ (Multiplicative.ofAdd 1)
        (PresentedGroup.of x) = cycleConjFwdGen hconn v₀ x := fun x ↦ by
      simp only [cycleSemidirectAction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one]
      exact cycleConjAut_of hconn v₀ x
    rw [hact, hact, cycleConjFwdGen, cycleConjFwdGen, cyclePathPow_adj hconn v₀ h 2]
    have he₁ : PresentedGroup.of u * (PresentedGroup.of v)⁻¹ = cycleEdge (Γ := Γ) v₀ u v := rfl
    have he₂ : PresentedGroup.of v * (PresentedGroup.of u)⁻¹ = (cycleEdge (Γ := Γ) v₀ u v)⁻¹ := by
      simp [cycleEdge]
    calc
      PresentedGroup.of u * ((PresentedGroup.of v)⁻¹ * cyclePathPow hconn v₀ v 2)
        = cycleEdge (Γ := Γ) v₀ u v * cyclePathPow hconn v₀ v 2 := by rw [← mul_assoc, he₁]
      _ = (cycleEdge (Γ := Γ) v₀ u v)⁻¹ *
            (cycleEdge (Γ := Γ) v₀ u v ^ (2 : ℤ) * cyclePathPow hconn v₀ v 2) := by
            rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one]; group
      _ = PresentedGroup.of v * ((PresentedGroup.of u)⁻¹ *
            (cycleEdge (Γ := Γ) v₀ u v ^ (2 : ℤ) * cyclePathPow hconn v₀ v 2)) := by
            rw [← mul_assoc (PresentedGroup.of v), he₂]
  · simp

private noncomputable def raagToCycleSemidirect {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (v₀ : V) :
    Γ.RightAngledArtinGroup →*
      PresentedGroup (dicksLearyCycleRelators Γ v₀) ⋊[cycleSemidirectAction hconn v₀]
        Multiplicative ℤ :=
  Γ.raagLift (fun v ↦ ⟨PresentedGroup.of v, Multiplicative.ofAdd (1 : ℤ)⟩)
    fun h ↦ raagToCycleSemidirect_comm hconn v₀ h

private lemma rightHom_raagToCycleSemidirect {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) :
    SemidirectProduct.rightHom.comp (raagToCycleSemidirect hconn v₀) = canonicalChar Γ :=
  Γ.raag_hom_ext fun v ↦ by
    rw [MonoidHom.comp_apply, raagToCycleSemidirect, SimpleGraph.raagLift_raagGen,
      canonicalChar_raagGen]
    rfl

private lemma conj_zpow_intertwine {G H : Type*} [Group G] [Group H]
    (fn : G →* H) (α : MulAut G) (t : H)
    (h1 : ∀ k : G, fn (α k) = t * fn k * t⁻¹) :
    ∀ (n : ℤ) (k : G), fn ((α ^ n) k) = t ^ n * fn k * (t ^ n)⁻¹ := by
  have hneg1 : ∀ k : G, fn (α⁻¹ k) = t⁻¹ * fn k * t := fun k ↦ by
    have hk := h1 (α⁻¹ k); simp only [MulAut.apply_inv_self] at hk
    calc fn (α⁻¹ k) = t⁻¹ * (t * fn (α⁻¹ k) * t⁻¹) * t := by group
      _ = t⁻¹ * fn k * t := by rw [← hk]
  intro n; induction n using Int.induction_on with
  | zero => intro k; simp
  | succ m ih =>
    intro k
    have hstep : (α ^ ((m : ℤ) + 1)) k = α ((α ^ (m : ℤ)) k) := by
      rw [add_comm, zpow_one_add]; rfl
    rw [hstep, h1, ih k, add_comm, zpow_one_add]; group
  | pred m ih =>
    intro k
    have hstep : (α ^ (-(m : ℤ) - 1)) k = α⁻¹ ((α ^ (-(m : ℤ))) k) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
    rw [hstep, hneg1, ih k, sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; group

private noncomputable def cycleSemidirectToRaag {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (v₀ : V) :
    PresentedGroup (dicksLearyCycleRelators Γ v₀) ⋊[cycleSemidirectAction hconn v₀]
        Multiplicative ℤ →* Γ.RightAngledArtinGroup :=
  let fn : PresentedGroup (dicksLearyCycleRelators Γ v₀) →* Γ.RightAngledArtinGroup :=
    (bestvinaBradySubgroup Γ).subtype.comp (dicksLearyCycleToBB Γ v₀)
  let fg : Multiplicative ℤ →* Γ.RightAngledArtinGroup :=
    { toFun := fun n ↦ Γ.raagGen v₀ ^ Multiplicative.toAdd n
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [zpow_add] }
  have h1 : ∀ k, fn (cycleConjAut hconn v₀ k) = Γ.raagGen v₀ * fn k * (Γ.raagGen v₀)⁻¹ := by
    have hhom : fn.comp (cycleConjAut hconn v₀).toMonoidHom =
        (MulAut.conj (Γ.raagGen v₀)).toMonoidHom.comp fn := by
      apply PresentedGroup.ext; intro u
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        cycleConjAut_of]
      have hfn_of : ∀ x, fn (PresentedGroup.of x) = edgeElem Γ x v₀ := fun x ↦ by
        simp [fn, dicksLearyCycleToBB_of]
      have hfn_path : fn (cyclePathPow hconn v₀ u 2) =
          Γ.raagGen u ^ (2 : ℤ) * (Γ.raagGen v₀ ^ (2 : ℤ))⁻¹ := by
        have hlift : fn.comp (PresentedGroup.mk (dicksLearyCycleRelators Γ v₀)) =
            FreeGroup.lift (fun x ↦ edgeElem Γ x v₀) :=
          FreeGroup.ext_hom _ _ fun x ↦ by simpa [PresentedGroup.of] using hfn_of x
        change (fn.comp (PresentedGroup.mk _)) (walkCycleWord (hconn u v₀).some 2) = _
        rw [hlift, lift_edgeElem_walkCycleWord]
      rw [cycleConjFwdGen, map_mul, map_inv, hfn_of, hfn_path, edgeElem_def,
        show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one]; group
    exact fun k ↦ DFunLike.congr_fun hhom k
  SemidirectProduct.lift fn fg fun g ↦ MonoidHom.ext fun k ↦ by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      cycleSemidirectAction, MonoidHom.coe_mk, OneHom.coe_mk, fg]
    exact conj_zpow_intertwine fn (cycleConjAut hconn v₀) (Γ.raagGen v₀) h1
      (Multiplicative.toAdd g) k

private lemma cycleSemidirectToRaag_comp_raagToCycleSemidirect {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (v₀ : V) :
    (cycleSemidirectToRaag hconn v₀).comp (raagToCycleSemidirect hconn v₀) =
      MonoidHom.id Γ.RightAngledArtinGroup :=
  Γ.raag_hom_ext fun v ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, raagToCycleSemidirect,
      SimpleGraph.raagLift_raagGen, cycleSemidirectToRaag, SemidirectProduct.lift,
      MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_subtype, dicksLearyCycleToBB_of, edgeElem_def,
      toAdd_ofAdd, zpow_one]
    group

private noncomputable def bbToDicksLearyCycle {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) :
    bestvinaBradySubgroup Γ →* PresentedGroup (dicksLearyCycleRelators Γ v₀) where
  toFun g := (raagToCycleSemidirect hconn v₀ g.1).left
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hright : (raagToCycleSemidirect hconn v₀ g₁.1).right = 1 := by
      simpa using (DFunLike.congr_fun (rightHom_raagToCycleSemidirect hconn v₀) g₁.1).trans g₁.2
    simp [map_mul, hright]

/-- **Dicks--Leary cycle presentation isomorphism**: for any connected simple graph `Γ` and base
vertex `v₀ : V`, the Bestvina--Brady subgroup `bestvinaBradySubgroup Γ` is canonically isomorphic
to `PresentedGroup (dicksLearyCycleRelators Γ v₀)`, sending `PresentedGroup.of v` to
`⟨edgeElem Γ v v₀, _⟩`. -/
noncomputable def dicksLearyCycleEquiv {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) :
    PresentedGroup (dicksLearyCycleRelators Γ v₀) ≃* bestvinaBradySubgroup Γ :=
  MonoidHom.toMulEquiv (dicksLearyCycleToBB Γ v₀) (bbToDicksLearyCycle hconn v₀)
    (PresentedGroup.ext fun v ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, dicksLearyCycleToBB_of,
        bbToDicksLearyCycle, MonoidHom.coe_mk, OneHom.coe_mk, edgeElem_def, map_mul, map_inv,
        raagToCycleSemidirect, SimpleGraph.raagLift_raagGen, SemidirectProduct.mul_left,
        SemidirectProduct.inv_left, dicksLearyCycleRelators_of_base, inv_one, map_one, mul_one])
    (MonoidHom.ext fun g ↦ by
      apply Subtype.ext
      have hright : (raagToCycleSemidirect hconn v₀ g.1).right = 1 := by
        simpa using (DFunLike.congr_fun (rightHom_raagToCycleSemidirect hconn v₀) g.1).trans g.2
      have hpair : raagToCycleSemidirect hconn v₀ g.1 =
          SemidirectProduct.inl (raagToCycleSemidirect hconn v₀ g.1).left := by
        ext <;> simp [hright]
      have hid := DFunLike.congr_fun
        (cycleSemidirectToRaag_comp_raagToCycleSemidirect hconn v₀) g.1
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at hid
      rw [hpair] at hid
      simpa [bbToDicksLearyCycle, cycleSemidirectToRaag] using hid)

@[simp, grind =]
theorem dicksLearyCycleEquiv_of {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ v : V) :
    dicksLearyCycleEquiv hconn v₀ (PresentedGroup.of v) =
      ⟨edgeElem Γ v v₀, edgeElem_mem_bestvinaBradySubgroup Γ v v₀⟩ :=
  dicksLearyCycleToBB_of Γ v₀ v

@[simp, grind =]
theorem dicksLearyCycleEquiv_symm_edgeElem {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (v₀ u v : V) :
    (dicksLearyCycleEquiv hconn v₀).symm
        ⟨edgeElem Γ u v, edgeElem_mem_bestvinaBradySubgroup Γ u v⟩ =
      PresentedGroup.of u * (PresentedGroup.of v)⁻¹ := by
  apply (dicksLearyCycleEquiv hconn v₀).injective
  simp only [MulEquiv.apply_symm_apply, map_mul, map_inv, dicksLearyCycleEquiv_of]
  apply Subtype.ext
  change edgeElem Γ u v = edgeElem Γ u v₀ * (edgeElem Γ v v₀)⁻¹
  rw [edgeElem_inv, edgeElem_mul_edgeElem]

/-- For any finite connected simple graph `Γ`, the Bestvina--Brady subgroup
`bestvinaBradySubgroup Γ` is finitely generated. -/
theorem fg_bestvinaBradySubgroup_of_connected {Γ : SimpleGraph V} [Finite V]
    (hconn : Γ.Connected) : Group.FG (bestvinaBradySubgroup Γ) :=
  Group.fg_of_surjective (dicksLearyCycleEquiv hconn hconn.nonempty.some).surjective

end DicksLearyCycle

/-! ### 3. Dicks--Leary Triangle Presentation and Finite Presentability -/

section DicksLearyTriangle

variable {V : Type*}

/-- The Dicks--Leary triangle relator set in `FreeGroup V` based at `v₀`: the basepoint relator
`FreeGroup.of v₀` together with `(u v⁻¹)^q (v w⁻¹)^q (w u⁻¹)^q` for every directed $3$-cycle
`(u, v, w)` of `Γ` and `q ∈ {1, -1}`. -/
def dicksLearyTriangleRelators (Γ : SimpleGraph V) (v₀ : V) : Set (FreeGroup V) :=
  insert (FreeGroup.of v₀)
    {r | ∃ (u v w : V) (q : ℤ),
      Γ.Adj u v ∧ Γ.Adj v w ∧ Γ.Adj w u ∧ q ∈ ({1, -1} : Set ℤ) ∧
        r = (FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ q *
            (FreeGroup.of v * (FreeGroup.of w)⁻¹) ^ q *
            (FreeGroup.of w * (FreeGroup.of u)⁻¹) ^ q}

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.dicksLearyTriangleRelators`. -/
theorem dicksLearyTriangleRelators_def (Γ : SimpleGraph V) (v₀ : V) :
    dicksLearyTriangleRelators Γ v₀ =
      insert (FreeGroup.of v₀)
        {r | ∃ (u v w : V) (q : ℤ),
          Γ.Adj u v ∧ Γ.Adj v w ∧ Γ.Adj w u ∧ q ∈ ({1, -1} : Set ℤ) ∧
            r = (FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ q *
                (FreeGroup.of v * (FreeGroup.of w)⁻¹) ^ q *
                (FreeGroup.of w * (FreeGroup.of u)⁻¹) ^ q} := by
  rfl

@[simp, grind =]
theorem mem_dicksLearyTriangleRelators_iff {Γ : SimpleGraph V} {v₀ : V} {r : FreeGroup V} :
    r ∈ dicksLearyTriangleRelators Γ v₀ ↔
      r = FreeGroup.of v₀ ∨
        ∃ (u v w : V) (q : ℤ),
          Γ.Adj u v ∧ Γ.Adj v w ∧ Γ.Adj w u ∧ q ∈ ({1, -1} : Set ℤ) ∧
            r = (FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ q *
                (FreeGroup.of v * (FreeGroup.of w)⁻¹) ^ q *
                (FreeGroup.of w * (FreeGroup.of u)⁻¹) ^ q := by
  rfl

/-- Every triangle relator belongs to `dicksLearyCycleRelators Γ v₀`. -/
theorem dicksLearyTriangleRelators_subset_cycleRelators (Γ : SimpleGraph V) (v₀ : V) :
    dicksLearyTriangleRelators Γ v₀ ⊆ dicksLearyCycleRelators Γ v₀ := by
  intro r hr
  rcases mem_dicksLearyTriangleRelators_iff.mp hr with rfl | ⟨u, v, w, q, huv, hvw, hwu, -, rfl⟩
  · exact mem_dicksLearyCycleRelators_iff.mpr (Or.inl rfl)
  · refine mem_dicksLearyCycleRelators_iff.mpr
      (Or.inr ⟨u, SimpleGraph.Walk.cons huv (.cons hvw (.cons hwu .nil)), q, ?_⟩)
    simp [mul_assoc]

/-- For a finite vertex type `V`, `dicksLearyTriangleRelators Γ v₀` is finite. -/
theorem finite_dicksLearyTriangleRelators [Finite V] (Γ : SimpleGraph V) (v₀ : V) :
    (dicksLearyTriangleRelators Γ v₀).Finite := by
  refine Set.Finite.insert (FreeGroup.of v₀) ?_
  let f : (V × V × V) × Bool → FreeGroup V := fun ⟨⟨u, v, w⟩, b⟩ ↦
    let q : ℤ := cond b 1 (-1)
    (FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ q *
      (FreeGroup.of v * (FreeGroup.of w)⁻¹) ^ q *
      (FreeGroup.of w * (FreeGroup.of u)⁻¹) ^ q
  refine (Set.finite_range f).subset ?_
  rintro r ⟨u, v, w, q, -, -, -, hq, rfl⟩
  rcases hq with rfl | rfl
  · exact ⟨((u, v, w), true), rfl⟩
  · exact ⟨((u, v, w), false), rfl⟩

@[simp, grind =]
theorem dicksLearyTriangleRelators_of_base (Γ : SimpleGraph V) (v₀ : V) :
    PresentedGroup.of (rels := dicksLearyTriangleRelators Γ v₀) v₀ = 1 :=
  PresentedGroup.one_of_mem (mem_dicksLearyTriangleRelators_iff.mpr (Or.inl rfl))

private lemma mul_zpow_inv_cancel {G : Type*} [Group G] (x y : G) (q : ℤ) :
    (x * y⁻¹) ^ q * (y * x⁻¹) ^ q = 1 := by
  have hinv : y * x⁻¹ = (x * y⁻¹)⁻¹ := by group
  rw [hinv, inv_zpow, mul_inv_cancel]

private lemma triangle_walkCycleWord_eq_one_of_length_le_three {Γ : SimpleGraph V} (v₀ : V)
    {x : V} (c : Γ.Walk x x) (hlen : c.length ≤ 3) (q : ℤ) :
    PresentedGroup.mk (dicksLearyTriangleRelators Γ v₀) (walkCycleWord c q) = 1 := by
  cases c with
  | nil => simp
  | @cons _ y _ h₁ c₁ =>
    cases c₁ with
    | nil => exact (Γ.loopless.irrefl _ h₁).elim
    | @cons _ z _ h₂ c₂ =>
      cases c₂ with
      | nil =>
        simp only [walkCycleWord_cons, walkCycleWord_nil, mul_one, map_mul, map_zpow, map_inv]
        exact mul_zpow_inv_cancel _ _ q
      | @cons _ w _ h₃ c₃ =>
        cases c₃ with
        | nil =>
          let a : PresentedGroup (dicksLearyTriangleRelators Γ v₀) :=
            PresentedGroup.of x * (PresentedGroup.of y)⁻¹
          let b : PresentedGroup (dicksLearyTriangleRelators Γ v₀) :=
            PresentedGroup.of y * (PresentedGroup.of z)⁻¹
          let d : PresentedGroup (dicksLearyTriangleRelators Γ v₀) :=
            PresentedGroup.of z * (PresentedGroup.of x)⁻¹
          have hd : d = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right (by simp [a, b, d])
          have hneg : a⁻¹ * b⁻¹ * d⁻¹ = 1 := by
            have hmem :
                (FreeGroup.of x * (FreeGroup.of y)⁻¹) ^ (-1 : ℤ) *
                  (FreeGroup.of y * (FreeGroup.of z)⁻¹) ^ (-1 : ℤ) *
                  (FreeGroup.of z * (FreeGroup.of x)⁻¹) ^ (-1 : ℤ) ∈
                  dicksLearyTriangleRelators Γ v₀ :=
              mem_dicksLearyTriangleRelators_iff.mpr
                (Or.inr ⟨x, y, z, -1, h₁, h₂, h₃, Or.inr rfl, rfl⟩)
            simpa [a, b, d, PresentedGroup.of] using PresentedGroup.one_of_mem hmem
          have hcomm : Commute a b := by
            rw [hd, inv_inv] at hneg
            rw [commute_iff_eq]
            calc a * b = b * a * (a⁻¹ * b⁻¹ * (a * b)) := by group
              _ = b * a := by rw [hneg, mul_one]
          have hgoal : a ^ q * b ^ q * d ^ q = 1 := by
            rw [← hcomm.mul_zpow, hd, inv_zpow, mul_inv_cancel]
          simpa [a, b, d, PresentedGroup.of, mul_assoc] using hgoal
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hlen; omega

private lemma triangle_walkCycleWord_eq_of_relHomotopic {Γ : SimpleGraph V} (v₀ : V) {u v : V}
    {w₁ w₂ : Γ.Walk u v}
    (h : w₁.RelHomotopic (fun c ↦ c.IsCycle ∧ c.length ≤ 3) w₂) (q : ℤ) :
    PresentedGroup.mk (dicksLearyTriangleRelators Γ v₀) (walkCycleWord w₁ q) =
      PresentedGroup.mk (dicksLearyTriangleRelators Γ v₀) (walkCycleWord w₂ q) := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @cancel_backtrack x y p hadj r =>
    simp only [walkCycleWord_append, walkCycleWord_cons, map_mul, map_zpow, map_inv]
    calc
      _ = PresentedGroup.mk (dicksLearyTriangleRelators Γ v₀) (walkCycleWord p q) *
            (((PresentedGroup.mk (dicksLearyTriangleRelators Γ v₀) (FreeGroup.of x) *
                (PresentedGroup.mk (dicksLearyTriangleRelators Γ v₀) (FreeGroup.of y))⁻¹) ^ q *
              (PresentedGroup.mk (dicksLearyTriangleRelators Γ v₀) (FreeGroup.of y) *
                (PresentedGroup.mk (dicksLearyTriangleRelators Γ v₀) (FreeGroup.of x))⁻¹) ^ q) *
            PresentedGroup.mk (dicksLearyTriangleRelators Γ v₀) (walkCycleWord r q)) := by
            simp only [mul_assoc]
      _ = _ := by rw [mul_zpow_inv_cancel, one_mul]
  | cell p hc r =>
    simp only [walkCycleWord_append, map_mul]
    rw [triangle_walkCycleWord_eq_one_of_length_le_three v₀ _ hc.2 q, one_mul]

private def triangleToCycleEquiv {Γ : SimpleGraph V}
    (h : Γ.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)) (v₀ : V) :
    PresentedGroup (dicksLearyTriangleRelators Γ v₀) ≃*
      PresentedGroup (dicksLearyCycleRelators Γ v₀) :=
  let fwd : PresentedGroup (dicksLearyTriangleRelators Γ v₀) →*
      PresentedGroup (dicksLearyCycleRelators Γ v₀) :=
    PresentedGroup.map (MonoidHom.id _) (dicksLearyTriangleRelators_subset_cycleRelators Γ v₀)
  let inv : PresentedGroup (dicksLearyCycleRelators Γ v₀) →*
      PresentedGroup (dicksLearyTriangleRelators Γ v₀) :=
    PresentedGroup.toGroup
      (f := (PresentedGroup.of : V → PresentedGroup (dicksLearyTriangleRelators Γ v₀)))
      fun r hr ↦ by
        have hlift : FreeGroup.lift
            (PresentedGroup.of : V → PresentedGroup (dicksLearyTriangleRelators Γ v₀)) =
            PresentedGroup.mk (dicksLearyTriangleRelators Γ v₀) :=
          FreeGroup.ext_hom _ _ fun _ ↦ rfl
        rw [hlift]
        rcases mem_dicksLearyCycleRelators_iff.mp hr with rfl | ⟨u, w, q, rfl⟩
        · exact dicksLearyTriangleRelators_of_base Γ v₀
        · exact (triangle_walkCycleWord_eq_of_relHomotopic v₀ (h.relHomotopic_nil w) q).trans
            (by simp)
  MonoidHom.toMulEquiv fwd inv
    (PresentedGroup.ext fun v ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      have hfwd : fwd (PresentedGroup.of v) = PresentedGroup.of v := rfl
      rw [hfwd]; exact PresentedGroup.toGroup.of _)
    (PresentedGroup.ext fun v ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      have hinv : inv (PresentedGroup.of v) = PresentedGroup.of v := PresentedGroup.toGroup.of _
      rw [hinv]; rfl)

/-- **Dicks--Leary triangle presentation isomorphism**: whenever the triangle $2$-complex of `Γ` is
simply connected (`Γ.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)`), the
Bestvina--Brady subgroup `bestvinaBradySubgroup Γ` is canonically isomorphic to
`PresentedGroup (dicksLearyTriangleRelators Γ v₀)`. -/
noncomputable def dicksLearyTriangleEquiv {Γ : SimpleGraph V}
    (h : Γ.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)) (v₀ : V) :
    PresentedGroup (dicksLearyTriangleRelators Γ v₀) ≃* bestvinaBradySubgroup Γ :=
  (triangleToCycleEquiv h v₀).trans (dicksLearyCycleEquiv h.connected v₀)

@[simp, grind =]
theorem dicksLearyTriangleEquiv_of {Γ : SimpleGraph V}
    (h : Γ.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)) (v₀ v : V) :
    dicksLearyTriangleEquiv h v₀ (PresentedGroup.of v) =
      ⟨edgeElem Γ v v₀, edgeElem_mem_bestvinaBradySubgroup Γ v v₀⟩ :=
  dicksLearyCycleEquiv_of h.connected v₀ v

@[simp, grind =]
theorem dicksLearyTriangleEquiv_symm_edgeElem {Γ : SimpleGraph V}
    (h : Γ.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)) (v₀ u v : V) :
    (dicksLearyTriangleEquiv h v₀).symm
        ⟨edgeElem Γ u v, edgeElem_mem_bestvinaBradySubgroup Γ u v⟩ =
      PresentedGroup.of u * (PresentedGroup.of v)⁻¹ := by
  apply (dicksLearyTriangleEquiv h v₀).injective
  simp only [MulEquiv.apply_symm_apply, map_mul, map_inv, dicksLearyTriangleEquiv_of]
  apply Subtype.ext
  change edgeElem Γ u v = edgeElem Γ u v₀ * (edgeElem Γ v v₀)⁻¹
  rw [edgeElem_inv, edgeElem_mul_edgeElem]

/-- **Dicks--Leary finite-presentability criterion**: if `V` is finite and the triangle $2$-complex
of `Γ` is simply connected, then `bestvinaBradySubgroup Γ` is finitely presented. -/
theorem isFinitelyPresented_bestvinaBradySubgroup_of_isRelSimplyConnected {Γ : SimpleGraph V}
    [Finite V] (h : Γ.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)) :
    Group.IsFinitelyPresented (bestvinaBradySubgroup Γ) := by
  let v₀ : V := h.connected.nonempty.some
  have _ : Finite (dicksLearyTriangleRelators Γ v₀) :=
    (finite_dicksLearyTriangleRelators Γ v₀).to_subtype
  exact Group.IsFinitelyPresented.equiv (dicksLearyTriangleEquiv h v₀)

end DicksLearyTriangle

/-! ### 4. Non-Finite-Presentability of $H_{C_4}$ and Concrete Witnesses -/

section CycleFourAndWitnesses

/-- The Bestvina--Brady subgroup of the $4$-cycle `SimpleGraph.cycleGraph 4` is finitely
generated. -/
theorem fg_bestvinaBradySubgroup_cycleGraph_four :
    Group.FG (bestvinaBradySubgroup (SimpleGraph.cycleGraph 4)) :=
  fg_bestvinaBradySubgroup_of_connected (SimpleGraph.connected_cycleGraph_add_one (n := 3))

/-! #### Shift-invariant central extension obstruction for `cycleGraph 4` -/

private noncomputable def zShift (k : ℤ) (u : ℤ →₀ ℤ) : ℤ →₀ ℤ :=
  u.embDomain (Equiv.addRight k).toEmbedding

private lemma zShift_apply (k : ℤ) (u : ℤ →₀ ℤ) (m : ℤ) : zShift k u m = u (m - k) := by
  have h := Finsupp.embDomain_apply_self (Equiv.addRight k).toEmbedding u (m - k)
  have hmk : (Equiv.addRight k).toEmbedding (m - k) = m := sub_add_cancel m k
  rwa [hmk] at h

private lemma zShift_zero_shift (u : ℤ →₀ ℤ) : zShift 0 u = u := by
  ext m; rw [zShift_apply, sub_zero]

private lemma zShift_zero (k : ℤ) : zShift k 0 = 0 :=
  Finsupp.embDomain_zero _

private lemma zShift_add (k : ℤ) (u v : ℤ →₀ ℤ) : zShift k (u + v) = zShift k u + zShift k v := by
  ext m; simp [zShift_apply]

private lemma zShift_zShift (k₁ k₂ : ℤ) (u : ℤ →₀ ℤ) :
    zShift k₁ (zShift k₂ u) = zShift (k₁ + k₂) u := by
  ext m; rw [zShift_apply, zShift_apply, zShift_apply, sub_sub, add_comm]

private lemma zShift_single (k n a : ℤ) :
    zShift k (Finsupp.single n a) = Finsupp.single (n + k) a := by
  ext m; rw [zShift_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hiff : n = m - k ↔ n + k = m := by omega
  simp [hiff]

private lemma mem_support_zShift {k : ℤ} {u : ℤ →₀ ℤ} {m : ℤ} (hm : m ∈ (zShift k u).support) :
    ∃ n ∈ u.support, m = n + k := by
  rw [Finsupp.mem_support_iff, zShift_apply] at hm
  exact ⟨m - k, Finsupp.mem_support_iff.mpr hm, by omega⟩

private def zPairing (f : ℤ → ℤ) (u v : ℤ →₀ ℤ) : ℤ :=
  u.sum fun n a ↦ v.sum fun m b ↦ f (n - m) * a * b

private lemma zPairing_zero_left (f : ℤ → ℤ) (v : ℤ →₀ ℤ) : zPairing f 0 v = 0 := by
  simp [zPairing]

private lemma zPairing_zero_right (f : ℤ → ℤ) (u : ℤ →₀ ℤ) : zPairing f u 0 = 0 := by
  simp [zPairing]

private lemma zPairing_add_left (f : ℤ → ℤ) (u₁ u₂ v : ℤ →₀ ℤ) :
    zPairing f (u₁ + u₂) v = zPairing f u₁ v + zPairing f u₂ v := by
  unfold zPairing
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
    rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ ↦ by ring)]

private lemma zPairing_add_right (f : ℤ → ℤ) (u v₁ v₂ : ℤ →₀ ℤ) :
    zPairing f u (v₁ + v₂) = zPairing f u v₁ + zPairing f u v₂ := by
  unfold zPairing; rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun _ _ ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

private lemma zPairing_neg_left (f : ℤ → ℤ) (u v : ℤ →₀ ℤ) :
    zPairing f (-u) v = -zPairing f u v :=
  eq_neg_of_add_eq_zero_left (by rw [← zPairing_add_left, neg_add_cancel, zPairing_zero_left])

private lemma zPairing_zShift (f : ℤ → ℤ) (k : ℤ) (u v : ℤ →₀ ℤ) :
    zPairing f (zShift k u) (zShift k v) = zPairing f u v := by
  unfold zPairing zShift
  rw [Finsupp.sum_embDomain]
  refine Finsupp.sum_congr fun n _ ↦ ?_
  rw [Finsupp.sum_embDomain]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  change f ((n + k) - (m + k)) * u n * v m = f (n - m) * u n * v m
  rw [add_sub_add_right_eq_sub]

private lemma zPairing_single_single (f : ℤ → ℤ) (n m a b : ℤ) :
    zPairing f (Finsupp.single n a) (Finsupp.single m b) = f (n - m) * a * b := by
  unfold zPairing
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private structure ShiftHeisenberg (f : ℤ → ℤ) where
  k : ℤ
  c : ℤ
  u : ℤ →₀ ℤ
  v : ℤ →₀ ℤ

private lemma ShiftHeisenberg.ext {f : ℤ → ℤ} {x y : ShiftHeisenberg f}
    (hk : x.k = y.k) (hc : x.c = y.c) (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; simp_all

private noncomputable instance instGroupShiftHeisenberg (f : ℤ → ℤ) :
    Group (ShiftHeisenberg f) where
  one := ⟨0, 0, 0, 0⟩
  mul x y := ⟨x.k + y.k, x.c + y.c + zPairing f x.u (zShift x.k y.v),
    x.u + zShift x.k y.u, x.v + zShift x.k y.v⟩
  inv x := ⟨-x.k, -x.c + zPairing f x.u x.v, -(zShift (-x.k) x.u), -(zShift (-x.k) x.v)⟩
  mul_assoc x y z := ShiftHeisenberg.ext (add_assoc x.k y.k z.k)
    (by change (x.c + y.c + zPairing f x.u (zShift x.k y.v)) + z.c +
          zPairing f (x.u + zShift x.k y.u) (zShift (x.k + y.k) z.v) =
        x.c + (y.c + z.c + zPairing f y.u (zShift y.k z.v)) +
          zPairing f x.u (zShift x.k (y.v + zShift y.k z.v))
        rw [zShift_add, zPairing_add_left, zPairing_add_right, ← zShift_zShift, zPairing_zShift]
        ring)
    (by change x.u + zShift x.k y.u + zShift (x.k + y.k) z.u =
          x.u + zShift x.k (y.u + zShift y.k z.u)
        rw [zShift_add, zShift_zShift, add_assoc])
    (by change x.v + zShift x.k y.v + zShift (x.k + y.k) z.v =
          x.v + zShift x.k (y.v + zShift y.k z.v)
        rw [zShift_add, zShift_zShift, add_assoc])
  one_mul x := ShiftHeisenberg.ext (zero_add x.k)
    (by change 0 + x.c + zPairing f 0 (zShift 0 x.v) = x.c; rw [zPairing_zero_left]; omega)
    (by change 0 + zShift 0 x.u = x.u; rw [zero_add, zShift_zero_shift])
    (by change 0 + zShift 0 x.v = x.v; rw [zero_add, zShift_zero_shift])
  mul_one x := ShiftHeisenberg.ext (add_zero x.k)
    (by change x.c + 0 + zPairing f x.u (zShift x.k 0) = x.c
        rw [zShift_zero, zPairing_zero_right]; omega)
    (by change x.u + zShift x.k 0 = x.u; rw [zShift_zero, add_zero])
    (by change x.v + zShift x.k 0 = x.v; rw [zShift_zero, add_zero])
  inv_mul_cancel x := ShiftHeisenberg.ext (neg_add_cancel x.k)
    (by change (-x.c + zPairing f x.u x.v) + x.c +
          zPairing f (-(zShift (-x.k) x.u)) (zShift (-x.k) x.v) = 0
        rw [zPairing_neg_left, zPairing_zShift]; ring)
    (neg_add_cancel _) (neg_add_cancel _)

private lemma ShiftHeisenberg.one_k (f : ℤ → ℤ) : (1 : ShiftHeisenberg f).k = 0 := rfl

private lemma ShiftHeisenberg.one_u (f : ℤ → ℤ) : (1 : ShiftHeisenberg f).u = 0 := rfl

private lemma ShiftHeisenberg.one_v (f : ℤ → ℤ) : (1 : ShiftHeisenberg f).v = 0 := rfl

private lemma ShiftHeisenberg.mul_k {f : ℤ → ℤ} (x y : ShiftHeisenberg f) :
    (x * y).k = x.k + y.k := rfl

private lemma ShiftHeisenberg.mul_c {f : ℤ → ℤ} (x y : ShiftHeisenberg f) :
    (x * y).c = x.c + y.c + zPairing f x.u (zShift x.k y.v) := rfl

private lemma ShiftHeisenberg.mul_u {f : ℤ → ℤ} (x y : ShiftHeisenberg f) :
    (x * y).u = x.u + zShift x.k y.u := rfl

private lemma ShiftHeisenberg.mul_v {f : ℤ → ℤ} (x y : ShiftHeisenberg f) :
    (x * y).v = x.v + zShift x.k y.v := rfl

private lemma ShiftHeisenberg.inv_k {f : ℤ → ℤ} (x : ShiftHeisenberg f) : x⁻¹.k = -x.k := rfl

private lemma ShiftHeisenberg.inv_c {f : ℤ → ℤ} (x : ShiftHeisenberg f) :
    x⁻¹.c = -x.c + zPairing f x.u x.v := rfl

private lemma ShiftHeisenberg.inv_u {f : ℤ → ℤ} (x : ShiftHeisenberg f) :
    x⁻¹.u = -(zShift (-x.k) x.u) := rfl

private lemma ShiftHeisenberg.inv_v {f : ℤ → ℤ} (x : ShiftHeisenberg f) :
    x⁻¹.v = -(zShift (-x.k) x.v) := rfl

private structure Lamplighter where
  k : ℤ
  u : ℤ →₀ ℤ

private lemma Lamplighter.ext {x y : Lamplighter} (hk : x.k = y.k) (hu : x.u = y.u) : x = y := by
  cases x; cases y; simp_all

private noncomputable instance instGroupLamplighter : Group Lamplighter where
  one := ⟨0, 0⟩
  mul x y := ⟨x.k + y.k, x.u + zShift x.k y.u⟩
  inv x := ⟨-x.k, -(zShift (-x.k) x.u)⟩
  mul_assoc x y z := Lamplighter.ext (add_assoc x.k y.k z.k)
    (by change x.u + zShift x.k y.u + zShift (x.k + y.k) z.u =
          x.u + zShift x.k (y.u + zShift y.k z.u)
        rw [zShift_add, zShift_zShift, add_assoc])
  one_mul x := Lamplighter.ext (zero_add x.k)
    (by change 0 + zShift 0 x.u = x.u; rw [zero_add, zShift_zero_shift])
  mul_one x := Lamplighter.ext (add_zero x.k)
    (by change x.u + zShift x.k 0 = x.u; rw [zShift_zero, add_zero])
  inv_mul_cancel x := Lamplighter.ext (neg_add_cancel x.k) (neg_add_cancel _)

private noncomputable def shiftHeisenbergProj (f : ℤ → ℤ) :
    ShiftHeisenberg f →* Lamplighter × Lamplighter where
  toFun x := (⟨x.k, x.u⟩, ⟨x.k, x.v⟩)
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def cycleFourSurjGen :
    Fin 3 → bestvinaBradySubgroup (SimpleGraph.cycleGraph 4)
  | 0 => ⟨edgeElem (SimpleGraph.cycleGraph 4) 1 0, edgeElem_mem_bestvinaBradySubgroup _ 1 0⟩
  | 1 => ⟨edgeElem (SimpleGraph.cycleGraph 4) 2 0, edgeElem_mem_bestvinaBradySubgroup _ 2 0⟩
  | 2 => ⟨edgeElem (SimpleGraph.cycleGraph 4) 3 1, edgeElem_mem_bestvinaBradySubgroup _ 3 1⟩

private noncomputable def cycleFourSurj :
    FreeGroup (Fin 3) →* bestvinaBradySubgroup (SimpleGraph.cycleGraph 4) :=
  FreeGroup.lift cycleFourSurjGen

private lemma cycleFourSurj_surjective : Function.Surjective cycleFourSurj := by
  let e := dicksLearyCycleEquiv (SimpleGraph.connected_cycleGraph_add_one (n := 3)) (0 : Fin 4)
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  have hgen : Set.range (fun v : Fin 4 ↦ e (PresentedGroup.of v)) ⊆ cycleFourSurj.range := by
    rintro _ ⟨v, rfl⟩
    fin_cases v
    · exact ⟨1, Subtype.ext (by simp [e])⟩
    · exact ⟨FreeGroup.of 0, by simp [cycleFourSurj, cycleFourSurjGen, e]⟩
    · exact ⟨FreeGroup.of 1, by simp [cycleFourSurj, cycleFourSurjGen, e]⟩
    · refine ⟨FreeGroup.of 2 * FreeGroup.of 0, Subtype.ext ?_⟩
      simp [cycleFourSurj, cycleFourSurjGen, e, edgeElem_mul_edgeElem]
  have hcl : Subgroup.closure (Set.range (fun v : Fin 4 ↦ e (PresentedGroup.of v))) ≤
      cycleFourSurj.range := (Subgroup.closure_le _).mpr hgen
  have htop : Subgroup.closure (Set.range (fun v : Fin 4 ↦ e (PresentedGroup.of v))) = ⊤ := by
    have himg : Set.range (fun v : Fin 4 ↦ e (PresentedGroup.of v)) =
        e.toMonoidHom '' Set.range (PresentedGroup.of : Fin 4 → _) := by ext x; simp
    have hsurj : Function.Surjective e.toMonoidHom := e.surjective
    rw [himg, ← MonoidHom.map_closure e.toMonoidHom, PresentedGroup.closure_range_of,
      Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurj]
  exact htop ▸ hcl

private def cycleFourCommWord (D : ℤ) : FreeGroup (Fin 3) :=
  let u := FreeGroup.of (0 : Fin 3) ^ D * FreeGroup.of 1 * (FreeGroup.of 0 ^ D)⁻¹
  u * FreeGroup.of 2 * u⁻¹ * (FreeGroup.of 2)⁻¹

private lemma cycleFourCommWord_mem_ker (D : ℤ) : cycleFourCommWord D ∈ cycleFourSurj.ker := by
  rw [MonoidHom.mem_ker]; apply Subtype.ext
  let Γ := SimpleGraph.cycleGraph 4
  let a0 := Γ.raagGen 0; let a1 := Γ.raagGen 1; let a2 := Γ.raagGen 2; let a3 := Γ.raagGen 3
  have hc01 : Commute a0 a1 := Γ.commute_raagGen_of_adj (by decide)
  have hc12 : Commute a1 a2 := Γ.commute_raagGen_of_adj (by decide)
  have hc23 : Commute a2 a3 := Γ.commute_raagGen_of_adj (by decide)
  have hc30 : Commute a3 a0 := Γ.commute_raagGen_of_adj (by decide)
  have hX : (a1 * a0⁻¹) ^ D = a1 ^ D * a0 ^ (-D) := by
    rw [(hc01.symm.inv_right).mul_zpow, inv_zpow, zpow_neg]
  have hconj : (a1 * a0⁻¹) ^ D * (a2 * a0⁻¹) * ((a1 * a0⁻¹) ^ D)⁻¹ =
      a0 ^ (-D) * (a2 * a0⁻¹) * (a0 ^ (-D))⁻¹ := by
    rw [hX, mul_inv_rev]
    have hc1 : Commute (a1 ^ D) (a0 ^ (-D) * (a2 * a0⁻¹) * (a0 ^ (-D))⁻¹) :=
      (((hc01.symm.zpow_right (-D)).mul_right
        (hc12.mul_right hc01.symm.inv_right)).mul_right
          (hc01.symm.zpow_right (-D)).inv_right).zpow_left D
    calc
      a1 ^ D * a0 ^ (-D) * (a2 * a0⁻¹) * ((a0 ^ (-D))⁻¹ * (a1 ^ D)⁻¹)
        = a1 ^ D * (a0 ^ (-D) * (a2 * a0⁻¹) * (a0 ^ (-D))⁻¹) * (a1 ^ D)⁻¹ := by group
      _ = (a0 ^ (-D) * (a2 * a0⁻¹) * (a0 ^ (-D))⁻¹) * a1 ^ D * (a1 ^ D)⁻¹ := by rw [hc1.eq]
      _ = _ := by group
  have hcommZ : Commute (a0 ^ (-D) * (a2 * a0⁻¹) * (a0 ^ (-D))⁻¹) (a3 * a1⁻¹) := by
    have h0 : Commute a0 (a3 * a1⁻¹) := hc30.symm.mul_right hc01.inv_right
    have h2 : Commute a2 (a3 * a1⁻¹) := hc23.mul_right hc12.symm.inv_right
    exact (((h0.zpow_left (-D)).mul_left (h2.mul_left h0.inv_left)).mul_left
      (h0.zpow_left (-D)).inv_left)
  have hsub : (cycleFourSurj (cycleFourCommWord D) : Γ.RightAngledArtinGroup) =
      ((a1 * a0⁻¹) ^ D * (a2 * a0⁻¹) * ((a1 * a0⁻¹) ^ D)⁻¹) * (a3 * a1⁻¹) *
        ((a1 * a0⁻¹) ^ D * (a2 * a0⁻¹) * ((a1 * a0⁻¹) ^ D)⁻¹)⁻¹ * (a3 * a1⁻¹)⁻¹ := by
    simp [cycleFourCommWord, cycleFourSurj, cycleFourSurjGen, edgeElem_def, a0, a1, a2, a3, Γ]
  rw [hsub, hconj, hcommZ.eq, Subgroup.coe_one]; group

private noncomputable def cycleFourLampGen : Fin 4 → Lamplighter × Lamplighter
  | 0 => (⟨-1, 0⟩, 1)
  | 1 => (1, ⟨1, 0⟩)
  | 2 => (⟨-1, Finsupp.single 0 1⟩, 1)
  | 3 => (1, ⟨1, Finsupp.single 0 1⟩)

private lemma cycleFourLampGen_comm {u v : Fin 4} (h : (SimpleGraph.cycleGraph 4).Adj u v) :
    Commute (cycleFourLampGen u) (cycleFourLampGen v) := by
  fin_cases u <;> fin_cases v
  all_goals first
    | (exfalso; revert h; decide)
    | (rw [commute_iff_eq]; apply Prod.ext <;> simp [cycleFourLampGen])

private noncomputable def cycleFourToLamplighterProd :
    (SimpleGraph.cycleGraph 4).RightAngledArtinGroup →* Lamplighter × Lamplighter :=
  (SimpleGraph.cycleGraph 4).raagLift cycleFourLampGen cycleFourLampGen_comm

private lemma cycleFourToLamplighterProd_raagGen (v : Fin 4) :
    cycleFourToLamplighterProd ((SimpleGraph.cycleGraph 4).raagGen v) = cycleFourLampGen v :=
  (SimpleGraph.cycleGraph 4).raagLift_raagGen cycleFourLampGen cycleFourLampGen_comm v

private noncomputable def shiftHeisenbergGen (f : ℤ → ℤ) : Fin 3 → ShiftHeisenberg f
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 0, Finsupp.single 0 1, 0⟩
  | 2 => ⟨0, 0, 0, Finsupp.single 0 1⟩

private noncomputable def shiftHeisenbergEval (f : ℤ → ℤ) :
    FreeGroup (Fin 3) →* ShiftHeisenberg f :=
  FreeGroup.lift (shiftHeisenbergGen f)

private lemma proj_comp_shiftHeisenbergEval (f : ℤ → ℤ) :
    (shiftHeisenbergProj f).comp (shiftHeisenbergEval f) =
      (cycleFourToLamplighterProd.comp (bestvinaBradySubgroup _).subtype).comp cycleFourSurj := by
  apply FreeGroup.ext_hom; intro i
  fin_cases i <;>
    simp only [MonoidHom.comp_apply, shiftHeisenbergEval, FreeGroup.lift_apply_of,
      cycleFourSurj, Subgroup.coe_subtype]
  · change (⟨1, 0⟩, ⟨1, 0⟩) = cycleFourToLamplighterProd (edgeElem (SimpleGraph.cycleGraph 4) 1 0)
    rw [edgeElem_def, map_mul, map_inv, cycleFourToLamplighterProd_raagGen,
      cycleFourToLamplighterProd_raagGen]
    exact Prod.ext
      (Lamplighter.ext (by change 1 = 0 + -(-1); omega)
        (by change 0 = 0 + zShift 0 (-(zShift (-(-1)) 0)); simp [zShift_zero]))
      (Lamplighter.ext (by change 1 = 1 + -0; omega)
        (by change 0 = 0 + zShift 1 (-(zShift (-0) 0)); simp [zShift_zero]))
  · change (⟨0, Finsupp.single 0 1⟩, ⟨0, 0⟩) =
      cycleFourToLamplighterProd (edgeElem (SimpleGraph.cycleGraph 4) 2 0)
    rw [edgeElem_def, map_mul, map_inv, cycleFourToLamplighterProd_raagGen,
      cycleFourToLamplighterProd_raagGen]
    exact Prod.ext
      (Lamplighter.ext (by change 0 = -1 + -(-1); omega)
        (by change Finsupp.single 0 1 = Finsupp.single 0 1 + zShift (-1) (-(zShift (-(-1)) 0))
            simp [zShift_zero]))
      (Lamplighter.ext (by change 0 = 0 + -0; omega)
        (by change 0 = 0 + zShift 0 (-(zShift (-0) 0)); simp [zShift_zero]))
  · change (⟨0, 0⟩, ⟨0, Finsupp.single 0 1⟩) =
      cycleFourToLamplighterProd (edgeElem (SimpleGraph.cycleGraph 4) 3 1)
    rw [edgeElem_def, map_mul, map_inv, cycleFourToLamplighterProd_raagGen,
      cycleFourToLamplighterProd_raagGen]
    exact Prod.ext
      (Lamplighter.ext (by change 0 = 0 + -0; omega)
        (by change 0 = 0 + zShift 0 (-(zShift (-0) 0)); simp [zShift_zero]))
      (Lamplighter.ext (by change 0 = 1 + -1; omega)
        (by change Finsupp.single 0 1 = Finsupp.single 0 1 + zShift 1 (-(zShift (-1) 0))
            simp [zShift_zero]))

private lemma shiftHeisenbergGen_zero_zpow (f : ℤ → ℤ) (D : ℤ) :
    shiftHeisenbergGen f 0 ^ D = ⟨D, 0, 0, 0⟩ := by
  induction D using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [zpow_add_one, ih]
    exact ShiftHeisenberg.ext rfl
      (by rw [ShiftHeisenberg.mul_c]; simp [shiftHeisenbergGen, zPairing_zero_left])
      (by rw [ShiftHeisenberg.mul_u]; simp [shiftHeisenbergGen, zShift_zero])
      (by rw [ShiftHeisenberg.mul_v]; simp [shiftHeisenbergGen, zShift_zero])
  | pred m ih =>
    rw [zpow_sub_one, ih]
    exact ShiftHeisenberg.ext
      (by rw [ShiftHeisenberg.mul_k, ShiftHeisenberg.inv_k]; simp [shiftHeisenbergGen,
        sub_eq_add_neg])
      (by rw [ShiftHeisenberg.mul_c, ShiftHeisenberg.inv_c, ShiftHeisenberg.inv_v]
          simp [shiftHeisenbergGen, zShift_zero, zPairing_zero_left])
      (by rw [ShiftHeisenberg.mul_u, ShiftHeisenberg.inv_u]; simp [shiftHeisenbergGen, zShift_zero])
      (by rw [ShiftHeisenberg.mul_v, ShiftHeisenberg.inv_v]; simp [shiftHeisenbergGen, zShift_zero])

private lemma shiftHeisenbergEval_commWord_c (f : ℤ → ℤ) (D : ℤ) :
    (shiftHeisenbergEval f (cycleFourCommWord D)).c = f D := by
  have hU : shiftHeisenbergGen f 0 ^ D * shiftHeisenbergGen f 1 * (shiftHeisenbergGen f 0 ^ D)⁻¹ =
      ⟨0, 0, Finsupp.single D 1, 0⟩ := by
    rw [shiftHeisenbergGen_zero_zpow]
    exact ShiftHeisenberg.ext
      (by simp [ShiftHeisenberg.mul_k, ShiftHeisenberg.inv_k, shiftHeisenbergGen])
      (by simp [ShiftHeisenberg.mul_c, ShiftHeisenberg.mul_u, ShiftHeisenberg.mul_k,
        ShiftHeisenberg.inv_c, ShiftHeisenberg.inv_v, shiftHeisenbergGen, zShift_zero,
        zPairing_zero_right])
      (by simp [ShiftHeisenberg.mul_u, ShiftHeisenberg.mul_k, ShiftHeisenberg.inv_u,
        shiftHeisenbergGen, zShift_zero, zShift_single])
      (by simp [ShiftHeisenberg.mul_v, ShiftHeisenberg.mul_k, ShiftHeisenberg.inv_v,
        shiftHeisenbergGen, zShift_zero])
  have hUV :
      (⟨0, 0, Finsupp.single D 1, 0⟩ : ShiftHeisenberg f) * shiftHeisenbergGen f 2 *
        (⟨0, 0, Finsupp.single D 1, 0⟩ : ShiftHeisenberg f)⁻¹ * (shiftHeisenbergGen f 2)⁻¹ =
      ⟨0, f D, 0, 0⟩ :=
    ShiftHeisenberg.ext
      (by simp [ShiftHeisenberg.mul_k, ShiftHeisenberg.inv_k, shiftHeisenbergGen])
      (by simp [ShiftHeisenberg.mul_c, ShiftHeisenberg.mul_u, ShiftHeisenberg.mul_k,
        ShiftHeisenberg.inv_c, ShiftHeisenberg.inv_u, ShiftHeisenberg.inv_v, ShiftHeisenberg.inv_k,
        shiftHeisenbergGen, zShift_zero, zShift_zero_shift, zPairing_zero_left,
        zPairing_zero_right, zPairing_single_single])
      (by simp [ShiftHeisenberg.mul_u, ShiftHeisenberg.mul_k, ShiftHeisenberg.inv_u,
        ShiftHeisenberg.inv_k, shiftHeisenbergGen, zShift_zero, zShift_zero_shift])
      (by simp [ShiftHeisenberg.mul_v, ShiftHeisenberg.mul_k, ShiftHeisenberg.inv_v,
        ShiftHeisenberg.inv_k, shiftHeisenbergGen, zShift_zero, zShift_zero_shift])
  have hev : shiftHeisenbergEval f (cycleFourCommWord D) = ⟨0, f D, 0, 0⟩ := by
    simp only [cycleFourCommWord, shiftHeisenbergEval, map_mul, map_inv, map_zpow,
      FreeGroup.lift_apply_of]
    rw [hU, hUV]
  rw [hev]

private lemma shiftHeisenberg_step_bounds (f : ℤ → ℤ) (L : ℕ)
    (hf : ∀ d : ℤ, |d| ≤ L → f d = 0)
    {g y : ShiftHeisenberg f} {M : ℕ} (hML : M + 1 ≤ L)
    (hgk : |g.k| ≤ 1) (hgu : ∀ n ∈ g.u.support, n = 0) (hgv : ∀ m ∈ g.v.support, m = 0)
    (hgc : g.c = 0)
    (hyk : |y.k| ≤ M) (hyu : ∀ n ∈ y.u.support, |n| ≤ M) (hyv : ∀ m ∈ y.v.support, |m| ≤ M)
    (hyc : y.c = 0) :
    |(g * y).k| ≤ (M + 1 : ℕ) ∧
      (∀ n ∈ (g * y).u.support, |n| ≤ (M + 1 : ℕ)) ∧
      (∀ m ∈ (g * y).v.support, |m| ≤ (M + 1 : ℕ)) ∧
      (g * y).c = 0 := by
  have hsh : ∀ {w : ℤ →₀ ℤ}, (∀ n ∈ w.support, |n| ≤ M) →
      ∀ n ∈ (zShift g.k w).support, |n| ≤ (M + 1 : ℕ) := fun hw n hn ↦ by
    obtain ⟨m, hm, rfl⟩ := mem_support_zShift hn
    have h1 := hw m hm; have h2 := abs_add_le m g.k; push_cast; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ShiftHeisenberg.mul_k]; have h1 := abs_add_le g.k y.k; push_cast; omega
  · intro n hn; rw [ShiftHeisenberg.mul_u] at hn
    rcases Finset.mem_union.mp (Finsupp.support_add hn) with h1 | h2
    · rw [hgu n h1, abs_zero]; positivity
    · exact hsh hyu n h2
  · intro m hm; rw [ShiftHeisenberg.mul_v] at hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
    · rw [hgv m h1, abs_zero]; positivity
    · exact hsh hyv m h2
  · rw [ShiftHeisenberg.mul_c, hgc, hyc, zero_add, zero_add, zPairing]
    refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ ?_
    have hn0 : n = 0 := hgu n hn
    have hm_le : |m| ≤ (M + 1 : ℕ) := hsh hyv m hm
    have hfd : f (n - m) = 0 := hf (n - m) (by rw [hn0, zero_sub, abs_neg]; omega)
    simp [hfd]

private lemma shiftHeisenbergGen_letter_bounds (f : ℤ → ℤ) (i : Fin 3) (b : Bool) :
    let g := cond b (shiftHeisenbergGen f i) (shiftHeisenbergGen f i)⁻¹
    |g.k| ≤ 1 ∧ (∀ n ∈ g.u.support, n = 0) ∧ (∀ m ∈ g.v.support, m = 0) ∧ g.c = 0 := by
  have hsingle0 : ∀ n ∈ (Finsupp.single (0 : ℤ) (1 : ℤ)).support, n = 0 := fun n hn ↦
    Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
  have hneg0 : ∀ n ∈ (-(Finsupp.single (0 : ℤ) (1 : ℤ))).support, n = 0 := fun n hn ↦ by
    rw [Finsupp.support_neg] at hn; exact hsingle0 n hn
  fin_cases i <;> cases b
  · exact ⟨by simp [ShiftHeisenberg.inv_k, shiftHeisenbergGen],
      fun _ h ↦ by simp [ShiftHeisenberg.inv_u, shiftHeisenbergGen, zShift_zero] at h,
      fun _ h ↦ by simp [ShiftHeisenberg.inv_v, shiftHeisenbergGen, zShift_zero] at h,
      by simp [ShiftHeisenberg.inv_c, shiftHeisenbergGen, zPairing_zero_left]⟩
  · exact ⟨by simp [shiftHeisenbergGen], fun _ h ↦ by simp [shiftHeisenbergGen] at h,
      fun _ h ↦ by simp [shiftHeisenbergGen] at h, rfl⟩
  · exact ⟨by simp [ShiftHeisenberg.inv_k, shiftHeisenbergGen],
      fun n h ↦ hneg0 n (by simpa [ShiftHeisenberg.inv_u, ShiftHeisenberg.inv_k,
        shiftHeisenbergGen, zShift_zero_shift] using h),
      fun _ h ↦ by simp [ShiftHeisenberg.inv_v, shiftHeisenbergGen, zShift_zero] at h,
      by simp [ShiftHeisenberg.inv_c, shiftHeisenbergGen, zPairing_zero_right]⟩
  · exact ⟨by simp [shiftHeisenbergGen], fun n h ↦ hsingle0 n h,
      fun _ h ↦ by simp [shiftHeisenbergGen] at h, rfl⟩
  · exact ⟨by simp [ShiftHeisenberg.inv_k, shiftHeisenbergGen],
      fun _ h ↦ by simp [ShiftHeisenberg.inv_u, shiftHeisenbergGen, zShift_zero] at h,
      fun m h ↦ hneg0 m (by simpa [ShiftHeisenberg.inv_v, ShiftHeisenberg.inv_k,
        shiftHeisenbergGen, zShift_zero_shift] using h),
      by simp [ShiftHeisenberg.inv_c, shiftHeisenbergGen, zPairing_zero_left]⟩
  · exact ⟨by simp [shiftHeisenbergGen], fun _ h ↦ by simp [shiftHeisenbergGen] at h,
      fun m h ↦ hsingle0 m h, rfl⟩

private lemma shiftHeisenbergEval_list_bounds (f : ℤ → ℤ) (L : ℕ)
    (hf : ∀ d : ℤ, |d| ≤ L → f d = 0) :
    ∀ (l : List (Fin 3 × Bool)), l.length ≤ L →
      let x := shiftHeisenbergEval f (FreeGroup.mk l)
      |x.k| ≤ l.length ∧
        (∀ n ∈ x.u.support, |n| ≤ l.length) ∧
        (∀ m ∈ x.v.support, |m| ≤ l.length) ∧
        x.c = 0 := by
  intro l; induction l with
  | nil =>
    intro _
    refine ⟨?_, fun _ h ↦ ?_, fun _ h ↦ ?_, rfl⟩
    · change |(1 : ShiftHeisenberg f).k| ≤ 0; rw [ShiftHeisenberg.one_k]; simp
    · change _ ∈ (1 : ShiftHeisenberg f).u.support at h; rw [ShiftHeisenberg.one_u] at h; simp at h
    · change _ ∈ (1 : ShiftHeisenberg f).v.support at h; rw [ShiftHeisenberg.one_v] at h; simp at h
  | cons p tl ih =>
    intro hlen
    have htl_len : tl.length ≤ L := by simp only [List.length_cons] at hlen; omega
    obtain ⟨hyk, hyu, hyv, hyc⟩ := ih htl_len
    obtain ⟨hgk, hgu, hgv, hgc⟩ := shiftHeisenbergGen_letter_bounds f p.1 p.2
    have hcons : shiftHeisenbergEval f (FreeGroup.mk (p :: tl)) =
        (cond p.2 (shiftHeisenbergGen f p.1) (shiftHeisenbergGen f p.1)⁻¹) *
          shiftHeisenbergEval f (FreeGroup.mk tl) := by
      simp [shiftHeisenbergEval, FreeGroup.lift_mk]
    rw [hcons]
    exact shiftHeisenberg_step_bounds f L hf hlen hgk hgu hgv hgc hyk hyu hyv hyc

/-- **Stallings / Bestvina--Brady non-finite-presentability theorem**: the Bestvina--Brady
subgroup of the $4$-cycle `SimpleGraph.cycleGraph 4` is not finitely presented. -/
theorem not_isFinitelyPresented_bestvinaBradySubgroup_cycleGraph_four :
    ¬ Group.IsFinitelyPresented (bestvinaBradySubgroup (SimpleGraph.cycleGraph 4)) := by
  intro hfp; classical
  obtain ⟨S, hSfin, hSnc⟩ :=
    Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker cycleFourSurj_surjective
  let Sfin : Finset (FreeGroup (Fin 3)) := hSfin.toFinset
  let L : ℕ := Sfin.sup fun w ↦ w.toWord.length
  let D : ℤ := (L : ℤ) + 1
  let f : ℤ → ℤ := fun d ↦ if d = D then 1 else 0
  have hf : ∀ d : ℤ, |d| ≤ L → f d = 0 := fun d hd ↦ by
    have hle : d ≤ |d| := le_abs_self d
    have hne : d ≠ D := by omega
    simp [f, hne]
  have hSker : S ⊆ (shiftHeisenbergEval f).ker := by
    intro w hw; change w ∈ (shiftHeisenbergEval f).ker; rw [MonoidHom.mem_ker]
    have hw_ker : w ∈ cycleFourSurj.ker := hSnc ▸ Subgroup.subset_normalClosure hw
    have hproj := DFunLike.congr_fun (proj_comp_shiftHeisenbergEval f) w
    simp only [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw_ker, map_one] at hproj
    have hk : (shiftHeisenbergEval f w).k = 0 :=
      congrArg (fun p : Lamplighter × Lamplighter ↦ p.1.k) hproj
    have hu : (shiftHeisenbergEval f w).u = 0 :=
      congrArg (fun p : Lamplighter × Lamplighter ↦ p.1.u) hproj
    have hv : (shiftHeisenbergEval f w).v = 0 :=
      congrArg (fun p : Lamplighter × Lamplighter ↦ p.2.u) hproj
    have hlen : w.toWord.length ≤ L :=
      Finset.le_sup (f := fun w : FreeGroup (Fin 3) ↦ w.toWord.length)
        (hSfin.mem_toFinset.mpr hw)
    have hc : (shiftHeisenbergEval f w).c = 0 := by
      have h := (shiftHeisenbergEval_list_bounds f L hf w.toWord hlen).2.2.2
      rwa [FreeGroup.mk_toWord] at h
    exact ShiftHeisenberg.ext hk hc hu hv
  have hle : cycleFourSurj.ker ≤ (shiftHeisenbergEval f).ker :=
    hSnc ▸ Subgroup.normalClosure_le_normal hSker
  have h1 : shiftHeisenbergEval f (cycleFourCommWord D) = 1 :=
    MonoidHom.mem_ker.mp (hle (cycleFourCommWord_mem_ker D))
  have hc1 := congrArg ShiftHeisenberg.c h1
  rw [shiftHeisenbergEval_commWord_c] at hc1
  change (if D = D then (1 : ℤ) else 0) = 0 at hc1
  simp at hc1

/-! #### Concrete `[Nontrivial]` positive and negative witnesses -/

private lemma top_triangle_shortcut {V : Type*} {a b c : V}
    (h1 : (⊤ : SimpleGraph V).Adj a b) (h2 : (⊤ : SimpleGraph V).Adj b c)
    (hca : (⊤ : SimpleGraph V).Adj c a) (q : (⊤ : SimpleGraph V).Walk c a) :
    (SimpleGraph.Walk.cons h1 (.cons h2 q)).RelHomotopic (fun w ↦ w.IsCycle ∧ w.length ≤ 3)
      (.cons hca.symm q) := by
  let t : (⊤ : SimpleGraph V).Walk a a := .cons h1 (.cons h2 (.cons hca .nil))
  have ht_cycle : t.IsCycle ∧ t.length ≤ 3 := by
    refine ⟨SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [t]⟩,
      by simp [t]⟩
    exact SimpleGraph.Walk.IsPath.mk' (by simp [t, h2.ne, hca.ne, h1.ne.symm])
  have hback :
      (SimpleGraph.Walk.cons h1 (.cons h2 q)).RelHomotopic (fun w ↦ w.IsCycle ∧ w.length ≤ 3)
        (t.append (.cons hca.symm q)) := by
    simpa [t, SimpleGraph.Walk.append_assoc] using
      (SimpleGraph.Walk.RelHomotopic.cancel_backtrack
        (C := fun w ↦ w.IsCycle ∧ w.length ≤ 3) (.cons h1 (.cons h2 .nil)) hca q).symm
  exact hback.trans <| by
    simpa using SimpleGraph.Walk.RelHomotopic.cell
      (C := fun w ↦ w.IsCycle ∧ w.length ≤ 3) .nil ht_cycle (.cons hca.symm q)

/-- Every nonempty complete graph `⊤ : SimpleGraph V` is triangle-simply-connected. -/
theorem isRelSimplyConnected_top {V : Type*} [Nonempty V] :
    (⊤ : SimpleGraph V).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3) := by
  classical
  have hconn : (⊤ : SimpleGraph V).Connected :=
    ⟨fun u v ↦ if huv : u = v then huv ▸ ⟨.nil⟩ else ⟨.cons huv .nil⟩⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine SimpleGraph.isRelSimplyConnected_of_connected_basepoint _ _ hconn v₀ fun w ↦ ?_
  suffices h : ∀ n : ℕ, ∀ w : (⊤ : SimpleGraph V).Walk v₀ v₀,
      w.length ≤ n → w.RelHomotopic (fun c ↦ c.IsCycle ∧ c.length ≤ 3) .nil from
    h w.length w le_rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen
    cases w with
    | nil => exact .refl .nil
    | @cons _ u _ h₁ w₁ =>
      cases w₁ with
      | nil => exact (h₁ rfl).elim
      | @cons _ z _ h₂ w₂ =>
        by_cases hz : z = v₀
        · subst hz
          have hback :
              (SimpleGraph.Walk.cons h₁ (.cons h₂ w₂)).RelHomotopic
                (fun c ↦ c.IsCycle ∧ c.length ≤ 3) w₂ := by
            simpa using SimpleGraph.Walk.RelHomotopic.cancel_backtrack
              (C := fun c ↦ c.IsCycle ∧ c.length ≤ 3) .nil h₁ w₂
          exact hback.trans
            (ih w₂.length (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega) w₂ le_rfl)
        · have hzv : (⊤ : SimpleGraph V).Adj z v₀ := hz
          exact (top_triangle_shortcut h₁ h₂ hzv w₂).trans
            (ih (SimpleGraph.Walk.cons hzv.symm w₂).length
              (by simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega) _ le_rfl)

/-- For any finite nonempty vertex type `V`, the Bestvina--Brady subgroup of the complete graph
`⊤ : SimpleGraph V` is finitely presented. -/
theorem isFinitelyPresented_bestvinaBradySubgroup_top {V : Type*} [Finite V] [Nonempty V] :
    Group.IsFinitelyPresented (bestvinaBradySubgroup (⊤ : SimpleGraph V)) :=
  isFinitelyPresented_bestvinaBradySubgroup_of_isRelSimplyConnected isRelSimplyConnected_top

/-- Concrete positive finite-presentation witness on a `[Nontrivial]` graph carrier:
`bestvinaBradySubgroup (⊤ : SimpleGraph (Fin 3))` is finitely presented. -/
theorem isFinitelyPresented_bestvinaBradySubgroup_top_fin_three :
    Group.IsFinitelyPresented (bestvinaBradySubgroup (⊤ : SimpleGraph (Fin 3))) :=
  isFinitelyPresented_bestvinaBradySubgroup_top

/-- Concrete nontriviality witness: `bestvinaBradySubgroup (⊤ : SimpleGraph (Fin 3))` is
nontrivial. -/
theorem nontrivial_bestvinaBradySubgroup_top_fin_three :
    Nontrivial (bestvinaBradySubgroup (⊤ : SimpleGraph (Fin 3))) :=
  inferInstance

/-- Concrete nontriviality witness: `bestvinaBradySubgroup (SimpleGraph.cycleGraph 4)` is
nontrivial. -/
theorem nontrivial_bestvinaBradySubgroup_cycleGraph_four :
    Nontrivial (bestvinaBradySubgroup (SimpleGraph.cycleGraph 4)) :=
  inferInstance

end CycleFourAndWitnesses

end RightAngledArtinGroup

end SimpleGraph
