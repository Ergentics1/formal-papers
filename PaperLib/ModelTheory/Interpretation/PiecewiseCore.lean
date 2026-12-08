module

public import PaperLib.ModelTheory.Interpretation.CoordinateInterpretation

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Set.Finite.Range
import TauCeti.ModelTheory.Semantics

/-!
# Piecewise Multi-Dimensional Interpretations: Core Semantics and Validity

This module defines the core syntax, semantic quotients, and finite first-order validity theory
for piecewise, piece-varying-dimensional, relative, non-identity-preserving syntactic
interpretations with parameters (`FirstOrder.Language.PiecewiseInterpretation`).

## Main declarations

- `FirstOrder.Language.BoundedFormula.relabelFree`,
  `FirstOrder.Language.BoundedFormula.existsTuple`,
  `FirstOrder.Language.BoundedFormula.forallTuple`,
  `FirstOrder.Language.BoundedFormula.existsSigma`,
  `FirstOrder.Language.BoundedFormula.forallSigma`: constructive tuple and dependent-block
  quantifier combinators.
- `FirstOrder.Language.PiecewiseInterpretation`,
  `FirstOrder.Language.PiecewiseInterpretation.allPieceTuples`,
  `FirstOrder.Language.PiecewiseInterpretation.id`,
  `FirstOrder.Language.PiecewiseInterpretation.PieceTuple`,
  `FirstOrder.Language.PiecewiseInterpretation.domSet`,
  `FirstOrder.Language.PiecewiseInterpretation.EquivRel`,
  `FirstOrder.Language.PiecewiseInterpretation.InterpretedDomain`,
  `FirstOrder.Language.PiecewiseInterpretation.InterpretedQuotient`,
  `FirstOrder.Language.PiecewiseInterpretation.ValidAt`,
  `FirstOrder.Language.PiecewiseInterpretation.ValidIn`,
  `FirstOrder.Language.PiecewiseInterpretation.InterpretsAt`: piecewise multi-dimensional
  interpretations with parameters, semantic quotients, and validity predicates.
- `FirstOrder.Language.PiecewiseInterpretation.ValidAt.quotientStructure`,
  `FirstOrder.Language.PiecewiseInterpretation.ValidAt.interpretsAt_quotient`,
  `FirstOrder.Language.PiecewiseInterpretation.ValidAt.quotientIso`,
  `FirstOrder.Language.PiecewiseInterpretation.InterpretsAt.quotientStructure`,
  `FirstOrder.Language.PiecewiseInterpretation.InterpretsAt.quotientStructure_eq_validAt`,
  `FirstOrder.Language.PiecewiseInterpretation.InterpretsAt.quotientIso`,
  `FirstOrder.Language.PiecewiseInterpretation.InterpretsAt.validAt`: formula-induced quotient
  structures and first-order isomorphisms.
- `FirstOrder.Language.PiecewiseInterpretation.validityTheory`,
  `FirstOrder.Language.PiecewiseInterpretation.models_validityTheory_iff`,
  `FirstOrder.Language.PiecewiseInterpretation.validityTheory_finite`: first-order validity
  axiomatization.
-/

@[expose] public section

namespace FirstOrder.Language
open BoundedFormula

section TupleQuantifierCombinators

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

namespace BoundedFormula

/-- Relabels free variables of `φ : L.BoundedFormula β 0` along `g : β → α`. -/
def relabelFree {α β : Type*} (g : β → α) (φ : L.BoundedFormula β 0) : L.BoundedFormula α 0 :=
  relabelVars (Sum.inl ∘ g) φ

/-- Definitional unfolding of `BoundedFormula.relabelFree`. -/
lemma relabelFree_def {α β : Type*} (g : β → α) (φ : L.BoundedFormula β 0) :
    relabelFree g φ = relabelVars (Sum.inl ∘ g) φ := rfl

/-- Realization of `relabelFree g φ` at `(v, default)` reduces to `φ` at `(v ∘ g, default)`. -/
@[simp, grind =]
theorem realize_relabelFree {α β : Type*} (g : β → α) (φ : L.BoundedFormula β 0) (v : α → M) :
    (relabelFree g φ).Realize v default ↔ φ.Realize (v ∘ g) default := by
  rw [relabelFree_def, realize_relabelVars]; rfl

/-- Constructive existential quantification over a `Fin d`-tuple in
`L.BoundedFormula (α ⊕ Fin d) 0`. -/
def existsTuple {α : Type*} (d : ℕ) (φ : L.BoundedFormula (α ⊕ Fin d) 0) :
    L.BoundedFormula α 0 := (relabelVars _root_.id φ).exs

/-- Definitional unfolding of `BoundedFormula.existsTuple`. -/
lemma existsTuple_def {α : Type*} (d : ℕ) (φ : L.BoundedFormula (α ⊕ Fin d) 0) :
    existsTuple d φ = (relabelVars _root_.id φ).exs := rfl

/-- Realization of `existsTuple d φ` quantifies existentially over `x : Fin d → M`. -/
@[simp, grind =]
theorem realize_existsTuple_iff {α : Type*} (d : ℕ) (φ : L.BoundedFormula (α ⊕ Fin d) 0)
    (v : α → M) :
    (existsTuple d φ).Realize v default ↔ ∃ x : Fin d → M, φ.Realize (Sum.elim v x) default := by
  rw [existsTuple_def, Formula.boundedFormula_realize_eq_realize, realize_exs]
  simp [realize_relabelVars]

/-- Constructive universal quantification over a `Fin d`-tuple in
`L.BoundedFormula (α ⊕ Fin d) 0`. -/
def forallTuple {α : Type*} (d : ℕ) (φ : L.BoundedFormula (α ⊕ Fin d) 0) :
    L.BoundedFormula α 0 := (relabelVars _root_.id φ).alls

/-- Definitional unfolding of `BoundedFormula.forallTuple`. -/
lemma forallTuple_def {α : Type*} (d : ℕ) (φ : L.BoundedFormula (α ⊕ Fin d) 0) :
    forallTuple d φ = (relabelVars _root_.id φ).alls := rfl

/-- Realization of `forallTuple d φ` quantifies universally over `x : Fin d → M`. -/
@[simp, grind =]
theorem realize_forallTuple_iff {α : Type*} (d : ℕ) (φ : L.BoundedFormula (α ⊕ Fin d) 0)
    (v : α → M) :
    (forallTuple d φ).Realize v default ↔ ∀ x : Fin d → M, φ.Realize (Sum.elim v x) default := by
  rw [forallTuple_def, Formula.boundedFormula_realize_eq_realize, realize_alls]
  simp [realize_relabelVars]

/-- Total dimension of a family `ds : Fin m → ℕ`. -/
def sumFin : ∀ {m : ℕ}, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, ds => ds 0 + sumFin (Fin.tail ds)

/-- Definitional unfolding of `sumFin` at `m = 0`. -/
@[simp, grind =] lemma sumFin_zero (ds : Fin 0 → ℕ) : sumFin ds = 0 := rfl

/-- Definitional unfolding of `sumFin` at `m + 1`. -/
@[simp, grind =] lemma sumFin_succ {m : ℕ} (ds : Fin (m + 1) → ℕ) :
    sumFin ds = ds 0 + sumFin (Fin.tail ds) := rfl

/-- Constructive splitting of `(Σ i : Fin (m + 1), Fin (ds i))` into head and tail. -/
def sigmaSuccEquiv {m : ℕ} (ds : Fin (m + 1) → ℕ) :
    (Σ i : Fin (m + 1), Fin (ds i)) ≃ Fin (ds 0) ⊕ (Σ i : Fin m, Fin (ds i.succ)) where
  toFun p := Fin.cases Sum.inl (fun i' j' ↦ Sum.inr ⟨i', j'⟩) p.1 p.2
  invFun := Sum.elim (fun j₀ ↦ ⟨0, j₀⟩) (fun p ↦ ⟨p.1.succ, p.2⟩)
  left_inv p := by rcases p with ⟨i, j⟩; refine Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i j
  right_inv x := by rcases x with j₀ | ⟨i', j'⟩ <;> rfl

/-- Constructive equivalence between `Σ i : Fin m, Fin (ds i)` and `Fin (sumFin ds)`. -/
def sigmaDimEquiv : ∀ {m : ℕ} (ds : Fin m → ℕ), (Σ i : Fin m, Fin (ds i)) ≃ Fin (sumFin ds)
  | 0, _ =>
    { toFun := fun p ↦ p.1.elim0, invFun := Fin.elim0,
      left_inv := fun p ↦ p.1.elim0, right_inv := fun x ↦ x.elim0 }
  | _ + 1, ds =>
    (sigmaSuccEquiv ds).trans
      ((_root_.Equiv.sumCongr (_root_.Equiv.refl _)
        (sigmaDimEquiv (Fin.tail ds))).trans finSumFinEquiv)

/-- Constructive existential quantification over a dependent tuple family `(Σ i, Fin (ds i))`. -/
def existsSigma {α : Type*} {m : ℕ} (ds : Fin m → ℕ)
    (φ : L.BoundedFormula (α ⊕ (Σ i : Fin m, Fin (ds i))) 0) : L.BoundedFormula α 0 :=
  existsTuple (sumFin ds) (relabelFree (Sum.map _root_.id ⇑(sigmaDimEquiv ds)) φ)

/-- Definitional unfolding of `BoundedFormula.existsSigma`. -/
lemma existsSigma_def {α : Type*} {m : ℕ} (ds : Fin m → ℕ)
    (φ : L.BoundedFormula (α ⊕ (Σ i : Fin m, Fin (ds i))) 0) :
    existsSigma ds φ =
      existsTuple (sumFin ds) (relabelFree (Sum.map _root_.id ⇑(sigmaDimEquiv ds)) φ) := rfl

/-- Realization of `existsSigma ds φ` quantifies existentially over
`u : (Σ i : Fin m, Fin (ds i)) → M`. -/
@[simp, grind =]
theorem realize_existsSigma_iff {α : Type*} {m : ℕ} (ds : Fin m → ℕ)
    (φ : L.BoundedFormula (α ⊕ (Σ i : Fin m, Fin (ds i))) 0) (v : α → M) :
    (existsSigma ds φ).Realize v default ↔
      ∃ u : (Σ i : Fin m, Fin (ds i)) → M, φ.Realize (Sum.elim v u) default := by
  rw [existsSigma_def, realize_existsTuple_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x ∘ sigmaDimEquiv ds, ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨u ∘ (sigmaDimEquiv ds).symm, ?_⟩⟩
  · rw [realize_relabelFree] at hx; simpa [Sum.elim_comp_map] using hx
  · rw [realize_relabelFree]; simpa [Sum.elim_comp_map, Function.comp_assoc] using hu

/-- Constructive universal quantification over a dependent tuple family `(Σ i, Fin (ds i))`. -/
def forallSigma {α : Type*} {m : ℕ} (ds : Fin m → ℕ)
    (φ : L.BoundedFormula (α ⊕ (Σ i : Fin m, Fin (ds i))) 0) : L.BoundedFormula α 0 :=
  forallTuple (sumFin ds) (relabelFree (Sum.map _root_.id ⇑(sigmaDimEquiv ds)) φ)

/-- Definitional unfolding of `BoundedFormula.forallSigma`. -/
lemma forallSigma_def {α : Type*} {m : ℕ} (ds : Fin m → ℕ)
    (φ : L.BoundedFormula (α ⊕ (Σ i : Fin m, Fin (ds i))) 0) :
    forallSigma ds φ =
      forallTuple (sumFin ds) (relabelFree (Sum.map _root_.id ⇑(sigmaDimEquiv ds)) φ) := rfl

/-- Realization of `forallSigma ds φ` quantifies universally over
`u : (Σ i : Fin m, Fin (ds i)) → M`. -/
@[simp, grind =]
theorem realize_forallSigma_iff {α : Type*} {m : ℕ} (ds : Fin m → ℕ)
    (φ : L.BoundedFormula (α ⊕ (Σ i : Fin m, Fin (ds i))) 0) (v : α → M) :
    (forallSigma ds φ).Realize v default ↔
      ∀ u : (Σ i : Fin m, Fin (ds i)) → M, φ.Realize (Sum.elim v u) default := by
  rw [forallSigma_def, realize_forallTuple_iff]
  refine ⟨fun h u ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h (u ∘ (sigmaDimEquiv ds).symm)
    rw [realize_relabelFree] at hx; simpa [Sum.elim_comp_map, Function.comp_assoc] using hx
  · rw [realize_relabelFree]; simpa [Sum.elim_comp_map] using h (x ∘ sigmaDimEquiv ds)

end BoundedFormula

end TupleQuantifierCombinators

section PiecewiseDefinitions

universe u v u' v' w w'

variable {L : Language.{u, v}} {L' : Language.{u', v'}}
variable {M : Type w} {N : Type w'}

/-- A piecewise, piece-varying-dimensional, relative, non-identity-preserving syntactic
interpretation (`PiecewiseInterpretation L L'`) of `L'` inside `L` with parameters. -/
@[ext]
structure PiecewiseInterpretation (L : Language.{u, v}) (L' : Language.{u', v'}) where
  /-- Number of pieces in the domain partition. -/
  numPieces : ℕ
  /-- Tuple dimension assigned to each piece `p : Fin numPieces`. -/
  dim : Fin numPieces → ℕ
  /-- Number of parameter variables. -/
  paramDim : ℕ
  /-- Admissible parameter formula $\psi_{\mathrm{par}}(\bar{w})$ in `Fin paramDim`. -/
  paramFormula : L.BoundedFormula (Fin paramDim) 0
  /-- Domain formula $\psi_{\mathrm{dom}, p}(\bar{w}, \bar{x})$ for piece `p`. -/
  domFormula : ∀ p : Fin numPieces, L.BoundedFormula (Fin paramDim ⊕ Fin (dim p)) 0
  /-- Definable equality formula $\psi_{=, p, q}(\bar{w}, \bar{x}, \bar{y})$ across pieces `p`,
  `q`. -/
  eqFormula : ∀ p q : Fin numPieces,
    L.BoundedFormula (Fin paramDim ⊕ (Fin (dim p) ⊕ Fin (dim q))) 0
  /-- Function-graph formula $\psi_{f, \bar{p}, q}(\bar{w}, \bar{z}, \bar{y})$ for `f` on input
  pieces `ps` and output piece `q`. -/
  funFormula : ∀ {m : ℕ}, L'.Functions m → (ps : Fin m → Fin numPieces) →
    (q : Fin numPieces) →
    L.BoundedFormula (Fin paramDim ⊕ ((Σ i : Fin m, Fin (dim (ps i))) ⊕ Fin (dim q))) 0
  /-- Relation formula $\psi_{R, \bar{p}}(\bar{w}, \bar{z})$ for `R` on input pieces `ps`. -/
  relFormula : ∀ {m : ℕ}, L'.Relations m → (ps : Fin m → Fin numPieces) →
    L.BoundedFormula (Fin paramDim ⊕ (Σ i : Fin m, Fin (dim (ps i)))) 0

namespace PiecewiseInterpretation

/-- Computable list of all `m`-tuples of piece indices in `Fin numPieces`. -/
def allPieceTuples (numPieces : ℕ) : (m : ℕ) → List (Fin m → Fin numPieces)
  | 0 => [Fin.elim0]
  | m + 1 =>
    (List.finRange numPieces).flatMap fun p ↦
      (allPieceTuples numPieces m).map fun ps ↦ Fin.cons p ps

/-- Every `m`-tuple of piece indices belongs to `allPieceTuples numPieces m`. -/
theorem mem_allPieceTuples {numPieces m : ℕ} (ps : Fin m → Fin numPieces) :
    ps ∈ allPieceTuples numPieces m := by
  induction m with
  | zero =>
    rw [allPieceTuples, List.mem_singleton]
    exact Subsingleton.elim ps Fin.elim0
  | succ m ih =>
    rw [allPieceTuples, List.mem_flatMap]
    refine ⟨ps 0, List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail ps, ih _, ?_⟩⟩
    exact Fin.cons_self_tail ps

/-- The canonical `1`-piece, `1`-dimensional, parameter-free identity piecewise interpretation
`PiecewiseInterpretation.id L`. -/
def id (L : Language.{u, v}) : L.PiecewiseInterpretation L where
  numPieces := 1
  dim _ := 1
  paramDim := 0
  paramFormula := ⊤
  domFormula _ := ⊤
  eqFormula _ _ :=
    Term.var (Sum.inl (Sum.inr (Sum.inl 0))) =' Term.var (Sum.inl (Sum.inr (Sum.inr 0)))
  funFormula f _ _ :=
    Term.func f (fun i ↦ Term.var (Sum.inl (Sum.inr (Sum.inl ⟨i, 0⟩)))) ='
      Term.var (Sum.inl (Sum.inr (Sum.inr 0)))
  relFormula R _ :=
    Relations.boundedFormula R (fun i ↦ Term.var (Sum.inl (Sum.inr ⟨i, 0⟩)))

/-- Number of pieces of `PiecewiseInterpretation.id L` is `1`. -/
@[simp, grind =] lemma id_numPieces : (PiecewiseInterpretation.id L).numPieces = 1 := rfl

/-- Every piece of `PiecewiseInterpretation.id L` has dimension `1`. -/
@[simp, grind =] lemma id_dim (p : Fin 1) : (PiecewiseInterpretation.id L).dim p = 1 := rfl

/-- Parameter dimension of `PiecewiseInterpretation.id L` is `0`. -/
@[simp, grind =] lemma id_paramDim : (PiecewiseInterpretation.id L).paramDim = 0 := rfl

/-- Parameter formula of `PiecewiseInterpretation.id L` is `⊤`. -/
@[simp, grind =] lemma id_paramFormula : (PiecewiseInterpretation.id L).paramFormula = ⊤ := rfl

/-- Domain formula of `PiecewiseInterpretation.id L` is `⊤`. -/
@[simp, grind =] lemma id_domFormula (p : Fin 1) :
    (PiecewiseInterpretation.id L).domFormula p = ⊤ := rfl

section CarriersAndSemantics

variable (I : L.PiecewiseInterpretation L')

/-- A tagged piece tuple `(p, x)` in `M` for `I : L.PiecewiseInterpretation L'`. -/
abbrev PieceTuple (M : Type w) : Type w := Σ p : Fin I.numPieces, Fin (I.dim p) → M

/-- The interpreted domain subset $D_I(M, w)$ of `I.PieceTuple M` at parameter tuple `w`. -/
def domSet (M : Type w) [L.Structure M] (w : Fin I.paramDim → M) : Set (I.PieceTuple M) :=
  {x : I.PieceTuple M | (I.domFormula x.1).Realize (Sum.elim w x.2) default}

/-- Definitional unfolding of `I.domSet M w`. -/
lemma domSet_def (M : Type w) [L.Structure M] (w : Fin I.paramDim → M) :
    I.domSet M w = {x : I.PieceTuple M | (I.domFormula x.1).Realize (Sum.elim w x.2) default} :=
  rfl

/-- Membership `x ∈ I.domSet M w` holds iff `I.domFormula x.1` holds at `(w, x.2)`. -/
@[simp, grind =]
lemma mem_domSet_iff [L.Structure M] {w : Fin I.paramDim → M} {x : I.PieceTuple M} :
    x ∈ I.domSet M w ↔ (I.domFormula x.1).Realize (Sum.elim w x.2) default := Iff.rfl

/-- The interpreted domain subtype $D_I(M, w)$ at parameter tuple `w`. -/
abbrev InterpretedDomain (M : Type w) [L.Structure M] (w : Fin I.paramDim → M) : Type w :=
  I.domSet M w

/-- The definable binary equality relation on `I.InterpretedDomain M w` at parameter `w`. -/
def EquivRel (M : Type w) [L.Structure M] (w : Fin I.paramDim → M)
    (x y : I.InterpretedDomain M w) : Prop :=
  (I.eqFormula x.1.1 y.1.1).Realize (Sum.elim w (Sum.elim x.1.2 y.1.2)) default

/-- Characterization of `I.EquivRel M w x y`. -/
@[simp, grind =]
lemma equivRel_iff [L.Structure M] {w : Fin I.paramDim → M} (x y : I.InterpretedDomain M w) :
    I.EquivRel M w x y ↔
      (I.eqFormula x.1.1 y.1.1).Realize (Sum.elim w (Sum.elim x.1.2 y.1.2)) default := Iff.rfl

/-- The `Setoid` on `I.InterpretedDomain M w` induced by an equivalence proof for
`I.EquivRel M w`. -/
def interpretedSetoid (M : Type w) [L.Structure M] (w : Fin I.paramDim → M)
    (heq : Equivalence (I.EquivRel M w)) : Setoid (I.InterpretedDomain M w) :=
  ⟨I.EquivRel M w, heq⟩

/-- Definitional unfolding of `I.interpretedSetoid M w heq`. -/
lemma interpretedSetoid_def (M : Type w) [L.Structure M] (w : Fin I.paramDim → M)
    (heq : Equivalence (I.EquivRel M w)) :
    I.interpretedSetoid M w heq = ⟨I.EquivRel M w, heq⟩ := rfl

/-- The underlying relation of `I.interpretedSetoid M w heq` is `I.EquivRel M w`. -/
@[simp] lemma interpretedSetoid_r (M : Type w) [L.Structure M] (w : Fin I.paramDim → M)
    (heq : Equivalence (I.EquivRel M w)) :
    (I.interpretedSetoid M w heq).r = I.EquivRel M w := rfl

/-- The interpreted quotient carrier $D_I(M, w) / E_I(M, w)$ associated to `heq`. -/
abbrev InterpretedQuotient (M : Type w) [L.Structure M] (w : Fin I.paramDim → M)
    (heq : Equivalence (I.EquivRel M w)) : Type w :=
  Quotient (I.interpretedSetoid M w heq)

/-- The canonical quotient projection $D_I(M, w) \to D_I(M, w) / E_I(M, w)$. -/
def quotientMk {M : Type w} [L.Structure M] {w : Fin I.paramDim → M}
    (heq : Equivalence (I.EquivRel M w)) (x : I.InterpretedDomain M w) :
    I.InterpretedQuotient M w heq :=
  Quotient.mk (I.interpretedSetoid M w heq) x

/-- Definitional unfolding of `I.quotientMk heq x`. -/
lemma quotientMk_def {M : Type w} [L.Structure M] {w : Fin I.paramDim → M}
    (heq : Equivalence (I.EquivRel M w)) (x : I.InterpretedDomain M w) :
    I.quotientMk heq x = Quotient.mk (I.interpretedSetoid M w heq) x := rfl

/-- Two domain elements have equal quotient classes iff they satisfy `I.EquivRel M w`. -/
@[simp, grind =]
lemma quotientMk_eq_iff {M : Type w} [L.Structure M] {w : Fin I.paramDim → M}
    (heq : Equivalence (I.EquivRel M w)) {x y : I.InterpretedDomain M w} :
    I.quotientMk heq x = I.quotientMk heq y ↔ I.EquivRel M w x y := Quotient.eq

/-- Pointwise validity `I.ValidAt M w` at parameter tuple `w : Fin I.paramDim → M`: domain
nonemptiness, equivalence of `EquivRel`, function totality, functionality, function congruence,
and relation congruence. -/
def ValidAt (M : Type w) [L.Structure M] (w : Fin I.paramDim → M) : Prop :=
  (I.domSet M w).Nonempty ∧ Equivalence (I.EquivRel M w) ∧
  (∀ {m : ℕ} (f : L'.Functions m) (zs : Fin m → I.PieceTuple M), (∀ i, zs i ∈ I.domSet M w) →
    ∃ y ∈ I.domSet M w, (I.funFormula f (fun i ↦ (zs i).1) y.1).Realize
      (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default) ∧
  (∀ {m : ℕ} (f : L'.Functions m) (zs : Fin m → I.PieceTuple M), (∀ i, zs i ∈ I.domSet M w) →
    ∀ {y₁ y₂ : I.PieceTuple M}, y₁ ∈ I.domSet M w → y₂ ∈ I.domSet M w →
      (I.funFormula f (fun i ↦ (zs i).1) y₁.1).Realize
        (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y₁.2)) default →
      (I.funFormula f (fun i ↦ (zs i).1) y₂.1).Realize
        (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y₂.2)) default →
      (I.eqFormula y₁.1 y₂.1).Realize (Sum.elim w (Sum.elim y₁.2 y₂.2)) default) ∧
  (∀ {m : ℕ} (f : L'.Functions m) (zs₁ zs₂ : Fin m → I.PieceTuple M) (y₁ y₂ : I.PieceTuple M),
    (∀ i, zs₁ i ∈ I.domSet M w) → (∀ i, zs₂ i ∈ I.domSet M w) →
    y₁ ∈ I.domSet M w → y₂ ∈ I.domSet M w →
    (∀ i, (I.eqFormula (zs₁ i).1 (zs₂ i).1).Realize
      (Sum.elim w (Sum.elim (zs₁ i).2 (zs₂ i).2)) default) →
    (I.eqFormula y₁.1 y₂.1).Realize (Sum.elim w (Sum.elim y₁.2 y₂.2)) default →
    (I.funFormula f (fun i ↦ (zs₁ i).1) y₁.1).Realize
      (Sum.elim w (Sum.elim (fun a ↦ (zs₁ a.1).2 a.2) y₁.2)) default →
    (I.funFormula f (fun i ↦ (zs₂ i).1) y₂.1).Realize
      (Sum.elim w (Sum.elim (fun a ↦ (zs₂ a.1).2 a.2) y₂.2)) default) ∧
  (∀ {m : ℕ} (R : L'.Relations m) (zs₁ zs₂ : Fin m → I.PieceTuple M),
    (∀ i, zs₁ i ∈ I.domSet M w) → (∀ i, zs₂ i ∈ I.domSet M w) →
    (∀ i, (I.eqFormula (zs₁ i).1 (zs₂ i).1).Realize
      (Sum.elim w (Sum.elim (zs₁ i).2 (zs₂ i).2)) default) →
    (I.relFormula R (fun i ↦ (zs₁ i).1)).Realize
      (Sum.elim w (fun a ↦ (zs₁ a.1).2 a.2)) default →
    (I.relFormula R (fun i ↦ (zs₂ i).1)).Realize
      (Sum.elim w (fun a ↦ (zs₂ a.1).2 a.2)) default)

/-- Definitional unfolding of `I.ValidAt M w`. -/
lemma validAt_def (M : Type w) [L.Structure M] (w : Fin I.paramDim → M) :
    I.ValidAt M w = ((I.domSet M w).Nonempty ∧ Equivalence (I.EquivRel M w) ∧
      (∀ {m : ℕ} (f : L'.Functions m) (zs : Fin m → I.PieceTuple M), (∀ i, zs i ∈ I.domSet M w) →
        ∃ y ∈ I.domSet M w, (I.funFormula f (fun i ↦ (zs i).1) y.1).Realize
          (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default) ∧
      (∀ {m : ℕ} (f : L'.Functions m) (zs : Fin m → I.PieceTuple M), (∀ i, zs i ∈ I.domSet M w) →
        ∀ {y₁ y₂ : I.PieceTuple M}, y₁ ∈ I.domSet M w → y₂ ∈ I.domSet M w →
          (I.funFormula f (fun i ↦ (zs i).1) y₁.1).Realize
            (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y₁.2)) default →
          (I.funFormula f (fun i ↦ (zs i).1) y₂.1).Realize
            (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y₂.2)) default →
          (I.eqFormula y₁.1 y₂.1).Realize (Sum.elim w (Sum.elim y₁.2 y₂.2)) default) ∧
      (∀ {m : ℕ} (f : L'.Functions m) (zs₁ zs₂ : Fin m → I.PieceTuple M) (y₁ y₂ : I.PieceTuple M),
        (∀ i, zs₁ i ∈ I.domSet M w) → (∀ i, zs₂ i ∈ I.domSet M w) →
        y₁ ∈ I.domSet M w → y₂ ∈ I.domSet M w →
        (∀ i, (I.eqFormula (zs₁ i).1 (zs₂ i).1).Realize
          (Sum.elim w (Sum.elim (zs₁ i).2 (zs₂ i).2)) default) →
        (I.eqFormula y₁.1 y₂.1).Realize (Sum.elim w (Sum.elim y₁.2 y₂.2)) default →
        (I.funFormula f (fun i ↦ (zs₁ i).1) y₁.1).Realize
          (Sum.elim w (Sum.elim (fun a ↦ (zs₁ a.1).2 a.2) y₁.2)) default →
        (I.funFormula f (fun i ↦ (zs₂ i).1) y₂.1).Realize
          (Sum.elim w (Sum.elim (fun a ↦ (zs₂ a.1).2 a.2) y₂.2)) default) ∧
      (∀ {m : ℕ} (R : L'.Relations m) (zs₁ zs₂ : Fin m → I.PieceTuple M),
        (∀ i, zs₁ i ∈ I.domSet M w) → (∀ i, zs₂ i ∈ I.domSet M w) →
        (∀ i, (I.eqFormula (zs₁ i).1 (zs₂ i).1).Realize
          (Sum.elim w (Sum.elim (zs₁ i).2 (zs₂ i).2)) default) →
        (I.relFormula R (fun i ↦ (zs₁ i).1)).Realize
          (Sum.elim w (fun a ↦ (zs₁ a.1).2 a.2)) default →
        (I.relFormula R (fun i ↦ (zs₂ i).1)).Realize
          (Sum.elim w (fun a ↦ (zs₂ a.1).2 a.2)) default)) := rfl

/-- Overall validity `I.ValidIn M` requiring existence of an admissible parameter tuple and
pointwise validity at every admissible parameter tuple. -/
def ValidIn (M : Type w) [L.Structure M] : Prop :=
  (∃ w : Fin I.paramDim → M, I.paramFormula.Realize w default) ∧
  ∀ w : Fin I.paramDim → M, I.paramFormula.Realize w default → I.ValidAt M w

/-- Definitional unfolding of `I.ValidIn M`. -/
@[grind =]
lemma validIn_iff (M : Type w) [L.Structure M] :
    I.ValidIn M ↔ (∃ w : Fin I.paramDim → M, I.paramFormula.Realize w default) ∧
      ∀ w : Fin I.paramDim → M, I.paramFormula.Realize w default → I.ValidAt M w := Iff.rfl

/-- Semantic interpretation relation `I.InterpretsAt M N w π` asserting that `I` interprets `N`
inside `M` at parameter tuple `w` along `π : I.PieceTuple M → N`. -/
def InterpretsAt (M : Type w) [L.Structure M] (N : Type w') [L'.Structure N]
    (w : Fin I.paramDim → M) (π : I.PieceTuple M → N) : Prop :=
  (∀ b : N, ∃ a ∈ I.domSet M w, π a = b) ∧
  (∀ {a₁ a₂ : I.PieceTuple M}, a₁ ∈ I.domSet M w → a₂ ∈ I.domSet M w →
    ((I.eqFormula a₁.1 a₂.1).Realize (Sum.elim w (Sum.elim a₁.2 a₂.2)) default ↔
      π a₁ = π a₂)) ∧
  (∀ {m : ℕ} (f : L'.Functions m) (zs : Fin m → I.PieceTuple M) (y : I.PieceTuple M),
    (∀ i, zs i ∈ I.domSet M w) → y ∈ I.domSet M w →
      ((I.funFormula f (fun i ↦ (zs i).1) y.1).Realize
        (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default ↔
        Structure.funMap f (π ∘ zs) = π y)) ∧
  (∀ {m : ℕ} (R : L'.Relations m) (zs : Fin m → I.PieceTuple M), (∀ i, zs i ∈ I.domSet M w) →
    ((I.relFormula R (fun i ↦ (zs i).1)).Realize
      (Sum.elim w (fun a ↦ (zs a.1).2 a.2)) default ↔ Structure.RelMap R (π ∘ zs)))

/-- Unfolds `I.InterpretsAt M N w π`. -/
@[grind =]
lemma interpretsAt_iff (M : Type w) [L.Structure M] (N : Type w') [L'.Structure N]
    (w : Fin I.paramDim → M) (π : I.PieceTuple M → N) :
    I.InterpretsAt M N w π ↔
      (∀ b : N, ∃ a ∈ I.domSet M w, π a = b) ∧
      (∀ {a₁ a₂ : I.PieceTuple M}, a₁ ∈ I.domSet M w → a₂ ∈ I.domSet M w →
        ((I.eqFormula a₁.1 a₂.1).Realize (Sum.elim w (Sum.elim a₁.2 a₂.2)) default ↔
          π a₁ = π a₂)) ∧
      (∀ {m : ℕ} (f : L'.Functions m) (zs : Fin m → I.PieceTuple M) (y : I.PieceTuple M),
        (∀ i, zs i ∈ I.domSet M w) → y ∈ I.domSet M w →
          ((I.funFormula f (fun i ↦ (zs i).1) y.1).Realize
            (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default ↔
            Structure.funMap f (π ∘ zs) = π y)) ∧
      (∀ {m : ℕ} (R : L'.Relations m) (zs : Fin m → I.PieceTuple M), (∀ i, zs i ∈ I.domSet M w) →
        ((I.relFormula R (fun i ↦ (zs i).1)).Realize
          (Sum.elim w (fun a ↦ (zs a.1).2 a.2)) default ↔ Structure.RelMap R (π ∘ zs))) :=
  Iff.rfl

end CarriersAndSemantics

section ValidAtAndQuotients

variable {I : L.PiecewiseInterpretation L'} {M : Type w} [L.Structure M]

/-- Domain nonemptiness extracted from `I.ValidAt M w`. -/
theorem ValidAt.nonempty {w : Fin I.paramDim → M} (hV : I.ValidAt M w) :
    (I.domSet M w).Nonempty := hV.1

/-- Equivalence of `I.EquivRel M w` extracted from `I.ValidAt M w`. -/
theorem ValidAt.equivalence {w : Fin I.paramDim → M} (hV : I.ValidAt M w) :
    Equivalence (I.EquivRel M w) := hV.2.1

/-- Existence of an admissible parameter tuple extracted from `I.ValidIn M`. -/
theorem ValidIn.nonempty_param (hV : I.ValidIn M) :
    ∃ w : Fin I.paramDim → M, I.paramFormula.Realize w default := hV.1

/-- Pointwise validity extracted from `I.ValidIn M` at an admissible parameter tuple. -/
theorem ValidIn.validAt (hV : I.ValidIn M) {w : Fin I.paramDim → M}
    (hw : I.paramFormula.Realize w default) : I.ValidAt M w := hV.2 w hw

/-- Canonical total projection `I.PieceTuple M → I.InterpretedQuotient M w hV.equivalence`. -/
noncomputable def ValidAt.proj {w : Fin I.paramDim → M} (hV : I.ValidAt M w)
    (x : I.PieceTuple M) : I.InterpretedQuotient M w hV.equivalence := by
  classical
  exact if hx : x ∈ I.domSet M w then I.quotientMk hV.equivalence ⟨x, hx⟩
    else I.quotientMk hV.equivalence ⟨hV.nonempty.some, hV.nonempty.some_mem⟩

/-- On elements in `I.domSet M w`, `hV.proj` equals `I.quotientMk`. -/
@[simp, grind =]
theorem ValidAt.proj_of_mem {w : Fin I.paramDim → M} (hV : I.ValidAt M w)
    {x : I.PieceTuple M} (hx : x ∈ I.domSet M w) :
    hV.proj x = I.quotientMk hV.equivalence ⟨x, hx⟩ := by simp [ValidAt.proj, hx]

/-- On domain elements `x : I.InterpretedDomain M w`, `hV.proj x.1` equals `I.quotientMk`. -/
@[grind =]
theorem ValidAt.proj_coe {w : Fin I.paramDim → M} (hV : I.ValidAt M w)
    (x : I.InterpretedDomain M w) :
    hV.proj x.1 = I.quotientMk hV.equivalence x := by simp [ValidAt.proj, x.2]

/-- Induced `L'`-structure on `I.InterpretedQuotient M w hV.equivalence` from
`hV : I.ValidAt M w`. -/
@[instance_reducible]
noncomputable def ValidAt.quotientStructure {w : Fin I.paramDim → M} (hV : I.ValidAt M w) :
    L'.Structure (I.InterpretedQuotient M w hV.equivalence) where
  funMap {m} f qs := by
    classical
    have hex :=
      hV.2.2.1 f (fun i ↦ (Quotient.out (qs i)).1) (fun i ↦ (Quotient.out (qs i)).2)
    exact I.quotientMk hV.equivalence ⟨hex.choose, hex.choose_spec.1⟩
  RelMap {m} R qs :=
    (I.relFormula R (fun i ↦ (Quotient.out (qs i)).1.1)).Realize
      (Sum.elim w (fun a ↦ (Quotient.out (qs a.1)).1.2 a.2)) default

/-- Under `hV : I.ValidAt M w`, `I` interprets `hV.quotientStructure` inside `M` at `w` along
`hV.proj`. -/
theorem ValidAt.interpretsAt_quotient {w : Fin I.paramDim → M} (hV : I.ValidAt M w) :
    @InterpretsAt L L' I M _
      (I.InterpretedQuotient M w hV.equivalence) hV.quotientStructure w hV.proj := by
  let _ : L'.Structure (I.InterpretedQuotient M w hV.equivalence) := hV.quotientStructure
  refine ⟨fun b ↦ let ⟨x, hx⟩ := Quotient.exists_rep b; ⟨x.1, x.2, hx ▸ hV.proj_coe x⟩,
    fun {a₁ a₂} ha₁ ha₂ ↦ by
      rw [hV.proj_of_mem ha₁, hV.proj_of_mem ha₂, quotientMk_eq_iff]; rfl,
    fun {m} f zs y hzs hy ↦ ?_, fun {m} R zs hzs ↦ ?_⟩
  · let zs' : Fin m → I.PieceTuple M := fun i ↦ (Quotient.out (hV.proj (zs i))).1
    have hzs' : ∀ i, zs' i ∈ I.domSet M w := fun i ↦ (Quotient.out (hV.proj (zs i))).2
    have heq_zs : ∀ i, I.EquivRel M w ⟨zs' i, hzs' i⟩ ⟨zs i, hzs i⟩ := fun i ↦
      (quotientMk_eq_iff I hV.equivalence).mp <| by
        change Quotient.mk _ _ = _; rw [Quotient.out_eq, hV.proj_of_mem (hzs i)]
    have hex := hV.2.2.1 f zs' hzs'
    change _ ↔ I.quotientMk hV.equivalence ⟨hex.choose, hex.choose_spec.1⟩ = hV.proj y
    rw [hV.proj_of_mem hy, quotientMk_eq_iff]
    exact ⟨fun hfun ↦ hV.2.2.2.1 f zs' hzs' hex.choose_spec.1 hy hex.choose_spec.2
        (hV.2.2.2.2.1 f zs zs' y y hzs hzs' hy hy (fun i ↦ hV.equivalence.symm (heq_zs i))
          (hV.equivalence.refl ⟨y, hy⟩) hfun),
      fun heq ↦ hV.2.2.2.2.1 f zs' zs hex.choose y hzs' hzs hex.choose_spec.1 hy heq_zs heq
        hex.choose_spec.2⟩
  · let zs' : Fin m → I.PieceTuple M := fun i ↦ (Quotient.out (hV.proj (zs i))).1
    have hzs' : ∀ i, zs' i ∈ I.domSet M w := fun i ↦ (Quotient.out (hV.proj (zs i))).2
    have heq_zs : ∀ i, I.EquivRel M w ⟨zs i, hzs i⟩ ⟨zs' i, hzs' i⟩ := fun i ↦
      (quotientMk_eq_iff I hV.equivalence).mp <| by
        change _ = Quotient.mk _ _; rw [Quotient.out_eq, hV.proj_of_mem (hzs i)]
    exact ⟨hV.2.2.2.2.2 R zs zs' hzs hzs' heq_zs,
      hV.2.2.2.2.2 R zs' zs hzs' hzs fun i ↦ hV.equivalence.symm (heq_zs i)⟩

variable [L'.Structure N]

/-- Surjectivity of `π` on `I.domSet M w` from `I.InterpretsAt M N w π`. -/
lemma InterpretsAt.surjOn_dom {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) (b : N) : ∃ a ∈ I.domSet M w, π a = b := hI.1 b

/-- Equality-kernel equivalence on `I.domSet M w` from `I.InterpretsAt M N w π`. -/
lemma InterpretsAt.eqFormula_iff {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) {a₁ a₂ : I.PieceTuple M}
    (ha₁ : a₁ ∈ I.domSet M w) (ha₂ : a₂ ∈ I.domSet M w) :
    (I.eqFormula a₁.1 a₂.1).Realize (Sum.elim w (Sum.elim a₁.2 a₂.2)) default ↔ π a₁ = π a₂ :=
  hI.2.1 ha₁ ha₂

/-- Function-graph equivalence on `I.domSet M w` from `I.InterpretsAt M N w π`. -/
lemma InterpretsAt.funFormula_iff {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) {m : ℕ} (f : L'.Functions m) (zs : Fin m → I.PieceTuple M)
    (y : I.PieceTuple M) (hzs : ∀ i, zs i ∈ I.domSet M w) (hy : y ∈ I.domSet M w) :
    (I.funFormula f (fun i ↦ (zs i).1) y.1).Realize
        (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default ↔
      Structure.funMap f (π ∘ zs) = π y := hI.2.2.1 f zs y hzs hy

/-- Relation equivalence on `I.domSet M w` from `I.InterpretsAt M N w π`. -/
lemma InterpretsAt.relFormula_iff {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) {m : ℕ} (R : L'.Relations m) (zs : Fin m → I.PieceTuple M)
    (hzs : ∀ i, zs i ∈ I.domSet M w) :
    (I.relFormula R (fun i ↦ (zs i).1)).Realize (Sum.elim w (fun a ↦ (zs a.1).2 a.2)) default ↔
      Structure.RelMap R (π ∘ zs) := hI.2.2.2 R zs hzs

/-- Under `hI : I.InterpretsAt M N w π`, `I.EquivRel M w x y` holds iff `π x.1 = π y.1`. -/
lemma InterpretsAt.equivRel_iff {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) (x y : I.InterpretedDomain M w) :
    I.EquivRel M w x y ↔ π x.1 = π y.1 := hI.eqFormula_iff x.2 y.2

/-- Under `hI : I.InterpretsAt M N w π`, `I.EquivRel M w` is an equivalence relation. -/
theorem InterpretsAt.equivalence_equivRel {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) : Equivalence (I.EquivRel M w) where
  refl x := (hI.equivRel_iff x x).mpr rfl
  symm {x y} h := (hI.equivRel_iff y x).mpr ((hI.equivRel_iff x y).mp h).symm
  trans {x y z} hxy hyz :=
    (hI.equivRel_iff x z).mpr (((hI.equivRel_iff x y).mp hxy).trans ((hI.equivRel_iff y z).mp hyz))

/-- Under `hI : I.InterpretsAt M N w π`, quotient classes agree iff `π` values agree. -/
lemma InterpretsAt.quotientMk_eq_iff {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) (x y : I.InterpretedDomain M w) :
    I.quotientMk hI.equivalence_equivRel x = I.quotientMk hI.equivalence_equivRel y ↔
      π x.1 = π y.1 := Quotient.eq.trans (hI.equivRel_iff x y)

/-- Canonical bijection between `I.InterpretedQuotient M w hI.equivalence_equivRel` and `N`. -/
noncomputable def InterpretsAt.quotientEquiv {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) : I.InterpretedQuotient M w hI.equivalence_equivRel ≃ N :=
  Equiv.ofBijective
    (Quotient.lift (fun x : I.InterpretedDomain M w ↦ π x.1)
      (fun x y hxy ↦ (hI.equivRel_iff x y).mp hxy))
    ⟨Quotient.ind₂ fun x y hxy ↦ (hI.quotientMk_eq_iff x y).mpr hxy,
     fun b ↦ by obtain ⟨a, ha, rfl⟩ := hI.surjOn_dom b
                exact ⟨I.quotientMk hI.equivalence_equivRel ⟨a, ha⟩, rfl⟩⟩

/-- `hI.quotientEquiv` sends the equivalence class of `x` to `π x.1`. -/
@[simp, grind =]
lemma InterpretsAt.quotientEquiv_mk {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) (x : I.InterpretedDomain M w) :
    hI.quotientEquiv (I.quotientMk hI.equivalence_equivRel x) = π x.1 := rfl

/-- The inverse of `hI.quotientEquiv` sends `π x.1` to the equivalence class of `x`. -/
@[simp]
lemma InterpretsAt.quotientEquiv_symm_apply {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) (x : I.InterpretedDomain M w) :
    hI.quotientEquiv.symm (π x.1) = I.quotientMk hI.equivalence_equivRel x :=
  hI.quotientEquiv.symm_apply_eq.mpr rfl

/-- Function totality on `I.domSet M w` extracted from `I.InterpretsAt M N w π`. -/
lemma InterpretsAt.funFormula_total {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) {m : ℕ} (f : L'.Functions m)
    (zs : Fin m → I.PieceTuple M) (hzs : ∀ i, zs i ∈ I.domSet M w) :
    ∃ y ∈ I.domSet M w, (I.funFormula f (fun i ↦ (zs i).1) y.1).Realize
      (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default := by
  obtain ⟨y, hy, hyπ⟩ := hI.surjOn_dom (Structure.funMap f (π ∘ zs))
  exact ⟨y, hy, (hI.funFormula_iff f zs y hzs hy).mpr hyπ.symm⟩

/-- Induced `L'`-structure on `I.InterpretedQuotient M w hI.equivalence_equivRel` defined directly
from `I.funFormula` and `I.relFormula` via quotient representatives (matching
`ValidAt.quotientStructure`). -/
@[instance_reducible]
noncomputable def InterpretsAt.quotientStructure {w : Fin I.paramDim → M}
    {π : I.PieceTuple M → N} (hI : I.InterpretsAt M N w π) :
    L'.Structure (I.InterpretedQuotient M w hI.equivalence_equivRel) where
  funMap {m} f qs := by
    classical
    have hex :=
      hI.funFormula_total f (fun i ↦ (Quotient.out (qs i)).1) (fun i ↦ (Quotient.out (qs i)).2)
    exact I.quotientMk hI.equivalence_equivRel ⟨hex.choose, hex.choose_spec.1⟩
  RelMap {m} R qs :=
    (I.relFormula R (fun i ↦ (Quotient.out (qs i)).1.1)).Realize
      (Sum.elim w (fun a ↦ (Quotient.out (qs a.1)).1.2 a.2)) default

/-- `hI.quotientStructure` coincides with `hV.quotientStructure` for any `hV : I.ValidAt M w`
(in particular, for `hI.validAt` when `Nonempty N`). -/
theorem InterpretsAt.quotientStructure_eq_validAt {w : Fin I.paramDim → M}
    {π : I.PieceTuple M → N} (hI : I.InterpretsAt M N w π) (hV : I.ValidAt M w) :
    hI.quotientStructure = hV.quotientStructure := rfl

/-- Canonical first-order `L'`-isomorphism between the formula-induced quotient structure
`(I.InterpretedQuotient M w hI.equivalence_equivRel, hI.quotientStructure)` and `N`. -/
noncomputable def InterpretsAt.quotientIso {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) :
    @Language.Equiv L' (I.InterpretedQuotient M w hI.equivalence_equivRel) N
      hI.quotientStructure ‹_› :=
  let : L'.Structure (I.InterpretedQuotient M w hI.equivalence_equivRel) := hI.quotientStructure
  { toEquiv := hI.quotientEquiv
    map_fun' := fun {m} f qs ↦ by
      have hex :=
        hI.funFormula_total f (fun i ↦ (Quotient.out (qs i)).1) (fun i ↦ (Quotient.out (qs i)).2)
      have hq : (fun i ↦ hI.quotientEquiv (qs i)) = π ∘ fun i ↦ (Quotient.out (qs i)).1 := by
        ext i; rw [← Quotient.out_eq (qs i)]; rfl
      change hI.quotientEquiv
        (I.quotientMk hI.equivalence_equivRel ⟨hex.choose, hex.choose_spec.1⟩) =
          Structure.funMap f (fun i ↦ hI.quotientEquiv (qs i))
      rw [hI.quotientEquiv_mk, hq]
      exact ((hI.funFormula_iff f (fun i ↦ (Quotient.out (qs i)).1) hex.choose
        (fun i ↦ (Quotient.out (qs i)).2) hex.choose_spec.1).mp hex.choose_spec.2).symm
    map_rel' := fun {m} R qs ↦ by
      have hq : (fun i ↦ hI.quotientEquiv (qs i)) = π ∘ fun i ↦ (Quotient.out (qs i)).1 := by
        ext i; rw [← Quotient.out_eq (qs i)]; rfl
      change Structure.RelMap R (fun i ↦ hI.quotientEquiv (qs i)) ↔
        (I.relFormula R (fun i ↦ (Quotient.out (qs i)).1.1)).Realize
          (Sum.elim w (fun a ↦ (Quotient.out (qs a.1)).1.2 a.2)) default
      rw [hq]
      exact (hI.relFormula_iff R (fun i ↦ (Quotient.out (qs i)).1)
        (fun i ↦ (Quotient.out (qs i)).2)).symm }

/-- `hI.quotientIso` maps the equivalence class of `x` to `π x.1`. -/
@[simp, grind =]
lemma InterpretsAt.quotientIso_apply {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) (x : I.InterpretedDomain M w) :
    @Language.Equiv.toEquiv L' _ N hI.quotientStructure _ hI.quotientIso
      (I.quotientMk hI.equivalence_equivRel x) = π x.1 := rfl

/-- Canonical first-order `L'`-isomorphism between `hV.quotientStructure` and `N` whenever
`hV : I.ValidAt M w` and `hI : I.InterpretsAt M N w π`. -/
noncomputable def ValidAt.quotientIso {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hV : I.ValidAt M w) (hI : I.InterpretsAt M N w π) :
    @Language.Equiv L' (I.InterpretedQuotient M w hV.equivalence) N
      hV.quotientStructure ‹_› :=
  hI.quotientIso

/-- `hV.quotientIso hI` maps the equivalence class of `x` to `π x.1`. -/
@[simp, grind =]
lemma ValidAt.quotientIso_apply {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hV : I.ValidAt M w) (hI : I.InterpretsAt M N w π) (x : I.InterpretedDomain M w) :
    @Language.Equiv.toEquiv L' _ N hV.quotientStructure _ (hV.quotientIso hI)
      (I.quotientMk hV.equivalence x) = π x.1 := rfl

/-- Every semantic interpretation `I.InterpretsAt M N w π` into nonempty `N` witnesses
`I.ValidAt M w`. -/
theorem InterpretsAt.validAt [Nonempty N] {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) : I.ValidAt M w := by
  refine ⟨let ⟨b⟩ := ‹Nonempty N›; let ⟨a, ha, _⟩ := hI.surjOn_dom b; ⟨a, ha⟩,
    hI.equivalence_equivRel, fun f zs hzs ↦ hI.funFormula_total f zs hzs, ?_, ?_, ?_⟩
  · intro m f zs hzs y₁ y₂ hy₁ hy₂ h₁ h₂
    exact (hI.eqFormula_iff hy₁ hy₂).mpr
      (((hI.funFormula_iff f zs y₁ hzs hy₁).mp h₁).symm.trans
        ((hI.funFormula_iff f zs y₂ hzs hy₂).mp h₂))
  · intro m f zs₁ zs₂ y₁ y₂ hzs₁ hzs₂ hy₁ hy₂ heq_zs heq_y h₁
    rw [hI.funFormula_iff f zs₁ y₁ hzs₁ hy₁] at h₁
    rw [hI.funFormula_iff f zs₂ y₂ hzs₂ hy₂]
    rwa [← (funext fun i ↦ (hI.eqFormula_iff (hzs₁ i) (hzs₂ i)).mp (heq_zs i) :
      π ∘ zs₁ = π ∘ zs₂), ← (hI.eqFormula_iff hy₁ hy₂).mp heq_y]
  · intro m R zs₁ zs₂ hzs₁ hzs₂ heq_zs h₁
    rw [hI.relFormula_iff R zs₁ hzs₁] at h₁
    rw [hI.relFormula_iff R zs₂ hzs₂]
    rwa [← (funext fun i ↦ (hI.eqFormula_iff (hzs₁ i) (hzs₂ i)).mp (heq_zs i) :
      π ∘ zs₁ = π ∘ zs₂)]

end ValidAtAndQuotients

/-- The identity interpretation `PiecewiseInterpretation.id L` interprets `M` inside itself along
the coordinate projection `x ↦ x.2 ⟨0, _⟩`. -/
theorem id_interpretsAt (M : Type w) [L.Structure M] :
    (PiecewiseInterpretation.id L).InterpretsAt M M
      (fun k ↦ Fin.elim0 (Fin.cast (PiecewiseInterpretation.id_paramDim (L := L)) k))
      (fun x : (PiecewiseInterpretation.id L).PieceTuple M ↦
        x.2 ⟨0, by dsimp [PiecewiseInterpretation.id]; exact Nat.zero_lt_one⟩) := by
  refine ⟨fun b ↦ ⟨⟨⟨0, by dsimp [PiecewiseInterpretation.id]; exact Nat.zero_lt_one⟩, fun _ ↦ b⟩,
      by rw [PiecewiseInterpretation.mem_domSet_iff]; dsimp [PiecewiseInterpretation.id]
         rw [BoundedFormula.realize_top]; trivial, rfl⟩,
    fun {a₁ a₂} _ _ ↦ by
      dsimp [PiecewiseInterpretation.id]; simp only [realize_bdEqual, Term.realize_var]; rfl,
    fun f zs y _ _ ↦ by
      dsimp [PiecewiseInterpretation.id]
      simp only [realize_bdEqual, Term.realize_func, Term.realize_var]; rfl,
    fun R zs _ ↦ by
      dsimp [PiecewiseInterpretation.id]; simp only [realize_rel, Term.realize_var]; rfl⟩

section ValidityTheory

variable (I : L.PiecewiseInterpretation L')

/-- Embeds `I.domFormula p` into context `γ` via parameter map `pw` and tuple map `px`. -/
def domAt {γ : Type*} (pw : Fin I.paramDim → γ) (p : Fin I.numPieces)
    (px : Fin (I.dim p) → γ) : L.BoundedFormula γ 0 :=
  relabelFree (Sum.elim pw px) (I.domFormula p)

/-- Definitional unfolding of `I.domAt`. -/
lemma domAt_def {γ : Type*} (pw : Fin I.paramDim → γ) (p : Fin I.numPieces)
    (px : Fin (I.dim p) → γ) :
    I.domAt pw p px = relabelFree (Sum.elim pw px) (I.domFormula p) := rfl

/-- Embeds `I.eqFormula p q` into context `γ` via `pw`, `px`, and `qy`. -/
def eqAt {γ : Type*} (pw : Fin I.paramDim → γ) (p q : Fin I.numPieces)
    (px : Fin (I.dim p) → γ) (qy : Fin (I.dim q) → γ) : L.BoundedFormula γ 0 :=
  relabelFree (Sum.elim pw (Sum.elim px qy)) (I.eqFormula p q)

/-- Definitional unfolding of `I.eqAt`. -/
lemma eqAt_def {γ : Type*} (pw : Fin I.paramDim → γ) (p q : Fin I.numPieces)
    (px : Fin (I.dim p) → γ) (qy : Fin (I.dim q) → γ) :
    I.eqAt pw p q px qy = relabelFree (Sum.elim pw (Sum.elim px qy)) (I.eqFormula p q) := rfl

/-- Embeds `I.funFormula f ps q` into context `γ` via `pw`, `px`, and `qy`. -/
def funAt {γ : Type*} (pw : Fin I.paramDim → γ) {m : ℕ} (f : L'.Functions m)
    (ps : Fin m → Fin I.numPieces) (q : Fin I.numPieces)
    (px : ∀ i : Fin m, Fin (I.dim (ps i)) → γ) (qy : Fin (I.dim q) → γ) :
    L.BoundedFormula γ 0 :=
  relabelFree (Sum.elim pw (Sum.elim (fun a ↦ px a.1 a.2) qy)) (I.funFormula f ps q)

/-- Definitional unfolding of `I.funAt`. -/
lemma funAt_def {γ : Type*} (pw : Fin I.paramDim → γ) {m : ℕ} (f : L'.Functions m)
    (ps : Fin m → Fin I.numPieces) (q : Fin I.numPieces)
    (px : ∀ i : Fin m, Fin (I.dim (ps i)) → γ) (qy : Fin (I.dim q) → γ) :
    I.funAt pw f ps q px qy =
      relabelFree (Sum.elim pw (Sum.elim (fun a ↦ px a.1 a.2) qy)) (I.funFormula f ps q) := rfl

/-- Embeds `I.relFormula R ps` into context `γ` via `pw` and `px`. -/
def relAt {γ : Type*} (pw : Fin I.paramDim → γ) {m : ℕ} (R : L'.Relations m)
    (ps : Fin m → Fin I.numPieces) (px : ∀ i : Fin m, Fin (I.dim (ps i)) → γ) :
    L.BoundedFormula γ 0 :=
  relabelFree (Sum.elim pw (fun a ↦ px a.1 a.2)) (I.relFormula R ps)

/-- Definitional unfolding of `I.relAt`. -/
lemma relAt_def {γ : Type*} (pw : Fin I.paramDim → γ) {m : ℕ} (R : L'.Relations m)
    (ps : Fin m → Fin I.numPieces) (px : ∀ i : Fin m, Fin (I.dim (ps i)) → γ) :
    I.relAt pw R ps px =
      relabelFree (Sum.elim pw (fun a ↦ px a.1 a.2)) (I.relFormula R ps) := rfl

/-- Realization characterization of `I.domAt`. -/
lemma realize_domAt {M : Type w} [L.Structure M] {γ : Type*} (pw : Fin I.paramDim → γ)
    (p : Fin I.numPieces) (px : Fin (I.dim p) → γ) (v : γ → M) :
    (I.domAt pw p px).Realize v default ↔
      (⟨p, fun j ↦ v (px j)⟩ : I.PieceTuple M) ∈ I.domSet M (v ∘ pw) := by
  rw [domAt, realize_relabelFree, mem_domSet_iff]
  exact iff_of_eq (congrArg (fun u ↦ (I.domFormula p).Realize u default) (by ext (_ | _) <;> rfl))

/-- Realization characterization of `I.eqAt`. -/
lemma realize_eqAt {M : Type w} [L.Structure M] {γ : Type*} (pw : Fin I.paramDim → γ)
    (p q : Fin I.numPieces) (px : Fin (I.dim p) → γ) (qy : Fin (I.dim q) → γ) (v : γ → M) :
    (I.eqAt pw p q px qy).Realize v default ↔ (I.eqFormula p q).Realize
      (Sum.elim (v ∘ pw) (Sum.elim (fun j ↦ v (px j)) (fun j ↦ v (qy j)))) default := by
  rw [eqAt, realize_relabelFree]
  exact iff_of_eq (congrArg (fun u ↦ (I.eqFormula p q).Realize u default)
    (by ext (_ | (_ | _)) <;> rfl))

/-- Realization characterization of `I.funAt`. -/
lemma realize_funAt {M : Type w} [L.Structure M] {γ : Type*} (pw : Fin I.paramDim → γ)
    {m : ℕ} (f : L'.Functions m) (ps : Fin m → Fin I.numPieces) (q : Fin I.numPieces)
    (px : ∀ i : Fin m, Fin (I.dim (ps i)) → γ) (qy : Fin (I.dim q) → γ) (v : γ → M) :
    (I.funAt pw f ps q px qy).Realize v default ↔ (I.funFormula f ps q).Realize
      (Sum.elim (v ∘ pw) (Sum.elim (fun a ↦ v (px a.1 a.2)) (fun j ↦ v (qy j)))) default := by
  rw [funAt, realize_relabelFree]
  exact iff_of_eq (congrArg (fun u ↦ (I.funFormula f ps q).Realize u default)
    (by ext (_ | (_ | _)) <;> rfl))

/-- Realization characterization of `I.relAt`. -/
lemma realize_relAt {M : Type w} [L.Structure M] {γ : Type*} (pw : Fin I.paramDim → γ)
    {m : ℕ} (R : L'.Relations m) (ps : Fin m → Fin I.numPieces)
    (px : ∀ i : Fin m, Fin (I.dim (ps i)) → γ) (v : γ → M) :
    (I.relAt pw R ps px).Realize v default ↔
      (I.relFormula R ps).Realize (Sum.elim (v ∘ pw) (fun a ↦ v (px a.1 a.2))) default := by
  rw [relAt, realize_relabelFree]
  exact iff_of_eq (congrArg (fun u ↦ (I.relFormula R ps).Realize u default)
    (by ext (_ | _) <;> rfl))

/-- Constructive sentence asserting existence of a parameter tuple satisfying `I.paramFormula`. -/
def existsParam : L.Sentence :=
  existsTuple I.paramDim (relabelFree Sum.inr I.paramFormula)

/-- Definitional unfolding of `I.existsParam`. -/
lemma existsParam_def :
    I.existsParam = existsTuple I.paramDim (relabelFree Sum.inr I.paramFormula) := rfl

/-- Realization of `I.existsParam` in `M`. -/
@[simp, grind =]
theorem realize_existsParam_iff (M : Type w) [L.Structure M] :
    (M ⊨ I.existsParam) ↔ ∃ w : Fin I.paramDim → M, I.paramFormula.Realize w default := by
  rw [existsParam, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, realize_existsTuple_iff]
  refine exists_congr fun w ↦ ?_
  rw [realize_relabelFree]; rfl

/-- Constructive universal parameter wrapper `∀ w, I.paramFormula w → φ w`. -/
def forallParam (φ : L.BoundedFormula (Fin I.paramDim) 0) : L.Sentence :=
  forallTuple I.paramDim (relabelFree Sum.inr (I.paramFormula ⟹ φ))

/-- Definitional unfolding of `I.forallParam`. -/
lemma forallParam_def (φ : L.BoundedFormula (Fin I.paramDim) 0) :
    I.forallParam φ = forallTuple I.paramDim (relabelFree Sum.inr (I.paramFormula ⟹ φ)) := rfl

/-- Realization of `I.forallParam φ` in `M`. -/
@[simp, grind =]
theorem realize_forallParam_iff (M : Type w) [L.Structure M]
    (φ : L.BoundedFormula (Fin I.paramDim) 0) :
    (M ⊨ I.forallParam φ) ↔
      ∀ w : Fin I.paramDim → M, I.paramFormula.Realize w default → φ.Realize w default := by
  rw [forallParam, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, realize_forallTuple_iff]
  refine forall_congr' fun w ↦ ?_
  rw [realize_relabelFree, realize_imp]; rfl

/-- Constructive sentence asserting domain nonemptiness of `I` for all admissible parameters. -/
def domNonemptySentence : L.Sentence :=
  I.forallParam (listSup
    (List.ofFn fun p : Fin I.numPieces ↦ existsTuple (I.dim p) (I.domFormula p)))

/-- Definitional unfolding of `I.domNonemptySentence`. -/
lemma domNonemptySentence_def :
    I.domNonemptySentence = I.forallParam (listSup
      (List.ofFn fun p : Fin I.numPieces ↦ existsTuple (I.dim p) (I.domFormula p))) := rfl

/-- Constructive sentence asserting reflexivity of `I.EquivRel` on piece `p`. -/
def reflSentence (p : Fin I.numPieces) : L.Sentence :=
  I.forallParam (forallTuple (I.dim p)
    (I.domFormula p ⟹ I.eqAt Sum.inl p p Sum.inr Sum.inr))

/-- Definitional unfolding of `I.reflSentence`. -/
lemma reflSentence_def (p : Fin I.numPieces) :
    I.reflSentence p = I.forallParam (forallTuple (I.dim p)
      (I.domFormula p ⟹ I.eqAt Sum.inl p p Sum.inr Sum.inr)) := rfl

/-- Constructive sentence asserting symmetry of `I.EquivRel` between pieces `p` and `q`. -/
def symmSentence (p q : Fin I.numPieces) : L.Sentence :=
  I.forallParam (forallTuple (I.dim p) (forallTuple (I.dim q)
    ((I.domAt (Sum.inl ∘ Sum.inl) p (Sum.inl ∘ Sum.inr) ⊓
        I.domAt (Sum.inl ∘ Sum.inl) q Sum.inr ⊓
        I.eqAt (Sum.inl ∘ Sum.inl) p q (Sum.inl ∘ Sum.inr) Sum.inr) ⟹
      I.eqAt (Sum.inl ∘ Sum.inl) q p Sum.inr (Sum.inl ∘ Sum.inr))))

/-- Definitional unfolding of `I.symmSentence`. -/
lemma symmSentence_def (p q : Fin I.numPieces) :
    I.symmSentence p q = I.forallParam (forallTuple (I.dim p) (forallTuple (I.dim q)
      ((I.domAt (Sum.inl ∘ Sum.inl) p (Sum.inl ∘ Sum.inr) ⊓
          I.domAt (Sum.inl ∘ Sum.inl) q Sum.inr ⊓
          I.eqAt (Sum.inl ∘ Sum.inl) p q (Sum.inl ∘ Sum.inr) Sum.inr) ⟹
        I.eqAt (Sum.inl ∘ Sum.inl) q p Sum.inr (Sum.inl ∘ Sum.inr)))) := rfl

/-- Constructive sentence asserting transitivity of `I.EquivRel` across pieces `p`, `q`, `r`. -/
def transSentence (p q r : Fin I.numPieces) : L.Sentence :=
  let pw := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let px := Sum.inl ∘ Sum.inl ∘ Sum.inr
  let py := Sum.inl ∘ Sum.inr
  let pz := Sum.inr
  I.forallParam (forallTuple (I.dim p) (forallTuple (I.dim q) (forallTuple (I.dim r)
    ((I.domAt pw p px ⊓ I.domAt pw q py ⊓ I.domAt pw r pz ⊓
        I.eqAt pw p q px py ⊓ I.eqAt pw q r py pz) ⟹
      I.eqAt pw p r px pz))))

/-- Definitional unfolding of `I.transSentence`. -/
lemma transSentence_def (p q r : Fin I.numPieces) :
    I.transSentence p q r =
      let pw := Sum.inl ∘ Sum.inl ∘ Sum.inl
      let px := Sum.inl ∘ Sum.inl ∘ Sum.inr
      let py := Sum.inl ∘ Sum.inr
      let pz := Sum.inr
      I.forallParam (forallTuple (I.dim p) (forallTuple (I.dim q) (forallTuple (I.dim r)
        ((I.domAt pw p px ⊓ I.domAt pw q py ⊓ I.domAt pw r pz ⊓
            I.eqAt pw p q px py ⊓ I.eqAt pw q r py pz) ⟹
          I.eqAt pw p r px pz)))) := rfl

/-- Constructive sentence asserting totality of `f` on piece tuple `ps`. -/
def funTotSentence {m : ℕ} (f : L'.Functions m) (ps : Fin m → Fin I.numPieces) : L.Sentence :=
  I.forallParam (forallSigma (fun i ↦ I.dim (ps i))
    (listInf (List.ofFn fun i : Fin m ↦ I.domAt Sum.inl (ps i) (fun j ↦ Sum.inr ⟨i, j⟩)) ⟹
      listSup (List.ofFn fun q : Fin I.numPieces ↦ existsTuple (I.dim q)
        (I.domAt (Sum.inl ∘ Sum.inl) q Sum.inr ⊓
          I.funAt (Sum.inl ∘ Sum.inl) f ps q (fun i j ↦ Sum.inl (Sum.inr ⟨i, j⟩)) Sum.inr))))

/-- Definitional unfolding of `I.funTotSentence`. -/
lemma funTotSentence_def {m : ℕ} (f : L'.Functions m) (ps : Fin m → Fin I.numPieces) :
    I.funTotSentence f ps = I.forallParam (forallSigma (fun i ↦ I.dim (ps i))
      (listInf (List.ofFn fun i : Fin m ↦ I.domAt Sum.inl (ps i) (fun j ↦ Sum.inr ⟨i, j⟩)) ⟹
        listSup (List.ofFn fun q : Fin I.numPieces ↦ existsTuple (I.dim q)
          (I.domAt (Sum.inl ∘ Sum.inl) q Sum.inr ⊓
            I.funAt (Sum.inl ∘ Sum.inl) f ps q
              (fun i j ↦ Sum.inl (Sum.inr ⟨i, j⟩)) Sum.inr)))) := rfl

/-- Constructive sentence asserting functionality of `f` on piece tuple `ps` and outputs
`q₁`, `q₂`. -/
def funFunSentence {m : ℕ} (f : L'.Functions m) (ps : Fin m → Fin I.numPieces)
    (q₁ q₂ : Fin I.numPieces) : L.Sentence :=
  let pw := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let pzs := fun i j ↦ Sum.inl (Sum.inl (Sum.inr ⟨i, j⟩))
  let py₁ := Sum.inl ∘ Sum.inr
  let py₂ := Sum.inr
  I.forallParam (forallSigma (fun i ↦ I.dim (ps i)) (forallTuple (I.dim q₁) (forallTuple (I.dim q₂)
    ((listInf (List.ofFn fun i : Fin m ↦ I.domAt pw (ps i) (pzs i)) ⊓
        I.domAt pw q₁ py₁ ⊓ I.domAt pw q₂ py₂ ⊓
        I.funAt pw f ps q₁ pzs py₁ ⊓ I.funAt pw f ps q₂ pzs py₂) ⟹
      I.eqAt pw q₁ q₂ py₁ py₂))))

/-- Definitional unfolding of `I.funFunSentence`. -/
lemma funFunSentence_def {m : ℕ} (f : L'.Functions m) (ps : Fin m → Fin I.numPieces)
    (q₁ q₂ : Fin I.numPieces) :
    I.funFunSentence f ps q₁ q₂ =
      let pw := Sum.inl ∘ Sum.inl ∘ Sum.inl
      let pzs := fun i j ↦ Sum.inl (Sum.inl (Sum.inr ⟨i, j⟩))
      let py₁ := Sum.inl ∘ Sum.inr
      let py₂ := Sum.inr
      I.forallParam (forallSigma (fun i ↦ I.dim (ps i))
        (forallTuple (I.dim q₁) (forallTuple (I.dim q₂)
          ((listInf (List.ofFn fun i : Fin m ↦ I.domAt pw (ps i) (pzs i)) ⊓
              I.domAt pw q₁ py₁ ⊓ I.domAt pw q₂ py₂ ⊓
              I.funAt pw f ps q₁ pzs py₁ ⊓ I.funAt pw f ps q₂ pzs py₂) ⟹
            I.eqAt pw q₁ q₂ py₁ py₂)))) := rfl

/-- Constructive sentence asserting congruence of `f` across piece tuples `ps₁`, `ps₂` and outputs
`q₁`, `q₂`. -/
def funCongSentence {m : ℕ} (f : L'.Functions m) (ps₁ ps₂ : Fin m → Fin I.numPieces)
    (q₁ q₂ : Fin I.numPieces) : L.Sentence :=
  let pw := Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  let pzs₁ := fun i j ↦ Sum.inl (Sum.inl (Sum.inl (Sum.inr ⟨i, j⟩)))
  let pzs₂ := fun i j ↦ Sum.inl (Sum.inl (Sum.inr ⟨i, j⟩))
  let py₁ := Sum.inl ∘ Sum.inr
  let py₂ := Sum.inr
  I.forallParam (forallSigma (fun i ↦ I.dim (ps₁ i)) (forallSigma (fun i ↦ I.dim (ps₂ i))
    (forallTuple (I.dim q₁) (forallTuple (I.dim q₂)
      ((listInf (List.ofFn fun i : Fin m ↦ I.domAt pw (ps₁ i) (pzs₁ i)) ⊓
          listInf (List.ofFn fun i : Fin m ↦ I.domAt pw (ps₂ i) (pzs₂ i)) ⊓
          I.domAt pw q₁ py₁ ⊓ I.domAt pw q₂ py₂ ⊓
          listInf (List.ofFn fun i : Fin m ↦ I.eqAt pw (ps₁ i) (ps₂ i) (pzs₁ i) (pzs₂ i)) ⊓
          I.eqAt pw q₁ q₂ py₁ py₂ ⊓ I.funAt pw f ps₁ q₁ pzs₁ py₁) ⟹
        I.funAt pw f ps₂ q₂ pzs₂ py₂)))))

/-- Definitional unfolding of `I.funCongSentence`. -/
lemma funCongSentence_def {m : ℕ} (f : L'.Functions m) (ps₁ ps₂ : Fin m → Fin I.numPieces)
    (q₁ q₂ : Fin I.numPieces) :
    I.funCongSentence f ps₁ ps₂ q₁ q₂ =
      let pw := Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
      let pzs₁ := fun i j ↦ Sum.inl (Sum.inl (Sum.inl (Sum.inr ⟨i, j⟩)))
      let pzs₂ := fun i j ↦ Sum.inl (Sum.inl (Sum.inr ⟨i, j⟩))
      let py₁ := Sum.inl ∘ Sum.inr
      let py₂ := Sum.inr
      I.forallParam (forallSigma (fun i ↦ I.dim (ps₁ i)) (forallSigma (fun i ↦ I.dim (ps₂ i))
        (forallTuple (I.dim q₁) (forallTuple (I.dim q₂)
          ((listInf (List.ofFn fun i : Fin m ↦ I.domAt pw (ps₁ i) (pzs₁ i)) ⊓
              listInf (List.ofFn fun i : Fin m ↦ I.domAt pw (ps₂ i) (pzs₂ i)) ⊓
              I.domAt pw q₁ py₁ ⊓ I.domAt pw q₂ py₂ ⊓
              listInf (List.ofFn fun i : Fin m ↦ I.eqAt pw (ps₁ i) (ps₂ i) (pzs₁ i) (pzs₂ i)) ⊓
              I.eqAt pw q₁ q₂ py₁ py₂ ⊓ I.funAt pw f ps₁ q₁ pzs₁ py₁) ⟹
            I.funAt pw f ps₂ q₂ pzs₂ py₂))))) := rfl

/-- Constructive sentence asserting congruence of `R` across piece tuples `ps₁`, `ps₂`. -/
def relCongSentence {m : ℕ} (R : L'.Relations m) (ps₁ ps₂ : Fin m → Fin I.numPieces) :
    L.Sentence :=
  let pw := Sum.inl ∘ Sum.inl
  let pzs₁ := fun i j ↦ Sum.inl (Sum.inr ⟨i, j⟩)
  let pzs₂ := fun i j ↦ Sum.inr ⟨i, j⟩
  I.forallParam (forallSigma (fun i ↦ I.dim (ps₁ i)) (forallSigma (fun i ↦ I.dim (ps₂ i))
    ((listInf (List.ofFn fun i : Fin m ↦ I.domAt pw (ps₁ i) (pzs₁ i)) ⊓
        listInf (List.ofFn fun i : Fin m ↦ I.domAt pw (ps₂ i) (pzs₂ i)) ⊓
        listInf (List.ofFn fun i : Fin m ↦ I.eqAt pw (ps₁ i) (ps₂ i) (pzs₁ i) (pzs₂ i)) ⊓
        I.relAt pw R ps₁ pzs₁) ⟹
      I.relAt pw R ps₂ pzs₂)))

/-- Definitional unfolding of `I.relCongSentence`. -/
lemma relCongSentence_def {m : ℕ} (R : L'.Relations m) (ps₁ ps₂ : Fin m → Fin I.numPieces) :
    I.relCongSentence R ps₁ ps₂ =
      let pw := Sum.inl ∘ Sum.inl
      let pzs₁ := fun i j ↦ Sum.inl (Sum.inr ⟨i, j⟩)
      let pzs₂ := fun i j ↦ Sum.inr ⟨i, j⟩
      I.forallParam (forallSigma (fun i ↦ I.dim (ps₁ i)) (forallSigma (fun i ↦ I.dim (ps₂ i))
        ((listInf (List.ofFn fun i : Fin m ↦ I.domAt pw (ps₁ i) (pzs₁ i)) ⊓
            listInf (List.ofFn fun i : Fin m ↦ I.domAt pw (ps₂ i) (pzs₂ i)) ⊓
            listInf (List.ofFn fun i : Fin m ↦ I.eqAt pw (ps₁ i) (ps₂ i) (pzs₁ i) (pzs₂ i)) ⊓
            I.relAt pw R ps₁ pzs₁) ⟹
          I.relAt pw R ps₂ pzs₂))) := rfl

/-- First-order theory `I.validityTheory : L.Theory` axiomatizing `I.ValidIn`. -/
def validityTheory : L.Theory :=
  ({I.existsParam, I.domNonemptySentence} : Set L.Sentence) ∪
  Set.range I.reflSentence ∪
  Set.range (fun pq : Fin I.numPieces × Fin I.numPieces ↦ I.symmSentence pq.1 pq.2) ∪
  Set.range (fun pqr : Fin I.numPieces × Fin I.numPieces × Fin I.numPieces ↦
    I.transSentence pqr.1 pqr.2.1 pqr.2.2) ∪
  Set.range (fun sf : Σ s : (Σ m, L'.Functions m), Fin s.1 → Fin I.numPieces ↦
    I.funTotSentence sf.1.2 sf.2) ∪
  Set.range (fun sf : Σ s : (Σ m, L'.Functions m),
      (Fin s.1 → Fin I.numPieces) × Fin I.numPieces × Fin I.numPieces ↦
    I.funFunSentence sf.1.2 sf.2.1 sf.2.2.1 sf.2.2.2) ∪
  Set.range (fun sf : Σ s : (Σ m, L'.Functions m),
      (Fin s.1 → Fin I.numPieces) × (Fin s.1 → Fin I.numPieces) ×
        Fin I.numPieces × Fin I.numPieces ↦
    I.funCongSentence sf.1.2 sf.2.1 sf.2.2.1 sf.2.2.2.1 sf.2.2.2.2) ∪
  Set.range (fun sr : Σ s : (Σ m, L'.Relations m),
      (Fin s.1 → Fin I.numPieces) × (Fin s.1 → Fin I.numPieces) ↦
    I.relCongSentence sr.1.2 sr.2.1 sr.2.2)

/-- Definitional unfolding of `I.validityTheory`. -/
lemma validityTheory_def :
    I.validityTheory =
      ({I.existsParam, I.domNonemptySentence} : Set L.Sentence) ∪
      Set.range I.reflSentence ∪
      Set.range (fun pq : Fin I.numPieces × Fin I.numPieces ↦ I.symmSentence pq.1 pq.2) ∪
      Set.range (fun pqr : Fin I.numPieces × Fin I.numPieces × Fin I.numPieces ↦
        I.transSentence pqr.1 pqr.2.1 pqr.2.2) ∪
      Set.range (fun sf : Σ s : (Σ m, L'.Functions m), Fin s.1 → Fin I.numPieces ↦
        I.funTotSentence sf.1.2 sf.2) ∪
      Set.range (fun sf : Σ s : (Σ m, L'.Functions m),
          (Fin s.1 → Fin I.numPieces) × Fin I.numPieces × Fin I.numPieces ↦
        I.funFunSentence sf.1.2 sf.2.1 sf.2.2.1 sf.2.2.2) ∪
      Set.range (fun sf : Σ s : (Σ m, L'.Functions m),
          (Fin s.1 → Fin I.numPieces) × (Fin s.1 → Fin I.numPieces) ×
            Fin I.numPieces × Fin I.numPieces ↦
        I.funCongSentence sf.1.2 sf.2.1 sf.2.2.1 sf.2.2.2.1 sf.2.2.2.2) ∪
      Set.range (fun sr : Σ s : (Σ m, L'.Relations m),
          (Fin s.1 → Fin I.numPieces) × (Fin s.1 → Fin I.numPieces) ↦
        I.relCongSentence sr.1.2 sr.2.1 sr.2.2) := rfl

/-- When the target signature `L'` is finite, `I.validityTheory` is a finite theory. -/
theorem validityTheory_finite [Finite (Σ m, L'.Functions m)] [Finite (Σ m, L'.Relations m)] :
    I.validityTheory.Finite := by
  rw [validityTheory]
  refine (((((((((Set.finite_singleton _).insert _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _))

private lemma realize_domNonemptySentence_iff (M : Type w) [L.Structure M] :
    (M ⊨ I.domNonemptySentence) ↔
      ∀ w : Fin I.paramDim → M, I.paramFormula.Realize w default → (I.domSet M w).Nonempty := by
  rw [domNonemptySentence, realize_forallParam_iff]
  refine forall_congr' fun w ↦ imp_congr_right fun _ ↦ ?_
  simp only [realize_listSup, List.mem_ofFn]
  refine ⟨fun ⟨_, ⟨p, rfl⟩, h⟩ ↦ ?_, fun ⟨⟨p, x⟩, hx⟩ ↦ ?_⟩
  · rw [realize_existsTuple_iff] at h
    obtain ⟨x, hx⟩ := h; exact ⟨⟨p, x⟩, (I.mem_domSet_iff).mpr hx⟩
  · exact ⟨_, ⟨p, rfl⟩, (realize_existsTuple_iff _ _ _).mpr ⟨x, (I.mem_domSet_iff).mp hx⟩⟩

private lemma realize_funTotSentence_iff (M : Type w) [L.Structure M] {m : ℕ}
    (f : L'.Functions m) (ps : Fin m → Fin I.numPieces) :
    (M ⊨ I.funTotSentence f ps) ↔ ∀ w, I.paramFormula.Realize w default →
      ∀ zs : (Σ i : Fin m, Fin (I.dim (ps i))) → M,
        (∀ i, (⟨ps i, fun j ↦ zs ⟨i, j⟩⟩ : I.PieceTuple M) ∈ I.domSet M w) →
        ∃ y ∈ I.domSet M w,
          (I.funFormula f ps y.1).Realize (Sum.elim w (Sum.elim zs y.2)) default := by
  simp only [funTotSentence, realize_forallParam_iff, realize_forallSigma_iff, realize_imp,
    realize_listInf, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    realize_domAt, realize_listSup]
  refine forall_congr' fun w ↦ imp_congr_right fun _ ↦ forall_congr' fun zs ↦
    imp_congr_right fun _ ↦ ⟨fun ⟨_, ⟨q, rfl⟩, h⟩ ↦ ?_, fun ⟨⟨q, y⟩, hy, hf⟩ ↦ ?_⟩
  · rw [realize_existsTuple_iff] at h; obtain ⟨y, hy⟩ := h
    rw [realize_inf, realize_domAt, realize_funAt] at hy; exact ⟨⟨q, y⟩, hy.1, hy.2⟩
  · refine ⟨_, ⟨q, rfl⟩, (realize_existsTuple_iff _ _ _).mpr ⟨y, ?_⟩⟩
    rw [realize_inf, realize_domAt, realize_funAt]; exact ⟨hy, hf⟩

/-- An `L`-structure `M` models `I.validityTheory` if and only if `I.ValidIn M`. -/
theorem models_validityTheory_iff (M : Type w) [L.Structure M] :
    (M ⊨ I.validityTheory) ↔ I.ValidIn M := by
  rw [validityTheory, Theory.model_iff]
  change (∀ σ ∈ ({_, _} : Set L.Sentence) ∪ _ ∪ _ ∪ _ ∪ _ ∪ _ ∪ _ ∪ _, M ⊨ σ) ↔ I.ValidIn M
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨fun hm ↦ ?_, fun hV σ hσ ↦ ?_⟩
  · refine ⟨(I.realize_existsParam_iff M).mp (hm _ (by simp)), fun w hw ↦
      ⟨(I.realize_domNonemptySentence_iff M).mp (hm _ (by simp)) w hw, ⟨?_, ?_, ?_⟩,
        ?_, ?_, ?_, ?_⟩⟩
    · intro x
      have h := hm (I.reflSentence x.1.1)
        (by left; left; left; left; left; left; right; exact ⟨_, rfl⟩)
      simp only [reflSentence, realize_forallParam_iff, realize_forallTuple_iff, realize_imp,
        realize_eqAt] at h
      exact h w hw x.1.2 x.2
    · intro x y hxy
      have h := hm (I.symmSentence x.1.1 y.1.1)
        (by left; left; left; left; left; right; exact ⟨(x.1.1, y.1.1), rfl⟩)
      simp only [symmSentence, realize_forallParam_iff, realize_forallTuple_iff, realize_imp,
        realize_inf, realize_domAt, realize_eqAt] at h
      exact h w hw x.1.2 y.1.2 ⟨⟨x.2, y.2⟩, hxy⟩
    · intro x y z hxy hyz
      have h := hm (I.transSentence x.1.1 y.1.1 z.1.1)
        (by left; left; left; left; right; exact ⟨(x.1.1, y.1.1, z.1.1), rfl⟩)
      simp only [transSentence, realize_forallParam_iff, realize_forallTuple_iff, realize_imp,
        realize_inf, realize_domAt, realize_eqAt] at h
      exact h w hw x.1.2 y.1.2 z.1.2 ⟨⟨⟨⟨x.2, y.2⟩, z.2⟩, hxy⟩, hyz⟩
    · intro m f zs hzs
      exact ((I.realize_funTotSentence_iff M f _).mp
        (hm _ (by left; left; left; right; exact ⟨⟨⟨m, f⟩, fun i ↦ (zs i).1⟩, rfl⟩))) w hw _ hzs
    · intro m f zs hzs y₁ y₂ hy₁ hy₂ hf₁ hf₂
      have h := hm (I.funFunSentence f (fun i ↦ (zs i).1) y₁.1 y₂.1)
        (by left; left; right; exact ⟨⟨⟨m, f⟩, fun i ↦ (zs i).1, y₁.1, y₂.1⟩, rfl⟩)
      simp only [funFunSentence, realize_forallParam_iff, realize_forallSigma_iff,
        realize_forallTuple_iff, realize_imp, realize_inf, realize_listInf, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, realize_domAt, realize_funAt,
        realize_eqAt] at h
      exact h w hw (fun a ↦ (zs a.1).2 a.2) y₁.2 y₂.2 ⟨⟨⟨⟨hzs, hy₁⟩, hy₂⟩, hf₁⟩, hf₂⟩
    · intro m f zs₁ zs₂ y₁ y₂ hzs₁ hzs₂ hy₁ hy₂ heq_zs heq_y hf₁
      have h := hm (I.funCongSentence f (fun i ↦ (zs₁ i).1) (fun i ↦ (zs₂ i).1) y₁.1 y₂.1)
        (by left; right; exact ⟨⟨⟨m, f⟩, fun i ↦ (zs₁ i).1,
          fun i ↦ (zs₂ i).1, y₁.1, y₂.1⟩, rfl⟩)
      simp only [funCongSentence, realize_forallParam_iff, realize_forallSigma_iff,
        realize_forallTuple_iff, realize_imp, realize_inf, realize_listInf, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, realize_domAt, realize_eqAt,
        realize_funAt] at h
      exact h w hw (fun a ↦ (zs₁ a.1).2 a.2) (fun a ↦ (zs₂ a.1).2 a.2) y₁.2 y₂.2
        ⟨⟨⟨⟨⟨⟨hzs₁, hzs₂⟩, hy₁⟩, hy₂⟩, heq_zs⟩, heq_y⟩, hf₁⟩
    · intro m R zs₁ zs₂ hzs₁ hzs₂ heq_zs hr₁
      have h := hm (I.relCongSentence R (fun i ↦ (zs₁ i).1) (fun i ↦ (zs₂ i).1))
        (by right; exact ⟨⟨⟨m, R⟩, fun i ↦ (zs₁ i).1, fun i ↦ (zs₂ i).1⟩, rfl⟩)
      simp only [relCongSentence, realize_forallParam_iff, realize_forallSigma_iff, realize_imp,
        realize_inf, realize_listInf, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
        realize_domAt, realize_eqAt, realize_relAt] at h
      exact h w hw (fun a ↦ (zs₁ a.1).2 a.2) (fun a ↦ (zs₂ a.1).2 a.2)
        ⟨⟨⟨hzs₁, hzs₂⟩, heq_zs⟩, hr₁⟩
  · rcases hσ with
      (((((((rfl | rfl) | ⟨p, rfl⟩) | ⟨⟨p, q⟩, rfl⟩) | ⟨⟨p, q, r⟩, rfl⟩) |
        ⟨⟨⟨m, f⟩, ps⟩, rfl⟩) | ⟨⟨⟨m, f⟩, ps, q₁, q₂⟩, rfl⟩) |
        ⟨⟨⟨m, f⟩, ps₁, ps₂, q₁, q₂⟩, rfl⟩) | ⟨⟨⟨m, R⟩, ps₁, ps₂⟩, rfl⟩
    · exact (I.realize_existsParam_iff M).mpr hV.1
    · exact (I.realize_domNonemptySentence_iff M).mpr fun w hw ↦ (hV.2 w hw).1
    · simp only [reflSentence, realize_forallParam_iff, realize_forallTuple_iff, realize_imp,
        realize_eqAt]
      exact fun w hw x hx ↦ (hV.2 w hw).2.1.refl ⟨⟨p, x⟩, hx⟩
    · simp only [symmSentence, realize_forallParam_iff, realize_forallTuple_iff, realize_imp,
        realize_inf, realize_domAt, realize_eqAt]
      exact fun w hw x y ⟨⟨hx, hy⟩, hxy⟩ ↦
        (hV.2 w hw).2.1.symm (x := ⟨⟨p, x⟩, hx⟩) (y := ⟨⟨q, y⟩, hy⟩) hxy
    · simp only [transSentence, realize_forallParam_iff, realize_forallTuple_iff, realize_imp,
        realize_inf, realize_domAt, realize_eqAt]
      exact fun w hw x y z ⟨⟨⟨⟨hx, hy⟩, hz⟩, hxy⟩, hyz⟩ ↦
        (hV.2 w hw).2.1.trans (x := ⟨⟨p, x⟩, hx⟩) (y := ⟨⟨q, y⟩, hy⟩) (z := ⟨⟨r, z⟩, hz⟩) hxy hyz
    · exact (I.realize_funTotSentence_iff M f ps).mpr fun w hw zs hzs ↦
        (hV.2 w hw).2.2.1 f (fun i ↦ ⟨ps i, fun j ↦ zs ⟨i, j⟩⟩) hzs
    · simp only [funFunSentence, realize_forallParam_iff, realize_forallSigma_iff,
        realize_forallTuple_iff, realize_imp, realize_inf, realize_listInf, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, realize_domAt, realize_funAt, realize_eqAt]
      exact fun w hw zs y₁ y₂ ⟨⟨⟨⟨hzs, hy₁⟩, hy₂⟩, hf₁⟩, hf₂⟩ ↦
        (hV.2 w hw).2.2.2.1 f (fun i ↦ ⟨ps i, fun j ↦ zs ⟨i, j⟩⟩) hzs hy₁ hy₂ hf₁ hf₂
    · simp only [funCongSentence, realize_forallParam_iff, realize_forallSigma_iff,
        realize_forallTuple_iff, realize_imp, realize_inf, realize_listInf, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, realize_domAt, realize_eqAt, realize_funAt]
      exact fun w hw zs₁ zs₂ y₁ y₂ ⟨⟨⟨⟨⟨⟨h1, h2⟩, hy1⟩, hy2⟩, heq⟩, hy⟩, hf⟩ ↦
        (hV.2 w hw).2.2.2.2.1 f (fun i ↦ ⟨ps₁ i, fun j ↦ zs₁ ⟨i, j⟩⟩)
          (fun i ↦ ⟨ps₂ i, fun j ↦ zs₂ ⟨i, j⟩⟩) ⟨q₁, y₁⟩ ⟨q₂, y₂⟩ h1 h2 hy1 hy2 heq hy hf
    · simp only [relCongSentence, realize_forallParam_iff, realize_forallSigma_iff, realize_imp,
        realize_inf, realize_listInf, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
        realize_domAt, realize_eqAt, realize_relAt]
      exact fun w hw zs₁ zs₂ ⟨⟨⟨h1, h2⟩, heq⟩, hr⟩ ↦
        (hV.2 w hw).2.2.2.2.2 R (fun i ↦ ⟨ps₁ i, fun j ↦ zs₁ ⟨i, j⟩⟩)
          (fun i ↦ ⟨ps₂ i, fun j ↦ zs₂ ⟨i, j⟩⟩) h1 h2 heq hr

end ValidityTheory

end PiecewiseInterpretation
end PiecewiseDefinitions
end FirstOrder.Language
