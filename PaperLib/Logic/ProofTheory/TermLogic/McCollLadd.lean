module

public import PaperLib.Logic.ProofTheory.TermLogic.BooleanRelations
public import PaperLib.Logic.ProofTheory.TermLogic.LeibnizCayley

/-!
# McColl–Ladd Algebras and the Term-Logic Expressiveness Hierarchy

This module develops the relational algebraic foundations of McColl–Ladd term logic
(`PaperLib.TermLogic.McCollLaddAlgebra`), its derived syllogistic calculus, its canonical bridges
from Leibniz–Cayley algebras and Boolean algebras (including power-set algebras `Set α`), and
finite separation witnesses establishing the strict expressiveness hierarchy
$\mathrm{ML} < \mathrm{LC} < \mathrm{BL}$:

1. **McColl–Ladd algebras (`PaperLib.TermLogic.McCollLaddAlgebra`)**:
   - A relational algebraic structure `(α, sub, conj, compl)` equipped with universal inclusion
     `sub`, particular conjointness `conj`, and term complementation `compl` satisfying:
     - **(ML1)** `conj_symm`: `conj b c → conj c b` (I-conversion),
     - **(ML2)** `sub_iff_compl`: `sub b c ↔ sub (compl c) (compl b)` (A-transposition),
     - **(ML3)** `sub_compl_iff`: `sub b (compl c) ↔ sub c (compl b)` (E-transposition),
     - **(ML4)** `sub_trans`: `sub b c → sub c d → sub b d` (Barbara-1),
     - **(ML5)** `conj_of_conj_of_sub`: `conj b c → sub c d → conj b d` (Darii-1).
2. **McColl–Ladd calculus (`PaperLib.TermLogic.McCollLaddAlgebra`)**:
   - Symmetry equivalence `conj_comm`, **(ML6)** Disamis-3 (`conj_of_sub_of_conj`), affirmative
     and negative subalternation under inhabited subject (`conj_of_self_of_sub`,
     `conj_compl_of_self_of_sub_compl`), double-complement transposition (`sub_compl_compl`),
     bilateral conjointness monotonicity (`conj_mono`), and the remaining classical categorical
     syllogistic moods across Figures 1–4.
3. **Leibniz–Cayley, Boolean, and power-set bridges**:
   - `PaperLib.TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra`: `@[instance_reducible] def`
     induced by `sub b c := (mul b c = b)` and `conj b c := (mul b c ≠ empty)`.
   - `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra`: `@[instance_reducible] def` induced
     by `sub := (· ≤ ·)` and `conj := PaperLib.BooleanAlgebra.Conjoint`, together with
     compatibility equivalences against `PaperLib.TermLogic.CatA`, `PaperLib.TermLogic.CatE`,
     `PaperLib.TermLogic.CatI`, `PaperLib.TermLogic.CatO`, and
     `PaperLib.TermLogic.BooleanAlgebra.toLeibnizCayleyAlgebra`.
   - `PaperLib.TermLogic.Set.instMcCollLaddAlgebra`: global `McCollLaddAlgebra (Set α)` instance
     with `@[simp]` normal forms `Set.mcCollLadd_sub`, `Set.mcCollLadd_conj`, and
     `Set.mcCollLadd_compl`.
4. **Strict expressiveness hierarchy witnesses**:
   - `PaperLib.TermLogic.exists_mcCollLaddAlgebra_conj_and_forall_sub`,
     `PaperLib.TermLogic.not_forall_exists_not_sub_of_conj`,
     `PaperLib.TermLogic.exists_mcCollLaddAlgebra_not_from_leibnizCayleyAlgebra`, and
     `PaperLib.TermLogic.exists_mcCollLaddAlgebra_not_iso_leibnizCayleyAlgebra`: finite witness on
     `Bool` showing that `conj b c → ∃ d, ¬ sub c d` fails in general in `McCollLaddAlgebra` and
     that this `McCollLaddAlgebra` is not isomorphic to `LeibnizCayleyAlgebra.toMcCollLaddAlgebra`
     for any `LeibnizCayleyAlgebra`, whereas `conj b c → ∃ d, ¬ sub c d` holds in every
     `LeibnizCayleyAlgebra` as the exact relational translation of `mul b c ≠ empty → c ≠ empty`
     ($\mathrm{ML} < \mathrm{LC}$).
   - `PaperLib.TermLogic.exists_mcCollLaddAlgebra_not_conj_self_right` and
     `PaperLib.TermLogic.exists_leibnizCayleyAlgebra_not_conj_self_right`: finite witnesses showing
     that self-conjointness `conj b c → conj c c` (which holds in every `BooleanAlgebra`) fails in
     general in both `McCollLaddAlgebra` and non-idempotent `LeibnizCayleyAlgebra`.
   - `PaperLib.TermLogic.exists_nonInvolution_leibnizCayleyAlgebra`: 4-element witness on `Fin 4`
     showing that double complementation `compl (compl b) = b` and idempotence `mul b b = b` fail
     in general in `LeibnizCayleyAlgebra` ($\mathrm{LC} < \mathrm{BL}$).
   - `PaperLib.TermLogic.exists_nonContradiction_leibnizCayleyAlgebra`: 3-element chain witness on
     `Fin 3` showing that non-contradiction `mul b (compl b) = empty` fails in general in
     `LeibnizCayleyAlgebra`.

## Main declarations

- `PaperLib.TermLogic.McCollLaddAlgebra`: relational term-logic class `(α, sub, conj, compl)`
  axiomatizing (ML1)–(ML5).
- `PaperLib.TermLogic.McCollLaddAlgebra.conj_comm`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_of_sub_of_conj`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_of_self_of_sub`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_compl_of_self_of_sub_compl`,
  `PaperLib.TermLogic.McCollLaddAlgebra.sub_compl_compl`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_mono`,
  `PaperLib.TermLogic.McCollLaddAlgebra.sub_compl_of_sub`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_compl_of_conj_of_sub_compl`,
  `PaperLib.TermLogic.McCollLaddAlgebra.sub_compl_of_sub_compl`,
  `PaperLib.TermLogic.McCollLaddAlgebra.sub_compl_of_sub_of_sub_compl`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_compl_of_conj_of_sub_compl_right`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_compl_of_conj_compl_of_sub`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_of_self_of_sub_of_sub`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_compl_of_self_of_sub_of_sub_compl`,
  `PaperLib.TermLogic.McCollLaddAlgebra.sub_compl_of_sub_of_sub_compl_trans`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_of_sub_compl_of_conj`,
  `PaperLib.TermLogic.McCollLaddAlgebra.conj_compl_of_self_of_sub_compl_of_sub`: derived calculus
  and syllogistic moods.
- `PaperLib.TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra_sub`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra_conj`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra_compl`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra_eq_empty_iff`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra_exists_not_sub_of_conj`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra_not_conj_of_forall_sub`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra_sub_antisymm`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra_exists_empty`: bridge from
  `LeibnizCayleyAlgebra` and its characteristic relational laws.
- `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra`,
  `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_sub`,
  `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_conj`,
  `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_compl`,
  `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_sub_iff_catA`,
  `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_sub_compl_iff_catE`,
  `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_conj_iff_catI`,
  `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_conj_compl_iff_catO`,
  `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_sub_iff_toLeibnizCayleyAlgebra`,
  `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_conj_iff_toLeibnizCayleyAlgebra`,
  `PaperLib.TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_conj_self_of_conj`: bridge from
  `BooleanAlgebra` and categorical relation compatibility.
- `PaperLib.TermLogic.Set.instMcCollLaddAlgebra`, `PaperLib.TermLogic.Set.mcCollLadd_sub`,
  `PaperLib.TermLogic.Set.mcCollLadd_conj`, `PaperLib.TermLogic.Set.mcCollLadd_compl`: power-set
  `Set α` instance and simplification lemmas.
- `PaperLib.TermLogic.exists_mcCollLaddAlgebra_not_conj_self_right`,
  `PaperLib.TermLogic.exists_mcCollLaddAlgebra_conj_and_forall_sub`,
  `PaperLib.TermLogic.exists_mcCollLaddAlgebra_not_from_leibnizCayleyAlgebra`,
  `PaperLib.TermLogic.exists_mcCollLaddAlgebra_not_iso_leibnizCayleyAlgebra`,
  `PaperLib.TermLogic.exists_leibnizCayleyAlgebra_not_conj_self_right`,
  `PaperLib.TermLogic.exists_nonInvolution_leibnizCayleyAlgebra`,
  `PaperLib.TermLogic.exists_nonContradiction_leibnizCayleyAlgebra`,
  `PaperLib.TermLogic.not_forall_conj_self_of_conj`,
  `PaperLib.TermLogic.not_forall_exists_not_sub_of_conj`,
  `PaperLib.TermLogic.not_forall_leibnizCayley_conj_self_of_conj`,
  `PaperLib.TermLogic.not_forall_compl_compl_eq`, `PaperLib.TermLogic.not_forall_mul_self_eq`,
  `PaperLib.TermLogic.not_forall_mul_compl_eq_empty`: strict hierarchy separation witnesses and
  corollaries.

## References

- H. McColl, *The Calculus of Equivalent Statements and Integration Limits*, Proceedings of the
  London Mathematical Society, 1877, DOI `10.1112/plms/s1-9.1.9`.
- D. D. Merrill, *Augustus De Morgan and the Logic of Relations*, Springer, 1990,
  DOI `10.1007/978-94-009-2047-7`.
- A. G. Rodrigues and E. M. Dias, *Proofs of valid categorical syllogisms in one diagrammatic and
  two symbolic axiomatic systems*, 2023, DOI `10.48550/arxiv.2308.12973`.
-/

public section

namespace PaperLib

namespace TermLogic

/-! ### McColl–Ladd Algebras -/

/-- A McColl–Ladd algebra `(α, sub, conj, compl)` models relational term logic with universal
inclusion `sub`, particular conjointness `conj`, and term complementation `compl` satisfying
I-conversion (`conj_symm`), A-transposition (`sub_iff_compl`), E-transposition (`sub_compl_iff`),
Barbara-1 transitivity (`sub_trans`), and Darii-1 monotonicity (`conj_of_conj_of_sub`). -/
@[ext]
class McCollLaddAlgebra (α : Type*) where
  /-- Graph of universal affirmative inclusion `sub b c` ("every `b` is `c`"). -/
  subSet : Set (α × α)
  /-- Graph of particular affirmative conjointness `conj b c` ("some `b` is `c`"). -/
  conjSet : Set (α × α)
  /-- Term complementation (negation) operation on `α`. -/
  compl : α → α
  /-- **(ML1)** Simple conversion of conjointness (I-conversion): `conj b c → conj c b`. -/
  conj_symm : ∀ {b c : α}, (b, c) ∈ conjSet → (c, b) ∈ conjSet
  /-- **(ML2)** Contraposition for universal inclusion (A-transposition):
  `sub b c ↔ sub (compl c) (compl b)`. -/
  sub_iff_compl : ∀ b c : α, (b, c) ∈ subSet ↔ (compl c, compl b) ∈ subSet
  /-- **(ML3)** Conversion for universal exclusion (E-transposition):
  `sub b (compl c) ↔ sub c (compl b)`. -/
  sub_compl_iff : ∀ b c : α, (b, compl c) ∈ subSet ↔ (c, compl b) ∈ subSet
  /-- **(ML4)** Transitivity of universal inclusion (Barbara-1):
  `sub b c → sub c d → sub b d`. -/
  sub_trans : ∀ {b c d : α}, (b, c) ∈ subSet → (c, d) ∈ subSet → (b, d) ∈ subSet
  /-- **(ML5)** Covariance of conjointness in its right argument (Darii-1):
  `conj b c → sub c d → conj b d`. -/
  conj_of_conj_of_sub : ∀ {b c d : α}, (b, c) ∈ conjSet → (c, d) ∈ subSet → (b, d) ∈ conjSet

/-- Universal affirmative inclusion relation `sub b c` ("every `b` is `c`"), defined as
`(b, c) ∈ subSet`. -/
abbrev McCollLaddAlgebra.sub {α : Type*} [McCollLaddAlgebra α] (b c : α) : Prop :=
  (b, c) ∈ McCollLaddAlgebra.subSet

/-- Particular affirmative conjointness relation `conj b c` ("some `b` is `c`"), defined as
`(b, c) ∈ conjSet`. -/
abbrev McCollLaddAlgebra.conj {α : Type*} [McCollLaddAlgebra α] (b c : α) : Prop :=
  (b, c) ∈ McCollLaddAlgebra.conjSet

/-! ### Calculus of McColl–Ladd Algebras -/

namespace McCollLaddAlgebra

section Calculus

variable {α : Type*} [McCollLaddAlgebra α]

/-- Symmetry equivalence of conjointness: `conj b c ↔ conj c b`. -/
theorem conj_comm (b c : α) : conj b c ↔ conj c b :=
  ⟨conj_symm, conj_symm⟩

/-- **(ML6)** Covariance of conjointness in its left argument (Disamis-3): if `conj c b` and
`sub c d`, then `conj d b`. -/
theorem conj_of_sub_of_conj {b c d : α} (hcb : conj c b) (hcd : sub c d) : conj d b :=
  conj_symm (conj_of_conj_of_sub (conj_symm hcb) hcd)

/-- Affirmative subalternation under inhabited subject: if `conj b b` and `sub b c`, then
`conj b c`. -/
theorem conj_of_self_of_sub {b c : α} (hbb : conj b b) (hbc : sub b c) : conj b c :=
  conj_of_conj_of_sub hbb hbc

/-- Negative subalternation under inhabited subject: if `conj b b` and `sub b (compl c)`, then
`conj b (compl c)`. -/
theorem conj_compl_of_self_of_sub_compl {b c : α} (hbb : conj b b) (hbc : sub b (compl c)) :
    conj b (compl c) :=
  conj_of_conj_of_sub hbb hbc

/-- Double-complement monotonicity of universal inclusion: if `sub b c`, then
`sub (compl (compl b)) (compl (compl c))`. -/
theorem sub_compl_compl {b c : α} (hbc : sub b c) :
    sub (compl (compl b)) (compl (compl c)) :=
  (sub_iff_compl (compl c) (compl b)).mp ((sub_iff_compl b c).mp hbc)

/-- Bilateral monotonicity of conjointness: if `conj a b`, `sub a c`, and `sub b d`, then
`conj c d`. -/
theorem conj_mono {a b c d : α} (hab : conj a b) (hac : sub a c) (hbd : sub b d) :
    conj c d :=
  conj_of_conj_of_sub (conj_of_sub_of_conj hab hac) hbd

/-- First-figure universal negative syllogism (Celarent-1): if `sub b c` and `sub c (compl d)`,
then `sub b (compl d)`. -/
theorem sub_compl_of_sub {b c d : α} (hbc : sub b c) (hcd : sub c (compl d)) :
    sub b (compl d) :=
  sub_trans hbc hcd

/-- First-figure particular negative syllogism (Ferio-1): if `conj b c` and `sub c (compl d)`,
then `conj b (compl d)`. -/
theorem conj_compl_of_conj_of_sub_compl {b c d : α} (hbc : conj b c)
    (hcd : sub c (compl d)) : conj b (compl d) :=
  conj_of_conj_of_sub hbc hcd

/-- Second-figure universal negative syllogism with negative major premise (Cesare-2): if
`sub b (compl c)` and `sub d c`, then `sub d (compl b)`. -/
theorem sub_compl_of_sub_compl {b c d : α} (hbc : sub b (compl c)) (hdc : sub d c) :
    sub d (compl b) :=
  sub_trans hdc ((sub_compl_iff b c).mp hbc)

/-- Second-figure universal negative syllogism with negative minor premise (Camestres-2): if
`sub b c` and `sub d (compl c)`, then `sub b (compl d)`. -/
theorem sub_compl_of_sub_of_sub_compl {b c d : α} (hbc : sub b c)
    (hdc : sub d (compl c)) : sub b (compl d) :=
  sub_trans hbc ((sub_compl_iff d c).mp hdc)

/-- Second-figure particular negative syllogism with negative major premise (Festino-2): if
`conj b c` and `sub d (compl c)`, then `conj b (compl d)`. -/
theorem conj_compl_of_conj_of_sub_compl_right {b c d : α} (hbc : conj b c)
    (hdc : sub d (compl c)) : conj b (compl d) :=
  conj_of_conj_of_sub hbc ((sub_compl_iff d c).mp hdc)

/-- Second-figure particular negative syllogism with negative minor premise (Baroco-2): if
`sub b c` and `conj d (compl c)`, then `conj d (compl b)`. -/
theorem conj_compl_of_conj_compl_of_sub {b c d : α} (hbc : sub b c)
    (hdc : conj d (compl c)) : conj d (compl b) :=
  conj_of_conj_of_sub hdc ((sub_iff_compl b c).mp hbc)

/-- Third-figure affirmative syllogism with inhabited middle term (Darapti-3): if `conj b b`,
`sub b a`, and `sub b c`, then `conj a c`. -/
theorem conj_of_self_of_sub_of_sub {a b c : α} (hbb : conj b b) (hba : sub b a)
    (hbc : sub b c) : conj a c :=
  conj_of_sub_of_conj (conj_of_self_of_sub hbb hbc) hba

/-- Third-figure negative syllogism with inhabited middle term (Felapton-3): if `conj b b`,
`sub b a`, and `sub b (compl c)`, then `conj a (compl c)`. -/
theorem conj_compl_of_self_of_sub_of_sub_compl {a b c : α} (hbb : conj b b)
    (hba : sub b a) (hbc : sub b (compl c)) : conj a (compl c) :=
  conj_of_sub_of_conj (conj_compl_of_self_of_sub_compl hbb hbc) hba

/-- Fourth-figure universal negative syllogism (Camenes-4): if `sub b c` and `sub c (compl d)`,
then `sub d (compl b)`. -/
theorem sub_compl_of_sub_of_sub_compl_trans {b c d : α} (hbc : sub b c)
    (hcd : sub c (compl d)) : sub d (compl b) :=
  (sub_compl_iff b d).mp (sub_trans hbc hcd)

/-- Fourth-figure particular negative syllogism with particular minor premise (Fresison-4): if
`sub b (compl c)` and `conj c d`, then `conj d (compl b)`. -/
theorem conj_of_sub_compl_of_conj {b c d : α} (hbc : sub b (compl c)) (hcd : conj c d) :
    conj d (compl b) :=
  conj_of_conj_of_sub (conj_symm hcd) ((sub_compl_iff b c).mp hbc)

/-- Fourth-figure particular negative syllogism with inhabited middle term (Fesapo-4): if
`conj c c`, `sub b (compl c)`, and `sub c d`, then `conj d (compl b)`. -/
theorem conj_compl_of_self_of_sub_compl_of_sub {b c d : α} (hcc : conj c c)
    (hbc : sub b (compl c)) (hcd : sub c d) : conj d (compl b) :=
  conj_of_sub_compl_of_conj hbc (conj_of_self_of_sub hcc hcd)

end Calculus

end McCollLaddAlgebra

/-! ### Leibniz–Cayley, Boolean, and Power-Set Bridges -/

namespace LeibnizCayleyAlgebra

/-- Every `LeibnizCayleyAlgebra` induces a `McCollLaddAlgebra` via `sub b c := (mul b c = b)`,
`conj b c := (mul b c ≠ empty)`, and `compl := compl`. Exposed as an `@[instance_reducible] def`
rather than a global instance to avoid typeclass diamonds. -/
@[expose, instance_reducible]
def toMcCollLaddAlgebra {α : Type*} [LeibnizCayleyAlgebra α] : McCollLaddAlgebra α where
  subSet := {p | mul p.1 p.2 = p.1}
  conjSet := {p | mul p.1 p.2 ≠ empty}
  compl := compl
  conj_symm {_ _} h := by dsimp at h ⊢; rwa [mul_comm]
  sub_iff_compl := mul_eq_self_iff_compl
  sub_compl_iff := mul_compl_eq_self_iff
  sub_trans {_ _ _} hbc hcd := mul_eq_self_trans hbc hcd
  conj_of_conj_of_sub {_ _ _} hbc hcd := mul_ne_empty_of_mul_eq_self_right hbc hcd

/-- Projection lemma for `McCollLaddAlgebra.sub` on
`LeibnizCayleyAlgebra.toMcCollLaddAlgebra`. -/
@[simp]
theorem toMcCollLaddAlgebra_sub {α : Type*} [LeibnizCayleyAlgebra α] (b c : α) :
    @McCollLaddAlgebra.sub α toMcCollLaddAlgebra b c ↔ mul b c = b := Iff.rfl

/-- Projection lemma for `McCollLaddAlgebra.conj` on
`LeibnizCayleyAlgebra.toMcCollLaddAlgebra`. -/
@[simp]
theorem toMcCollLaddAlgebra_conj {α : Type*} [LeibnizCayleyAlgebra α] (b c : α) :
    @McCollLaddAlgebra.conj α toMcCollLaddAlgebra b c ↔ mul b c ≠ empty := Iff.rfl

/-- Projection lemma for `McCollLaddAlgebra.compl` on
`LeibnizCayleyAlgebra.toMcCollLaddAlgebra`. -/
@[simp]
theorem toMcCollLaddAlgebra_compl {α : Type*} [LeibnizCayleyAlgebra α] (b : α) :
    @McCollLaddAlgebra.compl α toMcCollLaddAlgebra b = compl b := rfl

/-- In the `McCollLaddAlgebra` induced by a `LeibnizCayleyAlgebra`, an element equals `empty` if
and only if it is universally included in every element. -/
theorem toMcCollLaddAlgebra_eq_empty_iff {α : Type*} [LeibnizCayleyAlgebra α] (c : α) :
    c = empty ↔ ∀ d : α, @McCollLaddAlgebra.sub α toMcCollLaddAlgebra c d :=
  ⟨fun hc d ↦ by rw [toMcCollLaddAlgebra_sub, hc, empty_mul],
   fun h ↦ (mul_empty_eq_self_iff c).mp (h empty)⟩

/-- In the `McCollLaddAlgebra` induced by a `LeibnizCayleyAlgebra`, right factor non-emptiness
(`mul b c ≠ empty → c ≠ empty`) translates into the relational law
`conj b c → ∃ d, ¬ sub c d`. -/
theorem toMcCollLaddAlgebra_exists_not_sub_of_conj {α : Type*} [LeibnizCayleyAlgebra α]
    {b c : α} (hbc : @McCollLaddAlgebra.conj α toMcCollLaddAlgebra b c) :
    ∃ d : α, ¬ @McCollLaddAlgebra.sub α toMcCollLaddAlgebra c d :=
  ⟨empty, fun h ↦ mul_ne_empty_right hbc ((mul_empty_eq_self_iff c).mp h)⟩

/-- In the `McCollLaddAlgebra` induced by a `LeibnizCayleyAlgebra`, a bottom element
(`∀ d, sub c d`) cannot be conjoint with any element. -/
theorem toMcCollLaddAlgebra_not_conj_of_forall_sub {α : Type*} [LeibnizCayleyAlgebra α]
    {b c : α} (hc : ∀ d : α, @McCollLaddAlgebra.sub α toMcCollLaddAlgebra c d) :
    ¬ @McCollLaddAlgebra.conj α toMcCollLaddAlgebra b c :=
  fun hbc ↦
    let ⟨d, hd⟩ := toMcCollLaddAlgebra_exists_not_sub_of_conj hbc
    hd (hc d)

/-- In the `McCollLaddAlgebra` induced by a `LeibnizCayleyAlgebra`, universal inclusion `sub` is
antisymmetric. -/
theorem toMcCollLaddAlgebra_sub_antisymm {α : Type*} [LeibnizCayleyAlgebra α]
    {b c : α} (hbc : @McCollLaddAlgebra.sub α toMcCollLaddAlgebra b c)
    (hcb : @McCollLaddAlgebra.sub α toMcCollLaddAlgebra c b) : b = c := by
  rw [toMcCollLaddAlgebra_sub] at hbc hcb
  rw [← hbc, mul_comm, hcb]

/-- In the `McCollLaddAlgebra` induced by a `LeibnizCayleyAlgebra`, `empty` is a bottom element
for `sub` that is disjoint from every element under `conj`, and `compl empty` is a top element
for `sub`. -/
theorem toMcCollLaddAlgebra_exists_empty {α : Type*} [LeibnizCayleyAlgebra α] :
    ∃ e : α,
      (∀ d : α, @McCollLaddAlgebra.sub α toMcCollLaddAlgebra e d) ∧
      (∀ d : α, @McCollLaddAlgebra.sub α toMcCollLaddAlgebra d
        (@McCollLaddAlgebra.compl α toMcCollLaddAlgebra e)) ∧
      (∀ b : α, ¬ @McCollLaddAlgebra.conj α toMcCollLaddAlgebra b e) :=
  ⟨empty, fun d ↦ empty_mul d, fun d ↦ mul_compl_empty d,
   fun b h ↦ h (mul_empty b)⟩

end LeibnizCayleyAlgebra

namespace BooleanAlgebra

/-- Canonical `McCollLaddAlgebra` structure on any `BooleanAlgebra B`, interpreting inclusion
`sub` as lattice order `(· ≤ ·)`, conjointness `conj` as `PaperLib.BooleanAlgebra.Conjoint`, and
complementation `compl` as Boolean complement `compl`. Exposed as an
`@[instance_reducible] def` rather than a global instance to avoid typeclass diamonds. -/
@[expose, instance_reducible]
def toMcCollLaddAlgebra {B : Type*} [BooleanAlgebra B] : McCollLaddAlgebra B where
  subSet := {p | p.1 ≤ p.2}
  conjSet := {p | PaperLib.BooleanAlgebra.Conjoint p.1 p.2}
  compl := compl
  conj_symm {_ _} h := PaperLib.BooleanAlgebra.conjoint_comm.mp h
  sub_iff_compl _ _ := compl_le_compl_iff_le.symm
  sub_compl_iff _ _ := le_compl_iff_le_compl
  sub_trans {_ _ _} hbc hcd := le_trans hbc hcd
  conj_of_conj_of_sub {b _ _} hbc hcd :=
    ne_bot_of_le_ne_bot hbc (inf_le_inf_left b hcd)

/-- Evaluation of `McCollLaddAlgebra.sub` on `BooleanAlgebra.toMcCollLaddAlgebra`. -/
@[simp]
theorem toMcCollLaddAlgebra_sub {B : Type*} [BooleanAlgebra B] (b c : B) :
    @McCollLaddAlgebra.sub B toMcCollLaddAlgebra b c ↔ b ≤ c := Iff.rfl

/-- Evaluation of `McCollLaddAlgebra.conj` on `BooleanAlgebra.toMcCollLaddAlgebra`. -/
@[simp]
theorem toMcCollLaddAlgebra_conj {B : Type*} [BooleanAlgebra B] (b c : B) :
    @McCollLaddAlgebra.conj B toMcCollLaddAlgebra b c ↔
      PaperLib.BooleanAlgebra.Conjoint b c := Iff.rfl

/-- Evaluation of `McCollLaddAlgebra.compl` on `BooleanAlgebra.toMcCollLaddAlgebra`. -/
@[simp]
theorem toMcCollLaddAlgebra_compl {B : Type*} [BooleanAlgebra B] (b : B) :
    @McCollLaddAlgebra.compl B toMcCollLaddAlgebra b = bᶜ := rfl

/-- On any `BooleanAlgebra B`, `McCollLaddAlgebra.sub` agrees with De Morgan's universal
affirmative relation `PaperLib.TermLogic.CatA`. -/
theorem toMcCollLaddAlgebra_sub_iff_catA {B : Type*} [BooleanAlgebra B] (b c : B) :
    @McCollLaddAlgebra.sub B toMcCollLaddAlgebra b c ↔ CatA b c :=
  catA_iff_le.symm

/-- On any `BooleanAlgebra B`, `McCollLaddAlgebra.sub b (compl c)` agrees with De Morgan's
universal negative relation `PaperLib.TermLogic.CatE`. -/
theorem toMcCollLaddAlgebra_sub_compl_iff_catE {B : Type*} [BooleanAlgebra B] (b c : B) :
    @McCollLaddAlgebra.sub B toMcCollLaddAlgebra b
      (@McCollLaddAlgebra.compl B toMcCollLaddAlgebra c) ↔ CatE b c := by
  rw [toMcCollLaddAlgebra_sub, toMcCollLaddAlgebra_compl, catE_iff_disjoint,
    le_compl_iff_disjoint_right]

/-- On any `BooleanAlgebra B`, `McCollLaddAlgebra.conj` agrees with De Morgan's particular
affirmative relation `PaperLib.TermLogic.CatI`. -/
theorem toMcCollLaddAlgebra_conj_iff_catI {B : Type*} [BooleanAlgebra B] (b c : B) :
    @McCollLaddAlgebra.conj B toMcCollLaddAlgebra b c ↔ CatI b c :=
  Iff.rfl

/-- On any `BooleanAlgebra B`, `McCollLaddAlgebra.conj b (compl c)` agrees with De Morgan's
particular negative relation `PaperLib.TermLogic.CatO`. -/
theorem toMcCollLaddAlgebra_conj_compl_iff_catO {B : Type*} [BooleanAlgebra B] (b c : B) :
    @McCollLaddAlgebra.conj B toMcCollLaddAlgebra b
      (@McCollLaddAlgebra.compl B toMcCollLaddAlgebra c) ↔ CatO b c :=
  Iff.rfl

/-- On any `BooleanAlgebra B`, `BooleanAlgebra.toMcCollLaddAlgebra` and the `McCollLaddAlgebra`
induced by `BooleanAlgebra.toLeibnizCayleyAlgebra` agree on `sub`. -/
theorem toMcCollLaddAlgebra_sub_iff_toLeibnizCayleyAlgebra {B : Type*}
    [BooleanAlgebra B] (b c : B) :
    @McCollLaddAlgebra.sub B toMcCollLaddAlgebra b c ↔
      @McCollLaddAlgebra.sub B
        (@LeibnizCayleyAlgebra.toMcCollLaddAlgebra B toLeibnizCayleyAlgebra) b c :=
  inf_eq_left.symm

/-- On any `BooleanAlgebra B`, `BooleanAlgebra.toMcCollLaddAlgebra` and the `McCollLaddAlgebra`
induced by `BooleanAlgebra.toLeibnizCayleyAlgebra` agree on `conj`. -/
theorem toMcCollLaddAlgebra_conj_iff_toLeibnizCayleyAlgebra {B : Type*}
    [BooleanAlgebra B] (b c : B) :
    @McCollLaddAlgebra.conj B toMcCollLaddAlgebra b c ↔
      @McCollLaddAlgebra.conj B
        (@LeibnizCayleyAlgebra.toMcCollLaddAlgebra B toLeibnizCayleyAlgebra) b c :=
  Iff.rfl

/-- On any `BooleanAlgebra B`, `conj b c` entails self-conjointness `conj c c` (via idempotence
of meet). -/
theorem toMcCollLaddAlgebra_conj_self_of_conj {B : Type*} [BooleanAlgebra B] {b c : B}
    (hbc : @McCollLaddAlgebra.conj B toMcCollLaddAlgebra b c) :
    @McCollLaddAlgebra.conj B toMcCollLaddAlgebra c c := by
  rw [toMcCollLaddAlgebra_conj, PaperLib.BooleanAlgebra.conjoint_iff] at hbc ⊢
  rw [inf_idem]
  intro hc
  exact hbc (by rw [hc, inf_bot_eq])

end BooleanAlgebra

namespace Set

/-- Canonical `McCollLaddAlgebra` instance on the power-set Boolean algebra `Set α`, with
inclusion `s ⊆ t`, conjointness `(s ∩ t).Nonempty`, and complement `sᶜ`. -/
instance instMcCollLaddAlgebra {α : Type*} : McCollLaddAlgebra (Set α) where
  subSet := {p | p.1 ⊆ p.2}
  conjSet := {p | (p.1 ∩ p.2).Nonempty}
  compl := compl
  conj_symm {_ _} h := by dsimp at h ⊢; rwa [_root_.Set.inter_comm]
  sub_iff_compl _ _ := _root_.Set.compl_subset_compl.symm
  sub_compl_iff _ _ := _root_.Set.subset_compl_comm
  sub_trans {_ _ _} hbc hcd := _root_.Set.Subset.trans hbc hcd
  conj_of_conj_of_sub {b _ _} hbc hcd := hbc.mono (_root_.Set.inter_subset_inter_right b hcd)

/-- In `Set α`, `McCollLaddAlgebra.sub s t` holds if and only if `s ⊆ t`. -/
@[simp]
theorem mcCollLadd_sub {α : Type*} (s t : Set α) :
    McCollLaddAlgebra.sub s t ↔ s ⊆ t := Iff.rfl

/-- In `Set α`, `McCollLaddAlgebra.conj s t` holds if and only if `(s ∩ t).Nonempty`. -/
@[simp]
theorem mcCollLadd_conj {α : Type*} (s t : Set α) :
    McCollLaddAlgebra.conj s t ↔ (s ∩ t).Nonempty := Iff.rfl

/-- In `Set α`, `McCollLaddAlgebra.compl s` is set complement `sᶜ`. -/
@[simp]
theorem mcCollLadd_compl {α : Type*} (s : Set α) :
    McCollLaddAlgebra.compl s = sᶜ := rfl

/-- In `Set α`, universal negative exclusion `McCollLaddAlgebra.sub s (compl t)` coincides
with `Disjoint s t`. -/
theorem mcCollLadd_sub_compl_iff {α : Type*} (s t : Set α) :
    McCollLaddAlgebra.sub s (McCollLaddAlgebra.compl t) ↔ Disjoint s t :=
  _root_.Set.subset_compl_iff_disjoint_right

/-- In `Set α`, particular negative inclusion `McCollLaddAlgebra.conj s (compl t)` coincides
with `(s \ t).Nonempty`. -/
theorem mcCollLadd_conj_compl_iff {α : Type*} (s t : Set α) :
    McCollLaddAlgebra.conj s (McCollLaddAlgebra.compl t) ↔ (s \ t).Nonempty := by
  rw [mcCollLadd_conj, mcCollLadd_compl, _root_.Set.sdiff_eq]

end Set

/-! ### Strict Expressiveness Hierarchy Witnesses -/

@[instance_reducible]
private def boolJoinConjMcCollLadd : McCollLaddAlgebra Bool where
  subSet := {p | p.1 ≤ p.2}
  conjSet := {p | p.1 = true ∨ p.2 = true}
  compl := not
  conj_symm := fun {b c} h ↦ by dsimp at h ⊢; revert b c h; decide
  sub_iff_compl := by intro b c; dsimp; revert b c; decide
  sub_compl_iff := by intro b c; dsimp; revert b c; decide
  sub_trans := fun {b c d} hbc hcd ↦ by dsimp at hbc hcd ⊢; revert b c d hbc hcd; decide
  conj_of_conj_of_sub := fun {b c d} hbc hcd ↦ by
    dsimp at hbc hcd ⊢; revert b c d hbc hcd; decide

private def fin4Mul : Fin 4 → Fin 4 → Fin 4
  | 3, c => c
  | b, 3 => b
  | _, _ => 0

private def fin4Compl : Fin 4 → Fin 4
  | 0 => 3
  | 3 => 0
  | 1 => 2
  | 2 => 2

@[instance_reducible]
private def fin4LeibnizCayley : LeibnizCayleyAlgebra (Fin 4) where
  mul := fin4Mul
  compl := fin4Compl
  empty := 0
  mul_comm := by decide
  mul_assoc := by decide
  mul_ne_empty_right := fun {b c} h hc ↦ by revert b c h hc; decide
  mul_eq_self_iff_compl := by decide
  mul_compl_eq_self_iff := by decide

/-- Failure of right self-conjointness `conj b c → conj c c` in `McCollLaddAlgebra`: on `Bool`
equipped with standard inclusion `(· ≤ ·)`, complementation `not`, and join-nonemptiness
`conj b c := (b = true ∨ c = true)`, all axioms of `McCollLaddAlgebra` hold while
`conj true false` holds and `conj false false` fails. Note that `conj b c → conj c c` holds in
every `BooleanAlgebra` (`BooleanAlgebra.toMcCollLaddAlgebra_conj_self_of_conj`), but already fails
in non-idempotent `LeibnizCayleyAlgebra` (`exists_leibnizCayleyAlgebra_not_conj_self_right`). -/
theorem exists_mcCollLaddAlgebra_not_conj_self_right :
    ∃ M : McCollLaddAlgebra Bool,
      ∃ b c : Bool,
        @McCollLaddAlgebra.conj Bool M b c ∧ ¬ @McCollLaddAlgebra.conj Bool M c c :=
  ⟨boolJoinConjMcCollLadd, true, false, Or.inl rfl, by rintro (h | h) <;> cases h⟩

/-- Separation witness for $\mathrm{ML} < \mathrm{LC}$: on `Bool` equipped with standard
inclusion `(· ≤ ·)`, complementation `not`, and join-nonemptiness
`conj b c := (b = true ∨ c = true)`, all axioms of `McCollLaddAlgebra` hold while
`conj true false` holds and `∀ d, sub false d` holds (so `false` is a bottom element for `sub`
that is nonetheless conjoint with `true`). In contrast, `conj b c → ∃ d, ¬ sub c d` holds in the
`McCollLaddAlgebra` induced by every `LeibnizCayleyAlgebra`
(`LeibnizCayleyAlgebra.toMcCollLaddAlgebra_exists_not_sub_of_conj`). -/
theorem exists_mcCollLaddAlgebra_conj_and_forall_sub :
    ∃ M : McCollLaddAlgebra Bool,
      ∃ b c : Bool,
        @McCollLaddAlgebra.conj Bool M b c ∧
        ∀ d : Bool, @McCollLaddAlgebra.sub Bool M c d :=
  ⟨boolJoinConjMcCollLadd, true, false, Or.inl rfl, fun d ↦ Bool.false_le d⟩

/-- Strict separation $\mathrm{ML} < \mathrm{LC}$ (non-realizability on `Bool`): there exists a
finite `McCollLaddAlgebra` on `Bool` that is not equal to `L.toMcCollLaddAlgebra` for any
`LeibnizCayleyAlgebra Bool` `L`. -/
theorem exists_mcCollLaddAlgebra_not_from_leibnizCayleyAlgebra :
    ∃ M : McCollLaddAlgebra Bool,
      ∀ L : LeibnizCayleyAlgebra Bool, L.toMcCollLaddAlgebra ≠ M := by
  refine ⟨boolJoinConjMcCollLadd, fun L hL ↦ ?_⟩
  have hbc : @McCollLaddAlgebra.conj Bool L.toMcCollLaddAlgebra true false := by
    rw [hL]
    exact Or.inl rfl
  obtain ⟨d, hd⟩ :=
    @LeibnizCayleyAlgebra.toMcCollLaddAlgebra_exists_not_sub_of_conj Bool L true false hbc
  rw [hL] at hd
  exact hd (Bool.false_le d)

/-- Strict separation $\mathrm{ML} < \mathrm{LC}$ (non-realizability up to isomorphism): there
exists a finite `McCollLaddAlgebra` on `Bool` whose `(sub, conj)` relational structure is not
isomorphic to `LeibnizCayleyAlgebra.toMcCollLaddAlgebra` for any `LeibnizCayleyAlgebra` on any
type `β`. -/
theorem exists_mcCollLaddAlgebra_not_iso_leibnizCayleyAlgebra :
    ∃ M : McCollLaddAlgebra Bool,
      ∀ (β : Type*) [LeibnizCayleyAlgebra β] (e : β ≃ Bool),
        ¬ ((∀ x y, @McCollLaddAlgebra.sub β LeibnizCayleyAlgebra.toMcCollLaddAlgebra x y ↔
              @McCollLaddAlgebra.sub Bool M (e x) (e y)) ∧
           (∀ x y, @McCollLaddAlgebra.conj β LeibnizCayleyAlgebra.toMcCollLaddAlgebra x y ↔
              @McCollLaddAlgebra.conj Bool M (e x) (e y))) := by
  refine ⟨boolJoinConjMcCollLadd, fun β _ e ⟨hsub, hconj⟩ ↦ ?_⟩
  have hbc : @McCollLaddAlgebra.conj β LeibnizCayleyAlgebra.toMcCollLaddAlgebra
      (e.symm true) (e.symm false) := by
    rw [hconj, e.apply_symm_apply, e.apply_symm_apply]
    exact Or.inl rfl
  obtain ⟨d, hd⟩ := LeibnizCayleyAlgebra.toMcCollLaddAlgebra_exists_not_sub_of_conj hbc
  exact hd ((hsub _ _).mpr (by rw [e.apply_symm_apply]; exact Bool.false_le (e d)))

/-- Separation witness for $\mathrm{LC} < \mathrm{BL}$ (failure of right self-conjointness): in
the 4-element `LeibnizCayleyAlgebra` on `Fin 4`, `mul 3 1 = 1 ≠ 0` so `conj 3 1` holds in
`toMcCollLaddAlgebra`, yet `mul 1 1 = 0` so `conj 1 1` fails. Thus `conj b c → conj c c` fails
even in `LeibnizCayleyAlgebra` (separating `LC` from `BL`, not `ML` from `LC`). -/
theorem exists_leibnizCayleyAlgebra_not_conj_self_right :
    ∃ L : LeibnizCayleyAlgebra (Fin 4),
      ∃ b c : Fin 4,
        @McCollLaddAlgebra.conj (Fin 4) L.toMcCollLaddAlgebra b c ∧
        ¬ @McCollLaddAlgebra.conj (Fin 4) L.toMcCollLaddAlgebra c c :=
  ⟨fin4LeibnizCayley, 3, 1,
    by rw [@LeibnizCayleyAlgebra.toMcCollLaddAlgebra_conj (Fin 4) fin4LeibnizCayley]; decide,
    by rw [@LeibnizCayleyAlgebra.toMcCollLaddAlgebra_conj (Fin 4) fin4LeibnizCayley]; decide⟩

/-- Separation witness for $\mathrm{LC} < \mathrm{BL}$ (failure of double complementation and
idempotence): on `Fin 4` with absorbing `0`, identity `3`, `{1, 2}` product `0`, and
complementation `0' = 3, 3' = 0, 1' = 2, 2' = 2`, all axioms of `LeibnizCayleyAlgebra` hold while
`compl (compl 1) = 2 ≠ 1` and `mul 1 1 = 0 ≠ 1`. -/
theorem exists_nonInvolution_leibnizCayleyAlgebra :
    ∃ L : LeibnizCayleyAlgebra (Fin 4),
      (∃ b : Fin 4,
        @LeibnizCayleyAlgebra.compl (Fin 4) L
          (@LeibnizCayleyAlgebra.compl (Fin 4) L b) ≠ b) ∧
      (∃ b : Fin 4, @LeibnizCayleyAlgebra.mul (Fin 4) L b b ≠ b) :=
  ⟨fin4LeibnizCayley, ⟨1, by decide⟩, ⟨1, by decide⟩⟩

/-- Separation witness for $\mathrm{LC} < \mathrm{BL}$ (failure of non-contradiction): on the
three-element chain `Fin 3` with `mul := min`, `empty := 0`, and `compl b := 2 - b`, all axioms
of `LeibnizCayleyAlgebra` hold while `mul 1 (compl 1) = 1 ≠ 0`. -/
theorem exists_nonContradiction_leibnizCayleyAlgebra :
    ∃ L : LeibnizCayleyAlgebra (Fin 3),
      ∃ b : Fin 3,
        @LeibnizCayleyAlgebra.mul (Fin 3) L b
          (@LeibnizCayleyAlgebra.compl (Fin 3) L b) ≠
          @LeibnizCayleyAlgebra.empty (Fin 3) L := by
  let L : LeibnizCayleyAlgebra (Fin 3) :=
    { mul := min
      compl := fun b ↦ 2 - b
      empty := 0
      mul_comm := by decide
      mul_assoc := by decide
      mul_ne_empty_right := fun {b c} h hc ↦ by revert b c h hc; decide
      mul_eq_self_iff_compl := by decide
      mul_compl_eq_self_iff := by decide }
  exact ⟨L, 1, by decide⟩

/-- In a general `McCollLaddAlgebra`, `conj b c` does not entail `conj c c` (a law that holds in
every `BooleanAlgebra`, but fails already in `LeibnizCayleyAlgebra`). -/
theorem not_forall_conj_self_of_conj :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b c : α),
      McCollLaddAlgebra.conj b c → McCollLaddAlgebra.conj c c := by
  intro h
  obtain ⟨M, b, c, hbc, hcc⟩ := exists_mcCollLaddAlgebra_not_conj_self_right
  exact hcc (@h Bool M b c hbc)

/-- In a general `McCollLaddAlgebra`, `conj b c` does not entail `∃ d, ¬ sub c d` (whereas every
`McCollLaddAlgebra` induced by a `LeibnizCayleyAlgebra` satisfies
`LeibnizCayleyAlgebra.toMcCollLaddAlgebra_exists_not_sub_of_conj`), strictly separating
$\mathrm{ML}$ from $\mathrm{LC}$. -/
theorem not_forall_exists_not_sub_of_conj :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b c : α),
      McCollLaddAlgebra.conj b c → ∃ d : α, ¬ McCollLaddAlgebra.sub c d := by
  intro h
  obtain ⟨M, b, c, hbc, hc⟩ := exists_mcCollLaddAlgebra_conj_and_forall_sub
  obtain ⟨d, hd⟩ := @h Bool M b c hbc
  exact hd (hc d)

/-- In the `McCollLaddAlgebra` induced by a general `LeibnizCayleyAlgebra`, `conj b c` does not
entail `conj c c` (separating $\mathrm{LC}$ from $\mathrm{BL}$). -/
theorem not_forall_leibnizCayley_conj_self_of_conj :
    ¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b c : α),
      @McCollLaddAlgebra.conj α LeibnizCayleyAlgebra.toMcCollLaddAlgebra b c →
      @McCollLaddAlgebra.conj α LeibnizCayleyAlgebra.toMcCollLaddAlgebra c c := by
  intro h
  obtain ⟨L, b, c, hbc, hcc⟩ := exists_leibnizCayleyAlgebra_not_conj_self_right
  exact hcc (@h (Fin 4) L b c hbc)

/-- In a general `LeibnizCayleyAlgebra`, double complementation `compl (compl b) = b` does not
hold. -/
theorem not_forall_compl_compl_eq :
    ¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b : α),
      LeibnizCayleyAlgebra.compl (LeibnizCayleyAlgebra.compl b) = b := by
  intro h
  obtain ⟨L, ⟨b, hb⟩, _⟩ := exists_nonInvolution_leibnizCayleyAlgebra
  exact hb (@h (Fin 4) L b)

/-- In a general `LeibnizCayleyAlgebra`, idempotence `mul b b = b` does not hold. -/
theorem not_forall_mul_self_eq :
    ¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b : α),
      LeibnizCayleyAlgebra.mul b b = b := by
  intro h
  obtain ⟨L, _, ⟨b, hb⟩⟩ := exists_nonInvolution_leibnizCayleyAlgebra
  exact hb (@h (Fin 4) L b)

/-- In a general `LeibnizCayleyAlgebra`, non-contradiction `mul b (compl b) = empty` does not
hold. -/
theorem not_forall_mul_compl_eq_empty :
    ¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b : α),
      LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.compl b) =
        LeibnizCayleyAlgebra.empty := by
  intro h
  obtain ⟨L, b, hb⟩ := exists_nonContradiction_leibnizCayleyAlgebra
  exact hb (@h (Fin 3) L b)

end TermLogic

end PaperLib
