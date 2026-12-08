module

public import Mathlib.Computability.MyhillNerode
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Deterministic Finite Automata, the Myhill–Nerode Congruence, and State Minimization

This module develops extended word transition semantics for deterministic finite automata (`DFA`),
Brzozowski left residuals (`Language.leftQuotient`), the Myhill–Nerode syntactic congruence
(`PaperLib.Automata.NerodeCongruence`), the canonical minimal quotient automaton
(`Language.nerodeDFA`) on `PaperLib.Automata.NerodeQuotient` together with its state-index
minimality bounds, and universe-polymorphic product automata (`DFA.prod`, `DFA.prodInter`,
`DFA.prodUnion`, `DFA.sdiff`) witnessing closure of regular languages under Boolean operations
including set difference (`Language.IsRegular.sub`).

## Main declarations

* `DFA.ext`, `DFA.eval_append`, `DFA.acceptsFrom_evalFrom`, `DFA.mem_accepts_append_iff`:
  extensionality of `DFA`s and word-concatenation homomorphism identities for extended transition
  evaluation and acceptance.
* `Language.nil_mem_leftQuotient_iff`, `PaperLib.Automata.NerodeCongruence`,
  `PaperLib.Automata.NerodeCongruence.append_right`: empty-word characterization of left quotients,
  the Nerode congruence equating words with identical left quotients, and right-invariance under
  word concatenation.
* `Language.nerodeSetoid`, `PaperLib.Automata.NerodeQuotient`, `Language.nerodeQuotientMk`,
  `PaperLib.Automata.NerodeQuotient.out`: the Myhill–Nerode quotient state space of words modulo
  the Nerode congruence, with canonical quotient projection and chosen representatives.
* `Language.nerodeDFA`, `Language.nerodeDFA_evalFrom`, `Language.nerodeDFA_accepts`:
  the canonical Myhill–Nerode quotient `DFA` on `PaperLib.Automata.NerodeQuotient` and its
  acceptance theorem.
* `Language.nerodeQuotientToRange`, `Language.nerodeQuotientEquivRange`,
  `Language.reindex_nerodeQuotientEquivRange_nerodeDFA`: canonical equivalence between
  `PaperLib.Automata.NerodeQuotient` and `Set.range L.leftQuotient`, reindexing `Language.nerodeDFA`
  to `Language.toDFA`.
* `Language.reachableToNerodeQuotient`, `Language.nerodeQuotientToState`,
  `Language.nerodeQuotientToState_injective`, `Language.natCard_nerodeQuotient_le_of_accepts_eq`,
  `Language.card_nerodeQuotient_le_of_accepts_eq`, `Language.isRegular_iff_finite_nerodeQuotient`:
  the canonical surjection from reachable states of any recognizing `DFA` onto
  `PaperLib.Automata.NerodeQuotient`, its injective section into the state space, state-cardinality
  minimality bounds, and the Myhill–Nerode regularity characterization.
* `DFA.evalFrom_compl`, `DFA.eval_compl`, `DFA.coe_accepts_compl`: transition evaluation and
  set-difference acceptance characterization of the complement automaton `Mᶜ`.
* `DFA.prod`, `DFA.prodInter`, `DFA.prodUnion`, `DFA.sdiff`, `Language.IsRegular.sub`:
  universe-polymorphic synchronous product `DFA`s for arbitrary acceptance relations, intersection,
  union, and set difference, together with closure of regular languages under set difference.
-/

@[expose] public section

/- Explicit universe `v` is needed to state same-universe bridge theorems connecting the
cross-universe product constructions `DFA.prodInter`, `DFA.prodUnion`, and `DFA.sdiff` to
Mathlib's `DFA.inter` and `DFA.union`, which require both state types to share a universe `v`. -/
universe v

section DFABasic

namespace DFA

variable {α Q : Type*}

/-- Two `DFA`s on the same state space are equal if their transition functions, initial states,
and accepting sets coincide. -/
@[ext]
theorem ext {M₁ M₂ : DFA α Q} (hstep : M₁.step = M₂.step) (hstart : M₁.start = M₂.start)
    (haccept : M₁.accept = M₂.accept) : M₁ = M₂ := by
  cases M₁; cases M₂; cases hstep; cases hstart; cases haccept; rfl

/-- Evaluating `u ++ v` from the initial state of `M` equals evaluating `v` from `M.eval u`. -/
theorem eval_append (M : DFA α Q) (u v : List α) :
    M.eval (u ++ v) = M.evalFrom (M.eval u) v :=
  M.evalFrom_of_append M.start u v

/-- For every `DFA` `M`, state `q`, and word `u`, the language accepted from `M.evalFrom q u` is
the left quotient `(M.acceptsFrom q).leftQuotient u`. -/
theorem acceptsFrom_evalFrom (M : DFA α Q) (q : Q) (u : List α) :
    M.acceptsFrom (M.evalFrom q u) = (M.acceptsFrom q).leftQuotient u := by
  ext v; simp [DFA.mem_acceptsFrom, DFA.evalFrom_of_append]

/-- A concatenated word `u ++ v` is accepted by `M` if and only if `v` is accepted by `M` starting
from `M.eval u`. -/
theorem mem_accepts_append_iff (M : DFA α Q) (u v : List α) :
    u ++ v ∈ M.accepts ↔ v ∈ M.acceptsFrom (M.eval u) := by
  rw [← Language.mem_leftQuotient, Language.leftQuotient_accepts_apply]

end DFA

end DFABasic

section NerodeCongruence

variable {α : Type*}

namespace Language

/-- The empty word `[]` belongs to the left quotient `L.leftQuotient u` if and only if `u ∈ L`. -/
theorem nil_mem_leftQuotient_iff (L : Language α) (u : List α) :
    [] ∈ L.leftQuotient u ↔ u ∈ L := by simp

end Language

namespace PaperLib.Automata

/-- The Nerode congruence on `List α` associated with a language `L`, holding when the left
residual languages `L.leftQuotient u` and `L.leftQuotient v` are equal. -/
def NerodeCongruence (L : Language α) (u v : List α) : Prop :=
  L.leftQuotient u = L.leftQuotient v

/-- If `u` and `v` are Nerode-congruent with respect to `L`, then `u ∈ L ↔ v ∈ L`. -/
theorem NerodeCongruence.mem_iff {L : Language α} {u v : List α}
    (h : NerodeCongruence L u v) : u ∈ L ↔ v ∈ L := by
  have hnil : [] ∈ L.leftQuotient u ↔ [] ∈ L.leftQuotient v := by rw [h]
  simpa using hnil

/-- Reflexivity of `PaperLib.Automata.NerodeCongruence`. -/
@[refl]
theorem NerodeCongruence.refl (L : Language α) (u : List α) : NerodeCongruence L u u := rfl

/-- Symmetry of `PaperLib.Automata.NerodeCongruence`. -/
@[symm]
theorem NerodeCongruence.symm {L : Language α} {u v : List α}
    (h : NerodeCongruence L u v) : NerodeCongruence L v u := Eq.symm h

/-- Transitivity of `PaperLib.Automata.NerodeCongruence`. -/
@[trans]
theorem NerodeCongruence.trans {L : Language α} {u v w : List α}
    (huv : NerodeCongruence L u v) (hvw : NerodeCongruence L v w) :
    NerodeCongruence L u w := Eq.trans huv hvw

/-- Right-invariance of `PaperLib.Automata.NerodeCongruence`: if `NerodeCongruence L u v`, then
`NerodeCongruence L (u ++ z) (v ++ z)` for every word `z : List α`. -/
theorem NerodeCongruence.append_right {L : Language α} {u v : List α}
    (h : NerodeCongruence L u v) (z : List α) :
    NerodeCongruence L (u ++ z) (v ++ z) := by
  simp only [NerodeCongruence, Language.leftQuotient_append] at h ⊢; rw [h]

/-- Right-invariance of `PaperLib.Automata.NerodeCongruence` under appending a single symbol
`a : α`. -/
theorem NerodeCongruence.append_singleton {L : Language α} {u v : List α}
    (h : NerodeCongruence L u v) (a : α) :
    NerodeCongruence L (u ++ [a]) (v ++ [a]) := h.append_right [a]

end PaperLib.Automata

namespace Language

open PaperLib.Automata

/-- Definitional unfolding of `PaperLib.Automata.NerodeCongruence`. -/
theorem nerodeCongruence_def (L : Language α) (u v : List α) :
    NerodeCongruence L u v = (L.leftQuotient u = L.leftQuotient v) := rfl

/-- Two words are Nerode-congruent with respect to `L` iff they have equal left quotients. -/
@[simp, grind =]
theorem nerodeCongruence_iff (L : Language α) {u v : List α} :
    NerodeCongruence L u v ↔ L.leftQuotient u = L.leftQuotient v := Iff.rfl

/-- Pointwise characterization of `PaperLib.Automata.NerodeCongruence`: two words `u` and `v` are
Nerode-congruent with respect to `L` if and only if `u ++ w ∈ L ↔ v ++ w ∈ L` for all suffixes
`w : List α`. -/
theorem nerodeCongruence_iff_forall (L : Language α) {u v : List α} :
    NerodeCongruence L u v ↔ ∀ w : List α, u ++ w ∈ L ↔ v ++ w ∈ L := by
  simp [NerodeCongruence, Language.ext_iff]

/-- `PaperLib.Automata.NerodeCongruence` is an equivalence relation on `List α`. -/
theorem nerodeCongruence_equivalence (L : Language α) : Equivalence (NerodeCongruence L) :=
  ⟨NerodeCongruence.refl L, NerodeCongruence.symm, NerodeCongruence.trans⟩

/-- The setoid on `List α` defined by `PaperLib.Automata.NerodeCongruence`. -/
def nerodeSetoid (L : Language α) : Setoid (List α) where
  r := NerodeCongruence L
  iseqv := L.nerodeCongruence_equivalence

/-- Definitional unfolding of `Language.nerodeSetoid`. -/
theorem nerodeSetoid_def (L : Language α) :
    L.nerodeSetoid = ⟨NerodeCongruence L, L.nerodeCongruence_equivalence⟩ := rfl

/-- Two words are related in `Language.nerodeSetoid` if and only if they satisfy
`PaperLib.Automata.NerodeCongruence`. -/
theorem nerodeSetoid_r (L : Language α) (u v : List α) :
    L.nerodeSetoid.r u v ↔ NerodeCongruence L u v := Iff.rfl

/-- Non-vacuity witness for `PaperLib.Automata.NerodeCongruence`: over any nontrivial alphabet `α`,
there exist a proper nonempty language `L` and two distinct words `u ≠ v` satisfying
`NerodeCongruence L u v`. -/
theorem exists_ne_nerodeCongruence [Nontrivial α] :
    ∃ (L : Language α) (u v : List α), u ≠ v ∧ NerodeCongruence L u v := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨({[a]} : Language α), [b], [a, b], by simp, ?_⟩
  rw [nerodeCongruence_iff_forall]; intro w
  have hmem (x : List α) : x ∈ ({[a]} : Language α) ↔ x = [a] := Iff.rfl
  simp [hmem, hab.symm]

/-- Non-tautology witness for `PaperLib.Automata.NerodeCongruence`: over any nontrivial alphabet
`α`, there exist a language `L` and words `u, v` failing `NerodeCongruence L u v`. -/
theorem exists_not_nerodeCongruence [Nontrivial α] :
    ∃ (L : Language α) (u v : List α), ¬ NerodeCongruence L u v := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  refine ⟨({[a]} : Language α), [], [b], ?_⟩
  rw [nerodeCongruence_iff_forall]
  have hmem (x : List α) : x ∈ ({[a]} : Language α) ↔ x = [a] := Iff.rfl
  intro h; have h1 := (h [a]).mp (by simp [hmem]); simp [hmem] at h1

end Language

end NerodeCongruence

section MyhillNerodeQuotientDFA

variable {α Q : Type*}

namespace PaperLib.Automata

/-- The Myhill–Nerode quotient state space of words over `α` modulo `Language.nerodeSetoid`. -/
def NerodeQuotient (L : Language α) : Type _ := Quotient L.nerodeSetoid

/-- Chosen representative word of an equivalence class `q` in
`PaperLib.Automata.NerodeQuotient`. -/
noncomputable def NerodeQuotient.out {L : Language α} (q : NerodeQuotient L) : List α :=
  Quotient.out q

/-- Definitional unfolding of `PaperLib.Automata.NerodeQuotient.out`. -/
theorem NerodeQuotient.out_def {L : Language α} (q : NerodeQuotient L) :
    q.out = Quotient.out q := rfl

end PaperLib.Automata

namespace Language

open PaperLib.Automata

/-- Definitional unfolding of `PaperLib.Automata.NerodeQuotient`. -/
theorem nerodeQuotient_def (L : Language α) : NerodeQuotient L = Quotient L.nerodeSetoid := rfl

/-- The canonical quotient projection from `List α` onto `PaperLib.Automata.NerodeQuotient`. -/
def nerodeQuotientMk (L : Language α) (u : List α) : NerodeQuotient L :=
  Quotient.mk L.nerodeSetoid u

/-- Definitional unfolding of `Language.nerodeQuotientMk`. -/
theorem nerodeQuotientMk_def (L : Language α) (u : List α) :
    L.nerodeQuotientMk u = Quotient.mk L.nerodeSetoid u := rfl

/-- Two Nerode quotient classes `L.nerodeQuotientMk u` and `L.nerodeQuotientMk v` are equal if and
only if `NerodeCongruence L u v`. -/
@[simp, grind =]
theorem nerodeQuotientMk_eq_iff (L : Language α) {u v : List α} :
    L.nerodeQuotientMk u = L.nerodeQuotientMk v ↔ NerodeCongruence L u v := Quotient.eq

/-- The canonical quotient projection `Language.nerodeQuotientMk` is surjective. -/
theorem nerodeQuotientMk_surjective (L : Language α) :
    Function.Surjective L.nerodeQuotientMk := Quotient.mk_surjective

/-- Projecting `q.out` via `Language.nerodeQuotientMk` recovers `q`. -/
@[simp, grind =]
theorem nerodeQuotientMk_out (L : Language α) (q : NerodeQuotient L) :
    L.nerodeQuotientMk q.out = q := Quotient.out_eq q

/-- The canonical Myhill–Nerode quotient `DFA` on `PaperLib.Automata.NerodeQuotient`, with initial
state `L.nerodeQuotientMk []`, transition mapping `(L.nerodeQuotientMk u, a)` to
`L.nerodeQuotientMk (u ++ [a])`, and accepting set `{q | ∃ u ∈ L, L.nerodeQuotientMk u = q}`. -/
def nerodeDFA (L : Language α) : DFA α (NerodeQuotient L) where
  step q a := Quotient.liftOn q (fun u ↦ L.nerodeQuotientMk (u ++ [a]))
    (fun _ _ huv ↦ Quotient.sound (huv.append_singleton a))
  start := L.nerodeQuotientMk []
  accept := {q | ∃ u ∈ L, L.nerodeQuotientMk u = q}

/-- Definitional unfolding of `Language.nerodeDFA`. -/
theorem nerodeDFA_def (L : Language α) :
    L.nerodeDFA =
      { step := fun q a ↦ Quotient.liftOn q (fun u ↦ L.nerodeQuotientMk (u ++ [a]))
          (fun _ _ huv ↦ Quotient.sound (huv.append_singleton a))
        start := L.nerodeQuotientMk []
        accept := {q | ∃ u ∈ L, L.nerodeQuotientMk u = q} } := rfl

/-- The initial state of `Language.nerodeDFA` is `L.nerodeQuotientMk []`. -/
@[simp, grind =]
theorem nerodeDFA_start (L : Language α) : L.nerodeDFA.start = L.nerodeQuotientMk [] := rfl

/-- The transition function of `Language.nerodeDFA` maps `(L.nerodeQuotientMk u, a)` to
`L.nerodeQuotientMk (u ++ [a])`. -/
@[simp, grind =]
theorem nerodeDFA_step (L : Language α) (u : List α) (a : α) :
    L.nerodeDFA.step (L.nerodeQuotientMk u) a = L.nerodeQuotientMk (u ++ [a]) := rfl

/-- The accepting state set of `Language.nerodeDFA` is `{q | ∃ u ∈ L, L.nerodeQuotientMk u = q}`. -/
theorem nerodeDFA_accept (L : Language α) :
    L.nerodeDFA.accept = {q | ∃ u ∈ L, L.nerodeQuotientMk u = q} := rfl

/-- A quotient state `L.nerodeQuotientMk u` is in `L.nerodeDFA.accept` if and only if `u ∈ L`. -/
@[simp, grind =]
theorem nerodeQuotientMk_mem_accept_nerodeDFA (L : Language α) (u : List α) :
    L.nerodeQuotientMk u ∈ L.nerodeDFA.accept ↔ u ∈ L := by
  simp only [nerodeDFA_accept, Set.mem_ofPred_eq, nerodeQuotientMk_eq_iff]
  exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu.mem_iff.mp hv, fun hu ↦ ⟨u, hu, NerodeCongruence.refl L u⟩⟩

/-- For all words `u, w : List α`, the extended transition function of `Language.nerodeDFA` maps
`(L.nerodeQuotientMk u, w)` to `L.nerodeQuotientMk (u ++ w)`. -/
@[simp, grind =]
theorem nerodeDFA_evalFrom (L : Language α) (u w : List α) :
    L.nerodeDFA.evalFrom (L.nerodeQuotientMk u) w = L.nerodeQuotientMk (u ++ w) := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    simp only [DFA.evalFrom_cons, nerodeDFA_step, ih, List.append_assoc, List.singleton_append]

/-- Evaluating `Language.nerodeDFA` on a word `w` from its initial state yields
`L.nerodeQuotientMk w`. -/
@[simp, grind =]
theorem nerodeDFA_eval (L : Language α) (w : List α) :
    L.nerodeDFA.eval w = L.nerodeQuotientMk w := by simp [DFA.eval]

/-- Every state of `Language.nerodeDFA` is reachable from the initial state. -/
theorem nerodeDFA_eval_surjective (L : Language α) :
    Function.Surjective L.nerodeDFA.eval := fun q ↦
  let ⟨w, hw⟩ := L.nerodeQuotientMk_surjective q; ⟨w, hw ▸ L.nerodeDFA_eval w⟩

/-- The language accepted by `Language.nerodeDFA` starting from `L.nerodeQuotientMk u` is the left
quotient `L.leftQuotient u`. -/
@[simp, grind =]
theorem nerodeDFA_acceptsFrom (L : Language α) (u : List α) :
    L.nerodeDFA.acceptsFrom (L.nerodeQuotientMk u) = L.leftQuotient u := by
  ext w; simp [DFA.mem_acceptsFrom]

/-- The canonical Myhill–Nerode quotient automaton `Language.nerodeDFA` accepts `L`. -/
@[simp, grind =]
theorem nerodeDFA_accepts (L : Language α) : L.nerodeDFA.accepts = L := by
  ext w; simp [DFA.mem_accepts]

/-- The canonical map from `PaperLib.Automata.NerodeQuotient` to `Set.range L.leftQuotient` sending
`L.nerodeQuotientMk u` to `⟨L.leftQuotient u, Set.mem_range_self u⟩`. -/
def nerodeQuotientToRange (L : Language α) (q : NerodeQuotient L) : Set.range L.leftQuotient :=
  Quotient.liftOn q (fun u ↦ ⟨L.leftQuotient u, Set.mem_range_self u⟩)
    (fun _ _ huv ↦ Subtype.ext huv)

/-- Definitional unfolding of `Language.nerodeQuotientToRange`. -/
theorem nerodeQuotientToRange_def (L : Language α) (q : NerodeQuotient L) :
    L.nerodeQuotientToRange q =
      Quotient.liftOn (s := L.nerodeSetoid) q
        (fun u ↦ (⟨L.leftQuotient u, Set.mem_range_self u⟩ : Set.range L.leftQuotient))
        (fun _ _ huv ↦ Subtype.ext huv) := rfl

/-- Evaluating `Language.nerodeQuotientToRange` on `L.nerodeQuotientMk u` returns
`⟨L.leftQuotient u, Set.mem_range_self u⟩`. -/
@[simp, grind =]
theorem nerodeQuotientToRange_mk (L : Language α) (u : List α) :
    L.nerodeQuotientToRange (L.nerodeQuotientMk u) =
      ⟨L.leftQuotient u, Set.mem_range_self u⟩ := rfl

/-- The canonical map `Language.nerodeQuotientToRange` is bijective. -/
theorem nerodeQuotientToRange_bijective (L : Language α) :
    Function.Bijective L.nerodeQuotientToRange := by
  refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦ Quotient.sound (Subtype.ext_iff.mp h),
    fun s ↦ ?_⟩
  obtain ⟨u, hu⟩ := Set.mem_range.mp s.prop
  exact ⟨L.nerodeQuotientMk u, Subtype.ext hu⟩

/-- The canonical equivalence between `PaperLib.Automata.NerodeQuotient` and
`Set.range L.leftQuotient`. -/
noncomputable def nerodeQuotientEquivRange (L : Language α) :
    NerodeQuotient L ≃ Set.range L.leftQuotient :=
  Equiv.ofBijective L.nerodeQuotientToRange L.nerodeQuotientToRange_bijective

/-- Definitional unfolding of `Language.nerodeQuotientEquivRange`. -/
theorem nerodeQuotientEquivRange_def (L : Language α) :
    L.nerodeQuotientEquivRange =
      Equiv.ofBijective L.nerodeQuotientToRange L.nerodeQuotientToRange_bijective := rfl

/-- Applying `Language.nerodeQuotientEquivRange` to `L.nerodeQuotientMk u` yields `L.leftQuotient u`
bundled in `Set.range L.leftQuotient`. -/
@[simp, grind =]
theorem nerodeQuotientEquivRange_nerodeQuotientMk (L : Language α) (u : List α) :
    L.nerodeQuotientEquivRange (L.nerodeQuotientMk u) =
      ⟨L.leftQuotient u, Set.mem_range_self u⟩ := rfl

/-- Applying `Language.nerodeQuotientEquivRange` to `L.nerodeQuotientMk u` has underlying language
`L.leftQuotient u`. -/
theorem nerodeQuotientEquivRange_apply_mk (L : Language α) (u : List α) :
    (L.nerodeQuotientEquivRange (L.nerodeQuotientMk u)).val = L.leftQuotient u := rfl

/-- The inverse of `Language.nerodeQuotientEquivRange` sends `⟨L.leftQuotient u, h⟩` to
`L.nerodeQuotientMk u`. -/
@[simp, grind =]
theorem nerodeQuotientEquivRange_symm_apply (L : Language α) (u : List α)
    (h : L.leftQuotient u ∈ Set.range L.leftQuotient) :
    L.nerodeQuotientEquivRange.symm ⟨L.leftQuotient u, h⟩ = L.nerodeQuotientMk u := by
  apply L.nerodeQuotientEquivRange.injective; ext; simp

/-- For every `q : Set.range L.leftQuotient`, `L.nerodeQuotientEquivRange.symm q` equals
`L.nerodeQuotientMk q.prop.choose`. -/
theorem nerodeQuotientEquivRange_symm_eq_choose (L : Language α)
    (q : Set.range L.leftQuotient) :
    L.nerodeQuotientEquivRange.symm q = L.nerodeQuotientMk q.prop.choose := by
  have hq : q = ⟨L.leftQuotient q.prop.choose, Set.mem_range_self q.prop.choose⟩ :=
    Subtype.ext q.prop.choose_spec.symm
  conv_lhs => rw [hq]
  simp

/-- Reindexing `Language.nerodeDFA` along `Language.nerodeQuotientEquivRange` recovers
`Language.toDFA`. -/
theorem reindex_nerodeQuotientEquivRange_nerodeDFA (L : Language α) :
    L.nerodeDFA.reindex L.nerodeQuotientEquivRange = L.toDFA := by
  refine DFA.ext ?_ (by ext; rfl) ?_
  · funext s a
    obtain ⟨u, hu⟩ := Set.mem_range.mp s.prop
    have hs : s = ⟨L.leftQuotient u, Set.mem_range_self u⟩ := Subtype.ext hu.symm
    subst hs; ext w; simp [Language.leftQuotient_append]
  · ext s
    obtain ⟨u, hu⟩ := Set.mem_range.mp s.prop
    have hs : s = ⟨L.leftQuotient u, Set.mem_range_self u⟩ := Subtype.ext hu.symm
    subst hs; simp

/-- If a `DFA` `M` reaches the same state on words `u` and `v`, then `u` and `v` are
Nerode-congruent with respect to `M.accepts`. -/
theorem nerodeCongruence_accepts_of_eval_eq (M : DFA α Q) {u v : List α}
    (h : M.eval u = M.eval v) : NerodeCongruence M.accepts u v := by
  simp [Language.leftQuotient_accepts_apply, h]

/-- If a `DFA` `M` accepts `L` and reaches the same state on words `u` and `v`, then
`NerodeCongruence L u v`. -/
theorem nerodeCongruence_of_eval_eq {M : DFA α Q} {L : Language α}
    (hM : M.accepts = L) {u v : List α} (h : M.eval u = M.eval v) :
    NerodeCongruence L u v := hM ▸ nerodeCongruence_accepts_of_eval_eq M h

/-- The canonical comparison map from reachable states `Set.range M.eval` of a `DFA` `M` to
`NerodeQuotient L`, sending `M.eval u` to `L.nerodeQuotientMk u`. -/
noncomputable def reachableToNerodeQuotient (M : DFA α Q) (L : Language α)
    (q : Set.range M.eval) : NerodeQuotient L := L.nerodeQuotientMk q.prop.choose

/-- Definitional unfolding of `Language.reachableToNerodeQuotient`. -/
theorem reachableToNerodeQuotient_def (M : DFA α Q) (L : Language α)
    (q : Set.range M.eval) :
    reachableToNerodeQuotient M L q = L.nerodeQuotientMk q.prop.choose := rfl

/-- On any reachable state `M.eval u` of a `DFA` `M` accepting `L`,
`Language.reachableToNerodeQuotient` evaluates to `L.nerodeQuotientMk u`. -/
theorem reachableToNerodeQuotient_apply {M : DFA α Q} {L : Language α}
    (hM : M.accepts = L) (u : List α) (hu : M.eval u ∈ Set.range M.eval) :
    reachableToNerodeQuotient M L ⟨M.eval u, hu⟩ = L.nerodeQuotientMk u := by
  rw [reachableToNerodeQuotient_def, nerodeQuotientMk_eq_iff]
  exact nerodeCongruence_of_eval_eq hM hu.choose_spec

/-- If `M` accepts `L`, the canonical map `Language.reachableToNerodeQuotient` from reachable
states of `M` to `NerodeQuotient L` is surjective. -/
theorem reachableToNerodeQuotient_surjective {M : DFA α Q} {L : Language α}
    (hM : M.accepts = L) : Function.Surjective (reachableToNerodeQuotient M L) := fun q ↦ by
  obtain ⟨u, rfl⟩ := L.nerodeQuotientMk_surjective q
  exact ⟨⟨M.eval u, Set.mem_range_self u⟩,
    reachableToNerodeQuotient_apply hM u (Set.mem_range_self u)⟩

/-- The canonical state assignment from `NerodeQuotient L` into the state space `Q` of a `DFA` `M`,
sending `q` to `M.eval q.out`. -/
noncomputable def nerodeQuotientToState (M : DFA α Q) {L : Language α}
    (q : NerodeQuotient L) : Q := M.eval q.out

/-- Definitional unfolding of `Language.nerodeQuotientToState`. -/
theorem nerodeQuotientToState_def (M : DFA α Q) {L : Language α} (q : NerodeQuotient L) :
    nerodeQuotientToState M q = M.eval q.out := rfl

/-- For every `q : NerodeQuotient L`, `nerodeQuotientToState M q` belongs to `Set.range M.eval`. -/
theorem nerodeQuotientToState_mem_range (M : DFA α Q) {L : Language α} (q : NerodeQuotient L) :
    nerodeQuotientToState M q ∈ Set.range M.eval := Set.mem_range_self q.out

/-- Composing `Language.reachableToNerodeQuotient` with `Language.nerodeQuotientToState` is the
identity on `NerodeQuotient L` whenever `M` accepts `L`. -/
@[simp, grind =]
theorem reachableToNerodeQuotient_nerodeQuotientToState {M : DFA α Q} {L : Language α}
    (hM : M.accepts = L) (q : NerodeQuotient L) :
    reachableToNerodeQuotient M L ⟨nerodeQuotientToState M q,
      nerodeQuotientToState_mem_range M q⟩ = q :=
  (reachableToNerodeQuotient_apply hM q.out (nerodeQuotientToState_mem_range M q)).trans
    (nerodeQuotientMk_out L q)

/-- If a `DFA` `M` accepts `L`, the canonical state assignment `Language.nerodeQuotientToState`
from `NerodeQuotient L` into `Q` is injective. -/
theorem nerodeQuotientToState_injective {M : DFA α Q} {L : Language α} (hM : M.accepts = L) :
    Function.Injective (nerodeQuotientToState M : NerodeQuotient L → Q) := fun q₁ q₂ h ↦ by
  simpa using (L.nerodeQuotientMk_eq_iff).mpr (nerodeCongruence_of_eval_eq hM h)

/-- If a finite-state `DFA` `M` accepts `L`, then `NerodeQuotient L` is finite. -/
theorem finite_nerodeQuotient_of_accepts_eq {M : DFA α Q} {L : Language α} [Finite Q]
    (hM : M.accepts = L) : Finite (NerodeQuotient L) :=
  Finite.of_injective (nerodeQuotientToState M) (nerodeQuotientToState_injective hM)

/-- Explicit `Fintype` structure on `NerodeQuotient L` induced by any finite-state `DFA` `M`
accepting `L`. -/
@[instance_reducible]
noncomputable def fintypeNerodeQuotientOfAcceptsEq {M : DFA α Q} {L : Language α} [Fintype Q]
    (hM : M.accepts = L) : Fintype (NerodeQuotient L) :=
  have := finite_nerodeQuotient_of_accepts_eq hM
  Fintype.ofFinite (NerodeQuotient L)

/-- Index bound from any recognizing finite-state `DFA` (`Nat.card` form): if `M` accepts `L` and
`Q` is finite, then `Nat.card (NerodeQuotient L) ≤ Nat.card Q`. -/
theorem natCard_nerodeQuotient_le_of_accepts_eq {M : DFA α Q} {L : Language α} [Finite Q]
    (hM : M.accepts = L) : Nat.card (NerodeQuotient L) ≤ Nat.card Q :=
  Nat.card_le_card_of_injective (nerodeQuotientToState M) (nerodeQuotientToState_injective hM)

/-- Index bound from any recognizing finite-state `DFA` (`Fintype.card` form): if `M` accepts `L`,
then `Fintype.card (NerodeQuotient L) ≤ Fintype.card Q`. -/
theorem card_nerodeQuotient_le_of_accepts_eq {M : DFA α Q} {L : Language α}
    [Fintype Q] [Fintype (NerodeQuotient L)] (hM : M.accepts = L) :
    Fintype.card (NerodeQuotient L) ≤ Fintype.card Q :=
  Fintype.card_le_of_injective (nerodeQuotientToState M) (nerodeQuotientToState_injective hM)

/-- Myhill–Nerode characterization of regular languages in terms of
`PaperLib.Automata.NerodeQuotient`: a language `L` is regular if and only if `NerodeQuotient L` is
finite. -/
theorem isRegular_iff_finite_nerodeQuotient (L : Language α) :
    L.IsRegular ↔ Finite (NerodeQuotient L) := by
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  exact L.nerodeQuotientEquivRange.finite_iff.symm

end Language

end MyhillNerodeQuotientDFA

section ProductDFABooleanClosure

variable {α Q Q₁ Q₂ : Type*}

namespace DFA

/-- Evaluating `Mᶜ` from any state `q` coincides with evaluating `M`. -/
@[simp, grind =]
theorem evalFrom_compl (M : DFA α Q) (q : Q) (w : List α) : Mᶜ.evalFrom q w = M.evalFrom q w := rfl

/-- Evaluating `Mᶜ` from its initial state coincides with evaluating `M`. -/
@[simp, grind =]
theorem eval_compl (M : DFA α Q) (w : List α) : Mᶜ.eval w = M.eval w := rfl

/-- Explicit set-difference form of the language accepted by `Mᶜ`. -/
theorem coe_accepts_compl (M : DFA α Q) :
    (Mᶜ.accepts : Set (List α)) = Set.univ \ (M.accepts : Set (List α)) := by
  ext w; exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩

/-- The universe-polymorphic synchronous product `DFA` on state space `Q₁ × Q₂` with initial state
`(M₁.start, M₂.start)`, componentwise transition, and accepting set `F : Set (Q₁ × Q₂)`. -/
@[simps]
def prod (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (F : Set (Q₁ × Q₂)) : DFA α (Q₁ × Q₂) where
  step s a := (M₁.step s.1 a, M₂.step s.2 a)
  start := (M₁.start, M₂.start)
  accept := F

/-- Unfolded structure-literal definition of `DFA.prod`. -/
theorem prod_def (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (F : Set (Q₁ × Q₂)) :
    M₁.prod M₂ F =
      { step := fun s a ↦ (M₁.step s.1 a, M₂.step s.2 a)
        start := (M₁.start, M₂.start)
        accept := F } := rfl

/-- Componentwise word transition evaluation on the product automaton `DFA.prod`. -/
@[simp, grind =]
theorem prod_evalFrom (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (F : Set (Q₁ × Q₂))
    (q₁ : Q₁) (q₂ : Q₂) (w : List α) :
    (M₁.prod M₂ F).evalFrom (q₁, q₂) w = (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) := by
  induction w generalizing q₁ q₂ with
  | nil => rfl
  | cons a w ih => exact ih (M₁.step q₁ a) (M₂.step q₂ a)

/-- Componentwise word transition evaluation on `DFA.prod` for a pair state `s : Q₁ × Q₂`. -/
theorem prod_evalFrom_pair (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (F : Set (Q₁ × Q₂))
    (s : Q₁ × Q₂) (w : List α) :
    (M₁.prod M₂ F).evalFrom s w = (M₁.evalFrom s.1 w, M₂.evalFrom s.2 w) :=
  prod_evalFrom M₁ M₂ F s.1 s.2 w

/-- Evaluating `DFA.prod` on a word `w` from its initial state yields `(M₁.eval w, M₂.eval w)`. -/
@[simp, grind =]
theorem prod_eval (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (F : Set (Q₁ × Q₂)) (w : List α) :
    (M₁.prod M₂ F).eval w = (M₁.eval w, M₂.eval w) :=
  prod_evalFrom M₁ M₂ F M₁.start M₂.start w

/-- Membership in the language accepted by `M₁.prod M₂ F` from `(q₁, q₂)`. -/
@[simp, grind =]
theorem mem_prod_acceptsFrom_iff (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (F : Set (Q₁ × Q₂))
    (q₁ : Q₁) (q₂ : Q₂) (w : List α) :
    w ∈ (M₁.prod M₂ F).acceptsFrom (q₁, q₂) ↔ (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) ∈ F := by
  simp [DFA.mem_acceptsFrom]

/-- Membership in the language accepted by `M₁.prod M₂ F` from its initial state. -/
@[simp, grind =]
theorem mem_prod_accepts_iff (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (F : Set (Q₁ × Q₂)) (w : List α) :
    w ∈ (M₁.prod M₂ F).accepts ↔ (M₁.eval w, M₂.eval w) ∈ F := by simp [DFA.mem_accepts]

/-- The universe-polymorphic product `DFA` with accepting set `M₁.accept ×ˢ M₂.accept`, recognizing
`M₁.accepts ⊓ M₂.accepts`. -/
def prodInter (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) : DFA α (Q₁ × Q₂) :=
  M₁.prod M₂ (M₁.accept ×ˢ M₂.accept)

/-- Unfolded definition of `DFA.prodInter` as a `DFA.prod` with accepting set
`M₁.accept ×ˢ M₂.accept`. -/
theorem prodInter_def (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) :
    M₁.prodInter M₂ = M₁.prod M₂ (M₁.accept ×ˢ M₂.accept) := rfl

/-- When `σ₁` and `σ₂` share a universe level `v`, `DFA.prodInter` coincides with `DFA.inter`. -/
theorem prodInter_eq_inter {σ₁ σ₂ : Type v} (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) :
    M₁.prodInter M₂ = M₁.inter M₂ := rfl

/-- Componentwise word transition evaluation on `DFA.prodInter` from `(q₁, q₂)`. -/
@[simp, grind =]
theorem prodInter_evalFrom (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (q₁ : Q₁) (q₂ : Q₂) (w : List α) :
    (M₁.prodInter M₂).evalFrom (q₁, q₂) w = (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) :=
  prod_evalFrom M₁ M₂ _ q₁ q₂ w

/-- Componentwise word transition evaluation on `DFA.prodInter` from its initial state. -/
@[simp, grind =]
theorem prodInter_eval (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (w : List α) :
    (M₁.prodInter M₂).eval w = (M₁.eval w, M₂.eval w) := prod_eval M₁ M₂ _ w

/-- Language accepted by `M₁.prodInter M₂` from state `(q₁, q₂)`. -/
@[simp, grind =]
theorem prodInter_acceptsFrom (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (q₁ : Q₁) (q₂ : Q₂) :
    (M₁.prodInter M₂).acceptsFrom (q₁, q₂) = M₁.acceptsFrom q₁ ⊓ M₂.acceptsFrom q₂ := by
  ext w; simp [prodInter, DFA.mem_acceptsFrom, Language.mem_inf]

/-- The product automaton `M₁.prodInter M₂` accepts `M₁.accepts ⊓ M₂.accepts`. -/
@[simp, grind =]
theorem prodInter_accepts (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) :
    (M₁.prodInter M₂).accepts = M₁.accepts ⊓ M₂.accepts :=
  prodInter_acceptsFrom M₁ M₂ M₁.start M₂.start

/-- Membership characterization for the language accepted by `M₁.prodInter M₂`. -/
theorem mem_prodInter_accepts_iff (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (w : List α) :
    w ∈ (M₁.prodInter M₂).accepts ↔ w ∈ M₁.accepts ∧ w ∈ M₂.accepts := by
  rw [prodInter_accepts, Language.mem_inf]

/-- The universe-polymorphic product `DFA` with accepting set
`(M₁.accept ×ˢ Set.univ) ∪ (Set.univ ×ˢ M₂.accept)`, recognizing `M₁.accepts + M₂.accepts`. -/
def prodUnion (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) : DFA α (Q₁ × Q₂) :=
  M₁.prod M₂ ((M₁.accept ×ˢ Set.univ) ∪ (Set.univ ×ˢ M₂.accept))

/-- Unfolded definition of `DFA.prodUnion` as a `DFA.prod`. -/
theorem prodUnion_def (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) :
    M₁.prodUnion M₂ = M₁.prod M₂ ((M₁.accept ×ˢ Set.univ) ∪ (Set.univ ×ˢ M₂.accept)) := rfl

/-- When `σ₁` and `σ₂` share a universe level `v`, `DFA.prodUnion` coincides with `DFA.union`. -/
theorem prodUnion_eq_union {σ₁ σ₂ : Type v} (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) :
    M₁.prodUnion M₂ = M₁.union M₂ :=
  DFA.ext rfl rfl (by ext s; simp [prodUnion, DFA.union])

/-- Componentwise word transition evaluation on `DFA.prodUnion` from `(q₁, q₂)`. -/
@[simp, grind =]
theorem prodUnion_evalFrom (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (q₁ : Q₁) (q₂ : Q₂) (w : List α) :
    (M₁.prodUnion M₂).evalFrom (q₁, q₂) w = (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) :=
  prod_evalFrom M₁ M₂ _ q₁ q₂ w

/-- Componentwise word transition evaluation on `DFA.prodUnion` from its initial state. -/
@[simp, grind =]
theorem prodUnion_eval (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (w : List α) :
    (M₁.prodUnion M₂).eval w = (M₁.eval w, M₂.eval w) := prod_eval M₁ M₂ _ w

/-- Language accepted by `M₁.prodUnion M₂` from state `(q₁, q₂)`. -/
@[simp, grind =]
theorem prodUnion_acceptsFrom (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (q₁ : Q₁) (q₂ : Q₂) :
    (M₁.prodUnion M₂).acceptsFrom (q₁, q₂) = M₁.acceptsFrom q₁ + M₂.acceptsFrom q₂ := by
  ext w; simp [prodUnion, DFA.mem_acceptsFrom, Language.mem_add]

/-- The product automaton `M₁.prodUnion M₂` accepts `M₁.accepts + M₂.accepts`. -/
@[simp, grind =]
theorem prodUnion_accepts (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) :
    (M₁.prodUnion M₂).accepts = M₁.accepts + M₂.accepts :=
  prodUnion_acceptsFrom M₁ M₂ M₁.start M₂.start

/-- Membership characterization for the language accepted by `M₁.prodUnion M₂`. -/
theorem mem_prodUnion_accepts_iff (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (w : List α) :
    w ∈ (M₁.prodUnion M₂).accepts ↔ w ∈ M₁.accepts ∨ w ∈ M₂.accepts := by
  rw [prodUnion_accepts, Language.mem_add]

/-- The universe-polymorphic product `DFA` with accepting set
`M₁.accept ×ˢ (Set.univ \ M₂.accept)`, recognizing the language difference
`M₁.accepts - M₂.accepts`. -/
def sdiff (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) : DFA α (Q₁ × Q₂) :=
  M₁.prod M₂ (M₁.accept ×ˢ (Set.univ \ M₂.accept))

/-- Unfolded definition of `DFA.sdiff` as a `DFA.prod`. -/
theorem sdiff_def (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) :
    M₁.sdiff M₂ = M₁.prod M₂ (M₁.accept ×ˢ (Set.univ \ M₂.accept)) := rfl

/-- When `σ₁` and `σ₂` share a universe level `v`, `DFA.sdiff` coincides with `DFA.inter` applied
to the complement `M₂ᶜ`. -/
theorem sdiff_eq_inter_compl {σ₁ σ₂ : Type v} (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) :
    M₁.sdiff M₂ = M₁.inter M₂ᶜ :=
  DFA.ext rfl rfl (by ext s; simp [sdiff, DFA.inter, DFA.compl_def])

/-- Componentwise word transition evaluation on `DFA.sdiff` from `(q₁, q₂)`. -/
@[simp, grind =]
theorem sdiff_evalFrom (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (q₁ : Q₁) (q₂ : Q₂) (w : List α) :
    (M₁.sdiff M₂).evalFrom (q₁, q₂) w = (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) :=
  prod_evalFrom M₁ M₂ _ q₁ q₂ w

/-- Componentwise word transition evaluation on `DFA.sdiff` from its initial state. -/
@[simp, grind =]
theorem sdiff_eval (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (w : List α) :
    (M₁.sdiff M₂).eval w = (M₁.eval w, M₂.eval w) := prod_eval M₁ M₂ _ w

/-- Language accepted by `M₁.sdiff M₂` from state `(q₁, q₂)`. -/
@[simp, grind =]
theorem sdiff_acceptsFrom (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (q₁ : Q₁) (q₂ : Q₂) :
    (M₁.sdiff M₂).acceptsFrom (q₁, q₂) = M₁.acceptsFrom q₁ - M₂.acceptsFrom q₂ := by
  ext w; simp [sdiff, DFA.mem_acceptsFrom, Language.mem_sub]

/-- The product automaton `M₁.sdiff M₂` accepts `M₁.accepts - M₂.accepts`. -/
@[simp, grind =]
theorem sdiff_accepts (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) :
    (M₁.sdiff M₂).accepts = M₁.accepts - M₂.accepts :=
  sdiff_acceptsFrom M₁ M₂ M₁.start M₂.start

/-- Membership characterization for the language accepted by `M₁.sdiff M₂`. -/
theorem mem_sdiff_accepts_iff (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) (w : List α) :
    w ∈ (M₁.sdiff M₂).accepts ↔ w ∈ M₁.accepts ∧ w ∉ M₂.accepts := by
  rw [sdiff_accepts, Language.mem_sub]

end DFA

namespace Language

/-- Regular languages (`Language.IsRegular`) are closed under language difference `L₁ - L₂`. -/
theorem IsRegular.sub {L₁ L₂ : Language α} (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) :
    (L₁ - L₂).IsRegular := by
  obtain ⟨Q₁, _, M₁, rfl⟩ := h₁
  obtain ⟨Q₂, _, M₂, rfl⟩ := h₂
  exact ⟨Q₁ × Q₂, inferInstance, M₁.sdiff M₂, M₁.sdiff_accepts M₂⟩

end Language

end ProductDFABooleanClosure
