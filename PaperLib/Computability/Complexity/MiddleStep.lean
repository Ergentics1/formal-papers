module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Computability.StateTransition
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log

/-!
# Bounded-Step Reachability and Savitch's Middle-Step Doubling Recursion

This module develops the combinatorial and order-theoretic foundations of bounded-step reachability
and Savitch's middle-step divide-and-conquer reachability predicate across arbitrary binary
relations (`Relation`), directed graphs permitting self-loops (`Digraph`), and deterministic
partial state-transition systems (`StateTransition`), over universe-polymorphic vertex types
`V : Type*`:

1. **Exact-step and at-most-step reachability (`Relation.ReachesExact`, `Relation.ReachesWithin`)**:
   inductive `m`-step relational composition `ReachesExact R m u v` (`R^{= m}`) and bounded-budget
   reachability `ReachesWithin R m u v` (`R^{\le m}`); right-step splitting, exact-step and
   at-most-step additivity (`reachesExact_add`, `reachesWithin_add`), finite-tuple walk
   characterization (`reachesExact_iff_exists_finWalk`), converse reversal (`reachesExact_flip`,
   `reachesWithin_flip`), monotonicity in step budget and relation, homomorphic pushforward, and
   increasing union characterizations of `ReflTransGen` and `TransGen`.
2. **Savitch's middle-step doubling recursion and executable finite decision procedure
   (`Relation.SavitchReach`, `Relation.savitchDec`)**:
   the depth-`k` recursive midpoint predicate `SavitchReach R k u v`, exact equivalence
   `savitchReach_iff_reachesWithin` with `2 ^ k`-step reachability at all depths `k : ℕ`,
   monotonicity in depth and relation, converse symmetry, homomorphic pushforward, and the
   executable finite Boolean recursion `savitchDec R k u v` (via `Finset.univ.sup`) with full
   soundness, completeness, and a `Decidable (SavitchReach R k u v)` instance.
3. **Finite shortest-walk cycle excision and logarithmic-depth completeness**:
   loop-free injective walk extraction (`exists_injective_finWalk_of_reflTransGen`), finite
   pigeonhole trimming (`exists_reachesExact_lt_card_of_reflTransGen`,
   `reachesWithin_card_sub_one_iff_reflTransGen`), exact completeness
   `savitchReach_iff_reflTransGen_of_card_le` whenever `Fintype.card V ≤ 2 ^ k + 1` (valid even on
   empty vertex types), and unconditional logarithmic-depth completeness
   `savitchReach_clog_iff_reflTransGen` at recursion depth `Nat.clog 2 (Fintype.card V)`.
4. **Digraph, deterministic state-transition, and directed-path sharpness**:
   `Digraph.SavitchReach` and `Digraph.savitchDec` bridges respecting `Digraph.reverse` and
   spanning subdigraph order; deterministic `StateTransition` bridges connecting
   `SavitchReach (fun a b ↦ b ∈ f a) k` with `(flip bind f)^[j]` and `StateTransition.EvalsToInTime`
   at horizon `2 ^ k`; and the canonical directed path `Digraph.directedPathSucc n` on
   `Fin (n + 1)`, establishing exact horizon separation at every depth `k : ℕ` on
   `Fin (2 ^ k + 2)` between reachable midpoint `2 ^ k` (depth `k`) and endpoint `2 ^ k + 1`
   (requiring depth `k + 1`).

## Main declarations

- `Relation.ReachesExact`, `Relation.reachesExact_add`, `Relation.reachesExact_succ_right`,
  `Relation.reachesExact_iff_exists_finWalk`, `Relation.reflTransGen_iff_exists_reachesExact`
- `Relation.ReachesWithin`, `Relation.reachesWithin_add`, `Relation.ReachesWithin.mono_steps`,
  `Relation.ReachesWithin.mono_rel`, `Relation.reflTransGen_iff_exists_reachesWithin`
- `Relation.SavitchReach`, `Relation.savitchReach_iff_reachesWithin`,
  `Relation.SavitchReach.mono_depth`, `Relation.SavitchReach.mono_rel`, `Relation.SavitchReach.map`
- `Relation.savitchDec`, `Relation.savitchDec_eq_true_iff`,
  `Relation.savitchDec_eq_true_iff_reachesWithin`, `Relation.instDecidableSavitchReach`
- `Relation.exists_injective_finWalk_of_reflTransGen`,
  `Relation.exists_reachesExact_lt_card_of_reflTransGen`,
  `Relation.savitchReach_iff_reflTransGen_of_card_le`,
  `Relation.savitchReach_clog_iff_reflTransGen`
- `Digraph.SavitchReach`, `Digraph.savitchDec`, `Digraph.directedPathSucc`,
  `Digraph.reachesExact_directedPath_iff`, `Digraph.reachesWithin_directedPath_iff`,
  `Digraph.not_savitchReach_directedPath_last`, `Digraph.savitchReach_succ_directedPath_last`
- `StateTransition.nonempty_evalsToInTime_some_iff_reachesWithin`,
  `StateTransition.savitchReach_step_iff_nonempty_evalsToInTime`
-/

@[expose] public section

open Function

namespace Relation

section BoundedReachability
variable {V W : Type*}

/-- Exact `m`-step reachability along a binary relation `R : V → V → Prop` (`R^{= m}`):
`ReachesExact R 0 u v` holds iff `u = v`, and `ReachesExact R (m + 1) u v` holds iff there is an
intermediate vertex `z` with `R u z` and `ReachesExact R m z v`. -/
def ReachesExact (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | m + 1, u, v => ∃ z : V, R u z ∧ ReachesExact R m z v

/-- Exact `0`-step reachability holds iff the endpoints coincide. -/
@[simp, grind =]
theorem reachesExact_zero (R : V → V → Prop) (u v : V) :
    ReachesExact R 0 u v ↔ u = v := .rfl

/-- Exact `(m + 1)`-step reachability splits off one leading relation step `R u z`. -/
@[simp, grind =]
theorem reachesExact_succ (R : V → V → Prop) (m : ℕ) (u v : V) :
    ReachesExact R (m + 1) u v ↔ ∃ z : V, R u z ∧ ReachesExact R m z v := .rfl

/-- Exact `0`-step reachability is reflexive. -/
theorem reachesExact_zero_self (R : V → V → Prop) (u : V) : ReachesExact R 0 u u := rfl

/-- Exact `1`-step reachability coincides with the underlying binary relation `R`. -/
@[grind =]
theorem reachesExact_one (R : V → V → Prop) (u v : V) :
    ReachesExact R 1 u v ↔ R u v := by
  simp

/-- A single relation step `R u v` witnesses exact `1`-step reachability. -/
theorem ReachesExact.of_rel {R : V → V → Prop} {u v : V} (h : R u v) :
    ReachesExact R 1 u v :=
  ⟨v, h, rfl⟩

/-- Exact `(m + n)`-step reachability splits into an `m`-step prefix followed by an `n`-step
suffix. -/
theorem reachesExact_add (R : V → V → Prop) (m n : ℕ) (u v : V) :
    ReachesExact R (m + n) u v ↔ ∃ w : V, ReachesExact R m u w ∧ ReachesExact R n w v := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, reachesExact_succ]
    simp_rw [ih, reachesExact_succ]
    exact ⟨fun ⟨z, huz, w, hzw, hwv⟩ ↦ ⟨w, ⟨z, huz, hzw⟩, hwv⟩,
      fun ⟨w, ⟨z, huz, hzw⟩, hwv⟩ ↦ ⟨z, huz, w, hzw, hwv⟩⟩

/-- Composing an exact `m`-step walk with an exact `n`-step walk yields an exact `(m + n)`-step
walk. -/
theorem ReachesExact.trans {R : V → V → Prop} {m n : ℕ} {u w v : V}
    (h₁ : ReachesExact R m u w) (h₂ : ReachesExact R n w v) :
    ReachesExact R (m + n) u v :=
  (reachesExact_add R m n u v).mpr ⟨w, h₁, h₂⟩

/-- Right-step characterization of exact `(m + 1)`-step reachability: an `m`-step prefix followed
by a single final step. -/
theorem reachesExact_succ_right (R : V → V → Prop) (m : ℕ) (u v : V) :
    ReachesExact R (m + 1) u v ↔ ∃ z : V, ReachesExact R m u z ∧ R z v := by
  rw [reachesExact_add R m 1 u v]
  simp

/-- Appending a single relation step `R z v` to the right of an exact `m`-step walk. -/
theorem ReachesExact.tail {R : V → V → Prop} {m : ℕ} {u z v : V}
    (h₁ : ReachesExact R m u z) (h₂ : R z v) :
    ReachesExact R (m + 1) u v :=
  (reachesExact_succ_right R m u v).mpr ⟨z, h₁, h₂⟩

/-- Prepending a single relation step `R u z` to the left of an exact `m`-step walk. -/
theorem ReachesExact.head {R : V → V → Prop} {m : ℕ} {u z v : V}
    (h₁ : R u z) (h₂ : ReachesExact R m z v) :
    ReachesExact R (m + 1) u v :=
  ⟨z, h₁, h₂⟩

/-- Exact `m`-step reachability along the converse relation `flip R` reverses endpoints. -/
@[simp, grind =]
theorem reachesExact_flip (R : V → V → Prop) (m : ℕ) (u v : V) :
    ReachesExact (flip R) m u v ↔ ReachesExact R m v u := by
  induction m generalizing u v with
  | zero => simp [eq_comm]
  | succ m ih =>
    rw [reachesExact_succ, reachesExact_succ_right]
    exact exists_congr fun z ↦ by rw [ih]; exact and_comm

/-- Monotonicity of exact-step reachability in the underlying binary relation. -/
theorem ReachesExact.mono_rel {R S : V → V → Prop} (hRS : ∀ ⦃x y : V⦄, R x y → S x y)
    {m : ℕ} {u v : V} (h : ReachesExact R m u v) :
    ReachesExact S m u v := by
  induction m generalizing u with
  | zero => exact h
  | succ m ih =>
    obtain ⟨z, huz, hzv⟩ := h
    exact ⟨z, hRS huz, ih hzv⟩

/-- Pushforward of exact `m`-step reachability along a relation homomorphism `f : V → W`. -/
theorem ReachesExact.map {R : V → V → Prop} {R' : W → W → Prop} (f : V → W)
    (hf : ∀ ⦃x y : V⦄, R x y → R' (f x) (f y)) {m : ℕ} {u v : V}
    (h : ReachesExact R m u v) :
    ReachesExact R' m (f u) (f v) := by
  induction m generalizing u with
  | zero => exact congrArg f h
  | succ m ih =>
    obtain ⟨z, huz, hzv⟩ := h
    exact ⟨f z, hf huz, ih hzv⟩

/-- Exact `m`-step reachability holds iff there exists a vertex tuple `w : Fin (m + 1) → V`
starting at `u`, ending at `v`, and stepping along `R` at each index `i : Fin m`. -/
theorem reachesExact_iff_exists_finWalk {R : V → V → Prop} {m : ℕ} {u v : V} :
    ReachesExact R m u v ↔
      ∃ w : Fin (m + 1) → V,
        w 0 = u ∧ w (Fin.last m) = v ∧ ∀ i : Fin m, R (w i.castSucc) (w i.succ) := by
  induction m generalizing u with
  | zero =>
    exact ⟨fun h ↦ ⟨fun _ ↦ u, rfl, h, fun i ↦ Fin.elim0 i⟩,
      fun ⟨w, h0, hlast, _⟩ ↦ h0.symm.trans hlast⟩
  | succ m ih =>
    constructor
    · rintro ⟨z, huz, hzv⟩
      obtain ⟨w, hw0, hwlast, hstep⟩ := ih.mp hzv
      refine ⟨Fin.cons u w, by simp, ?_, fun i ↦ ?_⟩
      · rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl, Fin.cons_succ]
        exact hwlast
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [hw0] using huz
        · simpa using hstep j
    · rintro ⟨w, hw0, hwlast, hstep⟩
      refine ⟨w (Fin.succ 0), ?_, ih.mpr ⟨fun j ↦ w j.succ, rfl, ?_, fun j ↦ ?_⟩⟩
      · simpa [hw0] using hstep 0
      · simpa using hwlast
      · simpa using hstep j.succ

/-- Exact `m`-step reachability implies reflexive-transitive reachability `ReflTransGen R u v`. -/
theorem ReachesExact.reflTransGen {R : V → V → Prop} {m : ℕ} {u v : V}
    (h : ReachesExact R m u v) : ReflTransGen R u v := by
  induction m generalizing u with
  | zero => exact h ▸ .refl
  | succ m ih =>
    obtain ⟨z, huz, hzv⟩ := h
    exact .head huz (ih hzv)

/-- Exact `(m + 1)`-step reachability implies positive-length transitive reachability
`TransGen R u v`. -/
theorem ReachesExact.transGen_of_succ {R : V → V → Prop} {m : ℕ} {u v : V}
    (h : ReachesExact R (m + 1) u v) : TransGen R u v := by
  obtain ⟨z, huz, hzv⟩ := h
  exact TransGen.head' huz hzv.reflTransGen

/-- The reflexive-transitive closure `ReflTransGen R` is the union of `ReachesExact R m` over all
exact step counts `m : ℕ`. -/
theorem reflTransGen_iff_exists_reachesExact {R : V → V → Prop} {u v : V} :
    ReflTransGen R u v ↔ ∃ m : ℕ, ReachesExact R m u v := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hm⟩ ↦ hm.reflTransGen⟩
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head x z hxz _ ih =>
    obtain ⟨m, hzv⟩ := ih
    exact ⟨m + 1, z, hxz, hzv⟩

/-- The transitive closure `TransGen R` is the union of `ReachesExact R (m + 1)` over all `m : ℕ`.
-/
theorem transGen_iff_exists_reachesExact_succ {R : V → V → Prop} {u v : V} :
    TransGen R u v ↔ ∃ m : ℕ, ReachesExact R (m + 1) u v := by
  rw [TransGen.head'_iff]
  simp_rw [reflTransGen_iff_exists_reachesExact, reachesExact_succ]
  exact ⟨fun ⟨z, huz, m, hzv⟩ ↦ ⟨m, z, huz, hzv⟩, fun ⟨m, z, huz, hzv⟩ ↦ ⟨z, huz, m, hzv⟩⟩

/-- At-most-`m`-step reachability along a binary relation `R : V → V → Prop` (`R^{\le m}`):
there exists a step count `j ≤ m` such that `ReachesExact R j u v`. -/
def ReachesWithin (R : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
  ∃ j ≤ m, ReachesExact R j u v

/-- Definitional unfolding of `Relation.ReachesWithin`. -/
lemma reachesWithin_def (R : V → V → Prop) (m : ℕ) (u v : V) :
    ReachesWithin R m u v = ∃ j ≤ m, ReachesExact R j u v := rfl

/-- Equivalence characterization of `Relation.ReachesWithin`. -/
@[simp, grind =]
theorem reachesWithin_iff {R : V → V → Prop} {m : ℕ} {u v : V} :
    ReachesWithin R m u v ↔ ∃ j ≤ m, ReachesExact R j u v := .rfl

/-- At-most-`0`-step reachability coincides with equality. -/
@[grind =]
theorem reachesWithin_zero (R : V → V → Prop) (u v : V) :
    ReachesWithin R 0 u v ↔ u = v := by
  simp

/-- At-most-`m`-step reachability is reflexive for every budget `m : ℕ`. -/
theorem reachesWithin_refl (R : V → V → Prop) (m : ℕ) (u : V) :
    ReachesWithin R m u u :=
  ⟨0, Nat.zero_le m, rfl⟩

/-- Exact `j`-step reachability implies at-most-`m`-step reachability whenever `j ≤ m`. -/
theorem ReachesExact.reachesWithin {R : V → V → Prop} {j m : ℕ} {u v : V}
    (h : ReachesExact R j u v) (hjm : j ≤ m) :
    ReachesWithin R m u v :=
  ⟨j, hjm, h⟩

/-- Exact `m`-step reachability implies at-most-`m`-step reachability. -/
theorem ReachesExact.to_reachesWithin {R : V → V → Prop} {m : ℕ} {u v : V}
    (h : ReachesExact R m u v) : ReachesWithin R m u v :=
  ⟨m, le_rfl, h⟩

/-- At-most-`1`-step reachability holds iff `u = v` or `R u v`. -/
theorem reachesWithin_one (R : V → V → Prop) (u v : V) :
    ReachesWithin R 1 u v ↔ u = v ∨ R u v := by
  rw [reachesWithin_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact .inl h
    · exact .inr ((reachesExact_one R u v).mp h)
  · rintro (rfl | h)
    · exact ⟨0, Nat.zero_le 1, rfl⟩
    · exact ⟨1, le_rfl, (reachesExact_one R u v).mpr h⟩

/-- Step-budget monotonicity of `ReachesWithin`: if `m ≤ n`, then `ReachesWithin R m u v` implies
`ReachesWithin R n u v`. -/
theorem ReachesWithin.mono_steps {R : V → V → Prop} {m n : ℕ} (hmn : m ≤ n) {u v : V}
    (h : ReachesWithin R m u v) : ReachesWithin R n u v := by
  obtain ⟨j, hjm, hj⟩ := h
  exact ⟨j, hjm.trans hmn, hj⟩

/-- Relation monotonicity of `ReachesWithin`: enlarging `R` preserves `m`-step reachability. -/
theorem ReachesWithin.mono_rel {R S : V → V → Prop} (hRS : ∀ ⦃x y : V⦄, R x y → S x y)
    {m : ℕ} {u v : V} (h : ReachesWithin R m u v) :
    ReachesWithin S m u v := by
  obtain ⟨j, hjm, hj⟩ := h
  exact ⟨j, hjm, hj.mono_rel hRS⟩

/-- Simultaneous monotonicity of `ReachesWithin` in both step budget and relation. -/
theorem ReachesWithin.mono {R S : V → V → Prop} {m n : ℕ} (hmn : m ≤ n)
    (hRS : ∀ ⦃x y : V⦄, R x y → S x y) {u v : V} (h : ReachesWithin R m u v) :
    ReachesWithin S n u v :=
  (h.mono_steps hmn).mono_rel hRS

/-- At-most-`(m + n)`-step reachability splits additively into an at-most-`m`-step walk followed by
an at-most-`n`-step walk. -/
theorem reachesWithin_add (R : V → V → Prop) (m n : ℕ) (u v : V) :
    ReachesWithin R (m + n) u v ↔ ∃ w : V, ReachesWithin R m u w ∧ ReachesWithin R n w v := by
  constructor
  · rintro ⟨ℓ, hℓ, hex⟩
    by_cases hle : ℓ ≤ m
    · exact ⟨v, ⟨ℓ, hle, hex⟩, ⟨0, Nat.zero_le n, rfl⟩⟩
    · have hsplit : ℓ = m + (ℓ - m) := by omega
      rw [hsplit, reachesExact_add] at hex
      obtain ⟨w, hmw, hwv⟩ := hex
      exact ⟨w, ⟨m, le_rfl, hmw⟩, ⟨ℓ - m, by omega, hwv⟩⟩
  · rintro ⟨w, ⟨i, hi, hiu⟩, ⟨j, hj, hjv⟩⟩
    exact ⟨i + j, Nat.add_le_add hi hj, hiu.trans hjv⟩

/-- Composing an at-most-`m`-step walk with an at-most-`n`-step walk yields an
at-most-`(m + n)`-step walk. -/
theorem ReachesWithin.trans {R : V → V → Prop} {m n : ℕ} {u w v : V}
    (h₁ : ReachesWithin R m u w) (h₂ : ReachesWithin R n w v) :
    ReachesWithin R (m + n) u v :=
  (reachesWithin_add R m n u v).mpr ⟨w, h₁, h₂⟩

/-- At-most-`m`-step reachability along the converse relation `flip R` reverses endpoints. -/
@[grind =]
theorem reachesWithin_flip (R : V → V → Prop) (m : ℕ) (u v : V) :
    ReachesWithin (flip R) m u v ↔ ReachesWithin R m v u := by
  simp

/-- Pushforward of at-most-`m`-step reachability along a relation homomorphism `f : V → W`. -/
theorem ReachesWithin.map {R : V → V → Prop} {R' : W → W → Prop} (f : V → W)
    (hf : ∀ ⦃x y : V⦄, R x y → R' (f x) (f y)) {m : ℕ} {u v : V}
    (h : ReachesWithin R m u v) :
    ReachesWithin R' m (f u) (f v) := by
  obtain ⟨j, hjm, hj⟩ := h
  exact ⟨j, hjm, hj.map f hf⟩

/-- At-most-`m`-step reachability implies reflexive-transitive reachability `ReflTransGen R u v`. -/
theorem ReachesWithin.reflTransGen {R : V → V → Prop} {m : ℕ} {u v : V}
    (h : ReachesWithin R m u v) : ReflTransGen R u v := by
  obtain ⟨_, _, hj⟩ := h
  exact hj.reflTransGen

/-- The reflexive-transitive closure `ReflTransGen R` equals the increasing union of
`ReachesWithin R m` over all step budgets `m : ℕ`. -/
theorem reflTransGen_iff_exists_reachesWithin {R : V → V → Prop} {u v : V} :
    ReflTransGen R u v ↔ ∃ m : ℕ, ReachesWithin R m u v :=
  ⟨fun h ↦ let ⟨m, hm⟩ := reflTransGen_iff_exists_reachesExact.mp h; ⟨m, hm.to_reachesWithin⟩,
    fun ⟨_, hm⟩ ↦ hm.reflTransGen⟩

end BoundedReachability

/-! ### Savitch's Middle-Step Doubling Predicate and Executable Finite Decision Procedure -/

section SavitchRecursion
variable {V W : Type*}

/-- Savitch's middle-step doubling reachability predicate at recursion depth `k : ℕ`:
at depth `0` it tests `u = v ∨ R u v`, and at depth `k + 1` it guesses an intermediate midpoint
vertex `w : V` and recursively tests depth-`k` reachability from `u` to `w` and from `w` to `v`. -/
def SavitchReach (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v ∨ R u v
  | k + 1, u, v => ∃ w : V, SavitchReach R k u w ∧ SavitchReach R k w v

/-- Depth-`0` Savitch reachability holds iff `u = v` or `R u v`. -/
@[simp, grind =]
theorem savitchReach_zero (R : V → V → Prop) (u v : V) :
    SavitchReach R 0 u v ↔ u = v ∨ R u v := .rfl

/-- Depth-`(k + 1)` Savitch reachability splits through an intermediate midpoint vertex `w`. -/
@[simp, grind =]
theorem savitchReach_succ (R : V → V → Prop) (k : ℕ) (u v : V) :
    SavitchReach R (k + 1) u v ↔ ∃ w : V, SavitchReach R k u w ∧ SavitchReach R k w v := .rfl

/-- Savitch's middle-step predicate is reflexive at every recursion depth `k : ℕ`. -/
@[simp]
theorem savitchReach_refl (R : V → V → Prop) (k : ℕ) (u : V) :
    SavitchReach R k u u := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih => exact ⟨u, ih, ih⟩

/-- Every single step `R u v` satisfies Savitch's middle-step predicate at every depth `k : ℕ`. -/
theorem savitchReach_of_rel {R : V → V → Prop} (k : ℕ) {u v : V} (h : R u v) :
    SavitchReach R k u v := by
  induction k with
  | zero => exact .inr h
  | succ k ih => exact ⟨v, ih, savitchReach_refl R k v⟩

/-- Composing two depth-`k` Savitch reachability witnesses produces a depth-`(k + 1)` witness. -/
theorem SavitchReach.trans_succ {R : V → V → Prop} {k : ℕ} {u w v : V}
    (h₁ : SavitchReach R k u w) (h₂ : SavitchReach R k w v) :
    SavitchReach R (k + 1) u v :=
  ⟨w, h₁, h₂⟩

/-- **Savitch's Middle-Step Equivalence**: at every recursion depth `k : ℕ` and for all vertices
`u, v : V`, `SavitchReach R k u v` holds if and only if `v` is reachable from `u` in at most
`2 ^ k` steps along `R`. -/
theorem savitchReach_iff_reachesWithin (R : V → V → Prop) (k : ℕ) (u v : V) :
    SavitchReach R k u v ↔ ReachesWithin R (2 ^ k) u v := by
  induction k generalizing u v with
  | zero =>
    rw [Nat.pow_zero, savitchReach_zero, reachesWithin_one]
  | succ k ih =>
    rw [savitchReach_succ, Nat.pow_succ, Nat.mul_two, reachesWithin_add]
    exact exists_congr fun w ↦ and_congr (ih u w) (ih w v)

/-- Savitch reachability at any depth implies reflexive-transitive reachability `ReflTransGen R`. -/
theorem SavitchReach.reflTransGen {R : V → V → Prop} {k : ℕ} {u v : V}
    (h : SavitchReach R k u v) : ReflTransGen R u v :=
  ((savitchReach_iff_reachesWithin R k u v).mp h).reflTransGen

/-- Reflexive-transitive reachability `ReflTransGen R u v` holds iff `SavitchReach R k u v` holds at
some recursion depth `k : ℕ`. -/
theorem reflTransGen_iff_exists_savitchReach {R : V → V → Prop} {u v : V} :
    ReflTransGen R u v ↔ ∃ k : ℕ, SavitchReach R k u v := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hk⟩ ↦ hk.reflTransGen⟩
  obtain ⟨m, hm⟩ := reflTransGen_iff_exists_reachesWithin.mp h
  refine ⟨m, (savitchReach_iff_reachesWithin R m u v).mpr ?_⟩
  exact hm.mono_steps (Nat.lt_two_pow_self.le)

/-- Recursion-depth monotonicity of `SavitchReach`: if `k ≤ ℓ`, then `SavitchReach R k u v` implies
`SavitchReach R ℓ u v`. -/
theorem SavitchReach.mono_depth {R : V → V → Prop} {k ℓ : ℕ} (hkℓ : k ≤ ℓ) {u v : V}
    (h : SavitchReach R k u v) : SavitchReach R ℓ u v := by
  rw [savitchReach_iff_reachesWithin] at h ⊢
  exact h.mono_steps (Nat.pow_le_pow_right (by omega) hkℓ)

/-- Relation monotonicity of `SavitchReach`: enlarging `R` preserves depth-`k` Savitch reachability.
-/
theorem SavitchReach.mono_rel {R S : V → V → Prop} (hRS : ∀ ⦃x y : V⦄, R x y → S x y)
    {k : ℕ} {u v : V} (h : SavitchReach R k u v) :
    SavitchReach S k u v := by
  induction k generalizing u v with
  | zero => exact h.imp id (@hRS u v)
  | succ k ih =>
    obtain ⟨w, huw, hwv⟩ := h
    exact ⟨w, ih huw, ih hwv⟩

/-- Simultaneous monotonicity of `SavitchReach` in recursion depth `k ≤ ℓ` and relation `R ≤ S`. -/
theorem SavitchReach.mono {R S : V → V → Prop} {k ℓ : ℕ} (hkℓ : k ≤ ℓ)
    (hRS : ∀ ⦃x y : V⦄, R x y → S x y) {u v : V} (h : SavitchReach R k u v) :
    SavitchReach S ℓ u v :=
  (h.mono_depth hkℓ).mono_rel hRS

/-- Pushforward of `SavitchReach` along a relation homomorphism `f : V → W`. -/
theorem SavitchReach.map {R : V → V → Prop} {R' : W → W → Prop} (f : V → W)
    (hf : ∀ ⦃x y : V⦄, R x y → R' (f x) (f y)) {k : ℕ} {u v : V}
    (h : SavitchReach R k u v) :
    SavitchReach R' k (f u) (f v) := by
  induction k generalizing u v with
  | zero => exact h.imp (congrArg f) (@hf u v)
  | succ k ih =>
    obtain ⟨w, huw, hwv⟩ := h
    exact ⟨f w, ih huw, ih hwv⟩

/-- Converse symmetry of `SavitchReach`: reversing `R` reverses endpoints at every depth `k : ℕ`. -/
@[simp, grind =]
theorem savitchReach_flip (R : V → V → Prop) (k : ℕ) (u v : V) :
    SavitchReach (flip R) k u v ↔ SavitchReach R k v u := by
  rw [savitchReach_iff_reachesWithin, savitchReach_iff_reachesWithin, reachesWithin_flip]

private theorem finset_sup_bool_eq_true_iff {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ w ∈ s, f w = true := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hfw⟩ ↦ ?_⟩
  · by_contra! hc
    have hle : s.sup f ≤ false := Finset.sup_le fun w hw ↦ by
      cases hfw : f w
      · rfl
      · exact (hc w hw hfw).elim
    rw [h] at hle
    exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)
  · have hle : true ≤ s.sup f := hfw ▸ Finset.le_sup hw
    exact le_antisymm (Bool.le_true _) hle

/-- Executable Boolean Savitch decision procedure on a finite vertex type `V` with decidable
equality and decidable adjacency relation `R`:
at depth `0` it evaluates `decide (u = v ∨ R u v)`, and at depth `k + 1` it takes the finite
Boolean supremum (`Finset.univ.sup`) over all candidate midpoints `w : V`. -/
def savitchDec (R : V → V → Prop) [Fintype V] [DecidableEq V] [DecidableRel R] :
    ℕ → V → V → Bool
  | 0, u, v => decide (u = v ∨ R u v)
  | k + 1, u, v => Finset.univ.sup fun w : V ↦ savitchDec R k u w && savitchDec R k w v

/-- Base-step evaluation of `savitchDec` at depth `0`. -/
@[simp]
theorem savitchDec_zero (R : V → V → Prop) [Fintype V] [DecidableEq V] [DecidableRel R]
    (u v : V) :
    savitchDec R 0 u v = decide (u = v ∨ R u v) := rfl

/-- Recursive midpoint-doubling step of `savitchDec` at depth `k + 1`. -/
theorem savitchDec_succ (R : V → V → Prop) [Fintype V] [DecidableEq V] [DecidableRel R]
    (k : ℕ) (u v : V) :
    savitchDec R (k + 1) u v =
      Finset.univ.sup fun w : V ↦ savitchDec R k u w && savitchDec R k w v := rfl

/-- **Soundness and completeness of `savitchDec` for `SavitchReach`**: the executable Boolean
recursion returns `true` if and only if `SavitchReach R k u v` holds. -/
@[simp, grind =]
theorem savitchDec_eq_true_iff (R : V → V → Prop) [Fintype V] [DecidableEq V] [DecidableRel R]
    (k : ℕ) (u v : V) :
    savitchDec R k u v = true ↔ SavitchReach R k u v := by
  induction k generalizing u v with
  | zero => simp [savitchDec_zero]
  | succ k ih =>
    rw [savitchDec_succ, finset_sup_bool_eq_true_iff, savitchReach_succ]
    simp only [Finset.mem_univ, Bool.and_eq_true, true_and, ih]

/-- `savitchDec` returns `false` if and only if `SavitchReach R k u v` fails. -/
@[simp]
theorem savitchDec_eq_false_iff (R : V → V → Prop) [Fintype V] [DecidableEq V] [DecidableRel R]
    (k : ℕ) (u v : V) :
    savitchDec R k u v = false ↔ ¬ SavitchReach R k u v := by
  rw [← Bool.not_eq_true, savitchDec_eq_true_iff]

/-- **Soundness and completeness of `savitchDec` for `2 ^ k`-step reachability**: `savitchDec`
returns `true` if and only if `ReachesWithin R (2 ^ k) u v` holds. -/
theorem savitchDec_eq_true_iff_reachesWithin (R : V → V → Prop) [Fintype V] [DecidableEq V]
    [DecidableRel R] (k : ℕ) (u v : V) :
    savitchDec R k u v = true ↔ ReachesWithin R (2 ^ k) u v :=
  (savitchDec_eq_true_iff R k u v).trans (savitchReach_iff_reachesWithin R k u v)

/-- Constructive decidability of `SavitchReach R k u v` on finite decidable relations via
`savitchDec`. -/
instance instDecidableSavitchReach (R : V → V → Prop) [Fintype V] [DecidableEq V] [DecidableRel R]
    (k : ℕ) (u v : V) : Decidable (SavitchReach R k u v) :=
  decidable_of_iff (savitchDec R k u v = true) (savitchDec_eq_true_iff R k u v)

end SavitchRecursion

/-! ### Cycle Excision, Finite Walk Trimming, and Logarithmic-Depth Completeness -/

section FiniteCompleteness
variable {V : Type*}

/-- **Shortest-walk cycle excision**: whenever `ReflTransGen R u v` holds on an arbitrary vertex
type `V`, choosing a minimum-length walk yields an injective (loop-free) finite vertex sequence
`w : Fin (j + 1) → V` from `u` to `v` stepping along `R`. -/
theorem exists_injective_finWalk_of_reflTransGen {R : V → V → Prop} {u v : V}
    (h : ReflTransGen R u v) :
    ∃ j : ℕ, ∃ w : Fin (j + 1) → V,
      Injective w ∧ w 0 = u ∧ w (Fin.last j) = v ∧
        ∀ i : Fin j, R (w i.castSucc) (w i.succ) := by
  classical
  have hex : ∃ m : ℕ, ReachesExact R m u v := reflTransGen_iff_exists_reachesExact.mp h
  let m := Nat.find hex
  have hm : ReachesExact R m u v := Nat.find_spec hex
  obtain ⟨w, hw0, hwlast, hstep⟩ := reachesExact_iff_exists_finWalk.mp hm
  refine ⟨m, w, ?_, hw0, hwlast, hstep⟩
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  let d : ℕ := b.val - a.val
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  let m' : ℕ := m - d
  have hm'_lt : m' < m := by
    have hb_le : b.val ≤ m := Nat.le_of_lt_succ b.isLt
    omega
  let w' : Fin (m' + 1) → V := fun k ↦
    if k.val ≤ a.val then w ⟨k.val, by omega⟩ else w ⟨k.val + d, by omega⟩
  have hw'_exact : ReachesExact R m' u v := by
    refine reachesExact_iff_exists_finWalk.mpr ⟨w', ?_, ?_, fun i ↦ ?_⟩
    · simp only [w', Fin.val_zero, Nat.zero_le, ↓reduceIte]
      exact hw0
    · simp only [w', Fin.val_last]
      split_ifs with hle
      · have hma : m' = a.val ∧ b.val = m := by omega
        have heq1 : (⟨m', by omega⟩ : Fin (m + 1)) = a := Fin.ext hma.1
        have heq2 : Fin.last m = b := Fin.ext hma.2.symm
        rw [heq1, hab, ← heq2, hwlast]
      · have heq : (⟨m' + d, by omega⟩ : Fin (m + 1)) = Fin.last m := by
          ext; simp only [Fin.val_last]; omega
        rw [heq, hwlast]
    · simp only [w', Fin.val_castSucc, Fin.val_succ]
      split_ifs with h0 h1 h2
      · exact hstep ⟨i.val, by omega⟩
      · have hi_eq : i.val = a.val := by omega
        have ha_eq : (⟨i.val, by omega⟩ : Fin (m + 1)) = a := Fin.ext hi_eq
        have hb_succ : (⟨i.val + 1 + d, by omega⟩ : Fin (m + 1)) =
            (⟨b.val, by omega⟩ : Fin m).succ := by
          ext; simp only [Fin.val_succ]; omega
        rw [ha_eq, hab, hb_succ]
        exact hstep ⟨b.val, by omega⟩
      · omega
      · have hcast : (⟨i.val + d, by omega⟩ : Fin (m + 1)) =
            (⟨i.val + d, by omega⟩ : Fin m).castSucc := rfl
        have hsucc : (⟨i.val + 1 + d, by omega⟩ : Fin (m + 1)) =
            (⟨i.val + d, by omega⟩ : Fin m).succ := by
          ext; simp only [Fin.val_succ]; omega
        rw [hcast, hsucc]
        exact hstep ⟨i.val + d, by omega⟩
  exact Nat.find_min hex hm'_lt hw'_exact

/-- **Finite shortest-walk trimming**: on a finite vertex type `V`, whenever `ReflTransGen R u v`
holds, there exists a walk from `u` to `v` of exact length `j` with `j + 1 ≤ Fintype.card V`. -/
theorem exists_reachesExact_lt_card_of_reflTransGen [Fintype V] {R : V → V → Prop} {u v : V}
    (h : ReflTransGen R u v) :
    ∃ j : ℕ, j + 1 ≤ Fintype.card V ∧ ReachesExact R j u v := by
  obtain ⟨j, w, hinj, hw0, hwlast, hstep⟩ := exists_injective_finWalk_of_reflTransGen h
  have hcard : Fintype.card (Fin (j + 1)) ≤ Fintype.card V :=
    Fintype.card_le_of_injective w hinj
  rw [Fintype.card_fin] at hcard
  exact ⟨j, hcard, reachesExact_iff_exists_finWalk.mpr ⟨w, hw0, hwlast, hstep⟩⟩

/-- On any finite vertex type `V`, reflexive-transitive reachability between `u, v : V` is
equivalent to reachability in at most `Fintype.card V - 1` steps (note that `u : V` guarantees
`1 ≤ Fintype.card V`, so `Fintype.card V - 1` does not clamp). -/
theorem reachesWithin_card_sub_one_iff_reflTransGen [Fintype V] {R : V → V → Prop} (u v : V) :
    ReachesWithin R (Fintype.card V - 1) u v ↔ ReflTransGen R u v := by
  refine ⟨fun h ↦ h.reflTransGen, fun h ↦ ?_⟩
  obtain ⟨j, hjcard, hj⟩ := exists_reachesExact_lt_card_of_reflTransGen h
  exact ⟨j, by omega, hj⟩

/-- **Savitch's Finite Completeness Theorem**: on any finite vertex type `V` (including when `V` is
empty) and for every recursion depth `k : ℕ` satisfying `Fintype.card V ≤ 2 ^ k + 1`, depth-`k`
Savitch reachability coincides identically with `ReflTransGen R`. -/
theorem savitchReach_iff_reflTransGen_of_card_le [Fintype V] {R : V → V → Prop} {k : ℕ}
    (hk : Fintype.card V ≤ 2 ^ k + 1) (u v : V) :
    SavitchReach R k u v ↔ ReflTransGen R u v := by
  refine ⟨fun h ↦ h.reflTransGen, fun h ↦ ?_⟩
  obtain ⟨j, hjcard, hj⟩ := exists_reachesExact_lt_card_of_reflTransGen h
  exact (savitchReach_iff_reachesWithin R k u v).mpr ⟨j, by omega, hj⟩

/-- **Logarithmic-Depth Completeness of Savitch's Recursion**: on every finite vertex type `V`,
Savitch's middle-step recursion at depth `Nat.clog 2 (Fintype.card V)` (`⌈log₂ |V|⌉`) is sound and
complete for full reflexive-transitive reachability `ReflTransGen R`. -/
theorem savitchReach_clog_iff_reflTransGen [Fintype V] (R : V → V → Prop) (u v : V) :
    SavitchReach R (Nat.clog 2 (Fintype.card V)) u v ↔ ReflTransGen R u v := by
  have hle : Fintype.card V ≤ 2 ^ Nat.clog 2 (Fintype.card V) :=
    Nat.le_pow_clog Nat.one_lt_two (Fintype.card V)
  exact savitchReach_iff_reflTransGen_of_card_le (Nat.le_succ_of_le hle) u v

/-- On every finite decidable relation `R`, `savitchDec` at logarithmic depth
`Nat.clog 2 (Fintype.card V)` decides `ReflTransGen R u v`. -/
theorem savitchDec_clog_eq_true_iff_reflTransGen [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (u v : V) :
    savitchDec R (Nat.clog 2 (Fintype.card V)) u v = true ↔ ReflTransGen R u v :=
  (savitchDec_eq_true_iff R _ u v).trans (savitchReach_clog_iff_reflTransGen R u v)

end FiniteCompleteness

end Relation

/-! ### Digraph Bridges and Sharpness on Directed Path Graphs -/

namespace Digraph

section SavitchDigraph
variable {V W : Type*}

/-- Savitch's middle-step reachability predicate on a directed graph `D : Digraph V`. -/
def SavitchReach (D : Digraph V) (k : ℕ) (u v : V) : Prop :=
  Relation.SavitchReach D.Adj k u v

/-- Definitional unfolding of `Digraph.SavitchReach`. -/
lemma savitchReach_def (D : Digraph V) (k : ℕ) (u v : V) :
    D.SavitchReach k u v = Relation.SavitchReach D.Adj k u v := rfl

/-- Equivalence characterization of `Digraph.SavitchReach` via `Relation.SavitchReach`. -/
@[simp, grind =]
theorem savitchReach_iff {D : Digraph V} {k : ℕ} {u v : V} :
    D.SavitchReach k u v ↔ Relation.SavitchReach D.Adj k u v := .rfl

/-- Equivalence between `D.SavitchReach k u v` and `2 ^ k`-step reachability in `D`. -/
theorem savitchReach_iff_reachesWithin (D : Digraph V) (k : ℕ) (u v : V) :
    D.SavitchReach k u v ↔ Relation.ReachesWithin D.Adj (2 ^ k) u v :=
  Relation.savitchReach_iff_reachesWithin D.Adj k u v

/-- Monotonicity of `Digraph.SavitchReach` across spanning subdigraph inclusion `D₁ ≤ D₂` and
recursion depth `k ≤ ℓ`. -/
theorem SavitchReach.mono {D₁ D₂ : Digraph V} {k ℓ : ℕ} (hD : D₁ ≤ D₂) (hk : k ≤ ℓ) {u v : V}
    (h : D₁.SavitchReach k u v) : D₂.SavitchReach ℓ u v :=
  Relation.SavitchReach.mono hk hD h

/-- Pushforward of `Digraph.SavitchReach` along a relation homomorphism `RelHom D.Adj E.Adj`. -/
theorem SavitchReach.map {D : Digraph V} {E : Digraph W} (φ : RelHom D.Adj E.Adj) {k : ℕ} {u v : V}
    (h : D.SavitchReach k u v) : E.SavitchReach k (φ u) (φ v) :=
  Relation.SavitchReach.map φ (fun _ _ hadj ↦ φ.map_rel hadj) h

/-- Logarithmic-depth completeness of `Digraph.SavitchReach` on finite digraphs. -/
theorem savitchReach_clog_iff_reflTransGen [Fintype V] (D : Digraph V) (u v : V) :
    D.SavitchReach (Nat.clog 2 (Fintype.card V)) u v ↔ Relation.ReflTransGen D.Adj u v :=
  Relation.savitchReach_clog_iff_reflTransGen D.Adj u v

/-- Executable Boolean Savitch decision procedure on a finite digraph `D : Digraph V`. -/
def savitchDec (D : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (k : ℕ) (u v : V) : Bool :=
  Relation.savitchDec D.Adj k u v

/-- Definitional unfolding of `Digraph.savitchDec`. -/
lemma savitchDec_def (D : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (k : ℕ) (u v : V) :
    D.savitchDec k u v = Relation.savitchDec D.Adj k u v := rfl

/-- Soundness and completeness of `Digraph.savitchDec` for `Digraph.SavitchReach`. -/
@[simp, grind =]
theorem savitchDec_eq_true_iff (D : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (k : ℕ) (u v : V) :
    D.savitchDec k u v = true ↔ D.SavitchReach k u v :=
  Relation.savitchDec_eq_true_iff D.Adj k u v

/-- Constructive decidability of `D.SavitchReach k u v` on finite decidable digraphs. -/
instance instDecidableSavitchReach (D : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (k : ℕ) (u v : V) : Decidable (D.SavitchReach k u v) :=
  Relation.instDecidableSavitchReach D.Adj k u v

/-- Reflexivity of `Digraph.SavitchReach` at every recursion depth `k : ℕ`. -/
theorem savitchReach_refl (D : Digraph V) (k : ℕ) (u : V) : D.SavitchReach k u u :=
  Relation.savitchReach_refl D.Adj k u

/-- Every arc `D.Adj u v` satisfies `D.SavitchReach k u v` at every depth `k : ℕ`. -/
theorem savitchReach_of_adj {D : Digraph V} (k : ℕ) {u v : V} (h : D.Adj u v) :
    D.SavitchReach k u v :=
  Relation.savitchReach_of_rel k h

/-- Finite completeness of `Digraph.SavitchReach` whenever `Fintype.card V ≤ 2 ^ k + 1`. -/
theorem savitchReach_iff_reflTransGen_of_card_le [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : Fintype.card V ≤ 2 ^ k + 1) (u v : V) :
    D.SavitchReach k u v ↔ Relation.ReflTransGen D.Adj u v :=
  Relation.savitchReach_iff_reflTransGen_of_card_le hk u v

end SavitchDigraph

section DirectedPath
/-- The canonical directed path graph on `n + 1` vertices `Fin (n + 1)`, with directed arcs
`i → i + 1` (`j.val = i.val + 1`) for `0 ≤ i < n`. -/
def directedPathSucc (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj i j := j.val = i.val + 1

/-- Definitional unfolding of `Digraph.directedPathSucc`. -/
lemma directedPathSucc_def (n : ℕ) :
    directedPathSucc n = ⟨fun i j : Fin (n + 1) ↦ j.val = i.val + 1⟩ := rfl

/-- Adjacency characterization of `Digraph.directedPathSucc`:
`(directedPathSucc n).Adj i j` holds iff `j.val = i.val + 1`. -/
@[simp, grind =]
theorem directedPathSucc_adj {n : ℕ} (i j : Fin (n + 1)) :
    (directedPathSucc n).Adj i j ↔ j.val = i.val + 1 := .rfl

/-- Decidable adjacency on `Digraph.directedPathSucc n`. -/
instance instDecidableRelDirectedPathAdj (n : ℕ) : DecidableRel (directedPathSucc n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (j.val = i.val + 1))

/-- Exact `m`-step reachability in `directedPathSucc n` shifts vertex indices by exactly `m`. -/
@[simp, grind =]
theorem reachesExact_directedPath_iff {n m : ℕ} (i j : Fin (n + 1)) :
    Relation.ReachesExact (directedPathSucc n).Adj m i j ↔ j.val = i.val + m := by
  induction m generalizing i with
  | zero =>
    simp [Fin.ext_iff, eq_comm]
  | succ m ih =>
    rw [Relation.reachesExact_succ]
    constructor
    · rintro ⟨z, hiz, hzj⟩
      rw [directedPathSucc_adj] at hiz
      rw [ih z, hiz] at hzj
      omega
    · intro hjm
      have hi1 : i.val + 1 < n + 1 := by
        have hjlt : j.val < n + 1 := j.isLt
        omega
      refine ⟨⟨i.val + 1, hi1⟩, rfl, ?_⟩
      rw [ih]
      dsimp only
      omega

/-- At-most-`m`-step reachability in `directedPathSucc n` characterizes forward intervals of length
at most `m`: `i.val ≤ j.val ∧ j.val ≤ i.val + m`. -/
@[grind =]
theorem reachesWithin_directedPath_iff {n m : ℕ} (i j : Fin (n + 1)) :
    Relation.ReachesWithin (directedPathSucc n).Adj m i j ↔
      i.val ≤ j.val ∧ j.val ≤ i.val + m := by
  rw [Relation.reachesWithin_iff]
  constructor
  · rintro ⟨ℓ, hℓm, hℓ⟩
    rw [reachesExact_directedPath_iff] at hℓ
    omega
  · rintro ⟨hij, hjm⟩
    exact ⟨j.val - i.val, by omega, (reachesExact_directedPath_iff i j).mpr (by omega)⟩

/-- Full reflexive-transitive reachability in `directedPathSucc n` coincides with the standard order
`i ≤ j` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem reflTransGen_directedPath_iff {n : ℕ} (i j : Fin (n + 1)) :
    Relation.ReflTransGen (directedPathSucc n).Adj i j ↔ i ≤ j := by
  rw [Relation.reflTransGen_iff_exists_reachesExact]
  simp only [reachesExact_directedPath_iff, Fin.le_iff_val_le_val]
  exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun hij ↦ ⟨j.val - i.val, by omega⟩⟩

/-- Savitch reachability at depth `k` in `directedPathSucc n` holds iff `i ≤ j` and
`j.val ≤ i.val + 2 ^ k`. -/
theorem savitchReach_directedPath_iff {n k : ℕ} (i j : Fin (n + 1)) :
    (directedPathSucc n).SavitchReach k i j ↔ i.val ≤ j.val ∧ j.val ≤ i.val + 2 ^ k := by
  rw [savitchReach_iff_reachesWithin, reachesWithin_directedPath_iff]

/-- On the directed path `directedPathSucc (2 ^ k + 1)` with `2 ^ k + 2` vertices
(`Fin (2 ^ k + 2)`), the terminal vertex `Fin.last (2 ^ k + 1)` is reachable from `0` in
`2 ^ k + 1` steps. -/
theorem reflTransGen_directedPath_zero_last (k : ℕ) :
    Relation.ReflTransGen (directedPathSucc (2 ^ k + 1)).Adj 0 (Fin.last (2 ^ k + 1)) := by
  rw [reflTransGen_directedPath_iff]
  exact Fin.zero_le _

/-- On `directedPathSucc (2 ^ k + 1)`, Savitch's middle-step predicate at depth `k + 1` reaches the
terminal vertex `Fin.last (2 ^ k + 1)` from `0`. -/
theorem savitchReach_succ_directedPath_last (k : ℕ) :
    Relation.SavitchReach (directedPathSucc (2 ^ k + 1)).Adj (k + 1) 0 (Fin.last (2 ^ k + 1)) := by
  rw [Relation.savitchReach_iff_reachesWithin, reachesWithin_directedPath_iff]
  simp only [Fin.val_zero, Fin.val_last, zero_add, Nat.zero_le, true_and]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

/-- On `directedPathSucc (2 ^ k + 1)`, Savitch's middle-step predicate at depth `k` reaches vertex
`2 ^ k` from `0`. -/
theorem savitchReach_directedPath_two_pow (k : ℕ) :
    Relation.SavitchReach (directedPathSucc (2 ^ k + 1)).Adj k 0 ⟨2 ^ k, by omega⟩ := by
  rw [Relation.savitchReach_iff_reachesWithin, reachesWithin_directedPath_iff]
  simp

/-- **Sharpness of Savitch's `2 ^ k` horizon at every depth `k : ℕ`**: on the `[Nontrivial]`
directed path `directedPathSucc (2 ^ k + 1)` over `Fin (2 ^ k + 2)`, vertex `Fin.last (2 ^ k + 1)`
is reachable from `0` (and reached at depth `k + 1`), yet `SavitchReach` at depth `k` is
**false**! -/
theorem not_savitchReach_directedPath_last (k : ℕ) :
    ¬ Relation.SavitchReach (directedPathSucc (2 ^ k + 1)).Adj k 0 (Fin.last (2 ^ k + 1)) := by
  rw [Relation.savitchReach_iff_reachesWithin, reachesWithin_directedPath_iff]
  simp

/-- Combined sharpness package on the `[Nontrivial]` carrier `Fin (2 ^ k + 2)` at every depth `k`:
`0` reaches `Fin.last (2 ^ k + 1)` in `ReflTransGen` and at Savitch depth `k + 1`, reaches vertex
`2 ^ k` at Savitch depth `k`, and strictly fails to reach `Fin.last (2 ^ k + 1)` at depth `k`. -/
theorem directedPath_horizon_separation (k : ℕ) :
    Nontrivial (Fin (2 ^ k + 2)) ∧
      Relation.ReflTransGen (directedPathSucc (2 ^ k + 1)).Adj 0 (Fin.last (2 ^ k + 1)) ∧
      Relation.SavitchReach (directedPathSucc (2 ^ k + 1)).Adj (k + 1) 0 (Fin.last (2 ^ k + 1)) ∧
      Relation.SavitchReach (directedPathSucc (2 ^ k + 1)).Adj k 0 ⟨2 ^ k, by omega⟩ ∧
      ¬ Relation.SavitchReach (directedPathSucc (2 ^ k + 1)).Adj k 0 (Fin.last (2 ^ k + 1)) :=
  ⟨Fin.nontrivial_iff_two_le.mpr (Nat.le_add_left 2 (2 ^ k)),
    reflTransGen_directedPath_zero_last k,
    savitchReach_succ_directedPath_last k,
    savitchReach_directedPath_two_pow k,
    not_savitchReach_directedPath_last k⟩

end DirectedPath

end Digraph

/-! ### Deterministic State-Transition System Bridges (`StateTransition`) -/

namespace StateTransition

section BoundedStepEval
variable {σ : Type*} (f : σ → Option σ)

private theorem iterate_flip_bind_none :
    ∀ m : ℕ, (flip bind f)^[m] (none : Option σ) = none
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_flip_bind_none m

/-- Iterating `(flip bind f)` `m` times from `some a` produces `some b` if and only if `b` is
reachable from `a` in exactly `m` deterministic transitions `y ∈ f x`. -/
theorem iterate_flip_bind_eq_some_iff (m : ℕ) (a b : σ) :
    (flip bind f)^[m] (some a) = some b ↔ Relation.ReachesExact (fun x y ↦ y ∈ f x) m a b := by
  induction m generalizing a with
  | zero => simp [eq_comm]
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[m] (f a) = some b ↔ _
    rcases hfa : f a with _ | z
    · rw [iterate_flip_bind_none f m]
      simp [hfa]
    · rw [ih z]
      simp [hfa]

/-- Existence of a deterministic `EvalsToInTime f a (some b) m` witness is equivalent to
at-most-`m`-step reachability `Relation.ReachesWithin (fun x y ↦ y ∈ f x) m a b`. -/
theorem nonempty_evalsToInTime_some_iff_reachesWithin (m : ℕ) (a b : σ) :
    Nonempty (EvalsToInTime f a (some b) m) ↔
      Relation.ReachesWithin (fun x y ↦ y ∈ f x) m a b := by
  rw [Relation.reachesWithin_iff]
  constructor
  · rintro ⟨h⟩
    exact ⟨h.steps, h.steps_le_m, (iterate_flip_bind_eq_some_iff f h.steps a b).mp h.evals_in_steps⟩
  · rintro ⟨j, hjm, hj⟩
    exact ⟨⟨⟨j, (iterate_flip_bind_eq_some_iff f j a b).mpr hj⟩, hjm⟩⟩

/-- Existence of an unbounded `EvalsTo f a (some b)` witness coincides with
`StateTransition.Reaches` (`ReflTransGen (fun x y ↦ y ∈ f x)`). -/
theorem nonempty_evalsTo_some_iff_reaches (a b : σ) :
    Nonempty (EvalsTo f a (some b)) ↔ Reaches f a b := by
  change Nonempty (EvalsTo f a (some b)) ↔ Relation.ReflTransGen (fun x y ↦ y ∈ f x) a b
  rw [Relation.reflTransGen_iff_exists_reachesExact]
  exact ⟨fun ⟨h⟩ ↦ ⟨h.steps, (iterate_flip_bind_eq_some_iff f h.steps a b).mp h.evals_in_steps⟩,
    fun ⟨j, hj⟩ ↦ ⟨⟨j, (iterate_flip_bind_eq_some_iff f j a b).mpr hj⟩⟩⟩

/-- **Savitch Bridge for `StateTransition`**: Savitch's middle-step predicate at depth `k` on the
one-step transition relation `fun x y ↦ y ∈ f x` holds iff `f` evaluates `a` to `some b` within
time `2 ^ k` (`EvalsToInTime f a (some b) (2 ^ k)`). -/
theorem savitchReach_step_iff_nonempty_evalsToInTime (k : ℕ) (a b : σ) :
    Relation.SavitchReach (fun x y ↦ y ∈ f x) k a b ↔
      Nonempty (EvalsToInTime f a (some b) (2 ^ k)) :=
  (Relation.savitchReach_iff_reachesWithin _ k a b).trans
    (nonempty_evalsToInTime_some_iff_reachesWithin f (2 ^ k) a b).symm

/-- On a finite state space `σ`, Savitch's middle-step predicate at logarithmic depth
`Nat.clog 2 (Fintype.card σ)` characterizes `StateTransition.Reaches f a b`. -/
theorem savitchReach_clog_step_iff_reaches [Fintype σ] (a b : σ) :
    Relation.SavitchReach (fun x y ↦ y ∈ f x) (Nat.clog 2 (Fintype.card σ)) a b ↔
      Reaches f a b :=
  Relation.savitchReach_clog_iff_reflTransGen (fun x y ↦ y ∈ f x) a b

end BoundedStepEval

end StateTransition
