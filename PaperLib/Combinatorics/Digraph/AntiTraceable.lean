module

public import PaperLib.Combinatorics.Digraph.DirectedRegularity
public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Data.ENat.Lattice
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traceability, Anti-Traceability, Compositions, Paley/Rotational Tournaments, and Matchings

This module provides paper-independent canonical definitions and foundational lemmas for
traceability, anti-traceability, digraph compositions, Paley and rotational tournaments,
regularity out-degree bounds, and complete-graph matching decompositions:

1. **Traceability and the Traceability Conjecture**:
   `Digraph.IsTraceable`, `Digraph.IsKTraceable`, and the open `Digraph.TraceabilityConjecture`
   of van Aardt, Dunbar, Frick, Nielsen, and Oellermann (2008).
2. **Anti-directed paths, cycles, anti-traceability, and threshold `f(k)`**:
   alternating-direction path lists `Digraph.IsAlternatingDirs` and `Digraph.IsAntiDirectedPath`,
   canonical `orientedPath`/`orientedCycle` containment predicates
   `Digraph.ContainsAntiDirectedPath`, `Digraph.HasAntiDirectedHamiltonPath`,
   `Digraph.ContainsAntiDirectedCycle`, `Digraph.HasAntiDirectedHamiltonCycle`,
   `Digraph.IsAntiTraceable`, `Digraph.IsKAntiTraceable`, and `Digraph.antiTraceableThreshold`.
3. **Digraph compositions and extended transitive tournaments**:
   `Digraph.compose` ($D[H_1, \dots, H_n]$) and bounded-part extended transitive tournaments
   `Digraph.IsExtendedTransitiveTournamentOfCardLe`.
4. **Paley and rotational tournaments**:
   `Digraph.paleyTournament` on finite fields of cardinality `≡ 3 (mod 4)` and
   `Digraph.rotationalTournament` on `ZMod (2 * k + 1)`, with tournament and self-converse APIs.
5. **Regularity out-degree bound and complete-graph matching decomposition**:
   `Digraph.card_filter_out_lt_of_isDirUniform` and
   `SimpleGraph.exists_top_matching_decomposition_card_le`.

## Main declarations

- `Digraph.IsTraceable`, `Digraph.IsKTraceable`, `Digraph.TraceabilityConjecture`
- `Digraph.IsAlternatingDirs`, `Digraph.IsAntiDirectedPath`, `Digraph.ContainsAntiDirectedPath`,
  `Digraph.HasAntiDirectedHamiltonPath`, `Digraph.ContainsAntiDirectedCycle`,
  `Digraph.HasAntiDirectedHamiltonCycle`, `Digraph.IsAntiTraceable`, `Digraph.IsKAntiTraceable`,
  `Digraph.antiTraceableThreshold`
- `Digraph.compose`, `Digraph.IsExtendedTransitiveTournamentOfCardLe`
- `Digraph.paleyTournament`, `Digraph.isTournament_paleyTournament`, `Digraph.rotationalTournament`,
  `Digraph.isTournament_rotationalTournament`
- `Digraph.card_filter_out_lt_of_isDirUniform`,
  `SimpleGraph.exists_top_matching_decomposition_card_le`
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### Section 1: Traceability and Anti-Traceability Definitions -/

section Traceability

/-- A finite digraph `D` is **traceable** if it contains a directed Hamiltonian path. -/
def IsTraceable {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  D.HasDirectedHamiltonPath

lemma isTraceable_def {V : Type*} [Fintype V] (D : Digraph V) :
    D.IsTraceable = D.HasDirectedHamiltonPath := rfl

@[simp, grind =] theorem isTraceable_iff {V : Type*} [Fintype V] {D : Digraph V} :
    D.IsTraceable ↔ D.HasDirectedHamiltonPath := .rfl

/-- A finite digraph `D` is **`k`-traceable** if `k ≤ |V|` and every induced subdigraph of
order `k` is traceable. -/
def IsKTraceable {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  k ≤ Fintype.card V ∧ ∀ S : Finset V, #S = k → (D.induce (S : Set V)).IsTraceable

lemma isKTraceable_def {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ) :
    D.IsKTraceable k =
      (k ≤ Fintype.card V ∧ ∀ S : Finset V, #S = k → (D.induce (S : Set V)).IsTraceable) := rfl

@[simp, grind =] theorem isKTraceable_iff {V : Type*} [Fintype V] {D : Digraph V} {k : ℕ} :
    D.IsKTraceable k ↔
      k ≤ Fintype.card V ∧ ∀ S : Finset V, #S = k → (D.induce (S : Set V)).IsTraceable := .rfl

/-- **Traceability Conjecture** (van Aardt, Dunbar, Frick, Nielsen, Oellermann, 2008): for every
integer `k ≥ 2`, every `k`-traceable oriented graph of order at least `2 * k - 1` is traceable. -/
def TraceabilityConjecture.{u} : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ {V : Type u} [Fintype V] (D : Digraph V),
    D.IsOriented → 2 * k - 1 ≤ Fintype.card V → D.IsKTraceable k → D.IsTraceable

lemma traceabilityConjecture_def.{u} :
    TraceabilityConjecture.{u} =
      (∀ k : ℕ, 2 ≤ k → ∀ {V : Type u} [Fintype V] (D : Digraph V),
        D.IsOriented → 2 * k - 1 ≤ Fintype.card V → D.IsKTraceable k → D.IsTraceable) := rfl

end Traceability

/-! ### Section 2: Alternating Paths, Anti-Directed Paths/Cycles, and `f(k)` -/

section AntiDirectedPaths

variable {V W : Type*}

private lemma xor_decide_succ (b : Bool) (j : ℕ) :
    (!b ^^ decide (j % 2 = 1)) = (b ^^ decide ((j + 1) % 2 = 1)) := by
  cases b <;> rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h, Nat.add_mod]

/-- `D.IsAlternatingDirs b P` holds when consecutive vertices in `P` are joined by arcs in `D`
whose directions alternate, starting with `u → v` if `b = true` and `v → u` if `b = false`. -/
def IsAlternatingDirs (D : Digraph V) : Bool → List V → Prop
  | _, [] => True
  | _, [_] => True
  | b, u :: v :: rest =>
      (if b then D.Adj u v else D.Adj v u) ∧ D.IsAlternatingDirs (!b) (v :: rest)

@[simp] theorem isAlternatingDirs_nil (D : Digraph V) (b : Bool) :
    D.IsAlternatingDirs b [] ↔ True := .rfl

@[simp] theorem isAlternatingDirs_singleton (D : Digraph V) (b : Bool) (v : V) :
    D.IsAlternatingDirs b [v] ↔ True := .rfl

@[simp, grind =] theorem isAlternatingDirs_cons_cons (D : Digraph V) (b : Bool) (u v : V)
    (rest : List V) :
    D.IsAlternatingDirs b (u :: v :: rest) ↔
      (if b then D.Adj u v else D.Adj v u) ∧ D.IsAlternatingDirs (!b) (v :: rest) := .rfl

theorem IsAlternatingDirs.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {b : Bool} {P : List V}
    (h : D₁.IsAlternatingDirs b P) : D₂.IsAlternatingDirs b P := by
  induction P generalizing b with
  | nil => trivial
  | cons u rest ih =>
    cases rest with
    | nil => trivial
    | cons v tl =>
      rcases h with ⟨hadj, hrest⟩
      refine ⟨?_, ih hrest⟩
      cases b <;> exact hle hadj

@[simp] theorem isAlternatingDirs_reverse_digraph (D : Digraph V) (b : Bool) (P : List V) :
    D.reverse.IsAlternatingDirs b P ↔ D.IsAlternatingDirs (!b) P := by
  induction P generalizing b with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v tl =>
      simp only [isAlternatingDirs_cons_cons, reverse_adj, ih, Bool.not_not]
      cases b <;> simp

theorem IsAlternatingDirs.map_hom {D : Digraph V} {E : Digraph W} (φ : D.Hom E) {b : Bool}
    {P : List V} (h : D.IsAlternatingDirs b P) : E.IsAlternatingDirs b (P.map φ) := by
  induction P generalizing b with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v tl =>
      rcases h with ⟨hadj, hrest⟩
      refine ⟨?_, ih hrest⟩
      cases b <;> exact φ.map_rel hadj

theorem isAlternatingDirs_induce_iff (D : Digraph V) (S : Set V) (b : Bool) (P : List S) :
    (D.induce S).IsAlternatingDirs b P ↔ D.IsAlternatingDirs b (P.map Subtype.val) := by
  induction P generalizing b with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v tl => simp only [List.map_cons, isAlternatingDirs_cons_cons, induce_adj, ih]

theorem isAlternatingDirs_iso_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (b : Bool)
    (P : List V) :
    E.IsAlternatingDirs b (P.map φ) ↔ D.IsAlternatingDirs b P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_hom φ.toRelEmbedding.toRelHom⟩
  simpa [List.map_map] using h.map_hom φ.symm.toRelEmbedding.toRelHom

theorem isAlternatingDirs_iff_forall_getElem {D : Digraph V} {b : Bool} {P : List V} :
    D.IsAlternatingDirs b P ↔
      ∀ (i : ℕ) (hi : i + 1 < P.length),
        if (b ^^ decide (i % 2 = 1)) then D.Adj P[i] P[i + 1] else D.Adj P[i + 1] P[i] := by
  induction P generalizing b with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v tl =>
      simp only [isAlternatingDirs_cons_cons, ih, List.length_cons]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ j =>
          have hstep := hrest j (by omega)
          simpa only [List.getElem_cons_succ, xor_decide_succ] using hstep
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun j hj ↦ ?_⟩
        have hstep := h (j + 1) (by omega)
        simpa only [List.getElem_cons_succ, xor_decide_succ] using hstep

theorem IsAlternatingDirs.take {D : Digraph V} {b : Bool} {P : List V}
    (h : D.IsAlternatingDirs b P) (n : ℕ) : D.IsAlternatingDirs b (P.take n) := by
  induction n generalizing b P with
  | zero => simp
  | succ k ih =>
    cases P with
    | nil => simp
    | cons u rest =>
      cases rest with
      | nil => simp
      | cons v tl =>
        cases k with
        | zero => simp
        | succ m => simpa [List.take_succ_cons] using ⟨h.1, ih h.2⟩

theorem IsAlternatingDirs.drop {D : Digraph V} {b : Bool} {P : List V}
    (h : D.IsAlternatingDirs b P) (n : ℕ) :
    D.IsAlternatingDirs (b ^^ decide (n % 2 = 1)) (P.drop n) := by
  induction n generalizing b P with
  | zero => simpa using h
  | succ k ih =>
    cases P with
    | nil => simp
    | cons u rest =>
      cases rest with
      | nil => simp
      | cons v tl =>
        rw [List.drop_succ_cons, ← xor_decide_succ]
        exact ih h.2

theorem IsAlternatingDirs.append {D : Digraph V} {b₁ b₂ : Bool} {xs ys : List V} {x : V}
    (hxs : xs ≠ []) (h₁ : D.IsAlternatingDirs b₁ (xs ++ [x]))
    (h₂ : D.IsAlternatingDirs b₂ (x :: ys))
    (hdir : b₂ = (b₁ ^^ decide (xs.length % 2 = 1))) :
    D.IsAlternatingDirs b₁ (xs ++ x :: ys) := by
  induction xs generalizing b₁ with
  | nil => exact (hxs rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil =>
      have hb : b₂ = !b₁ := by simpa using hdir
      subst hb; simpa using ⟨h₁.1, h₂⟩
    | cons b tl' =>
      refine ⟨h₁.1, ih (by simp) h₁.2 ?_⟩
      rw [hdir, List.length_cons, ← xor_decide_succ]

theorem IsAlternatingDirs.reverse_list {D : Digraph V} {b : Bool} {P : List V}
    (h : D.IsAlternatingDirs b P) :
    D.IsAlternatingDirs (b ^^ decide (P.length % 2 = 0)) P.reverse := by
  rw [isAlternatingDirs_iff_forall_getElem] at h ⊢
  intro i hi
  have hlen : P.reverse.length = P.length := List.length_reverse
  rw [hlen] at hi
  have hj : P.length - 2 - i + 1 < P.length := by omega
  have h1 : P.reverse[i] = P[P.length - 2 - i + 1] := by
    rw [List.getElem_reverse]; congr 1; omega
  have h2 : P.reverse[i + 1] = P[P.length - 2 - i] := by
    rw [List.getElem_reverse]; congr 1; omega
  have hp : ((b ^^ decide (P.length % 2 = 0)) ^^ decide (i % 2 = 1)) =
      !(b ^^ decide ((P.length - 2 - i) % 2 = 1)) := by
    rcases Nat.mod_two_eq_zero_or_one P.length with hL | hL <;>
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · have hjpar : (P.length - 2 - i) % 2 = 0 := by omega
      cases b <;> simp [hL, hi0, hjpar]
    · have hjpar : (P.length - 2 - i) % 2 = 1 := by omega
      cases b <;> simp [hL, hi1, hjpar]
    · have hjpar : (P.length - 2 - i) % 2 = 1 := by omega
      cases b <;> simp [hL, hi0, hjpar]
    · have hjpar : (P.length - 2 - i) % 2 = 0 := by omega
      cases b <;> simp [hL, hi1, hjpar]
  have hstep := h (P.length - 2 - i) hj
  rw [h1, h2, hp]
  cases hdir : (b ^^ decide ((P.length - 2 - i) % 2 = 1))
  · simpa [hdir] using hstep
  · simpa [hdir] using hstep

/-- A vertex list `P : List V` is an **anti-directed path** in `D` if it is nonempty, has no
duplicate vertices, and consecutive pairs are joined by arcs in alternating directions. -/
def IsAntiDirectedPath (D : Digraph V) (P : List V) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ ∃ b : Bool, D.IsAlternatingDirs b P

lemma isAntiDirectedPath_def (D : Digraph V) (P : List V) :
    D.IsAntiDirectedPath P = (P ≠ [] ∧ P.Nodup ∧ ∃ b : Bool, D.IsAlternatingDirs b P) := rfl

@[grind =] theorem isAntiDirectedPath_iff {D : Digraph V} {P : List V} :
    D.IsAntiDirectedPath P ↔ P ≠ [] ∧ P.Nodup ∧ ∃ b : Bool, D.IsAlternatingDirs b P := .rfl

theorem IsAntiDirectedPath.ne_nil {D : Digraph V} {P : List V} (h : D.IsAntiDirectedPath P) :
    P ≠ [] := h.1

theorem IsAntiDirectedPath.nodup {D : Digraph V} {P : List V} (h : D.IsAntiDirectedPath P) :
    P.Nodup := h.2.1

theorem IsAntiDirectedPath.length_pos {D : Digraph V} {P : List V}
    (h : D.IsAntiDirectedPath P) : 0 < P.length :=
  List.length_pos_iff.mpr h.ne_nil

@[simp] theorem isAntiDirectedPath_singleton (D : Digraph V) (v : V) :
    D.IsAntiDirectedPath [v] :=
  ⟨by simp, by simp, ⟨true, trivial⟩⟩

theorem IsAntiDirectedPath.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {P : List V}
    (h : D₁.IsAntiDirectedPath P) : D₂.IsAntiDirectedPath P :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ hb ↦ hb.mono hle⟩

@[simp] theorem isAntiDirectedPath_reverse_digraph_iff (D : Digraph V) (P : List V) :
    D.reverse.IsAntiDirectedPath P ↔ D.IsAntiDirectedPath P := by
  simp only [isAntiDirectedPath_iff, isAlternatingDirs_reverse_digraph]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨b, hb⟩ ↦ ⟨!b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨!b, by simpa using hb⟩⟩

theorem IsAntiDirectedPath.reverse_list {D : Digraph V} {P : List V}
    (h : D.IsAntiDirectedPath P) : D.IsAntiDirectedPath P.reverse :=
  ⟨by simpa using h.1, List.nodup_reverse.mpr h.2.1,
    let ⟨b, hb⟩ := h.2.2; ⟨_, hb.reverse_list⟩⟩

theorem isAntiDirectedPath_reverse_list_iff {D : Digraph V} {P : List V} :
    D.IsAntiDirectedPath P.reverse ↔ D.IsAntiDirectedPath P :=
  ⟨fun h ↦ by simpa using h.reverse_list, IsAntiDirectedPath.reverse_list⟩

theorem IsAntiDirectedPath.induce_map {D : Digraph V} {S : Set V} {P : List S}
    (h : (D.induce S).IsAntiDirectedPath P) : D.IsAntiDirectedPath (P.map Subtype.val) :=
  ⟨List.map_eq_nil_iff.not.mpr h.1, h.2.1.map Subtype.val_injective,
    let ⟨b, hb⟩ := h.2.2; ⟨b, (isAlternatingDirs_induce_iff D S b P).mp hb⟩⟩

theorem IsAntiDirectedPath.iso_map {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {P : List V}
    (h : D.IsAntiDirectedPath P) : E.IsAntiDirectedPath (P.map φ) :=
  ⟨List.map_eq_nil_iff.not.mpr h.1, h.2.1.map φ.injective,
    let ⟨b, hb⟩ := h.2.2; ⟨b, (isAlternatingDirs_iso_iff φ b P).mpr hb⟩⟩

theorem Iso.isAntiDirectedPath_map_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {P : List V} : E.IsAntiDirectedPath (P.map φ) ↔ D.IsAntiDirectedPath P :=
  ⟨fun h ↦ by simpa [List.map_map] using h.iso_map φ.symm, fun h ↦ h.iso_map φ⟩

theorem IsAntiDirectedPath.take {D : Digraph V} {P : List V} (h : D.IsAntiDirectedPath P)
    {k : ℕ} (hk : 1 ≤ k) : D.IsAntiDirectedPath (P.take k) :=
  ⟨fun hnil ↦ by
    have hlen : (P.take k).length = 0 := by rw [hnil]; rfl
    rw [List.length_take] at hlen; have := h.length_pos; omega,
   h.nodup.take, let ⟨b, hb⟩ := h.2.2; ⟨b, hb.take k⟩⟩

theorem IsAntiDirectedPath.drop {D : Digraph V} {P : List V} (h : D.IsAntiDirectedPath P)
    {k : ℕ} (hk : k < P.length) : D.IsAntiDirectedPath (P.drop k) :=
  ⟨fun hnil ↦ by
    have hlen : (P.drop k).length = 0 := by rw [hnil]; rfl
    rw [List.length_drop] at hlen; omega,
   h.nodup.drop, let ⟨b, hb⟩ := h.2.2; ⟨_, hb.drop k⟩⟩

/-- `D.ContainsAntiDirectedPath m` holds when `1 ≤ m` and `D` contains a copy of an anti-directed
`orientedPath (m - 1) dirs` on `m` vertices. -/
def ContainsAntiDirectedPath (D : Digraph V) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ dirs : Fin (m - 1) → Bool,
    (orientedPath (m - 1) dirs).IsAntiDirected ∧ (orientedPath (m - 1) dirs).ContainsCopy D

lemma containsAntiDirectedPath_def (D : Digraph V) (m : ℕ) :
    D.ContainsAntiDirectedPath m =
      (1 ≤ m ∧ ∃ dirs : Fin (m - 1) → Bool,
        (orientedPath (m - 1) dirs).IsAntiDirected ∧
          (orientedPath (m - 1) dirs).ContainsCopy D) := rfl

@[grind =] theorem containsAntiDirectedPath_iff {D : Digraph V} {m : ℕ} :
    D.ContainsAntiDirectedPath m ↔
      1 ≤ m ∧ ∃ dirs : Fin (m - 1) → Bool,
        (orientedPath (m - 1) dirs).IsAntiDirected ∧
          (orientedPath (m - 1) dirs).ContainsCopy D := .rfl

/-- Bridge between canonical `orientedPath` copies and alternating vertex lists. -/
theorem containsAntiDirectedPath_iff_exists_isAntiDirectedPath {D : Digraph V} {m : ℕ} :
    D.ContainsAntiDirectedPath m ↔
      1 ≤ m ∧ ∃ P : List V, D.IsAntiDirectedPath P ∧ P.length = m := by
  constructor
  · rintro ⟨hm, dirs, had, ⟨f⟩⟩
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    refine ⟨hm, List.ofFn f, ⟨?_, List.nodup_ofFn.mpr f.injective, ?_⟩, by simp [hm1]⟩
    · intro hnil
      have := congrArg List.length hnil
      simp only [List.length_ofFn, List.length_nil] at this
      omega
    · refine ⟨if h0 : 0 < m - 1 then dirs ⟨0, h0⟩ else true, ?_⟩
      rw [isAlternatingDirs_iff_forall_getElem]
      intro i hi
      rw [List.length_ofFn] at hi
      have hhi : i < m - 1 := by omega
      have h0 : 0 < m - 1 := by omega
      have hparity : ∀ (k : ℕ) (hk : k < m - 1),
          dirs ⟨k, hk⟩ = (dirs ⟨0, h0⟩ ^^ decide (k % 2 = 1)) := fun k ↦ by
        induction k with
        | zero => intro _; simp
        | succ k' ih =>
          intro hk'
          have hk'' : k' < m - 1 := by omega
          have hneq := (isAntiDirected_orientedPath_iff.mp had) k' hk'
          have ih' := ih hk''
          have hpar := xor_decide_succ (dirs ⟨0, h0⟩) k'
          cases hd0 : dirs ⟨0, h0⟩ <;> cases hdk : dirs ⟨k', hk''⟩ <;>
            cases hdk1 : dirs ⟨k' + 1, hk'⟩ <;> simp_all
      have hdir := hparity i hhi
      simp only [h0, ↓reduceDIte, List.getElem_ofFn]
      rw [← hdir]
      cases hd : dirs ⟨i, hhi⟩
      · simpa using f.map_adj (by
          rw [orientedPath_adj]; exact .inr ⟨hhi, rfl, hd⟩ :
            (orientedPath (m - 1) dirs).Adj ⟨i + 1, by omega⟩ ⟨i, by omega⟩)
      · simpa using f.map_adj (by
          rw [orientedPath_adj]; exact .inl ⟨hhi, rfl, hd⟩ :
            (orientedPath (m - 1) dirs).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
  · rintro ⟨hm, P, ⟨hne, hnodup, b, hb⟩, hlen⟩
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    let dirs : Fin (m - 1) → Bool := fun i ↦ b ^^ decide (i.val % 2 = 1)
    refine ⟨hm, dirs, isAntiDirected_orientedPath_iff.mpr fun i hi ↦ ?_, ?_⟩
    · simp only [dirs]
      have hpar := xor_decide_succ b i
      cases h1 : (b ^^ decide (i % 2 = 1)) <;> cases h2 : (b ^^ decide ((i + 1) % 2 = 1)) <;>
        simp_all
    · refine ⟨⟨⟨fun i ↦ P[i.val]'(by omega), fun {i j} hij ↦ ?_⟩, fun {i j} heq ↦ ?_⟩⟩
      · rw [orientedPath_adj] at hij
        rw [isAlternatingDirs_iff_forall_getElem] at hb
        rcases hij with ⟨hi, hji, hd⟩ | ⟨hj, hij, hd⟩
        · have hstep := hb i.val (by omega)
          have hd' : (b ^^ decide (i.val % 2 = 1)) = true := hd
          simp only [hd', ↓reduceIte] at hstep
          simpa [hji] using hstep
        · have hstep := hb j.val (by omega)
          have hd' : (b ^^ decide (j.val % 2 = 1)) = false := hd
          simp only [hd', Bool.false_eq_true, ↓reduceIte] at hstep
          simpa [hij] using hstep
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)

/-- A finite digraph `D` contains a **Hamiltonian anti-directed path** if `V` is nonempty and
`D` contains an anti-directed path of order `Fintype.card V`. -/
def HasAntiDirectedHamiltonPath [Fintype V] (D : Digraph V) : Prop :=
  Nonempty V ∧ D.ContainsAntiDirectedPath (Fintype.card V)

lemma hasAntiDirectedHamiltonPath_def [Fintype V] (D : Digraph V) :
    D.HasAntiDirectedHamiltonPath =
      (Nonempty V ∧ D.ContainsAntiDirectedPath (Fintype.card V)) := rfl

@[grind =] theorem hasAntiDirectedHamiltonPath_iff [Fintype V] {D : Digraph V} :
    D.HasAntiDirectedHamiltonPath ↔
      Nonempty V ∧ D.ContainsAntiDirectedPath (Fintype.card V) := .rfl

theorem hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath [Fintype V] {D : Digraph V} :
    D.HasAntiDirectedHamiltonPath ↔
      ∃ P : List V, D.IsAntiDirectedPath P ∧ P.length = Fintype.card V := by
  rw [hasAntiDirectedHamiltonPath_iff, containsAntiDirectedPath_iff_exists_isAntiDirectedPath]
  refine ⟨fun ⟨_, _, P, hP, hlen⟩ ↦ ⟨P, hP, hlen⟩, fun ⟨P, hP, hlen⟩ ↦ ?_⟩
  have hpos : 0 < Fintype.card V := hlen ▸ hP.length_pos
  exact ⟨Fintype.card_pos_iff.mp hpos, hpos, P, hP, hlen⟩

theorem HasAntiDirectedHamiltonPath.mono [Fintype V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : D₁.HasAntiDirectedHamiltonPath) : D₂.HasAntiDirectedHamiltonPath := by
  rw [hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath] at h ⊢
  exact h.imp fun _ ⟨hP, hlen⟩ ↦ ⟨hP.mono hle, hlen⟩

@[simp] theorem hasAntiDirectedHamiltonPath_reverse_iff [Fintype V] (D : Digraph V) :
    D.reverse.HasAntiDirectedHamiltonPath ↔ D.HasAntiDirectedHamiltonPath := by
  simp [hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]

theorem Iso.hasAntiDirectedHamiltonPath_iff [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) :
    D.HasAntiDirectedHamiltonPath ↔ E.HasAntiDirectedHamiltonPath := by
  simp only [hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  constructor
  · rintro ⟨P, hP, hlen⟩
    exact ⟨P.map φ, hP.iso_map φ, by simpa [hcard] using hlen⟩
  · rintro ⟨Q, hQ, hlen⟩
    exact ⟨Q.map φ.symm, hQ.iso_map φ.symm, by simpa [hcard] using hlen⟩

/-- `D.ContainsAntiDirectedCycle m` holds when `3 ≤ m` and `D` contains a copy of an
anti-directed `orientedCycle m dirs`. -/
def ContainsAntiDirectedCycle (D : Digraph V) (m : ℕ) : Prop :=
  3 ≤ m ∧ ∃ dirs : ZMod m → Bool,
    (orientedCycle m dirs).IsAntiDirected ∧ (orientedCycle m dirs).ContainsCopy D

lemma containsAntiDirectedCycle_def (D : Digraph V) (m : ℕ) :
    D.ContainsAntiDirectedCycle m =
      (3 ≤ m ∧ ∃ dirs : ZMod m → Bool,
        (orientedCycle m dirs).IsAntiDirected ∧ (orientedCycle m dirs).ContainsCopy D) := rfl

@[grind =] theorem containsAntiDirectedCycle_iff {D : Digraph V} {m : ℕ} :
    D.ContainsAntiDirectedCycle m ↔
      3 ≤ m ∧ ∃ dirs : ZMod m → Bool,
        (orientedCycle m dirs).IsAntiDirected ∧ (orientedCycle m dirs).ContainsCopy D := .rfl

private lemma isAntiDirected_orientedCycle_iff {m : ℕ} (hm : 3 ≤ m) {dirs : ZMod m → Bool} :
    (orientedCycle m dirs).IsAntiDirected ↔ ∀ i : ZMod m, dirs (i + 1) = !dirs i := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · intro had i
    by_contra heq
    have hdir : dirs i = dirs (i + 1) := by
      cases h1 : dirs i <;> cases h2 : dirs (i + 1) <;> simp_all
    cases hd : dirs i
    · have h12 : (orientedCycle m dirs).Adj (i + 2) (i + 1) := by
        rw [orientedCycle_adj]; refine .inr ⟨by ring, ?_⟩; rw [← hdir, hd]
      have h10 : (orientedCycle m dirs).Adj (i + 1) i := by
        rw [orientedCycle_adj]; exact .inr ⟨rfl, hd⟩
      exact had (i + 2) (i + 1) i ⟨h12, h10⟩
    · have h01 : (orientedCycle m dirs).Adj i (i + 1) := by
        rw [orientedCycle_adj]; exact .inl ⟨rfl, hd⟩
      have h12 : (orientedCycle m dirs).Adj (i + 1) (i + 2) := by
        rw [orientedCycle_adj]; refine .inl ⟨by ring, ?_⟩; rw [← hdir, hd]
      exact had i (i + 1) (i + 2) ⟨h01, h12⟩
  · intro halt u v w ⟨huv, hvw⟩
    rw [orientedCycle_adj] at huv hvw
    rcases huv with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hvw with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · have := halt u; simp [h1, h2'] at this
    · have hsub : u = w := add_right_cancel h2; subst hsub; simp [h1] at h2'
    · simp [h1] at h2'
    · have := halt w; rw [h2] at h1; simp [h1, h2'] at this

theorem ContainsAntiDirectedCycle.even_and_four_le {D : Digraph V} {m : ℕ}
    (h : D.ContainsAntiDirectedCycle m) : 4 ≤ m ∧ Even m := by
  rcases h with ⟨hm, dirs, had, _⟩
  have : NeZero m := ⟨by omega⟩
  have halt := (isAntiDirected_orientedCycle_iff hm).mp had
  have heven : Even m := by
    by_contra hodd
    have hiter : ∀ k : ℕ, dirs (k : ZMod m) = (Nat.iterate Bool.not k) (dirs 0) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, halt, ih, Function.iterate_succ_apply']
    have hflip : ∀ k : ℕ,
        (Nat.iterate Bool.not k) (dirs 0) = if Even k then dirs 0 else !dirs 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [Function.iterate_succ_apply', ih, Nat.even_add_one]; split_ifs <;> simp
    have hm0 := hiter m
    rw [ZMod.natCast_self, hflip m, ite_eq_right_iff.mpr (fun he ↦ (hodd he).elim)] at hm0
    cases hd0 : dirs 0 <;> simp [hd0] at hm0
  exact ⟨by obtain ⟨r, hr⟩ := heven; omega, heven⟩

theorem containsAntiDirectedCycle_of_fn {D : Digraph V} {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (v : ZMod m → V) (hinj : Injective v)
    (hadj : ∀ i : ZMod m,
      if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i)) :
    D.ContainsAntiDirectedCycle m := by
  have : NeZero m := ⟨by omega⟩
  have h2m : 2 ∣ m := even_iff_two_dvd.mp heven
  let dirs : ZMod m → Bool := fun i ↦ decide (i.val % 2 = 0)
  have hval_succ : ∀ i : ZMod m, (i + 1).val % 2 = (i.val + 1) % 2 := fun i ↦ by
    have hi : (i + 1 : ZMod m) = ((i.val + 1 : ℕ) : ZMod m) := by simp
    rw [hi, ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd _ h2m
  refine ⟨by omega, dirs, (isAntiDirected_orientedCycle_iff (by omega)).mpr fun i ↦ ?_,
    ⟨⟨⟨v, ?_⟩, hinj⟩⟩⟩
  · simp only [dirs, hval_succ]
    cases Nat.mod_two_eq_zero_or_one i.val with
    | inl h => simp [h, Nat.add_mod]
    | inr h => simp [h, Nat.add_mod]
  · intro i j hij
    rw [orientedCycle_adj] at hij
    rcases hij with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · have h0 : i.val % 2 = 0 := by simpa [dirs] using hd
      simpa [h0] using hadj i
    · have h0 : j.val % 2 ≠ 0 := by simpa [dirs] using hd
      simpa [h0] using hadj j

theorem ContainsAntiDirectedCycle.containsAntiDirectedPath {D : Digraph V} {m : ℕ}
    (h : D.ContainsAntiDirectedCycle m) : D.ContainsAntiDirectedPath m := by
  rcases h with ⟨hm, dirs, had, ⟨f⟩⟩
  have halt := (isAntiDirected_orientedCycle_iff hm).mp had
  have hm1 : 1 ≤ m := by omega
  let pdirs : Fin (m - 1) → Bool := fun i ↦ dirs (i.val : ZMod m)
  refine ⟨hm1, pdirs, isAntiDirected_orientedPath_iff.mpr fun i hi ↦ ?_, ?_⟩
  · have := halt (i : ZMod m)
    simp only [pdirs, Nat.cast_succ, this]
    cases dirs (i : ZMod m) <;> simp
  · refine ⟨⟨⟨fun i ↦ f (i.val : ZMod m), fun {i j} hij ↦ ?_⟩, fun {i j} hij ↦ ?_⟩⟩
    · rw [orientedPath_adj] at hij
      apply f.map_adj
      rw [orientedCycle_adj]
      rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
      · exact .inl ⟨by rw [h1, Nat.cast_succ], hd⟩
      · exact .inr ⟨by rw [h1, Nat.cast_succ], hd⟩
    · have : NeZero m := ⟨by omega⟩
      have hi' : i.val < m := by omega
      have hj' : j.val < m := by omega
      have hval := congrArg ZMod.val (f.injective hij)
      rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at hval
      exact Fin.ext hval

/-- A finite digraph `D` has a **Hamiltonian anti-directed cycle** if it contains an
anti-directed cycle of order `Fintype.card V`. -/
def HasAntiDirectedHamiltonCycle [Fintype V] (D : Digraph V) : Prop :=
  D.ContainsAntiDirectedCycle (Fintype.card V)

lemma hasAntiDirectedHamiltonCycle_def [Fintype V] (D : Digraph V) :
    D.HasAntiDirectedHamiltonCycle = D.ContainsAntiDirectedCycle (Fintype.card V) := rfl

@[grind =] theorem hasAntiDirectedHamiltonCycle_iff [Fintype V] {D : Digraph V} :
    D.HasAntiDirectedHamiltonCycle ↔ D.ContainsAntiDirectedCycle (Fintype.card V) := .rfl

theorem HasAntiDirectedHamiltonCycle.hasAntiDirectedHamiltonPath [Fintype V] {D : Digraph V}
    (h : D.HasAntiDirectedHamiltonCycle) : D.HasAntiDirectedHamiltonPath :=
  ⟨Fintype.card_pos_iff.mp (by have := h.1; omega), h.containsAntiDirectedPath⟩

theorem ContainsAntiDirectedCycle.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {m : ℕ}
    (h : D₁.ContainsAntiDirectedCycle m) : D₂.ContainsAntiDirectedCycle m :=
  ⟨h.1, let ⟨dirs, had, ⟨f⟩⟩ := h.2; ⟨dirs, had, ⟨(Copy.ofLE hle).comp f⟩⟩⟩

@[simp] theorem containsAntiDirectedCycle_reverse_iff (D : Digraph V) (m : ℕ) :
    D.reverse.ContainsAntiDirectedCycle m ↔ D.ContainsAntiDirectedCycle m := by
  suffices h : ∀ {E : Digraph V}, E.ContainsAntiDirectedCycle m →
      E.reverse.ContainsAntiDirectedCycle m from ⟨fun hr ↦ by simpa using h hr, h⟩
  intro E ⟨hm, dirs, had, ⟨f⟩⟩
  exact ⟨hm, fun i ↦ !dirs i, by rwa [← orientedCycle_reverse, isAntiDirected_reverse_iff],
    ⟨by simpa [orientedCycle_reverse] using f.reverse⟩⟩

theorem Iso.containsAntiDirectedCycle_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (m : ℕ) : D.ContainsAntiDirectedCycle m ↔ E.ContainsAntiDirectedCycle m := by
  rw [Digraph.containsAntiDirectedCycle_iff, Digraph.containsAntiDirectedCycle_iff]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    φ.containsCopy_iff_right

theorem Iso.hasAntiDirectedHamiltonCycle_iff [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) :
    D.HasAntiDirectedHamiltonCycle ↔ E.HasAntiDirectedHamiltonCycle := by
  rw [Digraph.hasAntiDirectedHamiltonCycle_iff, Digraph.hasAntiDirectedHamiltonCycle_iff,
    Fintype.card_congr φ.toEquiv]
  exact φ.containsAntiDirectedCycle_iff _

/-- A finite digraph `D` is **anti-traceable** if it contains a Hamiltonian anti-directed path. -/
def IsAntiTraceable [Fintype V] (D : Digraph V) : Prop :=
  D.HasAntiDirectedHamiltonPath

lemma isAntiTraceable_def [Fintype V] (D : Digraph V) :
    D.IsAntiTraceable = D.HasAntiDirectedHamiltonPath := rfl

@[grind =] theorem isAntiTraceable_iff [Fintype V] {D : Digraph V} :
    D.IsAntiTraceable ↔ D.HasAntiDirectedHamiltonPath := .rfl

theorem IsAntiTraceable.mono [Fintype V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : D₁.IsAntiTraceable) : D₂.IsAntiTraceable :=
  HasAntiDirectedHamiltonPath.mono hle h

@[simp] theorem isAntiTraceable_reverse_iff [Fintype V] (D : Digraph V) :
    D.reverse.IsAntiTraceable ↔ D.IsAntiTraceable :=
  hasAntiDirectedHamiltonPath_reverse_iff D

theorem Iso.isAntiTraceable_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsAntiTraceable ↔ E.IsAntiTraceable :=
  Iso.hasAntiDirectedHamiltonPath_iff φ

/-- A finite digraph `D` is **`k`-anti-traceable** (`k`-AT) if `k ≤ |V|` and every induced
subdigraph of order `k` is anti-traceable. -/
def IsKAntiTraceable [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  k ≤ Fintype.card V ∧ ∀ S : Finset V, #S = k → (D.induce (S : Set V)).IsAntiTraceable

lemma isKAntiTraceable_def [Fintype V] (D : Digraph V) (k : ℕ) :
    D.IsKAntiTraceable k =
      (k ≤ Fintype.card V ∧ ∀ S : Finset V, #S = k → (D.induce (S : Set V)).IsAntiTraceable) :=
  rfl

@[grind =] theorem isKAntiTraceable_iff [Fintype V] {D : Digraph V} {k : ℕ} :
    D.IsKAntiTraceable k ↔
      k ≤ Fintype.card V ∧ ∀ S : Finset V, #S = k → (D.induce (S : Set V)).IsAntiTraceable := .rfl

theorem IsKAntiTraceable.mono [Fintype V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {k : ℕ}
    (h : D₁.IsKAntiTraceable k) : D₂.IsKAntiTraceable k := by
  refine ⟨h.1, fun S hS ↦ (h.2 S hS).mono fun x y hxy ↦ ?_⟩
  rw [induce_adj] at hxy ⊢
  exact hle hxy

@[simp] theorem isKAntiTraceable_reverse_iff [Fintype V] (D : Digraph V) (k : ℕ) :
    D.reverse.IsKAntiTraceable k ↔ D.IsKAntiTraceable k := by
  have hrev : ∀ S : Finset V, D.reverse.induce (S : Set V) = (D.induce (S : Set V)).reverse := by
    intro S; ext x y; simp [induce_adj, reverse_adj]
  simp only [isKAntiTraceable_iff, hrev, isAntiTraceable_reverse_iff]

theorem Iso.isKAntiTraceable_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (k : ℕ) : D.IsKAntiTraceable k ↔ E.IsKAntiTraceable k := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  constructor
  · rintro ⟨hk, hS⟩
    refine ⟨hcard ▸ hk, fun T hT ↦ ?_⟩
    let S := T.image φ.symm
    have hST : φ '' (S : Set V) = (T : Set W) := by
      ext w; simp [S]
    have hScard : #S = k := by
      rw [card_image_of_injective _ φ.symm.injective, hT]
    exact (φ.induce hST).isAntiTraceable_iff.mp (hS S hScard)
  · rintro ⟨hk, hT⟩
    refine ⟨hcard.symm ▸ hk, fun S hS ↦ ?_⟩
    let T := S.image φ
    have hST : φ '' (S : Set V) = (T : Set W) := by ext w; simp [T]
    have hTcard : #T = k := by rw [card_image_of_injective _ φ.injective, hS]
    exact (φ.induce hST).isAntiTraceable_iff.mpr (hT T hTcard)

theorem IsKAntiTraceable.induce [Fintype V] {D : Digraph V} {k : ℕ} (h : D.IsKAntiTraceable k)
    (T : Finset V) (hkT : k ≤ #T) : (D.induce (T : Set V)).IsKAntiTraceable k := by
  classical
  refine ⟨by simpa using hkT, fun S hS ↦ ?_⟩
  let S' : Finset V := S.image Subtype.val
  have hS'card : #S' = k := by
    rw [card_image_of_injective _ Subtype.val_injective, hS]
  let φ : ((D.induce (T : Set V)).induce (S : Set T)).Iso (D.induce (S' : Set V)) :=
    { toFun := fun x ↦ ⟨x.1.1, by simp [S']⟩
      invFun := fun y ↦ ⟨⟨y.1, by
        obtain ⟨x, _, heq⟩ := mem_image.mp (mem_coe.mp y.2); exact heq ▸ x.2⟩,
        by
          obtain ⟨x, hx, heq⟩ := mem_image.mp (mem_coe.mp y.2)
          have hxy : x = ⟨y.1, heq ▸ x.2⟩ := Subtype.ext heq
          exact hxy ▸ hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro _ _; simp [induce_adj] }
  exact φ.isAntiTraceable_iff.mpr (h.2 S' hS'card)

/-- **Anti-traceability threshold** `f(k) ∈ ℕ∞`: the minimum `n ≥ k` such that every
`k`-anti-traceable oriented graph of order at least `n` is anti-traceable (`⊤` if no finite bound
exists). -/
noncomputable def antiTraceableThreshold (k : ℕ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, m = n ∧ k ≤ n ∧
    ∀ {N : ℕ}, n ≤ N → ∀ (D : Digraph (Fin N)),
      D.IsOriented → D.IsKAntiTraceable k → D.IsAntiTraceable}

lemma antiTraceableThreshold_def (k : ℕ) :
    antiTraceableThreshold k =
      sInf {m : ℕ∞ | ∃ n : ℕ, m = n ∧ k ≤ n ∧
        ∀ {N : ℕ}, n ≤ N → ∀ (D : Digraph (Fin N)),
          D.IsOriented → D.IsKAntiTraceable k → D.IsAntiTraceable} := rfl

theorem antiTraceableThreshold_le {k n : ℕ} (hk : k ≤ n)
    (h : ∀ {N : ℕ}, n ≤ N → ∀ (D : Digraph (Fin N)),
      D.IsOriented → D.IsKAntiTraceable k → D.IsAntiTraceable) :
    antiTraceableThreshold k ≤ n :=
  sInf_le ⟨n, rfl, hk, h⟩

theorem le_antiTraceableThreshold {k m : ℕ}
    (h : ∀ n : ℕ, k ≤ n →
      (∀ {N : ℕ}, n ≤ N → ∀ (D : Digraph (Fin N)),
        D.IsOriented → D.IsKAntiTraceable k → D.IsAntiTraceable) →
      m ≤ n) :
    (m : ℕ∞) ≤ antiTraceableThreshold k := by
  refine le_sInf ?_
  rintro x ⟨n, rfl, hk, hn⟩
  exact_mod_cast h n hk hn

theorem IsKAntiTraceable.isAntiTraceable_of_antiTraceableThreshold_le {V : Type*} [Fintype V]
    {k : ℕ} (hle : antiTraceableThreshold k ≤ Fintype.card V) {D : Digraph V}
    (hO : D.IsOriented) (hK : D.IsKAntiTraceable k) : D.IsAntiTraceable := by
  let S : Set ℕ∞ := {m : ℕ∞ | ∃ n : ℕ, m = n ∧ k ≤ n ∧
    ∀ {N : ℕ}, n ≤ N → ∀ (E : Digraph (Fin N)),
      E.IsOriented → E.IsKAntiTraceable k → E.IsAntiTraceable}
  let T : Set ℕ := {n : ℕ | k ≤ n ∧
    ∀ {N : ℕ}, n ≤ N → ∀ (E : Digraph (Fin N)),
      E.IsOriented → E.IsKAntiTraceable k → E.IsAntiTraceable}
  change sInf S ≤ Fintype.card V at hle
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, sInf_empty] at hle
    exact (ENat.natCast_lt_top (Fintype.card V)).not_ge hle
  have hT_ne : T.Nonempty := let ⟨_, n, _, hk, hn⟩ := hS_ne; ⟨n, hk, hn⟩
  have hmem : sInf T ∈ T := Nat.sInf_mem hT_ne
  have hsInf_eq : ((sInf T : ℕ) : ℕ∞) = sInf S := by
    refine le_antisymm ?_ (sInf_le ⟨(sInf T : ℕ), rfl, hmem.1, hmem.2⟩)
    refine le_sInf ?_
    rintro x ⟨n, rfl, hk, hn⟩
    exact Nat.cast_le.mpr (Nat.sInf_le (show n ∈ T from ⟨hk, hn⟩))
  have hnV : sInf T ≤ Fintype.card V := by
    have : ((sInf T : ℕ) : ℕ∞) ≤ (Fintype.card V : ℕ∞) := hsInf_eq.symm ▸ hle
    exact_mod_cast this
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : D.Iso (D.mapEquiv e) := D.isoMapEquiv e
  exact φ.isAntiTraceable_iff.mpr (hmem.2 hnV (D.mapEquiv e)
    (φ.isOriented_iff.mp hO) ((φ.isKAntiTraceable_iff k).mp hK))

end AntiDirectedPaths

/-! ### Section 3: Digraph Composition and Extended Transitive Tournaments -/

section Composition

/-- The **digraph composition** `D.compose H` ($D[H_1, \dots, H_n]$) on `Σ i, α i`, where
internal edges within part `i` come from `H i` and edges between distinct parts `i ≠ j` exist iff
`D.Adj i j`. -/
def compose {ι : Type*} (D : Digraph ι) {α : ι → Type*} (H : ∀ i, Digraph (α i)) :
    Digraph (Σ i, α i) where
  Adj p q := (∃ h : p.1 = q.1, (H q.1).Adj (h ▸ p.2) q.2) ∨ (p.1 ≠ q.1 ∧ D.Adj p.1 q.1)

lemma compose_def {ι : Type*} (D : Digraph ι) {α : ι → Type*} (H : ∀ i, Digraph (α i)) :
    D.compose H =
      ⟨fun p q ↦ (∃ h : p.1 = q.1, (H q.1).Adj (h ▸ p.2) q.2) ∨ (p.1 ≠ q.1 ∧ D.Adj p.1 q.1)⟩ :=
  rfl

@[simp, grind =] theorem compose_adj_same {ι : Type*} (D : Digraph ι) {α : ι → Type*}
    (H : ∀ i, Digraph (α i)) (i : ι) (x y : α i) :
    (D.compose H).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (H i).Adj x y := by
  simp [compose]

@[simp, grind =] theorem compose_adj_of_ne {ι : Type*} (D : Digraph ι) {α : ι → Type*}
    (H : ∀ i, Digraph (α i)) {i j : ι} (hij : i ≠ j) (x : α i) (y : α j) :
    (D.compose H).Adj ⟨i, x⟩ ⟨j, y⟩ ↔ D.Adj i j := by
  simp [compose, hij]

theorem isOriented_compose {ι : Type*} {D : Digraph ι} (hD : D.IsOriented)
    {α : ι → Type*} {H : ∀ i, Digraph (α i)} (hH : ∀ i, (H i).IsOriented) :
    (D.compose H).IsOriented := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hxy hyx
  rcases eq_or_ne i j with rfl | hij
  · rw [compose_adj_same] at hxy hyx; exact hH i hxy hyx
  · rw [compose_adj_of_ne D H hij] at hxy
    rw [compose_adj_of_ne D H hij.symm] at hyx
    exact hD hxy hyx

theorem isTrans_compose_bot {ι : Type*} {D : Digraph ι} (hD : D.IsOriented)
    (htrans : IsTrans ι D.Adj) {α : ι → Type*} :
    IsTrans (Σ i, α i) (D.compose fun i ↦ (⊥ : Digraph (α i))).Adj := by
  refine ⟨fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ hij hjk ↦ ?_⟩
  rcases eq_or_ne i j with rfl | h1
  · simp at hij
  rcases eq_or_ne j k with rfl | h2
  · simp at hjk
  rw [compose_adj_of_ne _ _ h1] at hij
  rw [compose_adj_of_ne _ _ h2] at hjk
  have h13 : i ≠ k := fun heq ↦ hD (heq ▸ hij) hjk
  rw [compose_adj_of_ne _ _ h13]
  exact htrans.trans i j k hij hjk

/-- `D` is an **extended transitive tournament** with independent-set parts of size at most
`cap` (`T[I₁, …, I_t]` with `t ≥ 1` and `1 ≤ |I_i| ≤ cap`). -/
def IsExtendedTransitiveTournamentOfCardLe {V : Type*} (D : Digraph V) (cap : ℕ) : Prop :=
  ∃ (t : ℕ) (_ : 0 < t) (T : Digraph (Fin t)) (parts : Fin t → ℕ),
    T.IsTournament ∧ IsTrans (Fin t) T.Adj ∧
    (∀ i : Fin t, 1 ≤ parts i ∧ parts i ≤ cap) ∧
    Nonempty (D.Iso (T.compose fun i ↦ (⊥ : Digraph (Fin (parts i)))))

lemma isExtendedTransitiveTournamentOfCardLe_def {V : Type*} (D : Digraph V) (cap : ℕ) :
    D.IsExtendedTransitiveTournamentOfCardLe cap =
      (∃ (t : ℕ) (_ : 0 < t) (T : Digraph (Fin t)) (parts : Fin t → ℕ),
        T.IsTournament ∧ IsTrans (Fin t) T.Adj ∧
        (∀ i : Fin t, 1 ≤ parts i ∧ parts i ≤ cap) ∧
        Nonempty (D.Iso (T.compose fun i ↦ (⊥ : Digraph (Fin (parts i)))))) := rfl

@[grind =] theorem isExtendedTransitiveTournamentOfCardLe_iff {V : Type*} {D : Digraph V}
    {cap : ℕ} :
    D.IsExtendedTransitiveTournamentOfCardLe cap ↔
      ∃ (t : ℕ) (_ : 0 < t) (T : Digraph (Fin t)) (parts : Fin t → ℕ),
        T.IsTournament ∧ IsTrans (Fin t) T.Adj ∧
        (∀ i : Fin t, 1 ≤ parts i ∧ parts i ≤ cap) ∧
        Nonempty (D.Iso (T.compose fun i ↦ (⊥ : Digraph (Fin (parts i))))) := .rfl

theorem Iso.isExtendedTransitiveTournamentOfCardLe_iff {V W : Type*} {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) (cap : ℕ) :
    D.IsExtendedTransitiveTournamentOfCardLe cap ↔
      E.IsExtendedTransitiveTournamentOfCardLe cap := by
  rw [Digraph.isExtendedTransitiveTournamentOfCardLe_iff,
    Digraph.isExtendedTransitiveTournamentOfCardLe_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

end Composition

/-! ### Section 4: Paley Tournaments and Rotational Tournaments -/

section PaleyAndRotational

/-- The **Paley digraph** (the Paley tournament `PT_q` whenever `F` is a finite field with
`|F| ≡ 3 (mod 4)`) on a field `F`, where `(i, j)` is an arc iff `i ≠ j` and `j - i` is a square
in `F`. -/
def paleyTournament (F : Type*) [Field F] : Digraph F where
  Adj i j := i ≠ j ∧ IsSquare (j - i)

lemma paleyTournament_def (F : Type*) [Field F] :
    paleyTournament F = ⟨fun i j ↦ i ≠ j ∧ IsSquare (j - i)⟩ := rfl

@[simp, grind =] theorem paleyTournament_adj {F : Type*} [Field F] (i j : F) :
    (paleyTournament F).Adj i j ↔ i ≠ j ∧ IsSquare (j - i) := .rfl

instance instDecidableRelPaleyTournamentAdj (F : Type*) [Field F]
    [DecidableEq F] [DecidablePred (IsSquare : F → Prop)] :
    DecidableRel (paleyTournament F).Adj := fun i j ↦ by
  rw [paleyTournament_adj]; infer_instance

/-- For any finite field `F` with `|F| ≡ 3 (mod 4)`, `paleyTournament F` is a tournament. -/
theorem isTournament_paleyTournament (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 3) : (paleyTournament F).IsTournament := by
  classical
  have hnsq : ¬ IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff]; simp [hF]
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun i ⟨hne, _⟩ ↦ hne rfl, fun i j hij ↦ ?_⟩
  simp only [paleyTournament_adj]
  have hne : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
  have hid : i - j = (-1) * (j - i) := by ring
  have hchi : quadraticChar F (i - j) = -quadraticChar F (j - i) := by
    rw [hid, map_mul, (quadraticChar_neg_one_iff_not_isSquare).mpr hnsq]; ring
  rcases quadraticChar_dichotomy hne with h1 | hm1
  · have hsq : IsSquare (j - i) := (quadraticChar_one_iff_isSquare hne).mp h1
    have hnot : ¬ IsSquare (i - j) := (quadraticChar_neg_one_iff_not_isSquare).mp (by
      rw [hchi, h1])
    exact iff_of_true ⟨hij, hsq⟩ (fun (h : j ≠ i ∧ IsSquare (i - j)) ↦ hnot h.2)
  · have hnot : ¬ IsSquare (j - i) := (quadraticChar_neg_one_iff_not_isSquare).mp hm1
    have hsq : IsSquare (i - j) := (quadraticChar_one_iff_isSquare
      (sub_ne_zero.mpr hij)).mp (by rw [hchi, hm1]; norm_num)
    exact iff_of_false (fun (h : i ≠ j ∧ IsSquare (j - i)) ↦ hnot h.2)
      (not_not.mpr ⟨hij.symm, hsq⟩)

/-- Every Paley tournament is self-converse via negation `x ↦ -x`. -/
def paleyTournamentReverseIso (F : Type*) [Field F] :
    (paleyTournament F).reverse.Iso (paleyTournament F) where
  toEquiv := Equiv.neg F
  map_rel_iff' := by
    intro i j
    simp only [reverse_adj, paleyTournament_adj, Equiv.neg_apply]
    rw [show -j - -i = i - j by ring, ne_comm]
    exact and_congr_left fun _ ↦ not_congr neg_inj

/-- A ring isomorphism induces an isomorphism between Paley tournaments. -/
def paleyTournamentIso {F F' : Type*} [Field F] [Field F'] (e : F ≃+* F') :
    (paleyTournament F).Iso (paleyTournament F') where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro i j
    simp only [paleyTournament_adj, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      e.injective.ne_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ⟨e.symm a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨e a, ?_⟩⟩
    · apply e.injective; rw [map_sub, map_mul, e.apply_symm_apply, ha]
    · rw [← map_mul, ← ha, map_sub]

/-- The **rotational tournament** `RT_{2k+1}` on `ZMod (2 * k + 1)` with arcs `(i, j)` whenever
`(j - i).val ∈ {1, …, k}`. -/
def rotationalTournament' (k : ℕ) : Digraph (ZMod (2 * k + 1)) where
  Adj i j := 1 ≤ (j - i).val ∧ (j - i).val ≤ k

private lemma rotationalTournament_def (k : ℕ) :
    rotationalTournament' k = ⟨fun i j ↦ 1 ≤ (j - i).val ∧ (j - i).val ≤ k⟩ := rfl

@[simp, grind =] theorem rotationalTournament_adj' (k : ℕ) (i j : ZMod (2 * k + 1)) :
    (rotationalTournament' k).Adj i j ↔ 1 ≤ (j - i).val ∧ (j - i).val ≤ k := .rfl

instance instDecidableRelRotationalTournamentAdj' (k : ℕ) :
    DecidableRel (rotationalTournament' k).Adj := fun i j ↦ by
  rw [rotationalTournament_adj']; infer_instance

/-- For every `k : ℕ`, `rotationalTournament k` is a tournament of order `2 * k + 1`. -/
theorem isTournament_rotationalTournament' (k : ℕ) :
    (rotationalTournament' k).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun i h ↦ by simp at h, fun i j hij ↦ ?_⟩
  simp only [rotationalTournament_adj']
  have hne : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
  have hpos : 0 < (j - i).val := Nat.pos_of_ne_zero fun h0 ↦
    hne ((ZMod.val_eq_zero (j - i)).mp h0)
  have hlt : (j - i).val < 2 * k + 1 := ZMod.val_lt (j - i)
  have hneg : (i - j).val = 2 * k + 1 - (j - i).val := by
    rw [show i - j = -(j - i) by ring, ZMod.neg_val,
      ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]
  omega

/-- Every rotational tournament is self-converse via negation `x ↦ -x`. -/
def rotationalTournamentReverseIso (k : ℕ) :
    (rotationalTournament' k).reverse.Iso (rotationalTournament' k) where
  toEquiv := Equiv.neg (ZMod (2 * k + 1))
  map_rel_iff' := by
    intro i j
    simp only [reverse_adj, rotationalTournament_adj', Equiv.neg_apply]
    rw [show -j - -i = i - j by ring]

end PaleyAndRotational

/-! ### Section 5: Directed Regularity Out-Degree Bound & Complete-Graph Matchings -/

section RegularityAndMatchings

/-- Out-degree counterpart of `Digraph.card_filter_in_lt_of_isDirUniform`: in a directed
`ε`-regular pair `(A, B)` of density at least `d`, fewer than `|A| * ε` vertices in `A` have fewer
than `(d - ε) * |S|` out-neighbors in a subset `S ⊆ B` with `|B| * ε ≤ |S|`. -/
theorem card_filter_out_lt_of_isDirUniform {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    {ε d : ℝ} {A B S : Finset V} (hε : 0 < ε) (hU : D.IsDirUniform ε A B)
    (hd : d ≤ D.dirPairDensity A B) (hSB : S ⊆ B) (hS : (#B : ℝ) * ε ≤ (#S : ℝ))
    (hSpos : 0 < #S) (hApos : 0 < #A) :
    (#(A.filter fun u ↦ (#(S.filter fun v ↦ D.Adj u v) : ℝ) < (d - ε) * (#S : ℝ)) : ℝ) <
      (#A : ℝ) * ε := by
  have hUrev : D.reverse.IsDirUniform ε B A := by
    intro B' hB' A' hA' hb ha
    have := hU hA' hB' ha hb
    simpa [dirPairDensity_reverse, abs_sub_comm] using this
  have hdrev : d ≤ D.reverse.dirPairDensity B A := by simpa [dirPairDensity_reverse] using hd
  let _instRev : DecidableRel D.reverse.Adj := fun u v ↦ inferInstanceAs (Decidable (D.Adj v u))
  exact D.reverse.card_filter_in_lt_of_isDirUniform hε hUrev hdrev hSB hS hSpos hApos

end RegularityAndMatchings

/-! ### Section 6: Additional Degree, Threshold, and Non-Vacuity Witnesses -/

section ExtrasAndWitnesses

/-- In an anti-directed path, every interior vertex has out-degree or in-degree at least `2`. -/
theorem IsAntiDirectedPath.two_le_outDegree_or_inDegree {V : Type*} [Fintype V]
    {D : Digraph V} {P : List V} (hP : D.IsAntiDirectedPath P) {i : ℕ}
    (hi0 : 0 < i) (hi1 : i + 1 < P.length) :
    2 ≤ D.outDegree P[i] ∨ 2 ≤ D.inDegree P[i] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
  have hjm : j + 1 < P.length := by omega
  have hne : P[j] ≠ P[j + 2] := by
    intro heq
    have hidx := (List.Nodup.getElem_inj_iff hP.nodup).mp heq
    omega
  obtain ⟨b, hb⟩ := hP.2.2
  rw [isAlternatingDirs_iff_forall_getElem] at hb
  have hL := hb j hjm
  have hR := hb (j + 1) hi1
  have hpar : (b ^^ decide ((j + 1) % 2 = 1)) = !(b ^^ decide (j % 2 = 1)) := by
    rw [← xor_decide_succ]
    cases b <;> simp
  rw [hpar] at hR
  cases hdir : (b ^^ decide (j % 2 = 1))
  · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hL hR
    left
    have hsub : ({P[j], P[j + 2]} : Set V) ⊆ D.outNeighborSet P[j + 1] := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    rw [outDegree_eq_ncard]
    exact (Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
  · simp only [hdir, ↓reduceIte] at hL hR
    right
    have hsub : ({P[j], P[j + 2]} : Set V) ⊆ D.inNeighborSet P[j + 1] := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    rw [inDegree_eq_ncard]
    exact (Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub (Set.toFinite _))

/-- In a digraph with a Hamiltonian anti-directed cycle, every vertex has out-degree or in-degree
at least `2`. -/
theorem HasAntiDirectedHamiltonCycle.two_le_outDegree_or_inDegree {V : Type*} [Fintype V]
    {D : Digraph V} (h : D.HasAntiDirectedHamiltonCycle) (v : V) :
    2 ≤ D.outDegree v ∨ 2 ≤ D.inDegree v := by
  have heven := h.even_and_four_le
  rcases h with ⟨hm, dirs, had, ⟨f⟩⟩
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  have halt := (isAntiDirected_orientedCycle_iff hm).mp had
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, by simp⟩
  obtain ⟨i, rfl⟩ := hbij.2 v
  let n := Fintype.card V
  have h2ne : (2 : ZMod n) ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val h0
    change ZMod.val ((2 : ℕ) : ZMod n) = ZMod.val (0 : ZMod n) at hval
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have hne_nbr : f (i - 1) ≠ f (i + 1) := fun heq ↦
    h2ne (by have h := f.injective heq; linear_combination -h)
  have hprev : dirs (i - 1) = !dirs i := by
    have := congrArg Bool.not (halt (i - 1))
    simpa [sub_add_cancel] using this.symm
  cases hdir : dirs i
  · have hadj1 : D.Adj (f (i - 1)) (f i) := f.map_adj (by
      rw [orientedCycle_adj]; refine .inl ⟨by ring, ?_⟩; simp [hprev, hdir])
    have hadj2 : D.Adj (f (i + 1)) (f i) := f.map_adj (by
      rw [orientedCycle_adj]; exact .inr ⟨rfl, hdir⟩)
    right
    have hsub : ({f (i - 1), f (i + 1)} : Set V) ⊆ D.inNeighborSet (f i) := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    rw [inDegree_eq_ncard]
    exact (Set.ncard_pair hne_nbr ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
  · have hadj1 : D.Adj (f i) (f (i - 1)) := f.map_adj (by
      rw [orientedCycle_adj]; refine .inr ⟨by ring, ?_⟩; simp [hprev, hdir])
    have hadj2 : D.Adj (f i) (f (i + 1)) := f.map_adj (by
      rw [orientedCycle_adj]; exact .inl ⟨rfl, hdir⟩)
    left
    have hsub : ({f (i - 1), f (i + 1)} : Set V) ⊆ D.outNeighborSet (f i) := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    rw [outDegree_eq_ncard]
    exact (Set.ncard_pair hne_nbr ▸ Set.ncard_le_ncard hsub (Set.toFinite _))

/-- An oriented graph on at least `2` vertices is `2`-anti-traceable iff it is a tournament. -/
theorem isKAntiTraceable_two_iff_isTournament {V : Type*} [Fintype V] {D : Digraph V}
    (hO : D.IsOriented) (hcard : 2 ≤ Fintype.card V) :
    D.IsKAntiTraceable 2 ↔ D.IsTournament := by
  classical
  constructor
  · rintro ⟨_, h2⟩
    rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hO.isLoopless, fun u v huv ↦ ?_⟩
    have hS : (#({u, v} : Finset V)) = 2 := card_pair huv
    obtain ⟨P, hP, hlen⟩ :=
      hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp (h2 {u, v} hS)
    have hlen2 : P.length = 2 := by simpa [hS] using hlen
    rcases P with _ | ⟨x, _ | ⟨y, _ | z⟩⟩ <;> simp at hlen2
    have hxy : x ≠ y := (List.nodup_cons.mp hP.nodup).1 ∘ fun h ↦ by simp [h]
    have hmem : ∀ z : ({u, v} : Finset V), z.1 = u ∨ z.1 = v := fun z ↦ by
      have hz := z.2; simp only [mem_insert, mem_singleton] at hz; exact hz
    rcases hmem x with hxu | hxv <;> rcases hmem y with hyu | hyv
    · exfalso; exact hxy (Subtype.ext (hxu.trans hyu.symm))
    · obtain ⟨b, hb⟩ := hP.2.2
      cases b
      · have hadj : D.Adj v u := by simpa [induce_adj, hxu, hyv] using hb.1
        exact iff_of_false (hO.not_adj_symm hadj) (not_not.mpr hadj)
      · have hadj : D.Adj u v := by simpa [induce_adj, hxu, hyv] using hb.1
        exact iff_of_true hadj (hO.not_adj_symm hadj)
    · obtain ⟨b, hb⟩ := hP.2.2
      cases b
      · have hadj : D.Adj u v := by simpa [induce_adj, hxv, hyu] using hb.1
        exact iff_of_true hadj (hO.not_adj_symm hadj)
      · have hadj : D.Adj v u := by simpa [induce_adj, hxv, hyu] using hb.1
        exact iff_of_false (hO.not_adj_symm hadj) (not_not.mpr hadj)
    · exfalso; exact hxy (Subtype.ext (hxv.trans hyv.symm))
  · intro hT
    refine ⟨hcard, fun S hS ↦ ?_⟩
    rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
    have h2 : (#S = 2) := hS
    rw [card_eq_two] at h2
    rcases h2 with ⟨u, v, huv, rfl⟩
    let u' : (({u, v} : Finset V) : Set V) := ⟨u, by simp⟩
    let v' : (({u, v} : Finset V) : Set V) := ⟨v, by simp⟩
    have hne : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
    rcases hT.adj_or_adj huv with hadj | hadj
    · refine ⟨[u', v'], ⟨by simp, by simp [hne], true, ?_⟩, by simp [hS]⟩
      simpa [induce_adj, u', v'] using hadj
    · refine ⟨[u', v'], ⟨by simp, by simp [hne], false, ?_⟩, by simp [hS]⟩
      simpa [induce_adj, u', v'] using hadj

/-- `f(1) = ∞` because arbitrarily large empty digraphs are `1`-anti-traceable yet not
anti-traceable. -/
theorem antiTraceableThreshold_one : antiTraceableThreshold 1 = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ antiTraceableThreshold 1 := by
    refine le_antiTraceableThreshold fun n hn hN ↦ ?_
    exfalso
    let N := max n 2
    have h1 : n ≤ N := le_max_left n 2
    have h1at : (⊥ : Digraph (Fin N)).IsKAntiTraceable 1 := by
      refine ⟨by rw [Fintype.card_fin]; exact le_trans hn (le_max_left n 2), fun S hS ↦ ?_⟩
      obtain ⟨v, hv⟩ := card_eq_one.mp hS
      subst hv
      rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
      exact ⟨[⟨v, by simp⟩], isAntiDirectedPath_singleton _ _, by simp⟩
    have hat := hN h1 (⊥ : Digraph (Fin N)) isOriented_bot h1at
    obtain ⟨P, hP, hlen⟩ := hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp hat
    have h2 : 2 ≤ P.length := by rw [hlen, Fintype.card_fin]; exact le_max_right n 2
    match P, hP.2.2 with
    | u :: v :: _, ⟨b, hb⟩ => cases b <;> exact hb.1
  rw [← hm] at hle
  have hle' : m + 1 ≤ m := Nat.cast_le.mp hle
  omega

/-- Nontrivial positive and negative witnesses on `Fin 4` for `Digraph.IsAntiTraceable`:
the transitive tournament `ofLinearOrder` on `Fin 4` is anti-traceable (`[0, 3, 1, 2]`),
whereas `(⊥ : Digraph (Fin 4))` is not. -/
theorem exists_fin_four_isAntiTraceable_and_not :
    (ofLinearOrder (inferInstance : LinearOrder (Fin 4))).IsAntiTraceable ∧
      ¬ (⊥ : Digraph (Fin 4)).IsAntiTraceable := by
  refine ⟨?_, ?_⟩
  · rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
    refine ⟨[0, 3, 1, 2], ⟨by simp, by decide, true, ?_⟩, by decide⟩
    simp [ofLinearOrder_adj]
  · rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
    rintro ⟨P, hP, hlen⟩
    have : 2 ≤ P.length := by rw [hlen]; decide
    match P, hP.2.2 with
    | u :: v :: _, ⟨b, hb⟩ => cases b <;> exact hb.1

/-- Nontrivial positive and negative witnesses on `ZMod 4` and `Fin 4` for
`Digraph.HasAntiDirectedHamiltonCycle`. -/
theorem exists_fin_four_hasAntiDirectedHamiltonCycle_and_not :
    (∃ D : Digraph (ZMod 4), D.HasAntiDirectedHamiltonCycle) ∧
      ¬ (⊥ : Digraph (Fin 4)).HasAntiDirectedHamiltonCycle := by
  let alt : ZMod 4 → Bool := fun i ↦ i.val % 2 == 0
  refine ⟨⟨orientedCycle 4 alt, ?_⟩, ?_⟩
  · rw [hasAntiDirectedHamiltonCycle_iff, containsAntiDirectedCycle_iff, ZMod.card 4]
    refine ⟨by decide, alt, ?_, ⟨Copy.id _⟩⟩
    rw [isAntiDirected_orientedCycle_iff (by decide)]
    intro i; fin_cases i <;> rfl
  · rw [hasAntiDirectedHamiltonCycle_iff, containsAntiDirectedCycle_iff, Fintype.card_fin]
    rintro ⟨_, dirs, _, ⟨f⟩⟩
    cases hd : dirs 0
    · exact f.map_adj ((orientedCycle_adj 4 dirs 1 0).mpr (.inr ⟨rfl, hd⟩))
    · exact f.map_adj ((orientedCycle_adj 4 dirs 0 1).mpr (.inl ⟨rfl, hd⟩))

end ExtrasAndWitnesses

end Digraph

namespace SimpleGraph

/-- Every complete graph `⊤ : SimpleGraph V` decomposes into at most `|V|` pairwise edge-disjoint
matchings (subgraphs of maximum degree at most `1`). -/
theorem exists_top_matching_decomposition_card_le (V : Type*) [Fintype V] :
    ∃ M : Fin (Fintype.card V) → SimpleGraph V,
      (∀ r : Fin (Fintype.card V), ∀ u v w : V, (M r).Adj u v → (M r).Adj u w → v = w) ∧
      Pairwise (fun r₁ r₂ ↦ Disjoint (M r₁) (M r₂)) ∧
      ⨆ r, M r = ⊤ := by
  rcases Nat.even_or_odd (Fintype.card V) with ⟨m, hm⟩ | ⟨m, hm⟩
  · cases m with
    | zero =>
      have h0 : Fintype.card V = 0 := by omega
      have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
      refine ⟨Fin.elim0 ∘ Fin.cast h0, fun r ↦ Fin.elim0 (r.cast h0),
        fun r₁ ↦ Fin.elim0 (r₁.cast h0), ?_⟩
      ext u v; exact hempty.elim u
    | succ k =>
      have hcard : Fintype.card V = 2 * k + 2 := by omega
      obtain ⟨H, hHfac, hHdisj, hHiSup⟩ :=
        exists_isKFactorization_top_of_even_card (V := V) ⟨k + 1, by omega⟩
      have hsub : Fintype.card V - 1 = 2 * k + 1 := by omega
      let M : Fin (Fintype.card V) → SimpleGraph V := fun r ↦
        if hr : r.val < Fintype.card V - 1 then H ⟨r.val, hr⟩ else ⊥
      refine ⟨M, fun r u v w huv hwu ↦ ?_, fun r₁ r₂ hne ↦ ?_, ?_⟩
      · dsimp only [M] at huv hwu
        split_ifs at huv hwu with hr
        · have h1 := (hHfac ⟨r.val, hr⟩).encard_neighborSet u
          have hv : v ∈ (H ⟨r.val, hr⟩).neighborSet u := huv
          have hw : w ∈ (H ⟨r.val, hr⟩).neighborSet u := hwu
          have hsub1 : ({v, w} : Set V) ⊆ (H ⟨r.val, hr⟩).neighborSet u := by
            intro x hx; rcases hx with rfl | rfl <;> assumption
          have hle := Set.ncard_le_ncard hsub1 (Set.toFinite _)
          have hnc : ((H ⟨r.val, hr⟩).neighborSet u).ncard = 1 := by
            rw [Set.ncard_def, h1]; rfl
          by_contra hvw
          rw [Set.ncard_pair hvw, hnc] at hle; omega
        · cases huv
      · dsimp only [M]
        split_ifs with h₁ h₂
        · exact hHdisj fun heq ↦ hne (Fin.ext (by simpa using congrArg Fin.val heq))
        · exact disjoint_bot_right
        · exact disjoint_bot_left
        · exact disjoint_bot_left
      · refine le_antisymm (iSup_le fun r ↦ ?_) fun u v huv ↦ ?_
        · dsimp only [M]; split_ifs with hr
          · exact (hHfac ⟨r.val, hr⟩).le
          · exact bot_le
        · have huv' : (⨆ i, H i).Adj u v := hHiSup.symm ▸ huv
          obtain ⟨i, hi⟩ := iSup_adj.mp huv'
          refine iSup_adj.mpr ⟨⟨i.val, by omega⟩, ?_⟩
          simp only [M, i.isLt, ↓reduceDIte]; exact hi
  · have hcard : Fintype.card V = 2 * m + 1 := hm
    let e : V ≃ ZMod (2 * m + 1) :=
      (Fintype.equivFin V).trans (finCongr hcard) |>.trans
        (ZMod.finEquiv (2 * m + 1)).symm.toEquiv
    have hfac := isKFactorization_top_option_zmod m
    let M : Fin (Fintype.card V) → SimpleGraph V := fun r ↦
      { Adj := fun u v ↦
          (roundRobinFactor m
            (ZMod.finEquiv (2 * m + 1) (r.cast hcard))).Adj (some (e u)) (some (e v))
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.ne rfl⟩ }
    refine ⟨M, fun r u v w huv hwu ↦ ?_, fun r₁ r₂ hne ↦ ?_, ?_⟩
    · simp only [M, roundRobinFactor_adj] at huv hwu
      by_cases h1 : e u = ZMod.finEquiv (2 * m + 1) (r.cast hcard)
      · rw [h1, roundRobinPartner_some_self] at huv; cases huv
      · rw [roundRobinPartner_some_of_ne m h1, Option.some.injEq] at huv hwu
        exact e.injective (huv.symm.trans hwu)
    · dsimp only
      rw [disjoint_left]
      intro u v h₁ h₂
      have hne' : ZMod.finEquiv (2 * m + 1) (r₁.cast hcard) ≠
          ZMod.finEquiv (2 * m + 1) (r₂.cast hcard) :=
        fun h ↦ hne (Fin.ext (by
          have := congrArg Fin.val ((ZMod.finEquiv (2 * m + 1)).injective h)
          simpa using this))
      have hdisj := hfac.pairwise_disjoint hne'
      exact (disjoint_left.mp hdisj) (x := some (e u)) (y := some (e v)) h₁ h₂
    · refine le_antisymm le_top fun u v huv ↦ ?_
      have hne : (some (e u) : Option (ZMod (2 * m + 1))) ≠ some (e v) :=
        fun h ↦ huv (e.injective (Option.some.inj h))
      have htop : (⨆ i, roundRobinFactor m i).Adj (some (e u)) (some (e v)) := by
        rw [hfac.iSup_eq]; exact hne
      obtain ⟨i, hi⟩ := iSup_adj.mp htop
      let r : Fin (Fintype.card V) := ((ZMod.finEquiv (2 * m + 1)).symm i).cast hcard.symm
      refine iSup_adj.mpr ⟨r, ?_⟩
      simpa [M, r] using hi

end SimpleGraph
