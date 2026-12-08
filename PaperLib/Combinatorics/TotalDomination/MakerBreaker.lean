module

public import PaperLib.Combinatorics.PositionalGame.MakerBreaker
public import PaperLib.Combinatorics.TotalDomination.Basic

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import PaperLib.Combinatorics.TotalDomination.CyclePath
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Maker–Breaker Domination and Total Domination Games

Theory of pairing total dominating sets (`SimpleGraph.IsPairingTotalDominatingSet`) and the
Maker–Breaker domination (MBD) and Maker–Breaker total domination (MBTD) games played on finite
simple graphs `G : SimpleGraph V`, defining the Dominator-start and Staller-start move numbers
$\gamma_{\mathrm{MB}}(G)$, $\gamma_{\mathrm{MB}}'(G)$, $\gamma_{\mathrm{MBT}}(G)$,
$\gamma_{\mathrm{MBT}}'(G)$, and the game outcome $o(G) \in \{\mathcal{D}, \mathcal{S},
\mathcal{N}\}$.

## Main declarations

- **Pairing total dominating sets**: `SimpleGraph.IsPairingTotalDominatingSet`,
  `SimpleGraph.isPairingTotalDominatingSet_iff`,
  `SimpleGraph.IsPairingTotalDominatingSet.two_mul_le_card`,
  `SimpleGraph.IsPairingTotalDominatingSet.totalDominationNumber_le`,
  `SimpleGraph.Iso.isPairingTotalDominatingSet_iff`,
  `SimpleGraph.isPairingTotalDominatingSet_cycleGraph_four`.
- **Winning families & total domination characterizations**:
  `SimpleGraph.dominatingFinsetFamily`, `SimpleGraph.totalDominatingFinsetFamily`,
  `SimpleGraph.mem_dominatingFinsetFamily`, `SimpleGraph.mem_totalDominatingFinsetFamily`,
  `SimpleGraph.isUpperSet_dominatingFinsetFamily`,
  `SimpleGraph.isUpperSet_totalDominatingFinsetFamily`, `SimpleGraph.le_totalDominationNumber_iff`.
- **MBD and MBTD invariants & outcome**: `SimpleGraph.mbdNumber`, `SimpleGraph.mbdSecondNumber`,
  `SimpleGraph.mbtdNumber`, `SimpleGraph.mbtdSecondNumber`, `SimpleGraph.GameOutcome`,
  `SimpleGraph.mbtdOutcome`, along with `_def`, `_le_iff`, `_eq_coe_iff`, `_eq_top_iff`,
  `_lt_top_iff`, `coe_le_*_iff`, and `mbtdOutcome_eq_*_iff` characterizations.
- **Fundamental inequalities, board bounds & pairing criteria**:
  `SimpleGraph.dominationNumber_le_mbdNumber`, `SimpleGraph.dominationNumber_le_mbdSecondNumber`,
  `SimpleGraph.totalDominationNumber_le_mbtdNumber`,
  `SimpleGraph.totalDominationNumber_le_mbtdSecondNumber`, `SimpleGraph.mbdNumber_le_mbtdNumber`,
  `SimpleGraph.mbdSecondNumber_le_mbtdSecondNumber`, `SimpleGraph.mbdNumber_le_mbdSecondNumber`,
  `SimpleGraph.mbtdNumber_le_mbtdSecondNumber`,
  `SimpleGraph.max_totalDominationNumber_mbdNumber_le_mbtdNumber`,
  `SimpleGraph.mbtdNumber_le_ceil_half`, `SimpleGraph.mbtdSecondNumber_le_floor_half`,
  `SimpleGraph.IsPairingTotalDominatingSet.mbtdSecondNumber_le`,
  `SimpleGraph.IsPairingTotalDominatingSet.mbtdNumber_le`,
  `SimpleGraph.mbtdNumber_eq_two_of_mbdNumber_eq_one`,
  `SimpleGraph.mbtdSecondNumber_eq_two_of_mbdSecondNumber_eq_one`.
- **Isomorphism invariance & witnesses**: `SimpleGraph.Iso.mbdNumber_eq`,
  `SimpleGraph.Iso.mbdSecondNumber_eq`, `SimpleGraph.Iso.mbtdNumber_eq`,
  `SimpleGraph.Iso.mbtdSecondNumber_eq`, `SimpleGraph.Iso.mbtdOutcome_eq`,
  `SimpleGraph.mbdNumber_cycleGraph_four`, `SimpleGraph.mbdSecondNumber_cycleGraph_four`,
  `SimpleGraph.mbtdNumber_cycleGraph_four`, `SimpleGraph.mbtdSecondNumber_cycleGraph_four`,
  `SimpleGraph.mbtdOutcome_cycleGraph_four`, `SimpleGraph.mbtdNumber_top_fin_three`,
  `SimpleGraph.mbtdSecondNumber_top_fin_three`, `SimpleGraph.mbtdOutcome_top_fin_three`,
  `SimpleGraph.mbtdOutcome_top_fin_two`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Pairing Total Dominating Sets and Total Domination Characterizations -/

section PairingAndCharacterizations

variable {V W : Type*}

/-- A family of vertex pairs `{(u i, v i) | i : ι}` is a **pairing total dominating set** of `G`
if all vertices `u i` and `v i` are pairwise distinct (`Function.Injective (Sum.elim u v)`) and
every transversal selecting one vertex from each pair is a total dominating set of `G`. -/
def IsPairingTotalDominatingSet (G : SimpleGraph V) {ι : Type*} (u v : ι → V) : Prop :=
  Function.Injective (Sum.elim u v) ∧
    ∀ choice : ι → Bool,
      IsTotalDominatingSet G (Set.range fun i ↦ if choice i then u i else v i)

lemma isPairingTotalDominatingSet_iff (G : SimpleGraph V) {ι : Type*} (u v : ι → V) :
    G.IsPairingTotalDominatingSet u v ↔
      Function.Injective (Sum.elim u v) ∧
        ∀ choice : ι → Bool,
          IsTotalDominatingSet G (Set.range fun i ↦ if choice i then u i else v i) :=
  Iff.rfl

/-- Any pairing total dominating set of index size `ι` uses `2 * |ι|` distinct vertices. -/
lemma IsPairingTotalDominatingSet.two_mul_le_card [Fintype V] {ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {u v : ι → V} (h : G.IsPairingTotalDominatingSet u v) :
    2 * Fintype.card ι ≤ Fintype.card V := by
  have hle := Fintype.card_le_of_injective (Sum.elim u v) h.1
  simpa [Fintype.card_sum, two_mul] using hle

/-- A pairing total dominating set of `k` pairs bounds the total domination number above by `k`. -/
theorem IsPairingTotalDominatingSet.totalDominationNumber_le [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {u v : Fin k → V} (h : G.IsPairingTotalDominatingSet u v) :
    totalDominationNumber G ≤ k := by
  classical
  have hdom : IsTotalDominatingSet G ((Finset.univ.image u : Finset V) : Set V) := by
    have hT := h.2 (fun _ ↦ true)
    simpa [Set.range] using hT
  exact (totalDominationNumber_le_of_isTotalDominatingSet hdom).trans
    ((Finset.card_image_le).trans_eq (Finset.card_fin k))

lemma Iso.isPairingTotalDominatingSet_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {ι : Type*} (u v : ι → V) :
    H.IsPairingTotalDominatingSet (fun i ↦ e (u i)) (fun i ↦ e (v i)) ↔
      G.IsPairingTotalDominatingSet u v := by
  simp only [SimpleGraph.isPairingTotalDominatingSet_iff]
  refine and_congr ?_ ?_
  · have hEq : Sum.elim (fun i ↦ e (u i)) (fun i ↦ e (v i)) = e ∘ Sum.elim u v := by
      ext (i | i) <;> rfl
    rw [hEq]
    exact ⟨fun h ↦ h.of_comp, fun h ↦ e.injective.comp h⟩
  · refine forall_congr' fun choice ↦ ?_
    have hRange : Set.range (fun i ↦ if choice i then e (u i) else e (v i)) =
        e '' Set.range (fun i ↦ if choice i then u i else v i) := by
      ext y; simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨if choice i then u i else v i, ⟨i, rfl⟩, by cases choice i <;> rfl⟩
      · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by cases choice i <;> rfl⟩
    rw [hRange, PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff]

/-- The `4`-cycle $C_4$ admits the pairing total dominating set `{(0, 2), (1, 3)}`. -/
theorem isPairingTotalDominatingSet_cycleGraph_four :
    (cycleGraph 4).IsPairingTotalDominatingSet
      (fun i : Fin 2 ↦ if i = 0 then (0 : Fin 4) else 1)
      (fun i : Fin 2 ↦ if i = 0 then (2 : Fin 4) else 3) := by
  refine ⟨?_, fun choice u ↦ ?_⟩
  · intro a b hab
    rcases a with a | a <;> rcases b with b | b <;>
      fin_cases a <;> fin_cases b <;> simp_all
  · have hc0 : (if choice 0 then (0 : Fin 4) else 2) ∈
        Set.range (fun i : Fin 2 ↦
          if choice i then (if i = 0 then (0 : Fin 4) else 1)
          else (if i = 0 then 2 else 3)) := ⟨0, by simp⟩
    have hc1 : (if choice 1 then (1 : Fin 4) else 3) ∈
        Set.range (fun i : Fin 2 ↦
          if choice i then (if i = 0 then (0 : Fin 4) else 1)
          else (if i = 0 then 2 else 3)) := ⟨1, by simp⟩
    fin_cases u
    · cases h1 : choice 1
      · rw [h1] at hc1; exact ⟨3, hc1, by decide⟩
      · rw [h1] at hc1; exact ⟨1, hc1, by decide⟩
    · cases h0 : choice 0
      · rw [h0] at hc0; exact ⟨2, hc0, by decide⟩
      · rw [h0] at hc0; exact ⟨0, hc0, by decide⟩
    · cases h1 : choice 1
      · rw [h1] at hc1; exact ⟨3, hc1, by decide⟩
      · rw [h1] at hc1; exact ⟨1, hc1, by decide⟩
    · cases h0 : choice 0
      · rw [h0] at hc0; exact ⟨2, hc0, by decide⟩
      · rw [h0] at hc0; exact ⟨0, hc0, by decide⟩

lemma le_totalDominationNumber_iff [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (n : ℕ) :
    n ≤ totalDominationNumber G ↔
      ∀ S : Finset V, IsTotalDominatingSet G (S : Set V) → n ≤ S.card := by
  refine ⟨fun h S hS ↦ h.trans (totalDominationNumber_le_of_isTotalDominatingSet hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  exact hcard ▸ h S hS

/-- Any total dominating finset of a nonempty graph has cardinality at least `2`. -/
lemma IsTotalDominatingSet.two_le_card [Nonempty V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsTotalDominatingSet G (S : Set V)) : 2 ≤ S.card := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v, hv, huv⟩ := hS u
  by_cases hu : u ∈ S
  · exact Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv.ne⟩
  · obtain ⟨w, hw, hvw⟩ := hS v
    exact Finset.one_lt_card.mpr ⟨v, hv, w, hw, hvw.ne⟩

end PairingAndCharacterizations

/-! ### 2. Dominating and Total Dominating Winning Families -/

section Families

variable {V : Type*}

/-- The upward-closed family of dominating finsets of `G`. -/
def dominatingFinsetFamily (G : SimpleGraph V) : Set (Finset V) :=
  {S : Finset V | G.IsDominatingSet (S : Set V)}

/-- The upward-closed family of total dominating finsets of `G`. -/
def totalDominatingFinsetFamily (G : SimpleGraph V) : Set (Finset V) :=
  {S : Finset V | IsTotalDominatingSet G (S : Set V)}

@[simp, grind =]
lemma mem_dominatingFinsetFamily (G : SimpleGraph V) (S : Finset V) :
    S ∈ G.dominatingFinsetFamily ↔ G.IsDominatingSet (S : Set V) := Iff.rfl

@[simp, grind =]
lemma mem_totalDominatingFinsetFamily (G : SimpleGraph V) (S : Finset V) :
    S ∈ G.totalDominatingFinsetFamily ↔ IsTotalDominatingSet G (S : Set V) := Iff.rfl

lemma isUpperSet_dominatingFinsetFamily (G : SimpleGraph V) :
    IsUpperSet G.dominatingFinsetFamily :=
  fun _ _ hSub hS ↦ hS.mono (Finset.coe_subset.mpr hSub)

lemma isUpperSet_totalDominatingFinsetFamily (G : SimpleGraph V) :
    IsUpperSet G.totalDominatingFinsetFamily :=
  fun _ _ hSub hS ↦ hS.mono (Finset.coe_subset.mpr hSub)

lemma totalDominatingFinsetFamily_subset_dominatingFinsetFamily (G : SimpleGraph V) :
    G.totalDominatingFinsetFamily ⊆ G.dominatingFinsetFamily :=
  fun _ hS ↦ hS.isDominatingSet

/-- Decidability of membership in `G.dominatingFinsetFamily`. -/
instance decidableMemDominatingFinsetFamily [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidablePred (· ∈ G.dominatingFinsetFamily) :=
  fun S ↦ decidable_of_iff (G.IsDominatingSet (S : Set V)) (G.mem_dominatingFinsetFamily S).symm

/-- Decidability of membership in `G.totalDominatingFinsetFamily`. -/
instance decidableMemTotalDominatingFinsetFamily [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidablePred (· ∈ G.totalDominatingFinsetFamily) :=
  fun S ↦ decidable_of_iff (IsTotalDominatingSet G (S : Set V))
    (G.mem_totalDominatingFinsetFamily S).symm

end Families

/-! ### 2. MBD and MBTD Numbers and Game Outcome -/

section Invariants

variable {V W : Type*}

/-- The **Maker–Breaker domination number** $\gamma_{\mathrm{MB}}(G)$: the minimum number of
moves required for Dominator to win the Dominator-start MBD game on `G`, or `⊤` if Staller has a
winning strategy. -/
noncomputable def mbdNumber [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  by classical exact Combinatorics.makerWinMoves Finset.univ G.dominatingFinsetFamily

/-- The **Staller-start Maker–Breaker domination number** $\gamma_{\mathrm{MB}}'(G)$: the
minimum number of moves required for Dominator to win the Staller-start MBD game on `G`, or `⊤` if
Staller has a winning strategy. -/
noncomputable def mbdSecondNumber [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  by classical exact Combinatorics.makerSecondWinMoves Finset.univ G.dominatingFinsetFamily

/-- The **Maker–Breaker total domination number** $\gamma_{\mathrm{MBT}}(G)$: the minimum number
of moves required for Dominator to win the Dominator-start MBTD game on `G`, or `⊤` if Staller has
a winning strategy. -/
noncomputable def mbtdNumber [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  by classical exact Combinatorics.makerWinMoves Finset.univ G.totalDominatingFinsetFamily

/-- The **Staller-start Maker–Breaker total domination number** $\gamma_{\mathrm{MBT}}'(G)$: the
minimum number of moves required for Dominator to win the Staller-start MBTD game on `G`, or `⊤` if
Staller has a winning strategy. -/
noncomputable def mbtdSecondNumber [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  by classical exact Combinatorics.makerSecondWinMoves Finset.univ G.totalDominatingFinsetFamily

/-- Outcome of the Maker–Breaker total domination game on a finite graph:
`D` (Dominator wins regardless of who starts), `S` (Staller wins regardless of who starts), or
`N` (the first player wins). -/
inductive GameOutcome : Type
  | D
  | S
  | N
  deriving DecidableEq, Repr

/-- The **outcome** $o(G)$ of the MBTD game on `G`. -/
noncomputable def mbtdOutcome [Fintype V] (G : SimpleGraph V) : GameOutcome :=
  if G.mbtdSecondNumber < ⊤ then .D else if G.mbtdNumber < ⊤ then .N else .S

lemma mbdNumber_eq_makerWinMoves [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.mbdNumber = Combinatorics.makerWinMoves Finset.univ G.dominatingFinsetFamily := by
  let hMap := @Combinatorics.makerWinMoves_map_eq V V (Classical.decEq V) ‹DecidableEq V›
    (Equiv.refl V) Finset.univ G.dominatingFinsetFamily G.dominatingFinsetFamily
    fun S ↦ by simp
  rw [mbdNumber]
  simpa using hMap.symm

lemma mbdSecondNumber_eq_makerSecondWinMoves [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.mbdSecondNumber =
      Combinatorics.makerSecondWinMoves Finset.univ G.dominatingFinsetFamily := by
  let hMap := @Combinatorics.makerSecondWinMoves_map_eq V V (Classical.decEq V) ‹DecidableEq V›
    (Equiv.refl V) Finset.univ G.dominatingFinsetFamily G.dominatingFinsetFamily
    fun S ↦ by simp
  rw [mbdSecondNumber]
  simpa using hMap.symm

lemma mbtdNumber_eq_makerWinMoves [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.mbtdNumber = Combinatorics.makerWinMoves Finset.univ G.totalDominatingFinsetFamily := by
  let hMap := @Combinatorics.makerWinMoves_map_eq V V (Classical.decEq V) ‹DecidableEq V›
    (Equiv.refl V) Finset.univ G.totalDominatingFinsetFamily G.totalDominatingFinsetFamily
    fun S ↦ by simp
  rw [mbtdNumber]
  simpa using hMap.symm

lemma mbtdSecondNumber_eq_makerSecondWinMoves [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.mbtdSecondNumber =
      Combinatorics.makerSecondWinMoves Finset.univ G.totalDominatingFinsetFamily := by
  let hMap := @Combinatorics.makerSecondWinMoves_map_eq V V (Classical.decEq V) ‹DecidableEq V›
    (Equiv.refl V) Finset.univ G.totalDominatingFinsetFamily G.totalDominatingFinsetFamily
    fun S ↦ by simp
  rw [mbtdSecondNumber]
  simpa using hMap.symm

lemma mbdNumber_le_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    G.mbdNumber ≤ n ↔ Combinatorics.MakerWins Finset.univ G.dominatingFinsetFamily n ∅ ∅ := by
  rw [G.mbdNumber_eq_makerWinMoves, Combinatorics.makerWinMoves_le_iff]

lemma mbdSecondNumber_le_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    G.mbdSecondNumber ≤ n ↔
      Combinatorics.MakerWinsAfterBreaker Finset.univ G.dominatingFinsetFamily n ∅ ∅ := by
  rw [G.mbdSecondNumber_eq_makerSecondWinMoves, Combinatorics.makerSecondWinMoves_le_iff]

lemma mbtdNumber_le_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    G.mbtdNumber ≤ n ↔
      Combinatorics.MakerWins Finset.univ G.totalDominatingFinsetFamily n ∅ ∅ := by
  rw [G.mbtdNumber_eq_makerWinMoves, Combinatorics.makerWinMoves_le_iff]

lemma mbtdSecondNumber_le_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    G.mbtdSecondNumber ≤ n ↔
      Combinatorics.MakerWinsAfterBreaker Finset.univ G.totalDominatingFinsetFamily n ∅ ∅ := by
  rw [G.mbtdSecondNumber_eq_makerSecondWinMoves, Combinatorics.makerSecondWinMoves_le_iff]

lemma mbdNumber_eq_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    G.mbdNumber = n ↔
      Combinatorics.MakerWins Finset.univ G.dominatingFinsetFamily n ∅ ∅ ∧
        ∀ m < n, ¬ Combinatorics.MakerWins Finset.univ G.dominatingFinsetFamily m ∅ ∅ := by
  rw [G.mbdNumber_eq_makerWinMoves, Combinatorics.makerWinMoves_eq_coe_iff]

lemma mbdSecondNumber_eq_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    G.mbdSecondNumber = n ↔
      Combinatorics.MakerWinsAfterBreaker Finset.univ G.dominatingFinsetFamily n ∅ ∅ ∧
        ∀ m < n,
          ¬ Combinatorics.MakerWinsAfterBreaker Finset.univ G.dominatingFinsetFamily m ∅ ∅ := by
  rw [G.mbdSecondNumber_eq_makerSecondWinMoves, Combinatorics.makerSecondWinMoves_eq_coe_iff]

lemma mbtdNumber_eq_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    G.mbtdNumber = n ↔
      Combinatorics.MakerWins Finset.univ G.totalDominatingFinsetFamily n ∅ ∅ ∧
        ∀ m < n, ¬ Combinatorics.MakerWins Finset.univ G.totalDominatingFinsetFamily m ∅ ∅ := by
  rw [G.mbtdNumber_eq_makerWinMoves, Combinatorics.makerWinMoves_eq_coe_iff]

lemma mbtdSecondNumber_eq_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    G.mbtdSecondNumber = n ↔
      Combinatorics.MakerWinsAfterBreaker Finset.univ G.totalDominatingFinsetFamily n ∅ ∅ ∧
        ∀ m < n,
          ¬ Combinatorics.MakerWinsAfterBreaker
            Finset.univ G.totalDominatingFinsetFamily m ∅ ∅ := by
  rw [G.mbtdSecondNumber_eq_makerSecondWinMoves, Combinatorics.makerSecondWinMoves_eq_coe_iff]

lemma mbdNumber_eq_top_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.mbdNumber = ⊤ ↔
      ∀ k : ℕ, ¬ Combinatorics.MakerWins Finset.univ G.dominatingFinsetFamily k ∅ ∅ := by
  rw [G.mbdNumber_eq_makerWinMoves, Combinatorics.makerWinMoves_eq_top_iff]

lemma mbdSecondNumber_eq_top_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.mbdSecondNumber = ⊤ ↔
      ∀ k : ℕ,
        ¬ Combinatorics.MakerWinsAfterBreaker Finset.univ G.dominatingFinsetFamily k ∅ ∅ := by
  rw [G.mbdSecondNumber_eq_makerSecondWinMoves, Combinatorics.makerSecondWinMoves_eq_top_iff]

lemma mbtdNumber_eq_top_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.mbtdNumber = ⊤ ↔
      ∀ k : ℕ, ¬ Combinatorics.MakerWins Finset.univ G.totalDominatingFinsetFamily k ∅ ∅ := by
  rw [G.mbtdNumber_eq_makerWinMoves, Combinatorics.makerWinMoves_eq_top_iff]

lemma mbtdSecondNumber_eq_top_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.mbtdSecondNumber = ⊤ ↔
      ∀ k : ℕ,
        ¬ Combinatorics.MakerWinsAfterBreaker Finset.univ G.totalDominatingFinsetFamily k ∅ ∅ := by
  rw [G.mbtdSecondNumber_eq_makerSecondWinMoves, Combinatorics.makerSecondWinMoves_eq_top_iff]

lemma coe_le_mbdNumber_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    (n : ℕ∞) ≤ G.mbdNumber ↔
      ∀ m < n, ¬ Combinatorics.MakerWins Finset.univ G.dominatingFinsetFamily m ∅ ∅ := by
  rw [G.mbdNumber_eq_makerWinMoves, Combinatorics.coe_le_makerWinMoves_iff]

lemma coe_le_mbdSecondNumber_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    (n : ℕ∞) ≤ G.mbdSecondNumber ↔
      ∀ m < n,
        ¬ Combinatorics.MakerWinsAfterBreaker Finset.univ G.dominatingFinsetFamily m ∅ ∅ := by
  rw [G.mbdSecondNumber_eq_makerSecondWinMoves, Combinatorics.coe_le_makerSecondWinMoves_iff]

lemma coe_le_mbtdNumber_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    (n : ℕ∞) ≤ G.mbtdNumber ↔
      ∀ m < n, ¬ Combinatorics.MakerWins Finset.univ G.totalDominatingFinsetFamily m ∅ ∅ := by
  rw [G.mbtdNumber_eq_makerWinMoves, Combinatorics.coe_le_makerWinMoves_iff]

lemma coe_le_mbtdSecondNumber_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) :
    (n : ℕ∞) ≤ G.mbtdSecondNumber ↔
      ∀ m < n,
        ¬ Combinatorics.MakerWinsAfterBreaker Finset.univ G.totalDominatingFinsetFamily m ∅ ∅ := by
  rw [G.mbtdSecondNumber_eq_makerSecondWinMoves, Combinatorics.coe_le_makerSecondWinMoves_iff]

end Invariants

/-! ### 3. Fundamental Inequalities, Upper Bounds, and Pairing Criteria -/

section BoundsAndInequalities

variable {V W : Type*}

/-- Every dominating winning set bounds $\gamma(G)$ below $\gamma_{\mathrm{MB}}(G)$. -/
theorem dominationNumber_le_mbdNumber [Fintype V] (G : SimpleGraph V) :
    (G.dominationNumber : ℕ∞) ≤ G.mbdNumber := by
  classical
  rw [G.mbdNumber_eq_makerWinMoves]
  by_cases htop : Combinatorics.makerWinMoves Finset.univ G.dominatingFinsetFamily = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hk' := Combinatorics.makerWinMoves_le_iff.mp hk.symm.le
    obtain ⟨W, _, hWdom, hcard⟩ := hk'.exists_subset_sdiff (Finset.empty_subset _)
    rw [← hk, Nat.cast_le]
    exact (G.dominationNumber_le_of_isDominatingSet hWdom).trans (by simpa using hcard)

/-- $\gamma(G) \le \gamma_{\mathrm{MB}}'(G)$. -/
theorem dominationNumber_le_mbdSecondNumber [Fintype V] (G : SimpleGraph V) :
    (G.dominationNumber : ℕ∞) ≤ G.mbdSecondNumber := by
  classical
  rw [G.mbdSecondNumber_eq_makerSecondWinMoves]
  by_cases htop : Combinatorics.makerSecondWinMoves Finset.univ G.dominatingFinsetFamily = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hk' := Combinatorics.makerSecondWinMoves_le_iff.mp hk.symm.le
    obtain ⟨W, _, hWdom, hcard⟩ := hk'.exists_subset_sdiff (Finset.empty_subset _)
    rw [← hk, Nat.cast_le]
    exact (G.dominationNumber_le_of_isDominatingSet hWdom).trans (by simpa using hcard)

/-- $\gamma_t(G) \le \gamma_{\mathrm{MBT}}(G)$. -/
theorem totalDominationNumber_le_mbtdNumber [Fintype V] (G : SimpleGraph V) :
    (totalDominationNumber G : ℕ∞) ≤ G.mbtdNumber := by
  classical
  rw [G.mbtdNumber_eq_makerWinMoves]
  by_cases htop : Combinatorics.makerWinMoves Finset.univ G.totalDominatingFinsetFamily = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hk' := Combinatorics.makerWinMoves_le_iff.mp hk.symm.le
    obtain ⟨W, _, hWdom, hcard⟩ := hk'.exists_subset_sdiff (Finset.empty_subset _)
    rw [← hk, Nat.cast_le]
    exact (totalDominationNumber_le_of_isTotalDominatingSet hWdom).trans (by simpa using hcard)

/-- $\gamma_{\mathrm{MB}}(G) \le \gamma_{\mathrm{MBT}}(G)$. -/
theorem mbdNumber_le_mbtdNumber [Fintype V] (G : SimpleGraph V) :
    G.mbdNumber ≤ G.mbtdNumber := by
  classical
  rw [G.mbdNumber_eq_makerWinMoves, G.mbtdNumber_eq_makerWinMoves]
  exact Combinatorics.makerWinMoves_anti_family
    G.totalDominatingFinsetFamily_subset_dominatingFinsetFamily

/-- $\gamma_{\mathrm{MB}}'(G) \le \gamma_{\mathrm{MBT}}'(G)$. -/
theorem mbdSecondNumber_le_mbtdSecondNumber [Fintype V] (G : SimpleGraph V) :
    G.mbdSecondNumber ≤ G.mbtdSecondNumber := by
  classical
  rw [G.mbdSecondNumber_eq_makerSecondWinMoves, G.mbtdSecondNumber_eq_makerSecondWinMoves]
  exact Combinatorics.makerSecondWinMoves_anti_family
    G.totalDominatingFinsetFamily_subset_dominatingFinsetFamily

/-- **No-Skip inequality for MBD**: $\gamma_{\mathrm{MB}}(G) \le \gamma_{\mathrm{MB}}'(G)$. -/
theorem mbdNumber_le_mbdSecondNumber [Fintype V] (G : SimpleGraph V) :
    G.mbdNumber ≤ G.mbdSecondNumber := by
  classical
  rw [G.mbdNumber_eq_makerWinMoves, G.mbdSecondNumber_eq_makerSecondWinMoves]
  exact Combinatorics.makerWinMoves_le_makerSecondWinMoves G.isUpperSet_dominatingFinsetFamily

/-- **No-Skip inequality for MBTD**: $\gamma_{\mathrm{MBT}}(G) \le \gamma_{\mathrm{MBT}}'(G)$. -/
theorem mbtdNumber_le_mbtdSecondNumber [Fintype V] (G : SimpleGraph V) :
    G.mbtdNumber ≤ G.mbtdSecondNumber := by
  classical
  rw [G.mbtdNumber_eq_makerWinMoves, G.mbtdSecondNumber_eq_makerSecondWinMoves]
  exact Combinatorics.makerWinMoves_le_makerSecondWinMoves G.isUpperSet_totalDominatingFinsetFamily

/-- $\gamma_t(G) \le \gamma_{\mathrm{MBT}}'(G)$. -/
theorem totalDominationNumber_le_mbtdSecondNumber [Fintype V] (G : SimpleGraph V) :
    (totalDominationNumber G : ℕ∞) ≤ G.mbtdSecondNumber :=
  G.totalDominationNumber_le_mbtdNumber.trans G.mbtdNumber_le_mbtdSecondNumber

/-- The fundamental chain of lower and comparison inequalities for MBTD:
$\max\{\gamma_t(G), \gamma_{\mathrm{MB}}(G)\} \le \gamma_{\mathrm{MBT}}(G) \le
\gamma_{\mathrm{MBT}}'(G)$. -/
theorem max_totalDominationNumber_mbdNumber_le_mbtdNumber [Fintype V] (G : SimpleGraph V) :
    max (totalDominationNumber G : ℕ∞) G.mbdNumber ≤ G.mbtdNumber ∧
      G.mbtdNumber ≤ G.mbtdSecondNumber :=
  ⟨max_le G.totalDominationNumber_le_mbtdNumber G.mbdNumber_le_mbtdNumber,
    G.mbtdNumber_le_mbtdSecondNumber⟩

/-- Dominator wins both games ($o(G) = \mathcal{D}$) iff both MBTD numbers are finite. -/
theorem mbtdOutcome_eq_D_iff [Fintype V] (G : SimpleGraph V) :
    G.mbtdOutcome = .D ↔ G.mbtdNumber < ⊤ ∧ G.mbtdSecondNumber < ⊤ := by
  rw [mbtdOutcome]
  split_ifs with h2 h1
  · exact ⟨fun _ ↦ ⟨G.mbtdNumber_le_mbtdSecondNumber.trans_lt h2, h2⟩, fun _ ↦ rfl⟩
  · exact ⟨by simp, fun ⟨_, h⟩ ↦ absurd h h2⟩
  · exact ⟨by simp, fun ⟨_, h⟩ ↦ absurd h h2⟩

/-- Staller wins both games ($o(G) = \mathcal{S}$) iff both MBTD numbers are infinite. -/
theorem mbtdOutcome_eq_S_iff [Fintype V] (G : SimpleGraph V) :
    G.mbtdOutcome = .S ↔ G.mbtdNumber = ⊤ ∧ G.mbtdSecondNumber = ⊤ := by
  rw [mbtdOutcome]
  split_ifs with h2 h1
  · exact ⟨by simp, fun ⟨_, h⟩ ↦ absurd h h2.ne⟩
  · exact ⟨by simp, fun ⟨h, _⟩ ↦ absurd h h1.ne⟩
  · exact ⟨fun _ ↦ ⟨le_antisymm le_top (not_lt.mp h1), le_antisymm le_top (not_lt.mp h2)⟩,
      fun _ ↦ rfl⟩

/-- The first player wins ($o(G) = \mathcal{N}$) iff Dominator wins the D-game and Staller wins
the S-game. -/
theorem mbtdOutcome_eq_N_iff [Fintype V] (G : SimpleGraph V) :
    G.mbtdOutcome = .N ↔ G.mbtdNumber < ⊤ ∧ G.mbtdSecondNumber = ⊤ := by
  rw [mbtdOutcome]
  split_ifs with h2 h1
  · exact ⟨by simp, fun ⟨_, h⟩ ↦ absurd h h2.ne⟩
  · exact ⟨fun _ ↦ ⟨h1, le_antisymm le_top (not_lt.mp h2)⟩, fun _ ↦ rfl⟩
  · exact ⟨by simp, fun ⟨h, _⟩ ↦ absurd h h1⟩

/-- If $\gamma_{\mathrm{MBT}}(G) < \infty$, then $\gamma_{\mathrm{MBT}}(G) \le
\lceil n(G)/2 \rceil$. -/
theorem mbtdNumber_le_ceil_half [Fintype V] {G : SimpleGraph V} (h : G.mbtdNumber < ⊤) :
    G.mbtdNumber ≤ ((Fintype.card V + 1) / 2 : ℕ) := by
  classical
  rw [G.mbtdNumber_eq_makerWinMoves] at h ⊢
  simpa using Combinatorics.makerWinMoves_le_ceil_half_of_lt_top h

/-- If $\gamma_{\mathrm{MBT}}'(G) < \infty$, then $\gamma_{\mathrm{MBT}}'(G) \le
\lfloor n(G)/2 \rfloor$. -/
theorem mbtdSecondNumber_le_floor_half [Fintype V] {G : SimpleGraph V}
    (h : G.mbtdSecondNumber < ⊤) : G.mbtdSecondNumber ≤ (Fintype.card V / 2 : ℕ) := by
  classical
  rw [G.mbtdSecondNumber_eq_makerSecondWinMoves] at h ⊢
  simpa using Combinatorics.makerSecondWinMoves_le_half_of_lt_top h

/-- A pairing total dominating set of `k` pairs bounds $\gamma_{\mathrm{MBT}}'(G) \le k$. -/
theorem IsPairingTotalDominatingSet.mbtdSecondNumber_le [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {u v : Fin k → V} (h : G.IsPairingTotalDominatingSet u v) :
    G.mbtdSecondNumber ≤ k := by
  classical
  rw [G.mbtdSecondNumber_le_iff]
  refine Combinatorics.makerWinsAfterBreaker_of_pairing_pairs u v h.1
    (fun _ ↦ by simp) (fun _ ↦ by simp) fun c ↦ ?_
  rw [G.mem_totalDominatingFinsetFamily]
  have hT := h.2 c
  simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hT

/-- A pairing total dominating set of `k` pairs bounds $\gamma_{\mathrm{MBT}}(G) \le k$. -/
theorem IsPairingTotalDominatingSet.mbtdNumber_le [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {u v : Fin k → V} (h : G.IsPairingTotalDominatingSet u v) :
    G.mbtdNumber ≤ k :=
  G.mbtdNumber_le_mbtdSecondNumber.trans h.mbtdSecondNumber_le

/-- If $\gamma_{\mathrm{MB}}(G) = 1$ and $n(G) \ge 3$, then $\gamma_{\mathrm{MBT}}(G) = 2$. -/
theorem mbtdNumber_eq_two_of_mbdNumber_eq_one [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hmb : G.mbdNumber = 1) : G.mbtdNumber = 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle1 : Combinatorics.MakerWins Finset.univ G.dominatingFinsetFamily 1 ∅ ∅ :=
    (G.mbdNumber_le_iff 1).mp hmb.le
  rcases Combinatorics.makerWins_succ_iff.mp hle1 with h0 | ⟨u, _, hu⟩
  · exfalso; simp at h0
  · have huDom : G.IsDominatingSet ({u} : Set V) := by
      simpa using Combinatorics.makerWinsAfterBreaker_zero_iff.mp hu
    have huAdj : ∀ w : V, w ≠ u → G.Adj u w := fun w hwu ↦ by
      obtain ⟨z, hz, hadj⟩ := (isDominatingSet_iff.mp huDom w).resolve_left (by simpa using hwu)
      rw [Set.mem_singleton_iff.mp hz] at hadj
      exact hadj.symm
    have hIso : G.HasNoIsolatedVertices := fun x ↦ by
      by_cases hxu : x = u
      · subst hxu; obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
        exact ⟨v, huAdj v hvu⟩
      · exact ⟨u, (huAdj x hxu).symm⟩
    have h2 : G.mbtdNumber ≤ 2 := by
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, G.mbtdNumber_le_iff,
        Combinatorics.makerWins_succ_iff]
      refine Or.inr ⟨u, by simp, Combinatorics.makerWinsAfterBreaker_iff.mpr (Or.inr ⟨?_, ?_⟩)⟩
      · obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card (by omega) u
        exact ⟨v, by simp [hvu]⟩
      · intro s hs
        have hrem : (Finset.univ \ (({u} : Finset V) ∪ {s})).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hsub : (Finset.univ : Finset V) ⊆ {u, s} := fun x _ ↦ by
            by_contra hx
            have hx' : x ∈ Finset.univ \ ({u} ∪ {s}) := by simpa [Finset.mem_insert] using hx
            exact Finset.notMem_empty x (hempty ▸ hx')
          have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
          rw [Finset.card_univ] at hle
          omega
        obtain ⟨w, hw⟩ := hrem
        have hwu : w ≠ u := by
          intro h; simp [h] at hw
        refine Combinatorics.MakerWins.step w (by simpa [Finset.union_comm] using hw)
          (Combinatorics.MakerWinsAfterBreaker.done ?_)
        rw [G.mem_totalDominatingFinsetFamily]
        intro x
        by_cases hxu : x = u
        · subst hxu; exact ⟨w, by simp, huAdj w hwu⟩
        · exact ⟨u, by simp, (huAdj x hxu).symm⟩
    have hge : (2 : ℕ∞) ≤ totalDominationNumber G :=
      ENat.natCast_le_natCast.mpr (two_le_totalDominationNumber_of_nonempty hIso)
    exact le_antisymm h2 (hge.trans G.totalDominationNumber_le_mbtdNumber)

/-- If $\gamma_{\mathrm{MB}}'(G) = 1$ and $n(G) \ge 4$, then $\gamma_{\mathrm{MBT}}'(G) = 2$. -/
theorem mbtdSecondNumber_eq_two_of_mbdSecondNumber_eq_one [Fintype V] {G : SimpleGraph V}
    (hcard : 4 ≤ Fintype.card V) (hmb : G.mbdSecondNumber = 1) : G.mbtdSecondNumber = 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle1 : Combinatorics.MakerWinsAfterBreaker Finset.univ G.dominatingFinsetFamily 1 ∅ ∅ :=
    (G.mbdSecondNumber_le_iff 1).mp hmb.le
  rcases Combinatorics.makerWinsAfterBreaker_iff.mp hle1 with h0 | ⟨_, hNext⟩
  · exfalso; simp at h0
  · have hUniversal : ∀ s : V, ∃ u : V, u ≠ s ∧ G.IsDominatingSet ({u} : Set V) := by
      intro s
      rcases Combinatorics.makerWins_succ_iff.mp (hNext s (by simp)) with h0' | ⟨u, hu, huWin⟩
      · exfalso; simp at h0'
      · refine ⟨u, by simpa using hu, ?_⟩
        simpa using Combinatorics.makerWinsAfterBreaker_zero_iff.mp huWin
    have hIso : G.HasNoIsolatedVertices := by
      obtain ⟨u, _, huDom⟩ := hUniversal (Classical.arbitrary V)
      intro x
      by_cases hxu : x = u
      · subst hxu; obtain ⟨v, hvx⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
        obtain ⟨z, hz, hadj⟩ := (isDominatingSet_iff.mp huDom v).resolve_left (by simpa using hvx)
        rw [Set.mem_singleton_iff.mp hz] at hadj
        exact ⟨v, hadj.symm⟩
      · obtain ⟨z, hz, hadj⟩ := (isDominatingSet_iff.mp huDom x).resolve_left (by simpa using hxu)
        rw [Set.mem_singleton_iff.mp hz] at hadj
        exact ⟨u, hadj⟩
    have h2 : G.mbtdSecondNumber ≤ 2 := by
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, G.mbtdSecondNumber_le_iff,
        Combinatorics.makerWinsAfterBreaker_iff]
      refine Or.inr ⟨⟨Classical.arbitrary V, by simp⟩, fun s _ ↦ ?_⟩
      obtain ⟨u, hus, huDom⟩ := hUniversal s
      have huAdj : ∀ w : V, w ≠ u → G.Adj u w := fun w hwu ↦ by
        obtain ⟨z, hz, hadj⟩ := (isDominatingSet_iff.mp huDom w).resolve_left (by simpa using hwu)
        rw [Set.mem_singleton_iff.mp hz] at hadj
        exact hadj.symm
      refine Combinatorics.MakerWins.step u (by simp [hus])
        (Combinatorics.makerWinsAfterBreaker_iff.mpr (Or.inr ⟨?_, ?_⟩))
      · rw [Finset.nonempty_iff_ne_empty]
        intro he
        have hsub : (Finset.univ : Finset V) ⊆ {u, s} := fun x _ ↦ by
          by_contra hx
          exact Finset.notMem_empty x (he ▸ by simpa [Finset.mem_insert] using hx)
        have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [Finset.card_univ] at hle
        omega
      · intro s' _
        have hrem : (Finset.univ \ ({u} ∪ insert s' {s})).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hsub : (Finset.univ : Finset V) ⊆ {u, s', s} := fun x _ ↦ by
            by_contra hx
            have hx' : x ∈ Finset.univ \ ({u} ∪ insert s' {s}) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hU ↦ hx (by
                simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hU ⊢
                tauto)⟩
            exact Finset.notMem_empty x (hempty ▸ hx')
          have hle := (Finset.card_le_card hsub).trans
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
          rw [Finset.card_univ] at hle
          omega
        obtain ⟨w, hw⟩ := hrem
        have hwu : w ≠ u := by
          intro h; simp [h] at hw
        refine Combinatorics.MakerWins.step w (by simpa [Finset.union_comm] using hw)
          (Combinatorics.MakerWinsAfterBreaker.done ?_)
        rw [G.mem_totalDominatingFinsetFamily]
        intro x
        by_cases hxu : x = u
        · subst hxu; exact ⟨w, by simp, huAdj w hwu⟩
        · exact ⟨u, by simp, (huAdj x hxu).symm⟩
    have hge : (2 : ℕ∞) ≤ totalDominationNumber G :=
      ENat.natCast_le_natCast.mpr (two_le_totalDominationNumber_of_nonempty hIso)
    exact le_antisymm h2 (hge.trans G.totalDominationNumber_le_mbtdSecondNumber)

end BoundsAndInequalities

/-! ### 4. Isomorphism Invariance -/

section Isomorphism

variable {V W : Type*}

/-- Graph isomorphism preserves $\gamma_{\mathrm{MB}}(G)$. -/
theorem Iso.mbdNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.mbdNumber = H.mbdNumber := by
  classical
  rw [G.mbdNumber_eq_makerWinMoves, H.mbdNumber_eq_makerWinMoves]
  have hMap := Combinatorics.makerWinMoves_map_eq e.toEquiv (B := (Finset.univ : Finset V))
    (ℱ := G.dominatingFinsetFamily) (ℱ' := H.dominatingFinsetFamily) fun S ↦ by
      simp only [mem_dominatingFinsetFamily, Finset.coe_map]
      exact e.isDominatingSet_image_iff (S : Set V)
  simpa using hMap.symm

/-- Graph isomorphism preserves $\gamma_{\mathrm{MB}}'(G)$. -/
theorem Iso.mbdSecondNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.mbdSecondNumber = H.mbdSecondNumber := by
  classical
  rw [G.mbdSecondNumber_eq_makerSecondWinMoves, H.mbdSecondNumber_eq_makerSecondWinMoves]
  have hMap := Combinatorics.makerSecondWinMoves_map_eq e.toEquiv
    (B := (Finset.univ : Finset V)) (ℱ := G.dominatingFinsetFamily)
    (ℱ' := H.dominatingFinsetFamily) fun S ↦ by
      simp only [mem_dominatingFinsetFamily, Finset.coe_map]
      exact e.isDominatingSet_image_iff (S : Set V)
  simpa using hMap.symm

/-- Graph isomorphism preserves $\gamma_{\mathrm{MBT}}(G)$. -/
theorem Iso.mbtdNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.mbtdNumber = H.mbtdNumber := by
  classical
  rw [G.mbtdNumber_eq_makerWinMoves, H.mbtdNumber_eq_makerWinMoves]
  have hMap := Combinatorics.makerWinMoves_map_eq e.toEquiv (B := (Finset.univ : Finset V))
    (ℱ := G.totalDominatingFinsetFamily) (ℱ' := H.totalDominatingFinsetFamily) fun S ↦ by
      simp only [mem_totalDominatingFinsetFamily, Finset.coe_map]
      exact PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e (S : Set V)
  simpa using hMap.symm

/-- Graph isomorphism preserves $\gamma_{\mathrm{MBT}}'(G)$. -/
theorem Iso.mbtdSecondNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.mbtdSecondNumber = H.mbtdSecondNumber := by
  classical
  rw [G.mbtdSecondNumber_eq_makerSecondWinMoves, H.mbtdSecondNumber_eq_makerSecondWinMoves]
  have hMap := Combinatorics.makerSecondWinMoves_map_eq e.toEquiv
    (B := (Finset.univ : Finset V)) (ℱ := G.totalDominatingFinsetFamily)
    (ℱ' := H.totalDominatingFinsetFamily) fun S ↦ by
      simp only [mem_totalDominatingFinsetFamily, Finset.coe_map]
      exact PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e (S : Set V)
  simpa using hMap.symm

/-- Graph isomorphism preserves the MBTD outcome $o(G)$. -/
theorem Iso.mbtdOutcome_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.mbtdOutcome = H.mbtdOutcome := by
  simp only [mbtdOutcome, e.mbtdSecondNumber_eq, e.mbtdNumber_eq]

end Isomorphism

/-! ### 5. Nontrivial Witnesses (`C₄`, `K₃`, `K₂`) -/

section Witnesses

private lemma one_lt_dominationNumber_cycleGraph_four :
    1 < (cycleGraph 4).dominationNumber := by
  by_contra hle
  have hle1 : (cycleGraph 4).dominationNumber ≤ 1 := Nat.le_of_not_lt hle
  obtain ⟨S, hSdom, hScard⟩ := (cycleGraph 4).exists_isDominatingSet_card_eq_dominationNumber
  have hSle1 : S.card ≤ 1 := hScard.symm ▸ hle1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hSle1 with h0 | h1
  · rw [Finset.card_eq_zero.mp h0] at hSdom
    simp at hSdom
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    fin_cases v
    · obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hSdom 2).resolve_left (by decide)
      obtain rfl : w = 0 := by simpa using hw
      exact absurd hadj (by decide)
    · obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hSdom 3).resolve_left (by decide)
      obtain rfl : w = 1 := by simpa using hw
      exact absurd hadj (by decide)
    · obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hSdom 0).resolve_left (by decide)
      obtain rfl : w = 2 := by simpa using hw
      exact absurd hadj (by decide)
    · obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hSdom 1).resolve_left (by decide)
      obtain rfl : w = 3 := by simpa using hw
      exact absurd hadj (by decide)

/-- $\gamma_{\mathrm{MBT}}'(C_4) = 2$. -/
theorem mbtdSecondNumber_cycleGraph_four : (cycleGraph 4).mbtdSecondNumber = 2 := by
  refine le_antisymm isPairingTotalDominatingSet_cycleGraph_four.mbtdSecondNumber_le ?_
  have h2 := (cycleGraph 4).totalDominationNumber_le_mbtdSecondNumber
  rw [totalDominationNumber_cycleGraph_four] at h2
  simpa using h2

/-- $\gamma_{\mathrm{MBT}}(C_4) = 2$. -/
theorem mbtdNumber_cycleGraph_four : (cycleGraph 4).mbtdNumber = 2 := by
  refine le_antisymm
    ((cycleGraph 4).mbtdNumber_le_mbtdSecondNumber.trans mbtdSecondNumber_cycleGraph_four.le) ?_
  have h2 := (cycleGraph 4).totalDominationNumber_le_mbtdNumber
  rw [totalDominationNumber_cycleGraph_four] at h2
  simpa using h2

/-- $\gamma_{\mathrm{MB}}(C_4) = 2$. -/
theorem mbdNumber_cycleGraph_four : (cycleGraph 4).mbdNumber = 2 := by
  refine le_antisymm ((cycleGraph 4).mbdNumber_le_mbtdNumber.trans mbtdNumber_cycleGraph_four.le) ?_
  have h2 : (2 : ℕ∞) ≤ ((cycleGraph 4).dominationNumber : ℕ∞) := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ENat.natCast_le_natCast]
    exact one_lt_dominationNumber_cycleGraph_four
  exact h2.trans (cycleGraph 4).dominationNumber_le_mbdNumber

/-- $\gamma_{\mathrm{MB}}'(C_4) = 2$. -/
theorem mbdSecondNumber_cycleGraph_four : (cycleGraph 4).mbdSecondNumber = 2 := by
  refine le_antisymm
    ((cycleGraph 4).mbdSecondNumber_le_mbtdSecondNumber.trans
      mbtdSecondNumber_cycleGraph_four.le) ?_
  have h2 : (2 : ℕ∞) ≤ ((cycleGraph 4).dominationNumber : ℕ∞) := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ENat.natCast_le_natCast]
    exact one_lt_dominationNumber_cycleGraph_four
  exact h2.trans (cycleGraph 4).dominationNumber_le_mbdSecondNumber

/-- The `4`-cycle has outcome $o(C_4) = \mathcal{D}$. -/
theorem mbtdOutcome_cycleGraph_four : (cycleGraph 4).mbtdOutcome = .D :=
  (cycleGraph 4).mbtdOutcome_eq_D_iff.mpr
    ⟨by rw [mbtdNumber_cycleGraph_four]; exact ENat.natCast_lt_top 2,
      by rw [mbtdSecondNumber_cycleGraph_four]; exact ENat.natCast_lt_top 2⟩

/-- On $K_3$, Dominator wins the D-game in `2` moves: $\gamma_{\mathrm{MBT}}(K_3) = 2$. -/
theorem mbtdNumber_top_fin_three : (⊤ : SimpleGraph (Fin 3)).mbtdNumber = 2 := by
  have hge : (2 : ℕ∞) ≤ totalDominationNumber (⊤ : SimpleGraph (Fin 3)) :=
    ENat.natCast_le_natCast.mpr
      (two_le_totalDominationNumber_of_nonempty PaperLib.SimpleGraph.HasNoIsolatedVertices.top)
  refine le_antisymm ?_ (hge.trans (⊤ : SimpleGraph (Fin 3)).totalDominationNumber_le_mbtdNumber)
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, mbtdNumber_le_iff]
  refine Combinatorics.MakerWins.step (0 : Fin 3) (by simp)
    (Combinatorics.makerWinsAfterBreaker_iff.mpr (Or.inr ⟨⟨1, by decide⟩, fun s hs ↦ ?_⟩))
  fin_cases s
  · simp at hs
  · refine Combinatorics.MakerWins.step (2 : Fin 3) (by decide)
      (Combinatorics.MakerWinsAfterBreaker.done ?_)
    rw [mem_totalDominatingFinsetFamily]
    intro u
    fin_cases u
    · exact ⟨2, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
  · refine Combinatorics.MakerWins.step (1 : Fin 3) (by decide)
      (Combinatorics.MakerWinsAfterBreaker.done ?_)
    rw [mem_totalDominatingFinsetFamily]
    intro u
    fin_cases u
    · exact ⟨1, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩

/-- On $K_3$, Staller wins the S-game: $\gamma_{\mathrm{MBT}}'(K_3) = \infty$. -/
theorem mbtdSecondNumber_top_fin_three : (⊤ : SimpleGraph (Fin 3)).mbtdSecondNumber = ⊤ := by
  by_contra hne
  have hlt : (⊤ : SimpleGraph (Fin 3)).mbtdSecondNumber < ⊤ := lt_top_iff_ne_top.mpr hne
  have hle := (⊤ : SimpleGraph (Fin 3)).mbtdSecondNumber_le_floor_half hlt
  have hge : (2 : ℕ∞) ≤ totalDominationNumber (⊤ : SimpleGraph (Fin 3)) :=
    ENat.natCast_le_natCast.mpr
      (two_le_totalDominationNumber_of_nonempty PaperLib.SimpleGraph.HasNoIsolatedVertices.top)
  have h12 :=
    (hge.trans (⊤ : SimpleGraph (Fin 3)).totalDominationNumber_le_mbtdSecondNumber).trans hle
  norm_num at h12

/-- $K_3$ is a first-player win in the MBTD game: $o(K_3) = \mathcal{N}$. -/
theorem mbtdOutcome_top_fin_three : (⊤ : SimpleGraph (Fin 3)).mbtdOutcome = .N :=
  (⊤ : SimpleGraph (Fin 3)).mbtdOutcome_eq_N_iff.mpr
    ⟨by rw [mbtdNumber_top_fin_three]; exact ENat.natCast_lt_top 2, mbtdSecondNumber_top_fin_three⟩

/-- $K_2$ is a Staller-win in the MBTD game: $o(K_2) = \mathcal{S}$. -/
theorem mbtdOutcome_top_fin_two : (⊤ : SimpleGraph (Fin 2)).mbtdOutcome = .S := by
  have h1 : (⊤ : SimpleGraph (Fin 2)).mbtdNumber = ⊤ := by
    by_contra hne
    have hlt := lt_top_iff_ne_top.mpr hne
    have hle := (⊤ : SimpleGraph (Fin 2)).mbtdNumber_le_ceil_half hlt
    have hge : (2 : ℕ∞) ≤ totalDominationNumber (⊤ : SimpleGraph (Fin 2)) :=
      ENat.natCast_le_natCast.mpr
        (two_le_totalDominationNumber_of_nonempty
          PaperLib.SimpleGraph.HasNoIsolatedVertices.top)
    have h12 := (hge.trans (⊤ : SimpleGraph (Fin 2)).totalDominationNumber_le_mbtdNumber).trans hle
    norm_num at h12
  have h2 : (⊤ : SimpleGraph (Fin 2)).mbtdSecondNumber = ⊤ :=
    eq_top_iff.mpr (h1 ▸ (⊤ : SimpleGraph (Fin 2)).mbtdNumber_le_mbtdSecondNumber)
  exact (⊤ : SimpleGraph (Fin 2)).mbtdOutcome_eq_S_iff.mpr ⟨h1, h2⟩

end Witnesses

end SimpleGraph
