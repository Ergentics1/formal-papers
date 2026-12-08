module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Foundations of Eternal Domination in Graphs

Reusable foundations for single-guard eternal domination on canonical Mathlib `SimpleGraph`
carriers:

1. **Single-guard eternal domination moves** (`SimpleGraph.IsEternalDomMove`): attacking an
   unoccupied vertex `r ∉ D` and moving a single adjacent guard `v ∈ D` (`G.Adj v r`) to `r`,
   cardinality preservation, independent-set intersection increment, spanning-graph monotonicity,
   and isomorphism invariance.
2. **Eternal dominating families** (`SimpleGraph.IsEternalDominatingFamily`): nonempty families
   of size-`k` dominating sets closed under defending every attack on an unoccupied vertex, with
   spanning monotonicity and isomorphism invariance.
3. **History-dependent two-player game** (`SimpleGraph.IsLegalAttackSeq`,
   `SimpleGraph.IsWinningEternalDomStrategy`, `SimpleGraph.playPrefix`,
   `SimpleGraph.IsInfiniteWinningEternalDomStrategy`): equivalence between winning on all legal
   finite attack prefixes and winning against infinite plays, and the fundamental correspondence
   `SimpleGraph.exists_isWinningEternalDomStrategy_iff_exists_isEternalDominatingFamily` between
   winning defender strategies and eternal dominating families.
4. **Eternal dominating sets and eternal domination number** (`SimpleGraph.IsEternalDominatingSet`,
   `SimpleGraph.eternalDominationNumber`): strategy characterization, universal/empty boundary
   conditions, isomorphism invariance, and spanning anti-monotonicity.
5. **Universal sandwich bounds**: `SimpleGraph.dominationNumber_le_indepNum`,
   `SimpleGraph.indepNum_le_eternalDominationNumber`,
   `SimpleGraph.eternalDominationNumber_le_cliqueCoverNumber`, and
   `SimpleGraph.eternalDominationNumber_bounds` ($\gamma(G) \le \alpha(G) \le \gamma^\infty(G) \le
   \theta(G)$).
6. **Concrete witnesses and separation benchmarks**: exact evaluations on complete graphs
   (`SimpleGraph.eternalDominationNumber_top`), edgeless graphs
   (`SimpleGraph.eternalDominationNumber_bot`), `cycleGraph 4`
   (`SimpleGraph.eternalDominationNumber_cycleGraph_four`), and `cycleGraph 5`
   (`SimpleGraph.cliqueCoverNumber_cycleGraph_five`,
   `SimpleGraph.not_isEternalDominatingSet_of_card_eq_two_cycleGraph_five`,
   `SimpleGraph.eternalDominationNumber_cycleGraph_five`,
   `SimpleGraph.eternalDomination_cycleGraph_five_separation`).

## Main declarations

- `SimpleGraph.IsEternalDomMove`, `SimpleGraph.isEternalDomMove_def`,
  `SimpleGraph.isEternalDomMove_iff`, `SimpleGraph.isEternalDomMove_iff_eq_insert_erase`,
  `SimpleGraph.IsEternalDomMove.card_eq`, `SimpleGraph.IsEternalDomMove.mem_right`,
  `SimpleGraph.IsEternalDomMove.isIndepSet_inter_card_eq_add_one`.
- `SimpleGraph.IsEternalDominatingFamily`, `SimpleGraph.isEternalDominatingFamily_def`,
  `SimpleGraph.isEternalDominatingFamily_iff`,
  `SimpleGraph.Iso.isEternalDominatingFamily_image_iff`,
  `SimpleGraph.IsEternalDominatingFamily.of_le`.
- `SimpleGraph.IsLegalAttackSeq`, `SimpleGraph.IsWinningEternalDomStrategy`,
  `SimpleGraph.playPrefix`, `SimpleGraph.IsInfiniteWinningEternalDomStrategy`,
  `SimpleGraph.isWinningEternalDomStrategy_iff_infinite`,
  `SimpleGraph.isWinningEternalDomStrategy_iff_forall_infinite_play`,
  `SimpleGraph.exists_isWinningEternalDomStrategy_iff_exists_isEternalDominatingFamily`.
- `SimpleGraph.IsEternalDominatingSet`, `SimpleGraph.isEternalDominatingSet_def`,
  `SimpleGraph.isEternalDominatingSet_iff`,
  `SimpleGraph.isEternalDominatingSet_iff_exists_isWinningEternalDomStrategy`,
  `SimpleGraph.IsEternalDominatingSet.isDominatingSet`, `SimpleGraph.univ_isEternalDominatingSet`,
  `SimpleGraph.empty_isEternalDominatingSet_iff`, `SimpleGraph.IsEternalDominatingSet.of_le`,
  `SimpleGraph.Iso.isEternalDominatingSet_image_iff`.
- `SimpleGraph.eternalDominationNumber`, `SimpleGraph.eternalDominationNumber_def`,
  `SimpleGraph.exists_isEternalDominatingSet_card_eq_eternalDominationNumber`,
  `SimpleGraph.eternalDominationNumber_le_of_isEternalDominatingSet`,
  `SimpleGraph.eternalDominationNumber_le_of_isEternalDominatingFamily`,
  `SimpleGraph.eternalDominationNumber_le_card`,
  `SimpleGraph.one_le_eternalDominationNumber_of_nonempty`,
  `SimpleGraph.eternalDominationNumber_of_isEmpty`,
  `SimpleGraph.eternalDominationNumber_eq_zero_iff`, `SimpleGraph.Iso.eternalDominationNumber_eq`,
  `SimpleGraph.eternalDominationNumber_anti_of_le`.
- `SimpleGraph.dominationNumber_le_indepNum`, `SimpleGraph.indepNum_le_eternalDominationNumber`,
  `SimpleGraph.IsCliquePartition.eternalDominationNumber_le`,
  `SimpleGraph.IsCliqueCoverable.eternalDominationNumber_le`,
  `SimpleGraph.eternalDominationNumber_le_cliqueCoverNumber`,
  `SimpleGraph.eternalDominationNumber_bounds`.
- `SimpleGraph.eternalDominationNumber_top`, `SimpleGraph.eternalDominationNumber_bot`,
  `SimpleGraph.eternalDominationNumber_cycleGraph_four`,
  `SimpleGraph.cliqueCoverNumber_cycleGraph_five`,
  `SimpleGraph.not_isEternalDominatingSet_of_card_eq_two_cycleGraph_five`,
  `SimpleGraph.eternalDominationNumber_cycleGraph_five`,
  `SimpleGraph.eternalDomination_cycleGraph_five_separation`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Single-Guard Eternal Domination Moves -/

section EternalDomMove

variable {V W : Type*}

/-- A single-guard eternal domination move in `G` from guard set `D` in response to an attack on
an unoccupied vertex `r ∉ D`, reaching `D'` by moving one guard `v ∈ D` adjacent to `r` onto `r`.
-/
def IsEternalDomMove (G : SimpleGraph V) (D : Finset V) (r : V) (D' : Finset V) : Prop :=
  r ∉ D ∧ ∃ v ∈ D, G.Adj v r ∧ ∀ x : V, x ∈ D' ↔ x = r ∨ (x ∈ D ∧ x ≠ v)

lemma isEternalDomMove_def (G : SimpleGraph V) (D : Finset V) (r : V) (D' : Finset V) :
    G.IsEternalDomMove D r D' =
      (r ∉ D ∧ ∃ v ∈ D, G.Adj v r ∧ ∀ x : V, x ∈ D' ↔ x = r ∨ (x ∈ D ∧ x ≠ v)) :=
  rfl

@[simp, grind =]
lemma isEternalDomMove_iff (G : SimpleGraph V) (D : Finset V) (r : V) (D' : Finset V) :
    G.IsEternalDomMove D r D' ↔
      r ∉ D ∧ ∃ v ∈ D, G.Adj v r ∧ ∀ x : V, x ∈ D' ↔ x = r ∨ (x ∈ D ∧ x ≠ v) :=
  Iff.rfl

/-- Characterization of a single-guard move using `insert` and `erase` when `V` has decidable
equality. -/
lemma isEternalDomMove_iff_eq_insert_erase [DecidableEq V] (G : SimpleGraph V) (D : Finset V)
    (r : V) (D' : Finset V) :
    G.IsEternalDomMove D r D' ↔
      r ∉ D ∧ ∃ v ∈ D, G.Adj v r ∧ D' = insert r (D.erase v) := by
  simp only [isEternalDomMove_iff, Finset.ext_iff, Finset.mem_insert, Finset.mem_erase, and_comm]

lemma IsEternalDomMove.notMem_left {G : SimpleGraph V} {D D' : Finset V} {r : V}
    (h : G.IsEternalDomMove D r D') : r ∉ D := h.1

lemma IsEternalDomMove.mem_right {G : SimpleGraph V} {D D' : Finset V} {r : V}
    (h : G.IsEternalDomMove D r D') : r ∈ D' :=
  let ⟨_, _, _, _, hD'⟩ := h
  (hD' r).mpr (Or.inl rfl)

/-- Every single-guard eternal domination move preserves the cardinality of the guard set. -/
lemma IsEternalDomMove.card_eq {G : SimpleGraph V} {D D' : Finset V} {r : V}
    (h : G.IsEternalDomMove D r D') : D'.card = D.card := by
  classical
  rw [isEternalDomMove_iff_eq_insert_erase] at h
  obtain ⟨hrD, v, hvD, _, rfl⟩ := h
  have hr_erase : r ∉ D.erase v := fun hmem ↦ hrD (Finset.mem_of_mem_erase hmem)
  rw [Finset.card_insert_of_notMem hr_erase, Finset.card_erase_of_mem hvD]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hvD⟩)

lemma IsEternalDomMove.of_le {G H : SimpleGraph V} {D D' : Finset V} {r : V}
    (h : G.IsEternalDomMove D r D') (hGH : G ≤ H) : H.IsEternalDomMove D r D' :=
  let ⟨hrD, v, hvD, hvr, hD'⟩ := h
  ⟨hrD, v, hvD, hGH hvr, hD'⟩

lemma Iso.isEternalDomMove_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Finset V) (r : V) (D' : Finset V) :
    H.IsEternalDomMove (D.map e.toEquiv.toEmbedding) (e r) (D'.map e.toEquiv.toEmbedding) ↔
      G.IsEternalDomMove D r D' := by
  simp only [SimpleGraph.isEternalDomMove_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv, not_exists, not_and]
  constructor
  · rintro ⟨hr, w, ⟨v, hvD, rfl⟩, hvr, hD'⟩
    refine ⟨fun hrD ↦ hr r hrD rfl, v, hvD, e.map_adj_iff.mp hvr, fun x ↦ ?_⟩
    have hx := hD' (e x)
    simp only [e.injective.eq_iff, e.injective.ne_iff, exists_eq_right] at hx
    exact hx
  · rintro ⟨hrD, v, hvD, hvr, hD'⟩
    refine ⟨fun x hxD hxr ↦ hrD (e.injective hxr ▸ hxD), e v, ⟨v, hvD, rfl⟩,
      e.map_adj_iff.mpr hvr, fun y ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hxD', rfl⟩
      rcases (hD' x).mp hxD' with rfl | ⟨hxD, hxv⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨x, hxD, rfl⟩, fun h ↦ hxv (e.injective h)⟩
    · rintro (rfl | ⟨⟨x, hxD, rfl⟩, hxv⟩)
      · exact ⟨r, (hD' r).mpr (Or.inl rfl), rfl⟩
      · exact ⟨x, (hD' x).mpr (Or.inr ⟨hxD, fun h ↦ hxv (congrArg e h)⟩), rfl⟩

/-- If an attack hits a vertex `r ∈ I` of an independent set `I`, then no guard adjacent to `r`
lies in `I`, so any single-guard eternal domination move strictly increases `|D ∩ I|` by `1`. -/
lemma IsEternalDomMove.isIndepSet_inter_card_eq_add_one {G : SimpleGraph V} {D D' : Finset V}
    {r : V} {I : Set V} [DecidablePred (· ∈ I)] (hmove : G.IsEternalDomMove D r D')
    (hI : G.IsIndepSet I) (hrI : r ∈ I) :
    (D'.filter (· ∈ I)).card = (D.filter (· ∈ I)).card + 1 := by
  classical
  obtain ⟨hrD, v, hvD, hvr, hD'⟩ := hmove
  have hv_not_mem : v ∉ I := fun hvI ↦ hI hvI hrI (G.ne_of_adj hvr) hvr
  have hfilt : D'.filter (· ∈ I) = insert r (D.filter (· ∈ I)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, hD']
    constructor
    · rintro ⟨rfl | ⟨hxD, _⟩, hxI⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxD, hxI⟩
    · rintro (rfl | ⟨hxD, hxI⟩)
      · exact ⟨Or.inl rfl, hrI⟩
      · exact ⟨Or.inr ⟨hxD, fun hxv ↦ hv_not_mem (hxv ▸ hxI)⟩, hxI⟩
  rw [hfilt, Finset.card_insert_of_notMem (by simp [hrD])]

/-- Positive witness for `SimpleGraph.IsEternalDomMove` on `⊤` over a nontrivial vertex type. -/
theorem exists_isEternalDomMove_nontrivial [Nontrivial V] :
    ∃ (D D' : Finset V) (r : V), (⊤ : SimpleGraph V).IsEternalDomMove D r D' := by
  obtain ⟨v, r, hvr⟩ := exists_pair_ne V
  exact ⟨{v}, {r}, r, by simp [isEternalDomMove_iff, hvr.symm, eq_comm]⟩

/-- Negative witness for `SimpleGraph.IsEternalDomMove`: the edgeless graph admits no moves. -/
theorem not_isEternalDomMove_bot (D D' : Finset V) (r : V) :
    ¬ (⊥ : SimpleGraph V).IsEternalDomMove D r D' := by
  rintro ⟨_, _, _, hvr, _⟩
  exact hvr

end EternalDomMove

/-! ### 2. Eternal Dominating Families -/

section EternalDominatingFamily

variable {V W : Type*}

/-- A nonempty family `ℱ` of dominating sets of cardinality `k` in `G` is an **eternal dominating
family** if from every `D ∈ ℱ` and every unoccupied vertex `r ∉ D`, there is a single-guard move
`D → D'` with `D' ∈ ℱ`. -/
def IsEternalDominatingFamily [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (ℱ : Set (Finset V)) : Prop :=
  ℱ.Nonempty ∧
    (∀ D ∈ ℱ, D ∈ G.dominatingSetsOfCard k) ∧
    ∀ D ∈ ℱ, ∀ r : V, r ∉ D → ∃ D', G.IsEternalDomMove D r D' ∧ D' ∈ ℱ

lemma isEternalDominatingFamily_def [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (ℱ : Set (Finset V)) :
    G.IsEternalDominatingFamily k ℱ =
      (ℱ.Nonempty ∧
        (∀ D ∈ ℱ, D ∈ G.dominatingSetsOfCard k) ∧
        ∀ D ∈ ℱ, ∀ r : V, r ∉ D → ∃ D', G.IsEternalDomMove D r D' ∧ D' ∈ ℱ) :=
  rfl

@[simp, grind =]
lemma isEternalDominatingFamily_iff [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (ℱ : Set (Finset V)) :
    G.IsEternalDominatingFamily k ℱ ↔
      ℱ.Nonempty ∧
        (∀ D ∈ ℱ, D ∈ G.dominatingSetsOfCard k) ∧
        ∀ D ∈ ℱ, ∀ r : V, r ∉ D → ∃ D', G.IsEternalDomMove D r D' ∧ D' ∈ ℱ :=
  Iff.rfl

lemma IsEternalDominatingFamily.nonempty [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {ℱ : Set (Finset V)} (h : G.IsEternalDominatingFamily k ℱ) : ℱ.Nonempty := h.1

lemma IsEternalDominatingFamily.mem_dominatingSetsOfCard [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {ℱ : Set (Finset V)} (h : G.IsEternalDominatingFamily k ℱ) {D : Finset V} (hD : D ∈ ℱ) :
    D ∈ G.dominatingSetsOfCard k := h.2.1 D hD

lemma IsEternalDominatingFamily.isDominatingSet [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {ℱ : Set (Finset V)} (h : G.IsEternalDominatingFamily k ℱ) {D : Finset V} (hD : D ∈ ℱ) :
    G.IsDominatingSet (D : Set V) :=
  ((G.mem_dominatingSetsOfCard k D).mp (h.mem_dominatingSetsOfCard hD)).1

lemma IsEternalDominatingFamily.card_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {ℱ : Set (Finset V)} (h : G.IsEternalDominatingFamily k ℱ) {D : Finset V} (hD : D ∈ ℱ) :
    D.card = k :=
  ((G.mem_dominatingSetsOfCard k D).mp (h.mem_dominatingSetsOfCard hD)).2

lemma IsEternalDominatingFamily.exists_move [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {ℱ : Set (Finset V)} (h : G.IsEternalDominatingFamily k ℱ) {D : Finset V} (hD : D ∈ ℱ)
    {r : V} (hr : r ∉ D) : ∃ D', G.IsEternalDomMove D r D' ∧ D' ∈ ℱ :=
  h.2.2 D hD r hr

/-- Eternal dominating families are upward monotone under spanning subgraphs `G ≤ H`. -/
lemma IsEternalDominatingFamily.of_le [Fintype V] {G H : SimpleGraph V} {k : ℕ}
    {ℱ : Set (Finset V)} (h : G.IsEternalDominatingFamily k ℱ) (hGH : G ≤ H) :
    H.IsEternalDominatingFamily k ℱ := by
  refine ⟨h.1, fun D hD ↦ ?_, fun D hD r hr ↦ ?_⟩
  · have hmem := (G.mem_dominatingSetsOfCard k D).mp (h.2.1 D hD)
    exact (H.mem_dominatingSetsOfCard k D).mpr ⟨hmem.1.of_le hGH, hmem.2⟩
  · obtain ⟨D', hmove, hD'⟩ := h.2.2 D hD r hr
    exact ⟨D', hmove.of_le hGH, hD'⟩

/-- Graph isomorphisms preserve eternal dominating families via vertex-finset mapping. -/
lemma Iso.isEternalDominatingFamily_image_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (ℱ : Set (Finset V)) :
    H.IsEternalDominatingFamily k ((fun D : Finset V ↦ D.map e.toEquiv.toEmbedding) '' ℱ) ↔
      G.IsEternalDominatingFamily k ℱ := by
  let f : Finset V → Finset W := fun D ↦ D.map e.toEquiv.toEmbedding
  constructor
  · rintro ⟨⟨_, ⟨D₀, hD₀, rfl⟩⟩, hdom, hmove⟩
    refine ⟨⟨D₀, hD₀⟩, fun D hD ↦ ?_, fun D hD r hr ↦ ?_⟩
    · have hmem := (H.mem_dominatingSetsOfCard k (f D)).mp (hdom (f D) ⟨D, hD, rfl⟩)
      rw [G.mem_dominatingSetsOfCard]
      refine ⟨(e.isDominatingSet_image_iff (D : Set V)).mp ?_, ?_⟩
      · simpa [f, Finset.coe_map] using hmem.1
      · simpa [f] using hmem.2
    · have her : e r ∉ f D := by
        simp only [f, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, not_exists,
          not_and]
        intro x hx hxr
        exact hr (e.injective hxr ▸ hx)
      obtain ⟨_, hm, D', hD', rfl⟩ := hmove (f D) ⟨D, hD, rfl⟩ (e r) her
      exact ⟨D', (e.isEternalDomMove_iff D r D').mp hm, hD'⟩
  · rintro ⟨⟨D₀, hD₀⟩, hdom, hmove⟩
    refine ⟨⟨f D₀, D₀, hD₀, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨D, hD, rfl⟩
      have hmem := (G.mem_dominatingSetsOfCard k D).mp (hdom D hD)
      rw [H.mem_dominatingSetsOfCard]
      refine ⟨?_, by simpa [f] using hmem.2⟩
      simpa [f, Finset.coe_map] using (e.isDominatingSet_image_iff (D : Set V)).mpr hmem.1
    · rintro _ ⟨D, hD, rfl⟩ s hs
      have hr : e.symm s ∉ D := fun hmem ↦ hs <| by
        simpa [f] using Finset.mem_map_of_mem e.toEquiv.toEmbedding hmem
      obtain ⟨D', hm, hD'⟩ := hmove D hD (e.symm s) hr
      refine ⟨f D', ?_, D', hD', rfl⟩
      have hm' := (e.isEternalDomMove_iff D (e.symm s) D').mpr hm
      rwa [e.apply_symm_apply] at hm'

end EternalDominatingFamily

/-! ### 3. History-Dependent Two-Player Eternal Domination Game -/

section EternalDomGame

variable {V : Type*}

/-- A finite sequence of attacked vertices `rs : List V` is valid against a history-dependent
defender strategy `σ : List V → Finset V` if each attack `rs[i]` targets a vertex outside the
guard configuration `σ (rs.take i)` present just before turn `i`. -/
def IsLegalAttackSeq (σ : List V → Finset V) (rs : List V) : Prop :=
  ∀ i : Fin rs.length, rs[i] ∉ σ (rs.take i)

lemma isLegalAttackSeq_def (σ : List V → Finset V) (rs : List V) :
    IsLegalAttackSeq σ rs = ∀ i : Fin rs.length, rs[i] ∉ σ (rs.take i) :=
  rfl

@[simp, grind =]
lemma isLegalAttackSeq_iff (σ : List V → Finset V) (rs : List V) :
    IsLegalAttackSeq σ rs ↔ ∀ i : Fin rs.length, rs[i] ∉ σ (rs.take i) :=
  Iff.rfl

lemma isLegalAttackSeq_nil (σ : List V → Finset V) : IsLegalAttackSeq σ [] :=
  fun i ↦ Fin.elim0 i

lemma IsLegalAttackSeq.take {σ : List V → Finset V} {rs : List V} (h : IsLegalAttackSeq σ rs)
    (n : ℕ) : IsLegalAttackSeq σ (rs.take n) := by
  intro i
  have hi_len : (i : ℕ) < rs.length := Nat.lt_of_lt_of_le i.isLt (List.length_take_le' n rs)
  have hi_n : (i : ℕ) < n := (Nat.lt_min.mp (by simpa [List.length_take] using i.isLt)).1
  have h1 : (rs.take n)[i] = rs[i.1] := List.getElem_take
  have h2 : (rs.take n).take i.1 = rs.take i.1 := by
    rw [List.take_take, Nat.min_eq_left hi_n.le]
  rw [h1, h2]
  exact h ⟨i.1, hi_len⟩

lemma isLegalAttackSeq_append_singleton_iff (σ : List V → Finset V) (rs : List V) (r : V) :
    IsLegalAttackSeq σ (rs ++ [r]) ↔ IsLegalAttackSeq σ rs ∧ r ∉ σ rs := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i
      have hi : (i : ℕ) < (rs ++ [r]).length := by simp
      have hget : (rs ++ [r])[i.1] = rs[i] := List.getElem_append_left i.isLt
      have htake : (rs ++ [r]).take i.1 = rs.take i.1 :=
        List.take_append_of_le_length i.isLt.le
      simpa [hget, htake] using h ⟨i.1, hi⟩
    · have hi : rs.length < (rs ++ [r]).length := by simp
      have hget : (rs ++ [r])[rs.length] = r := by simp
      have htake : (rs ++ [r]).take rs.length = rs := List.take_left
      simpa [hget, htake] using h ⟨rs.length, hi⟩
  · rintro ⟨hrs, hr⟩ i
    have hi_le : (i : ℕ) < rs.length + 1 := by simpa using i.isLt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_le) with hlt | heq
    · have hget : (rs ++ [r])[i] = rs[i.1] := List.getElem_append_left hlt
      have htake : (rs ++ [r]).take i.1 = rs.take i.1 := List.take_append_of_le_length hlt.le
      rw [hget, htake]
      exact hrs ⟨i.1, hlt⟩
    · have hget : (rs ++ [r])[i] = r := by simp [heq]
      have htake : (rs ++ [r]).take i.1 = rs := by simp [heq]
      rw [hget, htake]
      exact hr

lemma IsLegalAttackSeq.append_singleton {σ : List V → Finset V} {rs : List V}
    (h : IsLegalAttackSeq σ rs) {r : V} (hr : r ∉ σ rs) :
    IsLegalAttackSeq σ (rs ++ [r]) :=
  (isLegalAttackSeq_append_singleton_iff σ rs r).mpr ⟨h, hr⟩

/-- A defender strategy `σ : List V → Finset V` is a **winning eternal domination strategy** of
size `k` on `G` if for every valid finite attack prefix `rs`, `σ rs` is a dominating set of
cardinality `k` and every attack on an unoccupied vertex `r ∉ σ rs` is met by a valid single-guard
move from `σ rs` to `σ (rs ++ [r])`. -/
def IsWinningEternalDomStrategy [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (σ : List V → Finset V) : Prop :=
  ∀ rs : List V, IsLegalAttackSeq σ rs →
    σ rs ∈ G.dominatingSetsOfCard k ∧
      ∀ r : V, r ∉ σ rs → G.IsEternalDomMove (σ rs) r (σ (rs ++ [r]))

lemma isWinningEternalDomStrategy_def [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (σ : List V → Finset V) :
    G.IsWinningEternalDomStrategy k σ =
      (∀ rs : List V, IsLegalAttackSeq σ rs →
        σ rs ∈ G.dominatingSetsOfCard k ∧
          ∀ r : V, r ∉ σ rs → G.IsEternalDomMove (σ rs) r (σ (rs ++ [r]))) :=
  rfl

lemma isWinningEternalDomStrategy_iff [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (σ : List V → Finset V) :
    G.IsWinningEternalDomStrategy k σ ↔
      ∀ rs : List V, IsLegalAttackSeq σ rs →
        σ rs ∈ G.dominatingSetsOfCard k ∧
          ∀ r : V, r ∉ σ rs → G.IsEternalDomMove (σ rs) r (σ (rs ++ [r])) :=
  Iff.rfl

/-- Finite prefix `[r 0, r 1, ..., r (n - 1)]` of an infinite attack sequence `r : ℕ → V`. -/
def playPrefix (r : ℕ → V) (n : ℕ) : List V := List.ofFn fun j : Fin n ↦ r j

lemma playPrefix_def (r : ℕ → V) (n : ℕ) :
    playPrefix r n = List.ofFn (fun j : Fin n ↦ r j) := rfl

@[simp]
lemma playPrefix_zero (r : ℕ → V) : playPrefix r 0 = [] := by simp [playPrefix_def]

@[simp]
lemma length_playPrefix (r : ℕ → V) (n : ℕ) : (playPrefix r n).length = n := by
  simp [playPrefix_def]

lemma getElem_playPrefix (r : ℕ → V) (n i : ℕ) (hi : i < (playPrefix r n).length) :
    (playPrefix r n)[i] = r i := by
  simp [playPrefix_def]

lemma playPrefix_succ (r : ℕ → V) (n : ℕ) :
    playPrefix r (n + 1) = playPrefix r n ++ [r n] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [getElem_playPrefix r (n + 1) i hi1]
  have hi_le : i < n + 1 := by simpa using hi1
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_le) with hlt | rfl
  · rw [List.getElem_append_left (by simp [hlt]), getElem_playPrefix]
  · rw [List.getElem_append_right (by simp)]
    simp

lemma take_playPrefix (r : ℕ → V) (n i : ℕ) (hi : i ≤ n) :
    (playPrefix r n).take i = playPrefix r i := by
  refine List.ext_getElem ?_ fun j hj1 hj2 ↦ ?_
  · simp [hi]
  · simp only [List.getElem_take, getElem_playPrefix]

lemma isLegalAttackSeq_playPrefix_iff (σ : List V → Finset V) (r : ℕ → V) (n : ℕ) :
    IsLegalAttackSeq σ (playPrefix r n) ↔ ∀ j : Fin n, r j ∉ σ (playPrefix r j) := by
  rw [isLegalAttackSeq_iff]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hj : (j : ℕ) < (playPrefix r n).length := by simp [j.isLt]
    have h1 := h ⟨j.1, hj⟩
    change (playPrefix r n)[j.1] ∉ σ ((playPrefix r n).take j.1) at h1
    rwa [getElem_playPrefix, take_playPrefix r n j.1 j.isLt.le] at h1
  · have hj : (j : ℕ) < n := by simpa using j.isLt
    change (playPrefix r n)[j.1] ∉ σ ((playPrefix r n).take j.1)
    rw [getElem_playPrefix, take_playPrefix r n j.1 hj.le]
    exact h ⟨j.1, hj⟩

/-- Infinite-play characterization of a winning eternal domination strategy: `σ []` dominates with
cardinality `k`, and along every infinite sequence `r : ℕ → V`, as long as attacks up to turn `n`
avoid the active guard set, `σ (playPrefix r n)` dominates with cardinality `k` and any legal attack
`r n ∉ σ (playPrefix r n)` is met by a valid single-guard move. -/
def IsInfiniteWinningEternalDomStrategy [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (σ : List V → Finset V) : Prop :=
  σ [] ∈ G.dominatingSetsOfCard k ∧
    ∀ r : ℕ → V, ∀ n : ℕ,
      (∀ j : Fin n, r j ∉ σ (playPrefix r j)) →
        σ (playPrefix r n) ∈ G.dominatingSetsOfCard k ∧
          (r n ∉ σ (playPrefix r n) →
            G.IsEternalDomMove (σ (playPrefix r n)) (r n) (σ (playPrefix r (n + 1))))

lemma isInfiniteWinningEternalDomStrategy_def [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (σ : List V → Finset V) :
    G.IsInfiniteWinningEternalDomStrategy k σ =
      (σ [] ∈ G.dominatingSetsOfCard k ∧
        ∀ r : ℕ → V, ∀ n : ℕ,
          (∀ j : Fin n, r j ∉ σ (playPrefix r j)) →
            σ (playPrefix r n) ∈ G.dominatingSetsOfCard k ∧
              (r n ∉ σ (playPrefix r n) →
                G.IsEternalDomMove (σ (playPrefix r n)) (r n) (σ (playPrefix r (n + 1))))) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsInfiniteWinningEternalDomStrategy`. -/
lemma isInfiniteWinningEternalDomStrategy_iff [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (σ : List V → Finset V) :
    G.IsInfiniteWinningEternalDomStrategy k σ ↔
      σ [] ∈ G.dominatingSetsOfCard k ∧
        ∀ r : ℕ → V, ∀ n : ℕ,
          (∀ j : Fin n, r j ∉ σ (playPrefix r j)) →
            σ (playPrefix r n) ∈ G.dominatingSetsOfCard k ∧
              (r n ∉ σ (playPrefix r n) →
                G.IsEternalDomMove (σ (playPrefix r n)) (r n) (σ (playPrefix r (n + 1)))) :=
  Iff.rfl

/-- Equivalence between winning on all valid finite attack prefixes and winning against infinite
plays. -/
theorem isWinningEternalDomStrategy_iff_infinite [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (σ : List V → Finset V) :
    G.IsWinningEternalDomStrategy k σ ↔ G.IsInfiniteWinningEternalDomStrategy k σ := by
  constructor
  · intro h
    refine ⟨(h [] (isLegalAttackSeq_nil σ)).1, fun r n hvalid ↦ ?_⟩
    have hstep := h (playPrefix r n) ((isLegalAttackSeq_playPrefix_iff σ r n).mpr hvalid)
    refine ⟨hstep.1, fun hrn ↦ ?_⟩
    simpa [playPrefix_succ] using hstep.2 (r n) hrn
  · rintro ⟨h0, hinf⟩ rs hrs
    rcases rs with _ | ⟨r₀, rs'⟩
    · refine ⟨h0, fun r hr ↦ ?_⟩
      have hstep := hinf (fun _ ↦ r) 0 (fun j ↦ Fin.elim0 j)
      simpa [playPrefix_succ] using hstep.2 hr
    · let rs : List V := r₀ :: rs'
      let seq : ℕ → V := fun i ↦ if hi : i < rs.length then rs[i] else r₀
      have hpre : playPrefix seq rs.length = rs := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
        simp [getElem_playPrefix, seq, hj2]
      have hvalid : ∀ j : Fin rs.length, seq j ∉ σ (playPrefix seq j) := by
        rw [← isLegalAttackSeq_playPrefix_iff, hpre]
        exact hrs
      have hstep := hinf seq rs.length hvalid
      have hdom1 := hstep.1
      change σ (playPrefix seq rs.length) ∈ G.dominatingSetsOfCard k at hdom1
      rw [hpre] at hdom1
      refine ⟨hdom1, fun r hr ↦ ?_⟩
      let seq' : ℕ → V := fun i ↦ if hi : i < rs.length then rs[i] else r
      have hpre' : playPrefix seq' rs.length = rs := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
        simp [getElem_playPrefix, seq', hj2]
      have hpre'_succ : playPrefix seq' (rs.length + 1) = rs ++ [r] := by
        rw [playPrefix_succ, hpre']
        simp [seq']
      have hvalid' : ∀ j : Fin rs.length, seq' j ∉ σ (playPrefix seq' j) := by
        rw [← isLegalAttackSeq_playPrefix_iff, hpre']
        exact hrs
      have hstep' := hinf seq' rs.length hvalid'
      have hr' : seq' rs.length ∉ σ (playPrefix seq' rs.length) := by
        simpa [seq', hpre'] using hr
      have hm := hstep'.2 hr'
      have hseq' : seq' rs.length = r := by simp [seq']
      change G.IsEternalDomMove (σ rs) r (σ (rs ++ [r]))
      rwa [hpre', hpre'_succ, hseq'] at hm

private noncomputable def extendValidPlay (σ : List V → Finset V)
    (hopen : ∀ rs : List V, IsLegalAttackSeq σ rs → ∃ v : V, v ∉ σ rs)
    (rs : List V) (hrs : IsLegalAttackSeq σ rs) :
    ℕ → {l : List V // IsLegalAttackSeq σ l}
  | 0 => ⟨rs, hrs⟩
  | n + 1 =>
    let prev := extendValidPlay σ hopen rs hrs n
    ⟨prev.1 ++ [Classical.choose (hopen prev.1 prev.2)],
      prev.2.append_singleton (Classical.choose_spec (hopen prev.1 prev.2))⟩

private lemma extendValidPlay_length (σ : List V → Finset V)
    (hopen : ∀ rs : List V, IsLegalAttackSeq σ rs → ∃ v : V, v ∉ σ rs)
    (rs : List V) (hrs : IsLegalAttackSeq σ rs) (m : ℕ) :
    (extendValidPlay σ hopen rs hrs m).1.length = rs.length + m := by
  induction m with
  | zero => simp [extendValidPlay]
  | succ m ih => simp [extendValidPlay, ih, Nat.add_assoc]

private lemma extendValidPlay_getElem_lt (σ : List V → Finset V)
    (hopen : ∀ rs : List V, IsLegalAttackSeq σ rs → ∃ v : V, v ∉ σ rs)
    (rs : List V) (hrs : IsLegalAttackSeq σ rs) (m i : ℕ) (hi : i < rs.length) :
    (extendValidPlay σ hopen rs hrs m).1[i]'(by rw [extendValidPlay_length]; omega) = rs[i] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlen : i < (extendValidPlay σ hopen rs hrs m).1.length := by
      rw [extendValidPlay_length]; omega
    simp only [extendValidPlay]
    rw [List.getElem_append_left hlen, ih]

private lemma extendValidPlay_getElem_add (σ : List V → Finset V)
    (hopen : ∀ rs : List V, IsLegalAttackSeq σ rs → ∃ v : V, v ∉ σ rs)
    (rs : List V) (hrs : IsLegalAttackSeq σ rs) (m k : ℕ) (hkm : k < m) :
    (extendValidPlay σ hopen rs hrs m).1[rs.length + k]'(by
        rw [extendValidPlay_length]; omega) =
      Classical.choose (hopen (extendValidPlay σ hopen rs hrs k).1
        (extendValidPlay σ hopen rs hrs k).2) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkm) with hlt | rfl
    · have hlen : rs.length + k < (extendValidPlay σ hopen rs hrs m).1.length := by
        rw [extendValidPlay_length]; omega
      simp only [extendValidPlay]
      rw [List.getElem_append_left hlen, ih hlt]
    · have hlen := extendValidPlay_length σ hopen rs hrs k
      simp [extendValidPlay, hlen]

/-- When every valid prefix leaves at least one unoccupied vertex (for example whenever `k < |V|`
and guard sets have size at most `k`), winning on all valid finite prefixes is equivalent to winning
on every full infinite valid sequence `r : ℕ → V` with `∀ n, r n ∉ σ (playPrefix r n)`. -/
theorem isWinningEternalDomStrategy_iff_forall_infinite_play [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (σ : List V → Finset V)
    (hopen : ∀ rs : List V, IsLegalAttackSeq σ rs → ∃ v : V, v ∉ σ rs) :
    G.IsWinningEternalDomStrategy k σ ↔
      ∀ r : ℕ → V, (∀ n : ℕ, r n ∉ σ (playPrefix r n)) →
        ∀ n : ℕ, σ (playPrefix r n) ∈ G.dominatingSetsOfCard k ∧
          G.IsEternalDomMove (σ (playPrefix r n)) (r n) (σ (playPrefix r (n + 1))) := by
  constructor
  · intro h r hvalid n
    have hinf := (isWinningEternalDomStrategy_iff_infinite G k σ).mp h
    have hstep := hinf.2 r n fun j ↦ hvalid j.1
    exact ⟨hstep.1, hstep.2 (hvalid n)⟩
  · intro h rs hrs
    have extend_spec : ∀ (l : List V) (hl : IsLegalAttackSeq σ l),
        ∃ r : ℕ → V, (∀ n : ℕ, r n ∉ σ (playPrefix r n)) ∧ playPrefix r l.length = l := by
      intro l hl
      let f := extendValidPlay σ hopen l hl
      let r : ℕ → V := fun n ↦
        if hn : n < l.length then l[n]
        else Classical.choose (hopen (f (n - l.length)).1 (f (n - l.length)).2)
      have hplay_le : ∀ n : ℕ, n ≤ l.length → playPrefix r n = l.take n := by
        intro n hn
        refine List.ext_getElem (by simp [hn]) fun i hi1 hi2 ↦ ?_
        have hi_len : i < l.length := by simp at hi1; omega
        simp [getElem_playPrefix, r, hi_len]
      have hplay_ge : ∀ m : ℕ, playPrefix r (l.length + m) = (f m).1 := by
        intro m
        refine List.ext_getElem (by simp [extendValidPlay_length, f]) fun i hi1 hi2 ↦ ?_
        rw [getElem_playPrefix r (l.length + m) i hi1]
        by_cases hi : i < l.length
        · simp only [r, hi, ↓reduceDIte]
          exact (extendValidPlay_getElem_lt σ hopen l hl m i hi).symm
        · have hi_ge : l.length ≤ i := Nat.le_of_not_lt hi
          have hsub : i - l.length < m := by simp at hi1; omega
          have heq : l.length + (i - l.length) = i := Nat.add_sub_of_le hi_ge
          simp only [r, hi, ↓reduceDIte]
          have hg := extendValidPlay_getElem_add σ hopen l hl m (i - l.length) hsub
          simpa [f, heq] using hg.symm
      refine ⟨r, fun n ↦ ?_, by simpa [f, extendValidPlay] using hplay_ge 0⟩
      by_cases hn : n < l.length
      · have hget : r n = l[n] := by simp only [r, hn, ↓reduceDIte]
        rw [hget, hplay_le n hn.le]
        exact hl ⟨n, hn⟩
      · have hn_ge : l.length ≤ n := Nat.le_of_not_lt hn
        have heq : l.length + (n - l.length) = n := Nat.add_sub_of_le hn_ge
        have hget : r n = Classical.choose (hopen (f (n - l.length)).1 (f (n - l.length)).2) := by
          simp only [r, hn, ↓reduceDIte]
        have hpre_n : playPrefix r n = (f (n - l.length)).1 :=
          calc
            playPrefix r n = playPrefix r (l.length + (n - l.length)) := by rw [heq]
            _ = (f (n - l.length)).1 := hplay_ge (n - l.length)
        rw [hget, hpre_n]
        exact Classical.choose_spec (hopen (f (n - l.length)).1 (f (n - l.length)).2)
    obtain ⟨rseq, hrseq_valid, hrseq_pre⟩ := extend_spec rs hrs
    have hdom := (h rseq hrseq_valid rs.length).1
    rw [hrseq_pre] at hdom
    refine ⟨hdom, fun v hv ↦ ?_⟩
    obtain ⟨rseq', hrseq'_valid, hrseq'_pre⟩ := extend_spec (rs ++ [v]) (hrs.append_singleton hv)
    have hmove := (h rseq' hrseq'_valid rs.length).2
    have hpre_take : playPrefix rseq' rs.length = rs := by
      have hlen : rs.length ≤ (rs ++ [v]).length := by simp
      rw [← take_playPrefix rseq' (rs ++ [v]).length rs.length hlen, hrseq'_pre]
      exact List.take_left
    have hrn_eq : rseq' rs.length = v := by
      have hlen : rs.length < (playPrefix rseq' (rs ++ [v]).length).length := by
        rw [hrseq'_pre]; simp
      have h1 := getElem_playPrefix rseq' (rs ++ [v]).length rs.length hlen
      simp only [hrseq'_pre, List.getElem_append_right (le_refl rs.length), Nat.sub_self,
        List.getElem_singleton] at h1
      exact h1.symm
    have hsucc_eq : playPrefix rseq' (rs.length + 1) = rs ++ [v] := by
      rw [playPrefix_succ, hpre_take, hrn_eq]
    rwa [hpre_take, hrn_eq, hsucc_eq] at hmove

/-- Fundamental equivalence between history-dependent winning strategies starting at `D₁` and
eternal dominating families containing `D₁`. -/
theorem exists_isWinningEternalDomStrategy_iff_exists_isEternalDominatingFamily [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (D₁ : Finset V) :
    (∃ σ, σ [] = D₁ ∧ G.IsWinningEternalDomStrategy k σ) ↔
      ∃ ℱ, D₁ ∈ ℱ ∧ G.IsEternalDominatingFamily k ℱ := by
  constructor
  · rintro ⟨σ, h0, hσ⟩
    refine ⟨{D | ∃ rs : List V, IsLegalAttackSeq σ rs ∧ σ rs = D},
      ⟨[], isLegalAttackSeq_nil σ, h0⟩, ⟨D₁, [], isLegalAttackSeq_nil σ, h0⟩, ?_, ?_⟩
    · rintro D ⟨rs, hrs, rfl⟩
      exact (hσ rs hrs).1
    · rintro D ⟨rs, hrs, rfl⟩ r hr
      exact ⟨σ (rs ++ [r]), (hσ rs hrs).2 r hr, rs ++ [r], hrs.append_singleton hr, rfl⟩
  · rintro ⟨ℱ, hD₁, hℱ⟩
    classical
    let step : Finset V → V → Finset V := fun D r ↦
      if h : D ∈ ℱ ∧ r ∉ D then Classical.choose (hℱ.exists_move h.1 h.2) else D
    let σ : List V → Finset V := fun rs ↦ rs.foldl step D₁
    have hmem : ∀ rs : List V, σ rs ∈ ℱ := fun rs ↦ by
      induction rs using List.reverseRecOn with
      | nil => simpa [σ] using hD₁
      | append_singleton rs r ih =>
        change (rs ++ [r]).foldl step D₁ ∈ ℱ
        rw [List.foldl_concat]
        change step (σ rs) r ∈ ℱ
        by_cases hr : r ∉ σ rs
        · simp only [step, ih, hr]
          exact (Classical.choose_spec (hℱ.exists_move ih hr)).2
        · simp only [step, hr, and_false, ↓reduceDIte]
          exact ih
    refine ⟨σ, rfl, fun rs _ ↦ ⟨hℱ.mem_dominatingSetsOfCard (hmem rs), fun r hr ↦ ?_⟩⟩
    change G.IsEternalDomMove (σ rs) r ((rs ++ [r]).foldl step D₁)
    rw [List.foldl_concat]
    change G.IsEternalDomMove (σ rs) r (step (σ rs) r)
    simp only [step, hmem rs, hr]
    exact (Classical.choose_spec (hℱ.exists_move (hmem rs) hr)).1

end EternalDomGame

/-! ### 4. Eternal Dominating Sets -/

section EternalDominatingSet

variable {V W : Type*}

/-- A finset `D` is an **eternal dominating set** of `G` if it belongs to some eternal dominating
family of cardinality `D.card` in `G`. -/
def IsEternalDominatingSet [Fintype V] (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∃ ℱ, D ∈ ℱ ∧ G.IsEternalDominatingFamily D.card ℱ

lemma isEternalDominatingSet_def [Fintype V] (G : SimpleGraph V) (D : Finset V) :
    G.IsEternalDominatingSet D = (∃ ℱ, D ∈ ℱ ∧ G.IsEternalDominatingFamily D.card ℱ) :=
  rfl

@[grind =]
lemma isEternalDominatingSet_iff [Fintype V] (G : SimpleGraph V) (D : Finset V) :
    G.IsEternalDominatingSet D ↔ ∃ ℱ, D ∈ ℱ ∧ G.IsEternalDominatingFamily D.card ℱ :=
  Iff.rfl

/-- A finset `D` is an eternal dominating set iff the defender has a winning strategy starting at
`D`. -/
theorem isEternalDominatingSet_iff_exists_isWinningEternalDomStrategy [Fintype V]
    (G : SimpleGraph V) (D : Finset V) :
    G.IsEternalDominatingSet D ↔ ∃ σ, σ [] = D ∧ G.IsWinningEternalDomStrategy D.card σ :=
  (exists_isWinningEternalDomStrategy_iff_exists_isEternalDominatingFamily G D.card D).symm

lemma IsEternalDominatingSet.isDominatingSet [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsEternalDominatingSet D) : G.IsDominatingSet (D : Set V) :=
  let ⟨_, hmem, hℱ⟩ := hD
  hℱ.isDominatingSet hmem

/-- `Finset.univ` is always an eternal dominating set of `G`. -/
@[simp]
lemma univ_isEternalDominatingSet [Fintype V] (G : SimpleGraph V) :
    G.IsEternalDominatingSet Finset.univ := by
  refine ⟨{Finset.univ}, Set.mem_singleton _, Set.singleton_nonempty _, fun D hD ↦ ?_,
    fun D hD r hr ↦ ?_⟩
  · subst hD
    exact (G.mem_dominatingSetsOfCard _ _).mpr ⟨by simp, rfl⟩
  · subst hD
    exact absurd (Finset.mem_univ r) hr

/-- The empty finset is an eternal dominating set of `G` if and only if `V` is empty. -/
@[simp]
lemma empty_isEternalDominatingSet_iff [Fintype V] (G : SimpleGraph V) :
    G.IsEternalDominatingSet ∅ ↔ IsEmpty V := by
  refine ⟨fun h ↦ (G.isDominatingSet_empty_iff).mp (by simpa using h.isDominatingSet),
    fun hV ↦ ⟨{∅}, Set.mem_singleton _, Set.singleton_nonempty _, fun D hD ↦ ?_,
      fun D _ r ↦ isEmptyElim r⟩⟩
  subst hD
  exact (G.mem_dominatingSetsOfCard _ _).mpr ⟨by simp [hV], rfl⟩

lemma IsEternalDominatingSet.of_le [Fintype V] {G H : SimpleGraph V} {D : Finset V}
    (hD : G.IsEternalDominatingSet D) (hGH : G ≤ H) : H.IsEternalDominatingSet D :=
  let ⟨ℱ, hmem, hℱ⟩ := hD
  ⟨ℱ, hmem, hℱ.of_le hGH⟩

lemma Iso.isEternalDominatingSet_image_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (D : Finset V) :
    H.IsEternalDominatingSet (D.map e.toEquiv.toEmbedding) ↔ G.IsEternalDominatingSet D := by
  let f : Finset V → Finset W := fun S ↦ S.map e.toEquiv.toEmbedding
  have hcard : (f D).card = D.card := Finset.card_map _
  constructor
  · rintro ⟨ℱ, hmem, hℱ⟩
    rw [hcard] at hℱ
    let g : Finset W → Finset V := fun T ↦ T.map e.symm.toEquiv.toEmbedding
    have hmem' : D ∈ g '' ℱ := ⟨f D, hmem, by
      dsimp [g, f]
      rw [Finset.map_map]
      ext x
      simp⟩
    exact ⟨g '' ℱ, hmem', (e.symm.isEternalDominatingFamily_image_iff D.card ℱ).mpr hℱ⟩
  · rintro ⟨ℱ, hmem, hℱ⟩
    rw [isEternalDominatingSet_iff, hcard]
    exact ⟨f '' ℱ, ⟨D, hmem, rfl⟩, (e.isEternalDominatingFamily_image_iff D.card ℱ).mpr hℱ⟩

end EternalDominatingSet

/-! ### 5. Eternal Domination Number -/

section EternalDominationNumber

variable {V W : Type*}

/-- The **eternal domination number** $\gamma^\infty(G)$ of a finite simple graph `G`: the minimum
cardinality of an eternal dominating set in `G`. Because `Finset.univ` is always eternally
dominating, the infimum is taken over a nonempty set of natural numbers. -/
noncomputable def eternalDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, D.card = k ∧ G.IsEternalDominatingSet D}

lemma eternalDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.eternalDominationNumber =
      sInf {k | ∃ D : Finset V, D.card = k ∧ G.IsEternalDominatingSet D} :=
  rfl

/-- Every finite graph admits an eternal dominating set of cardinality `G.eternalDominationNumber`.
-/
theorem exists_isEternalDominatingSet_card_eq_eternalDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ D : Finset V, D.card = G.eternalDominationNumber ∧ G.IsEternalDominatingSet D := by
  rw [eternalDominationNumber_def]
  exact Nat.sInf_mem (s := {k | ∃ D : Finset V, D.card = k ∧ G.IsEternalDominatingSet D})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, G.univ_isEternalDominatingSet⟩

lemma eternalDominationNumber_le_of_isEternalDominatingSet [Fintype V] {G : SimpleGraph V}
    {D : Finset V} (hD : G.IsEternalDominatingSet D) : G.eternalDominationNumber ≤ D.card := by
  rw [eternalDominationNumber_def]
  exact Nat.sInf_le ⟨D, rfl, hD⟩

lemma eternalDominationNumber_le_of_isEternalDominatingFamily [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {ℱ : Set (Finset V)} (hℱ : G.IsEternalDominatingFamily k ℱ) :
    G.eternalDominationNumber ≤ k := by
  obtain ⟨D, hD⟩ := hℱ.nonempty
  have hcard : D.card = k := hℱ.card_eq hD
  exact (G.eternalDominationNumber_le_of_isEternalDominatingSet ⟨ℱ, hD, hcard ▸ hℱ⟩).trans_eq hcard

lemma eternalDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.eternalDominationNumber ≤ Fintype.card V :=
  (G.eternalDominationNumber_le_of_isEternalDominatingSet
    G.univ_isEternalDominatingSet).trans_eq Finset.card_univ

lemma one_le_eternalDominationNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.eternalDominationNumber := by
  obtain ⟨D, hcard, hD⟩ := G.exists_isEternalDominatingSet_card_eq_eternalDominationNumber
  rw [← hcard]
  exact Nat.pos_of_ne_zero fun hc ↦ by
    rw [Finset.card_eq_zero.mp hc, empty_isEternalDominatingSet_iff] at hD
    exact not_isEmpty_of_nonempty V hD

@[simp]
lemma eternalDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.eternalDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.eternalDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

@[grind =]
lemma eternalDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.eternalDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_eternalDominationNumber_of_nonempty; omega,
    fun _ ↦ G.eternalDominationNumber_of_isEmpty⟩

/-- Graph isomorphisms preserve the eternal domination number. -/
theorem Iso.eternalDominationNumber_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.eternalDominationNumber = H.eternalDominationNumber := by
  rw [eternalDominationNumber_def, eternalDominationNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨D, hc, hD⟩ ↦ ⟨D.map e.toEquiv.toEmbedding, by simpa using hc,
    (e.isEternalDominatingSet_image_iff D).mpr hD⟩,
    fun ⟨T, hc, hT⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, by simpa using hc,
      (e.symm.isEternalDominatingSet_image_iff T).mpr hT⟩⟩

/-- Adding edges cannot increase the eternal domination number: if `G ≤ H` on `V`, then
`H.eternalDominationNumber ≤ G.eternalDominationNumber`. -/
theorem eternalDominationNumber_anti_of_le [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    H.eternalDominationNumber ≤ G.eternalDominationNumber := by
  obtain ⟨D, hcard, hD⟩ := G.exists_isEternalDominatingSet_card_eq_eternalDominationNumber
  rw [← hcard]
  exact H.eternalDominationNumber_le_of_isEternalDominatingSet (hD.of_le hGH)

end EternalDominationNumber

/-! ### 6. Universal Sandwich Bounds (`γ ≤ α ≤ γ^∞ ≤ θ`) -/

section SandwichBounds

variable {V : Type*}

/-- Every finite graph satisfies $\gamma(G) \le \alpha(G)$, witnessed by any maximum independent
set (which is maximal and therefore dominating). -/
theorem dominationNumber_le_indepNum [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.indepNum := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hdom : G.IsDominatingSet (I : Set V) := by
    rw [isDominatingSet_iff]
    intro u
    refine or_iff_not_imp_left.mpr fun hu ↦ ?_
    by_contra hno
    push Not at hno
    have hind : G.IsIndepSet ((insert u I : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | haI <;> rcases hb with rfl | hbI
      · exact absurd rfl hab
      · exact hno b hbI
      · exact fun hadj ↦ hno a haI hadj.symm
      · exact hI.isIndepSet haI hbI hab
    have hle := hind.card_le_indepNum
    rw [Finset.card_insert_of_notMem (by simpa using hu), hI.card_eq] at hle
    omega
  exact (G.dominationNumber_le_of_isDominatingSet hdom).trans_eq hI.card_eq

/-- Every finite graph satisfies $\alpha(G) \le \gamma^\infty(G)$: attacking unoccupied vertices of
a maximum independent set `I` increases `|D ∩ I|` by `1` per move until `I ⊆ D`. -/
theorem indepNum_le_eternalDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ G.eternalDominationNumber := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨D₀, hD₀_card, hD₀_ed⟩ := G.exists_isEternalDominatingSet_card_eq_eternalDominationNumber
  obtain ⟨ℱ, hD₀_mem, hℱ⟩ := hD₀_ed
  rw [hD₀_card] at hℱ
  have haux : ∀ m : ℕ, ∀ D ∈ ℱ, I.card - (D.filter (· ∈ (I : Set V))).card = m →
      I.card ≤ G.eternalDominationNumber := by
    intro m
    induction m with
    | zero =>
      intro D hD hm
      have hle1 : I.card ≤ (D.filter (· ∈ (I : Set V))).card := Nat.sub_eq_zero_iff_le.mp hm
      have hle2 : (D.filter (· ∈ (I : Set V))).card ≤ D.card := Finset.card_filter_le _ _
      exact (hle1.trans hle2).trans_eq (hℱ.card_eq hD)
    | succ m ih =>
      intro D hD hm
      have hlt : (D.filter (· ∈ (I : Set V))).card < I.card := by omega
      have hnot_sub : ¬ I ⊆ D.filter (· ∈ (I : Set V)) :=
        fun hsub ↦ (Finset.card_le_card hsub).not_gt hlt
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨r, hrI, hr_not_filt⟩ := hnot_sub
      have hrD : r ∉ D := fun hrD ↦ hr_not_filt (Finset.mem_filter.mpr ⟨hrD, hrI⟩)
      obtain ⟨D', hmove, hD'⟩ := hℱ.exists_move hD hrD
      have hstep := hmove.isIndepSet_inter_card_eq_add_one hI.isIndepSet hrI
      exact ih D' hD' (by omega)
  rw [← hI.card_eq]
  exact haux (I.card - (D₀.filter (· ∈ (I : Set V))).card) D₀ hD₀_mem rfl

/-- Any partition of `V` into `k` cliques yields an eternal dominating family of size at most `k`
by keeping one guard on each nonempty clique, hence `G.eternalDominationNumber ≤ k`. -/
theorem IsCliquePartition.eternalDominationNumber_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {P : Fin k → Set V} (hP : PaperLib.SimpleGraph.IsCliquePartition G P) :
    G.eternalDominationNumber ≤ k := by
  classical
  let Idx := {i : Fin k // (P i).Nonempty}
  let guardSet (f : Idx → V) : Finset V := Finset.univ.image f
  have hP_prop := (PaperLib.SimpleGraph.isCliquePartition_iff G P).mp hP
  have inj_of_mem : ∀ {f : Idx → V}, (∀ i : Idx, f i ∈ P i.1) → Function.Injective f := by
    intro f hf i j hij
    by_contra hne
    have hne1 : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
    have hdisj := hP_prop.2.1 i.1 j.1 hne1
    exact Set.disjoint_left.mp hdisj (hf i) (hij ▸ hf j)
  let ℱ : Set (Finset V) := {D | ∃ f : Idx → V, (∀ i : Idx, f i ∈ P i.1) ∧ guardSet f = D}
  have hℱ_ne : ℱ.Nonempty := by
    choose f₀ hf₀ using fun i : Idx ↦ i.2
    exact ⟨guardSet f₀, f₀, hf₀, rfl⟩
  have hℱ : G.IsEternalDominatingFamily (Fintype.card Idx) ℱ := by
    refine ⟨hℱ_ne, ?_, ?_⟩
    · rintro D ⟨f, hf, rfl⟩
      rw [G.mem_dominatingSetsOfCard]
      refine ⟨isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_, ?_⟩
      · have hu_mem : u ∈ ⋃ i : Fin k, P i := hP_prop.2.2 ▸ Set.mem_univ u
        obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu_mem
        let i' : Idx := ⟨i, u, hui⟩
        refine ⟨f i', Finset.mem_image_of_mem f (Finset.mem_univ i'), ?_⟩
        have hne : u ≠ f i' := fun h ↦ hu (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i'))
        exact hP_prop.1 i hui (hf i') hne
      · simpa [guardSet] using Finset.card_image_of_injective Finset.univ (inj_of_mem hf)
    · rintro D ⟨f, hf, rfl⟩ r hr
      have hr_mem : r ∈ ⋃ i : Fin k, P i := hP_prop.2.2 ▸ Set.mem_univ r
      obtain ⟨i₀, hrP⟩ := Set.mem_iUnion.mp hr_mem
      let i₀' : Idx := ⟨i₀, r, hrP⟩
      let f' : Idx → V := Function.update f i₀' r
      have hf' : ∀ i : Idx, f' i ∈ P i.1 := fun i ↦ by
        by_cases hi : i = i₀'
        · subst hi; simpa [f'] using hrP
        · simp [f', hi, hf i]
      have hne : f i₀' ≠ r := fun h ↦ hr (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i₀'))
      have hadj : G.Adj (f i₀') r := hP_prop.1 i₀ (hf i₀') hrP hne
      refine ⟨guardSet f', ⟨hr, f i₀', Finset.mem_image_of_mem f (Finset.mem_univ i₀'), hadj,
        fun x ↦ ?_⟩, f', hf', rfl⟩
      simp only [guardSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i = i₀'
        · subst hi; exact Or.inl (by simp [f'])
        · refine Or.inr ⟨⟨i, by simp [f', hi]⟩, fun h ↦ hi ?_⟩
          exact inj_of_mem hf (by simpa [f', hi] using h)
      · rintro (rfl | ⟨⟨i, rfl⟩, hne'⟩)
        · exact ⟨i₀', by simp [f']⟩
        · have hi : i ≠ i₀' := fun h ↦ hne' (by subst h; rfl)
          exact ⟨i, by simp [f', hi]⟩
  have hle_idx := G.eternalDominationNumber_le_of_isEternalDominatingFamily hℱ
  have hidx_le : Fintype.card Idx ≤ k := by
    simpa [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : Idx → Fin k) Subtype.val_injective
  exact hle_idx.trans hidx_le

/-- A `k`-clique-coverable finite graph has eternal domination number at most `k`. -/
theorem IsCliqueCoverable.eternalDominationNumber_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : PaperLib.SimpleGraph.IsCliqueCoverable G k) : G.eternalDominationNumber ≤ k := by
  obtain ⟨_, hP⟩ :=
    (PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_isCliquePartition G k).mp h
  exact IsCliquePartition.eternalDominationNumber_le hP

/-- Every finite graph satisfies $\gamma^\infty(G) \le \theta(G)$. -/
theorem eternalDominationNumber_le_cliqueCoverNumber [Fintype V] (G : SimpleGraph V) :
    G.eternalDominationNumber ≤ (PaperLib.SimpleGraph.cliqueCoverNumber G).toNat :=
  IsCliqueCoverable.eternalDominationNumber_le
    (PaperLib.SimpleGraph.isCliqueCoverable_toNat_cliqueCoverNumber G)

/-- Universal `ℕ∞` form of $\gamma^\infty(G) \le \theta(G)$ for finite graphs. -/
theorem coe_eternalDominationNumber_le_cliqueCoverNumber [Fintype V] (G : SimpleGraph V) :
    (G.eternalDominationNumber : ℕ∞) ≤ PaperLib.SimpleGraph.cliqueCoverNumber G :=
  calc
    (G.eternalDominationNumber : ℕ∞)
      ≤ ((PaperLib.SimpleGraph.cliqueCoverNumber G).toNat : ℕ∞) :=
        Nat.cast_le.mpr G.eternalDominationNumber_le_cliqueCoverNumber
    _ = PaperLib.SimpleGraph.cliqueCoverNumber G :=
        ENat.natCast_toNat (PaperLib.SimpleGraph.cliqueCoverNumber_ne_top_of_finite G)

/-- The universal sandwich inequalities $\gamma(G) \le \alpha(G) \le \gamma^\infty(G) \le \theta(G)$
for every finite simple graph `G`. -/
theorem eternalDominationNumber_bounds [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.indepNum ∧
      G.indepNum ≤ G.eternalDominationNumber ∧
      G.eternalDominationNumber ≤ (PaperLib.SimpleGraph.cliqueCoverNumber G).toNat :=
  ⟨G.dominationNumber_le_indepNum,
    G.indepNum_le_eternalDominationNumber,
    G.eternalDominationNumber_le_cliqueCoverNumber⟩

end SandwichBounds

/-! ### 7. Concrete Witnesses and Separation Benchmarks -/

section Witnesses

variable {V : Type*}

/-- On any nonempty finite vertex type, the complete graph has eternal domination number `1`. -/
theorem eternalDominationNumber_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).eternalDominationNumber = 1 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_eternalDominationNumber_of_nonempty
  have hcl : PaperLib.SimpleGraph.IsCliqueCoverable (⊤ : SimpleGraph V) 1 := by
    rw [PaperLib.SimpleGraph.isCliqueCoverable_iff, compl_top]
    exact ⟨Coloring.mk (fun _ ↦ 0) fun hadj ↦ False.elim hadj⟩
  exact IsCliqueCoverable.eternalDominationNumber_le hcl

/-- On any finite vertex type, the edgeless graph has eternal domination number `|V|`. -/
theorem eternalDominationNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).eternalDominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).eternalDominationNumber_le_card ?_
  have hind : (⊥ : SimpleGraph V).IsIndepSet ((Finset.univ : Finset V) : Set V) := by
    simp [IsIndepSet, Set.Pairwise]
  exact (Finset.card_univ (α := V) ▸ hind.card_le_indepNum).trans
    (⊥ : SimpleGraph V).indepNum_le_eternalDominationNumber

/-- The 4-cycle $C_4$ has eternal domination number `2`. -/
theorem eternalDominationNumber_cycleGraph_four :
    (cycleGraph 4).eternalDominationNumber = 2 := by
  have hind : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | decide
  have hlow : 2 ≤ (cycleGraph 4).eternalDominationNumber := by
    have hcard : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    exact hcard ▸ hind.card_le_indepNum.trans (cycleGraph 4).indepNum_le_eternalDominationNumber
  have hpart :
      PaperLib.SimpleGraph.IsCliquePartition (cycleGraph 4)
        (fun i : Fin 2 ↦ if i = 0 then {0, 1} else {2, 3}) := by
    rw [PaperLib.SimpleGraph.isCliquePartition_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i
      · intro a ha b hb hab
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | decide
      · intro a ha b hb hab
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | decide
    · fin_cases i <;> fin_cases j <;> simp_all [Set.disjoint_left]
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases x
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
  exact le_antisymm (IsCliquePartition.eternalDominationNumber_le hpart) hlow

private lemma dominationNumber_cycleGraph_five : (cycleGraph 5).dominationNumber = 2 := by
  have hdom2 : (cycleGraph 5).IsDominatingSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
    rw [isDominatingSet_iff]
    intro u
    fin_cases u
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, by decide⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨2, by simp, by decide⟩
    · exact Or.inr ⟨0, by simp, by decide⟩
  have hup : (cycleGraph 5).dominationNumber ≤ 2 :=
    ((cycleGraph 5).dominationNumber_le_of_isDominatingSet hdom2).trans_eq (by decide)
  obtain ⟨S, hS, hcard⟩ := (cycleGraph 5).exists_isDominatingSet_card_eq_dominationNumber
  have hlow : 2 ≤ S.card := by
    by_contra hlt
    have hle1 : S.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, isDominatingSet_empty_iff] at hS
      exact hS.false 0
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      have hnot : v + 2 ∉ (({v} : Finset (Fin 5)) : Set (Fin 5)) := by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff]
        fin_cases v <;> decide
      obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hS (v + 2)).resolve_left hnot
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      rw [hw] at hadj
      fin_cases v <;> exact absurd hadj (by decide)
  exact le_antisymm hup (hcard ▸ hlow)

private lemma indepNum_cycleGraph_five : (cycleGraph 5).indepNum = 2 := by
  have hind2 : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | decide
  have hlow : 2 ≤ (cycleGraph 5).indepNum := by
    simpa using hind2.card_le_indepNum
  obtain ⟨I, hI⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
  have hup : I.card ≤ 2 := by
    by_cases hne : I.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hadj1 : (cycleGraph 5).Adj a (a + 1) := TauCeti.cycleGraph_adj_add_one (by omega) a
      have hadj4 : (cycleGraph 5).Adj a (a + 4) := by fin_cases a <;> decide
      have hadj23 : (cycleGraph 5).Adj (a + 2) (a + 3) := by fin_cases a <;> decide
      have ha1 : a + 1 ∉ I := fun h ↦ hI.isIndepSet ha h (by fin_cases a <;> decide) hadj1
      have ha4 : a + 4 ∉ I := fun h ↦ hI.isIndepSet ha h (by fin_cases a <;> decide) hadj4
      by_cases ha2 : a + 2 ∈ I
      · have ha3 : a + 3 ∉ I :=
          fun h ↦ hI.isIndepSet ha2 h (by fin_cases a <;> decide) hadj23
        have hsub : I ⊆ {a, a + 2} := fun x hx ↦ by
          have : x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3 ∨ x = a + 4 := by
            fin_cases a <;> fin_cases x <;> decide
          rcases this with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hx ha1
          · simp
          · exact absurd hx ha3
          · exact absurd hx ha4
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      · have hsub : I ⊆ {a, a + 3} := fun x hx ↦ by
          have : x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3 ∨ x = a + 4 := by
            fin_cases a <;> fin_cases x <;> decide
          rcases this with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hx ha1
          · exact absurd hx ha2
          · simp
          · exact absurd hx ha4
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  exact le_antisymm (hI.card_eq ▸ hup) hlow

private lemma card_le_two_of_isClique_cycleGraph_five {S : Set (Fin 5)} [Fintype S]
    (hS : (cycleGraph 5).IsClique S) : Fintype.card S ≤ 2 := by
  classical
  let T : Finset (Fin 5) := S.toFinset
  have hT : (cycleGraph 5).IsClique (T : Set (Fin 5)) := by simpa [T] using hS
  have hcard : Fintype.card S = T.card := by rw [← Set.toFinset_card S]
  rw [hcard]
  by_cases hne : T.Nonempty
  · obtain ⟨a, ha⟩ := hne
    have hsub : T ⊆ {a - 1, a, a + 1} := fun x hx ↦ by
      by_cases hxa : x = a
      · simp [hxa]
      · have hadj : (cycleGraph 5).Adj a x := hT ha hx (Ne.symm hxa)
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hax
        · simp
        · simp [show x = a - 1 from eq_sub_of_add_eq hax.symm]
    have hnot_both : ¬ (a - 1 ∈ T ∧ a + 1 ∈ T) := fun ⟨h1, h2⟩ ↦ by
      have hadj : (cycleGraph 5).Adj (a - 1) (a + 1) :=
        hT h1 h2 (by fin_cases a <;> decide)
      fin_cases a <;> exact absurd hadj (by decide)
    by_cases h1 : a - 1 ∈ T
    · have h2 : a + 1 ∉ T := fun h ↦ hnot_both ⟨h1, h⟩
      have hsub' : T ⊆ {a - 1, a} := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx2
        · simp
        · rcases Finset.mem_insert.mp hx2 with rfl | hx1
          · simp
          · rw [Finset.mem_singleton] at hx1
            exact absurd (hx1 ▸ hx) h2
      exact (Finset.card_le_card hsub').trans Finset.card_le_two
    · have hsub' : T ⊆ {a, a + 1} := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx2
        · exact absurd hx h1
        · simpa using hx2
      exact (Finset.card_le_card hsub').trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- The 5-cycle $C_5$ has clique cover number `3`. -/
theorem cliqueCoverNumber_cycleGraph_five :
    PaperLib.SimpleGraph.cliqueCoverNumber (cycleGraph 5) = 3 := by
  have hpart : PaperLib.SimpleGraph.IsCliquePartition (cycleGraph 5)
      (fun i : Fin 3 ↦ if i = 0 then {0, 1} else if i = 1 then {2, 3} else {4}) := by
    rw [PaperLib.SimpleGraph.isCliquePartition_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i
      · intro a ha b hb hab
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | decide
      · intro a ha b hb hab
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | decide
      · simp
    · fin_cases i <;> fin_cases j <;> simp_all [Set.disjoint_left]
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases x
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
  have hup : PaperLib.SimpleGraph.cliqueCoverNumber (cycleGraph 5) ≤ 3 := by
    change PaperLib.SimpleGraph.cliqueCoverNumber (cycleGraph 5) ≤ ((3 : ℕ) : ℕ∞)
    rw [PaperLib.SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable,
      PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_isCliquePartition]
    exact ⟨_, hpart⟩
  have hnot2 : ¬ PaperLib.SimpleGraph.IsCliqueCoverable (cycleGraph 5) 2 := by
    rw [PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_isCliquePartition]
    rintro ⟨P, hP⟩
    classical
    have hP_prop := (PaperLib.SimpleGraph.isCliquePartition_iff (cycleGraph 5) P).mp hP
    have hcard_le : ∀ i : Fin 2, (P i).toFinset.card ≤ 2 := fun i ↦ by
      have h := card_le_two_of_isClique_cycleGraph_five (hP_prop.1 i)
      simpa [Set.toFinset_card] using h
    have huniv : Finset.univ ⊆ (P 0).toFinset ∪ (P 1).toFinset := fun x _ ↦ by
      have hx : x ∈ ⋃ i : Fin 2, P i := hP_prop.2.2 ▸ Set.mem_univ x
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      fin_cases i
      · exact Finset.mem_union_left _ (Set.mem_toFinset.mpr hi)
      · exact Finset.mem_union_right _ (Set.mem_toFinset.mpr hi)
    have h5 := (Finset.card_le_card huniv).trans (Finset.card_union_le _ _)
    have hc0 := hcard_le 0
    have hc1 := hcard_le 1
    simp only [Finset.card_univ, Fintype.card_fin] at h5
    omega
  have hlow : (3 : ℕ∞) ≤ PaperLib.SimpleGraph.cliqueCoverNumber (cycleGraph 5) := by
    by_contra hlt
    have hle2 : PaperLib.SimpleGraph.cliqueCoverNumber (cycleGraph 5) ≤ 2 := by
      have : PaperLib.SimpleGraph.cliqueCoverNumber (cycleGraph 5) < (2 + 1 : ℕ) := by
        simpa using not_le.mp hlt
      exact Order.le_of_lt_succ this
    exact hnot2 (PaperLib.SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable.mp hle2)
  exact le_antisymm hup hlow

private lemma not_adj_of_isDominatingSet_card_two_cycleGraph_five {D : Finset (Fin 5)}
    (hdom : (cycleGraph 5).IsDominatingSet (D : Set (Fin 5))) (hcard : D.card = 2)
    {u v : Fin 5} (hu : u ∈ D) (hv : v ∈ D) : ¬ (cycleGraph 5).Adj u v := by
  intro hadj
  have hne : u ≠ v := (cycleGraph 5).ne_of_adj hadj
  have hsub : {u, v} ⊆ D := Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
  have hD_eq : D = {u, v} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | huv
  · have hnot : u + 3 ∉ (D : Set (Fin 5)) := by
      rw [hD_eq]
      fin_cases u <;> simp
    obtain ⟨w, hw, hadjw⟩ := (isDominatingSet_iff.mp hdom (u + 3)).resolve_left hnot
    rw [hD_eq] at hw
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    fin_cases u <;> rcases hw with rfl | rfl <;> exact absurd hadjw (by decide)
  · subst huv
    have hnot : v + 3 ∉ (D : Set (Fin 5)) := by
      rw [hD_eq]
      fin_cases v <;> simp
    obtain ⟨w, hw, hadjw⟩ := (isDominatingSet_iff.mp hdom (v + 3)).resolve_left hnot
    rw [hD_eq] at hw
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    fin_cases v <;> rcases hw with rfl | rfl <;> exact absurd hadjw (by decide)

/-- Negative witness on `cycleGraph 5`: no dominating set of cardinality `2` in `C_5` is eternal
dominating. -/
theorem not_isEternalDominatingSet_of_card_eq_two_cycleGraph_five :
    ∀ D : Finset (Fin 5), D.card = 2 → ¬ (cycleGraph 5).IsEternalDominatingSet D := by
  rintro D hcard ⟨ℱ, hD_mem, hℱ⟩
  rw [hcard] at hℱ
  have hdom : (cycleGraph 5).IsDominatingSet (D : Set (Fin 5)) := hℱ.isDominatingSet hD_mem
  obtain ⟨u, v, huv, hD_eq⟩ := Finset.card_eq_two.mp hcard
  have huD : u ∈ D := hD_eq ▸ Finset.mem_insert_self u {v}
  have hvD : v ∈ D := hD_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hnotadj := not_adj_of_isDominatingSet_card_two_cycleGraph_five hdom hcard huD hvD
  obtain ⟨x, hxD, hx2D, hD_pair⟩ : ∃ x : Fin 5, x ∈ D ∧ x + 2 ∈ D ∧ D = {x, x + 2} := by
    have hcases : ∀ a b : Fin 5, ¬ (cycleGraph 5).Adj a b → a ≠ b → b = a + 2 ∨ a = b + 2 := by
      decide
    rcases hcases u v hnotadj huv with rfl | rfl
    · exact ⟨u, huD, hvD, hD_eq⟩
    · exact ⟨v, hvD, huD, by rw [hD_eq, Finset.pair_comm]⟩
  have hr : x + 1 ∉ D := by
    rw [hD_pair]
    fin_cases x <;> simp
  obtain ⟨D', hmove, hD'_mem⟩ := hℱ.exists_move hD_mem hr
  have hD'_dom : (cycleGraph 5).IsDominatingSet (D' : Set (Fin 5)) := hℱ.isDominatingSet hD'_mem
  have hD'_card : D'.card = 2 := hℱ.card_eq hD'_mem
  rw [isEternalDomMove_iff_eq_insert_erase] at hmove
  obtain ⟨_, w, hwD, _, rfl⟩ := hmove
  have hw_cases : w = x ∨ w = x + 2 := by
    rw [hD_pair] at hwD
    simpa using hwD
  rcases hw_cases with hwx | hwx
  · rw [hwx] at hD'_dom hD'_card
    have hadj : (cycleGraph 5).Adj (x + 1) (x + 2) := by
      rw [show (x + 2 : Fin 5) = (x + 1) + 1 from by rw [add_assoc]; rfl]
      exact TauCeti.cycleGraph_adj_add_one (by decide) (x + 1)
    have h1 : x + 1 ∈ insert (x + 1) (D.erase x) := Finset.mem_insert_self _ _
    have h2 : x + 2 ∈ insert (x + 1) (D.erase x) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by fin_cases x <;> decide, hx2D⟩)
    exact not_adj_of_isDominatingSet_card_two_cycleGraph_five hD'_dom hD'_card h1 h2 hadj
  · rw [hwx] at hD'_dom hD'_card
    have hadj : (cycleGraph 5).Adj x (x + 1) :=
      TauCeti.cycleGraph_adj_add_one (by decide) x
    have h1 : x ∈ insert (x + 1) (D.erase (x + 2)) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by fin_cases x <;> decide, hxD⟩)
    have h2 : x + 1 ∈ insert (x + 1) (D.erase (x + 2)) := Finset.mem_insert_self _ _
    exact not_adj_of_isDominatingSet_card_two_cycleGraph_five hD'_dom hD'_card h1 h2 hadj

/-- The 5-cycle $C_5$ has eternal domination number `3`, strictly separating $\alpha(C_5) = 2$
from $\gamma^\infty(C_5) = 3$. -/
theorem eternalDominationNumber_cycleGraph_five :
    (cycleGraph 5).eternalDominationNumber = 3 := by
  have hup : (cycleGraph 5).eternalDominationNumber ≤ 3 := by
    have h := (cycleGraph 5).eternalDominationNumber_le_cliqueCoverNumber
    rw [cliqueCoverNumber_cycleGraph_five] at h
    exact h
  obtain ⟨D, hcard, hD⟩ :=
    (cycleGraph 5).exists_isEternalDominatingSet_card_eq_eternalDominationNumber
  have hlow : 3 ≤ D.card := by
    by_contra hlt
    have hle2 : D.card ≤ 2 := by omega
    rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
    · have hdom_le : (cycleGraph 5).dominationNumber ≤ D.card :=
        (cycleGraph 5).dominationNumber_le_of_isDominatingSet hD.isDominatingSet
      rw [dominationNumber_cycleGraph_five] at hdom_le
      omega
    · exact not_isEternalDominatingSet_of_card_eq_two_cycleGraph_five D h2 hD
  exact le_antisymm hup (hcard ▸ hlow)

/-- Combined $C_5$ separation witness: $\gamma(C_5) = 2$, $\alpha(C_5) = 2$,
$\gamma^\infty(C_5) = 3$, and $\theta(C_5) = 3$. -/
theorem eternalDomination_cycleGraph_five_separation :
    (cycleGraph 5).dominationNumber = 2 ∧
      (cycleGraph 5).indepNum = 2 ∧
      (cycleGraph 5).eternalDominationNumber = 3 ∧
      PaperLib.SimpleGraph.cliqueCoverNumber (cycleGraph 5) = 3 :=
  ⟨dominationNumber_cycleGraph_five, indepNum_cycleGraph_five,
    eternalDominationNumber_cycleGraph_five, cliqueCoverNumber_cycleGraph_five⟩

end Witnesses

end SimpleGraph
