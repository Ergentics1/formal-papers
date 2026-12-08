module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree

/-!
# Running Intersection Property, Clique-Union Graphs, and Chordality

This module formalizes clique-union graphs (`cliqueUnionGraph`) and the running intersection
property (`HasRunningIntersection`) for finite ordered families of vertex subsets, together with
clique containment, maximal-clique classification, tree-decomposition realization, and chordality:

1. **Clique-union graphs**: `cliqueUnionGraph sets` is the simple graph on `V` in which distinct
   vertices are adjacent iff they belong to a common set `sets i`, characterized as the least
   simple graph making every `sets i` a clique (`cliqueUnionGraph_le_iff`).
2. **Running intersection property**: `HasRunningIntersection sets` asserts that every subset
   `sets j` (`0 < j.val`) has its intersection with the union of preceding subsets contained in a
   single preceding subset `sets s` (`s < j`), equivalently pairwise containment
   `sets j ∩ sets i ⊆ sets s` for all `i < j`, and is preserved under prefix restriction
   (`HasRunningIntersection.castSucc`).
3. **Clique containment and maximal cliques**: under `HasRunningIntersection sets`, every nonempty
   clique of `cliqueUnionGraph sets` contained in `⋃ i, sets i` lies inside some `sets i`, and when
   `0 < k` and `⋃ i, sets i = Set.univ`, every inclusion-maximal clique equals some `sets i`.
4. **Tree decomposition and chordality**: every nonempty ordered family satisfying
   `HasRunningIntersection` yields a clique-bagged tree decomposition on `Fin k` of the induced
   subgraph on `⋃ i, sets i`, hence `cliqueUnionGraph sets` is unconditionally chordal on any
   vertex type `V` (`isChordal_cliqueUnionGraph_of_hasRunningIntersection`).
5. **Concrete witnesses**: positive witness on `Fin 4` recovering `diamondGraph` from
   `![{0, 1, 2}, {1, 2, 3}]` and negative sharpness witness recovering `cycleGraph 4` from
   `![{0, 1}, {1, 2}, {2, 3}, {3, 0}]`.

## Main declarations

- `SimpleGraph.cliqueUnionGraph`, `SimpleGraph.cliqueUnionGraph_def`,
  `SimpleGraph.cliqueUnionGraph_adj`, `SimpleGraph.isClique_of_cliqueUnionGraph`,
  `SimpleGraph.cliqueUnionGraph_le_iff`, `SimpleGraph.cliqueUnionGraph_fin_zero`
- `SimpleGraph.HasRunningIntersection`, `SimpleGraph.hasRunningIntersection_def`,
  `SimpleGraph.hasRunningIntersection_iff`, `SimpleGraph.hasRunningIntersection_iff_forall_inter`,
  `SimpleGraph.HasRunningIntersection.castSucc`
- `SimpleGraph.exists_subset_of_isClique_cliqueUnionGraph_of_hasRunningIntersection`,
  `SimpleGraph.exists_eq_of_maximal_isClique_cliqueUnionGraph_of_hasRunningIntersection`
- `SimpleGraph.exists_isTreeDecomposition_cliqueUnionGraph_of_hasRunningIntersection`,
  `SimpleGraph.isChordal_cliqueUnionGraph_of_hasRunningIntersection`
- `SimpleGraph.hasRunningIntersection_diamond_witness`,
  `SimpleGraph.not_hasRunningIntersection_cycleFour_witness`,
  `SimpleGraph.not_isChordal_cliqueUnionGraph_cycleFour_witness`
-/

@[expose] public section

namespace SimpleGraph

section CliqueUnionGraph

variable {V ι : Type*}

/-! ### Clique-union graphs -/

/-- The clique-union graph of a family of subsets `sets : ι → Set V`: distinct vertices `u ≠ v` are
adjacent if and only if they belong to a common member `sets i`. -/
def cliqueUnionGraph (sets : ι → Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i : ι, u ∈ sets i ∧ v ∈ sets i
  symm := ⟨fun _ _ ⟨hne, i, hu, hv⟩ ↦ ⟨hne.symm, i, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.cliqueUnionGraph`. -/
lemma cliqueUnionGraph_def (sets : ι → Set V) :
    cliqueUnionGraph sets =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ i : ι, u ∈ sets i ∧ v ∈ sets i
        symm := ⟨fun _ _ ⟨hne, i, hu, hv⟩ ↦ ⟨hne.symm, i, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.cliqueUnionGraph`. -/
@[simp, grind =]
theorem cliqueUnionGraph_adj {sets : ι → Set V} {u v : V} :
    (cliqueUnionGraph sets).Adj u v ↔ u ≠ v ∧ ∃ i : ι, u ∈ sets i ∧ v ∈ sets i :=
  Iff.rfl

/-- Every member `sets i` is a clique in `cliqueUnionGraph sets`. -/
theorem isClique_of_cliqueUnionGraph (sets : ι → Set V) (i : ι) :
    (cliqueUnionGraph sets).IsClique (sets i) :=
  fun _ hu _ hv hne ↦ ⟨hne, i, hu, hv⟩

/-- `cliqueUnionGraph sets` is the least simple graph on `V` in which every `sets i` is a clique. -/
theorem cliqueUnionGraph_le_iff {sets : ι → Set V} {G : SimpleGraph V} :
    cliqueUnionGraph sets ≤ G ↔ ∀ i : ι, G.IsClique (sets i) := by
  refine ⟨fun hle i u hu v hv hne ↦ hle ⟨hne, i, hu, hv⟩,
    fun h u v ⟨hne, i, hu, hv⟩ ↦ h i hu hv hne⟩

/-- The clique-union graph of an empty `Fin 0`-indexed family is the edgeless graph `⊥`. -/
@[simp]
theorem cliqueUnionGraph_fin_zero (sets : Fin 0 → Set V) : cliqueUnionGraph sets = ⊥ := by
  ext u v
  simp only [cliqueUnionGraph_adj, bot_adj, iff_false, not_and]
  rintro _ ⟨i, _⟩
  exact i.elim0

end CliqueUnionGraph

section RunningIntersection

variable {V : Type*}

/-! ### Running intersection property -/

/-- A finite ordered family `sets : Fin k → Set V` satisfies the *running intersection property* if
for every index `j` with `0 < j.val`, there exists an earlier index `s < j` such that
`sets j ∩ ⋃_{i < j} sets i ⊆ sets s`. -/
def HasRunningIntersection {k : ℕ} (sets : Fin k → Set V) : Prop :=
  ∀ j : Fin k, 0 < j.val →
    ∃ s : Fin k, s < j ∧ sets j ∩ (⋃ i : {i : Fin k // i < j}, sets i.val) ⊆ sets s

/-- Definitional expansion of `SimpleGraph.HasRunningIntersection`. -/
lemma hasRunningIntersection_def {k : ℕ} (sets : Fin k → Set V) :
    HasRunningIntersection sets =
      ∀ j : Fin k, 0 < j.val →
        ∃ s : Fin k, s < j ∧ sets j ∩ (⋃ i : {i : Fin k // i < j}, sets i.val) ⊆ sets s := rfl

/-- Logical characterization of `SimpleGraph.HasRunningIntersection`. -/
@[simp, grind =]
theorem hasRunningIntersection_iff {k : ℕ} {sets : Fin k → Set V} :
    HasRunningIntersection sets ↔
      ∀ j : Fin k, 0 < j.val →
        ∃ s : Fin k, s < j ∧ sets j ∩ (⋃ i : {i : Fin k // i < j}, sets i.val) ⊆ sets s :=
  Iff.rfl

/-- Pairwise-intersection characterization of `SimpleGraph.HasRunningIntersection`: for every
`j > 0`, there is an earlier index `s < j` with `sets j ∩ sets i ⊆ sets s` for all `i < j`. -/
theorem hasRunningIntersection_iff_forall_inter {k : ℕ} {sets : Fin k → Set V} :
    HasRunningIntersection sets ↔
      ∀ j : Fin k, 0 < j.val →
        ∃ s : Fin k, s < j ∧ ∀ i : Fin k, i < j → sets j ∩ sets i ⊆ sets s := by
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨s, hsj, hsub⟩ := h j hj
    exact ⟨s, hsj, fun i hij x ⟨hxj, hxi⟩ ↦ hsub ⟨hxj, Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hxi⟩⟩⟩
  · obtain ⟨s, hsj, hsub⟩ := h j hj
    refine ⟨s, hsj, fun x ⟨hxj, hxu⟩ ↦ ?_⟩
    obtain ⟨⟨i, hij⟩, hxi⟩ := Set.mem_iUnion.mp hxu
    exact hsub i hij ⟨hxj, hxi⟩

/-- The running intersection property is preserved when restricting to the prefix
`sets ∘ Fin.castSucc`. -/
theorem HasRunningIntersection.castSucc {k : ℕ} {sets : Fin (k + 1) → Set V}
    (h : HasRunningIntersection sets) : HasRunningIntersection (sets ∘ Fin.castSucc) := by
  rw [hasRunningIntersection_iff_forall_inter] at h ⊢
  intro j hj
  obtain ⟨s, hsj, hsub⟩ := h j.castSucc hj
  have hs_lt : s.val < k := lt_trans hsj j.isLt
  refine ⟨⟨s.val, hs_lt⟩, hsj, fun i hij ↦ ?_⟩
  exact hsub i.castSucc hij

/-! ### Clique containment and maximal cliques under running intersection -/

/-- Under the running intersection property, every nonempty clique `C` of `cliqueUnionGraph sets`
contained in `⋃ i, sets i` is contained in some single member `sets i`. -/
theorem exists_subset_of_isClique_cliqueUnionGraph_of_hasRunningIntersection {k : ℕ}
    {sets : Fin k → Set V} (h : HasRunningIntersection sets) {C : Set V}
    (hC : (cliqueUnionGraph sets).IsClique C) (hC_sub : C ⊆ ⋃ i, sets i) (hC_ne : C.Nonempty) :
    ∃ i : Fin k, C ⊆ sets i := by
  induction k with
  | zero =>
    obtain ⟨x, hx⟩ := hC_ne
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hC_sub hx)
    exact i.elim0
  | succ m ih =>
    by_cases hsub_last : C ⊆ sets (Fin.last m)
    · exact ⟨Fin.last m, hsub_last⟩
    · by_cases hm0 : m = 0
      · subst hm0
        refine ⟨0, fun x hx ↦ ?_⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hC_sub hx)
        rwa [Fin.eq_zero i] at hi
      · have hnot_all : ∃ x ∈ C, x ∉ sets (Fin.last m) := Set.not_subset.mp hsub_last
        obtain ⟨x₀, hx₀C, hx₀_not⟩ := hnot_all
        have hC_prev : C ⊆ ⋃ i : Fin m, sets i.castSucc := by
          intro v hvC
          by_cases hvx : v = x₀
          · subst hvx
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hC_sub hx₀C)
            refine i.lastCases (fun hlast ↦ (hx₀_not hlast).elim) (fun j hj ↦ ?_) hi
            exact Set.mem_iUnion.mpr ⟨j, hj⟩
          · obtain ⟨_, i, hvi, hx₀i⟩ := hC hvC hx₀C hvx
            refine i.lastCases (fun _ hlast ↦ (hx₀_not hlast).elim) (fun j hvj _ ↦ ?_) hvi hx₀i
            exact Set.mem_iUnion.mpr ⟨j, hvj⟩
        have hC_clique_prev : (cliqueUnionGraph (sets ∘ Fin.castSucc)).IsClique C := by
          intro u huC v hvC huv
          obtain ⟨_, i, hui, hvi⟩ := hC huC hvC huv
          refine i.lastCases ?_ (fun j huj hvj ↦ ⟨huv, j, huj, hvj⟩) hui hvi
          intro hul hvl
          obtain ⟨s, hslt, hsub_s⟩ :=
            (hasRunningIntersection_iff_forall_inter.mp h) (Fin.last m) (by simp; omega)
          have hsu : u ∈ sets s := by
            obtain ⟨ju, hju⟩ := Set.mem_iUnion.mp (hC_prev huC)
            exact hsub_s ju.castSucc ju.castSucc_lt_last ⟨hul, hju⟩
          have hsv : v ∈ sets s := by
            obtain ⟨jv, hjv⟩ := Set.mem_iUnion.mp (hC_prev hvC)
            exact hsub_s jv.castSucc jv.castSucc_lt_last ⟨hvl, hjv⟩
          have hs_lt : s.val < m := hslt
          exact ⟨huv, ⟨s.val, hs_lt⟩, hsu, hsv⟩
        obtain ⟨j, hj⟩ := ih h.castSucc hC_clique_prev hC_prev
        exact ⟨j.castSucc, hj⟩

/-- When `sets : Fin k → Set V` (`0 < k`) covers `V` and satisfies `HasRunningIntersection`, every
inclusion-maximal clique of `cliqueUnionGraph sets` equals some `sets i`. -/
theorem exists_eq_of_maximal_isClique_cliqueUnionGraph_of_hasRunningIntersection {k : ℕ}
    {sets : Fin k → Set V} (h : HasRunningIntersection sets) (hcov : (⋃ i, sets i) = Set.univ)
    (hk : 0 < k) {C : Set V} (hC : Maximal (cliqueUnionGraph sets).IsClique C) :
    ∃ i : Fin k, C = sets i := by
  by_cases hne : C.Nonempty
  · obtain ⟨i, hi⟩ := exists_subset_of_isClique_cliqueUnionGraph_of_hasRunningIntersection h hC.prop
      (hcov.symm ▸ Set.subset_univ C) hne
    exact ⟨i, Set.Subset.antisymm hi (hC.le_of_ge (isClique_of_cliqueUnionGraph sets i) hi)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨⟨0, hk⟩, Set.Subset.antisymm (hne ▸ Set.empty_subset _) fun v hv ↦ ?_⟩
    have hsub := hC.le_of_ge (isClique_singleton v) (hne ▸ Set.empty_subset {v})
    exact hne ▸ hsub (Set.mem_singleton v)

/-! ### Tree-decomposition realization and chordality -/

/-- Parent-pointer tree on `Fin (m + 1)` defined by a strictly decreasing parent map
`p : Fin (m + 1) → Fin (m + 1)` on nonzero indices. -/
private def cliqueParentTree {m : ℕ} (p : Fin (m + 1) → Fin (m + 1))
    (hp : ∀ j : Fin (m + 1), 0 < j.val → p j < j) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (0 < u.val ∧ p u = v) ∨ (0 < v.val ∧ p v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩
    · exact ne_of_lt (hp u hu) heq
    · exact ne_of_lt (hp u hu) heq⟩

private lemma isTree_cliqueParentTree {m : ℕ} (p : Fin (m + 1) → Fin (m + 1))
    (hp : ∀ j : Fin (m + 1), 0 < j.val → p j < j) : (cliqueParentTree p hp).IsTree := by
  have reach_zero : ∀ u : Fin (m + 1), (cliqueParentTree p hp).Reachable u 0 := by
    intro u
    obtain ⟨n, hn⟩ : ∃ n, u.val = n := ⟨u.val, rfl⟩
    induction n using Nat.strongRecOn generalizing u with
    | ind n ih =>
      by_cases h0 : n = 0
      · have hu0 : u = 0 := Fin.ext (hn.trans h0)
        exact hu0 ▸ .refl _
      · have hpos : 0 < u.val := by omega
        have hadj : (cliqueParentTree p hp).Adj u (p u) := Or.inl ⟨hpos, rfl⟩
        have hlt : (p u).val < n := hn ▸ hp u hpos
        exact hadj.reachable.trans (ih (p u).val hlt (p u) rfl)
  refine ⟨(connected_iff _).mpr ⟨fun u v ↦ (reach_zero u).trans (reach_zero v).symm, ⟨0⟩⟩,
    fun a c hc ↦ ?_⟩
  classical
  have hne_supp : c.support.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, hu_mem, hu_max⟩ := c.support.toFinset.exists_max_image Fin.val hne_supp
  have hu_supp : u ∈ c.support := List.mem_toFinset.mp hu_mem
  let cr := c.rotate u hu_supp
  have hcr : cr.IsCycle := hc.rotate hu_supp
  have hsupp_eq : ∀ w, w ∈ cr.support ↔ w ∈ c.support := fun w ↦
    Walk.mem_support_rotate_iff c u hu_supp
  have hsnd_mem : cr.snd ∈ c.support := (hsupp_eq _).mp (cr.getVert_mem_support 1)
  have hpen_mem : cr.penultimate ∈ c.support :=
    (hsupp_eq _).mp (cr.getVert_mem_support (cr.length - 1))
  have hsnd_le : cr.snd.val ≤ u.val := hu_max cr.snd (List.mem_toFinset.mpr hsnd_mem)
  have hpen_le : cr.penultimate.val ≤ u.val :=
    hu_max cr.penultimate (List.mem_toFinset.mpr hpen_mem)
  have eq_parent {w : Fin (m + 1)} (hadj : (cliqueParentTree p hp).Adj u w) (hw : w.val ≤ u.val) :
      w = p u := by
    rcases hadj with ⟨_, rfl⟩ | ⟨hwpos, rfl⟩
    · rfl
    · exact absurd (hp w hwpos) (not_lt.mpr hw)
  have hsnd_eq : cr.snd = p u := eq_parent (cr.adj_snd hcr.not_nil) hsnd_le
  have hpen_eq : cr.penultimate = p u := eq_parent (cr.adj_penultimate hcr.not_nil).symm hpen_le
  exact hcr.snd_ne_penultimate (hsnd_eq.trans hpen_eq.symm)

/-- Under the running intersection property, a nonempty covering family `sets : Fin (m + 1) → Set V`
admits a tree `T` on `Fin (m + 1)` making `(T, sets)` a tree decomposition of
`cliqueUnionGraph sets`. -/
theorem exists_isTreeDecomposition_cliqueUnionGraph_of_hasRunningIntersection {m : ℕ}
    {sets : Fin (m + 1) → Set V} (h : HasRunningIntersection sets)
    (hcov : (⋃ i, sets i) = Set.univ) :
    ∃ T : SimpleGraph (Fin (m + 1)), (cliqueUnionGraph sets).IsTreeDecomposition T sets := by
  classical
  have hpair := hasRunningIntersection_iff_forall_inter.mp h
  let p : Fin (m + 1) → Fin (m + 1) := fun j ↦
    if hj : 0 < j.val then Classical.choose (hpair j hj) else 0
  have hp_lt : ∀ j : Fin (m + 1), 0 < j.val → p j < j := fun j hj ↦ by
    simp only [p, hj, ↓reduceDIte]
    exact (Classical.choose_spec (hpair j hj)).1
  have hp_sub : ∀ j : Fin (m + 1), 0 < j.val →
      ∀ i : Fin (m + 1), i < j → sets j ∩ sets i ⊆ sets (p j) := fun j hj ↦ by
    simp only [p, hj, ↓reduceDIte]
    exact (Classical.choose_spec (hpair j hj)).2
  let T : SimpleGraph (Fin (m + 1)) := cliqueParentTree p hp_lt
  refine ⟨T, isTree_cliqueParentTree p hp_lt, hcov, fun _ _ ⟨_, i, hu, hv⟩ ↦ ⟨i, hu, hv⟩,
    fun v ↦ ?_⟩
  let S : Set (Fin (m + 1)) := {i : Fin (m + 1) | v ∈ sets i}
  have hreach_min : ∀ a b : Fin (m + 1), ∀ (ha : a ∈ S) (hb : b ∈ S),
      a ≤ b → (T.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb hab
    obtain ⟨n, hn⟩ : ∃ n, b.val = n := ⟨b.val, rfl⟩
    induction n using Nat.strongRecOn generalizing a b with
    | ind n ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact .refl _
      · have hbpos : 0 < b.val := lt_of_le_of_lt (Nat.zero_le a.val) hlt
        have hpb_mem : p b ∈ S := hp_sub b hbpos a hlt ⟨hb, ha⟩
        have hadj : (T.induce S).Adj ⟨p b, hpb_mem⟩ ⟨b, hb⟩ := Or.inr ⟨hbpos, rfl⟩
        have hpb_lt : (p b).val < n := hn ▸ hp_lt b hbpos
        have ha_lt : a.val < n := hn ▸ hlt
        rcases le_total a (p b) with hle | hge
        · exact (ih (p b).val hpb_lt a (p b) ha hpb_mem hle rfl).trans hadj.reachable
        · exact (ih a.val ha_lt (p b) a hpb_mem ha hge rfl).symm.trans hadj.reachable
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  rcases le_total a b with hab | hba
  · exact hreach_min a b ha hb hab
  · exact (hreach_min b a hb ha hba).symm

/-- **Running intersection implies chordality**: for any vertex type `V` and any finite ordered
family `sets : Fin k → Set V` satisfying `HasRunningIntersection sets`, the clique-union graph
`cliqueUnionGraph sets` is chordal. -/
theorem isChordal_cliqueUnionGraph_of_hasRunningIntersection {k : ℕ} {sets : Fin k → Set V}
    (h : HasRunningIntersection sets) : (cliqueUnionGraph sets).IsChordal := by
  classical
  cases k with
  | zero =>
    rw [cliqueUnionGraph_fin_zero]
    exact isChordal_bot
  | succ m =>
    let U : Set V := ⋃ i, sets i
    let setsU : Fin (m + 1) → Set U := fun i ↦ Subtype.val ⁻¹' sets i
    have hripU : HasRunningIntersection setsU := by
      rw [hasRunningIntersection_iff_forall_inter] at h ⊢
      intro j hj
      obtain ⟨s, hsj, hsub⟩ := h j hj
      exact ⟨s, hsj, fun i hij x ⟨hxj, hxi⟩ ↦ hsub i hij ⟨hxj, hxi⟩⟩
    have hcovU : (⋃ i, setsU i) = Set.univ := by
      ext ⟨x, hx⟩
      simpa [setsU, U] using hx
    obtain ⟨T, hTD⟩ :=
      exists_isTreeDecomposition_cliqueUnionGraph_of_hasRunningIntersection hripU hcovU
    have hchordal_setsU : (cliqueUnionGraph setsU).IsChordal :=
      hTD.isChordal_of_forall_isClique (isClique_of_cliqueUnionGraph setsU)
    have hind_eq : (cliqueUnionGraph sets).induce U = cliqueUnionGraph setsU := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp [setsU]
    have hchordal_ind : ((cliqueUnionGraph sets).induce U).IsChordal :=
      hind_eq ▸ hchordal_setsU
    intro u c hc hlen hcl
    have hsub : ∀ z ∈ c.support, z ∈ U := by
      intro z hz
      have hcr : (c.rotate z hz).IsCycle := hc.rotate hz
      obtain ⟨_, i, hzi, _⟩ := (c.rotate z hz).adj_snd hcr.not_nil
      exact Set.mem_iUnion.mpr ⟨i, hzi⟩
    let cU := c.induce U hsub
    have hmap : cU.map (Embedding.induce U).toHom = c := Walk.map_induce c hsub
    have hcU : cU.IsCycle := Walk.IsCycle.of_map (hmap.symm ▸ hc)
    have hlenU : 4 ≤ cU.length := by
      have h1 : (cU.map (Embedding.induce U).toHom).length = c.length := congrArg Walk.length hmap
      rw [Walk.length_map] at h1
      omega
    have hsupp_map : c.support = cU.support.map Subtype.val := by
      have h1 : c.support = (cU.map (Embedding.induce U).toHom).support :=
        (congrArg Walk.support hmap).symm
      rw [Walk.support_map] at h1
      exact h1
    have hedges_map : c.edges = cU.edges.map (Sym2.map Subtype.val) := by
      have h1 : c.edges = (cU.map (Embedding.induce U).toHom).edges :=
        (congrArg Walk.edges hmap).symm
      rw [Walk.edges_map] at h1
      exact h1
    have hclU : cU.IsChordless := by
      rw [Walk.isChordless_iff_forall_mem_edges] at hcl ⊢
      intro x y hx hy hadj
      have hmem := hcl (hsupp_map ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        (hsupp_map ▸ List.mem_map.mpr ⟨y, hy, rfl⟩) hadj
      rw [hedges_map, List.mem_map] at hmem
      obtain ⟨e, he, heq⟩ := hmem
      induction e with | h a b =>
      have hab : s(a, b) = s(x, y) := Sym2.map.injective Subtype.coe_injective heq
      exact hab ▸ he
    exact hchordal_ind hcU hlenU hclU

end RunningIntersection

section Witnesses

/-! ### Concrete positive and sharpness witnesses on `Fin 4` -/

/-- Two-triangle covering family `![{0, 1, 2}, {1, 2, 3}]` on `Fin 4` realizing `diamondGraph`. -/
def diamondWitnessSets : Fin 2 → Set (Fin 4) :=
  ![({0, 1, 2} : Set (Fin 4)), ({1, 2, 3} : Set (Fin 4))]

/-- Definitional expansion of `SimpleGraph.diamondWitnessSets`. -/
lemma diamondWitnessSets_def :
    diamondWitnessSets = ![({0, 1, 2} : Set (Fin 4)), ({1, 2, 3} : Set (Fin 4))] := rfl

/-- The clique-union graph of `diamondWitnessSets` is `diamondGraph`. -/
theorem cliqueUnionGraph_diamond_witness_eq_diamondGraph :
    cliqueUnionGraph diamondWitnessSets = diamondGraph := by
  ext u v
  simp only [cliqueUnionGraph_adj, diamondWitnessSets, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false]
  fin_cases u <;> fin_cases v <;> simp

/-- `diamondWitnessSets` satisfies the running intersection property. -/
theorem hasRunningIntersection_diamond_witness : HasRunningIntersection diamondWitnessSets := by
  rw [hasRunningIntersection_iff_forall_inter]
  intro j hj
  fin_cases j
  · simp at hj
  · refine ⟨0, by decide, fun i hij ↦ ?_⟩
    fin_cases i
    · intro x ⟨_, hxi⟩
      exact hxi
    · exact absurd hij (by decide)

/-- The clique-union graph of `diamondWitnessSets` is chordal. -/
theorem isChordal_cliqueUnionGraph_diamond_witness :
    (cliqueUnionGraph diamondWitnessSets).IsChordal :=
  isChordal_cliqueUnionGraph_of_hasRunningIntersection hasRunningIntersection_diamond_witness

/-- Every inclusion-maximal clique of `cliqueUnionGraph diamondWitnessSets` equals one of the two
triangles `{0, 1, 2}` or `{1, 2, 3}`. -/
theorem exists_eq_of_maximal_isClique_diamond_witness {C : Set (Fin 4)}
    (hC : Maximal (cliqueUnionGraph diamondWitnessSets).IsClique C) :
    C = ({0, 1, 2} : Set (Fin 4)) ∨ C = ({1, 2, 3} : Set (Fin 4)) := by
  have hcov : (⋃ i, diamondWitnessSets i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, diamondWitnessSets]
    fin_cases x
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  obtain ⟨i, hi⟩ := exists_eq_of_maximal_isClique_cliqueUnionGraph_of_hasRunningIntersection
    hasRunningIntersection_diamond_witness hcov (by omega) hC
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

/-- Four-edge cyclic family `![{0, 1}, {1, 2}, {2, 3}, {3, 0}]` on `Fin 4` realizing
`cycleGraph 4`. -/
def cycleFourWitnessSets : Fin 4 → Set (Fin 4) :=
  ![({0, 1} : Set (Fin 4)), ({1, 2} : Set (Fin 4)),
    ({2, 3} : Set (Fin 4)), ({3, 0} : Set (Fin 4))]

/-- Definitional expansion of `SimpleGraph.cycleFourWitnessSets`. -/
lemma cycleFourWitnessSets_def :
    cycleFourWitnessSets =
      ![({0, 1} : Set (Fin 4)), ({1, 2} : Set (Fin 4)),
        ({2, 3} : Set (Fin 4)), ({3, 0} : Set (Fin 4))] := rfl

/-- The clique-union graph of `cycleFourWitnessSets` is `cycleGraph 4`. -/
theorem cliqueUnionGraph_cycleFour_witness_eq_cycleGraph_four :
    cliqueUnionGraph cycleFourWitnessSets = cycleGraph 4 := by
  ext u v
  simp only [cliqueUnionGraph_adj, cycleFourWitnessSets, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases u <;> fin_cases v <;> decide

/-- `cycleFourWitnessSets` fails the running intersection property at index `3`. -/
theorem not_hasRunningIntersection_cycleFour_witness :
    ¬ HasRunningIntersection cycleFourWitnessSets := by
  rw [hasRunningIntersection_iff_forall_inter]
  intro h
  obtain ⟨s, hslt, hsub⟩ := h 3 (by decide)
  have h0 : (0 : Fin 4) ∈ cycleFourWitnessSets s :=
    hsub 0 (by decide) ⟨by simp [cycleFourWitnessSets], by simp [cycleFourWitnessSets]⟩
  have h3 : (3 : Fin 4) ∈ cycleFourWitnessSets s :=
    hsub 2 (by decide) ⟨by simp [cycleFourWitnessSets], by simp [cycleFourWitnessSets]⟩
  fin_cases s
  · simp [cycleFourWitnessSets] at h3
  · simp [cycleFourWitnessSets] at h0
  · simp [cycleFourWitnessSets] at h0
  · exact absurd hslt (by decide)

/-- The clique-union graph of `cycleFourWitnessSets` is not chordal (sharpness witness showing
that `HasRunningIntersection` cannot be dropped). -/
theorem not_isChordal_cliqueUnionGraph_cycleFour_witness :
    ¬ (cliqueUnionGraph cycleFourWitnessSets).IsChordal := by
  rw [cliqueUnionGraph_cycleFour_witness_eq_cycleGraph_four]
  exact not_isChordal_cycleGraph_four

end Witnesses

end SimpleGraph
