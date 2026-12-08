module

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import PaperLib.Combinatorics.TravelGroupoid.Basic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic

/-!
# Existence of Travel Groupoids and Geodetic Diameter-Two Graphs

This module establishes the foundational existence theorems for Nebeský's travel groupoids and their
simple, non-confusing, smooth, and proper subclasses on finite and general simple graphs:
1. Complete multipartite and complete bipartite characterizations, including star graphs and the
   triangle-free complete multipartite criterion.
2. Existence of simple non-confusing travel groupoids on finite connected graphs via
   binary-perturbed edge weights $2^{M+1} + 2^{k(e)}$.
3. Matsumoto–Mizusawa construction of smooth travel groupoids from arbitrary spanning trees.
4. Nebeský's existence characterization on finite nonempty graphs and its forest and edgeless
   corollaries.
5. Explicit simple smooth travel groupoids on arbitrary complete bipartite graphs.
6. Geodetic graphs, uniqueness of proper travel groupoids, Nebeský's diameter-two smoothness
   theorem, and the five-cycle witness `SimpleGraph.cycleGraph 5`.

## Main declarations

- `SimpleGraph.IsCompleteBipartite.ne_bot`, `SimpleGraph.IsCompleteBipartite.nontrivial`,
  `SimpleGraph.IsCompleteBipartite.connected`, `SimpleGraph.isCompleteBipartite_starGraph`,
  `SimpleGraph.isCompleteMultipartite_iff_forall_adj_imp_or`,
  `SimpleGraph.isCompleteBipartite_iff_isCompleteMultipartite_and_cliqueFree_three`.
- `SimpleGraph.Connected.exists_isSimple_and_isNonConfusing`,
  `SimpleGraph.Connected.nonempty_simpleNonConfusingTravelGroupoidOn`.
- `SimpleGraph.SpanningTree.smoothTravelGroupoidOn`,
  `SimpleGraph.SpanningTree.smoothTravelGroupoidOn_eq_iff_of_ne`,
  `SimpleGraph.SpanningTree.isSmooth_smoothTravelGroupoidOn`,
  `SimpleGraph.Connected.exists_isSmooth`, `SimpleGraph.Connected.nonempty_smoothTravelGroupoidOn`.
- `SimpleGraph.nonempty_travelGroupoidOn_iff`,
  `SimpleGraph.nonempty_travelGroupoidOn_of_isAcyclic_iff_connected`,
  `SimpleGraph.nonempty_travelGroupoidOn_bot_iff`,
  `SimpleGraph.nonempty_travelGroupoidOn_bot_iff_card_eq_one`.
- `SimpleGraph.IsCompleteBipartite.exists_isSimple_and_isSmooth`,
  `SimpleGraph.exists_isSimple_and_isSmooth_starGraph`.
- `SimpleGraph.IsGeodetic`, `SimpleGraph.TravelGroupoidOn.IsProper`,
  `SimpleGraph.IsGeodetic.properTravelGroupoidOn`,
  `SimpleGraph.IsGeodetic.isProper_properTravelGroupoidOn`,
  `SimpleGraph.IsGeodetic.isProper_iff_eq_properTravelGroupoidOn`,
  `SimpleGraph.IsGeodetic.isSimple_properTravelGroupoidOn`,
  `SimpleGraph.IsGeodetic.isSmooth_properTravelGroupoidOn_of_ediam_le_two`,
  `SimpleGraph.IsGeodetic.isSmooth_properTravelGroupoidOn_of_diam_le_two`,
  `SimpleGraph.IsGeodetic.isSmooth_properTravelGroupoidOn_of_diam_eq_two`,
  `SimpleGraph.isGeodetic_cycleGraph_five`,
  `SimpleGraph.isSmooth_properTravelGroupoidOn_cycleGraph_five`.
-/

public section

open scoped Finset List

namespace SimpleGraph

/-! ### 1. Complete Multipartite and Complete Bipartite Characterizations -/

section CompleteBipartite
variable {V : Type*} {G : SimpleGraph V}

/-- Every complete bipartite graph has at least one edge (`G ≠ ⊥`). -/
theorem IsCompleteBipartite.ne_bot (h : G.IsCompleteBipartite) : G ≠ ⊥ := by
  rcases (isCompleteBipartite_iff G).mp h with ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, _, _, hadj⟩
  exact ne_bot_iff_exists_adj.mpr ⟨a, b, (hadj a b).mpr (Or.inl ⟨ha, hb⟩)⟩

/-- Any vertex type admitting a complete bipartite graph is nontrivial. -/
theorem IsCompleteBipartite.nontrivial (h : G.IsCompleteBipartite) : Nontrivial V := by
  rcases (isCompleteBipartite_iff G).mp h with ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, _, _, hadj⟩
  exact ⟨⟨a, b, ((hadj a b).mpr (Or.inl ⟨ha, hb⟩)).ne⟩⟩

/-- Every complete bipartite graph is connected. -/
theorem IsCompleteBipartite.connected (h : G.IsCompleteBipartite) : G.Connected := by
  rcases (isCompleteBipartite_iff G).mp h with ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, _, hunion, hadj⟩
  have hab : G.Adj a₀ b₀ := (hadj a₀ b₀).mpr (Or.inl ⟨ha₀, hb₀⟩)
  refine G.connected_iff_exists_forall_reachable.mpr ⟨a₀, fun x ↦ ?_⟩
  rcases (show x ∈ A ∪ B from hunion ▸ Set.mem_univ x) with hxA | hxB
  · exact hab.reachable.trans ((hadj x b₀).mpr (Or.inl ⟨hxA, hb₀⟩)).symm.reachable
  · exact ((hadj a₀ x).mpr (Or.inl ⟨ha₀, hxB⟩)).reachable

/-- On any nontrivial vertex type `V`, the star graph `starGraph r` is complete bipartite. -/
theorem isCompleteBipartite_starGraph [Nontrivial V] (r : V) :
    (starGraph r).IsCompleteBipartite := by
  obtain ⟨v, hv⟩ := exists_ne r; rw [isCompleteBipartite_iff]
  refine ⟨{r}, {r}ᶜ, ⟨r, Set.mem_singleton r⟩, ⟨v, hv⟩, disjoint_compl_right,
    Set.union_compl_self {r}, fun u w ↦ ?_⟩
  rw [starGraph_adj]; simp only [Set.mem_singleton_iff, Set.mem_compl_iff]; grind

/-- Three-vertex characterization of complete multipartite graphs. -/
theorem isCompleteMultipartite_iff_forall_adj_imp_or :
    G.IsCompleteMultipartite ↔
      ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → G.Adj v w → G.Adj u v ∨ G.Adj u w := by
  refine ⟨fun h u v w _ _ _ hvw ↦ ?_, fun hall ↦ ⟨fun x y z hxy hyz hxz ↦ ?_⟩⟩
  · by_contra! hn; exact h.trans v u w (fun hvu ↦ hn.1 hvu.symm) hn.2 hvw
  · obtain rfl | hne_xy := eq_or_ne x y
    · exact hyz hxz
    · obtain rfl | hne_yz := eq_or_ne y z
      · exact hxy hxz
      · exact (hall y x z hne_xy.symm hne_yz hxz.ne hxz).elim (fun h ↦ hxy h.symm) hyz

/-- `G` is complete bipartite iff `G` is complete multipartite, triangle-free, and `G ≠ ⊥`. -/
theorem isCompleteBipartite_iff_isCompleteMultipartite_and_cliqueFree_three :
    G.IsCompleteBipartite ↔ G.IsCompleteMultipartite ∧ G.CliqueFree 3 ∧ G ≠ ⊥ := by
  refine ⟨fun h ↦ ⟨h.isCompleteMultipartite, h.cliqueFree_three, h.ne_bot⟩,
    fun ⟨hmp, hcf, hne⟩ ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hne
  let A : Set V := {x | ¬ G.Adj x a}; let B : Set V := {x | ¬ G.Adj x b}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxa hxb ↦
    hmp.trans a x b (fun hax ↦ hxa hax.symm) hxb hab
  have hunion : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ by
    by_contra hz
    simp only [Set.mem_union, A, B, Set.mem_ofPred_eq, not_or, Classical.not_not] at hz
    classical exact hcf {a, b, z} (is3Clique_triple_iff.mpr ⟨hab, hz.1.symm, hz.2.symm⟩)
  have hindA : ∀ {u v}, u ∈ A → v ∈ A → ¬ G.Adj u v := fun hu hv ↦
    hmp.trans _ a _ hu (fun hav ↦ hv hav.symm)
  have hindB : ∀ {u v}, u ∈ B → v ∈ B → ¬ G.Adj u v := fun hu hv ↦
    hmp.trans _ b _ hu (fun hbv ↦ hv hbv.symm)
  have hcross : ∀ {u v}, u ∈ A → v ∈ B → G.Adj u v := fun {u v} hu hv ↦ by
    by_contra huv; have hva : ¬ G.Adj a v := hmp.trans a u v (fun hau ↦ hu hau.symm) huv
    exact Set.disjoint_left.mp hdisj (show v ∈ A from fun h ↦ hva h.symm) hv
  rw [isCompleteBipartite_iff]
  refine ⟨A, B, ⟨a, G.loopless.irrefl a⟩, ⟨b, G.loopless.irrefl b⟩, hdisj, hunion, fun u v ↦ ?_⟩
  refine ⟨fun huv ↦ ?_, fun h ↦ h.elim (fun ⟨hu, hv⟩ ↦ hcross hu hv)
    (fun ⟨hu, hv⟩ ↦ (hcross hv hu).symm)⟩
  rcases (show u ∈ A ∪ B from hunion ▸ Set.mem_univ u) with huA | huB <;>
    rcases (show v ∈ A ∪ B from hunion ▸ Set.mem_univ v) with hvA | hvB
  exacts [(hindA huA hvA huv).elim, Or.inl ⟨huA, hvB⟩, Or.inr ⟨huB, hvA⟩,
    (hindB huB hvB huv).elim]

end CompleteBipartite

/-! ### 2. Canonical Path Systems and Simple Non-Confusing Travel Groupoids -/

section ExistsSimpleNonConfusing

private lemma snd_append_of_ne {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (hab : a ≠ b) : (p.append q).snd = p.snd := by
  cases p with | nil => exact (hab rfl).elim | cons _ _ => simp

private noncomputable def canonicalPathOp {V : Type*} {G : SimpleGraph V}
    (P : ∀ u v : V, G.Walk u v) (u v : V) : V := by
  classical exact if u = v then u else (P u v).snd

private lemma canonicalPathOp_self {V : Type*} {G : SimpleGraph V}
    (P : ∀ u v : V, G.Walk u v) (u : V) : canonicalPathOp P u u = u := by simp [canonicalPathOp]

private lemma canonicalPathOp_of_ne {V : Type*} {G : SimpleGraph V}
    (P : ∀ u v : V, G.Walk u v) {u v : V} (huv : u ≠ v) :
    canonicalPathOp P u v = (P u v).snd := by simp [canonicalPathOp, huv]

private noncomputable def travelGroupoidOnOfCanonicalPaths {V : Type*} {G : SimpleGraph V}
    (P : ∀ u v : V, G.Walk u v) (hP_path : ∀ u v, (P u v).IsPath)
    (hP_adj : ∀ {u v} (hadj : G.Adj u v), P u v = Walk.cons hadj Walk.nil)
    (hP_tail : ∀ {u v}, ¬ (P u v).Nil → (P u v).tail = P (P u v).snd v) : G.TravelGroupoidOn where
  op := canonicalPathOp P
  op_op_self u v := by
    obtain rfl | huv := eq_or_ne u v
    · rw [canonicalPathOp_self, canonicalPathOp_self]
    · have hadj : G.Adj (P u v).snd u := ((P u v).adj_snd (Walk.not_nil_of_ne huv)).symm
      rw [canonicalPathOp_of_ne P huv, canonicalPathOp_of_ne P hadj.ne, hP_adj hadj]; simp
  eq_of_op_op_right {u v} h := by
    by_contra huv; have hnn : ¬ (P u v).Nil := Walk.not_nil_of_ne huv
    rw [canonicalPathOp_of_ne P huv] at h
    by_cases hx₁v : (P u v).snd = v
    · rw [hx₁v, canonicalPathOp_self] at h; exact huv h.symm
    · rw [canonicalPathOp_of_ne P hx₁v, ← hP_tail hnn] at h
      have hp_cons : (Walk.cons ((P u v).adj_snd hnn) (P u v).tail).IsPath := by
        rw [(P u v).cons_tail_eq hnn]; exact hP_path u v
      obtain ⟨L, hL⟩ : ∃ L, (P u v).tail.support = L := ⟨_, rfl⟩
      have hu_not : u ∉ L := hL ▸ ((Walk.cons_isPath_iff _ _).mp hp_cons).2
      exact hu_not (h ▸ (hL ▸ (P u v).tail.getVert_mem_support 1 : (P u v).tail.snd ∈ L))
  adj_iff {u v} huv := by
    rw [canonicalPathOp_of_ne P huv]
    exact ⟨fun hadj ↦ by rw [hP_adj hadj]; simp,
      fun hsnd ↦ hsnd ▸ (P u v).adj_snd (Walk.not_nil_of_ne huv)⟩

private lemma canonicalPaths_isSimple_and_isNonConfusing {V : Type*} {G : SimpleGraph V}
    (P : ∀ u v : V, G.Walk u v) (hP_path : ∀ u v, (P u v).IsPath)
    (hP_self : ∀ u, P u u = Walk.nil)
    (hP_adj : ∀ {u v} (hadj : G.Adj u v), P u v = Walk.cons hadj Walk.nil)
    (hP_rev : ∀ u v, (P u v).reverse = P v u)
    (hP_tail : ∀ {u v}, ¬ (P u v).Nil → (P u v).tail = P (P u v).snd v) :
    (travelGroupoidOnOfCanonicalPaths P hP_path hP_adj hP_tail).IsSimple ∧
      (travelGroupoidOnOfCanonicalPaths P hP_path hP_adj hP_tail).IsNonConfusing := by
  let T := travelGroupoidOnOfCanonicalPaths P hP_path hP_adj hP_tail
  have hT_ne : ∀ {u v : V}, u ≠ v → T u v = (P u v).snd := fun huv ↦ canonicalPathOp_of_ne P huv
  have hT_iter : ∀ (n : ℕ) {u v : V}, (P u v).length = n → T.iter u v n = v := by
    intro n; induction n with
    | zero => intro u v hlen; cases Walk.eq_of_length_eq_zero hlen; rfl
    | succ m ih =>
      intro u v hlen
      have huv : u ≠ v := by rintro rfl; rw [hP_self, Walk.length_nil] at hlen; omega
      have hnn : ¬ (P u v).Nil := Walk.not_nil_of_ne huv
      have hlen_tail : (P (T u v) v).length = m := by
        rw [hT_ne huv, ← hP_tail hnn]; have := (P u v).length_tail_add_one hnn; omega
      rw [show m + 1 = 1 + m by omega, TravelGroupoidOn.iter_def,
        @travelIter_add V T.toMul u v 1 m]; exact ih hlen_tail
  refine ⟨T.isSimple_iff.mpr fun u v hvu ↦ ?_, ?_⟩
  · have hne_vu : v ≠ u := fun hEq ↦ hvu (hEq ▸ T.apply_self u)
    have hnn_vu : ¬ (P v u).Nil := Walk.not_nil_of_ne hne_vu
    have hTv : T v u = (P v u).snd := hT_ne hne_vu
    have hw₀u : (P v u).snd ≠ u := hTv ▸ hvu
    have hrev_uv : P u v =
        (P u (P v u).snd).append (Walk.cons ((P v u).adj_snd hnn_vu).symm Walk.nil) := by
      calc
        P u v = (P v u).reverse := (hP_rev v u).symm
        _ = (Walk.cons ((P v u).adj_snd hnn_vu) (P v u).tail).reverse := by
              rw [(P v u).cons_tail_eq hnn_vu]
        _ = (P (P v u).snd u).reverse.append (Walk.cons ((P v u).adj_snd hnn_vu).symm Walk.nil) :=
              by rw [hP_tail hnn_vu]; simp [Walk.reverse_cons]
        _ = (P u (P v u).snd).append (Walk.cons ((P v u).adj_snd hnn_vu).symm Walk.nil) := by
              rw [hP_rev]
    rw [hTv, hT_ne hw₀u.symm, hT_ne hne_vu.symm, hrev_uv, snd_append_of_ne _ _ hw₀u.symm]
  · exact @isNonConfusingTravelGroupoid_of_forall_exists_travelIter_eq V T.toMul
      T.toMul_isTravelGroupoid fun u v huv ↦
        ⟨(P u v).length, Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv), hT_iter _ rfl⟩

private lemma sum_range_two_pow_add_one (n : ℕ) : (∑ j ∈ Finset.range n, 2 ^ j) + 1 = 2 ^ n := by
  induction n with | zero => simp | succ n _ => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma sum_two_pow_lt {m : ℕ} (S : Finset (Fin m)) : (∑ k ∈ S, 2 ^ (k : ℕ)) < 2 ^ m := by
  have := Finset.sum_le_univ_sum_of_nonneg (s := S) fun k : Fin m ↦ Nat.zero_le (2 ^ (k : ℕ))
  have := Fin.sum_univ_eq_sum_range (fun j ↦ 2 ^ j) m; have := sum_range_two_pow_add_one m; omega

private lemma finset_nat_eq_of_sum_two_pow_eq {A₁ A₂ : Finset ℕ}
    (hsum : ∑ k ∈ A₁, 2 ^ k = ∑ k ∈ A₂, 2 ^ k) : A₁ = A₂ := by
  by_contra hne
  have hsd : ((A₁ \ A₂) ∪ (A₂ \ A₁)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm hemp.1 hemp.2)
  let K := ((A₁ \ A₂) ∪ (A₂ \ A₁)).max' hsd
  have hgt_eq : A₁.filter (K < ·) = A₂.filter (K < ·) := by
    ext j; simp only [Finset.mem_filter, and_congr_left_iff]; intro hj
    have hnot : j ∉ (A₁ \ A₂) ∪ (A₂ \ A₁) := fun hm ↦ Nat.not_le_of_lt hj (Finset.le_max' _ j hm)
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, Classical.not_not] at hnot
    exact ⟨hnot.1, hnot.2⟩
  have hsplit : ∀ B : Finset ℕ,
      (∑ k ∈ B.filter (· ≤ K), 2 ^ k) + (∑ k ∈ B.filter (K < ·), 2 ^ k) = ∑ k ∈ B, 2 ^ k :=
    fun B ↦ by simpa only [not_le] using Finset.sum_filter_add_sum_filter_not B (· ≤ K) (2 ^ ·)
  have hle_eq : ∑ k ∈ A₁.filter (· ≤ K), 2 ^ k = ∑ k ∈ A₂.filter (· ≤ K), 2 ^ k := by
    have h1 := hsplit A₁; have h2 := hsplit A₂; rw [hgt_eq] at h1; omega
  have hbad : ∀ {B₁ B₂ : Finset ℕ},
      K ∈ B₁ \ B₂ → ∑ k ∈ B₁.filter (· ≤ K), 2 ^ k = ∑ k ∈ B₂.filter (· ≤ K), 2 ^ k → False := by
    intro B₁ B₂ hKB heq; rw [Finset.mem_sdiff] at hKB
    have hlow := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hKB.1, le_rfl⟩ : K ∈ B₁.filter (· ≤ K)) (f := (2 ^ ·))
    have hsub : B₂.filter (· ≤ K) ⊆ Finset.range K := fun j hj ↦
      Finset.mem_range.mpr (lt_of_le_of_ne (Finset.mem_filter.mp hj).2
        fun hEq ↦ hKB.2 (hEq ▸ (Finset.mem_filter.mp hj).1))
    have := Finset.sum_le_sum_of_subset (f := (2 ^ ·)) hsub
    have := sum_range_two_pow_add_one K; omega
  exact (Finset.mem_union.mp (Finset.max'_mem _ hsd)).elim
    (fun h ↦ hbad h hle_eq) (fun h ↦ hbad h hle_eq.symm)

private lemma sum_map_le_of_sublist {α : Type*} (w : α → ℕ) {L₁ L₂ : List α}
    (h : L₁ <+ L₂) : (L₁.map w).sum ≤ (L₂.map w).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ _ => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ _ => simp only [List.map_cons, List.sum_cons]; omega

private lemma eq_of_sublist_of_sum_map_le {α : Type*} {w : α → ℕ} (hw : ∀ x, 0 < w x)
    {L₁ L₂ : List α} (h : L₁ <+ L₂) (hsum : (L₂.map w).sum ≤ (L₁.map w).sum) : L₁ = L₂ := by
  induction h with
  | slnil => rfl
  | cons a hsub _ =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have := sum_map_le_of_sublist w hsub; have := hw a; omega
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons] at hsum; exact congrArg (a :: ·) (ih (by omega))

private lemma eq_of_isPath_of_edges_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    {p₁ p₂ : G.Walk u v} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (he : ∀ e, e ∈ p₁.edges ↔ e ∈ p₂.edges) : p₁ = p₂ := by
  induction p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ => exact absurd ((he _).mpr (List.mem_cons_self ..)) (by simp)
  | @cons u w₁ v h₁ q₁ ih =>
    obtain ⟨hq₁, hu₁⟩ := (Walk.cons_isPath_iff h₁ q₁).mp hp₁
    cases p₂ with
    | nil => exact absurd ((he _).mp (List.mem_cons_self ..)) (by simp)
    | @cons _ w₂ _ h₂ q₂ =>
      obtain ⟨hq₂, hu₂⟩ := (Walk.cons_isPath_iff h₂ q₂).mp hp₂
      have hnot₁ : ∀ x, s(u, x) ∉ q₁.edges := fun _ hx ↦ hu₁ (q₁.fst_mem_support_of_mem_edges hx)
      have hnot₂ : ∀ x, s(u, x) ∉ q₂.edges := fun _ hx ↦ hu₂ (q₂.fst_mem_support_of_mem_edges hx)
      have hmem := (List.mem_cons.mp ((he _).mpr (List.mem_cons_self ..))).resolve_right (hnot₁ w₂)
      have hw : w₂ = w₁ := (Sym2.eq_iff.mp hmem).elim And.right fun h ↦ (h₁.ne h.1).elim
      subst hw; refine congrArg (Walk.cons h₁) (ih hq₁ hq₂ fun s ↦ ?_)
      have hcons := he s; simp only [Walk.edges_cons, List.mem_cons] at hcons
      exact ⟨fun hs₁ ↦ (hcons.mp (Or.inr hs₁)).resolve_left fun hEq ↦ hnot₁ w₂ (hEq ▸ hs₁),
        fun hs₂ ↦ (hcons.mpr (Or.inr hs₂)).resolve_left fun hEq ↦ hnot₂ w₂ (hEq ▸ hs₂)⟩

/-- Every finite connected simple graph admits a simple non-confusing travel groupoid. -/
theorem Connected.exists_isSimple_and_isNonConfusing {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : ∃ T : G.TravelGroupoidOn, T.IsSimple ∧ T.IsNonConfusing := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let M : ℕ := Fintype.card (Sym2 V); let e : Sym2 V ≃ Fin M := Fintype.equivFin (Sym2 V)
  let w : Sym2 V → ℕ := fun s ↦ 2 ^ (M + 1) + 2 ^ (e s : ℕ)
  have hw_pos : ∀ s, 0 < w s := fun _ ↦ by dsimp only [w]; positivity
  let W : ∀ {x y : V}, G.Walk x y → ℕ := fun p ↦ (p.edges.map w).sum
  have hPath_of_min : ∀ {x y : V} {p : G.Walk x y}, (∀ q, W p ≤ W q) → p.IsPath := fun hmin ↦ by
    have heq := eq_of_sublist_of_sum_map_le hw_pos (Walk.edges_bypass_sublist_edges _) (hmin _)
    exact Walk.bypass_eq_self_iff_isPath.mp (Walk.length_le_bypass_length_iff _ |>.mp
      (by rw [← Walk.length_edges, ← Walk.length_edges, heq]))
  let σ : Finset (Sym2 V) → ℕ := fun S ↦ ∑ s ∈ S, 2 ^ (e s : ℕ)
  have hpow_lt : 2 ^ M < 2 ^ (M + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self M)
  have hσ_lt : ∀ S : Finset (Sym2 V), σ S < 2 ^ (M + 1) := fun S ↦ by
    have hmap : σ S = ∑ k ∈ S.map e.toEmbedding, 2 ^ (k : ℕ) := by simp [σ]
    have := sum_two_pow_lt (S.map e.toEmbedding); omega
  have hσ_inj : ∀ {S₁ S₂ : Finset (Sym2 V)}, σ S₁ = σ S₂ → S₁ = S₂ := fun {S₁ S₂} hEq ↦ by
    let emb : Sym2 V ↪ ℕ := e.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
    have hmap : ∀ S : Finset (Sym2 V), σ S = ∑ k ∈ S.map emb, 2 ^ k := fun S ↦ by simp [σ, emb]
    rw [hmap S₁, hmap S₂] at hEq; exact Finset.map_inj.mp (finset_nat_eq_of_sum_two_pow_eq hEq)
  have hW_path : ∀ {x y : V} {p : G.Walk x y}, p.IsPath →
      W p = p.length * 2 ^ (M + 1) + σ p.edges.toFinset := fun {x y p} hp ↦ by
    have hcard : p.edges.toFinset.card = p.length := by
      rw [List.toFinset_card_of_nodup hp.edges_nodup, p.length_edges]
    dsimp only [W]; rw [(List.sum_toFinset w hp.edges_nodup).symm]
    simp only [w, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, σ]
  have hmod : ∀ k r : ℕ, r < 2 ^ (M + 1) → (k * 2 ^ (M + 1) + r) % 2 ^ (M + 1) = r :=
    fun k r hr ↦ by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have hex_uniq : ∀ u v : V, ∃! p : G.Walk u v, ∀ q : G.Walk u v, W p ≤ W q := fun u v ↦ by
    have hex_n : ∃ n : ℕ, ∃ p : G.Walk u v, W p = n := ⟨_, (hG u v).some, rfl⟩
    obtain ⟨p₀, hp₀⟩ := Nat.find_spec hex_n
    have hp₀_min : ∀ q : G.Walk u v, W p₀ ≤ W q := fun q ↦ hp₀ ▸ Nat.find_min' hex_n ⟨q, rfl⟩
    refine ⟨p₀, hp₀_min, fun p hp ↦ ?_⟩
    have hp_path := hPath_of_min hp; have hp₀_path := hPath_of_min hp₀_min
    have hEq_mod := congrArg (· % 2 ^ (M + 1)) (le_antisymm (hp p₀) (hp₀_min p))
    rw [hW_path hp_path, hW_path hp₀_path, hmod _ _ (hσ_lt _), hmod _ _ (hσ_lt _)] at hEq_mod
    exact eq_of_isPath_of_edges_iff hp_path hp₀_path fun s ↦ by
      simpa using Finset.ext_iff.mp (hσ_inj hEq_mod) s
  let P : ∀ u v : V, G.Walk u v := fun u v ↦ (hex_uniq u v).choose
  have hP_min : ∀ u v (q : G.Walk u v), W (P u v) ≤ W q := fun u v ↦ (hex_uniq u v).choose_spec.1
  have hP_eq : ∀ {u v} {p : G.Walk u v}, (∀ q, W p ≤ W q) → p = P u v :=
    fun {_ _ _} hp ↦ (hex_uniq _ _).choose_spec.2 _ hp
  have hP_path : ∀ u v, (P u v).IsPath := fun u v ↦ hPath_of_min (hP_min u v)
  have hP_self : ∀ u, P u u = Walk.nil := fun _ ↦ (hP_eq fun _ ↦ by simp [W]).symm
  have hP_adj : ∀ {u v} (hadj : G.Adj u v), P u v = Walk.cons hadj Walk.nil := fun {u v} hadj ↦ by
    let p₁ : G.Walk u v := Walk.cons hadj Walk.nil
    have hp₁_W : W p₁ < 2 * 2 ^ (M + 1) := by
      have := Nat.pow_lt_pow_right (by omega : 1 < 2) (e s(u, v)).isLt
      dsimp only [W, p₁, w]; simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
    have hlen_le : (P u v).length ≤ 1 := by
      by_contra! hgt; have hle := hP_min u v p₁; rw [hW_path (hP_path u v)] at hle
      have := Nat.mul_le_mul_right (2 ^ (M + 1)) hgt; omega
    rcases hp_uv : P u v with _ | ⟨_, q⟩
    · exact (hadj.ne rfl).elim
    · cases q with | nil => rfl | cons _ _ => rw [hp_uv] at hlen_le; simp at hlen_le
  have hP_rev : ∀ u v, (P u v).reverse = P v u := fun u v ↦
    hP_eq fun q ↦ by simpa [W, Walk.edges_reverse] using hP_min u v q.reverse
  have hP_tail : ∀ {u v}, ¬ (P u v).Nil → (P u v).tail = P (P u v).snd v :=
    fun {u v} hnn ↦ hP_eq fun r ↦ by
      let p₀ : G.Walk u (P u v).snd := Walk.cons ((P u v).adj_snd hnn) Walk.nil
      have hle := hP_min u v (p₀.append r)
      have hW_eq : W (P u v) = W (p₀.append (P u v).tail) :=
        congrArg W (by simpa [p₀] using ((P u v).cons_tail_eq hnn).symm)
      rw [hW_eq] at hle; dsimp only [W] at hle ⊢
      simp only [Walk.edges_append, List.map_append, List.sum_append] at hle; omega
  exact ⟨travelGroupoidOnOfCanonicalPaths P hP_path hP_adj hP_tail,
    canonicalPaths_isSimple_and_isNonConfusing P hP_path hP_self hP_adj hP_rev hP_tail⟩

/-- `G.SimpleNonConfusingTravelGroupoidOn` is nonempty for every finite connected graph `G`. -/
theorem Connected.nonempty_simpleNonConfusingTravelGroupoidOn {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) : Nonempty G.SimpleNonConfusingTravelGroupoidOn :=
  let ⟨T, hs, hnc⟩ := hG.exists_isSimple_and_isNonConfusing; ⟨⟨T, hs, hnc⟩⟩

end ExistsSimpleNonConfusing

/-! ### 3. Matsumoto–Mizusawa Construction of Smooth Travel Groupoids -/

section MatsumotoMizusawaSmooth
namespace SpanningTree
variable {V : Type*} {G : SimpleGraph V}

private noncomputable def treePath (T : G.SpanningTree) (u v : V) : T.toSimpleGraph.Walk u v :=
  (T.isTree.existsUnique_path u v).choose

private lemma treePath_isPath (T : G.SpanningTree) (u v : V) : (treePath T u v).IsPath :=
  (T.isTree.existsUnique_path u v).choose_spec.1

private lemma eq_treePath_of_isPath (T : G.SpanningTree) {u v : V} {p : T.toSimpleGraph.Walk u v}
    (hp : p.IsPath) : p = treePath T u v := (T.isTree.existsUnique_path u v).choose_spec.2 p hp

private lemma treePath_self (T : G.SpanningTree) (u : V) : treePath T u u = Walk.nil :=
  (eq_treePath_of_isPath T Walk.IsPath.nil).symm

private lemma treePath_eq_append_of_mem_support (T : G.SpanningTree) {u v z : V}
    (hz : z ∈ (treePath T u v).support) :
    treePath T u v = (treePath T u z).append (treePath T z v) := by
  obtain ⟨p₀, p₁, hp₀, hp₁, happ⟩ := (treePath_isPath T u v).mem_support_iff_exists_append.mp hz
  rwa [eq_treePath_of_isPath T hp₀, eq_treePath_of_isPath T hp₁] at happ

private noncomputable def furthestNeighborAux (T : G.SpanningTree) {u v : V} (huv : u ≠ v) : V := by
  classical
  let P := treePath T u v
  have hpos : 0 < P.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
  let S : Finset (Fin (P.length + 1)) := Finset.univ.filter fun i ↦ G.Adj u (P.getVert i)
  have hS : S.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, T.le (P.adj_snd (Walk.not_nil_of_ne huv))⟩⟩
  exact P.getVert (S.max' hS)

private noncomputable def furthestNeighbor (T : G.SpanningTree) (u v : V) : V := by
  classical exact if huv : u = v then u else furthestNeighborAux T huv

private lemma furthestNeighbor_self (T : G.SpanningTree) (u : V) :
    furthestNeighbor T u u = u := by simp [furthestNeighbor]

private lemma furthestNeighbor_of_ne (T : G.SpanningTree) {u v : V} (huv : u ≠ v) :
    furthestNeighbor T u v = furthestNeighborAux T huv := by simp [furthestNeighbor, huv]

private lemma furthestNeighbor_spec_of_ne (T : G.SpanningTree) {u v : V} (huv : u ≠ v) :
    furthestNeighbor T u v ∈ (treePath T u v).support ∧ G.Adj u (furthestNeighbor T u v) ∧
      ∀ y ∈ (treePath T (furthestNeighbor T u v) v).support,
        y ≠ furthestNeighbor T u v → ¬ G.Adj u y := by
  classical
  rw [furthestNeighbor_of_ne T huv]
  let P := treePath T u v
  have hpos : 0 < P.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
  let S : Finset (Fin (P.length + 1)) := Finset.univ.filter fun i ↦ G.Adj u (P.getVert i)
  have hS : S.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, T.le (P.adj_snd (Walk.not_nil_of_ne huv))⟩⟩
  let imax := S.max' hS
  have hadj_z : G.Adj u (P.getVert imax) := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  change P.getVert imax ∈ P.support ∧ G.Adj u (P.getVert imax) ∧
    ∀ y ∈ (treePath T (P.getVert imax) v).support, y ≠ P.getVert imax → ¬ G.Adj u y
  obtain ⟨z, hz_def⟩ : ∃ z, P.getVert imax = z := ⟨_, rfl⟩
  rw [hz_def] at hadj_z ⊢
  have hz_supp : z ∈ P.support := hz_def ▸ P.getVert_mem_support imax
  refine ⟨hz_supp, hadj_z, fun y hy hyz hadj_y ↦ ?_⟩
  have happ : P = (treePath T u z).append (treePath T z v) :=
    treePath_eq_append_of_mem_support T hz_supp
  have hk_le : (treePath T u z).length ≤ P.length := by rw [happ, Walk.length_append]; omega
  have hget_k : P.getVert (treePath T u z).length = z := by rw [happ, Walk.getVert_append]; simp
  have himax_eq : (imax : ℕ) = (treePath T u z).length := (treePath_isPath T u v).getVert_injOn
    (Nat.le_of_lt_succ imax.isLt) hk_le (hz_def.trans hget_k.symm)
  obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun h0 ↦ hyz (by simp [h0])
  have hkj_lt : (treePath T u z).length + j < P.length + 1 := by
    rw [happ, Walk.length_append]; omega
  have hget_kj : P.getVert ((treePath T u z).length + j) = (treePath T z v).getVert j := by
    rw [happ, Walk.getVert_append]
    have hnot : ¬ (treePath T u z).length + j < (treePath T u z).length := by omega
    simp [hnot]
  have hmem_S : (⟨(treePath T u z).length + j, hkj_lt⟩ : Fin (P.length + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hget_kj] using hadj_y⟩
  have hle_max : (treePath T u z).length + j ≤ (imax : ℕ) :=
    Fin.le_def.mp (Finset.le_max' S ⟨(treePath T u z).length + j, hkj_lt⟩ hmem_S)
  omega

private lemma furthestNeighbor_eq_iff_of_ne (T : G.SpanningTree) {u v z : V} (huv : u ≠ v) :
    furthestNeighbor T u v = z ↔ z ∈ (treePath T u v).support ∧ G.Adj u z ∧
      ∀ y ∈ (treePath T z v).support, y ≠ z → ¬ G.Adj u y := by
  refine ⟨fun h ↦ h ▸ furthestNeighbor_spec_of_ne T huv, fun ⟨hz_supp, hadj_z, hno_after⟩ ↦ ?_⟩
  obtain ⟨hq_supp, hadj_q, hq_no_after⟩ := furthestNeighbor_spec_of_ne T huv
  obtain ⟨q, hq_def⟩ : ∃ q, furthestNeighbor T u v = q := ⟨_, rfl⟩
  rw [hq_def] at hq_supp hadj_q hq_no_after ⊢; by_contra hqz
  have hz_in_uq : z ∈ (treePath T u q).support := by
    rw [treePath_eq_append_of_mem_support T hq_supp, Walk.mem_support_append_iff] at hz_supp
    exact hz_supp.resolve_right fun hz_qv ↦ hq_no_after z hz_qv (Ne.symm hqz) hadj_z
  have hq_in_uz : q ∈ (treePath T u z).support := by
    rw [treePath_eq_append_of_mem_support T hz_supp, Walk.mem_support_append_iff] at hq_supp
    exact hq_supp.resolve_right fun hq_zv ↦ hno_after q hq_zv hqz hadj_q
  have hlen₁ := congrArg Walk.length (treePath_eq_append_of_mem_support T hz_in_uq)
  have hlen₂ := congrArg Walk.length (treePath_eq_append_of_mem_support T hq_in_uz)
  rw [Walk.length_append] at hlen₁ hlen₂
  exact hqz (Walk.eq_of_length_eq_zero (by omega : (treePath T q z).length = 0))

/-- Matsumoto–Mizusawa travel groupoid on `G` associated to a spanning tree `T : G.SpanningTree`,
stepping from `u` toward `v` (`u ≠ v`) to the last `G`-neighbor of `u` along the tree path. -/
noncomputable def smoothTravelGroupoidOn (T : G.SpanningTree) : G.TravelGroupoidOn where
  op := furthestNeighbor T
  op_op_self u v := by
    obtain rfl | huv := eq_or_ne u v
    · simp [furthestNeighbor_self]
    · obtain ⟨-, hadj_uz, -⟩ := furthestNeighbor_spec_of_ne T huv
      refine (furthestNeighbor_eq_iff_of_ne T hadj_uz.ne.symm).mpr
        ⟨Walk.end_mem_support _, hadj_uz.symm, fun y hy hyu ↦ ?_⟩
      rw [treePath_self, Walk.support_nil, List.mem_singleton] at hy; exact (hyu hy).elim
  eq_of_op_op_right {u v} h := by
    by_contra huv
    obtain ⟨hq_supp, hadj_uq, -⟩ := furthestNeighbor_spec_of_ne T huv
    obtain ⟨q, hq_def⟩ : ∃ q, furthestNeighbor T u v = q := ⟨_, rfl⟩
    rw [hq_def] at hq_supp hadj_uq h
    obtain rfl | hqv := eq_or_ne q v
    · rw [furthestNeighbor_self] at h; exact huv h.symm
    · obtain ⟨hr_supp, -, -⟩ := furthestNeighbor_spec_of_ne T hqv
      have hp_path : ((treePath T u q).append (treePath T q v)).IsPath :=
        treePath_eq_append_of_mem_support T hq_supp ▸ treePath_isPath T u v
      have hdisj := ((Walk.isPath_append _ _).mp hp_path).2.2
      rcases List.eq_or_mem_of_mem_cons ((Walk.cons_tail_support (treePath T q v)) ▸ hr_supp) with
        hr_eq_q | hr_tail
      · exact hadj_uq.ne (h.symm.trans hr_eq_q)
      · exact hdisj (Walk.start_mem_support (treePath T u q)) (h ▸ hr_tail)
  adj_iff {u v} huv := by
    refine ⟨fun hadj ↦ (furthestNeighbor_eq_iff_of_ne T huv).mpr
      ⟨Walk.end_mem_support _, hadj, fun y hy hyv ↦ ?_⟩,
      fun heq ↦ heq ▸ (furthestNeighbor_spec_of_ne T huv).2.1⟩
    rw [treePath_self, Walk.support_nil, List.mem_singleton] at hy; exact (hyv hy).elim

/-- Characterization of `T.smoothTravelGroupoidOn u v = z` for distinct vertices `u ≠ v`. -/
theorem smoothTravelGroupoidOn_eq_iff_of_ne (T : G.SpanningTree) {u v z : V} (huv : u ≠ v) :
    T.smoothTravelGroupoidOn u v = z ↔
      z ∈ ((T.isTree.existsUnique_path u v).choose).support ∧ G.Adj u z ∧
        ∀ y ∈ ((T.isTree.existsUnique_path z v).choose).support, y ≠ z → ¬ G.Adj u y :=
  furthestNeighbor_eq_iff_of_ne T huv

/-- For any spanning tree `T : G.SpanningTree`, `T.smoothTravelGroupoidOn` is smooth. -/
theorem isSmooth_smoothTravelGroupoidOn (T : G.SpanningTree) :
    T.smoothTravelGroupoidOn.IsSmooth := by
  classical
  let M := T.smoothTravelGroupoidOn
  have hM_iff : ∀ {a b z : V}, a ≠ b → (M a b = z ↔ z ∈ (treePath T a b).support ∧ G.Adj a z ∧
      ∀ y ∈ (treePath T z b).support, y ≠ z → ¬ G.Adj a y) := furthestNeighbor_eq_iff_of_ne T
  rw [M.isSmooth_iff]; intro u v w huvw
  obtain rfl | hvw := eq_or_ne v w
  · rw [M.apply_self]
  obtain rfl | huv := eq_or_ne u v
  · rw [M.apply_self] at huvw; exact (hvw (M.apply_eq_left_iff.mp huvw.symm)).elim
  obtain rfl | huw := eq_or_ne u w
  · rw [M.apply_self] at huvw; exact (hvw (M.apply_eq_left_iff.mp huvw).symm).elim
  obtain ⟨z, hzv⟩ : ∃ z, M u v = z := ⟨_, rfl⟩
  obtain ⟨hz_uv, hadj_uz, hno_zv⟩ := (hM_iff huv).mp hzv
  obtain ⟨hz_uw, -, hno_zw⟩ := (hM_iff huw).mp (huvw.symm.trans hzv)
  obtain ⟨x, hxw⟩ : ∃ x, M w v = x := ⟨_, rfl⟩
  have hx_wv : x ∈ (treePath T w v).support := ((hM_iff hvw.symm).mp hxw).1
  have hsupp_wv : x ∈ (treePath T z w).support ∨ x ∈ (treePath T z v).support := by
    let W : T.toSimpleGraph.Walk w v := (treePath T z w).reverse.append (treePath T z v)
    rw [← eq_treePath_of_isPath T W.toPath.2] at hx_wv
    have hpW : x ∈ W.support := W.support_toPath_subset_support hx_wv
    rwa [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hpW
  have hbranch : ∀ {s : V}, z ∈ (treePath T u s).support →
      (∀ y ∈ (treePath T z s).support, y ≠ z → ¬ G.Adj u y) →
      x ∈ (treePath T z s).support → M u x = z := fun {s} hz_us hno_zs hx_zs ↦ by
    have happ_us := treePath_eq_append_of_mem_support T hz_us
    have happ_zs := treePath_eq_append_of_mem_support T hx_zs
    have hp_all : (((treePath T u z).append (treePath T z x)).append (treePath T x s)).IsPath := by
      rw [← Walk.append_assoc, ← happ_zs, ← happ_us]; exact treePath_isPath T u s
    have hux_eq : treePath T u x = (treePath T u z).append (treePath T z x) :=
      (eq_treePath_of_isPath T ((Walk.isPath_append _ _).mp hp_all).1).symm
    have hux_ne : u ≠ x := by
      rintro rfl; rw [treePath_self] at hux_eq
      have hlen := congrArg Walk.length hux_eq; rw [Walk.length_nil, Walk.length_append] at hlen
      exact hadj_uz.ne (Walk.eq_of_length_eq_zero (by omega : (treePath T u z).length = 0))
    refine (hM_iff hux_ne).mpr ⟨?_, hadj_uz, fun y hy hyz ↦ ?_⟩
    · rw [hux_eq, Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support _)
    · exact hno_zs y (by rw [happ_zs, Walk.mem_support_append_iff]; exact Or.inl hy) hyz
  rw [hxw, hzv]; exact hsupp_wv.elim (hbranch hz_uw hno_zw) (hbranch hz_uv hno_zv)

end SpanningTree

/-- Every connected simple graph admits a smooth travel groupoid. -/
theorem Connected.exists_isSmooth {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : G.TravelGroupoidOn, T.IsSmooth :=
  let ⟨T⟩ := hG.nonempty_spanningTree; ⟨T.smoothTravelGroupoidOn, T.isSmooth_smoothTravelGroupoidOn⟩

/-- `G.SmoothTravelGroupoidOn` is nonempty for every connected simple graph `G`. -/
theorem Connected.nonempty_smoothTravelGroupoidOn {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) : Nonempty G.SmoothTravelGroupoidOn :=
  let ⟨T, hT⟩ := hG.exists_isSmooth; ⟨⟨T, hT⟩⟩

end MatsumotoMizusawaSmooth

/-! ### 4. Nebeský's Existence Theorem and Edgeless Corollary -/

section NebeskyExistence

private lemma not_isTree_of_adj_of_apply_apply_ne {W : Type*} [Finite W] {H : SimpleGraph W}
    (f : W → W) (hadj : ∀ x, H.Adj x (f x)) (hne : ∀ x, f (f x) ≠ x) : ¬ H.IsTree := by
  intro htree; classical
  let _ : Fintype W := Fintype.ofFinite W; let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  have hle : #(Finset.univ : Finset W) ≤ #H.edgeFinset :=
    Finset.card_le_card_of_injOn (fun x ↦ s(x, f x)) (fun x _ ↦ mem_edgeFinset.mpr (hadj x))
      fun x _ y _ hxy ↦ (Sym2.eq_iff.mp hxy).elim And.left
        fun ⟨hx, hfy⟩ ↦ (hne y (by rwa [hx] at hfy)).elim
  rw [Finset.card_univ] at hle; have := htree.card_edgeFinset; omega

private lemma exists_adj_and_apply_apply_ne_of_connected_of_not_isTree {W : Type*} [Finite W]
    {H : SimpleGraph W} (hconn : H.Connected) (hnt : ¬ H.IsTree) :
    ∃ f : W → W, (∀ x, H.Adj x (f x)) ∧ (∀ x, f (f x) ≠ x) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨u₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp fun ha ↦ hnt ⟨hconn, ha⟩
  let m := c.length; have hm3 : 3 ≤ m := hc.three_le_length
  have htail_len : c.tail.length + 1 = m := c.length_tail_add_one hc.not_nil
  let z : Fin m → W := fun i ↦ c.tail.getVert i.1
  have hz_inj : Function.Injective z := fun i j hij ↦ by
    have hi : i.1 ≤ c.tail.length := by have : i.1 < m := i.isLt; omega
    have hj : j.1 ≤ c.tail.length := by have : j.1 < m := j.isLt; omega
    exact Fin.ext (hc.isPath_tail.getVert_injOn hi hj hij)
  let next : Fin m → Fin m := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnext_ne : ∀ i : Fin m, next (next i) ≠ i := fun i hEq ↦ by
    have hval : ((i.1 + 1) % m + 1) % m = i.1 := congrArg Fin.val hEq
    have hi : i.1 < m := i.isLt
    by_cases h1 : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hval
      by_cases h2 : i.1 + 2 < m
      · rw [Nat.mod_eq_of_lt h2] at hval; omega
      · rw [show i.1 + 1 + 1 = m by omega, Nat.mod_self] at hval; omega
    · rw [show i.1 + 1 = m by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < m)] at hval; omega
  have hz_adj : ∀ i : Fin m, H.Adj (z i) (z (next i)) := fun i ↦ by
    have hi : i.1 < m := i.isLt
    by_cases h1 : i.1 + 1 < m
    · dsimp only [z]; rw [show (next i).1 = i.1 + 1 from Nat.mod_eq_of_lt h1]
      exact c.tail.adj_getVert_succ (by omega)
    · have hmod : (next i).1 = 0 := by
        change (i.1 + 1) % m = 0; rw [show i.1 + 1 = m by omega, Nat.mod_self]
      dsimp only [z]; rw [show i.1 = c.tail.length by omega, Walk.getVert_length, hmod,
        Walk.getVert_zero]; exact c.adj_snd hc.not_nil
  let K : Finset W := Finset.univ.image z
  have hK_ne : K.Nonempty := ⟨z ⟨0, by omega⟩, Finset.mem_image_of_mem z (Finset.mem_univ _)⟩
  let dK : W → ℕ := fun x ↦ (K.image (H.dist x)).min' (hK_ne.image _)
  have hdK_zero_of_mem : ∀ {x : W}, x ∈ K → dK x = 0 := fun {x} hxK ↦
    Nat.eq_zero_of_le_zero (Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨x, hxK, H.dist_self⟩))
  have hex_step_off : ∀ x : W, x ∉ K → ∃ y : W, H.Adj x y ∧ dK y < dK x := fun x hxK ↦ by
    obtain ⟨k₀, hk₀K, hk₀_dist⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (K.image (H.dist x)) (hK_ne.image (H.dist x)))
    obtain ⟨p, hp_len⟩ := hconn.exists_walk_length_eq_dist x k₀
    have hnn : ¬ p.Nil := Walk.not_nil_of_ne fun hEq ↦ hxK (hEq ▸ hk₀K)
    refine ⟨p.snd, p.adj_snd hnn, ?_⟩
    have hd_snd : dK p.snd ≤ H.dist p.snd k₀ := Finset.min'_le (K.image (H.dist p.snd))
      (H.dist p.snd k₀) (Finset.mem_image_of_mem (H.dist p.snd) hk₀K)
    have := H.dist_le p.tail; have := p.length_tail_add_one hnn
    have hplen : p.length = dK x := hp_len.trans hk₀_dist; omega
  let f : W → W := fun x ↦
    if hx : x ∈ K then z (next (Finset.mem_image.mp hx).choose) else (hex_step_off x hx).choose
  have hf_on_z : ∀ i : Fin m, f (z i) = z (next i) := fun i ↦ by
    have hzi : z i ∈ K := Finset.mem_image_of_mem z (Finset.mem_univ i)
    simp only [f, hzi, ↓reduceDIte, hz_inj (Finset.mem_image.mp hzi).choose_spec.2]
  have hf_adj : ∀ x : W, H.Adj x (f x) := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; rw [hf_on_z]; exact hz_adj i
    · simp only [f, hx, ↓reduceDIte]; exact (hex_step_off x hx).choose_spec.1
  have hdK_le : ∀ x : W, dK (f x) ≤ dK x := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [hf_on_z, hdK_zero_of_mem (Finset.mem_image_of_mem z (Finset.mem_univ _))]
      exact Nat.zero_le _
    · simp only [f, hx, ↓reduceDIte]; exact (hex_step_off x hx).choose_spec.2.le
  refine ⟨f, hf_adj, fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [hf_on_z, hf_on_z]; exact fun hEq ↦ hnext_ne i (hz_inj hEq)
  · have hlt : dK (f x) < dK x := by
      simp only [f, hx, ↓reduceDIte]; exact (hex_step_off x hx).choose_spec.2
    have hle2 : dK (f (f x)) < dK x := lt_of_le_of_lt (hdK_le (f x)) hlt
    intro hEq; rw [hEq] at hle2; exact lt_irrefl _ hle2

private lemma not_isTree_connectedComponent_of_not_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (T : G.TravelGroupoidOn) (hnc : ¬ G.Connected)
    (C : G.ConnectedComponent) : ¬ C.toSimpleGraph.IsTree := by
  obtain ⟨u₀, rfl⟩ := C.exists_rep; let C₀ := G.connectedComponentMk u₀
  have hex_out : ∃ v₀ : V, v₀ ∉ C₀ := by
    by_contra! hall; refine hnc (G.connected_iff_exists_forall_reachable.mpr ⟨u₀, fun v ↦ ?_⟩)
    exact ConnectedComponent.exact (hall v : G.connectedComponentMk v = C₀).symm
  obtain ⟨v₀, hv₀⟩ := hex_out
  have hne_v₀ : ∀ x : C₀, x.1 ≠ v₀ := fun x hEq ↦ hv₀ (by rw [← hEq]; exact x.2)
  have hmem_step : ∀ x : C₀, T x.1 v₀ ∈ C₀ := fun x ↦
    (C₀.mem_supp_congr_adj (T.adj_apply (hne_v₀ x))).mp x.2
  exact not_isTree_of_adj_of_apply_apply_ne (fun x ↦ ⟨T x.1 v₀, hmem_step x⟩)
    (fun x ↦ (C₀.toSimpleGraph_adj x.2 (hmem_step x)).mpr (T.adj_apply (hne_v₀ x)))
    (fun x hEq ↦ hne_v₀ x (T.eq_of_op_op_right (Subtype.ext_iff.mp hEq)))

/-- **Nebeský's existence theorem**: a finite simple graph `G` admits a travel groupoid if and only
if either `G` is connected, or `G` is disconnected and no connected component of `G` is a tree. -/
theorem nonempty_travelGroupoidOn_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nonempty G.TravelGroupoidOn ↔
      G.Connected ∨ (¬ G.Connected ∧ ∀ C : G.ConnectedComponent, ¬ C.toSimpleGraph.IsTree) := by
  refine ⟨fun ⟨T⟩ ↦ (em G.Connected).imp id fun hconn ↦
    ⟨hconn, not_isTree_connectedComponent_of_not_connected T hconn⟩, ?_⟩
  rintro (hconn | ⟨_, hall⟩)
  · exact ⟨hconn.nonempty_smoothTravelGroupoidOn.some.1⟩
  · classical
    have hexC : ∀ C : G.ConnectedComponent,
        ∃ (TC : C.toSimpleGraph.TravelGroupoidOn) (fC : C → C),
          (∀ x, C.toSimpleGraph.Adj x (fC x)) ∧ (∀ x, fC (fC x) ≠ x) := fun C ↦ by
      obtain ⟨TC, -⟩ := C.connected_toSimpleGraph.exists_isSmooth
      obtain ⟨fC, hadj, hne⟩ := exists_adj_and_apply_apply_ne_of_connected_of_not_isTree
        C.connected_toSimpleGraph (hall C)
      exact ⟨TC, fC, hadj, hne⟩
    let TC := fun C : G.ConnectedComponent ↦ (hexC C).choose
    let fC := fun C : G.ConnectedComponent ↦ (hexC C).choose_spec.choose
    have hfC_adj := fun C : G.ConnectedComponent ↦ (hexC C).choose_spec.choose_spec.1
    have hfC_ne := fun C : G.ConnectedComponent ↦ (hexC C).choose_spec.choose_spec.2
    have hself : ∀ u : V, u ∈ G.connectedComponentMk u :=
      fun _ ↦ ConnectedComponent.connectedComponentMk_mem
    let op : V → V → V := fun u v ↦
      if hv : v ∈ G.connectedComponentMk u then
        (TC (G.connectedComponentMk u) ⟨u, hself u⟩ ⟨v, hv⟩).1
      else (fC (G.connectedComponentMk u) ⟨u, hself u⟩).1
    have hop_comp : ∀ u v : V, G.connectedComponentMk (op u v) = G.connectedComponentMk u := by
      intro u v; by_cases hv : v ∈ G.connectedComponentMk u <;> simp only [op, hv, ↓reduceDIte]
      exacts [(TC _ ⟨u, hself u⟩ ⟨v, hv⟩).2, (fC _ ⟨u, hself u⟩).2]
    have hop_same : ∀ (C : G.ConnectedComponent) (x y : C), op x.1 y.1 = (TC C x y).1 := by
      intro C ⟨u, hu⟩ ⟨v, hv⟩; have hCu : G.connectedComponentMk u = C := hu
      subst hCu; simp [op, hv]
    have hop_diff : ∀ (C : G.ConnectedComponent) (x : C) {v : V},
        v ∉ C → op x.1 v = (fC C x).1 := by
      intro C ⟨u, hu⟩ v hv; have hCu : G.connectedComponentMk u = C := hu
      subst hCu; simp [op, hv]
    refine ⟨{
      op := op
      op_op_self := fun u v ↦ by
        let C := G.connectedComponentMk u; let x : C := ⟨u, hself u⟩
        by_cases hv : v ∈ C
        · change op (op x.1 (⟨v, hv⟩ : C).1) x.1 = x.1
          rw [hop_same C x ⟨v, hv⟩, hop_same C (TC C x ⟨v, hv⟩) x]
          exact congrArg Subtype.val ((TC C).op_op_self x ⟨v, hv⟩)
        · change op (op x.1 v) x.1 = x.1; rw [hop_diff C x hv, hop_same C (fC C x) x]
          have hadj : C.toSimpleGraph.Adj (fC C x) x := (hfC_adj C x).symm
          exact congrArg Subtype.val (((TC C).adj_iff hadj.ne).mp hadj)
      eq_of_op_op_right := fun {u v} h ↦ by
        let C := G.connectedComponentMk u; let x : C := ⟨u, hself u⟩
        by_cases hv : v ∈ C
        · change op (op x.1 (⟨v, hv⟩ : C).1) (⟨v, hv⟩ : C).1 = x.1 at h
          rw [hop_same C x ⟨v, hv⟩, hop_same C (TC C x ⟨v, hv⟩) ⟨v, hv⟩] at h
          exact congrArg Subtype.val ((TC C).eq_of_op_op_right (Subtype.ext h))
        · change op (op x.1 v) v = x.1 at h
          rw [hop_diff C x hv, hop_diff C (fC C x) hv] at h
          exact (hfC_ne C x (Subtype.ext h)).elim
      adj_iff := fun {u v} huv ↦ by
        let C := G.connectedComponentMk u; let x : C := ⟨u, hself u⟩
        by_cases hv : v ∈ C
        · let y : C := ⟨v, hv⟩
          have hxy : x ≠ y := fun hEq ↦ huv (congrArg Subtype.val hEq)
          change G.Adj x.1 y.1 ↔ op x.1 y.1 = y.1
          rw [hop_same C x y, ← C.toSimpleGraph_adj x.2 y.2, (TC C).adj_iff hxy, Subtype.ext_iff]
        · refine ⟨fun hadj ↦ False.elim (hv ?_), fun heq ↦ False.elim (hv ?_)⟩
          · exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm
          · change G.connectedComponentMk v = C; rw [← heq]; exact hop_comp u v }⟩

/-- On a finite nonempty forest (`G.IsAcyclic`), `G` admits a travel groupoid iff `G.Connected`. -/
theorem nonempty_travelGroupoidOn_of_isAcyclic_iff_connected {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) : Nonempty G.TravelGroupoidOn ↔ G.Connected := by
  rw [nonempty_travelGroupoidOn_iff]; refine ⟨?_, Or.inl⟩
  rintro (hconn | ⟨_, hall⟩)
  · exact hconn
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    exact (hall (G.connectedComponentMk v₀)
      (hG.isTree_connectedComponent (G.connectedComponentMk v₀))).elim

/-- **Edgeless graph corollary**: `⊥ : SimpleGraph V` admits a travel groupoid iff `Subsingleton V`
for finite nonempty `V`. -/
theorem nonempty_travelGroupoidOn_bot_iff {V : Type*} [Finite V] [Nonempty V] :
    Nonempty (⊥ : SimpleGraph V).TravelGroupoidOn ↔ Subsingleton V := by
  rw [nonempty_travelGroupoidOn_of_isAcyclic_iff_connected isAcyclic_bot]
  refine ⟨fun hconn ↦ ?_, fun _ ↦ .of_subsingleton⟩
  by_contra hns; have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hns
  exact not_connected_bot hconn

/-- Cardinality form of the edgeless graph corollary (`Fintype.card V = 1`). -/
theorem nonempty_travelGroupoidOn_bot_iff_card_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    Nonempty (⊥ : SimpleGraph V).TravelGroupoidOn ↔ Fintype.card V = 1 := by
  rw [nonempty_travelGroupoidOn_bot_iff, ← Fintype.card_le_one_iff_subsingleton]
  have : 0 < Fintype.card V := Fintype.card_pos; omega

end NebeskyExistence

/-! ### 5. Simple Smooth Travel Groupoids on Complete Bipartite Graphs -/

section CompleteBipartiteSmooth

/-- Every complete bipartite graph `G` (without finiteness assumptions on `V`) admits a travel
groupoid that is simultaneously simple and smooth. -/
theorem IsCompleteBipartite.exists_isSimple_and_isSmooth {V : Type*} {G : SimpleGraph V}
    (hG : G.IsCompleteBipartite) : ∃ T : G.TravelGroupoidOn, T.IsSimple ∧ T.IsSmooth := by
  classical
  rcases (isCompleteBipartite_iff G).mp hG with
    ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hdisj, hunion, hadj⟩
  let side : V → Bool := fun x ↦ decide (x ∈ A)
  have hmemB_iff : ∀ x : V, x ∈ B ↔ side x = false := fun x ↦
    ⟨fun hxB ↦ decide_eq_false (Set.disjoint_right.mp hdisj hxB),
      fun hfx ↦ (hunion ▸ Set.mem_univ x).resolve_left (of_decide_eq_false hfx)⟩
  have hadj_side : ∀ u v : V, G.Adj u v ↔ side u ≠ side v := fun u v ↦ by
    rw [hadj u v]; simp only [hmemB_iff, side]
    cases h₁ : decide (u ∈ A) <;> cases h₂ : decide (v ∈ A) <;>
      simp [of_decide_eq_true, of_decide_eq_false, h₁, h₂]
  let rep : Bool → V := fun b ↦ if b then b₀ else a₀
  have hside_rep_ne : ∀ b : Bool, side (rep b) ≠ b := fun b ↦ by
    cases b <;> simp [rep, side, ha₀, Set.disjoint_right.mp hdisj hb₀]
  let op : V → V → V := fun u v ↦
    if u = v then u else if side u ≠ side v then v else rep (side u)
  have hop_self : ∀ u : V, op u u = u := fun u ↦ by simp [op]
  have hop_cross : ∀ {u v : V}, side u ≠ side v → op u v = v := fun {u v} hs ↦ by
    have huv : u ≠ v := fun hEq ↦ hs (congrArg side hEq); simp [op, huv, hs]
  have hop_same : ∀ {u v : V}, u ≠ v → side u = side v → op u v = rep (side u) :=
    fun huv hs ↦ by simp [op, huv, hs]
  have hop_op_right : ∀ u v : V, op (op u v) v = v := fun u v ↦ by
    obtain rfl | huv := eq_or_ne u v
    · simp [hop_self]
    · by_cases hs : side u ≠ side v
      · rw [hop_cross hs, hop_self]
      · push Not at hs; rw [hop_same huv hs]; exact hop_cross (hs ▸ hside_rep_ne (side u))
  let T : G.TravelGroupoidOn :=
    { op := op
      op_op_self := fun u v ↦ by
        obtain rfl | huv := eq_or_ne u v
        · simp [hop_self]
        · by_cases hs : side u ≠ side v
          · rw [hop_cross hs, hop_cross hs.symm]
          · push Not at hs; rw [hop_same huv hs, hop_cross (hside_rep_ne (side u))]
      eq_of_op_op_right := fun h ↦ by rw [hop_op_right] at h; exact h.symm
      adj_iff := fun {u v} huv ↦ by
        rw [hadj_side]; refine ⟨hop_cross, fun heq hs_eq ↦ ?_⟩
        rw [hop_same huv hs_eq] at heq
        exact hside_rep_ne (side u) (heq.symm ▸ hs_eq.symm) }
  refine ⟨T, T.isSimple_iff.mpr fun u v hvu ↦ ?_, T.isSmooth_iff.mpr fun u v w huvw ↦ ?_⟩
  · have huv : u ≠ v := fun hEq ↦ hvu (hEq ▸ T.apply_self u)
    have hs_eq : side v = side u := by by_contra hs_ne; exact hvu (hop_cross hs_ne)
    change op u (op v u) = op u v
    rw [hop_same huv.symm hs_eq, hs_eq, hop_same huv hs_eq.symm,
      hop_cross (hside_rep_ne (side u)).symm]
  · obtain rfl | hvw := eq_or_ne v w
    · rw [T.apply_self]
    obtain rfl | huv := eq_or_ne u v
    · rw [T.apply_self] at huvw; exact (hvw (T.apply_eq_left_iff.mp huvw.symm)).elim
    obtain rfl | huw := eq_or_ne u w
    · rw [T.apply_self] at huvw; exact (hvw (T.apply_eq_left_iff.mp huvw).symm).elim
    change op u v = op u w at huvw; change op u (op w v) = op u v
    by_cases hsv : side u ≠ side v
    · rw [hop_cross hsv] at huvw ⊢
      by_cases hsw : side u ≠ side w
      · rw [hop_cross hsw] at huvw; exact (hvw huvw).elim
      · push Not at hsw
        rw [hop_cross (hsw ▸ hsv : side w ≠ side v)]; exact hop_cross hsv
    · push Not at hsv; rw [hop_same huv hsv] at huvw ⊢
      by_cases hsw : side u ≠ side w
      · rw [hop_cross (fun heq ↦ hsw (hsv.trans heq.symm) : side w ≠ side v)]
        exact hop_same huv hsv
      · push Not at hsw
        rw [hop_same hvw.symm (hsw.symm.trans hsv), ← hsw]
        exact hop_cross (hside_rep_ne (side u)).symm

/-- Every star graph `starGraph r` on a nontrivial vertex type admits a simple smooth travel
groupoid. -/
theorem exists_isSimple_and_isSmooth_starGraph {V : Type*} [Nontrivial V] (r : V) :
    ∃ T : (starGraph r).TravelGroupoidOn, T.IsSimple ∧ T.IsSmooth :=
  (isCompleteBipartite_starGraph r).exists_isSimple_and_isSmooth

end CompleteBipartiteSmooth

/-! ### 6. Geodetic Graphs and Nebeský's Diameter-Two Smoothness Theorem -/

section Geodetic

/-- A simple graph `G` is **geodetic** if `G` is connected and every pair of vertices `u, v : V` is
joined by a unique geodesic walk (`p.IsGeodesic`, i.e., `p.length = G.dist u v`). -/
@[expose] def IsGeodetic {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ u v : V, ∃! p : G.Walk u v, p.IsGeodesic

/-- Definitional expansion of `SimpleGraph.IsGeodetic`. -/
theorem isGeodetic_def {V : Type*} (G : SimpleGraph V) :
    G.IsGeodetic = (G.Connected ∧ ∀ u v : V, ∃! p : G.Walk u v, p.IsGeodesic) := rfl

@[simp, grind =]
theorem isGeodetic_iff {V : Type*} {G : SimpleGraph V} :
    G.IsGeodetic ↔ G.Connected ∧ ∀ u v : V, ∃! p : G.Walk u v, p.IsGeodesic := Iff.rfl

/-- Every geodetic graph is connected. -/
theorem IsGeodetic.connected {V : Type*} {G : SimpleGraph V} (hG : G.IsGeodetic) : G.Connected :=
  hG.1

namespace TravelGroupoidOn

/-- A bundled travel groupoid `T : G.TravelGroupoidOn` is **proper** if every step from `u` toward a
distinct target `v` strictly reduces graph distance by `1` (`G.dist (T u v) v + 1 = G.dist u v`). -/
@[expose] def IsProper {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) : Prop :=
  ∀ u v : V, u ≠ v → G.dist (T u v) v + 1 = G.dist u v

/-- Definitional expansion of `SimpleGraph.TravelGroupoidOn.IsProper`. -/
theorem isProper_def {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) :
    T.IsProper = (∀ u v : V, u ≠ v → G.dist (T u v) v + 1 = G.dist u v) := rfl

@[simp, grind =]
theorem isProper_iff {V : Type*} {G : SimpleGraph V} {T : G.TravelGroupoidOn} :
    T.IsProper ↔ ∀ u v : V, u ≠ v → G.dist (T u v) v + 1 = G.dist u v := Iff.rfl

/-- On a connected graph `G`, iterating a proper travel groupoid `T` for `G.dist u v` steps reaches
`v`. -/
theorem IsProper.iter_dist_eq_right {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {T : G.TravelGroupoidOn} (hT : T.IsProper) (u v : V) : T.iter u v (G.dist u v) = v := by
  suffices ∀ (n : ℕ) (x : V), G.dist x v = n → T.iter x v n = v from this (G.dist u v) u rfl
  intro n; induction n with
  | zero => intro x hx; cases hconn.dist_eq_zero_iff.mp hx; rfl
  | succ m ih =>
    intro x hx; have hxv : x ≠ v := by rintro rfl; simp at hx
    rw [show m + 1 = 1 + m by omega, TravelGroupoidOn.iter_def, @travelIter_add V T.toMul x v 1 m]
    exact ih (T x v) (by have := hT x v hxv; omega)

/-- Every proper travel groupoid on a connected graph is non-confusing. -/
theorem IsProper.isNonConfusing {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {T : G.TravelGroupoidOn} (hT : T.IsProper) : T.IsNonConfusing :=
  @isNonConfusingTravelGroupoid_of_forall_exists_travelIter_eq V T.toMul T.toMul_isTravelGroupoid
    fun u v huv ↦ ⟨G.dist u v, hconn.pos_dist_of_ne huv, hT.iter_dist_eq_right hconn u v⟩

end TravelGroupoidOn

namespace IsGeodetic
variable {V : Type*} {G : SimpleGraph V}

private noncomputable def geodWalk (hG : G.IsGeodetic) (u v : V) : G.Walk u v :=
  (hG.2 u v).choose

private lemma geodWalk_isGeodesic (hG : G.IsGeodetic) (u v : V) : (geodWalk hG u v).IsGeodesic :=
  (hG.2 u v).choose_spec.1

private lemma eq_geodWalk_of_isGeodesic (hG : G.IsGeodetic) {u v : V} {p : G.Walk u v}
    (hp : p.IsGeodesic) : p = geodWalk hG u v := (hG.2 u v).choose_spec.2 p hp

private lemma geodWalk_self (hG : G.IsGeodetic) (u : V) : geodWalk hG u u = Walk.nil :=
  (eq_geodWalk_of_isGeodesic hG (Walk.isGeodesic_iff.mpr (by simp))).symm

private lemma geodWalk_of_adj (hG : G.IsGeodetic) {u v : V} (hadj : G.Adj u v) :
    geodWalk hG u v = Walk.cons hadj Walk.nil :=
  (eq_geodWalk_of_isGeodesic hG
    (Walk.isGeodesic_iff.mpr (by simp [G.dist_eq_one_iff_adj.mpr hadj]))).symm

private lemma geodWalk_reverse (hG : G.IsGeodetic) (u v : V) :
    (geodWalk hG u v).reverse = geodWalk hG v u :=
  eq_geodWalk_of_isGeodesic hG (geodWalk_isGeodesic hG u v).reverse

private lemma geodWalk_tail (hG : G.IsGeodetic) {u v : V} (hnn : ¬ (geodWalk hG u v).Nil) :
    (geodWalk hG u v).tail = geodWalk hG (geodWalk hG u v).snd v :=
  eq_geodWalk_of_isGeodesic hG ((geodWalk_isGeodesic hG u v).subwalk
    ⟨Walk.cons ((geodWalk hG u v).adj_snd hnn) Walk.nil, Walk.nil,
      by simpa using ((geodWalk hG u v).cons_tail_eq hnn).symm⟩)

/-- The canonical **proper travel groupoid** on a geodetic simple graph `G`, sending `(u, u)` to
`u` and `(u, v)` (`u ≠ v`) to the first neighbor `(hG.2 u v).choose.getVert 1` along the unique
`u`–`v` geodesic walk in `G`. -/
noncomputable def properTravelGroupoidOn (hG : G.IsGeodetic) : G.TravelGroupoidOn :=
  travelGroupoidOnOfCanonicalPaths (geodWalk hG) (fun u v ↦ (geodWalk_isGeodesic hG u v).isPath)
    (geodWalk_of_adj hG) (fun hnn ↦ geodWalk_tail hG hnn)

/-- Evaluation of `IsGeodetic.properTravelGroupoidOn` on distinct vertices `u ≠ v`. -/
theorem properTravelGroupoidOn_apply_of_ne (hG : G.IsGeodetic) {u v : V} (huv : u ≠ v) :
    hG.properTravelGroupoidOn u v = ((hG.2 u v).choose).getVert 1 :=
  canonicalPathOp_of_ne (geodWalk hG) huv

/-- The canonical travel groupoid `hG.properTravelGroupoidOn` on a geodetic graph is proper. -/
theorem isProper_properTravelGroupoidOn (hG : G.IsGeodetic) :
    hG.properTravelGroupoidOn.IsProper := by
  intro u v huv; have hnn : ¬ (geodWalk hG u v).Nil := Walk.not_nil_of_ne huv
  rw [hG.properTravelGroupoidOn_apply_of_ne huv]
  change G.dist (geodWalk hG u v).snd v + 1 = G.dist u v
  rw [← Walk.isGeodesic_iff.mp (geodWalk_isGeodesic hG (geodWalk hG u v).snd v),
    ← geodWalk_tail hG hnn, (geodWalk hG u v).length_tail_add_one hnn,
    Walk.isGeodesic_iff.mp (geodWalk_isGeodesic hG u v)]

/-- Uniqueness of the proper travel groupoid on a geodetic graph: `T.IsProper` holds iff
`T = hG.properTravelGroupoidOn`. -/
theorem isProper_iff_eq_properTravelGroupoidOn (hG : G.IsGeodetic) (T : G.TravelGroupoidOn) :
    T.IsProper ↔ T = hG.properTravelGroupoidOn := by
  refine ⟨fun hT ↦ TravelGroupoidOn.ext_apply fun u v ↦ ?_,
    fun hEq ↦ hEq ▸ hG.isProper_properTravelGroupoidOn⟩
  obtain rfl | huv := eq_or_ne u v
  · rw [T.apply_self, hG.properTravelGroupoidOn.apply_self]
  · let p : G.Walk u v := Walk.cons (T.adj_apply huv) (geodWalk hG (T u v) v)
    have hp_geod : p.IsGeodesic := by
      rw [Walk.isGeodesic_iff, Walk.length_cons,
        Walk.isGeodesic_iff.mp (geodWalk_isGeodesic hG (T u v) v), hT u v huv]
    rw [hG.properTravelGroupoidOn_apply_of_ne huv]
    simpa [p, geodWalk] using congrArg (fun q ↦ q.getVert 1) (eq_geodWalk_of_isGeodesic hG hp_geod)

/-- The proper travel groupoid on any geodetic graph is non-confusing. -/
theorem isNonConfusing_properTravelGroupoidOn (hG : G.IsGeodetic) :
    hG.properTravelGroupoidOn.IsNonConfusing :=
  hG.isProper_properTravelGroupoidOn.isNonConfusing hG.connected

/-- The proper travel groupoid on any geodetic graph is simple (`(t3)`). -/
theorem isSimple_properTravelGroupoidOn (hG : G.IsGeodetic) :
    hG.properTravelGroupoidOn.IsSimple :=
  (canonicalPaths_isSimple_and_isNonConfusing (geodWalk hG)
    (fun u v ↦ (geodWalk_isGeodesic hG u v).isPath) (geodWalk_self hG)
    (geodWalk_of_adj hG) (geodWalk_reverse hG) (fun hnn ↦ geodWalk_tail hG hnn)).1

/-- **Nebeský's diameter-two smoothness theorem**: if `G` is a geodetic simple graph of extended
diameter `G.ediam ≤ 2`, then its proper travel groupoid `hG.properTravelGroupoidOn` is smooth. -/
theorem isSmooth_properTravelGroupoidOn_of_ediam_le_two (hG : G.IsGeodetic) (hd : G.ediam ≤ 2) :
    hG.properTravelGroupoidOn.IsSmooth := by
  let T := hG.properTravelGroupoidOn; have hT := hG.isProper_properTravelGroupoidOn
  have hdist_le_two : ∀ x y : V, G.dist x y ≤ 2 := fun x y ↦ by
    simpa [SimpleGraph.dist] using ENat.toNat_le_toNat (ediam_le_iff.mp hd x y) (by simp)
  rw [T.isSmooth_iff]; intro u v w huvw
  obtain rfl | hvw := eq_or_ne v w
  · rw [T.apply_self]
  obtain rfl | huv := eq_or_ne u v
  · rw [T.apply_self] at huvw; exact (hvw (T.apply_eq_left_iff.mp huvw.symm)).elim
  obtain rfl | huw := eq_or_ne u w
  · rw [T.apply_self] at huvw; exact (hvw (T.apply_eq_left_iff.mp huvw).symm).elim
  obtain ⟨z, hzv_eq⟩ : ∃ z, T u v = z := ⟨_, rfl⟩
  have hzw_eq : T u w = z := huvw.symm.trans hzv_eq
  have hadj_uz : G.Adj u z := hzv_eq ▸ T.adj_apply huv
  have hzv_le : G.dist z v ≤ 1 := by
    have h1 := hT u v huv; rw [hzv_eq] at h1; have := hdist_le_two u v; omega
  have hzw_le : G.dist z w ≤ 1 := by
    have h1 := hT u w huw; rw [hzw_eq] at h1; have := hdist_le_two u w; omega
  have hzv_cases : z = v ∨ G.Adj z v := (Nat.le_one_iff_eq_zero_or_eq_one.mp hzv_le).imp
    hG.connected.dist_eq_zero_iff.mp G.dist_eq_one_iff_adj.mp
  have hzw_cases : z = w ∨ G.Adj z w := (Nat.le_one_iff_eq_zero_or_eq_one.mp hzw_le).imp
    hG.connected.dist_eq_zero_iff.mp G.dist_eq_one_iff_adj.mp
  rw [hzv_eq]
  rcases hzv_cases with rfl | hadj_zv <;> rcases hzw_cases with hzw | hadj_zw
  · exact (hvw hzw).elim
  · rw [(T.adj_iff hvw.symm).mp hadj_zw.symm, hzv_eq]
  · subst hzw; rw [(T.adj_iff hvw.symm).mp hadj_zv, hzv_eq]
  · by_cases hadj_wv : G.Adj w v
    · rw [(T.adj_iff hvw.symm).mp hadj_wv, hzv_eq]
    · have hdist_wv : G.dist w v = 2 := by
        have := hdist_le_two w v; have := hG.connected.pos_dist_of_ne hvw.symm
        have : G.dist w v ≠ 1 := fun h1 ↦ hadj_wv (G.dist_eq_one_iff_adj.mp h1); omega
      let p : G.Walk w v := Walk.cons hadj_zw.symm (Walk.cons hadj_zv Walk.nil)
      have hp_eq : p = geodWalk hG w v :=
        eq_geodWalk_of_isGeodesic hG (Walk.isGeodesic_iff.mpr (by simp [p, hdist_wv]))
      have hTw : T w v = z := by
        rw [hG.properTravelGroupoidOn_apply_of_ne hvw.symm]
        simpa [p, geodWalk] using (congrArg (fun q ↦ q.getVert 1) hp_eq).symm
      rw [hTw, (T.adj_iff hadj_uz.ne).mp hadj_uz]

/-- On a geodetic graph with `G.ediam ≤ 2`, any proper travel groupoid `T` on `G` is smooth. -/
theorem isSmooth_of_isProper_of_ediam_le_two (hG : G.IsGeodetic) (hd : G.ediam ≤ 2)
    {T : G.TravelGroupoidOn} (hT : T.IsProper) : T.IsSmooth :=
  (hG.isProper_iff_eq_properTravelGroupoidOn T).mp hT ▸
    hG.isSmooth_properTravelGroupoidOn_of_ediam_le_two hd

/-- On a finite geodetic graph with `G.diam ≤ 2`, the proper travel groupoid is smooth. -/
theorem isSmooth_properTravelGroupoidOn_of_diam_le_two [Finite V] (hG : G.IsGeodetic)
    (hd : G.diam ≤ 2) : hG.properTravelGroupoidOn.IsSmooth := by
  have : Nonempty V := hG.connected.nonempty
  have hed : G.ediam = G.diam :=
    (natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hG.connected)).symm
  exact hG.isSmooth_properTravelGroupoidOn_of_ediam_le_two (hed ▸ by exact_mod_cast hd)

/-- On a finite geodetic graph with `G.diam ≤ 2`, any proper travel groupoid on `G` is smooth. -/
theorem isSmooth_of_isProper_of_diam_le_two [Finite V] (hG : G.IsGeodetic) (hd : G.diam ≤ 2)
    {T : G.TravelGroupoidOn} (hT : T.IsProper) : T.IsSmooth :=
  (hG.isProper_iff_eq_properTravelGroupoidOn T).mp hT ▸
    hG.isSmooth_properTravelGroupoidOn_of_diam_le_two hd

/-- On a finite geodetic graph with `G.diam = 2`, the proper travel groupoid is smooth. -/
theorem isSmooth_properTravelGroupoidOn_of_diam_eq_two [Finite V] (hG : G.IsGeodetic)
    (hd : G.diam = 2) : hG.properTravelGroupoidOn.IsSmooth :=
  hG.isSmooth_properTravelGroupoidOn_of_diam_le_two hd.le

/-- On a finite geodetic graph with `G.diam = 2`, any proper travel groupoid on `G` is smooth. -/
theorem isSmooth_of_isProper_of_diam_eq_two [Finite V] (hG : G.IsGeodetic) (hd : G.diam = 2)
    {T : G.TravelGroupoidOn} (hT : T.IsProper) : T.IsSmooth :=
  hG.isSmooth_of_isProper_of_diam_le_two hd.le hT

end IsGeodetic
end Geodetic

/-! ### 7. Concrete Nontrivial Witness: The Five-Cycle `cycleGraph 5` -/

section CycleGraphFive

private lemma cycleGraph_five_mid_eq {u m v : Fin 5} (h₁ : (cycleGraph 5).Adj u m)
    (h₂ : (cycleGraph 5).Adj m v) (hvu : v - u = 2) : m = u + 1 := by
  revert u m v; decide

private lemma cycleGraph_five_of_sub_eq_two {u v : Fin 5} (hvu : v - u = 2) :
    (cycleGraph 5).dist u v = 2 ∧ ∃! p : (cycleGraph 5).Walk u v, p.IsGeodesic := by
  have hconn : (cycleGraph 5).Connected := connected_cycleGraph_add_one (n := 4)
  obtain ⟨hne, hnadj, ha₁, ha₂⟩ : u ≠ v ∧ ¬ (cycleGraph 5).Adj u v ∧
      (cycleGraph 5).Adj u (u + 1) ∧ (cycleGraph 5).Adj (u + 1) v := by revert u v hvu; decide
  let w₀ : (cycleGraph 5).Walk u v := Walk.cons ha₁ (Walk.cons ha₂ Walk.nil)
  have hd_le : (cycleGraph 5).dist u v ≤ 2 := (cycleGraph 5).dist_le w₀
  have hd_pos : 0 < (cycleGraph 5).dist u v := hconn.pos_dist_of_ne hne
  have hd_ne1 : (cycleGraph 5).dist u v ≠ 1 :=
    fun h1 ↦ hnadj ((cycleGraph 5).dist_eq_one_iff_adj.mp h1)
  have hd : (cycleGraph 5).dist u v = 2 := by omega
  refine ⟨hd, w₀, Walk.isGeodesic_iff.mpr (by simp [w₀, hd]), fun p hp ↦ ?_⟩
  have hlen : p.length = 2 := hd ▸ Walk.isGeodesic_iff.mp hp
  cases p with
  | nil => simp at hlen
  | @cons _ m _ h₁ q =>
    cases q with
    | nil => simp at hlen
    | cons h₂ r =>
      cases r with
      | nil => cases cycleGraph_five_mid_eq h₁ h₂ hvu; rfl
      | cons _ _ => simp at hlen

private lemma cycleGraph_five_dist_and_unique (u v : Fin 5) :
    (cycleGraph 5).dist u v ≤ 2 ∧ ∃! p : (cycleGraph 5).Walk u v, p.IsGeodesic := by
  have hcases : u = v ∨ (cycleGraph 5).Adj u v ∨ v - u = 2 ∨ u - v = 2 := by revert u v; decide
  rcases hcases with rfl | hadj | hvu | huv
  · refine ⟨by simp, Walk.nil, Walk.isGeodesic_iff.mpr (by simp), fun p hp ↦ ?_⟩
    have hlen : p.length = 0 := by simpa using Walk.isGeodesic_iff.mp hp
    cases p with | nil => rfl | cons _ _ => simp at hlen
  · have hd := (cycleGraph 5).dist_eq_one_iff_adj.mpr hadj
    refine ⟨by omega, Walk.cons hadj Walk.nil,
      Walk.isGeodesic_iff.mpr (by simp [hd]), fun p hp ↦ ?_⟩
    have hlen : p.length = 1 := hd ▸ Walk.isGeodesic_iff.mp hp
    cases p with
    | nil => simp at hlen
    | cons _ q => cases q with | nil => rfl | cons _ _ => simp at hlen
  · obtain ⟨hd, hu⟩ := cycleGraph_five_of_sub_eq_two hvu; exact ⟨hd.le, hu⟩
  · obtain ⟨hd, p₀, hp₀, hp₀_uniq⟩ := cycleGraph_five_of_sub_eq_two huv
    refine ⟨by rw [dist_comm]; exact hd.le, p₀.reverse, hp₀.reverse, fun p hp ↦ ?_⟩
    simpa using congrArg Walk.reverse (hp₀_uniq p.reverse (Walk.IsGeodesic.reverse hp))

/-- The five-cycle `cycleGraph 5` on `Fin 5` is a geodetic simple graph. -/
theorem isGeodetic_cycleGraph_five : (cycleGraph 5).IsGeodetic :=
  ⟨connected_cycleGraph_add_one (n := 4), fun u v ↦ (cycleGraph_five_dist_and_unique u v).2⟩

/-- The proper travel groupoid on `cycleGraph 5` is smooth. -/
theorem isSmooth_properTravelGroupoidOn_cycleGraph_five :
    isGeodetic_cycleGraph_five.properTravelGroupoidOn.IsSmooth :=
  isGeodetic_cycleGraph_five.isSmooth_properTravelGroupoidOn_of_diam_eq_two diam_cycleGraph_five

/-- The proper travel groupoid on `cycleGraph 5` is simple. -/
theorem isSimple_properTravelGroupoidOn_cycleGraph_five :
    isGeodetic_cycleGraph_five.properTravelGroupoidOn.IsSimple :=
  isGeodetic_cycleGraph_five.isSimple_properTravelGroupoidOn

/-- Concrete `[Nontrivial]` witness on `Fin 5`: `cycleGraph 5` is a geodetic graph of diameter `2`
whose unique proper travel groupoid is simultaneously simple, smooth, and non-confusing. -/
theorem exists_isProper_isSimple_isSmooth_cycleGraph_five :
    ∃ T : (cycleGraph 5).TravelGroupoidOn,
      T.IsProper ∧ T.IsSimple ∧ T.IsSmooth ∧ T.IsNonConfusing :=
  ⟨isGeodetic_cycleGraph_five.properTravelGroupoidOn,
    isGeodetic_cycleGraph_five.isProper_properTravelGroupoidOn,
    isSimple_properTravelGroupoidOn_cycleGraph_five,
    isSmooth_properTravelGroupoidOn_cycleGraph_five,
    isSmooth_properTravelGroupoidOn_cycleGraph_five.isNonConfusing⟩

end CycleGraphFive

end SimpleGraph
