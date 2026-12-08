module

public import PaperLib.Combinatorics.DigitalTopology.HyperspaceConnectivity
public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Cycles, Extended Circumference, Domination, and Diameter in Digital Hyperspaces

Graph invariants for full digital hyperspaces `(2^X, \kappa')` (`SimpleGraph.hyperspaceGraph`) and
connected digital hyperspaces `K(X, \kappa')` (`SimpleGraph.connectedHyperspace`) over simple
graphs `SimpleGraph V`:
1. Extended circumference `SimpleGraph.ecircumference` valued in `ℕ∞` (dual to Mathlib's
   `SimpleGraph.egirth`), avoiding unbounded-supremum truncation on infinite graphs, together with
   acyclicity characterization (`ecircumference_eq_zero_iff`,
   `ecircumference_eq_zero_of_isAcyclic`), finite vertex-cardinality upper bounds and attainment
   (`ecircumference_le_natCard`, `ecircumference_ne_top_of_finite`,
   `exists_isCycle_length_eq_ecircumference_of_finite`), subgraph-containment monotonicity
   (`IsContained.ecircumference_le`), and graph-isomorphism invariance (`Iso.ecircumference_eq`).
2. Existence of `3`-cycles and `6`-cycles in `SimpleGraph.connectedHyperspace`
   (`exists_isCycle_length_three_connectedHyperspace_iff`,
   `egirth_connectedHyperspace_eq_three_iff`, `girth_connectedHyperspace_eq_three_iff`,
   `exists_isCycle_length_six_connectedHyperspace`), non-adjacency of singletons for non-adjacent
   vertices (`not_connectedHyperspace_adj_singletons_of_not_adj`), and the resulting lower bounds
   on `ecircumference` (`six_le_ecircumference_connectedHyperspace`,
   `six_le_toNat_ecircumference_connectedHyperspace`).
3. Reflexive-adjacency characterization of dominating sets
   (`isDominatingSet_iff_forall_exists_adjOrEq`) and the equivalence between dominating `G` by `D`
   and dominating `G.hyperspaceGraph` by `{ A : NonemptyFinset V | (A.toSet ∩ D).Nonempty }`
   (`hyperspaceGraph_isDominatingSet_iff`).
4. Distance, eccentricity, radius, and diameter bounds in `G.connectedHyperspace`
   (`connectedHyperspace_dist_le_add_eccent`, `diam_connectedHyperspace_lt`,
   `diam_connectedHyperspace_le`) together with the singleton boundary sharpness witness on `Fin 1`
   (`not_diam_connectedHyperspace_lt_singleton_witness`) and a joint concrete witness on
   `pathGraph 3` (`connectedHyperspace_invariants_pathGraph_three_witness`).

## Main declarations

- `ecircumference`, `ecircumference_def`, `ecircumference_le_iff`,
  `Walk.IsCycle.length_le_ecircumference`, `ecircumference_eq_zero_iff`,
  `ecircumference_eq_zero_of_isAcyclic`, `three_le_ecircumference`,
  `ecircumference_le_natCard`, `ecircumference_ne_top_of_finite`,
  `natCast_toNat_ecircumference_of_finite`,
  `exists_isCycle_length_eq_ecircumference_of_finite`, `IsContained.ecircumference_le`,
  `Iso.ecircumference_eq`.
- `exists_isCycle_length_three_connectedHyperspace_iff`,
  `egirth_connectedHyperspace_eq_three_iff`, `girth_connectedHyperspace_eq_three_iff`,
  `not_connectedHyperspace_adj_singletons_of_not_adj`,
  `exists_isCycle_length_six_connectedHyperspace`, `six_le_ecircumference_connectedHyperspace`,
  `six_le_toNat_ecircumference_connectedHyperspace`.
- `isDominatingSet_iff_forall_exists_adjOrEq`, `hyperspaceGraph_isDominatingSet_iff`.
- `connectedHyperspace_dist_le_add_eccent`, `diam_connectedHyperspace_lt`,
  `diam_connectedHyperspace_le`, `not_diam_connectedHyperspace_lt_singleton_witness`.
- `connectedHyperspace_invariants_pathGraph_three_witness`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Extended Circumference -/

section ExtendedCircumference

variable {V W : Type*}

/-- The extended circumference of a simple graph `G` in `ℕ∞` (dual to `SimpleGraph.egirth`),
defined as the supremum of the lengths of cycles in `G` (`0` when `G` is acyclic, and `⊤` when
cycle lengths are unbounded). -/
noncomputable def ecircumference (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (a : V) (w : G.Walk a a) (_ : w.IsCycle), (w.length : ℕ∞)

/-- Definitional expansion of `SimpleGraph.ecircumference`. -/
theorem ecircumference_def (G : SimpleGraph V) :
    G.ecircumference = ⨆ (a : V) (w : G.Walk a a) (_ : w.IsCycle), (w.length : ℕ∞) := rfl

/-- `G.ecircumference ≤ n` holds if and only if every cycle in `G` has length at most `n`. -/
@[grind =]
theorem ecircumference_le_iff {G : SimpleGraph V} {n : ℕ∞} :
    G.ecircumference ≤ n ↔ ∀ (a : V) (w : G.Walk a a), w.IsCycle → (w.length : ℕ∞) ≤ n := by
  simp [ecircumference]

/-- Every cycle in `G` has length at most `G.ecircumference`. -/
theorem Walk.IsCycle.length_le_ecircumference {G : SimpleGraph V} {a : V} {w : G.Walk a a}
    (h : w.IsCycle) : (w.length : ℕ∞) ≤ G.ecircumference :=
  ecircumference_le_iff.mp le_rfl a w h

@[simp, grind =]
theorem ecircumference_eq_zero_iff {G : SimpleGraph V} :
    G.ecircumference = 0 ↔ G.IsAcyclic := by
  rw [← nonpos_iff_eq_zero, ecircumference_le_iff, isAcyclic_iff_forall_not_isCycle]
  refine forall_congr' fun a ↦ forall_congr' fun w ↦ ⟨fun h hw ↦ ?_, fun h hw ↦ False.elim (h hw)⟩
  have h3 : (3 : ℕ∞) ≤ (w.length : ℕ∞) := Nat.cast_le.mpr hw.three_le_length
  exact absurd (h3.trans (h hw)) (by decide)

/-- Every acyclic simple graph has extended circumference `0`. -/
theorem ecircumference_eq_zero_of_isAcyclic {G : SimpleGraph V} (h : G.IsAcyclic) :
    G.ecircumference = 0 :=
  ecircumference_eq_zero_iff.mpr h

/-- Every non-acyclic simple graph has extended circumference at least `3`. -/
theorem three_le_ecircumference {G : SimpleGraph V} (h : ¬ G.IsAcyclic) :
    (3 : ℕ∞) ≤ G.ecircumference := by
  rw [isAcyclic_iff_forall_not_isCycle] at h
  push Not at h
  obtain ⟨a, w, hw⟩ := h
  exact (Nat.cast_le.mpr hw.three_le_length).trans hw.length_le_ecircumference

/-- On a finite vertex type, `G.ecircumference` is at most `(Nat.card V : ℕ∞)`. -/
theorem ecircumference_le_natCard [Finite V] (G : SimpleGraph V) :
    G.ecircumference ≤ (Nat.card V : ℕ∞) := by
  cases nonempty_fintype V
  classical
  rw [ecircumference_le_iff]
  intro a w hw
  have hlen : w.support.tail.length = w.length := by
    rw [List.length_tail, w.length_support, Nat.add_sub_cancel]
  refine Nat.cast_le.mpr ?_
  rw [← hlen, ← List.toFinset_card_of_nodup hw.support_nodup, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

/-- On a finite vertex type, `G.ecircumference` is never `⊤`. -/
theorem ecircumference_ne_top_of_finite [Finite V] (G : SimpleGraph V) :
    G.ecircumference ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top (Nat.card V)) (ecircumference_le_natCard G)

/-- On a finite vertex type, `(G.ecircumference.toNat : ℕ∞)` agrees with `G.ecircumference`. -/
theorem natCast_toNat_ecircumference_of_finite [Finite V] (G : SimpleGraph V) :
    (G.ecircumference.toNat : ℕ∞) = G.ecircumference :=
  ENat.natCast_toNat_eq_self.mpr (ecircumference_ne_top_of_finite G)

/-- Every finite non-acyclic simple graph contains a cycle whose length attains
`G.ecircumference`. -/
theorem exists_isCycle_length_eq_ecircumference_of_finite [Finite V] {G : SimpleGraph V}
    (h : ¬ G.IsAcyclic) :
    ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ (w.length : ℕ∞) = G.ecircumference := by
  let S₀ : Set ℕ := { m : ℕ | ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = m }
  have hbdd : BddAbove S₀ :=
    ⟨Nat.card V, fun _ ⟨_, _, hw, hm⟩ ↦
      hm ▸ Nat.cast_le.mp (hw.length_le_ecircumference.trans (ecircumference_le_natCard G))⟩
  rw [isAcyclic_iff_forall_not_isCycle] at h
  push Not at h
  obtain ⟨a₀, w₀, hw₀⟩ := h
  obtain ⟨a, w, hw, hm⟩ := Nat.sSup_mem (s := S₀) ⟨w₀.length, a₀, w₀, hw₀, rfl⟩ hbdd
  refine ⟨a, w, hw, le_antisymm hw.length_le_ecircumference ?_⟩
  rw [ecircumference_le_iff, hm]
  exact fun b p hp ↦ Nat.cast_le.mpr (le_csSup hbdd ⟨b, p, hp, rfl⟩)

/-- Subgraph containment `G ⊑ H` is monotone for `SimpleGraph.ecircumference`. -/
theorem IsContained.ecircumference_le {G : SimpleGraph V} {H : SimpleGraph W} (h : G ⊑ H) :
    G.ecircumference ≤ H.ecircumference := by
  obtain ⟨f⟩ := h
  rw [ecircumference_le_iff]
  intro a w hw
  rw [← w.length_map f.toHom]
  exact (hw.map f.injective).length_le_ecircumference

/-- Graph isomorphisms preserve `SimpleGraph.ecircumference`. -/
theorem Iso.ecircumference_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.ecircumference = H.ecircumference :=
  le_antisymm e.isContained.ecircumference_le e.isContained'.ecircumference_le

end ExtendedCircumference

/-! ### 2. Cycles, Girth, and Circumference in Connected Digital Hyperspaces -/

section Cycles

variable {V : Type*}

private lemma isCycle_three {W : Type*} {H : SimpleGraph W} {a₀ a₁ a₂ : W}
    (h01 : H.Adj a₀ a₁) (h12 : H.Adj a₁ a₂) (h20 : H.Adj a₂ a₀) :
    (Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h12.ne, h01.ne.symm⟩, h20.ne⟩
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    rintro (h | h)
    · exact h.elim (fun ⟨_, h'⟩ ↦ h12.ne h') (fun ⟨h', _⟩ ↦ h20.ne h'.symm)
    · exact h.elim (fun ⟨h', _⟩ ↦ h20.ne h'.symm) (fun ⟨_, h'⟩ ↦ h12.ne h')

private lemma isCycle_six {W : Type*} {H : SimpleGraph W} {a₀ a₁ a₂ a₃ a₄ a₅ : W}
    (h01 : H.Adj a₀ a₁) (h12 : H.Adj a₁ a₂) (h23 : H.Adj a₂ a₃)
    (h34 : H.Adj a₃ a₄) (h45 : H.Adj a₄ a₅) (h50 : H.Adj a₅ a₀)
    (hnodup : [a₀, a₁, a₂, a₃, a₄, a₅].Nodup) :
    (Walk.cons h01 (Walk.cons h12 (Walk.cons h23
      (Walk.cons h34 (Walk.cons h45 (Walk.cons h50 Walk.nil)))))).IsCycle := by
  rw [List.nodup_cons] at hnodup
  obtain ⟨ha₀, hnodup₁⟩ := hnodup
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    change ([a₁, a₂, a₃, a₄, a₅] ++ [a₀]).Nodup
    exact List.nodup_append.mpr ⟨hnodup₁, List.nodup_singleton a₀,
      fun x hx y hy hxy ↦ ha₀ ((List.mem_singleton.mp hy ▸ hxy) ▸ hx)⟩
  · have ha₁₅ : a₁ ≠ a₅ := by
      rw [List.nodup_cons] at hnodup₁
      exact fun h ↦ hnodup₁.1 (by simp [h])
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h) <;> rw [Sym2.eq_iff] at h
    · exact ha₀ (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
    · exact ha₀ (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
    · exact ha₀ (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
    · exact ha₀ (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
    · rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ha₀ (by simp)
      · exact ha₁₅ rfl

private lemma adj_of_eq_insert_connectedSubset {G : SimpleGraph V} {Q R : G.connectedSubset}
    {q z : V} (hq : q ∈ Q.1) (hz : z ∉ Q.1) (hqz : G.Adj q z) (hR : R.1 = Insert.insert z Q.1) :
    G.connectedHyperspace.Adj Q R := by
  rw [connectedHyperspace_adj, hyperspaceGraph_adj, hyperspaceAdj_iff]
  refine ⟨fun hEq ↦ hz ?_, fun a ha ↦ ⟨a, ?_, adjOrEq_refl G a⟩, fun b hb ↦ ?_⟩
  · rw [hEq, hR]
    exact NonemptyFinset.mem_insert.mpr (Or.inl rfl)
  · rw [hR]
    exact NonemptyFinset.mem_insert.mpr (Or.inr ha)
  · rw [hR, NonemptyFinset.mem_insert] at hb
    rcases hb with rfl | hbQ
    · exact ⟨q, hq, adjOrEq_iff.mpr (Or.inl hqz.symm)⟩
    · exact ⟨b, hbQ, adjOrEq_refl G b⟩

private lemma exists_adj_of_connectedHyperspace_adj {G : SimpleGraph V} {A B : G.connectedSubset}
    (hadj : G.connectedHyperspace.Adj A B) : ∃ x y : V, G.Adj x y := by
  obtain ⟨hne, hAB, hBA⟩ :=
    hyperspaceAdj_iff.mp (hyperspaceGraph_adj.mp (connectedHyperspace_adj.mp hadj))
  by_contra hno
  push Not at hno
  refine hne (NonemptyFinset.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
  · obtain ⟨b, hb, hzb⟩ := hAB z hz
    exact (adjOrEq_iff.mp hzb).elim (fun h ↦ False.elim (hno z b h)) (fun hEq ↦ hEq ▸ hb)
  · obtain ⟨a, ha, hza⟩ := hBA z hz
    exact (adjOrEq_iff.mp hza).elim (fun h ↦ False.elim (hno z a h)) (fun hEq ↦ hEq ▸ ha)

/-- The connected digital hyperspace `G.connectedHyperspace` contains a `3`-cycle if and only if
`G` has at least one edge (equivalently, a non-isolated vertex). -/
theorem exists_isCycle_length_three_connectedHyperspace_iff (G : SimpleGraph V) :
    (∃ (A : G.connectedSubset) (c : G.connectedHyperspace.Walk A A),
      c.IsCycle ∧ c.length = 3) ↔ ∃ x y : V, G.Adj x y := by
  constructor
  · rintro ⟨_, p, _, hlen⟩
    cases p with
    | nil => simp at hlen
    | cons hadj _ => exact exists_adj_of_connectedHyperspace_adj hadj
  · rintro ⟨x, y, hxy⟩
    let A₀ : G.connectedSubset := ⟨{x}, singleton_mem_connectedSubset G x⟩
    let A₁ : G.connectedSubset := ⟨Insert.insert x {y}, pair_mem_connectedSubset_of_adj hxy⟩
    let A₂ : G.connectedSubset := ⟨{y}, singleton_mem_connectedSubset G y⟩
    have h01 : G.connectedHyperspace.Adj A₀ A₁ :=
      adj_of_eq_insert_connectedSubset (q := x) (z := y)
        (NonemptyFinset.mem_singleton.mpr rfl)
        (by simp [A₀, hxy.ne.symm]) hxy
        (by ext w; simp [A₀, A₁, or_comm])
    have h21 : G.connectedHyperspace.Adj A₂ A₁ :=
      adj_of_eq_insert_connectedSubset (q := y) (z := x)
        (NonemptyFinset.mem_singleton.mpr rfl)
        (by simp [A₂, hxy.ne]) hxy.symm rfl
    have h20 : G.connectedHyperspace.Adj A₂ A₀ :=
      connectedHyperspace_adj.mpr (hyperspaceGraph_singleton_adj_iff.mpr hxy.symm)
    exact ⟨A₀, Walk.cons h01 (Walk.cons h21.symm (Walk.cons h20 Walk.nil)),
      isCycle_three h01 h21.symm h20, rfl⟩

/-- `G.connectedHyperspace` has extended girth `3` if and only if `G` has at least one edge. -/
theorem egirth_connectedHyperspace_eq_three_iff (G : SimpleGraph V) :
    G.connectedHyperspace.egirth = 3 ↔ ∃ x y : V, G.Adj x y := by
  constructor
  · intro hg
    have hnot : ¬ G.connectedHyperspace.IsAcyclic := by
      rw [← egirth_eq_top, hg]
      decide
    rw [isAcyclic_iff_forall_not_isCycle] at hnot
    push Not at hnot
    obtain ⟨_, p, hp⟩ := hnot
    cases p with
    | nil => exact False.elim (Walk.not_isCycle_nil hp)
    | cons hadj _ => exact exists_adj_of_connectedHyperspace_adj hadj
  · intro h
    obtain ⟨A, c, hc, hlen⟩ := (exists_isCycle_length_three_connectedHyperspace_iff G).mpr h
    refine le_antisymm ?_ three_le_egirth
    have hle := hc.egirth_le_length
    rwa [hlen, Nat.cast_ofNat] at hle

/-- `G.connectedHyperspace` has girth `3` if and only if `G` has at least one edge. -/
theorem girth_connectedHyperspace_eq_three_iff (G : SimpleGraph V) :
    G.connectedHyperspace.girth = 3 ↔ ∃ x y : V, G.Adj x y := by
  rw [← egirth_connectedHyperspace_eq_three_iff]
  constructor
  · intro hg
    have hne : G.connectedHyperspace.egirth ≠ ⊤ := by
      intro htop
      rw [girth, htop, ENat.toNat_top] at hg
      exact absurd hg (by decide)
    rw [← ENat.natCast_toNat_eq_self.mpr hne, ← girth, hg, Nat.cast_ofNat]
  · intro heg
    rw [girth, heg]
    rfl

/-- Non-adjacent vertices `u, v : V` in `G` yield non-adjacent singleton vertices `{u}` and `{v}`
in `G.connectedHyperspace`. -/
theorem not_connectedHyperspace_adj_singletons_of_not_adj {G : SimpleGraph V} {u v : V}
    (hnadj : ¬ G.Adj u v) :
    ¬ G.connectedHyperspace.Adj
      ⟨{u}, singleton_mem_connectedSubset G u⟩
      ⟨{v}, singleton_mem_connectedSubset G v⟩ := by
  rw [connectedHyperspace_adj, hyperspaceGraph_singleton_adj_iff]
  exact hnadj

/-- If `x` is adjacent in `G` to two distinct vertices `u` and `v`, then `G.connectedHyperspace`
contains a `6`-cycle traversed by `{u}`, `{u, x}`, `{u, x, v}`, `{x, v}`, `{v}`, `{x}`. -/
theorem exists_isCycle_length_six_connectedHyperspace {G : SimpleGraph V} {x u v : V}
    (hxu : G.Adj x u) (hxv : G.Adj x v) (huv : u ≠ v) :
    ∃ (A : G.connectedSubset) (c : G.connectedHyperspace.Walk A A),
      c.IsCycle ∧ c.length = 6 := by
  classical
  have huxv_conn : Insert.insert u (Insert.insert x ({v} : NonemptyFinset V)) ∈
      G.connectedSubset := by
    have heq : Insert.insert u (Insert.insert x ({v} : NonemptyFinset V)) =
        Insert.insert u {x} ∪ Insert.insert x {v} := by
      ext w
      simp only [NonemptyFinset.mem_insert, NonemptyFinset.mem_singleton, NonemptyFinset.mem_union]
      tauto
    rw [heq]
    refine union_mem_connectedSubset_of_adjOrEq
      (pair_mem_connectedSubset_of_adj hxu.symm)
      (pair_mem_connectedSubset_of_adj hxv) ?_
    rw [hyperspaceGraph_adjOrEq_iff]
    refine ⟨fun a ha ↦ ⟨x, by simp, ?_⟩, fun b hb ↦ ⟨x, by simp, ?_⟩⟩
    · simp only [NonemptyFinset.mem_insert, NonemptyFinset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact adjOrEq_iff.mpr (Or.inl hxu.symm)
      · exact adjOrEq_refl G a
    · simp only [NonemptyFinset.mem_insert, NonemptyFinset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact adjOrEq_refl G b
      · exact adjOrEq_iff.mpr (Or.inl hxv.symm)
  let A₀ : G.connectedSubset := ⟨{u}, singleton_mem_connectedSubset G u⟩
  let A₁ : G.connectedSubset := ⟨Insert.insert u {x}, pair_mem_connectedSubset_of_adj hxu.symm⟩
  let A₂ : G.connectedSubset := ⟨Insert.insert u (Insert.insert x {v}), huxv_conn⟩
  let A₃ : G.connectedSubset := ⟨Insert.insert x {v}, pair_mem_connectedSubset_of_adj hxv⟩
  let A₄ : G.connectedSubset := ⟨{v}, singleton_mem_connectedSubset G v⟩
  let A₅ : G.connectedSubset := ⟨{x}, singleton_mem_connectedSubset G x⟩
  have h01 : G.connectedHyperspace.Adj A₀ A₁ :=
    adj_of_eq_insert_connectedSubset (q := u) (z := x) (by simp [A₀]) (by simp [A₀, hxu.ne])
      hxu.symm (by ext w; simp [A₀, A₁, or_comm])
  have h12 : G.connectedHyperspace.Adj A₁ A₂ :=
    adj_of_eq_insert_connectedSubset (q := x) (z := v) (by simp [A₁])
      (by simp [A₁, huv.symm, hxv.ne.symm]) hxv
      (by ext w; simp [A₁, A₂]; tauto)
  have h32 : G.connectedHyperspace.Adj A₃ A₂ :=
    adj_of_eq_insert_connectedSubset (q := x) (z := u) (by simp [A₃])
      (by simp [A₃, hxu.ne.symm, huv]) hxu rfl
  have h43 : G.connectedHyperspace.Adj A₄ A₃ :=
    adj_of_eq_insert_connectedSubset (q := v) (z := x) (by simp [A₄]) (by simp [A₄, hxv.ne])
      hxv.symm rfl
  have h45 : G.connectedHyperspace.Adj A₄ A₅ :=
    connectedHyperspace_adj.mpr (hyperspaceGraph_singleton_adj_iff.mpr hxv.symm)
  have h50 : G.connectedHyperspace.Adj A₅ A₀ :=
    connectedHyperspace_adj.mpr (hyperspaceGraph_singleton_adj_iff.mpr hxu)
  let tag : G.connectedSubset → Bool × Bool × Bool :=
    fun A ↦ (decide (u ∈ A.1), decide (x ∈ A.1), decide (v ∈ A.1))
  have hmap : [A₀, A₁, A₂, A₃, A₄, A₅].map tag =
      [(true, false, false), (true, true, false), (true, true, true),
        (false, true, true), (false, false, true), (false, true, false)] := by
    simp [tag, A₀, A₁, A₂, A₃, A₄, A₅, hxu.ne, hxu.ne.symm, hxv.ne, hxv.ne.symm, huv, huv.symm]
  have hnodup : [A₀, A₁, A₂, A₃, A₄, A₅].Nodup :=
    List.Nodup.of_map tag (by rw [hmap]; decide)
  exact ⟨A₀, Walk.cons h01 (Walk.cons h12 (Walk.cons h32.symm
      (Walk.cons h43.symm (Walk.cons h45 (Walk.cons h50 Walk.nil))))),
    isCycle_six h01 h12 h32.symm h43.symm h45 h50 hnodup, rfl⟩

/-- If `x` is adjacent in `G` to two distinct vertices `u` and `v`, then
`6 ≤ G.connectedHyperspace.ecircumference`. -/
theorem six_le_ecircumference_connectedHyperspace {G : SimpleGraph V} {x u v : V}
    (hxu : G.Adj x u) (hxv : G.Adj x v) (huv : u ≠ v) :
    (6 : ℕ∞) ≤ G.connectedHyperspace.ecircumference := by
  obtain ⟨_, c, hc, hlen⟩ := exists_isCycle_length_six_connectedHyperspace hxu hxv huv
  have hle := hc.length_le_ecircumference
  rwa [hlen, Nat.cast_ofNat] at hle

/-- On a finite vertex type `V`, if `x` is adjacent in `G` to two distinct vertices `u` and `v`,
then `6 ≤ G.connectedHyperspace.ecircumference.toNat`. -/
theorem six_le_toNat_ecircumference_connectedHyperspace [Finite V] {G : SimpleGraph V}
    {x u v : V} (hxu : G.Adj x u) (hxv : G.Adj x v) (huv : u ≠ v) :
    6 ≤ G.connectedHyperspace.ecircumference.toNat :=
  ENat.toNat_le_toNat (six_le_ecircumference_connectedHyperspace hxu hxv huv)
    (ecircumference_ne_top_of_finite G.connectedHyperspace)

end Cycles

/-! ### 3. Dominating Sets in Digital Hyperspaces -/

section Domination

variable {V : Type*}

/-- A subset `D : Set V` dominates `G` if and only if every vertex `x : V` satisfies
`G.AdjOrEq d x` for some `d ∈ D`. -/
theorem isDominatingSet_iff_forall_exists_adjOrEq {G : SimpleGraph V} {D : Set V} :
    G.IsDominatingSet D ↔ ∀ x : V, ∃ d ∈ D, G.AdjOrEq d x := by
  rw [isDominatingSet_iff]
  constructor
  · intro hD x
    rcases hD x with hx | ⟨d, hd, hxd⟩
    · exact ⟨x, hx, adjOrEq_refl G x⟩
    · exact ⟨d, hd, adjOrEq_iff.mpr (Or.inl hxd.symm)⟩
  · intro h x
    obtain ⟨d, hd, hdx⟩ := h x
    rcases adjOrEq_iff.mp hdx with hadj | rfl
    · exact Or.inr ⟨d, hd, hadj.symm⟩
    · exact Or.inl hd

/-- A subset `D : Set V` dominates `G` if and only if
`{ A : NonemptyFinset V | (A.toSet ∩ D).Nonempty }` dominates `G.hyperspaceGraph`. -/
theorem hyperspaceGraph_isDominatingSet_iff {G : SimpleGraph V} {D : Set V} :
    G.IsDominatingSet D ↔
      G.hyperspaceGraph.IsDominatingSet { A : NonemptyFinset V | (A.toSet ∩ D).Nonempty } := by
  rw [isDominatingSet_iff_forall_exists_adjOrEq, isDominatingSet_iff_forall_exists_adjOrEq]
  constructor
  · intro hD A
    obtain ⟨x, hx⟩ := A.exists_mem
    obtain ⟨d, hd, hdx⟩ := hD x
    refine ⟨Insert.insert d A, ?_, ?_⟩
    · exact ⟨d, NonemptyFinset.mem_toSet.mpr (NonemptyFinset.mem_insert.mpr (Or.inl rfl)), hd⟩
    · rw [hyperspaceGraph_adjOrEq_iff]
      refine ⟨fun b hb ↦ ?_, fun a ha ↦ ⟨a, NonemptyFinset.mem_insert.mpr (Or.inr ha),
        adjOrEq_refl G a⟩⟩
      rcases NonemptyFinset.mem_insert.mp hb with rfl | hbA
      · exact ⟨x, hx, hdx⟩
      · exact ⟨b, hbA, adjOrEq_refl G b⟩
  · intro hKD x
    obtain ⟨B, hBD, hBx⟩ := hKD {x}
    obtain ⟨d, hdB, hdD⟩ := hBD
    obtain ⟨a, ha, hda⟩ :=
      (hyperspaceGraph_adjOrEq_iff.mp hBx).1 d (NonemptyFinset.mem_toSet.mp hdB)
    rw [NonemptyFinset.mem_singleton] at ha
    subst ha
    exact ⟨d, hdD, hda⟩

end Domination

/-! ### 4. Diameter and Radius Bounds in Connected Digital Hyperspaces -/

section Diameter

variable {V : Type*}

private def singletonConnectedHyperspaceHom (G : SimpleGraph V) : G →g G.connectedHyperspace where
  toFun x := ⟨{x}, singleton_mem_connectedSubset G x⟩
  map_rel' hxy := connectedHyperspace_adj.mpr (hyperspaceGraph_singleton_adj_iff.mpr hxy)

/-- In a connected simple graph `G` with `G.eccent x₀ = r`, any two connected subsets
`A₀, A₁ : G.connectedSubset` have distance at most `(A₀.1.card - 1) + 2 * r + (A₁.1.card - 1)` in
`G.connectedHyperspace`. -/
theorem connectedHyperspace_dist_le_add_eccent {G : SimpleGraph V} (hG : G.Connected)
    {x₀ : V} {r : ℕ} (hx₀ : G.eccent x₀ = (r : ℕ∞)) (A₀ A₁ : G.connectedSubset) :
    G.connectedHyperspace.dist A₀ A₁ ≤ (A₀.1.card - 1) + 2 * r + (A₁.1.card - 1) := by
  obtain ⟨y₀, hy₀⟩ := A₀.1.exists_mem
  obtain ⟨y₁, hy₁⟩ := A₁.1.exists_mem
  obtain ⟨w₀, hw₀⟩ := exists_walk_singleton_connectedHyperspace A₀ hy₀
  obtain ⟨w₁, hw₁⟩ := exists_walk_singleton_connectedHyperspace A₁ hy₁
  obtain ⟨p₀, hp₀⟩ := hG.exists_walk_length_eq_edist x₀ y₀
  obtain ⟨p₁, hp₁⟩ := hG.exists_walk_length_eq_edist x₀ y₁
  have hp₀_le : p₀.length ≤ r :=
    Nat.cast_le.mp (hp₀.trans_le (G.edist_le_eccent.trans_eq hx₀))
  have hp₁_le : p₁.length ≤ r :=
    Nat.cast_le.mp (hp₁.trans_le (G.edist_le_eccent.trans_eq hx₀))
  let wMid : G.connectedHyperspace.Walk
      ⟨{y₀}, singleton_mem_connectedSubset G y₀⟩
      ⟨{y₁}, singleton_mem_connectedSubset G y₁⟩ :=
    (p₀.reverse.append p₁).map (singletonConnectedHyperspaceHom G)
  have hwMid : wMid.length = p₀.length + p₁.length := by
    change ((p₀.reverse.append p₁).map (singletonConnectedHyperspaceHom G)).length = _
    rw [Walk.length_map, Walk.length_append, Walk.length_reverse]
  let w : G.connectedHyperspace.Walk A₀ A₁ := w₀.reverse.append (wMid.append w₁)
  have hlen : w.length ≤ (A₀.1.card - 1) + 2 * r + (A₁.1.card - 1) := by
    change (w₀.reverse.append (wMid.append w₁)).length ≤ _
    rw [Walk.length_append, Walk.length_reverse, Walk.length_append, hwMid, hw₀, hw₁]
    omega
  exact (dist_le w).trans hlen

/-- For a finite nontrivial connected simple graph `G` with `G.radius = r`, the diameter of
`G.connectedHyperspace` is strictly less than `2 * (Fintype.card V + r - 1)`. -/
theorem diam_connectedHyperspace_lt [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {r : ℕ} (hr : G.radius = (r : ℕ∞)) :
    G.connectedHyperspace.diam < 2 * (Fintype.card V + r - 1) := by
  obtain ⟨x₀, hx₀⟩ := G.exists_eccent_eq_radius
  have hx₀' : G.eccent x₀ = (r : ℕ∞) := hx₀.trans hr
  have hne : Nonempty G.connectedSubset := ⟨⟨{x₀}, singleton_mem_connectedSubset G x₀⟩⟩
  obtain ⟨A₀, A₁, hdiam⟩ := G.connectedHyperspace.exists_dist_eq_diam
  rw [← hdiam]
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  by_cases hA : A₀ = A₁
  · subst hA
    rw [dist_self]
    omega
  · have hdist := connectedHyperspace_dist_le_add_eccent hG hx₀' A₀ A₁
    have hc₀ : A₀.1.card ≤ Fintype.card V :=
      NonemptyFinset.card_def A₀.1 ▸ Finset.card_le_univ A₀.1.val
    have hc₁ : A₁.1.card ≤ Fintype.card V :=
      NonemptyFinset.card_def A₁.1 ▸ Finset.card_le_univ A₁.1.val
    have hpos₀ : 1 ≤ A₀.1.card := A₀.1.one_le_card
    have hpos₁ : 1 ≤ A₁.1.card := A₁.1.one_le_card
    have hsum : A₀.1.card + A₁.1.card < 2 * Fintype.card V := by
      by_contra hge
      have hc₀' : A₀.1.val.card ≤ Fintype.card V := Finset.card_le_univ A₀.1.val
      have hc₁' : A₁.1.val.card ≤ Fintype.card V := Finset.card_le_univ A₁.1.val
      rw [NonemptyFinset.card_def, NonemptyFinset.card_def] at hge
      have heq₀ : A₀.1.val.card = Fintype.card V := by omega
      have heq₁ : A₁.1.val.card = Fintype.card V := by omega
      exact hA (Subtype.ext (NonemptyFinset.val_injective
        ((Finset.eq_univ_of_card A₀.1.val heq₀).trans
          (Finset.eq_univ_of_card A₁.1.val heq₁).symm)))
    omega

/-- For any finite nonempty connected simple graph `G` with `G.radius = r` (including the
singleton case `Fintype.card V = 1`), the diameter of `G.connectedHyperspace` is at most
`2 * (Fintype.card V + r - 1)`. -/
theorem diam_connectedHyperspace_le [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.Connected) {r : ℕ} (hr : G.radius = (r : ℕ∞)) :
    G.connectedHyperspace.diam ≤ 2 * (Fintype.card V + r - 1) := by
  obtain ⟨x₀, hx₀⟩ := G.exists_eccent_eq_radius
  have hx₀' : G.eccent x₀ = (r : ℕ∞) := hx₀.trans hr
  have hne : Nonempty G.connectedSubset := ⟨⟨{x₀}, singleton_mem_connectedSubset G x₀⟩⟩
  obtain ⟨A₀, A₁, hdiam⟩ := G.connectedHyperspace.exists_dist_eq_diam
  rw [← hdiam]
  have hdist := connectedHyperspace_dist_le_add_eccent hG hx₀' A₀ A₁
  have hc₀ : A₀.1.card ≤ Fintype.card V :=
    NonemptyFinset.card_def A₀.1 ▸ Finset.card_le_univ A₀.1.val
  have hc₁ : A₁.1.card ≤ Fintype.card V :=
    NonemptyFinset.card_def A₁.1 ▸ Finset.card_le_univ A₁.1.val
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- Hypothesis-sharpness witness on `Fin 1`: every simple graph `G` on `Fin 1` is connected with
`G.radius = 0` and `G.connectedHyperspace.diam = 0`, refuting the strict bound
`G.connectedHyperspace.diam < 2 * (Fintype.card (Fin 1) + 0 - 1)`. -/
theorem not_diam_connectedHyperspace_lt_singleton_witness (G : SimpleGraph (Fin 1)) :
    G.Connected ∧
      G.radius = 0 ∧
      G.connectedHyperspace.diam = 0 ∧
      ¬ G.connectedHyperspace.diam < 2 * (Fintype.card (Fin 1) + 0 - 1) := by
  have hconn : G.Connected :=
    { preconnected := Preconnected.of_subsingleton, nonempty := inferInstance }
  have hrad : G.radius = (0 : ℕ∞) := G.radius_eq_zero_iff.mpr ⟨inferInstance, inferInstance⟩
  have hle : G.connectedHyperspace.diam ≤ 2 * (Fintype.card (Fin 1) + 0 - 1) :=
    diam_connectedHyperspace_le hconn (r := 0) hrad
  have hrhs : 2 * (Fintype.card (Fin 1) + 0 - 1) = 0 := by simp
  have hdiam : G.connectedHyperspace.diam = 0 := Nat.eq_zero_of_le_zero (hrhs ▸ hle)
  exact ⟨hconn, hrad, hdiam, by rw [hdiam, hrhs]; exact lt_irrefl 0⟩

end Diameter

/-! ### 5. Concrete Invariants Witness on `pathGraph 3` -/

section Witness

/-- Joint concrete invariants witness on `pathGraph 3`: `{1}` dominates `pathGraph 3`,
`{ A : NonemptyFinset (Fin 3) | (1 : Fin 3) ∈ A }` dominates `(pathGraph 3).hyperspaceGraph`,
`(pathGraph 3).connectedHyperspace` has girth `3`, a `6`-cycle, and exact extended circumference
`6` (with `{0}` and `{2}` non-adjacent), `(pathGraph 3).radius = 1`, and
`(pathGraph 3).connectedHyperspace.diam < 2 * (3 + 1 - 1)`. -/
theorem connectedHyperspace_invariants_pathGraph_three_witness :
    (pathGraph 3).IsDominatingSet ({1} : Set (Fin 3)) ∧
      (pathGraph 3).hyperspaceGraph.IsDominatingSet
        { A : NonemptyFinset (Fin 3) | (1 : Fin 3) ∈ A } ∧
      (pathGraph 3).connectedHyperspace.girth = 3 ∧
      (∃ (A : (pathGraph 3).connectedSubset)
          (c : (pathGraph 3).connectedHyperspace.Walk A A), c.IsCycle ∧ c.length = 6) ∧
      (pathGraph 3).connectedHyperspace.ecircumference = 6 ∧
      ¬ (pathGraph 3).connectedHyperspace.Adj
          ⟨{0}, singleton_mem_connectedSubset (pathGraph 3) 0⟩
          ⟨{2}, singleton_mem_connectedSubset (pathGraph 3) 2⟩ ∧
      (pathGraph 3).radius = 1 ∧
      (pathGraph 3).connectedHyperspace.diam < 2 * (3 + 1 - 1) := by
  classical
  have hdom : (pathGraph 3).IsDominatingSet ({1} : Set (Fin 3)) := by
    rw [isDominatingSet_iff_forall_exists_adjOrEq]
    intro x
    refine ⟨1, Set.mem_singleton 1, ?_⟩
    fin_cases x <;> simp only [adjOrEq_iff] <;> decide
  have hset : { A : NonemptyFinset (Fin 3) | (1 : Fin 3) ∈ A } =
      { A : NonemptyFinset (Fin 3) | (A.toSet ∩ ({1} : Set (Fin 3))).Nonempty } := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, NonemptyFinset.mem_toSet,
      Set.mem_singleton_iff, exists_eq_right]
  have hdomH : (pathGraph 3).hyperspaceGraph.IsDominatingSet
      { A : NonemptyFinset (Fin 3) | (1 : Fin 3) ∈ A } := by
    rw [hset]
    exact hyperspaceGraph_isDominatingSet_iff.mp hdom
  have hgirth : (pathGraph 3).connectedHyperspace.girth = 3 :=
    (girth_connectedHyperspace_eq_three_iff (pathGraph 3)).mpr ⟨0, 1, by decide⟩
  have hcyc6 := exists_isCycle_length_six_connectedHyperspace (G := pathGraph 3)
    (x := 1) (u := 0) (v := 2) (by decide) (by decide) (by decide)
  have h6le : (6 : ℕ∞) ≤ (pathGraph 3).connectedHyperspace.ecircumference :=
    six_le_ecircumference_connectedHyperspace (G := pathGraph 3)
      (x := 1) (u := 0) (v := 2) (by decide) (by decide) (by decide)
  have hcardK : Nat.card (pathGraph 3).connectedSubset ≤ 6 := by
    have hnot02 : ({0, 2} : NonemptyFinset (Fin 3)) ∉ (pathGraph 3).connectedSubset :=
      hyperspaceGraph_pathGraph_three_witness.2.2.2
    have hsub : (Finset.univ.filter (· ∈ (pathGraph 3).connectedSubset)) ⊆
        (Finset.univ : Finset (NonemptyFinset (Fin 3))).erase {0, 2} := by
      intro A hA
      rw [Finset.mem_filter] at hA
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hnot02 (hEq ▸ hA.2), Finset.mem_univ A⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nonemptyFinset_fin_three_card_witness] at hle
    rwa [Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  have hecirc : (pathGraph 3).connectedHyperspace.ecircumference = 6 :=
    le_antisymm
      ((ecircumference_le_natCard (pathGraph 3).connectedHyperspace).trans
        (Nat.cast_le.mpr hcardK))
      h6le
  have hnadj02 : ¬ (pathGraph 3).connectedHyperspace.Adj
      ⟨{0}, singleton_mem_connectedSubset (pathGraph 3) 0⟩
      ⟨{2}, singleton_mem_connectedSubset (pathGraph 3) 2⟩ :=
    not_connectedHyperspace_adj_singletons_of_not_adj (by decide)
  have hrad : (pathGraph 3).radius = 1 := by
    refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr (pathGraph 3).radius_ne_zero_of_nontrivial)
    refine (pathGraph 3).radius_le_eccent (u := (1 : Fin 3)).trans
      (((pathGraph 3).eccent_le_one_iff 1).mpr fun v hv ↦ ?_)
    fin_cases v
    · decide
    · exact absurd rfl hv
    · decide
  have hdiam : (pathGraph 3).connectedHyperspace.diam < 2 * (3 + 1 - 1) := by
    have hlt := diam_connectedHyperspace_lt (connected_pathGraph_add_one 2) (r := 1) hrad
    simpa only [Fintype.card_fin] using hlt
  exact ⟨hdom, hdomH, hgirth, hcyc6, hecirc, hnadj02, hrad, hdiam⟩

end Witness

end SimpleGraph
