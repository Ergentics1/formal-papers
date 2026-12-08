module

public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Basic

/-!
# Strong-Product Walk Constructions, Metrics, and Connectedness

This module develops the diagonal-plus-tail delayed-final-step walk construction
`PaperLib.SimpleGraph.Walk.strongProdJoin` and coordinate walk projections on binary and indexed
strong products, proving exact $\ell_\infty$ extended and finite shortest-walk distance formulas,
reachability and connectedness characterizations for arbitrary binary strong products and finite
indexed strong products, and concrete finite-graph witnesses on canonical Mathlib `SimpleGraph`
carriers.

## Main declarations

- **Binary strong-product walks**: `PaperLib.SimpleGraph.Walk.strongProdJoin`,
  `PaperLib.SimpleGraph.Walk.strongProdJoin_nil_nil`,
  `PaperLib.SimpleGraph.Walk.length_strongProdJoin`,
  `PaperLib.SimpleGraph.Walk.mem_support_strongProdJoin`,
  `PaperLib.SimpleGraph.Walk.support_strongProdJoin_map_fst_of_le`,
  `PaperLib.SimpleGraph.Walk.support_strongProdJoin_map_snd_of_le`,
  `PaperLib.SimpleGraph.Walk.internalVertices_strongProdJoin_map_fst_of_le`,
  `PaperLib.SimpleGraph.Walk.internalVertices_strongProdJoin_map_snd_of_le`,
  `PaperLib.SimpleGraph.Walk.mem_internalVertices_strongProdJoin`,
  `PaperLib.SimpleGraph.Walk.strongProdFst`, `PaperLib.SimpleGraph.Walk.strongProdSnd`,
  `PaperLib.SimpleGraph.Walk.length_strongProdFst_le`,
  `PaperLib.SimpleGraph.Walk.length_strongProdSnd_le`.
- **Binary strong-product metric and connectedness**:
  `PaperLib.SimpleGraph.reachable_strongProd_iff`, `PaperLib.SimpleGraph.edist_strongProd`,
  `PaperLib.SimpleGraph.dist_strongProd_of_reachable`, `PaperLib.SimpleGraph.dist_strongProd`,
  `PaperLib.SimpleGraph.Preconnected.strongProd`, `PaperLib.SimpleGraph.Connected.strongProd`,
  `PaperLib.SimpleGraph.connected_strongProd_iff`.
- **Finite indexed strong-product metric and connectedness**:
  `PaperLib.SimpleGraph.Walk.projPiStrongProd`,
  `PaperLib.SimpleGraph.Walk.length_projPiStrongProd_le`,
  `PaperLib.SimpleGraph.exists_walk_piStrongProd_of_le`,
  `PaperLib.SimpleGraph.reachable_piStrongProd_iff`, `PaperLib.SimpleGraph.edist_piStrongProd`,
  `PaperLib.SimpleGraph.dist_piStrongProd_of_reachable`,
  `PaperLib.SimpleGraph.dist_piStrongProd`, `PaperLib.SimpleGraph.Preconnected.piStrongProd`,
  `PaperLib.SimpleGraph.Connected.piStrongProd`,
  `PaperLib.SimpleGraph.connected_piStrongProd_iff`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.strongProd_pathGraph_two_three_dist`,
  `PaperLib.SimpleGraph.strongProd_pathGraph_three_four_dist`.
-/

public section

open SimpleGraph
open PaperLib.GrundyDomination (strongProd_adj)

namespace PaperLib.SimpleGraph

/-! ### 1. Strong-Product Walk Join and Coordinate Projections -/

section BinaryWalks

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Diagonal-plus-tail strong-product walk construction with delayed final steps: joins a walk
`p : G.Walk g g'` and a walk `q : H.Walk h h'` into a walk in `G ⊠ H` from `(g, h)` to `(g', h')`
of length `max p.length q.length`, delaying the final step of a length-`1` walk whenever the other
walk still has length at least `2`. -/
@[expose]
def Walk.strongProdJoin {g g' : V} {h h' : W} :
    G.Walk g g' → H.Walk h h' → (G ⊠ H).Walk (g, h) (g', h')
  | .nil, .nil => .nil
  | .cons hp p', .nil =>
    .cons (strongProd_adj_left.mpr hp) (Walk.strongProdJoin p' .nil)
  | .nil, .cons hq q' =>
    .cons (strongProd_adj_right.mpr hq) (Walk.strongProdJoin .nil q')
  | .cons hp (.cons hp2 p''), .cons hq .nil =>
    .cons (strongProd_adj_left.mpr hp)
      (Walk.strongProdJoin (.cons hp2 p'') (.cons hq .nil))
  | .cons hp .nil, .cons hq (.cons hq2 q'') =>
    .cons (strongProd_adj_right.mpr hq)
      (Walk.strongProdJoin (.cons hp .nil) (.cons hq2 q''))
  | .cons hp .nil, .cons hq .nil =>
    .cons (strongProd_adj.mpr ⟨fun heq ↦ hp.ne (congrArg Prod.fst heq), Or.inr hp, Or.inr hq⟩)
      .nil
  | .cons hp (.cons hp2 p''), .cons hq (.cons hq2 q'') =>
    .cons (strongProd_adj.mpr ⟨fun heq ↦ hp.ne (congrArg Prod.fst heq), Or.inr hp, Or.inr hq⟩)
      (Walk.strongProdJoin (.cons hp2 p'') (.cons hq2 q''))
termination_by p q => p.length + q.length

/-- Joining two trivial walks produces the trivial walk in `G ⊠ H`. -/
@[simp]
theorem Walk.strongProdJoin_nil_nil {g : V} {h : W} :
    Walk.strongProdJoin (.nil : G.Walk g g) (.nil : H.Walk h h) = .nil := by
  simp [Walk.strongProdJoin]

/-- Exact length of `PaperLib.SimpleGraph.Walk.strongProdJoin`: equals `max p.length q.length`. -/
@[simp]
theorem Walk.length_strongProdJoin {g g' : V} {h h' : W} (p : G.Walk g g') (q : H.Walk h h') :
    (Walk.strongProdJoin p q).length = max p.length q.length := by
  fun_induction Walk.strongProdJoin p q <;> simp_all [_root_.SimpleGraph.Walk.length_cons]

/-- Every vertex appearing in `PaperLib.SimpleGraph.Walk.strongProdJoin p q` projects into the
support of `p` and the support of `q`. -/
theorem Walk.mem_support_strongProdJoin {g g' : V} {h h' : W} (p : G.Walk g g') (q : H.Walk h h')
    {x : V × W} (hx : x ∈ (Walk.strongProdJoin p q).support) :
    x.1 ∈ p.support ∧ x.2 ∈ q.support := by
  fun_induction Walk.strongProdJoin p q with
  | case1 =>
    simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    simp
  | case2 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, _root_.SimpleGraph.Walk.start_mem_support _⟩
    · obtain ⟨h1, h2⟩ := ih hx
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
  | case3 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_root_.SimpleGraph.Walk.start_mem_support _, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hx
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
  | case4 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hx
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
  | case5 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hx
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
  | case6 =>
    simp only [_root_.SimpleGraph.Walk.support_cons, _root_.SimpleGraph.Walk.support_nil,
      List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | hfalse
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
    · simp at hfalse
  | case7 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hx
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- When `q.length ≤ p.length`, projecting the support of `Walk.strongProdJoin p q` onto the
first factor reproduces `p.support`. -/
theorem Walk.support_strongProdJoin_map_fst_of_le {g g' : V} {h h' : W} {p : G.Walk g g'}
    {q : H.Walk h h'} (hle : q.length ≤ p.length) :
    (Walk.strongProdJoin p q).support.map Prod.fst = p.support := by
  fun_induction Walk.strongProdJoin p q with
  | case1 => rfl
  | case2 =>
    rename_i ih
    simp [ih (Nat.zero_le _)]
  | case3 => simp at hle
  | case4 =>
    rename_i ih
    simp [ih (by simp [_root_.SimpleGraph.Walk.length_cons])]
  | case5 =>
    simp only [_root_.SimpleGraph.Walk.length_cons, _root_.SimpleGraph.Walk.length_nil] at hle
    omega
  | case6 => rfl
  | case7 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons, List.map_cons, ih (Nat.le_of_succ_le_succ hle)]
    conv_rhs => rw [_root_.SimpleGraph.Walk.support_cons]

/-- When `p.length ≤ q.length`, projecting the support of `Walk.strongProdJoin p q` onto the
second factor reproduces `q.support`. -/
theorem Walk.support_strongProdJoin_map_snd_of_le {g g' : V} {h h' : W} {p : G.Walk g g'}
    {q : H.Walk h h'} (hle : p.length ≤ q.length) :
    (Walk.strongProdJoin p q).support.map Prod.snd = q.support := by
  fun_induction Walk.strongProdJoin p q with
  | case1 => rfl
  | case2 => simp at hle
  | case3 =>
    rename_i ih
    simp [ih (Nat.zero_le _)]
  | case4 =>
    simp only [_root_.SimpleGraph.Walk.length_cons, _root_.SimpleGraph.Walk.length_nil] at hle
    omega
  | case5 =>
    rename_i ih
    simp [ih (by simp [_root_.SimpleGraph.Walk.length_cons])]
  | case6 => rfl
  | case7 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons, List.map_cons, ih (Nat.le_of_succ_le_succ hle)]
    conv_rhs => rw [_root_.SimpleGraph.Walk.support_cons]

/-- When `q.length ≤ p.length`, projecting the internal vertices of `Walk.strongProdJoin p q`
onto the first factor reproduces `p.internalVertices`. -/
theorem Walk.internalVertices_strongProdJoin_map_fst_of_le {g g' : V} {h h' : W} {p : G.Walk g g'}
    {q : H.Walk h h'} (hle : q.length ≤ p.length) :
    (Walk.strongProdJoin p q).internalVertices.map Prod.fst = p.internalVertices := by
  rw [_root_.SimpleGraph.Walk.internalVertices_def, _root_.SimpleGraph.Walk.internalVertices_def,
    List.map_dropLast, List.map_tail, Walk.support_strongProdJoin_map_fst_of_le hle]

/-- When `p.length ≤ q.length`, projecting the internal vertices of `Walk.strongProdJoin p q`
onto the second factor reproduces `q.internalVertices`. -/
theorem Walk.internalVertices_strongProdJoin_map_snd_of_le {g g' : V} {h h' : W} {p : G.Walk g g'}
    {q : H.Walk h h'} (hle : p.length ≤ q.length) :
    (Walk.strongProdJoin p q).internalVertices.map Prod.snd = q.internalVertices := by
  rw [_root_.SimpleGraph.Walk.internalVertices_def, _root_.SimpleGraph.Walk.internalVertices_def,
    List.map_dropLast, List.map_tail, Walk.support_strongProdJoin_map_snd_of_le hle]

private lemma Walk.support_cons_dropLast {α : Type*} {K : SimpleGraph α} {a b c : α}
    (hab : K.Adj a b) (q : K.Walk b c) :
    (_root_.SimpleGraph.Walk.cons hab q).support.dropLast = a :: q.support.dropLast := by
  rw [_root_.SimpleGraph.Walk.support_cons,
    List.dropLast_cons_of_ne_nil (_root_.SimpleGraph.Walk.support_ne_nil _)]

private lemma Walk.mem_dropLast_support_strongProdJoin {g g' : V} {h h' : W}
    (p : G.Walk g g') (q : H.Walk h h') (hp : 1 ≤ p.length) (hq : 1 ≤ q.length)
    {x : V × W} (hx : x ∈ (Walk.strongProdJoin p q).support.dropLast) :
    x.1 ∈ p.support.dropLast ∧ x.2 ∈ q.support.dropLast := by
  fun_induction Walk.strongProdJoin p q with
  | case1 => simp at hp
  | case2 => simp at hq
  | case3 => simp at hp
  | case4 =>
    rename_i ih
    rw [Walk.support_cons_dropLast] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, by simp [_root_.SimpleGraph.Walk.support_cons]⟩
    · obtain ⟨h1, h2⟩ := ih (by simp [_root_.SimpleGraph.Walk.length_cons])
        (by simp [_root_.SimpleGraph.Walk.length_cons]) hx
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
  | case5 =>
    rename_i ih
    rw [Walk.support_cons_dropLast] at hx
    rw [Walk.support_cons_dropLast]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by simp, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih (by simp [_root_.SimpleGraph.Walk.length_cons])
        (by simp [_root_.SimpleGraph.Walk.length_cons]) hx
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
  | case6 =>
    simp only [_root_.SimpleGraph.Walk.support_cons, _root_.SimpleGraph.Walk.support_nil,
      List.dropLast] at hx ⊢
    simp only [List.mem_singleton] at hx ⊢
    exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  | case7 =>
    rename_i ih
    rw [Walk.support_cons_dropLast] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [Walk.support_cons_dropLast, Walk.support_cons_dropLast]
      exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih (by simp [_root_.SimpleGraph.Walk.length_cons])
        (by simp [_root_.SimpleGraph.Walk.length_cons]) hx
      refine ⟨?_, ?_⟩
      · rw [Walk.support_cons_dropLast]
        exact List.mem_cons_of_mem _ h1
      · rw [Walk.support_cons_dropLast]
        exact List.mem_cons_of_mem _ h2

/-- Whenever `2 ≤ p.length` and `2 ≤ q.length`, every internal vertex of `Walk.strongProdJoin p q`
has both coordinates internal in `p` and `q` respectively. -/
theorem Walk.mem_internalVertices_strongProdJoin {g g' : V} {h h' : W}
    {p : G.Walk g g'} {q : H.Walk h h'} (hp : 2 ≤ p.length) (hq : 2 ≤ q.length) :
    ∀ x ∈ (Walk.strongProdJoin p q).internalVertices,
      x.1 ∈ p.internalVertices ∧ x.2 ∈ q.internalVertices := by
  intro x hx
  cases p with
  | nil => simp at hp
  | cons hp₁ p' =>
    cases p' with
    | nil => simp at hp
    | cons hp₂ p'' =>
      cases q with
      | nil => simp at hq
      | cons hq₁ q' =>
        cases q' with
        | nil => simp at hq
        | cons hq₂ q'' =>
          have hmem :
              x ∈ (Walk.strongProdJoin (.cons hp₂ p'') (.cons hq₂ q'')).support.dropLast := by
            simpa [_root_.SimpleGraph.Walk.internalVertices_def, Walk.strongProdJoin] using hx
          have hres := Walk.mem_dropLast_support_strongProdJoin (.cons hp₂ p'')
            (.cons hq₂ q'') (by simp [_root_.SimpleGraph.Walk.length_cons])
            (by simp [_root_.SimpleGraph.Walk.length_cons]) hmem
          simpa [_root_.SimpleGraph.Walk.internalVertices_def] using hres

/-- First-coordinate walk projection from `G ⊠ H` to `G`, collapsing stationary first-coordinate
steps. -/
@[expose]
noncomputable def Walk.strongProdFst {x y : V × W} : (G ⊠ H).Walk x y → G.Walk x.1 y.1
  | .nil => .nil
  | .cons (v := z) hadj q => by
    classical
    exact if h : x.1 = z.1 then (Walk.strongProdFst q).copy h.symm rfl
    else .cons ((strongProd_adj.mp hadj).2.1.resolve_left h) (Walk.strongProdFst q)

/-- Second-coordinate walk projection from `G ⊠ H` to `H`, collapsing stationary
second-coordinate steps. -/
@[expose]
noncomputable def Walk.strongProdSnd {x y : V × W} : (G ⊠ H).Walk x y → H.Walk x.2 y.2
  | .nil => .nil
  | .cons (v := z) hadj q => by
    classical
    exact if h : x.2 = z.2 then (Walk.strongProdSnd q).copy h.symm rfl
    else .cons ((strongProd_adj.mp hadj).2.2.resolve_left h) (Walk.strongProdSnd q)

/-- The first-coordinate projection of the trivial walk is trivial. -/
@[simp]
theorem Walk.strongProdFst_nil {x : V × W} :
    Walk.strongProdFst (.nil : (G ⊠ H).Walk x x) = .nil :=
  rfl

/-- The second-coordinate projection of the trivial walk is trivial. -/
@[simp]
theorem Walk.strongProdSnd_nil {x : V × W} :
    Walk.strongProdSnd (.nil : (G ⊠ H).Walk x x) = .nil :=
  rfl

/-- Projecting a walk in `G ⊠ H` onto the first coordinate does not increase walk length. -/
theorem Walk.length_strongProdFst_le {x y : V × W} (w : (G ⊠ H).Walk x y) :
    (Walk.strongProdFst w).length ≤ w.length := by
  classical
  induction w with
  | nil => simp
  | @cons x z y hadj q ih =>
    by_cases h : x.1 = z.1 <;> simp [Walk.strongProdFst, h] <;> omega

/-- Projecting a walk in `G ⊠ H` onto the second coordinate does not increase walk length. -/
theorem Walk.length_strongProdSnd_le {x y : V × W} (w : (G ⊠ H).Walk x y) :
    (Walk.strongProdSnd w).length ≤ w.length := by
  classical
  induction w with
  | nil => simp
  | @cons x z y hadj q ih =>
    by_cases h : x.2 = z.2 <;> simp [Walk.strongProdSnd, h] <;> omega

end BinaryWalks

/-! ### 2. Binary Strong-Product Metrics and Connectedness -/

section BinaryMetric

variable {V W : Type*}

/-- Two pairs are reachable in `G ⊠ H` if and only if both coordinates are reachable in their
respective factor graphs. -/
theorem reachable_strongProd_iff {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (G ⊠ H).Reachable x y ↔ G.Reachable x.1 y.1 ∧ H.Reachable x.2 y.2 :=
  ⟨fun ⟨w⟩ ↦ ⟨⟨Walk.strongProdFst w⟩, ⟨Walk.strongProdSnd w⟩⟩,
    fun ⟨⟨p⟩, ⟨q⟩⟩ ↦ ⟨Walk.strongProdJoin p q⟩⟩

/-- Exact extended shortest-walk distance in a binary strong product (without connectivity
assumptions): `(G ⊠ H).edist x y = max (G.edist x.1 y.1) (H.edist x.2 y.2)`. -/
@[simp]
theorem edist_strongProd (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (G ⊠ H).edist x y = max (G.edist x.1 y.1) (H.edist x.2 y.2) := by
  refine le_antisymm ?_ ?_
  · by_cases hreach : G.Reachable x.1 y.1 ∧ H.Reachable x.2 y.2
    · obtain ⟨p, hp⟩ := hreach.1.exists_walk_length_eq_edist
      obtain ⟨q, hq⟩ := hreach.2.exists_walk_length_eq_edist
      calc (G ⊠ H).edist x y
          ≤ ((Walk.strongProdJoin p q).length : ℕ∞) := edist_le _
        _ = max (p.length : ℕ∞) (q.length : ℕ∞) := by
          rw [Walk.length_strongProdJoin, Nat.mono_cast.map_max]
        _ = max (G.edist x.1 y.1) (H.edist x.2 y.2) := by rw [hp, hq]
    · rw [not_and_or] at hreach
      rcases hreach with h1 | h2
      · rw [edist_eq_top_of_not_reachable h1]
        simp
      · rw [edist_eq_top_of_not_reachable h2]
        simp
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    refine max_le ?_ ?_
    · exact (edist_le (Walk.strongProdFst w)).trans
        (Nat.cast_le.mpr (Walk.length_strongProdFst_le w))
    · exact (edist_le (Walk.strongProdSnd w)).trans
        (Nat.cast_le.mpr (Walk.length_strongProdSnd_le w))

/-- Exact natural-number shortest-walk distance in `G ⊠ H` whenever both coordinate pairs are
reachable. -/
theorem dist_strongProd_of_reachable {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (hx : G.Reachable x.1 y.1) (hy : H.Reachable x.2 y.2) :
    (G ⊠ H).dist x y = max (G.dist x.1 y.1) (H.dist x.2 y.2) := by
  have hcast : ((G ⊠ H).dist x y : ℕ∞) = ((max (G.dist x.1 y.1) (H.dist x.2 y.2) : ℕ) : ℕ∞) := by
    rw [(reachable_strongProd_iff.mpr ⟨hx, hy⟩).coe_dist_eq_edist, edist_strongProd,
      ← hx.coe_dist_eq_edist, ← hy.coe_dist_eq_edist, ← Nat.mono_cast.map_max]
  exact Nat.cast_injective hcast

/-- Exact natural-number shortest-walk distance in `G ⊠ H` when both factor graphs are
connected. -/
theorem dist_strongProd {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.Connected) (x y : V × W) :
    (G ⊠ H).dist x y = max (G.dist x.1 y.1) (H.dist x.2 y.2) :=
  dist_strongProd_of_reachable (hG x.1 y.1) (hH x.2 y.2)

/-- The strong product of two preconnected simple graphs is preconnected. -/
theorem Preconnected.strongProd {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Preconnected)
    (hH : H.Preconnected) : (G ⊠ H).Preconnected := fun x y ↦
  reachable_strongProd_iff.mpr ⟨hG x.1 y.1, hH x.2 y.2⟩

/-- The strong product of two connected simple graphs is connected. -/
theorem Connected.strongProd {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.Connected) : (G ⊠ H).Connected :=
  have := hG.nonempty
  have := hH.nonempty
  ⟨Preconnected.strongProd hG.preconnected hH.preconnected⟩

/-- A binary strong product `G ⊠ H` is connected if and only if both `G` and `H` are
connected. -/
@[simp]
theorem connected_strongProd_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    (G ⊠ H).Connected ↔ G.Connected ∧ H.Connected := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hH⟩ ↦ Connected.strongProd hG hH⟩
  obtain ⟨g₀, h₀⟩ := h.nonempty
  have : Nonempty V := ⟨g₀⟩
  have : Nonempty W := ⟨h₀⟩
  exact ⟨⟨fun a₁ a₂ ↦ (reachable_strongProd_iff.mp (h (a₁, h₀) (a₂, h₀))).1⟩,
    ⟨fun b₁ b₂ ↦ (reachable_strongProd_iff.mp (h (g₀, b₁) (g₀, b₂))).2⟩⟩

end BinaryMetric

/-! ### 3. Finite Indexed Strong-Product Metrics and Connectedness -/

section IndexedMetric

variable {ι : Type*} {V : ι → Type*}

/-- Coordinate walk projection from `PaperLib.SimpleGraph.piStrongProd G` onto factor `G i`,
collapsing stationary steps at coordinate `i`. -/
@[expose]
noncomputable def Walk.projPiStrongProd {G : ∀ i, SimpleGraph (V i)} (i : ι) :
    ∀ {x y : ∀ k, V k}, (piStrongProd G).Walk x y → (G i).Walk (x i) (y i)
  | _, _, .nil => .nil
  | x, _, .cons (v := z) hadj q => by
    classical
    exact if h : x i = z i then (Walk.projPiStrongProd i q).copy h.symm rfl
    else .cons ((piStrongProd_adj.mp hadj).2 i |>.resolve_left h) (Walk.projPiStrongProd i q)

/-- The coordinate projection of the trivial indexed strong-product walk is trivial. -/
@[simp]
theorem Walk.projPiStrongProd_nil {G : ∀ i, SimpleGraph (V i)} (i : ι) (x : ∀ k, V k) :
    Walk.projPiStrongProd i (.nil : (piStrongProd G).Walk x x) = .nil :=
  rfl

/-- Projecting a walk in `PaperLib.SimpleGraph.piStrongProd G` onto coordinate `i` does not
increase walk length. -/
theorem Walk.length_projPiStrongProd_le {G : ∀ i, SimpleGraph (V i)} (i : ι)
    {x y : ∀ k, V k} (w : (piStrongProd G).Walk x y) :
    (Walk.projPiStrongProd i w).length ≤ w.length := by
  classical
  induction w with
  | nil => simp
  | @cons x z y hadj q ih =>
    by_cases h : x i = z i <;> simp [Walk.projPiStrongProd, h] <;> omega

private def walkStepVert {α : Type*} {K : SimpleGraph α} {u v : α} : K.Walk u v → α
  | .nil => u
  | .cons (v := z) _ _ => z

private def walkStepTail {α : Type*} {K : SimpleGraph α} {u v : α} :
    (p : K.Walk u v) → K.Walk (walkStepVert p) v
  | .nil => .nil
  | .cons _ q => q

private lemma walkStepVert_eq_or_adj {α : Type*} {K : SimpleGraph α} {u v : α}
    (p : K.Walk u v) : u = walkStepVert p ∨ K.Adj u (walkStepVert p) := by
  cases p with
  | nil => exact Or.inl rfl
  | cons hadj _ => exact Or.inr hadj

private lemma length_walkStepTail_le {α : Type*} {K : SimpleGraph α} {u v : α}
    {p : K.Walk u v} {m : ℕ} (hp : p.length ≤ m + 1) : (walkStepTail p).length ≤ m := by
  cases p with
  | nil =>
    simp only [walkStepTail]
    exact Nat.zero_le m
  | cons _ q =>
    simp only [_root_.SimpleGraph.Walk.length_cons] at hp
    exact Nat.le_of_succ_le_succ hp

/-- Synchronized product-walk construction on `PaperLib.SimpleGraph.piStrongProd G`: given
coordinate walks `p i` of length at most `M`, constructs a walk in `piStrongProd G` of length at
most `M`. -/
theorem exists_walk_piStrongProd_of_le {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} (p : ∀ i, (G i).Walk (x i) (y i)) (M : ℕ)
    (hM : ∀ i, (p i).length ≤ M) :
    ∃ w : (piStrongProd G).Walk x y, w.length ≤ M := by
  classical
  induction M generalizing x with
  | zero =>
    have hxy : x = y := funext fun i ↦
      _root_.SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero (hM i))
    subst hxy
    exact ⟨.nil, le_rfl⟩
  | succ m ih =>
    let x' : ∀ i, V i := fun i ↦ walkStepVert (p i)
    let p' : ∀ i, (G i).Walk (x' i) (y i) := fun i ↦ walkStepTail (p i)
    obtain ⟨w', hw'⟩ := ih p' fun i ↦ length_walkStepTail_le (hM i)
    by_cases hxx' : x = x'
    · exact ⟨w'.copy hxx'.symm rfl, by simpa using hw'.trans (Nat.le_succ m)⟩
    · have hadj : (piStrongProd G).Adj x x' :=
        piStrongProd_adj.mpr ⟨hxx', fun i ↦ walkStepVert_eq_or_adj (p i)⟩
      exact ⟨.cons hadj w',
        by simpa [_root_.SimpleGraph.Walk.length_cons] using Nat.succ_le_succ hw'⟩

/-- Two tuples in a finite indexed strong product `PaperLib.SimpleGraph.piStrongProd G` are
reachable from each other if and only if their coordinates are reachable in every factor `G i`. -/
theorem reachable_piStrongProd_iff [Finite ι] {G : ∀ i, SimpleGraph (V i)} {x y : ∀ i, V i} :
    (piStrongProd G).Reachable x y ↔ ∀ i, (G i).Reachable (x i) (y i) := by
  refine ⟨fun ⟨w⟩ i ↦ ⟨Walk.projPiStrongProd i w⟩, fun hreach ↦ ?_⟩
  have := Fintype.ofFinite ι
  let p : ∀ i, (G i).Walk (x i) (y i) := fun i ↦ Classical.choice (hreach i)
  let M : ℕ := Finset.univ.sup fun i ↦ (p i).length
  obtain ⟨w, _⟩ := exists_walk_piStrongProd_of_le p M
    fun i ↦ Finset.le_sup (f := fun j ↦ (p j).length) (Finset.mem_univ i)
  exact ⟨w⟩

/-- Exact extended shortest-walk distance on a finite indexed strong product (without connectivity
assumptions): `(piStrongProd G).edist x y = ⨆ i, (G i).edist (x i) (y i)`. -/
theorem edist_piStrongProd [Finite ι] (G : ∀ i, SimpleGraph (V i)) (x y : ∀ i, V i) :
    (piStrongProd G).edist x y = ⨆ i, (G i).edist (x i) (y i) := by
  refine le_antisymm ?_ ?_
  · by_cases hreach : ∀ i, (G i).Reachable (x i) (y i)
    · by_cases hne : Nonempty ι
      · have := Fintype.ofFinite ι
        choose p hp using fun i ↦ (hreach i).exists_walk_length_eq_edist
        let M : ℕ := Finset.univ.sup fun i ↦ (p i).length
        obtain ⟨w, hw⟩ := exists_walk_piStrongProd_of_le p M
          fun i ↦ Finset.le_sup (f := fun j ↦ (p j).length) (Finset.mem_univ i)
        obtain ⟨i₀, -, hi₀⟩ :=
          Finset.univ.exists_mem_eq_sup Finset.univ_nonempty fun i ↦ (p i).length
        calc (piStrongProd G).edist x y
            ≤ (w.length : ℕ∞) := edist_le w
          _ ≤ (M : ℕ∞) := Nat.cast_le.mpr hw
          _ = ((p i₀).length : ℕ∞) := congrArg Nat.cast hi₀
          _ = (G i₀).edist (x i₀) (y i₀) := hp i₀
          _ ≤ ⨆ i, (G i).edist (x i) (y i) := le_iSup (fun i ↦ (G i).edist (x i) (y i)) i₀
      · have : IsEmpty ι := not_nonempty_iff.mp hne
        have hxy : x = y := funext isEmptyElim
        rw [hxy, edist_self]
        exact bot_le
    · push Not at hreach
      obtain ⟨i₀, hi₀⟩ := hreach
      have htop : (⨆ i, (G i).edist (x i) (y i)) = ⊤ :=
        eq_top_iff.mpr <| (edist_eq_top_of_not_reachable hi₀).symm.trans_le
          (le_iSup (fun i ↦ (G i).edist (x i) (y i)) i₀)
      rw [htop]
      exact le_top
  · refine iSup_le fun i ↦ ?_
    rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact (edist_le (Walk.projPiStrongProd i w)).trans
      (Nat.cast_le.mpr (Walk.length_projPiStrongProd_le i w))

/-- Exact natural-number shortest-walk distance on a finite indexed strong product whenever every
coordinate pair is reachable. -/
theorem dist_piStrongProd_of_reachable [Finite ι] {G : ∀ i, SimpleGraph (V i)} {x y : ∀ i, V i}
    (hreach : ∀ i, (G i).Reachable (x i) (y i)) :
    (piStrongProd G).dist x y = ⨆ i, (G i).dist (x i) (y i) := by
  by_cases hne : Nonempty ι
  · refine le_antisymm ?_ ?_
    · refine (Nat.cast_le (α := ℕ∞)).mp ?_
      rw [(reachable_piStrongProd_iff.mpr hreach).coe_dist_eq_edist, edist_piStrongProd]
      refine iSup_le fun i ↦ ?_
      rw [← (hreach i).coe_dist_eq_edist]
      exact (Nat.cast_le (α := ℕ∞)).mpr
        (le_ciSup (Finite.bddAbove_range (fun j ↦ (G j).dist (x j) (y j))) i)
    · refine ciSup_le fun i ↦ ?_
      refine (Nat.cast_le (α := ℕ∞)).mp ?_
      rw [(hreach i).coe_dist_eq_edist,
        (reachable_piStrongProd_iff.mpr hreach).coe_dist_eq_edist, edist_piStrongProd]
      exact le_iSup (fun j ↦ (G j).edist (x j) (y j)) i
  · have h_empty : IsEmpty ι := not_nonempty_iff.mp hne
    have hxy : x = y := funext isEmptyElim
    rw [hxy, dist_self, iSup, Set.range_eq_empty, csSup_empty]
    rfl

/-- Exact natural-number shortest-walk distance on a finite indexed strong product of connected
graphs. -/
theorem dist_piStrongProd [Finite ι] {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected)
    (x y : ∀ i, V i) :
    (piStrongProd G).dist x y = ⨆ i, (G i).dist (x i) (y i) :=
  dist_piStrongProd_of_reachable fun i ↦ hG i (x i) (y i)

/-- A finite indexed strong product of preconnected graphs is preconnected. -/
theorem Preconnected.piStrongProd [Finite ι] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Preconnected) : (piStrongProd G).Preconnected := fun x y ↦
  reachable_piStrongProd_iff.mpr fun i ↦ hG i (x i) (y i)

/-- A finite indexed strong product of connected graphs is connected. -/
theorem Connected.piStrongProd [Finite ι] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) : (piStrongProd G).Connected :=
  have : Nonempty (∀ i, V i) := ⟨fun i ↦ Classical.choice (hG i).nonempty⟩
  ⟨Preconnected.piStrongProd fun i ↦ (hG i).preconnected⟩

/-- A finite indexed strong product `PaperLib.SimpleGraph.piStrongProd G` is connected if and only
if every factor `G i` is connected. -/
@[grind =]
theorem connected_piStrongProd_iff [Finite ι] {G : ∀ i, SimpleGraph (V i)} :
    (piStrongProd G).Connected ↔ ∀ i, (G i).Connected := by
  classical
  refine ⟨fun h i ↦ ?_, fun hG ↦ Connected.piStrongProd hG⟩
  obtain ⟨b⟩ := h.nonempty
  have : Nonempty (V i) := ⟨b i⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach := reachable_piStrongProd_iff.mp (h (Function.update b i u) (Function.update b i v)) i
  simpa using hreach

end IndexedMetric

/-! ### 4. Concrete Metric and Delayed-Walk Witnesses -/

section ConcreteMetricWitnesses

private lemma pathGraph_two_dist_0_1 : (pathGraph 2).dist 0 1 = 1 := by
  have he : (pathGraph 2).edist 0 1 = 1 :=
    edist_eq_one_iff_adj.mpr (by rw [pathGraph_adj]; decide)
  exact Nat.cast_injective (R := ℕ∞) <|
    ((connected_pathGraph.mpr (by decide) 0 1).coe_dist_eq_edist.trans he).trans Nat.cast_one.symm

private lemma pathGraph_three_dist_0_2 : (pathGraph 3).dist 0 2 = 2 := by
  have he : (pathGraph 3).edist 0 2 = 2 := edist_eq_two_iff.mpr
    ⟨by decide, fun h ↦ by rw [pathGraph_adj] at h; exact absurd h (by decide),
      ⟨1, by rw [mem_commonNeighbors, pathGraph_adj, pathGraph_adj]; decide⟩⟩
  exact Nat.cast_injective (R := ℕ∞) <|
    ((connected_pathGraph.mpr (by decide) 0 2).coe_dist_eq_edist.trans he).trans
      (Nat.cast_ofNat (R := ℕ∞)).symm

private lemma pathGraph_four_dist_0_3 : (pathGraph 4).dist 0 3 = 3 := by
  let w : (pathGraph 4).Walk 0 3 :=
    .cons (v := (1 : Fin 4)) (by rw [pathGraph_adj]; decide)
      (.cons (v := (2 : Fin 4)) (by rw [pathGraph_adj]; decide)
        (.cons (by rw [pathGraph_adj]; decide) .nil))
  have hle : (pathGraph 4).edist 0 3 ≤ 3 := by simpa [w] using edist_le w
  have hlt : 2 < (pathGraph 4).edist 0 3 := by
    rw [two_lt_edist_iff]
    refine ⟨by decide, fun h ↦ by rw [pathGraph_adj] at h; exact absurd h (by decide), ?_⟩
    ext x
    fin_cases x <;> simp [mem_commonNeighbors, pathGraph_adj]
  have he : (pathGraph 4).edist 0 3 = 3 := le_antisymm hle (Order.add_one_le_of_lt hlt)
  exact Nat.cast_injective (R := ℕ∞) <|
    ((connected_pathGraph.mpr (by decide) 0 3).coe_dist_eq_edist.trans he).trans
      (Nat.cast_ofNat (R := ℕ∞)).symm

/-- Concrete distance witness on `pathGraph 2 ⊠ pathGraph 3`:
`(pathGraph 2 ⊠ pathGraph 3).dist (0, 0) (1, 2) = max 1 2 = 2`. -/
theorem strongProd_pathGraph_two_three_dist :
    (pathGraph 2 ⊠ pathGraph 3).dist (0, 0) (1, 2) = 2 ∧
      (pathGraph 2 ⊠ pathGraph 3).edist (0, 0) (1, 2) = 2 := by
  have hdist : (pathGraph 2 ⊠ pathGraph 3).dist (0, 0) (1, 2) = 2 := by
    rw [dist_strongProd (connected_pathGraph.mpr (by decide))
      (connected_pathGraph.mpr (by decide)), pathGraph_two_dist_0_1, pathGraph_three_dist_0_2]
    rfl
  have hed : (pathGraph 2 ⊠ pathGraph 3).edist (0, 0) (1, 2) = 2 := by
    rw [← (connected_strongProd_iff.mpr ⟨connected_pathGraph.mpr (by decide),
      connected_pathGraph.mpr (by decide)⟩ (0, 0) (1, 2)).coe_dist_eq_edist, hdist]
    rfl
  exact ⟨hdist, hed⟩

/-- Concrete opposite-corner distance witness on `pathGraph 3 ⊠ pathGraph 4`:
`(pathGraph 3 ⊠ pathGraph 4).dist (0, 0) (2, 3) = max 2 3 = 3`. -/
theorem strongProd_pathGraph_three_four_dist :
    (pathGraph 3 ⊠ pathGraph 4).dist (0, 0) (2, 3) = 3 ∧
      (pathGraph 3 ⊠ pathGraph 4).edist (0, 0) (2, 3) = 3 := by
  have hdist : (pathGraph 3 ⊠ pathGraph 4).dist (0, 0) (2, 3) = 3 := by
    rw [dist_strongProd (connected_pathGraph.mpr (by decide))
      (connected_pathGraph.mpr (by decide)), pathGraph_three_dist_0_2, pathGraph_four_dist_0_3]
    rfl
  have hed : (pathGraph 3 ⊠ pathGraph 4).edist (0, 0) (2, 3) = 3 := by
    rw [← (connected_strongProd_iff.mpr ⟨connected_pathGraph.mpr (by decide),
      connected_pathGraph.mpr (by decide)⟩ (0, 0) (2, 3)).coe_dist_eq_edist, hdist]
    rfl
  exact ⟨hdist, hed⟩

/- Concrete delayed-final-step walk witness for `PaperLib.SimpleGraph.Walk.strongProdJoin`:
joining the length-`2` path `(0, 1, 2)` in `pathGraph 3` with the length-`3` path `(0, 1, 2, 3)`
in `pathGraph 4` produces a walk of length `3` whose internal vertices project strictly inside
`p.internalVertices` and `q.internalVertices` simultaneously. -/
example :
    let p : (pathGraph 3).Walk 0 2 :=
      .cons (v := (1 : Fin 3)) (by rw [pathGraph_adj]; decide)
        (.cons (by rw [pathGraph_adj]; decide) .nil)
    let q : (pathGraph 4).Walk 0 3 :=
      .cons (v := (1 : Fin 4)) (by rw [pathGraph_adj]; decide)
        (.cons (v := (2 : Fin 4)) (by rw [pathGraph_adj]; decide)
          (.cons (by rw [pathGraph_adj]; decide) .nil))
    (Walk.strongProdJoin p q).length = 3 ∧
      (Walk.strongProdJoin p q).internalVertices.map Prod.snd = q.internalVertices ∧
      ∀ x ∈ (Walk.strongProdJoin p q).internalVertices,
        x.1 ∈ p.internalVertices ∧ x.2 ∈ q.internalVertices := by
  intro p q
  refine ⟨by rw [Walk.length_strongProdJoin]; rfl,
    Walk.internalVertices_strongProdJoin_map_snd_of_le (by decide),
    Walk.mem_internalVertices_strongProdJoin (by decide) (by decide)⟩

/- Concrete finite indexed metric and connectedness witness on `Fin 3` for the family
`i ↦ pathGraph (i.1 + 2)` (`P₂`, `P₃`, `P₄`): the indexed strong product is connected and has
opposite-corner distance `⨆ i, dist = 3`. -/
example :
    let G : ∀ i : Fin 3, SimpleGraph (Fin (i.1 + 2)) := fun i ↦ pathGraph (i.1 + 2)
    (piStrongProd G).Connected ∧
      (piStrongProd G).dist (fun _ ↦ 0) (fun i ↦ ⟨i.1 + 1, by omega⟩) = 3 := by
  intro G
  have hconn : ∀ i : Fin 3, (G i).Connected := fun i ↦ connected_pathGraph.mpr (by omega)
  refine ⟨connected_piStrongProd_iff.mpr hconn, ?_⟩
  rw [dist_piStrongProd hconn]
  have h0 : (G 0).dist 0 ⟨0 + 1, by omega⟩ = 1 := pathGraph_two_dist_0_1
  have h1 : (G 1).dist 0 ⟨1 + 1, by omega⟩ = 2 := pathGraph_three_dist_0_2
  have h2 : (G 2).dist 0 ⟨2 + 1, by omega⟩ = 3 := pathGraph_four_dist_0_3
  refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
  · fin_cases i
    · change (G 0).dist 0 ⟨0 + 1, by omega⟩ ≤ 3
      rw [h0]
      decide
    · change (G 1).dist 0 ⟨1 + 1, by omega⟩ ≤ 3
      rw [h1]
      decide
    · change (G 2).dist 0 ⟨2 + 1, by omega⟩ ≤ 3
      rw [h2]
  · calc (3 : ℕ)
        = (G 2).dist 0 ⟨2 + 1, by omega⟩ := h2.symm
      _ ≤ ⨆ i : Fin 3, (G i).dist 0 ⟨i.1 + 1, by omega⟩ :=
          le_ciSup (Finite.bddAbove_range (fun i : Fin 3 ↦ (G i).dist 0 ⟨i.1 + 1, by omega⟩)) 2

end ConcreteMetricWitnesses

end PaperLib.SimpleGraph
