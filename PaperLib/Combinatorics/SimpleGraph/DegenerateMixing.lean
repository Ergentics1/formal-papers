module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.Recoloring

/-!
# Degenerate Graph Recoloring, Mixing, and Diameter Bounds

This module develops unbundled proper colorings (`PaperLib.SimpleGraph.IsProperColoring`), the
canonical least free color on a bounded set (`SimpleGraph.leastFreeColor`), coloring restriction
and single-vertex extension (`SimpleGraph.Coloring.induce`, `SimpleGraph.Coloring.extendOfNe`),
stuttering-free walk compression preserving per-vertex recolor counts
(`SimpleGraph.IsRecoloringSeqFrom.exists_walk_vertexRecolorCount_le`), a general lookahead lifting
lemma (`SimpleGraph.exists_isRecoloringSeqFrom_of_induce_ne`), the Dyer–Flaxman–Frieze–Vigoda and
Cereceda–van den Heuvel–Johnson mixing and exponential diameter theorems for `d`-degenerate graphs
with `k ≥ d + 2` colors, Cereceda's quadratic recoloring diameter bound for `k ≥ 2 * d + 1` colors,
and concrete `[Nontrivial]` witnesses on `Fin 3` and `cycleGraph 4`.

## Main declarations

- `PaperLib.SimpleGraph.IsProperColoring`, `PaperLib.SimpleGraph.isProperColoring_iff`,
  `PaperLib.SimpleGraph.IsProperColoring.toColoring`,
  `SimpleGraph.isProperColoring_update_of_forall_adj_ne`, `SimpleGraph.leastFreeColor`,
  `SimpleGraph.exists_free_color_of_card_le`
- `SimpleGraph.Coloring.induce`, `SimpleGraph.Coloring.extendOfNe`,
  `SimpleGraph.Walk.length_eq_sum_vertexRecolorCount_support`,
  `SimpleGraph.IsRecoloringSeqFrom.exists_walk_forall_vertexRecolorCount_le`,
  `SimpleGraph.IsRecoloringSeqFrom.exists_walk_vertexRecolorCount_le`
- `SimpleGraph.exists_isRecoloringSeqFrom_of_induce_ne`
- `SimpleGraph.IsSubgraphDegenerate.exists_isRecoloringSeqFrom_sum_le_two_pow_sub_one`,
  `SimpleGraph.IsSubgraphDegenerate.isKMixing`,
  `SimpleGraph.IsSubgraphDegenerate.isKMixing_of_sub_one`,
  `SimpleGraph.IsSubgraphDegenerate.ediam_recoloringGraph_le_two_pow_sub_one`,
  `SimpleGraph.IsSubgraphDegenerate.diam_recoloringGraph_le_two_pow_sub_one`,
  `SimpleGraph.IsSubgraphDegenerate.ediam_recoloringGraph_le_pow`,
  `SimpleGraph.IsSubgraphDegenerate.diam_recoloringGraph_le_pow`,
  `SimpleGraph.IsDegenerate.isKMixing`, `SimpleGraph.IsDegenerate.isKMixing_of_sub_one`,
  `SimpleGraph.IsDegenerate.ediam_recoloringGraph_le_two_pow_sub_one`,
  `SimpleGraph.IsDegenerate.diam_recoloringGraph_le_two_pow_sub_one`,
  `SimpleGraph.IsDegenerate.ediam_recoloringGraph_le_pow`,
  `SimpleGraph.IsDegenerate.diam_recoloringGraph_le_pow`,
  `SimpleGraph.isKMixing_of_degeneracy_add_two_le`,
  `SimpleGraph.ediam_recoloringGraph_le_pow_of_degeneracy_add_two_le`,
  `SimpleGraph.diam_recoloringGraph_le_pow_of_degeneracy_add_two_le`
- `SimpleGraph.IsSubgraphDegenerate.exists_isRecoloringSeqFrom_count_le_card`,
  `SimpleGraph.IsSubgraphDegenerate.ediam_recoloringGraph_le_sq`,
  `SimpleGraph.IsSubgraphDegenerate.diam_recoloringGraph_le_sq`,
  `SimpleGraph.IsSubgraphDegenerate.ediam_recoloringGraph_le_sq_of_sub_one`,
  `SimpleGraph.IsSubgraphDegenerate.diam_recoloringGraph_le_sq_of_sub_one`,
  `SimpleGraph.IsDegenerate.exists_isRecoloringSeqFrom_count_le_card`,
  `SimpleGraph.IsDegenerate.ediam_recoloringGraph_le_sq`,
  `SimpleGraph.IsDegenerate.diam_recoloringGraph_le_sq`,
  `SimpleGraph.ediam_recoloringGraph_le_sq_of_two_mul_degeneracy_add_one_le`,
  `SimpleGraph.diam_recoloringGraph_le_sq_of_two_mul_degeneracy_add_one_le`
- `SimpleGraph.exists_nontrivial_isProperColoring`,
  `SimpleGraph.exists_nontrivial_not_isProperColoring`,
  `SimpleGraph.leastFreeColor_witness_fin_three`,
  `SimpleGraph.degenerateMixing_witness_cycleGraph_four`
-/

@[expose] public section

open scoped Finset

namespace PaperLib.SimpleGraph

section ProperColoring

variable {V α : Type*}

/-- Unbundled proper coloring predicate: adjacent vertices receive distinct colors. -/
def IsProperColoring (G : _root_.SimpleGraph V) (c : V → α) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

/-- Logical characterization of `PaperLib.SimpleGraph.IsProperColoring`. -/
@[simp, grind =]
theorem isProperColoring_iff {G : _root_.SimpleGraph V} {c : V → α} :
    IsProperColoring G c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := Iff.rfl

/-- Passing to a spanning subgraph preserves `PaperLib.SimpleGraph.IsProperColoring`. -/
theorem IsProperColoring.mono_graph {G H : _root_.SimpleGraph V} {c : V → α}
    (hc : IsProperColoring G c) (hHG : H ≤ G) : IsProperColoring H c :=
  fun _ _ hadj ↦ hc (hHG hadj)

/-- Bundle an unbundled proper coloring into `G.Coloring α`. -/
def IsProperColoring.toColoring {G : _root_.SimpleGraph V} {c : V → α}
    (hc : IsProperColoring G c) : G.Coloring α :=
  _root_.SimpleGraph.Coloring.mk c fun h ↦ hc h

/-- Coercion to `V → α` of `IsProperColoring.toColoring` recovers the underlying function. -/
@[simp]
theorem IsProperColoring.coe_toColoring {G : _root_.SimpleGraph V} {c : V → α}
    (hc : IsProperColoring G c) : ⇑hc.toColoring = c := rfl

end ProperColoring

end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph (IsProperColoring)

/-! ### Unbundled Proper Colorings and Canonical Least Free Color -/

section ProperColoring

variable {V α : Type*}

/-- Definitional expansion of `PaperLib.SimpleGraph.IsProperColoring`. -/
theorem isProperColoring_def (G : SimpleGraph V) (c : V → α) :
    IsProperColoring G c = ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := rfl

/-- Every vertex map is a proper coloring of the edgeless graph `⊥`. -/
theorem isProperColoring_bot (c : V → α) : IsProperColoring (⊥ : SimpleGraph V) c :=
  fun _ _ h ↦ h.elim

/-- Every bundled `G.Coloring α` induces an unbundled `IsProperColoring`. -/
theorem Coloring.isProperColoring {G : SimpleGraph V} (c : G.Coloring α) :
    IsProperColoring G c := fun _ _ h ↦ c.valid h

/-- Updating a single vertex `v` in a proper coloring to a color `a` absent from its neighborhood
yields a proper coloring. -/
theorem isProperColoring_update_of_forall_adj_ne [DecidableEq V] {G : SimpleGraph V} {c : V → α}
    (hc : IsProperColoring G c) (v : V) {a : α} (ha : ∀ u : V, G.Adj v u → c u ≠ a) :
    IsProperColoring G (Function.update c v a) := by
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact (G.irrefl (hx ▸ hy ▸ hxy)).elim
  · simp [hx, hy, (ha y (hx ▸ hxy)).symm]
  · simp [hx, hy, ha x (hy ▸ hxy).symm]
  · simp [hx, hy, hc hxy]

/-- The canonical least color in `Fin (k + 1)` not taken by `c` on `S`, given `S.card ≤ k`. -/
def leastFreeColor {S : Finset V} {k : ℕ} (c : V → Fin (k + 1)) (hS : S.card ≤ k) : Fin (k + 1) :=
  (Finset.univ \ S.image c).min' (Finset.sdiff_nonempty.mpr fun hsub ↦ by
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega)

/-- Definitional expansion of `SimpleGraph.leastFreeColor`. -/
theorem leastFreeColor_def {S : Finset V} {k : ℕ} (c : V → Fin (k + 1)) (hS : S.card ≤ k)
    (hne : (Finset.univ \ S.image c).Nonempty) :
    leastFreeColor c hS = (Finset.univ \ S.image c).min' hne := rfl

/-- `SimpleGraph.leastFreeColor` avoids every color in `S.image c`. -/
theorem leastFreeColor_notMem_image {S : Finset V} {k : ℕ} (c : V → Fin (k + 1))
    (hS : S.card ≤ k) : leastFreeColor c hS ∉ S.image c :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2

/-- Every vertex `v ∈ S` has color distinct from `leastFreeColor c hS`. -/
theorem ne_leastFreeColor_of_mem {S : Finset V} {k : ℕ} (c : V → Fin (k + 1))
    (hS : S.card ≤ k) {v : V} (hv : v ∈ S) : c v ≠ leastFreeColor c hS :=
  fun heq ↦ leastFreeColor_notMem_image c hS (Finset.mem_image.mpr ⟨v, hv, heq⟩)

/-- `leastFreeColor c hS` is at most any color `a : Fin (k + 1)` unused on `S`. -/
theorem leastFreeColor_le_of_forall_ne {S : Finset V} {k : ℕ} (c : V → Fin (k + 1))
    (hS : S.card ≤ k) {a : Fin (k + 1)} (ha : ∀ v ∈ S, c v ≠ a) :
    leastFreeColor c hS ≤ a := by
  refine Finset.min'_le _ a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun himg ↦ ?_⟩)
  obtain ⟨v, hv, hcv⟩ := Finset.mem_image.mp himg
  exact ha v hv hcv

/-- Whenever `S.card < k`, there exists a color `a : Fin k` absent from `c` on `S`. -/
theorem exists_free_color_of_card_le {S : Finset V} {k : ℕ} (c : V → Fin k)
    (hS : S.card < k) : ∃ a : Fin k, ∀ v ∈ S, c v ≠ a := by
  cases k with
  | zero => simp at hS
  | succ m =>
    have hle : S.card ≤ m := Nat.lt_succ_iff.mp hS
    exact ⟨leastFreeColor c hle, fun v hv ↦ ne_leastFreeColor_of_mem c hle hv⟩

end ProperColoring

/-! ### Coloring Restriction, Extension, and Stuttering-Free Walk Compression -/

section WalkAndExtension

variable {V α : Type*}

/-- Restrict a proper coloring of `G` to an induced subgraph `G.induce S`. -/
def Coloring.induce {G : SimpleGraph V} (c : G.Coloring α) (S : Set V) :
    (G.induce S).Coloring α :=
  c.comap (Embedding.induce S).toHom

/-- Definitional expansion of `SimpleGraph.Coloring.induce`. -/
theorem Coloring.induce_def {G : SimpleGraph V} (c : G.Coloring α) (S : Set V) :
    c.induce S = c.comap (Embedding.induce S).toHom := rfl

/-- Evaluation of `SimpleGraph.Coloring.induce` on a vertex of `S`. -/
@[simp]
theorem Coloring.induce_apply {G : SimpleGraph V} (c : G.Coloring α) (S : Set V) (v : S) :
    c.induce S v = c v.1 := rfl

/-- Extend a proper coloring `c'` of `G.induce {v : V | v ≠ u}` to `G` by assigning color `a` to
`u`, provided no neighbor of `u` already has color `a` under `c'`. -/
noncomputable def Coloring.extendOfNe {G : SimpleGraph V} (u : V)
    (c' : (G.induce {v : V | v ≠ u}).Coloring α) (a : α)
    (ha : ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ a) : G.Coloring α := by
  classical
  refine Coloring.mk (fun v ↦ if hv : v = u then a else c' ⟨v, hv⟩) fun {x y} hxy ↦ ?_
  by_cases hx : x = u <;> by_cases hy : y = u
  · exact (G.irrefl (hx ▸ hy ▸ hxy)).elim
  · simp only [hx, hy, ↓reduceDIte]; exact (ha y (hx ▸ hxy)).symm
  · simp only [hx, hy, ↓reduceDIte]; exact ha x (hy ▸ hxy).symm
  · simp only [hx, hy, ↓reduceDIte]; exact c'.valid hxy

/-- At the distinguished vertex `u`, `Coloring.extendOfNe` returns `a`. -/
@[simp]
theorem Coloring.extendOfNe_self {G : SimpleGraph V} (u : V)
    (c' : (G.induce {v : V | v ≠ u}).Coloring α) (a : α)
    (ha : ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ a) :
    Coloring.extendOfNe u c' a ha u = a := by
  classical simp [Coloring.extendOfNe, Coloring.mk]

/-- Away from `u`, `Coloring.extendOfNe` agrees with `c'`. -/
@[simp]
theorem Coloring.extendOfNe_of_ne {G : SimpleGraph V} (u : V)
    (c' : (G.induce {v : V | v ≠ u}).Coloring α) (a : α)
    (ha : ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ a) {w : V} (hw : w ≠ u) :
    Coloring.extendOfNe u c' a ha w = c' ⟨w, hw⟩ := by
  classical simp [Coloring.extendOfNe, Coloring.mk, hw]

/-- Restricting `Coloring.extendOfNe u c' a ha` back to `{v : V | v ≠ u}` recovers `c'`. -/
@[simp]
theorem Coloring.induce_extendOfNe {G : SimpleGraph V} (u : V)
    (c' : (G.induce {v : V | v ≠ u}).Coloring α) (a : α)
    (ha : ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ a) :
    (Coloring.extendOfNe u c' a ha).induce {v : V | v ≠ u} = c' := by
  ext ⟨v, hv⟩
  rw [Coloring.induce_apply, Coloring.extendOfNe_of_ne _ _ _ _ hv]

/-- Extending the restriction `c.induce {v : V | v ≠ u}` with `c u` recovers `c`. -/
@[simp]
theorem Coloring.extendOfNe_induce_self {G : SimpleGraph V} (c : G.Coloring α) (u : V) :
    Coloring.extendOfNe u (c.induce {v : V | v ≠ u}) (c u)
      (fun v hv ↦ show (c.induce {v : V | v ≠ u}) ⟨v, hv.ne.symm⟩ ≠ c u from (c.valid hv).symm) =
      c := by
  ext w
  by_cases hw : w = u
  · subst hw; exact Coloring.extendOfNe_self _ _ _ _
  · rw [Coloring.extendOfNe_of_ne _ _ _ _ hw, Coloring.induce_apply]

/-- Every walk `W` in `G.recoloringGraph α` has length equal to the sum of per-vertex recolor
counts along `W.support`. -/
theorem Walk.length_eq_sum_vertexRecolorCount_support {G : SimpleGraph V} {α : Type*}
    [Fintype V] [DecidableEq α] {c₁ c₂ : G.Coloring α}
    (W : (G.recoloringGraph α).Walk c₁ c₂) :
    W.length = ∑ v : V, vertexRecolorCount W.support v := by
  classical
  induction W with
  | nil => simp
  | @cons a b c hadj W' ih =>
    have hsup : (Walk.cons hadj W').support = a :: W'.support := rfl
    rw [Walk.length_cons, hsup, ih]
    have hhead : ∃ L', W'.support = b :: L' := by
      cases W' with | nil => exact ⟨[], rfl⟩ | cons _ _ => exact ⟨_, rfl⟩
    obtain ⟨L', hL'⟩ := hhead
    rw [hL']
    simp_rw [vertexRecolorCount_cons_cons, Finset.sum_add_distrib]
    obtain ⟨v₀, hv₀, huniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj
    have hstep : ∑ v : V, (if a v = b v then 0 else 1) = 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      have hzero : ∀ v ∈ Finset.univ.erase v₀, (if a v = b v then 0 else 1) = 0 := by
        intro v hv
        have heq : a v = b v := by_contra fun hne ↦ (Finset.mem_erase.mp hv).1 (huniq v hne)
        simp [heq]
      rw [Finset.sum_eq_zero hzero, add_zero]; simp [hv₀]
    omega

private lemma exists_walk_forall_count_aux {G : SimpleGraph V} {α : Type*} [DecidableEq α] :
    ∀ (L : List (G.Coloring α)) {c₁ c₂ : G.Coloring α},
      G.IsRecoloringSeq α L → L.head? = some c₁ → L.getLast? = some c₂ →
      ∃ W : (G.recoloringGraph α).Walk c₁ c₂,
        ∀ v : V, vertexRecolorCount W.support v ≤ vertexRecolorCount L v
  | [], _, _, _, hhead, _ => by simp at hhead
  | [c], _, _, _, hhead, hlast => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    subst hhead hlast; exact ⟨Walk.nil, fun v ↦ by simp⟩
  | a :: b :: L, _, c₂, hseq, hhead, hlast => by
    classical
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    obtain ⟨hstep, htail⟩ := isRecoloringSeq_cons_cons.mp hseq
    have hlast' : (b :: L).getLast? = some c₂ := by simpa using hlast
    obtain ⟨W', hW'⟩ := exists_walk_forall_count_aux (b :: L) htail rfl hlast'
    by_cases hab : a = b
    · subst hab; refine ⟨W', fun v ↦ ?_⟩
      rw [vertexRecolorCount_cons_cons]; exact (hW' v).trans (Nat.le_add_left _ _)
    · have hadj : (G.recoloringGraph α).Adj a b := recoloringGraph_adj.mpr ⟨hab, hstep⟩
      refine ⟨Walk.cons hadj W', fun v ↦ ?_⟩
      have hsup : (Walk.cons hadj W').support = a :: W'.support := rfl
      have hhead' : ∃ L', W'.support = b :: L' := by
        cases W' with | nil => exact ⟨[], rfl⟩ | cons _ _ => exact ⟨_, rfl⟩
      obtain ⟨L', hL'⟩ := hhead'
      have hcnt := hW' v
      rw [hL'] at hcnt
      rw [hsup, hL', vertexRecolorCount_cons_cons, vertexRecolorCount_cons_cons]
      exact Nat.add_le_add_left hcnt _

/-- Every recoloring sequence `L` from `c₁` to `c₂` compresses to a walk `W` in
`G.recoloringGraph α` without increasing any vertex's recolor count. -/
theorem IsRecoloringSeqFrom.exists_walk_forall_vertexRecolorCount_le {G : SimpleGraph V}
    {α : Type*} [DecidableEq α] {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)}
    (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    ∃ W : (G.recoloringGraph α).Walk c₁ c₂,
      ∀ v : V, vertexRecolorCount W.support v ≤ vertexRecolorCount L v :=
  exists_walk_forall_count_aux L hL.1 hL.2.1 hL.2.2

/-- Every recoloring sequence `L` from `c₁` to `c₂` compresses to a walk `W` in
`G.recoloringGraph α` with `∀ v, vertexRecolorCount W.support v ≤ vertexRecolorCount L v` and
`W.length ≤ ∑ v : V, vertexRecolorCount L v`. -/
theorem IsRecoloringSeqFrom.exists_walk_vertexRecolorCount_le {G : SimpleGraph V} {α : Type*}
    [Fintype V] [DecidableEq α] {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)}
    (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    ∃ W : (G.recoloringGraph α).Walk c₁ c₂,
      (∀ v : V, vertexRecolorCount W.support v ≤ vertexRecolorCount L v) ∧
      W.length ≤ ∑ v : V, vertexRecolorCount L v := by
  obtain ⟨W, hW⟩ := hL.exists_walk_forall_vertexRecolorCount_le
  refine ⟨W, hW, ?_⟩
  rw [W.length_eq_sum_vertexRecolorCount_support]
  exact Finset.sum_le_sum fun v _ ↦ hW v

end WalkAndExtension

/-! ### General Lookahead Recoloring Lifting Lemma -/

section LookaheadLift

variable {V : Type*}

private lemma sum_eq_apply_add_sum_ne [Fintype V] [DecidableEq V] (u : V) (f : V → ℕ) :
    ∑ v : V, f v = f u + ∑ v : {v : V | v ≠ u}, f v.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)]
  congr 1
  rw [← Finset.sum_coe_sort (Finset.univ.erase u)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl

private lemma card_ne_add_one [Fintype V] [DecidableEq V] (u : V) :
    Fintype.card {v : V | v ≠ u} + 1 = Fintype.card V := by
  have hcard : Fintype.card {v : V | v ≠ u} = #(Finset.univ.erase u) := by
    rw [← Fintype.card_coe (Finset.univ.erase u)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp).symm
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨u⟩)

private lemma vertexRecolorCount_append_tail_of_getLast?_eq_head? {G : SimpleGraph V} {α : Type*}
    [DecidableEq α] :
    ∀ {L₁ L₂ : List (G.Coloring α)} {c : G.Coloring α},
      L₁.getLast? = some c → L₂.head? = some c → ∀ v : V,
        vertexRecolorCount (L₁ ++ L₂.tail) v =
          vertexRecolorCount L₁ v + vertexRecolorCount L₂ v
  | [], _, _, hlast, _, _ => by simp at hlast
  | [a], L₂, c, hlast, hhead, v => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    cases L₂ with
    | nil => simp at hhead
    | cons b L₂' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases L₂' <;> simp
  | a :: b :: L₁', L₂, c, hlast, hhead, v => by
    have hlast' : (b :: L₁').getLast? = some c := by simpa using hlast
    have ih := vertexRecolorCount_append_tail_of_getLast?_eq_head? hlast' hhead v
    rw [List.cons_append] at ih
    rw [List.cons_append, List.cons_append, vertexRecolorCount_cons_cons,
      vertexRecolorCount_cons_cons, ih]
    omega

private def nbrFinsetNe [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : Finset {v : V | v ≠ u} :=
  Finset.univ.filter fun v ↦ G.Adj u v.1

private lemma card_nbrFinsetNe_eq_ncard [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : #(nbrFinsetNe G u) = (G.neighborSet u).ncard := by
  have himg : Subtype.val '' (nbrFinsetNe G u : Set {v : V | v ≠ u}) = G.neighborSet u := by
    ext w
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro ⟨⟨v, hv⟩, hmem, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
    · exact ⟨⟨w, hadj.ne.symm⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩), rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

private def nbrCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) {k : ℕ} (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))) : ℕ :=
  ∑ v : {v : V | v ≠ u}, if G.Adj u v.1 then vertexRecolorCount L' v else 0

@[simp]
private lemma nbrCount_nil [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) {k : ℕ} :
    nbrCount G u ([] : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))) = 0 := by
  simp [nbrCount]

@[simp]
private lemma nbrCount_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) {k : ℕ} (c' : (G.induce {v : V | v ≠ u}).Coloring (Fin k)) :
    nbrCount G u [c'] = 0 := by
  simp [nbrCount]

private lemma nbrCount_cons_cons [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) {k : ℕ}
    (c₁' c₂' : (G.induce {v : V | v ≠ u}).Coloring (Fin k))
    (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))) :
    nbrCount G u (c₁' :: c₂' :: L') =
      (∑ v : {v : V | v ≠ u}, if G.Adj u v.1 then (if c₁' v = c₂' v then 0 else 1) else 0) +
        nbrCount G u (c₂' :: L') := by
  simp only [nbrCount, vertexRecolorCount_cons_cons, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

private lemma nbrStep_le_one [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) {k : ℕ} {c₁' c₂' : (G.induce {v : V | v ≠ u}).Coloring (Fin k)}
    (hstep : ∃ v₀ : {v : V | v ≠ u}, ∀ v, v ≠ v₀ → c₁' v = c₂' v) :
    (∑ v : {v : V | v ≠ u}, if G.Adj u v.1 then (if c₁' v = c₂' v then 0 else 1) else 0) ≤ 1 := by
  obtain ⟨v₀, hv₀⟩ := hstep
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
  have hzero : ∀ v ∈ Finset.univ.erase v₀,
      (if G.Adj u v.1 then (if c₁' v = c₂' v then 0 else 1) else 0) = 0 :=
    fun v hv ↦ by simp [hv₀ v (Finset.mem_erase.mp hv).1]
  rw [Finset.sum_eq_zero hzero, add_zero]
  split_ifs <;> omega

private def nbrColors [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) {k : ℕ} :
    List ((G.induce {v : V | v ≠ u}).Coloring (Fin k)) → Finset (Fin k)
  | [] => ∅
  | c' :: L' => (nbrFinsetNe G u).image c' ∪ nbrColors G u L'

private lemma mem_nbrColors [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) {k : ℕ} :
    ∀ {L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))}
      {c' : (G.induce {v : V | v ≠ u}).Coloring (Fin k)},
      c' ∈ L' → ∀ v ∈ nbrFinsetNe G u, c' v ∈ nbrColors G u L'
  | [], _, hc', _, _ => by simp at hc'
  | c₁' :: L', c', hc', v, hv => by
    rcases List.mem_cons.mp hc' with rfl | hmem
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem c' hv)
    · exact Finset.mem_union_right _ (mem_nbrColors G u hmem v hv)

private lemma card_nbrColors_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) {k : ℕ} :
    ∀ (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))),
      (G.induce {v : V | v ≠ u}).IsRecoloringSeq (Fin k) L' → L' ≠ [] →
      #(nbrColors G u L') ≤ #(nbrFinsetNe G u) + nbrCount G u L'
  | [], _, hne => (hne rfl).elim
  | [c'], _, _ => by
    simp only [nbrColors, Finset.union_empty, nbrCount_singleton, add_zero]
    exact Finset.card_image_le
  | c₁' :: c₂' :: L', hseq, _ => by
    obtain ⟨⟨v₀, hv₀⟩, htail⟩ := isRecoloringSeq_cons_cons.mp hseq
    have ih := card_nbrColors_le G u (c₂' :: L') htail (List.cons_ne_nil c₂' L')
    rw [nbrCount_cons_cons]
    have hstep_sum :
        ∑ v : {v : V | v ≠ u}, (if G.Adj u v.1 then (if c₁' v = c₂' v then 0 else 1) else 0) =
          if G.Adj u v₀.1 then (if c₁' v₀ = c₂' v₀ then 0 else 1) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      have hzero : ∀ v ∈ Finset.univ.erase v₀,
          (if G.Adj u v.1 then (if c₁' v = c₂' v then 0 else 1) else 0) = 0 :=
        fun v hv ↦ by simp [hv₀ v (Finset.mem_erase.mp hv).1]
      rw [Finset.sum_eq_zero hzero, add_zero]
    rw [hstep_sum]
    by_cases hadj : G.Adj u v₀.1 ∧ c₁' v₀ ≠ c₂' v₀
    · have hsub :
          nbrColors G u (c₁' :: c₂' :: L') ⊆ insert (c₁' v₀) (nbrColors G u (c₂' :: L')) := by
        intro a ha
        rcases Finset.mem_union.mp ha with himg | htail_mem
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp himg
          by_cases hvv₀ : v = v₀
          · subst hvv₀; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem <| by
              rw [hv₀ v hvv₀]; exact mem_nbrColors G u (List.mem_cons_self ..) v hv
        · exact Finset.mem_insert_of_mem htail_mem
      have hcard_le : #(nbrColors G u (c₁' :: c₂' :: L')) ≤ 1 + #(nbrColors G u (c₂' :: L')) :=
        (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      simp only [hadj.1, hadj.2, ↓reduceIte]; omega
    · have hsub : nbrColors G u (c₁' :: c₂' :: L') ⊆ nbrColors G u (c₂' :: L') := by
        intro a ha
        rcases Finset.mem_union.mp ha with himg | htail_mem
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp himg
          by_cases hvv₀ : v = v₀
          · subst hvv₀
            have hcol : c₁' v = c₂' v :=
              by_contra fun hne ↦ hadj ⟨(Finset.mem_filter.mp hv).2, hne⟩
            rw [hcol]; exact mem_nbrColors G u (List.mem_cons_self ..) v hv
          · rw [hv₀ v hvv₀]; exact mem_nbrColors G u (List.mem_cons_self ..) v hv
        · exact htail_mem
      exact (Finset.card_le_card hsub).trans (ih.trans (by omega))

private lemma exists_split_of_le_nbrCount [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) {k : ℕ} :
    ∀ (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))),
      (G.induce {v : V | v ≠ u}).IsRecoloringSeq (Fin k) L' → L' ≠ [] →
      ∀ t : ℕ, t ≤ nbrCount G u L' →
      ∃ (L₁' L₂' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k)))
        (γ' : (G.induce {v : V | v ≠ u}).Coloring (Fin k)),
        L₁'.head? = L'.head? ∧ L₁'.getLast? = some γ' ∧
        L₂'.head? = some γ' ∧ L₂'.getLast? = L'.getLast? ∧
        (G.induce {v : V | v ≠ u}).IsRecoloringSeq (Fin k) L₁' ∧
        (G.induce {v : V | v ≠ u}).IsRecoloringSeq (Fin k) L₂' ∧
        nbrCount G u L₁' = t ∧
        (∀ v : {v : V | v ≠ u},
          vertexRecolorCount L' v = vertexRecolorCount L₁' v + vertexRecolorCount L₂' v)
  | [], _, hne, _, _ => (hne rfl).elim
  | [x], hseq, _, t, ht => by
    simp only [nbrCount_singleton, Nat.le_zero] at ht; subst ht
    exact ⟨[x], [x], x, rfl, rfl, rfl, rfl, hseq, hseq, nbrCount_singleton G u x, fun v ↦ by simp⟩
  | x :: y :: rest, hseq, _, t, ht => by
    rcases eq_or_ne t 0 with rfl | ht0
    · exact ⟨[x], x :: y :: rest, x, rfl, rfl, rfl, rfl, isRecoloringSeq_singleton _ x, hseq,
        nbrCount_singleton G u x, fun v ↦ by simp⟩
    · obtain ⟨hstep, htail⟩ := isRecoloringSeq_cons_cons.mp hseq
      set d₀ : ℕ := ∑ v : {v : V | v ≠ u},
        if G.Adj u v.1 then (if x v = y v then 0 else 1) else 0
      have hd₀_le : d₀ ≤ 1 := nbrStep_le_one G u hstep
      have hnc : nbrCount G u (x :: y :: rest) = d₀ + nbrCount G u (y :: rest) :=
        nbrCount_cons_cons G u x y rest
      by_cases htd₀ : t = 1 ∧ d₀ = 1
      · rcases htd₀ with ⟨rfl, hd1⟩
        refine ⟨[x, y], y :: rest, y, rfl, rfl, rfl, by simp,
          isRecoloringSeq_cons_cons.mpr ⟨hstep, isRecoloringSeq_singleton _ y⟩, htail,
          by rw [nbrCount_cons_cons, nbrCount_singleton, add_zero]; exact hd1,
          fun v ↦ by simp [vertexRecolorCount_cons_cons, vertexRecolorCount_singleton]⟩
      · have ht' : t - d₀ ≤ nbrCount G u (y :: rest) := by omega
        obtain ⟨L₁'', L₂'', γ', h1h, h1l, h2h, h2l, hs1, hs2, hnc1, hcnt⟩ :=
          exists_split_of_le_nbrCount G u (y :: rest) htail (List.cons_ne_nil y rest) (t - d₀) ht'
        have h1h' : L₁''.head? = some y := by simpa using h1h
        obtain ⟨L₁tail, hL₁⟩ : ∃ r, L₁'' = y :: r := by
          cases L₁'' with
          | nil => simp at h1h'
          | cons z r =>
            simp only [List.head?_cons, Option.some.injEq] at h1h'; subst h1h'; exact ⟨r, rfl⟩
        refine ⟨x :: L₁'', L₂'', γ', rfl, ?_, h2h, ?_, ?_, hs2, ?_, fun v ↦ ?_⟩
        · rw [hL₁] at h1l ⊢; simpa using h1l
        · simpa using h2l
        · rw [hL₁] at hs1 ⊢; exact isRecoloringSeq_cons_cons.mpr ⟨hstep, hs1⟩
        · rw [hL₁] at hnc1 ⊢; rw [nbrCount_cons_cons]; omega
        · have hcntv := hcnt v
          rw [hL₁] at hcntv ⊢; rw [vertexRecolorCount_cons_cons, vertexRecolorCount_cons_cons]
          omega

private noncomputable def liftSeq {G : SimpleGraph V} {k : ℕ} (u : V) (c₀ : Fin k) :
    ∀ (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))),
      (∀ c' ∈ L', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ c₀) →
      List (G.Coloring (Fin k))
  | [], _ => []
  | c' :: rest, havoid =>
    Coloring.extendOfNe u c' c₀ (havoid c' (List.mem_cons_self ..)) ::
      liftSeq u c₀ rest fun c'' hc'' ↦ havoid c'' (List.mem_cons_of_mem _ hc'')

private lemma liftSeq_isRecoloringSeq {G : SimpleGraph V} {k : ℕ} (u : V) (c₀ : Fin k) :
    ∀ (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k)))
      (havoid : ∀ c' ∈ L', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ c₀),
      (G.induce {v : V | v ≠ u}).IsRecoloringSeq (Fin k) L' →
      G.IsRecoloringSeq (Fin k) (liftSeq u c₀ L' havoid)
  | [], _, _ => isRecoloringSeq_nil G _
  | [c'], _, _ => isRecoloringSeq_singleton G _
  | c₁' :: c₂' :: rest, havoid, hseq => by
    obtain ⟨⟨v₀, hv₀⟩, htail⟩ := isRecoloringSeq_cons_cons.mp hseq
    have ih := liftSeq_isRecoloringSeq u c₀ (c₂' :: rest)
      (fun c'' hc'' ↦ havoid c'' (List.mem_cons_of_mem _ hc'')) htail
    change G.IsRecoloringSeq (Fin k)
      (Coloring.extendOfNe u c₁' c₀ _ :: Coloring.extendOfNe u c₂' c₀ _ ::
        liftSeq u c₀ rest _)
    refine isRecoloringSeq_cons_cons.mpr ⟨⟨v₀.1, fun w hw ↦ ?_⟩, ih⟩
    by_cases hwu : w = u
    · subst hwu; simp
    · rw [Coloring.extendOfNe_of_ne _ _ _ _ hwu, Coloring.extendOfNe_of_ne _ _ _ _ hwu]
      exact hv₀ ⟨w, hwu⟩ fun hsub ↦ hw (congrArg Subtype.val hsub)

private lemma liftSeq_head? {G : SimpleGraph V} {k : ℕ} (u : V) (c₀ : Fin k) :
    ∀ (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k)))
      (havoid : ∀ c' ∈ L', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ c₀)
      {α' : (G.induce {v : V | v ≠ u}).Coloring (Fin k)},
      L'.head? = some α' →
      ∃ hα : ∀ (v : V) (hv : G.Adj u v), α' ⟨v, hv.ne.symm⟩ ≠ c₀,
        (liftSeq u c₀ L' havoid).head? = some (Coloring.extendOfNe u α' c₀ hα)
  | [], _, _, hhead => by simp at hhead
  | c' :: _, havoid, _, hhead => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    exact ⟨havoid c' (List.mem_cons_self ..), rfl⟩

private lemma liftSeq_getLast? {G : SimpleGraph V} {k : ℕ} (u : V) (c₀ : Fin k) :
    ∀ (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k)))
      (havoid : ∀ c' ∈ L', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ c₀)
      {β' : (G.induce {v : V | v ≠ u}).Coloring (Fin k)},
      L'.getLast? = some β' →
      ∃ hβ : ∀ (v : V) (hv : G.Adj u v), β' ⟨v, hv.ne.symm⟩ ≠ c₀,
        (liftSeq u c₀ L' havoid).getLast? = some (Coloring.extendOfNe u β' c₀ hβ)
  | [], _, _, hlast => by simp at hlast
  | [c'], havoid, _, hlast => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
    exact ⟨havoid c' (List.mem_cons_self ..), rfl⟩
  | _ :: c₂' :: rest, havoid, β', hlast => by
    have hlast' : (c₂' :: rest).getLast? = some β' := by simpa using hlast
    obtain ⟨hβ, hl⟩ := liftSeq_getLast? u c₀ (c₂' :: rest)
      (fun c'' hc'' ↦ havoid c'' (List.mem_cons_of_mem _ hc'')) hlast'
    exact ⟨hβ, by simp only [liftSeq, List.getLast?_cons_cons]; exact hl⟩

private lemma liftSeq_vertexRecolorCount_ne {G : SimpleGraph V} {k : ℕ} (u : V) (c₀ : Fin k) :
    ∀ (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k)))
      (havoid : ∀ c' ∈ L', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ c₀)
      (v : {v : V | v ≠ u}),
      vertexRecolorCount (liftSeq u c₀ L' havoid) v.1 = vertexRecolorCount L' v
  | [], _, _ => by simp [liftSeq]
  | [c'], _, _ => by simp [liftSeq]
  | c₁' :: c₂' :: rest, havoid, v => by
    have ih := liftSeq_vertexRecolorCount_ne u c₀ (c₂' :: rest)
      (fun c'' hc'' ↦ havoid c'' (List.mem_cons_of_mem _ hc'')) v
    rw [liftSeq] at ih
    simp only [liftSeq, vertexRecolorCount_cons_cons, Coloring.extendOfNe_of_ne _ _ _ _ v.2]
    exact congrArg _ ih

private lemma liftSeq_vertexRecolorCount_self {G : SimpleGraph V} {k : ℕ} (u : V) (c₀ : Fin k) :
    ∀ (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k)))
      (havoid : ∀ c' ∈ L', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ c₀),
      vertexRecolorCount (liftSeq u c₀ L' havoid) u = 0
  | [], _ => by simp [liftSeq]
  | [c'], _ => by simp [liftSeq]
  | _ :: c₂' :: rest, havoid => by
    have ih := liftSeq_vertexRecolorCount_self u c₀ (c₂' :: rest)
      (fun c'' hc'' ↦ havoid c'' (List.mem_cons_of_mem _ hc''))
    rw [liftSeq] at ih
    simp only [liftSeq, vertexRecolorCount_cons_cons, Coloring.extendOfNe_self, ↓reduceIte,
      zero_add]
    exact ih

private lemma isRecoloringSeqFrom_extendOfNe_pair {G : SimpleGraph V} {α : Type*} (u : V)
    (c' : (G.induce {v : V | v ≠ u}).Coloring α) (a b : α)
    (ha : ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ a)
    (hb : ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ b) :
    IsRecoloringSeqFrom (Coloring.extendOfNe u c' a ha) (Coloring.extendOfNe u c' b hb)
      [Coloring.extendOfNe u c' a ha, Coloring.extendOfNe u c' b hb] :=
  ⟨isRecoloringSeq_cons_cons.mpr ⟨⟨u, fun w hw ↦ by simp [hw]⟩,
    isRecoloringSeq_singleton G _⟩, rfl, rfl⟩

private lemma eq_of_nbrCount_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) {k : ℕ} :
    ∀ (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k)))
      {α' : (G.induce {v : V | v ≠ u}).Coloring (Fin k)},
      L'.head? = some α' → nbrCount G u L' = 0 →
      ∀ c' ∈ L', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ = α' ⟨v, hv.ne.symm⟩
  | [], _, hhead, _, _, _, _, _ => by simp at hhead
  | [x], α', hhead, _, c', hc', v, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.mem_singleton] at hc'
    subst hhead hc'; rfl
  | x :: y :: rest, α', hhead, hzero, c', hc', v, hadj => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [nbrCount_cons_cons] at hzero
    have hsum0 : (∑ w : {w : V | w ≠ u},
        if G.Adj u w.1 then (if x w = y w then 0 else 1) else 0) = 0 := by omega
    have hrest0 : nbrCount G u (y :: rest) = 0 := by omega
    have hv_eq : x ⟨v, hadj.ne.symm⟩ = y ⟨v, hadj.ne.symm⟩ := by
      have hterm : (if G.Adj u v then (if x ⟨v, hadj.ne.symm⟩ = y ⟨v, hadj.ne.symm⟩ then 0 else 1)
          else 0) = 0 :=
        Finset.sum_eq_zero_iff.mp hsum0 ⟨v, hadj.ne.symm⟩ (Finset.mem_univ _)
      by_contra hne; simp [hadj, hne] at hterm
    rcases List.mem_cons.mp hc' with rfl | hmem
    · rfl
    · exact (eq_of_nbrCount_zero G u (y :: rest) rfl hrest0 c' hmem v hadj).trans hv_eq.symm

private lemma liftSeq_isRecoloringSeqFrom {G : SimpleGraph V} {k : ℕ} (u : V) (c₀ : Fin k)
    {L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))}
    {α' β' : (G.induce {v : V | v ≠ u}).Coloring (Fin k)}
    (hL' : IsRecoloringSeqFrom α' β' L')
    (havoid : ∀ c' ∈ L', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ c₀) :
    ∃ (hα : ∀ (v : V) (hv : G.Adj u v), α' ⟨v, hv.ne.symm⟩ ≠ c₀)
      (hβ : ∀ (v : V) (hv : G.Adj u v), β' ⟨v, hv.ne.symm⟩ ≠ c₀),
      IsRecoloringSeqFrom (Coloring.extendOfNe u α' c₀ hα)
        (Coloring.extendOfNe u β' c₀ hβ) (liftSeq u c₀ L' havoid) := by
  obtain ⟨hα, hh⟩ := liftSeq_head? u c₀ L' havoid hL'.2.1
  obtain ⟨hβ, hl⟩ := liftSeq_getLast? u c₀ L' havoid hL'.2.2
  exact ⟨hα, hβ, liftSeq_isRecoloringSeq u c₀ L' havoid hL'.1, hh, hl⟩

private lemma prepend_recolor_liftSeq {G : SimpleGraph V} (u : V) {k : ℕ}
    {α' γ' : (G.induce {v : V | v ≠ u}).Coloring (Fin k)}
    {L₁' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))}
    (hL₁' : IsRecoloringSeqFrom α' γ' L₁') (a₀ c₀ : Fin k)
    (ha₀ : ∀ (v : V) (hv : G.Adj u v), α' ⟨v, hv.ne.symm⟩ ≠ a₀)
    (hc₀ : ∀ c' ∈ L₁', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ c₀) :
    ∃ (hγ : ∀ (v : V) (hv : G.Adj u v), γ' ⟨v, hv.ne.symm⟩ ≠ c₀)
      (L : List (G.Coloring (Fin k))),
      IsRecoloringSeqFrom (Coloring.extendOfNe u α' a₀ ha₀)
        (Coloring.extendOfNe u γ' c₀ hγ) L ∧
      (∀ v : {v : V | v ≠ u}, vertexRecolorCount L v.1 = vertexRecolorCount L₁' v) ∧
      vertexRecolorCount L u ≤ 1 := by
  obtain ⟨hα, hγ, hmid⟩ := liftSeq_isRecoloringSeqFrom u c₀ hL₁' hc₀
  have hstart := isRecoloringSeqFrom_extendOfNe_pair u α' a₀ c₀ ha₀ hα
  refine ⟨hγ, [Coloring.extendOfNe u α' a₀ ha₀, Coloring.extendOfNe u α' c₀ hα] ++
    (liftSeq u c₀ L₁' hc₀).tail, hstart.append hmid, fun v ↦ ?_, ?_⟩
  · rw [vertexRecolorCount_append_tail_of_getLast?_eq_head? hstart.2.2 hmid.2.1,
      liftSeq_vertexRecolorCount_ne]
    simp [Coloring.extendOfNe_of_ne _ _ _ _ v.2]
  · rw [vertexRecolorCount_append_tail_of_getLast?_eq_head? hstart.2.2 hmid.2.1,
      liftSeq_vertexRecolorCount_self, add_zero]
    simp only [vertexRecolorCount_cons_cons, vertexRecolorCount_singleton, add_zero]
    split_ifs <;> omega

private lemma exists_free_color_avoiding [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) {d w k : ℕ} (hdeg : (G.neighborSet u).ncard ≤ d)
    (hk : d + w + 1 ≤ k) {L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))}
    (hseq : (G.induce {v : V | v ≠ u}).IsRecoloringSeq (Fin k) L') (hne : L' ≠ [])
    (hbound : nbrCount G u L' ≤ w) :
    ∃ c₀ : Fin k, ∀ c' ∈ L', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ c₀ := by
  have hlt : #(nbrColors G u L') < k := by
    calc #(nbrColors G u L') ≤ #(nbrFinsetNe G u) + nbrCount G u L' :=
          card_nbrColors_le G u L' hseq hne
      _ = (G.neighborSet u).ncard + nbrCount G u L' := by rw [card_nbrFinsetNe_eq_ncard]
      _ ≤ d + w := Nat.add_le_add hdeg hbound
      _ < k := by omega
  obtain ⟨c₀, hc₀⟩ := exists_free_color_of_card_le (S := nbrColors G u L') id hlt
  refine ⟨c₀, fun c' hc' v hv hcol ↦ ?_⟩
  have hv_mem : ⟨v, hv.ne.symm⟩ ∈ nbrFinsetNe G u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  exact hc₀ (c' ⟨v, hv.ne.symm⟩) (mem_nbrColors G u hc' ⟨v, hv.ne.symm⟩ hv_mem) hcol

private lemma lookahead_lift_aux [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) {d w k : ℕ} (hdeg : (G.neighborSet u).ncard ≤ d)
    (hw : 1 ≤ w) (hk : d + w + 1 ≤ k) :
    ∀ (R : ℕ) (L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))),
      nbrCount G u L' ≤ R →
      ∀ {α' β' : (G.induce {v : V | v ≠ u}).Coloring (Fin k)},
      IsRecoloringSeqFrom α' β' L' →
      ∀ (a₀ b₀ : Fin k)
        (ha₀ : ∀ (v : V) (hv : G.Adj u v), α' ⟨v, hv.ne.symm⟩ ≠ a₀)
        (hb₀ : ∀ (v : V) (hv : G.Adj u v), β' ⟨v, hv.ne.symm⟩ ≠ b₀),
      ∃ L : List (G.Coloring (Fin k)),
        IsRecoloringSeqFrom (Coloring.extendOfNe u α' a₀ ha₀)
          (Coloring.extendOfNe u β' b₀ hb₀) L ∧
        (∀ v : {v : V | v ≠ u}, vertexRecolorCount L v.1 = vertexRecolorCount L' v) ∧
        vertexRecolorCount L u ≤ (nbrCount G u L' + w - 1) / w + 1 := by
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    intro L' hLR α' β' hL' a₀ b₀ ha₀ hb₀
    by_cases hzero : nbrCount G u L' = 0
    · have havoid : ∀ c' ∈ L', ∀ (v : V) (hv : G.Adj u v), c' ⟨v, hv.ne.symm⟩ ≠ a₀ :=
        fun c' hc' v hv ↦ by
          rw [eq_of_nbrCount_zero G u L' hL'.2.1 hzero c' hc' v hv]; exact ha₀ v hv
      obtain ⟨hα, hβ, hmid⟩ := liftSeq_isRecoloringSeqFrom u a₀ hL' havoid
      have hfin := isRecoloringSeqFrom_extendOfNe_pair u β' a₀ b₀ hβ hb₀
      refine ⟨liftSeq u a₀ L' havoid ++ [Coloring.extendOfNe u β' a₀ hβ,
          Coloring.extendOfNe u β' b₀ hb₀].tail, hmid.append hfin, fun v ↦ ?_, ?_⟩
      · rw [vertexRecolorCount_append_tail_of_getLast?_eq_head? hmid.2.2 hfin.2.1,
          liftSeq_vertexRecolorCount_ne]
        simp [Coloring.extendOfNe_of_ne _ _ _ _ v.2]
      · rw [vertexRecolorCount_append_tail_of_getLast?_eq_head? hmid.2.2 hfin.2.1,
          liftSeq_vertexRecolorCount_self, zero_add]
        simp only [vertexRecolorCount_cons_cons, vertexRecolorCount_singleton, add_zero]
        split_ifs
        · exact Nat.zero_le _
        · exact Nat.le_add_left 1 _
    · by_cases hle : nbrCount G u L' ≤ w
      · obtain ⟨c₀, hc₀⟩ := exists_free_color_avoiding G u hdeg hk hL'.1 hL'.ne_nil hle
        obtain ⟨hβ, Lmid, hLmid, hcnt_mid, hcu_mid⟩ :=
          prepend_recolor_liftSeq u hL' a₀ c₀ ha₀ hc₀
        have hfin := isRecoloringSeqFrom_extendOfNe_pair u β' c₀ b₀ hβ hb₀
        refine ⟨Lmid ++ [Coloring.extendOfNe u β' c₀ hβ,
            Coloring.extendOfNe u β' b₀ hb₀].tail, hLmid.append hfin, fun v ↦ ?_, ?_⟩
        · rw [vertexRecolorCount_append_tail_of_getLast?_eq_head? hLmid.2.2 hfin.2.1, hcnt_mid v]
          simp [Coloring.extendOfNe_of_ne _ _ _ _ v.2]
        · rw [vertexRecolorCount_append_tail_of_getLast?_eq_head? hLmid.2.2 hfin.2.1]
          have h2 : vertexRecolorCount
              [Coloring.extendOfNe u β' c₀ hβ, Coloring.extendOfNe u β' b₀ hb₀] u ≤ 1 := by
            simp only [vertexRecolorCount_cons_cons, vertexRecolorCount_singleton, add_zero]
            split_ifs <;> omega
          have hdiv : 1 ≤ (nbrCount G u L' + w - 1) / w := Nat.div_pos (by omega) hw
          omega
      · have hw_lt : w < nbrCount G u L' := lt_of_not_ge hle
        obtain ⟨L₁', L₂', γ', h1h, h1l, h2h, h2l, hs1, hs2, hnc1, hcnt⟩ :=
          exists_split_of_le_nbrCount G u L' hL'.1 hL'.ne_nil w hw_lt.le
        have hL₁' : IsRecoloringSeqFrom α' γ' L₁' := ⟨hs1, h1h.trans hL'.2.1, h1l⟩
        have hL₂' : IsRecoloringSeqFrom γ' β' L₂' := ⟨hs2, h2h, h2l.trans hL'.2.2⟩
        have hnc_sum : nbrCount G u L' = nbrCount G u L₁' + nbrCount G u L₂' := by
          simp only [nbrCount, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by rw [hcnt v]; split_ifs <;> simp
        have hnc2 : nbrCount G u L₂' = nbrCount G u L' - w := by omega
        obtain ⟨c₀, hc₀⟩ := exists_free_color_avoiding G u hdeg hk hs1 hL₁'.ne_nil hnc1.le
        obtain ⟨hγ, Lmid, hLmid, hcnt_mid, hcu_mid⟩ :=
          prepend_recolor_liftSeq u hL₁' a₀ c₀ ha₀ hc₀
        obtain ⟨L₂, hL₂, hcnt₂, hcu₂⟩ :=
          ih (nbrCount G u L₂') (by omega) L₂' le_rfl hL₂' c₀ b₀ hγ hb₀
        refine ⟨Lmid ++ L₂.tail, hLmid.append hL₂, fun v ↦ ?_, ?_⟩
        · rw [vertexRecolorCount_append_tail_of_getLast?_eq_head? hLmid.2.2 hL₂.2.1,
            hcnt_mid v, hcnt₂ v, hcnt v]
        · rw [vertexRecolorCount_append_tail_of_getLast?_eq_head? hLmid.2.2 hL₂.2.1]
          have hdiv : 1 + (nbrCount G u L₂' + w - 1) / w = (nbrCount G u L' + w - 1) / w := by
            have heq : nbrCount G u L₂' + w - 1 + w = nbrCount G u L' + w - 1 := by omega
            rw [← heq, Nat.add_div_right _ (by omega)]; omega
          omega

/-- **General lookahead recoloring lifting lemma**: given a vertex `u` of degree at most `d`,
a lookahead window `w ≥ 1`, and `k ≥ d + w + 1` colors, any recoloring sequence `L'` between the
restrictions of `α` and `β` to `V \ {u}` lifts to a recoloring sequence `L` from `α` to `β` on `G`
that preserves every recolor count on `V \ {u}` and recolors `u` at most `⌈R / w⌉ + 1` times,
where `R` is the total number of neighbor color changes along `L'`. -/
theorem exists_isRecoloringSeqFrom_of_induce_ne [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u : V) {d w k : ℕ} (hdeg : (G.neighborSet u).ncard ≤ d)
    (hw : 1 ≤ w) (hk : d + w + 1 ≤ k) (α β : G.Coloring (Fin k))
    {L' : List ((G.induce {v : V | v ≠ u}).Coloring (Fin k))}
    (hL' : IsRecoloringSeqFrom (α.comap (Embedding.induce {v : V | v ≠ u}).toHom)
      (β.comap (Embedding.induce {v : V | v ≠ u}).toHom) L') :
    ∃ L : List (G.Coloring (Fin k)),
      IsRecoloringSeqFrom α β L ∧
      (∀ v : {v : V | v ≠ u}, vertexRecolorCount L v.1 = vertexRecolorCount L' v) ∧
      vertexRecolorCount L u ≤
        ((∑ v : {v : V | v ≠ u}, if G.Adj u v.1 then vertexRecolorCount L' v else 0) + w - 1) /
          w + 1 := by
  have hL'' : IsRecoloringSeqFrom (α.induce {v : V | v ≠ u}) (β.induce {v : V | v ≠ u}) L' := hL'
  obtain ⟨L, hL, hcnt, hcu⟩ :=
    lookahead_lift_aux G u hdeg hw hk (nbrCount G u L') L' le_rfl hL'' (α u) (β u)
      (fun v hv ↦ show (α.induce {v : V | v ≠ u}) ⟨v, hv.ne.symm⟩ ≠ α u from (α.valid hv).symm)
      (fun v hv ↦ show (β.induce {v : V | v ≠ u}) ⟨v, hv.ne.symm⟩ ≠ β u from (β.valid hv).symm)
  rw [Coloring.extendOfNe_induce_self α u, Coloring.extendOfNe_induce_self β u] at hL
  exact ⟨L, hL, hcnt, hcu⟩

end LookaheadLift

/-! ### Dyer–Flaxman–Frieze–Vigoda and Cereceda–van den Heuvel–Johnson Degenerate Mixing -/

section DegenerateMixing

variable {V : Type*}

private lemma exists_seq_sum_two_pow_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ {G : SimpleGraph V} {d k : ℕ}, G.IsSubgraphDegenerate d → d + 2 ≤ k →
      ∀ (α β : G.Coloring (Fin k)),
      ∃ L : List (G.Coloring (Fin k)),
        IsRecoloringSeqFrom α β L ∧ ∑ v : V, vertexRecolorCount L v ≤ 2 ^ n - 1
  | 0, V, _, hcard, G, _, _, _, _, α, β => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hαβ : α = β := Subsingleton.elim α β; subst hαβ
    exact ⟨[α], IsRecoloringSeqFrom.refl α, by simp⟩
  | m + 1, V, _, hcard, G, d, k, hdeg_G, hk, α, β => by
    classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u, _, hdeg_u⟩ :=
      isSubgraphDegenerate_iff.mp hdeg_G Set.univ Set.finite_univ Set.univ_nonempty
    have hnbr : (G.neighborSet u).ncard ≤ d := by simpa [neighborSet] using hdeg_u
    have hcardS : Fintype.card {v : V | v ≠ u} = m := by
      have h1 := card_ne_add_one u; omega
    obtain ⟨L', hL', hsum'⟩ :=
      exists_seq_sum_two_pow_aux m hcardS (hdeg_G.induce {v : V | v ≠ u}) hk
        (α.comap (Embedding.induce {v : V | v ≠ u}).toHom)
        (β.comap (Embedding.induce {v : V | v ≠ u}).toHom)
    obtain ⟨L, hL, hcnt, hcu⟩ :=
      exists_isRecoloringSeqFrom_of_induce_ne u hnbr le_rfl (by omega : d + 1 + 1 ≤ k) α β hL'
    refine ⟨L, hL, ?_⟩
    have hR : (∑ v : {v : V | v ≠ u}, if G.Adj u v.1 then vertexRecolorCount L' v else 0) ≤
        ∑ v : {v : V | v ≠ u}, vertexRecolorCount L' v :=
      Finset.sum_le_sum fun v _ ↦ by split_ifs <;> omega
    simp only [Nat.add_sub_cancel, Nat.div_one] at hcu
    have hcu' : vertexRecolorCount L u ≤ (∑ v : {v : V | v ≠ u}, vertexRecolorCount L' v) + 1 :=
      hcu.trans (Nat.add_le_add_right hR 1)
    have hS : ∑ v : {v : V | v ≠ u}, vertexRecolorCount L v.1 =
        ∑ v : {v : V | v ≠ u}, vertexRecolorCount L' v :=
      Finset.sum_congr rfl fun v _ ↦ hcnt v
    rw [sum_eq_apply_add_sum_ne u, hS]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

/-- **Dyer–Flaxman–Frieze–Vigoda / Cereceda–van den Heuvel–Johnson recoloring sequence bound**:
for any `d`-subgraph-degenerate graph `G` on a finite vertex type and `k ≥ d + 2`, any two proper
`k`-colorings are joined by a recoloring sequence of at most `2 ^ Fintype.card V - 1` total vertex
recolorings. -/
theorem IsSubgraphDegenerate.exists_isRecoloringSeqFrom_sum_le_two_pow_sub_one [Fintype V]
    {G : SimpleGraph V} {d k : ℕ} (h : G.IsSubgraphDegenerate d) (hk : d + 2 ≤ k)
    (α β : G.Coloring (Fin k)) :
    ∃ L : List (G.Coloring (Fin k)),
      IsRecoloringSeqFrom α β L ∧ ∑ v : V, vertexRecolorCount L v ≤ 2 ^ Fintype.card V - 1 :=
  exists_seq_sum_two_pow_aux (Fintype.card V) rfl h hk α β

/-- Any finite `d`-subgraph-degenerate graph is `k`-mixing for every `k ≥ d + 2`. -/
theorem IsSubgraphDegenerate.isKMixing [Finite V] {G : SimpleGraph V} {d k : ℕ}
    (h : G.IsSubgraphDegenerate d) (hk : d + 2 ≤ k) : G.IsKMixing k := by
  have : Fintype V := Fintype.ofFinite V
  refine isKMixing_iff_colorable_and_isKMixingPreconnected.mpr
    ⟨h.colorable_of_finite.mono (by omega : d + 1 ≤ k), fun α β ↦ ?_⟩
  obtain ⟨_, hL, _⟩ := h.exists_isRecoloringSeqFrom_sum_le_two_pow_sub_one hk α β
  exact hL.reachable

/-- Shifted `(d - 1)` form: for `1 ≤ d`, any finite `(d - 1)`-subgraph-degenerate graph is
`k`-mixing for every `k ≥ d + 1`. -/
theorem IsSubgraphDegenerate.isKMixing_of_sub_one [Finite V] {G : SimpleGraph V} {d k : ℕ}
    (hd : 1 ≤ d) (h : G.IsSubgraphDegenerate (d - 1)) (hk : d + 1 ≤ k) : G.IsKMixing k :=
  h.isKMixing (by omega)

/-- For a `d`-subgraph-degenerate finite graph and `k ≥ d + 2`, `(G.recoloringGraph (Fin k)).ediam`
is at most `2 ^ Fintype.card V - 1`. -/
theorem IsSubgraphDegenerate.ediam_recoloringGraph_le_two_pow_sub_one [Fintype V]
    {G : SimpleGraph V} {d k : ℕ} (h : G.IsSubgraphDegenerate d) (hk : d + 2 ≤ k) :
    (G.recoloringGraph (Fin k)).ediam ≤ (2 ^ Fintype.card V - 1 : ℕ) := by
  refine ediam_le_of_edist_le fun α β ↦ ?_
  obtain ⟨_, hL, hsum⟩ := h.exists_isRecoloringSeqFrom_sum_le_two_pow_sub_one hk α β
  exact (edist_recoloringGraph_le_sum_vertexRecolorCount hL).trans (Nat.cast_le.mpr hsum)

/-- For a `d`-subgraph-degenerate finite graph and `k ≥ d + 2`, `(G.recoloringGraph (Fin k)).diam`
is at most `2 ^ Fintype.card V - 1`. -/
theorem IsSubgraphDegenerate.diam_recoloringGraph_le_two_pow_sub_one [Fintype V]
    {G : SimpleGraph V} {d k : ℕ} (h : G.IsSubgraphDegenerate d) (hk : d + 2 ≤ k) :
    (G.recoloringGraph (Fin k)).diam ≤ 2 ^ Fintype.card V - 1 :=
  ENat.toNat_le_of_le_natCast (h.ediam_recoloringGraph_le_two_pow_sub_one hk)

/-- For a `d`-subgraph-degenerate finite graph and `k ≥ d + 2`, `(G.recoloringGraph (Fin k)).ediam`
is at most `k ^ Fintype.card V`. -/
theorem IsSubgraphDegenerate.ediam_recoloringGraph_le_pow [Fintype V]
    {G : SimpleGraph V} {d k : ℕ} (h : G.IsSubgraphDegenerate d) (hk : d + 2 ≤ k) :
    (G.recoloringGraph (Fin k)).ediam ≤ (k ^ Fintype.card V : ℕ) :=
  (h.ediam_recoloringGraph_le_two_pow_sub_one hk).trans
    (Nat.cast_le.mpr ((Nat.sub_le _ 1).trans (Nat.pow_le_pow_left (by omega : 2 ≤ k) _)))

/-- For a `d`-subgraph-degenerate finite graph and `k ≥ d + 2`, `(G.recoloringGraph (Fin k)).diam`
is at most `k ^ Fintype.card V`. -/
theorem IsSubgraphDegenerate.diam_recoloringGraph_le_pow [Fintype V]
    {G : SimpleGraph V} {d k : ℕ} (h : G.IsSubgraphDegenerate d) (hk : d + 2 ≤ k) :
    (G.recoloringGraph (Fin k)).diam ≤ k ^ Fintype.card V :=
  ENat.toNat_le_of_le_natCast (h.ediam_recoloringGraph_le_pow hk)

/-- For any `d`-degenerate graph `G` and `k ≥ d + 2`, any two proper `k`-colorings are joined by a
recoloring sequence of at most `2 ^ Fintype.card V - 1` total vertex recolorings. -/
theorem IsDegenerate.exists_isRecoloringSeqFrom_sum_le_two_pow_sub_one [Fintype V]
    {G : SimpleGraph V} {d k : ℕ} (h : G.IsDegenerate d) (hk : d + 2 ≤ k)
    (α β : G.Coloring (Fin k)) :
    ∃ L : List (G.Coloring (Fin k)),
      IsRecoloringSeqFrom α β L ∧ ∑ v : V, vertexRecolorCount L v ≤ 2 ^ Fintype.card V - 1 :=
  h.isSubgraphDegenerate.exists_isRecoloringSeqFrom_sum_le_two_pow_sub_one hk α β

/-- Every `d`-degenerate graph is `k`-mixing for every `k ≥ d + 2`. -/
theorem IsDegenerate.isKMixing {G : SimpleGraph V} {d k : ℕ} (h : G.IsDegenerate d)
    (hk : d + 2 ≤ k) : G.IsKMixing k := by
  have hsub := h.isSubgraphDegenerate
  obtain ⟨ord, _⟩ := h
  have : Finite V := Finite.of_equiv _ ord
  exact hsub.isKMixing hk

/-- Shifted `(d - 1)` form: for `1 ≤ d`, every `(d - 1)`-degenerate graph is `k`-mixing for
every `k ≥ d + 1`. -/
theorem IsDegenerate.isKMixing_of_sub_one {G : SimpleGraph V} {d k : ℕ} (hd : 1 ≤ d)
    (h : G.IsDegenerate (d - 1)) (hk : d + 1 ≤ k) : G.IsKMixing k :=
  h.isKMixing (by omega)

/-- For a `d`-degenerate finite graph and `k ≥ d + 2`, `(G.recoloringGraph (Fin k)).ediam ≤
2 ^ Fintype.card V - 1`. -/
theorem IsDegenerate.ediam_recoloringGraph_le_two_pow_sub_one [Fintype V] {G : SimpleGraph V}
    {d k : ℕ} (h : G.IsDegenerate d) (hk : d + 2 ≤ k) :
    (G.recoloringGraph (Fin k)).ediam ≤ (2 ^ Fintype.card V - 1 : ℕ) :=
  h.isSubgraphDegenerate.ediam_recoloringGraph_le_two_pow_sub_one hk

/-- For a `d`-degenerate finite graph and `k ≥ d + 2`, `(G.recoloringGraph (Fin k)).diam ≤
2 ^ Fintype.card V - 1`. -/
theorem IsDegenerate.diam_recoloringGraph_le_two_pow_sub_one [Fintype V] {G : SimpleGraph V}
    {d k : ℕ} (h : G.IsDegenerate d) (hk : d + 2 ≤ k) :
    (G.recoloringGraph (Fin k)).diam ≤ 2 ^ Fintype.card V - 1 :=
  h.isSubgraphDegenerate.diam_recoloringGraph_le_two_pow_sub_one hk

/-- For a `d`-degenerate finite graph and `k ≥ d + 2`, `(G.recoloringGraph (Fin k)).ediam ≤
k ^ Fintype.card V`. -/
theorem IsDegenerate.ediam_recoloringGraph_le_pow [Fintype V] {G : SimpleGraph V} {d k : ℕ}
    (h : G.IsDegenerate d) (hk : d + 2 ≤ k) :
    (G.recoloringGraph (Fin k)).ediam ≤ (k ^ Fintype.card V : ℕ) :=
  h.isSubgraphDegenerate.ediam_recoloringGraph_le_pow hk

/-- For a `d`-degenerate finite graph and `k ≥ d + 2`, `(G.recoloringGraph (Fin k)).diam ≤
k ^ Fintype.card V`. -/
theorem IsDegenerate.diam_recoloringGraph_le_pow [Fintype V] {G : SimpleGraph V} {d k : ℕ}
    (h : G.IsDegenerate d) (hk : d + 2 ≤ k) :
    (G.recoloringGraph (Fin k)).diam ≤ k ^ Fintype.card V :=
  h.isSubgraphDegenerate.diam_recoloringGraph_le_pow hk

/-- Every finite graph `G` is `k`-mixing for every `k ≥ G.degeneracy + 2`. -/
theorem isKMixing_of_degeneracy_add_two_le [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : G.degeneracy + 2 ≤ k) : G.IsKMixing k :=
  G.isSubgraphDegenerate_degeneracy_of_finite.isKMixing hk

/-- For any finite graph `G` and `k ≥ G.degeneracy + 2`, `(G.recoloringGraph (Fin k)).ediam ≤
k ^ Fintype.card V`. -/
theorem ediam_recoloringGraph_le_pow_of_degeneracy_add_two_le [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : G.degeneracy + 2 ≤ k) :
    (G.recoloringGraph (Fin k)).ediam ≤ (k ^ Fintype.card V : ℕ) :=
  G.isSubgraphDegenerate_degeneracy_of_finite.ediam_recoloringGraph_le_pow hk

/-- For any finite graph `G` and `k ≥ G.degeneracy + 2`, `(G.recoloringGraph (Fin k)).diam ≤
k ^ Fintype.card V`. -/
theorem diam_recoloringGraph_le_pow_of_degeneracy_add_two_le [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : G.degeneracy + 2 ≤ k) :
    (G.recoloringGraph (Fin k)).diam ≤ k ^ Fintype.card V :=
  G.isSubgraphDegenerate_degeneracy_of_finite.diam_recoloringGraph_le_pow hk

end DegenerateMixing

/-! ### Cereceda's Quadratic Recoloring Diameter Bound -/

section QuadraticDiameter

variable {V : Type*}

private lemma exists_seq_count_le_card_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ {G : SimpleGraph V} {d k : ℕ}, G.IsSubgraphDegenerate d → 2 * d + 1 ≤ k →
      ∀ (α β : G.Coloring (Fin k)),
      ∃ L : List (G.Coloring (Fin k)),
        IsRecoloringSeqFrom α β L ∧ ∀ v : V, vertexRecolorCount L v ≤ n
  | 0, V, _, hcard, G, _, _, _, _, α, β => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hαβ : α = β := Subsingleton.elim α β; subst hαβ
    exact ⟨[α], IsRecoloringSeqFrom.refl α, fun v ↦ isEmptyElim v⟩
  | m + 1, V, _, hcard, G, d, k, hdeg_G, hk, α, β => by
    classical
    by_cases hk1 : k ≤ 1
    · have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr hk1
      have hαβ : α = β := by ext v; exact congrArg Fin.val (Subsingleton.elim (α v) (β v))
      subst hαβ
      exact ⟨[α], IsRecoloringSeqFrom.refl α, fun v ↦ by simp⟩
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨u, _, hdeg_u⟩ :=
        isSubgraphDegenerate_iff.mp hdeg_G Set.univ Set.finite_univ Set.univ_nonempty
      have hnbr : (G.neighborSet u).ncard ≤ d := by simpa [neighborSet] using hdeg_u
      have hcardS : Fintype.card {v : V | v ≠ u} = m := by
        have h1 := card_ne_add_one u; omega
      obtain ⟨L', hL', hcnt'⟩ :=
        exists_seq_count_le_card_aux m hcardS (hdeg_G.induce {v : V | v ≠ u}) hk
          (α.comap (Embedding.induce {v : V | v ≠ u}).toHom)
          (β.comap (Embedding.induce {v : V | v ≠ u}).toHom)
      let w : ℕ := max d 1
      have hw : 1 ≤ w := le_max_right d 1
      have hkw : d + w + 1 ≤ k := by dsimp [w]; omega
      obtain ⟨L, hL, hcnt, hcu⟩ := exists_isRecoloringSeqFrom_of_induce_ne u hnbr hw hkw α β hL'
      refine ⟨L, hL, fun v ↦ ?_⟩
      by_cases hvu : v = u
      · subst hvu
        by_cases hd0 : d = 0
        · have hR0 :
              (∑ x : {x : V | x ≠ v}, if G.Adj v x.1 then vertexRecolorCount L' x else 0) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              split_ifs with hadj
              · have hpos : 0 < (G.neighborSet v).ncard :=
                  (Set.ncard_pos (Set.toFinite _)).mpr ⟨x.1, hadj⟩
                omega
              · rfl
          rw [hR0] at hcu
          have hdiv0 : (0 + w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv0] at hcu; omega
        · have hw_eq : w = d := max_eq_left (by omega : 1 ≤ d)
          rw [hw_eq] at hcu
          have hR_le :
              (∑ x : {x : V | x ≠ v}, if G.Adj v x.1 then vertexRecolorCount L' x else 0) ≤
                d * m := by
            rw [← Finset.sum_filter (p := fun x : {x : V | x ≠ v} ↦ G.Adj v x.1)]
            change ∑ x ∈ nbrFinsetNe G v, vertexRecolorCount L' x ≤ d * m
            calc ∑ x ∈ nbrFinsetNe G v, vertexRecolorCount L' x
                ≤ ∑ _ ∈ nbrFinsetNe G v, m := Finset.sum_le_sum fun x _ ↦ hcnt' x
              _ = #(nbrFinsetNe G v) * m := by simp
              _ = (G.neighborSet v).ncard * m := by rw [card_nbrFinsetNe_eq_ncard]
              _ ≤ d * m := Nat.mul_le_mul_right m hnbr
          have hlt :
              (∑ x : {x : V | x ≠ v}, if G.Adj v x.1 then vertexRecolorCount L' x else 0) + d - 1 <
                d * (m + 1) := by
            have hmul : d * (m + 1) = d * m + d := by simpa using Nat.mul_add d m 1
            omega
          have hdiv :
              ((∑ x : {x : V | x ≠ v}, if G.Adj v x.1 then vertexRecolorCount L' x else 0) +
                  d - 1) / d < m + 1 :=
            Nat.div_lt_of_lt_mul hlt
          omega
      · rw [hcnt ⟨v, hvu⟩]; exact (hcnt' ⟨v, hvu⟩).trans (Nat.le_succ m)

/-- **Cereceda's per-vertex quadratic bound**: for any `d`-subgraph-degenerate finite graph `G`
and `k ≥ 2 * d + 1`, any two proper `k`-colorings are joined by a recoloring sequence in which each
vertex changes color at most `Fintype.card V` times. -/
theorem IsSubgraphDegenerate.exists_isRecoloringSeqFrom_count_le_card [Fintype V]
    {G : SimpleGraph V} {d k : ℕ} (h : G.IsSubgraphDegenerate d) (hk : 2 * d + 1 ≤ k)
    (α β : G.Coloring (Fin k)) :
    ∃ L : List (G.Coloring (Fin k)),
      IsRecoloringSeqFrom α β L ∧ ∀ v : V, vertexRecolorCount L v ≤ Fintype.card V :=
  exists_seq_count_le_card_aux (Fintype.card V) rfl h hk α β

/-- **Cereceda's quadratic extended diameter bound**: for any `d`-subgraph-degenerate finite graph
and `k ≥ 2 * d + 1`, `(G.recoloringGraph (Fin k)).ediam ≤ (Fintype.card V) ^ 2`. -/
theorem IsSubgraphDegenerate.ediam_recoloringGraph_le_sq [Fintype V] {G : SimpleGraph V}
    {d k : ℕ} (h : G.IsSubgraphDegenerate d) (hk : 2 * d + 1 ≤ k) :
    (G.recoloringGraph (Fin k)).ediam ≤ (Fintype.card V) ^ 2 := by
  classical
  simpa [sq] using ediam_recoloringGraph_le_of_forall_vertexRecolorCount_le (G := G)
    (α := Fin k) (d := Fintype.card V) (h.exists_isRecoloringSeqFrom_count_le_card hk)

/-- **Cereceda's quadratic diameter bound**: for any `d`-subgraph-degenerate finite graph and
`k ≥ 2 * d + 1`, `(G.recoloringGraph (Fin k)).diam ≤ (Fintype.card V) ^ 2`. -/
theorem IsSubgraphDegenerate.diam_recoloringGraph_le_sq [Fintype V] {G : SimpleGraph V}
    {d k : ℕ} (h : G.IsSubgraphDegenerate d) (hk : 2 * d + 1 ≤ k) :
    (G.recoloringGraph (Fin k)).diam ≤ (Fintype.card V) ^ 2 := by
  refine ENat.toNat_le_of_le_natCast ?_
  simpa [Nat.cast_pow] using h.ediam_recoloringGraph_le_sq hk

/-- Shifted `(d - 1)` form: for `1 ≤ d`, any `(d - 1)`-subgraph-degenerate finite graph, and
`k ≥ 2 * d - 1`, `(G.recoloringGraph (Fin k)).ediam ≤ (Fintype.card V) ^ 2`. -/
theorem IsSubgraphDegenerate.ediam_recoloringGraph_le_sq_of_sub_one [Fintype V]
    {G : SimpleGraph V} {d k : ℕ} (hd : 1 ≤ d) (h : G.IsSubgraphDegenerate (d - 1))
    (hk : 2 * d - 1 ≤ k) : (G.recoloringGraph (Fin k)).ediam ≤ (Fintype.card V) ^ 2 :=
  h.ediam_recoloringGraph_le_sq (by omega)

/-- Shifted `(d - 1)` form: for `1 ≤ d`, any `(d - 1)`-subgraph-degenerate finite graph, and
`k ≥ 2 * d - 1`, `(G.recoloringGraph (Fin k)).diam ≤ (Fintype.card V) ^ 2`. -/
theorem IsSubgraphDegenerate.diam_recoloringGraph_le_sq_of_sub_one [Fintype V]
    {G : SimpleGraph V} {d k : ℕ} (hd : 1 ≤ d) (h : G.IsSubgraphDegenerate (d - 1))
    (hk : 2 * d - 1 ≤ k) : (G.recoloringGraph (Fin k)).diam ≤ (Fintype.card V) ^ 2 :=
  h.diam_recoloringGraph_le_sq (by omega)

/-- For any `d`-degenerate finite graph and `k ≥ 2 * d + 1`, any two `k`-colorings are joined by a
recoloring sequence recoloring each vertex at most `Fintype.card V` times. -/
theorem IsDegenerate.exists_isRecoloringSeqFrom_count_le_card [Fintype V] {G : SimpleGraph V}
    {d k : ℕ} (h : G.IsDegenerate d) (hk : 2 * d + 1 ≤ k) (α β : G.Coloring (Fin k)) :
    ∃ L : List (G.Coloring (Fin k)),
      IsRecoloringSeqFrom α β L ∧ ∀ v : V, vertexRecolorCount L v ≤ Fintype.card V :=
  h.isSubgraphDegenerate.exists_isRecoloringSeqFrom_count_le_card hk α β

/-- For any `d`-degenerate finite graph and `k ≥ 2 * d + 1`,
`(G.recoloringGraph (Fin k)).ediam ≤ (Fintype.card V) ^ 2`. -/
theorem IsDegenerate.ediam_recoloringGraph_le_sq [Fintype V] {G : SimpleGraph V} {d k : ℕ}
    (h : G.IsDegenerate d) (hk : 2 * d + 1 ≤ k) :
    (G.recoloringGraph (Fin k)).ediam ≤ (Fintype.card V) ^ 2 :=
  h.isSubgraphDegenerate.ediam_recoloringGraph_le_sq hk

/-- For any `d`-degenerate finite graph and `k ≥ 2 * d + 1`,
`(G.recoloringGraph (Fin k)).diam ≤ (Fintype.card V) ^ 2`. -/
theorem IsDegenerate.diam_recoloringGraph_le_sq [Fintype V] {G : SimpleGraph V} {d k : ℕ}
    (h : G.IsDegenerate d) (hk : 2 * d + 1 ≤ k) :
    (G.recoloringGraph (Fin k)).diam ≤ (Fintype.card V) ^ 2 :=
  h.isSubgraphDegenerate.diam_recoloringGraph_le_sq hk

/-- For any finite graph `G` and `k ≥ 2 * G.degeneracy + 1`,
`(G.recoloringGraph (Fin k)).ediam ≤ (Fintype.card V) ^ 2`. -/
theorem ediam_recoloringGraph_le_sq_of_two_mul_degeneracy_add_one_le [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 * G.degeneracy + 1 ≤ k) :
    (G.recoloringGraph (Fin k)).ediam ≤ (Fintype.card V) ^ 2 :=
  G.isSubgraphDegenerate_degeneracy_of_finite.ediam_recoloringGraph_le_sq hk

/-- For any finite graph `G` and `k ≥ 2 * G.degeneracy + 1`,
`(G.recoloringGraph (Fin k)).diam ≤ (Fintype.card V) ^ 2`. -/
theorem diam_recoloringGraph_le_sq_of_two_mul_degeneracy_add_one_le [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 * G.degeneracy + 1 ≤ k) :
    (G.recoloringGraph (Fin k)).diam ≤ (Fintype.card V) ^ 2 :=
  G.isSubgraphDegenerate_degeneracy_of_finite.diam_recoloringGraph_le_sq hk

end QuadraticDiameter

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial (Fin 3)]` witness for `IsProperColoring`: `pathGraph 3` is non-edgeless
and admits a proper `2`-coloring. -/
theorem exists_nontrivial_isProperColoring :
    ∃ (G : SimpleGraph (Fin 3)) (c : Fin 3 → Fin 2),
      Nontrivial (Fin 3) ∧ G ≠ ⊥ ∧ IsProperColoring G c := by
  refine ⟨pathGraph 3, fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩, inferInstance, ?_, ?_⟩
  · intro hbot
    have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    rwa [hbot] at hadj
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]

/-- Negative `[Nontrivial (Fin 3)]` witness for `IsProperColoring`: `completeGraph (Fin 3)` admits
no proper `2`-coloring. -/
theorem exists_nontrivial_not_isProperColoring :
    ∃ (G : SimpleGraph (Fin 3)),
      Nontrivial (Fin 3) ∧ G ≠ ⊥ ∧ ∀ c : Fin 3 → Fin 2, ¬ IsProperColoring G c := by
  refine ⟨completeGraph (Fin 3), inferInstance, ?_, fun c hc ↦ ?_⟩
  · intro hbot
    have hadj : (completeGraph (Fin 3)).Adj 0 1 := by simp
    rwa [hbot] at hadj
  · have hinj : Function.Injective c := fun a b hab ↦ by
      by_contra hne
      exact hc ((top_adj a b).mpr hne) hab
    have hcard := Fintype.card_le_of_injective c hinj
    simp at hcard

/-- Concrete witness for `leastFreeColor` on `Fin 3`: avoiding colors `{0, 2}` on `{0, 1}` yields
canonical least free color `1`. -/
theorem leastFreeColor_witness_fin_three :
    let S : Finset (Fin 3) := {0, 1}
    let c : Fin 3 → Fin 3 := fun i ↦ if i = 1 then 2 else i
    Nontrivial (Fin 3) ∧
      leastFreeColor c (by decide : S.card ≤ 2) = 1 ∧
      ∀ v ∈ S, c v ≠ leastFreeColor c (by decide : S.card ≤ 2) := by
  dsimp
  exact ⟨inferInstance, by decide, fun v hv ↦ by fin_cases v <;> decide⟩

/-- Cycle graph witness `cycleGraph 4` (`[Nontrivial (Fin 4)]`): `2`-degenerate, not `2`-mixing
(admits a frozen `2`-coloring), `4`-mixing via Dyer–Flaxman–Frieze–Vigoda, and satisfies
`diam ≤ 16` for `5` colors via Cereceda's quadratic bound. -/
theorem degenerateMixing_witness_cycleGraph_four :
    Nontrivial (Fin 4) ∧
    (cycleGraph 4).IsDegenerate 2 ∧
    ¬ (cycleGraph 4).IsKMixing 2 ∧
    (cycleGraph 4).IsKMixing 4 ∧
    ((cycleGraph 4).recoloringGraph (Fin 5)).diam ≤ 16 := by
  have hdeg : (cycleGraph 4).IsDegenerate 2 := degeneracy_witness_cycleGraph_four.2.2.1
  let c₂ : (cycleGraph 4).Coloring (Fin 2) :=
    Coloring.mk (fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  have hfrozen : c₂.IsFrozen := by
    rw [Coloring.isFrozen_iff]
    intro v a hne
    fin_cases v <;> fin_cases a <;>
      first
      | exact (hne (by decide)).elim
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨0, by decide, by decide⟩
  refine ⟨inferInstance, hdeg, hfrozen.not_isKMixing (by decide),
    hdeg.isKMixing (by decide), ?_⟩
  simpa using hdeg.diam_recoloringGraph_le_sq (by decide : 2 * 2 + 1 ≤ 5)

end Witnesses

end SimpleGraph
