module

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.PathCycleSubgraph
public import Mathlib.Data.ENat.Lattice

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# $S$-Packing Colorings, $S$-Packing Chromatic Number, and Criticality

Reusable graph-theoretic theory of $S$-packing colorings, the $S$-packing chromatic number
$\chi_S(G)$, $\chi_S$-critical graphs, and $\chi_S$-vertex-critical graphs on canonical `Mathlib`
and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.IsDistIndepSet`, `SimpleGraph.pathGraph`,
`SimpleGraph.cycleGraph`).

Note on indexing: `SimpleGraph.PackingSequence` indexes colors starting from `0` (`seq 0` is the
first distance requirement $s_1$, corresponding to `Fin k` color `0`).

## Main declarations

* `SimpleGraph.PackingSequence`: infinite non-decreasing sequence of positive integers.
* `SimpleGraph.IsSPackingColoring`, `SimpleGraph.IsSPackingColorable`,
  `SimpleGraph.spackingChromaticNumber`: $S$-packing $k$-colorings (each color class `i` is
  `(S i)`-distance independent), $S$-packing $k$-colorability, and
  $\chi_S(G) : \mathbb{N}\cup\{\infty\}$, together with monotonicity in `k`, `S`, injective graph
  homomorphisms (`G ⊑ H`), isomorphism invariance, finite upper bounds, and exact behavior on
  disjoint sums `G₁ ⊕g G₂`.
* `SimpleGraph.IsSPackingCritical`, `SimpleGraph.IsSPackingVertexCritical`: criticality with
  respect to proper subgraphs and single-vertex deletions, implication from critical to
  vertex-critical, isomorphism invariance, and cycle-graph criticality equivalences
  `SimpleGraph.isSPackingCritical_cycleGraph_iff` and
  `SimpleGraph.isSPackingVertexCritical_cycleGraph_iff`.
* Concrete witnesses on `pathGraph 2`, `pathGraph 3`, and `cycleGraph 3`.
-/

public section

namespace SimpleGraph

/-! ### 1. Packing Sequences -/

section PackingSequence

/-- An infinite non-decreasing sequence of positive integers `s₀ ≤ s₁ ≤ ...` serving as distance
thresholds for an $S$-packing coloring (`seq 0` corresponds to the first color threshold $s_1$). -/
@[ext]
structure PackingSequence where
  /-- Sequence of packing distance thresholds (`0`-indexed). -/
  seq : ℕ → ℕ
  /-- Every distance threshold is at least `1`. -/
  pos : ∀ i : ℕ, 1 ≤ seq i
  /-- Distance thresholds are non-decreasing. -/
  mono : Monotone seq

instance instFunLikePackingSequence : FunLike PackingSequence ℕ ℕ where
  coe S := S.seq
  coe_injective S T h := by
    cases S
    cases T
    simp only [PackingSequence.mk.injEq]
    exact h

namespace PackingSequence

/-- Definitional application of `SimpleGraph.PackingSequence.mk`. -/
@[simp]
theorem coe_mk (s : ℕ → ℕ) (hpos : ∀ i : ℕ, 1 ≤ s i) (hmono : Monotone s) :
    ⇑(PackingSequence.mk s hpos hmono) = s := by rfl

/-- Every entry of a `PackingSequence` is at least `1`. -/
theorem pos_apply (S : PackingSequence) (i : ℕ) : 1 ≤ S i := S.pos i

/-- Entries of a `PackingSequence` are monotone in the index. -/
theorem mono_apply (S : PackingSequence) {i j : ℕ} (hij : i ≤ j) : S i ≤ S j := S.mono hij

/-- Constant packing sequence `(c, c, ...)` for `1 ≤ c`. -/
def const (c : ℕ) (hc : 1 ≤ c) : PackingSequence where
  seq := fun _ ↦ c
  pos := fun _ ↦ hc
  mono := monotone_const

/-- Evaluation of `PackingSequence.const`. -/
@[simp, grind =]
theorem const_apply (c : ℕ) (hc : 1 ≤ c) (i : ℕ) : PackingSequence.const c hc i = c := by rfl

end PackingSequence

end PackingSequence

/-! ### 2. $S$-Packing Colorings and Colorability -/

section ColoringDefs

variable {V W : Type*}

/-- A coloring `c : V → Fin k` is an **$S$-packing $k$-coloring** of `G` if each color class
`c ⁻¹' {i}` is `(S i.val)`-distance independent in `G`. -/
def IsSPackingColoring (G : SimpleGraph V) (S : PackingSequence) {k : ℕ} (c : V → Fin k) :
    Prop :=
  ∀ i : Fin k, G.IsDistIndepSet (S i.val) (c ⁻¹' {i})

/-- Definitional expansion of `SimpleGraph.IsSPackingColoring`. -/
theorem isSPackingColoring_def (G : SimpleGraph V) (S : PackingSequence) {k : ℕ} (c : V → Fin k) :
    G.IsSPackingColoring S c = ∀ i : Fin k, G.IsDistIndepSet (S i.val) (c ⁻¹' {i}) := by rfl

/-- Color-class distance-independence characterization of `SimpleGraph.IsSPackingColoring`. -/
@[simp, grind =]
theorem isSPackingColoring_iff {G : SimpleGraph V} {S : PackingSequence} {k : ℕ}
    {c : V → Fin k} :
    G.IsSPackingColoring S c ↔ ∀ i : Fin k, G.IsDistIndepSet (S i.val) (c ⁻¹' {i}) := by rfl

/-- Extended-distance characterization of `SimpleGraph.IsSPackingColoring`: distinct vertices
sharing color `c u` lie at extended distance strictly exceeding `S (c u).val`. -/
theorem isSPackingColoring_iff_edist {G : SimpleGraph V} {S : PackingSequence} {k : ℕ}
    {c : V → Fin k} :
    G.IsSPackingColoring S c ↔
      ∀ ⦃u v : V⦄, u ≠ v → c u = c v → ((S (c u).val : ℕ) : ℕ∞) < G.edist u v := by
  rw [isSPackingColoring_iff]
  constructor
  · intro h u v hne heq
    have hmem : u ∈ c ⁻¹' {c u} := rfl
    have hmemv : v ∈ c ⁻¹' {c u} := by simp [heq]
    exact isDistIndepSet_iff.mp (h (c u)) hmem hmemv hne
  · intro h i
    rw [isDistIndepSet_iff]
    intro u hu v hv hne
    have hcu : c u = i := hu
    have hcv : c v = i := hv
    rw [← hcu]
    exact h hne (hcu.trans hcv.symm)

/-- Natural-distance characterization of `SimpleGraph.IsSPackingColoring` on connected graphs. -/
theorem isSPackingColoring_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    {S : PackingSequence} {k : ℕ} {c : V → Fin k} :
    G.IsSPackingColoring S c ↔
      ∀ ⦃u v : V⦄, u ≠ v → c u = c v → S (c u).val + 1 ≤ G.dist u v := by
  rw [isSPackingColoring_iff_edist]
  refine ⟨fun h u v hne heq ↦ ?_, fun h u v hne heq ↦ ?_⟩
  · have hed := h hne heq
    rw [← (hconn u v).coe_dist_eq_edist, Nat.cast_lt] at hed
    omega
  · have hd := h hne heq
    rw [← (hconn u v).coe_dist_eq_edist, Nat.cast_lt]
    omega

/-- Reducing sequence distance thresholds preserves $S$-packing colorings. -/
theorem IsSPackingColoring.mono_seq {G : SimpleGraph V} {S₁ S₂ : PackingSequence} {k : ℕ}
    (hS : ∀ i < k, S₁ i ≤ S₂ i) {c : V → Fin k} (hc : G.IsSPackingColoring S₂ c) :
    G.IsSPackingColoring S₁ c := by
  rw [isSPackingColoring_iff_edist] at hc ⊢
  intro u v hne heq
  exact lt_of_le_of_lt (Nat.cast_le.mpr (hS (c u).val (c u).isLt)) (hc hne heq)

/-- Pulling back an $S$-packing coloring along an injective graph homomorphism preserves
$S$-packing validity. -/
theorem IsSPackingColoring.comp_of_injective {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {S : PackingSequence} {k : ℕ} {c : W → Fin k}
    (hc : H.IsSPackingColoring S c) : G.IsSPackingColoring S (c ∘ f) := by
  rw [isSPackingColoring_iff_edist] at hc ⊢
  intro u v hne heq
  exact lt_of_lt_of_le (hc (hf.ne hne) heq) (f.edist_le u v)

/-- Casting color indices to a larger palette preserves $S$-packing colorings. -/
theorem IsSPackingColoring.castLE {G : SimpleGraph V} {S : PackingSequence} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {c : V → Fin k₁} (hc : G.IsSPackingColoring S c) :
    G.IsSPackingColoring S (Fin.castLE hk ∘ c) := by
  rw [isSPackingColoring_iff_edist] at hc ⊢
  intro u v hne heq
  have hceq : c u = c v := Fin.castLE_injective hk heq
  simpa using hc hne hceq

/-- A simple graph `G` is **$S$-packing `k`-colorable** if it admits an $S$-packing `k`-coloring. -/
def IsSPackingColorable (G : SimpleGraph V) (S : PackingSequence) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, G.IsSPackingColoring S c

/-- Definitional expansion of `SimpleGraph.IsSPackingColorable`. -/
theorem isSPackingColorable_def (G : SimpleGraph V) (S : PackingSequence) (k : ℕ) :
    G.IsSPackingColorable S k = ∃ c : V → Fin k, G.IsSPackingColoring S c := by rfl

/-- Logical characterization of `SimpleGraph.IsSPackingColorable`. -/
@[grind =]
theorem isSPackingColorable_iff {G : SimpleGraph V} {S : PackingSequence} {k : ℕ} :
    G.IsSPackingColorable S k ↔ ∃ c : V → Fin k, G.IsSPackingColoring S c := by rfl

/-- A graph is $S$-packing `0`-colorable if and only if its vertex type is empty. -/
@[simp]
theorem isSPackingColorable_zero_iff {G : SimpleGraph V} {S : PackingSequence} :
    G.IsSPackingColorable S 0 ↔ IsEmpty V := by
  refine ⟨fun ⟨c, _⟩ ↦ Function.isEmpty c, fun _ ↦ ⟨isEmptyElim, fun i ↦ i.elim0⟩⟩

/-- A graph is $S$-packing `1`-colorable if and only if it has no edges. -/
@[simp]
theorem isSPackingColorable_one_iff {G : SimpleGraph V} {S : PackingSequence} :
    G.IsSPackingColorable S 1 ↔ G = ⊥ := by
  refine ⟨fun ⟨c, hc⟩ ↦ eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ ?_, fun h ↦ ?_⟩
  · have hdist := (isSPackingColoring_iff_edist.mp hc) hadj.ne (Subsingleton.elim (c u) (c v))
    have hed1 : G.edist u v = 1 := edist_eq_one_iff_adj.mpr hadj
    have hpos : 1 ≤ S (c u).val := S.pos_apply _
    rw [hed1] at hdist
    exact absurd hdist (not_lt_of_ge (Nat.cast_le.mpr hpos))
  · subst h
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [isSPackingColoring_iff_edist]
    intro u v hne _
    rw [edist_bot_of_ne hne]
    exact ENat.natCast_lt_top _

/-- Monotonicity of $S$-packing colorability in the number of colors. -/
theorem IsSPackingColorable.mono {G : SimpleGraph V} {S : PackingSequence} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : G.IsSPackingColorable S k₁) : G.IsSPackingColorable S k₂ := by
  obtain ⟨c, hc⟩ := h
  exact ⟨Fin.castLE hk ∘ c, hc.castLE hk⟩

/-- Antitonicity of $S$-packing colorability with respect to the packing sequence. -/
theorem IsSPackingColorable.mono_seq {G : SimpleGraph V} {S₁ S₂ : PackingSequence} {k : ℕ}
    (hS : ∀ i < k, S₁ i ≤ S₂ i) (h : G.IsSPackingColorable S₂ k) :
    G.IsSPackingColorable S₁ k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono_seq hS⟩

/-- Injective graph homomorphisms reflect $S$-packing colorability. -/
theorem IsSPackingColorable.of_injective_hom {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {S : PackingSequence} {k : ℕ}
    (h : H.IsSPackingColorable S k) : G.IsSPackingColorable S k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ∘ f, hc.comp_of_injective f hf⟩

/-- Subgraph containment reflects $S$-packing colorability. -/
theorem IsSPackingColorable.of_isContained {G : SimpleGraph V} {H : SimpleGraph W}
    (hGH : G ⊑ H) {S : PackingSequence} {k : ℕ} (h : H.IsSPackingColorable S k) :
    G.IsSPackingColorable S k := by
  obtain ⟨f⟩ := hGH
  exact h.of_injective_hom f.toHom f.injective

/-- Subgraphs inherit $S$-packing colorability from the ambient graph. -/
theorem IsSPackingColorable.of_subgraph {G : SimpleGraph V} (H : G.Subgraph)
    {S : PackingSequence} {k : ℕ} (h : G.IsSPackingColorable S k) :
    H.coe.IsSPackingColorable S k :=
  h.of_injective_hom H.hom Subtype.val_injective

/-- Induced subgraphs inherit $S$-packing colorability from the ambient graph. -/
theorem IsSPackingColorable.of_induce {G : SimpleGraph V} (s : Set V)
    {S : PackingSequence} {k : ℕ} (h : G.IsSPackingColorable S k) :
    (G.induce s).IsSPackingColorable S k :=
  h.of_injective_hom (Embedding.induce s).toHom Subtype.val_injective

/-- Every finite simple graph is $S$-packing `Fintype.card V`-colorable. -/
theorem IsSPackingColorable.of_fintype [Fintype V] (G : SimpleGraph V) (S : PackingSequence) :
    G.IsSPackingColorable S (Fintype.card V) := by
  let e := Fintype.equivFin V
  refine ⟨e, ?_⟩
  rw [isSPackingColoring_iff_edist]
  intro u v hne heq
  exact False.elim (hne (e.injective heq))

private lemma edist_sum_inr {G : SimpleGraph V} {H : SimpleGraph W} (w₁ w₂ : W) :
    (G ⊕g H).edist (Sum.inr w₁) (Sum.inr w₂) = H.edist w₁ w₂ := by
  have hcomm : (G ⊕g H).edist (Sum.inr w₁) (Sum.inr w₂) =
      (H ⊕g G).edist (Sum.inl w₁) (Sum.inl w₂) :=
    ((Iso.sumComm (G := G) (H := H)).edist_eq (.inr w₁) (.inr w₂)).symm
  rw [hcomm]
  exact edist_sum_inl H G w₁ w₂

private lemma edist_sum_inl_inr {G : SimpleGraph V} {H : SimpleGraph W} (u : V) (w : W) :
    (G ⊕g H).edist (Sum.inl u) (Sum.inr w) = ⊤ := by
  apply edist_eq_top_of_not_reachable
  rintro ⟨p⟩
  have hwalk : ∀ {x y : V ⊕ W}, (G ⊕g H).Walk x y → (∃ a : V, x = Sum.inl a) →
      ∃ b : V, y = Sum.inl b := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x z y hadj _ ih =>
      rintro ⟨a, ha⟩
      subst ha
      cases z with
      | inr _ => simp at hadj
      | inl b => exact ih ⟨b, rfl⟩
  obtain ⟨_, hc⟩ := hwalk p ⟨u, rfl⟩
  cases hc

/-- Disjoint sums of graphs are $S$-packing `k`-colorable if and only if both summands are. -/
theorem IsSPackingColorable.sum_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {S : PackingSequence} {k : ℕ} :
    (G ⊕g H).IsSPackingColorable S k ↔
      G.IsSPackingColorable S k ∧ H.IsSPackingColorable S k := by
  constructor
  · intro h
    exact ⟨h.of_injective_hom (Embedding.sumInl (G := G) (H := H)).toHom
        (Embedding.sumInl (G := G) (H := H)).injective,
      h.of_injective_hom (Embedding.sumInr (G := G) (H := H)).toHom
        (Embedding.sumInr (G := G) (H := H)).injective⟩
  · rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    rw [isSPackingColoring_iff_edist] at hc₁ hc₂
    refine ⟨Sum.elim c₁ c₂, ?_⟩
    rw [isSPackingColoring_iff_edist]
    intro x y hne heq
    cases x with
    | inl u₁ =>
      cases y with
      | inl u₂ =>
        rw [edist_sum_inl]
        exact hc₁ (fun h ↦ hne (congrArg Sum.inl h)) heq
      | inr w₂ =>
        rw [edist_sum_inl_inr]
        exact ENat.natCast_lt_top _
    | inr w₁ =>
      cases y with
      | inl u₂ =>
        rw [edist_comm, edist_sum_inl_inr]
        exact ENat.natCast_lt_top _
      | inr w₂ =>
        rw [edist_sum_inr]
        exact hc₂ (fun h ↦ hne (congrArg Sum.inr h)) heq

end ColoringDefs

/-! ### 3. The $S$-Packing Chromatic Number -/

section ChromaticNumber

variable {V W : Type*}

/-- The **$S$-packing chromatic number** $\chi_S(G)$ of a simple graph `G`, defined as the minimum
`k : ℕ` (in `ℕ∞`) for which `G` admits an $S$-packing `k`-coloring. -/
noncomputable def spackingChromaticNumber (G : SimpleGraph V) (S : PackingSequence) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred (G.IsSPackingColorable S), (k : ℕ∞)

/-- Definitional expansion of `SimpleGraph.spackingChromaticNumber`. -/
theorem spackingChromaticNumber_def (G : SimpleGraph V) (S : PackingSequence) :
    G.spackingChromaticNumber S = ⨅ k ∈ Set.ofPred (G.IsSPackingColorable S), (k : ℕ∞) := by rfl

/-- Characterization of `G.spackingChromaticNumber S ≤ k`. -/
theorem spackingChromaticNumber_le_iff {G : SimpleGraph V} {S : PackingSequence} {k : ℕ} :
    G.spackingChromaticNumber S ≤ k ↔ G.IsSPackingColorable S k := by
  constructor
  · intro hle
    by_contra hnot
    have hge : ∀ m ∈ Set.ofPred (G.IsSPackingColorable S), ((k + 1 : ℕ) : ℕ∞) ≤ m := by
      intro m hm
      rw [Nat.cast_le]
      by_contra! hmle
      exact hnot (hm.mono (by omega))
    have hinf : ((k + 1 : ℕ) : ℕ∞) ≤ G.spackingChromaticNumber S :=
      le_iInf fun m ↦ le_iInf fun hm ↦ hge m hm
    have hbad : ((k + 1 : ℕ) : ℕ∞) ≤ k := hinf.trans hle
    rw [Nat.cast_le] at hbad
    omega
  · intro hk
    exact iInf₂_le k hk

/-- Upper bound `G.spackingChromaticNumber S ≤ k` from an $S$-packing `k`-coloring witness. -/
theorem spackingChromaticNumber_le_of_isSPackingColorable {G : SimpleGraph V}
    {S : PackingSequence} {k : ℕ} (hk : G.IsSPackingColorable S k) :
    G.spackingChromaticNumber S ≤ k :=
  spackingChromaticNumber_le_iff.mpr hk

/-- Characterization of `k ≤ G.spackingChromaticNumber S`. -/
theorem le_spackingChromaticNumber_iff {G : SimpleGraph V} {S : PackingSequence} {k : ℕ} :
    (k : ℕ∞) ≤ G.spackingChromaticNumber S ↔ ∀ m, G.IsSPackingColorable S m → k ≤ m := by
  simp only [spackingChromaticNumber_def, le_iInf_iff, Set.mem_ofPred, Nat.cast_le]

/-- Characterization of `G.spackingChromaticNumber S = 0`. -/
@[simp]
theorem spackingChromaticNumber_eq_zero_iff {G : SimpleGraph V} {S : PackingSequence} :
    G.spackingChromaticNumber S = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, spackingChromaticNumber_le_iff,
    isSPackingColorable_zero_iff]

/-- Characterization of `G.spackingChromaticNumber S = 1`. -/
@[simp]
theorem spackingChromaticNumber_eq_one_iff {G : SimpleGraph V} {S : PackingSequence} :
    G.spackingChromaticNumber S = 1 ↔ Nonempty V ∧ G = ⊥ := by
  constructor
  · intro h
    have hle1 : G.spackingChromaticNumber S ≤ (1 : ℕ) := by simp [h]
    have hne0 : G.spackingChromaticNumber S ≠ 0 := by rw [h]; exact one_ne_zero
    rw [ne_eq, spackingChromaticNumber_eq_zero_iff, not_isEmpty_iff] at hne0
    exact ⟨hne0, isSPackingColorable_one_iff.mp (spackingChromaticNumber_le_iff.mp hle1)⟩
  · rintro ⟨hne, rfl⟩
    refine le_antisymm (spackingChromaticNumber_le_iff.mpr (isSPackingColorable_one_iff.mpr rfl)) ?_
    rw [← Nat.cast_one, le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm0
    have hm' : m = 0 := by omega
    subst hm'
    exact false_of_ne_empty_or_isEmpty (isSPackingColorable_zero_iff.mp hm) hne
where
  false_of_ne_empty_or_isEmpty (h : IsEmpty V) (hne : Nonempty V) : False := h.false hne.some

/-- On a nonempty vertex type, `1 ≤ G.spackingChromaticNumber S`. -/
theorem one_le_spackingChromaticNumber [Nonempty V] (G : SimpleGraph V) (S : PackingSequence) :
    1 ≤ G.spackingChromaticNumber S := by
  rw [← Nat.cast_one, le_spackingChromaticNumber_iff]
  intro m hm
  by_contra! hm0
  have hm' : m = 0 := by omega
  subst hm'
  exact (isSPackingColorable_zero_iff.mp hm).false ‹Nonempty V›.some

/-- On a finite vertex type, `G.spackingChromaticNumber S ≤ Fintype.card V`. -/
theorem spackingChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) (S : PackingSequence) :
    G.spackingChromaticNumber S ≤ Fintype.card V :=
  spackingChromaticNumber_le_iff.mpr (IsSPackingColorable.of_fintype G S)

/-- Monotonicity of `spackingChromaticNumber` in the packing sequence. -/
theorem spackingChromaticNumber_mono_seq {G : SimpleGraph V} {S₁ S₂ : PackingSequence}
    (hS : ∀ i, S₁ i ≤ S₂ i) :
    G.spackingChromaticNumber S₁ ≤ G.spackingChromaticNumber S₂ := by
  rw [spackingChromaticNumber_def, spackingChromaticNumber_def]
  refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
  exact iInf₂_le k (hk.mono_seq fun i _ ↦ hS i)

/-- Injective graph homomorphisms are monotone for `spackingChromaticNumber`. -/
theorem spackingChromaticNumber_mono_of_injective_hom {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (S : PackingSequence) :
    G.spackingChromaticNumber S ≤ H.spackingChromaticNumber S := by
  rw [spackingChromaticNumber_def, spackingChromaticNumber_def]
  exact le_iInf fun k ↦ le_iInf fun hk ↦ iInf₂_le k (hk.of_injective_hom f hf)

/-- Subgraph containment `G ⊑ H` implies `χ_S(G) ≤ χ_S(H)`. -/
theorem spackingChromaticNumber_mono_of_isContained {G : SimpleGraph V} {H : SimpleGraph W}
    (hGH : G ⊑ H) (S : PackingSequence) :
    G.spackingChromaticNumber S ≤ H.spackingChromaticNumber S := by
  obtain ⟨f⟩ := hGH
  exact spackingChromaticNumber_mono_of_injective_hom f.toHom f.injective S

/-- Isomorphic graphs have identical $S$-packing chromatic numbers. -/
theorem spackingChromaticNumber_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : PackingSequence) :
    G.spackingChromaticNumber S = H.spackingChromaticNumber S :=
  le_antisymm (spackingChromaticNumber_mono_of_injective_hom e.toHom e.injective S)
    (spackingChromaticNumber_mono_of_injective_hom e.symm.toHom e.symm.injective S)

/-- Subgraphs satisfy `H.coe.spackingChromaticNumber S ≤ G.spackingChromaticNumber S`. -/
theorem spackingChromaticNumber_subgraph_le {G : SimpleGraph V} (H : G.Subgraph)
    (S : PackingSequence) :
    H.coe.spackingChromaticNumber S ≤ G.spackingChromaticNumber S :=
  spackingChromaticNumber_mono_of_injective_hom H.hom Subtype.val_injective S

/-- Induced subgraphs satisfy `(G.induce s).spackingChromaticNumber S ≤
G.spackingChromaticNumber S`. -/
theorem spackingChromaticNumber_induce_le {G : SimpleGraph V} (s : Set V) (S : PackingSequence) :
    (G.induce s).spackingChromaticNumber S ≤ G.spackingChromaticNumber S :=
  spackingChromaticNumber_mono_of_injective_hom (Embedding.induce s).toHom Subtype.val_injective S

/-- The $S$-packing chromatic number of a disjoint union `G ⊕g H` equals
`max (G.spackingChromaticNumber S) (H.spackingChromaticNumber S)`. -/
theorem spackingChromaticNumber_sum (G : SimpleGraph V) (H : SimpleGraph W) (S : PackingSequence) :
    (G ⊕g H).spackingChromaticNumber S =
      max (G.spackingChromaticNumber S) (H.spackingChromaticNumber S) := by
  refine le_antisymm ?_ ?_
  · cases hG : G.spackingChromaticNumber S with
    | top => exact le_top
    | coe g =>
      cases hH : H.spackingChromaticNumber S with
      | top => exact le_top
      | coe h =>
        have hG' : G.IsSPackingColorable S (max g h) :=
          (spackingChromaticNumber_le_iff.mp hG.le).mono (le_max_left g h)
        have hH' : H.IsSPackingColorable S (max g h) :=
          (spackingChromaticNumber_le_iff.mp hH.le).mono (le_max_right g h)
        have hsum : (G ⊕g H).spackingChromaticNumber S ≤ ((max g h : ℕ) : ℕ∞) :=
          spackingChromaticNumber_le_iff.mpr (IsSPackingColorable.sum_iff.mpr ⟨hG', hH'⟩)
        have hmax : ((max g h : ℕ) : ℕ∞) = max (g : ℕ∞) (h : ℕ∞) := by
          rcases le_total g h with hgh | hhg
          · rw [max_eq_right hgh, max_eq_right (Nat.cast_le.mpr hgh)]
          · rw [max_eq_left hhg, max_eq_left (Nat.cast_le.mpr hhg)]
        rw [hmax] at hsum
        exact hsum
  · exact max_le
      (spackingChromaticNumber_mono_of_injective_hom (Embedding.sumInl (G := G) (H := H)).toHom
        (Embedding.sumInl (G := G) (H := H)).injective S)
      (spackingChromaticNumber_mono_of_injective_hom (Embedding.sumInr (G := G) (H := H)).toHom
        (Embedding.sumInr (G := G) (H := H)).injective S)

/-- Monotonicity of `spackingChromaticNumber` along `pathGraph`: `m ≤ n` implies
`(pathGraph m).spackingChromaticNumber S ≤ (pathGraph n).spackingChromaticNumber S`. -/
theorem spackingChromaticNumber_pathGraph_le_of_le {m n : ℕ} (hmn : m ≤ n) (S : PackingSequence) :
    (pathGraph m).spackingChromaticNumber S ≤ (pathGraph n).spackingChromaticNumber S :=
  spackingChromaticNumber_mono_of_isContained (pathGraph_isContained_of_le hmn) S

end ChromaticNumber

/-! ### 4. $\chi_S$-Critical and $\chi_S$-Vertex-Critical Graphs -/

section Criticality

variable {V W : Type*}

/-- A simple graph `G` is **$\chi_S$-critical** if every proper subgraph `H < ⊤` satisfies
`H.coe.spackingChromaticNumber S < G.spackingChromaticNumber S`. -/
def IsSPackingCritical (G : SimpleGraph V) (S : PackingSequence) : Prop :=
  ∀ H : G.Subgraph, H < ⊤ → H.coe.spackingChromaticNumber S < G.spackingChromaticNumber S

/-- Definitional expansion of `SimpleGraph.IsSPackingCritical`. -/
theorem isSPackingCritical_def (G : SimpleGraph V) (S : PackingSequence) :
    G.IsSPackingCritical S =
      (∀ H : G.Subgraph, H < ⊤ → H.coe.spackingChromaticNumber S < G.spackingChromaticNumber S) :=
  by rfl

/-- Logical characterization of `SimpleGraph.IsSPackingCritical`. -/
@[grind =]
theorem isSPackingCritical_iff {G : SimpleGraph V} {S : PackingSequence} :
    G.IsSPackingCritical S ↔
      ∀ H : G.Subgraph, H < ⊤ → H.coe.spackingChromaticNumber S < G.spackingChromaticNumber S :=
  by rfl

/-- A simple graph `G` is **$\chi_S$-vertex-critical** if deleting any single vertex strictly lowers
the $S$-packing chromatic number: `(G.induce ({v}ᶜ : Set V)).spackingChromaticNumber S <
G.spackingChromaticNumber S` for every `v : V`. -/
def IsSPackingVertexCritical (G : SimpleGraph V) (S : PackingSequence) : Prop :=
  ∀ v : V, (G.induce ({v}ᶜ : Set V)).spackingChromaticNumber S < G.spackingChromaticNumber S

/-- Definitional expansion of `SimpleGraph.IsSPackingVertexCritical`. -/
theorem isSPackingVertexCritical_def (G : SimpleGraph V) (S : PackingSequence) :
    G.IsSPackingVertexCritical S =
      (∀ v : V, (G.induce ({v}ᶜ : Set V)).spackingChromaticNumber S <
        G.spackingChromaticNumber S) :=
  by rfl

/-- Logical characterization of `SimpleGraph.IsSPackingVertexCritical`. -/
@[grind =]
theorem isSPackingVertexCritical_iff {G : SimpleGraph V} {S : PackingSequence} :
    G.IsSPackingVertexCritical S ↔
      ∀ v : V, (G.induce ({v}ᶜ : Set V)).spackingChromaticNumber S <
        G.spackingChromaticNumber S :=
  by rfl

/-- Every $\chi_S$-critical graph is $\chi_S$-vertex-critical. -/
theorem IsSPackingCritical.isSPackingVertexCritical {G : SimpleGraph V} {S : PackingSequence}
    (h : G.IsSPackingCritical S) : G.IsSPackingVertexCritical S := by
  intro v
  let H : G.Subgraph := (⊤ : G.Subgraph).induce ({v}ᶜ : Set V)
  have hH : H < ⊤ := by
    refine lt_of_le_of_ne le_top fun heq ↦ ?_
    have hv : v ∈ H.verts := by rw [heq]; simp
    simp [H] at hv
  have hiso : G.induce ({v}ᶜ : Set V) ≃g H.coe :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by simp [H] }
  rw [spackingChromaticNumber_congr hiso S]
  exact h H hH

private lemma isSPackingCritical_of_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (φ : G₁ ≃g G₂) (S : PackingSequence) (hcrit : G₁.IsSPackingCritical S) :
    G₂.IsSPackingCritical S := by
  intro K hK
  let K' : G₁.Subgraph :=
    { verts := φ.symm '' K.verts
      Adj := fun u v ↦ K.Adj (φ u) (φ v)
      adj_sub := fun hadj ↦ φ.map_rel_iff.mp (K.adj_sub hadj)
      edge_vert := fun hadj ↦ ⟨φ _, K.edge_vert hadj, φ.symm_apply_apply _⟩
      symm := ⟨fun _ _ hadj ↦ K.symm.symm _ _ hadj⟩ }
  have hK' : K' < ⊤ := by
    refine lt_of_le_of_ne le_top fun heq ↦ hK.ne ?_
    ext a b
    · simp only [Subgraph.verts_top, Set.mem_univ, iff_true]
      have ha : φ.symm a ∈ K'.verts := by rw [heq]; simp
      rcases ha with ⟨y, hy, hyq⟩
      rwa [φ.symm.injective hyq] at hy
    · simp only [Subgraph.top_adj]
      refine ⟨fun hadj ↦ K.adj_sub hadj, fun hadj ↦ ?_⟩
      have hadj1 : G₁.Adj (φ.symm a) (φ.symm b) := φ.symm.map_rel_iff.mpr hadj
      have htop : (⊤ : G₁.Subgraph).Adj (φ.symm a) (φ.symm b) := hadj1
      rw [← heq] at htop
      simpa [K'] using htop
  have hiso : K.coe ≃g K'.coe :=
    { toFun := fun x ↦ ⟨φ.symm x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨φ y.1, by
        rcases y.2 with ⟨z, hz, hzy⟩
        rwa [← hzy, φ.apply_symm_apply]⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp
      map_rel_iff' := by intro x y; simp [K'] }
  rw [spackingChromaticNumber_congr hiso S, ← spackingChromaticNumber_congr φ S]
  exact hcrit K' hK'

/-- Graph isomorphisms preserve $\chi_S$-criticality. -/
theorem Iso.isSPackingCritical_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : PackingSequence) :
    G.IsSPackingCritical S ↔ H.IsSPackingCritical S :=
  ⟨isSPackingCritical_of_iso e S, isSPackingCritical_of_iso e.symm S⟩

private lemma isSPackingVertexCritical_of_iso {A B : Type*} {G₁ : SimpleGraph A}
    {G₂ : SimpleGraph B} (φ : G₁ ≃g G₂) (S : PackingSequence)
    (hcrit : G₁.IsSPackingVertexCritical S) : G₂.IsSPackingVertexCritical S := by
  intro w
  let v := φ.symm w
  have hiso : G₁.induce ({v}ᶜ : Set A) ≃g G₂.induce ({w}ᶜ : Set B) :=
    { toFun := fun x ↦ ⟨φ x.1, fun hc ↦ x.2 (by
        rw [Set.mem_singleton_iff] at hc ⊢
        exact φ.injective (hc.trans (φ.apply_symm_apply w).symm))⟩
      invFun := fun y ↦ ⟨φ.symm y.1, fun hc ↦ y.2 (by
        rw [Set.mem_singleton_iff] at hc ⊢
        exact φ.symm.injective hc)⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp
      map_rel_iff' := by intro x y; exact φ.map_rel_iff }
  rw [← spackingChromaticNumber_congr hiso S, ← spackingChromaticNumber_congr φ S]
  exact hcrit v

/-- Graph isomorphisms preserve $\chi_S$-vertex-criticality. -/
theorem Iso.isSPackingVertexCritical_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : PackingSequence) :
    G.IsSPackingVertexCritical S ↔ H.IsSPackingVertexCritical S :=
  ⟨isSPackingVertexCritical_of_iso e S, isSPackingVertexCritical_of_iso e.symm S⟩

/-- For `3 ≤ n`, `cycleGraph n` is $\chi_S$-critical if and only if
`(pathGraph n).spackingChromaticNumber S < (cycleGraph n).spackingChromaticNumber S`. -/
theorem isSPackingCritical_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) (S : PackingSequence) :
    (cycleGraph n).IsSPackingCritical S ↔
      (pathGraph n).spackingChromaticNumber S < (cycleGraph n).spackingChromaticNumber S := by
  constructor
  · intro hcrit
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    let e : Sym2 (Fin (m + 3)) := s(0, 1)
    have he : e ∈ (cycleGraph (m + 3)).edgeSet := by simp [e, cycleGraph_adj]
    obtain ⟨φ⟩ := cycleGraph_deleteEdges_singleton_iso_pathGraph hn he
    let H : (cycleGraph (m + 3)).Subgraph :=
      { verts := Set.univ
        Adj := ((cycleGraph (m + 3)).deleteEdges {e}).Adj
        adj_sub := fun h ↦ (deleteEdges_adj.mp h).1
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ((cycleGraph (m + 3)).deleteEdges {e}).symm }
    have hH : H < ⊤ := by
      refine lt_of_le_of_ne le_top fun heq ↦ ?_
      have hadj : (cycleGraph (m + 3)).Adj 0 1 := by simp [cycleGraph_adj]
      have htop : (⊤ : (cycleGraph (m + 3)).Subgraph).Adj 0 1 := hadj
      rw [← heq] at htop
      exact (deleteEdges_adj.mp htop).2 (Set.mem_singleton e)
    have hiso : H.coe ≃g (cycleGraph (m + 3)).deleteEdges {e} :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, Set.mem_univ x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [← spackingChromaticNumber_congr φ S, ← spackingChromaticNumber_congr hiso S]
    exact hcrit H hH
  · intro hlt H hH
    exact lt_of_le_of_lt
      (spackingChromaticNumber_mono_of_isContained
        (subgraph_cycleGraph_isContained_pathGraph hn hH) S)
      hlt

/-- For `1 ≤ n`, `cycleGraph n` is $\chi_S$-vertex-critical if and only if
`(pathGraph (n - 1)).spackingChromaticNumber S < (cycleGraph n).spackingChromaticNumber S`. -/
theorem isSPackingVertexCritical_cycleGraph_iff {n : ℕ} (hn : 1 ≤ n) (S : PackingSequence) :
    (cycleGraph n).IsSPackingVertexCritical S ↔
      (pathGraph (n - 1)).spackingChromaticNumber S < (cycleGraph n).spackingChromaticNumber S := by
  have hiso : ∀ v : Fin n,
      (cycleGraph n).induce ({v}ᶜ : Set (Fin n)) ≃g pathGraph (n - 1) :=
    fun v ↦ (cycleGraph_induce_compl_singleton_iso_pathGraph hn v).some
  constructor
  · intro hvc
    have h0 : Fin n := ⟨0, hn⟩
    rw [← spackingChromaticNumber_congr (hiso h0) S]
    exact hvc h0
  · intro hlt v
    rw [spackingChromaticNumber_congr (hiso v) S]
    exact hlt

end Criticality

/-! ### 5. Concrete Path and Cycle Witnesses -/

section Witnesses

/-- For the constant sequence `(1, 1, ...)`, `pathGraph 2` has $S$-packing chromatic number `2`. -/
theorem spackingChromaticNumber_pathGraph_two_const_one :
    (pathGraph 2).spackingChromaticNumber (PackingSequence.const 1 le_rfl) = 2 := by
  refine le_antisymm ?_ ?_
  · change (pathGraph 2).spackingChromaticNumber (PackingSequence.const 1 le_rfl) ≤ ((2 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff]
    refine ⟨fun i ↦ i, ?_⟩
    rw [isSPackingColoring_iff_edist]
    intro u v hne heq
    exact False.elim (hne heq)
  · change ((2 : ℕ) : ℕ∞) ≤ (pathGraph 2).spackingChromaticNumber (PackingSequence.const 1 le_rfl)
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm2
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl
    · exact (isSPackingColorable_zero_iff.mp hm).false (0 : Fin 2)
    · have hbot : pathGraph 2 = ⊥ := isSPackingColorable_one_iff.mp hm
      have hadj : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
      rw [hbot] at hadj
      exact hadj

/-- Negative criticality witness: for `(1, 1, ...)`, `pathGraph 3` is not $\chi_S$-critical
(deleting an endpoint leaves `pathGraph 2`, which also requires `2` colors). -/
theorem not_isSPackingCritical_pathGraph_three_const_one :
    ¬ (pathGraph 3).IsSPackingCritical (PackingSequence.const 1 le_rfl) := by
  let S := PackingSequence.const 1 le_rfl
  intro hcrit
  have hvc := hcrit.isSPackingVertexCritical ⟨0, by decide⟩
  obtain ⟨φ⟩ := pathGraph_induce_compl_zero_iso (n := 3) (by decide)
  rw [spackingChromaticNumber_congr φ S, spackingChromaticNumber_pathGraph_two_const_one] at hvc
  have hle : (pathGraph 3).spackingChromaticNumber S ≤ 2 := by
    change (pathGraph 3).spackingChromaticNumber S ≤ ((2 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff]
    refine ⟨fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [isSPackingColoring_iff_edist]
    intro u v hne heq
    rw [edist_pathGraph]
    have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
    have hval : u.val ≠ v.val := Fin.val_injective.ne hne
    have hS : S ((⟨u.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2).val) = 1 :=
      PackingSequence.const_apply 1 le_rfl _
    rw [hS]
    exact_mod_cast (by omega : 1 < (v : ℕ) - u + (u - v))
  exact absurd (lt_of_lt_of_le hvc hle) (lt_irrefl 2)

/-- Characterization of $\chi_S$-criticality of `cycleGraph 3`:
`(cycleGraph 3).IsSPackingCritical S` holds if and only if `S 0 = 1`. -/
theorem isSPackingCritical_cycleGraph_three_iff (S : PackingSequence) :
    (cycleGraph 3).IsSPackingCritical S ↔ S 0 = 1 := by
  rw [isSPackingCritical_cycleGraph_iff (by decide)]
  have hc3 : (cycleGraph 3).spackingChromaticNumber S = 3 := by
    refine le_antisymm ?_ ?_
    · simpa using (cycleGraph 3).spackingChromaticNumber_le_card S
    · change ((3 : ℕ) : ℕ∞) ≤ (cycleGraph 3).spackingChromaticNumber S
      rw [le_spackingChromaticNumber_iff]
      intro m hm
      obtain ⟨c, hc⟩ := hm
      have hinj : Function.Injective c := by
        intro u v heq
        by_contra hne
        have hdist := (isSPackingColoring_iff_edist.mp hc) hne heq
        have hadj : (cycleGraph 3).Adj u v := by
          rw [cycleGraph_three_eq_top]
          exact hne
        rw [edist_eq_one_iff_adj.mpr hadj] at hdist
        have hpos : 1 ≤ S (c u).val := S.pos_apply _
        exact absurd hdist (not_lt_of_ge (Nat.cast_le.mpr hpos))
      have hcard := Fintype.card_le_of_injective c hinj
      simpa using hcard
  rw [hc3]
  constructor
  · intro hlt
    by_contra hne
    have hge2 : 2 ≤ S 0 := by have := S.pos_apply 0; omega
    have hp3 : (pathGraph 3).spackingChromaticNumber S = 3 := by
      refine le_antisymm ?_ ?_
      · simpa using (pathGraph 3).spackingChromaticNumber_le_card S
      · change ((3 : ℕ) : ℕ∞) ≤ (pathGraph 3).spackingChromaticNumber S
        rw [le_spackingChromaticNumber_iff]
        intro m hm
        obtain ⟨c, hc⟩ := hm
        have hinj : Function.Injective c := by
          intro u v heq
          by_contra hne_uv
          have hdist := (isSPackingColoring_iff_edist.mp hc) hne_uv heq
          rw [edist_pathGraph] at hdist
          have hle2 : (v : ℕ) - u + (u - v) ≤ 2 := by omega
          have hleS : 2 ≤ S (c u).val := le_trans hge2 (S.mono_apply (Nat.zero_le _))
          have : (((v : ℕ) - u + (u - v) : ℕ) : ℕ∞) ≤ (S (c u).val : ℕ∞) :=
            Nat.cast_le.mpr (le_trans hle2 hleS)
          exact absurd hdist (not_lt_of_ge this)
        have hcard := Fintype.card_le_of_injective c hinj
        simpa using hcard
    rw [hp3] at hlt
    exact (lt_irrefl (3 : ℕ∞)) hlt
  · intro h1
    have hp2 : (pathGraph 3).spackingChromaticNumber S ≤ 2 := by
      change (pathGraph 3).spackingChromaticNumber S ≤ ((2 : ℕ) : ℕ∞)
      rw [spackingChromaticNumber_le_iff]
      refine ⟨fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
      rw [isSPackingColoring_iff_edist]
      intro u v hne heq
      rw [edist_pathGraph]
      have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
      have hval : u.val ≠ v.val := Fin.val_injective.ne hne
      have h02 : (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) := by omega
      have hidx : (⟨u.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2).val = 0 := by
        rcases h02 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> simp [hu]
      change ((S (⟨u.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2).val : ℕ) : ℕ∞) < _
      rw [hidx, h1]
      exact_mod_cast (by omega : 1 < (v : ℕ) - u + (u - v))
    exact lt_of_le_of_lt hp2 (by decide : (2 : ℕ∞) < 3)

end Witnesses

end SimpleGraph
