/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeighting
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# $A$-Magic Labelings and Integer-Magic Spectra of Simple Graphs

Reusable theory of $A$-magic edge labelings, magic graphs, non-magic and fully magic graphs,
and integer-magic spectra $\mathrm{IM}(G) := \{h \in \mathbb{N} \mid h > 0 \wedge G\text{ is }
\mathbb{Z}/h\mathbb{Z}\text{-magic}\}$ of finite simple graphs, built directly on canonical
Mathlib `SimpleGraph`, `SimpleGraph.EdgeLabeling`, `ZMod`, `SimpleGraph.starGraph`, and
`SimpleGraph.pathGraph` carriers together with `SimpleGraph.EdgeLabeling.weightedDegree` and
`SimpleGraph.IsPendant`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `SimpleGraph.EdgeLabeling.IsMagicLabeling`: magic edge labelings over an additive commutative
  monoid.
- `SimpleGraph.IsMagic`: finite simple graphs admitting an `M`-magic edge labeling.
- `SimpleGraph.IsNonMagic`: finite simple graphs that are not `A`-magic for any additive abelian
  group `A : Type`.
- `SimpleGraph.IsFullyMagic`: finite simple graphs that are `A`-magic for every nontrivial additive
  abelian group `A : Type`.
- `SimpleGraph.intMagicSpectrum`: the integer-magic spectrum of a finite simple graph.

## Main results

- `SimpleGraph.EdgeLabeling.IsMagicLabeling.eq_of_isPendant_of_const`,
  `SimpleGraph.EdgeLabeling.IsMagicLabeling.weightedDegree_eq_of_isPendant`,
  `SimpleGraph.EdgeLabeling.IsMagicLabeling.compRight`,
  `SimpleGraph.EdgeLabeling.IsMagicLabeling.card_nsmul_eq_two_nsmul_sum_edgeSet`,
  `SimpleGraph.Iso.isMagicLabeling_pullback_iff`: pendant-edge forcing, homomorphic pushforward,
  weighted handshaking, and isomorphism equivariance for magic labelings.
- `SimpleGraph.Iso.isMagic_iff`, `SimpleGraph.Iso.isNonMagic_iff`,
  `SimpleGraph.Iso.isFullyMagic_iff`, `SimpleGraph.Iso.intMagicSpectrum_eq`,
  `SimpleGraph.intMagicSpectrum_eq_of_isFullyMagic`, `SimpleGraph.intMagicSpectrum_mem_of_dvd`:
  isomorphism invariance, trivial-group and edgeless evaluations, fully magic spectrum evaluation,
  and divisibility closure of integer-magic spectra.
- `SimpleGraph.not_isMagic_of_isPendant_adj_degree_two`,
  `SimpleGraph.isNonMagic_of_isPendant_adj_degree_two`,
  `SimpleGraph.intMagicSpectrum_eq_empty_of_isPendant_adj_degree_two`,
  `SimpleGraph.not_isMagic_zmod_two_of_odd_card_of_isPendant`: pendant-next-to-degree-2 and
  `ZMod 2` parity obstructions.
- `SimpleGraph.IsRegularOfDegree.isMagic_of_nontrivial`,
  `SimpleGraph.IsRegularOfDegree.isFullyMagic`,
  `SimpleGraph.IsRegularOfDegree.isMagic_of_one_ne_zero`,
  `SimpleGraph.IsRegularOfDegree.intMagicSpectrum_eq`,
  `SimpleGraph.intMagicSpectrum_starGraph_add_one`: full magicness and exact integer-magic spectra
  of regular graphs and star graphs $K_{1, m}$ ($m \ge 2$).
- `SimpleGraph.isFullyMagic_pathGraph_two`, `SimpleGraph.intMagicSpectrum_pathGraph_two`,
  `SimpleGraph.isNonMagic_pathGraph_three`, `SimpleGraph.intMagicSpectrum_pathGraph_three`,
  `SimpleGraph.isFullyMagic_cycleGraph`, `SimpleGraph.intMagicSpectrum_cycleGraph`,
  `SimpleGraph.intMagicSpectrum_starGraph_three`: concrete evaluations on $P_2$, $P_3$, $C_n$,
  and $K_{1, 3}$.

## References

- J. Sedláček, magic graphs (1963); R. P. Stanley, linear homogeneous Diophantine equations and
  magic labelings of graphs; S.-M. Lee, F. Saba, and E. Salehi, integer-magic spectra of graphs.
- [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics
  **173**, Springer, doi:10.1007/978-3-662-70107-2.

## Tags

simple graph, edge labeling, magic graph, integer-magic spectrum, regular graph, star graph
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Magic Edge Labelings -/

namespace EdgeLabeling

section MagicLabeling

variable {V M : Type*} {G : SimpleGraph V}

/-- An edge labeling `ω : G.EdgeLabeling M` into an additive commutative monoid `M` is *magic*
if every edge receives a nonzero weight and all vertices have the same weighted degree. -/
@[expose] def IsMagicLabeling [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) : Prop :=
  (∀ e : G.edgeSet, ω e ≠ 0) ∧ ∃ c : M, ∀ v : V, ω.weightedDegree v = c

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.IsMagicLabeling`. -/
lemma isMagicLabeling_def [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) :
    ω.IsMagicLabeling =
      ((∀ e : G.edgeSet, ω e ≠ 0) ∧ ∃ c : M, ∀ v : V, ω.weightedDegree v = c) :=
  rfl

/-- Logical characterization of `SimpleGraph.EdgeLabeling.IsMagicLabeling`. -/
@[simp, grind =]
lemma isMagicLabeling_iff [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω : G.EdgeLabeling M} :
    ω.IsMagicLabeling ↔
      (∀ e : G.edgeSet, ω e ≠ 0) ∧ ∃ c : M, ∀ v : V, ω.weightedDegree v = c :=
  Iff.rfl

/-- Every edge weight of a magic labeling is nonzero. -/
lemma IsMagicLabeling.ne_zero [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω : G.EdgeLabeling M} (hω : ω.IsMagicLabeling) (e : G.edgeSet) : ω e ≠ 0 :=
  hω.1 e

/-- Every adjacent vertex pair of a magic labeling carries a nonzero edge weight. -/
lemma IsMagicLabeling.get_ne_zero [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω : G.EdgeLabeling M} (hω : ω.IsMagicLabeling) {u v : V} (hadj : G.Adj u v) :
    ω.get u v hadj ≠ 0 :=
  hω.1 ⟨s(u, v), hadj⟩

/-- A magic labeling admits a constant `c : M` equal to the weighted degree of every vertex. -/
lemma IsMagicLabeling.exists_const [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω : G.EdgeLabeling M} (hω : ω.IsMagicLabeling) :
    ∃ c : M, ∀ v : V, ω.weightedDegree v = c :=
  hω.2

/-- `EdgeLabeling.IsMagicLabeling` is independent of the `DecidableRel G.Adj` instance. -/
theorem IsMagicLabeling.congr_decidable [Fintype V] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) (d₁ d₂ : DecidableRel G.Adj) :
    @IsMagicLabeling V M G _ d₁ _ ω ↔ @IsMagicLabeling V M G _ d₂ _ ω := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- `EdgeLabeling.IsMagicLabeling` is independent of the `Fintype V` and `DecidableRel G.Adj`
instances. -/
theorem IsMagicLabeling.congr_inst [AddCommMonoid M] (ω : G.EdgeLabeling M)
    (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableRel G.Adj) :
    @IsMagicLabeling V M G f₁ d₁ _ ω ↔ @IsMagicLabeling V M G f₂ d₂ _ ω := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

/-- Every edge labeling of the edgeless graph `⊥` is magic with magic constant `0`. -/
theorem isMagicLabeling_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj]
    [AddCommMonoid M] (ω : (⊥ : SimpleGraph V).EdgeLabeling M) :
    ω.IsMagicLabeling := by
  refine ⟨fun e ↦ False.elim (by simpa using e.2), 0, fun v ↦ ?_⟩
  exact weightedDegree_bot ω v

/-- If all vertices have weighted degree `c`, then the edge incident to any pendant vertex `u`
must carry weight `c`. -/
theorem IsMagicLabeling.eq_of_isPendant_of_const [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] {ω : G.EdgeLabeling M} {c : M}
    (hc : ∀ w : V, ω.weightedDegree w = c) {u v : V}
    (hu : G.IsPendant u) (hadj : G.Adj u v) :
    ω.get u v hadj = c := by
  rw [← hc u]
  obtain ⟨_, _, huniq⟩ := hu.existsUnique_adj
  exact (weightedDegree_of_unique_adj ω hadj fun y hy ↦
    (huniq y hy).trans (huniq v hadj).symm).symm

/-- In a magic labeling, every vertex's weighted degree equals the weight of any pendant edge. -/
theorem IsMagicLabeling.weightedDegree_eq_of_isPendant [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] {ω : G.EdgeLabeling M} (hω : ω.IsMagicLabeling) {u v : V}
    (hu : G.IsPendant u) (hadj : G.Adj u v) (w : V) :
    ω.weightedDegree w = ω.get u v hadj := by
  obtain ⟨c, hc⟩ := hω.exists_const
  rw [hc w, IsMagicLabeling.eq_of_isPendant_of_const hc hu hadj]

/-- Post-composing a magic labeling with an `AddMonoidHom` having trivial kernel preserves
`EdgeLabeling.IsMagicLabeling`. -/
theorem IsMagicLabeling.compRight {N : Type*} [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] [AddCommMonoid N] {ω : G.EdgeLabeling M}
    (hω : ω.IsMagicLabeling) (φ : M →+ N) (hker : ∀ x : M, φ x = 0 → x = 0) :
    (ω.compRight φ).IsMagicLabeling := by
  obtain ⟨hne, c, hc⟩ := hω
  refine ⟨fun e hzero ↦ hne e (hker (ω e) hzero), φ c, fun v ↦ ?_⟩
  rw [weightedDegree_compRight, hc v]

/-- Handshaking identity for constant weighted degree `c`: `|V| • c = 2 • ∑ e, ω e`. -/
theorem IsMagicLabeling.card_nsmul_eq_two_nsmul_sum_edgeSet [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] {ω : G.EdgeLabeling M} {c : M}
    (hc : ∀ v : V, ω.weightedDegree v = c) :
    Fintype.card V • c = 2 • ∑ e : G.edgeSet, ω e := by
  have hsum : ∑ _v : V, c = Fintype.card V • c := by simp
  rw [← hsum, ← sum_weightedDegree_eq_two_nsmul_sum_edgeSet ω]
  exact Finset.sum_congr rfl fun v _ ↦ (hc v).symm

end MagicLabeling

end EdgeLabeling

section IsoMagicLabeling

variable {V W M : Type*}

/-- Graph isomorphisms preserve and reflect `EdgeLabeling.IsMagicLabeling` under pullback. -/
theorem Iso.isMagicLabeling_pullback_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] [AddCommMonoid M]
    (e : G ≃g H) (ω : H.EdgeLabeling M) :
    (ω.pullback e.toHom).IsMagicLabeling ↔ ω.IsMagicLabeling := by
  refine ⟨fun hG ↦ ⟨fun ed ↦ ?_, ?_⟩, fun hH ↦ ⟨fun ed ↦ ?_, ?_⟩⟩
  · have h1 := hG.1 (e.mapEdgeSet.symm ed)
    have heq : e.toHom.mapEdgeSet (e.mapEdgeSet.symm ed) = ed := e.mapEdgeSet.apply_symm_apply ed
    simpa only [EdgeLabeling.pullback_apply, heq] using h1
  · obtain ⟨c, hc⟩ := hG.2
    refine ⟨c, fun w ↦ ?_⟩
    rw [← e.apply_symm_apply w, ← e.weightedDegree_pullback]
    exact hc (e.symm w)
  · exact hH.1 (e.toHom.mapEdgeSet ed)
  · obtain ⟨c, hc⟩ := hH.2
    refine ⟨c, fun v ↦ ?_⟩
    rw [e.weightedDegree_pullback]
    exact hc (e v)

end IsoMagicLabeling

/-! ### 2. Magic Graphs, Non-Magic Graphs, and Integer-Magic Spectra -/

section MagicPredicates

variable {V W : Type*}

/-- A finite simple graph `G` is *`M`-magic* (for an additive commutative monoid `M`) if it
admits an `M`-valued magic edge labeling (independent of `Fintype` and `DecidableRel`
instances). -/
@[expose] def IsMagic (G : SimpleGraph V) [Finite V] (M : Type*) [AddCommMonoid M] : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∃ ω : G.EdgeLabeling M, ω.IsMagicLabeling

/-- Definitional unfolding of `SimpleGraph.IsMagic`. -/
lemma isMagic_def (G : SimpleGraph V) [Finite V] (M : Type*) [AddCommMonoid M] :
    G.IsMagic M =
      (let _ : Fintype V := Fintype.ofFinite V
       let _ : DecidableRel G.Adj := Classical.decRel G.Adj
       ∃ ω : G.EdgeLabeling M, ω.IsMagicLabeling) :=
  rfl

/-- Characterization of `SimpleGraph.IsMagic` with respect to arbitrary `Fintype V` and
`DecidableRel G.Adj` instances. -/
theorem isMagic_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {M : Type*} [AddCommMonoid M] :
    G.IsMagic M ↔ ∃ ω : G.EdgeLabeling M, ω.IsMagicLabeling := by
  rw [isMagic_def]
  exact exists_congr fun ω ↦ EdgeLabeling.IsMagicLabeling.congr_inst ω _ _ _ _

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsMagic`. -/
theorem Iso.isMagic_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (e : G ≃g H) (M : Type*) [AddCommMonoid M] :
    G.IsMagic M ↔ H.IsMagic M := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [SimpleGraph.isMagic_iff (G := G), SimpleGraph.isMagic_iff (G := H)]
  refine ⟨fun ⟨ω, hω⟩ ↦ ⟨ω.pullback e.symm.toHom,
      (e.symm.isMagicLabeling_pullback_iff ω).mpr hω⟩,
    fun ⟨ω, hω⟩ ↦ ⟨ω.pullback e.toHom,
      (e.isMagicLabeling_pullback_iff ω).mpr hω⟩⟩

/-- The edgeless graph `⊥` on any finite vertex type is `M`-magic for every `M`. -/
@[simp]
theorem isMagic_bot [Finite V] (M : Type*) [AddCommMonoid M] :
    (⊥ : SimpleGraph V).IsMagic M := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel (⊥ : SimpleGraph V).Adj := Classical.decRel _
  refine isMagic_iff.mpr ⟨fun e ↦ False.elim (by simpa using e.2), ?_⟩
  exact EdgeLabeling.isMagicLabeling_bot _

/-- No graph with at least one edge can be magic over a subsingleton monoid. -/
theorem not_isMagic_of_subsingleton {G : SimpleGraph V} [Finite V]
    (hne : Nonempty G.edgeSet) (M : Type*) [AddCommMonoid M] [Subsingleton M] :
    ¬G.IsMagic M := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  intro h
  obtain ⟨ω, hω⟩ := isMagic_iff.mp h
  obtain ⟨e⟩ := hne
  exact hω.ne_zero e (Subsingleton.elim (ω e) 0)

/-- Post-composing along an `AddMonoidHom` with trivial kernel preserves `SimpleGraph.IsMagic`. -/
theorem IsMagic.compRight {G : SimpleGraph V} [Finite V] {M N : Type*}
    [AddCommMonoid M] [AddCommMonoid N] (hG : G.IsMagic M) (φ : M →+ N)
    (hker : ∀ x : M, φ x = 0 → x = 0) : G.IsMagic N := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨ω, hω⟩ := isMagic_iff.mp hG
  exact isMagic_iff.mpr ⟨ω.compRight φ, hω.compRight φ hker⟩

/-- A finite simple graph `G` is *non-magic* if it is not `A`-magic for any additive commutative
group `A : Type`. -/
@[expose] def IsNonMagic (G : SimpleGraph V) [Finite V] : Prop :=
  ∀ (A : Type) [AddCommGroup A], ¬G.IsMagic A

/-- Definitional unfolding of `SimpleGraph.IsNonMagic`. -/
lemma isNonMagic_def (G : SimpleGraph V) [Finite V] :
    G.IsNonMagic = (∀ (A : Type) [AddCommGroup A], ¬G.IsMagic A) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsNonMagic`. -/
lemma isNonMagic_iff {G : SimpleGraph V} [Finite V] :
    G.IsNonMagic ↔ ∀ (A : Type) [AddCommGroup A], ¬G.IsMagic A :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsNonMagic`. -/
theorem Iso.isNonMagic_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (e : G ≃g H) :
    G.IsNonMagic ↔ H.IsNonMagic :=
  forall₂_congr fun A _ ↦ not_congr (e.isMagic_iff A)

/-- A finite simple graph `G` is *fully magic* if it is `A`-magic for every nontrivial additive
commutative group `A : Type`. -/
@[expose] def IsFullyMagic (G : SimpleGraph V) [Finite V] : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Nontrivial A], G.IsMagic A

/-- Definitional unfolding of `SimpleGraph.IsFullyMagic`. -/
lemma isFullyMagic_def (G : SimpleGraph V) [Finite V] :
    G.IsFullyMagic = (∀ (A : Type) [AddCommGroup A] [Nontrivial A], G.IsMagic A) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsFullyMagic`. -/
lemma isFullyMagic_iff {G : SimpleGraph V} [Finite V] :
    G.IsFullyMagic ↔ ∀ (A : Type) [AddCommGroup A] [Nontrivial A], G.IsMagic A :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsFullyMagic`. -/
theorem Iso.isFullyMagic_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (e : G ≃g H) :
    G.IsFullyMagic ↔ H.IsFullyMagic :=
  forall₃_congr fun A _ _ ↦ e.isMagic_iff A

/-- The edgeless graph `⊥` on any finite vertex type is fully magic. -/
@[simp]
theorem isFullyMagic_bot [Finite V] : (⊥ : SimpleGraph V).IsFullyMagic :=
  fun A _ _ ↦ isMagic_bot A

/-- The *integer-magic spectrum* of a finite simple graph `G` is the set of positive natural
numbers `h` such that `G` is `ZMod h`-magic. -/
@[expose] def intMagicSpectrum (G : SimpleGraph V) [Finite V] : Set ℕ :=
  {h : ℕ | 0 < h ∧ G.IsMagic (ZMod h)}

/-- Definitional unfolding of `SimpleGraph.intMagicSpectrum`. -/
lemma intMagicSpectrum_def (G : SimpleGraph V) [Finite V] :
    G.intMagicSpectrum = {h : ℕ | 0 < h ∧ G.IsMagic (ZMod h)} :=
  rfl

/-- Membership characterization for `SimpleGraph.intMagicSpectrum`. -/
@[simp, grind =]
lemma mem_intMagicSpectrum_iff {G : SimpleGraph V} [Finite V] {h : ℕ} :
    h ∈ G.intMagicSpectrum ↔ 0 < h ∧ G.IsMagic (ZMod h) :=
  Iff.rfl

/-- Isomorphic finite simple graphs have identical integer-magic spectra. -/
theorem Iso.intMagicSpectrum_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (e : G ≃g H) :
    G.intMagicSpectrum = H.intMagicSpectrum := by
  ext h
  simp only [mem_intMagicSpectrum_iff, e.isMagic_iff (ZMod h)]

/-- `0` never lies in the integer-magic spectrum of a finite simple graph. -/
theorem zero_notMem_intMagicSpectrum (G : SimpleGraph V) [Finite V] :
    0 ∉ G.intMagicSpectrum := by
  simp

/-- `1` never lies in the integer-magic spectrum of a finite simple graph with at least one
edge. -/
theorem one_notMem_intMagicSpectrum_of_nonempty_edgeSet (G : SimpleGraph V) [Finite V]
    (hne : Nonempty G.edgeSet) :
    1 ∉ G.intMagicSpectrum := by
  intro h1
  exact not_isMagic_of_subsingleton hne (ZMod 1) h1.2

/-- Every non-magic finite simple graph has empty integer-magic spectrum. -/
theorem intMagicSpectrum_eq_empty_of_isNonMagic {G : SimpleGraph V} [Finite V]
    (h : G.IsNonMagic) :
    G.intMagicSpectrum = ∅ := by
  ext h'
  simp only [mem_intMagicSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  exact h (ZMod h')

/-- Every fully magic finite simple graph with at least one edge has integer-magic spectrum
`{h : ℕ | 1 < h}`. -/
theorem intMagicSpectrum_eq_of_isFullyMagic {G : SimpleGraph V} [Finite V]
    (hG : G.IsFullyMagic) (hne : Nonempty G.edgeSet) :
    G.intMagicSpectrum = {h : ℕ | 1 < h} := by
  ext h
  simp only [mem_intMagicSpectrum_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hpos, hmag⟩ ↦ ?_, fun hgt ↦ ⟨by omega, ?_⟩⟩
  · have hne1 : h ≠ 1 := fun heq ↦
      one_notMem_intMagicSpectrum_of_nonempty_edgeSet G hne (heq ▸ ⟨hpos, hmag⟩)
    omega
  · have _ : Fact (1 < h) := ⟨hgt⟩
    exact hG (ZMod h)

/-- The integer-magic spectrum of the edgeless graph `⊥` consists of all positive natural
numbers. -/
@[simp]
theorem intMagicSpectrum_bot [Finite V] :
    (⊥ : SimpleGraph V).intMagicSpectrum = {h : ℕ | 0 < h} := by
  ext h
  simp

private def zmodScaleHom (h₁ q : ℕ) [NeZero h₁] : ZMod h₁ →+ ZMod (h₁ * q) where
  toFun x := ((q * x.val : ℕ) : ZMod (h₁ * q))
  map_zero' := by simp
  map_add' x y := by
    have hsum : x.val + y.val = (x + y).val + h₁ * ((x.val + y.val) / h₁) := by
      have hmod : (x + y).val = (x.val + y.val) % h₁ := by
        simpa using ZMod.val_natCast h₁ (x.val + y.val)
      rw [hmod]
      exact (Nat.mod_add_div (x.val + y.val) h₁).symm
    have hmul : q * (x.val + y.val) =
        q * (x + y).val + (h₁ * q) * ((x.val + y.val) / h₁) := by
      conv_lhs => rw [hsum]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm q h₁]
    have hcast :
        ((q * (x + y).val + (h₁ * q) * ((x.val + y.val) / h₁) : ℕ) : ZMod (h₁ * q)) =
          ((q * (x + y).val : ℕ) : ZMod (h₁ * q)) := by
      simp [Nat.cast_add, Nat.cast_mul]
    calc
      ((q * (x + y).val : ℕ) : ZMod (h₁ * q))
        = ((q * (x + y).val + (h₁ * q) * ((x.val + y.val) / h₁) : ℕ) : ZMod (h₁ * q)) :=
          hcast.symm
      _ = ((q * (x.val + y.val) : ℕ) : ZMod (h₁ * q)) := by rw [hmul]
      _ = ((q * x.val : ℕ) : ZMod (h₁ * q)) + ((q * y.val : ℕ) : ZMod (h₁ * q)) := by
          push_cast [Nat.mul_add]; rfl

private lemma zmodScaleHom_eq_zero_imp {h₁ q : ℕ} [NeZero h₁]
    (hq : 0 < q) (x : ZMod h₁) (hx : zmodScaleHom h₁ q x = 0) : x = 0 := by
  have hval : (q * x.val) % (h₁ * q) = 0 := by
    have h1 := congrArg ZMod.val hx
    dsimp only [zmodScaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
    rwa [ZMod.val_natCast, ZMod.val_zero] at h1
  have hlt : q * x.val < h₁ * q := by
    rw [mul_comm h₁ q]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hq
  rw [Nat.mod_eq_of_lt hlt] at hval
  have hxval : x.val = 0 := (Nat.mul_eq_zero.mp hval).resolve_left (Nat.ne_of_gt hq)
  exact ZMod.val_injective h₁ (by simpa [ZMod.val_zero] using hxval)

/-- Divisibility closure of the integer-magic spectrum: if `h₁ ∈ G.intMagicSpectrum`, `h₁ ∣ h₂`,
and `0 < h₂`, then `h₂ ∈ G.intMagicSpectrum`. -/
theorem intMagicSpectrum_mem_of_dvd {G : SimpleGraph V} [Finite V] {h₁ h₂ : ℕ}
    (hh₁ : h₁ ∈ G.intMagicSpectrum) (hdvd : h₁ ∣ h₂) (hh₂ : 0 < h₂) :
    h₂ ∈ G.intMagicSpectrum := by
  obtain ⟨hpos₁, hm₁⟩ := hh₁
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := Nat.pos_of_mul_pos_left hh₂
  have _ : NeZero h₁ := ⟨Nat.ne_of_gt hpos₁⟩
  have _ : NeZero (h₁ * q) := ⟨Nat.ne_of_gt hh₂⟩
  exact ⟨hh₂, hm₁.compRight (zmodScaleHom h₁ q) (zmodScaleHom_eq_zero_imp hq)⟩

end MagicPredicates

/-! ### 3. Structural Obstructions and Existence Theorems -/

section StructuralTheorems

variable {V : Type*} {G : SimpleGraph V}

/-- **Pendant-next-to-degree-two obstruction**: if a finite graph `G` has a pendant vertex `u`
adjacent to a vertex `v` of degree `2`, then `G` is not `A`-magic for any additive commutative
group `A`. -/
theorem not_isMagic_of_isPendant_adj_degree_two [Fintype V] [DecidableRel G.Adj]
    {u v : V} (hu : G.IsPendant u) (hadj : G.Adj u v) (hdeg : G.degree v = 2)
    (A : Type*) [AddCommGroup A] :
    ¬G.IsMagic A := by
  classical
  intro hmag
  obtain ⟨ω, hne, c, hc⟩ := isMagic_iff.mp hmag
  have huv_eq : ω.get u v hadj = c :=
    EdgeLabeling.IsMagicLabeling.eq_of_isPendant_of_const hc hu hadj
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
  have herase : ((G.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase
  have hw_mem_erase : w ∈ (G.neighborFinset v).erase u := by simp [hw_eq]
  have hwu : w ≠ u := (Finset.mem_erase.mp hw_mem_erase).1
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_erase.mp hw_mem_erase).2
  have hnbr : G.neighborFinset v = {u, w} := by
    rw [← Finset.insert_erase hu_mem, hw_eq]
  have hsum_v : ω.weightedDegree v = ω.get v u hadj.symm + ω.get v w hvw := by
    rw [EdgeLabeling.weightedDegree_eq_sum_univ]
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))
      fun x _ hx ↦ dite_eq_right (mt (G.mem_neighborFinset v x).mpr hx)]
    rw [hnbr, Finset.sum_pair hwu.symm, dite_eq_left hadj.symm, dite_eq_left hvw]
  have hc_eq : c + ω.get v w hvw = c := by
    calc
      c + ω.get v w hvw = ω.get u v hadj + ω.get v w hvw := by rw [huv_eq]
      _ = ω.get v u hadj.symm + ω.get v w hvw := by rw [EdgeLabeling.get_comm]
      _ = ω.weightedDegree v := hsum_v.symm
      _ = c := hc v
  have hw_zero : ω.get v w hvw = 0 := add_eq_left.mp hc_eq
  exact hne ⟨s(v, w), hvw⟩ hw_zero

/-- Any finite graph having a pendant vertex adjacent to a degree-`2` vertex is non-magic. -/
theorem isNonMagic_of_isPendant_adj_degree_two [Fintype V] [DecidableRel G.Adj]
    {u v : V} (hu : G.IsPendant u) (hadj : G.Adj u v) (hdeg : G.degree v = 2) :
    G.IsNonMagic :=
  fun A _ ↦ not_isMagic_of_isPendant_adj_degree_two hu hadj hdeg A

/-- Any finite graph having a pendant vertex adjacent to a degree-`2` vertex has empty
integer-magic spectrum. -/
theorem intMagicSpectrum_eq_empty_of_isPendant_adj_degree_two [Fintype V] [DecidableRel G.Adj]
    {u v : V} (hu : G.IsPendant u) (hadj : G.Adj u v) (hdeg : G.degree v = 2) :
    G.intMagicSpectrum = ∅ :=
  intMagicSpectrum_eq_empty_of_isNonMagic (isNonMagic_of_isPendant_adj_degree_two hu hadj hdeg)

/-- **Parity obstruction for `ZMod 2`**: if `G` has an odd number of vertices and at least one
pendant vertex, then `G` is not `ZMod 2`-magic. -/
theorem not_isMagic_zmod_two_of_odd_card_of_isPendant [Fintype V] [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V)) (hpend : ∃ u : V, G.IsPendant u) :
    ¬G.IsMagic (ZMod 2) := by
  intro hmag
  obtain ⟨ω, hne, c, hc⟩ := isMagic_iff.mp hmag
  have hhand := EdgeLabeling.IsMagicLabeling.card_nsmul_eq_two_nsmul_sum_edgeSet hc
  have htwo_zero : ∀ x : ZMod 2, 2 • x = 0 := fun x ↦ by
    rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
  have hc_zero : c = 0 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk, add_nsmul, mul_nsmul, one_nsmul, htwo_zero, nsmul_zero, zero_add] at hhand
    rw [hhand, htwo_zero]
  obtain ⟨u, hu⟩ := hpend
  obtain ⟨v, huv, _⟩ := hu.existsUnique_adj
  have hweight : ω.get u v huv = 0 := by
    rw [EdgeLabeling.IsMagicLabeling.eq_of_isPendant_of_const hc hu huv, hc_zero]
  exact hne ⟨s(u, v), huv⟩ hweight

/-- Every `d`-regular finite graph is `M`-magic over any nontrivial additive commutative monoid `M`
(assigning a fixed nonzero weight to every edge). -/
theorem IsRegularOfDegree.isMagic_of_nontrivial [Fintype V] [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (M : Type*) [AddCommMonoid M] [Nontrivial M] :
    G.IsMagic M := by
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  refine isMagic_iff.mpr ⟨EdgeLabeling.mk (fun _ _ _ ↦ a) fun _ _ _ ↦ rfl, ?_⟩
  refine ⟨fun ⟨e, he⟩ ↦ ?_, d • a, fun v ↦ ?_⟩
  · induction e using Sym2.inductionOn with
    | _ u v => exact ha
  · rw [EdgeLabeling.weightedDegree_const, hreg v]

/-- Every `d`-regular finite graph is fully magic. -/
theorem IsRegularOfDegree.isFullyMagic [Fintype V] [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.IsFullyMagic :=
  fun A _ _ ↦ hreg.isMagic_of_nontrivial A

/-- Every `d`-regular finite graph is `M`-magic over any additive commutative monoid with one `M`
satisfying `1 ≠ 0` (assigning weight `1` to every edge). -/
theorem IsRegularOfDegree.isMagic_of_one_ne_zero [Fintype V] [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (M : Type*) [AddCommMonoidWithOne M]
    (h1 : (1 : M) ≠ 0) :
    G.IsMagic M := by
  have _ : Nontrivial M := ⟨⟨1, 0, h1⟩⟩
  exact hreg.isMagic_of_nontrivial M

/-- Every nonempty regular graph of positive degree has integer-magic spectrum `{h | 1 < h}`. -/
theorem IsRegularOfDegree.intMagicSpectrum_eq [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    G.intMagicSpectrum = {h : ℕ | 1 < h} := by
  have hne : Nonempty G.edgeSet := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree, hreg v]
      exact hd
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨s(v, w), (G.mem_neighborFinset v w).mp hw⟩⟩
  exact intMagicSpectrum_eq_of_isFullyMagic hreg.isFullyMagic hne

end StructuralTheorems

/-! ### 4. Path Graphs, Cycle Graphs, and Star Graphs -/

section ConcreteGraphs

/-- The path graph $P_2 = \mathrm{pathGraph}\ 2$ is fully magic. -/
theorem isFullyMagic_pathGraph_two : (pathGraph 2).IsFullyMagic := by
  have hreg : (pathGraph 2).IsRegularOfDegree 1 := by
    intro v
    fin_cases v <;> decide
  exact hreg.isFullyMagic

/-- The integer-magic spectrum of $P_2 = \mathrm{pathGraph}\ 2$ is `{h : ℕ | 1 < h}`. -/
theorem intMagicSpectrum_pathGraph_two :
    (pathGraph 2).intMagicSpectrum = {h : ℕ | 1 < h} := by
  have hreg : (pathGraph 2).IsRegularOfDegree 1 := by
    intro v
    fin_cases v <;> decide
  exact hreg.intMagicSpectrum_eq (by decide)

/-- The path graph $P_3 = \mathrm{pathGraph}\ 3$ is non-magic. -/
theorem isNonMagic_pathGraph_three : (pathGraph 3).IsNonMagic := by
  have hu : (pathGraph 3).IsPendant 0 := by decide
  have hadj : (pathGraph 3).Adj 0 1 := by decide
  have hdeg : (pathGraph 3).degree 1 = 2 := by decide
  exact isNonMagic_of_isPendant_adj_degree_two hu hadj hdeg

/-- The integer-magic spectrum of $P_3 = \mathrm{pathGraph}\ 3$ is empty. -/
theorem intMagicSpectrum_pathGraph_three : (pathGraph 3).intMagicSpectrum = ∅ :=
  intMagicSpectrum_eq_empty_of_isNonMagic isNonMagic_pathGraph_three

/-- For every `n ≥ 3`, the cycle graph $C_n = \mathrm{cycleGraph}\ n$ is fully magic. -/
theorem isFullyMagic_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsFullyMagic := by
  have _ : NeZero n := ⟨by omega⟩
  have hreg : (cycleGraph n).IsRegularOfDegree 2 := fun v ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [← (cycleGraph (m + 2)).card_neighborFinset_eq_degree, cycleGraph_neighborFinset]
    exact Finset.card_pair (TauCeti.add_one_ne_sub_one hn v).symm
  exact hreg.isFullyMagic

/-- For every `n ≥ 3`, the cycle graph $C_n = \mathrm{cycleGraph}\ n$ has integer-magic spectrum
`{h : ℕ | 1 < h}`. -/
theorem intMagicSpectrum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).intMagicSpectrum = {h : ℕ | 1 < h} := by
  have _ : NeZero n := ⟨by omega⟩
  have hreg : (cycleGraph n).IsRegularOfDegree 2 := fun v ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [← (cycleGraph (m + 2)).card_neighborFinset_eq_degree, cycleGraph_neighborFinset]
    exact Finset.card_pair (TauCeti.add_one_ne_sub_one hn v).symm
  exact hreg.intMagicSpectrum_eq (by decide)

private lemma gcd_gt_one_of_isMagic_starGraph {m h : ℕ} (hm : 2 ≤ m) (hpos : 0 < h)
    (hmag : (starGraph (0 : Fin (m + 1))).IsMagic (ZMod h)) :
    1 < Nat.gcd h (m - 1) := by
  obtain ⟨ω, hne, c, hc⟩ := isMagic_iff.mp hmag
  let v₁ : Fin (m + 1) := ⟨1, by omega⟩
  have hv₁_ne : v₁ ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp [v₁] at this
  have hv₁_pend : (starGraph (0 : Fin (m + 1))).IsPendant v₁ :=
    degree_starGraph_of_ne_center hv₁_ne
  have hv₁_adj : (starGraph (0 : Fin (m + 1))).Adj v₁ 0 := starGraph_center_adj' hv₁_ne.symm
  have hc_ne : c ≠ 0 := by
    rw [← EdgeLabeling.IsMagicLabeling.eq_of_isPendant_of_const hc hv₁_pend hv₁_adj]
    exact hne ⟨s(v₁, 0), hv₁_adj⟩
  have hdeg0 : ω.weightedDegree 0 = m • c := by
    rw [EdgeLabeling.weightedDegree_def]
    have hconst : ∀ w ∈ ((starGraph (0 : Fin (m + 1))).neighborFinset 0).attach,
        ω.get 0 w.1 (((starGraph (0 : Fin (m + 1))).mem_neighborFinset 0 w.1).mp w.2) = c := by
      intro w _
      have hadj0 : (starGraph (0 : Fin (m + 1))).Adj 0 w.1 :=
        ((starGraph (0 : Fin (m + 1))).mem_neighborFinset 0 w.1).mp w.2
      have hw_ne : w.1 ≠ 0 := ((starGraph (0 : Fin (m + 1))).ne_of_adj hadj0).symm
      have hw_pend : (starGraph (0 : Fin (m + 1))).IsPendant w.1 :=
        degree_starGraph_of_ne_center hw_ne
      rw [EdgeLabeling.get_comm w.1 0 hadj0]
      exact EdgeLabeling.IsMagicLabeling.eq_of_isPendant_of_const hc hw_pend hadj0.symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach,
      (starGraph (0 : Fin (m + 1))).card_neighborFinset_eq_degree, degree_starGraph_center,
      Fintype.card_fin]
    simp
  have hm1 : (m - 1) • c = 0 := by
    have heq : (m - 1) • c + c = c := by
      calc
        (m - 1) • c + c = (m - 1) • c + 1 • c := by rw [one_nsmul]
        _ = ((m - 1) + 1) • c := (add_nsmul c (m - 1) 1).symm
        _ = m • c := by congr 1; omega
        _ = ω.weightedDegree 0 := hdeg0.symm
        _ = c := hc 0
    exact add_eq_right.mp heq
  by_contra hle
  have hpos_gcd : 0 < Nat.gcd h (m - 1) := Nat.gcd_pos_of_pos_left (m - 1) hpos
  have hcop : Nat.Coprime (m - 1) h := by
    rw [Nat.Coprime, Nat.gcd_comm]
    omega
  let u : (ZMod h)ˣ := ZMod.unitOfCoprime (m - 1) hcop
  have hu_mul : (u : ZMod h) * c = 0 := by
    simpa [u, ZMod.coe_unitOfCoprime, nsmul_eq_mul] using hm1
  have hc0 : c = 0 := by
    calc
      c = ((u⁻¹ * u : (ZMod h)ˣ) : ZMod h) * c := by simp
      _ = ((u⁻¹ : (ZMod h)ˣ) : ZMod h) * ((u : ZMod h) * c) := by
          rw [Units.val_mul, mul_assoc]
      _ = 0 := by rw [hu_mul, mul_zero]
  exact hc_ne hc0

private lemma isMagic_starGraph_of_gcd_gt_one {m h : ℕ} (hm : 2 ≤ m) (hpos : 0 < h)
    (hgcd : 1 < Nat.gcd h (m - 1)) :
    (starGraph (0 : Fin (m + 1))).IsMagic (ZMod h) := by
  set g := Nat.gcd h (m - 1)
  have hg_dvd_h : g ∣ h := Nat.gcd_dvd_left h (m - 1)
  have hg_dvd_m : g ∣ m - 1 := Nat.gcd_dvd_right h (m - 1)
  set k := h / g
  have hkg : k * g = h := Nat.div_mul_cancel hg_dvd_h
  have hk_ne : k ≠ 0 := by
    intro hk_eq
    rw [hk_eq, zero_mul] at hkg
    omega
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
  have hk_lt : k < h := by
    calc
      k = k * 1 := (mul_one k).symm
      _ < k * g := Nat.mul_lt_mul_of_pos_left hgcd hk_pos
      _ = h := hkg
  let c : ZMod h := (k : ZMod h)
  have hc_ne : c ≠ 0 := by
    intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hk_lt, ZMod.val_zero] at hval
    omega
  let ω : (starGraph (0 : Fin (m + 1))).EdgeLabeling (ZMod h) :=
    EdgeLabeling.mk (fun _ _ _ ↦ c) fun _ _ _ ↦ rfl
  refine isMagic_iff.mpr ⟨ω, fun ⟨e, he⟩ ↦ ?_, c, fun v ↦ ?_⟩
  · induction e using Sym2.inductionOn with
    | _ x y => exact hc_ne
  · rw [EdgeLabeling.weightedDegree_const]
    by_cases hv : v = 0
    · subst hv
      rw [degree_starGraph_center, Fintype.card_fin]
      obtain ⟨q, hq⟩ := hg_dvd_m
      have hzero : (m - 1) • c = 0 := by
        rw [nsmul_eq_mul]
        have hmul : (m - 1) * k = q * (k * g) := by
          calc
            (m - 1) * k = (g * q) * k := by rw [hq]
            _ = q * (g * k) := by rw [Nat.mul_comm g q, Nat.mul_assoc]
            _ = q * (k * g) := by rw [Nat.mul_comm g k]
        calc
          ((m - 1 : ℕ) : ZMod h) * c = (((m - 1) * k : ℕ) : ZMod h) := by
              push_cast; rfl
          _ = ((q * (k * g) : ℕ) : ZMod h) := by rw [hmul]
          _ = (q : ZMod h) * (h : ZMod h) := by rw [hkg]; push_cast; rfl
          _ = 0 := by simp
      calc
        (m + 1 - 1) • c = ((m - 1) + 1) • c := by congr 1; omega
        _ = (m - 1) • c + 1 • c := add_nsmul c (m - 1) 1
        _ = c := by rw [hzero, zero_add, one_nsmul]
    · rw [degree_starGraph_of_ne_center hv, one_nsmul]

/-- **Integer-magic spectrum of star graphs $K_{1, m}$ (`m ≥ 2`)**: for `2 ≤ m`, a positive integer
`h` lies in `(starGraph (0 : Fin (m + 1))).intMagicSpectrum` iff `1 < Nat.gcd h (m - 1)`. -/
theorem intMagicSpectrum_starGraph_add_one {m : ℕ} (hm : 2 ≤ m) :
    (starGraph (0 : Fin (m + 1))).intMagicSpectrum =
      {h : ℕ | 0 < h ∧ 1 < Nat.gcd h (m - 1)} := by
  ext h
  simp only [mem_intMagicSpectrum_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hpos, hmag⟩ ↦ ⟨hpos, gcd_gt_one_of_isMagic_starGraph hm hpos hmag⟩,
    fun ⟨hpos, hgcd⟩ ↦ ⟨hpos, isMagic_starGraph_of_gcd_gt_one hm hpos hgcd⟩⟩

/-- The star graph $K_{1, 3} = \mathrm{starGraph}\ (0 : \mathrm{Fin}\ 4)$ has integer-magic
spectrum `{h : ℕ | 0 < h ∧ 2 ∣ h}`. -/
theorem intMagicSpectrum_starGraph_three :
    (starGraph (0 : Fin 4)).intMagicSpectrum = {h : ℕ | 0 < h ∧ 2 ∣ h} := by
  rw [intMagicSpectrum_starGraph_add_one (m := 3) (by decide)]
  ext h
  simp only [Set.mem_ofPred_eq, Nat.reduceSub, and_congr_right_iff]
  intro _
  have hle : Nat.gcd h 2 ≤ 2 := Nat.gcd_le_right h (by decide)
  constructor
  · intro h1
    have heq2 : Nat.gcd h 2 = 2 := by omega
    rw [← heq2]
    exact Nat.gcd_dvd_left h 2
  · intro h2
    have hdvd_gcd : 2 ∣ Nat.gcd h 2 := Nat.dvd_gcd h2 (dvd_refl 2)
    have hpos : 0 < Nat.gcd h 2 := Nat.gcd_pos_of_pos_right h (by decide)
    exact Nat.le_of_dvd hpos hdvd_gcd |>.trans' (by decide)

end ConcreteGraphs

end SimpleGraph
