module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Limited and Unrestricted Broadcast Domination in Simple Graphs

Foundations for $k$-limited and unrestricted broadcast domination on canonical Mathlib
`SimpleGraph` carriers (arbitrary vertex types `V` for predicates and operations, `[Fintype V]`
for finite cost invariants), proved under standard Lean axioms.

## Main declarations

- **Core predicates, range, and cost**: `SimpleGraph.IsLimitedBroadcast`,
  `SimpleGraph.BroadcastHears`, `SimpleGraph.BroadcastDominates`,
  `SimpleGraph.IsDominatingBroadcast`, `SimpleGraph.IsLimitedDominatingBroadcast`,
  `SimpleGraph.broadcastRange`, `SimpleGraph.broadcastCost`.
- **Domination numbers and invariance**: `SimpleGraph.limitedBroadcastDomNumENat`,
  `SimpleGraph.limitedBroadcastDomNum`, `SimpleGraph.broadcastDomNum`,
  `SimpleGraph.exists_isLimitedDominatingBroadcast_cost_eq`,
  `SimpleGraph.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast`,
  `SimpleGraph.le_limitedBroadcastDomNum_iff`, `SimpleGraph.limitedBroadcastDomNum_le_card`,
  `SimpleGraph.limitedBroadcastDomNum_eq_zero_iff`,
  `SimpleGraph.limitedBroadcastDomNum_one_eq_dominationNumber`,
  `SimpleGraph.Iso.isLimitedDominatingBroadcast_comp_iff`,
  `SimpleGraph.Iso.limitedBroadcastDomNum_eq`,
  `SimpleGraph.broadcastDomNum_eq_limitedBroadcastDomNum_of_ediam_le`,
  `SimpleGraph.broadcastDomNum_eq_limitedBroadcastDomNum_card`.
- **Cartesian (`boxProd`) monotonicity**: `SimpleGraph.boxProd_mono`,
  `SimpleGraph.limitedBroadcastDomNum_boxProd_comm`,
  `SimpleGraph.limitedBroadcastDomNum_boxProd_anti_left`,
  `SimpleGraph.limitedBroadcastDomNum_boxProd_anti_right`,
  `SimpleGraph.broadcastDomNum_boxProd_comm`, `SimpleGraph.broadcastDomNum_boxProd_anti_left`,
  `SimpleGraph.broadcastDomNum_boxProd_anti_right`,
  `SimpleGraph.limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_left`,
  `SimpleGraph.limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_right`.
- **Broadcast operations**: `SimpleGraph.broadcastInduce`, `SimpleGraph.broadcastSup`,
  `SimpleGraph.broadcastMaskSub`, `SimpleGraph.broadcastCost_broadcastSup_le`,
  `SimpleGraph.broadcastCost_broadcastInduce_add_broadcastMaskSub`,
  `SimpleGraph.BroadcastDominates.of_broadcastMaskSub_sdiff`,
  `SimpleGraph.BroadcastDominates.broadcastSup_union`,
  `SimpleGraph.broadcastCost_broadcastInduce_le_of_optimal`.
-/

public section

namespace SimpleGraph

/-! ### 1. Limited Broadcasts, Hearing, Range, Cost, and Domination Numbers -/

section CoreDefs
variable {V W : Type*}

/-- A broadcast function `f : V → ℕ` is **`k`-limited** if `f v ≤ k` for every vertex `v`. -/
@[expose] def IsLimitedBroadcast (k : ℕ) (f : V → ℕ) : Prop := ∀ v, f v ≤ k

lemma isLimitedBroadcast_def (k : ℕ) (f : V → ℕ) : IsLimitedBroadcast k f = ∀ v, f v ≤ k := rfl

@[grind =] lemma isLimitedBroadcast_iff {k : ℕ} {f : V → ℕ} :
    IsLimitedBroadcast k f ↔ ∀ v, f v ≤ k := Iff.rfl

@[simp] lemma isLimitedBroadcast_zero_fn (k : ℕ) : IsLimitedBroadcast k (fun _ : V ↦ 0) :=
  fun _ ↦ Nat.zero_le k

@[simp] lemma isLimitedBroadcast_zero_iff {f : V → ℕ} :
    IsLimitedBroadcast 0 f ↔ ∀ v, f v = 0 := by simp [isLimitedBroadcast_iff]

lemma IsLimitedBroadcast.mono_k {k₁ k₂ : ℕ} {f : V → ℕ} (hf : IsLimitedBroadcast k₁ f)
    (hk : k₁ ≤ k₂) : IsLimitedBroadcast k₂ f := fun v ↦ (hf v).trans hk

lemma isLimitedBroadcast_comp_equiv_iff (e : V ≃ W) (k : ℕ) (f : W → ℕ) :
    IsLimitedBroadcast k (f ∘ e) ↔ IsLimitedBroadcast k f :=
  ⟨fun h w ↦ by simpa using h (e.symm w), fun h v ↦ h (e v)⟩

/-- Vertex `v` **hears** vertex `u` under broadcast `f` in `G` if `0 < f u` and
`G.edist u v ≤ f u`. -/
@[expose] def BroadcastHears (G : SimpleGraph V) (f : V → ℕ) (u v : V) : Prop :=
  0 < f u ∧ G.edist u v ≤ f u

lemma broadcastHears_def (G : SimpleGraph V) (f : V → ℕ) (u v : V) :
    G.BroadcastHears f u v = (0 < f u ∧ G.edist u v ≤ f u) := rfl

@[grind =] lemma broadcastHears_iff {G : SimpleGraph V} {f : V → ℕ} {u v : V} :
    G.BroadcastHears f u v ↔ 0 < f u ∧ G.edist u v ≤ f u := Iff.rfl

@[simp] lemma broadcastHears_self_iff (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    G.BroadcastHears f u u ↔ 0 < f u := by simp [broadcastHears_iff]

@[simp] lemma not_broadcastHears_zero (G : SimpleGraph V) (u v : V) :
    ¬ G.BroadcastHears (fun _ ↦ 0) u v := by simp [broadcastHears_iff]

lemma BroadcastHears.pos {G : SimpleGraph V} {f : V → ℕ} {u v : V}
    (h : G.BroadcastHears f u v) : 0 < f u := h.1

lemma BroadcastHears.edist_le {G : SimpleGraph V} {f : V → ℕ} {u v : V}
    (h : G.BroadcastHears f u v) : G.edist u v ≤ f u := h.2

lemma BroadcastHears.mono_broadcast {G : SimpleGraph V} {f g : V → ℕ} {u v : V}
    (h : G.BroadcastHears f u v) (hfg : f u ≤ g u) : G.BroadcastHears g u v :=
  ⟨h.1.trans_le hfg, h.2.trans (Nat.cast_le.mpr hfg)⟩

lemma BroadcastHears.of_le {G H : SimpleGraph V} {f : V → ℕ} {u v : V}
    (h : G.BroadcastHears f u v) (hGH : G ≤ H) : H.BroadcastHears f u v :=
  ⟨h.1, (edist_anti hGH).trans h.2⟩

/-- Graph isomorphisms preserve and reflect `BroadcastHears` under precomposition. -/
theorem Iso.broadcastHears_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (f : W → ℕ) (u v : V) :
    G.BroadcastHears (f ∘ e) u v ↔ H.BroadcastHears f (e u) (e v) := by
  simp [broadcastHears_iff, e.edist_eq]

/-- A broadcast `f` **dominates** a vertex set `S` in `G` if every `v ∈ S` hears some `u : V`. -/
@[expose] def BroadcastDominates (G : SimpleGraph V) (f : V → ℕ) (S : Set V) : Prop :=
  ∀ v ∈ S, ∃ u, G.BroadcastHears f u v

lemma broadcastDominates_def (G : SimpleGraph V) (f : V → ℕ) (S : Set V) :
    G.BroadcastDominates f S = ∀ v ∈ S, ∃ u, G.BroadcastHears f u v := rfl

@[grind =] lemma broadcastDominates_iff {G : SimpleGraph V} {f : V → ℕ} {S : Set V} :
    G.BroadcastDominates f S ↔ ∀ v ∈ S, ∃ u, G.BroadcastHears f u v := Iff.rfl

@[simp] lemma broadcastDominates_empty (G : SimpleGraph V) (f : V → ℕ) :
    G.BroadcastDominates f ∅ := by simp [broadcastDominates_iff]

lemma BroadcastDominates.anti_set {G : SimpleGraph V} {f : V → ℕ} {S T : Set V}
    (h : G.BroadcastDominates f T) (hST : S ⊆ T) : G.BroadcastDominates f S :=
  fun v hv ↦ h v (hST hv)

lemma BroadcastDominates.mono_broadcast {G : SimpleGraph V} {f g : V → ℕ} {S : Set V}
    (h : G.BroadcastDominates f S) (hfg : ∀ u, f u ≤ g u) : G.BroadcastDominates g S :=
  fun v hv ↦ let ⟨u, hu⟩ := h v hv; ⟨u, hu.mono_broadcast (hfg u)⟩

lemma BroadcastDominates.of_le {G H : SimpleGraph V} {f : V → ℕ} {S : Set V}
    (h : G.BroadcastDominates f S) (hGH : G ≤ H) : H.BroadcastDominates f S :=
  fun v hv ↦ let ⟨u, hu⟩ := h v hv; ⟨u, hu.of_le hGH⟩

/-- A broadcast `f` is a **dominating broadcast** on `G` if it dominates `Set.univ`. -/
@[expose] def IsDominatingBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  G.BroadcastDominates f Set.univ

lemma isDominatingBroadcast_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsDominatingBroadcast f = G.BroadcastDominates f Set.univ := rfl

@[grind =] lemma isDominatingBroadcast_iff {G : SimpleGraph V} {f : V → ℕ} :
    G.IsDominatingBroadcast f ↔ ∀ v : V, ∃ u : V, G.BroadcastHears f u v := by
  simp [isDominatingBroadcast_def, broadcastDominates_iff]

@[simp] lemma broadcastDominates_univ_iff (G : SimpleGraph V) (f : V → ℕ) :
    G.BroadcastDominates f Set.univ ↔ G.IsDominatingBroadcast f := Iff.rfl

@[simp] lemma isDominatingBroadcast_zero_iff (G : SimpleGraph V) :
    G.IsDominatingBroadcast (fun _ ↦ 0) ↔ IsEmpty V := by
  rw [isDominatingBroadcast_iff, isEmpty_iff]
  exact ⟨fun h v ↦ let ⟨u, hu⟩ := h v; (G.not_broadcastHears_zero u v hu).elim,
    fun h v ↦ (h v).elim⟩

@[simp] lemma isDominatingBroadcast_const_one (G : SimpleGraph V) :
    G.IsDominatingBroadcast (fun _ ↦ 1) := isDominatingBroadcast_iff.mpr fun v ↦ ⟨v, by simp⟩

lemma IsDominatingBroadcast.mono_broadcast {G : SimpleGraph V} {f g : V → ℕ}
    (h : G.IsDominatingBroadcast f) (hfg : ∀ u, f u ≤ g u) : G.IsDominatingBroadcast g :=
  BroadcastDominates.mono_broadcast h hfg

lemma IsDominatingBroadcast.of_le {G H : SimpleGraph V} {f : V → ℕ}
    (h : G.IsDominatingBroadcast f) (hGH : G ≤ H) : H.IsDominatingBroadcast f :=
  BroadcastDominates.of_le h hGH

/-- Graph isomorphisms preserve and reflect `IsDominatingBroadcast` under precomposition. -/
theorem Iso.isDominatingBroadcast_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : W → ℕ) :
    G.IsDominatingBroadcast (f ∘ e) ↔ H.IsDominatingBroadcast f := by
  simp only [isDominatingBroadcast_iff]
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h (e.symm w)
    exact ⟨e u, by simpa using (e.broadcastHears_comp_iff f u (e.symm w)).mp hu⟩
  · obtain ⟨w, hw⟩ := h (e v)
    exact ⟨e.symm w, (e.broadcastHears_comp_iff f (e.symm w) v).mpr (by simpa using hw)⟩

/-- A broadcast `f` is a **`k`-limited dominating broadcast** on `G` if it is both `k`-limited
and dominating on `G`. -/
@[expose] def IsLimitedDominatingBroadcast (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  IsLimitedBroadcast k f ∧ G.IsDominatingBroadcast f

lemma isLimitedDominatingBroadcast_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    G.IsLimitedDominatingBroadcast k f = (IsLimitedBroadcast k f ∧ G.IsDominatingBroadcast f) := rfl

@[grind =] lemma isLimitedDominatingBroadcast_iff {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    G.IsLimitedDominatingBroadcast k f ↔ IsLimitedBroadcast k f ∧ G.IsDominatingBroadcast f :=
  Iff.rfl

lemma IsLimitedDominatingBroadcast.isLimitedBroadcast {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (h : G.IsLimitedDominatingBroadcast k f) : IsLimitedBroadcast k f := h.1

lemma IsLimitedDominatingBroadcast.isDominatingBroadcast {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (h : G.IsLimitedDominatingBroadcast k f) : G.IsDominatingBroadcast f := h.2

lemma isLimitedDominatingBroadcast_const_one (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.IsLimitedDominatingBroadcast k (fun _ ↦ 1) := ⟨fun _ ↦ hk, G.isDominatingBroadcast_const_one⟩

lemma IsLimitedDominatingBroadcast.of_le {G H : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (h : G.IsLimitedDominatingBroadcast k f) (hGH : G ≤ H) :
    H.IsLimitedDominatingBroadcast k f := ⟨h.1, h.2.of_le hGH⟩

lemma IsLimitedDominatingBroadcast.mono_k {G : SimpleGraph V} {k₁ k₂ : ℕ} {f : V → ℕ}
    (h : G.IsLimitedDominatingBroadcast k₁ f) (hk : k₁ ≤ k₂) :
    G.IsLimitedDominatingBroadcast k₂ f := ⟨h.1.mono_k hk, h.2⟩

/-- Graph isomorphisms preserve and reflect `IsLimitedDominatingBroadcast` under precomposition. -/
theorem Iso.isLimitedDominatingBroadcast_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (f : W → ℕ) :
    G.IsLimitedDominatingBroadcast k (f ∘ e) ↔ H.IsLimitedDominatingBroadcast k f :=
  and_congr (isLimitedBroadcast_comp_equiv_iff e.toEquiv k f) (e.isDominatingBroadcast_comp_iff f)

/-- The **broadcast range** of `f` in `G`: the set of all vertices hearing `f` from some vertex. -/
def broadcastRange (G : SimpleGraph V) (f : V → ℕ) : Set V := {v | ∃ u, G.BroadcastHears f u v}

lemma broadcastRange_def (G : SimpleGraph V) (f : V → ℕ) :
    G.broadcastRange f = {v | ∃ u, G.BroadcastHears f u v} := Eq.symm rfl

@[simp, grind =] lemma mem_broadcastRange (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    v ∈ G.broadcastRange f ↔ ∃ u, G.BroadcastHears f u v := Iff.rfl

@[simp] lemma broadcastRange_zero (G : SimpleGraph V) : G.broadcastRange (fun _ ↦ 0) = ∅ := by
  ext; simp

/-- `f` dominates `S` in `G` iff `S ⊆ G.broadcastRange f`. -/
theorem broadcastDominates_iff_subset_broadcastRange (G : SimpleGraph V) (f : V → ℕ)
    (S : Set V) : G.BroadcastDominates f S ↔ S ⊆ G.broadcastRange f := Iff.rfl

/-- `f` is a dominating broadcast on `G` iff `G.broadcastRange f = Set.univ`. -/
theorem isDominatingBroadcast_iff_broadcastRange_eq_univ (G : SimpleGraph V) (f : V → ℕ) :
    G.IsDominatingBroadcast f ↔ G.broadcastRange f = Set.univ := by
  rw [isDominatingBroadcast_def, broadcastDominates_iff_subset_broadcastRange, Set.univ_subset_iff]

lemma broadcastRange_mono_broadcast {G : SimpleGraph V} {f g : V → ℕ} (hfg : ∀ u, f u ≤ g u) :
    G.broadcastRange f ⊆ G.broadcastRange g := fun _ ⟨u, hu⟩ ↦ ⟨u, hu.mono_broadcast (hfg u)⟩

lemma broadcastRange_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (f : V → ℕ) :
    G.broadcastRange f ⊆ H.broadcastRange f := fun _ ⟨u, hu⟩ ↦ ⟨u, hu.of_le hGH⟩

end CoreDefs

section CostAndDomNums
variable {V W : Type*} [Fintype V]

/-- The **cost** $\sum_{v \in V} f(v)$ of a broadcast `f` on a finite vertex type `V`. -/
@[expose] def broadcastCost (f : V → ℕ) : ℕ := ∑ v : V, f v

lemma broadcastCost_def (f : V → ℕ) : broadcastCost f = ∑ v : V, f v := rfl

@[simp, grind =] lemma broadcastCost_zero : broadcastCost (fun _ : V ↦ 0) = 0 := by
  simp [broadcastCost]

@[simp] lemma broadcastCost_const (c : ℕ) :
    broadcastCost (fun _ : V ↦ c) = Fintype.card V * c := by simp [broadcastCost]

lemma broadcastCost_add (f g : V → ℕ) :
    broadcastCost (fun v ↦ f v + g v) = broadcastCost f + broadcastCost g := Finset.sum_add_distrib

lemma broadcastCost_mono {f g : V → ℕ} (h : ∀ v, f v ≤ g v) :
    broadcastCost f ≤ broadcastCost g := Finset.sum_le_sum fun v _ ↦ h v

lemma broadcastCost_comp_equiv [Fintype W] (e : V ≃ W) (f : W → ℕ) :
    broadcastCost (f ∘ e) = broadcastCost f := Fintype.sum_equiv e (f ∘ e) f fun _ ↦ rfl

/-- The extended-natural **`k`-limited broadcast domination number** $\gamma_{b,k}^\infty(G) \in
\mathbb{N}_\infty$ of `G` (equal to `⊤` when `k = 0` and `Nonempty V`). -/
noncomputable def limitedBroadcastDomNumENat (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  ⨅ (f : V → ℕ) (_ : G.IsLimitedDominatingBroadcast k f), (broadcastCost f : ℕ∞)

lemma limitedBroadcastDomNumENat_def (G : SimpleGraph V) (k : ℕ) :
    G.limitedBroadcastDomNumENat k =
      ⨅ (f : V → ℕ) (_ : G.IsLimitedDominatingBroadcast k f), (broadcastCost f : ℕ∞) := Eq.symm rfl

/-- The **`k`-limited broadcast domination number** $\gamma_{b,k}(G) \in \mathbb{N}$ of `G`. -/
noncomputable def limitedBroadcastDomNum (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {c | ∃ f, G.IsLimitedDominatingBroadcast k f ∧ broadcastCost f = c}

lemma limitedBroadcastDomNum_def (G : SimpleGraph V) (k : ℕ) :
    G.limitedBroadcastDomNum k =
      sInf {c | ∃ f, G.IsLimitedDominatingBroadcast k f ∧ broadcastCost f = c} := Eq.symm rfl

/-- The unrestricted **broadcast domination number** $\gamma_b(G) \in \mathbb{N}$ of `G`. -/
noncomputable def broadcastDomNum (G : SimpleGraph V) : ℕ :=
  sInf {c | ∃ f, G.IsDominatingBroadcast f ∧ broadcastCost f = c}

lemma broadcastDomNum_def (G : SimpleGraph V) :
    G.broadcastDomNum = sInf {c | ∃ f, G.IsDominatingBroadcast f ∧ broadcastCost f = c} :=
  Eq.symm rfl

lemma limitedBroadcastDomNumENat_le_of_isLimitedDominatingBroadcast {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : G.IsLimitedDominatingBroadcast k f) :
    G.limitedBroadcastDomNumENat k ≤ broadcastCost f := iInf₂_le f hf

lemma le_limitedBroadcastDomNumENat_iff {G : SimpleGraph V} {k : ℕ} {c : ℕ∞} :
    c ≤ G.limitedBroadcastDomNumENat k ↔
      ∀ f : V → ℕ, G.IsLimitedDominatingBroadcast k f → c ≤ broadcastCost f := le_iInf₂_iff

/-- Every `k`-limited dominating broadcast bounds `limitedBroadcastDomNum` from above. -/
theorem limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : G.IsLimitedDominatingBroadcast k f) :
    G.limitedBroadcastDomNum k ≤ broadcastCost f := Nat.sInf_le ⟨f, hf, rfl⟩

/-- When `1 ≤ k`, `G` admits a `k`-limited dominating broadcast achieving
`G.limitedBroadcastDomNum k`. -/
theorem exists_isLimitedDominatingBroadcast_cost_eq (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : V → ℕ, G.IsLimitedDominatingBroadcast k f ∧
      broadcastCost f = G.limitedBroadcastDomNum k :=
  Nat.sInf_mem (s := {c | ∃ f, G.IsLimitedDominatingBroadcast k f ∧ broadcastCost f = c})
    ⟨Fintype.card V * 1, fun _ ↦ 1, G.isLimitedDominatingBroadcast_const_one hk,
      broadcastCost_const 1⟩

/-- When `1 ≤ k`, `limitedBroadcastDomNumENat` is finite. -/
theorem limitedBroadcastDomNumENat_ne_top_of_one_le (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.limitedBroadcastDomNumENat k ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (G.limitedBroadcastDomNumENat_le_of_isLimitedDominatingBroadcast
      (G.isLimitedDominatingBroadcast_const_one hk))

/-- When `1 ≤ k`, `(G.limitedBroadcastDomNum k : ℕ∞) = G.limitedBroadcastDomNumENat k`. -/
theorem coe_limitedBroadcastDomNum_of_one_le (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (G.limitedBroadcastDomNum k : ℕ∞) = G.limitedBroadcastDomNumENat k := by
  refine le_antisymm (le_limitedBroadcastDomNumENat_iff.mpr fun _ hf ↦
    Nat.cast_le.mpr (G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast hf)) ?_
  obtain ⟨f, hf, hcost⟩ := G.exists_isLimitedDominatingBroadcast_cost_eq hk
  exact hcost ▸ G.limitedBroadcastDomNumENat_le_of_isLimitedDominatingBroadcast hf

@[simp] lemma limitedBroadcastDomNumENat_zero_of_nonempty [Nonempty V] (G : SimpleGraph V) :
    G.limitedBroadcastDomNumENat 0 = ⊤ := by
  rw [eq_top_iff, le_limitedBroadcastDomNumENat_iff]
  intro f hf
  have hf0 : f = fun _ ↦ 0 := funext (isLimitedBroadcast_zero_iff.mp hf.1)
  exact absurd ((isDominatingBroadcast_zero_iff G).mp (hf0 ▸ hf.2)) (not_isEmpty_of_nonempty V)

@[simp] lemma limitedBroadcastDomNumENat_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.limitedBroadcastDomNumENat k = 0 := by
  refine le_antisymm ?_ zero_le
  simpa using G.limitedBroadcastDomNumENat_le_of_isLimitedDominatingBroadcast
    ⟨isLimitedBroadcast_zero_fn k, (isDominatingBroadcast_zero_iff G).mpr ‹_›⟩

/-- `G.limitedBroadcastDomNum k` agrees with `(G.limitedBroadcastDomNumENat k).toNat`. -/
theorem limitedBroadcastDomNum_eq_toNat (G : SimpleGraph V) (k : ℕ) :
    G.limitedBroadcastDomNum k = (G.limitedBroadcastDomNumENat k).toNat := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases isEmpty_or_nonempty V with hE | _
    · have hdom : G.IsLimitedDominatingBroadcast 0 (fun _ ↦ 0) :=
        ⟨isLimitedBroadcast_zero_fn 0, (isDominatingBroadcast_zero_iff G).mpr hE⟩
      simp [Nat.eq_zero_of_le_zero
        ((G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast hdom).trans_eq
          broadcastCost_zero)]
    · have hemp : {c | ∃ f, G.IsLimitedDominatingBroadcast 0 f ∧ broadcastCost f = c} = ∅ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro f hf _
        have hf0 : f = fun _ ↦ 0 := funext (isLimitedBroadcast_zero_iff.mp hf.1)
        exact not_isEmpty_of_nonempty V ((isDominatingBroadcast_zero_iff G).mp (hf0 ▸ hf.2))
      rw [limitedBroadcastDomNum_def, hemp, Nat.sInf_empty,
        G.limitedBroadcastDomNumENat_zero_of_nonempty, ENat.toNat_top]
  · rw [← G.coe_limitedBroadcastDomNum_of_one_le hk, ENat.toNat_natCast]

/-- Universal lower-bound characterization of `limitedBroadcastDomNum` for `1 ≤ k`. -/
theorem le_limitedBroadcastDomNum_iff {G : SimpleGraph V} {k c : ℕ} (hk : 1 ≤ k) :
    c ≤ G.limitedBroadcastDomNum k ↔
      ∀ f : V → ℕ, G.IsLimitedDominatingBroadcast k f → c ≤ broadcastCost f := by
  refine ⟨fun hc _ hf ↦ hc.trans (G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast hf),
    fun h ↦ ?_⟩
  obtain ⟨f, hf, hcost⟩ := G.exists_isLimitedDominatingBroadcast_cost_eq hk; exact hcost ▸ h f hf

/-- For `1 ≤ k`, `G.limitedBroadcastDomNum k ≤ Fintype.card V`. -/
theorem limitedBroadcastDomNum_le_card (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.limitedBroadcastDomNum k ≤ Fintype.card V := by
  simpa using G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
    (G.isLimitedDominatingBroadcast_const_one hk)

@[simp] lemma limitedBroadcastDomNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.limitedBroadcastDomNum k = 0 := by
  rw [limitedBroadcastDomNum_eq_toNat, G.limitedBroadcastDomNumENat_of_isEmpty, ENat.toNat_zero]

/-- On a nonempty finite graph with `1 ≤ k`, `1 ≤ G.limitedBroadcastDomNum k`. -/
theorem one_le_limitedBroadcastDomNum_of_nonempty [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : 1 ≤ G.limitedBroadcastDomNum k := by
  rw [le_limitedBroadcastDomNum_iff hk]
  intro f hf
  obtain ⟨u, hu⟩ := isDominatingBroadcast_iff.mp hf.2 ‹Nonempty V›.some
  exact Nat.succ_le_of_lt (hu.pos.trans_le
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)))

/-- For `1 ≤ k`, `G.limitedBroadcastDomNum k = 0` iff `IsEmpty V`. -/
@[grind =] theorem limitedBroadcastDomNum_eq_zero_iff (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.limitedBroadcastDomNum k = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ ?_, fun _ ↦ G.limitedBroadcastDomNum_of_isEmpty k⟩
  have := G.one_le_limitedBroadcastDomNum_of_nonempty hk; omega

lemma limitedBroadcastDomNumENat_anti {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    H.limitedBroadcastDomNumENat k ≤ G.limitedBroadcastDomNumENat k :=
  le_limitedBroadcastDomNumENat_iff.mpr fun _ hf ↦
    H.limitedBroadcastDomNumENat_le_of_isLimitedDominatingBroadcast (hf.of_le hGH)

lemma limitedBroadcastDomNumENat_anti_k (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.limitedBroadcastDomNumENat k₂ ≤ G.limitedBroadcastDomNumENat k₁ :=
  le_limitedBroadcastDomNumENat_iff.mpr fun _ hf ↦
    G.limitedBroadcastDomNumENat_le_of_isLimitedDominatingBroadcast (hf.mono_k hk)

/-- Spanning supergraphs do not increase `limitedBroadcastDomNum`. -/
theorem limitedBroadcastDomNum_anti {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    H.limitedBroadcastDomNum k ≤ G.limitedBroadcastDomNum k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases isEmpty_or_nonempty V <;> simp [limitedBroadcastDomNum_eq_toNat]
  · obtain ⟨f, hf, hcost⟩ := G.exists_isLimitedDominatingBroadcast_cost_eq hk
    exact hcost ▸ H.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast (hf.of_le hGH)

/-- For `1 ≤ k₁ ≤ k₂`, `G.limitedBroadcastDomNum k₂ ≤ G.limitedBroadcastDomNum k₁`. -/
theorem limitedBroadcastDomNum_anti_k (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk : k₁ ≤ k₂) : G.limitedBroadcastDomNum k₂ ≤ G.limitedBroadcastDomNum k₁ := by
  obtain ⟨f, hf, hcost⟩ := G.exists_isLimitedDominatingBroadcast_cost_eq hk₁
  exact hcost ▸ G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast (hf.mono_k hk)

/-- Graph isomorphisms preserve `limitedBroadcastDomNumENat`. -/
theorem Iso.limitedBroadcastDomNumENat_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    G.limitedBroadcastDomNumENat k = H.limitedBroadcastDomNumENat k := by
  refine le_antisymm (le_limitedBroadcastDomNumENat_iff.mpr fun f hf ↦ ?_)
    (le_limitedBroadcastDomNumENat_iff.mpr fun g hg ↦ ?_)
  · rw [← broadcastCost_comp_equiv e.toEquiv f]
    exact G.limitedBroadcastDomNumENat_le_of_isLimitedDominatingBroadcast
      ((e.isLimitedDominatingBroadcast_comp_iff k f).mpr hf)
  · rw [← broadcastCost_comp_equiv e.symm.toEquiv g]
    exact H.limitedBroadcastDomNumENat_le_of_isLimitedDominatingBroadcast
      ((e.symm.isLimitedDominatingBroadcast_comp_iff k g).mpr hg)

/-- Graph isomorphisms preserve `limitedBroadcastDomNum`. -/
theorem Iso.limitedBroadcastDomNum_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    G.limitedBroadcastDomNum k = H.limitedBroadcastDomNum k := by
  rw [limitedBroadcastDomNum_eq_toNat, limitedBroadcastDomNum_eq_toNat,
    e.limitedBroadcastDomNumENat_eq k]

/-- For `k = 1`, `G.limitedBroadcastDomNum 1 = G.dominationNumber`. -/
@[simp] theorem limitedBroadcastDomNum_one_eq_dominationNumber (G : SimpleGraph V) :
    G.limitedBroadcastDomNum 1 = G.dominationNumber := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    let f : V → ℕ := fun v ↦ if v ∈ S then 1 else 0
    have hlim : IsLimitedBroadcast 1 f := fun v ↦ by dsimp [f]; split_ifs <;> omega
    have hdom : G.IsDominatingBroadcast f := isDominatingBroadcast_iff.mpr fun v ↦ by
      by_cases hv : v ∈ S
      · exact ⟨v, by simp [f, hv]⟩
      · obtain ⟨u, huS, hadj⟩ :=
          (isDominatingSet_iff.mp hS v).resolve_left (Finset.mem_coe.not.mpr hv)
        have hu1 : f u = 1 := by simp [f, Finset.mem_coe.mp huS]
        exact ⟨u, by omega,
          by rw [hu1, Nat.cast_one, edist_le_one_iff_adj_or_eq]; exact Or.inl hadj.symm⟩
    exact (G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast ⟨hlim, hdom⟩).trans_eq
      ((by simp [broadcastCost, f] : broadcastCost f = S.card).trans hcard)
  · obtain ⟨f, hf, hcost⟩ := G.exists_isLimitedDominatingBroadcast_cost_eq (le_refl 1)
    let S : Finset V := Finset.univ.filter fun u ↦ 0 < f u
    have hf_val : ∀ u, f u = if u ∈ S then 1 else 0 := fun u ↦ by
      have := hf.1 u; by_cases hu : 0 < f u <;> simp [S, hu] <;> omega
    have hS_dom : G.IsDominatingSet (S : Set V) := by
      refine isDominatingSet_iff.mpr fun v ↦ or_iff_not_imp_left.mpr fun hv ↦ ?_
      have hv0 : ¬ 0 < f v := by simpa [S] using hv
      obtain ⟨u, hu_pos, hu_dist⟩ := isDominatingBroadcast_iff.mp hf.2 v
      rcases edist_le_one_iff_adj_or_eq.mp (hu_dist.trans (Nat.cast_le.mpr (hf.1 u))) with
        hadj | heq
      · exact ⟨u, by simp [S, hu_pos], hadj.symm⟩
      · exact absurd heq (fun h ↦ hv0 (h ▸ hu_pos))
    have hcard : S.card = broadcastCost f := by
      rw [broadcastCost_def, Finset.sum_congr rfl fun u _ ↦ hf_val u]; simp
    exact (G.dominationNumber_le_of_isDominatingSet hS_dom).trans_eq (hcard.trans hcost)

/-- For `1 ≤ k`, `G.limitedBroadcastDomNum k ≤ G.dominationNumber`. -/
theorem limitedBroadcastDomNum_le_dominationNumber (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.limitedBroadcastDomNum k ≤ G.dominationNumber :=
  (G.limitedBroadcastDomNum_anti_k (le_refl 1) hk).trans_eq
    G.limitedBroadcastDomNum_one_eq_dominationNumber

/-- For `1 ≤ k`, `G.limitedBroadcastDomNum k = 1` iff `G.dominationNumber = 1`. -/
theorem limitedBroadcastDomNum_eq_one_iff (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.limitedBroadcastDomNum k = 1 ↔ G.dominationNumber = 1 := by
  refine ⟨fun h1 ↦ ?_, fun hdom ↦ ?_⟩
  · obtain ⟨f, hf, hcost⟩ := G.exists_isLimitedDominatingBroadcast_cost_eq hk
    rw [h1] at hcost
    have hlim1 : IsLimitedBroadcast 1 f := fun v ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans_eq hcost
    have hle : G.dominationNumber ≤ 1 := by
      rw [← G.limitedBroadcastDomNum_one_eq_dominationNumber]
      exact (G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast ⟨hlim1, hf.2⟩).trans_eq
        hcost
    have : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
      have := G.limitedBroadcastDomNum_of_isEmpty k; omega
    exact le_antisymm hle G.one_le_dominationNumber_of_nonempty
  · have : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by have := G.dominationNumber_of_isEmpty; omega
    exact le_antisymm ((G.limitedBroadcastDomNum_le_dominationNumber hk).trans_eq hdom)
      (G.one_le_limitedBroadcastDomNum_of_nonempty hk)

/-- Every finite graph admits a dominating broadcast achieving `G.broadcastDomNum`. -/
theorem exists_isDominatingBroadcast_cost_eq (G : SimpleGraph V) :
    ∃ f : V → ℕ, G.IsDominatingBroadcast f ∧ broadcastCost f = G.broadcastDomNum :=
  Nat.sInf_mem (s := {c | ∃ f, G.IsDominatingBroadcast f ∧ broadcastCost f = c})
    ⟨Fintype.card V * 1, fun _ ↦ 1, G.isDominatingBroadcast_const_one, broadcastCost_const 1⟩

/-- Every dominating broadcast bounds `G.broadcastDomNum` from above. -/
theorem broadcastDomNum_le_of_isDominatingBroadcast {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsDominatingBroadcast f) : G.broadcastDomNum ≤ broadcastCost f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- Universal lower-bound characterization of `G.broadcastDomNum`. -/
theorem le_broadcastDomNum_iff {G : SimpleGraph V} {c : ℕ} :
    c ≤ G.broadcastDomNum ↔ ∀ f : V → ℕ, G.IsDominatingBroadcast f → c ≤ broadcastCost f := by
  refine ⟨fun hc _ hf ↦ hc.trans (G.broadcastDomNum_le_of_isDominatingBroadcast hf), fun h ↦ ?_⟩
  obtain ⟨f, hf, hcost⟩ := G.exists_isDominatingBroadcast_cost_eq; exact hcost ▸ h f hf

/-- For `1 ≤ k`, `G.broadcastDomNum ≤ G.limitedBroadcastDomNum k`. -/
theorem broadcastDomNum_le_limitedBroadcastDomNum (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.broadcastDomNum ≤ G.limitedBroadcastDomNum k := by
  obtain ⟨f, hf, hcost⟩ := G.exists_isLimitedDominatingBroadcast_cost_eq hk
  exact hcost ▸ G.broadcastDomNum_le_of_isDominatingBroadcast hf.2

/-- `G.broadcastDomNum ≤ G.dominationNumber`. -/
theorem broadcastDomNum_le_dominationNumber (G : SimpleGraph V) :
    G.broadcastDomNum ≤ G.dominationNumber :=
  (G.broadcastDomNum_le_limitedBroadcastDomNum (le_refl 1)).trans_eq
    G.limitedBroadcastDomNum_one_eq_dominationNumber

/-- Spanning supergraphs do not increase `broadcastDomNum`. -/
theorem broadcastDomNum_anti {G H : SimpleGraph V} (hGH : G ≤ H) :
    H.broadcastDomNum ≤ G.broadcastDomNum := by
  obtain ⟨f, hf, hcost⟩ := G.exists_isDominatingBroadcast_cost_eq
  exact hcost ▸ H.broadcastDomNum_le_of_isDominatingBroadcast (hf.of_le hGH)

/-- Graph isomorphisms preserve `broadcastDomNum`. -/
theorem Iso.broadcastDomNum_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.broadcastDomNum = H.broadcastDomNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf, hcost⟩ := H.exists_isDominatingBroadcast_cost_eq
    rw [← hcost, ← broadcastCost_comp_equiv e.toEquiv f]
    exact G.broadcastDomNum_le_of_isDominatingBroadcast
      ((e.isDominatingBroadcast_comp_iff f).mpr hf)
  · obtain ⟨g, hg, hcost⟩ := G.exists_isDominatingBroadcast_cost_eq
    rw [← hcost, ← broadcastCost_comp_equiv e.symm.toEquiv g]
    exact H.broadcastDomNum_le_of_isDominatingBroadcast
      ((e.symm.isDominatingBroadcast_comp_iff g).mpr hg)

@[simp] lemma broadcastDomNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.broadcastDomNum = 0 :=
  Nat.eq_zero_of_le_zero ((G.broadcastDomNum_le_of_isDominatingBroadcast
    ((isDominatingBroadcast_zero_iff G).mpr ‹_›)).trans_eq broadcastCost_zero)

private lemma broadcastDomNum_eq_limited_of_bound {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hbound : ∀ u v : V, G.edist u v ≠ ⊤ → G.edist u v ≤ k) :
    G.broadcastDomNum = G.limitedBroadcastDomNum k := by
  refine le_antisymm (G.broadcastDomNum_le_limitedBroadcastDomNum hk) ?_
  obtain ⟨f, hf, hcost⟩ := G.exists_isDominatingBroadcast_cost_eq
  let f' : V → ℕ := fun u ↦ min (f u) k
  have hdom : G.IsDominatingBroadcast f' := isDominatingBroadcast_iff.mpr fun v ↦ by
    obtain ⟨u, hu_pos, hu_dist⟩ := isDominatingBroadcast_iff.mp hf v
    refine ⟨u, lt_min hu_pos hk, ?_⟩
    rcases le_total (f u) k with hle | hle
    · simpa [f', min_eq_left hle] using hu_dist
    · simpa [f', min_eq_right hle] using
        hbound u v (ne_top_of_le_ne_top (ENat.natCast_ne_top (f u)) hu_dist)
  exact (G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
    ⟨fun _ ↦ min_le_right _ _, hdom⟩).trans
      ((broadcastCost_mono fun _ ↦ min_le_left _ _).trans_eq hcost)

/-- Whenever `G.ediam ≤ k` and `1 ≤ k`, `G.broadcastDomNum = G.limitedBroadcastDomNum k`. -/
theorem broadcastDomNum_eq_limitedBroadcastDomNum_of_ediam_le (G : SimpleGraph V) {k : ℕ}
    (hdiam : G.ediam ≤ k) (hk : 1 ≤ k) :
    G.broadcastDomNum = G.limitedBroadcastDomNum k :=
  broadcastDomNum_eq_limited_of_bound hk fun _ _ _ ↦ edist_le_ediam.trans hdiam

private lemma edist_le_card_of_ne_top {G : SimpleGraph V} {u v : V} (h : G.edist u v ≠ ⊤) :
    G.edist u v ≤ Fintype.card V := by
  classical
  obtain ⟨w, _⟩ := exists_walk_of_edist_ne_top h
  obtain ⟨p, hp⟩ := w.toPath
  have hsup : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
  have hlen : p.length < Fintype.card V := by rw [Walk.length_support] at hsup; omega
  exact (edist_le p).trans (Nat.cast_le.mpr hlen.le)

/-- Unconditionally on any finite graph `G` (both when `1 ≤ Fintype.card V` and when `IsEmpty V`,
connected or disconnected), `G.broadcastDomNum = G.limitedBroadcastDomNum (Fintype.card V)`. -/
theorem broadcastDomNum_eq_limitedBroadcastDomNum_card (G : SimpleGraph V) :
    G.broadcastDomNum = G.limitedBroadcastDomNum (Fintype.card V) := by
  rcases isEmpty_or_nonempty V
  · simp
  · exact broadcastDomNum_eq_limited_of_bound Fintype.card_pos fun _ _ h ↦ edist_le_card_of_ne_top h

end CostAndDomNums

section BoxProd
variable {V W : Type*}

/-- Spanning subgraph inclusions in each factor induce a spanning subgraph inclusion on `G □ H`. -/
theorem boxProd_mono {G₁ G₂ : SimpleGraph V} {H₁ H₂ : SimpleGraph W}
    (hG : G₁ ≤ G₂) (hH : H₁ ≤ H₂) : G₁ □ H₁ ≤ G₂ □ H₂ := by
  rintro x y (⟨hadj, h2⟩ | ⟨hadj, h1⟩)
  · exact Or.inl ⟨hG hadj, h2⟩
  · exact Or.inr ⟨hH hadj, h1⟩

/-- Commutativity of `limitedBroadcastDomNum` under `boxProd`. -/
theorem limitedBroadcastDomNum_boxProd_comm [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    (G □ H).limitedBroadcastDomNum k = (H □ G).limitedBroadcastDomNum k :=
  (boxProdComm G H).limitedBroadcastDomNum_eq k

/-- Left-factor spanning-subgraph antitonicity of `limitedBroadcastDomNum` on `G □ H`. -/
theorem limitedBroadcastDomNum_boxProd_anti_left [Fintype V] [Fintype W]
    {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (H : SimpleGraph W) (k : ℕ) :
    (G₂ □ H).limitedBroadcastDomNum k ≤ (G₁ □ H).limitedBroadcastDomNum k :=
  limitedBroadcastDomNum_anti (boxProd_mono hG le_rfl) k

/-- Right-factor spanning-subgraph antitonicity of `limitedBroadcastDomNum` on `G □ H`. -/
theorem limitedBroadcastDomNum_boxProd_anti_right [Fintype V] [Fintype W]
    (G : SimpleGraph V) {H₁ H₂ : SimpleGraph W} (hH : H₁ ≤ H₂) (k : ℕ) :
    (G □ H₂).limitedBroadcastDomNum k ≤ (G □ H₁).limitedBroadcastDomNum k :=
  limitedBroadcastDomNum_anti (boxProd_mono le_rfl hH) k

/-- Commutativity of `broadcastDomNum` under `boxProd`. -/
theorem broadcastDomNum_boxProd_comm [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).broadcastDomNum = (H □ G).broadcastDomNum :=
  (boxProdComm G H).broadcastDomNum_eq

/-- Left-factor spanning-subgraph antitonicity of `broadcastDomNum` on `G □ H`. -/
theorem broadcastDomNum_boxProd_anti_left [Fintype V] [Fintype W]
    {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (H : SimpleGraph W) :
    (G₂ □ H).broadcastDomNum ≤ (G₁ □ H).broadcastDomNum :=
  broadcastDomNum_anti (boxProd_mono hG le_rfl)

/-- Right-factor spanning-subgraph antitonicity of `broadcastDomNum` on `G □ H`. -/
theorem broadcastDomNum_boxProd_anti_right [Fintype V] [Fintype W]
    (G : SimpleGraph V) {H₁ H₂ : SimpleGraph W} (hH : H₁ ≤ H₂) :
    (G □ H₂).broadcastDomNum ≤ (G □ H₁).broadcastDomNum :=
  broadcastDomNum_anti (boxProd_mono le_rfl hH)

/-- Closing a left path factor into a cycle does not increase `limitedBroadcastDomNum`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_left [Fintype W]
    (n : ℕ) (H : SimpleGraph W) (k : ℕ) :
    (cycleGraph n □ H).limitedBroadcastDomNum k ≤ (pathGraph n □ H).limitedBroadcastDomNum k :=
  limitedBroadcastDomNum_boxProd_anti_left pathGraph_le_cycleGraph H k

/-- Closing a right path factor into a cycle does not increase `limitedBroadcastDomNum`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_right [Fintype V]
    (G : SimpleGraph V) (n k : ℕ) :
    (G □ cycleGraph n).limitedBroadcastDomNum k ≤ (G □ pathGraph n).limitedBroadcastDomNum k :=
  limitedBroadcastDomNum_boxProd_anti_right G pathGraph_le_cycleGraph k

end BoxProd

/-! ### 2. Broadcast Operations and Induced Sub-Broadcasts -/

section BroadcastOperations
variable {V : Type*}

/-- The **sub-broadcast** of `f` induced by `X`: equals `f` on `X` and `0` outside `X`. -/
noncomputable def broadcastInduce (X : Set V) (f : V → ℕ) : V → ℕ := by
  classical exact fun v ↦ if v ∈ X then f v else 0

lemma broadcastInduce_apply (X : Set V) [DecidablePred (· ∈ X)] (f : V → ℕ) (v : V) :
    broadcastInduce X f v = if v ∈ X then f v else 0 := by classical simp [broadcastInduce]

@[simp, grind =] lemma broadcastInduce_of_mem {X : Set V} (f : V → ℕ) {v : V} (hv : v ∈ X) :
    broadcastInduce X f v = f v := by classical simp [broadcastInduce, hv]

@[simp, grind =] lemma broadcastInduce_of_notMem {X : Set V} (f : V → ℕ) {v : V} (hv : v ∉ X) :
    broadcastInduce X f v = 0 := by classical simp [broadcastInduce, hv]

@[simp] lemma broadcastInduce_le (X : Set V) (f : V → ℕ) (v : V) :
    broadcastInduce X f v ≤ f v := by by_cases hv : v ∈ X <;> simp [hv]

@[simp] lemma broadcastInduce_isLimitedBroadcast {X : Set V} {k : ℕ} {f : V → ℕ}
    (hf : IsLimitedBroadcast k f) : IsLimitedBroadcast k (broadcastInduce X f) :=
  fun v ↦ (broadcastInduce_le X f v).trans (hf v)

lemma broadcastInduce_eq_zero_or_eq (X : Set V) (f : V → ℕ) (v : V) :
    broadcastInduce X f v = 0 ∨ broadcastInduce X f v = f v := by
  by_cases hv : v ∈ X
  · exact Or.inr (broadcastInduce_of_mem f hv)
  · exact Or.inl (broadcastInduce_of_notMem f hv)

/-- Interior domination: if a `k`-limited broadcast `f` dominates `Y` and every vertex outside
`X` has extended distance `> k` to `Y`, then `broadcastInduce X f` dominates `Y`. -/
theorem BroadcastDominates.broadcastInduce_of_edist_gt {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    {X Y : Set V} (hlim : IsLimitedBroadcast k f) (hdom : G.BroadcastDominates f Y)
    (hdist : ∀ u, u ∉ X → ∀ y ∈ Y, (k : ℕ∞) < G.edist u y) :
    G.BroadcastDominates (broadcastInduce X f) Y := by
  intro y hy
  obtain ⟨u, hu_pos, hu_dist⟩ := hdom y hy
  have huX : u ∈ X := by
    by_contra huX
    exact not_lt_of_ge (hu_dist.trans (Nat.cast_le.mpr (hlim u))) (hdist u huX y hy)
  exact ⟨u, by simpa [huX] using hu_pos, by simpa [huX] using hu_dist⟩

/-- The **pointwise join** $f \oplus g$ of two broadcasts: `fun v ↦ max (f v) (g v)`. -/
def broadcastSup (f g : V → ℕ) : V → ℕ := fun v ↦ max (f v) (g v)

lemma broadcastSup_def (f g : V → ℕ) : broadcastSup f g = fun v ↦ max (f v) (g v) := Eq.symm rfl

@[simp, grind =] lemma broadcastSup_apply (f g : V → ℕ) (v : V) :
    broadcastSup f g v = max (f v) (g v) := Eq.symm rfl

lemma broadcastSup_comm (f g : V → ℕ) : broadcastSup f g = broadcastSup g f :=
  funext fun v ↦ max_comm (f v) (g v)

lemma broadcastSup_assoc (f g h : V → ℕ) :
    broadcastSup (broadcastSup f g) h = broadcastSup f (broadcastSup g h) :=
  funext fun v ↦ max_assoc (f v) (g v) (h v)

@[simp] lemma isLimitedBroadcast_broadcastSup_iff {k : ℕ} {f g : V → ℕ} :
    IsLimitedBroadcast k (broadcastSup f g) ↔ IsLimitedBroadcast k f ∧ IsLimitedBroadcast k g :=
  ⟨fun h ↦ ⟨fun v ↦ (le_max_left _ _).trans (h v), fun v ↦ (le_max_right _ _).trans (h v)⟩,
    fun ⟨hf, hg⟩ v ↦ max_le (hf v) (hg v)⟩

/-- The broadcast range of `broadcastSup f g` is the union of the ranges of `f` and `g`. -/
@[simp] theorem broadcastRange_broadcastSup (G : SimpleGraph V) (f g : V → ℕ) :
    G.broadcastRange (broadcastSup f g) = G.broadcastRange f ∪ G.broadcastRange g := by
  ext v; simp only [mem_broadcastRange, Set.mem_union]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases max_choice (f u) (g u) with hmax | hmax
    · exact Or.inl ⟨u, by simpa [broadcastHears_iff, hmax] using hu⟩
    · exact Or.inr ⟨u, by simpa [broadcastHears_iff, hmax] using hu⟩
  · rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨u, hu.mono_broadcast (le_max_left _ _)⟩
    · exact ⟨u, hu.mono_broadcast (le_max_right _ _)⟩

/-- If `f` dominates `S` and `g` dominates `T`, then `broadcastSup f g` dominates `S ∪ T`. -/
theorem BroadcastDominates.broadcastSup_union {G : SimpleGraph V} {f g : V → ℕ} {S T : Set V}
    (hf : G.BroadcastDominates f S) (hg : G.BroadcastDominates g T) :
    G.BroadcastDominates (broadcastSup f g) (S ∪ T) := by
  rw [broadcastDominates_iff_subset_broadcastRange, broadcastRange_broadcastSup]
  exact Set.union_subset_union hf hg

/-- Subadditivity of `broadcastCost` under `broadcastSup`. -/
theorem broadcastCost_broadcastSup_le [Fintype V] (f g : V → ℕ) :
    broadcastCost (broadcastSup f g) ≤ broadcastCost f + broadcastCost g := by
  rw [← broadcastCost_add]
  exact broadcastCost_mono fun _ ↦ max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- The **masked difference** $f \ominus g$ of two broadcasts: `0` where `0 < g v` and `f v`
otherwise. -/
def broadcastMaskSub (f g : V → ℕ) : V → ℕ := fun v ↦ if 0 < g v then 0 else f v

lemma broadcastMaskSub_def (f g : V → ℕ) :
    broadcastMaskSub f g = fun v ↦ if 0 < g v then 0 else f v := Eq.symm rfl

@[simp, grind =] lemma broadcastMaskSub_apply (f g : V → ℕ) (v : V) :
    broadcastMaskSub f g v = if 0 < g v then 0 else f v := Eq.symm rfl

lemma broadcastMaskSub_le (f g : V → ℕ) (v : V) : broadcastMaskSub f g v ≤ f v := by
  simp only [broadcastMaskSub_apply]; split_ifs <;> omega

lemma IsLimitedBroadcast.broadcastMaskSub {k : ℕ} {f : V → ℕ} (hf : IsLimitedBroadcast k f)
    (g : V → ℕ) : IsLimitedBroadcast k (broadcastMaskSub f g) :=
  fun v ↦ (broadcastMaskSub_le f g v).trans (hf v)

lemma add_broadcastMaskSub_of_eq_zero_or_eq {f g : V → ℕ} {v : V}
    (hv : g v = 0 ∨ g v = f v) : g v + broadcastMaskSub f g v = f v := by
  rcases hv with h0 | heq
  · simp [h0]
  · simp only [broadcastMaskSub_apply, heq]; split_ifs <;> omega

/-- Pointwise partition identity
`broadcastInduce X f v + broadcastMaskSub f (broadcastInduce X f) v = f v`. -/
lemma broadcastInduce_add_broadcastMaskSub (X : Set V) (f : V → ℕ) (v : V) :
    broadcastInduce X f v + broadcastMaskSub f (broadcastInduce X f) v = f v :=
  add_broadcastMaskSub_of_eq_zero_or_eq (broadcastInduce_eq_zero_or_eq X f v)

/-- Exact cost partition `broadcastCost g + broadcastCost (broadcastMaskSub f g) = broadcastCost f`
whenever `∀ v, g v = 0 ∨ g v = f v`. -/
theorem broadcastCost_add_broadcastMaskSub_of_eq_zero_or_eq [Fintype V] {f g : V → ℕ}
    (hg : ∀ v, g v = 0 ∨ g v = f v) :
    broadcastCost g + broadcastCost (broadcastMaskSub f g) = broadcastCost f := by
  rw [← broadcastCost_add]
  exact congrArg broadcastCost (funext fun v ↦ add_broadcastMaskSub_of_eq_zero_or_eq (hg v))

/-- Exact cost partition for an induced sub-broadcast and its masked complement. -/
theorem broadcastCost_broadcastInduce_add_broadcastMaskSub [Fintype V] (X : Set V) (f : V → ℕ) :
    broadcastCost (broadcastInduce X f) +
      broadcastCost (broadcastMaskSub f (broadcastInduce X f)) = broadcastCost f :=
  broadcastCost_add_broadcastMaskSub_of_eq_zero_or_eq (broadcastInduce_eq_zero_or_eq X f)

/-- Residual domination under masked difference: if `f` dominates `S` and
`∀ v, g v = 0 ∨ g v = f v`, then `broadcastMaskSub f g` dominates `S \ G.broadcastRange g`. -/
theorem BroadcastDominates.of_broadcastMaskSub_sdiff {G : SimpleGraph V} {f g : V → ℕ} {S : Set V}
    (hf : G.BroadcastDominates f S) (hg : ∀ v, g v = 0 ∨ g v = f v) :
    G.BroadcastDominates (broadcastMaskSub f g) (S \ G.broadcastRange g) := by
  rintro v ⟨hvS, hvR⟩
  obtain ⟨u, hu_pos, hu_dist⟩ := hf v hvS
  have hgu0 : ¬ 0 < g u := fun hpos ↦ (hg u).elim (by omega) fun heq ↦ hvR ⟨u, hpos, heq ▸ hu_dist⟩
  exact ⟨u, by simpa [hgu0] using hu_pos, by simpa [hgu0] using hu_dist⟩

/-- Specialization of `BroadcastDominates.of_broadcastMaskSub_sdiff` to `broadcastInduce X f`. -/
theorem BroadcastDominates.of_broadcastMaskSub_broadcastInduce_sdiff {G : SimpleGraph V}
    {f : V → ℕ} {S : Set V} (X : Set V) (hf : G.BroadcastDominates f S) :
    G.BroadcastDominates (broadcastMaskSub f (broadcastInduce X f))
      (S \ G.broadcastRange (broadcastInduce X f)) :=
  hf.of_broadcastMaskSub_sdiff (broadcastInduce_eq_zero_or_eq X f)

/-- Range-optimality of induced sub-broadcasts of an optimal `k`-limited dominating broadcast. -/
theorem broadcastCost_broadcastInduce_le_of_optimal [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f h : V → ℕ} (X : Set V) (hf : G.IsLimitedDominatingBroadcast k f)
    (hopt : broadcastCost f = G.limitedBroadcastDomNum k) (hh_lim : IsLimitedBroadcast k h)
    (hh_dom : G.BroadcastDominates h (G.broadcastRange (broadcastInduce X f))) :
    broadcastCost (broadcastInduce X f) ≤ broadcastCost h := by
  have huniv : Set.univ \ G.broadcastRange (broadcastInduce X f) ∪
      G.broadcastRange (broadcastInduce X f) = Set.univ := by
    ext v; by_cases hv : v ∈ G.broadcastRange (broadcastInduce X f) <;> simp
  have hdom_comb : G.IsDominatingBroadcast
      (broadcastSup (broadcastMaskSub f (broadcastInduce X f)) h) := by
    rw [isDominatingBroadcast_def, ← huniv]
    exact (hf.2.of_broadcastMaskSub_broadcastInduce_sdiff X).broadcastSup_union hh_dom
  have hle1 := G.limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
    ⟨isLimitedBroadcast_broadcastSup_iff.mpr ⟨hf.1.broadcastMaskSub _, hh_lim⟩, hdom_comb⟩
  have hle2 := broadcastCost_broadcastSup_le (broadcastMaskSub f (broadcastInduce X f)) h
  have hpart := broadcastCost_broadcastInduce_add_broadcastMaskSub X f
  omega

end BroadcastOperations

end SimpleGraph
