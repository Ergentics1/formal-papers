module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing

import Mathlib.Data.List.Chain

/-!
# Graph Power Domination, Forcing Chains, and Isolating-Stem Subgraph Transfer

Reusable foundations for graph power domination on canonical Mathlib `SimpleGraph` carriers,
building directly on `SimpleGraph.setClosedNeighborSet` and the zero forcing process
(`SimpleGraph.ZeroForces`, `SimpleGraph.zeroForcingStep`, `SimpleGraph.zeroForcingClosure`).

## Main declarations

- **Power domination process & sets**: `SimpleGraph.powerDomStep`,
  `SimpleGraph.powerDomClosure`, `SimpleGraph.IsPowerDominatingSet`,
  `SimpleGraph.powerDomClosure_eq_iUnion`, `SimpleGraph.powerDomStep_mono`,
  `SimpleGraph.powerDomClosure_mono`, `SimpleGraph.IsPowerDominatingSet.mono`,
  `SimpleGraph.isPowerDominatingSet_empty_iff`, `SimpleGraph.IsDominatingSet.isPowerDominatingSet`,
  `SimpleGraph.IsZeroForcingSet.isPowerDominatingSet`,
  `SimpleGraph.powerDomStep_iterate_natCard_eq_powerDomClosure`,
  `SimpleGraph.zeroForcingStep_powerDomClosure`, and the stalled-set bound
  `SimpleGraph.powerDomClosure_subset_of_zeroForcingStep_eq`.
- **Power-forcing relations, chains, number, and counts**: `SimpleGraph.PowerForces`,
  `SimpleGraph.IsPowerForcingChain`, `SimpleGraph.powerDomNumber`,
  `SimpleGraph.exists_isPowerDominatingSet_ncard_eq`,
  `SimpleGraph.powerDomNumber_le_dominationNumber`,
  `SimpleGraph.powerDomNumber_le_zeroForcingNumber`, `SimpleGraph.one_le_powerDomNumber`,
  `SimpleGraph.powerDominatingFinsets`, `SimpleGraph.powerDominatingSetsOfCard`,
  `SimpleGraph.powerDomCount`.
- **Isomorphism invariance**: `SimpleGraph.Iso.powerDomStep`,
  `SimpleGraph.Iso.powerDomClosure`, `SimpleGraph.Iso.isPowerDominatingSet_image_iff`,
  `SimpleGraph.Iso.powerForces_iff`, `SimpleGraph.Iso.isPowerForcingChain_map_iff`,
  `SimpleGraph.Iso.powerDomNumber_eq`, `SimpleGraph.Iso.powerDomCount_eq`.
- **Isolating-stem subgraph transfer**: `SimpleGraph.preimage_powerDomStep_subset_insert`,
  `SimpleGraph.preimage_powerDomClosure_subset_insert`,
  `SimpleGraph.IsPowerDominatingSet.preimage_insert`,
  `SimpleGraph.exists_adj_mem_powerDomStep_of_notMem`, `SimpleGraph.mem_powerDomStep_of_adj_of_mem`,
  `SimpleGraph.image_powerDomStep_subset_of_isolatingStem`,
  `SimpleGraph.image_powerDomClosure_subset_of_isolatingStem`,
  `SimpleGraph.image_powerDomClosure_insert_subset_of_isolatingStem`.
- **Concrete witnesses**: `SimpleGraph.isPowerDominatingSet_pathGraph_three_singleton_zero`,
  `SimpleGraph.not_isDominatingSet_pathGraph_three_singleton_zero`,
  `SimpleGraph.not_isPowerDominatingSet_pathGraph_three_empty`,
  `SimpleGraph.powerForces_pathGraph_five_one_two`,
  `SimpleGraph.powerForces_pathGraph_five_three_two`,
  `SimpleGraph.isPowerForcingChain_pathGraph_four`, `SimpleGraph.powerDomNumber_pathGraph_three`,
  `SimpleGraph.powerDomCount_pathGraph_three_one`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Power Domination Process, Closure, and Power Dominating Sets -/

section PowerDomination

variable {V W : Type*}

private lemma subset_setClosedNeighborSet (G : SimpleGraph V) (S : Set V) :
    S ⊆ G.setClosedNeighborSet S := fun _ hv ↦ (G.mem_setClosedNeighborSet S _).mpr (Or.inl hv)

private lemma setClosedNeighborSet_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    G.setClosedNeighborSet S ⊆ G.setClosedNeighborSet T := fun u hu ↦
  (G.mem_setClosedNeighborSet T u).mpr <| ((G.mem_setClosedNeighborSet S u).mp hu).imp
    (fun h ↦ hST h) fun ⟨v, hv, hadj⟩ ↦ ⟨v, hST hv, hadj⟩

private lemma setClosedNeighborSet_univ (G : SimpleGraph V) :
    G.setClosedNeighborSet Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_setClosedNeighborSet Set.univ)

private lemma subset_iterate_zeroForcingStep (G : SimpleGraph V) (B : Set V) (k : ℕ) :
    B ⊆ (G.zeroForcingStep)^[k] B := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (G.subset_zeroForcingStep _)

private lemma iterate_zeroForcingStep_mono {G : SimpleGraph V} {B C : Set V} (hBC : B ⊆ C)
    (k : ℕ) : (G.zeroForcingStep)^[k] B ⊆ (G.zeroForcingStep)^[k] C := by
  induction k with
  | zero => exact hBC
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact zeroForcingStep_mono ih

private lemma iterate_zeroForcingStep_mono_step (G : SimpleGraph V) (B : Set V) {j k : ℕ}
    (hjk : j ≤ k) : (G.zeroForcingStep)^[j] B ⊆ (G.zeroForcingStep)^[k] B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact G.subset_iterate_zeroForcingStep _ d

private lemma iso_image_setClosedNeighborSet {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    e '' G.setClosedNeighborSet S = H.setClosedNeighborSet (e '' S) := by
  ext w
  rw [H.mem_setClosedNeighborSet]
  obtain ⟨u, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, G.mem_setClosedNeighborSet]
  refine or_congr_right ⟨fun ⟨v, hv, hadj⟩ ↦ ⟨e v, ⟨v, hv, rfl⟩, e.map_adj_iff.mpr hadj⟩, ?_⟩
  rintro ⟨_, ⟨v, hv, rfl⟩, hadj⟩
  exact ⟨v, hv, e.map_adj_iff.mp hadj⟩

/-- The `k`-th stage of the power domination process starting from `S` in `G`: the `k`-fold
iterate of `SimpleGraph.zeroForcingStep` applied to the closed neighborhood $N[S]$. -/
def powerDomStep (G : SimpleGraph V) (S : Set V) (k : ℕ) : Set V :=
  (G.zeroForcingStep)^[k] (G.setClosedNeighborSet S)

lemma powerDomStep_def (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    G.powerDomStep S k = (G.zeroForcingStep)^[k] (G.setClosedNeighborSet S) := rfl

@[simp, grind =]
lemma mem_powerDomStep (G : SimpleGraph V) (S : Set V) (k : ℕ) (v : V) :
    v ∈ G.powerDomStep S k ↔ v ∈ (G.zeroForcingStep)^[k] (G.setClosedNeighborSet S) := Iff.rfl

@[simp]
lemma powerDomStep_zero (G : SimpleGraph V) (S : Set V) :
    G.powerDomStep S 0 = G.setClosedNeighborSet S := rfl

lemma powerDomStep_succ (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    G.powerDomStep S (k + 1) = G.zeroForcingStep (G.powerDomStep S k) :=
  Function.iterate_succ_apply' G.zeroForcingStep k (G.setClosedNeighborSet S)

@[simp]
lemma powerDomStep_empty (G : SimpleGraph V) (k : ℕ) : G.powerDomStep ∅ k = ∅ := by
  induction k with
  | zero => simp
  | succ k ih => rw [powerDomStep_succ, ih, G.zeroForcingStep_empty]

@[simp]
lemma powerDomStep_univ (G : SimpleGraph V) (k : ℕ) : G.powerDomStep Set.univ k = Set.univ := by
  induction k with
  | zero => simp [G.setClosedNeighborSet_univ]
  | succ k ih =>
    rw [powerDomStep_succ, ih]
    exact Set.eq_univ_of_univ_subset (G.subset_zeroForcingStep Set.univ)

lemma setClosedNeighborSet_subset_powerDomStep (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    G.setClosedNeighborSet S ⊆ G.powerDomStep S k :=
  G.subset_iterate_zeroForcingStep (G.setClosedNeighborSet S) k

lemma subset_powerDomStep (G : SimpleGraph V) (S : Set V) (k : ℕ) : S ⊆ G.powerDomStep S k :=
  (G.subset_setClosedNeighborSet S).trans (G.setClosedNeighborSet_subset_powerDomStep S k)

lemma powerDomStep_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) (k : ℕ) :
    G.powerDomStep S k ⊆ G.powerDomStep T k :=
  G.iterate_zeroForcingStep_mono (G.setClosedNeighborSet_mono hST) k

lemma powerDomStep_subset_of_le (G : SimpleGraph V) (S : Set V) {j k : ℕ} (hjk : j ≤ k) :
    G.powerDomStep S j ⊆ G.powerDomStep S k :=
  G.iterate_zeroForcingStep_mono_step (G.setClosedNeighborSet S) hjk

/-- The **power domination closure** (monitored vertex set) of `S` in `G`: the zero forcing closure
of the closed neighborhood $N[S]$. -/
def powerDomClosure (G : SimpleGraph V) (S : Set V) : Set V :=
  G.zeroForcingClosure (G.setClosedNeighborSet S)

lemma powerDomClosure_def (G : SimpleGraph V) (S : Set V) :
    G.powerDomClosure S = G.zeroForcingClosure (G.setClosedNeighborSet S) := rfl

/-- The power domination closure of `S` is the union of all stages `G.powerDomStep S k`. -/
theorem powerDomClosure_eq_iUnion (G : SimpleGraph V) (S : Set V) :
    G.powerDomClosure S = ⋃ k : ℕ, G.powerDomStep S k :=
  G.zeroForcingClosure_def (G.setClosedNeighborSet S)

@[simp, grind =]
lemma mem_powerDomClosure (G : SimpleGraph V) (S : Set V) (v : V) :
    v ∈ G.powerDomClosure S ↔ ∃ k : ℕ, v ∈ G.powerDomStep S k := by
  rw [powerDomClosure_eq_iUnion, Set.mem_iUnion]

lemma setClosedNeighborSet_subset_powerDomClosure (G : SimpleGraph V) (S : Set V) :
    G.setClosedNeighborSet S ⊆ G.powerDomClosure S :=
  G.subset_zeroForcingClosure (G.setClosedNeighborSet S)

lemma subset_powerDomClosure (G : SimpleGraph V) (S : Set V) : S ⊆ G.powerDomClosure S :=
  (G.subset_setClosedNeighborSet S).trans (G.setClosedNeighborSet_subset_powerDomClosure S)

lemma powerDomStep_subset_powerDomClosure (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    G.powerDomStep S k ⊆ G.powerDomClosure S :=
  Set.subset_iUnion (fun n ↦ G.powerDomStep S n) k

lemma powerDomClosure_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    G.powerDomClosure S ⊆ G.powerDomClosure T :=
  G.zeroForcingClosure_mono (G.setClosedNeighborSet_mono hST)

@[simp]
lemma powerDomClosure_empty (G : SimpleGraph V) : G.powerDomClosure ∅ = ∅ := by
  simp [powerDomClosure_def]

@[simp]
lemma powerDomClosure_univ (G : SimpleGraph V) : G.powerDomClosure Set.univ = Set.univ := by
  simp [powerDomClosure_def, G.setClosedNeighborSet_univ]

/-- On a finite graph, the power domination process stabilizes in at most `Nat.card V` rounds. -/
theorem powerDomStep_iterate_natCard_eq_powerDomClosure [Finite V] (G : SimpleGraph V)
    (S : Set V) : G.powerDomStep S (Nat.card V) = G.powerDomClosure S :=
  G.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure (G.setClosedNeighborSet S)

/-- The power domination closure of `S` in a finite graph is fixed under `zeroForcingStep`. -/
theorem zeroForcingStep_powerDomClosure [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.zeroForcingStep (G.powerDomClosure S) = G.powerDomClosure S :=
  G.zeroForcingStep_zeroForcingClosure (G.setClosedNeighborSet S)

/-- **Stalled-set bound**: any fixed point `A` of `zeroForcingStep` containing `N[S]` contains the
entire power domination closure of `S`. -/
theorem powerDomClosure_subset_of_zeroForcingStep_eq {G : SimpleGraph V} {S A : Set V}
    (hSA : G.setClosedNeighborSet S ⊆ A) (hfix : G.zeroForcingStep A = A) :
    G.powerDomClosure S ⊆ A := by
  rw [powerDomClosure_eq_iUnion]
  refine Set.iUnion_subset fun k ↦ ?_
  induction k with
  | zero => simpa using hSA
  | succ k ih =>
    rw [powerDomStep_succ, ← hfix]
    exact zeroForcingStep_mono ih

/-- A vertex set `S` is a **power dominating set** of `G` if its power domination closure equals
`Set.univ`. -/
def IsPowerDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.powerDomClosure S = Set.univ

lemma isPowerDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsPowerDominatingSet S = (G.powerDomClosure S = Set.univ) := rfl

@[simp, grind =]
lemma isPowerDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsPowerDominatingSet S ↔ G.powerDomClosure S = Set.univ := Iff.rfl

lemma isPowerDominatingSet_iff_zeroForcingClosure_eq_univ (G : SimpleGraph V) (S : Set V) :
    G.IsPowerDominatingSet S ↔ G.zeroForcingClosure (G.setClosedNeighborSet S) = Set.univ :=
  Iff.rfl

lemma isPowerDominatingSet_iff_isZeroForcingSet (G : SimpleGraph V) (S : Set V) :
    G.IsPowerDominatingSet S ↔ G.IsZeroForcingSet (G.setClosedNeighborSet S) := by
  rw [isPowerDominatingSet_iff_zeroForcingClosure_eq_univ, isZeroForcingSet_iff]

lemma IsPowerDominatingSet.mono {G : SimpleGraph V} {S T : Set V}
    (hS : G.IsPowerDominatingSet S) (hST : S ⊆ T) : G.IsPowerDominatingSet T :=
  Set.eq_univ_of_univ_subset (hS ▸ G.powerDomClosure_mono hST)

lemma isPowerDominatingSet_univ (G : SimpleGraph V) : G.IsPowerDominatingSet Set.univ := by simp

lemma isPowerDominatingSet_empty_iff (G : SimpleGraph V) :
    G.IsPowerDominatingSet ∅ ↔ IsEmpty V := by
  rw [isPowerDominatingSet_iff, powerDomClosure_empty, eq_comm, Set.univ_eq_empty_iff]

/-- Every dominating set of `G` is a power dominating set of `G`. -/
theorem IsDominatingSet.isPowerDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsDominatingSet S) : G.IsPowerDominatingSet S := by
  rw [isPowerDominatingSet_iff_zeroForcingClosure_eq_univ,
    (G.isDominatingSet_iff_setClosedNeighborSet_eq_univ S).mp hS, G.zeroForcingClosure_univ]

/-- Every zero forcing set of `G` is a power dominating set of `G`. -/
theorem IsZeroForcingSet.isPowerDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsZeroForcingSet S) : G.IsPowerDominatingSet S :=
  Set.eq_univ_of_univ_subset
    ((G.isZeroForcingSet_iff S).mp hS ▸ G.zeroForcingClosure_mono (G.subset_setClosedNeighborSet S))

/-- If `N[S]` is contained in a proper fixed point `A` of `zeroForcingStep`, then `S` is not a
power dominating set of `G`. -/
theorem not_isPowerDominatingSet_of_zeroForcingStep_eq {G : SimpleGraph V} {S A : Set V}
    (hSA : G.setClosedNeighborSet S ⊆ A) (hfix : G.zeroForcingStep A = A) (hne : A ≠ Set.univ) :
    ¬ G.IsPowerDominatingSet S := fun hS ↦
  hne (Set.eq_univ_of_univ_subset (hS ▸ powerDomClosure_subset_of_zeroForcingStep_eq hSA hfix))

end PowerDomination

/-! ### 2. Power-Forcing Relations, Chains, Power Domination Number, and Counts -/

section ForcingAndInvariants

variable {V W : Type*}

/-- Vertex `x` **power-forces** `y` from `S` in `G` if `x` zero-forces `y` at some stage `k` of
the power domination process starting from `S`. -/
def PowerForces (G : SimpleGraph V) (S : Set V) (x y : V) : Prop :=
  ∃ k : ℕ, G.ZeroForces (G.powerDomStep S k) x y

lemma powerForces_def (G : SimpleGraph V) (S : Set V) (x y : V) :
    G.PowerForces S x y = ∃ k : ℕ, G.ZeroForces (G.powerDomStep S k) x y := rfl

@[simp, grind =]
lemma powerForces_iff (G : SimpleGraph V) (S : Set V) (x y : V) :
    G.PowerForces S x y ↔ ∃ k : ℕ, G.ZeroForces (G.powerDomStep S k) x y := Iff.rfl

lemma PowerForces.adj {G : SimpleGraph V} {S : Set V} {x y : V} (h : G.PowerForces S x y) :
    G.Adj x y :=
  let ⟨_, hk⟩ := h; hk.2.2.1

lemma PowerForces.mem_powerDomClosure_fst {G : SimpleGraph V} {S : Set V} {x y : V}
    (h : G.PowerForces S x y) : x ∈ G.powerDomClosure S :=
  let ⟨k, hk⟩ := h; G.powerDomStep_subset_powerDomClosure S k hk.1

lemma PowerForces.mem_powerDomClosure_snd {G : SimpleGraph V} {S : Set V} {x y : V}
    (h : G.PowerForces S x y) : y ∈ G.powerDomClosure S := by
  obtain ⟨k, hk⟩ := h
  exact G.powerDomStep_subset_powerDomClosure S (k + 1)
    (by rw [powerDomStep_succ]; exact Or.inr ⟨x, hk⟩)

lemma PowerForces.unique_target {G : SimpleGraph V} {S : Set V} {x y z : V}
    (hy : G.PowerForces S x y) (hz : G.PowerForces S x z) : y = z := by
  obtain ⟨k₁, hk₁⟩ := hy
  obtain ⟨k₂, hk₂⟩ := hz
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂ y z
  · exact (this k₂ hk₂ k₁ hk₁ (le_of_not_ge hle)).symm
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hk₁.unique_target hk₂
    · have hsub : G.powerDomStep S (k₁ + 1) ⊆ G.powerDomStep S k₂ :=
        G.powerDomStep_subset_of_le S hlt
      have hy2 : y ∈ G.powerDomStep S k₂ :=
        hsub (by rw [powerDomStep_succ]; exact Or.inr ⟨x, hk₁⟩)
      have hz1 : z ∉ G.powerDomStep S k₁ := fun hmem ↦
        hk₂.2.1 (G.powerDomStep_subset_of_le S hle hmem)
      have hzeq : z = y := hk₁.2.2.2 z hk₂.2.2.1 hz1
      exact absurd (hzeq ▸ hy2) hk₂.2.1

/-- A list `L` of vertices is a **power-forcing chain** from `S` in `G` if consecutive vertices of
`L` satisfy `G.PowerForces S`. -/
def IsPowerForcingChain (G : SimpleGraph V) (S : Set V) (L : List V) : Prop :=
  L.IsChain (G.PowerForces S)

lemma isPowerForcingChain_def (G : SimpleGraph V) (S : Set V) (L : List V) :
    G.IsPowerForcingChain S L = L.IsChain (G.PowerForces S) := rfl

@[simp, grind =]
lemma isPowerForcingChain_iff (G : SimpleGraph V) (S : Set V) (L : List V) :
    G.IsPowerForcingChain S L ↔ L.IsChain (G.PowerForces S) := Iff.rfl

lemma isPowerForcingChain_nil (G : SimpleGraph V) (S : Set V) : G.IsPowerForcingChain S [] :=
  List.isChain_nil

lemma isPowerForcingChain_singleton (G : SimpleGraph V) (S : Set V) (x : V) :
    G.IsPowerForcingChain S [x] := List.isChain_singleton x

lemma isPowerForcingChain_pair (G : SimpleGraph V) (S : Set V) (x y : V) :
    G.IsPowerForcingChain S [x, y] ↔ G.PowerForces S x y := List.isChain_pair

lemma isPowerForcingChain_cons_cons (G : SimpleGraph V) (S : Set V) (x y : V) (L : List V) :
    G.IsPowerForcingChain S (x :: y :: L) ↔
      G.PowerForces S x y ∧ G.IsPowerForcingChain S (y :: L) := List.isChain_cons_cons

/-- The **power domination number** $\gamma_P(G)$ of a graph `G`: the minimum cardinality of a
power dominating set in `G` (meaningful for `[Finite V]`, where `Set.ncard` agrees with finite
cardinality). -/
noncomputable def powerDomNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, G.IsPowerDominatingSet S ∧ S.ncard = k}

lemma powerDomNumber_def (G : SimpleGraph V) :
    G.powerDomNumber = sInf {k : ℕ | ∃ S : Set V, G.IsPowerDominatingSet S ∧ S.ncard = k} := rfl

/-- Every graph admits a power dominating set attaining `SimpleGraph.powerDomNumber`. -/
theorem exists_isPowerDominatingSet_ncard_eq (G : SimpleGraph V) :
    ∃ S : Set V, G.IsPowerDominatingSet S ∧ S.ncard = G.powerDomNumber :=
  Nat.sInf_mem (s := {k : ℕ | ∃ S : Set V, G.IsPowerDominatingSet S ∧ S.ncard = k})
    ⟨Nat.card V, Set.univ, G.isPowerDominatingSet_univ, Set.ncard_univ V⟩

lemma powerDomNumber_le_of_isPowerDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsPowerDominatingSet S) : G.powerDomNumber ≤ S.ncard := Nat.sInf_le ⟨S, hS, rfl⟩

lemma le_powerDomNumber_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.powerDomNumber ↔ ∀ S : Set V, G.IsPowerDominatingSet S → k ≤ S.ncard := by
  refine ⟨fun hk S hS ↦ hk.trans (G.powerDomNumber_le_of_isPowerDominatingSet hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := G.exists_isPowerDominatingSet_ncard_eq
  exact hcard ▸ h S hS

lemma powerDomNumber_le_natCard (G : SimpleGraph V) : G.powerDomNumber ≤ Nat.card V :=
  (G.powerDomNumber_le_of_isPowerDominatingSet G.isPowerDominatingSet_univ).trans_eq
    (Set.ncard_univ V)

lemma powerDomNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.powerDomNumber ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.powerDomNumber_le_natCard

/-- The power domination number is at most the domination number. -/
theorem powerDomNumber_le_dominationNumber [Fintype V] (G : SimpleGraph V) :
    G.powerDomNumber ≤ G.dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  exact (G.powerDomNumber_le_of_isPowerDominatingSet hS.isPowerDominatingSet).trans_eq
    (by simpa [Set.ncard_coe_finset] using hcard)

/-- The power domination number is at most the zero forcing number. -/
theorem powerDomNumber_le_zeroForcingNumber (G : SimpleGraph V) :
    G.powerDomNumber ≤ G.zeroForcingNumber := by
  obtain ⟨B, hB, hcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  exact (G.powerDomNumber_le_of_isPowerDominatingSet hB.isPowerDominatingSet).trans_eq hcard

@[simp]
lemma powerDomNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.powerDomNumber = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using G.powerDomNumber_le_natCard)

@[grind =]
lemma powerDomNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.powerDomNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ G.powerDomNumber_of_isEmpty⟩
  obtain ⟨S, hS, hcard⟩ := G.exists_isPowerDominatingSet_ncard_eq
  exact G.isPowerDominatingSet_empty_iff.mp
    ((Set.ncard_eq_zero (Set.toFinite S)).mp (hcard.trans h) ▸ hS)

lemma one_le_powerDomNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.powerDomNumber :=
  Nat.pos_of_ne_zero fun h ↦ not_isEmpty_of_nonempty V (G.powerDomNumber_eq_zero_iff.mp h)

/-- The finset of all power dominating subsets of a finite graph `G`. -/
noncomputable def powerDominatingFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun S : Finset V ↦ G.IsPowerDominatingSet (S : Set V)

@[simp, grind =]
lemma mem_powerDominatingFinsets [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    S ∈ G.powerDominatingFinsets ↔ G.IsPowerDominatingSet (S : Set V) := by
  classical simp [powerDominatingFinsets]

lemma univ_mem_powerDominatingFinsets [Fintype V] (G : SimpleGraph V) :
    Finset.univ ∈ G.powerDominatingFinsets := by simp

/-- The family of power dominating sets of cardinality `k` in a finite graph `G`. -/
noncomputable def powerDominatingSetsOfCard [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Finset V) := by
  classical exact G.powerDominatingFinsets.filter fun S ↦ S.card = k

@[simp, grind =]
lemma mem_powerDominatingSetsOfCard [Fintype V] (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    S ∈ G.powerDominatingSetsOfCard k ↔ G.IsPowerDominatingSet (S : Set V) ∧ S.card = k := by
  classical simp [powerDominatingSetsOfCard]

/-- The number of power dominating sets of cardinality `k` in a finite graph `G`. -/
noncomputable def powerDomCount [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (G.powerDominatingSetsOfCard k).card

lemma powerDomCount_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.powerDomCount k = (G.powerDominatingSetsOfCard k).card := rfl

lemma powerDomCount_eq_zero_of_lt_powerDomNumber [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k < G.powerDomNumber) : G.powerDomCount k = 0 := by
  rw [powerDomCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨hpd, hc⟩ := (G.mem_powerDominatingSetsOfCard k S).mp hS
  have hle := G.powerDomNumber_le_of_isPowerDominatingSet hpd
  rw [Set.ncard_coe_finset, hc] at hle
  exact Nat.not_lt_of_ge hle hk

lemma powerDomCount_eq_zero_of_card_lt [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) : G.powerDomCount k = 0 := by
  rw [powerDomCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun S hS ↦ let ⟨_, hc⟩ := (G.mem_powerDominatingSetsOfCard k S).mp hS
    Nat.not_lt_of_ge S.card_le_univ (hc ▸ hk)

lemma powerDomCount_zero_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.powerDomCount 0 = 0 :=
  G.powerDomCount_eq_zero_of_lt_powerDomNumber G.one_le_powerDomNumber

@[simp]
lemma powerDomCount_card_univ [Fintype V] (G : SimpleGraph V) :
    G.powerDomCount (Fintype.card V) = 1 := by
  rw [powerDomCount_def, Finset.card_eq_one]
  refine ⟨Finset.univ, Finset.ext fun S ↦ ?_⟩
  simp only [mem_powerDominatingSetsOfCard, Finset.mem_singleton, Finset.card_eq_iff_eq_univ]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h], h⟩⟩

@[simp]
lemma powerDomCount_zero_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.powerDomCount 0 = 1 := by
  simpa [Fintype.card_eq_zero] using G.powerDomCount_card_univ

end ForcingAndInvariants

/-! ### 3. Graph Isomorphism Invariance -/

section IsoInvariance

variable {V W : Type*}

lemma Iso.powerDomStep {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (k : ℕ) : e '' G.powerDomStep S k = H.powerDomStep (e '' S) k := by
  induction k with
  | zero => simp [powerDomStep_zero, iso_image_setClosedNeighborSet]
  | succ k ih => rw [powerDomStep_succ, powerDomStep_succ, e.image_zeroForcingStep, ih]

lemma Iso.powerDomClosure {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    e '' G.powerDomClosure S = H.powerDomClosure (e '' S) := by
  rw [powerDomClosure_def, powerDomClosure_def, e.image_zeroForcingClosure,
    iso_image_setClosedNeighborSet]

lemma Iso.isPowerDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsPowerDominatingSet (e '' S) ↔ G.IsPowerDominatingSet S := by
  rw [isPowerDominatingSet_iff_isZeroForcingSet, isPowerDominatingSet_iff_isZeroForcingSet,
    ← iso_image_setClosedNeighborSet, e.isZeroForcingSet_image_iff]

lemma Iso.powerForces_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V)
    (x y : V) : H.PowerForces (e '' S) (e x) (e y) ↔ G.PowerForces S x y := by
  simp only [SimpleGraph.powerForces_iff]
  exact exists_congr fun k ↦ by rw [← e.powerDomStep S k, e.zeroForces_iff]

lemma Iso.isPowerForcingChain_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (L : List V) :
    H.IsPowerForcingChain (e '' S) (L.map e) ↔ G.IsPowerForcingChain S L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L =>
      simp only [List.map_cons, isPowerForcingChain_cons_cons, e.powerForces_iff]
      exact and_congr_right fun _ ↦ by simpa [List.map_cons] using ih

lemma Iso.powerDomNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.powerDomNumber = H.powerDomNumber := by
  rw [powerDomNumber_def, powerDomNumber_def]
  congr 1; ext k
  refine ⟨fun ⟨S, hS, hk⟩ ↦ ⟨e '' S, (e.isPowerDominatingSet_image_iff S).mpr hS,
      by rw [Set.ncard_image_of_injective S e.injective, hk]⟩,
    fun ⟨T, hT, hk⟩ ↦ ⟨e.symm '' T, (e.symm.isPowerDominatingSet_image_iff T).mpr hT,
      by rw [Set.ncard_image_of_injective T e.symm.injective, hk]⟩⟩

/-- Graph isomorphism induces an equivalence of power dominating finsets. -/
@[simps!]
def Iso.powerDominatingFinsetsEquiv [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.powerDominatingFinsets ≃ H.powerDominatingFinsets where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding, by
    simpa [Finset.coe_map] using (e.isPowerDominatingSet_image_iff (S.1 : Set V)).mpr
      ((G.mem_powerDominatingFinsets S.1).mp S.2)⟩
  invFun T := ⟨T.1.map e.symm.toEquiv.toEmbedding, by
    simpa [Finset.coe_map] using (e.symm.isPowerDominatingSet_image_iff (T.1 : Set W)).mpr
      ((H.mem_powerDominatingFinsets T.1).mp T.2)⟩
  left_inv S := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv T := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp

/-- Graph isomorphism induces an equivalence of cardinality-`k` power dominating finsets. -/
@[simps!]
def Iso.powerDominatingSetsOfCardEquiv [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.powerDominatingSetsOfCard k ≃ H.powerDominatingSetsOfCard k where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding, by
    have hS := (G.mem_powerDominatingSetsOfCard k S.1).mp S.2
    simpa [Finset.coe_map, hS.2] using (e.isPowerDominatingSet_image_iff (S.1 : Set V)).mpr hS.1⟩
  invFun T := ⟨T.1.map e.symm.toEquiv.toEmbedding, by
    have hT := (H.mem_powerDominatingSetsOfCard k T.1).mp T.2
    simpa [Finset.coe_map, hT.2] using
      (e.symm.isPowerDominatingSet_image_iff (T.1 : Set W)).mpr hT.1⟩
  left_inv S := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv T := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp

lemma Iso.powerDomCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.powerDomCount k = H.powerDomCount k := by
  rw [powerDomCount_def, powerDomCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (e.powerDominatingSetsOfCardEquiv k)

end IsoInvariance

/-! ### 4. Isolating-Stem Subgraph Transfer -/

section IsolatingStemTransfer

variable {VG VH : Type*}

/-- **Downward step transfer** across an isolating-stem subgraph embedding `e : H ↪g G` (where
only `rH` may have `G`-neighbors outside the image of `e`): pulling back the `k`-th `G`-stage
lies inside the `k`-th `H`-stage starting from `insert rH (e ⁻¹' S)`. -/
theorem preimage_powerDomStep_subset_insert {G : SimpleGraph VG} {H : SimpleGraph VH}
    (e : H ↪g G) (rH : VH)
    (hiso : ∀ u : VH, u ≠ rH → ∀ w : VG, G.Adj (e u) w → ∃ v : VH, e v = w)
    (S : Set VG) (k : ℕ) :
    e ⁻¹' G.powerDomStep S k ⊆ H.powerDomStep (insert rH (e ⁻¹' S)) k := by
  induction k with
  | zero =>
    intro x hx
    rw [powerDomStep_zero]
    rw [Set.mem_preimage, powerDomStep_zero, G.mem_setClosedNeighborSet] at hx
    rw [H.mem_setClosedNeighborSet]
    rcases hx with hxS | ⟨w, hwS, hadj⟩
    · exact Or.inl (Or.inr hxS)
    · by_cases hxr : x = rH
      · exact Or.inl (hxr ▸ Set.mem_insert rH (e ⁻¹' S))
      · obtain ⟨v, rfl⟩ := hiso x hxr w hadj.symm
        exact Or.inr ⟨v, Or.inr hwS, e.map_adj_iff.mp hadj⟩
  | succ k ih =>
    intro y hy
    rw [powerDomStep_succ, mem_zeroForcingStep]
    rw [Set.mem_preimage, powerDomStep_succ, mem_zeroForcingStep] at hy
    rcases hy with hyk | ⟨z, hz⟩
    · exact Or.inl (ih hyk)
    · by_cases hyH : y ∈ H.powerDomStep (insert rH (e ⁻¹' S)) k
      · exact Or.inl hyH
      · have hyr : y ≠ rH := fun h ↦
          hyH (H.subset_powerDomStep _ k (h ▸ Set.mem_insert rH (e ⁻¹' S)))
        obtain ⟨u, rfl⟩ := hiso y hyr z hz.2.2.1.symm
        refine Or.inr ⟨u, ih hz.1, hyH, e.map_adj_iff.mp hz.2.2.1, fun v huv hvH ↦ ?_⟩
        have hvG : e v ∉ G.powerDomStep S k := fun hvmem ↦ hvH (ih hvmem)
        exact e.injective (hz.2.2.2 (e v) (e.map_adj_iff.mpr huv) hvG)

/-- **Downward closure transfer** across an isolating-stem subgraph embedding `e : H ↪g G`. -/
theorem preimage_powerDomClosure_subset_insert {G : SimpleGraph VG} {H : SimpleGraph VH}
    (e : H ↪g G) (rH : VH)
    (hiso : ∀ u : VH, u ≠ rH → ∀ w : VG, G.Adj (e u) w → ∃ v : VH, e v = w)
    (S : Set VG) :
    e ⁻¹' G.powerDomClosure S ⊆ H.powerDomClosure (insert rH (e ⁻¹' S)) := by
  intro x hx
  rw [Set.mem_preimage, mem_powerDomClosure] at hx
  obtain ⟨k, hk⟩ := hx
  exact H.powerDomStep_subset_powerDomClosure _ k
    (preimage_powerDomStep_subset_insert e rH hiso S k hk)

/-- Any power dominating set `S` of `G` restricts, upon adding the stem `rH`, to a power
dominating set of `H`. -/
theorem IsPowerDominatingSet.preimage_insert {G : SimpleGraph VG} {H : SimpleGraph VH}
    (e : H ↪g G) (rH : VH)
    (hiso : ∀ u : VH, u ≠ rH → ∀ w : VG, G.Adj (e u) w → ∃ v : VH, e v = w)
    {S : Set VG} (hS : G.IsPowerDominatingSet S) :
    H.IsPowerDominatingSet (insert rH (e ⁻¹' S)) := by
  refine Set.eq_univ_of_univ_subset fun x _ ↦
    preimage_powerDomClosure_subset_insert e rH hiso S ?_
  rw [Set.mem_preimage, (G.isPowerDominatingSet_iff S).mp hS]
  trivial

/-- If `rH ∉ SH` enters `H.powerDomStep SH k`, it must already have an active neighbor in
`H.powerDomStep SH k`. -/
theorem exists_adj_mem_powerDomStep_of_notMem (H : SimpleGraph VH) {rH : VH} {SH : Set VH}
    (hrH : rH ∉ SH) {k : ℕ} (hk : rH ∈ H.powerDomStep SH k) :
    ∃ c : VH, H.Adj rH c ∧ c ∈ H.powerDomStep SH k := by
  induction k with
  | zero =>
    rw [powerDomStep_zero, H.mem_setClosedNeighborSet] at hk
    obtain hr | ⟨c, hc, hadj⟩ := hk
    · exact absurd hr hrH
    · exact ⟨c, hadj.symm, H.subset_powerDomStep SH 0 hc⟩
  | succ k ih =>
    rw [powerDomStep_succ, mem_zeroForcingStep] at hk
    rcases hk with hk | ⟨u, hu⟩
    · obtain ⟨c, hadj, hc⟩ := ih hk
      exact ⟨c, hadj, H.powerDomStep_subset_of_le SH (Nat.le_succ k) hc⟩
    · exact ⟨u, hu.2.2.1.symm, H.powerDomStep_subset_of_le SH (Nat.le_succ k) hu.1⟩

/-- **Stem neighbor invariant**: when `deg_H(rH) ≤ 1`, reaching `rH` at stage `k` implies that
every `H`-neighbor of `rH` is already in `H.powerDomStep SH k`. -/
theorem mem_powerDomStep_of_adj_of_mem (H : SimpleGraph VH) {rH : VH} {SH : Set VH}
    (hdeg : ∀ x y : VH, H.Adj rH x → H.Adj rH y → x = y)
    {k : ℕ} (hk : rH ∈ H.powerDomStep SH k) {x : VH} (hx : H.Adj rH x) :
    x ∈ H.powerDomStep SH k := by
  induction k with
  | zero =>
    rw [powerDomStep_zero, H.mem_setClosedNeighborSet] at hk ⊢
    rcases hk with hr | ⟨v, hv, hadj⟩
    · exact Or.inr ⟨rH, hr, hx⟩
    · rw [hdeg x v hx hadj.symm]
      exact Or.inl hv
  | succ k ih =>
    rw [powerDomStep_succ, mem_zeroForcingStep] at hk ⊢
    rcases hk with hk | ⟨u, hu⟩
    · exact Or.inl (ih hk)
    · rw [hdeg x u hx hu.2.2.1.symm]
      exact Or.inl hu.1

/-- **Unconditional upward step transfer** across an isolating-stem embedding `e : H ↪g G` whose
stem `rH` has `H`-degree at most `1`: every `k`-stage vertex of `H` starting from `SH` maps into
the `k`-th `G`-stage starting from any `S ⊇ e '' SH`. -/
theorem image_powerDomStep_subset_of_isolatingStem {G : SimpleGraph VG} {H : SimpleGraph VH}
    (e : H ↪g G) (rH : VH)
    (hiso : ∀ u : VH, u ≠ rH → ∀ w : VG, G.Adj (e u) w → ∃ v : VH, e v = w)
    (hdeg : ∀ x y : VH, H.Adj rH x → H.Adj rH y → x = y)
    {SH : Set VH} {S : Set VG} (hsub : e '' SH ⊆ S) (k : ℕ) :
    e '' H.powerDomStep SH k ⊆ G.powerDomStep S k := by
  induction k with
  | zero =>
    rintro _ ⟨y, hy, rfl⟩
    rw [powerDomStep_zero, G.mem_setClosedNeighborSet]
    rw [powerDomStep_zero, H.mem_setClosedNeighborSet] at hy
    rcases hy with hy | ⟨v, hv, hadj⟩
    · exact Or.inl (hsub ⟨y, hy, rfl⟩)
    · exact Or.inr ⟨e v, hsub ⟨v, hv, rfl⟩, e.map_adj_iff.mpr hadj⟩
  | succ k ih =>
    rintro _ ⟨y, hy, rfl⟩
    rw [powerDomStep_succ, mem_zeroForcingStep] at hy ⊢
    rcases hy with hyk | ⟨u, hu⟩
    · exact Or.inl (ih ⟨y, hyk, rfl⟩)
    · by_cases hyG : e y ∈ G.powerDomStep S k
      · exact Or.inl hyG
      · have hur : u ≠ rH := fun heq ↦ by
          subst heq
          exact hu.2.1 (mem_powerDomStep_of_adj_of_mem H hdeg hu.1 hu.2.2.1)
        refine Or.inr ⟨e u, ih ⟨u, hu.1, rfl⟩, hyG, e.map_adj_iff.mpr hu.2.2.1, fun w huw hwG ↦ ?_⟩
        obtain ⟨v, rfl⟩ := hiso u hur w huw
        have hvH : v ∉ H.powerDomStep SH k := fun hvmem ↦ hwG (ih ⟨v, hvmem, rfl⟩)
        exact congrArg e (hu.2.2.2 v (e.map_adj_iff.mp huw) hvH)

/-- **Unconditional upward closure transfer** across an isolating-stem embedding `e : H ↪g G`
whose stem `rH` has `H`-degree at most `1`. -/
theorem image_powerDomClosure_subset_of_isolatingStem {G : SimpleGraph VG} {H : SimpleGraph VH}
    (e : H ↪g G) (rH : VH)
    (hiso : ∀ u : VH, u ≠ rH → ∀ w : VG, G.Adj (e u) w → ∃ v : VH, e v = w)
    (hdeg : ∀ x y : VH, H.Adj rH x → H.Adj rH y → x = y)
    {SH : Set VH} {S : Set VG} (hsub : e '' SH ⊆ S) :
    e '' H.powerDomClosure SH ⊆ G.powerDomClosure S := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨k, hk⟩ := (H.mem_powerDomClosure SH y).mp hy
  exact G.powerDomStep_subset_powerDomClosure S k
    (image_powerDomStep_subset_of_isolatingStem e rH hiso hdeg hsub k ⟨y, hk, rfl⟩)

/-- **Conditional upward step transfer**: in a finite host graph `G`, if `e rH` and all
`e`-images of `H`-neighbors of `rH` are eventually monitored by `S` in `G`, then every stage of
`H` starting from `insert rH SH` maps into `G.powerDomClosure S`. -/
theorem image_powerDomStep_insert_subset_powerDomClosure_of_isolatingStem [Finite VG]
    {G : SimpleGraph VG} {H : SimpleGraph VH} (e : H ↪g G) (rH : VH)
    (hiso : ∀ u : VH, u ≠ rH → ∀ w : VG, G.Adj (e u) w → ∃ v : VH, e v = w)
    {SH : Set VH} {S : Set VG} (hsub : e '' SH ⊆ S)
    (hrG : e rH ∈ G.powerDomClosure S)
    (hadjG : ∀ x : VH, H.Adj rH x → e x ∈ G.powerDomClosure S) (k : ℕ) :
    e '' H.powerDomStep (insert rH SH) k ⊆ G.powerDomClosure S := by
  induction k with
  | zero =>
    rintro _ ⟨y, hy, rfl⟩
    rw [powerDomStep_zero, H.mem_setClosedNeighborSet] at hy
    rcases hy with (rfl | hy) | ⟨v, hv, hadj⟩
    · exact hrG
    · exact G.subset_powerDomClosure S (hsub ⟨y, hy, rfl⟩)
    · rcases hv with rfl | hv
      · exact hadjG y hadj
      · exact G.setClosedNeighborSet_subset_powerDomClosure S
          ((G.mem_setClosedNeighborSet S (e y)).mpr
            (Or.inr ⟨e v, hsub ⟨v, hv, rfl⟩, e.map_adj_iff.mpr hadj⟩))
  | succ k ih =>
    rintro _ ⟨y, hy, rfl⟩
    rw [powerDomStep_succ, mem_zeroForcingStep] at hy
    rcases hy with hyk | ⟨u, hu⟩
    · exact ih ⟨y, hyk, rfl⟩
    · by_cases hur : u = rH
      · subst hur
        exact hadjG y hu.2.2.1
      · by_cases hyG : e y ∈ G.powerDomClosure S
        · exact hyG
        · rw [← G.zeroForcingStep_powerDomClosure S, mem_zeroForcingStep]
          refine Or.inr ⟨e u, ih ⟨u, hu.1, rfl⟩, hyG, e.map_adj_iff.mpr hu.2.2.1,
            fun w huw hwG ↦ ?_⟩
          obtain ⟨v, rfl⟩ := hiso u hur w huw
          have hvH : v ∉ H.powerDomStep (insert rH SH) k := fun hvmem ↦ hwG (ih ⟨v, hvmem, rfl⟩)
          exact congrArg e (hu.2.2.2 v (e.map_adj_iff.mp huw) hvH)

/-- **Conditional upward closure transfer**: if `e rH` and the `e`-images of all `H`-neighbors
of `rH` lie in `G.powerDomClosure S`, then
`e '' H.powerDomClosure (insert rH SH) ⊆ G.powerDomClosure S`. -/
theorem image_powerDomClosure_insert_subset_of_isolatingStem [Finite VG]
    {G : SimpleGraph VG} {H : SimpleGraph VH} (e : H ↪g G) (rH : VH)
    (hiso : ∀ u : VH, u ≠ rH → ∀ w : VG, G.Adj (e u) w → ∃ v : VH, e v = w)
    {SH : Set VH} {S : Set VG} (hsub : e '' SH ⊆ S)
    (hrG : e rH ∈ G.powerDomClosure S)
    (hadjG : ∀ x : VH, H.Adj rH x → e x ∈ G.powerDomClosure S) :
    e '' H.powerDomClosure (insert rH SH) ⊆ G.powerDomClosure S := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨k, hk⟩ := (H.mem_powerDomClosure (insert rH SH) y).mp hy
  exact image_powerDomStep_insert_subset_powerDomClosure_of_isolatingStem
    e rH hiso hsub hrG hadjG k ⟨y, hk, rfl⟩

/-- Degree-one variant of conditional upward closure transfer: if `rH` has `H`-degree at most `1`
and its neighbor `c` has `e c ∈ G.powerDomClosure S`, then
`e '' H.powerDomClosure (insert rH SH) ⊆ G.powerDomClosure S`. -/
theorem image_powerDomClosure_insert_subset_of_isolatingStem_of_adj [Finite VG]
    {G : SimpleGraph VG} {H : SimpleGraph VH} (e : H ↪g G) (rH c : VH)
    (hiso : ∀ u : VH, u ≠ rH → ∀ w : VG, G.Adj (e u) w → ∃ v : VH, e v = w)
    (hdeg : ∀ x y : VH, H.Adj rH x → H.Adj rH y → x = y)
    {SH : Set VH} {S : Set VG} (hsub : e '' SH ⊆ S)
    (hrG : e rH ∈ G.powerDomClosure S) (hadj : H.Adj rH c)
    (hcG : e c ∈ G.powerDomClosure S) :
    e '' H.powerDomClosure (insert rH SH) ⊆ G.powerDomClosure S :=
  image_powerDomClosure_insert_subset_of_isolatingStem e rH hiso hsub hrG
    (fun x hx ↦ hdeg x c hx hadj ▸ hcG)

end IsolatingStemTransfer

/-! ### 5. Concrete Witnesses on Path Graphs -/

section Witnesses

private def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' {u v} := by
    simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
    have hu : u.1 < n := u.2
    have hv : v.1 < n := v.2
    omega

private lemma mem_setClosedNeighborSet_pathGraph_three_zero (x : Fin 3) :
    x ∈ (pathGraph 3).setClosedNeighborSet ({0} : Set (Fin 3)) ↔ x = 0 ∨ x = 1 := by
  rw [mem_setClosedNeighborSet]
  fin_cases x <;> simp [pathGraph_adj]

/-- Positive power-domination witness: `{0}` is a power dominating set of `pathGraph 3`. -/
theorem isPowerDominatingSet_pathGraph_three_singleton_zero :
    (pathGraph 3).IsPowerDominatingSet ({0} : Set (Fin 3)) := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  have h12 : (pathGraph 3).ZeroForces ((pathGraph 3).powerDomStep {0} 0) 1 2 := by
    rw [powerDomStep_zero]
    refine ⟨(mem_setClosedNeighborSet_pathGraph_three_zero 1).mpr (Or.inr rfl), ?_, ?_, ?_⟩
    · rw [mem_setClosedNeighborSet_pathGraph_three_zero]
      decide
    · simp [pathGraph_adj]
    · intro w hw hwnot
      rw [mem_setClosedNeighborSet_pathGraph_three_zero] at hwnot
      fin_cases w <;> simp_all [pathGraph_adj]
  fin_cases v
  · exact (pathGraph 3).subset_powerDomClosure _ (Set.mem_singleton 0)
  · exact (pathGraph 3).setClosedNeighborSet_subset_powerDomClosure _
      ((mem_setClosedNeighborSet_pathGraph_three_zero 1).mpr (Or.inr rfl))
  · exact (pathGraph 3).powerDomStep_subset_powerDomClosure _ 1
      (by rw [powerDomStep_succ]; exact Or.inr ⟨1, h12⟩)

/-- Separation from domination: `{0}` is a power dominating set of `pathGraph 3` that is not a
dominating set. -/
theorem not_isDominatingSet_pathGraph_three_singleton_zero :
    ¬ (pathGraph 3).IsDominatingSet ({0} : Set (Fin 3)) := by
  intro h
  obtain ⟨v, hv, hadj⟩ := (isDominatingSet_iff.mp h 2).resolve_left (by simp)
  rw [Set.mem_singleton_iff] at hv
  rw [hv] at hadj
  simp [pathGraph_adj] at hadj

/-- Negative power-domination witness: `∅` does not power-dominate `pathGraph 3`. -/
theorem not_isPowerDominatingSet_pathGraph_three_empty :
    ¬ (pathGraph 3).IsPowerDominatingSet (∅ : Set (Fin 3)) := by
  rw [isPowerDominatingSet_empty_iff]
  exact not_isEmpty_of_nonempty (Fin 3)

private lemma mem_setClosedNeighborSet_pathGraph_five_ends (x : Fin 5) :
    x ∈ (pathGraph 5).setClosedNeighborSet ({0, 4} : Set (Fin 5)) ↔ x ≠ 2 := by
  rw [mem_setClosedNeighborSet]
  fin_cases x <;> simp [pathGraph_adj]

/-- Simultaneous forcing witness: from `{0, 4}` in `pathGraph 5`, vertex `1` power-forces `2`. -/
theorem powerForces_pathGraph_five_one_two :
    (pathGraph 5).PowerForces ({0, 4} : Set (Fin 5)) 1 2 := by
  refine ⟨0, ?_⟩
  rw [powerDomStep_zero]
  refine ⟨(mem_setClosedNeighborSet_pathGraph_five_ends 1).mpr (by decide),
    fun h ↦ ((mem_setClosedNeighborSet_pathGraph_five_ends 2).mp h) rfl,
    by simp [pathGraph_adj], fun w hw hwnot ↦ ?_⟩
  rw [mem_setClosedNeighborSet_pathGraph_five_ends] at hwnot
  fin_cases w <;> simp_all [pathGraph_adj]

/-- Simultaneous forcing witness: from `{0, 4}` in `pathGraph 5`, vertex `3` also power-forces
`2`. -/
theorem powerForces_pathGraph_five_three_two :
    (pathGraph 5).PowerForces ({0, 4} : Set (Fin 5)) 3 2 := by
  have himg : (pathGraphRevIso 5 '' ({0, 4} : Set (Fin 5))) = {0, 4} := by
    ext x; fin_cases x <;> simp [pathGraphRevIso]
  have h : (pathGraph 5).PowerForces (pathGraphRevIso 5 '' ({0, 4} : Set (Fin 5)))
      (pathGraphRevIso 5 1) (pathGraphRevIso 5 2) :=
    ((pathGraphRevIso 5).powerForces_iff ({0, 4} : Set (Fin 5)) 1 2).mpr
      powerForces_pathGraph_five_one_two
  rw [himg] at h
  simpa [pathGraphRevIso] using h

private lemma mem_setClosedNeighborSet_pathGraph_four_zero (x : Fin 4) :
    x ∈ (pathGraph 4).setClosedNeighborSet ({0} : Set (Fin 4)) ↔ x = 0 ∨ x = 1 := by
  rw [mem_setClosedNeighborSet]
  fin_cases x <;> simp [pathGraph_adj]

/-- Power-forcing chain witness: `[1, 2, 3]` is a power-forcing chain from `{0}` in
`pathGraph 4`. -/
theorem isPowerForcingChain_pathGraph_four :
    (pathGraph 4).IsPowerForcingChain ({0} : Set (Fin 4)) [1, 2, 3] := by
  have h12 : (pathGraph 4).ZeroForces ((pathGraph 4).powerDomStep {0} 0) 1 2 := by
    rw [powerDomStep_zero]
    refine ⟨(mem_setClosedNeighborSet_pathGraph_four_zero 1).mpr (Or.inr rfl), ?_,
      by simp [pathGraph_adj], fun w hw hwnot ↦ ?_⟩
    · rw [mem_setClosedNeighborSet_pathGraph_four_zero]
      decide
    · rw [mem_setClosedNeighborSet_pathGraph_four_zero] at hwnot
      fin_cases w <;> simp_all [pathGraph_adj]
  have hstep1 : ∀ x : Fin 4,
      x ∈ (pathGraph 4).powerDomStep ({0} : Set (Fin 4)) 1 ↔ x ≠ 3 := by
    intro x
    rw [powerDomStep_succ, mem_zeroForcingStep]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with hx0 | ⟨u, hu⟩
      · rintro rfl
        rw [powerDomStep_zero, mem_setClosedNeighborSet_pathGraph_four_zero] at hx0
        rcases hx0 with h | h <;> cases h
      · rintro rfl
        have hadj : (pathGraph 4).Adj u 3 := hu.2.2.1
        have hu0 : u ∈ (pathGraph 4).powerDomStep ({0} : Set (Fin 4)) 0 := hu.1
        rw [powerDomStep_zero, mem_setClosedNeighborSet_pathGraph_four_zero] at hu0
        rcases hu0 with rfl | rfl <;> simp [pathGraph_adj] at hadj
    · fin_cases x
      · exact Or.inl ((mem_setClosedNeighborSet_pathGraph_four_zero 0).mpr (Or.inl rfl))
      · exact Or.inl ((mem_setClosedNeighborSet_pathGraph_four_zero 1).mpr (Or.inr rfl))
      · exact Or.inr ⟨1, h12⟩
      · exact absurd rfl hx
  have h23 : (pathGraph 4).ZeroForces ((pathGraph 4).powerDomStep {0} 1) 2 3 := by
    refine ⟨(hstep1 2).mpr (by decide), fun h ↦ ((hstep1 3).mp h) rfl,
      by simp [pathGraph_adj], fun w hw hwnot ↦ ?_⟩
    rw [hstep1] at hwnot
    fin_cases w <;> simp_all [pathGraph_adj]
  rw [isPowerForcingChain_cons_cons, isPowerForcingChain_pair]
  exact ⟨⟨0, h12⟩, ⟨1, h23⟩⟩

/-- Exact power domination number witness: `pathGraph 3` has power domination number `1`. -/
theorem powerDomNumber_pathGraph_three : (pathGraph 3).powerDomNumber = 1 := by
  have hle := (pathGraph 3).powerDomNumber_le_of_isPowerDominatingSet
    isPowerDominatingSet_pathGraph_three_singleton_zero
  rw [Set.ncard_singleton] at hle
  exact le_antisymm hle (pathGraph 3).one_le_powerDomNumber

/-- Exact power domination count witness: `pathGraph 3` has `3` power dominating sets of
size `1`. -/
theorem powerDomCount_pathGraph_three_one : (pathGraph 3).powerDomCount 1 = 3 := by
  have h1 : (pathGraph 3).IsPowerDominatingSet ({1} : Set (Fin 3)) := by
    refine IsDominatingSet.isPowerDominatingSet <| isDominatingSet_iff.mpr fun u ↦ ?_
    fin_cases u
    · exact Or.inr ⟨1, Set.mem_singleton 1, by simp [pathGraph_adj]⟩
    · exact Or.inl (Set.mem_singleton 1)
    · exact Or.inr ⟨1, Set.mem_singleton 1, by simp [pathGraph_adj]⟩
  have h2 : (pathGraph 3).IsPowerDominatingSet ({2} : Set (Fin 3)) := by
    have himg : pathGraphRevIso 3 '' ({0} : Set (Fin 3)) = {2} := by
      ext x; fin_cases x <;> simp [pathGraphRevIso]
    simpa [himg] using ((pathGraphRevIso 3).isPowerDominatingSet_image_iff {0}).mpr
      isPowerDominatingSet_pathGraph_three_singleton_zero
  have hsets : (pathGraph 3).powerDominatingSetsOfCard 1 = {{0}, {1}, {2}} := by
    ext S
    simp only [mem_powerDominatingSetsOfCard, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      fin_cases x <;> simp
    · rcases h with rfl | rfl | rfl
      · exact ⟨by simpa using isPowerDominatingSet_pathGraph_three_singleton_zero, by simp⟩
      · exact ⟨by simpa using h1, by simp⟩
      · exact ⟨by simpa using h2, by simp⟩
  rw [powerDomCount_def, hsets, Finset.card_insert_of_notMem (by decide),
    Finset.card_pair (by decide)]

end Witnesses

end SimpleGraph
