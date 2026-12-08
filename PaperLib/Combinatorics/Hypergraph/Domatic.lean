module

public import PaperLib.Combinatorics.Domination.Domatic
public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.Hypergraph.Transversal

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Hypergraph Vertex and Edge Domatic Numbers

Foundational theory of vertex domination, total vertex domination, edge domination, and total edge
domination partitions and domatic numbers on undirected set-based hypergraphs (`Hypergraph V`),
bridged canonically to `SimpleGraph.domaticNumber` and `SimpleGraph.totalDomaticNumber` via the
induced primal graph and line graph. All core definitions and general hypergraph theorems use
set-finiteness hypotheses (`V(H).Finite`, `E(H).Finite`) without `[Fintype]` or `[DecidableEq]`.

## Main declarations

- **Vertex domination & domatic numbers**: `Hypergraph.IsDominatingSet`,
  `Hypergraph.IsTotalDominatingSet`, `Hypergraph.IsDomaticPartition`, `Hypergraph.domaticNumber`,
  `Hypergraph.IsTotalDomaticPartition`, `Hypergraph.totalDomaticNumber` (+ `_def`/`_iff` API).
- **Edge domination & edge-domatic numbers**: `Hypergraph.IsEdgeDominatingSet`,
  `Hypergraph.IsTotalEdgeDominatingSet`, `Hypergraph.IsEdgeDomaticPartition`,
  `Hypergraph.edgeDomaticNumber`, `Hypergraph.IsTotalEdgeDomaticPartition`,
  `Hypergraph.totalEdgeDomaticNumber` (+ `_def`/`_iff` API).
- **Canonical `SimpleGraph` bridges**: `Hypergraph.domaticNumber_eq_primalGraph_induce`,
  `Hypergraph.totalDomaticNumber_eq_primalGraph_induce`, `Hypergraph.domaticNumber_eq_primalGraph`,
  `Hypergraph.totalDomaticNumber_eq_primalGraph`, `Hypergraph.edgeDomaticNumber_eq_lineGraph`,
  `Hypergraph.totalEdgeDomaticNumber_eq_lineGraph`.
- **Bounds, cliques, uniform pigeonhole, covers, `Iso`, and witnesses**: finiteness, attainment,
  and cardinality bounds; pairwise-adjacent/intersecting evaluations; `r > H.order / 2` uniform
  pigeonhole corollaries; `Hypergraph.edgeDomaticNumber_mul_le_size_of_forall_le_ncard`,
  `Hypergraph.edgeDomaticNumber_le_size_div`, vertex-cover constructions of (total) edge-dominating
  sets, `Hypergraph.Iso` invariance, and concrete witnesses on `Fin 3` and `Fin 4`.
-/

public section

namespace Hypergraph

/-! ### 1. Vertex Domination and Domatic Numbers -/

section VertexDefs

variable {V : Type*}

/-- `D ⊆ V(H)` is a **dominating set** of `H` if every vertex in `V(H) \ D` is adjacent to `D`. -/
def IsDominatingSet (H : Hypergraph V) (D : Set V) : Prop :=
  D ⊆ V(H) ∧ ∀ x ∈ V(H) \ D, ∃ y ∈ D, H.Adj x y

/-- Definitional expansion of `Hypergraph.IsDominatingSet`. -/
lemma isDominatingSet_def (H : Hypergraph V) (D : Set V) :
    H.IsDominatingSet D = (D ⊆ V(H) ∧ ∀ x ∈ V(H) \ D, ∃ y ∈ D, H.Adj x y) := (rfl)

/-- Characterization of `Hypergraph.IsDominatingSet`. -/
lemma isDominatingSet_iff (H : Hypergraph V) (D : Set V) :
    H.IsDominatingSet D ↔ D ⊆ V(H) ∧ ∀ x ∈ V(H) \ D, ∃ y ∈ D, H.Adj x y := Iff.rfl

/-- `D ⊆ V(H)` is a **total dominating set** of `H` if every `x ∈ V(H)` has a neighbor in `D`. -/
def IsTotalDominatingSet (H : Hypergraph V) (D : Set V) : Prop :=
  D ⊆ V(H) ∧ ∀ x ∈ V(H), ∃ y ∈ D, y ∈ H.neighborSet x

/-- Definitional expansion of `Hypergraph.IsTotalDominatingSet`. -/
lemma isTotalDominatingSet_def (H : Hypergraph V) (D : Set V) :
    H.IsTotalDominatingSet D = (D ⊆ V(H) ∧ ∀ x ∈ V(H), ∃ y ∈ D, y ∈ H.neighborSet x) := (rfl)

/-- Characterization of `Hypergraph.IsTotalDominatingSet`. -/
lemma isTotalDominatingSet_iff (H : Hypergraph V) (D : Set V) :
    H.IsTotalDominatingSet D ↔ D ⊆ V(H) ∧ ∀ x ∈ V(H), ∃ y ∈ D, y ∈ H.neighborSet x := Iff.rfl

/-- Every total dominating set of `H` is a dominating set of `H`. -/
lemma IsTotalDominatingSet.isDominatingSet {H : Hypergraph V} {D : Set V}
    (hD : H.IsTotalDominatingSet D) : H.IsDominatingSet D := by
  rw [isTotalDominatingSet_iff] at hD
  refine ⟨hD.1, fun x hx ↦ ?_⟩
  obtain ⟨y, hyD, hyN⟩ := hD.2 x hx.1
  exact ⟨y, hyD, (mem_neighborSet_iff.mp hyN).2⟩

/-- `P` is a **domatic partition** of `H` if it partitions `V(H)` into dominating sets of `H`. -/
def IsDomaticPartition (H : Hypergraph V) (P : Set (Set V)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = V(H) ∧ ∀ A ∈ P, H.IsDominatingSet A

/-- Definitional expansion of `Hypergraph.IsDomaticPartition`. -/
lemma isDomaticPartition_def (H : Hypergraph V) (P : Set (Set V)) :
    H.IsDomaticPartition P = ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = V(H) ∧
      ∀ A ∈ P, H.IsDominatingSet A) := (rfl)

/-- Characterization of `Hypergraph.IsDomaticPartition`. -/
lemma isDomaticPartition_iff (H : Hypergraph V) (P : Set (Set V)) :
    H.IsDomaticPartition P ↔ (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = V(H) ∧
      ∀ A ∈ P, H.IsDominatingSet A := Iff.rfl

/-- The **domatic number** $d(H)$: supremum of `P.ncard` over finite domatic partitions of `H`. -/
noncomputable def domaticNumber (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | ∃ P : Set (Set V), P.Finite ∧ H.IsDomaticPartition P ∧ P.ncard = k}

/-- Definitional expansion of `Hypergraph.domaticNumber`. -/
lemma domaticNumber_def (H : Hypergraph V) :
    H.domaticNumber =
      sSup {k : ℕ | ∃ P : Set (Set V), P.Finite ∧ H.IsDomaticPartition P ∧ P.ncard = k} := (rfl)

/-- `P` is a **total domatic partition** of `H` if it partitions `V(H)` into total dominating
sets of `H`. -/
def IsTotalDomaticPartition (H : Hypergraph V) (P : Set (Set V)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = V(H) ∧ ∀ A ∈ P, H.IsTotalDominatingSet A

/-- Definitional expansion of `Hypergraph.IsTotalDomaticPartition`. -/
lemma isTotalDomaticPartition_def (H : Hypergraph V) (P : Set (Set V)) :
    H.IsTotalDomaticPartition P = ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = V(H) ∧
      ∀ A ∈ P, H.IsTotalDominatingSet A) := (rfl)

/-- Characterization of `Hypergraph.IsTotalDomaticPartition`. -/
lemma isTotalDomaticPartition_iff (H : Hypergraph V) (P : Set (Set V)) :
    H.IsTotalDomaticPartition P ↔ (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = V(H) ∧
      ∀ A ∈ P, H.IsTotalDominatingSet A := Iff.rfl

/-- Every total domatic partition of `H` is a domatic partition of `H`. -/
lemma IsTotalDomaticPartition.isDomaticPartition {H : Hypergraph V} {P : Set (Set V)}
    (hP : H.IsTotalDomaticPartition P) : H.IsDomaticPartition P := by
  rw [isTotalDomaticPartition_iff] at hP
  exact ⟨hP.1, hP.2.1, hP.2.2.1, fun A hA ↦ (hP.2.2.2 A hA).isDominatingSet⟩

/-- The **total domatic number** $d_t(H)$: supremum of `P.ncard` over finite total domatic
partitions of `H`. -/
noncomputable def totalDomaticNumber (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | ∃ P : Set (Set V), P.Finite ∧ H.IsTotalDomaticPartition P ∧ P.ncard = k}

/-- Definitional expansion of `Hypergraph.totalDomaticNumber`. -/
lemma totalDomaticNumber_def (H : Hypergraph V) :
    H.totalDomaticNumber =
      sSup {k : ℕ | ∃ P : Set (Set V), P.Finite ∧ H.IsTotalDomaticPartition P ∧ P.ncard = k} :=
  (rfl)

end VertexDefs

/-! ### 2. Edge Domination and Edge-Domatic Numbers -/

section EdgeDefs

variable {V : Type*}

/-- `D ⊆ E(H)` is an **edge-dominating set** of `H` if every `e ∈ E(H) \ D` is edge-adjacent to
some hyperedge in `D`. -/
def IsEdgeDominatingSet (H : Hypergraph V) (D : Set (Set V)) : Prop :=
  D ⊆ E(H) ∧ ∀ e ∈ E(H) \ D, ∃ f ∈ D, H.EAdj e f

/-- Definitional expansion of `Hypergraph.IsEdgeDominatingSet`. -/
lemma isEdgeDominatingSet_def (H : Hypergraph V) (D : Set (Set V)) :
    H.IsEdgeDominatingSet D = (D ⊆ E(H) ∧ ∀ e ∈ E(H) \ D, ∃ f ∈ D, H.EAdj e f) := (rfl)

/-- Characterization of `Hypergraph.IsEdgeDominatingSet`. -/
lemma isEdgeDominatingSet_iff (H : Hypergraph V) (D : Set (Set V)) :
    H.IsEdgeDominatingSet D ↔ D ⊆ E(H) ∧ ∀ e ∈ E(H) \ D, ∃ f ∈ D, H.EAdj e f := Iff.rfl

/-- `D ⊆ E(H)` is a **total edge-dominating set** of `H` if every `e ∈ E(H)` is edge-adjacent to
some distinct hyperedge in `D`. -/
def IsTotalEdgeDominatingSet (H : Hypergraph V) (D : Set (Set V)) : Prop :=
  D ⊆ E(H) ∧ ∀ e ∈ E(H), ∃ f ∈ D, f ≠ e ∧ H.EAdj e f

/-- Definitional expansion of `Hypergraph.IsTotalEdgeDominatingSet`. -/
lemma isTotalEdgeDominatingSet_def (H : Hypergraph V) (D : Set (Set V)) :
    H.IsTotalEdgeDominatingSet D = (D ⊆ E(H) ∧ ∀ e ∈ E(H), ∃ f ∈ D, f ≠ e ∧ H.EAdj e f) := (rfl)

/-- Characterization of `Hypergraph.IsTotalEdgeDominatingSet`. -/
lemma isTotalEdgeDominatingSet_iff (H : Hypergraph V) (D : Set (Set V)) :
    H.IsTotalEdgeDominatingSet D ↔ D ⊆ E(H) ∧ ∀ e ∈ E(H), ∃ f ∈ D, f ≠ e ∧ H.EAdj e f := Iff.rfl

/-- Every total edge-dominating set of `H` is an edge-dominating set of `H`. -/
lemma IsTotalEdgeDominatingSet.isEdgeDominatingSet {H : Hypergraph V} {D : Set (Set V)}
    (hD : H.IsTotalEdgeDominatingSet D) : H.IsEdgeDominatingSet D := by
  rw [isTotalEdgeDominatingSet_iff] at hD
  refine ⟨hD.1, fun e he ↦ ?_⟩
  obtain ⟨f, hfD, -, hadj⟩ := hD.2 e he.1
  exact ⟨f, hfD, hadj⟩

/-- `P` is an **edge-domatic partition** of `H` if it partitions `E(H)` into edge-dominating sets
of `H`. -/
def IsEdgeDomaticPartition (H : Hypergraph V) (P : Set (Set (Set V))) : Prop :=
  (∀ C ∈ P, C.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = E(H) ∧ ∀ C ∈ P, H.IsEdgeDominatingSet C

/-- Definitional expansion of `Hypergraph.IsEdgeDomaticPartition`. -/
lemma isEdgeDomaticPartition_def (H : Hypergraph V) (P : Set (Set (Set V))) :
    H.IsEdgeDomaticPartition P = ((∀ C ∈ P, C.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = E(H) ∧
      ∀ C ∈ P, H.IsEdgeDominatingSet C) := (rfl)

/-- Characterization of `Hypergraph.IsEdgeDomaticPartition`. -/
lemma isEdgeDomaticPartition_iff (H : Hypergraph V) (P : Set (Set (Set V))) :
    H.IsEdgeDomaticPartition P ↔ (∀ C ∈ P, C.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = E(H) ∧
      ∀ C ∈ P, H.IsEdgeDominatingSet C := Iff.rfl

/-- The **edge-domatic number** $\mathrm{ed}(H)$: supremum of `P.ncard` over finite edge-domatic
partitions of `H`. -/
noncomputable def edgeDomaticNumber (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | ∃ P : Set (Set (Set V)), P.Finite ∧ H.IsEdgeDomaticPartition P ∧ P.ncard = k}

/-- Definitional expansion of `Hypergraph.edgeDomaticNumber`. -/
lemma edgeDomaticNumber_def (H : Hypergraph V) :
    H.edgeDomaticNumber =
      sSup {k : ℕ | ∃ P : Set (Set (Set V)), P.Finite ∧ H.IsEdgeDomaticPartition P ∧
        P.ncard = k} := (rfl)

/-- `P` is a **total edge-domatic partition** of `H` if it partitions `E(H)` into total
edge-dominating sets of `H`. -/
def IsTotalEdgeDomaticPartition (H : Hypergraph V) (P : Set (Set (Set V))) : Prop :=
  (∀ C ∈ P, C.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = E(H) ∧
    ∀ C ∈ P, H.IsTotalEdgeDominatingSet C

/-- Definitional expansion of `Hypergraph.IsTotalEdgeDomaticPartition`. -/
lemma isTotalEdgeDomaticPartition_def (H : Hypergraph V) (P : Set (Set (Set V))) :
    H.IsTotalEdgeDomaticPartition P = ((∀ C ∈ P, C.Nonempty) ∧ P.PairwiseDisjoint id ∧
      ⋃₀ P = E(H) ∧ ∀ C ∈ P, H.IsTotalEdgeDominatingSet C) := (rfl)

/-- Characterization of `Hypergraph.IsTotalEdgeDomaticPartition`. -/
lemma isTotalEdgeDomaticPartition_iff (H : Hypergraph V) (P : Set (Set (Set V))) :
    H.IsTotalEdgeDomaticPartition P ↔ (∀ C ∈ P, C.Nonempty) ∧ P.PairwiseDisjoint id ∧
      ⋃₀ P = E(H) ∧ ∀ C ∈ P, H.IsTotalEdgeDominatingSet C := Iff.rfl

/-- Every total edge-domatic partition of `H` is an edge-domatic partition of `H`. -/
lemma IsTotalEdgeDomaticPartition.isEdgeDomaticPartition {H : Hypergraph V}
    {P : Set (Set (Set V))} (hP : H.IsTotalEdgeDomaticPartition P) :
    H.IsEdgeDomaticPartition P := by
  rw [isTotalEdgeDomaticPartition_iff] at hP
  exact ⟨hP.1, hP.2.1, hP.2.2.1, fun C hC ↦ (hP.2.2.2 C hC).isEdgeDominatingSet⟩

/-- The **total edge-domatic number** $\mathrm{ed}_t(H)$: supremum of `P.ncard` over finite total
edge-domatic partitions of `H`. -/
noncomputable def totalEdgeDomaticNumber (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | ∃ P : Set (Set (Set V)), P.Finite ∧ H.IsTotalEdgeDomaticPartition P ∧
    P.ncard = k}

/-- Definitional expansion of `Hypergraph.totalEdgeDomaticNumber`. -/
lemma totalEdgeDomaticNumber_def (H : Hypergraph V) :
    H.totalEdgeDomaticNumber =
      sSup {k : ℕ | ∃ P : Set (Set (Set V)), P.Finite ∧ H.IsTotalEdgeDomaticPartition P ∧
        P.ncard = k} := (rfl)

end EdgeDefs

/-! ### 3. Partition Equivalence and Canonical `SimpleGraph` Bridges -/

section SimpleGraphBridges

variable {V : Type*}

private lemma finite_of_sUnion_eq {α : Type*} {S : Set α} (hS : S.Finite) {P : Set (Set α)}
    (hun : ⋃₀ P = S) : P.Finite :=
  hS.powerset.subset fun _ hA ↦ (Set.subset_sUnion_of_mem hA).trans hun.subset

private lemma ncard_eq_fintype_card {α : Type*} (S : Set α) [Fintype S] :
    S.ncard = Fintype.card S := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private lemma setPartition_cardSet_eq_finpartition {α : Type*} {S : Set α} [Fintype S]
    [DecidableEq S] {Q : Set α → Prop} {Q' : Set S → Prop}
    (hQ : ∀ A : Set α, A ⊆ S → (Q A ↔ Q' ((Subtype.val : S → α) ⁻¹' A))) :
    {k : ℕ | ∃ P : Set (Set α), P.Finite ∧
        ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S ∧ ∀ A ∈ P, Q A) ∧
        P.ncard = k} =
      {k : ℕ | ∃ π : Finpartition (Finset.univ : Finset S),
        (∀ B ∈ π.parts, Q' (B : Set S)) ∧ π.parts.card = k} := by
  classical
  ext k; constructor
  · rintro ⟨P, hPfin, ⟨hne, hdisj, hun, hQP⟩, hk⟩
    let toF : Set α → Finset S := fun A ↦ Finset.univ.filter fun x : S ↦ (x : α) ∈ A
    have hsub : ∀ A ∈ P, A ⊆ S := fun A hA ↦ (Set.subset_sUnion_of_mem hA).trans hun.subset
    have hinj : Set.InjOn toF P := fun A₁ hA₁ A₂ hA₂ heq ↦ by
      ext a; constructor <;> intro ha
      · have hx : ⟨a, hsub A₁ hA₁ ha⟩ ∈ toF A₁ := by simp [toF, ha]
        rw [heq] at hx; simpa [toF] using hx
      · have hx : ⟨a, hsub A₂ hA₂ ha⟩ ∈ toF A₂ := by simp [toF, ha]
        rw [← heq] at hx; simpa [toF] using hx
    let parts : Finset (Finset S) := hPfin.toFinset.image toF
    let π : Finpartition (Finset.univ : Finset S) := Finpartition.ofExistsUnique parts
      (fun _ _ ↦ Finset.subset_univ _)
      (fun x _ ↦ by
        have hxU : (x : α) ∈ ⋃₀ P := hun.symm ▸ x.2
        obtain ⟨A, hAP, hxA⟩ := Set.mem_sUnion.mp hxU
        refine ⟨toF A, ⟨Finset.mem_image.mpr ⟨A, hPfin.mem_toFinset.mpr hAP, rfl⟩,
          by simp [toF, hxA]⟩, fun B ⟨hB, hxB⟩ ↦ ?_⟩
        obtain ⟨A', hA'f, rfl⟩ := Finset.mem_image.mp hB
        rw [hdisj.eq (hPfin.mem_toFinset.mp hA'f) hAP
          (Set.not_disjoint_iff.mpr ⟨x.1, by simpa [toF] using hxB, hxA⟩)])
      (fun hbot ↦ by
        obtain ⟨A, hAf, hAeq⟩ := Finset.mem_image.mp hbot
        have hAP : A ∈ P := hPfin.mem_toFinset.mp hAf
        obtain ⟨a, haA⟩ := hne A hAP
        have hx : ⟨a, hsub A hAP haA⟩ ∈ toF A := by simp [toF, haA]
        rw [hAeq] at hx; exact Finset.notMem_empty _ hx)
    refine ⟨π, fun B hB ↦ ?_, ?_⟩
    · obtain ⟨A, hAf, rfl⟩ := Finset.mem_image.mp hB
      have hAP : A ∈ P := hPfin.mem_toFinset.mp hAf
      have hcoe : (toF A : Set S) = (Subtype.val : S → α) ⁻¹' A := by ext x; simp [toF]
      exact hcoe ▸ (hQ A (hsub A hAP)).mp (hQP A hAP)
    · change parts.card = k
      rw [Finset.card_image_of_injOn (fun _ h₁ _ h₂ h ↦
        hinj (hPfin.mem_toFinset.mp h₁) (hPfin.mem_toFinset.mp h₂) h),
        ← Set.ncard_eq_toFinset_card P hPfin, hk]
  · rintro ⟨π, hQπ, hk⟩
    let toS : Finset S → Set α := fun B ↦ (Subtype.val : S → α) '' (B : Set S)
    have hinj : Function.Injective toS := fun _ _ h ↦
      Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective h)
    refine ⟨toS '' (π.parts : Set (Finset S)), (π.parts.finite_toSet).image toS,
      ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨B, hB, rfl⟩
      exact (Finset.coe_nonempty.mpr (π.nonempty_of_mem_parts hB)).image _
    · rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
      exact Set.disjoint_image_of_injective Subtype.val_injective
        (Finset.disjoint_coe.mpr (π.disjoint hB₁ hB₂ fun h ↦ hne (congrArg toS h)))
    · ext a
      simp only [Set.mem_sUnion, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and, toS]
      refine ⟨fun ⟨_, _, x, _, hx⟩ ↦ hx ▸ x.2, fun ha ↦ ?_⟩
      obtain ⟨B, hB, hxB⟩ := π.exists_mem (Finset.mem_univ ⟨a, ha⟩)
      exact ⟨B, hB, ⟨a, ha⟩, hxB, rfl⟩
    · rintro _ ⟨B, hB, rfl⟩
      rw [hQ (toS B) (by rintro _ ⟨x, -, rfl⟩; exact x.2),
        Set.preimage_image_eq _ Subtype.val_injective]
      exact hQπ B hB
    · rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hk]

private lemma isDominatingSet_iff_primalGraph_induce (H : Hypergraph V) {A : Set V}
    (hsub : A ⊆ V(H)) :
    H.IsDominatingSet A ↔
      (H.primalGraph.comap (Subtype.val : V(H) → V)).IsDominatingSet
        ((Subtype.val : V(H) → V) ⁻¹' A) := by
  rw [isDominatingSet_iff, SimpleGraph.isDominatingSet_iff]
  refine ⟨fun ⟨_, hdom⟩ u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_,
    fun hdom ↦ ⟨hsub, fun x hx ↦ ?_⟩⟩
  · obtain ⟨y, hyA, hadj⟩ := hdom u.1 ⟨u.2, hu⟩
    exact ⟨⟨y, hsub hyA⟩, hyA, ⟨fun h ↦ hu (show u.1 ∈ A from h.symm ▸ hyA), hadj⟩⟩
  · obtain ⟨v, hvA, hadj⟩ := (hdom ⟨x, hx.1⟩).resolve_left hx.2
    exact ⟨v.1, hvA, hadj.2⟩

private lemma isTotalDominatingSet_iff_primalGraph_induce (H : Hypergraph V) {A : Set V}
    (hsub : A ⊆ V(H)) :
    H.IsTotalDominatingSet A ↔
      PaperLib.SimpleGraph.IsTotalDominatingSet
        (H.primalGraph.comap (Subtype.val : V(H) → V))
        ((Subtype.val : V(H) → V) ⁻¹' A) := by
  rw [isTotalDominatingSet_iff, PaperLib.SimpleGraph.isTotalDominatingSet_iff]
  refine ⟨fun ⟨_, hdom⟩ u ↦ ?_, fun hdom ↦ ⟨hsub, fun x hx ↦ ?_⟩⟩
  · obtain ⟨y, hyA, hyN⟩ := hdom u.1 u.2
    rw [mem_neighborSet_iff] at hyN
    exact ⟨⟨y, hsub hyA⟩, hyA, ⟨hyN.1.symm, hyN.2⟩⟩
  · obtain ⟨v, hvA, hadj⟩ := hdom ⟨x, hx⟩
    exact ⟨v.1, hvA, mem_neighborSet_iff.mpr ⟨hadj.1.symm, hadj.2⟩⟩

private lemma isEdgeDominatingSet_iff_lineGraph (H : Hypergraph V) {C : Set (Set V)}
    (hsub : C ⊆ E(H)) :
    H.IsEdgeDominatingSet C ↔
      H.lineGraph.IsDominatingSet ((Subtype.val : E(H) → Set V) ⁻¹' C) := by
  rw [isEdgeDominatingSet_iff, SimpleGraph.isDominatingSet_iff]
  refine ⟨fun ⟨_, hdom⟩ e ↦ or_iff_not_imp_left.mpr fun he ↦ ?_,
    fun hdom ↦ ⟨hsub, fun e he ↦ ?_⟩⟩
  · obtain ⟨f, hfC, hadj⟩ := hdom e.1 ⟨e.2, he⟩
    exact ⟨⟨f, hsub hfC⟩, hfC, lineGraph_adj.mpr
      ⟨fun h ↦ he (show e.1 ∈ C from (congrArg Subtype.val h).symm ▸ hfC),
        hadj.inter_nonempty⟩⟩
  · obtain ⟨f, hfC, hadj⟩ := (hdom ⟨e, he.1⟩).resolve_left he.2
    exact ⟨f.1, hfC, ⟨he.1, f.2, Set.inter_nonempty.mp (lineGraph_adj.mp hadj).2⟩⟩

private lemma isTotalEdgeDominatingSet_iff_lineGraph (H : Hypergraph V) {C : Set (Set V)}
    (hsub : C ⊆ E(H)) :
    H.IsTotalEdgeDominatingSet C ↔
      PaperLib.SimpleGraph.IsTotalDominatingSet H.lineGraph
        ((Subtype.val : E(H) → Set V) ⁻¹' C) := by
  rw [isTotalEdgeDominatingSet_iff, PaperLib.SimpleGraph.isTotalDominatingSet_iff]
  refine ⟨fun ⟨_, hdom⟩ e ↦ ?_, fun hdom ↦ ⟨hsub, fun e he ↦ ?_⟩⟩
  · obtain ⟨f, hfC, hfe, hadj⟩ := hdom e.1 e.2
    exact ⟨⟨f, hsub hfC⟩, hfC, lineGraph_adj.mpr ⟨fun h ↦ hfe (congrArg Subtype.val h).symm,
      hadj.inter_nonempty⟩⟩
  · obtain ⟨f, hfC, hadj⟩ := hdom ⟨e, he⟩
    exact ⟨f.1, hfC, fun h ↦ (lineGraph_adj.mp hadj).1 (Subtype.ext h.symm),
      ⟨he, f.2, Set.inter_nonempty.mp (lineGraph_adj.mp hadj).2⟩⟩

/-- Canonical vertex bridge: `H.domaticNumber` equals `SimpleGraph.domaticNumber` of the induced
primal graph on `V(H)`. -/
theorem domaticNumber_eq_primalGraph_induce (H : Hypergraph V) [Fintype V(H)] :
    H.domaticNumber = (H.primalGraph.comap (Subtype.val : V(H) → V)).domaticNumber := by
  classical
  rw [domaticNumber_def, SimpleGraph.domaticNumber_def]
  simp only [isDomaticPartition_iff, SimpleGraph.isDomaticPartition_iff]
  exact congrArg sSup (setPartition_cardSet_eq_finpartition fun _ hsub ↦
    H.isDominatingSet_iff_primalGraph_induce hsub)

/-- Canonical total vertex bridge: `H.totalDomaticNumber` equals `SimpleGraph.totalDomaticNumber`
of the induced primal graph on `V(H)`. -/
theorem totalDomaticNumber_eq_primalGraph_induce (H : Hypergraph V) [Fintype V(H)] :
    H.totalDomaticNumber = (H.primalGraph.comap (Subtype.val : V(H) → V)).totalDomaticNumber := by
  classical
  rw [totalDomaticNumber_def, SimpleGraph.totalDomaticNumber_def]
  simp only [isTotalDomaticPartition_iff, SimpleGraph.isTotalDomaticPartition_iff]
  exact congrArg sSup (setPartition_cardSet_eq_finpartition fun _ hsub ↦
    H.isTotalDominatingSet_iff_primalGraph_induce hsub)

private def primalInduceUnivIso (H : Hypergraph V) (hspan : V(H) = Set.univ) :
    H.primalGraph.comap (Subtype.val : V(H) → V) ≃g H.primalGraph where
  toFun u := u.1
  invFun v := ⟨v, hspan.symm ▸ Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Spanning vertex bridge: if `V(H) = Set.univ`, `H.domaticNumber = H.primalGraph.domaticNumber`.
-/
theorem domaticNumber_eq_primalGraph [Fintype V] (H : Hypergraph V) (hspan : V(H) = Set.univ) :
    H.domaticNumber = H.primalGraph.domaticNumber := by
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  rw [H.domaticNumber_eq_primalGraph_induce, (H.primalInduceUnivIso hspan).domaticNumber_eq]

/-- Spanning total vertex bridge: if `V(H) = Set.univ`,
`H.totalDomaticNumber = H.primalGraph.totalDomaticNumber`. -/
theorem totalDomaticNumber_eq_primalGraph [Fintype V] (H : Hypergraph V)
    (hspan : V(H) = Set.univ) : H.totalDomaticNumber = H.primalGraph.totalDomaticNumber := by
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  rw [H.totalDomaticNumber_eq_primalGraph_induce,
    (H.primalInduceUnivIso hspan).totalDomaticNumber_eq]

/-- Canonical edge bridge: `H.edgeDomaticNumber` equals `H.lineGraph.domaticNumber`. -/
theorem edgeDomaticNumber_eq_lineGraph (H : Hypergraph V) [Fintype E(H)] :
    H.edgeDomaticNumber = H.lineGraph.domaticNumber := by
  classical
  rw [edgeDomaticNumber_def, SimpleGraph.domaticNumber_def]
  simp only [isEdgeDomaticPartition_iff, SimpleGraph.isDomaticPartition_iff]
  exact congrArg sSup (setPartition_cardSet_eq_finpartition fun _ hsub ↦
    H.isEdgeDominatingSet_iff_lineGraph hsub)

/-- Canonical total edge bridge: `H.totalEdgeDomaticNumber` equals
`H.lineGraph.totalDomaticNumber`. -/
theorem totalEdgeDomaticNumber_eq_lineGraph (H : Hypergraph V) [Fintype E(H)] :
    H.totalEdgeDomaticNumber = H.lineGraph.totalDomaticNumber := by
  classical
  rw [totalEdgeDomaticNumber_def, SimpleGraph.totalDomaticNumber_def]
  simp only [isTotalEdgeDomaticPartition_iff, SimpleGraph.isTotalDomaticPartition_iff]
  exact congrArg sSup (setPartition_cardSet_eq_finpartition fun _ hsub ↦
    H.isTotalEdgeDominatingSet_iff_lineGraph hsub)

end SimpleGraphBridges

/-! ### 4. Finiteness, Attainment, Bounds, Cliques, and Uniform Pigeonhole Corollaries -/

section GeneralTheorems

variable {V : Type*}

private lemma bddAbove_setPartition_ncard {α : Type*} {S : Set α} (hS : S.Finite)
    {Q : Set α → Prop} :
    BddAbove {k : ℕ | ∃ P : Set (Set α), P.Finite ∧
      ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S ∧ ∀ A ∈ P, Q A) ∧
      P.ncard = k} :=
  ⟨S.powerset.ncard, fun _ ⟨_, _, ⟨_, _, hun, _⟩, hk⟩ ↦
    hk ▸ Set.ncard_le_ncard
      (fun _ hA ↦ (Set.subset_sUnion_of_mem hA).trans hun.subset) hS.powerset⟩

/-- Every domatic partition of a finite-vertex hypergraph is finite. -/
lemma IsDomaticPartition.finite {H : Hypergraph V} {P : Set (Set V)}
    (hP : H.IsDomaticPartition P) (hV : V(H).Finite) : P.Finite :=
  finite_of_sUnion_eq hV ((isDomaticPartition_iff H P).mp hP).2.2.1

/-- Any domatic partition of a finite-vertex hypergraph has `P.ncard ≤ H.domaticNumber`. -/
lemma IsDomaticPartition.ncard_le_domaticNumber {H : Hypergraph V} {P : Set (Set V)}
    (hP : H.IsDomaticPartition P) (hV : V(H).Finite) : P.ncard ≤ H.domaticNumber := by
  rw [domaticNumber_def]; exact le_csSup (bddAbove_setPartition_ncard hV) ⟨P, hP.finite hV, hP, rfl⟩

/-- For a finite-vertex hypergraph, `H.domaticNumber ≤ H.order`. -/
theorem domaticNumber_le_order {H : Hypergraph V} (hV : V(H).Finite) :
    H.domaticNumber ≤ H.order := by
  let _ := hV.fintype
  rw [H.domaticNumber_eq_primalGraph_induce, order_def, ncard_eq_fintype_card]
  exact (H.primalGraph.comap (Subtype.val : V(H) → V)).domaticNumber_le_card

/-- Every finite-vertex hypergraph admits a finite domatic partition of size `H.domaticNumber`. -/
theorem exists_isDomaticPartition_ncard_eq_domaticNumber {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ P : Set (Set V), P.Finite ∧ H.IsDomaticPartition P ∧ P.ncard = H.domaticNumber := by
  rw [domaticNumber_def]
  refine Nat.sSup_mem ?_ (bddAbove_setPartition_ncard hV)
  by_cases hne : V(H).Nonempty
  · exact ⟨({V(H)} : Set (Set V)).ncard, {V(H)}, Set.finite_singleton _,
      ⟨by simpa, Set.pairwiseDisjoint_singleton _ _, Set.sUnion_singleton _,
        fun _ hA ↦ hA ▸ ⟨Set.Subset.rfl, fun _ hx ↦ (hx.2 hx.1).elim⟩⟩, rfl⟩
  · have hemp : V(H) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact ⟨(∅ : Set (Set V)).ncard, ∅, Set.finite_empty, by simp [hemp], rfl⟩

/-- Every total domatic partition of a finite-vertex hypergraph is finite. -/
lemma IsTotalDomaticPartition.finite {H : Hypergraph V} {P : Set (Set V)}
    (hP : H.IsTotalDomaticPartition P) (hV : V(H).Finite) : P.Finite :=
  hP.isDomaticPartition.finite hV

/-- Any total domatic partition has `P.ncard ≤ H.totalDomaticNumber`. -/
lemma IsTotalDomaticPartition.ncard_le_totalDomaticNumber {H : Hypergraph V} {P : Set (Set V)}
    (hP : H.IsTotalDomaticPartition P) (hV : V(H).Finite) : P.ncard ≤ H.totalDomaticNumber := by
  rw [totalDomaticNumber_def]
  exact le_csSup (bddAbove_setPartition_ncard hV) ⟨P, hP.finite hV, hP, rfl⟩

/-- For a finite-vertex hypergraph, `2 * H.totalDomaticNumber ≤ H.order`. -/
theorem two_mul_totalDomaticNumber_le_order {H : Hypergraph V} (hV : V(H).Finite) :
    2 * H.totalDomaticNumber ≤ H.order := by
  let _ := hV.fintype
  rw [H.totalDomaticNumber_eq_primalGraph_induce, order_def, ncard_eq_fintype_card]
  exact (H.primalGraph.comap (Subtype.val : V(H) → V)).two_mul_totalDomaticNumber_le_card

/-- For a finite-vertex hypergraph, `H.totalDomaticNumber ≤ H.domaticNumber`. -/
theorem totalDomaticNumber_le_domaticNumber {H : Hypergraph V} (hV : V(H).Finite) :
    H.totalDomaticNumber ≤ H.domaticNumber := by
  let _ := hV.fintype
  rw [H.totalDomaticNumber_eq_primalGraph_induce, H.domaticNumber_eq_primalGraph_induce]
  exact (H.primalGraph.comap (Subtype.val : V(H) → V)).totalDomaticNumber_le_domaticNumber

/-- Every edge-domatic partition of a finite-edge hypergraph is finite. -/
lemma IsEdgeDomaticPartition.finite {H : Hypergraph V} {P : Set (Set (Set V))}
    (hP : H.IsEdgeDomaticPartition P) (hE : E(H).Finite) : P.Finite :=
  finite_of_sUnion_eq hE ((isEdgeDomaticPartition_iff H P).mp hP).2.2.1

/-- Any edge-domatic partition has `P.ncard ≤ H.edgeDomaticNumber`. -/
lemma IsEdgeDomaticPartition.ncard_le_edgeDomaticNumber {H : Hypergraph V} {P : Set (Set (Set V))}
    (hP : H.IsEdgeDomaticPartition P) (hE : E(H).Finite) : P.ncard ≤ H.edgeDomaticNumber := by
  rw [edgeDomaticNumber_def]
  exact le_csSup (bddAbove_setPartition_ncard hE) ⟨P, hP.finite hE, hP, rfl⟩

/-- For a finite-edge hypergraph, `H.edgeDomaticNumber ≤ H.size`. -/
theorem edgeDomaticNumber_le_size {H : Hypergraph V} (hE : E(H).Finite) :
    H.edgeDomaticNumber ≤ H.size := by
  let _ := hE.fintype
  rw [H.edgeDomaticNumber_eq_lineGraph, size_def, ncard_eq_fintype_card]
  exact H.lineGraph.domaticNumber_le_card

/-- Every finite-edge hypergraph admits an edge-domatic partition of size `H.edgeDomaticNumber`.
-/
theorem exists_isEdgeDomaticPartition_ncard_eq_edgeDomaticNumber {H : Hypergraph V}
    (hE : E(H).Finite) :
    ∃ P : Set (Set (Set V)), P.Finite ∧ H.IsEdgeDomaticPartition P ∧
      P.ncard = H.edgeDomaticNumber := by
  rw [edgeDomaticNumber_def]
  refine Nat.sSup_mem ?_ (bddAbove_setPartition_ncard hE)
  by_cases hne : E(H).Nonempty
  · exact ⟨({E(H)} : Set (Set (Set V))).ncard, {E(H)}, Set.finite_singleton _,
      ⟨by simpa, Set.pairwiseDisjoint_singleton _ _, Set.sUnion_singleton _,
        fun _ hC ↦ hC ▸ ⟨Set.Subset.rfl, fun _ he ↦ (he.2 he.1).elim⟩⟩, rfl⟩
  · have hemp : E(H) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact ⟨(∅ : Set (Set (Set V))).ncard, ∅, Set.finite_empty, by simp [hemp], rfl⟩

/-- Every total edge-domatic partition of a finite-edge hypergraph is finite. -/
lemma IsTotalEdgeDomaticPartition.finite {H : Hypergraph V} {P : Set (Set (Set V))}
    (hP : H.IsTotalEdgeDomaticPartition P) (hE : E(H).Finite) : P.Finite :=
  hP.isEdgeDomaticPartition.finite hE

/-- Any total edge-domatic partition has `P.ncard ≤ H.totalEdgeDomaticNumber`. -/
lemma IsTotalEdgeDomaticPartition.ncard_le_totalEdgeDomaticNumber {H : Hypergraph V}
    {P : Set (Set (Set V))} (hP : H.IsTotalEdgeDomaticPartition P) (hE : E(H).Finite) :
    P.ncard ≤ H.totalEdgeDomaticNumber := by
  rw [totalEdgeDomaticNumber_def]
  exact le_csSup (bddAbove_setPartition_ncard hE) ⟨P, hP.finite hE, hP, rfl⟩

/-- For a finite-edge hypergraph, `2 * H.totalEdgeDomaticNumber ≤ H.size`. -/
theorem two_mul_totalEdgeDomaticNumber_le_size {H : Hypergraph V} (hE : E(H).Finite) :
    2 * H.totalEdgeDomaticNumber ≤ H.size := by
  let _ := hE.fintype
  rw [H.totalEdgeDomaticNumber_eq_lineGraph, size_def, ncard_eq_fintype_card]
  exact H.lineGraph.two_mul_totalDomaticNumber_le_card

/-- For a finite-edge hypergraph, `H.totalEdgeDomaticNumber ≤ H.edgeDomaticNumber`. -/
theorem totalEdgeDomaticNumber_le_edgeDomaticNumber {H : Hypergraph V} (hE : E(H).Finite) :
    H.totalEdgeDomaticNumber ≤ H.edgeDomaticNumber := by
  let _ := hE.fintype
  rw [H.totalEdgeDomaticNumber_eq_lineGraph, H.edgeDomaticNumber_eq_lineGraph]
  exact H.lineGraph.totalDomaticNumber_le_domaticNumber

private lemma primalGraph_induce_eq_top_of_pairwise_adj {H : Hypergraph V}
    (hadj : ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → H.Adj x y) :
    H.primalGraph.comap (Subtype.val : V(H) → V) = ⊤ := by
  ext u v
  simp only [SimpleGraph.comap_adj, primalGraph_adj, SimpleGraph.top_adj, ne_eq,
    Subtype.coe_ne_coe]
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, hadj u.1 u.2 v.1 v.2 (Subtype.coe_ne_coe.mpr hne)⟩⟩

private lemma lineGraph_eq_top_of_pairwise_inter {H : Hypergraph V}
    (hinter : ∀ e ∈ E(H), ∀ f ∈ E(H), e ≠ f → (e ∩ f).Nonempty) : H.lineGraph = ⊤ := by
  ext e f
  simp only [lineGraph_adj, SimpleGraph.top_adj, ne_eq]
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, hinter e.1 e.2 f.1 f.2 (Subtype.coe_ne_coe.mpr hne)⟩⟩

/-- If every pair of distinct vertices in `V(H)` is adjacent, `H.domaticNumber = H.order`. -/
theorem domaticNumber_eq_order_of_pairwise_adj {H : Hypergraph V} (hV : V(H).Finite)
    (hadj : ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → H.Adj x y) : H.domaticNumber = H.order := by
  let _ := hV.fintype
  rw [H.domaticNumber_eq_primalGraph_induce, primalGraph_induce_eq_top_of_pairwise_adj hadj,
    SimpleGraph.domaticNumber_top, order_def, ncard_eq_fintype_card]

/-- If every pair of distinct vertices in `V(H)` is adjacent,
`H.totalDomaticNumber = H.order / 2`. -/
theorem totalDomaticNumber_eq_order_div_two_of_pairwise_adj {H : Hypergraph V} (hV : V(H).Finite)
    (hadj : ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → H.Adj x y) : H.totalDomaticNumber = H.order / 2 := by
  let _ := hV.fintype
  rw [H.totalDomaticNumber_eq_primalGraph_induce, primalGraph_induce_eq_top_of_pairwise_adj hadj,
    SimpleGraph.totalDomaticNumber_top, order_def, ncard_eq_fintype_card]

/-- If every pair of distinct hyperedges in `E(H)` intersects, `H.edgeDomaticNumber = H.size`. -/
theorem edgeDomaticNumber_eq_size_of_pairwise_inter {H : Hypergraph V} (hE : E(H).Finite)
    (hinter : ∀ e ∈ E(H), ∀ f ∈ E(H), e ≠ f → (e ∩ f).Nonempty) :
    H.edgeDomaticNumber = H.size := by
  let _ := hE.fintype
  rw [H.edgeDomaticNumber_eq_lineGraph, lineGraph_eq_top_of_pairwise_inter hinter,
    SimpleGraph.domaticNumber_top, size_def, ncard_eq_fintype_card]

/-- If every pair of distinct hyperedges in `E(H)` intersects,
`H.totalEdgeDomaticNumber = H.size / 2`. -/
theorem totalEdgeDomaticNumber_eq_size_div_two_of_pairwise_inter {H : Hypergraph V}
    (hE : E(H).Finite) (hinter : ∀ e ∈ E(H), ∀ f ∈ E(H), e ≠ f → (e ∩ f).Nonempty) :
    H.totalEdgeDomaticNumber = H.size / 2 := by
  let _ := hE.fintype
  rw [H.totalEdgeDomaticNumber_eq_lineGraph, lineGraph_eq_top_of_pairwise_inter hinter,
    SimpleGraph.totalDomaticNumber_top, size_def, ncard_eq_fintype_card]

/-- Pigeonhole lemma: in an `r`-uniform finite-vertex hypergraph with `H.order / 2 < r`, any two
hyperedges intersect. -/
theorem IsUniform.inter_nonempty_of_div_two_lt {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) (hr : H.order / 2 < r) {e f : Set V} (he : e ∈ E(H)) (hf : f ∈ E(H)) :
    (e ∩ f).Nonempty := by
  by_contra h
  have hdisj : Disjoint e f :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)
  have hle : (e ∪ f).ncard ≤ H.order := Set.ncard_le_ncard
    (Set.union_subset (H.subset_vertexSet_of_mem_edgeSet he)
      (H.subset_vertexSet_of_mem_edgeSet hf)) hV
  rw [Set.ncard_union_eq hdisj (hu.finite_of_mem he) (hu.finite_of_mem hf), hu.ncard_eq he,
    hu.ncard_eq hf] at hle
  omega

/-- Every `r`-uniform finite-vertex hypergraph with `H.order / 2 < r` has
`H.edgeDomaticNumber = H.size`. -/
theorem IsUniform.edgeDomaticNumber_eq_size_of_div_two_lt {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : H.order / 2 < r) :
    H.edgeDomaticNumber = H.size :=
  edgeDomaticNumber_eq_size_of_pairwise_inter (H.finite_edgeSet_of_finite_vertexSet hV)
    fun _ he _ hf _ ↦ hu.inter_nonempty_of_div_two_lt hV hr he hf

/-- Every `r`-uniform finite-vertex hypergraph with `H.order / 2 < r` has
`H.totalEdgeDomaticNumber = H.size / 2`. -/
theorem IsUniform.totalEdgeDomaticNumber_eq_size_div_two_of_div_two_lt {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : H.order / 2 < r) :
    H.totalEdgeDomaticNumber = H.size / 2 :=
  totalEdgeDomaticNumber_eq_size_div_two_of_pairwise_inter
    (H.finite_edgeSet_of_finite_vertexSet hV)
    fun _ he _ hf _ ↦ hu.inter_nonempty_of_div_two_lt hV hr he hf

end GeneralTheorems

/-! ### 5. Part-Size Bounds, Vertex-Cover Constructions, and Isomorphism Invariance -/

section BoundsCoversIso

variable {V W : Type*}

/-- Minimum-part-size upper bound: if every nonempty edge-dominating set of `H` has at least `k`
hyperedges, then `H.edgeDomaticNumber * k ≤ H.size`. -/
theorem edgeDomaticNumber_mul_le_size_of_forall_le_ncard {H : Hypergraph V} (hE : E(H).Finite)
    {k : ℕ} (hle : ∀ C, C.Nonempty → H.IsEdgeDominatingSet C → k ≤ C.ncard) :
    H.edgeDomaticNumber * k ≤ H.size := by
  classical
  obtain ⟨P, hPfin, hP, hcard⟩ := H.exists_isEdgeDomaticPartition_ncard_eq_edgeDomaticNumber hE
  obtain ⟨hne, hdisj, hun, hdom⟩ := (isEdgeDomaticPartition_iff H P).mp hP
  have hsub : ∀ C ∈ P, C ⊆ E(H) := fun C hC ↦ (Set.subset_sUnion_of_mem hC).trans hun.subset
  let toF : Set (Set V) → Finset (Set V) := fun C ↦ hE.toFinset.filter (· ∈ C)
  have hcardF : ∀ C ∈ hPfin.toFinset, (toF C).card = C.ncard := fun C hC ↦ by
    have hCP : C ∈ P := hPfin.mem_toFinset.mp hC
    rw [Set.ncard_eq_toFinset_card C (hE.subset (hsub C hCP))]
    congr 1; ext e; simp only [toF, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub C hCP h, h⟩⟩
  have hdisjF : (hPfin.toFinset : Set (Set (Set V))).PairwiseDisjoint toF :=
    fun C₁ h₁ C₂ h₂ hneC ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ Set.disjoint_left.mp
      (hdisj (hPfin.mem_toFinset.mp h₁) (hPfin.mem_toFinset.mp h₂) hneC)
      (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
  have hbiU : hPfin.toFinset.biUnion toF = hE.toFinset := by
    ext e; simp only [Finset.mem_biUnion, toF, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨_, _, heE, _⟩ ↦ heE, fun heE ↦ ?_⟩
    obtain ⟨C, hCP, heC⟩ := Set.mem_sUnion.mp (hun.symm ▸ heE)
    exact ⟨C, hCP, heE, heC⟩
  calc H.edgeDomaticNumber * k = P.ncard * k := by rw [hcard]
    _ = hPfin.toFinset.card * k := by rw [Set.ncard_eq_toFinset_card P hPfin]
    _ = ∑ _ ∈ hPfin.toFinset, k := by simp
    _ ≤ ∑ C ∈ hPfin.toFinset, C.ncard := Finset.sum_le_sum fun C hC ↦
        have hCP := hPfin.mem_toFinset.mp hC; hle C (hne C hCP) (hdom C hCP)
    _ = ∑ C ∈ hPfin.toFinset, (toF C).card := Finset.sum_congr rfl fun C hC ↦ (hcardF C hC).symm
    _ = (hPfin.toFinset.biUnion toF).card := (Finset.card_biUnion hdisjF).symm
    _ = H.size := by rw [hbiU, size_def, Set.ncard_eq_toFinset_card E(H) hE]

/-- Division form of `Hypergraph.edgeDomaticNumber_mul_le_size_of_forall_le_ncard` for `1 ≤ k`. -/
theorem edgeDomaticNumber_le_size_div {H : Hypergraph V} (hE : E(H).Finite) {k : ℕ} (hk : 1 ≤ k)
    (hle : ∀ C, C.Nonempty → H.IsEdgeDominatingSet C → k ≤ C.ncard) :
    H.edgeDomaticNumber ≤ H.size / k :=
  (Nat.le_div_iff_mul_le (by omega)).mpr
    (edgeDomaticNumber_mul_le_size_of_forall_le_ncard hE hle)

/-- Any `D ⊆ E(H)` whose union `⋃₀ D` is a vertex cover of `H` is an edge-dominating set. -/
theorem isEdgeDominatingSet_of_isVertexCover_sUnion {H : Hypergraph V} {D : Set (Set V)}
    (hsub : D ⊆ E(H)) (hcov : H.IsVertexCover (⋃₀ D)) : H.IsEdgeDominatingSet D := by
  refine ⟨hsub, fun e he ↦ ?_⟩
  obtain ⟨x, hxe, hxU⟩ := hcov e he.1
  obtain ⟨f, hfD, hxf⟩ := Set.mem_sUnion.mp hxU
  exact ⟨f, hfD, he.1, hsub hfD, x, hxe, hxf⟩

/-- An edge-dominating set `D` is total edge-dominating if every `e ∈ D` meets another `f ∈ D`. -/
theorem isTotalEdgeDominatingSet_of_isEdgeDominatingSet {H : Hypergraph V} {D : Set (Set V)}
    (hdom : H.IsEdgeDominatingSet D) (htot : ∀ e ∈ D, ∃ f ∈ D, f ≠ e ∧ (e ∩ f).Nonempty) :
    H.IsTotalEdgeDominatingSet D := by
  rw [isEdgeDominatingSet_iff] at hdom
  refine ⟨hdom.1, fun e he ↦ ?_⟩
  by_cases heD : e ∈ D
  · obtain ⟨f, hfD, hfe, hinter⟩ := htot e heD
    exact ⟨f, hfD, hfe, he, hdom.1 hfD, Set.inter_nonempty.mp hinter⟩
  · obtain ⟨f, hfD, hadj⟩ := hdom.2 e ⟨he, heD⟩
    exact ⟨f, hfD, fun h ↦ heD (h ▸ hfD), hadj⟩

/-- A finite `D ⊆ E(H)` with `2 ≤ D.ncard`, nonempty `⋂₀ D`, and vertex-cover `⋃₀ D` is a total
edge-dominating set of `H`. -/
theorem isTotalEdgeDominatingSet_of_isVertexCover_of_sInter_nonempty {H : Hypergraph V}
    {D : Set (Set V)} (hsub : D ⊆ E(H)) (hfin : D.Finite) (hcard : 2 ≤ D.ncard)
    (hcov : H.IsVertexCover (⋃₀ D)) (hinter : (⋂₀ D).Nonempty) :
    H.IsTotalEdgeDominatingSet D := by
  refine isTotalEdgeDominatingSet_of_isEdgeDominatingSet
    (isEdgeDominatingSet_of_isVertexCover_sUnion hsub hcov) fun e he ↦ ?_
  have hnt : D.Nontrivial := (Set.one_lt_ncard hfin).mp (by omega)
  obtain ⟨f, hfD, hfe⟩ := hnt.exists_ne e
  obtain ⟨x, hx⟩ := hinter
  exact ⟨f, hfD, hfe, x, hx e he, hx f hfD⟩

private def transportSet {α β : Type*} {S₁ : Set α} {S₂ : Set β} (e : S₁ ≃ S₂) (A : Set α) :
    Set β :=
  Subtype.val '' (e '' (Subtype.val ⁻¹' A))

private lemma mem_transportSet_iff {α β : Type*} {S₁ : Set α} {S₂ : Set β} (e : S₁ ≃ S₂)
    {A : Set α} {y : β} :
    y ∈ transportSet e A ↔ ∃ hy : y ∈ S₂, (e.symm ⟨y, hy⟩ : α) ∈ A := by
  simp only [transportSet, Set.mem_image, Set.mem_preimage]
  refine ⟨?_, fun ⟨hy, hx⟩ ↦ ⟨⟨y, hy⟩, ⟨e.symm ⟨y, hy⟩, hx, by simp⟩, rfl⟩⟩
  rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨(e x).2, by simpa using hx⟩

private lemma transportSet_symm_transportSet {α β : Type*} {S₁ : Set α} {S₂ : Set β} (e : S₁ ≃ S₂)
    {A : Set α} (hA : A ⊆ S₁) : transportSet e.symm (transportSet e A) = A := by
  ext x; simp only [mem_transportSet_iff]
  exact ⟨fun ⟨_, _, hx⟩ ↦ by simpa using hx,
    fun hx ↦ ⟨hA hx, (e ⟨x, hA hx⟩).2, by simpa using hx⟩⟩

private lemma partition_cardSet_imp_of_equiv {α β : Type*} {S₁ : Set α} {S₂ : Set β} (e : S₁ ≃ S₂)
    {Q₁ : Set α → Prop} {Q₂ : Set β → Prop} (hmap : ∀ A ⊆ S₁, Q₁ A → Q₂ (transportSet e A))
    {k : ℕ} (hk : ∃ P : Set (Set α), P.Finite ∧
      ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S₁ ∧ ∀ A ∈ P, Q₁ A) ∧ P.ncard = k) :
    ∃ P : Set (Set β), P.Finite ∧
      ((∀ B ∈ P, B.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S₂ ∧ ∀ B ∈ P, Q₂ B) ∧
      P.ncard = k := by
  obtain ⟨P, hPfin, ⟨hne, hdisj, hun, hQ₁⟩, rfl⟩ := hk
  have hsub : ∀ A ∈ P, A ⊆ S₁ := fun A hA ↦ (Set.subset_sUnion_of_mem hA).trans hun.subset
  refine ⟨transportSet e '' P, hPfin.image _, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨A, hAP, rfl⟩
    obtain ⟨a, haA⟩ := hne A hAP
    exact ⟨e ⟨a, hsub A hAP haA⟩, (mem_transportSet_iff e).mpr ⟨(e _).2, by simpa using haA⟩⟩
  · rintro _ ⟨A₁, h₁, rfl⟩ _ ⟨A₂, h₂, rfl⟩ hneB
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    obtain ⟨_, hm₁⟩ := (mem_transportSet_iff e).mp hy₁
    obtain ⟨_, hm₂⟩ := (mem_transportSet_iff e).mp hy₂
    exact Set.disjoint_left.mp (hdisj h₁ h₂ fun h ↦ hneB (congrArg (transportSet e) h)) hm₁ hm₂
  · ext y; simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨_, _, hy⟩ ↦ ((mem_transportSet_iff e).mp hy).1, fun hy ↦ ?_⟩
    have hxU : (e.symm ⟨y, hy⟩ : α) ∈ ⋃₀ P := hun.symm ▸ (e.symm ⟨y, hy⟩).2
    obtain ⟨A, hAP, hxA⟩ := Set.mem_sUnion.mp hxU
    exact ⟨A, hAP, (mem_transportSet_iff e).mpr ⟨hy, hxA⟩⟩
  · rintro _ ⟨A, hAP, rfl⟩; exact hmap A (hsub A hAP) (hQ₁ A hAP)
  · exact Set.InjOn.ncard_image fun A₁ h₁ A₂ h₂ heq ↦ by
      have h := congrArg (transportSet e.symm) heq
      rwa [transportSet_symm_transportSet e (hsub A₁ h₁),
        transportSet_symm_transportSet e (hsub A₂ h₂)] at h

private lemma sSup_partition_eq_of_equiv {α β : Type*} {S₁ : Set α} {S₂ : Set β} (e : S₁ ≃ S₂)
    {Q₁ : Set α → Prop} {Q₂ : Set β → Prop}
    (hmap : ∀ A ⊆ S₁, Q₁ A → Q₂ (transportSet e A))
    (hinv : ∀ B ⊆ S₂, Q₂ B → Q₁ (transportSet e.symm B)) :
    sSup {k : ℕ | ∃ P : Set (Set α), P.Finite ∧
        ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S₁ ∧ ∀ A ∈ P, Q₁ A) ∧
        P.ncard = k} =
    sSup {k : ℕ | ∃ P : Set (Set β), P.Finite ∧
        ((∀ B ∈ P, B.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S₂ ∧ ∀ B ∈ P, Q₂ B) ∧
        P.ncard = k} :=
  congrArg sSup (Set.ext fun _ ↦
    ⟨partition_cardSet_imp_of_equiv e hmap, partition_cardSet_imp_of_equiv e.symm hinv⟩)

private lemma iso_eAdj_mapSet {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {e₁ e₂ : Set V} (hadj : G.EAdj e₁ e₂) : H.EAdj (φ.mapSet e₁) (φ.mapSet e₂) := by
  obtain ⟨he₁, he₂, x, hx₁, hx₂⟩ := hadj
  exact ⟨φ.mapSet_mem_edgeSet he₁, φ.mapSet_mem_edgeSet he₂,
    φ.toEquiv ⟨x, G.mem_vertexSet_of_mem_edgeSet he₁ hx₁⟩,
    φ.apply_mem_mapSet_iff.mpr hx₁, φ.apply_mem_mapSet_iff.mpr hx₂⟩

private lemma iso_transportSet_isDominatingSet {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {A : Set V} (hA : G.IsDominatingSet A) : H.IsDominatingSet (transportSet φ.toEquiv A) := by
  rw [isDominatingSet_iff] at hA ⊢
  refine ⟨fun _ hy ↦ ((mem_transportSet_iff φ.toEquiv).mp hy).1, fun y hy ↦ ?_⟩
  let x : V(G) := φ.toEquiv.symm ⟨y, hy.1⟩
  have hxA : (x : V) ∉ A := fun h ↦ hy.2 ((mem_transportSet_iff φ.toEquiv).mpr ⟨hy.1, h⟩)
  obtain ⟨z, hzA, hadj⟩ := hA.2 x.1 ⟨x.2, hxA⟩
  let z' : V(G) := ⟨z, hA.1 hzA⟩
  have hxy : (φ.toEquiv x : W) = y := by simp [x]
  refine ⟨φ.toEquiv z', (mem_transportSet_iff φ.toEquiv).mpr ⟨(φ.toEquiv z').2, ?_⟩,
    hxy ▸ (φ.adj_iff (u := x) (v := z')).mpr hadj⟩
  rw [Equiv.symm_apply_apply]; exact hzA

private lemma iso_transportSet_isTotalDominatingSet {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) {A : Set V} (hA : G.IsTotalDominatingSet A) :
    H.IsTotalDominatingSet (transportSet φ.toEquiv A) := by
  rw [isTotalDominatingSet_iff] at hA ⊢
  refine ⟨fun _ hy ↦ ((mem_transportSet_iff φ.toEquiv).mp hy).1, fun y hy ↦ ?_⟩
  let x : V(G) := φ.toEquiv.symm ⟨y, hy⟩
  obtain ⟨z, hzA, hzN⟩ := hA.2 x.1 x.2
  rw [mem_neighborSet_iff] at hzN
  let z' : V(G) := ⟨z, hA.1 hzA⟩
  have hxy : (φ.toEquiv x : W) = y := by simp [x]
  refine ⟨φ.toEquiv z', (mem_transportSet_iff φ.toEquiv).mpr ⟨(φ.toEquiv z').2, ?_⟩,
    mem_neighborSet_iff.mpr ⟨fun heq ↦ hzN.1 (congrArg Subtype.val
      (φ.toEquiv.injective (Subtype.ext (heq.trans hxy.symm)))),
      hxy ▸ (φ.adj_iff (u := x) (v := z')).mpr hzN.2⟩⟩
  rw [Equiv.symm_apply_apply]; exact hzA

private lemma iso_transportSet_isEdgeDominatingSet {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) {C : Set (Set V)} (hC : G.IsEdgeDominatingSet C) :
    H.IsEdgeDominatingSet (transportSet φ.edgeEquiv C) := by
  rw [isEdgeDominatingSet_iff] at hC ⊢
  refine ⟨fun _ hf ↦ ((mem_transportSet_iff φ.edgeEquiv).mp hf).1, fun f hf ↦ ?_⟩
  let e : E(G) := φ.edgeEquiv.symm ⟨f, hf.1⟩
  have heC : (e : Set V) ∉ C := fun h ↦ hf.2 ((mem_transportSet_iff φ.edgeEquiv).mpr ⟨hf.1, h⟩)
  obtain ⟨e', he'C, hadj⟩ := hC.2 e.1 ⟨e.2, heC⟩
  let e'' : E(G) := ⟨e', hC.1 he'C⟩
  have hfe : φ.mapSet e.1 = f := φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf.1)
  refine ⟨(φ.edgeEquiv e'' : Set W),
    (mem_transportSet_iff φ.edgeEquiv).mpr ⟨(φ.edgeEquiv e'').2, ?_⟩,
    hfe ▸ iso_eAdj_mapSet φ hadj⟩
  rw [Equiv.symm_apply_apply]; exact he'C

private lemma iso_transportSet_isTotalEdgeDominatingSet {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) {C : Set (Set V)} (hC : G.IsTotalEdgeDominatingSet C) :
    H.IsTotalEdgeDominatingSet (transportSet φ.edgeEquiv C) := by
  rw [isTotalEdgeDominatingSet_iff] at hC ⊢
  refine ⟨fun _ hf ↦ ((mem_transportSet_iff φ.edgeEquiv).mp hf).1, fun f hf ↦ ?_⟩
  let e : E(G) := φ.edgeEquiv.symm ⟨f, hf⟩
  obtain ⟨e', he'C, hne, hadj⟩ := hC.2 e.1 e.2
  let e'' : E(G) := ⟨e', hC.1 he'C⟩
  have hfe : φ.mapSet e.1 = f := φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf)
  refine ⟨(φ.edgeEquiv e'' : Set W),
    (mem_transportSet_iff φ.edgeEquiv).mpr ⟨(φ.edgeEquiv e'').2, ?_⟩,
    fun heq ↦ hne ?_, hfe ▸ iso_eAdj_mapSet φ hadj⟩
  · rw [Equiv.symm_apply_apply]; exact he'C
  · have h := congrArg φ.symm.mapSet heq
    simpa [e, e'', φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet (hC.1 he'C))] using h

/-- Hypergraph isomorphism preserves `domaticNumber`. -/
theorem Iso.domaticNumber_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.domaticNumber = H.domaticNumber := by
  rw [domaticNumber_def, domaticNumber_def]; simp only [isDomaticPartition_iff]
  exact sSup_partition_eq_of_equiv φ.toEquiv (fun _ _ ↦ iso_transportSet_isDominatingSet φ)
    (fun _ _ ↦ iso_transportSet_isDominatingSet φ.symm)

/-- Hypergraph isomorphism preserves `totalDomaticNumber`. -/
theorem Iso.totalDomaticNumber_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.totalDomaticNumber = H.totalDomaticNumber := by
  rw [totalDomaticNumber_def, totalDomaticNumber_def]; simp only [isTotalDomaticPartition_iff]
  exact sSup_partition_eq_of_equiv φ.toEquiv (fun _ _ ↦ iso_transportSet_isTotalDominatingSet φ)
    (fun _ _ ↦ iso_transportSet_isTotalDominatingSet φ.symm)

/-- Hypergraph isomorphism preserves `edgeDomaticNumber`. -/
theorem Iso.edgeDomaticNumber_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.edgeDomaticNumber = H.edgeDomaticNumber := by
  rw [edgeDomaticNumber_def, edgeDomaticNumber_def]; simp only [isEdgeDomaticPartition_iff]
  exact sSup_partition_eq_of_equiv φ.edgeEquiv (fun _ _ ↦ iso_transportSet_isEdgeDominatingSet φ)
    (fun _ _ ↦ iso_transportSet_isEdgeDominatingSet φ.symm)

/-- Hypergraph isomorphism preserves `totalEdgeDomaticNumber`. -/
theorem Iso.totalEdgeDomaticNumber_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.totalEdgeDomaticNumber = H.totalEdgeDomaticNumber := by
  rw [totalEdgeDomaticNumber_def, totalEdgeDomaticNumber_def]
  simp only [isTotalEdgeDomaticPartition_iff]
  exact sSup_partition_eq_of_equiv φ.edgeEquiv
    (fun _ _ ↦ iso_transportSet_isTotalEdgeDominatingSet φ)
    (fun _ _ ↦ iso_transportSet_isTotalEdgeDominatingSet φ.symm)

end BoundsCoversIso

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma exists_coSingleton_witness {n : ℕ} (hn : 3 ≤ n) :
    ∃ H : Hypergraph (Fin n),
      H.IsUniform (n - 1) ∧ H.order = n ∧ H.size = n ∧
      H.domaticNumber = n ∧ H.totalDomaticNumber = n / 2 ∧
      H.edgeDomaticNumber = n ∧ H.totalEdgeDomaticNumber = n / 2 := by
  let e : Fin n → Set (Fin n) := fun i ↦ ({i}ᶜ : Set (Fin n))
  let H : Hypergraph (Fin n) :=
    { vertexSet := Set.univ, edgeSet := Set.range e,
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hV : V(H).Finite := Set.toFinite _
  have hord : H.order = n := by simp [order_def, H]
  have heinj : Function.Injective e := fun i j hij ↦ by
    have hi : i ∉ e j := hij ▸ (by simp [e]); simpa [e] using hi
  have hsiz : H.size = n := by
    change (Set.range e).ncard = n
    rw [← Set.image_univ, Set.ncard_image_of_injective _ heinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hu : H.IsUniform (n - 1) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨Set.toFinite _, ?_⟩
    rw [show e i = Set.univ \ {i} by ext x; simp [e],
      Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton]
  have hadj : ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → H.Adj x y := by
    intro x _ y _ _
    have hlt : ({x, y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      have h2 : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ⟨e z, ⟨z, rfl⟩, by simpa [e] using Ne.symm hz.1, by simpa [e] using Ne.symm hz.2⟩
  have hr : H.order / 2 < n - 1 := by omega
  exact ⟨H, hu, hord, hsiz,
    by rw [domaticNumber_eq_order_of_pairwise_adj hV hadj, hord],
    by rw [totalDomaticNumber_eq_order_div_two_of_pairwise_adj hV hadj, hord],
    by rw [hu.edgeDomaticNumber_eq_size_of_div_two_lt hV hr, hsiz],
    by rw [hu.totalEdgeDomaticNumber_eq_size_div_two_of_div_two_lt hV hr, hsiz]⟩

/-- Concrete witness on `Fin 3` ($K_3^{(2)}$): `2`-uniform of order `3` and size `3` with
`domaticNumber = 3`, `totalDomaticNumber = 1`, `edgeDomaticNumber = 3`, and
`totalEdgeDomaticNumber = 1`. -/
theorem exists_domatic_and_edgeDomatic_separation_fin_three :
    ∃ H : Hypergraph (Fin 3),
      H.IsUniform 2 ∧ H.order = 3 ∧ H.size = 3 ∧
      H.domaticNumber = 3 ∧ H.totalDomaticNumber = 1 ∧
      H.edgeDomaticNumber = 3 ∧ H.totalEdgeDomaticNumber = 1 :=
  exists_coSingleton_witness (n := 3) (by decide)

/-- Concrete witness on `Fin 4` ($K_4^{(3)}$): `3`-uniform of order `4` and size `4` with
`domaticNumber = 4`, `totalDomaticNumber = 2`, `edgeDomaticNumber = 4`, and
`totalEdgeDomaticNumber = 2`. -/
theorem exists_totalEdgeDomaticNumber_two_fin_four :
    ∃ H : Hypergraph (Fin 4),
      H.IsUniform 3 ∧ H.order = 4 ∧ H.size = 4 ∧
      H.domaticNumber = 4 ∧ H.totalDomaticNumber = 2 ∧
      H.edgeDomaticNumber = 4 ∧ H.totalEdgeDomaticNumber = 2 :=
  exists_coSingleton_witness (n := 4) (by decide)

/-- Concrete witness on `Fin 4` ($2 K_2$): `2`-uniform of order `4` and size `2` with
`domaticNumber = 2`, `totalDomaticNumber = 1`, `edgeDomaticNumber = 1`, and
`totalEdgeDomaticNumber = 0`. -/
theorem exists_edgeDomaticNumber_lt_domaticNumber_fin_four :
    ∃ H : Hypergraph (Fin 4),
      H.IsUniform 2 ∧ H.order = 4 ∧ H.size = 2 ∧
      H.domaticNumber = 2 ∧ H.totalDomaticNumber = 1 ∧
      H.edgeDomaticNumber = 1 ∧ H.totalEdgeDomaticNumber = 0 := by
  classical
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ, edgeSet := {{0, 1}, {2, 3}},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hV : V(H).Finite := Set.toFinite _
  have hord : H.order = 4 := by simp [order_def, H]
  have hsiz : H.size = 2 := Set.ncard_pair fun h ↦
    absurd (h ▸ (by simp : (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4)))) (by simp)
  have hu : H.IsUniform 2 := by
    rintro e (rfl | rfl) <;> exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩
  have hdeg0 : H.primalGraph.degree (0 : Fin 4) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : H.primalGraph.neighborFinset (0 : Fin 4) = {1} := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, primalGraph_adj, Finset.mem_singleton]
      fin_cases v <;> simp [H, Adj]
    rw [hnb, Finset.card_singleton]
  have hdom : H.domaticNumber = 2 := by
    refine le_antisymm ?_ ?_
    · rw [H.domaticNumber_eq_primalGraph rfl]
      exact (H.primalGraph.domaticNumber_le_degree_add_one 0).trans (by omega)
    · have hPne : ({0, 2} : Set (Fin 4)) ≠ {1, 3} := fun h ↦
        absurd (h ▸ (by simp : (0 : Fin 4) ∈ ({0, 2} : Set (Fin 4)))) (by simp)
      have hP : H.IsDomaticPartition {{0, 2}, {1, 3}} := by
        refine ⟨by rintro _ (rfl | rfl) <;> simp, ?_, by ext x; fin_cases x <;> simp [H], ?_⟩
        · rintro _ (rfl | rfl) _ (rfl | rfl) hne
          · exact (hne rfl).elim
          · exact Set.disjoint_left.mpr fun x hx ↦ by fin_cases x <;> simp_all
          · exact Set.disjoint_left.mpr fun x hx ↦ by fin_cases x <;> simp_all
          · exact (hne rfl).elim
        · rintro _ (rfl | rfl) <;> refine ⟨Set.subset_univ _, fun x hx ↦ ?_⟩ <;>
            (fin_cases x <;> simp at hx)
          · exact ⟨0, by simp, {0, 1}, by simp [H], by simp, by simp⟩
          · exact ⟨2, by simp, {2, 3}, by simp [H], by simp, by simp⟩
          · exact ⟨1, by simp, {0, 1}, by simp [H], by simp, by simp⟩
          · exact ⟨3, by simp, {2, 3}, by simp [H], by simp, by simp⟩
      simpa [Set.ncard_pair hPne] using hP.ncard_le_domaticNumber hV
  have htdom : H.totalDomaticNumber = 1 := by
    refine le_antisymm ?_ ?_
    · rw [H.totalDomaticNumber_eq_primalGraph rfl]
      exact (H.primalGraph.totalDomaticNumber_le_degree 0).trans (by omega)
    · have hP : H.IsTotalDomaticPartition {Set.univ} := by
        refine ⟨by simp, Set.pairwiseDisjoint_singleton _ _, Set.sUnion_singleton _,
          fun _ hA ↦ hA ▸ ⟨Set.Subset.rfl, fun x _ ↦ ?_⟩⟩
        fin_cases x
        · exact ⟨1, trivial, mem_neighborSet_iff.mpr
            ⟨by decide, {0, 1}, by simp [H], by simp, by simp⟩⟩
        · exact ⟨0, trivial, mem_neighborSet_iff.mpr
            ⟨by decide, {0, 1}, by simp [H], by simp, by simp⟩⟩
        · exact ⟨3, trivial, mem_neighborSet_iff.mpr
            ⟨by decide, {2, 3}, by simp [H], by simp, by simp⟩⟩
        · exact ⟨2, trivial, mem_neighborSet_iff.mpr
            ⟨by decide, {2, 3}, by simp [H], by simp, by simp⟩⟩
      simpa using hP.ncard_le_totalDomaticNumber hV
  have hline : H.lineGraph = ⊥ := by
    ext ⟨e, he⟩ ⟨f, hf⟩
    simp only [lineGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hne ⟨x, hxe, hxf⟩
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · exact hne rfl
    · fin_cases x <;> simp_all
    · fin_cases x <;> simp_all
    · exact hne rfl
  let _ : Fintype E(H) := (Set.toFinite _).fintype
  have _ : Nonempty E(H) := ⟨⟨{0, 1}, Or.inl rfl⟩⟩
  exact ⟨H, hu, hord, hsiz, hdom, htdom,
    by rw [H.edgeDomaticNumber_eq_lineGraph, hline, SimpleGraph.domaticNumber_bot],
    by rw [H.totalEdgeDomaticNumber_eq_lineGraph, hline, SimpleGraph.totalDomaticNumber_bot]⟩

end Witnesses

end Hypergraph
