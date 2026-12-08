module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Canonical Invariant Minimum-Weight Vertex Covers of Bipartite Graphs

This module formalizes the Dulmage–Mendelsohn / Lovász–Plummer lattice structure and canonical
automorphism-invariant minimum-weight vertex cover for (possibly infinite) bipartite simple graphs
admitting a finite vertex cover:

1. **Minimum-weight vertex covers** (`SimpleGraph.IsMinWeightVertexCover`): finite vertex covers
   minimizing total vertex weight `∑ v, w v` over all finite vertex covers, together with API
   lemmas, existence from any finite vertex cover (`SimpleGraph.exists_isMinWeightVertexCover`),
   graph-isomorphism transport (`SimpleGraph.Iso.isMinWeightVertexCover_iff`), and equivalence with
   `SimpleGraph.vertexCoverNum` for unit weights
   (`SimpleGraph.isMinWeightVertexCover_one_iff_encard_eq`).
2. **Bipartite lattice operations & canonical vertex cover**
   (`SimpleGraph.canonicalBipartiteVertexCover`): for a bipartition `G.IsBipartiteWith A B`,
   vertex-cover closure under `(C₁ ∩ C₂ ∩ A) ∪ ((C₁ ∪ C₂) ∩ B)` and
   `((C₁ ∪ C₂) ∩ A) ∪ (C₁ ∩ C₂ ∩ B)`, inclusion `C ⊆ A ∪ B` of every minimum-weight vertex cover
   when `∀ v, 0 < w v`, and lattice closure of minimum-weight vertex covers under both operations.
3. **Canonical realization & automorphism invariance**: minimizing `(C₀ ∩ A).ncard` realizes
   `G.canonicalBipartiteVertexCover A B w = C₀` with `C₀ ∩ A ⊆ C ∩ A` and `C ∩ B ⊆ C₀ ∩ B` for
   every minimum-weight vertex cover `C` (`IsBipartiteWith.canonicalBipartiteVertexCover_eq_minA`),
   proving that `G.canonicalBipartiteVertexCover A B w` is itself a minimum-weight vertex cover
   (`IsBipartiteWith.isMinWeightVertexCover_canonicalBipartiteVertexCover`), invariant under every
   graph automorphism preserving `A`, `B`, and `w`
   (`IsBipartiteWith.image_canonicalBipartiteVertexCover`), together with unweighted
   specializations.
4. **Non-vacuity, positive, and sharpness witnesses**: complete classification on `pathGraph 4`
   (minimum vertex covers `{0, 2}`, `{1, 2}`, `{1, 3}` and canonical cover `{1, 3}`, plus
   non-invariance under the part-swapping reversal automorphism), nontrivial `A`/`B`-preserving
   automorphism invariance on `completeBipartiteGraph (Fin 2) (Fin 2)`, an infinite bipartite
   witness `PaperLib.Combinatorics.BipartiteVertexCover.infiniteStarGraph` on `ℕ`, non-existence
   of any automorphism-invariant minimum vertex cover on non-bipartite
   `K₃ = (⊤ : SimpleGraph (Fin 3))`, and failure of finiteness when `0 < w v` is dropped (`w = 0`
   on `(⊥ : SimpleGraph ℕ)` gives the infinite set of odd naturals).

## Main declarations

- `SimpleGraph.IsMinWeightVertexCover`, `SimpleGraph.isMinWeightVertexCover_def`,
  `SimpleGraph.isMinWeightVertexCover_iff`, `SimpleGraph.exists_isMinWeightVertexCover`,
  `SimpleGraph.Iso.isMinWeightVertexCover_iff`,
  `SimpleGraph.isMinWeightVertexCover_bot_of_pos`,
  `SimpleGraph.isMinWeightVertexCover_one_iff_encard_eq`,
  `SimpleGraph.exists_finset_isVertexCover_iff_vertexCoverNum_ne_top`.
- `SimpleGraph.canonicalBipartiteVertexCover`, `SimpleGraph.canonicalBipartiteVertexCover_def`,
  `SimpleGraph.mem_canonicalBipartiteVertexCover_iff`,
  `SimpleGraph.mem_canonicalBipartiteVertexCover_iff_of_exists`,
  `SimpleGraph.Iso.image_canonicalBipartiteVertexCover`,
  `SimpleGraph.canonicalBipartiteVertexCover_bot_of_pos`.
- `SimpleGraph.IsBipartiteWith.isVertexCover_inter_union`,
  `SimpleGraph.IsBipartiteWith.isVertexCover_union_inter`,
  `SimpleGraph.IsBipartiteWith.subset_union_of_isMinWeightVertexCover`,
  `SimpleGraph.IsBipartiteWith.isMinWeightVertexCover_inter_union`,
  `SimpleGraph.IsBipartiteWith.isMinWeightVertexCover_union_inter`.
- `SimpleGraph.IsBipartiteWith.canonicalBipartiteVertexCover_eq_of_ncard_min`,
  `SimpleGraph.IsBipartiteWith.canonicalBipartiteVertexCover_eq_minA`,
  `SimpleGraph.IsBipartiteWith.isMinWeightVertexCover_canonicalBipartiteVertexCover`,
  `SimpleGraph.IsBipartiteWith.isVertexCover_canonicalBipartiteVertexCover`,
  `SimpleGraph.IsBipartiteWith.canonicalBipartiteVertexCover_inter_subset`,
  `SimpleGraph.IsBipartiteWith.image_canonicalBipartiteVertexCover`,
  `SimpleGraph.IsBipartiteWith.isMinWeightVertexCover_one_canonicalBipartiteVertexCover`,
  `SimpleGraph.IsBipartiteWith.encard_canonicalBipartiteVertexCover_one_eq_vertexCoverNum`,
  `SimpleGraph.IsBipartiteWith.image_canonicalBipartiteVertexCover_one`.
- Positive & sharpness witnesses: `SimpleGraph.isBipartiteWith_pathGraph_four`,
  `SimpleGraph.isMinWeightVertexCover_one_pathGraph_four_iff`,
  `SimpleGraph.canonicalBipartiteVertexCover_pathGraph_four`, `SimpleGraph.pathGraphFourRev`,
  `SimpleGraph.image_pathGraphFourRev_canonicalBipartiteVertexCover`,
  `SimpleGraph.canonicalBipartiteVertexCover_completeBipartite_fin2`,
  `SimpleGraph.image_swap_canonicalBipartiteVertexCover_completeBipartite_fin2`,
  `PaperLib.Combinatorics.BipartiteVertexCover.infiniteStarGraph`,
  `SimpleGraph.canonicalBipartiteVertexCover_infiniteStarGraph`,
  `SimpleGraph.not_exists_aut_invariant_isMinWeightVertexCover_top_fin3`,
  `SimpleGraph.canonicalBipartiteVertexCover_bot_zero`,
  `SimpleGraph.infinite_canonicalBipartiteVertexCover_bot_zero`,
  `SimpleGraph.not_isMinWeightVertexCover_canonicalBipartiteVertexCover_bot_zero`.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-! ### 1. Minimum-Weight Vertex Covers -/

section MinWeightVertexCover

/-- A vertex subset `C : Set V` is a **minimum-weight vertex cover** of `G` with respect to vertex
weights `w : V → ℕ` if `C` is a finite vertex cover of `G` whose total weight is at most that of
every finite vertex cover `C'` of `G`. -/
def IsMinWeightVertexCover (G : SimpleGraph V) (w : V → ℕ) (C : Set V) : Prop :=
  ∃ hC : C.Finite, G.IsVertexCover C ∧
    ∀ (C' : Finset V), G.IsVertexCover (C' : Set V) → ∑ v ∈ hC.toFinset, w v ≤ ∑ v ∈ C', w v

/-- Definitional expansion of `SimpleGraph.IsMinWeightVertexCover`. -/
lemma isMinWeightVertexCover_def (G : SimpleGraph V) (w : V → ℕ) (C : Set V) :
    G.IsMinWeightVertexCover w C =
      (∃ hC : C.Finite, G.IsVertexCover C ∧
        ∀ (C' : Finset V), G.IsVertexCover (C' : Set V) →
          ∑ v ∈ hC.toFinset, w v ≤ ∑ v ∈ C', w v) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsMinWeightVertexCover`. -/
@[grind =]
theorem isMinWeightVertexCover_iff {G : SimpleGraph V} {w : V → ℕ} {C : Set V} :
    G.IsMinWeightVertexCover w C ↔
      ∃ hC : C.Finite, G.IsVertexCover C ∧
        ∀ (C' : Finset V), G.IsVertexCover (C' : Set V) →
          ∑ v ∈ hC.toFinset, w v ≤ ∑ v ∈ C', w v :=
  Iff.rfl

/-- Every minimum-weight vertex cover is finite. -/
theorem IsMinWeightVertexCover.finite {G : SimpleGraph V} {w : V → ℕ} {C : Set V}
    (h : G.IsMinWeightVertexCover w C) : C.Finite :=
  h.1

/-- Every minimum-weight vertex cover is a vertex cover of `G`. -/
theorem IsMinWeightVertexCover.isVertexCover {G : SimpleGraph V} {w : V → ℕ} {C : Set V}
    (h : G.IsMinWeightVertexCover w C) : G.IsVertexCover C :=
  h.2.1

/-- The weight of a minimum-weight vertex cover is at most the weight of any finite vertex cover
`C'`. -/
theorem IsMinWeightVertexCover.sum_le {G : SimpleGraph V} {w : V → ℕ} {C : Set V}
    (h : G.IsMinWeightVertexCover w C) {C' : Finset V} (hC' : G.IsVertexCover (C' : Set V)) :
    ∑ v ∈ h.finite.toFinset, w v ≤ ∑ v ∈ C', w v :=
  h.2.2 C' hC'

/-- The weight of a minimum-weight vertex cover is at most the weight of any finite vertex cover
given as a set `C'`. -/
theorem IsMinWeightVertexCover.sum_le_of_finite {G : SimpleGraph V} {w : V → ℕ} {C C' : Set V}
    (h : G.IsMinWeightVertexCover w C) (hC'fin : C'.Finite) (hC' : G.IsVertexCover C') :
    ∑ v ∈ h.finite.toFinset, w v ≤ ∑ v ∈ hC'fin.toFinset, w v :=
  h.sum_le (by simpa [hC'fin.coe_toFinset] using hC')

/-- Constructor for `SimpleGraph.IsMinWeightVertexCover` from a finiteness proof. -/
theorem isMinWeightVertexCover_of_finite {G : SimpleGraph V} {w : V → ℕ} {C : Set V}
    (hC : C.Finite) (hcov : G.IsVertexCover C)
    (hmin : ∀ (C' : Finset V), G.IsVertexCover (C' : Set V) →
      ∑ v ∈ hC.toFinset, w v ≤ ∑ v ∈ C', w v) :
    G.IsMinWeightVertexCover w C :=
  ⟨hC, hcov, hmin⟩

/-- Characterization of `SimpleGraph.IsMinWeightVertexCover` on a coerced `Finset`. -/
theorem isMinWeightVertexCover_finset_iff {G : SimpleGraph V} {w : V → ℕ} {C : Finset V} :
    G.IsMinWeightVertexCover w (C : Set V) ↔
      G.IsVertexCover (C : Set V) ∧
        ∀ (C' : Finset V), G.IsVertexCover (C' : Set V) → ∑ v ∈ C, w v ≤ ∑ v ∈ C', w v := by
  constructor
  · rintro ⟨hC, hcov, hmin⟩
    have hcoe : hC.toFinset = C := Finset.coe_inj.mp hC.coe_toFinset
    refine ⟨hcov, fun C' hC' ↦ ?_⟩
    simpa [hcoe] using hmin C' hC'
  · rintro ⟨hcov, hmin⟩
    have hfin := C.finite_toSet
    have hcoe : hfin.toFinset = C := Finset.coe_inj.mp hfin.coe_toFinset
    refine ⟨hfin, hcov, fun C' hC' ↦ ?_⟩
    simpa [hcoe] using hmin C' hC'

/-- Any simple graph admitting at least one finite vertex cover admits a minimum-weight vertex
cover for every weight function `w : V → ℕ`. -/
theorem exists_isMinWeightVertexCover (G : SimpleGraph V) (w : V → ℕ)
    (hfin : ∃ C₀ : Finset V, G.IsVertexCover (C₀ : Set V)) :
    ∃ C : Set V, G.IsMinWeightVertexCover w C := by
  classical
  have hex : ∃ k : ℕ, ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧ ∑ v ∈ C, w v = k := by
    obtain ⟨C₀, hC₀⟩ := hfin
    exact ⟨∑ v ∈ C₀, w v, C₀, hC₀, rfl⟩
  obtain ⟨C, hCcov, hCsum⟩ := Nat.find_spec hex
  refine ⟨(C : Set V), isMinWeightVertexCover_finset_iff.mpr ⟨hCcov, fun C' hC' ↦ ?_⟩⟩
  rw [hCsum]
  exact Nat.find_min' hex ⟨C', hC', rfl⟩

/-- Graph isomorphisms transport minimum-weight vertex covers with pulled-back weights. -/
theorem Iso.isMinWeightVertexCover_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (w : W → ℕ) (C : Set V) :
    G.IsMinWeightVertexCover (fun v ↦ w (φ v)) C ↔ H.IsMinWeightVertexCover w (φ '' C) := by
  classical
  constructor
  · rintro ⟨hC, hcov, hmin⟩
    refine ⟨hC.image φ, (isVertexCover_image_iso φ).mpr hcov, fun C' hC' ↦ ?_⟩
    have hpre : G.IsVertexCover ((C'.map φ.toEquiv.symm.toEmbedding : Finset V) : Set V) := by
      have hsub :
          ((C'.map φ.toEquiv.symm.toEmbedding : Finset V) : Set V) = φ ⁻¹' (C' : Set W) := by
        ext v
        simp
      rw [hsub]
      exact (isVertexCover_preimage_iso φ).mpr hC'
    have hfin_eq : (hC.image φ).toFinset = hC.toFinset.map φ.toEquiv.toEmbedding := by
      ext u
      simp only [Set.Finite.mem_toFinset, Set.mem_image, Finset.mem_map, Equiv.toEmbedding_apply,
        RelIso.coe_fn_toEquiv]
    have hsum1 : ∑ u ∈ (hC.image φ).toFinset, w u = ∑ v ∈ hC.toFinset, w (φ v) := by
      rw [hfin_eq, Finset.sum_map]
      rfl
    have hsum2 : ∑ v ∈ C'.map φ.toEquiv.symm.toEmbedding, w (φ v) = ∑ u ∈ C', w u := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change w (φ (φ.symm u)) = w u
      rw [φ.apply_symm_apply]
    rw [hsum1, ← hsum2]
    exact hmin (C'.map φ.toEquiv.symm.toEmbedding) hpre
  · rintro ⟨hφC, hcov, hmin⟩
    have hC : C.Finite := (Set.finite_image_iff φ.injective.injOn).mp hφC
    refine ⟨hC, (isVertexCover_image_iso φ).mp hcov, fun C' hC' ↦ ?_⟩
    have himg : H.IsVertexCover ((C'.map φ.toEquiv.toEmbedding : Finset W) : Set W) := by
      have hset : ((C'.map φ.toEquiv.toEmbedding : Finset W) : Set W) = φ '' (C' : Set V) := by
        ext u
        simp
      rw [hset]
      exact (isVertexCover_image_iso φ).mpr hC'
    have hfin_eq : hφC.toFinset = hC.toFinset.map φ.toEquiv.toEmbedding := by
      ext u
      simp only [Set.Finite.mem_toFinset, Set.mem_image, Finset.mem_map, Equiv.toEmbedding_apply,
        RelIso.coe_fn_toEquiv]
    have hsum1 : ∑ v ∈ hC.toFinset, w (φ v) = ∑ u ∈ hφC.toFinset, w u := by
      rw [hfin_eq, Finset.sum_map]
      rfl
    have hsum2 : ∑ u ∈ C'.map φ.toEquiv.toEmbedding, w u = ∑ v ∈ C', w (φ v) := by
      rw [Finset.sum_map]
      rfl
    rw [hsum1, ← hsum2]
    exact hmin (C'.map φ.toEquiv.toEmbedding) himg

/-- Under strictly positive vertex weights, the unique minimum-weight vertex cover of the edgeless
graph `⊥` is `∅`. -/
@[simp]
theorem isMinWeightVertexCover_bot_of_pos {w : V → ℕ} (hw : ∀ v, 0 < w v) {C : Set V} :
    (⊥ : SimpleGraph V).IsMinWeightVertexCover w C ↔ C = ∅ := by
  constructor
  · rintro ⟨hC, _, hmin⟩
    have hle : ∑ v ∈ hC.toFinset, w v ≤ 0 := by
      simpa using hmin (∅ : Finset V) (by simp)
    have hzero : ∑ v ∈ hC.toFinset, w v = 0 := Nat.eq_zero_of_le_zero hle
    have hempty : hC.toFinset = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < ∑ v ∈ hC.toFinset, w v :=
        Finset.sum_pos' (fun v _ ↦ Nat.zero_le _) ⟨x, hx, hw x⟩
      omega
    rw [← hC.coe_toFinset, hempty, Finset.coe_empty]
  · rintro rfl
    refine ⟨Set.finite_empty, by simp, fun C' _ ↦ ?_⟩
    simp

/-- A graph admits a finite vertex cover if and only if `G.vertexCoverNum ≠ ⊤`. -/
theorem exists_finset_isVertexCover_iff_vertexCoverNum_ne_top (G : SimpleGraph V) :
    (∃ C₀ : Finset V, G.IsVertexCover (C₀ : Set V)) ↔ G.vertexCoverNum ≠ ⊤ := by
  constructor
  · rintro ⟨C₀, hC₀⟩
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr C₀.finite_toSet) hC₀.vertexCoverNum_le
  · intro hne
    obtain ⟨S, hS_card, hS_cov⟩ := G.vertexCoverNum_exists
    have hS_fin : S.Finite := Set.encard_ne_top_iff.mp (hS_card ▸ hne)
    exact ⟨hS_fin.toFinset, by simpa [hS_fin.coe_toFinset] using hS_cov⟩

/-- For unit weights `w = fun _ ↦ 1`, `G.IsMinWeightVertexCover (fun _ ↦ 1) C` holds if and only
if `C` is a finite vertex cover of `G` with `C.encard = G.vertexCoverNum`. -/
theorem isMinWeightVertexCover_one_iff_encard_eq (G : SimpleGraph V) (C : Set V) :
    G.IsMinWeightVertexCover (fun _ ↦ 1) C ↔
      C.Finite ∧ G.IsVertexCover C ∧ C.encard = G.vertexCoverNum := by
  constructor
  · rintro ⟨hC, hcov, hmin⟩
    refine ⟨hC, hcov, le_antisymm ?_ hcov.vertexCoverNum_le⟩
    obtain ⟨S, hS_card, hS_cov⟩ := G.vertexCoverNum_exists
    have hC_ne_top : C.encard ≠ ⊤ := Set.encard_ne_top_iff.mpr hC
    have hS_ne_top : S.encard ≠ ⊤ :=
      ne_top_of_le_ne_top hC_ne_top (hS_card ▸ hcov.vertexCoverNum_le)
    have hS_fin : S.Finite := Set.encard_ne_top_iff.mp hS_ne_top
    have hle := hmin hS_fin.toFinset (by simpa [hS_fin.coe_toFinset] using hS_cov)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
    have hC_enc : (hC.toFinset.card : ℕ∞) = C.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hC.coe_toFinset]
    have hS_enc : (hS_fin.toFinset.card : ℕ∞) = S.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hS_fin.coe_toFinset]
    rw [← hC_enc, ← hS_card, ← hS_enc]
    exact Nat.cast_le.mpr hle
  · rintro ⟨hC, hcov, hencard⟩
    refine ⟨hC, hcov, fun C' hC' ↦ ?_⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have hC_enc : (hC.toFinset.card : ℕ∞) = C.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hC.coe_toFinset]
    have hle : (hC.toFinset.card : ℕ∞) ≤ (C'.card : ℕ∞) := by
      rw [hC_enc, hencard, ← Set.encard_coe_eq_coe_finsetCard]
      exact hC'.vertexCoverNum_le
    exact Nat.cast_le.mp hle

end MinWeightVertexCover

/-! ### 2. Canonical Bipartite Vertex Cover and Lattice Structure -/

section CanonicalBipartiteVertexCover

/-- Given a graph `G`, vertex subsets `A, B : Set V`, and weights `w : V → ℕ`, the **canonical
bipartite vertex cover** `G.canonicalBipartiteVertexCover A B w` consists of the vertices in `A`
common to all minimum-weight vertex covers together with the vertices in `B` belonging to at least
one minimum-weight vertex cover. -/
def canonicalBipartiteVertexCover (G : SimpleGraph V) (A B : Set V) (w : V → ℕ) : Set V :=
  (⋂ C ∈ {C : Set V | G.IsMinWeightVertexCover w C}, C ∩ A) ∪
    (⋃ C ∈ {C : Set V | G.IsMinWeightVertexCover w C}, C ∩ B)

/-- Definitional expansion of `SimpleGraph.canonicalBipartiteVertexCover`. -/
lemma canonicalBipartiteVertexCover_def (G : SimpleGraph V) (A B : Set V) (w : V → ℕ) :
    G.canonicalBipartiteVertexCover A B w =
      (⋂ C ∈ {C : Set V | G.IsMinWeightVertexCover w C}, C ∩ A) ∪
        (⋃ C ∈ {C : Set V | G.IsMinWeightVertexCover w C}, C ∩ B) :=
  rfl

/-- Membership characterization for `SimpleGraph.canonicalBipartiteVertexCover`. -/
@[simp, grind =]
theorem mem_canonicalBipartiteVertexCover_iff (G : SimpleGraph V) (A B : Set V) (w : V → ℕ)
    (x : V) :
    x ∈ G.canonicalBipartiteVertexCover A B w ↔
      (∀ C : Set V, G.IsMinWeightVertexCover w C → x ∈ C ∩ A) ∨
        (∃ C : Set V, G.IsMinWeightVertexCover w C ∧ x ∈ C ∩ B) := by
  simp only [canonicalBipartiteVertexCover, Set.mem_union, Set.mem_iInter₂,
    Set.mem_iUnion₂, Set.mem_ofPred_eq, exists_prop]

/-- Membership characterization for `SimpleGraph.canonicalBipartiteVertexCover` when at least one
minimum-weight vertex cover exists. -/
theorem mem_canonicalBipartiteVertexCover_iff_of_exists {G : SimpleGraph V} {A B : Set V}
    {w : V → ℕ} (hex : ∃ C : Set V, G.IsMinWeightVertexCover w C) (x : V) :
    x ∈ G.canonicalBipartiteVertexCover A B w ↔
      (x ∈ A ∧ ∀ C : Set V, G.IsMinWeightVertexCover w C → x ∈ C) ∨
        (x ∈ B ∧ ∃ C : Set V, G.IsMinWeightVertexCover w C ∧ x ∈ C) := by
  obtain ⟨C₀, hC₀⟩ := hex
  rw [mem_canonicalBipartiteVertexCover_iff]
  constructor
  · rintro (h | ⟨C, hC, hxC, hxB⟩)
    · exact Or.inl ⟨(h C₀ hC₀).2, fun C hC ↦ (h C hC).1⟩
    · exact Or.inr ⟨hxB, C, hC, hxC⟩
  · rintro (⟨hxA, h⟩ | ⟨hxB, C, hC, hxC⟩)
    · exact Or.inl fun C hC ↦ ⟨h C hC, hxA⟩
    · exact Or.inr ⟨C, hC, hxC, hxB⟩

/-- Graph isomorphisms transport `SimpleGraph.canonicalBipartiteVertexCover`. -/
theorem Iso.image_canonicalBipartiteVertexCover {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (A B : Set V) (w : W → ℕ) :
    φ '' G.canonicalBipartiteVertexCover A B (fun v ↦ w (φ v)) =
      H.canonicalBipartiteVertexCover (φ '' A) (φ '' B) w := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [φ.injective.mem_set_image, mem_canonicalBipartiteVertexCover_iff,
    mem_canonicalBipartiteVertexCover_iff]
  constructor
  · rintro (h | ⟨C, hC, hxC, hxB⟩)
    · refine Or.inl fun C' hC' ↦ ?_
      have hpre : G.IsMinWeightVertexCover (fun v ↦ w (φ v)) (φ ⁻¹' C') := by
        rw [φ.isMinWeightVertexCover_iff]
        simpa [Set.image_preimage_eq _ φ.surjective] using hC'
      obtain ⟨hxpre, hxA⟩ := h (φ ⁻¹' C') hpre
      exact ⟨hxpre, ⟨x, hxA, rfl⟩⟩
    · refine Or.inr ⟨φ '' C, (φ.isMinWeightVertexCover_iff w C).mp hC, ?_, ?_⟩
      · exact ⟨x, hxC, rfl⟩
      · exact ⟨x, hxB, rfl⟩
  · rintro (h | ⟨C', hC', hxC', hxB'⟩)
    · refine Or.inl fun C hC ↦ ?_
      have hx := h (φ '' C) ((φ.isMinWeightVertexCover_iff w C).mp hC)
      exact ⟨φ.injective.mem_set_image.mp hx.1, φ.injective.mem_set_image.mp hx.2⟩
    · refine Or.inr ⟨φ ⁻¹' C', ?_, hxC', φ.injective.mem_set_image.mp hxB'⟩
      rw [φ.isMinWeightVertexCover_iff]
      simpa [Set.image_preimage_eq _ φ.surjective] using hC'

/-- Under strictly positive vertex weights, the canonical bipartite vertex cover of the edgeless
graph `⊥` is `∅`. -/
@[simp]
theorem canonicalBipartiteVertexCover_bot_of_pos (A B : Set V) {w : V → ℕ}
    (hw : ∀ v, 0 < w v) :
    (⊥ : SimpleGraph V).canonicalBipartiteVertexCover A B w = ∅ := by
  ext x
  simp [hw]

/-- If `G.IsBipartiteWith A B` and `C₁, C₂` are vertex covers of `G`, then
`(C₁ ∩ C₂ ∩ A) ∪ ((C₁ ∪ C₂) ∩ B)` is a vertex cover of `G`. -/
theorem IsBipartiteWith.isVertexCover_inter_union {G : SimpleGraph V} {A B C₁ C₂ : Set V}
    (hAB : G.IsBipartiteWith A B) (hC₁ : G.IsVertexCover C₁) (hC₂ : G.IsVertexCover C₂) :
    G.IsVertexCover ((C₁ ∩ C₂ ∩ A) ∪ ((C₁ ∪ C₂) ∩ B)) := by
  intro u v huv
  rcases hAB.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · by_cases hu1 : u ∈ C₁
    · by_cases hu2 : u ∈ C₂
      · exact Or.inl (Or.inl ⟨⟨hu1, hu2⟩, huA⟩)
      · have hv2 : v ∈ C₂ := (hC₂ huv).resolve_left hu2
        exact Or.inr (Or.inr ⟨Or.inr hv2, hvB⟩)
    · have hv1 : v ∈ C₁ := (hC₁ huv).resolve_left hu1
      exact Or.inr (Or.inr ⟨Or.inl hv1, hvB⟩)
  · by_cases hv1 : v ∈ C₁
    · by_cases hv2 : v ∈ C₂
      · exact Or.inr (Or.inl ⟨⟨hv1, hv2⟩, hvA⟩)
      · have hu2 : u ∈ C₂ := (hC₂ huv).resolve_right hv2
        exact Or.inl (Or.inr ⟨Or.inr hu2, huB⟩)
    · have hu1 : u ∈ C₁ := (hC₁ huv).resolve_right hv1
      exact Or.inl (Or.inr ⟨Or.inl hu1, huB⟩)

/-- If `G.IsBipartiteWith A B` and `C₁, C₂` are vertex covers of `G`, then
`((C₁ ∪ C₂) ∩ A) ∪ (C₁ ∩ C₂ ∩ B)` is a vertex cover of `G`. -/
theorem IsBipartiteWith.isVertexCover_union_inter {G : SimpleGraph V} {A B C₁ C₂ : Set V}
    (hAB : G.IsBipartiteWith A B) (hC₁ : G.IsVertexCover C₁) (hC₂ : G.IsVertexCover C₂) :
    G.IsVertexCover (((C₁ ∪ C₂) ∩ A) ∪ (C₁ ∩ C₂ ∩ B)) := by
  rw [Set.union_comm]
  exact hAB.symm.isVertexCover_inter_union hC₁ hC₂

/-- Under strictly positive vertex weights, every minimum-weight vertex cover `C` of a bipartite
graph `G.IsBipartiteWith A B` is contained in `A ∪ B`. -/
theorem IsBipartiteWith.subset_union_of_isMinWeightVertexCover {G : SimpleGraph V}
    {A B : Set V} {w : V → ℕ} {C : Set V}
    (hAB : G.IsBipartiteWith A B) (hw : ∀ v, 0 < w v) (hC : G.IsMinWeightVertexCover w C) :
    C ⊆ A ∪ B := by
  classical
  intro x hxC
  by_contra hxAB
  let C' : Finset V := hC.finite.toFinset.erase x
  have hC'cov : G.IsVertexCover (C' : Set V) := by
    intro u v huv
    have huAB : u ∈ A ∪ B := by
      rcases hAB.mem_of_adj huv with ⟨huA, _⟩ | ⟨huB, _⟩
      · exact Or.inl huA
      · exact Or.inr huB
    have hvAB : v ∈ A ∪ B := by
      rcases hAB.mem_of_adj huv with ⟨_, hvB⟩ | ⟨_, hvA⟩
      · exact Or.inr hvB
      · exact Or.inl hvA
    have hux : u ≠ x := fun h ↦ hxAB (h ▸ huAB)
    have hvx : v ≠ x := fun h ↦ hxAB (h ▸ hvAB)
    rcases hC.isVertexCover huv with huC | hvC
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨hux, hC.finite.mem_toFinset.mpr huC⟩))
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨hvx, hC.finite.mem_toFinset.mpr hvC⟩))
  have hle := hC.sum_le hC'cov
  have hxfin : x ∈ hC.finite.toFinset := hC.finite.mem_toFinset.mpr hxC
  have hsum : w x + ∑ v ∈ C', w v = ∑ v ∈ hC.finite.toFinset, w v :=
    Finset.add_sum_erase hC.finite.toFinset w hxfin
  have hwx : w x = 0 := by omega
  exact absurd hwx (hw x).ne'

/-- Lattice-meet closure of minimum-weight vertex covers under `(C₁ ∩ C₂ ∩ A) ∪ ((C₁ ∪ C₂) ∩ B)`
when all vertex weights are strictly positive. -/
theorem IsBipartiteWith.isMinWeightVertexCover_inter_union {G : SimpleGraph V}
    {A B : Set V} {w : V → ℕ} {C₁ C₂ : Set V}
    (hAB : G.IsBipartiteWith A B) (hw : ∀ v, 0 < w v)
    (hC₁ : G.IsMinWeightVertexCover w C₁) (hC₂ : G.IsMinWeightVertexCover w C₂) :
    G.IsMinWeightVertexCover w ((C₁ ∩ C₂ ∩ A) ∪ ((C₁ ∪ C₂) ∩ B)) := by
  classical
  let C_inf : Set V := (C₁ ∩ C₂ ∩ A) ∪ ((C₁ ∪ C₂) ∩ B)
  let C_sup : Set V := ((C₁ ∪ C₂) ∩ A) ∪ (C₁ ∩ C₂ ∩ B)
  have hsub1 : C₁ ⊆ A ∪ B := hAB.subset_union_of_isMinWeightVertexCover hw hC₁
  have hsub2 : C₂ ⊆ A ∪ B := hAB.subset_union_of_isMinWeightVertexCover hw hC₂
  have hUnion_fin : (C₁ ∪ C₂).Finite := hC₁.finite.union hC₂.finite
  have hinf_sub : C_inf ⊆ C₁ ∪ C₂ := by
    intro x hx
    rcases hx with ⟨⟨hx1, _⟩, _⟩ | ⟨hx12, _⟩
    · exact Or.inl hx1
    · exact hx12
  have hsup_sub : C_sup ⊆ C₁ ∪ C₂ := by
    intro x hx
    rcases hx with ⟨hx12, _⟩ | ⟨⟨hx1, _⟩, _⟩
    · exact hx12
    · exact Or.inl hx1
  have hinf_fin : C_inf.Finite := hUnion_fin.subset hinf_sub
  have hsup_fin : C_sup.Finite := hUnion_fin.subset hsup_sub
  have hinf_cov : G.IsVertexCover C_inf :=
    hAB.isVertexCover_inter_union hC₁.isVertexCover hC₂.isVertexCover
  have hsup_cov : G.IsVertexCover C_sup :=
    hAB.isVertexCover_union_inter hC₁.isVertexCover hC₂.isVertexCover
  have hUnion_eq : C_inf ∪ C_sup = C₁ ∪ C₂ := by
    ext x
    constructor
    · intro hx
      rcases hx with hxinf | hxsup
      · exact hinf_sub hxinf
      · exact hsup_sub hxsup
    · intro hx
      have hxAB : x ∈ A ∪ B := by
        rcases hx with hx1 | hx2
        · exact hsub1 hx1
        · exact hsub2 hx2
      rcases hxAB with hxA | hxB
      · exact Or.inr (Or.inl ⟨hx, hxA⟩)
      · exact Or.inl (Or.inr ⟨hx, hxB⟩)
  have hInter_eq : C_inf ∩ C_sup = C₁ ∩ C₂ := by
    ext x
    constructor
    · rintro ⟨hxinf, hxsup⟩
      rcases hxinf with ⟨hx12, hxA⟩ | ⟨_, hxB⟩
      · exact hx12
      · rcases hxsup with ⟨_, hxA⟩ | ⟨hx12, _⟩
        · exact absurd hxA (Set.disjoint_right.mp hAB.disjoint hxB)
        · exact hx12
    · rintro ⟨hx1, hx2⟩
      rcases hsub1 hx1 with hxA | hxB
      · exact ⟨Or.inl ⟨⟨hx1, hx2⟩, hxA⟩, Or.inl ⟨Or.inl hx1, hxA⟩⟩
      · exact ⟨Or.inr ⟨Or.inl hx1, hxB⟩, Or.inr ⟨⟨hx1, hx2⟩, hxB⟩⟩
  let F₁ : Finset V := hC₁.finite.toFinset
  let F₂ : Finset V := hC₂.finite.toFinset
  let Finf : Finset V := hinf_fin.toFinset
  let Fsup : Finset V := hsup_fin.toFinset
  have hFin_union : Finf ∪ Fsup = F₁ ∪ F₂ := by
    rw [← Finset.coe_inj]
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Finf, Fsup, F₁, F₂]
    exact hUnion_eq
  have hFin_inter : Finf ∩ Fsup = F₁ ∩ F₂ := by
    rw [← Finset.coe_inj]
    simp only [Finset.coe_inter, Set.Finite.coe_toFinset, Finf, Fsup, F₁, F₂]
    exact hInter_eq
  have hsum_eq :
      ∑ v ∈ Finf, w v + ∑ v ∈ Fsup, w v = ∑ v ∈ F₁, w v + ∑ v ∈ F₂, w v := by
    rw [← Finset.sum_union_inter, hFin_union, hFin_inter, Finset.sum_union_inter]
  have h1le_inf : ∑ v ∈ F₁, w v ≤ ∑ v ∈ Finf, w v :=
    hC₁.sum_le (by simpa [Finf, hinf_fin.coe_toFinset] using hinf_cov)
  have h2le_sup : ∑ v ∈ F₂, w v ≤ ∑ v ∈ Fsup, w v :=
    hC₂.sum_le (by simpa [Fsup, hsup_fin.coe_toFinset] using hsup_cov)
  have hinf_eq : ∑ v ∈ Finf, w v = ∑ v ∈ F₁, w v := by omega
  refine isMinWeightVertexCover_of_finite hinf_fin hinf_cov fun C' hC' ↦ ?_
  calc ∑ v ∈ hinf_fin.toFinset, w v = ∑ v ∈ F₁, w v := hinf_eq
    _ ≤ ∑ v ∈ C', w v := hC₁.sum_le hC'

/-- Lattice-join closure of minimum-weight vertex covers under `((C₁ ∪ C₂) ∩ A) ∪ (C₁ ∩ C₂ ∩ B)`
when all vertex weights are strictly positive. -/
theorem IsBipartiteWith.isMinWeightVertexCover_union_inter {G : SimpleGraph V}
    {A B : Set V} {w : V → ℕ} {C₁ C₂ : Set V}
    (hAB : G.IsBipartiteWith A B) (hw : ∀ v, 0 < w v)
    (hC₁ : G.IsMinWeightVertexCover w C₁) (hC₂ : G.IsMinWeightVertexCover w C₂) :
    G.IsMinWeightVertexCover w (((C₁ ∪ C₂) ∩ A) ∪ (C₁ ∩ C₂ ∩ B)) := by
  rw [Set.union_comm]
  exact hAB.symm.isMinWeightVertexCover_inter_union hw hC₁ hC₂

end CanonicalBipartiteVertexCover

/-! ### 3. Dulmage–Mendelsohn Canonical Realization and Automorphism Invariance -/

section DulmageMendelsohn

/-- Any minimum-weight vertex cover `C₀` minimizing `(C₀ ∩ A).ncard` satisfies
`C₀ ∩ A ⊆ C ∩ A` and `C ∩ B ⊆ C₀ ∩ B` for every minimum-weight vertex cover `C`, and hence
coincides with `G.canonicalBipartiteVertexCover A B w`. -/
theorem IsBipartiteWith.canonicalBipartiteVertexCover_eq_of_ncard_min {G : SimpleGraph V}
    {A B : Set V} {w : V → ℕ} {C₀ : Set V}
    (hAB : G.IsBipartiteWith A B) (hw : ∀ v, 0 < w v)
    (hC₀ : G.IsMinWeightVertexCover w C₀)
    (hmin : ∀ C : Set V, G.IsMinWeightVertexCover w C → (C₀ ∩ A).ncard ≤ (C ∩ A).ncard) :
    (∀ C : Set V, G.IsMinWeightVertexCover w C → C₀ ∩ A ⊆ C ∩ A ∧ C ∩ B ⊆ C₀ ∩ B) ∧
      G.canonicalBipartiteVertexCover A B w = C₀ := by
  classical
  have hsub0 : C₀ ⊆ A ∪ B := hAB.subset_union_of_isMinWeightVertexCover hw hC₀
  have hinc :
      ∀ C : Set V, G.IsMinWeightVertexCover w C → C₀ ∩ A ⊆ C ∩ A ∧ C ∩ B ⊆ C₀ ∩ B := by
    intro C hC
    let C' : Set V := (C₀ ∩ C ∩ A) ∪ ((C₀ ∪ C) ∩ B)
    have hC' : G.IsMinWeightVertexCover w C' :=
      hAB.isMinWeightVertexCover_inter_union hw hC₀ hC
    have hC'interA : C' ∩ A = C₀ ∩ C ∩ A := by
      ext x
      constructor
      · rintro ⟨⟨hx1, hx2⟩ | ⟨_, hxB⟩, hxA⟩
        · exact ⟨hx1, hxA⟩
        · exact absurd hxA (Set.disjoint_right.mp hAB.disjoint hxB)
      · rintro ⟨⟨hx0, hxC⟩, hxA⟩
        exact ⟨Or.inl ⟨⟨hx0, hxC⟩, hxA⟩, hxA⟩
    have hA_sub : C₀ ∩ C ∩ A ⊆ C₀ ∩ A := fun _ ⟨⟨hx0, _⟩, hxA⟩ ↦ ⟨hx0, hxA⟩
    have hA_fin : (C₀ ∩ A).Finite := hC₀.finite.subset Set.inter_subset_left
    have hA_card : (C₀ ∩ A).ncard ≤ (C₀ ∩ C ∩ A).ncard := by
      rw [← hC'interA]
      exact hmin C' hC'
    have hA_eq : C₀ ∩ C ∩ A = C₀ ∩ A :=
      Set.eq_of_subset_of_ncard_le hA_sub hA_card hA_fin
    have hC₀_sub_A : C₀ ∩ A ⊆ C ∩ A := by
      intro x hx
      rw [← hA_eq] at hx
      exact ⟨hx.1.2, hx.2⟩
    have hC₀_sub_C' : C₀ ⊆ C' := by
      intro x hx0
      rcases hsub0 hx0 with hxA | hxB
      · have hxCA : x ∈ C ∩ A := hC₀_sub_A ⟨hx0, hxA⟩
        exact Or.inl ⟨⟨hx0, hxCA.1⟩, hxA⟩
      · exact Or.inr ⟨Or.inl hx0, hxB⟩
    have hF₀_sub_F' : hC₀.finite.toFinset ⊆ hC'.finite.toFinset := by
      intro x hx
      exact hC'.finite.mem_toFinset.mpr (hC₀_sub_C' (hC₀.finite.mem_toFinset.mp hx))
    have hsum_le1 : ∑ v ∈ hC₀.finite.toFinset, w v ≤ ∑ v ∈ hC'.finite.toFinset, w v :=
      hC₀.sum_le_of_finite hC'.finite hC'.isVertexCover
    have hsum_le2 : ∑ v ∈ hC'.finite.toFinset, w v ≤ ∑ v ∈ hC₀.finite.toFinset, w v :=
      hC'.sum_le_of_finite hC₀.finite hC₀.isVertexCover
    have hsum_sdiff :
        ∑ v ∈ hC'.finite.toFinset \ hC₀.finite.toFinset, w v +
            ∑ v ∈ hC₀.finite.toFinset, w v =
          ∑ v ∈ hC'.finite.toFinset, w v :=
      Finset.sum_sdiff hF₀_sub_F'
    have hdiff_zero : ∑ v ∈ hC'.finite.toFinset \ hC₀.finite.toFinset, w v = 0 := by omega
    have hdiff_empty : hC'.finite.toFinset \ hC₀.finite.toFinset = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < ∑ v ∈ hC'.finite.toFinset \ hC₀.finite.toFinset, w v :=
        Finset.sum_pos' (fun v _ ↦ Nat.zero_le _) ⟨x, hx, hw x⟩
      omega
    have hC'_sub_C₀ : C' ⊆ C₀ := by
      intro x hxC'
      have hxF' : x ∈ hC'.finite.toFinset := hC'.finite.mem_toFinset.mpr hxC'
      have hxF₀ : x ∈ hC₀.finite.toFinset := by
        by_contra hxnot
        have hxmem : x ∈ hC'.finite.toFinset \ hC₀.finite.toFinset :=
          Finset.mem_sdiff.mpr ⟨hxF', hxnot⟩
        rw [hdiff_empty] at hxmem
        exact (Finset.notMem_empty x) hxmem
      exact hC₀.finite.mem_toFinset.mp hxF₀
    refine ⟨hC₀_sub_A, fun x ⟨hxC, hxB⟩ ↦ ?_⟩
    exact ⟨hC'_sub_C₀ (Or.inr ⟨Or.inr hxC, hxB⟩), hxB⟩
  refine ⟨hinc, ?_⟩
  ext x
  rw [mem_canonicalBipartiteVertexCover_iff_of_exists ⟨C₀, hC₀⟩]
  constructor
  · rintro (⟨_, hxall⟩ | ⟨_, C, hC, hxC⟩)
    · exact hxall C₀ hC₀
    · exact (hinc C hC).2 ⟨hxC, ‹_›⟩ |>.1
  · intro hx0
    rcases hsub0 hx0 with hxA | hxB
    · exact Or.inl ⟨hxA, fun C hC ↦ (hinc C hC).1 ⟨hx0, hxA⟩ |>.1⟩
    · exact Or.inr ⟨hxB, C₀, hC₀, hx0⟩

/-- **Canonical realization (Dulmage–Mendelsohn / Lovász–Plummer)**: for every bipartite simple
graph `G.IsBipartiteWith A B`, strictly positive weight function `w : V → ℕ`, and finite vertex
cover existence witness, there exists a minimum-weight vertex cover `C₀` realizing
`G.canonicalBipartiteVertexCover A B w = C₀` such that `C₀ ∩ A ⊆ C ∩ A` and `C ∩ B ⊆ C₀ ∩ B`
for every minimum-weight vertex cover `C`. -/
theorem IsBipartiteWith.canonicalBipartiteVertexCover_eq_minA {G : SimpleGraph V}
    {A B : Set V} {w : V → ℕ}
    (hAB : G.IsBipartiteWith A B) (hw : ∀ v, 0 < w v)
    (hfin : ∃ C₀ : Finset V, G.IsVertexCover (C₀ : Set V)) :
    ∃ C₀ : Set V, G.IsMinWeightVertexCover w C₀ ∧
      (∀ C : Set V, G.IsMinWeightVertexCover w C → C₀ ∩ A ⊆ C ∩ A ∧ C ∩ B ⊆ C₀ ∩ B) ∧
      G.canonicalBipartiteVertexCover A B w = C₀ := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_isMinWeightVertexCover G w hfin
  have hex : ∃ m : ℕ, ∃ C : Set V, G.IsMinWeightVertexCover w C ∧ (C ∩ A).ncard = m :=
    ⟨(C₁ ∩ A).ncard, C₁, hC₁, rfl⟩
  obtain ⟨C₀, hC₀, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ C : Set V, G.IsMinWeightVertexCover w C → (C₀ ∩ A).ncard ≤ (C ∩ A).ncard := by
    intro C hC
    rw [hcard]
    exact Nat.find_min' hex ⟨C, hC, rfl⟩
  obtain ⟨hinc, heq⟩ := hAB.canonicalBipartiteVertexCover_eq_of_ncard_min hw hC₀ hmin
  exact ⟨C₀, hC₀, hinc, heq⟩

/-- **Main theorem (Dulmage–Mendelsohn)**: for any bipartite simple graph `G.IsBipartiteWith A B`,
strictly positive weights `∀ v, 0 < w v`, and finite vertex cover existence witness, the canonical
bipartite vertex cover `G.canonicalBipartiteVertexCover A B w` is a minimum-weight vertex cover of
`G`. -/
theorem IsBipartiteWith.isMinWeightVertexCover_canonicalBipartiteVertexCover {G : SimpleGraph V}
    {A B : Set V} {w : V → ℕ}
    (hAB : G.IsBipartiteWith A B) (hw : ∀ v, 0 < w v)
    (hfin : ∃ C₀ : Finset V, G.IsVertexCover (C₀ : Set V)) :
    G.IsMinWeightVertexCover w (G.canonicalBipartiteVertexCover A B w) := by
  obtain ⟨C₀, hC₀, _, heq⟩ := hAB.canonicalBipartiteVertexCover_eq_minA hw hfin
  exact heq ▸ hC₀

/-- For any bipartite simple graph `G.IsBipartiteWith A B` and strictly positive weights
`∀ v, 0 < w v`, `G.canonicalBipartiteVertexCover A B w` is a vertex cover of `G` even without
assuming existence of a finite vertex cover. -/
theorem IsBipartiteWith.isVertexCover_canonicalBipartiteVertexCover {G : SimpleGraph V}
    {A B : Set V} {w : V → ℕ} (hAB : G.IsBipartiteWith A B) (hw : ∀ v, 0 < w v) :
    G.IsVertexCover (G.canonicalBipartiteVertexCover A B w) := by
  by_cases hfin : ∃ C₀ : Finset V, G.IsVertexCover (C₀ : Set V)
  · exact (hAB.isMinWeightVertexCover_canonicalBipartiteVertexCover hw hfin).isVertexCover
  · have huniv : G.canonicalBipartiteVertexCover A B w = Set.univ := by
      ext x
      simp only [mem_canonicalBipartiteVertexCover_iff, Set.mem_univ, iff_true]
      exact Or.inl fun C hC ↦
        False.elim (hfin ⟨hC.finite.toFinset, by simpa [hC.finite.coe_toFinset] using
          hC.isVertexCover⟩)
    rw [huniv]
    exact isVertexCover_univ

/-- For every minimum-weight vertex cover `C` of `G.IsBipartiteWith A B` (with `∀ v, 0 < w v`),
the canonical cover is minimal on `A` and maximal on `B`:
`G.canonicalBipartiteVertexCover A B w ∩ A ⊆ C ∩ A` and
`C ∩ B ⊆ G.canonicalBipartiteVertexCover A B w ∩ B`. -/
theorem IsBipartiteWith.canonicalBipartiteVertexCover_inter_subset {G : SimpleGraph V}
    {A B : Set V} {w : V → ℕ} {C : Set V}
    (hAB : G.IsBipartiteWith A B) (hw : ∀ v, 0 < w v) (hC : G.IsMinWeightVertexCover w C) :
    G.canonicalBipartiteVertexCover A B w ∩ A ⊆ C ∩ A ∧
      C ∩ B ⊆ G.canonicalBipartiteVertexCover A B w ∩ B := by
  have hfin : ∃ C₀ : Finset V, G.IsVertexCover (C₀ : Set V) :=
    ⟨hC.finite.toFinset, by simpa [hC.finite.coe_toFinset] using hC.isVertexCover⟩
  obtain ⟨C₀, _, hinc, heq⟩ := hAB.canonicalBipartiteVertexCover_eq_minA hw hfin
  rw [heq]
  exact hinc C hC

/-- **Automorphism invariance**: any graph automorphism `φ : G ≃g G` preserving `A`, `B`, and `w`
maps `G.canonicalBipartiteVertexCover A B w` onto itself. -/
theorem IsBipartiteWith.image_canonicalBipartiteVertexCover {G : SimpleGraph V}
    {A B : Set V} {w : V → ℕ} (φ : G ≃g G)
    (hA : φ '' A = A) (hB : φ '' B = B) (hw : ∀ v, w (φ v) = w v) :
    φ '' G.canonicalBipartiteVertexCover A B w = G.canonicalBipartiteVertexCover A B w := by
  have hfun : (fun v ↦ w (φ v)) = w := funext hw
  have himg := φ.image_canonicalBipartiteVertexCover A B w
  rwa [hfun, hA, hB] at himg

/-- **Unweighted canonical cover**: for a bipartite simple graph `G.IsBipartiteWith A B` admitting
a finite vertex cover, `G.canonicalBipartiteVertexCover A B (fun _ ↦ 1)` is a minimum-cardinality
(unit-weight) vertex cover of `G`. -/
theorem IsBipartiteWith.isMinWeightVertexCover_one_canonicalBipartiteVertexCover
    {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (hfin : ∃ C₀ : Finset V, G.IsVertexCover (C₀ : Set V)) :
    G.IsMinWeightVertexCover (fun _ ↦ 1) (G.canonicalBipartiteVertexCover A B (fun _ ↦ 1)) :=
  hAB.isMinWeightVertexCover_canonicalBipartiteVertexCover (fun _ ↦ Nat.one_pos) hfin

/-- The `Set.encard` of the unweighted canonical bipartite vertex cover equals `G.vertexCoverNum`
for every bipartite graph `G.IsBipartiteWith A B` (both when finite covers exist and when both
equal `⊤`). -/
theorem IsBipartiteWith.encard_canonicalBipartiteVertexCover_one_eq_vertexCoverNum
    {G : SimpleGraph V} {A B : Set V} (hAB : G.IsBipartiteWith A B) :
    (G.canonicalBipartiteVertexCover A B (fun _ ↦ 1)).encard = G.vertexCoverNum := by
  by_cases hfin : ∃ C₀ : Finset V, G.IsVertexCover (C₀ : Set V)
  · exact ((isMinWeightVertexCover_one_iff_encard_eq G _).mp
      (hAB.isMinWeightVertexCover_one_canonicalBipartiteVertexCover hfin)).2.2
  · have htop : G.vertexCoverNum = ⊤ := by
      by_contra hne
      exact hfin ((exists_finset_isVertexCover_iff_vertexCoverNum_ne_top G).mpr hne)
    have hinfV : Infinite V := by
      by_contra hnot
      have hfinV : Finite V := not_infinite_iff_finite.mp hnot
      classical
      have hF : Fintype V := Fintype.ofFinite V
      exact hfin ⟨Finset.univ, by simp⟩
    have huniv : G.canonicalBipartiteVertexCover A B (fun _ ↦ 1) = Set.univ := by
      ext x
      simp only [mem_canonicalBipartiteVertexCover_iff, Set.mem_univ, iff_true]
      exact Or.inl fun C hC ↦
        False.elim (hfin ⟨hC.finite.toFinset, by simpa [hC.finite.coe_toFinset] using
          hC.isVertexCover⟩)
    rw [huniv, htop, Set.encard_univ, ENat.card_eq_top_of_infinite]

/-- **Unweighted automorphism invariance**: any graph automorphism `φ : G ≃g G` preserving `A` and
`B` leaves `G.canonicalBipartiteVertexCover A B (fun _ ↦ 1)` invariant. -/
theorem IsBipartiteWith.image_canonicalBipartiteVertexCover_one {G : SimpleGraph V}
    {A B : Set V} (φ : G ≃g G) (hA : φ '' A = A) (hB : φ '' B = B) :
    φ '' G.canonicalBipartiteVertexCover A B (fun _ ↦ 1) =
      G.canonicalBipartiteVertexCover A B (fun _ ↦ 1) :=
  IsBipartiteWith.image_canonicalBipartiteVertexCover φ hA hB (fun _ ↦ rfl)

end DulmageMendelsohn

/-! ### 4. Non-Vacuity, Positive, and Sharpness Witnesses -/

section Witnesses

/-- Bipartition of `pathGraph 4` into `{0, 2}` and `{1, 3}`. -/
theorem isBipartiteWith_pathGraph_four :
    (pathGraph 4).IsBipartiteWith ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx
    fin_cases x <;> simp_all
  · intro u v huv
    rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all

/-- Exact classification of the minimum vertex covers of `pathGraph 4`: they are precisely
`{0, 2}`, `{1, 2}`, and `{1, 3}`. -/
theorem isMinWeightVertexCover_one_pathGraph_four_iff (C : Set (Fin 4)) :
    (pathGraph 4).IsMinWeightVertexCover (fun _ ↦ 1) C ↔
      C = ({0, 2} : Set (Fin 4)) ∨ C = ({1, 2} : Set (Fin 4)) ∨ C = ({1, 3} : Set (Fin 4)) := by
  have hcov02 : (pathGraph 4).IsVertexCover ({0, 2} : Set (Fin 4)) := by
    intro u v huv
    rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all
  have hcov12 : (pathGraph 4).IsVertexCover ({1, 2} : Set (Fin 4)) := by
    intro u v huv
    rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all
  have hcov13 : (pathGraph 4).IsVertexCover ({1, 3} : Set (Fin 4)) := by
    intro u v huv
    rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all
  have hge2 : ∀ C' : Finset (Fin 4), (pathGraph 4).IsVertexCover (C' : Set (Fin 4)) →
      2 ≤ C'.card := by
    intro C' hC'
    have hpair2 : ∀ a b : Fin 4, a ∈ C' → b ∈ C' → a ≠ b → 2 ≤ C'.card := by
      intro a b ha hb hab
      have hsub : ({a, b} : Finset (Fin 4)) ⊆ C' := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      simpa [Finset.card_pair hab] using Finset.card_le_card hsub
    have h01 : (0 : Fin 4) ∈ C' ∨ (1 : Fin 4) ∈ C' := by
      simpa using hC' (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1)
    have h23 : (2 : Fin 4) ∈ C' ∨ (3 : Fin 4) ∈ C' := by
      simpa using hC' (by simp [pathGraph_adj] : (pathGraph 4).Adj 2 3)
    rcases h01 with h0 | h1 <;> rcases h23 with h2 | h3
    · exact hpair2 0 2 h0 h2 (by decide)
    · exact hpair2 0 3 h0 h3 (by decide)
    · exact hpair2 1 2 h1 h2 (by decide)
    · exact hpair2 1 3 h1 h3 (by decide)
  constructor
  · rintro ⟨hC, hcov, hmin⟩
    have hle : hC.toFinset.card ≤ 2 := by
      have hmin02 := hmin ({0, 2} : Finset (Fin 4)) (by simpa using hcov02)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hmin02
      exact hmin02.trans (by decide)
    have hcard : hC.toFinset.card = 2 :=
      le_antisymm hle (hge2 hC.toFinset (by simpa [hC.coe_toFinset] using hcov))
    have hpair_eq : ∀ a b : Fin 4, a ∈ C → b ∈ C → a ≠ b → C = ({a, b} : Set (Fin 4)) := by
      intro a b ha hb hab
      have hsub : ({a, b} : Finset (Fin 4)) ⊆ hC.toFinset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact hC.mem_toFinset.mpr (by assumption)
      have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard, Finset.card_pair hab])
      have hcoe := congrArg (fun s : Finset (Fin 4) ↦ (s : Set (Fin 4))) heq.symm
      simpa [hC.coe_toFinset] using hcoe
    have h01 : (0 : Fin 4) ∈ C ∨ (1 : Fin 4) ∈ C := hcov (by simp [pathGraph_adj])
    have h12 : (1 : Fin 4) ∈ C ∨ (2 : Fin 4) ∈ C := hcov (by simp [pathGraph_adj])
    have h23 : (2 : Fin 4) ∈ C ∨ (3 : Fin 4) ∈ C := hcov (by simp [pathGraph_adj])
    rcases h01 with h0 | h1
    · rcases h23 with h2 | h3
      · exact Or.inl (hpair_eq 0 2 h0 h2 (by decide))
      · exfalso
        have h3_card : ∀ c : Fin 4, c ∈ C → c ≠ 0 → c ≠ 3 → False := by
          intro c hc hc0 hc3
          have hsub : ({0, c, 3} : Finset (Fin 4)) ⊆ hC.toFinset := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact hC.mem_toFinset.mpr (by assumption)
          have h3le := Finset.card_le_card hsub
          have hcard3 : ({0, c, 3} : Finset (Fin 4)).card = 3 := by
            fin_cases c <;> simp_all
          omega
        rcases h12 with h1 | h2
        · exact h3_card 1 h1 (by decide) (by decide)
        · exact h3_card 2 h2 (by decide) (by decide)
    · rcases h23 with h2 | h3
      · exact Or.inr (Or.inl (hpair_eq 1 2 h1 h2 (by decide)))
      · exact Or.inr (Or.inr (hpair_eq 1 3 h1 h3 (by decide)))
  · rintro (rfl | rfl | rfl)
    · rw [show ({0, 2} : Set (Fin 4)) = (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) by simp]
      rw [isMinWeightVertexCover_finset_iff]
      refine ⟨by simpa using hcov02, fun C' hC' ↦ ?_⟩
      simpa using hge2 C' hC'
    · rw [show ({1, 2} : Set (Fin 4)) = (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) by simp]
      rw [isMinWeightVertexCover_finset_iff]
      refine ⟨by simpa using hcov12, fun C' hC' ↦ ?_⟩
      simpa using hge2 C' hC'
    · rw [show ({1, 3} : Set (Fin 4)) = (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) by simp]
      rw [isMinWeightVertexCover_finset_iff]
      refine ⟨by simpa using hcov13, fun C' hC' ↦ ?_⟩
      simpa using hge2 C' hC'

/-- Evaluation of the canonical bipartite vertex cover on `pathGraph 4` with parts `{0, 2}` and
`{1, 3}`: it equals `{1, 3}`. -/
theorem canonicalBipartiteVertexCover_pathGraph_four :
    (pathGraph 4).canonicalBipartiteVertexCover ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4))
      (fun _ ↦ 1) = ({1, 3} : Set (Fin 4)) := by
  ext x
  have hex : ∃ C : Set (Fin 4), (pathGraph 4).IsMinWeightVertexCover (fun _ ↦ 1) C :=
    ⟨{0, 2}, (isMinWeightVertexCover_one_pathGraph_four_iff {0, 2}).mpr (Or.inl rfl)⟩
  rw [mem_canonicalBipartiteVertexCover_iff_of_exists hex]
  simp only [isMinWeightVertexCover_one_pathGraph_four_iff]
  fin_cases x <;> simp

/-- Reversal automorphism `i ↦ 3 - i` of `pathGraph 4`. -/
def pathGraphFourRev : pathGraph 4 ≃g pathGraph 4 where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro i j
    simp only [pathGraph_adj, Fin.revPerm_apply, Fin.val_rev]
    omega

/-- Evaluation of `SimpleGraph.pathGraphFourRev`. -/
@[simp]
theorem pathGraphFourRev_apply (i : Fin 4) : pathGraphFourRev i = i.rev :=
  rfl

/-- Sharpness of the part-preservation hypothesis in automorphism invariance: the reversal
automorphism `i ↦ 3 - i` of `pathGraph 4` swaps `{0, 2}` and `{1, 3}`, so it maps the
canonical cover `{1, 3}` to `{0, 2} ≠ {1, 3}` (whereas `{1, 2}` is the unique reversal-invariant
minimum vertex cover). -/
theorem image_pathGraphFourRev_canonicalBipartiteVertexCover :
    pathGraphFourRev '' ({0, 2} : Set (Fin 4)) = ({1, 3} : Set (Fin 4)) ∧
    pathGraphFourRev '' ({1, 3} : Set (Fin 4)) = ({0, 2} : Set (Fin 4)) ∧
    pathGraphFourRev ''
      ((pathGraph 4).canonicalBipartiteVertexCover ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4))
        (fun _ ↦ 1)) = ({0, 2} : Set (Fin 4)) ∧
    pathGraphFourRev ''
      ((pathGraph 4).canonicalBipartiteVertexCover ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4))
        (fun _ ↦ 1)) ≠
      (pathGraph 4).canonicalBipartiteVertexCover ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4))
        (fun _ ↦ 1) := by
  have hA : pathGraphFourRev '' ({0, 2} : Set (Fin 4)) = ({1, 3} : Set (Fin 4)) := by
    ext x; fin_cases x <;> simp
  have hB : pathGraphFourRev '' ({1, 3} : Set (Fin 4)) = ({0, 2} : Set (Fin 4)) := by
    ext x; fin_cases x <;> simp
  refine ⟨hA, hB, ?_, ?_⟩
  · rw [canonicalBipartiteVertexCover_pathGraph_four, hB]
  · rw [canonicalBipartiteVertexCover_pathGraph_four, hB]
    intro heq
    have h0 : (0 : Fin 4) ∈ ({1, 3} : Set (Fin 4)) :=
      heq ▸ (by simp : (0 : Fin 4) ∈ ({0, 2} : Set (Fin 4)))
    simp at h0

/-- Positive equivariance witness with multiple minimum vertex covers: on
`completeBipartiteGraph (Fin 2) (Fin 2)`, the canonical bipartite vertex cover with respect to
`(Set.range Sum.inl, Set.range Sum.inr)` equals `Set.range Sum.inr` (while `Set.range Sum.inl` is
another minimum vertex cover), and is invariant under the nontrivial bipartition-preserving
automorphism swapping both parts internally. -/
theorem canonicalBipartiteVertexCover_completeBipartite_fin2 :
    (completeBipartiteGraph (Fin 2) (Fin 2)).canonicalBipartiteVertexCover
      (Set.range Sum.inl) (Set.range Sum.inr) (fun _ ↦ 1) = Set.range Sum.inr ∧
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsMinWeightVertexCover (fun _ ↦ 1)
      (Set.range Sum.inl) := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  let A : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inl
  let B : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inr
  have hAB : G.IsBipartiteWith A B := IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 2)
  have hcovA : G.IsVertexCover A := by
    rintro u v huv
    rcases huv with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact Or.inl ⟨_, Sum.inl_getLeft u hu⟩
    · exact Or.inr ⟨_, Sum.inl_getLeft v hv⟩
  have hcovB : G.IsVertexCover B := by
    rintro u v huv
    rcases huv with ⟨_, hv⟩ | ⟨hu, _⟩
    · exact Or.inr ⟨_, Sum.inr_getRight v hv⟩
    · exact Or.inl ⟨_, Sum.inr_getRight u hu⟩
  have hge2 : ∀ C' : Finset (Fin 2 ⊕ Fin 2), G.IsVertexCover (C' : Set (Fin 2 ⊕ Fin 2)) →
      2 ≤ C'.card := by
    intro C' hC'
    have h0 : Sum.inl (0 : Fin 2) ∈ C' ∨ Sum.inr (0 : Fin 2) ∈ C' := by
      simpa using hC' (show G.Adj (.inl 0) (.inr 0) by simp [G])
    have h1 : Sum.inl (1 : Fin 2) ∈ C' ∨ Sum.inr (1 : Fin 2) ∈ C' := by
      simpa using hC' (show G.Adj (.inl 1) (.inr 1) by simp [G])
    have hcard2 : ∀ x y : Fin 2 ⊕ Fin 2, x ≠ y → x ∈ C' → y ∈ C' → 2 ≤ C'.card := by
      intro x y hxy hx hy
      have hsub : ({x, y} : Finset (Fin 2 ⊕ Fin 2)) ⊆ C' := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      simpa [Finset.card_pair hxy] using Finset.card_le_card hsub
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact hcard2 _ _ (by decide) h0 h1
    · exact hcard2 _ _ (by decide) h0 h1
    · exact hcard2 _ _ (by decide) h0 h1
    · exact hcard2 _ _ (by decide) h0 h1
  have hA_fin : A = (({.inl 0, .inl 1} : Finset (Fin 2 ⊕ Fin 2)) : Set (Fin 2 ⊕ Fin 2)) := by
    ext x
    rcases x with i | j
    · fin_cases i <;> simp [A]
    · simp [A]
  have hB_fin : B = (({.inr 0, .inr 1} : Finset (Fin 2 ⊕ Fin 2)) : Set (Fin 2 ⊕ Fin 2)) := by
    ext x
    rcases x with i | j
    · simp [B]
    · fin_cases j <;> simp [B]
  have hminA : G.IsMinWeightVertexCover (fun _ ↦ 1) A := by
    rw [hA_fin, isMinWeightVertexCover_finset_iff]
    refine ⟨by simpa [← hA_fin] using hcovA, fun C' hC' ↦ ?_⟩
    simpa using hge2 C' hC'
  have hminB : G.IsMinWeightVertexCover (fun _ ↦ 1) B := by
    rw [hB_fin, isMinWeightVertexCover_finset_iff]
    refine ⟨by simpa [← hB_fin] using hcovB, fun C' hC' ↦ ?_⟩
    simpa using hge2 C' hC'
  refine ⟨?_, hminA⟩
  ext x
  rw [mem_canonicalBipartiteVertexCover_iff_of_exists ⟨B, hminB⟩]
  constructor
  · rintro (⟨hxA, hxall⟩ | ⟨hxB, _⟩)
    · exact absurd (hxall B hminB) (Set.disjoint_left.mp hAB.disjoint hxA)
    · exact hxB
  · intro hxB
    exact Or.inr ⟨hxB, B, hminB, hxB⟩

/-- Automorphism invariance on `completeBipartiteGraph (Fin 2) (Fin 2)`: there exists a nontrivial
graph automorphism preserving both bipartition sides `Set.range Sum.inl` and `Set.range Sum.inr`
(and hence leaving the canonical bipartite vertex cover invariant). -/
theorem image_swap_canonicalBipartiteVertexCover_completeBipartite_fin2 :
    ∃ φ : completeBipartiteGraph (Fin 2) (Fin 2) ≃g completeBipartiteGraph (Fin 2) (Fin 2),
      φ ≠ RelIso.refl _ ∧
      φ '' Set.range Sum.inl = Set.range Sum.inl ∧
      φ '' Set.range Sum.inr = Set.range Sum.inr ∧
      φ '' (completeBipartiteGraph (Fin 2) (Fin 2)).canonicalBipartiteVertexCover
        (Set.range Sum.inl) (Set.range Sum.inr) (fun _ ↦ 1) =
      (completeBipartiteGraph (Fin 2) (Fin 2)).canonicalBipartiteVertexCover
        (Set.range Sum.inl) (Set.range Sum.inr) (fun _ ↦ 1) := by
  let φ : completeBipartiteGraph (Fin 2) (Fin 2) ≃g completeBipartiteGraph (Fin 2) (Fin 2) :=
    { toEquiv := Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1)
      map_rel_iff' := by
        intro x y
        rcases x with i | i <;> rcases y with j | j <;> simp }
  have hne : φ ≠ RelIso.refl _ := by
    intro h
    have h0 := DFunLike.congr_fun h (.inl 0)
    simp [φ] at h0
  have hA : φ '' Set.range Sum.inl = Set.range Sum.inl := by
    ext x
    rcases x with i | j
    · refine ⟨fun ⟨_, _, _⟩ ↦ ⟨i, rfl⟩, fun _ ↦ ⟨.inl (Equiv.swap 0 1 i), ⟨_, rfl⟩, ?_⟩⟩
      simp [φ]
    · simp [φ]
  have hB : φ '' Set.range Sum.inr = Set.range Sum.inr := by
    ext x
    rcases x with i | j
    · simp [φ]
    · refine ⟨fun ⟨_, _, _⟩ ↦ ⟨j, rfl⟩, fun _ ↦ ⟨.inr (Equiv.swap 0 1 j), ⟨_, rfl⟩, ?_⟩⟩
      simp [φ]
  exact ⟨φ, hne, hA, hB, IsBipartiteWith.image_canonicalBipartiteVertexCover_one φ hA hB⟩

end Witnesses

end SimpleGraph

namespace PaperLib.Combinatorics.BipartiteVertexCover

/-- Infinite star graph on `ℕ` centered at `0` (`0` is adjacent to every `n ≥ 1`). -/
def infiniteStarGraph : SimpleGraph ℕ where
  Adj u v := (u = 0 ∧ 0 < v) ∨ (v = 0 ∧ 0 < u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hpos⟩ | ⟨rfl, hpos⟩ <;> exact Nat.lt_irrefl 0 hpos⟩

/-- Adjacency characterization of
`PaperLib.Combinatorics.BipartiteVertexCover.infiniteStarGraph`. -/
@[simp]
theorem infiniteStarGraph_adj {u v : ℕ} :
    infiniteStarGraph.Adj u v ↔ (u = 0 ∧ 0 < v) ∨ (v = 0 ∧ 0 < u) :=
  Iff.rfl

end PaperLib.Combinatorics.BipartiteVertexCover

namespace SimpleGraph

section Witnesses

section

open PaperLib.Combinatorics.BipartiteVertexCover

/-- Infinite bipartite witness: `infiniteStarGraph` is bipartite with `{0}` and `{n : ℕ | 0 < n}`,
admits the finite vertex cover `{0}`, and has canonical bipartite vertex cover `{0}`. -/
theorem canonicalBipartiteVertexCover_infiniteStarGraph :
    infiniteStarGraph.IsBipartiteWith ({0} : Set ℕ) {n : ℕ | 0 < n} ∧
    infiniteStarGraph.IsMinWeightVertexCover (fun _ ↦ 1) ({0} : Set ℕ) ∧
    infiniteStarGraph.canonicalBipartiteVertexCover ({0} : Set ℕ) {n : ℕ | 0 < n}
      (fun _ ↦ 1) = ({0} : Set ℕ) := by
  have hAB : infiniteStarGraph.IsBipartiteWith ({0} : Set ℕ) {n : ℕ | 0 < n} := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro n rfl hpos
      exact Nat.lt_irrefl 0 hpos
    · intro u v huv
      rcases huv with ⟨rfl, hpos⟩ | ⟨rfl, hpos⟩
      · exact Or.inl ⟨rfl, hpos⟩
      · exact Or.inr ⟨hpos, rfl⟩
  have hcov0 : infiniteStarGraph.IsVertexCover ({0} : Set ℕ) := by
    intro u v huv
    rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hge1 : ∀ C' : Finset ℕ, infiniteStarGraph.IsVertexCover (C' : Set ℕ) → 1 ≤ C'.card := by
    intro C' hC'
    rcases hC' (show infiniteStarGraph.Adj 0 1 by simp) with h0 | h1
    · exact Finset.card_pos.mpr ⟨0, h0⟩
    · exact Finset.card_pos.mpr ⟨1, h1⟩
  have hmin0 : infiniteStarGraph.IsMinWeightVertexCover (fun _ ↦ 1) ({0} : Set ℕ) := by
    rw [show ({0} : Set ℕ) = (({0} : Finset ℕ) : Set ℕ) by simp, isMinWeightVertexCover_finset_iff]
    refine ⟨by simpa using hcov0, fun C' hC' ↦ ?_⟩
    simpa using hge1 C' hC'
  have huniq : ∀ C : Set ℕ,
      infiniteStarGraph.IsMinWeightVertexCover (fun _ ↦ 1) C → C = ({0} : Set ℕ) := by
    intro C hC
    have h0mem : (0 : ℕ) ∈ C := by
      by_contra h0
      have hpos_sub : {n : ℕ | 0 < n} ⊆ C := by
        intro n hn
        have hn' : 0 < n := hn
        exact (hC.isVertexCover (show infiniteStarGraph.Adj 0 n by simp [hn'])).resolve_left h0
      have hinf : ({n : ℕ | 0 < n} : Set ℕ).Infinite :=
        Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
          (fun _ _ h ↦ by dsimp at h; omega) (fun k ↦ Nat.succ_pos k)
      exact hinf (hC.finite.subset hpos_sub)
    have hle1 : hC.finite.toFinset.card ≤ 1 := by
      have hm := hC.sum_le (C' := ({0} : Finset ℕ)) (by simpa using hcov0)
      simpa using hm
    have hsub : ({0} : Finset ℕ) ⊆ hC.finite.toFinset := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact hC.finite.mem_toFinset.mpr h0mem
    have heq := Finset.eq_of_subset_of_card_le hsub (by simpa using hle1)
    have hcoe := congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) heq.symm
    simpa [hC.finite.coe_toFinset] using hcoe
  refine ⟨hAB, hmin0, ?_⟩
  ext x
  rw [mem_canonicalBipartiteVertexCover_iff_of_exists ⟨{0}, hmin0⟩]
  constructor
  · rintro (⟨_, hxall⟩ | ⟨_, C, hC, hxC⟩)
    · exact hxall {0} hmin0
    · rw [huniq C hC] at hxC
      exact hxC
  · rintro rfl
    exact Or.inl ⟨rfl, fun C hC ↦ by rw [huniq C hC]; rfl⟩

end

/-- Negative sharpness witness 1 (necessity of bipartiteness): the non-bipartite complete graph
`K₃ = (⊤ : SimpleGraph (Fin 3))` admits no minimum vertex cover invariant under all graph
automorphisms `⊤ ≃g ⊤`. -/
theorem not_exists_aut_invariant_isMinWeightVertexCover_top_fin3 :
    ¬ ∃ C : Set (Fin 3),
      (⊤ : SimpleGraph (Fin 3)).IsMinWeightVertexCover (fun _ ↦ 1) C ∧
        ∀ φ : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)), φ '' C = C := by
  rintro ⟨C, hC, hinv⟩
  have hcov01 :
      (⊤ : SimpleGraph (Fin 3)).IsVertexCover (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all
  have hle2 : hC.finite.toFinset.card ≤ 2 := by
    have hm := hC.sum_le hcov01
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hm
    exact hm.trans (by decide)
  have hne_univ : hC.finite.toFinset ≠ Finset.univ := by
    intro h
    have hcard3 : hC.finite.toFinset.card = 3 := by rw [h]; simp
    omega
  obtain ⟨x, hxnot⟩ : ∃ x : Fin 3, x ∉ C := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext v
    simp [hC.finite.mem_toFinset, hall v]
  let y : Fin 3 := x + 1
  have hxy : x ≠ y := by
    fin_cases x <;> decide
  let φ : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.swap x y
      map_rel_iff' := by
        intro u v
        exact (Equiv.swap x y).injective.ne_iff }
  have hy_not : y ∉ C := by
    intro hyC
    have hy_img : y ∈ φ '' C := by
      rw [hinv φ]
      exact hyC
    obtain ⟨z, hzC, hzy⟩ := hy_img
    have hzx : z = x := by
      apply φ.injective
      have hfx : φ x = y := Equiv.swap_apply_left x y
      exact hzy.trans hfx.symm
    exact hxnot (hzx ▸ hzC)
  rcases hC.isVertexCover (show (⊤ : SimpleGraph (Fin 3)).Adj x y by simp [hxy]) with hxC | hyC
  · exact hxnot hxC
  · exact hy_not hyC

/-- Negative sharpness witness 2 (necessity of strict positivity `∀ v, 0 < w v`): on the edgeless
graph `(⊥ : SimpleGraph ℕ)` with `A = {n | Even n}`, `B = {n | Odd n}`, and zero weight `w = 0`,
`canonicalBipartiteVertexCover` equals `{n | Odd n}`. -/
theorem canonicalBipartiteVertexCover_bot_zero :
    (⊥ : SimpleGraph ℕ).IsBipartiteWith {n : ℕ | Even n} {n : ℕ | Odd n} ∧
    (⊥ : SimpleGraph ℕ).canonicalBipartiteVertexCover {n : ℕ | Even n} {n : ℕ | Odd n}
      (fun _ ↦ 0) = {n : ℕ | Odd n} := by
  have hAB : (⊥ : SimpleGraph ℕ).IsBipartiteWith {n : ℕ | Even n} {n : ℕ | Odd n} := by
    refine ⟨?_, by simp⟩
    rw [Set.disjoint_left]
    intro n heven hodd
    exact Nat.not_even_iff_odd.mpr hodd heven
  have hmin_empty : (⊥ : SimpleGraph ℕ).IsMinWeightVertexCover (fun _ ↦ 0) (∅ : Set ℕ) :=
    ⟨Set.finite_empty, by simp, fun _ _ ↦ by simp⟩
  have hmin_sing : ∀ n : ℕ, (⊥ : SimpleGraph ℕ).IsMinWeightVertexCover (fun _ ↦ 0) {n} :=
    fun n ↦ ⟨Set.finite_singleton n, by simp, fun _ _ ↦ by simp⟩
  refine ⟨hAB, ?_⟩
  ext n
  rw [mem_canonicalBipartiteVertexCover_iff_of_exists ⟨∅, hmin_empty⟩]
  constructor
  · rintro (⟨_, hall⟩ | ⟨hnOdd, _⟩)
    · exact False.elim (hall ∅ hmin_empty)
    · exact hnOdd
  · intro hnOdd
    exact Or.inr ⟨hnOdd, {n}, hmin_sing n, rfl⟩

/-- When `w = 0` on `(⊥ : SimpleGraph ℕ)` with `A = {n | Even n}` and `B = {n | Odd n}`, the
canonical bipartite vertex cover is infinite. -/
theorem infinite_canonicalBipartiteVertexCover_bot_zero :
    ((⊥ : SimpleGraph ℕ).canonicalBipartiteVertexCover {n : ℕ | Even n} {n : ℕ | Odd n}
      (fun _ ↦ 0)).Infinite := by
  rw [canonicalBipartiteVertexCover_bot_zero.2]
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
    (fun _ _ h ↦ by dsimp at h; omega) (fun k ↦ ⟨k, by omega⟩)

/-- Consequently, when `∀ v, 0 < w v` is dropped, `canonicalBipartiteVertexCover` need not be a
minimum-weight vertex cover (as it can fail to be finite). -/
theorem not_isMinWeightVertexCover_canonicalBipartiteVertexCover_bot_zero :
    ¬ (⊥ : SimpleGraph ℕ).IsMinWeightVertexCover (fun _ ↦ 0)
      ((⊥ : SimpleGraph ℕ).canonicalBipartiteVertexCover {n : ℕ | Even n} {n : ℕ | Odd n}
        (fun _ ↦ 0)) :=
  fun h ↦ infinite_canonicalBipartiteVertexCover_bot_zero h.finite

end Witnesses

end SimpleGraph
