module

public import PaperLib.Combinatorics.Digraph.AntiAut
public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import PaperLib.Combinatorics.Digraph.Subgraph

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount

/-!
# Subdigraph Counts, Orbit–Stabilizer Identity, Converse Invariance, and Max-Degree Two

Foundational counting theory for unlabeled subdigraphs (`Digraph.Subgraph`) and labeled injective
copies (`Digraph.Copy`) of directed graphs (`Digraph V`) in host digraphs and tournaments, converse
invariance, closure operations, and the El Sahili–Ghazo Hanna theorem for maximum degree at most
two:

1. **Morphism and subdigraph counts**: finiteness theorems `Digraph.finite_subgraph`,
   `Digraph.finite_iso`, and `Digraph.finite_copy`; counts `Digraph.autCount`, `Digraph.ismCount`,
   `Digraph.pinnedIsmCount`, `Digraph.subdigraphCount`; and the orbit–stabilizer identity
   `Digraph.subdigraphCount_mul_autCount_eq_ismCount`.
2. **Converse invariance and closure operations**: `Digraph.IsConverseInvariant`,
   arbitrary finite-type tournament transfer (`Digraph.IsConverseInvariant.subdigraphCount_eq`,
   `.ismCount_eq`), self-converse/empty/converse/isomorphism closure, disjoint-union decomposition
   (`Digraph.IsConverseInvariant.sum`), and the single-arc flip identity
   (`Digraph.IsConverseInvariant.reverseArc_of_eraseArc`).
3. **Vertex-transitive arc addition**: `Digraph.IsVertexTransitivePair`, automatic non-adjacency in
   oriented digraphs, swap isomorphism `Digraph.IsVertexTransitivePair.isoInsertArcSwap`,
   `Digraph.IsVertexTransitivePair.two_mul_ismCount_insertArc`, and
   `Digraph.IsConverseInvariant.insertArc`.
4. **El Sahili–Ghazo Hanna theorem and witnesses**:
   `Digraph.IsOrientationOf.isConverseInvariant_of_forall_degree_le_two`,
   `Digraph.IsOrientationOf.isConverseInvariant_of_maxDegree_le_two`, a non-self-converse positive
   witness on `Fin 4`, and the `4`-vertex out-star counterexample.

## Main declarations

- `Digraph.finite_subgraph`, `Digraph.finite_iso`, `Digraph.finite_copy`,
  `Digraph.autCount`, `Digraph.ismCount`, `Digraph.pinnedIsmCount`, `Digraph.subdigraphCount`,
  `Digraph.subdigraphCount_mul_autCount_eq_ismCount`,
  `Digraph.subdigraphCount_eq_iff_ismCount_eq`, `Digraph.subdigraphCount_pos_iff_containsCopy`
- `Digraph.IsConverseInvariant`, `Digraph.IsConverseInvariant.finite`,
  `Digraph.IsConverseInvariant.isOriented`, `Digraph.isConverseInvariant_iff_forall_ismCount_eq`,
  `Digraph.IsConverseInvariant.subdigraphCount_eq`, `Digraph.IsConverseInvariant.ismCount_eq`,
  `Digraph.isConverseInvariant_reverse_iff`, `Digraph.Iso.isConverseInvariant_iff`,
  `Digraph.isConverseInvariant_of_nonempty_antiAut`, `Digraph.isConverseInvariant_bot`,
  `Digraph.IsConverseInvariant.sum`, `Digraph.IsConverseInvariant.disjointCopies`,
  `Digraph.IsConverseInvariant.reverseArc_of_eraseArc`
- `Digraph.IsVertexTransitivePair`,
  `Digraph.IsVertexTransitivePair.not_adj_of_isOriented`,
  `Digraph.IsVertexTransitivePair.isoInsertArcSwap`,
  `Digraph.IsVertexTransitivePair.two_mul_ismCount_insertArc`,
  `Digraph.IsConverseInvariant.insertArc`
- `Digraph.IsOrientationOf.isConverseInvariant_of_forall_degree_le_two`,
  `Digraph.IsOrientationOf.isConverseInvariant_of_maxDegree_le_two`,
  `Digraph.exists_fin_four_isConverseInvariant_and_isEmpty_antiAut`,
  `Digraph.not_isConverseInvariant_fin_four_outStar`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Subdigraphs, Morphism Counts, and the Orbit–Stabilizer Relation -/

section SubdigraphAndCounts

variable {U V W : Type*}

/-- Finiteness of `T.Subgraph` when the vertex type `W` is finite. -/
theorem finite_subgraph [Finite W] (T : Digraph W) : Finite T.Subgraph :=
  Finite.of_injective (fun H : T.Subgraph ↦ (H.verts, H.Adj)) fun _ _ h ↦ by
    rw [Prod.mk.injEq] at h
    exact Subgraph.ext h.1 h.2

/-- Finiteness of `D.Iso T` when the source vertex type `U` is finite. -/
theorem finite_iso [Finite U] (D : Digraph U) (T : Digraph W) : Finite (D.Iso T) :=
  Finite.of_injective (fun φ ↦ φ.toEquiv) RelIso.toEquiv_injective

/-- Finiteness of `D.Copy T` when both vertex types `U` and `W` are finite. -/
theorem finite_copy [Finite U] [Finite W] (D : Digraph U) (T : Digraph W) :
    Finite (D.Copy T) :=
  Finite.of_injective (fun f ↦ (f : U → W)) DFunLike.coe_injective

/-- The number of automorphisms `aut(D) = Nat.card (D.Iso D)` of a digraph `D`. -/
noncomputable def autCount (D : Digraph U) : ℕ := Nat.card (D.Iso D)

lemma autCount_def (D : Digraph U) : D.autCount = Nat.card (D.Iso D) := rfl

/-- The number of labeled copies (injective homomorphisms) `ism(D, T) = Nat.card (D.Copy T)`
of `D` in `T`. -/
noncomputable def ismCount (D : Digraph U) (T : Digraph W) : ℕ :=
  Nat.card (D.Copy T)

lemma ismCount_def (D : Digraph U) (T : Digraph W) :
    D.ismCount T = Nat.card (D.Copy T) := rfl

/-- The number `ism_{u → v}(D, T)` of labeled copies of `D` in `T` mapping `u` to `v`. -/
noncomputable def pinnedIsmCount (D : Digraph U) (T : Digraph W)
    (u : U) (v : W) : ℕ :=
  Nat.card { f : D.Copy T // f u = v }

lemma pinnedIsmCount_def (D : Digraph U) (T : Digraph W) (u : U) (v : W) :
    D.pinnedIsmCount T u v = Nat.card { f : D.Copy T // f u = v } := rfl

/-- The number `f_T(D)` of unlabeled subdigraphs `H : T.Subgraph` whose intrinsic digraph `H.coe`
is isomorphic to `D`. -/
noncomputable def subdigraphCount (D : Digraph U) (T : Digraph W) : ℕ :=
  Nat.card { H : T.Subgraph // Nonempty (H.coe.Iso D) }

lemma subdigraphCount_def (D : Digraph U) (T : Digraph W) :
    D.subdigraphCount T = Nat.card { H : T.Subgraph // Nonempty (H.coe.Iso D) } := rfl

/-- Every finite digraph has at least one automorphism (`RelIso.refl`). -/
theorem autCount_pos [Finite U] (D : Digraph U) : 0 < D.autCount := by
  rw [autCount_def]
  exact Nat.card_pos_iff.mpr ⟨⟨RelIso.refl D.Adj⟩, finite_iso D D⟩

/-- Automorphism count is invariant under arc reversal. -/
@[simp] theorem autCount_reverse (D : Digraph U) :
    D.reverse.autCount = D.autCount := by
  rw [autCount_def, autCount_def]
  refine Nat.card_congr ⟨Iso.reverse, Iso.reverse, ?_, ?_⟩ <;> · intro φ; ext u; rfl

/-- Digraph isomorphism preserves automorphism counts. -/
theorem Iso.autCount_eq {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) : D₁.autCount = D₂.autCount := by
  rw [autCount_def, autCount_def]
  exact Nat.card_congr
    ⟨fun α ↦ φ.symm.trans (α.trans φ), fun β ↦ φ.trans (β.trans φ.symm),
      fun α ↦ by ext x; simp, fun β ↦ by ext x; simp⟩

/-- Reversing both pattern and host digraphs preserves the labeled copy count. -/
@[simp] theorem ismCount_reverse (D : Digraph U) (T : Digraph W) :
    D.reverse.ismCount T.reverse = D.ismCount T := by
  rw [ismCount_def, ismCount_def]
  exact Nat.card_congr ⟨Copy.reverse, Copy.reverse, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Isomorphic pattern digraphs have the same labeled copy count in any host digraph. -/
theorem Iso.ismCount_eq_left {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Iso D₂) (T : Digraph W) :
    D₁.ismCount T = D₂.ismCount T := by
  rw [ismCount_def, ismCount_def]
  exact Nat.card_congr
    ⟨fun f ↦ f.comp (Copy.ofIso φ.symm), fun g ↦ g.comp (Copy.ofIso φ),
      fun f ↦ by ext x; simp, fun g ↦ by ext x; simp⟩

/-- Isomorphic host digraphs contain the same number of labeled copies of any pattern digraph. -/
theorem Iso.ismCount_eq_right (D : Digraph U) {T₁ : Digraph V} {T₂ : Digraph W} (ψ : T₁.Iso T₂) :
    D.ismCount T₁ = D.ismCount T₂ := by
  rw [ismCount_def, ismCount_def]
  exact Nat.card_congr
    ⟨fun f ↦ (Copy.ofIso ψ).comp f, fun g ↦ (Copy.ofIso ψ.symm).comp g,
      fun f ↦ by ext x; simp, fun g ↦ by ext x; simp⟩

/-- Reversing both pattern and host digraphs preserves the pinned labeled copy count. -/
@[simp] theorem pinnedIsmCount_reverse (D : Digraph U) (T : Digraph W)
    (u : U) (v : W) : D.reverse.pinnedIsmCount T.reverse u v = D.pinnedIsmCount T u v := by
  rw [pinnedIsmCount_def, pinnedIsmCount_def]
  exact Nat.card_congr
    ⟨fun ⟨f, hf⟩ ↦ ⟨f.reverse, hf⟩, fun ⟨g, hg⟩ ↦ ⟨g.reverse, hg⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Partitioning labeled copies of `D` in `T` by the image of a fixed vertex `u : U`. -/
theorem sum_pinnedIsmCount [Finite U] [Fintype W] (D : Digraph U) (T : Digraph W) (u : U) :
    ∑ v : W, D.pinnedIsmCount T u v = D.ismCount T := by
  simp_rw [pinnedIsmCount_def, ismCount_def]
  have hcard :
      Nat.card (Σ v : W, { f : D.Copy T // f u = v }) = Nat.card (D.Copy T) :=
    Nat.card_congr
      ⟨fun ⟨_, f, _⟩ ↦ f, fun f ↦ ⟨f u, f, rfl⟩, fun ⟨v, f, hf⟩ ↦ by subst hf; rfl, fun _ ↦ rfl⟩
  have : Finite (D.Copy T) := finite_copy D T
  rw [← hcard, Nat.card_sigma]

private def subgraphMapIso {T₁ : Digraph V} {T₂ : Digraph W} (ψ : T₁.Iso T₂)
    (H : T₁.Subgraph) : T₂.Subgraph where
  verts := ψ '' H.verts
  Adj x y := H.Adj (ψ.symm x) (ψ.symm y)
  adj_sub h := ψ.symm.map_rel_iff.mp (H.adj_sub h)
  head_vert h := ⟨ψ.symm _, H.head_vert h, ψ.apply_symm_apply _⟩
  tail_vert h := ⟨ψ.symm _, H.tail_vert h, ψ.apply_symm_apply _⟩

private lemma subgraphMapIso_symm {T₁ : Digraph V} {T₂ : Digraph W} (ψ : T₁.Iso T₂)
    (H : T₁.Subgraph) : subgraphMapIso ψ.symm (subgraphMapIso ψ H) = H := by
  ext x y
  · simp [subgraphMapIso]
  · change H.Adj (ψ.symm (ψ x)) (ψ.symm (ψ y)) ↔ H.Adj x y
    simp

private def subgraphCoeMapIso {T₁ : Digraph V} {T₂ : Digraph W} (ψ : T₁.Iso T₂)
    (H : T₁.Subgraph) : H.coe.Iso (subgraphMapIso ψ H).coe where
  toEquiv :=
    { toFun := fun x ↦ ⟨ψ x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨ψ.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1) }
  map_rel_iff' := fun {a b} ↦ by
    change H.Adj (ψ.symm (ψ a.1)) (ψ.symm (ψ b.1)) ↔ H.Adj a.1 b.1
    simp

/-- Reversing both pattern and host digraphs preserves the unlabeled subdigraph count. -/
@[simp] theorem subdigraphCount_reverse (D : Digraph U) (T : Digraph W) :
    D.reverse.subdigraphCount T.reverse = D.subdigraphCount T := by
  rw [subdigraphCount_def, subdigraphCount_def]
  refine Nat.card_congr
    ⟨fun ⟨H, h⟩ ↦ ⟨H.reverse, h.map fun ψ ↦ (H.coe_reverse ▸ ψ.reverse)⟩,
     fun ⟨H, h⟩ ↦ ⟨H.reverse, h.map fun ψ ↦ (H.coe_reverse ▸ ψ.reverse)⟩,
     fun ⟨H, _⟩ ↦ Subtype.ext H.reverse_reverse,
     fun ⟨H, _⟩ ↦ Subtype.ext H.reverse_reverse⟩

/-- Isomorphic pattern digraphs have the same unlabeled subdigraph count in any host digraph. -/
theorem Iso.subdigraphCount_eq_left {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Iso D₂)
    (T : Digraph W) :
    D₁.subdigraphCount T = D₂.subdigraphCount T := by
  rw [subdigraphCount_def, subdigraphCount_def]
  exact Nat.card_congr
    ⟨fun ⟨H, h⟩ ↦ ⟨H, h.map fun ψ ↦ ψ.trans φ⟩, fun ⟨H, h⟩ ↦ ⟨H, h.map fun ψ ↦ ψ.trans φ.symm⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Isomorphic host digraphs contain the same number of unlabeled subdigraphs isomorphic to `D`. -/
theorem Iso.subdigraphCount_eq_right (D : Digraph U) {T₁ : Digraph V} {T₂ : Digraph W}
    (ψ : T₁.Iso T₂) :
    D.subdigraphCount T₁ = D.subdigraphCount T₂ := by
  rw [subdigraphCount_def, subdigraphCount_def]
  refine Nat.card_congr
    ⟨fun ⟨H, h⟩ ↦ ⟨subgraphMapIso ψ H, h.map fun α ↦ (subgraphCoeMapIso ψ H).symm.trans α⟩,
     fun ⟨H, h⟩ ↦
       ⟨subgraphMapIso ψ.symm H, h.map fun α ↦ (subgraphCoeMapIso ψ.symm H).symm.trans α⟩,
     fun ⟨H, _⟩ ↦ Subtype.ext (subgraphMapIso_symm ψ H),
     fun ⟨H, _⟩ ↦ Subtype.ext (subgraphMapIso_symm ψ.symm H)⟩

/-- **Orbit–stabilizer identity**: `f_T(D) * aut(D) = ism(D, T)` for all digraphs `D, T`. -/
theorem subdigraphCount_mul_autCount_eq_ismCount (D : Digraph U) (T : Digraph W) :
    D.subdigraphCount T * D.autCount = D.ismCount T := by
  classical
  let SubT := { H : T.Subgraph // Nonempty (H.coe.Iso D) }
  let ref : ∀ H : SubT, D.Iso H.1.coe := fun H ↦ H.2.some.symm
  let toFun : D.Copy T → SubT × D.Iso D := fun f ↦
    let H : SubT := ⟨f.toSubgraph, ⟨f.isoToSubgraphCoe.symm⟩⟩
    (H, f.isoToSubgraphCoe.trans (ref H).symm)
  let invFun : SubT × D.Iso D → D.Copy T := fun ⟨H, α⟩ ↦
    H.1.toCopy.comp (Copy.ofIso (α.trans (ref H)))
  have heq_sub (H : SubT) (α : D.Iso D) : (invFun (H, α)).toSubgraph = H.1 := by
    refine Subgraph.ext (Set.ext fun x ↦ ⟨fun ⟨u, hu⟩ ↦ hu ▸ (α.trans (ref H) u).2, fun hx ↦
      ⟨(α.trans (ref H)).symm ⟨x, hx⟩,
        congrArg Subtype.val ((α.trans (ref H)).apply_symm_apply ⟨x, hx⟩)⟩⟩) ?_
    ext x y
    refine ⟨fun ⟨a, b, hab, hx, hy⟩ ↦ ?_, fun hxy ↦ ?_⟩
    · have hadj := (α.trans (ref H)).map_rel_iff.mpr hab
      rw [Subgraph.coe_adj] at hadj; exact hx ▸ hy ▸ hadj
    · refine ⟨(α.trans (ref H)).symm ⟨x, H.1.head_vert hxy⟩,
        (α.trans (ref H)).symm ⟨y, H.1.tail_vert hxy⟩,
        (α.trans (ref H)).map_rel_iff.mp (by rw [Subgraph.coe_adj]; simpa using hxy), ?_, ?_⟩
      · exact congrArg Subtype.val ((α.trans (ref H)).apply_symm_apply ⟨x, H.1.head_vert hxy⟩)
      · exact congrArg Subtype.val ((α.trans (ref H)).apply_symm_apply ⟨y, H.1.tail_vert hxy⟩)
  have hcoe {H₁ H₂ : SubT} (h : H₁ = H₂) {a b : U} (hab : (ref H₁ a).1 = (ref H₂ b).1) : a = b :=
    by subst h; exact (ref H₁).injective (Subtype.ext hab)
  have e : D.Copy T ≃ SubT × D.Iso D :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun f ↦ Copy.ext fun u ↦ by
        let H : SubT := ⟨f.toSubgraph, ⟨f.isoToSubgraphCoe.symm⟩⟩
        exact congrArg Subtype.val ((ref H).apply_symm_apply (f.isoToSubgraphCoe u))
      right_inv := fun ⟨H, α⟩ ↦ by
        let g := invFun (H, α)
        let H' : SubT := ⟨g.toSubgraph, ⟨g.isoToSubgraphCoe.symm⟩⟩
        have hH : H' = H := Subtype.ext (heq_sub H α)
        refine Prod.ext hH ?_; ext u
        refine hcoe hH ?_
        change (ref H' ((ref H').symm (g.isoToSubgraphCoe u))).1 = ((α.trans (ref H)) u).1
        simp only [RelIso.apply_symm_apply]; rfl }
  rw [subdigraphCount_def, autCount_def, ismCount_def, Nat.card_congr e, Nat.card_prod]

/-- Equivalence of subdigraph counts and labeled copy counts for comparing `D` and `D.reverse`. -/
theorem subdigraphCount_eq_iff_ismCount_eq [Finite U] (D : Digraph U) (T : Digraph W) :
    D.subdigraphCount T = D.reverse.subdigraphCount T ↔
      D.ismCount T = D.reverse.ismCount T := by
  have h1 := subdigraphCount_mul_autCount_eq_ismCount D T
  have h2 := subdigraphCount_mul_autCount_eq_ismCount D.reverse T
  rw [autCount_reverse] at h2
  rw [← h1, ← h2]
  exact (mul_left_injective₀ (Nat.ne_of_gt D.autCount_pos)).eq_iff.symm

/-- `T` has at least one subdigraph isomorphic to `D` if and only if `T` contains a copy of `D`.
-/
theorem subdigraphCount_pos_iff_containsCopy [Finite U] [Finite W]
    (D : Digraph U) (T : Digraph W) :
    0 < D.subdigraphCount T ↔ D.ContainsCopy T := by
  rw [containsCopy_iff]
  have hpos : 0 < D.subdigraphCount T * D.autCount ↔ 0 < D.subdigraphCount T :=
    mul_pos_iff_of_pos_right D.autCount_pos
  rw [← hpos, subdigraphCount_mul_autCount_eq_ismCount, ismCount_def, Nat.card_pos_iff]
  exact ⟨fun ⟨hne, _⟩ ↦ hne, fun hne ↦ ⟨hne, finite_copy D T⟩⟩

end SubdigraphAndCounts

/-! ### Section 2: Converse Invariance, Disjoint Unions, and Arc Flips -/

section ConverseInvariant

variable {U V W : Type*}

/-- A digraph `D` is **converse invariant** if its vertex type is finite, it is oriented
(asymmetric), and `f_T(D) = f_T(-D)` for every finite tournament `T` on `Fin n`. -/
def IsConverseInvariant (D : Digraph U) : Prop :=
  Finite U ∧ D.IsOriented ∧ ∀ (n : ℕ) (T : Digraph (Fin n)),
    T.IsTournament → D.subdigraphCount T = D.reverse.subdigraphCount T

lemma isConverseInvariant_def (D : Digraph U) :
    D.IsConverseInvariant = (Finite U ∧ D.IsOriented ∧ ∀ (n : ℕ) (T : Digraph (Fin n)),
      T.IsTournament → D.subdigraphCount T = D.reverse.subdigraphCount T) := rfl

@[grind =] theorem isConverseInvariant_iff {D : Digraph U} :
    D.IsConverseInvariant ↔ Finite U ∧ D.IsOriented ∧ ∀ (n : ℕ) (T : Digraph (Fin n)),
      T.IsTournament → D.subdigraphCount T = D.reverse.subdigraphCount T := .rfl

/-- Converse-invariant digraphs have a finite vertex type. -/
theorem IsConverseInvariant.finite {D : Digraph U} (hD : D.IsConverseInvariant) : Finite U :=
  hD.1

/-- Converse-invariant digraphs are oriented (asymmetric). -/
theorem IsConverseInvariant.isOriented {D : Digraph U} (hD : D.IsConverseInvariant) :
    D.IsOriented := hD.2.1

/-- Converse invariance yields `f_T(D) = f_T(-D)` for every finite tournament `T` on an arbitrary
finite vertex type `W`. -/
theorem IsConverseInvariant.subdigraphCount_eq [Finite W] {D : Digraph U}
    (hD : D.IsConverseInvariant) {T : Digraph W} (hT : T.IsTournament) :
    D.subdigraphCount T = D.reverse.subdigraphCount T := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let e := Fintype.equivFin W
  let T' : Digraph (Fin (Fintype.card W)) := T.mapEquiv e
  have φ : T.Iso T' := T.isoMapEquiv e
  have hT' : T'.IsTournament := φ.isTournament_iff.mp hT
  calc D.subdigraphCount T
      = D.subdigraphCount T' := Iso.subdigraphCount_eq_right D φ
    _ = D.reverse.subdigraphCount T' := hD.2.2 (Fintype.card W) T' hT'
    _ = D.reverse.subdigraphCount T := (Iso.subdigraphCount_eq_right D.reverse φ).symm

/-- Converse invariance yields `ism(D, T) = ism(-D, T)` for every finite tournament `T` on an
arbitrary finite vertex type `W`. -/
theorem IsConverseInvariant.ismCount_eq [Finite W] {D : Digraph U}
    (hD : D.IsConverseInvariant) {T : Digraph W} (hT : T.IsTournament) :
    D.ismCount T = D.reverse.ismCount T := by
  have := hD.finite
  exact (D.subdigraphCount_eq_iff_ismCount_eq T).mp (hD.subdigraphCount_eq hT)

/-- On a finite vertex type, converse invariance is equivalent to being oriented and having equal
labeled copy counts `ism(D, T) = ism(-D, T)` in every finite tournament `T` on `Fin n`. -/
theorem isConverseInvariant_iff_forall_ismCount_eq [Finite U] {D : Digraph U} :
    D.IsConverseInvariant ↔ D.IsOriented ∧ ∀ (n : ℕ) (T : Digraph (Fin n)),
      T.IsTournament → D.ismCount T = D.reverse.ismCount T := by
  rw [isConverseInvariant_iff]
  simp_rw [subdigraphCount_eq_iff_ismCount_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨‹Finite U›, h⟩⟩

/-- Converse invariance is invariant under global arc reversal `D ↦ D.reverse`. -/
@[simp] theorem isConverseInvariant_reverse_iff {D : Digraph U} :
    D.reverse.IsConverseInvariant ↔ D.IsConverseInvariant := by
  simp only [isConverseInvariant_iff, isOriented_reverse_iff, reverse_reverse]
  exact ⟨fun ⟨hf, h1, h2⟩ ↦ ⟨hf, h1, fun n T hT ↦ (h2 n T hT).symm⟩,
    fun ⟨hf, h1, h2⟩ ↦ ⟨hf, h1, fun n T hT ↦ (h2 n T hT).symm⟩⟩

/-- Converse invariance is preserved under global arc reversal `D ↦ D.reverse`. -/
theorem IsConverseInvariant.reverse {D : Digraph U} (hD : D.IsConverseInvariant) :
    D.reverse.IsConverseInvariant :=
  isConverseInvariant_reverse_iff.mpr hD

/-- Converse invariance is invariant under digraph isomorphism. -/
theorem Iso.isConverseInvariant_iff {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) : D₁.IsConverseInvariant ↔ D₂.IsConverseInvariant := by
  rw [isConverseInvariant_def, isConverseInvariant_def]
  refine and_congr ⟨fun h ↦ Finite.of_equiv U φ.toEquiv, fun h ↦ Finite.of_equiv V φ.toEquiv.symm⟩
    (and_congr φ.isOriented_iff (forall₃_congr fun n T _ ↦ ?_))
  rw [φ.subdigraphCount_eq_left T, φ.reverse.subdigraphCount_eq_left T]

/-- Every self-converse oriented finite digraph (`Nonempty D.AntiAut`) is converse invariant. -/
theorem isConverseInvariant_of_nonempty_antiAut [Finite U] {D : Digraph U}
    (hD : D.IsOriented) (hanti : Nonempty D.AntiAut) : D.IsConverseInvariant :=
  ⟨‹Finite U›, hD, fun _ T _ ↦ hanti.some.subdigraphCount_eq_left T⟩

/-- Every empty digraph `⊥` on a finite vertex type is converse invariant. -/
@[simp] theorem isConverseInvariant_bot [Finite U] :
    (⊥ : Digraph U).IsConverseInvariant := by
  refine isConverseInvariant_of_nonempty_antiAut isOriented_bot ⟨⟨Equiv.refl U, ?_⟩⟩
  intro x y; simp

/-- Disjoint-union decomposition of copies: a copy of `D₁.sum D₂` in `T` is equivalent to a copy
`f₁` of `D₁` in `T` paired with a copy `f₂` of `D₂` in the induced subdigraph
`T.induce (Set.range f₁)ᶜ`. -/
def Copy.sumEquiv (D₁ : Digraph U) (D₂ : Digraph V) (T : Digraph W) :
    (D₁.sum D₂).Copy T ≃ Σ f₁ : D₁.Copy T, D₂.Copy (T.induce (Set.range f₁)ᶜ) where
  toFun f :=
    let f₁ : D₁.Copy T := f.comp (Copy.inl D₁ D₂)
    ⟨f₁,
      { toHom :=
          ⟨fun v ↦ ⟨f (.inr v), by rintro ⟨u, hu⟩; exact Sum.inl_ne_inr (f.injective hu)⟩,
           fun {v₁ v₂} hv ↦ induce_adj.mpr (f.map_adj hv)⟩
        injective' := fun {v₁ v₂} h ↦ Sum.inr_injective (f.injective (congrArg Subtype.val h)) }⟩
  invFun p :=
    { toHom :=
        ⟨Sum.elim p.1 (fun v ↦ (p.2 v).1), fun {x y} hxy ↦ by
          cases x <;> cases y
          exacts [p.1.map_adj hxy, hxy.elim, hxy.elim, induce_adj.mp (p.2.map_adj hxy)]⟩
      injective' := fun {x y} hxy ↦ by
        rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
        · exact congrArg Sum.inl (p.1.injective hxy)
        · exact ((p.2 v₂).2 ⟨u₁, hxy⟩).elim
        · exact ((p.2 v₁).2 ⟨u₂, hxy.symm⟩).elim
        · exact congrArg Sum.inr (p.2.injective (Subtype.ext hxy)) }
  left_inv f := Copy.ext fun x ↦ by cases x <;> rfl
  right_inv p := Sigma.ext (Copy.ext fun _ ↦ rfl) (heq_of_eqRec_eq rfl (Copy.ext fun _ ↦ rfl))

/-- First component of `Copy.sumEquiv D₁ D₂ T f`. -/
theorem Copy.sumEquiv_apply_fst (D₁ : Digraph U) (D₂ : Digraph V) (T : Digraph W)
    (f : (D₁.sum D₂).Copy T) : (Copy.sumEquiv D₁ D₂ T f).1 = f.comp (Copy.inl D₁ D₂) := rfl

@[simp] theorem Copy.sumEquiv_apply_fst_apply (D₁ : Digraph U) (D₂ : Digraph V) (T : Digraph W)
    (f : (D₁.sum D₂).Copy T) (u : U) : (Copy.sumEquiv D₁ D₂ T f).1 u = f (.inl u) := rfl

@[simp] theorem Copy.sumEquiv_apply_snd_coe (D₁ : Digraph U) (D₂ : Digraph V) (T : Digraph W)
    (f : (D₁.sum D₂).Copy T) (v : V) : ((Copy.sumEquiv D₁ D₂ T f).2 v : W) = f (.inr v) := rfl

@[simp] theorem Copy.sumEquiv_symm_apply_inl (D₁ : Digraph U) (D₂ : Digraph V) (T : Digraph W)
    (p : Σ f₁ : D₁.Copy T, D₂.Copy (T.induce (Set.range f₁)ᶜ)) (u : U) :
    (Copy.sumEquiv D₁ D₂ T).symm p (.inl u) = p.1 u := rfl

@[simp] theorem Copy.sumEquiv_symm_apply_inr (D₁ : Digraph U) (D₂ : Digraph V) (T : Digraph W)
    (p : Σ f₁ : D₁.Copy T, D₂.Copy (T.induce (Set.range f₁)ᶜ)) (v : V) :
    (Copy.sumEquiv D₁ D₂ T).symm p (.inr v) = (p.2 v).1 := rfl

private lemma Copy.ismCount_sum_eq_sum [Finite V] [Finite W]
    (D₁ : Digraph U) (D₂ : Digraph V) (T : Digraph W) [Fintype (D₁.Copy T)] :
    (D₁.sum D₂).ismCount T = ∑ f₁ : D₁.Copy T, D₂.ismCount (T.induce (Set.range f₁)ᶜ) := by
  have (a : D₁.Copy T) : Finite (D₂.Copy (T.induce (Set.range a)ᶜ)) := finite_copy _ _
  rw [ismCount_def, Nat.card_congr (Copy.sumEquiv D₁ D₂ T), Nat.card_sigma]
  rfl

private lemma sum_reverse_eq (D₁ : Digraph U) (D₂ : Digraph V) :
    (D₁.sum D₂).reverse = D₁.reverse.sum D₂.reverse := by
  ext x y; cases x <;> cases y <;> simp

private def sumSwapIso (D₁ : Digraph U) (D₂ : Digraph V) : (D₁.sum D₂).Iso (D₂.sum D₁) where
  toEquiv := Equiv.sumComm U V
  map_rel_iff' := by intro x y; cases x <;> cases y <;> simp

/-- Disjoint union of two converse-invariant digraphs is converse invariant. -/
theorem IsConverseInvariant.sum {D₁ : Digraph U} {D₂ : Digraph V}
    (h₁ : D₁.IsConverseInvariant) (h₂ : D₂.IsConverseInvariant) :
    (D₁.sum D₂).IsConverseInvariant := by
  have := h₁.finite
  have := h₂.finite
  rw [isConverseInvariant_iff_forall_ismCount_eq]
  refine ⟨isOriented_sum_iff.mpr ⟨h₁.isOriented, h₂.isOriented⟩, fun n T hT ↦ ?_⟩
  classical
  let _ : Fintype (D₁.Copy T) := @Fintype.ofFinite _ (finite_copy D₁ T)
  let _ : Fintype (D₂.reverse.Copy T) := @Fintype.ofFinite _ (finite_copy D₂.reverse T)
  have step1 : (D₁.sum D₂).ismCount T = (D₁.sum D₂.reverse).ismCount T := by
    rw [Copy.ismCount_sum_eq_sum, Copy.ismCount_sum_eq_sum]
    exact Finset.sum_congr rfl fun f₁ _ ↦ h₂.ismCount_eq (hT.induce (Set.range f₁)ᶜ)
  have step2 : (D₁.sum D₂.reverse).ismCount T = (D₂.reverse.sum D₁).ismCount T :=
    (sumSwapIso D₁ D₂.reverse).ismCount_eq_left T
  have step3 : (D₂.reverse.sum D₁).ismCount T = (D₂.reverse.sum D₁.reverse).ismCount T := by
    rw [Copy.ismCount_sum_eq_sum, Copy.ismCount_sum_eq_sum]
    exact Finset.sum_congr rfl fun f₂ _ ↦ h₁.ismCount_eq (hT.induce (Set.range f₂)ᶜ)
  have step4 : (D₂.reverse.sum D₁.reverse).ismCount T = (D₁.reverse.sum D₂.reverse).ismCount T :=
    (sumSwapIso D₂.reverse D₁.reverse).ismCount_eq_left T
  rw [step1, step2, step3, step4, ← sum_reverse_eq]

private lemma isConverseInvariant_disjointCopies_fin (k : ℕ) {D : Digraph U}
    (hD : D.IsConverseInvariant) : (disjointCopies (Fin k) D).IsConverseInvariant := by
  have := hD.finite
  induction k with
  | zero =>
    have hbot : disjointCopies (Fin 0) D = ⊥ := by ext ⟨i, _⟩; exact i.elim0
    rw [hbot]; exact isConverseInvariant_bot
  | succ k ih =>
    let e : (Fin k × U) ⊕ U ≃ Fin (k + 1) × U :=
      { toFun := Sum.elim (fun p ↦ (p.1.castSucc, p.2)) (fun u ↦ (Fin.last k, u))
        invFun := fun (i, u) ↦ if h : i.val < k then .inl (⟨i.val, h⟩, u) else .inr u
        left_inv := fun x ↦ by cases x with
          | inl p => simp [p.1.isLt]
          | inr u => simp
        right_inv := fun (i, u) ↦ by
          by_cases h : i.val < k
          · simp [h]
          · have hi : i = Fin.last k := Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
            subst hi; simp }
    have φ : ((disjointCopies (Fin k) D).sum D).Iso (disjointCopies (Fin (k + 1)) D) :=
      { toEquiv := e
        map_rel_iff' := fun {x y} ↦ by
          cases x <;> cases y <;> simp [e, Fin.ext_iff] <;> omega }
    exact φ.isConverseInvariant_iff.mp (ih.sum hD)

/-- Any finite disjoint union of copies of a converse-invariant digraph is converse invariant. -/
theorem IsConverseInvariant.disjointCopies {ι : Type*} [Finite ι] {D : Digraph U}
    (hD : D.IsConverseInvariant) : (_root_.Digraph.disjointCopies ι D).IsConverseInvariant := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let e : (Fin (Fintype.card ι) × U) ≃ (ι × U) :=
    Equiv.prodCongr (Fintype.equivFin ι).symm (Equiv.refl U)
  have φ : (_root_.Digraph.disjointCopies (Fin (Fintype.card ι)) D).Iso
      (_root_.Digraph.disjointCopies ι D) :=
    { toEquiv := e, map_rel_iff' := fun {x y} ↦ by simp [e] }
  exact φ.isConverseInvariant_iff.mp (isConverseInvariant_disjointCopies_fin (Fintype.card ι) hD)

/-- Partition of copies of `D.eraseArc u v` in a tournament `T` into copies of `D` and copies of
`D.reverseArc u v` whenever `D` is oriented and `D.Adj u v`. -/
def Copy.eraseArcSumEquiv {D : Digraph U} (hD : D.IsOriented) {u v : U} (huv : D.Adj u v)
    {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament) :
    D.Copy T ⊕ (D.reverseArc u v).Copy T ≃ (D.eraseArc u v).Copy T where
  toFun := Sum.elim
    (fun f ↦ f.comp (Copy.ofLE (D.eraseArc_le u v)))
    (fun g ↦ g.comp (Copy.ofLE fun x y ⟨hxy, hnot⟩ ↦ by
      rw [reverseArc_adj]; right
      exact ⟨fun h' ↦ hnot (h'.elim _root_.id fun ⟨hx, hy⟩ ↦
        False.elim (hD huv (hx ▸ hy ▸ hxy))), hxy⟩))
  invFun h :=
    have hne : u ≠ v := hD.isLoopless.ne_of_adj huv
    if hadj : T.Adj (h u) (h v) then
      .inl
        { toHom := ⟨h, fun {x y} hxy ↦ by
            by_cases hxu : x = u ∧ y = v
            · rcases hxu with ⟨rfl, rfl⟩; exact hadj
            · exact h.map_adj ⟨hxy, hxu⟩⟩
          injective' := h.injective }
    else
      .inr
        { toHom := ⟨h, fun {x y} hxy ↦ by
            rw [reverseArc_adj] at hxy
            rcases hxy with ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, hyx⟩ | ⟨hnot, hxy⟩
            · rcases hx, hy with ⟨rfl, rfl⟩; exact absurd huv (fun _ ↦ hD hyx huv)
            · rcases hx, hy with ⟨rfl, rfl⟩
              exact (hT.adj_or_adj (h.injective.ne hne)).resolve_left hadj
            · exact h.map_adj ⟨hxy, fun hxu ↦ hnot (.inl hxu)⟩⟩
          injective' := h.injective }
  left_inv s := by
    cases s with
    | inl f =>
      have hf : T.Adj (f u) (f v) := f.map_adj huv
      dsimp only; split_ifs with h
      · exact congrArg Sum.inl (Copy.ext fun _ ↦ rfl)
      · exact absurd hf h
    | inr g =>
      have hg : T.Adj (g v) (g u) :=
        g.map_adj (by rw [reverseArc_adj]; exact .inl ⟨.inr ⟨rfl, rfl⟩, huv⟩)
      dsimp only; split_ifs with h
      · exact absurd h fun hadj ↦ hT.isOriented hadj hg
      · exact congrArg Sum.inr (Copy.ext fun _ ↦ rfl)
  right_inv h := by
    by_cases hadj : T.Adj (h u) (h v)
    · simp only [dite_eq_left hadj, Sum.elim_inl]; exact Copy.ext fun _ ↦ rfl
    · simp only [dite_eq_right hadj, Sum.elim_inr]; exact Copy.ext fun _ ↦ rfl

@[simp] theorem Copy.eraseArcSumEquiv_apply_inl {D : Digraph U} (hD : D.IsOriented) {u v : U}
    (huv : D.Adj u v) {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament)
    (f : D.Copy T) (x : U) : Copy.eraseArcSumEquiv hD huv hT (.inl f) x = f x := rfl

@[simp] theorem Copy.eraseArcSumEquiv_apply_inr {D : Digraph U} (hD : D.IsOriented) {u v : U}
    (huv : D.Adj u v) {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament)
    (g : (D.reverseArc u v).Copy T) (x : U) :
    Copy.eraseArcSumEquiv hD huv hT (.inr g) x = g x := rfl

@[simp] theorem Copy.eraseArcSumEquiv_symm_apply_elim {D : Digraph U} (hD : D.IsOriented)
    {u v : U} (huv : D.Adj u v) {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament)
    (h : (D.eraseArc u v).Copy T) (x : U) :
    Sum.elim (fun f ↦ f x) (fun g ↦ g x) ((Copy.eraseArcSumEquiv hD huv hT).symm h) = h x := by
  dsimp [Copy.eraseArcSumEquiv]; split_ifs <;> rfl

theorem Copy.eraseArcSumEquiv_symm_eq_inl_iff {D : Digraph U} (hD : D.IsOriented) {u v : U}
    (huv : D.Adj u v) {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament)
    {h : (D.eraseArc u v).Copy T} {f : D.Copy T} :
    (Copy.eraseArcSumEquiv hD huv hT).symm h = .inl f ↔ ∀ x, f x = h x := by
  rw [Equiv.symm_apply_eq]
  exact ⟨fun heq x ↦ by rw [heq]; rfl, fun hx ↦ Copy.ext fun x ↦ (hx x).symm⟩

theorem Copy.eraseArcSumEquiv_symm_eq_inr_iff {D : Digraph U} (hD : D.IsOriented) {u v : U}
    (huv : D.Adj u v) {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament)
    {h : (D.eraseArc u v).Copy T} {g : (D.reverseArc u v).Copy T} :
    (Copy.eraseArcSumEquiv hD huv hT).symm h = .inr g ↔ ∀ x, g x = h x := by
  rw [Equiv.symm_apply_eq]
  exact ⟨fun heq x ↦ by rw [heq]; rfl, fun hx ↦ Copy.ext fun x ↦ (hx x).symm⟩

/-- Single-arc flip copy identity: `ism(D, T) + ism(D.reverseArc u v, T) = ism(D.eraseArc u v, T)`
for oriented `D`, `D.Adj u v`, and any tournament `T`. -/
theorem ismCount_add_ismCount_reverseArc_eq_ismCount_eraseArc [Finite U] [Finite W]
    {D : Digraph U} (hD : D.IsOriented) {u v : U} (huv : D.Adj u v)
    {T : Digraph W} (hT : T.IsTournament) :
    D.ismCount T + (D.reverseArc u v).ismCount T = (D.eraseArc u v).ismCount T := by
  classical
  have := finite_copy D T
  have := finite_copy (D.reverseArc u v) T
  rw [ismCount_def, ismCount_def, ismCount_def, ← Nat.card_sum]
  exact Nat.card_congr (Copy.eraseArcSumEquiv hD huv hT)

private lemma eraseArc_reverse {D : Digraph U} (u v : U) :
    (D.eraseArc u v).reverse = D.reverse.eraseArc v u := by
  ext x y; simp [eraseArc_adj, and_comm]

/-- Reversing an arc `(u, v)` preserves converse invariance whenever `D` and `D.eraseArc u v` are
converse invariant. -/
theorem IsConverseInvariant.reverseArc_of_eraseArc {D : Digraph U}
    (hD : D.IsConverseInvariant) {u v : U} (huv : D.Adj u v)
    (her : (D.eraseArc u v).IsConverseInvariant) :
    (D.reverseArc u v).IsConverseInvariant := by
  have := hD.finite
  rw [isConverseInvariant_iff_forall_ismCount_eq]
  refine ⟨hD.isOriented.reverseArc u v, fun n T hT ↦ ?_⟩
  have h1 := ismCount_add_ismCount_reverseArc_eq_ismCount_eraseArc hD.isOriented huv hT
  have h2 := ismCount_add_ismCount_reverseArc_eq_ismCount_eraseArc
    (isOriented_reverse_iff.mpr hD.isOriented) (v := u) (u := v)
    (reverse_adj.mpr huv) hT
  rw [hD.ismCount_eq hT] at h1
  rw [← reverse_reverseArc, reverseArc_symm, ← eraseArc_reverse, ← her.ismCount_eq hT] at h2
  omega

end ConverseInvariant

/-! ### Section 3: Arc Addition Between Vertex-Transitive Vertices -/

section VertexTransitiveArcAddition

variable {U W : Type*}

/-- A pair of vertices `u, v : U` in `D` is **vertex-transitive** if there exists an automorphism
`φ : D.Iso D` swapping `u` and `v`. -/
def IsVertexTransitivePair (D : Digraph U) (u v : U) : Prop :=
  ∃ φ : D.Iso D, φ u = v ∧ φ v = u

lemma isVertexTransitivePair_def (D : Digraph U) (u v : U) :
    D.IsVertexTransitivePair u v = ∃ φ : D.Iso D, φ u = v ∧ φ v = u := rfl

@[grind =] theorem isVertexTransitivePair_iff {D : Digraph U} {u v : U} :
    D.IsVertexTransitivePair u v ↔ ∃ φ : D.Iso D, φ u = v ∧ φ v = u := .rfl

/-- Vertex-transitivity of a pair is symmetric. -/
theorem IsVertexTransitivePair.symm {D : Digraph U} {u v : U}
    (h : D.IsVertexTransitivePair u v) : D.IsVertexTransitivePair v u :=
  let ⟨φ, hu, hv⟩ := h; ⟨φ, hv, hu⟩

@[simp] theorem isVertexTransitivePair_reverse_iff {D : Digraph U} {u v : U} :
    D.reverse.IsVertexTransitivePair u v ↔ D.IsVertexTransitivePair u v :=
  ⟨fun ⟨φ, hu, hv⟩ ↦ ⟨φ.reverse, hu, hv⟩, fun ⟨φ, hu, hv⟩ ↦ ⟨φ.reverse, hu, hv⟩⟩

/-- In an oriented digraph `D`, a vertex-transitive pair `(u, v)` is automatically non-adjacent in
both directions. -/
theorem IsVertexTransitivePair.not_adj_of_isOriented {D : Digraph U} (hD : D.IsOriented)
    {u v : U} (hvt : D.IsVertexTransitivePair u v) : ¬ D.Adj u v ∧ ¬ D.Adj v u := by
  obtain ⟨φ, hu, hv⟩ := hvt
  refine ⟨fun huv ↦ hD huv ?_, fun hvu ↦ hD ?_ hvu⟩
  · simpa [hu, hv] using φ.map_rel_iff.mpr huv
  · simpa [hu, hv] using φ.map_rel_iff.mpr hvu

/-- An automorphism swapping `u` and `v` induces an isomorphism
`D.insertArc u v ≃g D.insertArc v u`. -/
noncomputable def IsVertexTransitivePair.isoInsertArcSwap {D : Digraph U} {u v : U}
    (hvt : D.IsVertexTransitivePair u v) : (D.insertArc u v).Iso (D.insertArc v u) :=
  let φ := hvt.choose
  have h1 : φ u = v := hvt.choose_spec.1
  have h2 : φ v = u := hvt.choose_spec.2
  { toEquiv := φ.toEquiv
    map_rel_iff' := by
      intro x y
      change (D.insertArc v u).Adj (φ x) (φ y) ↔ (D.insertArc u v).Adj x y
      rw [insertArc_adj, insertArc_adj, φ.map_rel_iff]
      exact or_congr .rfl
        ⟨fun ⟨hx, hy⟩ ↦ ⟨φ.injective (hx.trans h1.symm), φ.injective (hy.trans h2.symm)⟩,
         fun ⟨hx, hy⟩ ↦ ⟨hx ▸ h1, hy ▸ h2⟩⟩ }

@[simp] theorem IsVertexTransitivePair.isoInsertArcSwap_apply_left {D : Digraph U} {u v : U}
    (hvt : D.IsVertexTransitivePair u v) : hvt.isoInsertArcSwap u = v := hvt.choose_spec.1

@[simp] theorem IsVertexTransitivePair.isoInsertArcSwap_apply_right {D : Digraph U} {u v : U}
    (hvt : D.IsVertexTransitivePair u v) : hvt.isoInsertArcSwap v = u := hvt.choose_spec.2

@[simp] theorem IsVertexTransitivePair.isoInsertArcSwap_symm_apply_left {D : Digraph U} {u v : U}
    (hvt : D.IsVertexTransitivePair u v) : hvt.isoInsertArcSwap.symm u = v :=
  hvt.isoInsertArcSwap.symm_apply_eq.mpr hvt.choose_spec.2.symm

@[simp] theorem IsVertexTransitivePair.isoInsertArcSwap_symm_apply_right {D : Digraph U} {u v : U}
    (hvt : D.IsVertexTransitivePair u v) : hvt.isoInsertArcSwap.symm v = u :=
  hvt.isoInsertArcSwap.symm_apply_eq.mpr hvt.choose_spec.1.symm

/-- Partition of copies of `D` in `T` into copies of `D.insertArc u v` and `D.insertArc v u`
whenever `u ≠ v` and `T` is a tournament. -/
def Copy.insertArcSumEquiv (D : Digraph U) {u v : U} (hne : u ≠ v)
    {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament) :
    (D.insertArc u v).Copy T ⊕ (D.insertArc v u).Copy T ≃ D.Copy T where
  toFun := Sum.elim (fun f ↦ f.comp (Copy.ofLE (D.le_insertArc u v)))
    (fun g ↦ g.comp (Copy.ofLE (D.le_insertArc v u)))
  invFun h :=
    if huv : T.Adj (h u) (h v) then
      .inl
        { toHom := ⟨h, fun {x y} hxy ↦ hxy.elim h.map_adj fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ huv⟩
          injective' := h.injective }
    else
      .inr
        { toHom := ⟨h, fun {x y} hxy ↦ hxy.elim h.map_adj fun ⟨hx, hy⟩ ↦
            hx ▸ hy ▸ (hT.adj_or_adj (h.injective.ne hne)).resolve_left huv⟩
          injective' := h.injective }
  left_inv s := by
    cases s with
    | inl f =>
      have hf : T.Adj (f u) (f v) := f.map_adj (.inr ⟨rfl, rfl⟩)
      dsimp only; split_ifs with h
      · exact congrArg Sum.inl (Copy.ext fun _ ↦ rfl)
      · exact absurd hf h
    | inr g =>
      have hg : T.Adj (g v) (g u) := g.map_adj (.inr ⟨rfl, rfl⟩)
      dsimp only; split_ifs with h
      · exact absurd hg (hT.isOriented h)
      · exact congrArg Sum.inr (Copy.ext fun _ ↦ rfl)
  right_inv h := by
    by_cases huv : T.Adj (h u) (h v)
    · simp only [dite_eq_left huv, Sum.elim_inl]; exact Copy.ext fun _ ↦ rfl
    · simp only [dite_eq_right huv, Sum.elim_inr]; exact Copy.ext fun _ ↦ rfl

@[simp] theorem Copy.insertArcSumEquiv_apply_inl (D : Digraph U) {u v : U} (hne : u ≠ v)
    {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament)
    (f : (D.insertArc u v).Copy T) (x : U) : Copy.insertArcSumEquiv D hne hT (.inl f) x = f x :=
  rfl

@[simp] theorem Copy.insertArcSumEquiv_apply_inr (D : Digraph U) {u v : U} (hne : u ≠ v)
    {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament)
    (g : (D.insertArc v u).Copy T) (x : U) : Copy.insertArcSumEquiv D hne hT (.inr g) x = g x :=
  rfl

@[simp] theorem Copy.insertArcSumEquiv_symm_apply_elim (D : Digraph U) {u v : U} (hne : u ≠ v)
    {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament) (h : D.Copy T) (x : U) :
    Sum.elim (fun f ↦ f x) (fun g ↦ g x) ((Copy.insertArcSumEquiv D hne hT).symm h) = h x := by
  dsimp [Copy.insertArcSumEquiv]; split_ifs <;> rfl

theorem Copy.insertArcSumEquiv_symm_eq_inl_iff (D : Digraph U) {u v : U} (hne : u ≠ v)
    {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament) {h : D.Copy T}
    {f : (D.insertArc u v).Copy T} :
    (Copy.insertArcSumEquiv D hne hT).symm h = .inl f ↔ ∀ x, f x = h x := by
  rw [Equiv.symm_apply_eq]
  exact ⟨fun heq x ↦ by rw [heq]; rfl, fun hx ↦ Copy.ext fun x ↦ (hx x).symm⟩

theorem Copy.insertArcSumEquiv_symm_eq_inr_iff (D : Digraph U) {u v : U} (hne : u ≠ v)
    {T : Digraph W} [DecidableRel T.Adj] (hT : T.IsTournament) {h : D.Copy T}
    {g : (D.insertArc v u).Copy T} :
    (Copy.insertArcSumEquiv D hne hT).symm h = .inr g ↔ ∀ x, g x = h x := by
  rw [Equiv.symm_apply_eq]
  exact ⟨fun heq x ↦ by rw [heq]; rfl, fun hx ↦ Copy.ext fun x ↦ (hx x).symm⟩

/-- When `(u, v)` is a distinct vertex-transitive pair in a digraph `D`,
`2 * ism(D.insertArc u v, T) = ism(D, T)` for every finite tournament `T`. -/
theorem IsVertexTransitivePair.two_mul_ismCount_insertArc [Finite U] [Finite W]
    {D : Digraph U} {u v : U} (hne : u ≠ v) (hvt : D.IsVertexTransitivePair u v)
    {T : Digraph W} (hT : T.IsTournament) :
    2 * (D.insertArc u v).ismCount T = D.ismCount T := by
  classical
  have hswap := hvt.isoInsertArcSwap.ismCount_eq_left T
  have hsum : (D.insertArc u v).ismCount T + (D.insertArc v u).ismCount T = D.ismCount T := by
    have := finite_copy (D.insertArc u v) T
    have := finite_copy (D.insertArc v u) T
    rw [ismCount_def, ismCount_def, ismCount_def, ← Nat.card_sum]
    exact Nat.card_congr (Copy.insertArcSumEquiv D hne hT)
  omega

/-- Adding an arc `(u, v)` between distinct vertex-transitive vertices of a converse-invariant
digraph produces another converse-invariant digraph. -/
theorem IsConverseInvariant.insertArc {D : Digraph U} (hD : D.IsConverseInvariant)
    {u v : U} (hne : u ≠ v) (hvt : D.IsVertexTransitivePair u v) :
    (D.insertArc u v).IsConverseInvariant := by
  have := hD.finite
  have hnon := hvt.not_adj_of_isOriented hD.isOriented
  rw [isConverseInvariant_iff_forall_ismCount_eq]
  refine ⟨insertArc_isOriented hD.isOriented hne hnon.2, fun n T hT ↦ ?_⟩
  have h1 := hvt.two_mul_ismCount_insertArc hne hT
  have h2 := (isVertexTransitivePair_reverse_iff.mpr hvt.symm).two_mul_ismCount_insertArc
    hne.symm hT
  rw [← insertArc_reverse] at h2
  have h3 := hD.ismCount_eq hT
  omega

end VertexTransitiveArcAddition

/-! ### Section 4: The El Sahili–Ghazo Hanna Theorem and Witnesses -/

section MaxDegreeTwo

private lemma isOrientationOf_mapEquiv_simpleGraphIso {U V : Type*} {D : Digraph U}
    {G : SimpleGraph U} {H : SimpleGraph V} (hD : D.IsOrientationOf G) (φ : G ≃g H) :
    (D.mapEquiv φ.toEquiv).IsOrientationOf H := by
  rw [isOrientationOf_iff] at hD ⊢
  refine ⟨fun u v huv hvu ↦ hD.1 huv hvu, ?_⟩
  rw [toSimpleGraphInclusive_mapEquiv, hD.2]
  ext x y
  rw [Equiv.simpleGraph_apply, SimpleGraph.comap_adj]
  exact φ.symm.map_rel_iff

private lemma degree_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (x : S) :
    (G.induce S).degree x ≤ G.degree x.1 := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← (G.induce S).card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val
    (fun y hy ↦ by
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy)
    (fun y₁ _ y₂ _ h ↦ Subtype.ext h)

private lemma card_edgeFinset_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    #(G.induce S).edgeFinset ≤ #G.edgeFinset := by
  classical
  have hinj : Injective (Sym2.map (Subtype.val : S → V)) := Sym2.map.injective Subtype.val_injective
  refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_ (fun _ _ _ _ h ↦ hinj h)
  intro e he
  induction e with | h a b =>
  rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
  exact he

private lemma degree_deleteEdges_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (s : Set (Sym2 V)) [DecidableRel (G.deleteEdges s).Adj] (v : V) :
    (G.deleteEdges s).degree v ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← (G.deleteEdges s).card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw ↦ (SimpleGraph.mem_neighborFinset ..).mpr
    (SimpleGraph.deleteEdges_adj.mp ((SimpleGraph.mem_neighborFinset ..).mp hw)).1

private lemma card_edgeFinset_deleteEdges_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    #(G.deleteEdges {s(u, v)}).edgeFinset < #G.edgeFinset := by
  refine Finset.card_lt_card ⟨fun e he ↦ ?_, fun hsub ↦ ?_⟩
  · induction e with | h a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.deleteEdges_adj] at he ⊢
    exact he.1
  · have hm := hsub (SimpleGraph.mem_edgeFinset.mpr ((G.mem_edgeSet).mpr huv))
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hm
    exact hm.2 rfl

private lemma isOrientationOf_orientedPath_eraseArc_deleteEdges {k : ℕ} (dirs : Fin k → Bool)
    (i₀ : Fin k) (hi : dirs i₀ = true) :
    ((orientedPath k dirs).eraseArc i₀.castSucc i₀.succ).IsOrientationOf
      ((SimpleGraph.pathGraph (k + 1)).deleteEdges {s(i₀.castSucc, i₀.succ)}) := by
  have hP := orientedPath_isOrientationOf_pathGraph k dirs
  have hdir : (orientedPath k dirs).Adj i₀.castSucc i₀.succ := by
    rw [orientedPath_adj]; exact .inl ⟨i₀.isLt, by simp, hi⟩
  refine ⟨hP.isOriented.eraseArc _ _, ?_⟩
  ext a b
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, eraseArc_adj,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, (⟨h1, hnot⟩ | ⟨h1, hnot⟩)⟩
    · refine ⟨hP.adj_of_adj h1, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hnot ⟨rfl, rfl⟩; exact hP.isOriented hdir h1]
    · refine ⟨(hP.adj_of_adj h1).symm, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hP.isOriented hdir h1; exact hnot ⟨rfl, rfl⟩]
  · rintro ⟨hp, hns⟩
    refine ⟨hp.ne, (hP.adj_or_adj_of_adj hp).elim
      (fun h1 ↦ .inl ⟨h1, fun ⟨ha, hb⟩ ↦ hns (.inl ⟨ha, hb⟩)⟩)
      (fun h1 ↦ .inr ⟨h1, fun ⟨hb, ha⟩ ↦ hns (.inr ⟨ha, hb⟩)⟩)⟩

private lemma isOrientationOf_orientedCycle_eraseArc_deleteEdges {n : ℕ} (hn : 3 ≤ n)
    (dirs : ZMod n → Bool) (i₀ : ZMod n) (hi : dirs i₀ = true) :
    let e := (@ZMod.finEquiv n ⟨by omega⟩).symm.toEquiv
    (((orientedCycle n dirs).eraseArc i₀ (i₀ + 1)).mapEquiv e).IsOrientationOf
      ((SimpleGraph.cycleGraph n).deleteEdges {s(e i₀, e (i₀ + 1))}) := by
  intro e
  have hC := orientedCycle_isOrientationOf_cycleGraph hn dirs
  have hdir : (orientedCycle n dirs).Adj i₀ (i₀ + 1) := by simp [hi]
  refine ⟨fun x y hxy hyx ↦ orientedCycle_isOriented hn dirs hxy.1 hyx.1, ?_⟩
  ext x y
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, mapEquiv_adj, eraseArc_adj,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, (⟨h1, hnot⟩ | ⟨h1, hnot⟩)⟩
    · refine ⟨hC.adj_of_adj h1, ?_⟩
      rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact hnot ⟨by rw [hx, e.symm_apply_apply], by rw [hy, e.symm_apply_apply]⟩
      · exact orientedCycle_isOriented hn dirs hdir
          (by simpa only [hx, hy, Equiv.symm_apply_apply] using h1)
    · refine ⟨(hC.adj_of_adj h1).symm, ?_⟩
      rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact orientedCycle_isOriented hn dirs hdir
          (by simpa only [hx, hy, Equiv.symm_apply_apply] using h1)
      · exact hnot ⟨by rw [hy, e.symm_apply_apply], by rw [hx, e.symm_apply_apply]⟩
  · rintro ⟨hc, hns⟩
    refine ⟨hc.ne, (hC.adj_or_adj_of_adj hc).elim
      (fun h1 ↦ .inl ⟨h1, fun ⟨hx, hy⟩ ↦
        hns (.inl ⟨e.symm_apply_eq.mp hx, e.symm_apply_eq.mp hy⟩)⟩)
      (fun h1 ↦ .inr ⟨h1, fun ⟨hy, hx⟩ ↦
        hns (.inr ⟨e.symm_apply_eq.mp hx, e.symm_apply_eq.mp hy⟩)⟩)⟩

private lemma eq_true_of_falseCount_le_zero {α : Type*} [Fintype α]
    (d : α → Bool) (hm : #{i : α | d i = false} ≤ 0) : d = fun _ ↦ true :=
  funext fun i ↦ Bool.eq_true_of_not_eq_false fun hi ↦
    absurd (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      (Nat.not_lt_of_ge hm)

private lemma falseCount_update_lt {α : Type*} [Fintype α] [DecidableEq α] (f : α → Bool)
    (a : α) (ha : f a = false) :
    #{x : α | Function.update f a true x = false} < #{x : α | f x = false} := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_cases hxa : x = a
    · subst hxa; simp at hx
    · simpa [hxa] using hx
  · have hm : a ∈ Finset.univ.filter (fun x ↦ f x = false) := by simp [ha]
    have hcontra := Finset.mem_filter.mp (hsub hm)
    simp at hcontra

private lemma pathGraph_all_true_antiAut (k : ℕ) :
    Nonempty (orientedPath k (fun _ ↦ true)).AntiAut := by
  refine ⟨⟨Fin.revPerm, fun {i j} ↦ ?_⟩⟩
  rw [reverse_adj, orientedPath_adj, orientedPath_adj]
  simp only [Fin.revPerm_apply, Fin.val_rev, Bool.true_eq_false, and_false, exists_false,
    or_false, and_true]
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  exact ⟨fun ⟨_, hrev⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, hij⟩ ↦ ⟨by omega, by omega⟩⟩

private lemma cycleGraph_all_true_antiAut (n : ℕ) :
    Nonempty (orientedCycle n (fun _ ↦ true)).AntiAut := by
  refine ⟨⟨Equiv.neg (ZMod n), fun {i j} ↦ ?_⟩⟩
  simp only [reverse_adj, orientedCycle_adj, Bool.true_eq_false, and_false, or_false, and_true,
    Equiv.neg_apply]
  constructor
  · intro h
    calc j = i + (-i + j) := by ring
      _ = i + ((-j + 1) + j) := by rw [h]
      _ = i + 1 := by ring
  · intro h
    calc (-i : ZMod n) = -(j - 1) := by rw [h]; ring
      _ = -j + 1 := by ring

private lemma orientedPath_isConverseInvariant_of_ih (k : ℕ)
    (ih : ∀ {G' : SimpleGraph (Fin (k + 1))} [DecidableRel G'.Adj] {D' : Digraph (Fin (k + 1))},
      #G'.edgeFinset < #(SimpleGraph.pathGraph (k + 1)).edgeFinset →
      D'.IsOrientationOf G' → (∀ v, G'.degree v ≤ 2) → D'.IsConverseInvariant)
    (dirs : Fin k → Bool) :
    (orientedPath k dirs).IsConverseInvariant := by
  classical
  have step : ∀ m (d : Fin k → Bool), #{i : Fin k | d i = false} ≤ m →
      (orientedPath k d).IsConverseInvariant := by
    intro m
    induction m with
    | zero =>
      intro d hm
      rw [eq_true_of_falseCount_le_zero d hm]
      exact isConverseInvariant_of_nonempty_antiAut (orientedPath_isOriented k _)
        (pathGraph_all_true_antiAut k)
    | succ m ih_inner =>
      intro d hm
      by_cases hex : ∃ i₀ : Fin k, d i₀ = false
      · obtain ⟨i₀, hi₀⟩ := hex
        let d' : Fin k → Bool := Function.update d i₀ true
        have hlt_inner : #{i : Fin k | d' i = false} ≤ m :=
          Nat.le_of_lt_succ (lt_of_lt_of_le (falseCount_update_lt d i₀ hi₀) hm)
        have hD' : (orientedPath k d').IsConverseInvariant := ih_inner d' hlt_inner
        have hrevEq : orientedPath k d = (orientedPath k d').reverseArc i₀.castSucc i₀.succ := by
          ext a b
          rw [reverseArc_adj]
          by_cases hab : a = i₀.castSucc ∧ b = i₀.succ
          · rcases hab with ⟨rfl, rfl⟩
            have hl : ¬ (orientedPath k d).Adj i₀.castSucc i₀.succ := by
              rw [orientedPath_adj]
              rintro (⟨hi, _, hd⟩ | ⟨_, h, _⟩)
              · rw [show (⟨i₀.castSucc.val, hi⟩ : Fin k) = i₀ from Fin.ext rfl, hi₀] at hd
                cases hd
              · simp only [Fin.val_castSucc, Fin.val_succ] at h; omega
            have hr : ¬ (orientedPath k d').Adj i₀.succ i₀.castSucc := by
              rw [orientedPath_adj]
              rintro (⟨_, h, _⟩ | ⟨hi, _, hd'⟩)
              · simp only [Fin.val_castSucc, Fin.val_succ] at h; omega
              · rw [show (⟨i₀.castSucc.val, hi⟩ : Fin k) = i₀ from Fin.ext rfl] at hd'
                simp [d'] at hd'
            exact iff_of_false hl (by
              rintro (⟨_, h⟩ | ⟨hnot, _⟩); exacts [hr h, hnot (.inl ⟨rfl, rfl⟩)])
          · by_cases hba : a = i₀.succ ∧ b = i₀.castSucc
            · rcases hba with ⟨rfl, rfl⟩
              exact iff_of_true (by rw [orientedPath_adj]; exact .inr ⟨i₀.isLt, by simp, hi₀⟩)
                (.inl ⟨.inr ⟨rfl, rfl⟩, by
                  rw [orientedPath_adj]; exact .inl ⟨i₀.isLt, by simp, by simp [d']⟩⟩)
            · have ha_ne : ¬ ((a = i₀.castSucc ∧ b = i₀.succ) ∨
                  (a = i₀.succ ∧ b = i₀.castSucc)) := not_or.mpr ⟨hab, hba⟩
              have hc1 (hi : a.val < k) (hb : b.val = a.val + 1) : (⟨a.val, hi⟩ : Fin k) ≠ i₀ := by
                intro h; have hv : a.val = i₀.val := congrArg Fin.val h
                exact hab ⟨Fin.ext (hv.trans (Fin.val_castSucc _).symm),
                  Fin.ext (hb.trans (by rw [hv, Fin.val_succ]))⟩
              have hc2 (hj : b.val < k) (ha : a.val = b.val + 1) : (⟨b.val, hj⟩ : Fin k) ≠ i₀ := by
                intro h; have hv : b.val = i₀.val := congrArg Fin.val h
                exact hba ⟨Fin.ext (ha.trans (by rw [hv, Fin.val_succ])),
                  Fin.ext (hv.trans (Fin.val_castSucc _).symm)⟩
              simp only [ha_ne, false_and, not_false_eq_true, true_and, false_or, orientedPath_adj]
              refine or_congr (exists_congr fun ha ↦ and_congr_right fun hb ↦ by
                  simp [d', Function.update_of_ne (hc1 ha hb)])
                (exists_congr fun hb ↦ and_congr_right fun ha ↦ by
                  simp [d', Function.update_of_ne (hc2 hb ha)])
        have hadj_edge : (SimpleGraph.pathGraph (k + 1)).Adj i₀.castSucc i₀.succ := by
          rw [SimpleGraph.pathGraph_adj]; left; simp
        have hlt_edge := card_edgeFinset_deleteEdges_lt hadj_edge
        have her := ih hlt_edge
          (isOrientationOf_orientedPath_eraseArc_deleteEdges d' i₀ (by simp [d']))
          (fun v ↦ (degree_deleteEdges_le _ v).trans (by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub : (SimpleGraph.pathGraph (k + 1)).neighborFinset v ⊆
                {⟨v.val - 1, by omega⟩,
                  if h : v.val + 1 < k + 1 then ⟨v.val + 1, h⟩ else v} := by
              intro w hw
              rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
              rcases hw with h | h
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by
                  split_ifs with hlt <;> [exact Fin.ext h.symm; omega]))
              · exact Finset.mem_insert.mpr (.inl (Fin.ext (by dsimp only; omega)))
            exact (Finset.card_le_card hsub).trans Finset.card_le_two))
        rw [hrevEq]
        exact hD'.reverseArc_of_eraseArc (by
          rw [orientedPath_adj]; exact .inl ⟨i₀.isLt, by simp, by simp [d']⟩) her
      · push Not at hex
        rw [show d = fun _ ↦ true from funext fun i ↦ Bool.eq_true_of_not_eq_false (hex i)]
        exact isConverseInvariant_of_nonempty_antiAut (orientedPath_isOriented k _)
          (pathGraph_all_true_antiAut k)
  exact step #{i : Fin k | dirs i = false} dirs le_rfl

private lemma orientedCycle_isConverseInvariant_of_ih {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (ih : ∀ {G' : SimpleGraph (Fin n)} [DecidableRel G'.Adj] {D' : Digraph (Fin n)},
      #G'.edgeFinset < #(SimpleGraph.cycleGraph n).edgeFinset →
      D'.IsOrientationOf G' → (∀ v, G'.degree v ≤ 2) → D'.IsConverseInvariant)
    (dirs : ZMod n → Bool) :
    (orientedCycle n dirs).IsConverseInvariant := by
  classical
  have hne_one : ∀ a : ZMod n, a + 1 ≠ a := fun a h ↦ by
    have hm : (1 : ZMod n) = 0 := add_left_cancel (a := a) (b := 1) (c := 0) (by simpa using h)
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using hm)
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)
  have hne_step : ∀ a : ZMod n, a ≠ a + 1 + 1 := fun a heq ↦ by
    have h2 : (2 : ZMod n) = 0 := add_left_cancel (a := a) (b := 2) (c := 0)
      (by simpa [add_assoc, show (1 : ZMod n) + 1 = 2 by ring] using heq.symm)
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h2)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have step : ∀ m (d : ZMod n → Bool), #{i : ZMod n | d i = false} ≤ m →
      (orientedCycle n d).IsConverseInvariant := by
    intro m
    induction m with
    | zero =>
      intro d hm
      rw [eq_true_of_falseCount_le_zero d hm]
      exact isConverseInvariant_of_nonempty_antiAut (orientedCycle_isOriented hn _)
        (cycleGraph_all_true_antiAut n)
    | succ m ih_inner =>
      intro d hm
      by_cases hex : ∃ i₀ : ZMod n, d i₀ = false
      · obtain ⟨i₀, hi₀⟩ := hex
        let d' : ZMod n → Bool := Function.update d i₀ true
        have hlt_inner : #{i : ZMod n | d' i = false} ≤ m :=
          Nat.le_of_lt_succ (lt_of_lt_of_le (falseCount_update_lt d i₀ hi₀) hm)
        have hD' : (orientedCycle n d').IsConverseInvariant := ih_inner d' hlt_inner
        have hrevEq : orientedCycle n d = (orientedCycle n d').reverseArc i₀ (i₀ + 1) := by
          ext a b
          simp only [reverseArc_adj, orientedCycle_adj]
          by_cases hab : a = i₀ ∧ b = i₀ + 1
          · rcases hab with ⟨rfl, rfl⟩; simp [hi₀, d', hne_step a, hne_one a]
          · by_cases hba : a = i₀ + 1 ∧ b = i₀
            · rcases hba with ⟨rfl, rfl⟩; simp [hi₀, d', hne_one b]
            · have ha_ne : ¬ ((a = i₀ ∧ b = i₀ + 1) ∨ (a = i₀ + 1 ∧ b = i₀)) :=
                not_or.mpr ⟨hab, hba⟩
              have hc1 : b = a + 1 → a ≠ i₀ := fun hb heq ↦ hab ⟨heq, by rw [hb, heq]⟩
              have hc2 : a = b + 1 → b ≠ i₀ := fun ha heq ↦ hba ⟨by rw [ha, heq], heq⟩
              simp only [ha_ne, false_and, not_false_eq_true, true_and, false_or]
              exact or_congr (and_congr_right fun hb ↦ by simp [d', Function.update_of_ne (hc1 hb)])
                (and_congr_right fun ha ↦ by simp [d', Function.update_of_ne (hc2 ha)])
        let e := (@ZMod.finEquiv n ⟨by omega⟩).symm.toEquiv
        have hC' := orientedCycle_isOrientationOf_cycleGraph hn d'
        have hadj_edge : (SimpleGraph.cycleGraph n).Adj (e i₀) (e (i₀ + 1)) :=
          hC'.adj_of_adj (by simp [e, orientedCycle_adj, d'])
        have hlt_edge := card_edgeFinset_deleteEdges_lt hadj_edge
        have her := ih hlt_edge
          (isOrientationOf_orientedCycle_eraseArc_deleteEdges hn d' i₀ (by simp [d']))
          (fun v ↦ (degree_deleteEdges_le _ v).trans (by
            obtain ⟨m', hm'⟩ : ∃ m', n = m' + 3 := ⟨n - 3, by omega⟩
            subst hm'; rw [SimpleGraph.cycleGraph_degree_three_le]))
        have her' : ((orientedCycle n d').eraseArc i₀ (i₀ + 1)).IsConverseInvariant :=
          ((orientedCycle n d').eraseArc i₀ (i₀ + 1) |>.isoMapEquiv e).isConverseInvariant_iff.mpr
            her
        rw [hrevEq]
        exact hD'.reverseArc_of_eraseArc (by simp [d']) her'
      · push Not at hex
        rw [show d = fun _ ↦ true from funext fun i ↦ Bool.eq_true_of_not_eq_false (hex i)]
        exact isConverseInvariant_of_nonempty_antiAut (orientedCycle_isOriented hn _)
          (cycleGraph_all_true_antiAut n)
  exact step #{i : ZMod n | dirs i = false} dirs le_rfl

private lemma degree_comap_equiv {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (e : V ≃ W) [DecidableRel (G.comap e).Adj] (x : V) :
    (G.comap e).degree x = G.degree (e x) := by
  rw [← G.card_neighborFinset_eq_degree, ← (G.comap e).card_neighborFinset_eq_degree]
  exact Finset.card_equiv e fun a ↦ by
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj]

private lemma card_edgeFinset_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (e : V ≃ W) [DecidableRel (G.comap e).Adj] :
    #(G.comap e).edgeFinset = #G.edgeFinset := by
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr (SimpleGraph.Iso.comap e G).mapEdgeSet

private lemma isOrientationOf_comap_equiv {V W : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) (e : V ≃ W) :
    (D.mapEquiv e).IsOrientationOf (G.comap e.symm) :=
  isOrientationOf_mapEquiv_simpleGraphIso hD ⟨e, by intro _ _; simp⟩

private lemma isConverseInvariant_fin_ind (m : ℕ) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : Digraph (Fin n)),
      #G.edgeFinset + n ≤ m → D.IsOrientationOf G → (∀ v, G.degree v ≤ 2) →
      D.IsConverseInvariant := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n G _ D hm hD hdeg
    cases n with
    | zero =>
      have hbot : D = ⊥ := by ext i; exact i.elim0
      rw [hbot]; exact isConverseInvariant_bot
    | succ k =>
      let n := k + 1
      have hne : Nonempty (Fin n) := ⟨0⟩
      by_cases hconn : G.Connected
      · have ih_lt : ∀ {G' : SimpleGraph (Fin n)} [DecidableRel G'.Adj] {D' : Digraph (Fin n)},
            #G'.edgeFinset < #G.edgeFinset → D'.IsOrientationOf G' → (∀ v, G'.degree v ≤ 2) →
            D'.IsConverseInvariant := fun {G'} _ {D'} hlt hD' hdeg' ↦
          ih (#G'.edgeFinset + n) (by omega) n G' D' le_rfl hD' hdeg'
        rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with
          hiso | ⟨hn3, hiso⟩
        · obtain ⟨iso⟩ := hiso
          have iso' : G ≃g SimpleGraph.pathGraph n := by rw [← Fintype.card_fin n]; exact iso
          let D' := D.mapEquiv iso'.toEquiv
          have hD' : D'.IsOrientationOf (SimpleGraph.pathGraph n) :=
            isOrientationOf_mapEquiv_simpleGraphIso hD iso'
          obtain ⟨dirs, hdirs, _⟩ := existsUnique_eq_orientedPath_of_isOrientationOf hD'
          have hci : D'.IsConverseInvariant := by
            rw [hdirs]
            refine orientedPath_isConverseInvariant_of_ih k (fun hlt hE hEdeg ↦ ?_) dirs
            have hcard_eq : #(SimpleGraph.pathGraph n).edgeFinset = #G.edgeFinset := by
              rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card,
                Fintype.card_congr (iso'.symm.mapEdgeSet)]
            exact ih_lt (hcard_eq ▸ hlt) hE hEdeg
          exact (D.isoMapEquiv iso'.toEquiv).isConverseInvariant_iff.mpr hci
        · obtain ⟨iso⟩ := hiso
          have hn : 3 ≤ n := by simpa [n] using hn3
          have iso' : G ≃g SimpleGraph.cycleGraph n := by rw [← Fintype.card_fin n]; exact iso
          let eZ := @ZMod.finEquiv n ⟨by omega⟩
          let D' := (D.mapEquiv iso'.toEquiv).mapEquiv eZ.toEquiv
          have hD' : (D'.mapEquiv eZ.symm.toEquiv).IsOrientationOf (SimpleGraph.cycleGraph n) := by
            dsimp only [D']
            rw [← mapEquiv_trans, show eZ.toEquiv.trans eZ.symm.toEquiv = Equiv.refl _ from
              by ext; simp, mapEquiv_refl]
            exact isOrientationOf_mapEquiv_simpleGraphIso hD iso'
          obtain ⟨dirs, hdirs, _⟩ := existsUnique_eq_orientedCycle_of_isOrientationOf hn hD'
          have hci : D'.IsConverseInvariant := by
            rw [hdirs]
            refine orientedCycle_isConverseInvariant_of_ih hn (fun hlt hE hEdeg ↦ ?_) dirs
            have hcard_eq : #(SimpleGraph.cycleGraph n).edgeFinset = #G.edgeFinset := by
              rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card,
                Fintype.card_congr (iso'.symm.mapEdgeSet)]
            exact ih_lt (hcard_eq ▸ hlt) hE hEdeg
          have φ : D.Iso D' :=
            (D.isoMapEquiv iso'.toEquiv).trans ((D.mapEquiv iso'.toEquiv).isoMapEquiv eZ.toEquiv)
          exact φ.isConverseInvariant_iff.mpr hci
      · have hnotpre : ¬ G.Preconnected := fun hp ↦ hconn ⟨hp⟩
        rw [SimpleGraph.Preconnected] at hnotpre
        push Not at hnotpre
        obtain ⟨u, w, huw⟩ := hnotpre
        let S : Set (Fin n) := (G.connectedComponentMk u).supp
        have huS : u ∈ S := rfl
        have hwS : w ∉ S := fun hw ↦ huw (SimpleGraph.ConnectedComponent.exact hw).symm
        have hlt1 : Fintype.card S < n :=
          (Fintype.card_subtype_lt hwS).trans_eq (Fintype.card_fin _)
        have hlt2 : Fintype.card (Sᶜ : Set (Fin n)) < n :=
          (Fintype.card_subtype_lt (p := (· ∈ (Sᶜ : Set (Fin n)))) (· huS)).trans_eq
            (Fintype.card_fin _)
        have hci_side : ∀ {T : Set (Fin n)} [Fintype T], Fintype.card T < n →
            (D.induce T).IsConverseInvariant := fun {T} _ hT ↦ by
          let eT := Fintype.equivFin T
          let DT := (D.induce T).mapEquiv eT
          let GT := (G.induce T).comap eT.symm
          have hdegT : ∀ x, GT.degree x ≤ 2 := fun x ↦
            (degree_comap_equiv (G.induce T) eT.symm x).symm ▸
              (degree_induce_le T (eT.symm x)).trans (hdeg _)
          have hedgesT : #GT.edgeFinset ≤ #G.edgeFinset :=
            (card_edgeFinset_comap_equiv (G.induce T) eT.symm).symm ▸ card_edgeFinset_induce_le T
          exact ((D.induce T).isoMapEquiv eT).isConverseInvariant_iff.mpr
            (ih (#GT.edgeFinset + Fintype.card T) (by omega) (Fintype.card T) GT DT le_rfl
              (isOrientationOf_comap_equiv (hD.induce T) eT) hdegT)
        have hno_cross : ∀ {a b : Fin n}, G.Adj a b → (a ∈ S ↔ b ∈ S) := fun {a b} hab ↦ by
          have hc : G.connectedComponentMk a = G.connectedComponentMk b :=
            SimpleGraph.ConnectedComponent.sound hab.reachable
          change G.connectedComponentMk a = G.connectedComponentMk u ↔
            G.connectedComponentMk b = G.connectedComponentMk u
          rw [hc]
        let eSum : S ⊕ (Sᶜ : Set (Fin n)) ≃ Fin n := Equiv.Set.sumCompl S
        have φ : ((D.induce S).sum (D.induce Sᶜ)).Iso D :=
          { toEquiv := eSum
            map_rel_iff' := fun {x y} ↦ by
              rcases x with a | a <;> rcases y with b | b
              · simp [eSum]
              · simp only [sum_adj_inl_inr, Equiv.Set.sumCompl_apply_inl,
                  Equiv.Set.sumCompl_apply_inr, eSum, iff_false]
                exact fun hadj ↦ b.2 ((hno_cross (hD.adj_of_adj hadj)).mp a.2)
              · simp only [sum_adj_inr_inl, Equiv.Set.sumCompl_apply_inr,
                  Equiv.Set.sumCompl_apply_inl, eSum, iff_false]
                exact fun hadj ↦ a.2 ((hno_cross (hD.adj_of_adj hadj)).mpr b.2)
              · simp [eSum] }
        exact φ.isConverseInvariant_iff.mp ((hci_side hlt1).sum (hci_side hlt2))

/-- **El Sahili–Ghazo Hanna theorem**: every orientation `D` of a finite simple graph `G` in which
every vertex has degree at most `2` is converse invariant. -/
theorem IsOrientationOf.isConverseInvariant_of_forall_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V} (hD : D.IsOrientationOf G)
    (hdeg : ∀ v : V, G.degree v ≤ 2) : D.IsConverseInvariant := by
  classical
  let n := Fintype.card V
  let e := Fintype.equivFin V
  let G' := G.comap e.symm
  let D' := D.mapEquiv e
  have hD' : D'.IsOrientationOf G' := isOrientationOf_comap_equiv hD e
  have hdeg' : ∀ i : Fin n, G'.degree i ≤ 2 := fun i ↦
    (degree_comap_equiv G e.symm i).symm ▸ hdeg (e.symm i)
  have hci' : D'.IsConverseInvariant :=
    isConverseInvariant_fin_ind (#G'.edgeFinset + n) n G' D' le_rfl hD' hdeg'
  exact (D.isoMapEquiv e).isConverseInvariant_iff.mpr hci'

/-- **El Sahili–Ghazo Hanna theorem (maximum-degree form)**: every orientation `D` of a finite
simple graph `G` with `G.maxDegree ≤ 2` is converse invariant. -/
theorem IsOrientationOf.isConverseInvariant_of_maxDegree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V} (hD : D.IsOrientationOf G)
    (hΔ : G.maxDegree ≤ 2) : D.IsConverseInvariant :=
  hD.isConverseInvariant_of_forall_degree_le_two fun v ↦ (G.degree_le_maxDegree v).trans hΔ

end MaxDegreeTwo

/-! ### Section 5: Non-Self-Converse Positive Witness and Star Counterexample -/

section Witnesses

/-- On `Fin 4`, the oriented path `0 → 1 → 2 ← 3` is converse invariant yet admits no
anti-automorphism. -/
theorem exists_fin_four_isConverseInvariant_and_isEmpty_antiAut :
    ∃ D : Digraph (Fin 4), D.IsConverseInvariant ∧ IsEmpty D.AntiAut := by
  let D : Digraph (Fin 4) := orientedPath 3 ![true, true, false]
  refine ⟨D, ?_, ⟨fun α ↦ ?_⟩⟩
  · refine (orientedPath_isOrientationOf_pathGraph 3 ![true, true, false]
      ).isConverseInvariant_of_forall_degree_le_two fun v ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases v <;> decide
  · have hin2 : D.inDegree 2 = 2 := by rw [inDegree_eq_card_filter]; decide
    have hout_eq : D.outDegree (α.symm 2) = 2 := by
      have h := α.outDegree_eq (α.symm 2)
      rw [α.apply_symm_apply, outDegree_reverse, hin2] at h
      exact h.symm
    have hout_le : ∀ v : Fin 4, D.outDegree v ≤ 1 := fun v ↦ by
      rw [outDegree_eq_card_filter]; fin_cases v <;> decide
    have := hout_le (α.symm 2); omega

/-- On `Fin 4`, the out-star `0 → 1, 0 → 2, 0 → 3` is not converse invariant: it has `0` copies in
the `4`-vertex tournament built from the cyclic `3`-tournament `{0, 1, 2}` plus all arcs to `3`,
whereas its converse has at least one copy. -/
theorem not_isConverseInvariant_fin_four_outStar :
    let K : Digraph (Fin 4) := ofArcSet {(0, 1), (0, 2), (0, 3)}
    let eK : Fin 4 ≃ Unit ⊕ Fin 3 :=
      { toFun := fun x ↦ if _ : x = 0 then .inl () else .inr ⟨x.val - 1, by omega⟩
        invFun := Sum.elim (fun _ ↦ 0) Fin.succ
        left_inv := fun x ↦ by fin_cases x <;> rfl
        right_inv := fun s ↦ by rcases s with ⟨⟩ | i <;> [rfl; fin_cases i <;> rfl] }
    K.IsOrientationOf ((_root_.completeBipartiteGraph Unit (Fin 3)).comap eK) ∧
      ¬ K.IsConverseInvariant := by
  refine ⟨⟨fun u v huv hvu ↦ ?_, ?_⟩, fun hci ↦ ?_⟩
  · simp only [ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv hvu
    fin_cases u <;> fin_cases v <;> simp_all
  · ext u v
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.comap_adj,
      _root_.completeBipartiteGraph_adj, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    fin_cases u <;> fin_cases v <;> decide
  · let T : Digraph (Fin 4) :=
      { Adj := fun u v ↦
          ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) ∨ (u ≠ 3 ∧ v = 3) }
    have hT : T.IsTournament := by
      rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
      refine ⟨by decide, fun u v hne ↦ ?_⟩
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide
    have heq := hci.ismCount_eq hT
    have hpos : 0 < (ofArcSet {(0, 1), (0, 2), (0, 3)} : Digraph (Fin 4)).reverse.ismCount T := by
      rw [ismCount_def, Nat.card_pos_iff]
      let fFun : Fin 4 → Fin 4 := ![3, 0, 1, 2]
      refine ⟨⟨⟨fFun, fun {a b} hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [T, fFun]⟩,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [fFun]⟩, finite_copy _ _⟩
    have hzero : (ofArcSet {(0, 1), (0, 2), (0, 3)} : Digraph (Fin 4)).ismCount T = 0 := by
      rw [ismCount_def, Nat.card_eq_zero]
      refine .inl ⟨fun f ↦ ?_⟩
      have hcard : 3 ≤ T.outDegree (f 0) := by
        rw [outDegree_eq_card_filter]
        refine le_trans (by rw [Finset.card_image_of_injective _ f.injective]; decide :
          3 ≤ #(Finset.image f {1, 2, 3})) (Finset.card_le_card fun y hy ↦ ?_)
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.map_adj ?_⟩
        rcases hi with rfl | rfl | rfl <;> simp
      have hT_le : ∀ w : Fin 4, T.outDegree w ≤ 2 := fun w ↦ by
        rw [outDegree_eq_card_filter]; fin_cases w <;> decide
      have := hT_le (f 0); omega
    omega

end Witnesses

end Digraph
