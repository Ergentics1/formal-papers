/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessSubdiv
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.SurfaceEmbedding.CutComponents
public import PaperLib.Combinatorics.SurfaceEmbedding.Examples

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Strong Polyhedrality of Genus-0 Embeddings of Subdivisions of 3-Connected Graphs

This module bridges closed 2-cell surface embeddings (`SimpleGraph.SurfaceEmbedding`) with
combinatorial spherical rotation maps (`SimpleGraph.RotationMap`, `RotationMap.IsSpherical`) and
proves that every genus-`0` closed 2-cell embedding of a finite subdivision of a `3`-connected
simple graph (`SimpleGraph.IsSubdivThreeConn`) is strongly polyhedral:

1. **Subdivision closure (`SimpleGraph.IsSubdivThreeConn.subdivideEdge`)**: subdividing any edge
   of a graph satisfying `IsSubdivThreeConn` preserves `IsSubdivThreeConn`, linking the inductive
   definition in `PlanarAccessSubdiv` directly to elementary edge subdivisions `subdivideEdge`.
2. **Orientable surface embedding to rotation map (`SimpleGraph.SurfaceEmbedding.toRotationMap`)**:
   any orientable closed 2-cell embedding `Φ : G.SurfaceEmbedding` yields a combinatorial rotation
   map `Φ.toRotationMap ho : RotationMap G` whose face quotient is canonically equivalent to
   `Φ.Face` with identical face vertex sets and face edge sets, and which is spherical whenever
   `Φ.genus = 0` and `G` has no isolated vertices.
3. **Strong polyhedrality of spherical maps on `IsSubdivThreeConn` graphs**:
   by induction on `G.IsSubdivThreeConn` (base case from Tutte's peripheral-cycle and 2-vertex-split
   theorems in `PlanarAccessMap`/`PlanarAccessPeriph`, inductive step via degree-2 suppression
   `suppressVertexMap`), every face of a spherical rotation map on `G` is an induced nonseparating
   simple cycle, and for any two distinct faces `f₁ ≠ f₂`, the induced subgraph on
   `V(f₁) \ V(f₂)` is connected.
4. **Lifted `SurfaceEmbedding` theorems & concrete witness**:
   `isStrongPolyhedral_of_isSubdivThreeConn_of_genus_zero`,
   `isStrongPolyhedral_of_isVertexConnected_three_of_genus_zero`, and the concrete $K_4$ witness
   `isStrongPolyhedral_completeGraphFin4SurfaceEmbedding`.

## Main declarations

* `SimpleGraph.IsSubdivThreeConn.subdivideEdge`.
* `SimpleGraph.SurfaceEmbedding.toRotationMap`,
  `SimpleGraph.SurfaceEmbedding.toRotationMap_isSpherical`,
  `SimpleGraph.SurfaceEmbedding.toRotationMapFaceEquiv`,
  `SimpleGraph.SurfaceEmbedding.inFace_toRotationMapFaceEquiv_iff`,
  `SimpleGraph.SurfaceEmbedding.edgeInFace_toRotationMapFaceEquiv_iff`.
* `SimpleGraph.SurfaceEmbedding.isStrongPolyhedral_of_isSubdivThreeConn_of_genus_zero`,
  `SimpleGraph.SurfaceEmbedding.isStrongPolyhedral_of_isVertexConnected_three_of_genus_zero`,
  `SimpleGraph.isStrongPolyhedral_completeGraphFin4SurfaceEmbedding`.
-/

public section

universe u w

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### 1. Elementary Edge Subdivision Closure of `IsSubdivThreeConn` -/

section SubdivideEdgeClosure

variable {V : Type u}

/-- Subdividing any edge of a `SimpleGraph.IsSubdivThreeConn` graph yields a graph satisfying
`SimpleGraph.IsSubdivThreeConn`. -/
theorem IsSubdivThreeConn.subdivideEdge {G : SimpleGraph V} (h : G.IsSubdivThreeConn)
    {u v : V} (huv : G.Adj u v) :
    (G.subdivideEdge s(u, v)).IsSubdivThreeConn := by
  let H := G.subdivideEdge s(u, v)
  let w : V ⊕ Unit := Sum.inr ()
  have hu : H.Adj w (Sum.inl u) := by simp [H, w]
  have hv : H.Adj w (Sum.inl v) := by simp [H, w]
  have hdeg : ∀ x : V ⊕ Unit, H.Adj w x → x = Sum.inl u ∨ x = Sum.inl v := by
    rintro (x | ⟨⟩) hx
    · simp only [H, w, subdivideEdge_adj_inr_inl, Sym2.mem_iff] at hx
      exact hx.imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact (subdivideEdge_adj_inr_inr G s(u, v) () () hx).elim
  refine IsSubdivThreeConn.subdiv hu hv (fun heq ↦ huv.ne (Sum.inl.inj heq)) (by simp) hdeg
    (h.iso
      { toFun := fun x ↦ ⟨Sum.inl x, by simp [w]⟩
        invFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | Sum.inl y, _ => y | Sum.inr (), hx => (hx rfl).elim
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ match x, hx with
          | Sum.inl _, _ => rfl | Sum.inr (), hx => (hx rfl).elim
        map_rel_iff' := fun {a b} ↦ by
          rw [contractVertex_adj_iff]
          change (⟨Sum.inl a, _⟩ : {z : V ⊕ Unit // z ≠ w}) ≠ ⟨Sum.inl b, _⟩ ∧
              (H.Adj (Sum.inl a) (Sum.inl b) ∨ (Sum.inl a = Sum.inl v ∧ H.Adj w (Sum.inl b)) ∨
                (Sum.inl b = Sum.inl v ∧ H.Adj (Sum.inl a) w)) ↔ G.Adj a b
          refine ⟨?_, fun hab ↦ ⟨fun hEq ↦ hab.ne (Sum.inl.inj (congrArg Subtype.val hEq)), ?_⟩⟩
          · rintro ⟨hne, hadj | ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
            · exact hadj.1
            · obtain rfl := Sum.inl.inj ha
              simp only [H, w, subdivideEdge_adj_inr_inl, Sym2.mem_iff] at hb
              rcases hb with rfl | rfl <;> [exact huv.symm; exact (hne rfl).elim]
            · obtain rfl := Sum.inl.inj hb
              simp only [H, w, subdivideEdge_adj_inl_inr, Sym2.mem_iff] at ha
              rcases ha with rfl | rfl <;> [exact huv; exact (hne rfl).elim]
          · by_cases hpair : s(a, b) = s(u, v)
            · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr ⟨rfl, hu.symm⟩)
              · exact Or.inr (Or.inl ⟨rfl, hu⟩)
            · exact Or.inl ⟨hab, hpair⟩ })

end SubdivideEdgeClosure

/-! ### 2. Orientable Surface Embedding to Combinatorial Rotation Map -/

namespace SurfaceEmbedding

section ToRotationMap

variable {V : Type u} {G : SimpleGraph V}

/-- An invariant of a single step of a permutation `π` is invariant under all integer powers. -/
private lemma map_zpow_eq_of_step {α β : Type*} (π : Equiv.Perm α) (g : α → β)
    (hg : ∀ x, g (π x) = g x) (k : ℤ) (x : α) : g ((π ^ k) x) = g x := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + n by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, hg, ih]
  | pred n ih =>
    have h1 := hg ((π ^ (-(n : ℤ) - 1)) x)
    have h2 : π ((π ^ (-(n : ℤ) - 1)) x) = (π ^ (-(n : ℤ))) x := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
        show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
    rw [h2, ih] at h1; exact h1.symm

/-- Reduction of an integer power `(π ^ m) a` modulo `Function.minimalPeriod π a`. -/
private lemma exists_nat_pow_eq_of_sameCycle {α : Type*} [Finite α] (π : Equiv.Perm α)
    {a b : α} (hsc : π.SameCycle a b) : ∃ r : ℕ, (π ^ r) a = b := by
  set N := Function.minimalPeriod π a
  have hN_pos : 0 < N :=
    Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts a)
  obtain ⟨m, hm⟩ := hsc
  let r : ℕ := (m % (N : ℤ)).toNat
  have hm_eq : m = (N : ℤ) * (m / (N : ℤ)) + (r : ℤ) := by
    have hr : (r : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
    have := Int.mul_ediv_add_emod m (N : ℤ); omega
  have hN_fix : (π ^ (N : ℤ)) a = a := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hmul_fix : ∀ q : ℤ, (π ^ ((N : ℤ) * q)) a = a := fun q ↦ by
    induction q using Int.induction_on with
    | zero => simp
    | succ t ih => rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, hN_fix, ih]
    | pred t ih =>
      rw [mul_sub, mul_one, zpow_sub, Equiv.Perm.mul_apply]
      have hinv : (π ^ (N : ℤ))⁻¹ a = a := (π ^ (N : ℤ)).injective <| by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hN_fix]
      rw [hinv, ih]
  exact ⟨r, by rw [← hm, hm_eq, add_comm, zpow_add, Equiv.Perm.mul_apply, hmul_fix, zpow_natCast]⟩

/-- Same-cycle equivalence under permutation conjugation by an equivalence `e`. -/
private lemma sameCycle_permCongr_iff {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) (x y : α) :
    (e.permCongr π).SameCycle (e x) (e y) ↔ π.SameCycle x y := by
  have hzpow : ∀ (k : ℤ) (a : α), ((e.permCongr π) ^ k) (e a) = e ((π ^ k) a) := fun k a ↦ by
    have h' : (e.permCongr π) ^ k = e.permCongr (π ^ k) := by
      simpa only [Equiv.permCongrHom_coe] using (map_zpow e.permCongrHom π k).symm
    rw [h', Equiv.permCongr_apply, e.symm_apply_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective ((hzpow k x).symm.trans hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, (hzpow k x).trans (congrArg e hk)⟩⟩

/-- Chosen consistent face orientation extracted from `ho : Φ.IsOrientable`. -/
private noncomputable def chosenOrientation (Φ : G.SurfaceEmbedding.{u, w})
    (ho : Φ.IsOrientable) : Φ.toSurfaceModel.Face → Bool :=
  ((PolygonalComplex.isOrientable_iff Φ.toSurfaceModel.toPolygonalComplex).mp
    (Φ.isOrientable_iff.mp ho)).choose

private lemma chosenOrientation_spec (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable) :
    ∀ c₁ c₂ : Φ.toSurfaceModel.Corner, c₁ ≠ c₂ →
      Φ.toSurfaceModel.graph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
        Φ.toSurfaceModel.graph.toGeomEdge (Φ.toSurfaceModel.outgoing c₂) →
      Φ.toSurfaceModel.orientedSide (chosenOrientation Φ ho) c₂ =
        Φ.toSurfaceModel.graph.rev (Φ.toSurfaceModel.orientedSide (chosenOrientation Φ ho) c₁) :=
  ((PolygonalComplex.isOrientable_iff Φ.toSurfaceModel.toPolygonalComplex).mp
    (Φ.isOrientable_iff.mp ho)).choose_spec

/-- Bijection between corners of `Φ` and darts of `G` given by `chosenOrientation Φ ho`. -/
private noncomputable def orientedCornerEquiv (Φ : G.SurfaceEmbedding.{u, w})
    (ho : Φ.IsOrientable) : Φ.toSurfaceModel.Corner ≃ G.Dart := by
  classical
  let S := Φ.toSurfaceModel; let σ := chosenOrientation Φ ho
  have _ : Finite S.Corner := inferInstance; have _ : Finite S.graph.E := Φ.finite_dart
  have _ : Fintype S.Corner := Fintype.ofFinite S.Corner
  have _ : Fintype S.graph.E := Fintype.ofFinite S.graph.E
  refine Equiv.ofBijective (S.orientedSide σ)
    ((Fintype.bijective_iff_injective_and_card (S.orientedSide σ)).mpr ⟨?_, ?_⟩)
  · intro c₁ c₂ heq; by_contra hne
    have htoG : ∀ c : S.Corner,
        S.graph.toGeomEdge (S.orientedSide σ c) = S.graph.toGeomEdge (S.outgoing c) := fun c ↦ by
      cases h : σ c.1 <;> simp [h]
    have hrev := chosenOrientation_spec Φ ho c₁ c₂ hne (by rw [← htoG c₁, ← htoG c₂, heq])
    rw [heq] at hrev; exact S.graph.rev_ne _ hrev.symm
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Φ.toSurfaceModel_isClosed.natCard_corner_eq_two_mul_geomEdge,
      S.natCard_dart_eq_two_mul_geomEdge]

/-- Forward face-step permutation on corners of `Φ` induced by `chosenOrientation Φ ho`. -/
private noncomputable def orientedFacePermC (Φ : G.SurfaceEmbedding.{u, w})
    (ho : Φ.IsOrientable) : Equiv.Perm Φ.toSurfaceModel.Corner where
  toFun c := cond (chosenOrientation Φ ho c.1)
    (Φ.toSurfaceModel.nextCorner c) (Φ.toSurfaceModel.prevCorner c)
  invFun c := cond (chosenOrientation Φ ho c.1)
    (Φ.toSurfaceModel.prevCorner c) (Φ.toSurfaceModel.nextCorner c)
  left_inv c := by cases h : chosenOrientation Φ ho c.1 <;> simp [h]
  right_inv c := by cases h : chosenOrientation Φ ho c.1 <;> simp [h]

private lemma orientedFacePermC_of_true (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable)
    {c : Φ.toSurfaceModel.Corner} (h : chosenOrientation Φ ho c.1 = true) :
    orientedFacePermC Φ ho c = Φ.toSurfaceModel.nextCorner c := by
  change cond (chosenOrientation Φ ho c.1) _ _ = _; rw [h]; rfl

private lemma orientedFacePermC_of_false (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable)
    {c : Φ.toSurfaceModel.Corner} (h : chosenOrientation Φ ho c.1 = false) :
    orientedFacePermC Φ ho c = Φ.toSurfaceModel.prevCorner c := by
  change cond (chosenOrientation Φ ho c.1) _ _ = _; rw [h]; rfl

/-- The corner on face `f` whose oriented dart starts at `Φ.faceVertex f i`. -/
private noncomputable def orientedCornerAt (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable)
    (f : Φ.Face) (i : Fin (Φ.sides f)) : Φ.toSurfaceModel.Corner :=
  cond (chosenOrientation Φ ho f) ⟨f, i⟩ (Φ.toSurfaceModel.prevCorner ⟨f, i⟩)

private lemma orientedCornerAt_face (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable)
    (f : Φ.Face) (i : Fin (Φ.sides f)) : (orientedCornerAt Φ ho f i).1 = f := by
  unfold orientedCornerAt; cases chosenOrientation Φ ho f
  · exact Φ.toSurfaceModel.prevCorner_fst ⟨f, i⟩
  · rfl

private lemma orientedCornerAt_fst (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable)
    (f : Φ.Face) (i : Fin (Φ.sides f)) :
    (orientedCornerEquiv Φ ho (orientedCornerAt Φ ho f i)).fst = Φ.faceVertex f i := by
  let S := Φ.toSurfaceModel; let σ := chosenOrientation Φ ho
  change (S.orientedSide σ (cond (σ f) ⟨f, i⟩ (S.prevCorner ⟨f, i⟩)) : G.Dart).fst =
    (Φ.side f i).fst
  cases hσf : σ f
  · simp only [Bool.cond_false]
    rw [S.orientedSide_of_eq_false (by rw [S.prevCorner_fst]; exact hσf),
      ← S.incoming_eq_outgoing_prevCorner]
    have h1 := (S.graph.src_rev (S.incoming ⟨f, i⟩)).trans
      ((S.tgt_incoming ⟨f, i⟩).trans (S.src_outgoing ⟨f, i⟩).symm)
    rwa [S.outgoing_def] at h1
  · simp only [Bool.cond_true]; rw [S.orientedSide_of_eq_true hσf, S.outgoing_def]; rfl

private lemma orientedCornerAt_injective (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable)
    (f : Φ.Face) : Function.Injective (orientedCornerAt Φ ho f) := by
  intro i j hij; unfold orientedCornerAt at hij
  cases hσf : chosenOrientation Φ ho f
  · simp only [hσf, Bool.cond_false] at hij
    have hn := congrArg Φ.toSurfaceModel.nextCorner hij
    rw [Φ.toSurfaceModel.nextCorner_prevCorner, Φ.toSurfaceModel.nextCorner_prevCorner] at hn
    exact eq_of_heq (Sigma.mk.inj_iff.mp hn).2
  · simp only [hσf, Bool.cond_true] at hij; exact eq_of_heq (Sigma.mk.inj_iff.mp hij).2

/-- Two corners lie in the same cycle of `orientedFacePermC Φ ho` iff they share a face. -/
private lemma orientedFacePermC_sameCycle_iff (Φ : G.SurfaceEmbedding.{u, w})
    (ho : Φ.IsOrientable) (c₁ c₂ : Φ.toSurfaceModel.Corner) :
    (orientedFacePermC Φ ho).SameCycle c₁ c₂ ↔ c₁.1 = c₂.1 := by
  let S := Φ.toSurfaceModel; let σ := chosenOrientation Φ ho
  constructor
  · rintro ⟨k, rfl⟩
    refine (map_zpow_eq_of_step (orientedFacePermC Φ ho) Sigma.fst (fun c ↦ ?_) k c₁).symm
    cases h : σ c.1
    · rw [orientedFacePermC_of_false Φ ho h]; exact S.prevCorner_fst c
    · rw [orientedFacePermC_of_true Φ ho h]; exact S.nextCorner_fst c
  · rcases c₁ with ⟨fa, i₁⟩; rcases c₂ with ⟨fb, i₂⟩
    intro hf; dsimp only at hf; subst hf
    have hpow_nat : ∀ (k : ℕ) (i : Fin (S.sides fa)),
        (orientedFacePermC Φ ho ^ k) ⟨fa, i⟩ =
          ⟨fa, ((cond (σ fa) (finRotate (S.sides fa)) (finRotate (S.sides fa)).symm) ^ k) i⟩ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro i; rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        cases h : σ fa
        · simp only [Bool.cond_false]; rw [orientedFacePermC_of_false Φ ho h, S.prevCorner_def]
        · simp only [Bool.cond_true]; rw [orientedFacePermC_of_true Φ ho h, S.nextCorner_def]
    have hrot_trans : ∀ (n : ℕ) (hn : 0 < n) (a b : Fin n),
        ∃ k : ℕ, ((finRotate n) ^ k) a = b := fun n hn a b ↦ by
      have h1 : ∀ (k : ℕ) (x : Fin n), (((finRotate n) ^ k) x : ℕ) = (x.1 + k) % n := by
        intro k
        induction k with
        | zero => intro x; simp [Nat.mod_eq_of_lt x.2]
        | succ k ih =>
          intro x; have _ : NeZero n := ⟨hn.ne'⟩
          rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one',
            Nat.add_mod_mod, ih x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      exact ⟨(n - a.1) + b.1, Fin.ext (by
        rw [h1, show a.1 + (n - a.1 + b.1) = n + b.1 by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt b.2])⟩
    cases h : σ fa
    · obtain ⟨k, hk⟩ := hrot_trans (S.sides fa) (S.sides_pos fa) i₂ i₁
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast, hpow_nat]; simp only [h, Bool.cond_false, ← hk]; congr 1
      change ((finRotate (S.sides fa))⁻¹ ^ k) (((finRotate (S.sides fa)) ^ k) i₂) = i₂
      rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · obtain ⟨k, hk⟩ := hrot_trans (S.sides fa) (S.sides_pos fa) i₁ i₂
      exact ⟨(k : ℤ), by rw [zpow_natCast, hpow_nat]; simp [h, hk]⟩

/-- The combinatorial rotation map `RotationMap G` induced by an orientable closed 2-cell surface
embedding `Φ : G.SurfaceEmbedding`. -/
noncomputable def toRotationMap (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable) :
    RotationMap G :=
  let S := Φ.toSurfaceModel; let σ := chosenOrientation Φ ho
  let eCD : S.Corner ≃ G.Dart := orientedCornerEquiv Φ ho
  let facePermC : Equiv.Perm S.Corner := orientedFacePermC Φ ho
  let ρ : Equiv.Perm G.Dart := eCD.permCongr facePermC * paDartSymm G
  { rot := ρ
    fst_rot := fun d ↦ by
      set c := eCD.symm d.symm
      have hc_eq : S.orientedSide σ c = d.symm := eCD.apply_symm_apply _
      change (S.orientedSide σ (facePermC c) : G.Dart).fst = d.fst
      cases h : σ c.1
      · have hout : S.outgoing c = d := S.graph.rev_injective <| by
          change S.graph.rev (S.outgoing c) = d.symm; rwa [S.orientedSide_of_eq_false h] at hc_eq
        rw [orientedFacePermC_of_false Φ ho h,
          S.orientedSide_of_eq_false (by simpa using h), ← S.incoming_eq_outgoing_prevCorner]
        exact (S.graph.src_rev _).trans ((S.tgt_incoming c).trans
          ((S.src_outgoing c).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) hout)))
      · have hout : S.outgoing c = d.symm := by rwa [S.orientedSide_of_eq_true h] at hc_eq
        rw [orientedFacePermC_of_true Φ ho h, S.orientedSide_of_eq_true (by simpa using h)]
        exact (S.src_outgoing _).trans ((S.tgt_outgoing c).symm.trans
          (congrArg (fun x : G.Dart ↦ x.snd) hout))
    sameCycle_rot := fun {d₁ d₂} hsrc ↦ by
      have hsame_corner : ∀ (k : S.Corner) (x y : G.Dart),
          x = S.outgoing k → y = (S.incoming k : G.Dart).symm → ρ.SameCycle x y := by
        intro k x y hx hy
        cases h : σ k.1
        · have hx' : eCD.symm x.symm = k := eCD.injective <| by
            rw [eCD.apply_symm_apply]; change x.symm = S.orientedSide σ k
            rw [S.orientedSide_of_eq_false h, hx]; rfl
          refine ⟨1, ?_⟩
          rw [zpow_one]; change S.orientedSide σ (facePermC (eCD.symm x.symm)) = y
          rw [hx', orientedFacePermC_of_false Φ ho h,
            S.orientedSide_of_eq_false (by simpa using h), ← S.incoming_eq_outgoing_prevCorner]
          exact hy.symm
        · have hy' : eCD.symm y.symm = S.prevCorner k := eCD.injective <| by
            rw [eCD.apply_symm_apply]; change y.symm = S.orientedSide σ (S.prevCorner k)
            rw [S.orientedSide_of_eq_true (by simpa using h), ← S.incoming_eq_outgoing_prevCorner,
              hy]
            exact Dart.symm_symm _
          refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
          rw [zpow_one]; change S.orientedSide σ (facePermC (eCD.symm y.symm)) = x
          rw [hy', orientedFacePermC_of_true Φ ho (by rw [S.prevCorner_fst]; exact h),
            S.nextCorner_prevCorner, S.orientedSide_of_eq_true h]
          exact hx.symm
      set v := d₁.fst
      obtain ⟨-, hconn_v, -⟩ := (S.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
      obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp
        ((S.vertexLink v).connected_iff.mp hconn_v).2 ⟨d₁, rfl⟩ ⟨d₂, hsrc.symm⟩
      have hpath : ∀ {a b : (S.vertexLink v).V}, (S.vertexLink v).Path a b →
          ρ.SameCycle a.1 b.1 := by
        intro a b q
        induction q with
        | nil => exact Equiv.Perm.SameCycle.refl _ _
        | @cons x y _ e ih =>
          obtain ⟨⟨⟨k, hk⟩, b0⟩, hsrc', htgt'⟩ := e
          have hs := congrArg Subtype.val hsrc'; have ht := congrArg Subtype.val htgt'
          cases b0
          · exact ih.trans (hsame_corner k y.1 x.1
              ((S.vertexLink_src_true ⟨k, hk⟩).symm.trans ht).symm
              ((S.vertexLink_src_false ⟨k, hk⟩).symm.trans hs).symm).symm
          · exact ih.trans (hsame_corner k x.1 y.1
              ((S.vertexLink_src_true ⟨k, hk⟩).symm.trans hs).symm
              ((S.vertexLink_src_false ⟨k, hk⟩).symm.trans ht).symm)
      exact hpath p }

private lemma toRotationMap_facePerm (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable) :
    (Φ.toRotationMap ho).facePerm =
      (orientedCornerEquiv Φ ho).permCongr (orientedFacePermC Φ ho) := by
  apply Equiv.Perm.ext; intro d; rw [RotationMap.facePerm_apply]
  change ((orientedCornerEquiv Φ ho).permCongr (orientedFacePermC Φ ho) * paDartSymm G) d.symm = _
  simp

/-- Canonical equivalence between the faces of an orientable `SurfaceEmbedding` `Φ` and the face
quotient `(Φ.toRotationMap ho).Face` of its induced rotation map. -/
noncomputable def toRotationMapFaceEquiv (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable) :
    Φ.Face ≃ (Φ.toRotationMap ho).Face := by
  let eCD := orientedCornerEquiv Φ ho; let M := Φ.toRotationMap ho
  have hsame : ∀ c₁ c₂ : Φ.toSurfaceModel.Corner,
      M.facePerm.SameCycle (eCD c₁) (eCD c₂) ↔ c₁.1 = c₂.1 := fun c₁ c₂ ↦ by
    rw [toRotationMap_facePerm Φ ho, sameCycle_permCongr_iff, orientedFacePermC_sameCycle_iff]
  refine Equiv.ofBijective
    (fun f : Φ.Face ↦ M.faceOf (eCD ⟨f, ⟨0, Φ.sides_pos f⟩⟩)) ⟨?_, ?_⟩
  · intro f₁ f₂ heq; rwa [M.faceOf_eq_iff, hsame] at heq
  · intro q; obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    refine ⟨(eCD.symm d).1, ?_⟩
    change M.faceOf (eCD ⟨(eCD.symm d).1, ⟨0, Φ.sides_pos _⟩⟩) = M.faceOf d
    rw [M.faceOf_eq_iff]
    have hd : d = eCD (eCD.symm d) := (eCD.apply_symm_apply d).symm
    conv_rhs => rw [hd]
    exact (hsame ⟨(eCD.symm d).1, ⟨0, Φ.sides_pos _⟩⟩ (eCD.symm d)).mpr rfl

private lemma toRotationMapFaceEquiv_eq_faceOf_iff (Φ : G.SurfaceEmbedding.{u, w})
    (ho : Φ.IsOrientable) (f : Φ.Face) (d : G.Dart) :
    (Φ.toRotationMap ho).faceOf d = Φ.toRotationMapFaceEquiv ho f ↔
      ((orientedCornerEquiv Φ ho).symm d).1 = f := by
  let eCD := orientedCornerEquiv Φ ho
  change (Φ.toRotationMap ho).faceOf d =
    (Φ.toRotationMap ho).faceOf (eCD ⟨f, ⟨0, Φ.sides_pos f⟩⟩) ↔ (eCD.symm d).1 = f
  rw [RotationMap.faceOf_eq_iff]
  have hd : d = eCD (eCD.symm d) := (eCD.apply_symm_apply d).symm
  conv_lhs => rw [hd]
  rw [toRotationMap_facePerm Φ ho, sameCycle_permCongr_iff, orientedFacePermC_sameCycle_iff]

/-- The face vertex sets of `Φ` and `Φ.toRotationMap ho` agree under
`toRotationMapFaceEquiv`. -/
theorem inFace_toRotationMapFaceEquiv_iff (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable)
    (f : Φ.Face) (v : V) :
    (Φ.toRotationMap ho).inFace (Φ.toRotationMapFaceEquiv ho f) v ↔ v ∈ Φ.faceVertices f := by
  let S := Φ.toSurfaceModel; let σ := chosenOrientation Φ ho; let eCD := orientedCornerEquiv Φ ho
  constructor
  · rintro ⟨d, hdf, rfl⟩
    have hcf : (eCD.symm d).1 = f := (toRotationMapFaceEquiv_eq_faceOf_iff Φ ho f d).mp hdf
    set c := eCD.symm d; have hd : S.orientedSide σ c = d := eCD.apply_symm_apply d
    cases hσc : σ c.1
    · have hrev : (S.outgoing c : G.Dart).symm = d := by
        change S.graph.rev (S.outgoing c) = d; rwa [S.orientedSide_of_eq_false hσc] at hd
      have hfst : d.fst = (S.outgoing c : G.Dart).snd := by rw [← hrev]; rfl
      rw [hfst, Φ.mem_faceVertices_iff]
      rcases c with ⟨f', i⟩; have hf' : f' = f := hcf; subst hf'
      exact ⟨finRotate (Φ.sides f') i, by rw [S.outgoing_def]; exact (Φ.tgt_side f' i).symm⟩
    · have hout : (S.outgoing c : G.Dart) = d := by rwa [S.orientedSide_of_eq_true hσc] at hd
      rw [← hout, Φ.mem_faceVertices_iff]
      rcases c with ⟨f', i⟩; have hf' : f' = f := hcf; subst hf'
      exact ⟨i, by rw [S.outgoing_def]; rfl⟩
  · intro hv; obtain ⟨i, rfl⟩ := (Φ.mem_faceVertices_iff).mp hv
    exact ⟨eCD (orientedCornerAt Φ ho f i),
      (toRotationMapFaceEquiv_eq_faceOf_iff Φ ho f _).mpr
        (by rw [eCD.symm_apply_apply]; exact orientedCornerAt_face Φ ho f i),
      orientedCornerAt_fst Φ ho f i⟩

/-- The face edge sets of `Φ` and `Φ.toRotationMap ho` agree under `toRotationMapFaceEquiv`. -/
theorem edgeInFace_toRotationMapFaceEquiv_iff (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable)
    (f : Φ.Face) (e : Sym2 V) :
    (Φ.toRotationMap ho).edgeInFace (Φ.toRotationMapFaceEquiv ho f) e ↔ e ∈ Φ.faceEdges f := by
  let S := Φ.toSurfaceModel; let σ := chosenOrientation Φ ho; let eCD := orientedCornerEquiv Φ ho
  have hedge_eq : ∀ c : S.Corner, (eCD c).edge = (Φ.side c.1 c.2).edge := fun c ↦ by
    change (S.orientedSide σ c : G.Dart).edge = _
    cases hσc : σ c.1
    · rw [S.orientedSide_of_eq_false hσc, S.outgoing_def]; exact Dart.edge_symm _
    · rw [S.orientedSide_of_eq_true hσc, S.outgoing_def]; rfl
  constructor
  · rintro ⟨d, hdf, rfl⟩
    have hcf : (eCD.symm d).1 = f := (toRotationMapFaceEquiv_eq_faceOf_iff Φ ho f d).mp hdf
    have hd : d.edge = (Φ.side (eCD.symm d).1 (eCD.symm d).2).edge := by
      simpa only [eCD.apply_symm_apply] using hedge_eq (eCD.symm d)
    rw [hd, Φ.mem_faceEdges_iff]
    rcases hc : eCD.symm d with ⟨f', i⟩
    rw [hc] at hcf; have hf' : f' = f := hcf; subst hf'; exact ⟨i, rfl⟩
  · intro he; obtain ⟨i, rfl⟩ := (Φ.mem_faceEdges_iff).mp he
    exact ⟨eCD ⟨f, i⟩, (toRotationMapFaceEquiv_eq_faceOf_iff Φ ho f _).mpr
      (by rw [eCD.symm_apply_apply]), hedge_eq ⟨f, i⟩⟩

/-- If `Φ` is a closed 2-cell embedding of genus `0` of a graph `G` with no isolated vertices, then
`Φ.toRotationMap ho` is a spherical rotation map. -/
theorem toRotationMap_isSpherical (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable)
    (hg : Φ.genus = 0) (hconn : G.Connected) (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u) :
    (Φ.toRotationMap ho).IsSpherical := by
  have _ : Finite V := Φ.finite_vertex; have _ : Finite G.Dart := Φ.finite_dart
  obtain ⟨v₀⟩ := hconn.nonempty; obtain ⟨u₀, hu₀⟩ := hnoiso v₀
  have _ : Nonempty G.Dart := ⟨⟨(v₀, u₀), hu₀⟩⟩
  rw [(Φ.toRotationMap ho).isSpherical_iff_of_connected hconn]
  have hrot := (Φ.toRotationMap ho).orbitCount_rot_eq_card hnoiso
  have hsymm := RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet G
  have hface : orbitCount (Φ.toRotationMap ho).facePerm = Nat.card Φ.Face := by
    rw [orbitCount_def]; exact Nat.card_congr (Φ.toRotationMapFaceEquiv ho).symm
  have h2e := RotationMap.two_mul_card_edgeSet_eq_card_dart G
  have hgeom : Nat.card G.toSerreGraph.GeomEdge = Nat.card G.edgeSet := by
    rw [natCard_geomEdge_eq_ncard_edgeSet, Nat.card_coe_set_eq]
  have hχ := Φ.eulerChar_eq_two_sub_two_mul_genus ho
  rw [hg, SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def] at hχ
  change (Nat.card V : ℤ) - (Nat.card G.toSerreGraph.GeomEdge : ℤ) + (Nat.card Φ.Face : ℤ) =
    2 - 2 * (0 : ℕ) at hχ
  rw [hgeom] at hχ; omega

end ToRotationMap

end SurfaceEmbedding

/-! ### 3. Strong Polyhedrality of Spherical Rotation Maps on `IsSubdivThreeConn` Graphs -/

section SphericalSubdivPolyhedral

variable {V : Type u}

/-- Strong polyhedrality invariants on a combinatorial rotation map `M`: every face is an induced
nonseparating simple cycle and `V(f₁) \ V(f₂)` is connected for every pair of distinct faces. -/
private def RotationMap.IsStrongPolyhedralMap {G : SimpleGraph V} (M : RotationMap G) : Prop :=
  (∀ d : G.Dart, (M.faceCycle d).IsCycle) ∧
  (∀ (f : M.Face) (x y : V), M.inFace f x → M.inFace f y → G.Adj x y → M.edgeInFace f s(x, y)) ∧
  (∀ f : M.Face, (G.induce {v : V | ¬ M.inFace f v}).Preconnected) ∧
  (∀ f₁ f₂ : M.Face, f₁ ≠ f₂ →
    (G.induce {v : V | M.inFace f₁ v ∧ ¬ M.inFace f₂ v}).Connected)

/-- Deleting any subset of the endpoints of a single facial dart `de` from a simple facial cycle
of a 2-connected spherical map leaves a nonempty connected induced subgraph. -/
private lemma connected_cycle_sdiff_of_subset_dart {G : SimpleGraph V} [Finite V]
    (h2 : G.IsVertexConnected 2) {M : RotationMap G} (hM : M.IsSpherical)
    {de : G.Dart} (hcyc : (M.faceCycle de).IsCycle) {S : Set V}
    (hdeS : ∀ x, M.inFace (M.faceOf de) x → x ∈ S → x = de.fst ∨ x = de.snd) :
    (G.induce {x : V | M.inFace (M.faceOf de) x ∧ x ∉ S}).Connected := by
  classical
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let f := M.faceOf de; let m := Function.minimalPeriod (M.facePerm : G.Dart → G.Dart) de
  have hm3 : 3 ≤ m := by have := hcyc.three_le_length; rwa [M.faceCycle_length] at this
  have hshift : ∀ a b, (M.facePerm^[a]) ((M.facePerm^[b]) de) = (M.facePerm^[a + b]) de :=
    fun a b ↦ (Function.iterate_add_apply _ a b de).symm
  have hinterval : ∀ (s L : ℕ), 0 < L →
      (∀ k < L, ((M.facePerm^[k + s]) de).fst ∉ S) →
      (∀ x : V, M.inFace f x → x ∉ S → ∃ k < L, ((M.facePerm^[k + s]) de).fst = x) →
      (G.induce {x : V | M.inFace f x ∧ x ∉ S}).Connected := by
    intro s L hL0 hgood hcover
    let d₀ := (M.facePerm^[s]) de
    let A : Set V := {x : V | M.inFace f x ∧ x ∉ S}
    have hmem : ∀ k < L, ((M.facePerm^[k]) d₀).fst ∈ A := fun k hk ↦
      ⟨⟨_, (M.faceOf_facePerm_iterate k d₀).trans (M.faceOf_facePerm_iterate s de), rfl⟩,
        by rw [hshift]; exact hgood k hk⟩
    have hreach : ∀ k (hk : k < L),
        (G.induce A).Reachable ⟨d₀.fst, hmem 0 hL0⟩ ⟨((M.facePerm^[k]) d₀).fst, hmem k hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ih =>
        intro hk; refine (ih (by omega)).trans (Adj.reachable ?_)
        change G.Adj ((M.facePerm^[k]) d₀).fst ((M.facePerm^[k + 1]) d₀).fst
        rw [Function.iterate_succ_apply', M.fst_facePerm]; exact ((M.facePerm^[k]) d₀).adj
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨d₀.fst, hmem 0 hL0⟩⟩⟩
    obtain ⟨ka, hka, ha⟩ := hcover a.1 a.2.1 a.2.2; obtain ⟨kb, hkb, hb⟩ := hcover b.1 b.2.1 b.2.2
    have ha' : (⟨((M.facePerm^[ka]) d₀).fst, hmem ka hka⟩ : A) = a :=
      Subtype.ext ((congrArg (fun d : G.Dart ↦ d.fst) (hshift ka s)).trans ha)
    have hb' : (⟨((M.facePerm^[kb]) d₀).fst, hmem kb hkb⟩ : A) = b :=
      Subtype.ext ((congrArg (fun d : G.Dart ↦ d.fst) (hshift kb s)).trans hb)
    exact (ha' ▸ hreach ka hka).symm.trans (hb' ▸ hreach kb hkb)
  have hcover_all : ∀ x : V, M.inFace f x → ∃ k < m, ((M.facePerm^[k]) de).fst = x := by
    intro x ⟨d', hd', hfst⟩
    obtain ⟨r, hr⟩ := SurfaceEmbedding.exists_nat_pow_eq_of_sameCycle M.facePerm
      (M.faceOf_eq_iff.mp hd'.symm)
    exact ⟨r % m, Nat.mod_lt r (by omega), by
      rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hr, hfst]⟩
  have hfst_inj : ∀ {i j : ℕ}, i < m → j < m →
      ((M.facePerm^[i]) de).fst = ((M.facePerm^[j]) de).fst → i = j := by
    intro i j hi hj heq; by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi heq.symm (Ne.symm hne) (by omega)
    have hd_eq := hM.not_sameCycle_facePerm_of_twoConnected h2 heq (M.faceOf_eq_iff.mp
      ((M.faceOf_facePerm_iterate i de).trans (M.faceOf_facePerm_iterate j de).symm))
    have hp : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart) (j - i) de :=
      M.facePerm.injective.iterate i <| by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact hd_eq.symm
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega) hp
  have hnotS : ∀ k, 2 ≤ k → k < m → ((M.facePerm^[k]) de).fst ∉ S := fun k hk2 hkm hmem ↦ by
    rcases hdeS _ ⟨(M.facePerm^[k]) de, M.faceOf_facePerm_iterate k de, rfl⟩ hmem with h | h
    · have := hfst_inj (j := 0) hkm (by omega) h; omega
    · have := hfst_inj (j := 1) hkm (by omega) (h.trans (M.fst_facePerm de).symm); omega
  have hwrap : (M.facePerm^[m]) de = de := Function.iterate_minimalPeriod
  by_cases h0S : de.fst ∈ S <;> by_cases h1S : de.snd ∈ S
  · refine hinterval 2 (m - 2) (by omega) (fun k hk ↦ hnotS _ (by omega) (by omega))
      (fun x hx hxS ↦ ?_)
    obtain ⟨k, hkm, rfl⟩ := hcover_all x hx
    have hk0 : k ≠ 0 := by rintro rfl; exact hxS h0S
    have hk1 : k ≠ 1 := by rintro rfl; exact hxS (by simpa [M.fst_facePerm] using h1S)
    exact ⟨k - 2, by omega, by rw [show k - 2 + 2 = k by omega]⟩
  · refine hinterval 1 (m - 1) (by omega) (fun k hk ↦ ?_) (fun x hx hxS ↦ ?_)
    · cases k with
      | zero => simpa [M.fst_facePerm] using h1S
      | succ k => exact hnotS _ (by omega) (by omega)
    · obtain ⟨k, hkm, rfl⟩ := hcover_all x hx
      have hk0 : k ≠ 0 := by rintro rfl; exact hxS h0S
      exact ⟨k - 1, by omega, by rw [show k - 1 + 1 = k by omega]⟩
  · refine hinterval 2 (m - 1) (by omega) (fun k hk ↦ ?_) (fun x hx hxS ↦ ?_)
    · by_cases hlast : k = m - 2
      · rw [show k + 2 = m by omega, hwrap]; exact h0S
      · exact hnotS _ (by omega) (by omega)
    · obtain ⟨k, hkm, rfl⟩ := hcover_all x hx
      have hk1 : k ≠ 1 := by rintro rfl; exact hxS (by simpa [M.fst_facePerm] using h1S)
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨m - 2, by omega, by rw [show m - 2 + 2 = m by omega, hwrap]; rfl⟩
      · exact ⟨k - 2, by omega, by rw [show k - 2 + 2 = k by omega]⟩
  · refine hinterval 0 m (by omega) (fun k hk ↦ ?_) (fun x hx _ ↦ hcover_all x hx)
    match k with
    | 0 => exact h0S
    | 1 => simpa [M.fst_facePerm] using h1S
    | k + 2 => exact hnotS _ (by omega) hk

/-- Base case: every finite spherical rotation map on a 3-vertex-connected graph satisfies
`IsStrongPolyhedralMap`. -/
private lemma isStrongPolyhedralMap_of_threeConnected {G : SimpleGraph V} [Finite V]
    (h3 : G.IsVertexConnected 3) {M : RotationMap G} (hM : M.IsSpherical) :
    M.IsStrongPolyhedralMap := by
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
  have h4 : 4 ≤ Nat.card V := h3.four_le_natCard_of_three
  refine ⟨fun d ↦ hM.isCycle_faceCycle h2 (by omega) d,
    fun f x y hx hy hadj ↦ hM.face_isInduced_of_threeConnected h3 hx hy hadj,
    fun f ↦ ?_, fun f₁ f₂ hne ↦ ?_⟩
  · obtain ⟨d, hd⟩ := Quotient.exists_rep f; have hf : M.faceOf d = f := hd; subst hf
    have hset : {v : V | ¬ M.inFace (M.faceOf d) v} = {v : V | v ∉ (M.faceCycle d).support} := by
      ext v; simp [M.mem_faceCycle_support_iff]
    rw [hset]; exact (hM.isPeripheralCycle_faceCycle h3 d).2.2.preconnected
  · obtain ⟨d₁, hd₁⟩ := Quotient.exists_rep f₁; have hf₁ : M.faceOf d₁ = f₁ := hd₁; subst hf₁
    have hex_dart : ∃ de : G.Dart, M.faceOf de = M.faceOf d₁ ∧
        ∀ x, M.inFace (M.faceOf de) x → M.inFace f₂ x → x = de.fst ∨ x = de.snd := by
      by_cases hex1 : ∃ u, M.inFace (M.faceOf d₁) u ∧ M.inFace f₂ u
      · obtain ⟨u, hu1, hu2⟩ := hex1
        by_cases hex2 : ∃ v, v ≠ u ∧ M.inFace (M.faceOf d₁) v ∧ M.inFace f₂ v
        · obtain ⟨v, hvu, hv1, hv2⟩ := hex2
          obtain ⟨⟨de, hdef, hde_edge⟩, _, hall⟩ :=
            hM.faces_inter_of_threeConnected h3 hne hvu.symm hu1 hu2 hv1 hv2
          refine ⟨de, hdef, fun x hx1 hx2 ↦ ?_⟩
          rcases dart_edge_eq_mk'_iff'.mp hde_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hall x (hdef ▸ hx1) hx2 with rfl | rfl <;>
              [exact Or.inl h1.symm; exact Or.inr h2.symm]
          · rcases hall x (hdef ▸ hx1) hx2 with rfl | rfl <;>
              [exact Or.inr h2.symm; exact Or.inl h1.symm]
        · push Not at hex2; obtain ⟨du, hduf, hdu_fst⟩ := hu1
          refine ⟨du, hduf, fun x hx1 hx2 ↦ Or.inl ?_⟩
          by_contra hxu; exact hex2 x (hdu_fst ▸ hxu) (hduf ▸ hx1) hx2
      · push Not at hex1; exact ⟨d₁, rfl, fun x hx1 hx2 ↦ (hex1 x hx1 hx2).elim⟩
    obtain ⟨de, hdef, hdeS⟩ := hex_dart; rw [← hdef]
    exact connected_cycle_sdiff_of_subset_dart (S := {v : V | M.inFace f₂ v})
      h2 hM (hM.isCycle_faceCycle h2 (by omega) de) hdeS

/-- Canonical face bijection between a rotation map `M` and its degree-2 suppression `M'`,
together with its defining characterization on darts. -/
private lemma suppressVertexMap_faceEquiv {G : SimpleGraph V}
    (M : RotationMap G) {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    let M' := suppressVertexMap M hu hv huv_ne huv_nadj hdeg
    let u' : {x : V // x ≠ w} := ⟨u, hu.ne.symm⟩
    let v' : {x : V // x ≠ w} := ⟨v, hv.ne.symm⟩
    let d_uv : (G.contractEdgeSubtype v w).Dart :=
      ⟨(u', v'), ⟨fun h ↦ huv_ne (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hu.symm⟩)⟩⟩
    ∃ eF : M'.Face ≃ M.Face,
      (∀ z : (G.contractEdgeSubtype v w).Dart,
        eF (M'.faceOf z) = M.faceOf (suppressDartIncl hu hv hdeg z)) ∧
      eF (M'.faceOf d_uv) = M.faceOf ⟨(w, v), hv⟩ ∧
      eF (M'.faceOf d_uv.symm) = M.faceOf ⟨(w, u), hu⟩ := by
  classical
  intro M' u' v' d_uv
  let G' := G.contractEdgeSubtype v w; let ψ : G'.Dart → G.Dart := suppressDartIncl hu hv hdeg
  have hψ : Function.Injective ψ := suppressDartIncl_injective hu hv huv_ne hdeg
  have hcompl := compl_range_suppressDartIncl hu hv huv_ne huv_nadj hdeg
  let d_wu : G.Dart := ⟨(w, u), hu⟩; let d_wv : G.Dart := ⟨(w, v), hv⟩
  let d_uw : G.Dart := ⟨(u, w), hu.symm⟩; let d_vw : G.Dart := ⟨(v, w), hv.symm⟩
  let d_vu : G'.Dart := d_uv.symm
  have hdw_ne : d_wu ≠ d_wv := fun h ↦ huv_ne (congrArg (fun d ↦ d.snd) h)
  have hnot_range : ∀ d : G.Dart, d ∉ Set.range ψ → d = d_wu ∨ d = d_wv := fun d hd ↦ by
    have hmem : d ∈ (Set.range ψ)ᶜ := hd; rwa [hcompl] at hmem
  have hdwu_not : d_wu ∉ Set.range ψ := by
    have : d_wu ∈ (Set.range ψ)ᶜ := by rw [hcompl]; simp [d_wu]
    exact this
  have hdwv_not : d_wv ∉ Set.range ψ := by
    have : d_wv ∈ (Set.range ψ)ᶜ := by rw [hcompl]; simp [d_wv]
    exact this
  have hψ_duv : ψ d_uv = d_uw := Dart.ext _ _ (suppressDartIncl_toProd_uv hu hv hdeg rfl rfl)
  have hψ_dvu : ψ d_vu = d_vw :=
    Dart.ext _ _ (suppressDartIncl_toProd_vu hu hv huv_ne hdeg rfl rfl)
  obtain ⟨hrot_wu, hrot_wv⟩ := rot_eq_of_deg_two M hu hv huv_ne hdeg
  have hM'_rot : ∀ z : G'.Dart, ψ (M'.rot z) = M.rot (ψ z) :=
    suppressVertexMap_rot_spec M hu hv huv_ne huv_nadj hdeg
  have hψ_symm : ∀ z : G'.Dart, z ≠ d_uv → z ≠ d_vu → (ψ z).symm = ψ z.symm := fun z h1 h2 ↦ by
    have hx1 : ¬ (z.fst.1 = u ∧ z.snd.1 = v) := fun ⟨hf, hs⟩ ↦
      h1 (Dart.ext _ _ (Prod.ext (Subtype.ext hf) (Subtype.ext hs)))
    have hx2 : ¬ (z.fst.1 = v ∧ z.snd.1 = u) := fun ⟨hf, hs⟩ ↦
      h2 (Dart.ext _ _ (Prod.ext (Subtype.ext hf) (Subtype.ext hs)))
    apply Dart.ext
    change ((suppressDartIncl hu hv hdeg z).toProd.2,
      (suppressDartIncl hu hv hdeg z).toProd.1) = (suppressDartIncl hu hv hdeg z.symm).toProd
    rw [suppressDartIncl_toProd_other hu hv hdeg hx1 hx2,
      suppressDartIncl_toProd_other hu hv hdeg (d := z.symm)
        (fun hc ↦ hx2 ⟨hc.2, hc.1⟩) (fun hc ↦ hx1 ⟨hc.2, hc.1⟩)]; rfl
  have hfp_uw : M.facePerm d_uw = d_wv := hrot_wu
  have hfp_wv : M.facePerm d_wv = ψ (M'.facePerm d_uv) := by
    change M.rot d_vw = ψ (M'.rot d_vu); rw [hM'_rot, hψ_dvu]
  have hfp_vw : M.facePerm d_vw = d_wu := hrot_wv
  have hfp_wu : M.facePerm d_wu = ψ (M'.facePerm d_vu) := by
    change M.rot d_uw = ψ (M'.rot d_uv); rw [hM'_rot, hψ_duv]
  have hfp_other : ∀ z : G'.Dart, z ≠ d_uv → z ≠ d_vu →
      M.facePerm (ψ z) = ψ (M'.facePerm z) := fun z hz1 hz2 ↦ by
    change M.rot (ψ z).symm = ψ (M'.rot z.symm); rw [hψ_symm z hz1 hz2, hM'_rot]
  have hface_step : ∀ z : G'.Dart, M.faceOf (ψ (M'.facePerm z)) = M.faceOf (ψ z) := fun z ↦ by
    by_cases h1 : z = d_uv
    · subst h1; rw [← hfp_wv, M.faceOf_facePerm, ← hfp_uw, M.faceOf_facePerm, hψ_duv]
    · by_cases h2 : z = d_vu
      · subst h2; rw [← hfp_wu, M.faceOf_facePerm, ← hfp_vw, M.faceOf_facePerm, hψ_dvu]
      · rw [← hfp_other z h1 h2, M.faceOf_facePerm]
  let π : G.Dart → M'.Face := fun d ↦
    if hd : d ∈ Set.range ψ then M'.faceOf hd.choose
    else if d = d_wv then M'.faceOf d_uv else M'.faceOf d_vu
  have hπ_img : ∀ z : G'.Dart, π (ψ z) = M'.faceOf z := fun z ↦ by
    have hmem : ψ z ∈ Set.range ψ := ⟨z, rfl⟩
    simp only [π, hmem, ↓reduceDIte]; rw [hψ hmem.choose_spec]
  have hπ_dwv : π d_wv = M'.faceOf d_uv := by simp only [π, hdwv_not, ↓reduceDIte, ↓reduceIte]
  have hπ_dwu : π d_wu = M'.faceOf d_vu := by
    simp only [π, hdwu_not, ↓reduceDIte, hdw_ne, ↓reduceIte]
  have hπ_step : ∀ d : G.Dart, π (M.facePerm d) = π d := fun d ↦ by
    by_cases h1 : d = d_uw
    · subst h1; rw [hfp_uw, ← hψ_duv, hπ_img, hπ_dwv]
    by_cases h2 : d = d_wv
    · subst h2; rw [hfp_wv, hπ_img, M'.faceOf_facePerm, hπ_dwv]
    by_cases h3 : d = d_vw
    · subst h3; rw [hfp_vw, ← hψ_dvu, hπ_img, hπ_dwu]
    by_cases h4 : d = d_wu
    · subst h4; rw [hfp_wu, hπ_img, M'.faceOf_facePerm, hπ_dwu]
    have hd_range : d ∈ Set.range ψ := by
      by_contra hnot; rcases hnot_range d hnot with rfl | rfl <;> contradiction
    obtain ⟨z, rfl⟩ := hd_range
    rw [hfp_other z (fun h ↦ h1 (by rw [h, hψ_duv])) (fun h ↦ h3 (by rw [h, hψ_dvu])),
      hπ_img, hπ_img, M'.faceOf_facePerm]
  let toF : M'.Face → M.Face :=
    Quotient.lift (fun z : G'.Dart ↦ M.faceOf (ψ z)) (fun z₁ z₂ ⟨k, hk⟩ ↦ by
      have := SurfaceEmbedding.map_zpow_eq_of_step M'.facePerm (fun z ↦ M.faceOf (ψ z))
        hface_step k z₁
      rw [hk] at this; exact this.symm)
  let eF : M'.Face ≃ M.Face :=
    { toFun := toF
      invFun := Quotient.lift π (fun d₁ d₂ ⟨k, hk⟩ ↦ by
        have := SurfaceEmbedding.map_zpow_eq_of_step M.facePerm π hπ_step k d₁
        rw [hk] at this; exact this.symm)
      left_inv := fun f' ↦ by obtain ⟨z, rfl⟩ := Quotient.exists_rep f'; exact hπ_img z
      right_inv := fun f ↦ by
        obtain ⟨d, rfl⟩ := Quotient.exists_rep f
        by_cases hd : d ∈ Set.range ψ
        · obtain ⟨z, rfl⟩ := hd; change toF (π (ψ z)) = M.faceOf (ψ z); rw [hπ_img]; rfl
        · rcases hnot_range d hd with rfl | rfl
          · change toF (π d_wu) = M.faceOf d_wu; rw [hπ_dwu]
            change M.faceOf (ψ d_vu) = M.faceOf d_wu; rw [hψ_dvu, ← hfp_vw, M.faceOf_facePerm]
          · change toF (π d_wv) = M.faceOf d_wv; rw [hπ_dwv]
            change M.faceOf (ψ d_uv) = M.faceOf d_wv; rw [hψ_duv, ← hfp_uw, M.faceOf_facePerm] }
  exact ⟨eF, fun _ ↦ rfl,
    by change M.faceOf (ψ d_uv) = M.faceOf d_wv; rw [hψ_duv, ← hfp_uw, M.faceOf_facePerm],
    by change M.faceOf (ψ d_vu) = M.faceOf d_wu; rw [hψ_dvu, ← hfp_vw, M.faceOf_facePerm]⟩

/-- Under degree-2 suppression of `w` (neighbors `u ≠ v`, `¬ G.Adj u v`), the canonical face
bijection `eF : M'.Face ≃ M.Face` preserves all non-`w` vertices and non-`w` edges, and inserts
`w` precisely into the faces containing the contracted edge `s(u, v)`. -/
private lemma suppressVertexMap_face_correspondence {G : SimpleGraph V}
    (M : RotationMap G) {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    let M' := suppressVertexMap M hu hv huv_ne huv_nadj hdeg
    let u' : {x : V // x ≠ w} := ⟨u, hu.ne.symm⟩
    let v' : {x : V // x ≠ w} := ⟨v, hv.ne.symm⟩
    ∃ eF : M'.Face ≃ M.Face,
      (∀ (f' : M'.Face) (x : {z : V // z ≠ w}), M.inFace (eF f') x.1 ↔ M'.inFace f' x) ∧
      (∀ (f' : M'.Face), M.inFace (eF f') w ↔ M'.edgeInFace f' s(u', v')) ∧
      (∀ (f' : M'.Face) (x y : {z : V // z ≠ w}),
        G.Adj x.1 y.1 → (M.edgeInFace (eF f') s(x.1, y.1) ↔ M'.edgeInFace f' s(x, y))) := by
  intro M' u' v'
  let G' := G.contractEdgeSubtype v w; let ψ : G'.Dart → G.Dart := suppressDartIncl hu hv hdeg
  let d_uv : G'.Dart :=
    ⟨(u', v'), ⟨fun h ↦ huv_ne (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hu.symm⟩)⟩⟩
  obtain ⟨eF, heF_img, heF_wv, heF_wu⟩ :=
    suppressVertexMap_faceEquiv M hu hv huv_ne huv_nadj hdeg
  have hcompl := compl_range_suppressDartIncl hu hv huv_ne huv_nadj hdeg
  have hnot_range : ∀ d : G.Dart, d ∉ Set.range ψ →
      d = ⟨(w, u), hu⟩ ∨ d = ⟨(w, v), hv⟩ := fun d hd ↦ by
    have hmem : d ∈ (Set.range ψ)ᶜ := hd; rwa [hcompl] at hmem
  refine ⟨eF, ?_, ?_, ?_⟩
  · intro f' x; constructor
    · rintro ⟨d, hdf, hfst⟩
      have hd_mem : d ∈ Set.range ψ := by
        by_contra hnot; rcases hnot_range d hnot with rfl | rfl <;> exact x.2 hfst.symm
      obtain ⟨z, rfl⟩ := hd_mem
      exact ⟨z, eF.injective ((heF_img z).trans hdf),
        Subtype.ext (by rw [← suppressDartIncl_fst hu hv hdeg z, hfst])⟩
    · rintro ⟨z, hzf, hfst⟩
      exact ⟨ψ z, (heF_img z).symm.trans (congrArg eF hzf),
        by rw [suppressDartIncl_fst hu hv hdeg z, hfst]⟩
  · intro f'; constructor
    · rintro ⟨d, hdf, hfst⟩
      have hd_not : d ∉ Set.range ψ := by
        rintro ⟨z, rfl⟩; exact z.fst.2 ((suppressDartIncl_fst hu hv hdeg z).symm.trans hfst)
      rcases hnot_range d hd_not with rfl | rfl
      · exact ⟨d_uv.symm, eF.injective (heF_wu.trans hdf), Sym2.eq_swap⟩
      · exact ⟨d_uv, eF.injective (heF_wv.trans hdf), rfl⟩
    · rintro ⟨z, hzf, hedge⟩
      rcases dart_edge_eq_mk'_iff'.mp hedge with ⟨hf, hs⟩ | ⟨hf, hs⟩
      · obtain rfl : z = d_uv := Dart.ext _ _ (Prod.ext hf hs)
        exact ⟨⟨(w, v), hv⟩, heF_wv.symm.trans (congrArg eF hzf), rfl⟩
      · obtain rfl : z = d_uv.symm := Dart.ext _ _ (Prod.ext hf hs)
        exact ⟨⟨(w, u), hu⟩, heF_wu.symm.trans (congrArg eF hzf), rfl⟩
  · intro f' x y hxy
    have hxy_not_uv : ¬ (x.1 = u ∧ y.1 = v) := fun ⟨hx, hy⟩ ↦ huv_nadj (hx ▸ hy ▸ hxy)
    have hxy_not_vu : ¬ (x.1 = v ∧ y.1 = u) := fun ⟨hx, hy⟩ ↦ huv_nadj (hx ▸ hy ▸ hxy.symm)
    let dxy : G.Dart := ⟨(x.1, y.1), hxy⟩
    let dxy' : G'.Dart := ⟨(x, y), ⟨fun h ↦ hxy.ne (congrArg Subtype.val h), Or.inl hxy⟩⟩
    have hψ_xy : suppressDartIncl hu hv hdeg dxy' = dxy :=
      Dart.ext _ _ (suppressDartIncl_toProd_other hu hv hdeg hxy_not_uv hxy_not_vu)
    have hψ_yx : suppressDartIncl hu hv hdeg dxy'.symm = dxy.symm :=
      Dart.ext _ _ (suppressDartIncl_toProd_other hu hv hdeg (d := dxy'.symm)
        (fun h ↦ hxy_not_vu ⟨h.2, h.1⟩) (fun h ↦ hxy_not_uv ⟨h.2, h.1⟩))
    constructor
    · rintro ⟨d, hdf, hedge⟩
      rcases dart_edge_eq_mk'_iff'.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : d = dxy := Dart.ext _ _ (Prod.ext h1 h2)
        exact ⟨dxy', eF.injective ((heF_img dxy').trans (hψ_xy.symm ▸ hdf)), rfl⟩
      · obtain rfl : d = dxy.symm := Dart.ext _ _ (Prod.ext h1 h2)
        exact ⟨dxy'.symm, eF.injective ((heF_img dxy'.symm).trans (hψ_yx.symm ▸ hdf)), Sym2.eq_swap⟩
    · rintro ⟨z, hzf, hedge⟩
      rcases dart_edge_eq_mk'_iff'.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : z = dxy' := Dart.ext _ _ (Prod.ext h1 h2)
        exact ⟨dxy, hψ_xy ▸ (heF_img dxy').symm.trans (congrArg eF hzf), rfl⟩
      · obtain rfl : z = dxy'.symm := Dart.ext _ _ (Prod.ext h1 h2)
        exact ⟨dxy.symm, hψ_yx ▸ (heF_img dxy'.symm).symm.trans (congrArg eF hzf), Sym2.eq_swap⟩

/-- Lifting preconnectedness of an induced subgraph of `contractEdgeSubtype G v w` back to `G`
when `w` has degree 2 with neighbors `u ≠ v`. -/
private lemma preconnected_lift_subdiv {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    {A : Set V} {A' : Set {z : V // z ≠ w}}
    (hpre' : ((G.contractEdgeSubtype v w).induce A').Preconnected)
    (hA_ne : ∀ z : {z : V // z ≠ w}, z.1 ∈ A ↔ z ∈ A')
    (hstep_uv : u ∈ A → v ∈ A → w ∈ A) (hstep_w : w ∈ A → u ∈ A ∨ v ∈ A) :
    (G.induce A).Preconnected := by
  let G' := G.contractEdgeSubtype v w
  have hlift : ∀ {a b : A'}, (G'.induce A').Walk a b →
      (G.induce A).Reachable ⟨a.1.1, (hA_ne a.1).mpr a.2⟩ ⟨b.1.1, (hA_ne b.1).mpr b.2⟩ := by
    intro a b p
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      refine Reachable.trans ?_ ih
      rcases hxy.2 with hadj | ⟨hxv, hwy⟩ | ⟨hyv, hwx⟩
      · exact Adj.reachable hadj
      · have hxv' : x.1.1 = v := hxv; have hwy' : G.Adj w y.1.1 := hwy
        have hyu : y.1.1 = u := by
          rcases hdeg y.1.1 hwy' with rfl | rfl
          · rfl
          · exact (hxy.1 (Subtype.ext hxv')).elim
        have hwA : w ∈ A := hstep_uv (hyu ▸ (hA_ne y.1).mpr y.2) (hxv' ▸ (hA_ne x.1).mpr x.2)
        have h1 : (G.induce A).Adj ⟨x.1.1, (hA_ne x.1).mpr x.2⟩ ⟨w, hwA⟩ := by
          change G.Adj x.1.1 w; rw [hxv']; exact hv.symm
        have h2 : (G.induce A).Adj ⟨w, hwA⟩ ⟨y.1.1, (hA_ne y.1).mpr y.2⟩ := hwy'
        exact h1.reachable.trans h2.reachable
      · have hyv' : y.1.1 = v := hyv; have hwx' : G.Adj x.1.1 w := hwx
        have hxu : x.1.1 = u := by
          rcases hdeg x.1.1 hwx'.symm with rfl | rfl
          · rfl
          · exact (hxy.1 (Subtype.ext hyv'.symm)).elim
        have hwA : w ∈ A := hstep_uv (hxu ▸ (hA_ne x.1).mpr x.2) (hyv' ▸ (hA_ne y.1).mpr y.2)
        have h1 : (G.induce A).Adj ⟨x.1.1, (hA_ne x.1).mpr x.2⟩ ⟨w, hwA⟩ := hwx'
        have h2 : (G.induce A).Adj ⟨w, hwA⟩ ⟨y.1.1, (hA_ne y.1).mpr y.2⟩ := by
          change G.Adj w y.1.1; rw [hyv']; exact hv
        exact h1.reachable.trans h2.reachable
  have hlift_reach : ∀ (a b : {z : V // z ≠ w}) (ha : a.1 ∈ A) (hb : b.1 ∈ A),
      (G.induce A).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := fun a b ha hb ↦ by
    obtain ⟨p⟩ := hpre' ⟨a, (hA_ne a).mp ha⟩ ⟨b, (hA_ne b).mp hb⟩; exact hlift p
  have hw_to_nonw : ∀ (hw : w ∈ A), ∃ (z : {t : V // t ≠ w}) (hz : z.1 ∈ A),
      (G.induce A).Reachable ⟨w, hw⟩ ⟨z.1, hz⟩ := fun hw ↦ by
    rcases hstep_w hw with huA | hvA
    · exact ⟨⟨u, hu.ne.symm⟩, huA, Adj.reachable hu⟩
    · exact ⟨⟨v, hv.ne.symm⟩, hvA, Adj.reachable hv⟩
  intro ⟨x, hx⟩ ⟨y, hy⟩
  by_cases hxw : x = w <;> by_cases hyw : y = w
  · subst hxw; subst hyw; exact Reachable.refl _
  · subst hxw; obtain ⟨z, hz, hwz⟩ := hw_to_nonw hx; exact hwz.trans (hlift_reach z ⟨y, hyw⟩ hz hy)
  · subst hyw; obtain ⟨z, hz, hwz⟩ := hw_to_nonw hy
    exact (hlift_reach ⟨x, hxw⟩ z hx hz).trans hwz.symm
  · exact hlift_reach ⟨x, hxw⟩ ⟨y, hyw⟩ hx hy

/-- If a face `f` of `M` contains a degree-2 vertex `w` with neighbors `u ≠ v`, then both incident
edges `s(w, u)` and `s(w, v)` lie on `f`. -/
private lemma edgeInFace_deg_two_neighbors {G : SimpleGraph V} (M : RotationMap G)
    {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) {f : M.Face} (hw : M.inFace f w) :
    M.edgeInFace f s(w, u) ∧ M.edgeInFace f s(w, v) := by
  obtain ⟨dw, hdwf, hdw_fst⟩ := hw
  obtain ⟨hrot_wu, hrot_wv⟩ := rot_eq_of_deg_two M hu hv huv_ne hdeg
  rcases hdeg dw.snd (hdw_fst ▸ dw.adj) with hs | hs
  · obtain rfl : dw = ⟨(w, u), hu⟩ := Dart.ext _ _ (Prod.ext hdw_fst hs)
    have hvw_f : M.faceOf ⟨(v, w), hv.symm⟩ = f := by
      rw [← M.faceOf_facePerm ⟨(v, w), hv.symm⟩]; exact (congrArg M.faceOf hrot_wv).trans hdwf
    exact ⟨⟨⟨(w, u), hu⟩, hdwf, rfl⟩, ⟨⟨(v, w), hv.symm⟩, hvw_f, Sym2.eq_swap⟩⟩
  · obtain rfl : dw = ⟨(w, v), hv⟩ := Dart.ext _ _ (Prod.ext hdw_fst hs)
    have huw_f : M.faceOf ⟨(u, w), hu.symm⟩ = f := by
      rw [← M.faceOf_facePerm ⟨(u, w), hu.symm⟩]; exact (congrArg M.faceOf hrot_wu).trans hdwf
    exact ⟨⟨⟨(u, w), hu.symm⟩, huw_f, Sym2.eq_swap⟩, ⟨⟨(w, v), hv⟩, hdwf, rfl⟩⟩

/-- Every finite spherical rotation map on a graph satisfying `SimpleGraph.IsSubdivThreeConn`
satisfies `IsStrongPolyhedralMap`. -/
private lemma isStrongPolyhedralMap_of_isSubdivThreeConn {G : SimpleGraph V} [hfin : Finite V]
    (hsub : G.IsSubdivThreeConn) {M : RotationMap G} (hM : M.IsSpherical) :
    M.IsStrongPolyhedralMap := by
  revert hfin
  induction hsub with
  | @base W H h3 => intro hfin; exact isStrongPolyhedralMap_of_threeConnected h3 hM
  | @subdiv W H w u v hu hv huv_ne huv_nadj hdeg hprev ih =>
    intro hfin; classical
    let H' := H.contractEdgeSubtype v w
    let M' := suppressVertexMap M hu hv huv_ne huv_nadj hdeg
    let u' : {z : W // z ≠ w} := ⟨u, hu.ne.symm⟩; let v' : {z : W // z ≠ w} := ⟨v, hv.ne.symm⟩
    have hsubH : H.IsSubdivThreeConn :=
      IsSubdivThreeConn.subdiv hu hv huv_ne huv_nadj hdeg hprev
    obtain ⟨_, hind', hnonsep', hsdiff'⟩ :=
      ih (hM.suppressVertex hsubH.connected hu hv huv_ne huv_nadj hdeg)
    obtain ⟨eF, hV_iff, hw_iff, hE_iff⟩ :=
      suppressVertexMap_face_correspondence M hu hv huv_ne huv_nadj hdeg
    have huv'_adj : H'.Adj u' v' :=
      ⟨fun h ↦ huv_ne (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hu.symm⟩)⟩
    have hnot_both_uv : ∀ f' : M'.Face, ¬ M.inFace (eF f') w →
        ¬ (M.inFace (eF f') u ∧ M.inFace (eF f') v) := fun f' hnw ⟨hu_in, hv_in⟩ ↦
      hnw ((hw_iff f').mpr (hind' f' u' v' ((hV_iff f' u').mp hu_in)
        ((hV_iff f' v').mp hv_in) huv'_adj))
    have hcard3 : 3 ≤ Nat.card W := by
      let _ : Fintype W := Fintype.ofFinite W
      have h4 := hsubH.four_le_card_branch
      have hle : (Finset.univ.filter fun x : W ↦ 3 ≤ H.degree x).card ≤ Fintype.card W :=
        Finset.card_le_univ _
      rw [Nat.card_eq_fintype_card]; omega
    refine ⟨fun d ↦ hM.isCycle_faceCycle hsubH.isVertexConnected_two hcard3 d, ?_, ?_, ?_⟩
    · intro f x y hx hy hxy; obtain ⟨f', rfl⟩ := eF.surjective f
      by_cases hxw : x = w
      · subst hxw
        have hboth := edgeInFace_deg_two_neighbors M hu hv huv_ne hdeg hx
        rcases hdeg y hxy with rfl | rfl <;> [exact hboth.1; exact hboth.2]
      · by_cases hyw : y = w
        · subst hyw
          have hboth := edgeInFace_deg_two_neighbors M hu hv huv_ne hdeg hy
          rw [Sym2.eq_swap]
          rcases hdeg x hxy.symm with rfl | rfl <;> [exact hboth.1; exact hboth.2]
        · exact (hE_iff f' ⟨x, hxw⟩ ⟨y, hyw⟩ hxy).mpr
            (hind' f' ⟨x, hxw⟩ ⟨y, hyw⟩ ((hV_iff f' ⟨x, hxw⟩).mp hx) ((hV_iff f' ⟨y, hyw⟩).mp hy)
              ⟨fun h ↦ hxy.ne (congrArg Subtype.val h), Or.inl hxy⟩)
    · intro f; obtain ⟨f', rfl⟩ := eF.surjective f
      refine preconnected_lift_subdiv hu hv hdeg (hnonsep' f')
        (fun z ↦ not_congr (hV_iff f' z)) ?_ ?_
      · intro hnu _ hwf
        exact hnu ((hV_iff f' u').mpr (M'.inFace_of_edgeInFace ((hw_iff f').mp hwf)).1)
      · intro hnw; by_contra h
        simp only [Set.mem_ofPred_eq, not_or, not_not] at h; exact hnot_both_uv f' hnw h
    · intro f₁ f₂ hne
      obtain ⟨f₁', rfl⟩ := eF.surjective f₁; obtain ⟨f₂', rfl⟩ := eF.surjective f₂
      have hconn' := hsdiff' f₁' f₂' (fun h ↦ hne (congrArg eF h))
      refine (connected_iff _).mpr ⟨?_, ?_⟩
      · refine preconnected_lift_subdiv hu hv hdeg hconn'.preconnected
          (fun z ↦ and_congr (hV_iff f₁' z) (not_congr (hV_iff f₂' z))) ?_ ?_
        · rintro ⟨hu1, hu2⟩ ⟨hv1, _⟩
          refine ⟨by by_contra hnw1; exact hnot_both_uv f₁' hnw1 ⟨hu1, hv1⟩, fun hw2 ↦
            hu2 ((hV_iff f₂' u').mpr (M'.inFace_of_edgeInFace ((hw_iff f₂').mp hw2)).1)⟩
        · rintro ⟨hw1, hnw2⟩
          have hu1 := (hV_iff f₁' u').mpr (M'.inFace_of_edgeInFace ((hw_iff f₁').mp hw1)).1
          have hv1 := (hV_iff f₁' v').mpr (M'.inFace_of_edgeInFace ((hw_iff f₁').mp hw1)).2
          by_contra h; push Not at h
          exact hnot_both_uv f₂' hnw2 ⟨by by_contra hnu2; exact h.1 ⟨hu1, hnu2⟩,
            by by_contra hnv2; exact h.2 ⟨hv1, hnv2⟩⟩
      · obtain ⟨⟨z, hz1, hz2⟩⟩ := hconn'.nonempty
        exact ⟨⟨z.1, (hV_iff f₁' z).mpr hz1, fun h ↦ hz2 ((hV_iff f₂' z).mp h)⟩⟩

end SphericalSubdivPolyhedral

/-! ### 4. Strong Polyhedrality of Genus-0 `SurfaceEmbedding`s & Concrete Witness -/

namespace SurfaceEmbedding

section StrongPolyhedralGenusZero

variable {V : Type u} {G : SimpleGraph V}

/-- Every genus-`0` closed 2-cell surface embedding of a finite subdivision of a
`3`-vertex-connected simple graph (`SimpleGraph.IsSubdivThreeConn`) is strongly polyhedral. -/
theorem isStrongPolyhedral_of_isSubdivThreeConn_of_genus_zero
    (hsub : G.IsSubdivThreeConn) (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) :
    Φ.IsStrongPolyhedral := by
  classical
  have _ : Finite V := Φ.finite_vertex; let _ : Fintype V := Fintype.ofFinite V
  have ho : Φ.IsOrientable := Φ.isOrientable_of_genus_eq_zero hg
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v := hsub.two_le_degree
  have hnoiso : ∀ v : V, ∃ u : V, G.Adj v u := fun v ↦ by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hdeg2 v))
    exact ⟨u, (G.mem_neighborFinset v u).mp hu⟩
  let M := Φ.toRotationMap ho
  have hM : M.IsSpherical := Φ.toRotationMap_isSpherical ho hg hsub.connected hnoiso
  obtain ⟨_, hind, hnonsep, hsdiff⟩ := isStrongPolyhedralMap_of_isSubdivThreeConn hsub hM
  let eF := Φ.toRotationMapFaceEquiv ho
  have hV : ∀ (f : Φ.Face) (v : V), M.inFace (eF f) v ↔ v ∈ Φ.faceVertices f :=
    Φ.inFace_toRotationMapFaceEquiv_iff ho
  have hE : ∀ (f : Φ.Face) (e : Sym2 V), M.edgeInFace (eF f) e ↔ e ∈ Φ.faceEdges f :=
    Φ.edgeInFace_toRotationMapFaceEquiv_iff ho
  have hstrong : ∀ f : Φ.Face, 3 ≤ Φ.sides f ∧ Function.Injective (Φ.faceVertex f) := fun f ↦ by
    refine ⟨Nat.cast_le.mp (SimpleGraph.three_le_egirth.trans
      (Φ.egirth_le_sides_of_two_le_degree hdeg2 f)), fun i j hv ↦ ?_⟩
    have hsc : M.facePerm.SameCycle (orientedCornerEquiv Φ ho (orientedCornerAt Φ ho f i))
        (orientedCornerEquiv Φ ho (orientedCornerAt Φ ho f j)) := by
      rw [toRotationMap_facePerm Φ ho, sameCycle_permCongr_iff, orientedFacePermC_sameCycle_iff,
        orientedCornerAt_face, orientedCornerAt_face]
    have hd_eq := hM.not_sameCycle_facePerm_of_twoConnected hsub.isVertexConnected_two
      ((orientedCornerAt_fst Φ ho f i).trans (hv.trans (orientedCornerAt_fst Φ ho f j).symm)) hsc
    exact orientedCornerAt_injective Φ ho f ((orientedCornerEquiv Φ ho).injective hd_eq)
  rw [Φ.isStrongPolyhedral_iff, Φ.isPolyhedral_iff]
  refine ⟨fun f ↦ ⟨?_, ?_⟩, fun f₁ f₂ hne ↦ ?_⟩
  · rw [Φ.isInducedCycleFace_iff]
    refine ⟨(hstrong f).1, (hstrong f).2, fun i j hadj ↦ (hE f _).mp (hind (eF f) _ _
      ((hV f _).mpr ((Φ.mem_faceVertices_iff).mpr ⟨i, rfl⟩))
      ((hV f _).mpr ((Φ.mem_faceVertices_iff).mpr ⟨j, rfl⟩)) hadj)⟩
  · rw [Φ.isNonseparatingFace_iff]
    have hset : (Φ.faceVertices f)ᶜ = {v : V | ¬ M.inFace (eF f) v} := by ext v; simp [hV f v]
    rw [hset]; exact hnonsep (eF f)
  · have hset : Φ.faceVertices f₁ \ Φ.faceVertices f₂ =
        {v : V | M.inFace (eF f₁) v ∧ ¬ M.inFace (eF f₂) v} := by ext v; simp [hV f₁ v, hV f₂ v]
    rw [hset]; exact hsdiff (eF f₁) (eF f₂) (eF.injective.ne hne)

/-- Every genus-`0` closed 2-cell surface embedding of a finite `3`-vertex-connected simple graph is
strongly polyhedral. -/
theorem isStrongPolyhedral_of_isVertexConnected_three_of_genus_zero
    (h3 : G.IsVertexConnected 3) (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) :
    Φ.IsStrongPolyhedral :=
  isStrongPolyhedral_of_isSubdivThreeConn_of_genus_zero (IsSubdivThreeConn.base h3) Φ hg

end StrongPolyhedralGenusZero

end SurfaceEmbedding

/-- Concrete `[Nontrivial]` witness: the tetrahedral genus-`0` embedding of $K_4$ is strongly
polyhedral. -/
theorem isStrongPolyhedral_completeGraphFin4SurfaceEmbedding :
    completeGraphFin4SurfaceEmbedding.IsStrongPolyhedral := by
  have h3 : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 := by
    rw [isVertexConnected_top_iff]; simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  exact SurfaceEmbedding.isStrongPolyhedral_of_isVertexConnected_three_of_genus_zero
    h3 completeGraphFin4SurfaceEmbedding genus_completeGraphFin4SurfaceEmbedding

end SimpleGraph
