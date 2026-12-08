/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessCut
public import TauCeti.GroupTheory.Perm.SwapFactors
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Combinatorial Spherical Rotation Maps

This module develops combinatorial rotation maps on simple graphs (`RotationMap G`) and proves,
purely algebraically via the Euler bound
(`Equiv.Perm.orbitCount_add_orbitCount_add_orbitCount_mul_le`), the core structural theorems for
finite spherical maps (`RotationMap.IsSpherical`):

* **1-vertex split (2-connected)**: distinct darts at the same vertex lie on distinct faces
  (`RotationMap.IsSpherical.not_sameCycle_facePerm_of_twoConnected`), opposite darts of any edge
  lie on distinct faces (`RotationMap.IsSpherical.not_sameCycle_facePerm_symm_of_twoConnected`),
  and every facial walk is a simple cycle (`RotationMap.IsSpherical.isCycle_faceCycle`).
* **2-vertex split (3-connected)**: every face is an induced (chordless) cycle
  (`RotationMap.IsSpherical.face_isInduced_of_threeConnected`), and two distinct faces share at
  most two vertices, with two distinct shared vertices forming their unique common edge
  (`RotationMap.IsSpherical.faces_inter_of_threeConnected`).
-/

@[expose] public section

namespace SimpleGraph

open Equiv Equiv.Perm TauCeti

universe u v

section RotationMapBasic

variable {V : Type u} {W : Type v}

/-- The fixed-point-free dart reversal involution on `G.Dart`. -/
def paDartSymm (G : SimpleGraph V) : Equiv.Perm G.Dart :=
  Function.Involutive.toPerm Dart.symm Dart.symm_involutive

@[simp] lemma paDartSymm_apply (G : SimpleGraph V) (d : G.Dart) :
    paDartSymm G d = d.symm := rfl

@[simp] lemma dartSymmPerm_mul_self (G : SimpleGraph V) :
    paDartSymm G * paDartSymm G = 1 := by
  ext d : 1; exact Dart.symm_symm d

@[simp] lemma paDartSymm_symm (G : SimpleGraph V) :
    (paDartSymm G)⁻¹ = paDartSymm G :=
  inv_eq_of_mul_eq_one_right (dartSymmPerm_mul_self G)

/-- A combinatorial rotation map on a simple graph `G`: a permutation of `G.Dart` whose cycles are
precisely the cyclic orders of outgoing darts at each vertex. -/
@[ext]
structure RotationMap (G : SimpleGraph V) where
  /-- Cyclic permutation of outgoing darts around each vertex. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the base vertex of every dart. -/
  fst_rot (d : G.Dart) : (rot d).fst = d.fst
  /-- `rot` acts transitively on all darts outgoing from the same vertex. -/
  sameCycle_rot {d₁ d₂ : G.Dart} (h : d₁.fst = d₂.fst) : rot.SameCycle d₁ d₂

namespace RotationMap

variable {G : SimpleGraph V} {H : SimpleGraph W}

lemma fst_rot_inv (M : RotationMap G) (d : G.Dart) : (M.rot⁻¹ d).fst = d.fst := by
  have h := M.fst_rot (M.rot⁻¹ d)
  simp at h
  exact h.symm

lemma fst_rot_zpow (M : RotationMap G) (n : ℤ) (d : G.Dart) : ((M.rot ^ n) d).fst = d.fst := by
  induction n using Int.induction_on generalizing d with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, M.fst_rot]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih, M.fst_rot_inv]

lemma sameCycle_rot_iff (M : RotationMap G) {d₁ d₂ : G.Dart} :
    M.rot.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := by
  constructor
  · rintro ⟨n, rfl⟩; exact (M.fst_rot_zpow n d₁).symm
  · exact M.sameCycle_rot

/-- The directed facial step permutation `rot * α`: maps `(u → v)` to `(v → next_v(u))`. -/
def facePerm (M : RotationMap G) : Equiv.Perm G.Dart :=
  M.rot * paDartSymm G

lemma facePerm_apply (M : RotationMap G) (d : G.Dart) :
    M.facePerm d = M.rot d.symm := rfl

lemma fst_facePerm (M : RotationMap G) (d : G.Dart) :
    (M.facePerm d).fst = d.snd := by
  rw [facePerm_apply, M.fst_rot, Dart.fst_symm]

lemma rot_eq_facePerm_mul_symm (M : RotationMap G) :
    M.rot = M.facePerm * paDartSymm G := by
  rw [facePerm, mul_assoc, dartSymmPerm_mul_self, mul_one]

/-- Reversing the cyclic orientation around every vertex. -/
def reverse (M : RotationMap G) : RotationMap G where
  rot := M.rot⁻¹
  fst_rot := M.fst_rot_inv
  sameCycle_rot h := Equiv.Perm.sameCycle_inv.mpr (M.sameCycle_rot h)

@[simp] lemma reverse_rot (M : RotationMap G) : M.reverse.rot = M.rot⁻¹ := rfl

@[simp] lemma reverse_reverse (M : RotationMap G) : M.reverse.reverse = M := by
  ext : 1; simp [reverse]

lemma facePerm_reverse_eq_conj (M : RotationMap G) :
    M.reverse.facePerm = paDartSymm G * M.facePerm⁻¹ * paDartSymm G := by
  rw [facePerm, facePerm, reverse_rot, mul_inv_rev, paDartSymm_symm,
    ← mul_assoc (paDartSymm G), dartSymmPerm_mul_self, one_mul]

lemma sameCycle_facePerm_reverse_iff (M : RotationMap G) {d₁ d₂ : G.Dart} :
    M.reverse.facePerm.SameCycle d₁ d₂ ↔ M.facePerm.SameCycle d₁.symm d₂.symm := by
  have hconj : M.reverse.facePerm = paDartSymm G * M.facePerm⁻¹ * (paDartSymm G)⁻¹ := by
    rw [paDartSymm_symm]; exact M.facePerm_reverse_eq_conj
  rw [hconj, Equiv.Perm.sameCycle_conj]
  simp only [paDartSymm_symm, paDartSymm_apply, Equiv.Perm.sameCycle_inv]

/-- Equivalence of dart types induced by a graph isomorphism. -/
def isoDartEquiv (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_rel_iff.mpr d.adj⟩
  left_inv d := by ext <;> simp
  right_inv d := by ext <;> simp

@[simp] lemma isoDartEquiv_fst (e : G ≃g H) (d : G.Dart) :
    (isoDartEquiv e d).fst = e d.fst := rfl

@[simp] lemma isoDartEquiv_snd (e : G ≃g H) (d : G.Dart) :
    (isoDartEquiv e d).snd = e d.snd := rfl

@[simp] lemma isoDartEquiv_symm_fst (e : G ≃g H) (d : H.Dart) :
    ((isoDartEquiv e).symm d).fst = e.symm d.fst := rfl

@[simp] lemma isoDartEquiv_symm_snd (e : G ≃g H) (d : H.Dart) :
    ((isoDartEquiv e).symm d).snd = e.symm d.snd := rfl

lemma permCongr_dartSymmPerm (e : G ≃g H) :
    (isoDartEquiv e).permCongr (paDartSymm G) = paDartSymm H := by
  ext d <;> simp [isoDartEquiv]

/-- Transporting a rotation map along a graph isomorphism `e : G ≃g H`. -/
def mapIso (e : G ≃g H) (M : RotationMap G) : RotationMap H where
  rot := (isoDartEquiv e).permCongr M.rot
  fst_rot d := by
    change e (M.rot ((isoDartEquiv e).symm d)).fst = d.fst
    rw [M.fst_rot, isoDartEquiv_symm_fst, e.apply_symm_apply]
  sameCycle_rot {d₁ d₂} h := by
    let ed := isoDartEquiv e
    have hfst : (ed.symm d₁).fst = (ed.symm d₂).fst := by
      simp [ed, h]
    obtain ⟨n, hn⟩ := M.sameCycle_rot hfst
    refine ⟨n, ?_⟩
    have hz : ed.permCongr (M.rot ^ n) = (ed.permCongr M.rot) ^ n := by
      simpa only [Equiv.permCongrHom_coe] using map_zpow ed.permCongrHom M.rot n
    change ((ed.permCongr M.rot) ^ n) d₁ = d₂
    rw [← hz, Equiv.permCongr_apply, hn, ed.apply_symm_apply]

lemma mapIso_facePerm (e : G ≃g H) (M : RotationMap G) :
    (M.mapIso e).facePerm = (isoDartEquiv e).permCongr M.facePerm := by
  change (isoDartEquiv e).permCongr M.rot * paDartSymm H = _
  rw [← permCongr_dartSymmPerm e, ← Equiv.permCongr_mul]
  rfl

/-- The type of faces (cycles of `facePerm`) of a rotation map. -/
def Face (M : RotationMap G) : Type u :=
  Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)

/-- The face containing a dart `d`. -/
def faceOf (M : RotationMap G) (d : G.Dart) : M.Face :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid M.facePerm) d

lemma faceOf_eq_iff (M : RotationMap G) {d₁ d₂ : G.Dart} :
    M.faceOf d₁ = M.faceOf d₂ ↔ M.facePerm.SameCycle d₁ d₂ :=
  Quotient.eq

lemma faceOf_facePerm (M : RotationMap G) (d : G.Dart) :
    M.faceOf (M.facePerm d) = M.faceOf d :=
  Quotient.sound ⟨-1, by simp⟩

lemma faceOf_facePerm_iterate (M : RotationMap G) (k : ℕ) (d : G.Dart) :
    M.faceOf ((M.facePerm^[k]) d) = M.faceOf d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', M.faceOf_facePerm, ih]

lemma faceOf_rot_symm (M : RotationMap G) (d : G.Dart) :
    M.faceOf (M.rot d) = M.faceOf d.symm := by
  have h : M.facePerm d.symm = M.rot d := by simp [facePerm]
  rw [← h, M.faceOf_facePerm]

/-- Vertex `v` lies on face `f`. -/
def inFace (M : RotationMap G) (f : M.Face) (v : V) : Prop :=
  ∃ d : G.Dart, M.faceOf d = f ∧ d.fst = v

lemma inFace_of_snd (M : RotationMap G) {d : G.Dart} :
    M.inFace (M.faceOf d) d.snd :=
  ⟨M.facePerm d, M.faceOf_facePerm d, M.fst_facePerm d⟩

/-- Undirected edge `e` lies on face `f`. -/
def edgeInFace (M : RotationMap G) (f : M.Face) (e : Sym2 V) : Prop :=
  ∃ d : G.Dart, M.faceOf d = f ∧ d.edge = e

lemma inFace_of_edgeInFace (M : RotationMap G) {f : M.Face} {u v : V}
    (h : M.edgeInFace f s(u, v)) : M.inFace f u ∧ M.inFace f v := by
  obtain ⟨d, hdf, hedge⟩ := h
  rw [dart_edge_eq_mk'_iff'] at hedge
  rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨d, hdf, rfl⟩, hdf ▸ M.inFace_of_snd⟩
  · exact ⟨hdf ▸ M.inFace_of_snd, ⟨d, hdf, rfl⟩⟩

lemma edgeInFace_reverse_faceOf_symm (M : RotationMap G) (d : G.Dart) (e : Sym2 V) :
    M.reverse.edgeInFace (M.reverse.faceOf d) e ↔ M.edgeInFace (M.faceOf d.symm) e := by
  constructor
  · rintro ⟨d', hd', rfl⟩
    refine ⟨d'.symm, ?_, Dart.edge_symm d'⟩
    rw [faceOf_eq_iff] at hd' ⊢
    exact (M.sameCycle_facePerm_reverse_iff.mp hd')
  · rintro ⟨d', hd', rfl⟩
    refine ⟨d'.symm, ?_, Dart.edge_symm d'⟩
    rw [faceOf_eq_iff] at hd' ⊢
    rw [M.sameCycle_facePerm_reverse_iff, Dart.symm_symm]
    exact hd'

lemma closure_rot_symm_eq_closure_facePerm_symm (M : RotationMap G) :
    Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart)) =
      Subgroup.closure ({M.facePerm, paDartSymm G} : Set (Equiv.Perm G.Dart)) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [M.rot_eq_facePerm_mul_symm]
      exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    · exact Subgroup.subset_closure (by simp)
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    · exact Subgroup.subset_closure (by simp)

/-- Two darts lie in the same orbit of `⟨M.rot, α⟩` iff their base vertices are reachable in `G`. -/
lemma mem_orbit_closure_iff_reachable (M : RotationMap G) {d₁ d₂ : G.Dart} :
    d₂ ∈ MulAction.orbit
        (Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart))) d₁ ↔
      G.Reachable d₁.fst d₂.fst := by
  let K := Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart))
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    have hreach : ∀ {k : Equiv.Perm G.Dart}, k ∈ K → ∀ d : G.Dart, G.Reachable d.fst (k d).fst := by
      intro k hk
      induction hk using Subgroup.closure_induction with
      | mem x hx =>
        intro d
        rcases hx with rfl | rfl
        · rw [M.fst_rot]
        · exact d.adj.reachable
      | one => intro d; exact Reachable.refl _
      | mul x y _ _ ihx ihy =>
        intro d; exact (ihy d).trans (ihx (y d))
      | inv x _ ihx =>
        intro d
        have h := ihx (x⁻¹ d)
        simp at h
        exact h.symm
    exact hreach hg d₁
  · intro hreach
    obtain ⟨p⟩ := hreach
    suffices ∀ {u v : V} (q : G.Walk u v) (a b : G.Dart),
        a.fst = u → b.fst = v → b ∈ MulAction.orbit K a from this p d₁ d₂ rfl rfl
    intro u v q
    induction q with
    | nil =>
      intro a b ha hb
      obtain ⟨n, hn⟩ := M.sameCycle_rot (ha.trans hb.symm)
      refine ⟨⟨M.rot ^ n, zpow_mem (Subgroup.subset_closure (by simp)) n⟩, hn⟩
    | @cons u v w hadj q ih =>
      intro a b ha hb
      let duv : G.Dart := ⟨(u, v), hadj⟩
      obtain ⟨n, hn⟩ := M.sameCycle_rot (show a.fst = duv.fst from ha)
      have h1 : duv ∈ MulAction.orbit K a :=
        ⟨⟨M.rot ^ n, zpow_mem (Subgroup.subset_closure (by simp)) n⟩, hn⟩
      have h2 : duv.symm ∈ MulAction.orbit K duv :=
        ⟨⟨paDartSymm G, Subgroup.subset_closure (by simp)⟩, rfl⟩
      have h3 : b ∈ MulAction.orbit K duv.symm := ih duv.symm b rfl hb
      exact MulAction.mem_orbit_trans h3 (MulAction.mem_orbit_trans h2 h1)

lemma isPretransitive_of_connected (M : RotationMap G) (hconn : G.Connected) :
    MulAction.IsPretransitive
      (Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart))) G.Dart := by
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  obtain ⟨g, hg⟩ := (M.mem_orbit_closure_iff_reachable).mpr (hconn d₁.fst d₂.fst)
  exact ⟨g, hg⟩

lemma card_orbits_eq_one_of_connected (M : RotationMap G) (hconn : G.Connected)
    [Nonempty G.Dart] :
    Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart))) G.Dart) = 1 := by
  let K := Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart))
  let _ : MulAction.IsPretransitive K G.Dart := M.isPretransitive_of_connected hconn
  let _ : Nonempty (MulAction.orbitRel.Quotient K G.Dart) :=
    ⟨Quotient.mk _ (Classical.choice ‹Nonempty G.Dart›)⟩
  let _ : Subsingleton (MulAction.orbitRel.Quotient K G.Dart) := ⟨fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun d₁ d₂ ↦
      Quotient.sound ((M.mem_orbit_closure_iff_reachable).mpr (hconn d₂.fst d₁.fst))⟩
  exact Nat.card_unique

lemma orbitCount_rot_eq_card (M : RotationMap G)
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    orbitCount M.rot = Nat.card V := by
  rw [orbitCount_def]
  let f : Quotient (Equiv.Perm.SameCycle.setoid M.rot) → V :=
    Quotient.lift (fun d : G.Dart ↦ d.fst) (fun _ _ h ↦ M.sameCycle_rot_iff.mp h)
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      intro h
      exact Quotient.sound (M.sameCycle_rot h)
    · intro v
      obtain ⟨w, hw⟩ := hnoiso v
      exact ⟨Quotient.mk _ ⟨(v, w), hw⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hbij)

lemma sameCycle_dartSymmPerm_iff {d₁ d₂ : G.Dart} :
    (paDartSymm G).SameCycle d₁ d₂ ↔ d₁.edge = d₂.edge := by
  rw [dart_edge_eq_iff]
  constructor
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, zpow_mul]
      have hsq : (paDartSymm G) ^ (2 : ℤ) = 1 := by
        rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, dartSymmPerm_mul_self]
      rw [hsq, one_zpow]; rfl
    · right
      rw [zpow_add, zpow_one, zpow_mul]
      have hsq : (paDartSymm G) ^ (2 : ℤ) = 1 := by
        rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, dartSymmPerm_mul_self]
      rw [hsq, one_zpow, one_mul]; exact (Dart.symm_symm d₁).symm
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩

lemma orbitCount_dartSymmPerm_eq_card_edgeSet (G : SimpleGraph V) :
    orbitCount (paDartSymm G) = Nat.card G.edgeSet := by
  rw [orbitCount_def]
  let f : Quotient (Equiv.Perm.SameCycle.setoid (paDartSymm G)) → G.edgeSet :=
    Quotient.lift (fun d : G.Dart ↦ ⟨d.edge, d.edge_mem⟩)
      (fun _ _ h ↦ Subtype.ext (sameCycle_dartSymmPerm_iff.mp h))
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      intro h
      exact Quotient.sound (sameCycle_dartSymmPerm_iff.mpr (congrArg Subtype.val h))
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      exact ⟨Quotient.mk _ ⟨(u, v), he⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hbij)

lemma two_mul_card_edgeSet_eq_card_dart (G : SimpleGraph V) :
    2 * Nat.card G.edgeSet = Nat.card G.Dart := by
  classical
  have hex : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    exact ⟨⟨(u, v), he⟩, rfl⟩
  let pick : G.edgeSet → G.Dart := fun e ↦ (hex e).choose
  have hpick : ∀ e : G.edgeSet, (pick e).edge = e.1 := fun e ↦ (hex e).choose_spec
  let φ : Bool × G.edgeSet → G.Dart := fun p ↦ if p.1 then pick p.2 else (pick p.2).symm
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨b₁, e₁⟩ ⟨b₂, e₂⟩ h
      have he : e₁ = e₂ := Subtype.ext <| by
        have h1 : (φ (b₁, e₁)).edge = e₁.1 := by cases b₁ <;> simp [φ, hpick]
        have h2 : (φ (b₂, e₂)).edge = e₂.1 := by cases b₂ <;> simp [φ, hpick]
        rw [← h1, h, h2]
      subst he
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; exact Dart.symm_ne (pick e₁) h
      · exfalso; exact Dart.symm_ne (pick e₁) h.symm
      · rfl
    · intro d
      let e : G.edgeSet := ⟨d.edge, d.edge_mem⟩
      have hde : d.edge = (pick e).edge := (hpick e).symm
      rcases (dart_edge_eq_iff d (pick e)).mp hde with h1 | h1
      · exact ⟨(true, e), by simp [φ, h1]⟩
      · exact ⟨(false, e), by simp [φ, h1]⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod,
    show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]

/-- A finite rotation map is **spherical** (genus 0 on every connected component) when it attains
equality in the combinatorial Euler bound `V + E + F = |D| + 2c`. -/
def IsSpherical (M : RotationMap G) : Prop :=
  orbitCount M.rot + orbitCount (paDartSymm G) + orbitCount M.facePerm =
    Nat.card G.Dart +
      2 * Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart))) G.Dart)

lemma isSpherical_iff_of_connected (M : RotationMap G) (hconn : G.Connected)
    [Nonempty G.Dart] :
    M.IsSpherical ↔
      orbitCount M.rot + orbitCount (paDartSymm G) + orbitCount M.facePerm =
        Nat.card G.Dart + 2 := by
  unfold IsSpherical
  rw [M.card_orbits_eq_one_of_connected hconn, mul_one]

lemma IsSpherical.reverse {M : RotationMap G} (hM : M.IsSpherical) :
    M.reverse.IsSpherical := by
  unfold IsSpherical at hM ⊢
  have hcl : Subgroup.closure ({M.reverse.rot, paDartSymm G} : Set (Equiv.Perm G.Dart)) =
      Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart)) := by
    apply le_antisymm <;> rw [Subgroup.closure_le] <;> rintro g (rfl | rfl)
    · exact inv_mem (Subgroup.subset_closure (by simp))
    · exact Subgroup.subset_closure (by simp)
    · rw [← inv_inv M.rot]; exact inv_mem (Subgroup.subset_closure (by simp))
    · exact Subgroup.subset_closure (by simp)
  have hf : orbitCount M.reverse.facePerm = orbitCount M.facePerm := by
    have hconj : M.reverse.facePerm = paDartSymm G * M.facePerm⁻¹ * (paDartSymm G)⁻¹ := by
      rw [paDartSymm_symm]; exact M.facePerm_reverse_eq_conj
    rw [hconj, orbitCount_conj, Equiv.Perm.orbitCount_inv]
  rw [hcl, reverse_rot, Equiv.Perm.orbitCount_inv, hf]
  exact hM

lemma IsSpherical.mapIso {M : RotationMap G} (hM : M.IsSpherical)
    (e : G ≃g H) : (M.mapIso e).IsSpherical := by
  unfold IsSpherical at hM ⊢
  let ed := isoDartEquiv e
  have hrot : orbitCount (M.mapIso e).rot = orbitCount M.rot := ed.orbitCount_permCongr M.rot
  have hsymm : orbitCount (paDartSymm H) = orbitCount (paDartSymm G) := by
    rw [← permCongr_dartSymmPerm e, ed.orbitCount_permCongr]
  have hface : orbitCount (M.mapIso e).facePerm = orbitCount M.facePerm := by
    rw [mapIso_facePerm, ed.orbitCount_permCongr]
  have hcard : Nat.card H.Dart = Nat.card G.Dart := (Nat.card_congr ed).symm
  let KG := Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart))
  let KH := Subgroup.closure ({(M.mapIso e).rot, paDartSymm H} : Set (Equiv.Perm H.Dart))
  have horb_map : ∀ (g : Equiv.Perm G.Dart), g ∈ KG → ed.permCongr g ∈ KH := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Subgroup.subset_closure (Or.inl rfl)
      · rw [permCongr_dartSymmPerm e]; exact Subgroup.subset_closure (by simp)
    | one =>
      have : ed.permCongr 1 = 1 := map_one ed.permCongrHom
      rw [this]; exact one_mem KH
    | mul x y _ _ ihx ihy =>
      have : ed.permCongr (x * y) = ed.permCongr x * ed.permCongr y := map_mul ed.permCongrHom x y
      rw [this]; exact mul_mem ihx ihy
    | inv x _ ihx =>
      have : ed.permCongr x⁻¹ = (ed.permCongr x)⁻¹ := map_inv ed.permCongrHom x
      rw [this]; exact inv_mem ihx
  have hsymm_cancel : ∀ σ : Equiv.Perm G.Dart, ed.symm.permCongr (ed.permCongr σ) = σ := by
    intro σ; ext d : 1; simp
  have horb_inv : ∀ (g : Equiv.Perm H.Dart), g ∈ KH → ed.symm.permCongr g ∈ KG := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · change ed.symm.permCongr (ed.permCongr M.rot) ∈ KG
        rw [hsymm_cancel]
        exact Subgroup.subset_closure (by simp)
      · rw [← permCongr_dartSymmPerm e, hsymm_cancel]
        exact Subgroup.subset_closure (by simp)
    | one =>
      have : ed.symm.permCongr 1 = 1 := map_one ed.symm.permCongrHom
      rw [this]; exact one_mem KG
    | mul x y _ _ ihx ihy =>
      have : ed.symm.permCongr (x * y) = ed.symm.permCongr x * ed.symm.permCongr y :=
        map_mul ed.symm.permCongrHom x y
      rw [this]; exact mul_mem ihx ihy
    | inv x _ ihx =>
      have : ed.symm.permCongr x⁻¹ = (ed.symm.permCongr x)⁻¹ := map_inv ed.symm.permCongrHom x
      rw [this]; exact inv_mem ihx
  have horb : Nat.card (MulAction.orbitRel.Quotient KH H.Dart) =
      Nat.card (MulAction.orbitRel.Quotient KG G.Dart) := by
    refine (Nat.card_congr (Quotient.congr (ra := MulAction.orbitRel KG G.Dart)
      (rb := MulAction.orbitRel KH H.Dart) ed fun d₁ d₂ ↦ ?_)).symm
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      refine ⟨⟨ed.permCongr g, horb_map g hg⟩, ?_⟩
      change ed (g (ed.symm (ed d₂))) = ed (g d₂)
      simp
    · rintro ⟨⟨g, hg⟩, hEq⟩
      refine ⟨⟨ed.symm.permCongr g, horb_inv g hg⟩, ?_⟩
      change ed.symm (g (ed d₂)) = d₁
      change g (ed d₂) = ed d₁ at hEq
      rw [hEq, ed.symm_apply_apply]
  rw [hrot, hsymm, hface, hcard, horb]
  exact hM

end RotationMap

end RotationMapBasic

section AlgebraicJordanCurve

variable {V : Type u} {G : SimpleGraph V}

/-- Every 3-vertex-connected graph is 2-vertex-connected. -/
lemma isVertexConnected_two_of_three (h3 : G.IsVertexConnected 3) : G.IsVertexConnected 2 := by
  rw [isVertexConnected_iff] at h3 ⊢
  exact ⟨le_trans (by decide) h3.1, fun s hs ↦ h3.2 (lt_trans hs (by decide))⟩

/-- Deleting a single vertex from a finite 2-connected graph leaves a connected subgraph. -/
lemma connected_induce_compl_singleton_of_twoConnected [Finite V]
    (h2 : G.IsVertexConnected 2) (v : V) :
    (G.induce ({v}ᶜ : Set V)).Connected := by
  have hiff := (isVertexConnected_iff (G := G) (k := 2)).mp h2
  have hlt : ({v} : Set V).encard < (2 : ℕ∞) := by
    rw [Set.encard_singleton]; decide
  have hpre := hiff.2 hlt
  have h3 : 3 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
  have hne : Nonempty ({v}ᶜ : Set V) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsub : Subsingleton V := ⟨fun a b ↦ by
      have ha : a = v := by
        by_contra hne'; exact h.false ⟨a, hne'⟩
      have hb : b = v := by
        by_contra hne'; exact h.false ⟨b, hne'⟩
      exact ha.trans hb.symm⟩
    have : Nat.card V ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  exact (connected_iff _).mpr ⟨hpre, hne⟩

/-- Deleting at most two vertices from a finite 3-connected graph leaves a connected subgraph. -/
lemma connected_induce_compl_pair_of_threeConnected [Finite V]
    (h3 : G.IsVertexConnected 3) (u v : V) :
    (G.induce ({u, v}ᶜ : Set V)).Connected := by
  cases nonempty_fintype V
  classical
  have h := ((isVertexConnected_three_iff_card G).mp h3).2 {u, v} Finset.card_le_two
  have hset : (({u, v} : Finset V) : Set V) = {u, v} := by ext x; simp
  rwa [hset] at h

private lemma exists_nat_pow_lt_minimalPeriod_of_sameCycle {α : Type*} [Finite α]
    {σ : Equiv.Perm α} {a b : α} (h : σ.SameCycle a b) :
    ∃ r < Function.minimalPeriod (σ : α → α) a, (σ ^ r) a = b := by
  obtain ⟨z, rfl⟩ := h
  have hper : a ∈ Function.periodicPts (σ : α → α) := σ.injective.mem_periodicPts a
  let m := Function.minimalPeriod (σ : α → α) a
  have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hm : (σ ^ m) a = a := by
    have hp : (σ^[m]) a = a := Function.isPeriodicPt_minimalPeriod (σ : α → α) a
    simpa [Equiv.Perm.coe_pow] using hp
  have hzm : ∀ q : ℤ, (σ ^ (q * (m : ℤ))) a = a := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_mul, one_mul, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hm, ih]
    | pred n ih =>
      rw [sub_mul, one_mul, sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast,
        Equiv.Perm.mul_apply]
      have hinv : (σ ^ m)⁻¹ a = a := by
        have := congrArg (fun x ↦ (σ ^ m)⁻¹ x) hm
        simpa using this.symm
      rw [hinv, ih]
  let r : ℕ := (z % (m : ℤ)).toNat
  have hrm : (r : ℤ) = z % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hmpos.ne'))
  have hrlt : r < m := by
    have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hmpos)
    omega
  refine ⟨r, hrlt, ?_⟩
  have hdiv : z = (z % (m : ℤ)) + (z / (m : ℤ)) * (m : ℤ) := by
    have h1 := Int.emod_add_mul_ediv z (m : ℤ)
    rw [mul_comm] at h1
    omega
  rw [← zpow_natCast, hrm]
  calc (σ ^ (z % (m : ℤ))) a
      = (σ ^ (z % (m : ℤ))) ((σ ^ ((z / (m : ℤ)) * (m : ℤ))) a) := by rw [hzm]
    _ = (σ ^ ((z % (m : ℤ)) + (z / (m : ℤ)) * (m : ℤ))) a := by
        rw [zpow_add, Equiv.Perm.mul_apply]
    _ = (σ ^ z) a := by rw [← hdiv]

namespace RotationMap

/-- **1-Vertex Split Lemma**: in a finite connected spherical rotation map, if two distinct darts at
the same vertex lie in the same face, splitting that vertex via `swap d₁ d₂` disconnects the ribbon
graph into at least two components. -/
lemma IsSpherical.two_le_card_orbits_swap_mul [Finite V] [DecidableEq V] {M : RotationMap G}
    (hconn : G.Connected) (hM : M.IsSpherical)
    {d₁ d₂ : G.Dart} (hne : d₁ ≠ d₂) (hfst : d₁.fst = d₂.fst)
    (hface : M.facePerm.SameCycle d₁ d₂) :
    2 ≤ Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure
        ({Equiv.swap d₁ d₂ * M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart))) G.Dart) := by
  let _ : Nonempty G.Dart := ⟨d₁⟩
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hS := (M.isSpherical_iff_of_connected hconn).mp hM
  let ρ' := Equiv.swap d₁ d₂ * M.rot
  let α := paDartSymm G
  have hrot' : orbitCount ρ' = orbitCount M.rot + 1 :=
    orbitCount_swap_mul_of_sameCycle hne (M.sameCycle_rot hfst)
  have hface' : orbitCount (α * ρ') = orbitCount M.facePerm + 1 := by
    rw [orbitCount_mul_comm, show ρ' * α = Equiv.swap d₁ d₂ * M.facePerm by
      simp [ρ', α, facePerm, mul_assoc]]
    exact orbitCount_swap_mul_of_sameCycle hne hface
  have hbound := ρ'.orbitCount_add_orbitCount_add_orbitCount_mul_le α
  rw [hrot', hface'] at hbound
  dsimp only [ρ', α] at hbound
  omega

/-- Helper: if a permutation `ρ'` agrees with `M.rot` on every dart whose base vertex lies in a
connected induced subgraph `G.induce S`, then all darts with base vertex in `S` lie in a single
orbit of `⟨ρ', α⟩`. -/
private lemma mem_orbit_of_agree_on_connected [Finite V] (M : RotationMap G)
    {ρ' : Equiv.Perm G.Dart} {S : Set V}
    (hSconn : (G.induce S).Connected)
    (hagree : ∀ d : G.Dart, d.fst ∈ S → ρ' d = M.rot d)
    {d₁ d₂ : G.Dart} (h₁ : d₁.fst ∈ S) (h₂ : d₂.fst ∈ S) :
    d₂ ∈ MulAction.orbit
      (Subgroup.closure ({ρ', paDartSymm G} : Set (Equiv.Perm G.Dart))) d₁ := by
  let K' := Subgroup.closure ({ρ', paDartSymm G} : Set (Equiv.Perm G.Dart))
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hpow_agree : ∀ (k : ℕ) (a : G.Dart), a.fst ∈ S → (ρ' ^ k) a = (M.rot ^ k) a := by
    intro k
    induction k with
    | zero => intro a _; rfl
    | succ k ih =>
      intro a ha
      rw [pow_succ', Equiv.Perm.mul_apply, ih a ha, pow_succ', Equiv.Perm.mul_apply]
      have hfst : ((M.rot ^ k) a).fst = a.fst := by
        simpa using M.fst_rot_zpow (k : ℤ) a
      exact hagree _ (hfst.symm ▸ ha)
  have hsame_fst : ∀ {a b : G.Dart}, a.fst ∈ S → a.fst = b.fst → b ∈ MulAction.orbit K' a := by
    intro a b ha hab
    obtain ⟨k, _, hk⟩ := exists_nat_pow_lt_minimalPeriod_of_sameCycle (M.sameCycle_rot hab)
    refine ⟨⟨ρ' ^ k, pow_mem (Subgroup.subset_closure (by simp)) k⟩, ?_⟩
    change (ρ' ^ k) a = b
    rw [hpow_agree k a ha, hk]
  obtain ⟨p⟩ := hSconn ⟨d₁.fst, h₁⟩ ⟨d₂.fst, h₂⟩
  suffices ∀ {u v : S} (q : (G.induce S).Walk u v) (a b : G.Dart),
      a.fst = u.1 → b.fst = v.1 → b ∈ MulAction.orbit K' a from this p d₁ d₂ rfl rfl
  intro u v q
  induction q with
  | @nil u =>
    intro a b ha hb
    exact hsame_fst (ha.symm ▸ u.2) (ha.trans hb.symm)
  | @cons u v w hadj q ih =>
    intro a b ha hb
    let duv : G.Dart := ⟨(u.1, v.1), hadj⟩
    have h1 : duv ∈ MulAction.orbit K' a := hsame_fst (ha.symm ▸ u.2) ha
    have h2 : duv.symm ∈ MulAction.orbit K' duv :=
      ⟨⟨paDartSymm G, Subgroup.subset_closure (by simp)⟩,
        by change paDartSymm G duv = duv.symm; rfl⟩
    have h3 : b ∈ MulAction.orbit K' duv.symm := ih duv.symm b rfl hb
    exact MulAction.mem_orbit_trans h3 (MulAction.mem_orbit_trans h2 h1)

/-- **2-Connected Spherical Face Simplicity**: in a finite 2-connected spherical rotation map,
every vertex appears at most once on each face (equivalently, distinct darts at the same vertex
lie on distinct faces). -/
theorem IsSpherical.not_sameCycle_facePerm_of_twoConnected [Finite V] {M : RotationMap G}
    (h2 : G.IsVertexConnected 2) (hM : M.IsSpherical)
    {d₁ d₂ : G.Dart} (hfst : d₁.fst = d₂.fst) (hface : M.facePerm.SameCycle d₁ d₂) :
    d₁ = d₂ := by
  classical
  by_contra hne
  have hconn : G.Connected := h2.connected (by decide)
  have h2le := hM.two_le_card_orbits_swap_mul hconn hne hfst hface
  let v := d₁.fst
  let S : Set V := ({v} : Set V)ᶜ
  have hSconn : (G.induce S).Connected := connected_induce_compl_singleton_of_twoConnected h2 v
  let ρ' := Equiv.swap d₁ d₂ * M.rot
  let K' := Subgroup.closure ({ρ', paDartSymm G} : Set (Equiv.Perm G.Dart))
  have hagree : ∀ d : G.Dart, d.fst ∈ S → ρ' d = M.rot d := by
    intro d hd
    have hne1 : M.rot d ≠ d₁ := fun h ↦ hd (by simp [v, ← M.fst_rot d, h])
    have hne2 : M.rot d ≠ d₂ := fun h ↦ hd (by simp [v, ← M.fst_rot d, h, ← hfst])
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hall : ∀ a b : G.Dart, b ∈ MulAction.orbit K' a := by
    have htoS : ∀ a : G.Dart, ∃ a' : G.Dart, a'.fst ∈ S ∧ a' ∈ MulAction.orbit K' a := by
      intro a
      by_cases ha : a.fst ∈ S
      · exact ⟨a, ha, MulAction.mem_orbit_self a⟩
      · have hveq : a.fst = v := by simpa [S] using ha
        refine ⟨a.symm, ?_, ⟨⟨paDartSymm G, Subgroup.subset_closure (by simp)⟩,
          by change paDartSymm G a = a.symm; rfl⟩⟩
        change a.snd ≠ v
        rw [← hveq]; exact a.snd_ne_fst
    intro a b
    obtain ⟨a', ha'S, ha'⟩ := htoS a
    obtain ⟨b', hb'S, hb'⟩ := htoS b
    have hab' := M.mem_orbit_of_agree_on_connected hSconn hagree ha'S hb'S
    exact MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.mp hb')
      (MulAction.mem_orbit_trans hab' ha')
  let _ : Subsingleton (MulAction.orbitRel.Quotient K' G.Dart) := ⟨fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun a b ↦ Quotient.sound (hall b a)⟩
  let _ : Nonempty (MulAction.orbitRel.Quotient K' G.Dart) := ⟨Quotient.mk _ d₁⟩
  have h1 : Nat.card (MulAction.orbitRel.Quotient K' G.Dart) = 1 := Nat.card_unique
  dsimp only [K', ρ'] at h1
  omega

/-- Every vertex in a 2-connected graph of order at least 3 has at least two distinct neighbors. -/
lemma exists_two_neighbors_of_twoConnected [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard : 3 ≤ Nat.card V) (v : V) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ := by
  have hconn : G.Connected := h2.connected (by decide)
  have hne_v : ∃ u, u ≠ v := by
    by_contra h
    push Not at h
    let _ : Subsingleton V := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    have : Nat.card V ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨u, huv⟩ := hne_v
  obtain ⟨p⟩ := hconn v u
  have hne1 : ∃ w₁, G.Adj v w₁ := by
    cases p with
    | nil => exact (huv rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨w₁, hw₁⟩ := hne1
  have hSconn : (G.induce ({w₁}ᶜ : Set V)).Connected :=
    connected_induce_compl_singleton_of_twoConnected h2 w₁
  have hne_vw : ∃ x, x ≠ v ∧ x ≠ w₁ := by
    by_contra h
    push Not at h
    have hle : Nat.card V ≤ 2 := by
      let f : Bool → V := fun b ↦ if b then v else w₁
      have hsurj : Function.Surjective f := fun x ↦ by
        by_cases hx : x = v
        · exact ⟨true, by simp [f, hx]⟩
        · exact ⟨false, by simp [f, h x hx]⟩
      simpa using Nat.card_le_card_of_surjective f hsurj
    omega
  obtain ⟨x, hxv, hxw₁⟩ := hne_vw
  obtain ⟨q⟩ := hSconn ⟨v, hw₁.ne⟩ ⟨x, hxw₁⟩
  cases q with
  | nil => exact (hxv rfl).elim
  | @cons _ y _ hadj _ =>
    exact ⟨w₁, y.1, Ne.symm y.2, hw₁, hadj⟩

/-- In a finite 2-connected spherical rotation map with at least 3 vertices, the two opposite
darts of any edge lie on distinct faces. -/
theorem IsSpherical.not_sameCycle_facePerm_symm_of_twoConnected [Finite V] {M : RotationMap G}
    (h2 : G.IsVertexConnected 2) (hcard : 3 ≤ Nat.card V) (hM : M.IsSpherical) (d : G.Dart) :
    ¬ M.facePerm.SameCycle d d.symm := by
  intro hsc
  have hstep : M.facePerm.SameCycle d (M.facePerm d) := ⟨1, by simp⟩
  have h1 : M.facePerm.SameCycle (M.facePerm d) d.symm := hstep.symm.trans hsc
  have hfst : (M.facePerm d).fst = d.symm.fst := M.fst_facePerm d
  have heq : M.facePerm d = d.symm := hM.not_sameCycle_facePerm_of_twoConnected h2 hfst h1
  have hrot_fix : M.rot d.symm = d.symm := by rw [← facePerm_apply]; exact heq
  obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := exists_two_neighbors_of_twoConnected h2 hcard d.snd
  have hne_d : ∃ d' : G.Dart, d'.fst = d.snd ∧ d' ≠ d.symm := by
    by_cases h : w₁ = d.fst
    · refine ⟨⟨(d.snd, w₂), hw₂⟩, rfl, fun hEq ↦ hne ?_⟩
      have := congrArg (·.snd) hEq
      exact h.trans this.symm
    · refine ⟨⟨(d.snd, w₁), hw₁⟩, rfl, fun hEq ↦ h ?_⟩
      exact congrArg (·.snd) hEq
  obtain ⟨d', hd'fst, hd'ne⟩ := hne_d
  obtain ⟨n, hn⟩ := M.sameCycle_rot (show d.symm.fst = d'.fst from hd'fst.symm)
  have hfix_zpow : ∀ z : ℤ, (M.rot ^ z) d.symm = d.symm := by
    intro z
    induction z using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hrot_fix, ih]
    | pred k ih =>
      have hinv : M.rot⁻¹ d.symm = d.symm := Equiv.Perm.inv_eq_iff_eq.mpr hrot_fix.symm
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
  rw [hfix_zpow n] at hn
  exact hd'ne hn.symm

/-- Walk obtained by taking `k` steps of `M.facePerm` starting from dart `d`. -/
def faceWalkAux (M : RotationMap G) :
    ∀ (k : ℕ) (d : G.Dart), G.Walk d.fst ((M.facePerm^[k]) d).fst
  | 0, _ => Walk.nil
  | k + 1, d =>
    Walk.cons d.adj
      ((faceWalkAux M k (M.facePerm d)).copy (M.fst_facePerm d)
        (by rw [Function.iterate_succ_apply]))

lemma faceWalkAux_length (M : RotationMap G) (k : ℕ) (d : G.Dart) :
    (M.faceWalkAux k d).length = k := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    change ((faceWalkAux M k (M.facePerm d)).copy _ _).length + 1 = k + 1
    rw [Walk.length_copy, ih]

lemma faceWalkAux_darts (M : RotationMap G) (k : ℕ) (d : G.Dart) :
    (M.faceWalkAux k d).darts = (List.range k).map (fun i ↦ (M.facePerm^[i]) d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    change d :: ((faceWalkAux M k (M.facePerm d)).copy _ _).darts = _
    rw [Walk.darts_copy, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

lemma faceWalkAux_support (M : RotationMap G) (k : ℕ) (d : G.Dart) :
    (M.faceWalkAux k d).support = (List.range (k + 1)).map (fun i ↦ ((M.facePerm^[i]) d).fst) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    change d.fst :: ((faceWalkAux M k (M.facePerm d)).copy _ _).support = _
    rw [Walk.support_copy, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-- The closed facial walk starting at dart `d` (on a finite graph). -/
noncomputable def faceCycle (M : RotationMap G) (d : G.Dart) :
    G.Walk d.fst d.fst :=
  (M.faceWalkAux (Function.minimalPeriod M.facePerm d) d).copy rfl
    (congrArg (·.fst) (Function.isPeriodicPt_minimalPeriod M.facePerm d))

lemma faceCycle_darts (M : RotationMap G) (d : G.Dart) :
    (M.faceCycle d).darts =
      (List.range (Function.minimalPeriod M.facePerm d)).map (fun i ↦ (M.facePerm^[i]) d) := by
  rw [faceCycle, Walk.darts_copy, faceWalkAux_darts]

lemma faceCycle_length (M : RotationMap G) (d : G.Dart) :
    (M.faceCycle d).length = Function.minimalPeriod M.facePerm d := by
  rw [faceCycle, Walk.length_copy, faceWalkAux_length]

lemma mem_faceCycle_darts_iff [Finite V] (M : RotationMap G) (d d' : G.Dart) :
    d' ∈ (M.faceCycle d).darts ↔ M.facePerm.SameCycle d d' := by
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  rw [faceCycle_darts, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨(i : ℤ), by simp [Equiv.Perm.coe_pow]⟩
  · intro hsc
    obtain ⟨r, hrlt, hr⟩ := exists_nat_pow_lt_minimalPeriod_of_sameCycle hsc
    refine ⟨r, List.mem_range.mpr hrlt, ?_⟩
    simpa [Equiv.Perm.coe_pow] using hr

lemma mem_faceCycle_edges_iff [Finite V] (M : RotationMap G) (d : G.Dart) (e : Sym2 V) :
    e ∈ (M.faceCycle d).edges ↔ M.edgeInFace (M.faceOf d) e := by
  simp only [Walk.edges, List.mem_map, mem_faceCycle_darts_iff, edgeInFace, faceOf_eq_iff]
  exact ⟨fun ⟨d', hd', he⟩ ↦ ⟨d', hd'.symm, he⟩, fun ⟨d', hd', he⟩ ↦ ⟨d', hd'.symm, he⟩⟩

lemma mem_faceCycle_support_iff [Finite V] (M : RotationMap G) (d : G.Dart) (v : V) :
    v ∈ (M.faceCycle d).support ↔ M.inFace (M.faceOf d) v := by
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  rw [faceCycle, Walk.support_copy, faceWalkAux_support, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨(M.facePerm^[i]) d, M.faceOf_facePerm_iterate i d, rfl⟩
  · rintro ⟨d', hd', rfl⟩
    have hmem : d' ∈ (M.faceCycle d).darts :=
      (M.mem_faceCycle_darts_iff d d').mpr ((M.faceOf_eq_iff.mp hd').symm)
    rw [faceCycle_darts, List.mem_map] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    exact ⟨i, List.mem_range.mpr (by have := List.mem_range.mp hi; omega), rfl⟩

/-- In a finite 2-connected spherical rotation map with at least 3 vertices, every facial walk is a
simple cycle (`Walk.IsCycle`). -/
theorem IsSpherical.isCycle_faceCycle [Finite V] {M : RotationMap G}
    (h2 : G.IsVertexConnected 2) (hcard : 3 ≤ Nat.card V) (hM : M.IsSpherical) (d : G.Dart) :
    (M.faceCycle d).IsCycle := by
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hper : d ∈ Function.periodicPts (M.facePerm : G.Dart → G.Dart) :=
    M.facePerm.injective.mem_periodicPts d
  let m := Function.minimalPeriod (M.facePerm : G.Dart → G.Dart) d
  have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hne_nil : M.faceCycle d ≠ Walk.nil := by
    intro h
    have := congrArg Walk.length h
    rw [faceCycle_length, Walk.length_nil] at this
    omega
  have hnodup_edges : (M.faceCycle d).edges.Nodup := by
    rw [Walk.edges, faceCycle_darts, List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hEq
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    dsimp only [Function.comp_apply] at hEq
    rcases (dart_edge_eq_iff _ _).mp hEq with h1 | h2eq
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hper' : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart) (j - i) d := by
          change (M.facePerm^[j - i]) d = d
          apply M.facePerm.injective.iterate i
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
          exact h1.symm
        exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega) hper'
      · have hper' : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart) (i - j) d := by
          change (M.facePerm^[i - j]) d = d
          apply M.facePerm.injective.iterate j
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
          exact h1
        exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega) hper'
    · exfalso
      have hsc1 : M.facePerm.SameCycle d ((M.facePerm^[i]) d) :=
        ⟨(i : ℤ), by simp [Equiv.Perm.coe_pow]⟩
      have hsc2 : M.facePerm.SameCycle d ((M.facePerm^[j]) d) :=
        ⟨(j : ℤ), by simp [Equiv.Perm.coe_pow]⟩
      rw [h2eq] at hsc1
      exact hM.not_sameCycle_facePerm_symm_of_twoConnected h2 hcard ((M.facePerm^[j]) d)
        (hsc2.symm.trans hsc1)
  have hnodup_tail : (M.faceCycle d).support.tail.Nodup := by
    rw [faceCycle, Walk.support_copy, faceWalkAux_support, List.range_succ_eq_map, List.map_cons,
      List.tail_cons, List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hEq
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    dsimp only [Function.comp_apply] at hEq
    have hsci : M.facePerm.SameCycle d ((M.facePerm^[i + 1]) d) :=
      ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
    have hscj : M.facePerm.SameCycle d ((M.facePerm^[j + 1]) d) :=
      ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
    have hsc : M.facePerm.SameCycle ((M.facePerm^[i + 1]) d) ((M.facePerm^[j + 1]) d) :=
      hsci.symm.trans hscj
    have hdEq : (M.facePerm^[i + 1]) d = (M.facePerm^[j + 1]) d :=
      hM.not_sameCycle_facePerm_of_twoConnected h2 hEq hsc
    have hdEq' : (M.facePerm^[i]) d = (M.facePerm^[j]) d := by
      have := congrArg (fun x ↦ M.facePerm⁻¹ x) hdEq
      simpa [Function.iterate_succ_apply'] using this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hper' : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart) (j - i) d := by
        change (M.facePerm^[j - i]) d = d
        apply M.facePerm.injective.iterate i
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
        exact hdEq'.symm
      exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega) hper'
    · have hper' : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart) (i - j) d := by
        change (M.facePerm^[i - j]) d = d
        apply M.facePerm.injective.iterate j
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
        exact hdEq'
      exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega) hper'
  exact ⟨⟨⟨hnodup_edges⟩, hne_nil⟩, hnodup_tail⟩

/-- **2-Vertex Split Theorem**: in a finite 3-connected spherical rotation map, if two distinct
faces share two distinct vertices `u ≠ v`, then `G.Adj u v` and the two darts of `s(u, v)` lie
one on each face. -/
theorem IsSpherical.two_vertex_split_of_threeConnected [Finite V] {M : RotationMap G}
    (h3 : G.IsVertexConnected 3) (hM : M.IsSpherical)
    {d₁ d₂ e₁ e₂ : G.Dart}
    (hu : d₁.fst = d₂.fst) (hv : e₁.fst = e₂.fst) (huv : d₁.fst ≠ e₁.fst)
    (hf12 : ¬ M.facePerm.SameCycle d₁ d₂)
    (hf1 : M.facePerm.SameCycle d₁ e₁) (hf2 : M.facePerm.SameCycle d₂ e₂) :
    ∃ hadj : G.Adj d₁.fst e₁.fst,
      (d₁ = ⟨(d₁.fst, e₁.fst), hadj⟩ ∧ e₂ = ⟨(e₁.fst, d₁.fst), hadj.symm⟩) ∨
      (d₂ = ⟨(d₁.fst, e₁.fst), hadj⟩ ∧ e₁ = ⟨(e₁.fst, d₁.fst), hadj.symm⟩) := by
  classical
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Nonempty G.Dart := ⟨d₁⟩
  have hconn : G.Connected := h3.connected (by decide)
  have hS := (M.isSpherical_iff_of_connected hconn).mp hM
  let u := d₁.fst
  let v := e₁.fst
  have hd_ne : d₁ ≠ d₂ := fun h ↦ hf12 (h ▸ Equiv.Perm.SameCycle.refl _ _)
  have he_ne : e₁ ≠ e₂ := fun h ↦ hf12 (hf1.trans (h ▸ hf2.symm))
  let α := paDartSymm G
  let ρ₁ := Equiv.swap d₁ d₂ * M.rot
  let φ₁ := Equiv.swap d₁ d₂ * M.facePerm
  have hrot1 : orbitCount ρ₁ = orbitCount M.rot + 1 :=
    orbitCount_swap_mul_of_sameCycle hd_ne (M.sameCycle_rot hu)
  have hface1 : orbitCount φ₁ + 1 = orbitCount M.facePerm :=
    orbitCount_swap_mul_add_one_of_not_sameCycle hf12
  have hφ1_d12 : (Equiv.swap d₁ d₂ * M.facePerm).SameCycle d₁ d₂ :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (M.facePerm.injective.mem_periodicPts d₂) hf12
  have hφ1_e12 : φ₁.SameCycle e₁ e₂ :=
    (Equiv.Perm.SameCycle.swap_mul_of_sameCycle hφ1_d12 hf1).symm.trans
      (hφ1_d12.trans (Equiv.Perm.SameCycle.swap_mul_of_sameCycle hφ1_d12 hf2))
  have hρ1_at_v : ∀ d : G.Dart, d.fst = v → ρ₁ d = M.rot d := by
    intro d hd
    have hne1 : M.rot d ≠ d₁ := fun h ↦ huv (by rw [← h, M.fst_rot]; exact hd)
    have hne2 : M.rot d ≠ d₂ := fun h ↦ huv (by rw [hu, ← h, M.fst_rot]; exact hd)
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hρ1_sc_e : ρ₁.SameCycle e₁ e₂ := by
    have hpow : ∀ (k : ℕ), (ρ₁ ^ k) e₁ = (M.rot ^ k) e₁ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        have hfst : ((M.rot ^ k) e₁).fst = v := by simpa using M.fst_rot_zpow (k : ℤ) e₁
        exact hρ1_at_v _ hfst
    obtain ⟨r, _, hr⟩ := exists_nat_pow_lt_minimalPeriod_of_sameCycle (M.sameCycle_rot hv)
    refine ⟨(r : ℤ), ?_⟩
    rw [zpow_natCast, hpow r, hr]
  let ρ₂ := Equiv.swap e₁ e₂ * ρ₁
  have hrot2 : orbitCount ρ₂ = orbitCount ρ₁ + 1 :=
    orbitCount_swap_mul_of_sameCycle he_ne hρ1_sc_e
  have hface2 : orbitCount (α * ρ₂) = orbitCount φ₁ + 1 := by
    rw [orbitCount_mul_comm, show ρ₂ * α = Equiv.swap e₁ e₂ * φ₁ by
      simp [ρ₂, φ₁, ρ₁, α, facePerm, mul_assoc]]
    exact orbitCount_swap_mul_of_sameCycle he_ne hφ1_e12
  let K₂ := Subgroup.closure ({ρ₂, α} : Set (Equiv.Perm G.Dart))
  have hbound := ρ₂.orbitCount_add_orbitCount_add_orbitCount_mul_le α
  rw [hrot2, hrot1, hface2, hface1] at hbound
  have h2le : 2 ≤ Nat.card (MulAction.orbitRel.Quotient K₂ G.Dart) := by
    dsimp only [K₂, α] at hbound ⊢; omega
  let S : Set V := ({u, v} : Set V)ᶜ
  have hSconn : (G.induce S).Connected := connected_induce_compl_pair_of_threeConnected h3 u v
  have hagree : ∀ d : G.Dart, d.fst ∈ S → ρ₂ d = M.rot d := by
    intro d hd
    have hnu : d.fst ≠ u := fun h ↦ hd (by simp [h])
    have hnv : d.fst ≠ v := fun h ↦ hd (by simp [h])
    have hm1 : M.rot d ≠ d₁ := fun h ↦ hnu (by rw [← M.fst_rot d, h])
    have hm2 : M.rot d ≠ d₂ := fun h ↦ hnu (by rw [← M.fst_rot d, h, ← hu])
    have hρ1d : ρ₁ d = M.rot d := Equiv.swap_apply_of_ne_of_ne hm1 hm2
    have hm3 : M.rot d ≠ e₁ := fun h ↦ hnv (by rw [← M.fst_rot d, h])
    have hm4 : M.rot d ≠ e₂ := fun h ↦ hnv (by rw [← M.fst_rot d, h, ← hv])
    change Equiv.swap e₁ e₂ (ρ₁ d) = M.rot d
    rw [hρ1d]
    exact Equiv.swap_apply_of_ne_of_ne hm3 hm4
  have hS_dart : ∃ a₀ : G.Dart, a₀.fst ∈ S := by
    obtain ⟨w, hw⟩ := hSconn.nonempty
    obtain ⟨p⟩ := hconn w u
    cases p with
    | nil => exact (hw (by simp)).elim
    | cons hadj _ => exact ⟨⟨(w, _), hadj⟩, hw⟩
  obtain ⟨a₀, ha₀S⟩ := hS_dart
  have hmem_a0 : ∀ d : G.Dart, d.fst ∈ S ∨ d.snd ∈ S → d ∈ MulAction.orbit K₂ a₀ := by
    rintro d (hf | hs)
    · exact M.mem_orbit_of_agree_on_connected hSconn hagree ha₀S hf
    · have h1 : d.symm ∈ MulAction.orbit K₂ a₀ :=
        M.mem_orbit_of_agree_on_connected hSconn hagree ha₀S hs
      exact MulAction.mem_orbit_trans
        ⟨⟨α, Subgroup.subset_closure (by simp)⟩, Dart.symm_symm d⟩ h1
  have hex_out : ∃ dstar : G.Dart, dstar ∉ MulAction.orbit K₂ a₀ := by
    by_contra h
    push Not at h
    let _ : Subsingleton (MulAction.orbitRel.Quotient K₂ G.Dart) := ⟨fun q₁ q₂ ↦
      Quotient.inductionOn₂ q₁ q₂ fun a b ↦
        Quotient.sound (MulAction.mem_orbit_trans (h a) (MulAction.mem_orbit_symm.mp (h b)))⟩
    let _ : Nonempty (MulAction.orbitRel.Quotient K₂ G.Dart) := ⟨Quotient.mk _ a₀⟩
    have h1 : Nat.card (MulAction.orbitRel.Quotient K₂ G.Dart) = 1 := Nat.card_unique
    omega
  obtain ⟨dstar, hdstar_out⟩ := hex_out
  have hdstar_uv : (dstar.fst = u ∧ dstar.snd = v) ∨ (dstar.fst = v ∧ dstar.snd = u) := by
    have hf : dstar.fst ∉ S := fun h ↦ hdstar_out (hmem_a0 dstar (Or.inl h))
    have hs : dstar.snd ∉ S := fun h ↦ hdstar_out (hmem_a0 dstar (Or.inr h))
    simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hf hs
    rcases hf with hf | hf <;> rcases hs with hs | hs
    · exact (dstar.fst_ne_snd (hf.trans hs.symm)).elim
    · exact Or.inl ⟨hf, hs⟩
    · exact Or.inr ⟨hf, hs⟩
    · exact (dstar.fst_ne_snd (hf.trans hs.symm)).elim
  have hadj : G.Adj u v := by
    rcases hdstar_uv with ⟨hf, hs⟩ | ⟨hf, hs⟩
    · rw [← hf, ← hs]; exact dstar.adj
    · rw [← hf, ← hs]; exact dstar.adj.symm
  let duv : G.Dart := ⟨(u, v), hadj⟩
  have hduv_out : duv ∉ MulAction.orbit K₂ a₀ := by
    rcases hdstar_uv with ⟨hf, hs⟩ | ⟨hf, hs⟩
    · have : dstar = duv := by ext <;> assumption
      rwa [← this]
    · have hEq : dstar.symm = duv := by ext <;> assumption
      intro hmem
      apply hdstar_out
      rw [← Dart.symm_symm dstar, hEq]
      exact MulAction.mem_orbit_trans
        ⟨⟨α, Subgroup.subset_closure (by simp)⟩, by change paDartSymm G duv = duv.symm; rfl⟩ hmem
  have hdvu_out : duv.symm ∉ MulAction.orbit K₂ a₀ := fun hmem ↦ hduv_out <|
    MulAction.mem_orbit_trans ⟨⟨α, Subgroup.subset_closure (by simp)⟩, Dart.symm_symm duv⟩ hmem
  have hρ2_fix : ∀ x : G.Dart, x = duv ∨ x = duv.symm → ρ₂ x = x := by
    intro x hx
    have hx_out : x ∉ MulAction.orbit K₂ a₀ := hx.elim (· ▸ hduv_out) (· ▸ hdvu_out)
    have hρx_out : ρ₂ x ∉ MulAction.orbit K₂ a₀ := fun hmem ↦ hx_out <|
      MulAction.mem_orbit_trans ⟨⟨ρ₂⁻¹, inv_mem (Subgroup.subset_closure (by simp))⟩,
        by simp⟩ hmem
    have hρx_fst : (ρ₂ x).fst = x.fst := by
      have h1 : (ρ₁ x).fst = x.fst := by
        change (Equiv.swap d₁ d₂ (M.rot x)).fst = x.fst
        by_cases h1a : M.rot x = d₁
        · rw [h1a, Equiv.swap_apply_left, ← hu, ← h1a, M.fst_rot]
        · by_cases h1b : M.rot x = d₂
          · rw [h1b, Equiv.swap_apply_right, hu, ← h1b, M.fst_rot]
          · rw [Equiv.swap_apply_of_ne_of_ne h1a h1b, M.fst_rot]
      change (Equiv.swap e₁ e₂ (ρ₁ x)).fst = x.fst
      by_cases h2a : ρ₁ x = e₁
      · rw [h2a, Equiv.swap_apply_left, ← hv, ← h2a, h1]
      · by_cases h2b : ρ₁ x = e₂
        · rw [h2b, Equiv.swap_apply_right, hv, ← h2b, h1]
        · rw [Equiv.swap_apply_of_ne_of_ne h2a h2b, h1]
    have hρx_snd : (ρ₂ x).snd ∉ S := fun h ↦ hρx_out (hmem_a0 (ρ₂ x) (Or.inr h))
    simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hρx_snd
    ext
    · exact hρx_fst
    · rcases hx with rfl | rfl
      · rcases hρx_snd with h | h
        · exfalso; exact (ρ₂ duv).fst_ne_snd (hρx_fst.trans h.symm)
        · exact h
      · rcases hρx_snd with h | h
        · exact h
        · exfalso; exact (ρ₂ duv.symm).fst_ne_snd (hρx_fst.trans h.symm)
  have hrot_no_fix : ∀ x : G.Dart, M.rot x ≠ x := by
    intro x hfix
    have h4 : 4 ≤ Nat.card V := h3.four_le_natCard_of_three
    have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
    obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := exists_two_neighbors_of_twoConnected h2 (by omega) x.fst
    have hne_x : ∃ x' : G.Dart, x'.fst = x.fst ∧ x' ≠ x := by
      by_cases h : w₁ = x.snd
      · refine ⟨⟨(x.fst, w₂), hw₂⟩, rfl, fun hEq ↦ hne ?_⟩
        exact h.trans (congrArg (·.snd) hEq).symm
      · refine ⟨⟨(x.fst, w₁), hw₁⟩, rfl, fun hEq ↦ h (congrArg (·.snd) hEq)⟩
    obtain ⟨x', hx'fst, hx'ne⟩ := hne_x
    obtain ⟨n, hn⟩ := M.sameCycle_rot hx'fst.symm
    have hfz : ∀ z : ℤ, (M.rot ^ z) x = x := by
      intro z
      induction z using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
      | pred k ih =>
        have hinv : M.rot⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
    rw [hfz n] at hn
    exact hx'ne hn.symm
  have hρ1_duv : Equiv.swap d₁ d₂ (M.rot duv) = duv := by
    have h := hρ2_fix duv (Or.inl rfl)
    have h1fst : (ρ₁ duv).fst = u := by
      change (Equiv.swap d₁ d₂ (M.rot duv)).fst = u
      by_cases ha : M.rot duv = d₁
      · rw [ha, Equiv.swap_apply_left, ← hu]
      · by_cases hb : M.rot duv = d₂
        · rw [hb, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb, M.fst_rot]
    have hne_e1 : ρ₁ duv ≠ e₁ := fun hEq ↦ huv (h1fst.symm.trans (congrArg (·.fst) hEq))
    have hne_e2 : ρ₁ duv ≠ e₂ := fun hEq ↦
      huv (h1fst.symm.trans ((congrArg (·.fst) hEq).trans hv.symm))
    change Equiv.swap e₁ e₂ (ρ₁ duv) = duv at h
    rw [Equiv.swap_apply_of_ne_of_ne hne_e1 hne_e2] at h
    exact h
  have hρ2_dvu : Equiv.swap e₁ e₂ (M.rot duv.symm) = duv.symm := by
    have h := hρ2_fix duv.symm (Or.inr rfl)
    change Equiv.swap e₁ e₂ (ρ₁ duv.symm) = duv.symm at h
    rw [hρ1_at_v duv.symm rfl] at h
    exact h
  have hduv_cases : (duv = d₁ ∧ M.rot duv = d₂) ∨ (duv = d₂ ∧ M.rot duv = d₁) := by
    by_cases ha : M.rot duv = d₁
    · rw [ha, Equiv.swap_apply_left] at hρ1_duv
      exact Or.inr ⟨hρ1_duv.symm, ha⟩
    · by_cases hb : M.rot duv = d₂
      · rw [hb, Equiv.swap_apply_right] at hρ1_duv
        exact Or.inl ⟨hρ1_duv.symm, hb⟩
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb] at hρ1_duv
        exact (hrot_no_fix duv hρ1_duv).elim
  have hdvu_cases : (duv.symm = e₁ ∧ M.rot duv.symm = e₂) ∨
      (duv.symm = e₂ ∧ M.rot duv.symm = e₁) := by
    by_cases ha : M.rot duv.symm = e₁
    · rw [ha, Equiv.swap_apply_left] at hρ2_dvu
      exact Or.inr ⟨hρ2_dvu.symm, ha⟩
    · by_cases hb : M.rot duv.symm = e₂
      · rw [hb, Equiv.swap_apply_right] at hρ2_dvu
        exact Or.inl ⟨hρ2_dvu.symm, hb⟩
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb] at hρ2_dvu
        exact (hrot_no_fix duv.symm hρ2_dvu).elim
  refine ⟨hadj, ?_⟩
  rcases hduv_cases with ⟨hduv1, hrot1_eq⟩ | ⟨hduv2, hrot2_eq⟩
  · left
    refine ⟨hduv1.symm, ?_⟩
    rcases hdvu_cases with ⟨hdvu1, _⟩ | ⟨hdvu2, _⟩
    · exfalso
      have hsc_dvu : M.facePerm.SameCycle duv.symm d₂ := by
        have hfp : M.facePerm duv.symm = d₂ := by
          rw [facePerm_apply, Dart.symm_symm, hrot1_eq]
        exact ⟨1, by simpa using hfp⟩
      rw [hdvu1] at hsc_dvu
      exact hf12 (hf1.trans hsc_dvu)
    · exact hdvu2.symm
  · right
    refine ⟨hduv2.symm, ?_⟩
    rcases hdvu_cases with ⟨hdvu1, _⟩ | ⟨hdvu2, _⟩
    · exact hdvu1.symm
    · exfalso
      have hsc_dvu : M.facePerm.SameCycle duv.symm d₁ := by
        have hfp : M.facePerm duv.symm = d₁ := by
          rw [facePerm_apply, Dart.symm_symm, hrot2_eq]
        exact ⟨1, by simpa using hfp⟩
      rw [hdvu2] at hsc_dvu
      exact hf12 (hsc_dvu.symm.trans hf2.symm)

/-- **Every face of a finite 3-connected spherical map is an induced (chordless) cycle**. -/
theorem IsSpherical.face_isInduced_of_threeConnected [Finite V] {M : RotationMap G}
    (h3 : G.IsVertexConnected 3) (hM : M.IsSpherical)
    {f : M.Face} {u v : V} (hu : M.inFace f u) (hv : M.inFace f v) (hadj : G.Adj u v) :
    M.edgeInFace f s(u, v) := by
  by_contra hnot
  obtain ⟨d₁, hd₁f, hd₁u⟩ := hu
  obtain ⟨e₁, he₁f, he₁v⟩ := hv
  let d₂ : G.Dart := ⟨(u, v), hadj⟩
  let e₂ : G.Dart := M.facePerm d₂
  have hf12 : ¬ M.facePerm.SameCycle d₁ d₂ := by
    intro hsc
    apply hnot
    refine ⟨d₂, ?_, rfl⟩
    rw [← hd₁f, faceOf_eq_iff]
    exact hsc.symm
  have hf1 : M.facePerm.SameCycle d₁ e₁ := M.faceOf_eq_iff.mp (hd₁f.trans he₁f.symm)
  have hf2 : M.facePerm.SameCycle d₂ e₂ := ⟨1, by simp [e₂]⟩
  have hsplit := hM.two_vertex_split_of_threeConnected h3 (hd₁u : d₁.fst = d₂.fst)
    (he₁v.trans (M.fst_facePerm d₂).symm) (by rw [hd₁u, he₁v]; exact hadj.ne) hf12 hf1 hf2
  obtain ⟨hadj', ⟨hd1eq, _⟩ | ⟨_, he1eq⟩⟩ := hsplit
  · apply hnot
    refine ⟨d₁, hd₁f, ?_⟩
    rw [hd1eq]; simp [hd₁u, he₁v]
  · apply hnot
    refine ⟨e₁, he₁f, ?_⟩
    rw [he1eq]; simp [hd₁u, he₁v, Sym2.eq_swap]

/-- In a finite 3-connected spherical map, two distinct faces share at most two vertices; if they
share two distinct vertices `u ≠ v`, then `s(u, v)` is their unique common edge and no third vertex
lies on both faces. -/
theorem IsSpherical.faces_inter_of_threeConnected [Finite V] {M : RotationMap G}
    (h3 : G.IsVertexConnected 3) (hM : M.IsSpherical)
    {f₁ f₂ : M.Face} (hfne : f₁ ≠ f₂) {u v : V} (huv : u ≠ v)
    (hu1 : M.inFace f₁ u) (hu2 : M.inFace f₂ u) (hv1 : M.inFace f₁ v) (hv2 : M.inFace f₂ v) :
    M.edgeInFace f₁ s(u, v) ∧ M.edgeInFace f₂ s(u, v) ∧
      ∀ w : V, M.inFace f₁ w → M.inFace f₂ w → w = u ∨ w = v := by
  have hedge_pair : ∀ {a b : V}, a ≠ b → M.inFace f₁ a → M.inFace f₂ a →
      M.inFace f₁ b → M.inFace f₂ b →
      M.edgeInFace f₁ s(a, b) ∧ M.edgeInFace f₂ s(a, b) := by
    intro a b hab ha1 ha2 hb1 hb2
    obtain ⟨d₁, hd₁f, hd₁a⟩ := ha1
    obtain ⟨d₂, hd₂f, hd₂a⟩ := ha2
    obtain ⟨e₁, he₁f, he₁b⟩ := hb1
    obtain ⟨e₂, he₂f, he₂b⟩ := hb2
    have hsc12 : ¬ M.facePerm.SameCycle d₁ d₂ := fun h ↦
      hfne (hd₁f.symm.trans ((M.faceOf_eq_iff.mpr h).trans hd₂f))
    have hsplit := hM.two_vertex_split_of_threeConnected h3
      (hd₁a.trans hd₂a.symm) (he₁b.trans he₂b.symm) (by rw [hd₁a, he₁b]; exact hab)
      hsc12 (M.faceOf_eq_iff.mp (hd₁f.trans he₁f.symm))
      (M.faceOf_eq_iff.mp (hd₂f.trans he₂f.symm))
    obtain ⟨hadj', ⟨hd1eq, he2eq⟩ | ⟨hd2eq, he1eq⟩⟩ := hsplit
    · refine ⟨⟨d₁, hd₁f, ?_⟩, ⟨e₂, he₂f, ?_⟩⟩
      · rw [hd1eq]; simp [hd₁a, he₁b]
      · rw [he2eq]; simp [hd₁a, he₁b, Sym2.eq_swap]
    · refine ⟨⟨e₁, he₁f, ?_⟩, ⟨d₂, hd₂f, ?_⟩⟩
      · rw [he1eq]; simp [hd₁a, he₁b, Sym2.eq_swap]
      · rw [hd2eq]; simp [hd₁a, he₁b]
  obtain ⟨he1, he2⟩ := hedge_pair huv hu1 hu2 hv1 hv2
  refine ⟨he1, he2, fun w hw1 hw2 ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hwu, hwv⟩ := hnot
  obtain ⟨h1uw, h2uw⟩ := hedge_pair hwu.symm hu1 hu2 hw1 hw2
  obtain ⟨h1vw, h2vw⟩ := hedge_pair hwv.symm hv1 hv2 hw1 hw2
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
  obtain ⟨a₁, ha₁f, ha₁e⟩ := he1
  obtain ⟨b₁, hb₁f, hb₁e⟩ := he2
  obtain ⟨a₂, ha₂f, ha₂e⟩ := h1uw
  obtain ⟨b₂, hb₂f, hb₂e⟩ := h2uw
  have huniq : ∀ {f : M.Face} {d d' : G.Dart}, M.faceOf d = f → M.faceOf d' = f →
      d.fst = d'.fst → d = d' := fun hd hd' hfst ↦
    hM.not_sameCycle_facePerm_of_twoConnected h2 hfst (M.faceOf_eq_iff.mp (hd.trans hd'.symm))
  have hab_opp : a₁ = b₁.symm := by
    rcases (dart_edge_eq_iff a₁ b₁).mp (ha₁e.trans hb₁e.symm) with hEq | hEq
    · exact (hfne (ha₁f.symm.trans ((congrArg M.faceOf hEq).trans hb₁f))).elim
    · exact hEq
  have hab2_opp : a₂ = b₂.symm := by
    rcases (dart_edge_eq_iff a₂ b₂).mp (ha₂e.trans hb₂e.symm) with hEq | hEq
    · exact (hfne (ha₂f.symm.trans ((congrArg M.faceOf hEq).trans hb₂f))).elim
    · exact hEq
  have hdeg2 : ∃ x y : G.Dart, x.fst = u ∧ y.fst = u ∧ M.rot x = y ∧ M.rot y = x := by
    rw [dart_edge_eq_mk'_iff'] at ha₁e ha₂e
    rcases ha₁e with ⟨ha1u, ha1v⟩ | ⟨ha1v, ha1u⟩ <;> rcases ha₂e with ⟨ha2u, ha2w⟩ | ⟨ha2w, ha2u⟩
    · exfalso
      have := huniq ha₁f ha₂f (ha1u.trans ha2u.symm)
      exact hwv (ha2w.symm.trans ((congrArg (·.snd) this).symm.trans ha1v))
    · have h1 : M.rot a₂.symm = a₁ := huniq ((M.faceOf_facePerm a₂).trans ha₂f) ha₁f
        ((M.fst_facePerm a₂).trans (ha2u.trans ha1u.symm))
      have hb1f' : M.faceOf a₁.symm = f₂ := by rw [hab_opp, Dart.symm_symm]; exact hb₁f
      have hb2f' : M.faceOf a₂.symm = f₂ := by rw [hab2_opp, Dart.symm_symm]; exact hb₂f
      have h2eq : M.rot a₁ = a₂.symm := by
        have := huniq ((M.faceOf_facePerm a₁.symm).trans hb1f') hb2f'
          ((M.fst_facePerm a₁.symm).trans (ha1u.trans ha2u.symm))
        simpa [facePerm] using this
      exact ⟨a₁, a₂.symm, ha1u, ha2u, h2eq, h1⟩
    · have h1 : M.rot a₁.symm = a₂ := huniq ((M.faceOf_facePerm a₁).trans ha₁f) ha₂f
        ((M.fst_facePerm a₁).trans (ha1u.trans ha2u.symm))
      have hb1f' : M.faceOf a₁.symm = f₂ := by rw [hab_opp, Dart.symm_symm]; exact hb₁f
      have hb2f' : M.faceOf a₂.symm = f₂ := by rw [hab2_opp, Dart.symm_symm]; exact hb₂f
      have h2eq : M.rot a₂ = a₁.symm := by
        have := huniq ((M.faceOf_facePerm a₂.symm).trans hb2f') hb1f'
          ((M.fst_facePerm a₂.symm).trans (ha2u.trans ha1u.symm))
        simpa [facePerm] using this
      exact ⟨a₁.symm, a₂, ha1u, ha2u, h1, h2eq⟩
    · exfalso
      have hfp : M.facePerm a₁ = M.facePerm a₂ :=
        huniq ((M.faceOf_facePerm a₁).trans ha₁f) ((M.faceOf_facePerm a₂).trans ha₂f)
          ((M.fst_facePerm a₁).trans (ha1u.trans (ha2u.symm.trans (M.fst_facePerm a₂).symm)))
      have := M.facePerm.injective hfp
      exact hwv (ha2w.symm.trans ((congrArg (·.fst) this).symm.trans ha1v))
  obtain ⟨x, y, hxu, hyu, hxy, hyx⟩ := hdeg2
  have horb_xy : ∀ z : ℤ, (M.rot ^ z) x = x ∨ (M.rot ^ z) x = y := by
    intro z
    induction z using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [show ((k : ℤ) + 1) = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr hxy
      · exact Or.inl hyx
    | pred k ih =>
      rw [show (-(k : ℤ) - 1) = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr (Equiv.Perm.inv_eq_iff_eq.mpr hyx.symm)
      · exact Or.inl (Equiv.Perm.inv_eq_iff_eq.mpr hxy.symm)
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg3 : 3 ≤ G.degree u := h3.three_le_degree_of_three u
  have hsub : G.neighborFinset u ⊆ {x.snd, y.snd} := by
    intro t ht
    have hadj_t : G.Adj u t := (mem_neighborFinset G u t).mp ht
    let dt : G.Dart := ⟨(u, t), hadj_t⟩
    obtain ⟨z, hz⟩ := M.sameCycle_rot (show x.fst = dt.fst from hxu)
    rcases horb_xy z with h | h
    · rw [h] at hz; simp only [Finset.mem_insert, Finset.mem_singleton]
      left; exact (congrArg (·.snd) hz).symm
    · rw [h] at hz; simp only [Finset.mem_insert, Finset.mem_singleton]
      right; exact (congrArg (·.snd) hz).symm
  have hcard_le : (G.neighborFinset u).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  rw [← G.card_neighborFinset_eq_degree] at hdeg3
  omega

end RotationMap

end AlgebraicJordanCurve

end SimpleGraph
