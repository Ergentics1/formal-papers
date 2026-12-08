module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarEmbed

/-!
# Pendant-Edge and Face-Chord Insertion on Finite Planar Maps

This module implements explicit genus-0 planar map surgery for adding a single edge to a finite
planar map:

* `PaperLib.PlanarClosedWalk.addEdgeGraph`: adds the edge `s(u, v)` to `M`.
* `SimpleGraph.addPendantRot` and `SimpleGraph.addPendantRot_isPlanarMap`: attaches a pendant edge
  to an isolated vertex `v` inside a chosen face corner immediately after `d_in`, preserving
  `RotationScheme.IsPlanarMap` with exact `rot` and `facePerm` formulas.
* `SimpleGraph.addFaceChordRot` and `SimpleGraph.addFaceChordRot_isPlanarMap`: inserts a chord
  connecting two distinct corners on the same face of `(M, R)`, preserving
  `RotationScheme.IsPlanarMap` with exact `rot` and `facePerm` formulas.
-/

@[expose] public section

namespace PaperLib.PlanarClosedWalk

/-- Graph obtained from `M` by adding the single edge `s(u, v)`. -/
def addEdgeGraph {U : Type*} (M : SimpleGraph U) (u v : U) : SimpleGraph U :=
  M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

end PaperLib.PlanarClosedWalk

namespace SimpleGraph

open PaperLib.PlanarClosedWalk (addEdgeGraph)

section EdgeInsertion

variable {U : Type*}

@[simp] lemma addEdgeGraph_adj_iff (M : SimpleGraph U) {u v : U} (hne : u ≠ v) (a b : U) :
    (addEdgeGraph M u v).Adj a b ↔ M.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp only [addEdgeGraph, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩

lemma addEdgeGraph_deleteEdges (M : SimpleGraph U) {u v : U} (hne : u ≠ v)
    (hnadj : ¬ M.Adj u v) :
    (addEdgeGraph M u v).deleteEdges {s(u, v)} = M := by
  ext a b
  simp only [deleteEdges_adj, addEdgeGraph_adj_iff M hne, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨h | h | h, hnot⟩
    · exact h
    · exact (hnot (Or.inl h)).elim
    · exact (hnot (Or.inr h)).elim
  · intro hab
    refine ⟨Or.inl hab, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnadj hab
    · exact hnadj hab.symm

/-- Embed a dart of `M` into `addEdgeGraph M u v`. -/
def addEdgeDartLift {M : SimpleGraph U} {u v : U} (hne : u ≠ v) (d : M.Dart) :
    (addEdgeGraph M u v).Dart :=
  ⟨d.toProd, (addEdgeGraph_adj_iff M hne d.fst d.snd).mpr (Or.inl d.adj)⟩

@[simp] lemma addEdgeDartLift_fst {M : SimpleGraph U} {u v : U} (hne : u ≠ v) (d : M.Dart) :
    (addEdgeDartLift hne d).fst = d.fst := rfl

@[simp] lemma addEdgeDartLift_snd {M : SimpleGraph U} {u v : U} (hne : u ≠ v) (d : M.Dart) :
    (addEdgeDartLift hne d).snd = d.snd := rfl

@[simp] lemma addEdgeDartLift_symm {M : SimpleGraph U} {u v : U} (hne : u ≠ v) (d : M.Dart) :
    (addEdgeDartLift hne d).symm = addEdgeDartLift hne d.symm := rfl

lemma addEdgeDartLift_injective {M : SimpleGraph U} {u v : U} (hne : u ≠ v) :
    Function.Injective (addEdgeDartLift (M := M) hne) := fun _ _ h ↦
  Dart.ext _ _ (congrArg (fun z : (addEdgeGraph M u v).Dart ↦ z.toProd) h)

/-- The newly inserted dart `u → v` in `addEdgeGraph M u v`. -/
def addEdgeNewDart (M : SimpleGraph U) {u v : U} (hne : u ≠ v) : (addEdgeGraph M u v).Dart :=
  ⟨(u, v), (addEdgeGraph_adj_iff M hne u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

@[simp] lemma addEdgeNewDart_fst (M : SimpleGraph U) {u v : U} (hne : u ≠ v) :
    (addEdgeNewDart M hne).fst = u := rfl

@[simp] lemma addEdgeNewDart_snd (M : SimpleGraph U) {u v : U} (hne : u ≠ v) :
    (addEdgeNewDart M hne).snd = v := rfl

/-- Partition of `(addEdgeGraph M u v).Dart` into lifted old darts plus the two new darts. -/
noncomputable def addEdgeDartSplit {M : SimpleGraph U} {u v : U} (hne : u ≠ v)
    (hnadj : ¬ M.Adj u v) : (addEdgeGraph M u v).Dart ≃ M.Dart ⊕ Bool := by
  classical
  refine
    { toFun := fun d ↦
        if h : M.Adj d.fst d.snd then .inl ⟨d.toProd, h⟩
        else if d.fst = u ∧ d.snd = v then .inr true else .inr false
      invFun := fun
        | .inl d => addEdgeDartLift hne d
        | .inr true => addEdgeNewDart M hne
        | .inr false => (addEdgeNewDart M hne).symm
      left_inv := fun d ↦ by
        rcases (addEdgeGraph_adj_iff M hne d.fst d.snd).mp d.adj with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h, ↓reduceDIte]; exact Dart.ext _ _ rfl
        · simp only [h1, h2, hnadj, ↓reduceDIte, and_self, ↓reduceIte]
          exact Dart.ext _ _ (Prod.ext h1.symm h2.symm)
        · have hnot : ¬ M.Adj d.fst d.snd := by rw [h1, h2]; exact fun hm ↦ hnadj hm.symm
          have hne1 : ¬ (d.fst = u ∧ d.snd = v) := fun ⟨hu, _⟩ ↦ hne (hu.symm.trans h1)
          simp only [hnot, ↓reduceDIte, hne1, ↓reduceIte]
          exact Dart.ext _ _ (Prod.ext h1.symm h2.symm)
      right_inv := by
        rintro (d | b)
        · simp [addEdgeDartLift, d.adj]
        · cases b
          · have hnot : ¬ M.Adj v u := fun h ↦ hnadj h.symm
            simp [addEdgeNewDart, hnot, hne.symm]
          · simp [addEdgeNewDart, hnadj] }

/-- Splicing a new element `()` into a single cycle of `f : Equiv.Perm α` right after `a`
(so `a ↦ () ↦ f a`). -/
def spliceOnePerm {α : Type*} [DecidableEq α] (f : Equiv.Perm α) (a : α) :
    Equiv.Perm (α ⊕ Unit) where
  toFun
    | .inl y => if y = a then .inr () else .inl (f y)
    | .inr () => .inl (f a)
  invFun
    | .inl y => if y = f a then .inr () else .inl (f.symm y)
    | .inr () => .inl a
  left_inv := by
    rintro (y | ⟨⟩)
    · by_cases h : y = a
      · subst h; simp
      · have hne : f y ≠ f a := fun heq ↦ h (f.injective heq)
        simp [h, hne]
    · simp
  right_inv := by
    rintro (y | ⟨⟩)
    · by_cases h : y = f a
      · subst h; simp
      · have hne : f.symm y ≠ a := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
        simp [h, hne]
    · simp

lemma spliceOnePerm_sameCycle {α : Type*} [DecidableEq α] (f : Equiv.Perm α) (a : α) :
    (∀ x y : α, f.SameCycle x y → (spliceOnePerm f a).SameCycle (.inl x) (.inl y)) ∧
    (spliceOnePerm f a).SameCycle (.inl a) (.inr ()) := by
  let g := spliceOnePerm f a
  have hstep : ∀ x : α, g.SameCycle (.inl x) (.inl (f x)) := fun x ↦ by
    by_cases h : x = a
    · subst x
      refine ⟨2, ?_⟩
      change g (g (.inl a)) = .inl (f a)
      simp [g, spliceOnePerm]
    · refine ⟨1, ?_⟩
      change g (.inl x) = .inl (f x)
      simp [g, spliceOnePerm, h]
  have hpow : ∀ (x : α) (k : ℤ), g.SameCycle (.inl x) (.inl ((f ^ k) x)) := fun x k ↦ by
    induction k using Int.induction_on with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ih.trans (hstep _)
    | pred n ih =>
      have hinv : g.SameCycle (.inl ((f ^ (-((n : ℤ) + 1))) x))
          (.inl ((f ^ (-(n : ℤ))) x)) := by
        have h1 := hstep ((f ^ (-((n : ℤ) + 1))) x)
        have h2 : f ((f ^ (-((n : ℤ) + 1))) x) = (f ^ (-(n : ℤ))) x := by
          change (f ^ (1 : ℤ) * f ^ (-((n : ℤ) + 1))) x = (f ^ (-(n : ℤ))) x
          rw [← zpow_add]; congr 2; omega
        rwa [h2] at h1
      have hsub : -(n : ℤ) - 1 = -((n : ℤ) + 1) := by omega
      rw [hsub]
      exact ih.trans hinv.symm
  exact ⟨fun x y ⟨k, hk⟩ ↦ hk ▸ hpow x k,
    ⟨1, by change g (.inl a) = .inr (); simp [g, spliceOnePerm]⟩⟩

/-- Insert a pendant edge `(u, v)` to an isolated vertex `v` into `(M, R)` right after dart
`d_in.symm` at `u = d_in.snd` (i.e. inside the face corner immediately after `d_in`). -/
noncomputable def addPendantRot {M : SimpleGraph U} (R : M.RotationScheme)
    {u v : U} (hne : u ≠ v) (hv_iso : ∀ w : U, ¬ M.Adj v w)
    (d_in : M.Dart) (hdin : d_in.snd = u) : (addEdgeGraph M u v).RotationScheme := by
  classical
  have hnadj : ¬ M.Adj u v := fun h ↦ hv_iso u h.symm
  let sp := addEdgeDartSplit hne hnadj
  let a_u : M.Dart := d_in.symm
  let p_u : Equiv.Perm (M.Dart ⊕ Unit) := spliceOnePerm R.rot a_u
  let e_b : M.Dart ⊕ Bool ≃ (M.Dart ⊕ Unit) ⊕ Unit :=
    { toFun := fun
        | .inl d => .inl (.inl d)
        | .inr true => .inl (.inr ())
        | .inr false => .inr ()
      invFun := fun
        | .inl (.inl d) => .inl d
        | .inl (.inr ()) => .inr true
        | .inr () => .inr false
      left_inv := by rintro (d | (_ | _)) <;> rfl
      right_inv := by rintro ((d | ⟨⟩) | ⟨⟩) <;> rfl }
  let e := sp.trans e_b
  let p : Equiv.Perm ((M.Dart ⊕ Unit) ⊕ Unit) := Equiv.sumCongr p_u 1
  refine ⟨e.symm.permCongr p, fun d ↦ ?_, fun {x y} hfst ↦ ?_⟩
  · rcases hd : sp d with d0 | b
    · have hd_eq : d = addEdgeDartLift hne d0 := by
        have := congrArg sp.symm hd; rw [sp.symm_apply_apply] at this; exact this
      subst hd_eq
      change (e.symm (p (e (addEdgeDartLift hne d0)))).fst = d0.fst
      have he : e (addEdgeDartLift hne d0) = .inl (.inl d0) := by
        simp [e, e_b, sp, addEdgeDartSplit, addEdgeDartLift, d0.adj]
      rw [he]
      by_cases hda : d0 = a_u
      · rw [hda]
        simp only [p, Equiv.sumCongr_apply, Sum.map_inl, p_u, spliceOnePerm, ↓reduceIte,
          Equiv.coe_fn_mk]
        change u = d_in.snd
        exact hdin.symm
      · simp only [p, Equiv.sumCongr_apply, Sum.map_inl, p_u, spliceOnePerm, hda, ↓reduceIte,
          Equiv.coe_fn_mk]
        change (addEdgeDartLift hne (R.rot d0)).fst = d0.fst
        exact R.fst_rot d0
    · cases b
      · have hd_eq : d = (addEdgeNewDart M hne).symm := by
          have := congrArg sp.symm hd; rw [sp.symm_apply_apply] at this; exact this
        subst hd_eq
        have he : e (addEdgeNewDart M hne).symm = .inr () := by
          have hnot : ¬ M.Adj v u := fun h ↦ hnadj h.symm
          simp [e, e_b, sp, addEdgeDartSplit, addEdgeNewDart, hnot, hne.symm]
        change (e.symm (p (e (addEdgeNewDart M hne).symm))).fst = v
        rw [he]
        simp [p, e, e_b, sp, addEdgeDartSplit, addEdgeNewDart]
      · have hd_eq : d = addEdgeNewDart M hne := by
          have := congrArg sp.symm hd; rw [sp.symm_apply_apply] at this; exact this
        subst hd_eq
        have he : e (addEdgeNewDart M hne) = .inl (.inr ()) := by
          simp [e, e_b, sp, addEdgeDartSplit, addEdgeNewDart, hnadj]
        change (e.symm (p (e (addEdgeNewDart M hne)))).fst = u
        rw [he]
        simp only [p, Equiv.sumCongr_apply, Sum.map_inl, p_u, spliceOnePerm, Equiv.coe_fn_mk]
        change (R.rot a_u).fst = u
        rw [R.fst_rot]; exact hdin
  · have hsc_p : p.SameCycle (e x) (e y) := by
      have hs := spliceOnePerm_sameCycle R.rot a_u
      have lift_inl : ∀ z₁ z₂ : M.Dart ⊕ Unit, p_u.SameCycle z₁ z₂ →
          p.SameCycle (.inl z₁) (.inl z₂) := fun z₁ z₂ ⟨k, hk⟩ ↦ by
        refine ⟨k, ?_⟩
        have hpow : ∀ m : ℤ, (p ^ m) (.inl z₁) = .inl ((p_u ^ m) z₁) := fun m ↦ by
          induction m using Int.induction_on with
          | zero => rfl
          | succ n ih =>
            rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, zpow_add, zpow_one,
              Equiv.Perm.mul_apply]; rfl
          | pred n ih =>
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih,
              zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl
        rw [hpow, hk]
      have hxfst : ∀ z : (addEdgeGraph M u v).Dart,
          (e z = .inr () → z.fst = v) ∧
          (e z = .inl (.inr ()) → z.fst = u) ∧
          (∀ d0 : M.Dart, e z = .inl (.inl d0) → z.fst = d0.fst) := fun z ↦ by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun d0 h ↦ ?_⟩
        · have hz := congrArg e.symm h
          rw [e.symm_apply_apply] at hz
          rw [hz]; rfl
        · have hz := congrArg e.symm h
          rw [e.symm_apply_apply] at hz
          rw [hz]; rfl
        · have hz := congrArg e.symm h
          rw [e.symm_apply_apply] at hz
          rw [hz]; rfl
      rcases hx : e x with (dx | ⟨⟩) | ⟨⟩ <;> rcases hy : e y with (dy | ⟨⟩) | ⟨⟩
      · exact lift_inl _ _ (hs.1 dx dy (R.sameCycle_of_fst_eq
          (((hxfst x).2.2 dx hx).symm.trans (hfst.trans ((hxfst y).2.2 dy hy)))))
      · have hfx : dx.fst = a_u.fst :=
          ((hxfst x).2.2 dx hx).symm.trans (hfst.trans (((hxfst y).2.1 hy).trans hdin.symm))
        exact lift_inl _ _ ((hs.1 dx a_u (R.sameCycle_of_fst_eq hfx)).trans hs.2)
      · exact (hv_iso dx.snd (((hxfst x).2.2 dx hx).symm.trans
          (hfst.trans ((hxfst y).1 hy)) ▸ dx.adj)).elim
      · have hfy : dy.fst = a_u.fst :=
          ((hxfst y).2.2 dy hy).symm.trans (hfst.symm.trans (((hxfst x).2.1 hx).trans hdin.symm))
        exact lift_inl _ _ (hs.2.symm.trans (hs.1 a_u dy (R.sameCycle_of_fst_eq hfy.symm)))
      · exact Equiv.Perm.SameCycle.rfl
      · exact (hne (((hxfst x).2.1 hx).symm.trans (hfst.trans ((hxfst y).1 hy)))).elim
      · exact (hv_iso dy.snd (((hxfst y).2.2 dy hy).symm.trans
          (hfst.symm.trans ((hxfst x).1 hx)) ▸ dy.adj)).elim
      · exact (hne.symm (((hxfst x).1 hx).symm.trans (hfst.trans ((hxfst y).2.1 hy)))).elim
      · exact Equiv.Perm.SameCycle.rfl
    obtain ⟨k, hk⟩ := hsc_p
    refine ⟨k, ?_⟩
    have hpow : (e.symm.permCongr p) ^ k = e.symm.permCongr (p ^ k) :=
      (map_zpow (Equiv.permCongrHom e.symm) p k).symm
    rw [hpow, Equiv.permCongr_apply, Equiv.symm_symm, hk, e.symm_apply_apply]

lemma addPendantRot_rot_new {M : SimpleGraph U} (R : M.RotationScheme)
    {u v : U} (hne : u ≠ v) (hv_iso : ∀ w : U, ¬ M.Adj v w)
    (d_in : M.Dart) (hdin : d_in.snd = u) :
    (addPendantRot R hne hv_iso d_in hdin).rot (addEdgeNewDart M hne) =
      addEdgeDartLift hne (R.rot d_in.symm) := by
  classical
  have hnadj : ¬ M.Adj u v := fun h ↦ hv_iso u h.symm
  unfold addPendantRot
  simp [Equiv.permCongr_apply, addEdgeDartSplit, addEdgeNewDart, hnadj, spliceOnePerm]

lemma addPendantRot_rot_new_symm {M : SimpleGraph U} (R : M.RotationScheme)
    {u v : U} (hne : u ≠ v) (hv_iso : ∀ w : U, ¬ M.Adj v w)
    (d_in : M.Dart) (hdin : d_in.snd = u) :
    (addPendantRot R hne hv_iso d_in hdin).rot (addEdgeNewDart M hne).symm =
      (addEdgeNewDart M hne).symm := by
  classical
  have hnadj : ¬ M.Adj u v := fun h ↦ hv_iso u h.symm
  have hnot : ¬ M.Adj v u := fun h ↦ hnadj h.symm
  unfold addPendantRot
  simp [Equiv.permCongr_apply, addEdgeDartSplit, addEdgeNewDart, hnot, hne.symm]

lemma addPendantRot_rot_old_eq {M : SimpleGraph U} (R : M.RotationScheme)
    {u v : U} (hne : u ≠ v) (hv_iso : ∀ w : U, ¬ M.Adj v w)
    (d_in : M.Dart) (hdin : d_in.snd = u) :
    (addPendantRot R hne hv_iso d_in hdin).rot (addEdgeDartLift hne d_in.symm) =
      addEdgeNewDart M hne := by
  classical
  unfold addPendantRot
  have hs : (⟨d_in.swap, d_in.adj.symm⟩ : M.Dart) = d_in.symm := rfl
  simp [Equiv.permCongr_apply, addEdgeDartSplit, addEdgeDartLift, d_in.adj.symm, spliceOnePerm, hs]

lemma addPendantRot_rot_old_ne {M : SimpleGraph U} (R : M.RotationScheme)
    {u v : U} (hne : u ≠ v) (hv_iso : ∀ w : U, ¬ M.Adj v w)
    (d_in : M.Dart) (hdin : d_in.snd = u) {d : M.Dart} (hd : d ≠ d_in.symm) :
    (addPendantRot R hne hv_iso d_in hdin).rot (addEdgeDartLift hne d) =
      addEdgeDartLift hne (R.rot d) := by
  classical
  unfold addPendantRot
  simp [Equiv.permCongr_apply, addEdgeDartSplit, addEdgeDartLift, d.adj, spliceOnePerm, hd]

lemma addPendantRot_facePerm_in {M : SimpleGraph U} (R : M.RotationScheme)
    {u v : U} (hne : u ≠ v) (hv_iso : ∀ w : U, ¬ M.Adj v w)
    (d_in : M.Dart) (hdin : d_in.snd = u) :
    (addPendantRot R hne hv_iso d_in hdin).facePerm (addEdgeDartLift hne d_in) =
      addEdgeNewDart M hne := by
  rw [RotationScheme.facePerm_apply, addEdgeDartLift_symm]
  exact addPendantRot_rot_old_eq R hne hv_iso d_in hdin

lemma addPendantRot_facePerm_new {M : SimpleGraph U} (R : M.RotationScheme)
    {u v : U} (hne : u ≠ v) (hv_iso : ∀ w : U, ¬ M.Adj v w)
    (d_in : M.Dart) (hdin : d_in.snd = u) :
    (addPendantRot R hne hv_iso d_in hdin).facePerm (addEdgeNewDart M hne) =
      (addEdgeNewDart M hne).symm := by
  rw [RotationScheme.facePerm_apply]
  exact addPendantRot_rot_new_symm R hne hv_iso d_in hdin

lemma addPendantRot_facePerm_new_symm {M : SimpleGraph U} (R : M.RotationScheme)
    {u v : U} (hne : u ≠ v) (hv_iso : ∀ w : U, ¬ M.Adj v w)
    (d_in : M.Dart) (hdin : d_in.snd = u) :
    (addPendantRot R hne hv_iso d_in hdin).facePerm (addEdgeNewDart M hne).symm =
      addEdgeDartLift hne (R.facePerm d_in) := by
  rw [RotationScheme.facePerm_apply, Dart.symm_symm]
  exact addPendantRot_rot_new R hne hv_iso d_in hdin

lemma addPendantRot_facePerm_old_ne {M : SimpleGraph U} (R : M.RotationScheme)
    {u v : U} (hne : u ≠ v) (hv_iso : ∀ w : U, ¬ M.Adj v w)
    (d_in : M.Dart) (hdin : d_in.snd = u) {d : M.Dart} (hd : d ≠ d_in) :
    (addPendantRot R hne hv_iso d_in hdin).facePerm (addEdgeDartLift hne d) =
      addEdgeDartLift hne (R.facePerm d) := by
  rw [RotationScheme.facePerm_apply, addEdgeDartLift_symm]
  have hne' : d.symm ≠ d_in.symm := fun h ↦
    hd (by rw [← Dart.symm_symm d, ← Dart.symm_symm d_in, h])
  exact addPendantRot_rot_old_ne R hne hv_iso d_in hdin hne'

/-- Inserting a pendant edge into a finite genus-0 planar map yields a genus-0 planar map. -/
theorem addPendantRot_isPlanarMap [Finite U] {M : SimpleGraph U} {R : M.RotationScheme}
    (hP : R.IsPlanarMap) {u v : U} (hne : u ≠ v) (hv_iso : ∀ w : U, ¬ M.Adj v w)
    (d_in : M.Dart) (hdin : d_in.snd = u) :
    (addPendantRot R hne hv_iso d_in hdin).IsPlanarMap := by
  classical
  have hnadj : ¬ M.Adj u v := fun h ↦ hv_iso u h.symm
  let R' := addPendantRot R hne hv_iso d_in hdin
  let d₁ := addEdgeNewDart M hne
  have hEq : (addEdgeGraph M u v).deleteEdges {d₁.edge} = M :=
    addEdgeGraph_deleteEdges M hne hnadj
  let iso := isoOfEq hEq
  have hbr : ¬ ((addEdgeGraph M u v).deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd := by
    rintro ⟨w⟩
    have hreach : M.Reachable v u := ⟨(w.map iso.toHom).reverse⟩
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact hne.symm rfl
    | cons hvu _ => exact hv_iso _ hvu
  refine isPlanarMap_of_deleteEdgeDart_bridge d₁ ?_ hbr
  have hrot_eq : iso.mapRotationScheme (R'.deleteEdgeDart d₁) = R := by
    apply RotationScheme.ext
    refine Equiv.ext fun d ↦ ?_
    have hmap := Iso.mapRotationScheme_rot_apply iso (R'.deleteEdgeDart d₁) (iso.symm.dartEquiv d)
    have hsymm : iso.dartEquiv (iso.symm.dartEquiv d) = d := by apply Dart.ext; rfl
    rw [hsymm] at hmap
    have hfp := congrArg (fun f ↦ f (iso.symm.dartEquiv d).symm)
      (R'.facePerm_deleteEdgeDart_eq d₁).2.2.2
    rw [RotationScheme.facePerm_apply, Dart.symm_symm] at hfp
    have hrot_prod : ((R'.deleteEdgeDart d₁).rot (iso.symm.dartEquiv d)).toProd =
        (Equiv.swap d₁.symm (R'.rot d₁.symm)
          (Equiv.swap d₁ (R'.rot d₁) (R'.rot (addEdgeDartLift hne d)))).toProd := by
      have hp := congrArg
        (fun z : ((addEdgeGraph M u v).deleteEdges {d₁.edge}).Dart ↦ z.toProd) hfp
      rw [hp]
      change (Equiv.swap d₁.symm (R'.rot d₁.symm)
        (Equiv.swap d₁ (R'.rot d₁) (R'.facePerm (addEdgeDartLift hne d).symm))).toProd = _
      rw [RotationScheme.facePerm_apply, Dart.symm_symm]
    rw [hmap]
    apply Dart.ext
    change ((R'.deleteEdgeDart d₁).rot (iso.symm.dartEquiv d)).toProd = (R.rot d).toProd
    rw [hrot_prod]
    have hsymm_fix : R'.rot d₁.symm = d₁.symm := addPendantRot_rot_new_symm R hne hv_iso d_in hdin
    rw [hsymm_fix, Equiv.swap_self, Equiv.refl_apply]
    have hnew : R'.rot d₁ = addEdgeDartLift hne (R.rot d_in.symm) :=
      addPendantRot_rot_new R hne hv_iso d_in hdin
    rw [hnew]
    by_cases hda : d = d_in.symm
    · subst hda
      rw [addPendantRot_rot_old_eq R hne hv_iso d_in hdin, Equiv.swap_apply_left]; rfl
    · rw [addPendantRot_rot_old_ne R hne hv_iso d_in hdin hda]
      have h1 : addEdgeDartLift hne (R.rot d) ≠ d₁ := fun h ↦ by
        have hadj := (R.rot d).adj
        have h1' : (R.rot d).fst = u :=
          congrArg (fun z : (addEdgeGraph M u v).Dart ↦ z.fst) h
        have h2' : (R.rot d).snd = v :=
          congrArg (fun z : (addEdgeGraph M u v).Dart ↦ z.snd) h
        exact hnadj (h1' ▸ h2' ▸ hadj)
      have h2 : addEdgeDartLift hne (R.rot d) ≠ addEdgeDartLift hne (R.rot d_in.symm) := fun h ↦
        hda (R.rot.injective (addEdgeDartLift_injective hne h))
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; rfl
  exact (iso.isPlanarMap_mapRotationScheme).mp (hrot_eq.symm ▸ hP)

/-- Splicing two new elements `true, false` into `f : Equiv.Perm α` right after distinct
`a₁, a₂`. -/
def spliceTwoPerm {α : Type*} [DecidableEq α] (f : Equiv.Perm α) {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    Equiv.Perm (α ⊕ Bool) where
  toFun
    | .inl y => if y = a₁ then .inr true else if y = a₂ then .inr false else .inl (f y)
    | .inr true => .inl (f a₁)
    | .inr false => .inl (f a₂)
  invFun
    | .inl y => if y = f a₁ then .inr true else if y = f a₂ then .inr false else .inl (f.symm y)
    | .inr true => .inl a₁
    | .inr false => .inl a₂
  left_inv := by
    have hne' : f a₁ ≠ f a₂ := fun h ↦ hne (f.injective h)
    rintro (y | (_ | _))
    · by_cases h1 : y = a₁
      · subst h1; simp
      · by_cases h2 : y = a₂
        · subst h2; simp [hne.symm]
        · have hf1 : f y ≠ f a₁ := fun h ↦ h1 (f.injective h)
          have hf2 : f y ≠ f a₂ := fun h ↦ h2 (f.injective h)
          simp [h1, h2, hf1, hf2]
    · simp [hne'.symm]
    · simp
  right_inv := by
    have hne' : f a₁ ≠ f a₂ := fun h ↦ hne (f.injective h)
    rintro (y | (_ | _))
    · by_cases h1 : y = f a₁
      · subst h1; simp
      · by_cases h2 : y = f a₂
        · subst h2; simp [hne'.symm]
        · have hf1 : f.symm y ≠ a₁ := fun h ↦ h1 (by rw [← h, Equiv.apply_symm_apply])
          have hf2 : f.symm y ≠ a₂ := fun h ↦ h2 (by rw [← h, Equiv.apply_symm_apply])
          simp [h1, h2, hf1, hf2]
    · simp [hne.symm]
    · simp

lemma spliceTwoPerm_sameCycle {α : Type*} [DecidableEq α] (f : Equiv.Perm α) {a₁ a₂ : α}
    (hne : a₁ ≠ a₂) :
    (∀ x y : α, f.SameCycle x y → (spliceTwoPerm f hne).SameCycle (.inl x) (.inl y)) ∧
    (spliceTwoPerm f hne).SameCycle (.inl a₁) (.inr true) ∧
    (spliceTwoPerm f hne).SameCycle (.inl a₂) (.inr false) := by
  let g := spliceTwoPerm f hne
  have hstep : ∀ x : α, g.SameCycle (.inl x) (.inl (f x)) := fun x ↦ by
    by_cases h1 : x = a₁
    · subst x; refine ⟨2, ?_⟩; change g (g (.inl a₁)) = .inl (f a₁); simp [g, spliceTwoPerm]
    · by_cases h2 : x = a₂
      · subst x; refine ⟨2, ?_⟩
        change g (g (.inl a₂)) = .inl (f a₂); simp [g, spliceTwoPerm, hne.symm]
      · refine ⟨1, ?_⟩; change g (.inl x) = .inl (f x); simp [g, spliceTwoPerm, h1, h2]
  have hpow : ∀ (x : α) (k : ℤ), g.SameCycle (.inl x) (.inl ((f ^ k) x)) := fun x k ↦ by
    induction k using Int.induction_on with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ih.trans (hstep _)
    | pred n ih =>
      have hinv : g.SameCycle (.inl ((f ^ (-((n : ℤ) + 1))) x))
          (.inl ((f ^ (-(n : ℤ))) x)) := by
        have h1 := hstep ((f ^ (-((n : ℤ) + 1))) x)
        have h2 : f ((f ^ (-((n : ℤ) + 1))) x) = (f ^ (-(n : ℤ))) x := by
          change (f ^ (1 : ℤ) * f ^ (-((n : ℤ) + 1))) x = (f ^ (-(n : ℤ))) x
          rw [← zpow_add]; congr 2; omega
        rwa [h2] at h1
      have hsub : -(n : ℤ) - 1 = -((n : ℤ) + 1) := by omega
      rw [hsub]
      exact ih.trans hinv.symm
  exact ⟨fun x y ⟨k, hk⟩ ↦ hk ▸ hpow x k,
    ⟨1, by change g (.inl a₁) = .inr true; simp [g, spliceTwoPerm]⟩,
    ⟨1, by change g (.inl a₂) = .inr false; simp [g, spliceTwoPerm, hne.symm]⟩⟩

/-- Insert a chord edge `(d₁.snd, d₂.snd)` into `(M, R)` connecting the face corners right after
`d₁` (at `d₁.snd`) and right after `d₂` (at `d₂.snd`). -/
noncomputable def addFaceChordRot {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd) :
    (addEdgeGraph M d₁.snd d₂.snd).RotationScheme := by
  classical
  let sp := addEdgeDartSplit hne hnadj
  have ha_ne : d₁.symm ≠ d₂.symm := fun h ↦ hne (congrArg (fun z : M.Dart ↦ z.fst) h)
  let p := spliceTwoPerm R.rot ha_ne
  refine ⟨sp.symm.permCongr p, fun d ↦ ?_, fun {x y} hfst ↦ ?_⟩
  · rcases hd : sp d with d0 | b
    · have hd_eq : d = addEdgeDartLift hne d0 := by
        have := congrArg sp.symm hd; rw [sp.symm_apply_apply] at this; exact this
      subst hd_eq
      have hsp : sp (addEdgeDartLift hne d0) = .inl d0 := by
        simp [sp, addEdgeDartSplit, addEdgeDartLift, d0.adj]
      change (sp.symm (p (sp (addEdgeDartLift hne d0)))).fst = d0.fst
      rw [hsp]
      by_cases h1 : d0 = d₁.symm
      · subst h1; simp [p, spliceTwoPerm, sp, addEdgeDartSplit]
      · by_cases h2 : d0 = d₂.symm
        · subst h2; simp [p, spliceTwoPerm, ha_ne.symm, sp, addEdgeDartSplit]
        · simp only [p, spliceTwoPerm, h1, h2, ↓reduceIte, Equiv.coe_fn_mk]
          exact R.fst_rot d0
    · cases b
      · have hd_eq : d = (addEdgeNewDart M hne).symm := by
          have := congrArg sp.symm hd; rw [sp.symm_apply_apply] at this; exact this
        subst hd_eq
        have hnot : ¬ M.Adj d₂.snd d₁.snd := fun h ↦ hnadj h.symm
        have hsp : sp (addEdgeNewDart M hne).symm = .inr false := by
          simp [sp, addEdgeDartSplit, addEdgeNewDart, hnot, hne.symm]
        change (sp.symm (p (sp (addEdgeNewDart M hne).symm))).fst = d₂.snd
        rw [hsp]
        simp only [p, spliceTwoPerm, Equiv.coe_fn_mk]
        change (R.rot d₂.symm).fst = d₂.snd
        exact R.fst_rot d₂.symm
      · have hd_eq : d = addEdgeNewDart M hne := by
          have := congrArg sp.symm hd; rw [sp.symm_apply_apply] at this; exact this
        subst hd_eq
        have hsp : sp (addEdgeNewDart M hne) = .inr true := by
          simp [sp, addEdgeDartSplit, addEdgeNewDart, hnadj]
        change (sp.symm (p (sp (addEdgeNewDart M hne)))).fst = d₁.snd
        rw [hsp]
        simp only [p, spliceTwoPerm, Equiv.coe_fn_mk]
        change (R.rot d₁.symm).fst = d₁.snd
        exact R.fst_rot d₁.symm
  · have hsc_p : p.SameCycle (sp x) (sp y) := by
      have hs := spliceTwoPerm_sameCycle R.rot ha_ne
      have hxfst : ∀ z : (addEdgeGraph M d₁.snd d₂.snd).Dart,
          (sp z = .inr true → z.fst = d₁.snd) ∧
          (sp z = .inr false → z.fst = d₂.snd) ∧
          (∀ d0 : M.Dart, sp z = .inl d0 → z.fst = d0.fst) := fun z ↦ by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun d0 h ↦ ?_⟩
        · have hz := congrArg sp.symm h; rw [sp.symm_apply_apply] at hz; rw [hz]; rfl
        · have hz := congrArg sp.symm h; rw [sp.symm_apply_apply] at hz; rw [hz]; rfl
        · have hz := congrArg sp.symm h; rw [sp.symm_apply_apply] at hz; rw [hz]; rfl
      rcases hx : sp x with dx | (_ | _) <;> rcases hy : sp y with dy | (_ | _)
      · exact hs.1 dx dy (R.sameCycle_of_fst_eq
          (((hxfst x).2.2 dx hx).symm.trans (hfst.trans ((hxfst y).2.2 dy hy))))
      · exact (hs.1 dx d₂.symm (R.sameCycle_of_fst_eq
          (((hxfst x).2.2 dx hx).symm.trans (hfst.trans ((hxfst y).2.1 hy))))).trans hs.2.2
      · exact (hs.1 dx d₁.symm (R.sameCycle_of_fst_eq
          (((hxfst x).2.2 dx hx).symm.trans (hfst.trans ((hxfst y).1 hy))))).trans hs.2.1
      · exact hs.2.2.symm.trans (hs.1 d₂.symm dy (R.sameCycle_of_fst_eq
          (((hxfst x).2.1 hx).symm.trans (hfst.trans ((hxfst y).2.2 dy hy)))))
      · exact Equiv.Perm.SameCycle.rfl
      · exact (hne.symm (((hxfst x).2.1 hx).symm.trans (hfst.trans ((hxfst y).1 hy)))).elim
      · exact hs.2.1.symm.trans (hs.1 d₁.symm dy (R.sameCycle_of_fst_eq
          (((hxfst x).1 hx).symm.trans (hfst.trans ((hxfst y).2.2 dy hy)))))
      · exact (hne (((hxfst x).1 hx).symm.trans (hfst.trans ((hxfst y).2.1 hy)))).elim
      · exact Equiv.Perm.SameCycle.rfl
    obtain ⟨k, hk⟩ := hsc_p
    refine ⟨k, ?_⟩
    have hpow : (sp.symm.permCongr p) ^ k = sp.symm.permCongr (p ^ k) :=
      (map_zpow (Equiv.permCongrHom sp.symm) p k).symm
    rw [hpow, Equiv.permCongr_apply, Equiv.symm_symm, hk, sp.symm_apply_apply]

lemma addFaceChordRot_rot_new {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd) :
    (addFaceChordRot R d₁ d₂ hne hnadj).rot (addEdgeNewDart M hne) =
      addEdgeDartLift hne (R.rot d₁.symm) := by
  classical
  unfold addFaceChordRot
  simp [Equiv.permCongr_apply, addEdgeDartSplit, addEdgeNewDart, hnadj, spliceTwoPerm]

lemma addFaceChordRot_rot_new_symm {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd) :
    (addFaceChordRot R d₁ d₂ hne hnadj).rot (addEdgeNewDart M hne).symm =
      addEdgeDartLift hne (R.rot d₂.symm) := by
  classical
  have hnot : ¬ M.Adj d₂.snd d₁.snd := fun h ↦ hnadj h.symm
  unfold addFaceChordRot
  simp [Equiv.permCongr_apply, addEdgeDartSplit, addEdgeNewDart, hnot, hne.symm, spliceTwoPerm]

lemma addFaceChordRot_rot_old_d1 {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd) :
    (addFaceChordRot R d₁ d₂ hne hnadj).rot (addEdgeDartLift hne d₁.symm) =
      addEdgeNewDart M hne := by
  classical
  unfold addFaceChordRot
  have hs : (⟨d₁.swap, d₁.adj.symm⟩ : M.Dart) = d₁.symm := rfl
  simp [Equiv.permCongr_apply, addEdgeDartSplit, addEdgeDartLift, d₁.adj.symm, spliceTwoPerm, hs]

lemma addFaceChordRot_rot_old_d2 {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd) :
    (addFaceChordRot R d₁ d₂ hne hnadj).rot (addEdgeDartLift hne d₂.symm) =
      (addEdgeNewDart M hne).symm := by
  classical
  have hne' : d₂.symm ≠ d₁.symm := fun h ↦ hne (congrArg (fun z : M.Dart ↦ z.fst) h).symm
  have hs : (⟨d₂.swap, d₂.adj.symm⟩ : M.Dart) = d₂.symm := rfl
  unfold addFaceChordRot
  simp [Equiv.permCongr_apply, addEdgeDartSplit, addEdgeDartLift, d₂.adj.symm, spliceTwoPerm,
    hs, hne']

lemma addFaceChordRot_rot_old_ne {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd)
    {d : M.Dart} (h1 : d ≠ d₁.symm) (h2 : d ≠ d₂.symm) :
    (addFaceChordRot R d₁ d₂ hne hnadj).rot (addEdgeDartLift hne d) =
      addEdgeDartLift hne (R.rot d) := by
  classical
  unfold addFaceChordRot
  simp [Equiv.permCongr_apply, addEdgeDartSplit, addEdgeDartLift, d.adj, spliceTwoPerm, h1, h2]

lemma addFaceChordRot_facePerm_d1 {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd) :
    (addFaceChordRot R d₁ d₂ hne hnadj).facePerm (addEdgeDartLift hne d₁) =
      addEdgeNewDart M hne := by
  rw [RotationScheme.facePerm_apply, addEdgeDartLift_symm]
  exact addFaceChordRot_rot_old_d1 R d₁ d₂ hne hnadj

lemma addFaceChordRot_facePerm_new {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd) :
    (addFaceChordRot R d₁ d₂ hne hnadj).facePerm (addEdgeNewDart M hne) =
      addEdgeDartLift hne (R.facePerm d₂) := by
  rw [RotationScheme.facePerm_apply]
  exact addFaceChordRot_rot_new_symm R d₁ d₂ hne hnadj

lemma addFaceChordRot_facePerm_d2 {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd) :
    (addFaceChordRot R d₁ d₂ hne hnadj).facePerm (addEdgeDartLift hne d₂) =
      (addEdgeNewDart M hne).symm := by
  rw [RotationScheme.facePerm_apply, addEdgeDartLift_symm]
  exact addFaceChordRot_rot_old_d2 R d₁ d₂ hne hnadj

lemma addFaceChordRot_facePerm_new_symm {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd) :
    (addFaceChordRot R d₁ d₂ hne hnadj).facePerm (addEdgeNewDart M hne).symm =
      addEdgeDartLift hne (R.facePerm d₁) := by
  rw [RotationScheme.facePerm_apply, Dart.symm_symm]
  exact addFaceChordRot_rot_new R d₁ d₂ hne hnadj

lemma addFaceChordRot_facePerm_old_ne {M : SimpleGraph U} (R : M.RotationScheme)
    (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd) (hnadj : ¬ M.Adj d₁.snd d₂.snd)
    {d : M.Dart} (h1 : d ≠ d₁) (h2 : d ≠ d₂) :
    (addFaceChordRot R d₁ d₂ hne hnadj).facePerm (addEdgeDartLift hne d) =
      addEdgeDartLift hne (R.facePerm d) := by
  rw [RotationScheme.facePerm_apply, addEdgeDartLift_symm]
  have h1' : d.symm ≠ d₁.symm := fun h ↦
    h1 (by rw [← Dart.symm_symm d, ← Dart.symm_symm d₁, h])
  have h2' : d.symm ≠ d₂.symm := fun h ↦
    h2 (by rw [← Dart.symm_symm d, ← Dart.symm_symm d₂, h])
  exact addFaceChordRot_rot_old_ne R d₁ d₂ hne hnadj h1' h2'

/-- Inserting a chord between two corners on the same face of a finite planar map yields a finite
genus-0 planar map. -/
theorem addFaceChordRot_isPlanarMap [Finite U] {M : SimpleGraph U} {R : M.RotationScheme}
    (hP : R.IsPlanarMap) (d₁ d₂ : M.Dart) (hne : d₁.snd ≠ d₂.snd)
    (hnadj : ¬ M.Adj d₁.snd d₂.snd) (hcyc : R.facePerm.SameCycle d₁ d₂) :
    (addFaceChordRot R d₁ d₂ hne hnadj).IsPlanarMap := by
  classical
  have _ : Finite M.Dart :=
    Finite.of_injective (fun d : M.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)
  have _ : Finite (addEdgeGraph M d₁.snd d₂.snd).Dart :=
    Finite.of_injective (fun d : (addEdgeGraph M d₁.snd d₂.snd).Dart ↦ d.toProd)
      (fun _ _ h ↦ Dart.ext _ _ h)
  let R' := addFaceChordRot R d₁ d₂ hne hnadj
  let dnew := addEdgeNewDart M hne
  have hEq : (addEdgeGraph M d₁.snd d₂.snd).deleteEdges {dnew.edge} = M :=
    addEdgeGraph_deleteEdges M hne hnadj
  let iso := isoOfEq hEq
  have hreachM : M.Reachable d₁.snd d₂.snd := by
    obtain ⟨k, hk⟩ := hcyc.exists_nat_pow_eq
    have hstep : ∀ n : ℕ, M.Reachable d₁.snd ((R.facePerm ^ n) d₁).snd := fun n ↦ by
      induction n with
      | zero => exact .refl _
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hf : (R.facePerm ((R.facePerm ^ n) d₁)).fst = ((R.facePerm ^ n) d₁).snd :=
          R.fst_facePerm _
        exact ih.trans (hf ▸ (R.facePerm ((R.facePerm ^ n) d₁)).adj.reachable)
    exact hk ▸ hstep k
  have hreach : ((addEdgeGraph M d₁.snd d₂.snd).deleteEdges {dnew.edge}).Reachable
      dnew.fst dnew.snd := by
    obtain ⟨w⟩ := hreachM
    exact ⟨w.map iso.symm.toHom⟩
  have hnot_sc : ¬ R'.facePerm.SameCycle dnew dnew.symm := by
    have hdne : d₂ ≠ d₁ := fun h ↦ hne (congrArg (fun z : M.Dart ↦ z.snd) h).symm
    have hex : ∃ n : ℕ, 0 < n ∧ (R.facePerm ^ n) d₂ = d₁ := by
      obtain ⟨n, hn⟩ := hcyc.symm.exists_nat_pow_eq
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact (hdne hn).elim
      · exact ⟨n, hpos, hn⟩
    let n := Nat.find hex
    have hn_pos : 0 < n := (Nat.find_spec hex).1
    have hn_eq : (R.facePerm ^ n) d₂ = d₁ := (Nat.find_spec hex).2
    have hn_min : ∀ k : ℕ, 0 < k → k < n →
        (R.facePerm ^ k) d₂ ≠ d₁ ∧ (R.facePerm ^ k) d₂ ≠ d₂ := by
      intro k hk0 hkn
      refine ⟨fun h ↦ Nat.find_min hex hkn ⟨hk0, h⟩, fun h ↦ ?_⟩
      have hlt : n - k < n := by omega
      have hpos' : 0 < n - k := by omega
      have heq' : (R.facePerm ^ (n - k)) d₂ = d₁ := by
        rw [← h, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hkn), hn_eq]
      exact Nat.find_min hex hlt ⟨hpos', heq'⟩
    have hpow_le : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        (R'.facePerm ^ k) dnew = addEdgeDartLift hne ((R.facePerm ^ k) d₂) := by
      intro k hk1 hkn
      induction k with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [pow_one, pow_one]
          exact addFaceChordRot_facePerm_new R d₁ d₂ hne hnadj
        · rw [pow_succ', Equiv.Perm.mul_apply, ih hjpos (by omega)]
          have hj := hn_min j hjpos (by omega)
          rw [addFaceChordRot_facePerm_old_ne R d₁ d₂ hne hnadj hj.1 hj.2,
            ← Equiv.Perm.mul_apply, ← pow_succ']
    have hper : (R'.facePerm ^ (n + 1)) dnew = dnew := by
      rw [pow_succ', Equiv.Perm.mul_apply, hpow_le n hn_pos le_rfl, hn_eq]
      exact addFaceChordRot_facePerm_d1 R d₁ d₂ hne hnadj
    have hmul : ∀ q : ℕ, (R'.facePerm ^ ((n + 1) * q)) dnew = dnew := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    intro hsc
    obtain ⟨r, hr⟩ := hsc.exists_nat_pow_eq
    have hrem : (R'.facePerm ^ (r % (n + 1))) dnew = dnew.symm := by
      have hdiv : r = r % (n + 1) + (n + 1) * (r / (n + 1)) := by
        have := Nat.div_add_mod r (n + 1); omega
      rw [← hr]; conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]
    have hlt : r % (n + 1) < n + 1 := Nat.mod_lt r (by omega)
    rcases Nat.eq_zero_or_pos (r % (n + 1)) with h0 | hpos
    · rw [h0, pow_zero] at hrem; exact dnew.symm_ne hrem.symm
    · rw [hpow_le (r % (n + 1)) hpos (by omega)] at hrem
      have hadj := ((R.facePerm ^ (r % (n + 1))) d₂).adj
      have hf : ((R.facePerm ^ (r % (n + 1))) d₂).fst = d₂.snd :=
        congrArg (fun z : (addEdgeGraph M d₁.snd d₂.snd).Dart ↦ z.fst) hrem
      have hs : ((R.facePerm ^ (r % (n + 1))) d₂).snd = d₁.snd :=
        congrArg (fun z : (addEdgeGraph M d₁.snd d₂.snd).Dart ↦ z.snd) hrem
      exact hnadj (hf ▸ hs ▸ hadj).symm
  refine isPlanarMap_of_deleteEdgeDart_chord dnew ?_ hreach hnot_sc
  have hrot_eq : iso.mapRotationScheme (R'.deleteEdgeDart dnew) = R := by
    apply RotationScheme.ext
    refine Equiv.ext fun d ↦ ?_
    have hmap := Iso.mapRotationScheme_rot_apply iso (R'.deleteEdgeDart dnew)
      (iso.symm.dartEquiv d)
    have hsymm : iso.dartEquiv (iso.symm.dartEquiv d) = d := by apply Dart.ext; rfl
    rw [hsymm] at hmap
    have hfp := congrArg (fun f ↦ f (iso.symm.dartEquiv d).symm)
      (R'.facePerm_deleteEdgeDart_eq dnew).2.2.2
    rw [RotationScheme.facePerm_apply, Dart.symm_symm] at hfp
    have hrot_prod : ((R'.deleteEdgeDart dnew).rot (iso.symm.dartEquiv d)).toProd =
        (Equiv.swap dnew.symm (R'.rot dnew.symm)
          (Equiv.swap dnew (R'.rot dnew) (R'.rot (addEdgeDartLift hne d)))).toProd := by
      have hp := congrArg
        (fun z : ((addEdgeGraph M d₁.snd d₂.snd).deleteEdges {dnew.edge}).Dart ↦ z.toProd) hfp
      rw [hp]
      change (Equiv.swap dnew.symm (R'.rot dnew.symm)
        (Equiv.swap dnew (R'.rot dnew) (R'.facePerm (addEdgeDartLift hne d).symm))).toProd = _
      rw [RotationScheme.facePerm_apply, Dart.symm_symm]
    rw [hmap]
    apply Dart.ext
    change ((R'.deleteEdgeDart dnew).rot (iso.symm.dartEquiv d)).toProd = (R.rot d).toProd
    rw [hrot_prod]
    have hr1 : R'.rot dnew = addEdgeDartLift hne (R.rot d₁.symm) :=
      addFaceChordRot_rot_new R d₁ d₂ hne hnadj
    have hr2 : R'.rot dnew.symm = addEdgeDartLift hne (R.rot d₂.symm) :=
      addFaceChordRot_rot_new_symm R d₁ d₂ hne hnadj
    rw [hr1, hr2]
    have hlift_ne_new : ∀ z : M.Dart, addEdgeDartLift hne z ≠ dnew := fun z h ↦ by
      have hf : z.fst = d₁.snd := congrArg (fun w : (addEdgeGraph M d₁.snd d₂.snd).Dart ↦ w.fst) h
      have hs : z.snd = d₂.snd := congrArg (fun w : (addEdgeGraph M d₁.snd d₂.snd).Dart ↦ w.snd) h
      exact hnadj (hf ▸ hs ▸ z.adj)
    have hlift_ne_symm : ∀ z : M.Dart, addEdgeDartLift hne z ≠ dnew.symm := fun z h ↦ by
      have hf : z.fst = d₂.snd := congrArg (fun w : (addEdgeGraph M d₁.snd d₂.snd).Dart ↦ w.fst) h
      have hs : z.snd = d₁.snd := congrArg (fun w : (addEdgeGraph M d₁.snd d₂.snd).Dart ↦ w.snd) h
      exact hnadj (hf ▸ hs ▸ z.adj).symm
    have hne_new_symm : dnew ≠ dnew.symm := dnew.symm_ne.symm
    by_cases h1 : d = d₁.symm
    · subst h1
      rw [addFaceChordRot_rot_old_d1 R d₁ d₂ hne hnadj, Equiv.swap_apply_left]
      have hne_a : addEdgeDartLift hne (R.rot d₁.symm) ≠ dnew.symm := hlift_ne_symm _
      have hne_b : addEdgeDartLift hne (R.rot d₁.symm) ≠ addEdgeDartLift hne (R.rot d₂.symm) :=
        fun h ↦ hne ((R.fst_rot d₁.symm).symm.trans
          ((congrArg (fun w : M.Dart ↦ w.fst) (addEdgeDartLift_injective hne h)).trans
            (R.fst_rot d₂.symm)))
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]; rfl
    · by_cases h2 : d = d₂.symm
      · subst h2
        rw [addFaceChordRot_rot_old_d2 R d₁ d₂ hne hnadj,
          Equiv.swap_apply_of_ne_of_ne hne_new_symm.symm (hlift_ne_symm _).symm,
          Equiv.swap_apply_left]; rfl
      · rw [addFaceChordRot_rot_old_ne R d₁ d₂ hne hnadj h1 h2]
        have ha1 : addEdgeDartLift hne (R.rot d) ≠ dnew := hlift_ne_new _
        have ha2 : addEdgeDartLift hne (R.rot d) ≠ addEdgeDartLift hne (R.rot d₁.symm) :=
          fun h ↦ h1 (R.rot.injective (addEdgeDartLift_injective hne h))
        have hb1 : addEdgeDartLift hne (R.rot d) ≠ dnew.symm := hlift_ne_symm _
        have hb2 : addEdgeDartLift hne (R.rot d) ≠ addEdgeDartLift hne (R.rot d₂.symm) :=
          fun h ↦ h2 (R.rot.injective (addEdgeDartLift_injective hne h))
        rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.swap_apply_of_ne_of_ne hb1 hb2]; rfl
  exact (iso.isPlanarMap_mapRotationScheme).mp (hrot_eq.symm ▸ hP)

end EdgeInsertion

end SimpleGraph
