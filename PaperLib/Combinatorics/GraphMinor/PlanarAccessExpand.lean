/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessSurgery

/-!
# Vertex Contraction, Expansion, and Degree-2 Suppression on Spherical Maps

This module implements (under standard Lean axioms) vertex contraction, vertex expansion, and
degree-2 vertex
suppression for finite spherical rotation maps:

1. **Vertex contraction** (`contractEdgeSubtype`, `contractVertexIso`, `contractVertex_isMinor`,
   `IsWagnerPlanar.contractVertex`): contracting an edge preserves Wagner-planarity.
2. **Vertex expansion** (`permCycleDist`, `expandGraph`, `expandVertexMap`,
   `RotationMap.IsSpherical.expandVertex`, `expandVertexMap_faces_spec`): splitting a vertex
   along two distinct darts in its cyclic rotation preserves sphericity and places the two
   opposite darts of the new edge on distinct faces.
3. **Degree-2 vertex suppression** (`suppressVertexMap`,
   `RotationMap.IsSpherical.suppressVertex`): smoothing a degree-2 vertex with non-adjacent
   neighbors preserves sphericity and the exact cyclic rotation order at all remaining vertices.
-/

@[expose] public section

namespace SimpleGraph

open TauCeti

universe u

section ContractAndExpand

variable {V : Type u}

/-- Concrete single-edge contraction `G / s(x, y)` on the vertex subtype `{v : V // v ≠ y}`,
identifying `y` into `x`. -/
def contractEdgeSubtype (G : SimpleGraph V) (x y : V) : SimpleGraph {v : V // v ≠ y} where
  Adj u v := u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 = x ∧ G.Adj y v.1) ∨ (v.1 = x ∧ G.Adj u.1 y))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hne, h | ⟨hu, hy⟩ | ⟨hv, hu⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨hu, hy.symm⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨hv, hu.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Canonical graph isomorphism `contractEdgeSubtype G x y ≃g G.contractEdge s(x, y)` for any edge
`G.Adj x y`. -/
noncomputable def contractVertexIso {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    contractEdgeSubtype G x y ≃g G.contractEdge s(x, y) := by
  classical
  let f : {v : V // v ≠ y} → Quotient (edgeSetoid s(x, y)) := fun v ↦ contractProj s(x, y) v.1
  have hbij : Function.Bijective f := by
    constructor
    · intro u v huv
      rcases contractProj_eq_iff.mp huv with heq | hpair
      · exact Subtype.ext heq
      · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (v.2 h2).elim
        · exact (u.2 h1).elim
    · intro c
      obtain ⟨w, rfl⟩ := Quotient.exists_rep c
      by_cases hw : w = y
      · subst hw
        exact ⟨⟨x, hxy.ne⟩, contractProj_eq_iff.mpr (Or.inr rfl)⟩
      · exact ⟨⟨w, hw⟩, rfl⟩
  refine
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := by
        intro u v
        change (G.contractEdge s(x, y)).Adj (f u) (f v) ↔ (contractEdgeSubtype G x y).Adj u v
        rw [contractEdge_adj_iff]
        have hproj : ∀ (a : V) (w : {v : V // v ≠ y}),
            contractProj s(x, y) a = f w ↔ a = w.1 ∨ (w.1 = x ∧ a = y) := by
          intro a w
          rw [contractProj_eq_iff, Sym2.eq_iff]
          constructor
          · rintro (rfl | ⟨rfl, h2⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl rfl
            · exact (w.2 h2).elim
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (rfl | ⟨hw, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨rfl, hw⟩)
        constructor
        · rintro ⟨hne, a, b, hab, ha, hb⟩
          refine ⟨fun h ↦ hne (congrArg f h), ?_⟩
          rcases (hproj a u).mp ha with hau | ⟨hu, hay⟩ <;>
            rcases (hproj b v).mp hb with hbv | ⟨hv, hby⟩
          · rw [hau, hbv] at hab; exact Or.inl hab
          · rw [hau, hby] at hab; exact Or.inr (Or.inr ⟨hv, hab⟩)
          · rw [hay, hbv] at hab; exact Or.inr (Or.inl ⟨hu, hab⟩)
          · exact (hne (congrArg f (Subtype.ext (hu.trans hv.symm)))).elim
        · rintro ⟨hne, h | ⟨hu, hy⟩ | ⟨hv, hu⟩⟩
          · exact ⟨fun h ↦ hne (hbij.1 h), u.1, v.1, h, rfl, rfl⟩
          · exact ⟨fun h ↦ hne (hbij.1 h), y, v.1, hy,
              (hproj y u).mpr (Or.inr ⟨hu, rfl⟩), rfl⟩
          · exact ⟨fun h ↦ hne (hbij.1 h), u.1, y, hu,
              rfl, (hproj y v).mpr (Or.inr ⟨hv, rfl⟩)⟩ }

/-- `contractEdgeSubtype G x y` is a minor of `G` whenever `G.Adj x y`. -/
theorem contractVertex_isMinor {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    IsMinor (contractEdgeSubtype G x y) G :=
  ((contractVertexIso hxy).toCopy.isMinor).trans hxy.isMinor_contractEdge

/-- Contracting an edge preserves Wagner-planarity. -/
theorem IsWagnerPlanar.contractVertex {G : SimpleGraph V} (hplan : G.IsWagnerPlanar)
    {x y : V} (hxy : G.Adj x y) : (contractEdgeSubtype G x y).IsWagnerPlanar :=
  hplan.of_isMinor (contractVertex_isMinor hxy)

lemma natCard_subtype_ne_add_one [Finite V] (y : V) :
    Nat.card {v : V // v ≠ y} + 1 = Nat.card V := by
  classical
  let e : Option {v : V // v ≠ y} ≃ V := Equiv.optionSubtypeNe y
  rw [← Nat.card_congr e, Finite.card_option]

lemma exists_iterate_eq_of_sameCycle {α : Type*} [Finite α] (σ : Equiv.Perm α)
    {a d : α} (h : σ.SameCycle a d) : ∃ n : ℕ, (σ^[n]) a = d := by
  obtain ⟨z, hz⟩ := h
  have hper : a ∈ Function.periodicPts (σ : α → α) := σ.injective.mem_periodicPts a
  let m := Function.minimalPeriod (σ : α → α) a
  have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hm : (σ ^ (m : ℤ)) a = a := by
    have h1 : (σ^[m]) a = a := Function.isPeriodicPt_minimalPeriod (σ : α → α) a
    rwa [zpow_natCast, Equiv.Perm.coe_pow]
  let k : ℤ := z + (|z| + 1) * (m : ℤ)
  have hk0 : 0 ≤ k := by
    have : (1 : ℤ) ≤ m := by omega
    nlinarith [abs_nonneg z, neg_abs_le z]
  refine ⟨k.toNat, ?_⟩
  have htm : (σ ^ ((|z| + 1) * (m : ℤ))) a = a := by
    rw [mul_comm, zpow_mul]
    exact zpow_apply_eq_of_apply_eq hm (|z| + 1)
  have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
  rw [show (σ^[k.toNat]) a = (σ ^ k.toNat) a from rfl, ← zpow_natCast, hcast]
  rw [show k = z + (|z| + 1) * (m : ℤ) from rfl, zpow_add, Equiv.Perm.mul_apply, htm, hz]

/-- Forward cycle distance from `a` to `d` under a permutation `σ` on a finite type. -/
noncomputable def permCycleDist {α : Type*} [Finite α] (σ : Equiv.Perm α) (a d : α)
    (h : σ.SameCycle a d) : ℕ :=
  @Nat.find (fun n : ℕ ↦ (σ^[n]) a = d) (Classical.decPred _)
    (exists_iterate_eq_of_sameCycle σ h)

lemma iterate_permCycleDist {α : Type*} [Finite α] (σ : Equiv.Perm α) {a d : α}
    (h : σ.SameCycle a d) : (σ^[permCycleDist σ a d h]) a = d :=
  @Nat.find_spec (fun n : ℕ ↦ (σ^[n]) a = d) (Classical.decPred _)
    (exists_iterate_eq_of_sameCycle σ h)

lemma permCycleDist_le {α : Type*} [Finite α] (σ : Equiv.Perm α) {a d : α}
    (h : σ.SameCycle a d) {n : ℕ} (hn : (σ^[n]) a = d) : permCycleDist σ a d h ≤ n :=
  @Nat.find_min' (fun n : ℕ ↦ (σ^[n]) a = d) (Classical.decPred _)
    (exists_iterate_eq_of_sameCycle σ h) n hn

@[simp]
lemma permCycleDist_self {α : Type*} [Finite α] (σ : Equiv.Perm α) (a : α) :
    permCycleDist σ a a (Equiv.Perm.SameCycle.refl σ a) = 0 :=
  Nat.eq_zero_of_le_zero (permCycleDist_le σ _ (n := 0) rfl)

lemma permCycleDist_pos_of_ne {α : Type*} [Finite α] (σ : Equiv.Perm α) {a d : α}
    (h : σ.SameCycle a d) (hne : a ≠ d) : 0 < permCycleDist σ a d h := by
  by_contra h0
  have heq : permCycleDist σ a d h = 0 := by omega
  have h1 := iterate_permCycleDist σ h
  rw [heq] at h1
  exact hne h1

lemma permCycleDist_lt_minimalPeriod {α : Type*} [Finite α] (σ : Equiv.Perm α) {a d : α}
    (h : σ.SameCycle a d) :
    permCycleDist σ a d h < Function.minimalPeriod (σ : α → α) a := by
  have hper : a ∈ Function.periodicPts (σ : α → α) := σ.injective.mem_periodicPts a
  have hmpos : 0 < Function.minimalPeriod (σ : α → α) a :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper
  set m := Function.minimalPeriod (σ : α → α) a
  by_contra hge
  push Not at hge
  have hmod : (σ^[permCycleDist σ a d h - m]) a = d := by
    have h1 : (σ^[m]) a = a := Function.isPeriodicPt_minimalPeriod (σ : α → α) a
    have h2 : (σ^[permCycleDist σ a d h]) a = (σ^[permCycleDist σ a d h - m]) ((σ^[m]) a) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
    rw [h1] at h2
    exact h2.symm.trans (iterate_permCycleDist σ h)
  have hle := permCycleDist_le σ h hmod
  omega

lemma permCycleDist_apply_eq_succ {α : Type*} [Finite α] (σ : Equiv.Perm α) {a d : α}
    (h : σ.SameCycle a d) (hne : σ d ≠ a) :
    permCycleDist σ a (σ d) (h.trans ⟨1, rfl⟩) = permCycleDist σ a d h + 1 := by
  have hle : permCycleDist σ a (σ d) (h.trans ⟨1, rfl⟩) ≤ permCycleDist σ a d h + 1 := by
    apply permCycleDist_le
    rw [Function.iterate_succ_apply', iterate_permCycleDist]
  have hpos : 0 < permCycleDist σ a (σ d) (h.trans ⟨1, rfl⟩) :=
    permCycleDist_pos_of_ne σ _ hne.symm
  have hge : permCycleDist σ a d h ≤ permCycleDist σ a (σ d) (h.trans ⟨1, rfl⟩) - 1 := by
    apply permCycleDist_le
    apply σ.injective
    rw [← Function.iterate_succ_apply' (σ : α → α),
      show (permCycleDist σ a (σ d) (h.trans ⟨1, rfl⟩) - 1).succ =
      permCycleDist σ a (σ d) (h.trans ⟨1, rfl⟩) by omega, iterate_permCycleDist]
  omega

/-- The graph obtained from `H'` (on `{v : V // v ≠ y}`) by splitting `z = ⟨x, hxy⟩` into an
adjacent pair `x, y`, attaching the neighbors in `S_x` to `x` and all other neighbors of `z` to
`y`. -/
def expandGraph {x y : V} (H' : SimpleGraph {v : V // v ≠ y}) (hxy : x ≠ y)
    (S_x : Set {v : V // v ≠ y}) : SimpleGraph V where
  Adj a b :=
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨
    (∃ (ha : a ≠ y) (hb : b ≠ y), H'.Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧
      (a = x → ⟨b, hb⟩ ∈ S_x) ∧ (b = x → ⟨a, ha⟩ ∈ S_x)) ∨
    (a = y ∧ ∃ (hb : b ≠ y), H'.Adj ⟨x, hxy⟩ ⟨b, hb⟩ ∧ ⟨b, hb⟩ ∉ S_x) ∨
    (b = y ∧ ∃ (ha : a ≠ y), H'.Adj ⟨x, hxy⟩ ⟨a, ha⟩ ∧ ⟨a, ha⟩ ∉ S_x)
  symm := ⟨fun a b h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hadj, h1, h2⟩ |
      ⟨rfl, hb, hadj, hnot⟩ | ⟨rfl, ha, hadj, hnot⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hb, ha, hadj.symm, h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hb, hadj, hnot⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha, hadj, hnot⟩)))⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, _, hadj, _, _⟩ |
      ⟨rfl, hb, _, _⟩ | ⟨rfl, ha, _, _⟩
    · exact hxy rfl
    · exact hxy rfl
    · exact H'.loopless.irrefl _ hadj
    · exact hb rfl
    · exact ha rfl⟩

/-- Canonical injection of darts from `H'` into `expandGraph H' hxy S_x`. -/
noncomputable def expandDartIncl {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} (hxy : x ≠ y)
    (S_x : Set {v : V // v ≠ y}) : H'.Dart → (expandGraph H' hxy S_x).Dart := by
  classical
  let z : {v : V // v ≠ y} := ⟨x, hxy⟩
  intro d
  by_cases h1 : d.fst = z ∧ d.snd ∉ S_x
  · exact ⟨(y, d.snd.1),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, d.snd.2, by simpa [h1.1] using d.adj, h1.2⟩)))⟩
  · by_cases h2 : d.snd = z ∧ d.fst ∉ S_x
    · exact ⟨(d.fst.1, y), Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, d.fst.2,
        by simpa [h2.1] using d.adj.symm, h2.2⟩)))⟩
    · refine ⟨(d.fst.1, d.snd.1),
        Or.inr (Or.inr (Or.inl ⟨d.fst.2, d.snd.2, d.adj, ?_, ?_⟩))⟩
      · intro hfx
        have hfz : d.fst = z := Subtype.ext hfx
        by_contra hns
        exact h1 ⟨hfz, hns⟩
      · intro hsx
        have hsz : d.snd = z := Subtype.ext hsx
        by_contra hns
        exact h2 ⟨hsz, hns⟩

lemma expandDartIncl_toProd_of_fst {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} (hxy : x ≠ y)
    (S_x : Set {v : V // v ≠ y}) {d : H'.Dart} (h1 : d.fst = ⟨x, hxy⟩) (h2 : d.snd ∉ S_x) :
    (expandDartIncl hxy S_x d).toProd = (y, d.snd.1) := by
  classical
  unfold expandDartIncl
  split_ifs with hc1
  · rfl
  · exact (hc1 ⟨h1, h2⟩).elim
  · exact (hc1 ⟨h1, h2⟩).elim

lemma expandDartIncl_toProd_of_snd {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} (hxy : x ≠ y)
    (S_x : Set {v : V // v ≠ y}) {d : H'.Dart} (h1 : d.snd = ⟨x, hxy⟩) (h2 : d.fst ∉ S_x) :
    (expandDartIncl hxy S_x d).toProd = (d.fst.1, y) := by
  classical
  unfold expandDartIncl
  split_ifs with hc1 hc2
  · exact (H'.ne_of_adj d.adj (hc1.1.trans h1.symm)).elim
  · rfl
  · exact (hc2 ⟨h1, h2⟩).elim

lemma expandDartIncl_toProd_of_other {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} (hxy : x ≠ y)
    (S_x : Set {v : V // v ≠ y}) {d : H'.Dart}
    (h1 : ¬ (d.fst = ⟨x, hxy⟩ ∧ d.snd ∉ S_x))
    (h2 : ¬ (d.snd = ⟨x, hxy⟩ ∧ d.fst ∉ S_x)) :
    (expandDartIncl hxy S_x d).toProd = (d.fst.1, d.snd.1) := by
  classical
  unfold expandDartIncl
  split_ifs
  rfl

lemma expandDartIncl_symm {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} (hxy : x ≠ y)
    (S_x : Set {v : V // v ≠ y}) (d : H'.Dart) :
    (expandDartIncl hxy S_x d).symm = expandDartIncl hxy S_x d.symm := by
  apply Dart.ext
  change ((expandDartIncl hxy S_x d).toProd.2, (expandDartIncl hxy S_x d).toProd.1) =
    (expandDartIncl hxy S_x d.symm).toProd
  by_cases h1 : d.fst = ⟨x, hxy⟩ ∧ d.snd ∉ S_x
  · rw [expandDartIncl_toProd_of_fst hxy S_x h1.1 h1.2,
      expandDartIncl_toProd_of_snd hxy S_x (d := d.symm) h1.1 h1.2]; rfl
  · by_cases h2 : d.snd = ⟨x, hxy⟩ ∧ d.fst ∉ S_x
    · rw [expandDartIncl_toProd_of_snd hxy S_x h2.1 h2.2,
        expandDartIncl_toProd_of_fst hxy S_x (d := d.symm) h2.1 h2.2]; rfl
    · rw [expandDartIncl_toProd_of_other hxy S_x h1 h2,
        expandDartIncl_toProd_of_other hxy S_x (d := d.symm) h2 h1]; rfl

lemma expandDartIncl_injective {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} (hxy : x ≠ y)
    (S_x : Set {v : V // v ≠ y}) :
    Function.Injective (expandDartIncl (H' := H') hxy S_x) := by
  classical
  intro d₁ d₂ heq
  have hf : (expandDartIncl hxy S_x d₁).fst = (expandDartIncl hxy S_x d₂).fst :=
    congrArg (fun d ↦ d.fst) heq
  have hs : (expandDartIncl hxy S_x d₁).snd = (expandDartIncl hxy S_x d₂).snd :=
    congrArg (fun d ↦ d.snd) heq
  have hrec_fst : ∀ d : H'.Dart,
      d.fst.1 = if (expandDartIncl hxy S_x d).fst = y then x else
        (expandDartIncl hxy S_x d).fst := by
    intro d
    by_cases h1 : d.fst = ⟨x, hxy⟩ ∧ d.snd ∉ S_x
    · rw [expandDartIncl_toProd_of_fst hxy S_x h1.1 h1.2]
      simp [congrArg Subtype.val h1.1]
    · by_cases h2 : d.snd = ⟨x, hxy⟩ ∧ d.fst ∉ S_x
      · rw [expandDartIncl_toProd_of_snd hxy S_x h2.1 h2.2]
        simp [d.fst.2]
      · rw [expandDartIncl_toProd_of_other hxy S_x h1 h2]
        simp [d.fst.2]
  have hrec_snd : ∀ d : H'.Dart,
      d.snd.1 = if (expandDartIncl hxy S_x d).snd = y then x else
        (expandDartIncl hxy S_x d).snd := by
    intro d
    have h := hrec_fst d.symm
    rw [← expandDartIncl_symm] at h
    exact h
  have hfst : d₁.fst = d₂.fst :=
    Subtype.ext ((hrec_fst d₁).trans (by rw [hf, ← hrec_fst d₂]))
  have hsnd : d₁.snd = d₂.snd :=
    Subtype.ext ((hrec_snd d₁).trans (by rw [hs, ← hrec_snd d₂]))
  exact Dart.ext _ _ (Prod.ext hfst hsnd)

lemma compl_range_expandDartIncl {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} (hxy : x ≠ y)
    (S_x : Set {v : V // v ≠ y}) :
    (Set.range (expandDartIncl (H' := H') hxy S_x))ᶜ =
      {⟨(x, y), Or.inl ⟨rfl, rfl⟩⟩, ⟨(y, x), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩} := by
  classical
  let z : {v : V // v ≠ y} := ⟨x, hxy⟩
  ext d
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases d.adj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨ha, hb, hadj, h1, h2⟩ |
      ⟨hf, hb, hadj, hnot⟩ | ⟨hs, ha, hadj, hnot⟩
    · left; exact Dart.ext _ _ (Prod.ext h1 h2)
    · right; exact Dart.ext _ _ (Prod.ext h1 h2)
    · exfalso
      let d₀ : H'.Dart := ⟨(⟨d.fst, ha⟩, ⟨d.snd, hb⟩), hadj⟩
      refine h ⟨d₀, Dart.ext _ _ ?_⟩
      exact expandDartIncl_toProd_of_other hxy S_x
        (fun hc ↦ hc.2 (h1 (congrArg Subtype.val hc.1)))
        (fun hc ↦ hc.2 (h2 (congrArg Subtype.val hc.1)))
    · exfalso
      let d₀ : H'.Dart := ⟨(z, ⟨d.snd, hb⟩), hadj⟩
      refine h ⟨d₀, Dart.ext _ _ ?_⟩
      rw [expandDartIncl_toProd_of_fst hxy S_x rfl hnot]
      exact Prod.ext hf.symm rfl
    · exfalso
      let d₀ : H'.Dart := ⟨(⟨d.fst, ha⟩, z), hadj.symm⟩
      refine h ⟨d₀, Dart.ext _ _ ?_⟩
      rw [expandDartIncl_toProd_of_snd hxy S_x rfl hnot]
      exact Prod.ext rfl hs.symm
  · rintro (rfl | rfl) ⟨d', hd'⟩
    · have hp : (expandDartIncl hxy S_x d').toProd = (x, y) := congrArg Dart.toProd hd'
      by_cases h1 : d'.fst = z ∧ d'.snd ∉ S_x
      · rw [expandDartIncl_toProd_of_fst hxy S_x h1.1 h1.2] at hp
        exact hxy (congrArg Prod.fst hp).symm
      · by_cases h2 : d'.snd = z ∧ d'.fst ∉ S_x
        · rw [expandDartIncl_toProd_of_snd hxy S_x h2.1 h2.2] at hp
          exact H'.ne_of_adj d'.adj ((Subtype.ext (congrArg Prod.fst hp)).trans h2.1.symm)
        · rw [expandDartIncl_toProd_of_other hxy S_x h1 h2] at hp
          exact d'.snd.2 (congrArg Prod.snd hp)
    · have hp : (expandDartIncl hxy S_x d').toProd = (y, x) := congrArg Dart.toProd hd'
      by_cases h1 : d'.fst = z ∧ d'.snd ∉ S_x
      · rw [expandDartIncl_toProd_of_fst hxy S_x h1.1 h1.2] at hp
        exact H'.ne_of_adj d'.adj (h1.1.trans (Subtype.ext (congrArg Prod.snd hp)).symm)
      · by_cases h2 : d'.snd = z ∧ d'.fst ∉ S_x
        · rw [expandDartIncl_toProd_of_snd hxy S_x h2.1 h2.2] at hp
          exact hxy (congrArg Prod.snd hp).symm
        · rw [expandDartIncl_toProd_of_other hxy S_x h1 h2] at hp
          exact d'.fst.2 (congrArg Prod.fst hp)

lemma not_mem_range_expandDartIncl_xy {x y : V} {H' : SimpleGraph {v : V // v ≠ y}}
    (hxy : x ≠ y) (S_x : Set {v : V // v ≠ y}) :
    (⟨(x, y), Or.inl ⟨rfl, rfl⟩⟩ : (expandGraph H' hxy S_x).Dart) ∉
      Set.range (expandDartIncl (H' := H') hxy S_x) := by
  have h : (⟨(x, y), Or.inl ⟨rfl, rfl⟩⟩ : (expandGraph H' hxy S_x).Dart) ∈
      (Set.range (expandDartIncl (H' := H') hxy S_x))ᶜ := by
    rw [compl_range_expandDartIncl]; simp
  exact h

lemma not_mem_range_expandDartIncl_yx {x y : V} {H' : SimpleGraph {v : V // v ≠ y}}
    (hxy : x ≠ y) (S_x : Set {v : V // v ≠ y}) :
    (⟨(y, x), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ : (expandGraph H' hxy S_x).Dart) ∉
      Set.range (expandDartIncl (H' := H') hxy S_x) := by
  have h : (⟨(y, x), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ : (expandGraph H' hxy S_x).Dart) ∈
      (Set.range (expandDartIncl (H' := H') hxy S_x))ᶜ := by
    rw [compl_range_expandDartIncl]; simp
  exact h

/-- The subset of neighbors of `z = ⟨x, hxy⟩` in the cyclic arc `[u_x, u_y)` of `M₁.rot`. -/
def expandArcSet {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} [Finite V] (M₁ : RotationMap H')
    (hxy : x ≠ y) (u_x u_y : H'.Dart)
    (hux : u_x.fst = ⟨x, hxy⟩) (huy : u_y.fst = ⟨x, hxy⟩) : Set {v : V // v ≠ y} :=
  {w | ∃ (d : H'.Dart) (hd : d.fst = ⟨x, hxy⟩), d.snd = w ∧
    @permCycleDist H'.Dart (Finite.of_injective Dart.toProd Dart.toProd_injective)
      M₁.rot u_x d (M₁.sameCycle_rot (hux.trans hd.symm)) <
    @permCycleDist H'.Dart (Finite.of_injective Dart.toProd Dart.toProd_injective)
      M₁.rot u_x u_y (M₁.sameCycle_rot (hux.trans huy.symm))}

lemma mem_expandArcSet_iff {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} [Finite V]
    (M₁ : RotationMap H') (hxy : x ≠ y) (u_x u_y : H'.Dart)
    (hux : u_x.fst = ⟨x, hxy⟩) (huy : u_y.fst = ⟨x, hxy⟩)
    (d : H'.Dart) (hd : d.fst = ⟨x, hxy⟩) :
    d.snd ∈ expandArcSet M₁ hxy u_x u_y hux huy ↔
      @permCycleDist H'.Dart (Finite.of_injective Dart.toProd Dart.toProd_injective)
        M₁.rot u_x d (M₁.sameCycle_rot (hux.trans hd.symm)) <
      @permCycleDist H'.Dart (Finite.of_injective Dart.toProd Dart.toProd_injective)
        M₁.rot u_x u_y (M₁.sameCycle_rot (hux.trans huy.symm)) := by
  constructor
  · rintro ⟨d', hd'1, hd'2, hlt⟩
    have heq : d' = d := Dart.ext _ _ (Prod.ext (hd'1.trans hd.symm) hd'2)
    subst heq
    exact hlt
  · intro hlt
    exact ⟨d, hd, rfl, hlt⟩

/-- Expand vertex `z = ⟨x, hxy⟩` of a finite rotation map `M₁` on `H'` along distinct darts
`u_x ≠ u_y` at `z`, splitting `z` into an adjacent pair `x, y` with rotation cycles
`d_xy → [u_x, u_y)` at `x` and `d_yx → [u_y, u_x)` at `y`. -/
noncomputable def expandVertexMap {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} [Finite V]
    (M₁ : RotationMap H') (hxy : x ≠ y) (u_x u_y : H'.Dart)
    (hux : u_x.fst = ⟨x, hxy⟩) (huy : u_y.fst = ⟨x, hxy⟩) (hne : u_x ≠ u_y) :
    RotationMap (expandGraph H' hxy (expandArcSet M₁ hxy u_x u_y hux huy)) := by
  classical
  let _ : Finite H'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let z : {v : V // v ≠ y} := ⟨x, hxy⟩
  let S_x := expandArcSet M₁ hxy u_x u_y hux huy
  let G₀ := expandGraph H' hxy S_x
  let ι := expandDartIncl (H' := H') hxy S_x
  have hι := expandDartIncl_injective (H' := H') hxy S_x
  let d_xy : G₀.Dart := ⟨(x, y), Or.inl ⟨rfl, rfl⟩⟩
  let d_yx : G₀.Dart := ⟨(y, x), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hcompl := compl_range_expandDartIncl (H' := H') hxy S_x
  have hdxy_not : d_xy ∉ Set.range ι := not_mem_range_expandDartIncl_xy hxy S_x
  have hdyx_not : d_yx ∉ Set.range ι := not_mem_range_expandDartIncl_yx hxy S_x
  have hux_mem : u_x.snd ∈ S_x := by
    rw [mem_expandArcSet_iff M₁ hxy u_x u_y hux huy u_x hux]
    rw [permCycleDist_self]
    exact permCycleDist_pos_of_ne M₁.rot _ hne
  have huy_not : u_y.snd ∉ S_x := by
    rw [mem_expandArcSet_iff M₁ hxy u_x u_y hux huy u_y huy]
    exact lt_irrefl _
  have hι_fst_z_in : ∀ w : H'.Dart, w.fst = z → w.snd ∈ S_x → (ι w).fst = x := by
    intro w hw hmem
    change (expandDartIncl hxy S_x w).toProd.1 = x
    rw [expandDartIncl_toProd_of_other hxy S_x (fun hc ↦ hc.2 hmem)
      (fun hc ↦ H'.ne_of_adj w.adj (hw.trans hc.1.symm))]
    exact congrArg Subtype.val hw
  have hι_fst_z_out : ∀ w : H'.Dart, w.fst = z → w.snd ∉ S_x → (ι w).fst = y := by
    intro w hw hnot
    change (expandDartIncl hxy S_x w).toProd.1 = y
    rw [expandDartIncl_toProd_of_fst hxy S_x hw hnot]
  have hι_fst_ne : ∀ w : H'.Dart, w.fst ≠ z → (ι w).fst = w.fst.1 := by
    intro w hw
    change (expandDartIncl hxy S_x w).toProd.1 = w.fst.1
    by_cases h2 : w.snd = z ∧ w.fst ∉ S_x
    · rw [expandDartIncl_toProd_of_snd hxy S_x h2.1 h2.2]
    · rw [expandDartIncl_toProd_of_other hxy S_x (fun hc ↦ hw hc.1) h2]
  let ρ₁ := extendPerm ι hι M₁.rot
  let ρ₂ : Equiv.Perm G₀.Dart :=
    Equiv.swap d_xy d_yx * Equiv.swap (ι u_y) d_yx * Equiv.swap (ι u_x) d_xy * ρ₁
  have hι_ux_fst : (ι u_x).fst = x := hι_fst_z_in u_x hux hux_mem
  have hι_uy_fst : (ι u_y).fst = y := hι_fst_z_out u_y huy huy_not
  have hρ₂_dxy : ρ₂ d_xy = ι u_x := by
    simp only [ρ₂, Equiv.Perm.mul_apply, ρ₁, extendPerm_apply_not_mem _ _ _ hdxy_not,
      Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (hι h)) (fun h ↦ hdyx_not ⟨u_x, h⟩),
      Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hdxy_not ⟨u_x, h⟩) (fun h ↦ hdyx_not ⟨u_x, h⟩)]
  have hρ₂_dyx : ρ₂ d_yx = ι u_y := by
    simp only [ρ₂, Equiv.Perm.mul_apply, ρ₁, extendPerm_apply_not_mem _ _ _ hdyx_not]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdyx_not ⟨u_x, h.symm⟩)
        (fun h ↦ hxy.symm (congrArg (fun d ↦ d.fst) h)),
      Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hdxy_not ⟨u_y, h⟩) (fun h ↦ hdyx_not ⟨u_y, h⟩)]
  have hρ₂_img : ∀ w : H'.Dart,
      ρ₂ (ι w) = if M₁.rot w = u_x then d_yx else if M₁.rot w = u_y then d_xy else
        ι (M₁.rot w) := by
    intro w
    simp only [ρ₂, Equiv.Perm.mul_apply, ρ₁, extendPerm_apply_image]
    by_cases h1 : M₁.rot w = u_x
    · simp only [h1, ↓reduceIte]
      rw [Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdxy_not ⟨u_y, h.symm⟩)
          (fun h ↦ hxy (congrArg (fun d ↦ d.fst) h)),
        Equiv.swap_apply_left]
    · by_cases h2 : M₁.rot w = u_y
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ hne (hι h.symm)) (fun h ↦ hdxy_not ⟨u_y, h⟩),
          Equiv.swap_apply_left, Equiv.swap_apply_right]
      · simp only [h1, h2, ↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (hι h)) (fun h ↦ hdxy_not ⟨_, h⟩),
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ h2 (hι h)) (fun h ↦ hdyx_not ⟨_, h⟩),
          Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ hdxy_not ⟨_, h⟩) (fun h ↦ hdyx_not ⟨_, h⟩)]
  -- Transition property of S_x under M₁.rot
  set k_y := permCycleDist M₁.rot u_x u_y (M₁.sameCycle_rot (hux.trans huy.symm))
  have hky_pos : 0 < k_y := permCycleDist_pos_of_ne M₁.rot _ hne
  have hky_lt : k_y < Function.minimalPeriod (M₁.rot : H'.Dart → H'.Dart) u_x :=
    permCycleDist_lt_minimalPeriod M₁.rot _
  have htrans_in : ∀ w : H'.Dart, w.fst = z → w.snd ∈ S_x →
      M₁.rot w ≠ u_x ∧ (M₁.rot w ≠ u_y → (M₁.rot w).snd ∈ S_x) := by
    intro w hw hmem
    have hdw := (mem_expandArcSet_iff M₁ hxy u_x u_y hux huy w hw).mp hmem
    have hnot_ux : M₁.rot w ≠ u_x := by
      intro hcon
      have hper_eq : Function.IsPeriodicPt (M₁.rot : H'.Dart → H'.Dart)
          (permCycleDist M₁.rot u_x w (M₁.sameCycle_rot (hux.trans hw.symm)) + 1) u_x := by
        change (M₁.rot^[permCycleDist M₁.rot u_x w _ + 1]) u_x = u_x
        rw [Function.iterate_succ_apply', iterate_permCycleDist, hcon]
      have hge := hper_eq.minimalPeriod_le (Nat.succ_pos _)
      omega
    refine ⟨hnot_ux, fun hnot_uy ↦ ?_⟩
    rw [mem_expandArcSet_iff M₁ hxy u_x u_y hux huy (M₁.rot w) ((M₁.fst_rot w).trans hw)]
    have hsucc := permCycleDist_apply_eq_succ M₁.rot
      (M₁.sameCycle_rot (hux.trans hw.symm)) hnot_ux
    have hne_ky : permCycleDist M₁.rot u_x (M₁.rot w)
        (M₁.sameCycle_rot (hux.trans ((M₁.fst_rot w).trans hw).symm)) ≠ k_y := by
      intro heq
      have h1 := iterate_permCycleDist M₁.rot
        (M₁.sameCycle_rot (hux.trans ((M₁.fst_rot w).trans hw).symm))
      rw [heq] at h1
      exact hnot_uy (h1.symm.trans (iterate_permCycleDist M₁.rot _))
    omega
  have htrans_out : ∀ w : H'.Dart, w.fst = z → w.snd ∉ S_x →
      M₁.rot w ≠ u_y ∧ (M₁.rot w ≠ u_x → (M₁.rot w).snd ∉ S_x) := by
    intro w hw hnot
    have hdw : ¬ (permCycleDist M₁.rot u_x w (M₁.sameCycle_rot (hux.trans hw.symm)) < k_y) := by
      rwa [← mem_expandArcSet_iff M₁ hxy u_x u_y hux huy w hw]
    have hnot_uy : M₁.rot w ≠ u_y := by
      intro hcon
      by_cases hux_eq : M₁.rot w = u_x
      · exact hne (hux_eq.symm.trans hcon)
      · have hsucc := permCycleDist_apply_eq_succ M₁.rot
          (M₁.sameCycle_rot (hux.trans hw.symm)) hux_eq
        have hEq : permCycleDist M₁.rot u_x (M₁.rot w)
            ((M₁.sameCycle_rot (hux.trans hw.symm)).trans ⟨1, rfl⟩) = k_y := by
          simp only [k_y, hcon]
        omega
    refine ⟨hnot_uy, fun hnot_ux ↦ ?_⟩
    rw [mem_expandArcSet_iff M₁ hxy u_x u_y hux huy (M₁.rot w) ((M₁.fst_rot w).trans hw)]
    have hsucc := permCycleDist_apply_eq_succ M₁.rot
      (M₁.sameCycle_rot (hux.trans hw.symm)) hnot_ux
    omega
  refine
    { rot := ρ₂
      fst_rot := fun d ↦ by
        by_cases hd : d ∈ Set.range ι
        · obtain ⟨w, rfl⟩ := hd
          rw [hρ₂_img]
          by_cases hw : w.fst = z
          · by_cases hmem : w.snd ∈ S_x
            · obtain ⟨h1, h2⟩ := htrans_in w hw hmem
              simp only [h1, ↓reduceIte]
              by_cases h3 : M₁.rot w = u_y
              · simp only [h3, ↓reduceIte, hι_fst_z_in w hw hmem]; rfl
              · simp only [h3, ↓reduceIte]
                rw [hι_fst_z_in _ ((M₁.fst_rot w).trans hw) (h2 h3), hι_fst_z_in w hw hmem]
            · obtain ⟨h1, h2⟩ := htrans_out w hw hmem
              by_cases h3 : M₁.rot w = u_x
              · simp only [h3, ↓reduceIte, hι_fst_z_out w hw hmem]; rfl
              · simp only [h3, h1, ↓reduceIte]
                rw [hι_fst_z_out _ ((M₁.fst_rot w).trans hw) (h2 h3), hι_fst_z_out w hw hmem]
          · have h1 : M₁.rot w ≠ u_x := fun h ↦ hw (by rw [← M₁.fst_rot w, h, hux])
            have h2 : M₁.rot w ≠ u_y := fun h ↦ hw (by rw [← M₁.fst_rot w, h, huy])
            simp only [h1, h2, ↓reduceIte]
            rw [hι_fst_ne _ (by rwa [M₁.fst_rot]), hι_fst_ne w hw, M₁.fst_rot]
        · have hd' : d ∈ (Set.range ι)ᶜ := hd
          rw [hcompl] at hd'
          rcases hd' with rfl | rfl
          · rw [hρ₂_dxy, hι_ux_fst]
          · rw [hρ₂_dyx, hι_uy_fst]
      sameCycle_rot := fun {d₁ d₂} hfst ↦ by
        -- Case 1: d₁.fst = x (all darts at x lie in ρ₂-cycle of d_xy)
        have hat_x : ∀ d : G₀.Dart, d.fst = x → ρ₂.SameCycle d_xy d := by
          intro d hdx
          by_cases hd : d ∈ Set.range ι
          · obtain ⟨w, rfl⟩ := hd
            have hwz : w.fst = z := by
              by_contra hne_z
              exact hne_z (Subtype.ext ((hι_fst_ne w hne_z).symm.trans hdx))
            have hmem : w.snd ∈ S_x := by
              by_contra hnot
              exact hxy (hdx.symm.trans (hι_fst_z_out w hwz hnot))
            have hdw := (mem_expandArcSet_iff M₁ hxy u_x u_y hux huy w hwz).mp hmem
            -- Prove by induction on n < k_y that ρ₂.SameCycle d_xy (ι ((M₁.rot^[n]) u_x))
            have hind : ∀ n : ℕ, n < k_y →
                ρ₂.SameCycle d_xy (ι ((M₁.rot^[n]) u_x)) := by
              intro n
              induction n with
              | zero => intro _; exact ⟨1, by simpa using hρ₂_dxy⟩
              | succ m ih =>
                intro hm
                have hprev := ih (by omega)
                let wm := (M₁.rot^[m]) u_x
                have hwm_z : wm.fst = z := by
                  have hsc : M₁.rot.SameCycle u_x wm := ⟨(m : ℤ), rfl⟩
                  exact (M₁.sameCycle_rot_iff.mp hsc).symm.trans hux
                have hwm_dist : permCycleDist M₁.rot u_x wm
                    (M₁.sameCycle_rot (hux.trans hwm_z.symm)) ≤ m :=
                  permCycleDist_le M₁.rot _ rfl
                have hwm_in : wm.snd ∈ S_x := by
                  rw [mem_expandArcSet_iff M₁ hxy u_x u_y hux huy wm hwm_z]
                  omega
                have hnot_ux := (htrans_in wm hwm_z hwm_in).1
                have hnot_uy : M₁.rot wm ≠ u_y := by
                  intro hcon
                  have hle := permCycleDist_le M₁.rot (M₁.sameCycle_rot (hux.trans huy.symm))
                    (n := m + 1) (by rw [Function.iterate_succ_apply']; exact hcon)
                  omega
                have hstep : ρ₂ (ι wm) = ι ((M₁.rot^[m + 1]) u_x) := by
                  simp only [hρ₂_img, hnot_ux, hnot_uy, ↓reduceIte,
                      Function.iterate_succ_apply']
                  rfl
                exact hprev.trans ⟨1, by simpa using hstep⟩
            have hres := hind _ hdw
            rwa [iterate_permCycleDist] at hres
          · have hd' : d ∈ (Set.range ι)ᶜ := hd
            rw [hcompl] at hd'
            rcases hd' with rfl | rfl
            · exact Equiv.Perm.SameCycle.refl _ _
            · exact (hxy hdx.symm).elim
        -- Case 2: d₁.fst = y (all darts at y lie in ρ₂-cycle of d_yx)
        have hat_y : ∀ d : G₀.Dart, d.fst = y → ρ₂.SameCycle d_yx d := by
          intro d hdy
          by_cases hd : d ∈ Set.range ι
          · obtain ⟨w, rfl⟩ := hd
            have hwz : w.fst = z := by
              by_contra hne_z
              exact w.fst.2 ((hι_fst_ne w hne_z).symm.trans hdy)
            have hnot : w.snd ∉ S_x := by
              intro hmem
              exact hxy ((hι_fst_z_in w hwz hmem).symm.trans hdy)
            have hdw : k_y ≤ permCycleDist M₁.rot u_x w
                (M₁.sameCycle_rot (hux.trans hwz.symm)) := by
              have h := (mem_expandArcSet_iff M₁ hxy u_x u_y hux huy w hwz).not.mp hnot
              omega
            have hdw_lt := permCycleDist_lt_minimalPeriod M₁.rot
              (M₁.sameCycle_rot (hux.trans hwz.symm))
            have hind : ∀ n : ℕ, k_y ≤ n →
                n < Function.minimalPeriod (M₁.rot : H'.Dart → _) u_x →
                ρ₂.SameCycle d_yx (ι ((M₁.rot^[n]) u_x)) := by
              intro n
              induction n with
              | zero => intro h1; omega
              | succ m ih =>
                intro hge hlt
                by_cases heq : m + 1 = k_y
                · rw [heq, iterate_permCycleDist]
                  exact ⟨1, by simpa using hρ₂_dyx⟩
                · have hprev := ih (by omega) (by omega)
                  let wm := (M₁.rot^[m]) u_x
                  have hwm_z : wm.fst = z := by
                    have hsc : M₁.rot.SameCycle u_x wm := ⟨(m : ℤ), rfl⟩
                    exact (M₁.sameCycle_rot_iff.mp hsc).symm.trans hux
                  have hwm_dist_eq : permCycleDist M₁.rot u_x wm
                      (M₁.sameCycle_rot (hux.trans hwm_z.symm)) = m := by
                    have hle := permCycleDist_le M₁.rot
                      (M₁.sameCycle_rot (hux.trans hwm_z.symm)) (n := m) rfl
                    by_contra hne_m
                    set r :=
                      permCycleDist M₁.rot u_x wm (M₁.sameCycle_rot (hux.trans hwm_z.symm))
                    have hr : r < m := by omega
                    have hper :
                        Function.IsPeriodicPt (M₁.rot : H'.Dart → H'.Dart) (m - r) u_x := by
                      change (M₁.rot^[m - r]) u_x = u_x
                      apply M₁.rot.injective.iterate r
                      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hr.le,
                        show (M₁.rot^[m]) u_x = wm from rfl, ← iterate_permCycleDist M₁.rot
                          (M₁.sameCycle_rot (hux.trans hwm_z.symm))]
                    have hmin := hper.minimalPeriod_le (by omega)
                    omega
                  have hwm_out : wm.snd ∉ S_x := by
                    rw [mem_expandArcSet_iff M₁ hxy u_x u_y hux huy wm hwm_z, hwm_dist_eq]
                    omega
                  have hnot_uy := (htrans_out wm hwm_z hwm_out).1
                  have hnot_ux : M₁.rot wm ≠ u_x := by
                    intro hcon
                    have hper :
                        Function.IsPeriodicPt (M₁.rot : H'.Dart → H'.Dart) (m + 1) u_x := by
                      change (M₁.rot^[m + 1]) u_x = u_x
                      rw [Function.iterate_succ_apply']; exact hcon
                    have hmin := hper.minimalPeriod_le (Nat.succ_pos _)
                    omega
                  have hstep : ρ₂ (ι wm) = ι ((M₁.rot^[m + 1]) u_x) := by
                    simp only [hρ₂_img, hnot_ux, hnot_uy, ↓reduceIte,
                      Function.iterate_succ_apply']
                    rfl
                  exact hprev.trans ⟨1, by simpa using hstep⟩
            have hres := hind _ hdw hdw_lt
            rwa [iterate_permCycleDist] at hres
          · have hd' : d ∈ (Set.range ι)ᶜ := hd
            rw [hcompl] at hd'
            rcases hd' with rfl | rfl
            · exact (hxy hdy).elim
            · exact Equiv.Perm.SameCycle.refl _ _
        -- Dispatch by d₁.fst
        by_cases hx : d₁.fst = x
        · exact (hat_x d₁ hx).symm.trans (hat_x d₂ (hfst.symm.trans hx))
        by_cases hy : d₁.fst = y
        · exact (hat_y d₁ hy).symm.trans (hat_y d₂ (hfst.symm.trans hy))
        have hmem1 : d₁ ∈ Set.range ι := by
          by_contra hnot
          have h' : d₁ ∈ (Set.range ι)ᶜ := hnot
          rw [hcompl] at h'
          rcases h' with rfl | rfl
          · exact hx rfl
          · exact hy rfl
        have hmem2 : d₂ ∈ Set.range ι := by
          by_contra hnot
          have h' : d₂ ∈ (Set.range ι)ᶜ := hnot
          rw [hcompl] at h'
          rcases h' with rfl | rfl
          · exact hx hfst
          · exact hy hfst
        obtain ⟨w₁, rfl⟩ := hmem1
        obtain ⟨w₂, rfl⟩ := hmem2
        have hw1z : w₁.fst ≠ z := fun h ↦ by
          by_cases hmem : w₁.snd ∈ S_x
          · exact hx (hι_fst_z_in w₁ h hmem)
          · exact hy (hι_fst_z_out w₁ h hmem)
        have hw2z : w₂.fst ≠ z := fun h ↦ by
          by_cases hmem : w₂.snd ∈ S_x
          · exact hx (hfst.trans (hι_fst_z_in w₂ h hmem))
          · exact hy (hfst.trans (hι_fst_z_out w₂ h hmem))
        have hwfst : w₁.fst = w₂.fst :=
          Subtype.ext ((hι_fst_ne w₁ hw1z).symm.trans (hfst.trans (hι_fst_ne w₂ hw2z)))
        obtain ⟨k, hk⟩ := M₁.sameCycle_rot hwfst
        refine ⟨k, ?_⟩
        have hpow : ∀ n : ℤ, (ρ₂ ^ n) (ι w₁) = ι ((M₁.rot ^ n) w₁) := by
          intro n
          have hstep_ne : ∀ w : H'.Dart, w.fst ≠ z → ρ₂ (ι w) = ι (M₁.rot w) := by
            intro w hw
            have h1 : M₁.rot w ≠ u_x := fun h ↦ hw (by rw [← M₁.fst_rot w, h, hux])
            have h2 : M₁.rot w ≠ u_y := fun h ↦ hw (by rw [← M₁.fst_rot w, h, huy])
            simp only [hρ₂_img, h1, h2, ↓reduceIte]
          induction n using Int.induction_on with
          | zero => rfl
          | succ m ih =>
            rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih,
              zpow_add, zpow_one, Equiv.Perm.mul_apply]
            exact hstep_ne _ (by rw [M₁.fst_rot_zpow]; exact hw1z)
          | pred m ih =>
            rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih,
              zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
            apply ρ₂.injective
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hstep_ne _ (by
              rw [M₁.fst_rot_inv, M₁.fst_rot_zpow]; exact hw1z),
              Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        rw [hpow k, hk] }

lemma expandVertexMap_facePerm_eq {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} [Finite V]
    [DecidableEq V] (M₁ : RotationMap H') (hxy : x ≠ y) (u_x u_y : H'.Dart)
    (hux : u_x.fst = ⟨x, hxy⟩) (huy : u_y.fst = ⟨x, hxy⟩) (hne : u_x ≠ u_y) :
    let S_x := expandArcSet M₁ hxy u_x u_y hux huy
    let ι := expandDartIncl (H' := H') hxy S_x
    let hι := expandDartIncl_injective (H' := H') hxy S_x
    let d_xy : (expandGraph H' hxy S_x).Dart := ⟨(x, y), Or.inl ⟨rfl, rfl⟩⟩
    let d_yx : (expandGraph H' hxy S_x).Dart := ⟨(y, x), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    (expandVertexMap M₁ hxy u_x u_y hux huy hne).facePerm =
      Equiv.swap (ι u_y) d_xy * Equiv.swap (ι u_x) d_yx * extendPerm ι hι M₁.facePerm := by
  classical
  let S_x := expandArcSet M₁ hxy u_x u_y hux huy
  let G₀ := expandGraph H' hxy S_x
  let ι := expandDartIncl (H' := H') hxy S_x
  have hι := expandDartIncl_injective (H' := H') hxy S_x
  let d_xy : G₀.Dart := ⟨(x, y), Or.inl ⟨rfl, rfl⟩⟩
  let d_yx : G₀.Dart := ⟨(y, x), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hcompl := compl_range_expandDartIncl (H' := H') hxy S_x
  have hdxy_not : d_xy ∉ Set.range ι := not_mem_range_expandDartIncl_xy hxy S_x
  have hdyx_not : d_yx ∉ Set.range ι := not_mem_range_expandDartIncl_yx hxy S_x
  have hτ : paDartSymm G₀ = Equiv.swap d_xy d_yx * extendPerm ι hι (paDartSymm H') := by
    apply Equiv.Perm.ext
    intro d
    simp only [Equiv.Perm.mul_apply]
    by_cases hd : d ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := hd
      rw [extendPerm_apply_image, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hdxy_not ⟨H'.paDartSymm w, h⟩)
        (fun h ↦ hdyx_not ⟨H'.paDartSymm w, h⟩)]
      exact expandDartIncl_symm hxy S_x w
    · rw [extendPerm_apply_not_mem _ _ _ hd]
      have hd' : d ∈ (Set.range ι)ᶜ := hd
      rw [hcompl] at hd'
      rcases hd' with rfl | rfl
      · rw [Equiv.swap_apply_left]; rfl
      · rw [Equiv.swap_apply_right]; rfl
  have hrot : (expandVertexMap M₁ hxy u_x u_y hux huy hne).rot =
      Equiv.swap d_xy d_yx * Equiv.swap (ι u_y) d_yx * Equiv.swap (ι u_x) d_xy *
        extendPerm ι hι M₁.rot := by
    dsimp only [expandVertexMap]
    convert rfl
  have hconj : Equiv.swap d_xy d_yx * Equiv.swap (ι u_y) d_yx * Equiv.swap (ι u_x) d_xy *
      Equiv.swap d_xy d_yx = Equiv.swap (ι u_y) d_xy * Equiv.swap (ι u_x) d_yx := by
    have h12 : ι u_x ≠ ι u_y := fun h ↦ hne (hι h)
    have h13 : ι u_x ≠ d_xy := fun h ↦ hdxy_not ⟨u_x, h⟩
    have h14 : ι u_x ≠ d_yx := fun h ↦ hdyx_not ⟨u_x, h⟩
    have h23 : ι u_y ≠ d_xy := fun h ↦ hdxy_not ⟨u_y, h⟩
    have h24 : ι u_y ≠ d_yx := fun h ↦ hdyx_not ⟨u_y, h⟩
    have h34 : d_xy ≠ d_yx := fun h ↦ hxy (congrArg (fun d ↦ d.fst) h)
    apply Equiv.Perm.ext
    intro z
    simp only [Equiv.Perm.mul_apply]
    by_cases hz1 : z = ι u_x
    · subst hz1
      rw [Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h23.symm h34, Equiv.swap_apply_left,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h24.symm h34.symm]
    by_cases hz2 : z = ι u_y
    · subst hz2
      rw [Equiv.swap_apply_of_ne_of_ne h23 h24, Equiv.swap_apply_of_ne_of_ne h12.symm h23,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h12.symm h24, Equiv.swap_apply_left]
    by_cases hz3 : z = d_xy
    · subst hz3
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h14.symm h34.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h23 h24,
        Equiv.swap_apply_of_ne_of_ne h13.symm h34, Equiv.swap_apply_right]
    by_cases hz4 : z = d_yx
    · subst hz4
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h12 h14, Equiv.swap_apply_of_ne_of_ne h13 h14,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h12 h13]
    rw [Equiv.swap_apply_of_ne_of_ne hz3 hz4, Equiv.swap_apply_of_ne_of_ne hz1 hz3,
      Equiv.swap_apply_of_ne_of_ne hz2 hz4, Equiv.swap_apply_of_ne_of_ne hz3 hz4,
      Equiv.swap_apply_of_ne_of_ne hz1 hz4, Equiv.swap_apply_of_ne_of_ne hz2 hz3]
  have hcomm := extendPerm_comm_swap_of_not_mem hι M₁.rot hdxy_not hdyx_not
  let a := Equiv.swap d_xy d_yx * Equiv.swap (ι u_y) d_yx * Equiv.swap (ι u_x) d_xy
  let eR := extendPerm ι hι M₁.rot
  let eS := extendPerm ι hι (paDartSymm H')
  change (expandVertexMap M₁ hxy u_x u_y hux huy hne).rot * paDartSymm G₀ =
    Equiv.swap (ι u_y) d_xy * Equiv.swap (ι u_x) d_yx * extendPerm ι hι M₁.facePerm
  have h1 : (expandVertexMap M₁ hxy u_x u_y hux huy hne).rot = a * eR := hrot
  have h2 : paDartSymm G₀ = Equiv.swap d_xy d_yx * eS := hτ
  have h3 : eR * Equiv.swap d_xy d_yx = Equiv.swap d_xy d_yx * eR := hcomm
  have h4 : eR * eS = extendPerm ι hι M₁.facePerm :=
    extendPerm_mul ι hι M₁.rot (paDartSymm H')
  have h5 : a * Equiv.swap d_xy d_yx = Equiv.swap (ι u_y) d_xy * Equiv.swap (ι u_x) d_yx := hconj
  rw [h1, h2]
  calc (a * eR) * (Equiv.swap d_xy d_yx * eS)
      = a * ((eR * Equiv.swap d_xy d_yx) * eS) := by simp only [mul_assoc]
    _ = (a * Equiv.swap d_xy d_yx) * (eR * eS) := by rw [h3]; simp only [mul_assoc]
    _ = _ := by rw [h5, h4]

/-- **Sphericity is preserved under vertex expansion.** Expanding a vertex of a connected
spherical rotation map along two distinct incident darts produces a connected spherical map. -/
theorem RotationMap.IsSpherical.expandVertex {x y : V} {H' : SimpleGraph {v : V // v ≠ y}}
    [Finite V] {M₁ : RotationMap H'} (hconn : H'.Connected) (hM₁ : M₁.IsSpherical)
    (hxy : x ≠ y) (u_x u_y : H'.Dart)
    (hux : u_x.fst = ⟨x, hxy⟩) (huy : u_y.fst = ⟨x, hxy⟩) (hne : u_x ≠ u_y) :
    (expandVertexMap M₁ hxy u_x u_y hux huy hne).IsSpherical := by
  classical
  let _ : Finite H'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let S_x := expandArcSet M₁ hxy u_x u_y hux huy
  let G₀ := expandGraph H' hxy S_x
  let _ : Finite G₀.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let ι := expandDartIncl (H' := H') hxy S_x
  have hι := expandDartIncl_injective (H' := H') hxy S_x
  let d_xy : G₀.Dart := ⟨(x, y), Or.inl ⟨rfl, rfl⟩⟩
  let d_yx : G₀.Dart := ⟨(y, x), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hdne : d_xy ≠ d_yx := fun h ↦ hxy (congrArg (fun d ↦ d.fst) h)
  have hcompl := compl_range_expandDartIncl (H' := H') hxy S_x
  have hdxy_not : d_xy ∉ Set.range ι := not_mem_range_expandDartIncl_xy hxy S_x
  have hdyx_not : d_yx ∉ Set.range ι := not_mem_range_expandDartIncl_yx hxy S_x
  -- Prove G₀.Connected from H'.Connected
  have hconn0 : G₀.Connected := by
    have hxy_r : G₀.Reachable x y := Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    have hstep : ∀ a b : {v : V // v ≠ y}, H'.Adj a b → G₀.Reachable a.1 b.1 := by
      intro a b hab
      by_cases ha : a.1 = x
      · by_cases hb_mem : b ∈ S_x
        · exact Adj.reachable (Or.inr (Or.inr (Or.inl ⟨a.2, b.2, hab, fun _ ↦ hb_mem,
            fun hbx ↦ (H'.ne_of_adj hab (Subtype.ext (ha.trans hbx.symm))).elim⟩)))
        · have haz : a = ⟨x, hxy⟩ := Subtype.ext ha
          rw [ha]
          exact hxy_r.trans (Adj.reachable (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, b.2, haz ▸ hab, hb_mem⟩)))))
      · by_cases hb : b.1 = x
        · by_cases ha_mem : a ∈ S_x
          · exact Adj.reachable (Or.inr (Or.inr (Or.inl ⟨a.2, b.2, hab,
              fun hax ↦ (ha hax).elim, fun _ ↦ ha_mem⟩)))
          · have hbz : b = ⟨x, hxy⟩ := Subtype.ext hb
            rw [hb]
            exact (Adj.reachable (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨rfl, a.2, (hbz ▸ hab).symm, ha_mem⟩))))).trans hxy_r.symm
        · exact Adj.reachable (Or.inr (Or.inr (Or.inl ⟨a.2, b.2, hab,
            fun hax ↦ (ha hax).elim, fun hbx ↦ (hb hbx).elim⟩)))
    have hreach_sub : ∀ a b : {v : V // v ≠ y}, G₀.Reachable a.1 b.1 := by
      intro a b
      obtain ⟨p⟩ := hconn a b
      induction p with
      | nil => exact Reachable.refl _
      | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨x⟩ }
    by_cases hu : u = y <;> by_cases hv : v = y
    · subst hu hv; exact Reachable.refl _
    · subst hu; exact hxy_r.symm.trans (hreach_sub ⟨x, hxy⟩ ⟨v, hv⟩)
    · subst hv; exact (hreach_sub ⟨u, hu⟩ ⟨x, hxy⟩).trans hxy_r
    · exact hreach_sub ⟨u, hu⟩ ⟨v, hv⟩
  let _ : Nonempty H'.Dart := ⟨u_x⟩
  let _ : Nonempty G₀.Dart := ⟨d_xy⟩
  rw [RotationMap.isSpherical_iff_of_connected _ hconn] at hM₁
  rw [RotationMap.isSpherical_iff_of_connected _ hconn0]
  have hcard := natCard_eq_add_two_of_compl_pair hι hdne hcompl
  -- 1. orbitCount of rot increases by 1
  let ρ₁ := extendPerm ι hι M₁.rot
  let ρa := Equiv.swap (ι u_x) d_xy * ρ₁
  let ρm := Equiv.swap (ι u_y) d_yx * ρa
  have hρ₁_c := orbitCount_extendPerm_compl_pair hι hdne hcompl M₁.rot
  have hρa_c : orbitCount ρa + 1 = orbitCount ρ₁ :=
    orbitCount_swap_mul_add_one_of_not_sameCycle
      (not_sameCycle_extendPerm_of_not_mem hι hdxy_not u_x)
  have hρa_sc_xy : ρa.SameCycle (ι u_x) d_xy :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      ⟨1, Nat.one_pos, by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt] using
          extendPerm_apply_not_mem ι hι M₁.rot hdxy_not⟩
      (not_sameCycle_extendPerm_of_not_mem hι hdxy_not u_x)
  have hρa_dyx : ρa d_yx = d_yx := by
    change Equiv.swap (ι u_x) d_xy (ρ₁ d_yx) = d_yx
    rw [extendPerm_apply_not_mem _ _ _ hdyx_not]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdyx_not ⟨u_x, h.symm⟩) hdne.symm
  have hρa_not : ¬ ρa.SameCycle (ι u_y) d_yx :=
    not_sameCycle_of_apply_eq hρa_dyx fun h ↦ hdyx_not ⟨u_y, h⟩
  have hρm_c : orbitCount ρm + 1 = orbitCount ρa :=
    orbitCount_swap_mul_add_one_of_not_sameCycle hρa_not
  have hρm_sc_yx : ρm.SameCycle (ι u_y) d_yx :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      ⟨1, Nat.one_pos, by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hρa_dyx⟩
      hρa_not
  have hρm_sc_d : ρm.SameCycle d_xy d_yx := by
    have huxuy : ρ₁.SameCycle (ι u_x) (ι u_y) :=
      (sameCycle_extendPerm_iff hι).mpr (M₁.sameCycle_rot (hux.trans huy.symm))
    have h1 : ρa.SameCycle d_xy (ι u_y) :=
      hρa_sc_xy.symm.trans (hρa_sc_xy.swap_mul_of_sameCycle huxuy)
    exact (hρm_sc_yx.swap_mul_of_sameCycle h1).trans hρm_sc_yx
  have hρ₂_c : orbitCount (expandVertexMap M₁ hxy u_x u_y hux huy hne).rot =
      orbitCount ρm + 1 := by
    have hrot_eq : (expandVertexMap M₁ hxy u_x u_y hux huy hne).rot =
        Equiv.swap d_xy d_yx * ρm := by
      dsimp only [expandVertexMap, ρm, ρa, ρ₁]
      convert (by simp only [mul_assoc] :
        Equiv.swap d_xy d_yx * Equiv.swap (ι u_y) d_yx * Equiv.swap (ι u_x) d_xy *
            extendPerm ι hι M₁.rot =
          Equiv.swap d_xy d_yx * (Equiv.swap (ι u_y) d_yx * (Equiv.swap (ι u_x) d_xy *
            extendPerm ι hι M₁.rot)))
    rw [hrot_eq]
    exact orbitCount_swap_mul_of_sameCycle hdne hρm_sc_d
  -- 2. orbitCount of paDartSymm increases by 1
  have hτ_eq : paDartSymm G₀ = Equiv.swap d_xy d_yx * extendPerm ι hι (paDartSymm H') := by
    apply Equiv.Perm.ext
    intro d
    simp only [Equiv.Perm.mul_apply]
    by_cases hd : d ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := hd
      rw [extendPerm_apply_image, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hdxy_not ⟨H'.paDartSymm w, h⟩)
        (fun h ↦ hdyx_not ⟨H'.paDartSymm w, h⟩)]
      exact expandDartIncl_symm hxy S_x w
    · rw [extendPerm_apply_not_mem _ _ _ hd]
      have hd' : d ∈ (Set.range ι)ᶜ := hd
      rw [hcompl] at hd'
      rcases hd' with rfl | rfl
      · rw [Equiv.swap_apply_left]; rfl
      · rw [Equiv.swap_apply_right]; rfl
  have hτ_ext := orbitCount_extendPerm_compl_pair hι hdne hcompl (paDartSymm H')
  have hτ_not : ¬ (extendPerm ι hι (paDartSymm H')).SameCycle d_xy d_yx := by
    rw [sameCycle_extendPerm_not_mem_iff hι hdxy_not]; exact hdne
  have hτ_c : orbitCount (paDartSymm G₀) + 1 =
      orbitCount (extendPerm ι hι (paDartSymm H')) := by
    rw [hτ_eq]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hτ_not
  -- 3. orbitCount of facePerm is unchanged
  let φ₁ := extendPerm ι hι M₁.facePerm
  let φ₂ := Equiv.swap (ι u_x) d_yx * φ₁
  have hφ₁_c := orbitCount_extendPerm_compl_pair hι hdne hcompl M₁.facePerm
  have hφ₂_c : orbitCount φ₂ + 1 = orbitCount φ₁ :=
    orbitCount_swap_mul_add_one_of_not_sameCycle
      (not_sameCycle_extendPerm_of_not_mem hι hdyx_not u_x)
  have hφ₂_dxy : φ₂ d_xy = d_xy := by
    change Equiv.swap (ι u_x) d_yx (φ₁ d_xy) = d_xy
    rw [extendPerm_apply_not_mem _ _ _ hdxy_not]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdxy_not ⟨u_x, h.symm⟩) hdne
  have hφ₂_not : ¬ φ₂.SameCycle (ι u_y) d_xy :=
    not_sameCycle_of_apply_eq hφ₂_dxy fun h ↦ hdxy_not ⟨u_y, h⟩
  have hφ₃_c : orbitCount (expandVertexMap M₁ hxy u_x u_y hux huy hne).facePerm + 1 =
      orbitCount φ₂ := by
    have hfeq := expandVertexMap_facePerm_eq M₁ hxy u_x u_y hux huy hne
    rw [hfeq, mul_assoc]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hφ₂_not
  dsimp only [G₀, ι, ρ₁, ρa, ρm, φ₁, φ₂] at *
  omega

/-- Key face-incidence properties of `expandVertexMap`: `facePerm` sends `d_xy ↦ ι u_y` and
`d_yx ↦ ι u_x`, and `d_xy, d_yx` lie on distinct faces whenever `u_x, u_y` did in `M₁`. -/
lemma expandVertexMap_faces_spec {x y : V} {H' : SimpleGraph {v : V // v ≠ y}} [Finite V]
    (M₁ : RotationMap H') (hxy : x ≠ y) (u_x u_y : H'.Dart)
    (hux : u_x.fst = ⟨x, hxy⟩) (huy : u_y.fst = ⟨x, hxy⟩) (hne : u_x ≠ u_y) :
    let S_x := expandArcSet M₁ hxy u_x u_y hux huy
    let ι := expandDartIncl (H' := H') hxy S_x
    let M₂ := expandVertexMap M₁ hxy u_x u_y hux huy hne
    let d_xy : (expandGraph H' hxy S_x).Dart := ⟨(x, y), Or.inl ⟨rfl, rfl⟩⟩
    let d_yx : (expandGraph H' hxy S_x).Dart := ⟨(y, x), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    M₂.facePerm d_xy = ι u_y ∧ M₂.facePerm d_yx = ι u_x ∧
      (¬ M₁.facePerm.SameCycle u_x u_y → ¬ M₂.facePerm.SameCycle d_xy d_yx) := by
  classical
  let S_x := expandArcSet M₁ hxy u_x u_y hux huy
  let G₀ := expandGraph H' hxy S_x
  let ι := expandDartIncl (H' := H') hxy S_x
  have hι := expandDartIncl_injective (H' := H') hxy S_x
  let M₂ := expandVertexMap M₁ hxy u_x u_y hux huy hne
  let d_xy : G₀.Dart := ⟨(x, y), Or.inl ⟨rfl, rfl⟩⟩
  let d_yx : G₀.Dart := ⟨(y, x), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hdne : d_xy ≠ d_yx := fun h ↦ hxy (congrArg (fun d ↦ d.fst) h)
  have hcompl := compl_range_expandDartIncl (H' := H') hxy S_x
  have hdxy_not : d_xy ∉ Set.range ι := not_mem_range_expandDartIncl_xy hxy S_x
  have hdyx_not : d_yx ∉ Set.range ι := not_mem_range_expandDartIncl_yx hxy S_x
  have hfeq := expandVertexMap_facePerm_eq M₁ hxy u_x u_y hux huy hne
  have h1 : M₂.facePerm d_xy = ι u_y := by
    change (expandVertexMap M₁ hxy u_x u_y hux huy hne).facePerm d_xy = ι u_y
    rw [hfeq]
    simp only [Equiv.Perm.mul_apply]
    change Equiv.swap (ι u_y) d_xy (Equiv.swap (ι u_x) d_yx
      (extendPerm ι hι M₁.facePerm d_xy)) = ι u_y
    rw [extendPerm_apply_not_mem _ _ _ hdxy_not,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdxy_not ⟨u_x, h.symm⟩) hdne,
      Equiv.swap_apply_right]
  have h2 : M₂.facePerm d_yx = ι u_x := by
    change (expandVertexMap M₁ hxy u_x u_y hux huy hne).facePerm d_yx = ι u_x
    rw [hfeq]
    simp only [Equiv.Perm.mul_apply]
    change Equiv.swap (ι u_y) d_xy (Equiv.swap (ι u_x) d_yx
      (extendPerm ι hι M₁.facePerm d_yx)) = ι u_x
    rw [extendPerm_apply_not_mem _ _ _ hdyx_not, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (hι h)) (fun h ↦ hdxy_not ⟨u_x, h⟩)
  refine ⟨h1, h2, fun hnot hsc ↦ ?_⟩
  have hsc_u : M₂.facePerm.SameCycle (ι u_x) (ι u_y) :=
    Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm ⟨1, by simpa using h2⟩)
      (hsc.symm.trans ⟨1, by simpa using h1⟩)
  let φ₁ := extendPerm ι hι M₁.facePerm
  let φ₂ := Equiv.swap (ι u_x) d_yx * φ₁
  have hφ₂_dxy : φ₂ d_xy = d_xy := by
    change Equiv.swap (ι u_x) d_yx (φ₁ d_xy) = d_xy
    rw [extendPerm_apply_not_mem _ _ _ hdxy_not]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdxy_not ⟨u_x, h.symm⟩) hdne
  rw [show M₂.facePerm = Equiv.swap (ι u_y) d_xy * φ₂ by rw [hfeq, mul_assoc]] at hsc_u
  have hsc2 := (sameCycle_swap_mul_fixed_iff hφ₂_dxy (fun h ↦ hdxy_not ⟨u_y, h⟩)
    (fun h ↦ hdxy_not ⟨u_x, h⟩) (fun h ↦ hdxy_not ⟨u_y, h⟩)).mp hsc_u
  have hsc1 :=
    (sameCycle_swap_mul_fixed_iff (extendPerm_apply_not_mem ι hι M₁.facePerm hdyx_not)
    (fun h ↦ hdyx_not ⟨u_x, h⟩) (fun h ↦ hdyx_not ⟨u_x, h⟩)
    (fun h ↦ hdyx_not ⟨u_y, h⟩)).mp hsc2
  exact hnot ((sameCycle_extendPerm_iff hι).mp hsc1)

end ContractAndExpand

section SuppressVertex

variable {V : Type u}

/-- Canonical injection of darts from `contractEdgeSubtype G v w` into `G` when `w` has degree 2
with non-adjacent neighbors `u ≠ v`. Its range is `{d : G.Dart | d.fst ≠ w}`. -/
noncomputable def suppressDartIncl {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    (contractEdgeSubtype G v w).Dart → G.Dart := by
  classical
  intro d
  by_cases h1 : d.fst.1 = u ∧ d.snd.1 = v
  · exact ⟨(u, w), hu.symm⟩
  · by_cases h2 : d.fst.1 = v ∧ d.snd.1 = u
    · exact ⟨(v, w), hv.symm⟩
    · refine ⟨(d.fst.1, d.snd.1), ?_⟩
      rcases d.adj.2 with hadj | ⟨hfv, hws⟩ | ⟨hsv, hwf⟩
      · exact hadj
      · rcases hdeg d.snd.1 hws with hs | hs
        · exact (h2 ⟨hfv, hs⟩).elim
        · exact (d.adj.1 (Subtype.ext (hfv.trans hs.symm))).elim
      · rcases hdeg d.fst.1 hwf.symm with hf | hf
        · exact (h1 ⟨hf, hsv⟩).elim
        · exact (d.adj.1 (Subtype.ext (hf.trans hsv.symm))).elim

lemma suppressDartIncl_toProd_uv {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    {d : (contractEdgeSubtype G v w).Dart} (h1 : d.fst.1 = u) (h2 : d.snd.1 = v) :
    (suppressDartIncl hu hv hdeg d).toProd = (u, w) := by
  classical
  unfold suppressDartIncl
  split_ifs with hc1
  · rfl
  · exact (hc1 ⟨h1, h2⟩).elim
  · exact (hc1 ⟨h1, h2⟩).elim

lemma suppressDartIncl_toProd_vu {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    {d : (contractEdgeSubtype G v w).Dart} (h1 : d.fst.1 = v) (h2 : d.snd.1 = u) :
    (suppressDartIncl hu hv hdeg d).toProd = (v, w) := by
  classical
  unfold suppressDartIncl
  split_ifs with hc1 hc2
  · exact (huv_ne (hc1.1.symm.trans h1)).elim
  · rfl
  · exact (hc2 ⟨h1, h2⟩).elim

lemma suppressDartIncl_toProd_other {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    {d : (contractEdgeSubtype G v w).Dart}
    (h1 : ¬ (d.fst.1 = u ∧ d.snd.1 = v)) (h2 : ¬ (d.fst.1 = v ∧ d.snd.1 = u)) :
    (suppressDartIncl hu hv hdeg d).toProd = (d.fst.1, d.snd.1) := by
  classical
  unfold suppressDartIncl
  split_ifs
  rfl

lemma suppressDartIncl_fst {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) (d : (contractEdgeSubtype G v w).Dart) :
    (suppressDartIncl hu hv hdeg d).fst = d.fst.1 := by
  classical
  unfold suppressDartIncl
  split_ifs with h1 h2
  · exact h1.1.symm
  · exact h2.1.symm
  · rfl

lemma suppressDartIncl_injective {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    Function.Injective (suppressDartIncl hu hv hdeg) := by
  classical
  intro d₁ d₂ heq
  have hf : d₁.fst = d₂.fst := Subtype.ext
    ((suppressDartIncl_fst hu hv hdeg d₁).symm.trans
      ((congrArg (fun d ↦ d.fst) heq).trans (suppressDartIncl_fst hu hv hdeg d₂)))
  have hs : (suppressDartIncl hu hv hdeg d₁).snd =
      (suppressDartIncl hu hv hdeg d₂).snd := congrArg (fun d ↦ d.snd) heq
  have hrec_snd : ∀ d : (contractEdgeSubtype G v w).Dart,
      d.snd.1 = if (suppressDartIncl hu hv hdeg d).snd = w then
        (if d.fst.1 = u then v else u) else (suppressDartIncl hu hv hdeg d).snd := by
    intro d
    by_cases h1 : d.fst.1 = u ∧ d.snd.1 = v
    · rw [suppressDartIncl_toProd_uv hu hv hdeg h1.1 h1.2]
      simp [h1.1, h1.2]
    · by_cases h2 : d.fst.1 = v ∧ d.snd.1 = u
      · rw [suppressDartIncl_toProd_vu hu hv huv_ne hdeg h2.1 h2.2]
        simp [h2.1, h2.2, huv_ne.symm]
      · rw [suppressDartIncl_toProd_other hu hv hdeg h1 h2]
        simp [d.snd.2]
  have hsnd : d₁.snd = d₂.snd := by
    apply Subtype.ext
    rw [hrec_snd d₁, hrec_snd d₂, hs, congrArg Subtype.val hf]
  exact Dart.ext _ _ (Prod.ext hf hsnd)

lemma compl_range_suppressDartIncl {G : SimpleGraph V} {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    (Set.range (suppressDartIncl hu hv hdeg))ᶜ =
      {⟨(w, u), hu⟩, ⟨(w, v), hv⟩} := by
  classical
  ext d
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hfw : d.fst = w
    · rcases hdeg d.snd (hfw ▸ d.adj) with hsu | hsv
      · left; exact Dart.ext _ _ (Prod.ext hfw hsu)
      · right; exact Dart.ext _ _ (Prod.ext hfw hsv)
    · exfalso
      by_cases hsw : d.snd = w
      · rcases hdeg d.fst (hsw ▸ d.adj).symm with hfu | hfv
        · let d₀ : (contractEdgeSubtype G v w).Dart :=
            ⟨(⟨u, hu.ne.symm⟩, ⟨v, hv.ne.symm⟩),
              ⟨fun h' ↦ huv_ne (congrArg Subtype.val h'),
               Or.inr (Or.inr ⟨rfl, hu.symm⟩)⟩⟩
          refine h ⟨d₀, Dart.ext _ _ ?_⟩
          rw [suppressDartIncl_toProd_uv hu hv hdeg rfl rfl]
          exact Prod.ext hfu.symm hsw.symm
        · let d₀ : (contractEdgeSubtype G v w).Dart :=
            ⟨(⟨v, hv.ne.symm⟩, ⟨u, hu.ne.symm⟩),
              ⟨fun h' ↦ huv_ne.symm (congrArg Subtype.val h'),
               Or.inr (Or.inl ⟨rfl, hu⟩)⟩⟩
          refine h ⟨d₀, Dart.ext _ _ ?_⟩
          rw [suppressDartIncl_toProd_vu hu hv huv_ne hdeg rfl rfl]
          exact Prod.ext hfv.symm hsw.symm
      · let d₀ : (contractEdgeSubtype G v w).Dart :=
          ⟨(⟨d.fst, hfw⟩, ⟨d.snd, hsw⟩),
            ⟨fun h' ↦ G.ne_of_adj d.adj (congrArg Subtype.val h'), Or.inl d.adj⟩⟩
        refine h ⟨d₀, Dart.ext _ _ ?_⟩
        exact suppressDartIncl_toProd_other hu hv hdeg
          (fun hc ↦ huv_nadj (by have h1 : d.fst = u := hc.1; have h2 : d.snd = v := hc.2
                                 exact h1 ▸ h2 ▸ d.adj))
          (fun hc ↦ huv_nadj (by have h1 : d.fst = v := hc.1; have h2 : d.snd = u := hc.2
                                 exact (h1 ▸ h2 ▸ d.adj).symm))
  · rintro (rfl | rfl) ⟨d', hd'⟩
    · exact d'.fst.2
        ((suppressDartIncl_fst hu hv hdeg d').symm.trans (congrArg (fun d ↦ d.fst) hd'))
    · exact d'.fst.2
        ((suppressDartIncl_fst hu hv hdeg d').symm.trans (congrArg (fun d ↦ d.fst) hd'))

/-- Suppressing a degree-2 vertex `w` with non-adjacent neighbors `u ≠ v` yields a rotation map
on `contractEdgeSubtype G v w` whose rotation at every vertex `x ≠ w` is the exact restriction of
`M.rot`. -/
noncomputable def suppressVertexMap {G : SimpleGraph V} (M : RotationMap G) {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    RotationMap (contractEdgeSubtype G v w) := by
  classical
  let ψ := suppressDartIncl hu hv hdeg
  have hψ := suppressDartIncl_injective hu hv huv_ne hdeg
  have hcompl := compl_range_suppressDartIncl hu hv huv_ne huv_nadj hdeg
  have hrange_iff : ∀ d : G.Dart, d ∈ Set.range ψ ↔ d.fst ≠ w := by
    intro d
    rw [← not_iff_not]
    have : d ∉ Set.range ψ ↔ d ∈ (Set.range ψ)ᶜ := Iff.rfl
    rw [this, hcompl]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_not]
    constructor
    · rintro (rfl | rfl) <;> rfl
    · intro hfw
      rcases hdeg d.snd (hfw ▸ d.adj) with hsu | hsv
      · left; exact Dart.ext _ _ (Prod.ext hfw hsu)
      · right; exact Dart.ext _ _ (Prod.ext hfw hsv)
  have hrot_range : ∀ d : G.Dart, M.rot d ∈ Set.range ψ ↔ d ∈ Set.range ψ := by
    intro d
    rw [hrange_iff, hrange_iff, M.fst_rot]
  let eψ : (contractEdgeSubtype G v w).Dart ≃ {d : G.Dart // d ∈ Set.range ψ} :=
    Equiv.ofInjective ψ hψ
  let ρ' : Equiv.Perm (contractEdgeSubtype G v w).Dart :=
    eψ.symm.permCongr (M.rot.subtypePerm hrot_range)
  have hρ'_eq : ∀ d, ψ (ρ' d) = M.rot (ψ d) := by
    intro d
    change (eψ (eψ.symm ⟨M.rot (eψ d).1, (hrot_range _).mpr (eψ d).2⟩)).1 = M.rot (ψ d)
    simp [eψ]
  have hρ'_zpow : ∀ (k : ℤ) d, ψ ((ρ' ^ k) d) = (M.rot ^ k) (ψ d) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro d; rfl
    | succ n ih =>
      intro d
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, hρ'_eq, ih,
        zpow_add, zpow_one, Equiv.Perm.mul_apply]
    | pred n ih =>
      intro d
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      apply M.rot.injective
      rw [← hρ'_eq, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply, ih]
  refine
    { rot := ρ'
      fst_rot := fun d ↦ by
        apply Subtype.ext
        have h1 : (ψ (ρ' d)).fst = (ρ' d).fst.1 := suppressDartIncl_fst hu hv hdeg (ρ' d)
        have h2 : (ψ d).fst = d.fst.1 := suppressDartIncl_fst hu hv hdeg d
        rw [← h1, hρ'_eq, M.fst_rot, h2]
      sameCycle_rot := fun {d₁ d₂} hfst ↦ by
        have h1 : (ψ d₁).fst = (ψ d₂).fst := by
          rw [suppressDartIncl_fst, suppressDartIncl_fst, hfst]
        obtain ⟨k, hk⟩ := M.sameCycle_rot h1
        exact ⟨k, hψ ((hρ'_zpow k d₁).trans hk)⟩ }

lemma suppressVertexMap_rot_spec {G : SimpleGraph V} (M : RotationMap G) {w u v : V}
    (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) (d : (contractEdgeSubtype G v w).Dart) :
    suppressDartIncl hu hv hdeg ((suppressVertexMap M hu hv huv_ne huv_nadj hdeg).rot d) =
      M.rot (suppressDartIncl hu hv hdeg d) := by
  classical
  dsimp only [suppressVertexMap]
  simp only [Equiv.permCongr_apply, Equiv.symm_symm]
  have hsub : ∀ y : Set.range (suppressDartIncl hu hv hdeg),
      suppressDartIncl hu hv hdeg
        ((Equiv.ofInjective (suppressDartIncl hu hv hdeg)
          (suppressDartIncl_injective hu hv huv_ne hdeg)).symm y) = y.1 := fun y ↦
    congrArg Subtype.val ((Equiv.ofInjective _ _).apply_symm_apply y)
  rw [hsub]
  rfl

/-- **Sphericity is preserved under suppressing a degree-2 vertex** in a connected spherical map. -/
theorem RotationMap.IsSpherical.suppressVertex {G : SimpleGraph V} [Finite V]
    {M : RotationMap G} (hconn : G.Connected) (hM : M.IsSpherical)
    {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v) :
    (suppressVertexMap M hu hv huv_ne huv_nadj hdeg).IsSpherical := by
  classical
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let G' := contractEdgeSubtype G v w
  let _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let M' := suppressVertexMap M hu hv huv_ne huv_nadj hdeg
  let ψ := suppressDartIncl hu hv hdeg
  have hψ := suppressDartIncl_injective hu hv huv_ne hdeg
  have hcompl := compl_range_suppressDartIncl hu hv huv_ne huv_nadj hdeg
  let d_wu : G.Dart := ⟨(w, u), hu⟩
  let d_wv : G.Dart := ⟨(w, v), hv⟩
  let d_uw : G.Dart := ⟨(u, w), hu.symm⟩
  let d_vw : G.Dart := ⟨(v, w), hv.symm⟩
  have hdw_ne : d_wu ≠ d_wv := fun h ↦ huv_ne (congrArg (fun d ↦ d.snd) h)
  have hdwu_not : d_wu ∉ Set.range ψ := by
    have : d_wu ∈ (Set.range ψ)ᶜ := by rw [hcompl]; simp [d_wu]
    exact this
  have hdwv_not : d_wv ∉ Set.range ψ := by
    have : d_wv ∈ (Set.range ψ)ᶜ := by rw [hcompl]; simp [d_wv]
    exact this
  -- G' is connected (via isomorphism with G.contractEdge s(v, w))
  have hconn' : G'.Connected := by
    have hc : (G.contractEdge s(v, w)).Connected := (hv.symm.connected_contractEdge_iff).mpr hconn
    exact (contractVertexIso hv.symm).connected_iff.mpr hc
  let d_uv : G'.Dart :=
    ⟨(⟨u, hu.ne.symm⟩, ⟨v, hv.ne.symm⟩),
      ⟨fun h ↦ huv_ne (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hu.symm⟩)⟩⟩
  let d_vu : G'.Dart := d_uv.symm
  let _ : Nonempty G.Dart := ⟨d_wu⟩
  let _ : Nonempty G'.Dart := ⟨d_uv⟩
  rw [RotationMap.isSpherical_iff_of_connected _ hconn] at hM
  rw [RotationMap.isSpherical_iff_of_connected _ hconn']
  have hcard := natCard_eq_add_two_of_compl_pair hψ hdw_ne hcompl
  have hM'_rot : ∀ x : G'.Dart, ψ (M'.rot x) = M.rot (ψ x) :=
    suppressVertexMap_rot_spec M hu hv huv_ne huv_nadj hdeg
  -- 1. M.rot swaps d_wu ↔ d_wv, so M.rot = swap d_wu d_wv * extendPerm ψ hψ M'.rot
  have hrot_wu : M.rot d_wu = d_wv := by
    have hfst : (M.rot d_wu).fst = w := M.fst_rot d_wu
    rcases hdeg (M.rot d_wu).snd (hfst ▸ (M.rot d_wu).adj) with h1 | h2
    · exfalso
      have heq : M.rot d_wu = d_wu := Dart.ext _ _ (Prod.ext hfst h1)
      exact not_sameCycle_of_apply_eq heq hdw_ne.symm
        (M.sameCycle_rot (d₁ := d_wv) (d₂ := d_wu) rfl)
    · exact Dart.ext _ _ (Prod.ext hfst h2)
  have hrot_wv : M.rot d_wv = d_wu := by
    have hfst : (M.rot d_wv).fst = w := M.fst_rot d_wv
    rcases hdeg (M.rot d_wv).snd (hfst ▸ (M.rot d_wv).adj) with h1 | h2
    · exact Dart.ext _ _ (Prod.ext hfst h1)
    · exfalso
      have heq : M.rot d_wv = d_wv := Dart.ext _ _ (Prod.ext hfst h2)
      exact hdw_ne (M.rot.injective (hrot_wu.trans heq.symm))
  have hrot_eq : M.rot = Equiv.swap d_wu d_wv * extendPerm ψ hψ M'.rot := by
    apply Equiv.Perm.ext
    intro d
    simp only [Equiv.Perm.mul_apply]
    by_cases hd : d ∈ Set.range ψ
    · obtain ⟨x, rfl⟩ := hd
      rw [extendPerm_apply_image, hM'_rot]
      have h1 : M.rot (ψ x) ≠ d_wu := fun h ↦ by
        have := congrArg (fun d ↦ d.fst) h
        rw [M.fst_rot, suppressDartIncl_fst] at this
        exact x.fst.2 this
      have h2 : M.rot (ψ x) ≠ d_wv := fun h ↦ by
        have := congrArg (fun d ↦ d.fst) h
        rw [M.fst_rot, suppressDartIncl_fst] at this
        exact x.fst.2 this
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rw [extendPerm_apply_not_mem _ _ _ hd]
      have hd' : d ∈ (Set.range ψ)ᶜ := hd
      rw [hcompl] at hd'
      rcases hd' with rfl | rfl
      · rw [Equiv.swap_apply_left]; exact hrot_wu
      · rw [Equiv.swap_apply_right]; exact hrot_wv
  have hrot_ext := orbitCount_extendPerm_compl_pair hψ hdw_ne hcompl M'.rot
  have hrot_not : ¬ (extendPerm ψ hψ M'.rot).SameCycle d_wu d_wv := by
    rw [sameCycle_extendPerm_not_mem_iff hψ hdwu_not]; exact hdw_ne
  have hrot_c : orbitCount M.rot + 1 = orbitCount (extendPerm ψ hψ M'.rot) := by
    rw [hrot_eq]; exact orbitCount_swap_mul_add_one_of_not_sameCycle hrot_not
  -- 2. orbitCount of paDartSymm decreases by 1 (edges = |D|/2)
  have heG := two_mul_card_edgeSet_eq_card_dart G
  have heG' := two_mul_card_edgeSet_eq_card_dart G'
  rw [← orbitCount_dartSymmPerm_eq_card_edgeSet] at heG heG'
  -- 3. M.facePerm = extendPerm ψ hψ M'.facePerm * swap d_uw d_wv * swap d_vw d_wu
  have hψ_duv : ψ d_uv = d_uw :=
    Dart.ext _ _ (suppressDartIncl_toProd_uv hu hv hdeg rfl rfl)
  have hψ_dvu : ψ d_vu = d_vw :=
    Dart.ext _ _ (suppressDartIncl_toProd_vu hu hv huv_ne hdeg rfl rfl)
  have hψ_symm : ∀ x : G'.Dart, x ≠ d_uv → x ≠ d_vu → (ψ x).symm = ψ x.symm := by
    intro x h1 h2
    have hx1 : ¬ (x.fst.1 = u ∧ x.snd.1 = v) := by
      rintro ⟨hf, hs⟩
      exact h1 (Dart.ext _ _ (Prod.ext (Subtype.ext hf) (Subtype.ext hs)))
    have hx2 : ¬ (x.fst.1 = v ∧ x.snd.1 = u) := by
      rintro ⟨hf, hs⟩
      exact h2 (Dart.ext _ _ (Prod.ext (Subtype.ext hf) (Subtype.ext hs)))
    apply Dart.ext
    change ((suppressDartIncl hu hv hdeg x).toProd.2, (suppressDartIncl hu hv hdeg x).toProd.1) =
      (suppressDartIncl hu hv hdeg x.symm).toProd
    rw [suppressDartIncl_toProd_other hu hv hdeg hx1 hx2,
      suppressDartIncl_toProd_other hu hv hdeg (d := x.symm)
        (fun hc ↦ hx2 ⟨hc.2, hc.1⟩) (fun hc ↦ hx1 ⟨hc.2, hc.1⟩)]
    rfl
  let φ' := extendPerm ψ hψ M'.facePerm
  have hface_eq : M.facePerm = φ' * Equiv.swap d_uw d_wv * Equiv.swap d_vw d_wu := by
    have hne_uw_vw : d_uw ≠ d_vw := fun h ↦ huv_ne (congrArg (fun d ↦ d.fst) h)
    have hne_uw_wu : d_uw ≠ d_wu := fun h ↦ hu.ne.symm (congrArg (fun d ↦ d.fst) h)
    have hne_uw_wv : d_uw ≠ d_wv := fun h ↦ hu.ne.symm (congrArg (fun d ↦ d.fst) h)
    have hne_vw_wu : d_vw ≠ d_wu := fun h ↦ hv.ne.symm (congrArg (fun d ↦ d.fst) h)
    have hne_vw_wv : d_vw ≠ d_wv := fun h ↦ hv.ne.symm (congrArg (fun d ↦ d.fst) h)
    apply Equiv.Perm.ext
    intro d
    simp only [Equiv.Perm.mul_apply]
    by_cases h1 : d = d_uw
    · subst h1
      rw [Equiv.swap_apply_of_ne_of_ne hne_uw_vw hne_uw_wu, Equiv.swap_apply_left,
        extendPerm_apply_not_mem _ _ _ hdwv_not]
      exact hrot_wu
    by_cases h2 : d = d_wv
    · subst h2
      rw [Equiv.swap_apply_of_ne_of_ne hne_vw_wv.symm hdw_ne.symm, Equiv.swap_apply_right,
        ← hψ_duv, extendPerm_apply_image]
      change M.rot d_vw = ψ (M'.rot d_vu)
      rw [hM'_rot, hψ_dvu]
    by_cases h3 : d = d_vw
    · subst h3
      rw [Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne_uw_wu.symm hdw_ne,
        extendPerm_apply_not_mem _ _ _ hdwu_not]
      exact hrot_wv
    by_cases h4 : d = d_wu
    · subst h4
      rw [Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hne_uw_vw.symm hne_vw_wv,
        ← hψ_dvu, extendPerm_apply_image]
      change M.rot d_uw = ψ (M'.rot d_uv)
      rw [hM'_rot, hψ_duv]
    rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hd_mem : d ∈ Set.range ψ := by
      by_contra hnot
      have hd' : d ∈ (Set.range ψ)ᶜ := hnot
      rw [hcompl] at hd'
      rcases hd' with rfl | rfl
      · exact h4 rfl
      · exact h2 rfl
    obtain ⟨x, rfl⟩ := hd_mem
    have hx1 : x ≠ d_uv := fun h ↦ h1 (by rw [h, hψ_duv])
    have hx2 : x ≠ d_vu := fun h ↦ h3 (by rw [h, hψ_dvu])
    rw [extendPerm_apply_image]
    change M.rot (ψ x).symm = ψ (M'.rot x.symm)
    rw [hM'_rot, hψ_symm x hx1 hx2]
  have hφ'_c := orbitCount_extendPerm_compl_pair hψ hdw_ne hcompl M'.facePerm
  have hne_uw_wv : d_uw ≠ d_wv := fun h ↦ hu.ne.symm (congrArg (fun d ↦ d.fst) h)
  have hne_vw_wu : d_vw ≠ d_wu := fun h ↦ hv.ne.symm (congrArg (fun d ↦ d.fst) h)
  have hstep1 : orbitCount (φ' * Equiv.swap d_uw d_wv) + 1 = orbitCount φ' :=
    orbitCount_mul_swap_add_one (extendPerm_apply_not_mem ψ hψ M'.facePerm hdwv_not) hne_uw_wv
  have hfix_wu : (φ' * Equiv.swap d_uw d_wv) d_wu = d_wu := by
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu.ne (congrArg (fun d ↦ d.fst) h)) hdw_ne,
      extendPerm_apply_not_mem _ _ _ hdwu_not]
  have hstep2 : orbitCount M.facePerm + 1 = orbitCount (φ' * Equiv.swap d_uw d_wv) := by
    rw [hface_eq]
    exact orbitCount_mul_swap_add_one hfix_wu hne_vw_wu
  dsimp only [M', ψ, φ', G'] at hM hcard hrot_ext hrot_c heG heG' hφ'_c hstep1 hstep2 ⊢
  omega

end SuppressVertex

end SimpleGraph
