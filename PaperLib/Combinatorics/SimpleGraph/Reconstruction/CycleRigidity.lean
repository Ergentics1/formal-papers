module

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
public import PaperLib.Combinatorics.SimpleGraph.PathCycleAut
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
public import PaperLib.Combinatorics.SimpleGraph.UnlabeledRootedTree.Unlabeled
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Finite Rooted-Tree Isomorphism Classes and Cycle Rigidity

This module develops two foundational structural tools for graph reconstruction on finite simple
graphs and unicyclic/cactus decompositions:

1. **Small quotient of finite rooted-tree isomorphism classes**
   (`SimpleGraph.FinRootedTreeIsoClass`): universe-independent quotient of finite rooted trees over
   canonical `Fin n` representatives up to `SimpleGraph.TreeRootedIso`, the universe-polymorphic
   classification map `SimpleGraph.IsTree.toFinRootedTreeIsoClass` with exact rooted-isomorphism
   equivalence `SimpleGraph.IsTree.toFinRootedTreeIsoClass_eq_iff`, lifted cardinality and height
   invariants, canonical equivalences to
   `Σ n : ℕ, Quotient (PaperLib.SimpleGraph.rootedTreeIsoFinSetoid n)` and
   `Σ n : ℕ, PaperLib.SimpleGraph.UnlabeledRootedTree n`, and benchmark separation on
   `pathGraph 3`.
2. **Anchor rigidity of cycles and chordless simple cycles**:
   three-point rigidity, antipode uniqueness, existence of a non-antipodal pair among any three
   vertices, and non-antipodal two-point rigidity on `cycleGraph n` (`3 ≤ n`) derived from
   `SimpleGraph.dihedralCycleGraphAutMulEquiv`
   (`PaperLib.Combinatorics.SimpleGraph.PathCycleAut`) and `SimpleGraph.dist_cycleGraph_eq_min`
   (`PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers`), sharpness witnesses on
   `cycleGraph 4`, and transport to arbitrary chordless `SimpleGraph.SimpleCycle`s.

## Main declarations

- `SimpleGraph.FinRootedTreeSigma`, `SimpleGraph.finRootedTreeSetoid`,
  `SimpleGraph.FinRootedTreeIsoClass`, `SimpleGraph.IsTree.toFinRootedTreeIsoClass`,
  `SimpleGraph.IsTree.toFinRootedTreeIsoClass_eq_iff`,
  `SimpleGraph.TreeRootedIso.toFinRootedTreeIsoClass_eq`,
  `SimpleGraph.treeRootedIsoEquivRootedTreeIso`,
  `SimpleGraph.finRootedTreeIsoClassEquivSigmaQuotient`,
  `SimpleGraph.finRootedTreeIsoClassEquivSigmaUnlabeled`: small quotient type of finite
  rooted-tree isomorphism classes, its universe-polymorphic universal property, and canonical
  identifications with `PaperLib.SimpleGraph.UnlabeledRootedTree`.
- `SimpleGraph.FinRootedTreeIsoClass.cardVerts`, `SimpleGraph.FinRootedTreeIsoClass.height`,
  `SimpleGraph.toFinRootedTreeIsoClass_pathGraph_three_zero_ne_one`,
  `SimpleGraph.toFinRootedTreeIsoClass_pathGraph_three_zero_eq_two`: well-defined vertex-count and
  geodesic-height invariants and concrete separation/equality benchmarks on `pathGraph 3`.
- `SimpleGraph.cycleGraph_aut_eq_refl_of_three_fixed`,
  `SimpleGraph.cycleGraph_iso_eq_of_three_eq`, `SimpleGraph.iso_cycleGraph_eq_of_three_eq`,
  `SimpleGraph.cycleGraph_eq_of_two_mul_dist_eq`,
  `SimpleGraph.cycleGraph_two_mul_dist_ne_of_ne`, `SimpleGraph.cycleGraph_two_mul_dist_ne_three`,
  `SimpleGraph.cycleGraph_aut_eq_refl_of_two_fixed`, `SimpleGraph.cycleGraph_iso_eq_of_two_eq`,
  `SimpleGraph.iso_cycleGraph_eq_of_two_eq`: three-point rigidity, antipode uniqueness, and
  non-antipodal two-point rigidity on `cycleGraph n`.
- `SimpleGraph.SimpleCycle.vertSet`, `SimpleGraph.SimpleCycle.mem_vertSet_ofWalk_iff`,
  `SimpleGraph.SimpleCycle.card_vertSet`, `SimpleGraph.SimpleCycle.IsChordless`,
  `SimpleGraph.SimpleCycle.nonempty_cycleGraph_iso_induce`,
  `SimpleGraph.SimpleCycle.IsChordless.induce_iso_eq_of_three_eq`,
  `SimpleGraph.SimpleCycle.IsChordless.induce_iso_eq_of_two_eq`,
  `SimpleGraph.two_mul_dist_cycleGraph_four_zero_two`,
  `SimpleGraph.dihedralCycleGraphAut_four_sr_zero_fixes_antipodal`: induced vertex sets and
  chordless rigidity transport for `SimpleCycle G`, together with sharpness benchmarks on
  `cycleGraph 4`.
-/

@[expose] public section

universe u v

namespace SimpleGraph

/-! ### 1. Small Quotient of Finite Rooted-Tree Isomorphism Classes -/

section FinRootedTreeIsoClass

/-- Small sigma carrier of canonical finite rooted trees `(T, o)` on `Fin n` (`n : ℕ`). -/
def FinRootedTreeSigma : Type :=
  Σ n : ℕ, {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}

/-- Definitional unfolding of `SimpleGraph.FinRootedTreeSigma`. -/
theorem finRootedTreeSigma_def :
    FinRootedTreeSigma = Σ n : ℕ, {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree} := rfl

/-- Rooted-tree isomorphism setoid on `SimpleGraph.FinRootedTreeSigma`. -/
def finRootedTreeSetoid : Setoid FinRootedTreeSigma where
  r x y := Nonempty (TreeRootedIso x.2.2 x.2.1.2 y.2.2 y.2.1.2)
  iseqv := ⟨fun x ↦ ⟨TreeRootedIso.refl x.2.2 x.2.1.2⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp, grind =]
theorem finRootedTreeSetoid_rel_iff (x y : FinRootedTreeSigma) :
    finRootedTreeSetoid x y ↔ Nonempty (TreeRootedIso x.2.2 x.2.1.2 y.2.2 y.2.1.2) := Iff.rfl

/-- Universe-independent `Type`-small quotient of isomorphism classes of finite rooted trees. -/
def FinRootedTreeIsoClass : Type :=
  Quotient finRootedTreeSetoid

/-- Definitional unfolding of `SimpleGraph.FinRootedTreeIsoClass`. -/
theorem finRootedTreeIsoClass_def :
    FinRootedTreeIsoClass = Quotient finRootedTreeSetoid := rfl

private noncomputable def toFinRootedTreeSigma {V : Type u} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : FinRootedTreeSigma :=
  ⟨Nat.card V, ⟨(T.comap (Finite.equivFin V).symm, Finite.equivFin V o),
    (Iso.comap (Finite.equivFin V).symm T).isTree_iff.mpr hT⟩⟩

private noncomputable def toFinRootedTreeSigmaIso {V : Type u} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    TreeRootedIso (toFinRootedTreeSigma hT o).2.2 (toFinRootedTreeSigma hT o).2.1.2 hT o :=
  ⟨Iso.comap (Finite.equivFin V).symm T, (Finite.equivFin V).symm_apply_apply o⟩

/-- Canonical `FinRootedTreeIsoClass` of any finite rooted tree `(T, hT, o)` on an arbitrary
finite vertex type `V`, obtained by pulling `T` back along `(Finite.equivFin V).symm`. -/
noncomputable def IsTree.toFinRootedTreeIsoClass {V : Type u} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : FinRootedTreeIsoClass :=
  Quotient.mk finRootedTreeSetoid
    ⟨Nat.card V, ⟨(T.comap (Finite.equivFin V).symm, Finite.equivFin V o),
      (Iso.comap (Finite.equivFin V).symm T).isTree_iff.mpr hT⟩⟩

/-- Definitional unfolding of `SimpleGraph.IsTree.toFinRootedTreeIsoClass`. -/
theorem IsTree.toFinRootedTreeIsoClass_def {V : Type u} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    hT.toFinRootedTreeIsoClass o =
      Quotient.mk finRootedTreeSetoid
        ⟨Nat.card V, ⟨(T.comap (Finite.equivFin V).symm, Finite.equivFin V o),
          (Iso.comap (Finite.equivFin V).symm T).isTree_iff.mpr hT⟩⟩ := rfl

/-- **Universal property of `FinRootedTreeIsoClass`**: two finite rooted trees (potentially in
distinct universes `u` and `v`) represent the same `FinRootedTreeIsoClass` if and only if they are
isomorphic as rooted trees. -/
@[simp, grind =]
theorem IsTree.toFinRootedTreeIsoClass_eq_iff {V : Type u} {W : Type v} [Finite V] [Finite W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (hT₁ : T₁.IsTree) (o₁ : V) (hT₂ : T₂.IsTree)
    (o₂ : W) :
    hT₁.toFinRootedTreeIsoClass o₁ = hT₂.toFinRootedTreeIsoClass o₂ ↔
      Nonempty (TreeRootedIso hT₁ o₁ hT₂ o₂) := by
  change Quotient.mk finRootedTreeSetoid (toFinRootedTreeSigma hT₁ o₁) =
    Quotient.mk finRootedTreeSetoid (toFinRootedTreeSigma hT₂ o₂) ↔ _
  rw [Quotient.eq, finRootedTreeSetoid_rel_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨((toFinRootedTreeSigmaIso hT₁ o₁).symm.trans e).trans
      (toFinRootedTreeSigmaIso hT₂ o₂)⟩,
    fun ⟨e⟩ ↦ ⟨((toFinRootedTreeSigmaIso hT₁ o₁).trans e).trans
      (toFinRootedTreeSigmaIso hT₂ o₂).symm⟩⟩

/-- Any rooted-tree isomorphism identifies the `FinRootedTreeIsoClass` invariants of its source
and target. -/
theorem TreeRootedIso.toFinRootedTreeIsoClass_eq {V : Type u} {W : Type v} [Finite V] [Finite W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} {hT₁ : T₁.IsTree} {o₁ : V} {hT₂ : T₂.IsTree}
    {o₂ : W} (e : TreeRootedIso hT₁ o₁ hT₂ o₂) :
    hT₁.toFinRootedTreeIsoClass o₁ = hT₂.toFinRootedTreeIsoClass o₂ :=
  (hT₁.toFinRootedTreeIsoClass_eq_iff o₁ hT₂ o₂).mpr ⟨e⟩

namespace FinRootedTreeIsoClass

/-- Every finite rooted-tree isomorphism class is realized by a rooted tree on `Fin n` for some
`n : ℕ`. -/
theorem exists_rep (c : FinRootedTreeIsoClass) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (o : Fin n),
      hT.toFinRootedTreeIsoClass o = c := by
  rcases Quotient.exists_rep c with ⟨x, rfl⟩
  exact ⟨x.1, x.2.1.1, x.2.2, x.2.1.2, Quotient.sound ⟨toFinRootedTreeSigmaIso x.2.2 x.2.1.2⟩⟩

/-- Number of vertices of a finite rooted-tree isomorphism class. -/
def cardVerts (c : FinRootedTreeIsoClass) : ℕ :=
  Quotient.liftOn c (fun x ↦ x.1) fun x y ⟨e⟩ ↦ by
    simpa only [Nat.card_fin] using Nat.card_congr e.toEquiv

/-- Definitional characterization of `FinRootedTreeIsoClass.cardVerts` on quotient elements. -/
theorem cardVerts_def (x : FinRootedTreeSigma) :
    cardVerts (Quotient.mk finRootedTreeSetoid x) = x.1 := rfl

/-- Evaluating `cardVerts` on `hT.toFinRootedTreeIsoClass o` recovers `Nat.card V`. -/
@[simp, grind =]
theorem cardVerts_toFinRootedTreeIsoClass {V : Type u} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    (hT.toFinRootedTreeIsoClass o).cardVerts = Nat.card V := rfl

/-- Every finite rooted-tree isomorphism class has at least one vertex. -/
theorem cardVerts_pos (c : FinRootedTreeIsoClass) : 0 < c.cardVerts := by
  obtain ⟨n, _, _, o, rfl⟩ := c.exists_rep
  have : Nonempty (Fin n) := ⟨o⟩
  simp only [cardVerts_toFinRootedTreeIsoClass, Nat.card_pos]

/-- Geodesic height of a finite rooted-tree isomorphism class. -/
noncomputable def height (c : FinRootedTreeIsoClass) : ℕ :=
  Quotient.liftOn c (fun x ↦ x.2.2.height x.2.1.2) fun _ _ ⟨e⟩ ↦ e.height_eq

/-- Definitional characterization of `FinRootedTreeIsoClass.height` on quotient elements. -/
theorem height_def (x : FinRootedTreeSigma) :
    height (Quotient.mk finRootedTreeSetoid x) = x.2.2.height x.2.1.2 := rfl

/-- Evaluating `height` on `hT.toFinRootedTreeIsoClass o` recovers `hT.height o`. -/
@[simp, grind =]
theorem height_toFinRootedTreeIsoClass {V : Type u} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    (hT.toFinRootedTreeIsoClass o).height = hT.height o :=
  (toFinRootedTreeSigmaIso hT o).height_eq

end FinRootedTreeIsoClass

/-- Equivalence identifying `SimpleGraph.TreeRootedIso` with `SimpleGraph.RootedTreeIso`. -/
def treeRootedIsoEquivRootedTreeIso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (o : V) (hH : H.IsTree) (o' : W) :
    TreeRootedIso hG o hH o' ≃ RootedTreeIso G o H o' where
  toFun e := ⟨e.toIso, e.map_root'⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence identifying `SimpleGraph.FinRootedTreeIsoClass` with
`Σ n : ℕ, Quotient (PaperLib.SimpleGraph.rootedTreeIsoFinSetoid n)`. -/
def finRootedTreeIsoClassEquivSigmaQuotient :
    FinRootedTreeIsoClass ≃ Σ n : ℕ, Quotient (PaperLib.SimpleGraph.rootedTreeIsoFinSetoid n) where
  toFun := Quotient.lift
    (fun x ↦ ⟨x.1, Quotient.mk (PaperLib.SimpleGraph.rootedTreeIsoFinSetoid x.1)
      (⟨x.2.1.1, x.2.2⟩, x.2.1.2)⟩)
    (fun ⟨n, ⟨⟨T₁, r₁⟩, h₁⟩⟩ ⟨m, ⟨⟨T₂, r₂⟩, h₂⟩⟩ ⟨e⟩ ↦ by
      obtain rfl : n = m := by simpa only [Nat.card_fin] using Nat.card_congr e.toEquiv
      exact congrArg (Sigma.mk n) (Quotient.sound ⟨⟨e.toIso, e.map_root'⟩⟩))
  invFun p := Quotient.liftOn p.2
    (fun q ↦ Quotient.mk finRootedTreeSetoid ⟨p.1, ⟨(q.1.1, q.2), q.1.2⟩⟩)
    (fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨⟨e.1, e.2⟩⟩)
  left_inv c := Quotient.inductionOn c fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl
  right_inv := fun ⟨_, q⟩ ↦ Quotient.inductionOn q fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Canonical equivalence identifying `SimpleGraph.FinRootedTreeIsoClass` with
`Σ n : ℕ, PaperLib.SimpleGraph.UnlabeledRootedTree n` via Edmonds' canonical labeling bijection. -/
noncomputable def finRootedTreeIsoClassEquivSigmaUnlabeled :
    FinRootedTreeIsoClass ≃ Σ n : ℕ, PaperLib.SimpleGraph.UnlabeledRootedTree n :=
  finRootedTreeIsoClassEquivSigmaQuotient.trans
    (Equiv.sigmaCongrRight fun n ↦
      (PaperLib.SimpleGraph.unlabeledRootedTreeEquivQuotient n).symm)

/-- **Benchmark separation on `pathGraph 3`**: rooting `pathGraph 3` at endpoint `0` and rooting
the same tree `pathGraph 3` at midpoint `1` yield distinct `FinRootedTreeIsoClass`es. -/
theorem toFinRootedTreeIsoClass_pathGraph_three_zero_ne_one :
    (isTree_pathGraph_add_one 2).toFinRootedTreeIsoClass 0 ≠
      (isTree_pathGraph_add_one 2).toFinRootedTreeIsoClass 1 := by
  rw [ne_eq, IsTree.toFinRootedTreeIsoClass_eq_iff]
  rintro ⟨e⟩
  have h01 : (pathGraph 3).Adj (e.symm 1) (e.symm 0) :=
    e.symm.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 0)
  have h12 : (pathGraph 3).Adj (e.symm 1) (e.symm 2) :=
    e.symm.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 2)
  rw [e.symm.map_root] at h01 h12
  have hadj0 : ∀ u : Fin 3, (pathGraph 3).Adj 0 u → u = 1 := by decide
  exact absurd (e.symm.injective ((hadj0 _ h01).trans (hadj0 _ h12).symm)) (by decide)

/-- **Benchmark symmetry on `pathGraph 3`**: rooting `pathGraph 3` at its two opposite endpoints
`0` and `2` yields the same `FinRootedTreeIsoClass`. -/
theorem toFinRootedTreeIsoClass_pathGraph_three_zero_eq_two :
    (isTree_pathGraph_add_one 2).toFinRootedTreeIsoClass 0 =
      (isTree_pathGraph_add_one 2).toFinRootedTreeIsoClass 2 := by
  rw [IsTree.toFinRootedTreeIsoClass_eq_iff]
  refine ⟨⟨⟨Equiv.swap (0 : Fin 3) 2, fun {a b} ↦ ?_⟩, Equiv.swap_apply_left 0 2⟩⟩
  fin_cases a <;> fin_cases b <;> decide

end FinRootedTreeIsoClass

/-! ### 2. Antipodal Uniqueness and Cycle Rigidity on `cycleGraph n` (`3 ≤ n`) -/

section CycleGraphRigidity

private lemma two_mul_val_mod_eq_or {n : ℕ} (u : Fin n) :
    (2 * u.val) % n = 2 * u.val ∨ (2 * u.val) % n + n = 2 * u.val := by
  have hu := u.isLt
  by_cases h : 2 * u.val < n
  · left; exact Nat.mod_eq_of_lt h
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma two_mul_val_mod_eq_of_zmod {n : ℕ} {u v : Fin n}
    (h : 2 * (u.val : ZMod n) = 2 * (v.val : ZMod n)) :
    (2 * u.val) % n = (2 * v.val) % n := by
  have hcast : ((2 * u.val : ℕ) : ZMod n) = ((2 * v.val : ℕ) : ZMod n) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast, ZMod.val_natCast] at hval

private lemma sub_val_of_ne {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    (x.val < y.val ∧ (y - x).val = y.val - x.val ∧ (x - y).val = n + x.val - y.val) ∨
      (y.val < x.val ∧ (x - y).val = x.val - y.val ∧ (y - x).val = n + y.val - x.val) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact Or.inl ⟨hlt, Fin.coe_sub_iff_le.mpr hlt.le, Fin.coe_sub_iff_lt.mpr hlt⟩
  · exact Or.inr ⟨hgt, Fin.coe_sub_iff_le.mpr hgt.le, Fin.coe_sub_iff_lt.mpr hgt⟩

/-- **Three-Point Automorphism Rigidity of `cycleGraph n`**: for `3 ≤ n`, any automorphism of
`cycleGraph n` fixing three pairwise distinct vertices is the identity `Iso.refl`. -/
theorem cycleGraph_aut_eq_refl_of_three_fixed {n : ℕ} (hn : 3 ≤ n)
    (φ : cycleGraph n ≃g cycleGraph n) {x₁ x₂ x₃ : Fin n}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hx₁ : φ x₁ = x₁) (hx₂ : φ x₂ = x₂) (hx₃ : φ x₃ = x₃) :
    φ = Iso.refl := by
  have : NeZero n := x₁.neZero
  let φ' : (cycleGraph n).Aut := φ
  obtain ⟨g, hg⟩ := (dihedralCycleGraphAutMulEquiv hn).surjective φ'
  rcases g with a | a
  · have ha : a = 0 := (dihedralCycleGraphAut_r_eq_self_iff hn a x₁).mp (by rw [hg]; exact hx₁)
    subst ha
    have hone : (DihedralGroup.r (0 : ZMod n) : DihedralGroup n) = 1 := rfl
    change φ' = 1
    rw [← hg, hone, map_one]
  · exfalso
    have ha₁ : a = 2 * (x₁.val : ZMod n) :=
      (dihedralCycleGraphAut_sr_eq_self_iff hn a x₁).mp (by rw [hg]; exact hx₁)
    have ha₂ : a = 2 * (x₂.val : ZMod n) :=
      (dihedralCycleGraphAut_sr_eq_self_iff hn a x₂).mp (by rw [hg]; exact hx₂)
    have ha₃ : a = 2 * (x₃.val : ZMod n) :=
      (dihedralCycleGraphAut_sr_eq_self_iff hn a x₃).mp (by rw [hg]; exact hx₃)
    have hm₁₂ := two_mul_val_mod_eq_of_zmod (ha₁.symm.trans ha₂)
    have hm₁₃ := two_mul_val_mod_eq_of_zmod (ha₁.symm.trans ha₃)
    have hv₁ := two_mul_val_mod_eq_or x₁
    have hv₂ := two_mul_val_mod_eq_or x₂
    have hv₃ := two_mul_val_mod_eq_or x₃
    have hne₁₂ := Fin.val_ne_of_ne h₁₂
    have hne₁₃ := Fin.val_ne_of_ne h₁₃
    have hne₂₃ := Fin.val_ne_of_ne h₂₃
    omega

/-- **Three-Point Isomorphism Rigidity from `cycleGraph n`**: for `3 ≤ n`, two graph isomorphisms
`φ₁, φ₂ : cycleGraph n ≃g G` agreeing on three pairwise distinct vertices are equal. -/
theorem cycleGraph_iso_eq_of_three_eq {W : Type u} {G : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (φ₁ φ₂ : cycleGraph n ≃g G) {x₁ x₂ x₃ : Fin n}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hx₁ : φ₁ x₁ = φ₂ x₁) (hx₂ : φ₁ x₂ = φ₂ x₂) (hx₃ : φ₁ x₃ = φ₂ x₃) :
    φ₁ = φ₂ := by
  have hid : φ₁.trans φ₂.symm = Iso.refl :=
    cycleGraph_aut_eq_refl_of_three_fixed hn (φ₁.trans φ₂.symm) h₁₂ h₁₃ h₂₃
      (by simp [hx₁]) (by simp [hx₂]) (by simp [hx₃])
  refine RelIso.ext fun x ↦ ?_
  have hx : φ₂.symm (φ₁ x) = x := DFunLike.congr_fun hid x
  exact φ₂.symm.injective (hx.trans (φ₂.symm_apply_apply x).symm)

/-- **Three-Point Isomorphism Rigidity into `cycleGraph n`**: for `3 ≤ n`, two graph isomorphisms
`φ₁, φ₂ : G ≃g cycleGraph n` agreeing on three pairwise distinct vertices of `W` are equal. -/
theorem iso_cycleGraph_eq_of_three_eq {W : Type u} {G : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (φ₁ φ₂ : G ≃g cycleGraph n) {v₁ v₂ v₃ : W}
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃)
    (hv₁ : φ₁ v₁ = φ₂ v₁) (hv₂ : φ₁ v₂ = φ₂ v₂) (hv₃ : φ₁ v₃ = φ₂ v₃) :
    φ₁ = φ₂ := by
  have hsymm : φ₁.symm = φ₂.symm :=
    cycleGraph_iso_eq_of_three_eq hn φ₁.symm φ₂.symm
      (φ₁.injective.ne h₁₂) (φ₁.injective.ne h₁₃) (φ₁.injective.ne h₂₃)
      (by rw [φ₁.symm_apply_apply, hv₁, φ₂.symm_apply_apply])
      (by rw [φ₁.symm_apply_apply, hv₂, φ₂.symm_apply_apply])
      (by rw [φ₁.symm_apply_apply, hv₃, φ₂.symm_apply_apply])
  refine RelIso.ext fun v ↦ ?_
  exact φ₁.symm.injective (by rw [φ₁.symm_apply_apply, hsymm, φ₂.symm_apply_apply])

/-- **Uniqueness of Antipodal Partner in `cycleGraph n` (`3 ≤ n`)**: each vertex `x : Fin n` has at
most one antipodal vertex `y` satisfying `2 * (cycleGraph n).dist x y = n`. -/
theorem cycleGraph_eq_of_two_mul_dist_eq {n : ℕ} (hn : 3 ≤ n) {x y z : Fin n}
    (hy : 2 * (cycleGraph n).dist x y = n) (hz : 2 * (cycleGraph n).dist x z = n) :
    y = z := by
  have : NeZero n := x.neZero
  rw [dist_cycleGraph_eq_min] at hy hz
  have hxy : x ≠ y := by
    rintro rfl; simp only [sub_self, Fin.val_zero, min_self, mul_zero] at hy; omega
  have hxz : x ≠ z := by
    rintro rfl; simp only [sub_self, Fin.val_zero, min_self, mul_zero] at hz; omega
  have hs₁ := sub_val_of_ne hxy
  have hs₂ := sub_val_of_ne hxz
  have hylt := y.isLt; have hzlt := z.isLt
  exact Fin.ext (by omega)

/-- For `3 ≤ n`, a vertex `x₁` cannot be simultaneously antipodal to two distinct vertices
`x₂ ≠ x₃` in `cycleGraph n`. -/
theorem cycleGraph_two_mul_dist_ne_of_ne {n : ℕ} (hn : 3 ≤ n) (x₁ : Fin n) {x₂ x₃ : Fin n}
    (h₂₃ : x₂ ≠ x₃) :
    2 * (cycleGraph n).dist x₁ x₂ ≠ n ∨ 2 * (cycleGraph n).dist x₁ x₃ ≠ n := by
  by_contra h
  push Not at h
  exact h₂₃ (cycleGraph_eq_of_two_mul_dist_eq hn h.1 h.2)

/-- **Existence of a Non-Antipodal Pair Among Three Vertices**: for `3 ≤ n` and any three vertices
`x₁, x₂, x₃ : Fin n` (in particular any three pairwise distinct vertices), at least one of the
three pairs `(x₁, x₂)`, `(x₁, x₃)`, `(x₂, x₃)` is non-antipodal (`2 * dist ≠ n`). -/
theorem cycleGraph_two_mul_dist_ne_three {n : ℕ} (hn : 3 ≤ n) (x₁ x₂ x₃ : Fin n) :
    2 * (cycleGraph n).dist x₁ x₂ ≠ n ∨
      2 * (cycleGraph n).dist x₁ x₃ ≠ n ∨
      2 * (cycleGraph n).dist x₂ x₃ ≠ n := by
  by_cases h₂₃ : x₂ = x₃
  · refine Or.inr (Or.inr ?_)
    rw [h₂₃, dist_self, mul_zero]; omega
  · rcases cycleGraph_two_mul_dist_ne_of_ne hn x₁ h₂₃ with h₁₂ | h₁₃
    · exact Or.inl h₁₂
    · exact Or.inr (Or.inl h₁₃)

/-- **Non-Antipodal Two-Point Automorphism Rigidity of `cycleGraph n`**: for `3 ≤ n`, if an
automorphism `φ : cycleGraph n ≃g cycleGraph n` fixes two distinct non-antipodal vertices `x ≠ y`
(`2 * (cycleGraph n).dist x y ≠ n`), then `φ = Iso.refl`. -/
theorem cycleGraph_aut_eq_refl_of_two_fixed {n : ℕ} (hn : 3 ≤ n)
    (φ : cycleGraph n ≃g cycleGraph n) {x y : Fin n} (hxy : x ≠ y)
    (hdist : 2 * (cycleGraph n).dist x y ≠ n) (hx : φ x = x) (hy : φ y = y) :
    φ = Iso.refl := by
  have : NeZero n := x.neZero
  let φ' : (cycleGraph n).Aut := φ
  obtain ⟨g, hg⟩ := (dihedralCycleGraphAutMulEquiv hn).surjective φ'
  rcases g with a | a
  · have ha : a = 0 := (dihedralCycleGraphAut_r_eq_self_iff hn a x).mp (by rw [hg]; exact hx)
    subst ha
    have hone : (DihedralGroup.r (0 : ZMod n) : DihedralGroup n) = 1 := rfl
    change φ' = 1
    rw [← hg, hone, map_one]
  · exfalso
    apply hdist
    rw [dist_cycleGraph_eq_min]
    have hax : a = 2 * (x.val : ZMod n) :=
      (dihedralCycleGraphAut_sr_eq_self_iff hn a x).mp (by rw [hg]; exact hx)
    have hay : a = 2 * (y.val : ZMod n) :=
      (dihedralCycleGraphAut_sr_eq_self_iff hn a y).mp (by rw [hg]; exact hy)
    have hm := two_mul_val_mod_eq_of_zmod (hax.symm.trans hay)
    have hvx := two_mul_val_mod_eq_or x
    have hvy := two_mul_val_mod_eq_or y
    have hsub := sub_val_of_ne hxy
    have hne := Fin.val_ne_of_ne hxy
    omega

/-- **Non-Antipodal Two-Point Isomorphism Rigidity from `cycleGraph n`**: for `3 ≤ n`, two
isomorphisms `φ₁, φ₂ : cycleGraph n ≃g G` agreeing on `x ≠ y` with
`2 * (cycleGraph n).dist x y ≠ n` are equal. -/
theorem cycleGraph_iso_eq_of_two_eq {W : Type u} {G : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (φ₁ φ₂ : cycleGraph n ≃g G) {x y : Fin n} (hxy : x ≠ y)
    (hdist : 2 * (cycleGraph n).dist x y ≠ n) (hx : φ₁ x = φ₂ x) (hy : φ₁ y = φ₂ y) :
    φ₁ = φ₂ := by
  have hid : φ₁.trans φ₂.symm = Iso.refl :=
    cycleGraph_aut_eq_refl_of_two_fixed hn (φ₁.trans φ₂.symm) hxy hdist
      (by simp [hx]) (by simp [hy])
  refine RelIso.ext fun z ↦ ?_
  have hz : φ₂.symm (φ₁ z) = z := DFunLike.congr_fun hid z
  exact φ₂.symm.injective (hz.trans (φ₂.symm_apply_apply z).symm)

/-- **Non-Antipodal Two-Point Isomorphism Rigidity into `cycleGraph n`**: for `3 ≤ n`, two
isomorphisms `φ₁, φ₂ : G ≃g cycleGraph n` agreeing on `u ≠ v` with `2 * G.dist u v ≠ n` are
equal. -/
theorem iso_cycleGraph_eq_of_two_eq {W : Type u} {G : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (φ₁ φ₂ : G ≃g cycleGraph n) {u v : W} (huv : u ≠ v) (hdist : 2 * G.dist u v ≠ n)
    (hu : φ₁ u = φ₂ u) (hv : φ₁ v = φ₂ v) :
    φ₁ = φ₂ := by
  have hdist' : 2 * (cycleGraph n).dist (φ₁ u) (φ₁ v) ≠ n := by rwa [φ₁.dist_eq u v]
  have hsymm : φ₁.symm = φ₂.symm :=
    cycleGraph_iso_eq_of_two_eq hn φ₁.symm φ₂.symm (φ₁.injective.ne huv) hdist'
      (by rw [φ₁.symm_apply_apply, hu, φ₂.symm_apply_apply])
      (by rw [φ₁.symm_apply_apply, hv, φ₂.symm_apply_apply])
  refine RelIso.ext fun w ↦ ?_
  exact φ₁.symm.injective (by rw [φ₁.symm_apply_apply, hsymm, φ₂.symm_apply_apply])

end CycleGraphRigidity

/-! ### 3. Transport to Arbitrary Chordless `SimpleCycle`s -/

namespace SimpleCycle

section VertSetAndRigidity

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Vertex set of an unoriented simple cycle `γ : SimpleCycle G`, consisting of all vertices
incident to at least one edge of `γ.edges`. -/
def vertSet (γ : SimpleCycle G) : Set V :=
  {v : V | ∃ e ∈ γ.edges, v ∈ e}

/-- Definitional unfolding of `SimpleGraph.SimpleCycle.vertSet`. -/
theorem vertSet_def (γ : SimpleCycle G) :
    γ.vertSet = {v : V | ∃ e ∈ γ.edges, v ∈ e} := rfl

@[grind =]
theorem mem_vertSet_iff (γ : SimpleCycle G) {v : V} :
    v ∈ γ.vertSet ↔ ∃ e ∈ γ.edges, v ∈ e := Iff.rfl

private lemma exists_mem_edges_of_cons {a b c : V} (h : G.Adj a b) (q : G.Walk b c) {v : V}
    (hv : v ∈ (Walk.cons h q).support) :
    ∃ e ∈ (Walk.cons h q).edges, v ∈ e := by
  simp only [Walk.support_cons, List.mem_cons] at hv
  rcases hv with rfl | hvq
  · exact ⟨s(v, b), by simp, by simp⟩
  · cases q with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hvq
      subst hvq; exact ⟨s(a, v), by simp, by simp⟩
    | cons h' q' =>
      obtain ⟨e, he, hve⟩ := exists_mem_edges_of_cons h' q' hvq
      exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

/-- For any closed cycle walk `c`, `v ∈ (ofWalk c hc).vertSet` if and only if `v ∈ c.support`. -/
@[simp, grind =]
theorem mem_vertSet_ofWalk_iff {u : V} (c : G.Walk u u) (hc : c.IsCycle) {v : V} :
    v ∈ (ofWalk c hc).vertSet ↔ v ∈ c.support := by
  rw [mem_vertSet_iff]
  constructor
  · rintro ⟨e, he, hve⟩
    rw [mem_edges_ofWalk_iff] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact c.fst_mem_support_of_mem_edges he
      · exact c.snd_mem_support_of_mem_edges he
  · intro hv
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | cons h q =>
      obtain ⟨e, he, hve⟩ := exists_mem_edges_of_cons h q hv
      exact ⟨e, (mem_edges_ofWalk_iff _ hc e).mpr he, hve⟩

private def ofWalkVertMap {u : V} (c : G.Walk u u) (hc : c.IsCycle) (i : Fin c.length) :
    (ofWalk c hc).vertSet :=
  ⟨c.getVert i.val, (mem_vertSet_ofWalk_iff c hc).mpr (c.getVert_mem_support i.val)⟩

private lemma bijective_ofWalkVertMap {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    Function.Bijective (ofWalkVertMap c hc) := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  refine ⟨fun i j hij ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have hi : i.val ≤ c.length - 1 := by have := i.isLt; omega
    have hj : j.val ≤ c.length - 1 := by have := j.isLt; omega
    exact Fin.ext (hc.getVert_injOn' hi hj (congrArg Subtype.val hij))
  · obtain ⟨k, hk_eq, hk_le⟩ :=
      Walk.mem_support_iff_exists_getVert.mp ((mem_vertSet_ofWalk_iff c hc).mp hv)
    by_cases hk : k < c.length
    · exact ⟨⟨k, hk⟩, Subtype.ext hk_eq⟩
    · have hkl : k = c.length := by omega
      subst hkl
      refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
      change c.getVert 0 = v
      rw [Walk.getVert_zero, ← Walk.getVert_length c, hk_eq]

/-- Finiteness of the vertex subtype `γ.vertSet` of any unoriented simple cycle `γ`. -/
instance instFiniteVertSet (γ : SimpleCycle G) : Finite γ.vertSet := by
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  exact Finite.of_surjective (ofWalkVertMap c hc) (bijective_ofWalkVertMap c hc).2

/-- The vertex cardinality `Nat.card γ.vertSet` of any simple cycle equals its edge length
`γ.length`. -/
@[grind =]
theorem card_vertSet (γ : SimpleCycle G) : Nat.card γ.vertSet = γ.length := by
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [length_ofWalk, ← Nat.card_fin c.length]
  exact (Nat.card_eq_of_bijective (ofWalkVertMap c hc) (bijective_ofWalkVertMap c hc)).symm

/-- The set cardinality `γ.vertSet.ncard` of any simple cycle equals its edge length `γ.length`. -/
@[simp, grind =]
theorem ncard_vertSet (γ : SimpleCycle G) : γ.vertSet.ncard = γ.length := by
  rw [← Nat.card_coe_set_eq, card_vertSet]

/-- An unoriented simple cycle `γ` of `G` is *chordless* (an induced cycle) if every ambient edge
of `G` between two vertices of `γ.vertSet` belongs to `γ.edges`. -/
def IsChordless (γ : SimpleCycle G) : Prop :=
  ∀ u v : γ.vertSet, G.Adj u.1 v.1 → s(u.1, v.1) ∈ γ.edges

/-- Definitional unfolding of `SimpleGraph.SimpleCycle.IsChordless`. -/
theorem isChordless_def (γ : SimpleCycle G) :
    γ.IsChordless = ∀ u v : γ.vertSet, G.Adj u.1 v.1 → s(u.1, v.1) ∈ γ.edges := rfl

@[grind =]
theorem isChordless_iff (γ : SimpleCycle G) :
    γ.IsChordless ↔ ∀ u v : γ.vertSet, G.Adj u.1 v.1 → s(u.1, v.1) ∈ γ.edges := Iff.rfl

/-- Compatibility with `SimpleGraph.Walk.IsChordless`: `ofWalk c hc` is chordless as an unoriented
simple cycle if and only if `c` is a chordless walk. -/
@[simp, grind =]
theorem isChordless_ofWalk_iff {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    (ofWalk c hc).IsChordless ↔ c.IsChordless := by
  rw [isChordless_iff, Walk.isChordless_iff_forall_mem_edges]
  exact ⟨fun h a b ha hb hadj ↦ (mem_edges_ofWalk_iff c hc _).mp
      (h ⟨a, (mem_vertSet_ofWalk_iff c hc).mpr ha⟩ ⟨b, (mem_vertSet_ofWalk_iff c hc).mpr hb⟩ hadj),
    fun h ⟨a, ha⟩ ⟨b, hb⟩ hadj ↦ (mem_edges_ofWalk_iff c hc _).mpr
      (h ((mem_vertSet_ofWalk_iff c hc).mp ha) ((mem_vertSet_ofWalk_iff c hc).mp hb) hadj)⟩

private lemma exists_getVert_of_mem_edges {a b : V} {p : G.Walk a b} {e : Sym2 V}
    (he : e ∈ p.edges) :
    ∃ k < p.length, e = s(p.getVert k, p.getVert (k + 1)) := by
  induction p with
  | nil => simp at he
  | cons h q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := ih he'
      exact ⟨k + 1, Nat.add_lt_add_right hk 1, by simp⟩

private lemma getVert_succ_eq_add_one {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    [NeZero c.length] (k : Fin c.length) :
    c.getVert (k.val + 1) = c.getVert (k + 1).val := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hk1 : (k + 1).val = (k.val + 1) % c.length := by
    rw [Fin.val_add]
    have h1 : (1 : Fin c.length).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
    rw [h1]
  rw [hk1]
  by_cases h : k.val + 1 < c.length
  · rw [Nat.mod_eq_of_lt h]
  · have hlast : k.val + 1 = c.length := by have := k.isLt; omega
    rw [hlast, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]

/-- **Chordless Cycle Realization**: for any chordless simple cycle `γ : SimpleCycle G`, the
induced subgraph `G.induce γ.vertSet` is isomorphic to `cycleGraph γ.length`. -/
theorem nonempty_cycleGraph_iso_induce (γ : SimpleCycle G) (hγ : γ.IsChordless) :
    Nonempty (cycleGraph γ.length ≃g G.induce γ.vertSet) := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [length_ofWalk]
  have h3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have hbij := bijective_ofWalkVertMap c hc
  have hinj_val : Function.Injective fun i : Fin c.length ↦ c.getVert i.val :=
    Subtype.val_injective.comp hbij.1
  have hadj_step : ∀ k : Fin c.length, G.Adj (c.getVert k.val) (c.getVert (k + 1).val) := fun k ↦ by
    rw [← getVert_succ_eq_add_one c hc k]
    exact c.adj_getVert_succ k.isLt
  refine ⟨{ toEquiv := Equiv.ofBijective (ofWalkVertMap c hc) hbij, map_rel_iff' := ?_ }⟩
  intro i j
  change G.Adj (c.getVert i.val) (c.getVert j.val) ↔ (cycleGraph c.length).Adj i j
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
  · have he : s(c.getVert i.val, c.getVert j.val) ∈ c.edges :=
      (mem_edges_ofWalk_iff c hc _).mp (hγ (ofWalkVertMap c hc i) (ofWalkVertMap c hc j) hadj)
    obtain ⟨k, hk, hsym⟩ := exists_getVert_of_mem_edges he
    let kf : Fin c.length := ⟨k, hk⟩
    rw [show k = kf.val from rfl, getVert_succ_eq_add_one c hc kf] at hsym
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl := hinj_val h1
      rw [hinj_val h2]
      exact TauCeti.cycleGraph_adj_add_one h3 kf
    · obtain rfl := hinj_val h2
      rw [hinj_val h1]
      exact (TauCeti.cycleGraph_adj_add_one h3 kf).symm
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact hadj_step i
    · exact (hadj_step j).symm

/-- **Three-Point Automorphism Rigidity for Chordless Cycles**: any automorphism of
`G.induce γ.vertSet` for a chordless simple cycle `γ` fixing three pairwise distinct vertices of
`γ.vertSet` equals `Iso.refl`. -/
theorem IsChordless.induce_aut_eq_refl_of_three_fixed {γ : SimpleCycle G} (hγ : γ.IsChordless)
    (ψ : G.induce γ.vertSet ≃g G.induce γ.vertSet) {x₁ x₂ x₃ : γ.vertSet}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hx₁ : ψ x₁ = x₁) (hx₂ : ψ x₂ = x₂) (hx₃ : ψ x₃ = x₃) :
    ψ = Iso.refl := by
  obtain ⟨α⟩ := γ.nonempty_cycleGraph_iso_induce hγ
  have hid : (α.trans ψ).trans α.symm = Iso.refl :=
    cycleGraph_aut_eq_refl_of_three_fixed γ.three_le_length ((α.trans ψ).trans α.symm)
      (α.symm.injective.ne h₁₂) (α.symm.injective.ne h₁₃) (α.symm.injective.ne h₂₃)
      (by simp [hx₁]) (by simp [hx₂]) (by simp [hx₃])
  refine RelIso.ext fun x ↦ ?_
  have h := DFunLike.congr_fun hid (α.symm x)
  simp only [RelIso.trans_apply, RelIso.apply_symm_apply, RelIso.refl_apply] at h
  exact α.symm.injective h

/-- **Three-Point Isomorphism Rigidity for Chordless Cycles**: if `γ₁ : SimpleCycle G` is chordless
and `ψ₁, ψ₂ : G.induce γ₁.vertSet ≃g H` (for example `H = H₀.induce γ₂.vertSet`) agree on three
pairwise distinct vertices of `γ₁.vertSet`, then `ψ₁ = ψ₂`. -/
theorem IsChordless.induce_iso_eq_of_three_eq {γ₁ : SimpleCycle G} (hγ₁ : γ₁.IsChordless)
    (ψ₁ ψ₂ : G.induce γ₁.vertSet ≃g H) {x₁ x₂ x₃ : γ₁.vertSet}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hx₁ : ψ₁ x₁ = ψ₂ x₁) (hx₂ : ψ₁ x₂ = ψ₂ x₂) (hx₃ : ψ₁ x₃ = ψ₂ x₃) :
    ψ₁ = ψ₂ := by
  have hid : ψ₁.trans ψ₂.symm = Iso.refl :=
    hγ₁.induce_aut_eq_refl_of_three_fixed (ψ₁.trans ψ₂.symm) h₁₂ h₁₃ h₂₃
      (by simp [hx₁]) (by simp [hx₂]) (by simp [hx₃])
  refine RelIso.ext fun x ↦ ?_
  have hx : ψ₂.symm (ψ₁ x) = x := DFunLike.congr_fun hid x
  exact ψ₂.symm.injective (hx.trans (ψ₂.symm_apply_apply x).symm)

/-- **Non-Antipodal Two-Point Automorphism Rigidity for Chordless Cycles**: if `γ : SimpleCycle G`
is chordless and `ψ : G.induce γ.vertSet ≃g G.induce γ.vertSet` fixes `x ≠ y : γ.vertSet` with
`2 * (G.induce γ.vertSet).dist x y ≠ γ.length`, then `ψ = Iso.refl`. -/
theorem IsChordless.induce_aut_eq_refl_of_two_fixed {γ : SimpleCycle G} (hγ : γ.IsChordless)
    (ψ : G.induce γ.vertSet ≃g G.induce γ.vertSet) {x y : γ.vertSet} (hxy : x ≠ y)
    (hdist : 2 * (G.induce γ.vertSet).dist x y ≠ γ.length) (hx : ψ x = x) (hy : ψ y = y) :
    ψ = Iso.refl := by
  obtain ⟨α⟩ := γ.nonempty_cycleGraph_iso_induce hγ
  have hdist' : 2 * (cycleGraph γ.length).dist (α.symm x) (α.symm y) ≠ γ.length := by
    rwa [α.symm.dist_eq x y]
  have hid : (α.trans ψ).trans α.symm = Iso.refl :=
    cycleGraph_aut_eq_refl_of_two_fixed γ.three_le_length ((α.trans ψ).trans α.symm)
      (α.symm.injective.ne hxy) hdist' (by simp [hx]) (by simp [hy])
  refine RelIso.ext fun z ↦ ?_
  have hz := DFunLike.congr_fun hid (α.symm z)
  simp only [RelIso.trans_apply, RelIso.apply_symm_apply, RelIso.refl_apply] at hz
  exact α.symm.injective hz

/-- **Non-Antipodal Two-Point Isomorphism Rigidity for Chordless Cycles**: if `γ₁ : SimpleCycle G`
is chordless and `ψ₁, ψ₂ : G.induce γ₁.vertSet ≃g H` (for example `H = H₀.induce γ₂.vertSet`)
agree on `x ≠ y : γ₁.vertSet` satisfying `2 * (G.induce γ₁.vertSet).dist x y ≠ γ₁.length`, then
`ψ₁ = ψ₂`. -/
theorem IsChordless.induce_iso_eq_of_two_eq {γ₁ : SimpleCycle G} (hγ₁ : γ₁.IsChordless)
    (ψ₁ ψ₂ : G.induce γ₁.vertSet ≃g H) {x y : γ₁.vertSet} (hxy : x ≠ y)
    (hdist : 2 * (G.induce γ₁.vertSet).dist x y ≠ γ₁.length)
    (hx : ψ₁ x = ψ₂ x) (hy : ψ₁ y = ψ₂ y) :
    ψ₁ = ψ₂ := by
  have hid : ψ₁.trans ψ₂.symm = Iso.refl :=
    hγ₁.induce_aut_eq_refl_of_two_fixed (ψ₁.trans ψ₂.symm) hxy hdist
      (by simp [hx]) (by simp [hy])
  refine RelIso.ext fun z ↦ ?_
  have hz : ψ₂.symm (ψ₁ z) = z := DFunLike.congr_fun hid z
  exact ψ₂.symm.injective (hz.trans (ψ₂.symm_apply_apply z).symm)

end VertSetAndRigidity

end SimpleCycle

/-! ### 4. Concrete Positive and Sharpness Benchmarks on `cycleGraph 4` -/

section CycleGraphFourBenchmarks

/-- Antipodal distance witness on `cycleGraph 4`: vertices `0` and `2` sit at distance `2`, so
`2 * (cycleGraph 4).dist 0 2 = 4`. -/
theorem two_mul_dist_cycleGraph_four_zero_two :
    2 * (cycleGraph 4).dist 0 2 = 4 := by
  rw [dist_cycleGraph_eq_min]; decide

/-- Positive non-antipodal witness on `cycleGraph 4`: adjacent vertices `0` and `1` satisfy
`2 * (cycleGraph 4).dist 0 1 ≠ 4`, so two-point rigidity applies to `{0, 1}`. -/
theorem two_mul_dist_cycleGraph_four_zero_one_ne :
    2 * (cycleGraph 4).dist 0 1 ≠ 4 := by
  rw [dist_cycleGraph_eq_min]; decide

/-- **Sharpness of `2 * dist x y ≠ n` on `cycleGraph 4`**: the reflection
`dihedralCycleGraphAutMulEquiv _ (.sr 0)` fixes both antipodal vertices `0` and `2` (`0 ≠ 2`),
yet `dihedralCycleGraphAutMulEquiv _ (.sr 0) ≠ Iso.refl` because it maps `1` to `3`. -/
theorem dihedralCycleGraphAut_four_sr_zero_fixes_antipodal :
    dihedralCycleGraphAutMulEquiv (by decide : 3 ≤ 4) (.sr 0) (0 : Fin 4) = 0 ∧
      dihedralCycleGraphAutMulEquiv (by decide : 3 ≤ 4) (.sr 0) (2 : Fin 4) = 2 ∧
      dihedralCycleGraphAutMulEquiv (by decide : 3 ≤ 4) (.sr 0) ≠ Iso.refl := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, fun h ↦ ?_⟩
  · rw [val_dihedralCycleGraphAutMulEquiv_sr_apply]; decide
  · rw [val_dihedralCycleGraphAutMulEquiv_sr_apply]; decide
  · have h1 := congrArg Fin.val (DFunLike.congr_fun h (1 : Fin 4))
    rw [val_dihedralCycleGraphAutMulEquiv_sr_apply, RelIso.refl_apply] at h1
    exact absurd h1 (by decide)

end CycleGraphFourBenchmarks

end SimpleGraph
