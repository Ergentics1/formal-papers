module

public import PaperLib.SetTheory.IteratedProperForcing.MartinsAxiomConsequences

/-!
# Set-Theoretic Tree Levels, $\kappa$-Trees, and End-Extension Sequence Trees

Extends `Order.IsSetTheoreticTree`, `Order.treeHeight`, `Order.IsTreeAntichain`,
`Order.IsTreeChain`, `Order.IsSuslinTree`, and `Order.SuslinHypothesis` (from
`PaperLib.SetTheory.IteratedProperForcing.MartinsAxiomConsequences`) with incompatibility,
well-foundedness, subtrees, ordinal levels, $\kappa$- and $\omega_1$-trees, and the canonical
end-extension sequence tree `Order.EndExtensionTree α β` representing $\beta^{<\alpha}$.

## Main declarations

- **Tree basics**: `Order.treeHeight_eq_type`, `Order.IsTreeIncompatible`,
  `Order.isTreeAntichain_iff_pairwise_isTreeIncompatible`,
  `Order.IsSetTheoreticTree.isTreeIncompatible_iff_not_exists_ge`, `wellFoundedLT`,
  `of_orderEmbedding`, `subtype`, `exists_lt_treeHeight_eq`.
- **Levels, $\kappa$- & $\omega_1$-trees**: `Order.treeLevel`, `Order.IsKappaTree`,
  `Order.IsOmega1Tree`, `IsKappaTree.treeHeight_lt`, `IsKappaTree.mk_treeLevel_lt`,
  `IsKappaTree.mk_ge`, `IsKappaTree.mk_eq`, `IsOmega1Tree.countable_treeLevel`,
  `IsOmega1Tree.uncountable`, `IsOmega1Tree.mk_eq_aleph_one`,
  `IsOmega1Tree.isSuslinTree_of_countable`, `isKappaTree_ord_toType`,
  `isOmega1Tree_aleph_one_ord_toType`, `not_isKappaTree_one`, `not_isOmega1Tree_ulift_nat`.
- **End-extension trees**: `Order.EndExtensionTree`, `restrict`, `snoc`, `empty`, `singleton`,
  `predOrderIsoIio`, `branchUnion`, `chainUnion`, `isTreeIncompatible_iff_exists_diff`,
  `exists_min_diff_of_isTreeIncompatible`, `exists_min_diff_succ_of_isTreeIncompatible`,
  `isSetTheoreticTree_endExtensionTree`, `treeHeight_endExtensionTree_lift`,
  `treeHeight_endExtensionTree`, `mk_treeLevel_endExtensionTree_lift`,
  `mk_treeLevel_endExtensionTree`, `isKappaTree_endExtensionTree_iff`,
  `isKappaTree_endExtensionTree`, `isKappaTree_endExtensionTree_bool`,
  `not_isOmega1Tree_endExtensionTree_nat`, `predOrderIsoIioSubtypeSucc`,
  `treeHeight_subtype_succ_lift`, `treeHeight_subtype_succ`, `isKappaTree_subtype_succ`,
  `isOmega1Tree_subtype_succ`.
-/

@[expose] public section
universe u v
open Cardinal Ordinal

namespace Order

/-! ### 1. Tree Incompatibility, Well-Foundedness, and Subtrees -/

section TreeBasics

private lemma isWellOrder_pullback_lt {A : Type v} {B : Type u} [PartialOrder A] [PartialOrder B]
    {g : A → B} (hrel : ∀ x y : A, x < y ↔ g x < g y) (hg_inj : Function.Injective g)
    (hwo : IsWellOrder B (· < ·)) : IsWellOrder A (· < ·) where
  trichotomous x y hxy hyx := hg_inj <| hwo.trichotomous (g x) (g y)
    (fun h ↦ hxy ((hrel x y).mpr h)) (fun h ↦ hyx ((hrel y x).mpr h))
  wf := Subrelation.wf (fun {x y} h ↦ (hrel x y).mp h) (InvImage.wf g hwo.wf)

/-- Explicit equation lemma for `Order.treeHeight` as the order type of `Set.Iio t`. -/
theorem treeHeight_eq_type {T : Type u} [PartialOrder T] (hT : IsSetTheoreticTree T) (t : T) :
    treeHeight hT t = @Ordinal.type (Set.Iio t) (fun x y ↦ x.1 < y.1) (hT t) := rfl

section Incompatibility
variable {T : Type*} [PartialOrder T]
/-- Two nodes `s` and `t` are *tree-incompatible* if neither lies below the other under `≤`. -/
def IsTreeIncompatible (s t : T) : Prop := ¬ s ≤ t ∧ ¬ t ≤ s

theorem isTreeIncompatible_def (s t : T) : IsTreeIncompatible s t = (¬ s ≤ t ∧ ¬ t ≤ s) := rfl

@[simp, grind =] theorem isTreeIncompatible_iff {s t : T} :
    IsTreeIncompatible s t ↔ ¬ s ≤ t ∧ ¬ t ≤ s := Iff.rfl

theorem IsTreeIncompatible.symm {s t : T} (h : IsTreeIncompatible s t) :
    IsTreeIncompatible t s := ⟨h.2, h.1⟩

theorem IsTreeIncompatible.irrefl (s : T) : ¬ IsTreeIncompatible s s := fun h ↦ h.1 le_rfl

theorem IsTreeIncompatible.ne {s t : T} (h : IsTreeIncompatible s t) : s ≠ t :=
  fun hEq ↦ h.1 (hEq ▸ le_rfl)
end Incompatibility

section FixedTree
variable {T : Type u} [PartialOrder T]

/-- A subset of a partial order is a tree antichain iff distinct elements are tree-incompatible. -/
theorem isTreeAntichain_iff_pairwise_isTreeIncompatible {A : Set T} :
    IsTreeAntichain A ↔ A.Pairwise IsTreeIncompatible :=
  ⟨fun hA _ hx _ hy hxy ↦ ⟨hA hx hy hxy, hA hy hx hxy.symm⟩,
   fun hA _ hx _ hy hxy ↦ (hA hx hy hxy).1⟩

/-- In a set-theoretic tree, two nodes are tree-incompatible iff they have no common upper bound. -/
theorem IsSetTheoreticTree.isTreeIncompatible_iff_not_exists_ge (hT : IsSetTheoreticTree T)
    {s t : T} : IsTreeIncompatible s t ↔ ¬ ∃ r : T, s ≤ r ∧ t ≤ r :=
  ⟨fun ⟨hnst, hnts⟩ ⟨_, hsr, htr⟩ ↦ (hT.comparable_of_le_common hsr htr).elim hnst hnts,
   fun h ↦ ⟨fun hst ↦ h ⟨t, hst, le_rfl⟩, fun hts ↦ h ⟨s, le_rfl, hts⟩⟩⟩

/-- Incompatibility is preserved upward in a set-theoretic tree. -/
theorem IsSetTheoreticTree.isTreeIncompatible_of_le_of_le (hT : IsSetTheoreticTree T)
    {s s' t t' : T} (h : IsTreeIncompatible s t) (hs : s ≤ s') (ht : t ≤ t') :
    IsTreeIncompatible s' t' := by
  rw [hT.isTreeIncompatible_iff_not_exists_ge] at h ⊢
  exact fun ⟨r, hsr, htr⟩ ↦ h ⟨r, hs.trans hsr, ht.trans htr⟩

/-- In any set-theoretic tree, the strict order `<` is well-founded. -/
theorem IsSetTheoreticTree.wellFoundedLT (hT : IsSetTheoreticTree T) : WellFoundedLT T :=
  ⟨fun t ↦ by
    have hacc : ∀ x : Set.Iio t, Acc (· < ·) x.1 := fun x ↦
      (hT t).wf.induction x fun a ih ↦ Acc.intro a.1 fun y hy ↦ ih ⟨y, hy.trans a.2⟩ hy
    exact Acc.intro t fun y hy ↦ hacc ⟨y, hy⟩⟩

/-- Pullback of a set-theoretic tree along an order embedding `f : S ↪o T`. -/
theorem IsSetTheoreticTree.of_orderEmbedding {S : Type v} [PartialOrder S]
    (hT : IsSetTheoreticTree T) (f : S ↪o T) : IsSetTheoreticTree S := fun s ↦
  isWellOrder_pullback_lt
    (g := fun x : Set.Iio s ↦ (⟨f x.1, f.lt_iff_lt.mpr x.2⟩ : Set.Iio (f s)))
    (fun _ _ ↦ f.lt_iff_lt.symm)
    (fun _ _ h ↦ Subtype.ext (f.injective (Subtype.mk.inj h))) (hT (f s))

/-- Every subset `S : Set T` of a set-theoretic tree is a set-theoretic tree. -/
theorem IsSetTheoreticTree.subtype (hT : IsSetTheoreticTree T) (S : Set T) :
    IsSetTheoreticTree S := hT.of_orderEmbedding (OrderEmbedding.subtype (· ∈ S))

/-- `treeHeight` is monotone along `≤` in a set-theoretic tree. -/
theorem IsSetTheoreticTree.treeHeight_le_of_le (hT : IsSetTheoreticTree T) {s t : T}
    (hst : s ≤ t) : treeHeight hT s ≤ treeHeight hT t :=
  (eq_or_lt_of_le hst).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hT.treeHeight_lt_of_lt h).le

/-- For `s < t`, `treeHeight hT s` equals `Ordinal.typein` of `⟨s, hst⟩` inside `Set.Iio t`. -/
theorem IsSetTheoreticTree.treeHeight_eq_typein (hT : IsSetTheoreticTree T) {s t : T}
    (hst : s < t) :
    treeHeight hT s = @Ordinal.typein (Set.Iio t) (fun x y ↦ x.1 < y.1) (hT t) ⟨s, hst⟩ := by
  have hws : IsWellOrder (Set.Iio s) (fun x y ↦ x.1 < y.1) := hT s
  have hwt : IsWellOrder (Set.Iio t) (fun x y ↦ x.1 < y.1) := hT t
  rw [treeHeight_eq_type]
  let r : Set.Iio t → Set.Iio t → Prop := fun x y ↦ x.1 < y.1
  let f : RelIso (fun x y : Set.Iio s ↦ x.1 < y.1)
      (Subrel r (fun x : Set.Iio t ↦ r x ⟨s, hst⟩)) :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.trans hst⟩, x.2⟩, invFun := fun y ↦ ⟨y.1.1, y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact @Ordinal.type_eq _ _ _ _ hws _ |>.mpr ⟨f⟩

/-- Initial-segment surjectivity: for `α < treeHeight hT t`, there exists `s < t` of height `α`. -/
theorem IsSetTheoreticTree.exists_lt_treeHeight_eq (hT : IsSetTheoreticTree T) {t : T}
    {α : Ordinal.{u}} (hα : α < treeHeight hT t) : ∃ s < t, treeHeight hT s = α := by
  have hwt : IsWellOrder (Set.Iio t) (fun x y ↦ x.1 < y.1) := hT t
  let s : Set.Iio t := @Ordinal.enum (Set.Iio t) (fun x y ↦ x.1 < y.1) hwt ⟨α, hα⟩
  exact ⟨s.1, s.2, by
    rw [hT.treeHeight_eq_typein s.2]
    exact @Ordinal.typein_enum (Set.Iio t) (fun x y ↦ x.1 < y.1) hwt α hα⟩
end FixedTree

/-- Order-isomorphic partial orders are simultaneously set-theoretic trees. -/
theorem isSetTheoreticTree_iff_of_orderIso {S : Type v} {T : Type u} [PartialOrder S]
    [PartialOrder T] (e : S ≃o T) : IsSetTheoreticTree S ↔ IsSetTheoreticTree T :=
  ⟨fun hS ↦ hS.of_orderEmbedding e.symm.toOrderEmbedding,
   fun hT ↦ hT.of_orderEmbedding e.toOrderEmbedding⟩

/-- Order isomorphisms preserve `treeHeight` (in the same universe). -/
theorem treeHeight_orderIso_apply {S T : Type u} [PartialOrder S] [PartialOrder T]
    (e : S ≃o T) (hS : IsSetTheoreticTree S) (hT : IsSetTheoreticTree T) (s : S) :
    treeHeight hT (e s) = treeHeight hS s := by
  rw [treeHeight_eq_type, treeHeight_eq_type]
  have : IsWellOrder (Set.Iio s) (fun x y ↦ x.1 < y.1) := hS s
  have : IsWellOrder (Set.Iio (e s)) (fun x y ↦ x.1 < y.1) := hT (e s)
  exact Ordinal.type_eq.mpr ⟨{
    toFun := fun x ↦ ⟨e.symm x.1, by simpa using e.symm.lt_iff_lt.mpr x.2⟩
    invFun := fun y ↦ ⟨e y.1, e.lt_iff_lt.mpr y.2⟩
    left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
    map_rel_iff' := fun {a b} ↦ e.symm.lt_iff_lt }⟩

/-- Any well-ordered linear order is a set-theoretic tree. -/
theorem isSetTheoreticTree_of_wellFoundedLT (α : Type u) [LinearOrder α] [WellFoundedLT α] :
    IsSetTheoreticTree α := fun x ↦ inferInstanceAs (IsWellOrder (Set.Iio x) LT.lt)

/-- On a well-ordered linear order, `treeHeight` equals `Ordinal.typein LT.lt`. -/
theorem treeHeight_of_wellFoundedLT {α : Type u} [LinearOrder α] [WellFoundedLT α] (x : α) :
    treeHeight (isSetTheoreticTree_of_wellFoundedLT α) x = Ordinal.typein LT.lt x := by
  rw [treeHeight_eq_type]; exact Ordinal.type_Iio_lt x

end TreeBasics

/-! ### 2. Tree Levels, $\kappa$-Trees, and $\omega_1$-Trees -/

section TreeLevels
variable {T : Type u} [PartialOrder T]

/-- The `α`-th level `{t : T | treeHeight hT t = α}` of a set-theoretic tree `T`. -/
def treeLevel (hT : IsSetTheoreticTree T) (α : Ordinal.{u}) : Set T := {t : T | treeHeight hT t = α}

theorem treeLevel_def (hT : IsSetTheoreticTree T) (α : Ordinal.{u}) :
    treeLevel hT α = {t : T | treeHeight hT t = α} := rfl

@[simp, grind =] theorem mem_treeLevel_iff {hT : IsSetTheoreticTree T} {α : Ordinal.{u}} {t : T} :
    t ∈ treeLevel hT α ↔ treeHeight hT t = α := Iff.rfl

/-- Every level of a set-theoretic tree is a tree antichain. -/
theorem IsSetTheoreticTree.isTreeAntichain_treeLevel (hT : IsSetTheoreticTree T)
    (α : Ordinal.{u}) : IsTreeAntichain (treeLevel hT α) := hT.isTreeAntichain_level α

/-- Distinct nodes at the same level of a set-theoretic tree are tree-incompatible. -/
theorem IsSetTheoreticTree.isTreeIncompatible_of_mem_treeLevel_ne (hT : IsSetTheoreticTree T)
    {α : Ordinal.{u}} {s t : T} (hs : s ∈ treeLevel hT α) (ht : t ∈ treeLevel hT α)
    (hne : s ≠ t) : IsTreeIncompatible s t :=
  isTreeAntichain_iff_pairwise_isTreeIncompatible.mp (hT.isTreeAntichain_treeLevel α) hs ht hne

/-- Distinct ordinal levels of a set-theoretic tree are disjoint. -/
theorem IsSetTheoreticTree.disjoint_treeLevel (hT : IsSetTheoreticTree T)
    {α β : Ordinal.{u}} (hne : α ≠ β) : Disjoint (treeLevel hT α) (treeLevel hT β) :=
  Set.disjoint_left.mpr fun _ hα hβ ↦ hne (hα.symm.trans hβ)

/-- If level `β` is nonempty and `α < β`, then level `α` is nonempty. -/
theorem IsSetTheoreticTree.treeLevel_nonempty_of_lt (hT : IsSetTheoreticTree T)
    {α β : Ordinal.{u}} (hαβ : α < β) (hβ : (treeLevel hT β).Nonempty) :
    (treeLevel hT α).Nonempty := by
  obtain ⟨t, ht⟩ := hβ; obtain ⟨s, _, hs⟩ := hT.exists_lt_treeHeight_eq (t := t) (ht.symm ▸ hαβ)
  exact ⟨s, hs⟩

/-- Emptiness of levels propagates upward along `≤`. -/
theorem IsSetTheoreticTree.treeLevel_eq_empty_of_le (hT : IsSetTheoreticTree T)
    {α β : Ordinal.{u}} (hα : treeLevel hT α = ∅) (hle : α ≤ β) : treeLevel hT β = ∅ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hα
  · refine Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
    obtain ⟨s, _, hs⟩ := hT.exists_lt_treeHeight_eq (t := t) (ht.symm ▸ hlt)
    exact Set.eq_empty_iff_forall_notMem.mp hα s hs

/-- If level `α` of a set-theoretic tree is empty, every node has height strictly below `α`. -/
theorem IsSetTheoreticTree.treeHeight_lt_of_treeLevel_eq_empty (hT : IsSetTheoreticTree T)
    {α : Ordinal.{u}} (hα : treeLevel hT α = ∅) (t : T) : treeHeight hT t < α := by
  by_contra hge
  exact Set.eq_empty_iff_forall_notMem.mp (hT.treeLevel_eq_empty_of_le hα (not_lt.mp hge)) t rfl

end TreeLevels

/-- A partial order `T` is a **$\kappa$-tree** if it is a set-theoretic tree whose `α`-th level
is nonempty of cardinality strictly less than `κ` for every `α < κ.ord`, and whose `κ.ord`-th
level is empty. -/
def IsKappaTree (κ : Cardinal.{u}) (T : Type u) [PartialOrder T] : Prop :=
  ∃ hT : IsSetTheoreticTree T,
    (∀ α < κ.ord, (treeLevel hT α).Nonempty) ∧
    (∀ α < κ.ord, #(treeLevel hT α) < κ) ∧
    treeLevel hT κ.ord = ∅

theorem isKappaTree_def (κ : Cardinal.{u}) (T : Type u) [PartialOrder T] :
    IsKappaTree κ T = (∃ hT : IsSetTheoreticTree T,
      (∀ α < κ.ord, (treeLevel hT α).Nonempty) ∧
      (∀ α < κ.ord, #(treeLevel hT α) < κ) ∧
      treeLevel hT κ.ord = ∅) := rfl

section KappaTree
variable {T : Type u} [PartialOrder T]
@[simp, grind =] theorem isKappaTree_iff {κ : Cardinal.{u}} :
    IsKappaTree κ T ↔ ∃ hT : IsSetTheoreticTree T,
      (∀ α < κ.ord, (treeLevel hT α).Nonempty) ∧
      (∀ α < κ.ord, #(treeLevel hT α) < κ) ∧
      treeLevel hT κ.ord = ∅ := Iff.rfl

theorem IsKappaTree.isSetTheoreticTree {κ : Cardinal.{u}} (h : IsKappaTree κ T) :
    IsSetTheoreticTree T := h.1

theorem IsKappaTree.treeHeight_lt {κ : Cardinal.{u}} (h : IsKappaTree κ T) (t : T) :
    treeHeight h.isSetTheoreticTree t < κ.ord :=
  h.isSetTheoreticTree.treeHeight_lt_of_treeLevel_eq_empty h.2.2.2 t

theorem IsKappaTree.treeLevel_nonempty {κ : Cardinal.{u}} (h : IsKappaTree κ T)
    {α : Ordinal.{u}} (hα : α < κ.ord) : (treeLevel h.isSetTheoreticTree α).Nonempty := h.2.1 α hα

/-- Every level `α < κ.ord` of a $\kappa$-tree has cardinality strictly less than `κ`. -/
theorem IsKappaTree.mk_treeLevel_lt {κ : Cardinal.{u}} (h : IsKappaTree κ T)
    {α : Ordinal.{u}} (hα : α < κ.ord) : #(treeLevel h.isSetTheoreticTree α) < κ := h.2.2.1 α hα

theorem IsKappaTree.treeLevel_ord_eq_empty {κ : Cardinal.{u}} (h : IsKappaTree κ T) :
    treeLevel h.isSetTheoreticTree κ.ord = ∅ := h.2.2.2

/-- Every $\kappa$-tree has cardinality at least `κ`. -/
theorem IsKappaTree.mk_ge {κ : Cardinal.{u}} (h : IsKappaTree κ T) : κ ≤ #T := by
  classical
  let f : κ.ord.ToType → T := fun i ↦ (h.treeLevel_nonempty (Ordinal.typein_lt_self i)).choose
  have hf_ht : ∀ i, treeHeight h.isSetTheoreticTree (f i) = Ordinal.typein LT.lt i :=
    fun i ↦ (h.treeLevel_nonempty (Ordinal.typein_lt_self i)).choose_spec
  have hf_inj : Function.Injective f := fun i j hEq ↦
    Ordinal.typein_injective LT.lt (by rw [← hf_ht i, ← hf_ht j, hEq])
  exact (Cardinal.mk_ord_toType κ).symm.trans_le (Cardinal.mk_le_of_injective hf_inj)

/-- Every $\kappa$-tree over an infinite cardinal `κ` has cardinality exactly `κ`. -/
theorem IsKappaTree.mk_eq {κ : Cardinal.{u}} (h : IsKappaTree κ T) (hκ : ℵ₀ ≤ κ) : #T = κ := by
  refine le_antisymm ?_ h.mk_ge
  let hT := h.isSetTheoreticTree
  have hlt : ∀ t : T, treeHeight hT t < Ordinal.type (α := κ.ord.ToType) LT.lt :=
    fun t ↦ (Ordinal.type_toType κ.ord).symm ▸ h.treeHeight_lt t
  let emb : T → Σ i : κ.ord.ToType, treeLevel hT (Ordinal.typein LT.lt i) := fun t ↦
    ⟨Ordinal.enum LT.lt ⟨treeHeight hT t, hlt t⟩,
      ⟨t, by rw [mem_treeLevel_iff, Ordinal.typein_enum LT.lt (hlt t)]⟩⟩
  have hemb_inj : Function.Injective emb := fun s t hEq ↦ by
    have h1 := congrArg (fun p : Σ i : κ.ord.ToType, treeLevel hT (Ordinal.typein LT.lt i) ↦ p.2.1)
      hEq
    exact h1
  calc #T
      ≤ #(Σ i : κ.ord.ToType, treeLevel hT (Ordinal.typein LT.lt i)) :=
          Cardinal.mk_le_of_injective hemb_inj
    _ = Cardinal.sum (fun i : κ.ord.ToType ↦ #(treeLevel hT (Ordinal.typein LT.lt i))) :=
          Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : κ.ord.ToType ↦ κ) :=
          Cardinal.sum_le_sum _ _ fun i ↦ (h.mk_treeLevel_lt (Ordinal.typein_lt_self i)).le
    _ = #(κ.ord.ToType) * κ := by rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    _ = κ * κ := by rw [Cardinal.mk_ord_toType]
    _ = κ := Cardinal.mul_eq_self hκ

/-- No partial order is a `1`-tree (level `0` would be nonempty of cardinality `< 1`). -/
theorem not_isKappaTree_one : ¬ IsKappaTree (1 : Cardinal.{u}) T := fun h ↦ by
  have h0 : (0 : Ordinal.{u}) < (1 : Cardinal.{u}).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_zero]; exact zero_lt_one
  have hne : (treeLevel h.isSetTheoreticTree 0).Nonempty := h.treeLevel_nonempty h0
  have hlt : #(treeLevel h.isSetTheoreticTree 0) < 1 := h.mk_treeLevel_lt h0
  obtain ⟨t, ht⟩ := hne
  exact hlt.not_ge (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨t, ht⟩⟩))
end KappaTree

/-- A partial order `T` is an **$\omega_1$-tree** if it is a `(Cardinal.aleph 1)`-tree. -/
def IsOmega1Tree (T : Type u) [PartialOrder T] : Prop := IsKappaTree (Cardinal.aleph 1) T

theorem isOmega1Tree_def (T : Type u) [PartialOrder T] :
    IsOmega1Tree T = IsKappaTree (Cardinal.aleph 1) T := rfl

section Omega1Tree
variable {T : Type u} [PartialOrder T]
@[simp, grind =] theorem isOmega1Tree_iff :
    IsOmega1Tree T ↔ ∃ hT : IsSetTheoreticTree T,
      (∀ α < ω₁, (treeLevel hT α).Nonempty) ∧
      (∀ α < ω₁, (treeLevel hT α).Countable) ∧
      treeLevel hT ω₁ = ∅ := by
  simp only [IsOmega1Tree, isKappaTree_iff, Cardinal.ord_aleph]
  simp only [← Cardinal.succ_aleph0, Order.lt_succ_iff, Cardinal.mk_le_aleph0_iff,
    Set.countable_coe_iff]

theorem IsOmega1Tree.isKappaTree (h : IsOmega1Tree T) : IsKappaTree (Cardinal.aleph 1) T := h

theorem IsOmega1Tree.isSetTheoreticTree (h : IsOmega1Tree T) : IsSetTheoreticTree T := h.1

theorem IsOmega1Tree.treeHeight_lt_omega_one (h : IsOmega1Tree T) (t : T) :
    treeHeight h.isSetTheoreticTree t < ω₁ := by
  simpa [Cardinal.ord_aleph] using h.isKappaTree.treeHeight_lt t

/-- Every countable ordinal level `α < ω₁` of an $\omega_1$-tree is countable. -/
theorem IsOmega1Tree.countable_treeLevel (h : IsOmega1Tree T) {α : Ordinal.{u}} (hα : α < ω₁) :
    (treeLevel h.isSetTheoreticTree α).Countable := by
  have hlt : #(treeLevel h.isSetTheoreticTree α) < Order.succ ℵ₀ := by
    rw [Cardinal.succ_aleph0]
    exact h.isKappaTree.mk_treeLevel_lt (by simpa [Cardinal.ord_aleph] using hα)
  exact Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp hlt))

/-- Every countable ordinal level of an $\omega_1$-tree has cardinality at most `ℵ₀`. -/
theorem IsOmega1Tree.mk_treeLevel_le_aleph0 (h : IsOmega1Tree T) {α : Ordinal.{u}}
    (hα : α < (Cardinal.aleph 1).ord) : #(treeLevel h.isSetTheoreticTree α) ≤ ℵ₀ := by
  rw [← Order.lt_succ_iff, Cardinal.succ_aleph0]
  exact h.isKappaTree.mk_treeLevel_lt hα

theorem IsOmega1Tree.mk_ge_aleph_one (h : IsOmega1Tree T) : Cardinal.aleph 1 ≤ #T :=
  h.isKappaTree.mk_ge

/-- Every $\omega_1$-tree is uncountable. -/
theorem IsOmega1Tree.uncountable (h : IsOmega1Tree T) : Uncountable T :=
  Cardinal.aleph0_lt_mk_iff.mp (Cardinal.aleph0_lt_aleph_one.trans_le h.mk_ge_aleph_one)

/-- Every $\omega_1$-tree has cardinality exactly `ℵ₁`. -/
theorem IsOmega1Tree.mk_eq_aleph_one (h : IsOmega1Tree T) : #T = Cardinal.aleph 1 :=
  h.isKappaTree.mk_eq (Cardinal.aleph0_le_aleph 1)

/-- An $\omega_1$-tree in which every chain and every antichain is countable is a Suslin tree. -/
theorem IsOmega1Tree.isSuslinTree_of_countable (h : IsOmega1Tree T)
    (hchain : ∀ C : Set T, IsTreeChain C → C.Countable)
    (hanti : ∀ A : Set T, IsTreeAntichain A → A.Countable) : IsSuslinTree T :=
  isSuslinTree_iff.mpr ⟨h.isSetTheoreticTree, h.mk_ge_aleph_one, hchain, hanti⟩

/-- Order-isomorphic partial orders preserve `IsKappaTree`. -/
theorem isKappaTree_iff_of_orderIso {κ : Cardinal.{u}} {S : Type u} [PartialOrder S] (e : S ≃o T) :
    IsKappaTree κ S ↔ IsKappaTree κ T := by
  have fwd : ∀ {A B : Type u} [PartialOrder A] [PartialOrder B],
      (A ≃o B) → IsKappaTree κ A → IsKappaTree κ B := fun {A B} _ _ f ⟨hA, hne, hlt, hemp⟩ ↦ by
    have hB : IsSetTheoreticTree B := (isSetTheoreticTree_iff_of_orderIso f).mp hA
    refine ⟨hB, fun α hα ↦ ?_, fun α hα ↦ ?_, Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hne α hα
      exact ⟨f a, by rw [mem_treeLevel_iff, treeHeight_orderIso_apply f hA hB a]; exact ha⟩
    · let levEquiv : treeLevel hB α ≃ treeLevel hA α :=
        { toFun := fun y ↦ ⟨f.symm y.1, by
            rw [mem_treeLevel_iff, ← treeHeight_orderIso_apply f hA hB, f.apply_symm_apply]
            exact mem_treeLevel_iff.mp y.2⟩
          invFun := fun x ↦ ⟨f x.1, by
            rw [mem_treeLevel_iff, treeHeight_orderIso_apply f hA hB]
            exact mem_treeLevel_iff.mp x.2⟩
          left_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1)
          right_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1) }
      exact (Cardinal.mk_congr levEquiv).trans_lt (hlt α hα)
    · exact Set.eq_empty_iff_forall_notMem.mp hemp (f.symm b) (by
        rw [mem_treeLevel_iff, ← treeHeight_orderIso_apply f hA hB (f.symm b), f.apply_symm_apply]
        exact hb)
  exact ⟨fwd e, fwd e.symm⟩
end Omega1Tree

/-- For any cardinal `κ > 1`, `κ.ord.ToType` is a canonical $\kappa$-tree. -/
theorem isKappaTree_ord_toType {κ : Cardinal.{u}} (hκ : 1 < κ) : IsKappaTree κ κ.ord.ToType := by
  refine ⟨isSetTheoreticTree_of_wellFoundedLT _, fun α hα ↦ ?_, fun α hα ↦ ?_,
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · have hα' : α < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
    exact ⟨Ordinal.enum LT.lt ⟨α, hα'⟩, by
      rw [mem_treeLevel_iff, treeHeight_of_wellFoundedLT]; exact Ordinal.typein_enum LT.lt hα'⟩
  · have hα' : α < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
    let x₀ : κ.ord.ToType := Ordinal.enum LT.lt ⟨α, hα'⟩
    have hEq : treeLevel (isSetTheoreticTree_of_wellFoundedLT κ.ord.ToType) α = {x₀} := by
      ext x
      rw [mem_treeLevel_iff, treeHeight_of_wellFoundedLT, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ Ordinal.typein_injective LT.lt
          (hx.trans (Ordinal.typein_enum LT.lt hα').symm),
        fun hx ↦ hx ▸ Ordinal.typein_enum LT.lt hα'⟩
    rw [hEq, Cardinal.mk_singleton]; exact hκ
  · rw [mem_treeLevel_iff, treeHeight_of_wellFoundedLT] at hx
    exact (Ordinal.typein_lt_self x).ne hx

/-- `(Cardinal.aleph 1).ord.ToType` is a canonical $\omega_1$-tree. -/
theorem isOmega1Tree_aleph_one_ord_toType : IsOmega1Tree (Cardinal.aleph.{u} 1).ord.ToType :=
  isKappaTree_ord_toType (one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one)

/-- `ULift ℕ` is not an $\omega_1$-tree (since it is countable). -/
theorem not_isOmega1Tree_ulift_nat : ¬ IsOmega1Tree (ULift.{u} ℕ) :=
  fun h ↦ (not_countable_iff.mpr h.uncountable) inferInstance

/-- Positive and negative `[Nontrivial]` witnesses for `Order.IsOmega1Tree` and `IsKappaTree`. -/
theorem nontrivial_isOmega1Tree_witnesses :
    (Nontrivial (Cardinal.aleph.{u} 1).ord.ToType ∧
      IsOmega1Tree (Cardinal.aleph.{u} 1).ord.ToType) ∧
    (Nontrivial (ULift.{u} ℕ) ∧ ¬ IsOmega1Tree (ULift.{u} ℕ)) := by
  refine ⟨⟨?_, isOmega1Tree_aleph_one_ord_toType⟩,
    ⟨⟨⟨ULift.up 0, ULift.up 1, by simp⟩⟩, not_isOmega1Tree_ulift_nat⟩⟩
  have h1lt : (1 : Ordinal.{u}) < (Cardinal.aleph.{u} 1).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_one]; exact one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one
  exact ⟨Ordinal.ToType.mk ⟨0, zero_lt_one.trans h1lt⟩, Ordinal.ToType.mk ⟨1, h1lt⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val (Ordinal.ToType.mk.injective h))⟩

/-! ### 3. End-Extension Sequence Tree `Order.EndExtensionTree α β` -/

/-- A transfinite sequence of length `< α` with entries in `β`: a pair `(len, val)` with `len : α`
and `val : Set.Iio len → β`, representing $\beta^{<\alpha}$ ordered by end-extension. -/
structure EndExtensionTree (α : Type u) [Preorder α] (β : Type v) : Type (max u v) where
  /-- The length (domain bound) of the sequence in `α`. -/
  len : α
  /-- The sequence values indexed by elements strictly below `len`. -/
  val : Set.Iio len → β

namespace EndExtensionTree

section Core
variable {α : Type u} [Preorder α] {β : Type v}

/-- Extensionality for `EndExtensionTree`: equality holds iff lengths and entries agree. -/
@[ext (iff := false)]
theorem ext {s t : EndExtensionTree α β} (hlen : s.len = t.len)
    (hval : ∀ (i : α) (hs : i < s.len), s.val ⟨i, hs⟩ = t.val ⟨i, hlen ▸ hs⟩) : s = t := by
  cases s; cases t; simp only at hlen; subst hlen; congr 1; funext ⟨i, hi⟩; exact hval i hi

theorem ext_iff {s t : EndExtensionTree α β} :
    s = t ↔ ∃ h : s.len = t.len,
      ∀ (i : α) (hs : i < s.len), s.val ⟨i, hs⟩ = t.val ⟨i, h ▸ hs⟩ :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨h, hval⟩ ↦ ext h hval⟩

/-- `EndExtensionTree α β` is nonempty whenever both `α` and `β` are nonempty. -/
instance instNonempty [Nonempty α] [Nonempty β] : Nonempty (EndExtensionTree α β) :=
  ⟨⟨Classical.arbitrary α, fun _ ↦ Classical.arbitrary β⟩⟩

/-- `EndExtensionTree α β` is nontrivial whenever `α` is nontrivial and `β` is nonempty. -/
instance instNontrivial [Nontrivial α] [Nonempty β] : Nontrivial (EndExtensionTree α β) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α; obtain ⟨c⟩ := ‹Nonempty β›
  exact ⟨⟨a, fun _ ↦ c⟩, ⟨b, fun _ ↦ c⟩, fun h ↦ hab (congrArg len h)⟩

end Core

section PartialOrderAPI
variable {α : Type u} [PartialOrder α] {β : Type v}

/-- End-extension partial order: `s ≤ t` iff `s.len ≤ t.len` and `s`, `t` agree below `s.len`. -/
instance instPartialOrder : PartialOrder (EndExtensionTree α β) where
  le s t := ∃ h : s.len ≤ t.len,
    ∀ (i : α) (hi : i < s.len), s.val ⟨i, hi⟩ = t.val ⟨i, hi.trans_le h⟩
  le_refl _ := ⟨le_rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ hst htu :=
    ⟨hst.1.trans htu.1, fun i hi ↦ (hst.2 i hi).trans (htu.2 i (hi.trans_le hst.1))⟩
  le_antisymm _ _ hst hts := ext (le_antisymm hst.1 hts.1) fun i hi ↦ hst.2 i hi

@[simp, grind =] theorem le_iff {s t : EndExtensionTree α β} :
    s ≤ t ↔ ∃ h : s.len ≤ t.len,
      ∀ (i : α) (hi : i < s.len), s.val ⟨i, hi⟩ = t.val ⟨i, hi.trans_le h⟩ := Iff.rfl

theorem len_le_of_le {s t : EndExtensionTree α β} (h : s ≤ t) : s.len ≤ t.len := h.1

theorem val_eq_of_le {s t : EndExtensionTree α β} (h : s ≤ t) {i : α} (hi : i < s.len) :
    s.val ⟨i, hi⟩ = t.val ⟨i, hi.trans_le h.1⟩ := h.2 i hi

theorem lt_iff {s t : EndExtensionTree α β} :
    s < t ↔ ∃ h : s.len < t.len,
      ∀ (i : α) (hi : i < s.len), s.val ⟨i, hi⟩ = t.val ⟨i, hi.trans h⟩ := by
  rw [lt_iff_le_not_ge]
  exact ⟨fun ⟨⟨hst, hv⟩, hnts⟩ ↦
    ⟨lt_of_le_of_ne hst fun hEq ↦ hnts ⟨hEq.symm.le, fun i hi ↦ (hv i (hEq ▸ hi)).symm⟩, hv⟩,
    fun ⟨hlt, hv⟩ ↦ ⟨⟨hlt.le, hv⟩, fun hts ↦ not_lt_of_ge hts.1 hlt⟩⟩

theorem len_lt_of_lt {s t : EndExtensionTree α β} (h : s < t) : s.len < t.len := (lt_iff.mp h).1

/-- Restriction (initial segment) of `s : EndExtensionTree α β` to length `γ ≤ s.len`. -/
def restrict (s : EndExtensionTree α β) (γ : α) (hγ : γ ≤ s.len) : EndExtensionTree α β where
  len := γ
  val := fun i ↦ s.val ⟨i.1, i.2.trans_le hγ⟩

theorem restrict_def (s : EndExtensionTree α β) (γ : α) (hγ : γ ≤ s.len) :
    s.restrict γ hγ = ⟨γ, fun i ↦ s.val ⟨i.1, i.2.trans_le hγ⟩⟩ := rfl

@[simp, grind =] theorem restrict_len (s : EndExtensionTree α β) (γ : α) (hγ : γ ≤ s.len) :
    (s.restrict γ hγ).len = γ := rfl

@[simp, grind =] theorem restrict_val (s : EndExtensionTree α β) (γ : α) (hγ : γ ≤ s.len)
    (i : α) (hi : i < γ) : (s.restrict γ hγ).val ⟨i, hi⟩ = s.val ⟨i, hi.trans_le hγ⟩ := rfl

theorem restrict_le (s : EndExtensionTree α β) (γ : α) (hγ : γ ≤ s.len) :
    s.restrict γ hγ ≤ s := ⟨hγ, fun _ _ ↦ rfl⟩

@[simp] theorem restrict_lt (s : EndExtensionTree α β) {γ : α} (hγ : γ < s.len) :
    s.restrict γ hγ.le < s := lt_iff.mpr ⟨hγ, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem restrict_self (s : EndExtensionTree α β) :
    s.restrict s.len le_rfl = s := ext rfl fun _ _ ↦ rfl

@[simp, grind =] theorem restrict_restrict (s : EndExtensionTree α β) {γ δ : α}
    (hγ : γ ≤ s.len) (hδ : δ ≤ γ) :
    (s.restrict γ hγ).restrict δ hδ = s.restrict δ (hδ.trans hγ) := ext rfl fun _ _ ↦ rfl

theorem restrict_le_restrict_iff (s : EndExtensionTree α β) {γ δ : α}
    (hγ : γ ≤ s.len) (hδ : δ ≤ s.len) : s.restrict γ hγ ≤ s.restrict δ hδ ↔ γ ≤ δ :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ ↦ rfl⟩⟩

@[simp] theorem restrict_lt_restrict_iff (s : EndExtensionTree α β) {γ δ : α}
    (hγ : γ ≤ s.len) (hδ : δ ≤ s.len) : s.restrict γ hγ < s.restrict δ hδ ↔ γ < δ := by
  simp only [lt_iff_le_not_ge, restrict_le_restrict_iff]

theorem eq_restrict_of_le {s t : EndExtensionTree α β} (h : s ≤ t) :
    t.restrict s.len h.1 = s := ext rfl fun i hi ↦ (h.2 i hi).symm

theorem le_iff_eq_restrict {s t : EndExtensionTree α β} :
    s ≤ t ↔ ∃ h : s.len ≤ t.len, t.restrict s.len h = s :=
  ⟨fun h ↦ ⟨h.1, eq_restrict_of_le h⟩, fun ⟨h, hEq⟩ ↦ hEq ▸ restrict_le t s.len h⟩

theorem restrict_eq_restrict_of_le {s t : EndExtensionTree α β} (h : s ≤ t)
    {γ : α} (hγ : γ ≤ s.len) : s.restrict γ hγ = t.restrict γ (hγ.trans h.1) :=
  ext rfl fun i hi ↦ h.2 i (hi.trans_le hγ)

/-- Order isomorphism between `Set.Iio t` in `EndExtensionTree α β` and `Set.Iio t.len`. -/
def predOrderIsoIio (t : EndExtensionTree α β) : Set.Iio t ≃o Set.Iio t.len where
  toFun s := ⟨s.1.len, len_lt_of_lt s.2⟩
  invFun γ := ⟨t.restrict γ.1 γ.2.le, restrict_lt t γ.2⟩
  left_inv s := Subtype.ext (eq_restrict_of_le s.2.le)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := fun {s₁ s₂} ↦
    ⟨fun h ↦ by
      change s₁.1 ≤ s₂.1
      rw [← eq_restrict_of_le s₁.2.le, ← eq_restrict_of_le s₂.2.le]
      exact (restrict_le_restrict_iff t _ _).mpr h, fun h ↦ len_le_of_le h⟩

@[simp, grind =] theorem predOrderIsoIio_apply (t : EndExtensionTree α β) (s : Set.Iio t) :
    (predOrderIsoIio t s).1 = s.1.len := rfl

@[simp, grind =] theorem predOrderIsoIio_symm_apply (t : EndExtensionTree α β)
    (γ : Set.Iio t.len) : ((predOrderIsoIio t).symm γ).1 = t.restrict γ.1 γ.2.le := rfl

/-- One-step extension `s.snoc b` ($s^\frown b$) of length `Order.succ s.len`. -/
noncomputable def snoc [SuccOrder α] (s : EndExtensionTree α β) (b : β) :
    EndExtensionTree α β where
  len := Order.succ s.len
  val := fun i ↦ by classical exact if h : i.1 < s.len then s.val ⟨i.1, h⟩ else b

@[simp, grind =] theorem snoc_len [SuccOrder α] (s : EndExtensionTree α β) (b : β) :
    (s.snoc b).len = Order.succ s.len := rfl

@[simp, grind =] theorem snoc_val_lt [SuccOrder α] (s : EndExtensionTree α β) (b : β)
    {i : α} (hi : i < s.len) :
    (s.snoc b).val ⟨i, hi.trans_le (Order.le_succ s.len)⟩ = s.val ⟨i, hi⟩ := by
  classical change (if h : i < s.len then s.val ⟨i, h⟩ else b) = _; simp [hi]

@[simp, grind =] theorem snoc_val_self [SuccOrder α] [NoMaxOrder α] (s : EndExtensionTree α β)
    (b : β) : (s.snoc b).val ⟨s.len, Order.lt_succ s.len⟩ = b := by
  classical change (if h : s.len < s.len then s.val ⟨s.len, h⟩ else b) = b; simp

theorem le_snoc [SuccOrder α] (s : EndExtensionTree α β) (b : β) : s ≤ s.snoc b :=
  ⟨Order.le_succ s.len, fun _ hi ↦ (snoc_val_lt s b hi).symm⟩

@[simp] theorem lt_snoc [SuccOrder α] [NoMaxOrder α] (s : EndExtensionTree α β) (b : β) :
    s < s.snoc b := lt_iff.mpr ⟨Order.lt_succ s.len, fun _ hi ↦ (snoc_val_lt s b hi).symm⟩

@[simp, grind =] theorem restrict_snoc_self [SuccOrder α] (s : EndExtensionTree α β) (b : β) :
    (s.snoc b).restrict s.len (Order.le_succ s.len) = s := ext rfl fun _ hi ↦ snoc_val_lt s b hi

/-- Distinct one-step extensions of the same node are tree-incompatible. -/
theorem isTreeIncompatible_snoc_of_ne [SuccOrder α] [NoMaxOrder α] (s : EndExtensionTree α β)
    {b₁ b₂ : β} (hne : b₁ ≠ b₂) : IsTreeIncompatible (s.snoc b₁) (s.snoc b₂) :=
  ⟨fun h ↦ hne (by simpa only [snoc_val_self] using val_eq_of_le h (Order.lt_succ s.len)),
   fun h ↦ hne (by simpa only [snoc_val_self] using (val_eq_of_le h (Order.lt_succ s.len)).symm)⟩

/-- The empty sequence of length `⊥` in `EndExtensionTree α β`. -/
def empty [OrderBot α] : EndExtensionTree α β where
  len := ⊥
  val := fun i ↦ (not_lt_bot i.2).elim

@[simp, grind =] theorem empty_len [OrderBot α] : (empty : EndExtensionTree α β).len = ⊥ := rfl

theorem empty_le [OrderBot α] (s : EndExtensionTree α β) : empty ≤ s :=
  ⟨bot_le, fun _ hi ↦ (not_lt_bot hi).elim⟩

/-- `EndExtensionTree α β` has least element `empty` whenever `α` has a least element `⊥`. -/
instance instOrderBot [OrderBot α] : OrderBot (EndExtensionTree α β) where
  bot := empty
  bot_le := empty_le

@[simp, grind =] theorem bot_eq_empty [OrderBot α] : (⊥ : EndExtensionTree α β) = empty := rfl

@[simp, grind =] theorem restrict_bot [OrderBot α] (s : EndExtensionTree α β) :
    s.restrict ⊥ bot_le = empty := ext rfl fun _ hi ↦ (not_lt_bot hi).elim

/-- The length-`1` singleton sequence `⟨b⟩ = empty.snoc b`. -/
noncomputable def singleton [OrderBot α] [SuccOrder α] (b : β) : EndExtensionTree α β :=
  (empty : EndExtensionTree α β).snoc b

theorem singleton_def [OrderBot α] [SuccOrder α] (b : β) :
    (singleton b : EndExtensionTree α β) = (empty : EndExtensionTree α β).snoc b := rfl

@[simp, grind =] theorem singleton_len [OrderBot α] [SuccOrder α] (b : β) :
    (singleton b : EndExtensionTree α β).len = Order.succ (⊥ : α) := rfl

@[simp, grind =] theorem singleton_val_bot [OrderBot α] [SuccOrder α] [NoMaxOrder α] (b : β) :
    (singleton b : EndExtensionTree α β).val ⟨⊥, Order.lt_succ (⊥ : α)⟩ = b :=
  snoc_val_self (empty : EndExtensionTree α β) b

@[simp] theorem empty_lt_singleton [OrderBot α] [SuccOrder α] [NoMaxOrder α] (b : β) :
    (empty : EndExtensionTree α β) < singleton b := lt_snoc (empty : EndExtensionTree α β) b

@[simp] theorem singleton_inj [OrderBot α] [SuccOrder α] [NoMaxOrder α] {b₁ b₂ : β} :
    (singleton b₁ : EndExtensionTree α β) = singleton b₂ ↔ b₁ = b₂ :=
  ⟨fun h ↦ by simpa only [singleton_val_bot] using val_eq_of_le h.le (Order.lt_succ (⊥ : α)),
   fun h ↦ by rw [h]⟩

theorem isTreeIncompatible_singleton_of_ne [OrderBot α] [SuccOrder α] [NoMaxOrder α]
    {b₁ b₂ : β} (hne : b₁ ≠ b₂) :
    IsTreeIncompatible (singleton b₁ : EndExtensionTree α β) (singleton b₂) :=
  isTreeIncompatible_snoc_of_ne (empty : EndExtensionTree α β) hne

section BranchUnion
variable (lam : α) (f : Set.Iio lam → EndExtensionTree α β)
  (hlen : ∀ γ : Set.Iio lam, γ.1 < (f γ).len)

/-- Sequence of length `lam` taking value `(f γ).val γ` at each coordinate `γ < lam`. -/
def branchUnion : EndExtensionTree α β where
  len := lam
  val := fun γ ↦ (f γ).val ⟨γ.1, hlen γ⟩

theorem branchUnion_def :
    branchUnion lam f hlen = ⟨lam, fun γ ↦ (f γ).val ⟨γ.1, hlen γ⟩⟩ := rfl

@[simp, grind =] theorem branchUnion_len : (branchUnion lam f hlen).len = lam := rfl

@[simp, grind =] theorem branchUnion_val (γ : Set.Iio lam) :
    (branchUnion lam f hlen).val γ = (f γ).val ⟨γ.1, hlen γ⟩ := rfl

/-- Coherence implies `f δ ≤ branchUnion lam f hlen`. -/
theorem le_branchUnion_of_coherent {δ : Set.Iio lam} (hle : (f δ).len ≤ lam)
    (hcoh : ∀ (γ : Set.Iio lam) (hγ : γ.1 < (f δ).len),
      (f δ).val ⟨γ.1, hγ⟩ = (f γ).val ⟨γ.1, hlen γ⟩) : f δ ≤ branchUnion lam f hlen :=
  ⟨hle, fun i hi ↦ hcoh ⟨i, hi.trans_le hle⟩ hi⟩

/-- Uniqueness of `branchUnion`: any sequence of length `lam` extending all `f γ` equals it. -/
theorem eq_branchUnion_of_forall_le {s : EndExtensionTree α β}
    (hs_len : s.len = lam) (hs_ext : ∀ γ : Set.Iio lam, f γ ≤ s) : s = branchUnion lam f hlen :=
  ext hs_len fun i hi ↦ (val_eq_of_le (hs_ext ⟨i, hs_len ▸ hi⟩) (hlen ⟨i, hs_len ▸ hi⟩)).symm

end BranchUnion

/-- Branch union of a chain `C` whose lengths are cofinal below `lam`. -/
noncomputable def chainUnion (C : Set (EndExtensionTree α β)) (lam : α)
    (hcof : ∀ γ : α, γ < lam → ∃ s ∈ C, γ < s.len) : EndExtensionTree α β :=
  branchUnion lam (fun γ ↦ (hcof γ.1 γ.2).choose) (fun γ ↦ (hcof γ.1 γ.2).choose_spec.2)

@[simp, grind =] theorem chainUnion_len (C : Set (EndExtensionTree α β)) (lam : α)
    (hcof : ∀ γ : α, γ < lam → ∃ s ∈ C, γ < s.len) : (chainUnion C lam hcof).len = lam := rfl

/-- Every element of a tree chain `C` bounded in length by `lam` lies below `chainUnion`. -/
theorem le_chainUnion {C : Set (EndExtensionTree α β)} (hC : IsTreeChain C) (lam : α)
    (hbound : ∀ s ∈ C, s.len ≤ lam) (hcof : ∀ γ : α, γ < lam → ∃ s ∈ C, γ < s.len)
    {s : EndExtensionTree α β} (hs : s ∈ C) : s ≤ chainUnion C lam hcof := by
  refine ⟨hbound s hs, fun i hi ↦ ?_⟩
  let γ : Set.Iio lam := ⟨i, hi.trans_le (hbound s hs)⟩
  let t : EndExtensionTree α β := (hcof γ.1 γ.2).choose
  change s.val ⟨i, hi⟩ = t.val ⟨i, (hcof γ.1 γ.2).choose_spec.2⟩
  by_cases hst : s = t
  · exact val_eq_of_le hst.le hi
  · exact (hC hs (hcof γ.1 γ.2).choose_spec.1 hst).elim (fun hle ↦ val_eq_of_le hle hi)
      fun hle ↦ (val_eq_of_le hle (hcof γ.1 γ.2).choose_spec.2).symm

/-- Existence and uniqueness of the branch union of a cofinal tree chain bounded by `lam`. -/
theorem exists_unique_chainUnion {C : Set (EndExtensionTree α β)} (hC : IsTreeChain C) (lam : α)
    (hbound : ∀ s ∈ C, s.len ≤ lam) (hcof : ∀ γ : α, γ < lam → ∃ s ∈ C, γ < s.len) :
    ∃! u : EndExtensionTree α β, u.len = lam ∧ ∀ s ∈ C, s ≤ u :=
  ⟨chainUnion C lam hcof, ⟨rfl, fun _ hs ↦ le_chainUnion hC lam hbound hcof hs⟩,
   fun _ ⟨hulen, hu⟩ ↦ eq_branchUnion_of_forall_le lam _ _ hulen fun γ ↦
     hu _ (hcof γ.1 γ.2).choose_spec.1⟩
end PartialOrderAPI

section LinearOrderAPI
variable {α : Type u} [LinearOrder α] {β : Type v}

@[simp] theorem snoc_inj [SuccOrder α] [NoMaxOrder α] {s t : EndExtensionTree α β} {b₁ b₂ : β} :
    s.snoc b₁ = t.snoc b₂ ↔ s = t ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, hb⟩ ↦ by rw [hs, hb]⟩
  have hlen : s.len = t.len := Order.succ_eq_succ_iff.mp (congrArg len h)
  have hs_eq : s = t := ext hlen fun i hi ↦ by
    have hv := val_eq_of_le h.le (hi.trans_le (Order.le_succ s.len))
    rw [snoc_val_lt s b₁ hi] at hv; exact hv.trans (snoc_val_lt t b₂ (hlen ▸ hi))
  subst hs_eq
  exact ⟨rfl, by simpa only [snoc_val_self] using val_eq_of_le h.le (Order.lt_succ s.len)⟩

/-- Monotone families `f : Set.Iio lam → EndExtensionTree α β` lie below `branchUnion`. -/
theorem le_branchUnion_of_mono (lam : α) (f : Set.Iio lam → EndExtensionTree α β)
    (hlen : ∀ γ : Set.Iio lam, γ.1 < (f γ).len) (hmono : Monotone f)
    (hbound : ∀ γ : Set.Iio lam, (f γ).len ≤ lam) (δ : Set.Iio lam) :
    f δ ≤ branchUnion lam f hlen :=
  le_branchUnion_of_coherent lam f hlen (hbound δ) fun γ hγ ↦
    (le_total δ γ).elim (fun hle ↦ val_eq_of_le (hmono hle) hγ)
      fun hle ↦ (val_eq_of_le (hmono hle) (hlen γ)).symm

/-- Two sequences over a linear order are tree-incompatible iff they differ at a common index. -/
theorem isTreeIncompatible_iff_exists_diff {s t : EndExtensionTree α β} :
    IsTreeIncompatible s t ↔
      ∃ (i : α) (hs : i < s.len) (ht : i < t.len), s.val ⟨i, hs⟩ ≠ t.val ⟨i, ht⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hs, ht, hne⟩ ↦
    ⟨fun hst ↦ hne (val_eq_of_le hst hs), fun hts ↦ hne (val_eq_of_le hts ht).symm⟩⟩
  rcases le_total s.len t.len with hle | hle
  · have hnot : ¬ ∀ (i : α) (hi : i < s.len), s.val ⟨i, hi⟩ = t.val ⟨i, hi.trans_le hle⟩ :=
      fun hall ↦ h.1 ⟨hle, hall⟩
    push Not at hnot; obtain ⟨i, hs, hne⟩ := hnot; exact ⟨i, hs, hs.trans_le hle, hne⟩
  · have hnot : ¬ ∀ (i : α) (hi : i < t.len), t.val ⟨i, hi⟩ = s.val ⟨i, hi.trans_le hle⟩ :=
      fun hall ↦ h.2 ⟨hle, hall⟩
    push Not at hnot; obtain ⟨i, ht, hne⟩ := hnot; exact ⟨i, ht.trans_le hle, ht, hne.symm⟩

/-- Restrictions that both capture a differing coordinate are tree-incompatible. -/
theorem isTreeIncompatible_restrict_of_diff {s t : EndExtensionTree α β} {i γ : α}
    (hi : i < γ) (hs : γ ≤ s.len) (ht : γ ≤ t.len)
    (hne : s.val ⟨i, hi.trans_le hs⟩ ≠ t.val ⟨i, hi.trans_le ht⟩) :
    IsTreeIncompatible (s.restrict γ hs) (t.restrict γ ht) :=
  isTreeIncompatible_iff_exists_diff.mpr ⟨i, hi, hi, hne⟩

/-- In a well-ordered index type, incompatible sequences have a least differing coordinate `γ`,
agreeing strictly below `γ` with `s.restrict γ = t.restrict γ`. -/
theorem exists_min_diff_of_isTreeIncompatible [WellFoundedLT α] {s t : EndExtensionTree α β}
    (h : IsTreeIncompatible s t) :
    ∃ (γ : α) (hs : γ < s.len) (ht : γ < t.len), s.val ⟨γ, hs⟩ ≠ t.val ⟨γ, ht⟩ ∧
      (∀ (i : α) (hi : i < γ), s.val ⟨i, hi.trans hs⟩ = t.val ⟨i, hi.trans ht⟩) ∧
      s.restrict γ hs.le = t.restrict γ ht.le := by
  let D : Set α := {i : α | ∃ (hs : i < s.len) (ht : i < t.len), s.val ⟨i, hs⟩ ≠ t.val ⟨i, ht⟩}
  have hne : D.Nonempty := by
    obtain ⟨i, hs, ht, hdiff⟩ := isTreeIncompatible_iff_exists_diff.mp h; exact ⟨i, hs, ht, hdiff⟩
  let γ : α := WellFounded.min wellFounded_lt D hne
  obtain ⟨hs, ht, hdiff⟩ := WellFounded.min_mem wellFounded_lt D hne
  have hagree : ∀ (i : α) (hi : i < γ), s.val ⟨i, hi.trans hs⟩ = t.val ⟨i, hi.trans ht⟩ :=
    fun i hi ↦ by_contra fun hneq ↦
      WellFounded.not_lt_min wellFounded_lt D (⟨hi.trans hs, hi.trans ht, hneq⟩ : i ∈ D) hi
  exact ⟨γ, hs, ht, hdiff, hagree, ext rfl hagree⟩

/-- In a successor order without maximum, restrictions to `Order.succ γ` (for the least differing
coordinate `γ`) are already tree-incompatible. -/
theorem exists_min_diff_succ_of_isTreeIncompatible [WellFoundedLT α] [SuccOrder α] [NoMaxOrder α]
    {s t : EndExtensionTree α β} (h : IsTreeIncompatible s t) :
    ∃ (γ : α) (hs : γ < s.len) (ht : γ < t.len), s.val ⟨γ, hs⟩ ≠ t.val ⟨γ, ht⟩ ∧
      s.restrict γ hs.le = t.restrict γ ht.le ∧
      IsTreeIncompatible (s.restrict (Order.succ γ) (Order.succ_le_of_lt hs))
        (t.restrict (Order.succ γ) (Order.succ_le_of_lt ht)) := by
  obtain ⟨γ, hs, ht, hdiff, _, hreq⟩ := exists_min_diff_of_isTreeIncompatible h
  exact ⟨γ, hs, ht, hdiff, hreq, isTreeIncompatible_restrict_of_diff (Order.lt_succ γ)
    (Order.succ_le_of_lt hs) (Order.succ_le_of_lt ht) hdiff⟩
end LinearOrderAPI
end EndExtensionTree

/-! ### 4. Set-Theoretic Tree Structure, Height Formula, and Successor-Length Subtrees -/

section TreeStructure

/-- When `α` is a well-ordered linear order, `EndExtensionTree α β` is a set-theoretic tree. -/
theorem isSetTheoreticTree_endExtensionTree (α : Type u) [LinearOrder α] [WellFoundedLT α]
    (β : Type v) : IsSetTheoreticTree (EndExtensionTree α β) := fun t ↦
  let e := EndExtensionTree.predOrderIsoIio t
  isWellOrder_pullback_lt (g := e) (fun _ _ ↦ e.lt_iff_lt.symm) e.injective
    (inferInstanceAs (IsWellOrder (Set.Iio t.len) LT.lt))

private lemma lift_type_Iio_eq_of_orderIso {A : Type (max u v)} {α : Type u} [PartialOrder A]
    [LinearOrder α] [WellFoundedLT α] (a : A) (hA : IsWellOrder (Set.Iio a) (fun x y ↦ x.1 < y.1))
    (γ : α) (e : Set.Iio a ≃o Set.Iio γ) :
    @Ordinal.type (Set.Iio a) (fun x y ↦ x.1 < y.1) hA =
      Ordinal.lift.{v, u} (Ordinal.typein LT.lt γ) := by
  have hwl : IsWellOrder (Set.Iio γ) LT.lt := inferInstance
  have hri : @RelIso (Set.Iio a) (Set.Iio γ) (fun x y ↦ x.1 < y.1) LT.lt :=
    { toEquiv := e.toEquiv, map_rel_iff' := e.lt_iff_lt }
  have htype : Ordinal.lift.{u, max u v} (@Ordinal.type (Set.Iio a) (fun x y ↦ x.1 < y.1) hA) =
      Ordinal.lift.{max u v, u} (Ordinal.type (α := Set.Iio γ) LT.lt) :=
    (@Ordinal.lift_type_eq (Set.Iio a) (Set.Iio γ) (fun x y ↦ x.1 < y.1) LT.lt hA hwl).mpr ⟨hri⟩
  rw [Ordinal.lift_id'.{u, max u v}] at htype
  rw [htype, Ordinal.type_Iio_lt γ]; exact congrFun Ordinal.lift_umax.{u, v} _

/-- Universe-polymorphic height formula for `EndExtensionTree α β`. -/
theorem treeHeight_endExtensionTree_lift {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {β : Type v} (s : EndExtensionTree α β) :
    treeHeight (isSetTheoreticTree_endExtensionTree α β) s =
      Ordinal.lift.{v, u} (Ordinal.typein LT.lt s.len) := by
  rw [treeHeight_eq_type]
  exact lift_type_Iio_eq_of_orderIso s (isSetTheoreticTree_endExtensionTree α β s) s.len
    (EndExtensionTree.predOrderIsoIio s)

/-- Unlifted height formula for `EndExtensionTree α β` when `β : Type 0` (e.g. `ℕ` or `Bool`). -/
theorem treeHeight_endExtensionTree {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {β : Type 0} (s : EndExtensionTree α β) :
    treeHeight (isSetTheoreticTree_endExtensionTree α β) s = Ordinal.typein LT.lt s.len := by
  simpa using treeHeight_endExtensionTree_lift s

/-- Universe-polymorphic level cardinality of `EndExtensionTree κ.ord.ToType β`:
for `α < κ.ord`, level `Ordinal.lift.{v, u} α` has size
`(Cardinal.lift.{u, v} #β) ^ (Cardinal.lift.{v, u} α.card)`. -/
theorem mk_treeLevel_endExtensionTree_lift (κ : Cardinal.{u}) (β : Type v) {α : Ordinal.{u}}
    (hα : α < κ.ord) :
    #(treeLevel (isSetTheoreticTree_endExtensionTree κ.ord.ToType β) (Ordinal.lift.{v, u} α)) =
      Cardinal.lift.{u, v} #β ^ Cardinal.lift.{v, u} α.card := by
  have hα' : α < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
  let x₀ : κ.ord.ToType := Ordinal.enum LT.lt ⟨α, hα'⟩
  have hx₀ : Ordinal.typein LT.lt x₀ = α := Ordinal.typein_enum LT.lt hα'
  have hlen_of : ∀ s : treeLevel (isSetTheoreticTree_endExtensionTree κ.ord.ToType β)
      (Ordinal.lift.{v, u} α), x₀ = s.1.len := fun s ↦ Ordinal.typein_injective LT.lt <| by
    have hs := mem_treeLevel_iff.mp s.2
    rw [treeHeight_endExtensionTree_lift] at hs
    exact hx₀.trans (Ordinal.lift_inj.mp hs).symm
  let e : (Set.Iio x₀ → β) ≃
      treeLevel (isSetTheoreticTree_endExtensionTree κ.ord.ToType β) (Ordinal.lift.{v, u} α) :=
    { toFun := fun v ↦ ⟨⟨x₀, v⟩, by
        rw [mem_treeLevel_iff, treeHeight_endExtensionTree_lift, hx₀]⟩
      invFun := fun s i ↦ s.1.val ⟨i.1, hlen_of s ▸ i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ Subtype.ext (EndExtensionTree.ext (hlen_of s) fun _ _ ↦ rfl) }
  have hcard : #(Set.Iio x₀) = α.card :=
    (Ordinal.card_typein (r := LT.lt) x₀).symm.trans (congrArg Ordinal.card hx₀)
  calc #(treeLevel (isSetTheoreticTree_endExtensionTree κ.ord.ToType β) (Ordinal.lift.{v, u} α))
      = #(Set.Iio x₀ → β) := (Cardinal.mk_congr e).symm
    _ = Cardinal.lift.{u, v} #β ^ Cardinal.lift.{v, u} α.card := by
          rw [Cardinal.mk_arrow, hcard]

/-- Level cardinality of `EndExtensionTree κ.ord.ToType β` when `β : Type 0`:
for `α < κ.ord`, level `α` has size `(Cardinal.lift.{u, 0} #β) ^ α.card`. -/
theorem mk_treeLevel_endExtensionTree (κ : Cardinal.{u}) (β : Type 0) {α : Ordinal.{u}}
    (hα : α < κ.ord) :
    #(treeLevel (isSetTheoreticTree_endExtensionTree κ.ord.ToType β) α) =
      Cardinal.lift.{u, 0} #β ^ α.card := by
  simpa using mk_treeLevel_endExtensionTree_lift κ β hα

/-- For any cardinal `κ` and nonempty `β : Type 0`, `EndExtensionTree κ.ord.ToType β` is a
$\kappa$-tree iff `(Cardinal.lift.{u, 0} #β) ^ μ < κ` for every cardinal `μ < κ`. -/
theorem isKappaTree_endExtensionTree_iff (κ : Cardinal.{u}) (β : Type 0) [Nonempty β] :
    IsKappaTree κ (EndExtensionTree κ.ord.ToType β) ↔
      ∀ μ < κ, Cardinal.lift.{u, 0} #β ^ μ < κ := by
  constructor
  · intro h μ hμ
    have hord : μ.ord < κ.ord := Cardinal.ord_lt_ord.mpr hμ
    have hlt := h.mk_treeLevel_lt hord
    rwa [mk_treeLevel_endExtensionTree κ β hord, Cardinal.card_ord] at hlt
  · intro hpow
    refine ⟨isSetTheoreticTree_endExtensionTree _ β, fun α hα ↦ ?_, fun α hα ↦ ?_,
      Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_⟩
    · obtain ⟨b₀⟩ := ‹Nonempty β›
      have hα' : α < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
      exact ⟨⟨Ordinal.enum LT.lt ⟨α, hα'⟩, fun _ ↦ b₀⟩, by
        rw [mem_treeLevel_iff, treeHeight_endExtensionTree]; exact Ordinal.typein_enum LT.lt hα'⟩
    · rw [mk_treeLevel_endExtensionTree κ β hα]
      exact hpow α.card (Cardinal.lt_ord.mp hα)
    · rw [mem_treeLevel_iff, treeHeight_endExtensionTree] at hs
      exact (Ordinal.typein_lt_self s.len).ne hs

/-- For any cardinal `κ` and nonempty `β : Type 0`, `EndExtensionTree κ.ord.ToType β` is a
$\kappa$-tree whenever `(Cardinal.lift.{u, 0} #β) ^ μ < κ` for every cardinal `μ < κ`. -/
theorem isKappaTree_endExtensionTree (κ : Cardinal.{u}) (β : Type 0) [Nonempty β]
    (hpow : ∀ μ < κ, Cardinal.lift.{u, 0} #β ^ μ < κ) :
    IsKappaTree κ (EndExtensionTree κ.ord.ToType β) :=
  (isKappaTree_endExtensionTree_iff κ β).mpr hpow

/-- For any strong prelimit cardinal `κ` (e.g. `ℵ₀` or any strongly inaccessible cardinal),
the binary sequence tree `EndExtensionTree κ.ord.ToType Bool` is a $\kappa$-tree. -/
theorem isKappaTree_endExtensionTree_bool {κ : Cardinal.{u}} (hκ : κ.IsStrongPrelimit) :
    IsKappaTree κ (EndExtensionTree κ.ord.ToType Bool) :=
  isKappaTree_endExtensionTree κ Bool fun μ hμ ↦ by
    simpa [Cardinal.mk_bool] using hκ hμ

/-- The full tree $\omega^{<\omega_1}$ (`EndExtensionTree (Cardinal.aleph 1).ord.ToType ℕ`) is
**not** an $\omega_1$-tree, because its $\omega$-th level has cardinality
$\aleph_0^{\aleph_0} \ge 2^{\aleph_0} \ge \aleph_1$. -/
theorem not_isOmega1Tree_endExtensionTree_nat :
    ¬ IsOmega1Tree (EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ) := by
  rw [isOmega1Tree_def, isKappaTree_endExtensionTree_iff]
  intro h
  have hlt := h ℵ₀ Cardinal.aleph0_lt_aleph_one
  rw [Cardinal.mk_nat, Cardinal.lift_aleph0] at hlt
  have h2 : (2 : Cardinal.{u}) ^ ℵ₀ ≤ ℵ₀ ^ ℵ₀ :=
    Cardinal.power_le_power_right Cardinal.ofNat_le_aleph0
  exact ((Order.succ_le_of_lt (Cardinal.cantor ℵ₀)).trans h2).not_gt
    (by rwa [Cardinal.succ_aleph0])

namespace EndExtensionTree

section SuccessorSubtree
variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [SuccOrder α] [NoMaxOrder α] {β : Type v}
  {S : Set (EndExtensionTree α β)}
  (hsucc : ∀ s ∈ S, ∃ γ : α, s.len = Order.succ γ)
  (hdown : ∀ s ∈ S, ∀ γ : α, ∀ (hlen : s.len = Order.succ γ), ∀ δ : α, ∀ (hδ : δ < γ),
    s.restrict (Order.succ δ) (hlen ▸ Order.succ_le_succ hδ.le) ∈ S)

/-- For a successor-length subtree `S ⊆ EndExtensionTree α β` closed under successor restrictions,
`Set.Iio ⟨s, hs⟩` inside `S` is order-isomorphic to `Set.Iio γ` where `s.len = Order.succ γ`. -/
noncomputable def predOrderIsoIioSubtypeSucc
    {s : EndExtensionTree α β} (hs : s ∈ S) {γ : α} (hlen : s.len = Order.succ γ) :
    Set.Iio (⟨s, hs⟩ : S) ≃o Set.Iio γ where
  toFun t := ⟨(hsucc t.1.1 t.1.2).choose, Order.succ_lt_succ_iff.mp <| by
    rw [← (hsucc t.1.1 t.1.2).choose_spec, ← hlen]; exact len_lt_of_lt t.2⟩
  invFun δ := ⟨⟨s.restrict (Order.succ δ.1) (hlen ▸ Order.succ_le_succ δ.2.le),
    hdown s hs γ hlen δ.1 δ.2⟩, restrict_lt s (hlen ▸ Order.succ_lt_succ_iff.mpr δ.2)⟩
  left_inv t := by
    apply Subtype.ext; apply Subtype.ext
    have hlen' := (hsucc t.1.1 t.1.2).choose_spec.symm
    exact ext hlen' fun i hi ↦ (val_eq_of_le (le_of_lt t.2) (hlen' ▸ hi)).symm
  right_inv δ := Subtype.ext <| Order.succ_eq_succ_iff.mp
    ((hsucc _ (hdown s hs γ hlen δ.1 δ.2)).choose_spec.symm.trans rfl)
  map_rel_iff' := fun {t₁ t₂} ↦ by
    have h1 := (hsucc t₁.1.1 t₁.1.2).choose_spec; have h2 := (hsucc t₂.1.1 t₂.1.2).choose_spec
    change (hsucc t₁.1.1 t₁.1.2).choose ≤ (hsucc t₂.1.1 t₂.1.2).choose ↔ t₁.1.1 ≤ t₂.1.1
    rw [← Order.succ_le_succ_iff, ← h1, ← h2]
    refine ⟨fun hle ↦ ?_, len_le_of_le⟩
    rw [← eq_restrict_of_le (le_of_lt t₁.2), ← eq_restrict_of_le (le_of_lt t₂.2)]
    exact (restrict_le_restrict_iff s _ _).mpr hle

include hsucc hdown in
/-- Universe-polymorphic height formula for successor-length subtrees of `EndExtensionTree`. -/
theorem treeHeight_subtype_succ_lift
    {s : EndExtensionTree α β} (hs : s ∈ S) {γ : α} (hlen : s.len = Order.succ γ) :
    treeHeight ((isSetTheoreticTree_endExtensionTree α β).subtype S) ⟨s, hs⟩ =
      Ordinal.lift.{v, u} (Ordinal.typein LT.lt γ) := by
  rw [treeHeight_eq_type]
  exact lift_type_Iio_eq_of_orderIso (⟨s, hs⟩ : S)
    ((isSetTheoreticTree_endExtensionTree α β).subtype S ⟨s, hs⟩) γ
    (predOrderIsoIioSubtypeSucc hsucc hdown hs hlen)
end SuccessorSubtree

/-- Unlifted height formula for successor-length subtrees when `β : Type 0`. -/
theorem treeHeight_subtype_succ {α : Type u} [LinearOrder α] [WellFoundedLT α] [SuccOrder α]
    [NoMaxOrder α] {β : Type 0} {S : Set (EndExtensionTree α β)}
    (hsucc : ∀ s ∈ S, ∃ γ : α, s.len = Order.succ γ)
    (hdown : ∀ s ∈ S, ∀ γ : α, ∀ (hlen : s.len = Order.succ γ), ∀ δ : α, ∀ (hδ : δ < γ),
      s.restrict (Order.succ δ) (hlen ▸ Order.succ_le_succ hδ.le) ∈ S)
    {s : EndExtensionTree α β} (hs : s ∈ S) {γ : α} (hlen : s.len = Order.succ γ) :
    treeHeight ((isSetTheoreticTree_endExtensionTree α β).subtype S) ⟨s, hs⟩ =
      Ordinal.typein LT.lt γ := by
  simpa using treeHeight_subtype_succ_lift hsucc hdown hs hlen

/-- A successor-length subtree `S` of `EndExtensionTree κ.ord.ToType β` (`ℵ₀ ≤ κ`, `β : Type 0`)
hitting every `Order.succ γ`, closed downward under successor restrictions, and with fewer than
`κ` nodes at each successor length `Order.succ γ` is a $\kappa$-tree. -/
theorem isKappaTree_subtype_succ {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {β : Type 0}
    {S : Set (EndExtensionTree κ.ord.ToType β)}
    (hsucc : ∀ s ∈ S, ∃ γ : κ.ord.ToType, s.len = Order.succ γ)
    (hne : ∀ γ : κ.ord.ToType, {s ∈ S | s.len = Order.succ γ}.Nonempty)
    (hcard : ∀ γ : κ.ord.ToType, #{s ∈ S | s.len = Order.succ γ} < κ)
    (hdown : ∀ s ∈ S, ∀ γ : κ.ord.ToType, ∀ (hlen : s.len = Order.succ γ),
      ∀ δ : κ.ord.ToType, ∀ (hδ : δ < γ),
        s.restrict (Order.succ δ) (hlen ▸ Order.succ_le_succ hδ.le) ∈ S) : IsKappaTree κ S := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ
  refine ⟨(isSetTheoreticTree_endExtensionTree κ.ord.ToType β).subtype S, fun α hα ↦ ?_,
    fun α hα ↦ ?_, Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_⟩
  · have hα' : α < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
    obtain ⟨s, hsS, hslen⟩ := hne (Ordinal.enum LT.lt ⟨α, hα'⟩)
    exact ⟨⟨s, hsS⟩, by
      rw [mem_treeLevel_iff, treeHeight_subtype_succ hsucc hdown hsS hslen]
      exact Ordinal.typein_enum LT.lt hα'⟩
  · have hα' : α < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
    let γ : κ.ord.ToType := Ordinal.enum LT.lt ⟨α, hα'⟩
    let emb : treeLevel ((isSetTheoreticTree_endExtensionTree κ.ord.ToType β).subtype S) α →
        {s ∈ S | s.len = Order.succ γ} := fun t ↦
      ⟨t.1.1, t.1.2, by
        obtain ⟨γ', hlen'⟩ := hsucc t.1.1 t.1.2
        have hht := mem_treeLevel_iff.mp t.2
        rw [treeHeight_subtype_succ hsucc hdown t.1.2 hlen'] at hht
        have hEq : γ' = γ := Ordinal.typein_injective LT.lt
          (hht.trans (Ordinal.typein_enum LT.lt hα').symm)
        exact hEq ▸ hlen'⟩
    have hemb_inj : Function.Injective emb := fun _ _ hEq ↦
      Subtype.ext (Subtype.ext (congrArg (fun x : {s ∈ S | s.len = Order.succ γ} ↦ x.1) hEq))
    exact (Cardinal.mk_le_of_injective hemb_inj).trans_lt (hcard γ)
  · obtain ⟨γ, hlen⟩ := hsucc t.1 t.2
    rw [mem_treeLevel_iff, treeHeight_subtype_succ hsucc hdown t.2 hlen] at ht
    exact (Ordinal.typein_lt_self γ).ne ht

/-- A successor-length subtree `S` of `EndExtensionTree (Cardinal.aleph 1).ord.ToType ℕ` hitting
every `Order.succ γ`, closed downward under successor restrictions, and with countably many nodes
at each successor length `Order.succ γ` is an $\omega_1$-tree. -/
theorem isOmega1Tree_subtype_succ
    {S : Set (EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ)}
    (hsucc : ∀ s ∈ S, ∃ γ : (Cardinal.aleph.{u} 1).ord.ToType, s.len = Order.succ γ)
    (hne : ∀ γ : (Cardinal.aleph.{u} 1).ord.ToType, {s ∈ S | s.len = Order.succ γ}.Nonempty)
    (hcnt : ∀ γ : (Cardinal.aleph.{u} 1).ord.ToType, {s ∈ S | s.len = Order.succ γ}.Countable)
    (hdown : ∀ s ∈ S, ∀ γ : (Cardinal.aleph.{u} 1).ord.ToType, ∀ (hlen : s.len = Order.succ γ),
      ∀ δ : (Cardinal.aleph.{u} 1).ord.ToType, ∀ (hδ : δ < γ),
        s.restrict (Order.succ δ) (hlen ▸ Order.succ_le_succ hδ.le) ∈ S) : IsOmega1Tree S :=
  isKappaTree_subtype_succ (Cardinal.aleph0_le_aleph 1) hsucc hne
    (fun γ ↦ (Cardinal.mk_le_aleph0_iff.mpr (hcnt γ).to_subtype).trans_lt
      Cardinal.aleph0_lt_aleph_one) hdown

end EndExtensionTree

/-! ### 5. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

/-- Concrete `[Nontrivial]` witness for `Order.IsTreeIncompatible` on `EndExtensionTree ℕ Bool`. -/
theorem nontrivial_isTreeIncompatible_witnesses :
    Nontrivial (EndExtensionTree ℕ Bool) ∧
      IsTreeIncompatible (EndExtensionTree.singleton (α := ℕ) false)
        (EndExtensionTree.singleton (α := ℕ) true) ∧
      ¬ IsTreeIncompatible (EndExtensionTree.empty (α := ℕ) (β := Bool))
        (EndExtensionTree.singleton (α := ℕ) false) :=
  ⟨inferInstance, EndExtensionTree.isTreeIncompatible_singleton_of_ne Bool.false_ne_true,
    fun h ↦ h.1 (EndExtensionTree.empty_le _)⟩

/-- Concrete `[Nontrivial]` witnesses: `EndExtensionTree (ℵ₀ : Cardinal.{u}).ord.ToType Bool` is a
branching $\aleph_0$-tree, while `EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ` (whose
$\omega$-th level has size $\aleph_0^{\aleph_0} \ge \aleph_1$) and `EndExtensionTree ℕ Bool` (whose
$\omega$-th level is empty) are nontrivial set-theoretic trees that are not $\omega_1$-trees. -/
theorem nontrivial_endExtensionTree_witnesses :
    (Nontrivial (EndExtensionTree (ℵ₀ : Cardinal.{u}).ord.ToType Bool) ∧
      IsKappaTree (ℵ₀ : Cardinal.{u})
        (EndExtensionTree (ℵ₀ : Cardinal.{u}).ord.ToType Bool)) ∧
    (Nontrivial (EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ) ∧
      IsSetTheoreticTree (EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ) ∧
      ¬ IsOmega1Tree (EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ)) ∧
    (Nontrivial (EndExtensionTree ℕ Bool) ∧ IsSetTheoreticTree (EndExtensionTree ℕ Bool) ∧
      ¬ IsOmega1Tree (EndExtensionTree ℕ Bool)) := by
  have : Nontrivial (ℵ₀ : Cardinal.{u}).ord.ToType := by
    have h1lt : (1 : Ordinal.{u}) < (ℵ₀ : Cardinal.{u}).ord := by
      rw [Cardinal.lt_ord, Ordinal.card_one]; exact one_lt_aleph0
    exact ⟨Ordinal.ToType.mk ⟨0, zero_lt_one.trans h1lt⟩, Ordinal.ToType.mk ⟨1, h1lt⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val (Ordinal.ToType.mk.injective h))⟩
  have : Nontrivial (Cardinal.aleph.{u} 1).ord.ToType := nontrivial_isOmega1Tree_witnesses.1.1
  refine ⟨⟨inferInstance, isKappaTree_endExtensionTree_bool
      Cardinal.isStrongLimit_aleph0.isStrongPrelimit⟩,
    ⟨inferInstance, isSetTheoreticTree_endExtensionTree _ ℕ,
      not_isOmega1Tree_endExtensionTree_nat⟩,
    ⟨inferInstance, isSetTheoreticTree_endExtensionTree ℕ Bool, fun h ↦ ?_⟩⟩
  have hωlt : (ω : Ordinal.{0}) < ω₁ := by
    rw [← Cardinal.ord_aleph0, ← Cardinal.ord_aleph]
    exact Cardinal.ord_lt_ord.mpr Cardinal.aleph0_lt_aleph_one
  obtain ⟨hT, hne, _, _⟩ := isOmega1Tree_iff.mp h; obtain ⟨s, hs⟩ := hne ω hωlt
  have hht : treeHeight hT s = (s.len : Ordinal.{0}) := by
    simpa [Ordinal.typein_lt_nat] using treeHeight_endExtensionTree s
  rw [mem_treeLevel_iff, hht] at hs; exact (Ordinal.natCast_lt_omega0 s.len).ne hs

end TreeStructure
end Order
