module

public import PaperLib.SetTheory.Cardinal.EndExtensionTree
public import PaperLib.SetTheory.Cardinal.StationarySplitting
public import PaperLib.SetTheory.Cardinal.WeakPower

/-!
# Cofinal Branches, Kurepa Trees, and Slim $\kappa$-Kurepa Trees

Develops (under standard Lean axioms) cofinal branches of set-theoretic trees, classical Kurepa
trees and Kurepa's Hypothesis, slim $\kappa$-trees and slim $\kappa$-Kurepa trees, Garti–Shelah's
non-existence of very slim $\kappa$-Kurepa trees, Galvin's almost-disjoint function family from a
Kurepa tree, stationarity of $S^\kappa_\omega \cap \mathrm{Card}$ at weakly inaccessible cardinals,
and the stationary polarized coloring obstruction from a slim $\kappa$-Kurepa tree.

## Main declarations

- **Cofinal branches**: `Order.IsCofinalBranch`, `Order.cofinalBranches`,
  `Order.cofinalBranchesEquivOfOrderIso`, `Order.IsCofinalBranch.nodeAt`,
  `Order.IsCofinalBranch.mem_of_le`, `Order.IsCofinalBranch.exists_forall_nodeAt_ne_of_ne`.
- **Kurepa, slim, and very slim trees**: `Order.IsKurepaTree`, `Order.KurepaHypothesis`,
  `Order.IsSlimKappaTree`, `Order.IsSlimKurepaTree`, `Order.isSlimKurepaTree_aleph_one_iff`,
  `Order.IsVerySlimKappaTree`, `Cardinal.IsInaccessible.endExtensionTree_ulift_bool_kurepa_like`.
- **Very slim bound, almost-disjoint functions & stationary colorings**:
  `Order.IsKappaTree.exists_mem_stationary_nodeAt_injective`,
  `Order.IsVerySlimKappaTree.mk_cofinalBranches_lt`,
  `Order.IsVerySlimKappaTree.not_isSlimKurepaTree`,
  `Order.IsKurepaTree.exists_almostDisjoint_functions`, `Cardinal.cofOmegaCardinals`,
  `Cardinal.IsWeaklyInaccessible.isStationary_cofOmegaCardinals`,
  `Order.IsSlimKurepaTree.exists_coloring_no_monochromatic_stationary`.
-/

@[expose] public section
universe u
open Cardinal Ordinal
private lemma isRegularCardinalOrder_ord_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsRegularCardinalOrder κ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.cof_ord]⟩

private lemma aleph0_lt_cof_ord_toType {κ : Cardinal.{u}} (hκ₀ : ℵ₀ < κ) (hκ : κ.IsRegular) :
    ℵ₀ < Order.cof κ.ord.ToType := by rwa [Ordinal.cof_toType, hκ.cof_ord]
namespace Order
/-! ### 1. Cofinal Branches of Set-Theoretic Trees -/
section CofinalBranches
variable {T : Type u} [PartialOrder T]
/-- A subset `b : Set T` of a set-theoretic tree `T` is a **$\kappa$-cofinal branch** if `b` is a
tree chain meeting `treeLevel hT α` for every ordinal `α < κ.ord`. -/
def IsCofinalBranch (hT : IsSetTheoreticTree T) (κ : Cardinal.{u}) (b : Set T) : Prop :=
  IsTreeChain b ∧ ∀ α < κ.ord, (b ∩ treeLevel hT α).Nonempty

theorem isCofinalBranch_def (hT : IsSetTheoreticTree T) (κ : Cardinal.{u}) (b : Set T) :
    IsCofinalBranch hT κ b = (IsTreeChain b ∧ ∀ α < κ.ord, (b ∩ treeLevel hT α).Nonempty) := rfl

@[simp, grind =] theorem isCofinalBranch_iff {hT : IsSetTheoreticTree T} {κ : Cardinal.{u}}
    {b : Set T} :
    IsCofinalBranch hT κ b ↔ IsTreeChain b ∧ ∀ α < κ.ord, (b ∩ treeLevel hT α).Nonempty := Iff.rfl

theorem IsCofinalBranch.isTreeChain {hT : IsSetTheoreticTree T} {κ : Cardinal.{u}} {b : Set T}
    (hb : IsCofinalBranch hT κ b) : IsTreeChain b := hb.1

theorem IsCofinalBranch.inter_treeLevel_nonempty {hT : IsSetTheoreticTree T} {κ : Cardinal.{u}}
    {b : Set T} (hb : IsCofinalBranch hT κ b) {α : Ordinal.{u}} (hα : α < κ.ord) :
    (b ∩ treeLevel hT α).Nonempty := hb.2 α hα

/-- The set `{b : Set T | IsCofinalBranch hT κ b}` of all $\kappa$-cofinal branches of `T`. -/
def cofinalBranches (hT : IsSetTheoreticTree T) (κ : Cardinal.{u}) : Set (Set T) :=
  {b : Set T | IsCofinalBranch hT κ b}

theorem cofinalBranches_def (hT : IsSetTheoreticTree T) (κ : Cardinal.{u}) :
    cofinalBranches hT κ = {b : Set T | IsCofinalBranch hT κ b} := rfl

@[simp, grind =] theorem mem_cofinalBranches_iff {hT : IsSetTheoreticTree T} {κ : Cardinal.{u}}
    {b : Set T} : b ∈ cofinalBranches hT κ ↔ IsCofinalBranch hT κ b := Iff.rfl

section OrderIsoTransport
variable {S : Type u} [PartialOrder S]
/-- Pushforward of `Order.IsCofinalBranch` along an order isomorphism `e : S ≃o T`. -/
theorem IsCofinalBranch.image_orderIso (e : S ≃o T) {hS : IsSetTheoreticTree S}
    (hT : IsSetTheoreticTree T) {κ : Cardinal.{u}} {b : Set S} (hb : IsCofinalBranch hS κ b) :
    IsCofinalBranch hT κ (e '' b) := by
  refine ⟨isTreeChain_iff.mpr fun _ hx _ hy hne ↦ ?_, fun α hα ↦ ?_⟩
  · rcases hx with ⟨x, hxb, rfl⟩; rcases hy with ⟨y, hyb, rfl⟩
    exact (isTreeChain_iff.mp hb.isTreeChain hxb hyb (fun hEq ↦ hne (congrArg e hEq))).imp
      (fun h ↦ e.le_iff_le.mpr h) (fun h ↦ e.le_iff_le.mpr h)
  · obtain ⟨s, hsb, hsα⟩ := hb.inter_treeLevel_nonempty hα
    exact ⟨e s, Set.mem_image_of_mem e hsb, by
      rw [mem_treeLevel_iff, treeHeight_orderIso_apply e hS hT s]; exact mem_treeLevel_iff.mp hsα⟩

theorem isCofinalBranch_image_orderIso_iff (e : S ≃o T) (hS : IsSetTheoreticTree S)
    (hT : IsSetTheoreticTree T) {κ : Cardinal.{u}} {b : Set S} :
    IsCofinalBranch hT κ (e '' b) ↔ IsCofinalBranch hS κ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_orderIso e hT⟩
  have himg : e.symm '' (e '' b) = b := by rw [Set.image_image]; simp [e.symm_apply_apply]
  exact himg ▸ h.image_orderIso e.symm hS

/-- An order isomorphism `e : S ≃o T` induces `cofinalBranches hS κ ≃ cofinalBranches hT κ`. -/
def cofinalBranchesEquivOfOrderIso (e : S ≃o T) (hS : IsSetTheoreticTree S)
    (hT : IsSetTheoreticTree T) (κ : Cardinal.{u}) :
    cofinalBranches hS κ ≃ cofinalBranches hT κ where
  toFun b := ⟨e '' b.1, mem_cofinalBranches_iff.mpr
    ((mem_cofinalBranches_iff.mp b.2).image_orderIso e hT)⟩
  invFun c := ⟨e.symm '' c.1, mem_cofinalBranches_iff.mpr
    ((mem_cofinalBranches_iff.mp c.2).image_orderIso e.symm hS)⟩
  left_inv b := Subtype.ext <| by
    change e.symm '' (e '' b.1) = b.1; rw [Set.image_image]; simp [e.symm_apply_apply]
  right_inv c := Subtype.ext <| by
    change e '' (e.symm '' c.1) = c.1; rw [Set.image_image]; simp [e.apply_symm_apply]

@[simp, grind =] theorem cofinalBranchesEquivOfOrderIso_apply (e : S ≃o T)
    (hS : IsSetTheoreticTree S) (hT : IsSetTheoreticTree T) (κ : Cardinal.{u})
    (b : cofinalBranches hS κ) : (cofinalBranchesEquivOfOrderIso e hS hT κ b).1 = e '' b.1 := rfl

@[simp, grind =] theorem cofinalBranchesEquivOfOrderIso_symm_apply (e : S ≃o T)
    (hS : IsSetTheoreticTree S) (hT : IsSetTheoreticTree T) (κ : Cardinal.{u})
    (c : cofinalBranches hT κ) :
    ((cofinalBranchesEquivOfOrderIso e hS hT κ).symm c).1 = e.symm '' c.1 := rfl

/-- Order-isomorphic set-theoretic trees have the same cardinal number of cofinal branches. -/
theorem mk_cofinalBranches_congr (e : S ≃o T) (hS : IsSetTheoreticTree S)
    (hT : IsSetTheoreticTree T) (κ : Cardinal.{u}) :
    #(cofinalBranches hS κ) = #(cofinalBranches hT κ) :=
  Cardinal.mk_congr (cofinalBranchesEquivOfOrderIso e hS hT κ)
end OrderIsoTransport

section NodeAtAPI
variable {hT : IsSetTheoreticTree T} {κ : Cardinal.{u}} {b : Set T}
/-- Every $\kappa$-cofinal branch `b` meets each level `α < κ.ord` in a unique node. -/
theorem IsCofinalBranch.existsUnique_mem_treeLevel (hb : IsCofinalBranch hT κ b)
    {α : Ordinal.{u}} (hα : α < κ.ord) : ∃! x : T, x ∈ b ∧ x ∈ treeLevel hT α := by
  obtain ⟨x, hxb, hxα⟩ := hb.inter_treeLevel_nonempty hα
  refine ⟨x, ⟨hxb, hxα⟩, fun y ⟨hyb, hyα⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hinc := hT.isTreeIncompatible_of_mem_treeLevel_ne hyα hxα hne
  exact (isTreeChain_iff.mp hb.isTreeChain hyb hxb hne).elim
    (isTreeIncompatible_iff.mp hinc).1 (isTreeIncompatible_iff.mp hinc).2

/-- The unique node of a $\kappa$-cofinal branch `b` lying at level `α < κ.ord`. -/
noncomputable def IsCofinalBranch.nodeAt (hb : IsCofinalBranch hT κ b) (α : Ordinal.{u})
    (hα : α < κ.ord) : T := (hb.existsUnique_mem_treeLevel hα).choose

@[simp] theorem IsCofinalBranch.nodeAt_mem (hb : IsCofinalBranch hT κ b) (α : Ordinal.{u})
    (hα : α < κ.ord) : hb.nodeAt α hα ∈ b := (hb.existsUnique_mem_treeLevel hα).choose_spec.1.1

theorem IsCofinalBranch.nodeAt_mem_treeLevel (hb : IsCofinalBranch hT κ b)
    (α : Ordinal.{u}) (hα : α < κ.ord) : hb.nodeAt α hα ∈ treeLevel hT α :=
  (hb.existsUnique_mem_treeLevel hα).choose_spec.1.2

@[simp, grind =] theorem IsCofinalBranch.treeHeight_nodeAt (hb : IsCofinalBranch hT κ b)
    (α : Ordinal.{u}) (hα : α < κ.ord) : treeHeight hT (hb.nodeAt α hα) = α :=
  mem_treeLevel_iff.mp (hb.nodeAt_mem_treeLevel α hα)

/-- Any element `x ∈ b` of height `α < κ.ord` equals `hb.nodeAt α hα`. -/
theorem IsCofinalBranch.eq_nodeAt_of_mem (hb : IsCofinalBranch hT κ b) {α : Ordinal.{u}}
    (hα : α < κ.ord) {x : T} (hxb : x ∈ b) (hxα : treeHeight hT x = α) : x = hb.nodeAt α hα :=
  (hb.existsUnique_mem_treeLevel hα).choose_spec.2 x ⟨hxb, mem_treeLevel_iff.mpr hxα⟩

/-- For `α < κ.ord`, `b ∩ treeLevel hT α` is the singleton `{hb.nodeAt α hα}`. -/
theorem IsCofinalBranch.inter_treeLevel_eq_singleton (hb : IsCofinalBranch hT κ b)
    {α : Ordinal.{u}} (hα : α < κ.ord) : b ∩ treeLevel hT α = {hb.nodeAt α hα} := by
  ext x; simp only [Set.mem_inter_iff, mem_treeLevel_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxb, hxα⟩ ↦ hb.eq_nodeAt_of_mem hα hxb hxα,
    fun hEq ↦ hEq ▸ ⟨hb.nodeAt_mem α hα, hb.treeHeight_nodeAt α hα⟩⟩

/-- Strict monotonicity of `IsCofinalBranch.nodeAt`: `α < β` implies `nodeAt α < nodeAt β`. -/
theorem IsCofinalBranch.nodeAt_strictMono (hb : IsCofinalBranch hT κ b) {α β : Ordinal.{u}}
    (hα : α < κ.ord) (hβ : β < κ.ord) (hαβ : α < β) : hb.nodeAt α hα < hb.nodeAt β hβ := by
  have hne : hb.nodeAt α hα ≠ hb.nodeAt β hβ := fun hEq ↦
    hαβ.ne (by rw [← hb.treeHeight_nodeAt α hα, ← hb.treeHeight_nodeAt β hβ, hEq])
  rcases isTreeChain_iff.mp hb.isTreeChain (hb.nodeAt_mem α hα) (hb.nodeAt_mem β hβ) hne with
    hle | hge
  · exact lt_of_le_of_ne hle hne
  · exfalso; have hht := hT.treeHeight_le_of_le hge
    rw [hb.treeHeight_nodeAt β hβ, hb.treeHeight_nodeAt α hα] at hht; exact hαβ.not_ge hht

/-- Monotonicity of `IsCofinalBranch.nodeAt`: `α ≤ β` implies `nodeAt α ≤ nodeAt β`. -/
theorem IsCofinalBranch.nodeAt_mono (hb : IsCofinalBranch hT κ b) {α β : Ordinal.{u}}
    (hα : α < κ.ord) (hβ : β < κ.ord) (hαβ : α ≤ β) : hb.nodeAt α hα ≤ hb.nodeAt β hβ :=
  (eq_or_lt_of_le hαβ).elim (fun h ↦ by subst h; exact le_rfl) fun h ↦
    (hb.nodeAt_strictMono hα hβ h).le

@[simp] theorem IsCofinalBranch.nodeAt_lt_nodeAt_iff (hb : IsCofinalBranch hT κ b)
    {α β : Ordinal.{u}} (hα : α < κ.ord) (hβ : β < κ.ord) :
    hb.nodeAt α hα < hb.nodeAt β hβ ↔ α < β :=
  ⟨fun h ↦ by
    have hht := hT.treeHeight_lt_of_lt h
    rwa [hb.treeHeight_nodeAt α hα, hb.treeHeight_nodeAt β hβ] at hht, hb.nodeAt_strictMono hα hβ⟩

@[simp] theorem IsCofinalBranch.nodeAt_le_nodeAt_iff (hb : IsCofinalBranch hT κ b)
    {α β : Ordinal.{u}} (hα : α < κ.ord) (hβ : β < κ.ord) :
    hb.nodeAt α hα ≤ hb.nodeAt β hβ ↔ α ≤ β :=
  ⟨fun h ↦ by
    have hht := hT.treeHeight_le_of_le h
    rwa [hb.treeHeight_nodeAt α hα, hb.treeHeight_nodeAt β hβ] at hht, hb.nodeAt_mono hα hβ⟩

@[simp] theorem IsCofinalBranch.nodeAt_inj (hb : IsCofinalBranch hT κ b) {α β : Ordinal.{u}}
    (hα : α < κ.ord) (hβ : β < κ.ord) : hb.nodeAt α hα = hb.nodeAt β hβ ↔ α = β :=
  ⟨fun h ↦ by rw [← hb.treeHeight_nodeAt α hα, ← hb.treeHeight_nodeAt β hβ, h],
   fun h ↦ by subst h; rfl⟩
end NodeAtAPI

section KappaBranchAPI
variable {κ : Cardinal.{u}}
/-- On a $\kappa$-tree, every $\kappa$-cofinal branch equals `{hb.nodeAt α hα | α < κ.ord}`. -/
theorem IsCofinalBranch.eq_setOf_nodeAt (h : IsKappaTree κ T) {b : Set T}
    (hb : IsCofinalBranch h.isSetTheoreticTree κ b) :
    b = {x : T | ∃ (α : Ordinal.{u}) (hα : α < κ.ord), hb.nodeAt α hα = x} := by
  ext x; refine ⟨fun hxb ↦ ⟨treeHeight h.isSetTheoreticTree x, h.treeHeight_lt x,
    (hb.eq_nodeAt_of_mem (h.treeHeight_lt x) hxb rfl).symm⟩, ?_⟩
  rintro ⟨α, hα, rfl⟩; exact hb.nodeAt_mem α hα

/-- On a $\kappa$-tree, every $\kappa$-cofinal branch `b` is order-isomorphic to `κ.ord.ToType`. -/
noncomputable def IsCofinalBranch.orderIsoToType (h : IsKappaTree κ T) {b : Set T}
    (hb : IsCofinalBranch h.isSetTheoreticTree κ b) : κ.ord.ToType ≃o b :=
  have hlt : ∀ x : b, treeHeight h.isSetTheoreticTree x.1 <
      Ordinal.type (α := κ.ord.ToType) LT.lt :=
    fun x ↦ (Ordinal.type_toType κ.ord).symm ▸ h.treeHeight_lt x.1
  { toFun := fun i ↦ ⟨hb.nodeAt (Ordinal.typein LT.lt i) (Ordinal.typein_lt_self i),
      hb.nodeAt_mem _ _⟩
    invFun := fun x ↦ Ordinal.enum LT.lt ⟨treeHeight h.isSetTheoreticTree x.1, hlt x⟩
    left_inv := fun i ↦ Ordinal.typein_injective LT.lt <| (Ordinal.typein_enum LT.lt _).trans
      (hb.treeHeight_nodeAt (Ordinal.typein LT.lt i) (Ordinal.typein_lt_self i))
    right_inv := fun x ↦ Subtype.ext
      ((hb.eq_nodeAt_of_mem (Ordinal.typein_lt_self _) x.2
        (Ordinal.typein_enum LT.lt (hlt x)).symm).symm)
    map_rel_iff' := fun {i j} ↦
      (hb.nodeAt_le_nodeAt_iff (Ordinal.typein_lt_self i) (Ordinal.typein_lt_self j)).trans
        (Ordinal.typein (α := κ.ord.ToType) LT.lt).le_iff_le }

/-- Every $\kappa$-cofinal branch on a $\kappa$-tree has cardinality `κ`. -/
theorem IsCofinalBranch.mk_eq (h : IsKappaTree κ T) {b : Set T}
    (hb : IsCofinalBranch h.isSetTheoreticTree κ b) : #b = κ :=
  (Cardinal.mk_congr (hb.orderIsoToType h).toEquiv.symm).trans (Cardinal.mk_ord_toType κ)

/-- Every $\kappa$-cofinal branch on a $\kappa$-tree is downward closed under `≤`. -/
theorem IsCofinalBranch.mem_of_le (h : IsKappaTree κ T) {b : Set T}
    (hb : IsCofinalBranch h.isSetTheoreticTree κ b) {x y : T} (hx : x ∈ b) (hyx : y ≤ x) :
    y ∈ b := by
  let hT := h.isSetTheoreticTree
  have hα : treeHeight hT y < κ.ord := h.treeHeight_lt y
  have hβ : treeHeight hT x < κ.ord := h.treeHeight_lt x
  have hzx : hb.nodeAt (treeHeight hT y) hα ≤ x := by
    rw [hb.eq_nodeAt_of_mem hβ hx rfl]; exact hb.nodeAt_mono hα hβ (hT.treeHeight_le_of_le hyx)
  have hEq : y = hb.nodeAt (treeHeight hT y) hα := by
    by_contra hne
    have hinc := hT.isTreeIncompatible_of_mem_treeLevel_ne (mem_treeLevel_iff.mpr rfl)
      (hb.nodeAt_mem_treeLevel (treeHeight hT y) hα) hne
    exact (hT.comparable_of_le_common hyx hzx).elim
      (isTreeIncompatible_iff.mp hinc).1 (isTreeIncompatible_iff.mp hinc).2
  exact hEq ▸ hb.nodeAt_mem (treeHeight hT y) hα

/-- Every $\kappa$-cofinal branch on a $\kappa$-tree is a lower set (`IsLowerSet`). -/
theorem IsCofinalBranch.isLowerSet (h : IsKappaTree κ T) {b : Set T}
    (hb : IsCofinalBranch h.isSetTheoreticTree κ b) : IsLowerSet b :=
  fun _ _ hyx hx ↦ hb.mem_of_le h hx hyx

/-- Extensionality of $\kappa$-cofinal branches on a $\kappa$-tree via `nodeAt`. -/
theorem IsCofinalBranch.ext_nodeAt (h : IsKappaTree κ T) {b₁ b₂ : Set T}
    (hb₁ : IsCofinalBranch h.isSetTheoreticTree κ b₁)
    (hb₂ : IsCofinalBranch h.isSetTheoreticTree κ b₂)
    (heq : ∀ (α : Ordinal.{u}) (hα : α < κ.ord), hb₁.nodeAt α hα = hb₂.nodeAt α hα) :
    b₁ = b₂ := by
  rw [hb₁.eq_setOf_nodeAt h, hb₂.eq_setOf_nodeAt h]; ext x
  exact ⟨fun ⟨α, hα, hx⟩ ↦ ⟨α, hα, (heq α hα).symm.trans hx⟩,
    fun ⟨α, hα, hx⟩ ↦ ⟨α, hα, (heq α hα).trans hx⟩⟩

/-- **Eventual divergence of distinct cofinal branches**: on a $\kappa$-tree `T`, any two distinct
$\kappa$-cofinal branches `b₁ ≠ b₂` diverge at some level `β₀ < κ.ord` and remain distinct at every
higher level `β ∈ [β₀, κ.ord)`. -/
theorem IsCofinalBranch.exists_forall_nodeAt_ne_of_ne (h : IsKappaTree κ T) {b₁ b₂ : Set T}
    (hb₁ : IsCofinalBranch h.isSetTheoreticTree κ b₁)
    (hb₂ : IsCofinalBranch h.isSetTheoreticTree κ b₂) (hne : b₁ ≠ b₂) :
    ∃ β₀ < κ.ord, ∀ (β : Ordinal.{u}) (hβ : β < κ.ord), β₀ ≤ β →
      hb₁.nodeAt β hβ ≠ hb₂.nodeAt β hβ := by
  have hnot : ¬ ∀ (α : Ordinal.{u}) (hα : α < κ.ord), hb₁.nodeAt α hα = hb₂.nodeAt α hα :=
    fun hall ↦ hne (hb₁.ext_nodeAt h hb₂ hall)
  push Not at hnot; obtain ⟨β₀, hβ₀, hne₀⟩ := hnot
  refine ⟨β₀, hβ₀, fun β hβ hle hEq ↦ ?_⟩
  have h1 : hb₁.nodeAt β₀ hβ₀ ≤ hb₁.nodeAt β hβ := hb₁.nodeAt_mono hβ₀ hβ hle
  have h2 : hb₂.nodeAt β₀ hβ₀ ≤ hb₁.nodeAt β hβ := hEq ▸ hb₂.nodeAt_mono hβ₀ hβ hle
  have hinc := h.isSetTheoreticTree.isTreeIncompatible_of_mem_treeLevel_ne
    (hb₁.nodeAt_mem_treeLevel β₀ hβ₀) (hb₂.nodeAt_mem_treeLevel β₀ hβ₀) hne₀
  exact (h.isSetTheoreticTree.comparable_of_le_common h1 h2).elim
    (isTreeIncompatible_iff.mp hinc).1 (isTreeIncompatible_iff.mp hinc).2
end KappaBranchAPI
end CofinalBranches
/-! ### 2. Kurepa Trees, Slim $\kappa$-Kurepa Trees, Very Slim $\kappa$-Trees, and Witnesses -/
/-- A partial order `T` is a **Kurepa tree** if it is an $\omega_1$-tree whose levels below
$\omega_1$ are all countable (`≤ ℵ₀`) and whose set of $\aleph_1$-cofinal branches has cardinality
at least $\aleph_2$. -/
def IsKurepaTree (T : Type u) [PartialOrder T] : Prop :=
  ∃ h : IsOmega1Tree T, (∀ α < (Cardinal.aleph 1).ord, #(treeLevel h.isSetTheoreticTree α) ≤ ℵ₀) ∧
    Cardinal.aleph 2 ≤ #(cofinalBranches h.isSetTheoreticTree (Cardinal.aleph 1))

theorem isKurepaTree_def (T : Type u) [PartialOrder T] :
    IsKurepaTree T = (∃ h : IsOmega1Tree T,
      (∀ α < (Cardinal.aleph 1).ord, #(treeLevel h.isSetTheoreticTree α) ≤ ℵ₀) ∧
      Cardinal.aleph 2 ≤ #(cofinalBranches h.isSetTheoreticTree (Cardinal.aleph 1))) := rfl

@[simp, grind =] theorem isKurepaTree_iff {T : Type u} [PartialOrder T] :
    IsKurepaTree T ↔ ∃ h : IsOmega1Tree T,
      (∀ α < (Cardinal.aleph 1).ord, #(treeLevel h.isSetTheoreticTree α) ≤ ℵ₀) ∧
      Cardinal.aleph 2 ≤ #(cofinalBranches h.isSetTheoreticTree (Cardinal.aleph 1)) := Iff.rfl

/-- **Kurepa's Hypothesis** (`KH`, Kurepa 1935; Silver 1971): there exists a Kurepa tree in
universe `u`. Both `KH` and `¬ KH` are independent of ZFC (Solovay; Silver 1971), so this is kept
strictly as a canonical `Prop` predicate. -/
def KurepaHypothesis : Prop := ∃ (T : Type u) (_ : PartialOrder T), IsKurepaTree T

theorem kurepaHypothesis_def :
    KurepaHypothesis.{u} = ∃ (T : Type u) (_ : PartialOrder T), IsKurepaTree T := rfl

@[simp, grind =] theorem kurepaHypothesis_iff :
    KurepaHypothesis.{u} ↔ ∃ (T : Type u) (_ : PartialOrder T), IsKurepaTree T := Iff.rfl

/-- A partial order `T` is a **slim $\kappa$-tree** if it is a $\kappa$-tree whose `β`-th level has
cardinality at most `max β.card ℵ₀` for every `β < κ.ord`. -/
def IsSlimKappaTree (κ : Cardinal.{u}) (T : Type u) [PartialOrder T] : Prop :=
  ∃ h : IsKappaTree κ T, ∀ β < κ.ord, #(treeLevel h.isSetTheoreticTree β) ≤ max β.card ℵ₀

theorem isSlimKappaTree_def (κ : Cardinal.{u}) (T : Type u) [PartialOrder T] :
    IsSlimKappaTree κ T = (∃ h : IsKappaTree κ T,
      ∀ β < κ.ord, #(treeLevel h.isSetTheoreticTree β) ≤ max β.card ℵ₀) := rfl

@[simp, grind =] theorem isSlimKappaTree_iff {κ : Cardinal.{u}} {T : Type u} [PartialOrder T] :
    IsSlimKappaTree κ T ↔ ∃ h : IsKappaTree κ T,
      ∀ β < κ.ord, #(treeLevel h.isSetTheoreticTree β) ≤ max β.card ℵ₀ := Iff.rfl

/-- A partial order `T` is a **slim $\kappa$-Kurepa tree** if it is a slim $\kappa$-tree whose set
of $\kappa$-cofinal branches has cardinality at least `Order.succ κ` ($\kappa^+$). -/
def IsSlimKurepaTree (κ : Cardinal.{u}) (T : Type u) [PartialOrder T] : Prop :=
  ∃ h : IsKappaTree κ T, (∀ β < κ.ord, #(treeLevel h.isSetTheoreticTree β) ≤ max β.card ℵ₀) ∧
    Order.succ κ ≤ #(cofinalBranches h.isSetTheoreticTree κ)

theorem isSlimKurepaTree_def (κ : Cardinal.{u}) (T : Type u) [PartialOrder T] :
    IsSlimKurepaTree κ T = (∃ h : IsKappaTree κ T,
      (∀ β < κ.ord, #(treeLevel h.isSetTheoreticTree β) ≤ max β.card ℵ₀) ∧
      Order.succ κ ≤ #(cofinalBranches h.isSetTheoreticTree κ)) := rfl

@[simp, grind =] theorem isSlimKurepaTree_iff {κ : Cardinal.{u}} {T : Type u} [PartialOrder T] :
    IsSlimKurepaTree κ T ↔ ∃ h : IsKappaTree κ T,
      (∀ β < κ.ord, #(treeLevel h.isSetTheoreticTree β) ≤ max β.card ℵ₀) ∧
      Order.succ κ ≤ #(cofinalBranches h.isSetTheoreticTree κ) := Iff.rfl

/-- A partial order `T` is a **very slim $\kappa$-tree** if it is a $\kappa$-tree whose infinite
levels `ω ≤ β < κ.ord` satisfy `#(treeLevel _ β) < β.card`. -/
def IsVerySlimKappaTree (κ : Cardinal.{u}) (T : Type u) [PartialOrder T] : Prop :=
  ∃ h : IsKappaTree κ T,
    ∀ β : Ordinal.{u}, Ordinal.omega0 ≤ β → β < κ.ord → #(treeLevel h.isSetTheoreticTree β) < β.card

theorem isVerySlimKappaTree_def (κ : Cardinal.{u}) (T : Type u) [PartialOrder T] :
    IsVerySlimKappaTree κ T = (∃ h : IsKappaTree κ T, ∀ β : Ordinal.{u}, Ordinal.omega0 ≤ β →
      β < κ.ord → #(treeLevel h.isSetTheoreticTree β) < β.card) := rfl

@[simp, grind =] theorem isVerySlimKappaTree_iff {κ : Cardinal.{u}} {T : Type u} [PartialOrder T] :
    IsVerySlimKappaTree κ T ↔ ∃ h : IsKappaTree κ T, ∀ β : Ordinal.{u}, Ordinal.omega0 ≤ β →
      β < κ.ord → #(treeLevel h.isSetTheoreticTree β) < β.card := Iff.rfl

section TreeProjectionsAndEquiv
variable {κ : Cardinal.{u}} {T : Type u} [PartialOrder T]
theorem IsKurepaTree.isOmega1Tree (h : IsKurepaTree T) : IsOmega1Tree T := h.1

theorem IsKurepaTree.mk_treeLevel_le_aleph0 (h : IsKurepaTree T) {α : Ordinal.{u}}
    (hα : α < (Cardinal.aleph 1).ord) :
    #(treeLevel h.isOmega1Tree.isSetTheoreticTree α) ≤ ℵ₀ := h.2.1 α hα

theorem IsKurepaTree.aleph_two_le_mk_cofinalBranches (h : IsKurepaTree T) :
    Cardinal.aleph 2 ≤ #(cofinalBranches h.isOmega1Tree.isSetTheoreticTree (Cardinal.aleph 1)) :=
  h.2.2

/-- Every Kurepa tree has total node cardinality exactly `ℵ₁`. -/
theorem IsKurepaTree.mk_eq_aleph_one (h : IsKurepaTree T) : #T = Cardinal.aleph 1 :=
  h.isOmega1Tree.mk_eq_aleph_one

theorem IsSlimKappaTree.isKappaTree (h : IsSlimKappaTree κ T) : IsKappaTree κ T := h.1

theorem IsSlimKappaTree.mk_treeLevel_le (h : IsSlimKappaTree κ T) {β : Ordinal.{u}}
    (hβ : β < κ.ord) : #(treeLevel h.isKappaTree.isSetTheoreticTree β) ≤ max β.card ℵ₀ :=
  h.2 β hβ

theorem IsSlimKurepaTree.isKappaTree (h : IsSlimKurepaTree κ T) : IsKappaTree κ T := h.1

theorem IsSlimKurepaTree.isSlimKappaTree (h : IsSlimKurepaTree κ T) : IsSlimKappaTree κ T :=
  ⟨h.1, h.2.1⟩

theorem IsSlimKurepaTree.mk_treeLevel_le (h : IsSlimKurepaTree κ T) {β : Ordinal.{u}}
    (hβ : β < κ.ord) : #(treeLevel h.isKappaTree.isSetTheoreticTree β) ≤ max β.card ℵ₀ :=
  h.2.1 β hβ

theorem IsSlimKurepaTree.succ_le_mk_cofinalBranches (h : IsSlimKurepaTree κ T) :
    Order.succ κ ≤ #(cofinalBranches h.isKappaTree.isSetTheoreticTree κ) := h.2.2

theorem IsVerySlimKappaTree.isKappaTree (h : IsVerySlimKappaTree κ T) : IsKappaTree κ T := h.1

theorem IsVerySlimKappaTree.mk_treeLevel_lt (h : IsVerySlimKappaTree κ T) {β : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ β) (hβ : β < κ.ord) :
    #(treeLevel h.isKappaTree.isSetTheoreticTree β) < β.card := h.2 β hω hβ

/-- At $\kappa = \aleph_1$, a slim $\kappa$-Kurepa tree is equivalent to a classical Kurepa tree. -/
theorem isSlimKurepaTree_aleph_one_iff :
    IsSlimKurepaTree (Cardinal.aleph 1) T ↔ IsKurepaTree T := by
  have hmax : ∀ β < (Cardinal.aleph.{u} 1).ord, max β.card ℵ₀ = ℵ₀ := fun β hβ ↦
    max_eq_right <| Order.le_of_lt_succ <| by rw [Cardinal.succ_aleph0]; exact Cardinal.lt_ord.mp hβ
  have hsucc : Order.succ (Cardinal.aleph.{u} 1) = Cardinal.aleph.{u} 2 := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two]
  exact ⟨fun ⟨h, hlev, hbr⟩ ↦
      ⟨isOmega1Tree_def T ▸ h, fun α hα ↦ hmax α hα ▸ hlev α hα, hsucc ▸ hbr⟩,
    fun ⟨h, hlev, hbr⟩ ↦
      ⟨isOmega1Tree_def T ▸ h, fun β hβ ↦ (hmax β hβ).symm ▸ hlev β hβ, hsucc.symm ▸ hbr⟩⟩

/-- Order-isomorphic partial orders simultaneously satisfy `IsSlimKurepaTree κ`. -/
theorem isSlimKurepaTree_iff_of_orderIso {S : Type u} [PartialOrder S] (e : S ≃o T) :
    IsSlimKurepaTree κ S ↔ IsSlimKurepaTree κ T := by
  have fwd : ∀ {A B : Type u} [PartialOrder A] [PartialOrder B],
      (A ≃o B) → IsSlimKurepaTree κ A → IsSlimKurepaTree κ B :=
    fun {A B} _ _ f ⟨hA, hlev, hbr⟩ ↦ by
      have hB : IsKappaTree κ B := (isKappaTree_iff_of_orderIso f).mp hA
      refine ⟨hB, fun β hβ ↦ ?_, ?_⟩
      · refine (Cardinal.mk_congr {
          toFun := fun y ↦ ⟨f.symm y.1, by
            rw [mem_treeLevel_iff, ← treeHeight_orderIso_apply f hA.isSetTheoreticTree
              hB.isSetTheoreticTree, f.apply_symm_apply]; exact mem_treeLevel_iff.mp y.2⟩
          invFun := fun x ↦ ⟨f x.1, by
            rw [mem_treeLevel_iff, treeHeight_orderIso_apply f hA.isSetTheoreticTree
              hB.isSetTheoreticTree]; exact mem_treeLevel_iff.mp x.2⟩
          left_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1)
          right_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1) }).trans_le (hlev β hβ)
      · rwa [← mk_cofinalBranches_congr f hA.isSetTheoreticTree hB.isSetTheoreticTree κ]
  exact ⟨fwd e, fwd e.symm⟩

/-- Order-isomorphic partial orders simultaneously satisfy `IsKurepaTree`. -/
theorem isKurepaTree_iff_of_orderIso {S : Type u} [PartialOrder S] (e : S ≃o T) :
    IsKurepaTree S ↔ IsKurepaTree T := by
  rw [← isSlimKurepaTree_aleph_one_iff, ← isSlimKurepaTree_aleph_one_iff]
  exact isSlimKurepaTree_iff_of_orderIso e
end TreeProjectionsAndEquiv

section BenchmarkWitnesses
/-- Each level `β < κ.ord` of the canonical ordinal tree `κ.ord.ToType` is a singleton. -/
theorem mk_treeLevel_ord_toType {κ : Cardinal.{u}} {β : Ordinal.{u}} (hβ : β < κ.ord) :
    #(treeLevel (isSetTheoreticTree_of_wellFoundedLT κ.ord.ToType) β) = 1 := by
  have hβ' : β < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
  let x₀ : κ.ord.ToType := Ordinal.enum LT.lt ⟨β, hβ'⟩
  have hEq : treeLevel (isSetTheoreticTree_of_wellFoundedLT κ.ord.ToType) β = {x₀} := by
    ext x; rw [mem_treeLevel_iff, Set.mem_singleton_iff]
    have hht : treeHeight (isSetTheoreticTree_of_wellFoundedLT κ.ord.ToType) x =
        Ordinal.typein LT.lt x := treeHeight_of_wellFoundedLT x
    rw [hht]
    exact ⟨fun hx ↦ Ordinal.typein_injective LT.lt (hx.trans (Ordinal.typein_enum LT.lt hβ').symm),
      fun hx ↦ hx ▸ Ordinal.typein_enum LT.lt hβ'⟩
  rw [hEq, Cardinal.mk_singleton]

/-- On `κ.ord.ToType`, `Set.univ` is the unique $\kappa$-cofinal branch. -/
theorem cofinalBranches_ord_toType (κ : Cardinal.{u}) :
    cofinalBranches (isSetTheoreticTree_of_wellFoundedLT κ.ord.ToType) κ = {Set.univ} := by
  ext b; rw [mem_cofinalBranches_iff, Set.mem_singleton_iff]
  refine ⟨fun hb ↦ Set.eq_univ_of_forall fun x ↦ ?_, fun hEq ↦ ?_⟩
  · obtain ⟨y, hyb, hyht⟩ := hb.inter_treeLevel_nonempty (Ordinal.typein_lt_self x)
    rw [mem_treeLevel_iff] at hyht
    rwa [Ordinal.typein_injective LT.lt ((treeHeight_of_wellFoundedLT y).symm.trans hyht)] at hyb
  · subst hEq; refine ⟨isTreeChain_iff.mpr fun x _ y _ _ ↦ le_total x y, fun α hα ↦ ?_⟩
    have hα' : α < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
    exact ⟨Ordinal.enum LT.lt ⟨α, hα'⟩, Set.mem_univ _, by
      rw [mem_treeLevel_iff, treeHeight_of_wellFoundedLT]; exact Ordinal.typein_enum LT.lt hα'⟩

@[simp] theorem mk_cofinalBranches_ord_toType (κ : Cardinal.{u}) :
    #(cofinalBranches (isSetTheoreticTree_of_wellFoundedLT κ.ord.ToType) κ) = 1 := by
  rw [cofinalBranches_ord_toType, Cardinal.mk_singleton]

/-- Positive witness: `κ.ord.ToType` is a slim $\kappa$-tree for every cardinal `κ > 1`. -/
theorem isSlimKappaTree_ord_toType {κ : Cardinal.{u}} (hκ : 1 < κ) :
    IsSlimKappaTree κ κ.ord.ToType :=
  ⟨isKappaTree_ord_toType hκ, fun _ hβ ↦
    (mk_treeLevel_ord_toType hβ).trans_le (one_lt_aleph0.le.trans (le_max_right _ ℵ₀))⟩

/-- Positive witness: `κ.ord.ToType` is a very slim $\kappa$-tree for every cardinal `κ > 1`. -/
theorem isVerySlimKappaTree_ord_toType {κ : Cardinal.{u}} (hκ : 1 < κ) :
    IsVerySlimKappaTree κ κ.ord.ToType :=
  ⟨isKappaTree_ord_toType hκ, fun _ hω hβ ↦ (mk_treeLevel_ord_toType hβ).trans_lt <|
    one_lt_aleph0.trans_le (by simpa [Ordinal.card_omega0] using Ordinal.card_le_card hω)⟩

/-- Negative witness: for `0 < κ`, `κ.ord.ToType` is not a slim $\kappa$-Kurepa tree. -/
theorem not_isSlimKurepaTree_ord_toType {κ : Cardinal.{u}} (hκ : 0 < κ) :
    ¬ IsSlimKurepaTree κ κ.ord.ToType := fun h ↦
  (((Cardinal.one_le_iff_pos.mpr hκ).trans_lt (Order.lt_succ κ)).trans_le
    h.succ_le_mk_cofinalBranches).ne' (mk_cofinalBranches_ord_toType κ)

/-- Negative witness: `(Cardinal.aleph 1).ord.ToType` is not a Kurepa tree. -/
theorem not_isKurepaTree_aleph_one_ord_toType :
    ¬ IsKurepaTree (Cardinal.aleph.{u} 1).ord.ToType :=
  isSlimKurepaTree_aleph_one_iff.not.mp
    (not_isSlimKurepaTree_ord_toType (aleph0_pos.trans Cardinal.aleph0_lt_aleph_one))

/-- Sharpness of `Ordinal.omega0 ≤ β` in `Order.IsVerySlimKappaTree`: for `0 < κ`, no $\kappa$-tree
satisfies `#(treeLevel _ β) < β.card` for all `β < κ.ord`, since `(0 : Ordinal).card = 0`. -/
theorem not_forall_mk_treeLevel_lt_card {κ : Cardinal.{u}} (hκ : 0 < κ) {T : Type u}
    [PartialOrder T] (h : IsKappaTree κ T) :
    ¬ ∀ β < κ.ord, #(treeLevel h.isSetTheoreticTree β) < β.card := fun hall ↦ by
  have hlt := hall 0 (Cardinal.ord_pos.mpr hκ); rw [Ordinal.card_zero] at hlt
  exact hlt.not_ge zero_le

/-- Level `β < κ.ord` of `EndExtensionTree κ.ord.ToType (ULift.{u} Bool)` has size `2 ^ β.card`. -/
theorem mk_treeLevel_endExtensionTree_ulift_bool {κ : Cardinal.{u}} {β : Ordinal.{u}}
    (hβ : β < κ.ord) :
    #(treeLevel (isSetTheoreticTree_endExtensionTree κ.ord.ToType (ULift.{u} Bool)) β) =
      (2 : Cardinal.{u}) ^ β.card := by
  have h := mk_treeLevel_endExtensionTree_lift κ (ULift.{u} Bool) hβ
  simpa only [Ordinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_bool,
    Cardinal.lift_ofNat] using h

/-- The binary sequence tree `EndExtensionTree κ.ord.ToType (ULift.{u} Bool)` (${}^{<\kappa}2$ in
universe `u`) is a $\kappa$-tree iff `κ` is a strong prelimit cardinal (`∀ μ < κ, 2 ^ μ < κ`). -/
theorem isKappaTree_endExtensionTree_ulift_bool_iff (κ : Cardinal.{u}) :
    IsKappaTree κ (EndExtensionTree κ.ord.ToType (ULift.{u} Bool)) ↔ κ.IsStrongPrelimit := by
  constructor
  · intro h μ hμ
    have hord : μ.ord < κ.ord := Cardinal.ord_lt_ord.mpr hμ
    have hlt := h.mk_treeLevel_lt hord
    rwa [mk_treeLevel_endExtensionTree_ulift_bool hord, Cardinal.card_ord] at hlt
  · intro hκ
    refine ⟨isSetTheoreticTree_endExtensionTree _ (ULift.{u} Bool), fun α hα ↦ ?_, fun α hα ↦ ?_,
      Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_⟩
    · have hα' : α < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
      exact ⟨⟨Ordinal.enum LT.lt ⟨α, hα'⟩, fun _ ↦ ULift.up false⟩, by
        rw [mem_treeLevel_iff, treeHeight_endExtensionTree_lift, Ordinal.lift_id]
        exact Ordinal.typein_enum LT.lt hα'⟩
    · rw [mk_treeLevel_endExtensionTree_ulift_bool hα]
      exact hκ (Cardinal.lt_ord.mp hα)
    · rw [mem_treeLevel_iff, treeHeight_endExtensionTree_lift, Ordinal.lift_id] at hs
      exact (Ordinal.typein_lt_self s.len).ne hs

/-- For any strong prelimit cardinal `κ`, the binary sequence tree
`EndExtensionTree κ.ord.ToType (ULift.{u} Bool)` (${}^{<\kappa}2$ in universe `u`) is a
$\kappa$-tree. -/
theorem isKappaTree_endExtensionTree_ulift_bool {κ : Cardinal.{u}} (hκ : κ.IsStrongPrelimit) :
    IsKappaTree κ (EndExtensionTree κ.ord.ToType (ULift.{u} Bool)) :=
  (isKappaTree_endExtensionTree_ulift_bool_iff κ).mpr hκ

/-- For infinite `κ` (`ℵ₀ ≤ κ`), full binary sequences `κ.ord.ToType → ULift.{u} Bool` correspond
bijectively to $\kappa$-cofinal branches of `EndExtensionTree κ.ord.ToType (ULift.{u} Bool)`. -/
noncomputable def cofinalBranchesEndExtensionTreeEquiv {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (κ.ord.ToType → ULift.{u} Bool) ≃
      cofinalBranches (isSetTheoreticTree_endExtensionTree κ.ord.ToType (ULift.{u} Bool)) κ := by
  let hT := isSetTheoreticTree_endExtensionTree κ.ord.ToType (ULift.{u} Bool)
  let rk := Ordinal.typein (α := κ.ord.ToType) LT.lt
  have hlim : Order.IsSuccPrelimit (Ordinal.type (α := κ.ord.ToType) LT.lt) := by
    rw [Ordinal.type_toType]; exact (Cardinal.isSuccLimit_ord hκ).isSuccPrelimit
  have : NoMaxOrder κ.ord.ToType := Ordinal.isSuccPrelimit_type_lt_iff.mp hlim
  let branchSet (f : κ.ord.ToType → ULift.{u} Bool) :
      Set (EndExtensionTree κ.ord.ToType (ULift.{u} Bool)) :=
    Set.range fun x : κ.ord.ToType ↦ ⟨x, fun i ↦ f i.1⟩
  have branchOf : ∀ f, IsCofinalBranch hT κ (branchSet f) := fun f ↦ by
    refine ⟨isTreeChain_iff.mpr ?_, fun α hα ↦ ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
      exact (le_total x y).imp (fun hxy ↦ ⟨hxy, fun _ _ ↦ rfl⟩) (fun hyx ↦ ⟨hyx, fun _ _ ↦ rfl⟩)
    · have hα' : α < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
      exact ⟨⟨Ordinal.enum LT.lt ⟨α, hα'⟩, fun i ↦ f i.1⟩, Set.mem_range_self _, by
        rw [mem_treeLevel_iff, treeHeight_endExtensionTree_lift, Ordinal.lift_id]
        exact Ordinal.typein_enum LT.lt hα'⟩
  have len_nodeAt : ∀ {b : Set _} (hb : IsCofinalBranch hT κ b)
      (y : κ.ord.ToType), (hb.nodeAt (rk y) (Ordinal.typein_lt_self y)).len = y := fun hb y ↦ by
    apply Ordinal.typein_injective LT.lt
    have hht := hb.treeHeight_nodeAt (rk y) (Ordinal.typein_lt_self y)
    rwa [treeHeight_endExtensionTree_lift, Ordinal.lift_id] at hht
  have hht_lt : ∀ s : EndExtensionTree κ.ord.ToType (ULift.{u} Bool), treeHeight hT s < κ.ord :=
    fun s ↦ by
      rw [treeHeight_endExtensionTree_lift, Ordinal.lift_id]
      exact Ordinal.typein_lt_self s.len
  let inv : cofinalBranches hT κ → κ.ord.ToType → ULift.{u} Bool := fun b x ↦
    let hb := mem_cofinalBranches_iff.mp b.2; let y := (exists_gt x).choose
    (hb.nodeAt (rk y) (Ordinal.typein_lt_self y)).val
      ⟨x, (len_nodeAt hb y).symm ▸ (exists_gt x).choose_spec⟩
  refine {
    toFun := fun f ↦ ⟨branchSet f, mem_cofinalBranches_iff.mpr (branchOf f)⟩
    invFun := inv
    left_inv := fun f ↦ funext fun x ↦ by
      let y : κ.ord.ToType := (exists_gt x).choose
      have hEq : (⟨y, fun i ↦ f i.1⟩ : EndExtensionTree κ.ord.ToType (ULift.{u} Bool)) =
          (branchOf f).nodeAt (rk y) (Ordinal.typein_lt_self y) :=
        (branchOf f).eq_nodeAt_of_mem (Ordinal.typein_lt_self y) (Set.mem_range_self y)
          (by rw [treeHeight_endExtensionTree_lift, Ordinal.lift_id])
      exact EndExtensionTree.val_eq_of_le hEq.symm.le _
    right_inv := fun b ↦ Subtype.ext <| by
      let hb := mem_cofinalBranches_iff.mp b.2; change branchSet (inv b) = b.1
      have hnode_eq : ∀ (α : Ordinal.{u}) (hα : α < κ.ord),
          (branchOf (inv b)).nodeAt α hα = hb.nodeAt α hα := fun α hα ↦ by
        have hα' : α < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
        let z : κ.ord.ToType := Ordinal.enum LT.lt ⟨α, hα'⟩
        have hz : rk z = α := Ordinal.typein_enum LT.lt hα'
        have h1 : (⟨z, fun i ↦ inv b i.1⟩ : EndExtensionTree κ.ord.ToType (ULift.{u} Bool)) =
            (branchOf (inv b)).nodeAt α hα :=
          (branchOf (inv b)).eq_nodeAt_of_mem hα (Set.mem_range_self z)
            (by rw [treeHeight_endExtensionTree_lift, Ordinal.lift_id]; exact hz)
        have hbz : hb.nodeAt α hα = hb.nodeAt (rk z) (Ordinal.typein_lt_self z) := by
          congr 1; exact hz.symm
        rw [← h1, hbz]; refine EndExtensionTree.ext (len_nodeAt hb z).symm fun x hx ↦ ?_
        let y : κ.ord.ToType := (exists_gt x).choose
        rcases le_total y z with hyz | hzy
        · exact EndExtensionTree.val_eq_of_le (hb.nodeAt_mono _ _ (rk.le_iff_le.mpr hyz))
            ((len_nodeAt hb y).symm ▸ (exists_gt x).choose_spec)
        · exact (EndExtensionTree.val_eq_of_le (hb.nodeAt_mono _ _ (rk.le_iff_le.mpr hzy))
            ((len_nodeAt hb z).symm ▸ hx)).symm
      ext s
      constructor
      · intro hs
        have hEq := (branchOf (inv b)).eq_nodeAt_of_mem (hht_lt s) hs rfl
        rw [hEq, hnode_eq _ (hht_lt s)]; exact hb.nodeAt_mem _ _
      · intro hs
        have hEq := hb.eq_nodeAt_of_mem (hht_lt s) hs rfl
        rw [hEq, ← hnode_eq _ (hht_lt s)]; exact (branchOf (inv b)).nodeAt_mem _ _ }

/-- For `ℵ₀ ≤ κ`, `EndExtensionTree κ.ord.ToType (ULift.{u} Bool)` has `2 ^ κ` cofinal branches. -/
theorem mk_cofinalBranches_endExtensionTree_ulift_bool {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    #(cofinalBranches (isSetTheoreticTree_endExtensionTree κ.ord.ToType (ULift.{u} Bool)) κ) =
      (2 : Cardinal.{u}) ^ κ := by
  calc #(cofinalBranches (isSetTheoreticTree_endExtensionTree κ.ord.ToType (ULift.{u} Bool)) κ)
      = #(κ.ord.ToType → ULift.{u} Bool) :=
          (Cardinal.mk_congr (cofinalBranchesEndExtensionTreeEquiv hκ)).symm
    _ = (2 : Cardinal.{u}) ^ κ := by
          rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
            Cardinal.mk_bool, Cardinal.lift_ofNat, Cardinal.mk_ord_toType]

/-- For `ℵ₀ < κ`, `EndExtensionTree κ.ord.ToType (ULift.{u} Bool)` is **not** a slim $\kappa$-tree.
-/
theorem not_isSlimKappaTree_endExtensionTree_ulift_bool {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    ¬ IsSlimKappaTree κ (EndExtensionTree κ.ord.ToType (ULift.{u} Bool)) := fun h ↦ by
  have hω : Ordinal.omega0 < κ.ord := by rw [← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]; exact hκ
  have hle := h.mk_treeLevel_le hω
  have hEq : #(treeLevel h.isKappaTree.isSetTheoreticTree Ordinal.omega0) =
      (2 : Cardinal.{u}) ^ ℵ₀ := by
    simpa [Ordinal.card_omega0] using mk_treeLevel_endExtensionTree_ulift_bool hω
  rw [hEq, Ordinal.card_omega0, max_self] at hle; exact (Cardinal.cantor ℵ₀).not_ge hle
end BenchmarkWitnesses
/-! ### 3. Non-Existence of Very Slim $\kappa$-Kurepa Trees -/
section VerySlimBound
private lemma succ_mul_succ_lt_of_succ_lt {θ κ : Cardinal.{u}} (hκ₀ : ℵ₀ < κ)
    (hθ : Order.succ θ < κ) : Order.succ θ * Order.succ θ < κ := by
  rcases lt_or_ge (Order.succ θ) ℵ₀ with hfin | hinf
  · exact (Cardinal.mul_lt_aleph0 hfin hfin).trans hκ₀
  · rwa [Cardinal.mul_eq_self hinf]

/-- **Stationary level separation for `< κ` cofinal branches**: on a $\kappa$-tree `T` over a
regular uncountable cardinal `κ`, given `Order.succ θ < κ`, an injection
`b : (Order.succ θ).ord.ToType → cofinalBranches h.isSetTheoreticTree κ`, and stationary
`S : Set κ.ord.ToType`, some `y ∈ S` separates all `b i` at level `Ordinal.typein LT.lt y`. -/
theorem IsKappaTree.exists_mem_stationary_nodeAt_injective {κ : Cardinal.{u}} (hκ₀ : ℵ₀ < κ)
    (hκ : κ.IsRegular) {T : Type u} [PartialOrder T] (h : IsKappaTree κ T) {θ : Cardinal.{u}}
    (hθ : Order.succ θ < κ) {S : Set κ.ord.ToType} (hS : IsStationary S)
    {b : (Order.succ θ).ord.ToType → cofinalBranches h.isSetTheoreticTree κ}
    (hb : Function.Injective b) :
    ∃ y ∈ S, Function.Injective (fun i : (Order.succ θ).ord.ToType ↦
      (mem_cofinalBranches_iff.mp (b i).2).nodeAt
        (Ordinal.typein LT.lt y) (Ordinal.typein_lt_self y)) := by
  let I := (Order.succ θ).ord.ToType; let P := {p : I × I // p.1 ≠ p.2}
  have hbi (i : I) := mem_cofinalBranches_iff.mp (b i).2
  have hdiv : ∀ p : P, ∃ β₀ < κ.ord, ∀ (β : Ordinal.{u}) (hβ : β < κ.ord), β₀ ≤ β →
      (hbi p.1.1).nodeAt β hβ ≠ (hbi p.1.2).nodeAt β hβ := fun p ↦
    IsCofinalBranch.exists_forall_nodeAt_ne_of_ne h (hbi p.1.1) (hbi p.1.2)
      (fun hEq ↦ p.2 (hb (Subtype.ext hEq)))
  choose β₀ hβ₀_lt hβ₀_ne using hdiv
  have hβ₀' : ∀ p : P, β₀ p < Ordinal.type (α := κ.ord.ToType) LT.lt :=
    fun p ↦ (Ordinal.type_toType κ.ord).symm ▸ hβ₀_lt p
  let y_div : P → κ.ord.ToType := fun p ↦ Ordinal.enum LT.lt ⟨β₀ p, hβ₀' p⟩
  have hmkP : #P < Order.cof κ.ord.ToType := by
    rw [Ordinal.cof_toType, hκ.cof_ord]
    refine (Cardinal.mk_subtype_le _).trans_lt ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_ord_toType]
    exact succ_mul_succ_lt_of_succ_lt hκ₀ hθ
  obtain ⟨z, hz⟩ := not_isCofinal_iff.mp fun hcof ↦
    (Order.cof_le hcof).not_gt (Cardinal.mk_range_le.trans_lt hmkP)
  obtain ⟨y, hyS, hzy⟩ := hS ⟨DirSupClosed.Ici z, IsCofinal.Ici z⟩
  refine ⟨y, hyS, fun i j hEq ↦ by_contra fun hij ↦ ?_⟩
  let p : P := ⟨(i, j), hij⟩
  have hlt : y_div p < y := (hz (y_div p) (Set.mem_range_self p)).trans_le hzy
  have hβ_le : β₀ p ≤ Ordinal.typein LT.lt y :=
    ((Ordinal.typein_enum LT.lt (hβ₀' p)).symm.trans_lt
      ((Ordinal.typein (α := κ.ord.ToType) LT.lt).lt_iff_lt.mpr hlt)).le
  exact hβ₀_ne p (Ordinal.typein LT.lt y) (Ordinal.typein_lt_self y) hβ_le hEq

/-- **Garti–Shelah's bound on very slim $\kappa$-trees**: for every regular uncountable cardinal
`κ` (`ℵ₀ < κ`, `κ.IsRegular`), every very slim $\kappa$-tree `T` has `< κ` cofinal branches. -/
theorem IsVerySlimKappaTree.mk_cofinalBranches_lt {κ : Cardinal.{u}} (hκ₀ : ℵ₀ < κ)
    (hκ : κ.IsRegular) {T : Type u} [PartialOrder T] (h : IsVerySlimKappaTree κ T) :
    #(cofinalBranches h.isKappaTree.isSetTheoreticTree κ) < κ := by
  classical
  let X := κ.ord.ToType; let hT := h.isKappaTree.isSetTheoreticTree
  let rk := Ordinal.typein (α := X) LT.lt
  have := isRegularCardinalOrder_ord_toType hκ; have hcofX := aleph0_lt_cof_ord_toType hκ₀ hκ
  have hω_lt : Ordinal.omega0 < Ordinal.type (α := X) LT.lt := by
    rw [Ordinal.type_toType, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]; exact hκ₀
  let xω : X := Ordinal.enum LT.lt ⟨Ordinal.omega0, hω_lt⟩
  have hxω : rk xω = Ordinal.omega0 := Ordinal.typein_enum LT.lt hω_lt
  have : Nonempty X := ⟨xω⟩; let C : Set X := Set.Ici xω
  have hC : IsStationary C :=
    (⟨DirSupClosed.Ici xω, IsCofinal.Ici xω⟩ : IsClub C).isStationary hcofX.ne'
  have hord_lt : ∀ x ∈ C, (#(treeLevel hT (rk x))).ord < rk x := fun x hx ↦ by
    have hω_le : Ordinal.omega0 ≤ rk x := hxω ▸ rk.le_iff_le.mpr hx
    exact (Cardinal.ord_lt_ord.mpr (h.mk_treeLevel_lt hω_le (Ordinal.typein_lt_self x))).trans_le
      (Cardinal.ord_card_le _)
  let f : X → X := fun x ↦
    if hlt : (#(treeLevel hT (rk x))).ord < Ordinal.type (α := X) LT.lt then
      Ordinal.enum LT.lt ⟨(#(treeLevel hT (rk x))).ord, hlt⟩ else x
  have hreg : ∀ x ∈ C, f x < x := fun x hx ↦ by
    have hlt : (#(treeLevel hT (rk x))).ord < Ordinal.type (α := X) LT.lt :=
      (hord_lt x hx).trans ((Ordinal.type_toType κ.ord).symm ▸ Ordinal.typein_lt_self x)
    rw [← rk.lt_iff_lt]
    simpa only [rk, f, hlt, ↓reduceDIte, Ordinal.typein_enum] using hord_lt x hx
  obtain ⟨a, hS⟩ := exists_isStationary_preimage_singleton hcofX.ne' hC hreg
  obtain ⟨x₀, hx₀C, hx₀f⟩ := hS.nonempty
  let θ : Cardinal.{u} := #(treeLevel hT (rk x₀))
  have hθ_succ_lt : Order.succ θ < κ := by
    have hω_le : Ordinal.omega0 ≤ rk x₀ := hxω ▸ rk.le_iff_le.mpr hx₀C
    exact (Order.succ_le_of_lt (h.mk_treeLevel_lt hω_le (Ordinal.typein_lt_self x₀))).trans_lt
      (Cardinal.lt_ord.mp (Ordinal.typein_lt_self x₀))
  have hθ_eq : ∀ y ∈ C ∩ f ⁻¹' {a}, #(treeLevel hT (rk y)) = θ := by
    rintro y ⟨hyC, hyf⟩
    have hlty : (#(treeLevel hT (rk y))).ord < Ordinal.type (α := X) LT.lt :=
      (hord_lt y hyC).trans ((Ordinal.type_toType κ.ord).symm ▸ Ordinal.typein_lt_self y)
    have hltx₀ : (#(treeLevel hT (rk x₀))).ord < Ordinal.type (α := X) LT.lt :=
      (hord_lt x₀ hx₀C).trans ((Ordinal.type_toType κ.ord).symm ▸ Ordinal.typein_lt_self x₀)
    have hfeq : f y = f x₀ := by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hyf hx₀f; exact hyf.trans hx₀f.symm
    exact Cardinal.ord_injective <| by
      simpa only [rk, f, θ, hlty, hltx₀, ↓reduceDIte, Ordinal.typein_enum] using congrArg rk hfeq
  suffices hle : #(cofinalBranches hT κ) ≤ θ from
    hle.trans_lt ((Order.lt_succ θ).trans hθ_succ_lt)
  by_contra! hgt
  obtain ⟨⟨b, hb_inj⟩⟩ := (Cardinal.le_def _ _).mp
    ((Cardinal.mk_ord_toType (Order.succ θ)).trans_le (Order.succ_le_of_lt hgt))
  obtain ⟨y, hyS, hy_inj⟩ :=
    h.isKappaTree.exists_mem_stationary_nodeAt_injective hκ₀ hκ hθ_succ_lt hS hb_inj
  let g : (Order.succ θ).ord.ToType → treeLevel hT (rk y) := fun i ↦
    ⟨(mem_cofinalBranches_iff.mp (b i).2).nodeAt (rk y) (Ordinal.typein_lt_self y),
      (mem_cofinalBranches_iff.mp (b i).2).nodeAt_mem_treeLevel _ _⟩
  have hg_inj : Function.Injective g := fun _ _ hij ↦ hy_inj (congrArg Subtype.val hij)
  exact (Order.lt_succ θ).not_ge <| (Cardinal.mk_ord_toType (Order.succ θ)).symm.trans_le
    ((Cardinal.mk_le_of_injective hg_inj).trans_eq (hθ_eq y hyS))

/-- No very slim $\kappa$-tree over regular uncountable `κ` has `≥ Order.succ κ` cofinal branches.
-/
theorem IsVerySlimKappaTree.not_succ_le_mk_cofinalBranches {κ : Cardinal.{u}} (hκ₀ : ℵ₀ < κ)
    (hκ : κ.IsRegular) {T : Type u} [PartialOrder T] (h : IsVerySlimKappaTree κ T) :
    ¬ Order.succ κ ≤ #(cofinalBranches h.isKappaTree.isSetTheoreticTree κ) :=
  fun hle ↦ (h.mk_cofinalBranches_lt hκ₀ hκ).not_ge ((Order.le_succ κ).trans hle)

/-- **Non-existence of very slim $\kappa$-Kurepa trees** over regular uncountable `κ`. -/
theorem IsVerySlimKappaTree.not_isSlimKurepaTree {κ : Cardinal.{u}} (hκ₀ : ℵ₀ < κ)
    (hκ : κ.IsRegular) {T : Type u} [PartialOrder T] (h : IsVerySlimKappaTree κ T) :
    ¬ IsSlimKurepaTree κ T :=
  fun hSK ↦ h.not_succ_le_mk_cofinalBranches hκ₀ hκ hSK.succ_le_mk_cofinalBranches
end VerySlimBound
/-! ### 4. Galvin's Kurepa Almost-Disjoint Family -/
section GalvinAlmostDisjoint
/-- **Galvin's Kurepa almost-disjoint function family**: from any Kurepa tree `T`, there exists a
family `f : (Cardinal.aleph 2).ord.ToType → (Cardinal.aleph 1).ord.ToType → ℕ` such that for any
two distinct indices `α₀ ≠ α₁`, `#({β | f α₀ β = f α₁ β}) ≤ ℵ₀`. -/
theorem IsKurepaTree.exists_almostDisjoint_functions {T : Type u} [PartialOrder T]
    (hK : IsKurepaTree T) :
    ∃ f : (Cardinal.aleph.{u} 2).ord.ToType → (Cardinal.aleph.{u} 1).ord.ToType → ℕ,
      ∀ α₀ α₁ : (Cardinal.aleph.{u} 2).ord.ToType, α₀ ≠ α₁ →
        #{β : (Cardinal.aleph.{u} 1).ord.ToType | f α₀ β = f α₁ β} ≤ ℵ₀ := by
  let hT := hK.isOmega1Tree.isSetTheoreticTree
  obtain ⟨⟨b, hb_inj⟩⟩ := (Cardinal.le_def _ _).mp
    ((Cardinal.mk_ord_toType (Cardinal.aleph.{u} 2)).trans_le hK.aleph_two_le_mk_cofinalBranches)
  have hb (α) := mem_cofinalBranches_iff.mp (b α).2
  have hcnt : ∀ j : (Cardinal.aleph.{u} 1).ord.ToType,
      ∃ g : treeLevel hT (Ordinal.typein LT.lt j) → ℕ, Function.Injective g := fun j ↦ by
    have : Countable (treeLevel hT (Ordinal.typein LT.lt j)) :=
      Cardinal.mk_le_aleph0_iff.mp (hK.mk_treeLevel_le_aleph0 (Ordinal.typein_lt_self j))
    exact exists_injective_nat _
  choose g hg_inj using hcnt
  let fn : (Cardinal.aleph.{u} 2).ord.ToType → (Cardinal.aleph.{u} 1).ord.ToType → ℕ :=
    fun α j ↦ g j ⟨(hb α).nodeAt (Ordinal.typein LT.lt j) (Ordinal.typein_lt_self j),
      (hb α).nodeAt_mem_treeLevel _ _⟩
  refine ⟨fn, fun α₀ α₁ hne ↦ ?_⟩
  obtain ⟨β₀, hβ₀_lt, hβ₀_ne⟩ := IsCofinalBranch.exists_forall_nodeAt_ne_of_ne
    hK.isOmega1Tree.isKappaTree (hb α₀) (hb α₁) (fun hEq ↦ hne (hb_inj (Subtype.ext hEq)))
  have hβ₀' : β₀ < Ordinal.type (α := (Cardinal.aleph.{u} 1).ord.ToType) LT.lt :=
    (Ordinal.type_toType _).symm ▸ hβ₀_lt
  let j₀ : (Cardinal.aleph.{u} 1).ord.ToType := Ordinal.enum LT.lt ⟨β₀, hβ₀'⟩
  have hj₀ : Ordinal.typein LT.lt j₀ = β₀ := Ordinal.typein_enum LT.lt hβ₀'
  have hsub : {j | fn α₀ j = fn α₁ j} ⊆ Set.Iio j₀ := fun j hj ↦ by
    by_contra hj_ge
    exact hβ₀_ne (Ordinal.typein LT.lt j) (Ordinal.typein_lt_self j)
      (hj₀ ▸ (Ordinal.typein (α := (Cardinal.aleph.{u} 1).ord.ToType) LT.lt).le_iff_le.mpr
        (not_lt.mp hj_ge)) (congrArg Subtype.val (hg_inj j hj))
  have hIio : #(Set.Iio j₀) ≤ ℵ₀ := by
    have hcard : #(Set.Iio j₀) = β₀.card :=
      (Ordinal.card_typein (r := LT.lt) j₀).symm.trans (congrArg Ordinal.card hj₀)
    rw [hcard]; exact Order.le_of_lt_succ <| by
      rw [Cardinal.succ_aleph0]; exact Cardinal.lt_ord.mp hβ₀_lt
  exact (Cardinal.mk_le_mk_of_subset hsub).trans hIio

/-- Universe-lifted `ULift.{u} ℕ` formulation of `IsKurepaTree.exists_almostDisjoint_functions`. -/
theorem IsKurepaTree.exists_almostDisjoint_functions_ulift {T : Type u} [PartialOrder T]
    (hK : IsKurepaTree T) :
    ∃ f : (Cardinal.aleph.{u} 2).ord.ToType → (Cardinal.aleph.{u} 1).ord.ToType → ULift.{u} ℕ,
      ∀ α₀ α₁ : (Cardinal.aleph.{u} 2).ord.ToType, α₀ ≠ α₁ →
        #{β : (Cardinal.aleph.{u} 1).ord.ToType | f α₀ β = f α₁ β} ≤ ℵ₀ := by
  obtain ⟨f, hf⟩ := hK.exists_almostDisjoint_functions
  exact ⟨fun α β ↦ ULift.up (f α β), fun _ _ hne ↦ by simpa only [ULift.up.injEq] using hf _ _ hne⟩

/-- Under `Order.KurepaHypothesis`, there exists an $\aleph_2$-indexed family of functions
`(Cardinal.aleph 1).ord.ToType → ℕ` with countable agreement sets. -/
theorem KurepaHypothesis.exists_almostDisjoint_functions (hKH : KurepaHypothesis.{u}) :
    ∃ f : (Cardinal.aleph.{u} 2).ord.ToType → (Cardinal.aleph.{u} 1).ord.ToType → ℕ,
      ∀ α₀ α₁ : (Cardinal.aleph.{u} 2).ord.ToType, α₀ ≠ α₁ →
        #{β : (Cardinal.aleph.{u} 1).ord.ToType | f α₀ β = f α₁ β} ≤ ℵ₀ := by
  obtain ⟨T, _, hK⟩ := hKH; exact hK.exists_almostDisjoint_functions
end GalvinAlmostDisjoint
end Order
/-! ### 5. Cardinal Elements of Countable Cofinality and Slim-Kurepa Stationary Colorings -/
namespace Cardinal
section CofOmegaCardinals
/-- The subset $S^\kappa_\omega \cap \mathrm{Card}$ of `κ.ord.ToType` consisting of elements of
cofinality $\omega$ (`Cardinal.cofOmegaSet κ`) whose ordinal rank `Ordinal.typein LT.lt x` is an
initial ordinal (`(Ordinal.typein LT.lt x).card.ord = Ordinal.typein LT.lt x`). -/
noncomputable def cofOmegaCardinals (κ : Cardinal.{u}) : Set κ.ord.ToType :=
  {x : κ.ord.ToType | x ∈ Cardinal.cofOmegaSet κ ∧
    (Ordinal.typein LT.lt x).card.ord = Ordinal.typein LT.lt x}

theorem cofOmegaCardinals_def (κ : Cardinal.{u}) :
    cofOmegaCardinals κ = {x : κ.ord.ToType | x ∈ Cardinal.cofOmegaSet κ ∧
      (Ordinal.typein LT.lt x).card.ord = Ordinal.typein LT.lt x} := rfl

@[simp, grind =] theorem mem_cofOmegaCardinals_iff {κ : Cardinal.{u}} {x : κ.ord.ToType} :
    x ∈ cofOmegaCardinals κ ↔
      x ∈ cofOmegaSet κ ∧ (Ordinal.typein LT.lt x).card.ord = Ordinal.typein LT.lt x := Iff.rfl

theorem cofOmegaCardinals_subset_cofOmegaSet (κ : Cardinal.{u}) :
    cofOmegaCardinals κ ⊆ cofOmegaSet κ := fun _ hx ↦ hx.1

/-- Every element `x ∈ Cardinal.cofOmegaSet κ` has ordinal rank at least `ω`. -/
theorem omega0_le_typein_of_mem_cofOmegaSet {κ : Cardinal.{u}} {x : κ.ord.ToType}
    (hx : x ∈ cofOmegaSet κ) : Ordinal.omega0 ≤ Ordinal.typein LT.lt x := by
  obtain ⟨f, hf, hflub⟩ := mem_cofOmegaSet_iff.mp hx
  let rk := Ordinal.typein (α := κ.ord.ToType) LT.lt
  have hnat : ∀ n : ℕ, (n : Ordinal.{u}) ≤ rk (f n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      exact Order.succ_le_of_lt (ih.trans_lt (rk.lt_iff_lt.mpr (hf (Nat.lt_succ_self m))))
  exact Ordinal.omega0_le.mpr fun n ↦ (hnat n).trans (rk.le_iff_le.mpr (hflub.1 ⟨n, rfl⟩))

/-- Every element `x ∈ Cardinal.cofOmegaCardinals κ` has ordinal rank at least `ω`. -/
theorem omega0_le_typein_of_mem_cofOmegaCardinals {κ : Cardinal.{u}} {x : κ.ord.ToType}
    (hx : x ∈ cofOmegaCardinals κ) : Ordinal.omega0 ≤ Ordinal.typein LT.lt x :=
  omega0_le_typein_of_mem_cofOmegaSet hx.1

/-- Every `x ∈ Cardinal.cofOmegaCardinals κ` satisfies `ℵ₀ ≤ (Ordinal.typein LT.lt x).card`. -/
theorem aleph0_le_card_typein_of_mem_cofOmegaCardinals {κ : Cardinal.{u}} {x : κ.ord.ToType}
    (hx : x ∈ cofOmegaCardinals κ) : ℵ₀ ≤ (Ordinal.typein LT.lt x).card :=
  Cardinal.omega0_le_ord.mp (hx.2.symm ▸ omega0_le_typein_of_mem_cofOmegaCardinals hx)

/-- **Stationarity of $S^\kappa_\omega \cap \mathrm{Card}$ at weakly inaccessible cardinals**: if
`κ` is weakly inaccessible, then `Cardinal.cofOmegaCardinals κ` is stationary in `κ.ord.ToType`. -/
theorem IsWeaklyInaccessible.isStationary_cofOmegaCardinals {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyInaccessible) : IsStationary (cofOmegaCardinals κ) := by
  let X := κ.ord.ToType; let rk := Ordinal.typein (α := X) LT.lt
  have hcofX := aleph0_lt_cof_ord_toType hκ.aleph0_lt hκ.isRegular
  have : Nonempty X := Order.cof_ne_zero_iff.mp (aleph0_pos.trans hcofX).ne'
  have : NoMaxOrder X :=
    (noTopOrder_iff_noMaxOrder X).mp (Order.one_lt_cof_iff.mp (one_lt_aleph0.trans hcofX))
  let := WellFoundedLT.toOrderBot X; let := WellFoundedLT.conditionallyCompleteLinearOrderBot X
  intro C hC
  have hstep : ∀ x : X, ∃ y ∈ C, x < y ∧ (rk x).card < (rk y).card := fun x ↦ by
    let μ : Cardinal.{u} := max (rk x).card ℵ₀
    have hμ_lt : μ < κ := max_lt (Cardinal.lt_ord.mp (Ordinal.typein_lt_self x)) hκ.aleph0_lt
    have hsucc_lt : (Order.succ μ).ord < Ordinal.type (α := X) LT.lt := by
      rw [Ordinal.type_toType, Cardinal.ord_lt_ord]; exact hκ.isSuccLimit.succ_lt hμ_lt
    let u : X := Ordinal.enum LT.lt ⟨(Order.succ μ).ord, hsucc_lt⟩
    obtain ⟨w, hw⟩ := exists_gt (max x u); obtain ⟨y, hyC, hwy⟩ := hC.isCofinal w
    have hord : (Order.succ μ).ord < rk y := by
      simpa only [rk, u, Ordinal.typein_enum] using
        rk.lt_iff_lt.mpr (((le_max_right x u).trans_lt hw).trans_le hwy)
    have hle : Order.succ μ ≤ (rk y).card := by
      simpa only [Cardinal.card_ord] using Ordinal.card_le_card hord.le
    exact ⟨y, hyC, ((le_max_left x u).trans_lt hw).trans_le hwy,
      (le_max_left _ ℵ₀).trans_lt ((Order.lt_succ μ).trans_le hle)⟩
  choose g hgC hg_gt hg_card using hstep; obtain ⟨c₀, hc₀⟩ := hC.nonempty
  let seq : ℕ → X := fun n ↦ g^[n] c₀
  have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hg_gt _
  have hseq_mem : Set.range seq ⊆ C := by
    rintro _ ⟨n, rfl⟩; cases n with
    | zero => exact hc₀
    | succ m => dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hgC _
  have hnot_cof : ¬ IsCofinal (Set.range seq) := fun hcof ↦
    (Order.cof_le hcof).not_gt
      (hcofX.trans_le' (by simpa using Cardinal.mk_range_le_lift (f := seq)))
  let x_star : X := sSup (Set.range seq)
  have hlub : IsLUB (Set.range seq) x_star :=
    isLUB_csSup (Set.range_nonempty seq) (BddAbove.of_not_isCofinal hnot_cof)
  refine ⟨x_star, mem_cofOmegaCardinals_iff.mpr ⟨mem_cofOmegaSet_iff.mpr ⟨seq, hseq_strict, hlub⟩,
    ?_⟩, hC.isLUB_mem hseq_mem (Set.range_nonempty seq) hlub⟩
  refine le_antisymm (Cardinal.ord_card_le _) (le_of_not_gt fun hlt ↦ ?_)
  let z : X := Ordinal.enum LT.lt ⟨(rk x_star).card.ord,
    hlt.trans ((Ordinal.type_toType κ.ord).symm ▸ Ordinal.typein_lt_self x_star)⟩
  have hz_lt : z < x_star := by
    rw [← rk.lt_iff_lt]; simpa only [rk, z, Ordinal.typein_enum] using hlt
  obtain ⟨_, ⟨n, rfl⟩, hzn, _⟩ := hlub.exists_between hz_lt
  have hz_card : (rk z).card = (rk x_star).card := by
    simp only [rk, z, Ordinal.typein_enum, Cardinal.card_ord]
  have hc1 : (rk z).card ≤ (rk (seq n)).card := Ordinal.card_le_card (rk.lt_iff_lt.mpr hzn).le
  have hc2 : (rk (seq n)).card < (rk (seq (n + 1))).card := by
    dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hg_card _
  have hc3 : (rk (seq (n + 1))).card ≤ (rk x_star).card :=
    Ordinal.card_le_card (rk.le_iff_le.mpr (hlub.1 ⟨n + 1, rfl⟩))
  exact (hz_card ▸ (hc1.trans_lt (hc2.trans_le hc3))).false

/-- Strongly inaccessible cardinals `κ` have `Cardinal.cofOmegaCardinals κ` stationary. -/
theorem IsInaccessible.isStationary_cofOmegaCardinals {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : IsStationary (cofOmegaCardinals κ) :=
  hκ.isWeaklyInaccessible.isStationary_cofOmegaCardinals

/-- **Sharpness of the limit-cardinal hypothesis**: `Cardinal.cofOmegaCardinals ℵ₁` is **not**
stationary (every member has ordinal rank `ω`). -/
theorem not_isStationary_cofOmegaCardinals_aleph_one :
    ¬ IsStationary (cofOmegaCardinals (Cardinal.aleph.{u} 1)) := by
  let X := (Cardinal.aleph.{u} 1).ord.ToType; let rk := Ordinal.typein (α := X) LT.lt
  have hω : Ordinal.omega0 < (Cardinal.aleph.{u} 1).ord := by
    rw [← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]; exact Cardinal.aleph0_lt_aleph_one
  have hω1 : Order.succ Ordinal.omega0 < Ordinal.type (α := X) LT.lt :=
    (Ordinal.type_toType _).symm ▸
      (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).succ_lt hω
  let w : X := Ordinal.enum LT.lt ⟨Order.succ Ordinal.omega0, hω1⟩
  have hw : rk w = Order.succ Ordinal.omega0 := Ordinal.typein_enum LT.lt hω1
  intro hstat
  obtain ⟨x, hxS, hwx⟩ := hstat (⟨DirSupClosed.Ici w, IsCofinal.Ici w⟩ : IsClub (Set.Ici w))
  have hx_lt : (rk x).card < Order.succ ℵ₀ := by
    rw [Cardinal.succ_aleph0]; exact Cardinal.lt_ord.mp (Ordinal.typein_lt_self x)
  have hx_card : (rk x).card = ℵ₀ :=
    le_antisymm (Order.le_of_lt_succ hx_lt) (aleph0_le_card_typein_of_mem_cofOmegaCardinals hxS)
  have hx_ord : rk x = Ordinal.omega0 := by
    rw [← (mem_cofOmegaCardinals_iff.mp hxS).2, hx_card, Cardinal.ord_aleph0]
  exact (Order.lt_succ Ordinal.omega0).not_ge (hw ▸ hx_ord ▸ rk.le_iff_le.mpr hwx)
end CofOmegaCardinals
end Cardinal
namespace Order
section SlimKurepaColoring
/-- **Slim-Kurepa stationary polarized coloring obstruction**: for every regular uncountable
cardinal `κ` (`ℵ₀ < κ`, `κ.IsRegular`) and every slim $\kappa$-Kurepa tree `T`, there exists a
coloring `c : (Order.succ κ).ord.ToType → Cardinal.cofOmegaCardinals κ → ℕ` admitting no
`(A, T_sub, n)` with `typeLT A = κ.ord`, `T_sub ⊆ Cardinal.cofOmegaCardinals κ` stationary, and `c`
constantly equal to `n` on `A × T_sub`. -/
theorem IsSlimKurepaTree.exists_coloring_no_monochromatic_stationary {κ : Cardinal.{u}}
    (hκ₀ : ℵ₀ < κ) (hκ : κ.IsRegular) {T : Type u} [PartialOrder T]
    (hSK : IsSlimKurepaTree κ T) :
    ∃ c : (Order.succ κ).ord.ToType → Cardinal.cofOmegaCardinals κ → ℕ,
      ¬ ∃ (A : Set (Order.succ κ).ord.ToType) (T_sub : Set κ.ord.ToType) (n : ℕ),
        typeLT A = κ.ord ∧ T_sub ⊆ Cardinal.cofOmegaCardinals κ ∧ IsStationary T_sub ∧
        ∀ a ∈ A, ∀ b : Cardinal.cofOmegaCardinals κ, b.1 ∈ T_sub → c a b = n := by
  classical
  let X := κ.ord.ToType; let hT := hSK.isKappaTree.isSetTheoreticTree
  let rk := Ordinal.typein (α := X) LT.lt
  have := isRegularCardinalOrder_ord_toType hκ; have hcofX := aleph0_lt_cof_ord_toType hκ₀ hκ
  obtain ⟨⟨br, hbr_inj⟩⟩ := (Cardinal.le_def _ _).mp
    ((Cardinal.mk_ord_toType (Order.succ κ)).trans_le hSK.succ_le_mk_cofinalBranches)
  have hbr (a) := mem_cofinalBranches_iff.mp (br a).2
  choose seq hseq_strict hseq_lub using fun b : Cardinal.cofOmegaCardinals κ ↦
    Cardinal.mem_cofOmegaSet_iff.mp (Cardinal.mem_cofOmegaCardinals_iff.mp b.2).1
  have hemb_ex : ∀ b : Cardinal.cofOmegaCardinals κ,
      ∃ e : treeLevel hT (rk b.1) → Set.Iio b.1, Function.Injective e := fun b ↦ by
    have hle : #(treeLevel hT (rk b.1)) ≤ #(Set.Iio b.1) :=
      (hSK.mk_treeLevel_le (Ordinal.typein_lt_self b.1)).trans_eq
        ((max_eq_left (Cardinal.aleph0_le_card_typein_of_mem_cofOmegaCardinals b.2)).trans
          (Ordinal.card_typein (r := LT.lt) b.1))
    obtain ⟨⟨e, he⟩⟩ := (Cardinal.le_def _ _).mp hle; exact ⟨e, he⟩
  choose emb hemb_inj using hemb_ex
  have hidx_ex : ∀ (b : Cardinal.cofOmegaCardinals κ) (u : treeLevel hT (rk b.1)),
      ∃ n : ℕ, (emb b u).1 < seq b n := fun b u ↦ by
    obtain ⟨_, ⟨n, rfl⟩, hun, _⟩ := (hseq_lub b).exists_between (emb b u).2; exact ⟨n, hun⟩
  choose idx hidx_lt using hidx_ex
  refine ⟨fun a b ↦ idx b ⟨(hbr a).nodeAt (rk b.1) (Ordinal.typein_lt_self b.1),
    (hbr a).nodeAt_mem_treeLevel _ _⟩, ?_⟩
  rintro ⟨A, T_sub, n, hA_type, hT_sub, hT_stat, hmono⟩
  let g : X → X := fun y ↦ if hy : y ∈ T_sub then seq ⟨y, hT_sub hy⟩ n else y
  have hreg : ∀ y ∈ T_sub, g y < y := fun y hy ↦ by
    simp only [g, hy, ↓reduceDIte]
    exact (hseq_strict ⟨y, hT_sub hy⟩ (Nat.lt_succ_self n)).trans_le
      ((hseq_lub ⟨y, hT_sub hy⟩).1 ⟨n + 1, rfl⟩)
  obtain ⟨z₀, hT₀⟩ := exists_isStationary_preimage_singleton hcofX.ne' hT_stat hreg
  obtain ⟨y₀, hy₀_sub, hy₀_eq⟩ := hT₀.nonempty
  have hz₀_eq : seq ⟨y₀, hT_sub hy₀_sub⟩ n = z₀ := by
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hy₀_eq
    simpa only [g, hy₀_sub, ↓reduceDIte] using hy₀_eq
  let θ : Cardinal.{u} := #(Set.Iio z₀)
  have hθ_succ_lt : Order.succ θ < κ := by
    have hz₀_lt_y₀ : z₀ < y₀ := by
      simpa only [g, hy₀_sub, ↓reduceDIte, hz₀_eq] using hreg y₀ hy₀_sub
    have htypein_lt : rk z₀ < (rk y₀).card.ord := by
      rw [(Cardinal.mem_cofOmegaCardinals_iff.mp (hT_sub hy₀_sub)).2]
      exact rk.lt_iff_lt.mpr hz₀_lt_y₀
    have hθ_lt : θ < (rk y₀).card := by
      have hcard : θ = (rk z₀).card := (Ordinal.card_typein (r := LT.lt) z₀).symm
      rw [hcard]; exact Cardinal.lt_ord.mp htypein_lt
    exact (Order.succ_le_of_lt hθ_lt).trans_lt (Cardinal.lt_ord.mp (Ordinal.typein_lt_self y₀))
  have hA_card : #(Order.succ θ).ord.ToType ≤ #A := by
    rw [Cardinal.mk_ord_toType, ← Ordinal.card_type (r := (· < · : A → A → Prop)), hA_type,
      Cardinal.card_ord]
    exact hθ_succ_lt.le
  obtain ⟨⟨φ, hφ_inj⟩⟩ := (Cardinal.le_def _ _).mp hA_card
  have hcomp_inj : Function.Injective (fun i : (Order.succ θ).ord.ToType ↦ br (φ i).1) :=
    fun _ _ hij ↦ hφ_inj (Subtype.ext (hbr_inj hij))
  obtain ⟨y, ⟨hy_sub, hy_g⟩, hy_inj⟩ :=
    hSK.isKappaTree.exists_mem_stationary_nodeAt_injective hκ₀ hκ hθ_succ_lt hT₀ hcomp_inj
  let by_el : Cardinal.cofOmegaCardinals κ := ⟨y, hT_sub hy_sub⟩
  have hseq_y : seq by_el n = z₀ := by
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hy_g
    simpa only [g, hy_sub, ↓reduceDIte] using hy_g
  let nodeOf (i : (Order.succ θ).ord.ToType) : treeLevel hT (rk by_el.1) :=
    ⟨(hbr (φ i).1).nodeAt (rk by_el.1) (Ordinal.typein_lt_self by_el.1),
      (hbr (φ i).1).nodeAt_mem_treeLevel _ _⟩
  let ψ : (Order.succ θ).ord.ToType → Set.Iio z₀ := fun i ↦
    ⟨(emb by_el (nodeOf i)).1, hseq_y ▸ hmono (φ i).1 (φ i).2 by_el hy_sub ▸
      hidx_lt by_el (nodeOf i)⟩
  have hψ_inj : Function.Injective ψ := fun i j hij ↦ by
    have hval : (ψ i).1 = (ψ j).1 := congrArg Subtype.val hij
    exact hy_inj (congrArg Subtype.val (hemb_inj by_el (Subtype.ext hval)))
  exact (Order.lt_succ θ).not_ge
    ((Cardinal.mk_ord_toType (Order.succ θ)).symm.trans_le (Cardinal.mk_le_of_injective hψ_inj))

/-- Total-domain formulation of `IsSlimKurepaTree.exists_coloring_no_monochromatic_stationary`:
there exists `c : (Order.succ κ).ord.ToType → κ.ord.ToType → ℕ` admitting no monochromatic product
`A × T_sub` with `typeLT A = κ.ord` and `T_sub ⊆ Cardinal.cofOmegaCardinals κ` stationary. -/
theorem IsSlimKurepaTree.exists_total_coloring_no_monochromatic_stationary {κ : Cardinal.{u}}
    (hκ₀ : ℵ₀ < κ) (hκ : κ.IsRegular) {T : Type u} [PartialOrder T]
    (hSK : IsSlimKurepaTree κ T) :
    ∃ c : (Order.succ κ).ord.ToType → κ.ord.ToType → ℕ,
      ¬ ∃ (A : Set (Order.succ κ).ord.ToType) (T_sub : Set κ.ord.ToType) (n : ℕ),
        typeLT A = κ.ord ∧ T_sub ⊆ Cardinal.cofOmegaCardinals κ ∧ IsStationary T_sub ∧
        ∀ a ∈ A, ∀ b ∈ T_sub, c a b = n := by
  classical
  obtain ⟨c₀, hc₀⟩ := hSK.exists_coloring_no_monochromatic_stationary hκ₀ hκ
  refine ⟨fun a y ↦ if hy : y ∈ Cardinal.cofOmegaCardinals κ then c₀ a ⟨y, hy⟩ else 0, ?_⟩
  rintro ⟨A, T_sub, n, hA, hT_sub, hT_stat, hmono⟩
  exact hc₀ ⟨A, T_sub, n, hA, hT_sub, hT_stat, fun a ha b hb ↦ by
    simpa only [b.2, ↓reduceDIte] using hmono a ha b.1 hb⟩
end SlimKurepaColoring
end Order

namespace Cardinal

/-- **Strongly inaccessible binary-tree benchmark**: if `κ` is strongly inaccessible, then
`EndExtensionTree κ.ord.ToType (ULift.{u} Bool)` is a $\kappa$-tree whose levels have cardinality
`2 ^ β.card < κ` while having `2 ^ κ ≥ Order.succ κ` cofinal branches. -/
theorem IsInaccessible.endExtensionTree_ulift_bool_kurepa_like
    {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    Order.IsKappaTree κ (Order.EndExtensionTree κ.ord.ToType (ULift.{u} Bool)) ∧
      (∀ β < κ.ord,
        #(Order.treeLevel
          (Order.isSetTheoreticTree_endExtensionTree κ.ord.ToType (ULift.{u} Bool))
          β) < κ) ∧
      Order.succ κ ≤
        #(Order.cofinalBranches
          (Order.isSetTheoreticTree_endExtensionTree κ.ord.ToType (ULift.{u} Bool)) κ) :=
  ⟨Order.isKappaTree_endExtensionTree_ulift_bool hκ.isStrongLimit.isStrongPrelimit,
    fun _ hβ ↦ (Order.mk_treeLevel_endExtensionTree_ulift_bool hβ).trans_lt
      (hκ.isStrongLimit.isStrongPrelimit (Cardinal.lt_ord.mp hβ)),
    (Order.succ_le_of_lt (Cardinal.cantor κ)).trans_eq
      (Order.mk_cofinalBranches_endExtensionTree_ulift_bool hκ.aleph0_lt.le).symm⟩

end Cardinal
