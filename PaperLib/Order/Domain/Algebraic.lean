module

public import PaperLib.Order.Domain.IdealCompletion
public import PaperLib.Topology.Order.ScottLawson

import Mathlib.Analysis.Real.Cardinality
import TauCeti.Order.CompactlyGenerated

/-!
# Algebraic Preorders, Ideal Completions, and Scott-Continuous Retracts

This module develops algebraic preorders (`Order.IsAlgebraicPreorder`), their characterization via
compact interpolation in continuous preorders (Gierz et al. Proposition I-4.3), invariance under
order isomorphisms, sufficiency from compactly generated complete lattices and `WellFoundedGT`
preorders, Scott-continuous retracts (`Order.IsScottRetract`) together with their topological
realizations in the Scott topology (`Topology.IsScott`), the algebraic ideal completion
`Order.Ideal P` of an arbitrary preorder with the Gierz et al. Theorem I-4.17 retract theorem for
continuous dcpos (`Order.Ideal.isScottRetract_of_isContinuousPreorder`), and `[Nontrivial]`
separating witnesses including the real unit interval `unitInterval`.

Note that `Order.Ideal.isCompactElement_principal` is already defined in
`PaperLib.Order.Frame.Regular` for bounded distributive lattices; here we prove the
preorder-general version as `Order.Ideal.isCompactElement_principal_of_preorder`.

## Main declarations

- `Order.IsAlgebraicPreorder`: mixin class asserting that in a preorder `P`, every element `a` is
  a least upper bound of a nonempty directed family of compact elements way below `a`, with
  `@[simp, grind =]` unfolding `Order.isAlgebraicPreorder_iff`, section-equality lemmas
  `Order.compact_wayBelow_eq_compact_le` and `Order.compact_wayBelow_eq_wayBelow_self`,
  equivalent characterizations `Order.isAlgebraicPreorder_iff_compact_le` and
  `Order.isAlgebraicPreorder_iff_wayBelow_self`, and continuity bridge
  `Order.IsAlgebraicPreorder.isContinuousPreorder`.
- `Order.isAlgebraicPreorder_iff_exists_isCompactElement_between`: a continuous preorder is
  algebraic if and only if every pair `WayBelow x y` admits a compact element `k` with
  `x ≤ k ≤ y`.
- `Order.IsAlgebraicPreorder.of_orderIso`, `Order.isAlgebraicPreorder_iff_of_orderIso`,
  `Order.isAlgebraicPreorder_of_isCompactlyGenerated`, `Order.isDirectedComplete_of_wellFoundedGT`,
  `Order.isAlgebraicPreorder_of_wellFoundedGT`: order-isomorphism invariance and sufficient
  criteria for directed completeness and algebraicity.
- `Order.IsScottRetract`: predicate asserting `Q` is a Scott-continuous retract of `P`, with
  `Order.isScottRetract_def`, `Order.isScottRetract_iff`, `Order.IsScottRetract.refl`,
  `Order.IsScottRetract.trans`, `Order.IsScottRetract.exists_injective`,
  `Order.IsScottRetract.exists_surjective`, `Order.IsScottRetract.countable`,
  `Order.IsScottRetract.not_of_countable_of_uncountable`, and
  `Order.IsScottRetract.isDirectedComplete`.
- `Topology.IsScott.isScottRetract_iff_exists_continuousMap`,
  `Topology.IsScott.isScottRetract_iff_exists_continuousMap_withScott`: topological
  characterizations of Scott-continuous retracts via bundled continuous maps.
- `Order.Ideal.isCompactElement_principal_of_preorder`,
  `Order.Ideal.isCompactElement_iff_exists_principal_of_preorder`,
  `Order.Ideal.instIsAlgebraicPreorder`, `Order.Ideal.isScottRetract_of_isContinuousPreorder`:
  algebraicity of `Order.Ideal P` for any preorder `P` (reusing directed completeness
  `Order.Ideal.instIsDirectedComplete` from `PaperLib.Order.Domain.IdealCompletion`), and the
  canonical Scott-continuous retraction from `Order.Ideal P` onto any continuous dcpo `P`.
- `unitInterval.wayBelow_iff`, `unitInterval.isCompactElement_iff`,
  `unitInterval.not_isAlgebraicPreorder`, `unitInterval.not_countable`: exact characterization of
  `Order.WayBelow` and `IsCompactElement` on `unitInterval`, failure of algebraicity, and
  uncountability.
- `Order.isAlgebraicPreorder_bool`, `Order.isAlgebraicPreorder_nat`,
  `Order.isAlgebraicPreorder_set_nat`,
  `Order.exists_isDirectedComplete_isContinuousPreorder_not_isAlgebraicPreorder`: `[Nontrivial]`
  positive and negative witnesses separating algebraic from continuous dcpos.
-/

@[expose] public section

universe u v w

open Set

namespace Order

/-! ### Algebraic Preorders and Compact Interpolation -/

/-- A preorder `P` is *algebraic* if for every `a : P`, the set of compact elements way below `a`
is nonempty, upward-directed, and admits `a` as a least upper bound. -/
class IsAlgebraicPreorder (P : Type*) [Preorder P] : Prop where
  /-- Every element has at least one compact element way below it. -/
  nonempty_compact_wayBelow : ∀ a : P, {x : P | IsCompactElement x ∧ WayBelow x a}.Nonempty
  /-- The compact elements way below `a` are upward-directed. -/
  directedOn_compact_wayBelow :
    ∀ a : P, DirectedOn (· ≤ ·) {x : P | IsCompactElement x ∧ WayBelow x a}
  /-- Every element is a least upper bound of the compact elements way below it. -/
  isLUB_compact_wayBelow : ∀ a : P, IsLUB {x : P | IsCompactElement x ∧ WayBelow x a} a

section AlgebraicPreorderAPI

variable {P : Type*} [Preorder P]

/-- Unfolding characterization of `Order.IsAlgebraicPreorder`. -/
@[simp, grind =]
theorem isAlgebraicPreorder_iff :
    IsAlgebraicPreorder P ↔
      (∀ a : P, {x : P | IsCompactElement x ∧ WayBelow x a}.Nonempty) ∧
        (∀ a : P, DirectedOn (· ≤ ·) {x : P | IsCompactElement x ∧ WayBelow x a}) ∧
        (∀ a : P, IsLUB {x : P | IsCompactElement x ∧ WayBelow x a} a) :=
  ⟨fun h ↦ ⟨h.nonempty_compact_wayBelow, h.directedOn_compact_wayBelow,
      h.isLUB_compact_wayBelow⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- For a compact element `x`, `WayBelow x a` is equivalent to `x ≤ a`. -/
theorem compact_wayBelow_eq_compact_le (a : P) :
    {x : P | IsCompactElement x ∧ WayBelow x a} = {x : P | IsCompactElement x ∧ x ≤ a} := by
  ext x
  exact ⟨fun ⟨hx, hxa⟩ ↦ ⟨hx, hxa.le_of_preorder⟩, fun ⟨hx, hxa⟩ ↦ ⟨hx, hx.wayBelow_of_le hxa⟩⟩

/-- Rewriting `IsCompactElement x` via `Order.wayBelow_self_iff_isCompactElement` inside the
compact way-below lower section. -/
theorem compact_wayBelow_eq_wayBelow_self (a : P) :
    {x : P | IsCompactElement x ∧ WayBelow x a} = {x : P | WayBelow x x ∧ WayBelow x a} := by
  ext x
  simp [wayBelow_self_iff_isCompactElement]

/-- Characterization of `Order.IsAlgebraicPreorder` using compact elements lying below each element
(`IsCompactElement x ∧ x ≤ a`). -/
theorem isAlgebraicPreorder_iff_compact_le :
    IsAlgebraicPreorder P ↔
      (∀ a : P, {x : P | IsCompactElement x ∧ x ≤ a}.Nonempty) ∧
        (∀ a : P, DirectedOn (· ≤ ·) {x : P | IsCompactElement x ∧ x ≤ a}) ∧
        (∀ a : P, IsLUB {x : P | IsCompactElement x ∧ x ≤ a} a) := by
  simp_rw [isAlgebraicPreorder_iff, compact_wayBelow_eq_compact_le]

/-- Characterization of `Order.IsAlgebraicPreorder` purely in terms of `Order.WayBelow`
(`WayBelow x x ∧ WayBelow x a`). -/
theorem isAlgebraicPreorder_iff_wayBelow_self :
    IsAlgebraicPreorder P ↔
      (∀ a : P, {x : P | WayBelow x x ∧ WayBelow x a}.Nonempty) ∧
        (∀ a : P, DirectedOn (· ≤ ·) {x : P | WayBelow x x ∧ WayBelow x a}) ∧
        (∀ a : P, IsLUB {x : P | WayBelow x x ∧ WayBelow x a} a) := by
  simp_rw [isAlgebraicPreorder_iff, compact_wayBelow_eq_wayBelow_self]

/-- Every algebraic preorder is a continuous preorder (kept as a `theorem` rather than a global
`instance` to avoid typeclass diamonds). -/
theorem IsAlgebraicPreorder.isContinuousPreorder [IsAlgebraicPreorder P] :
    IsContinuousPreorder P where
  nonempty_wayBelow a :=
    let ⟨x, _, hxa⟩ := IsAlgebraicPreorder.nonempty_compact_wayBelow a
    ⟨x, hxa⟩
  directedOn_wayBelow a x₁ hx₁ x₂ hx₂ := by
    obtain ⟨k₁, ⟨hk₁c, hk₁w⟩, hx₁k₁⟩ := (wayBelow_iff.mp hx₁) a
      (IsAlgebraicPreorder.nonempty_compact_wayBelow a)
      (IsAlgebraicPreorder.directedOn_compact_wayBelow a)
      (IsAlgebraicPreorder.isLUB_compact_wayBelow a) le_rfl
    obtain ⟨k₂, ⟨hk₂c, hk₂w⟩, hx₂k₂⟩ := (wayBelow_iff.mp hx₂) a
      (IsAlgebraicPreorder.nonempty_compact_wayBelow a)
      (IsAlgebraicPreorder.directedOn_compact_wayBelow a)
      (IsAlgebraicPreorder.isLUB_compact_wayBelow a) le_rfl
    obtain ⟨k, ⟨_, hkw⟩, hk₁k, hk₂k⟩ :=
      IsAlgebraicPreorder.directedOn_compact_wayBelow a k₁ ⟨hk₁c, hk₁w⟩ k₂ ⟨hk₂c, hk₂w⟩
    exact ⟨k, hkw, hx₁k₁.trans hk₁k, hx₂k₂.trans hk₂k⟩
  isLUB_wayBelow a :=
    ⟨fun _ hx ↦ hx.le_of_preorder, fun _ hb ↦
      (IsAlgebraicPreorder.isLUB_compact_wayBelow a).2 fun _ hx ↦ hb hx.2⟩

/-- A continuous preorder `P` is algebraic if and only if every way-below pair `WayBelow x y`
interpolates through a compact element (`x ≤ k ≤ y`). -/
theorem isAlgebraicPreorder_iff_exists_isCompactElement_between [IsContinuousPreorder P] :
    IsAlgebraicPreorder P ↔
      ∀ ⦃x y : P⦄, WayBelow x y → ∃ k : P, IsCompactElement k ∧ x ≤ k ∧ k ≤ y := by
  constructor
  · intro hAlg x y hxy
    let _ := hAlg
    obtain ⟨k, ⟨hk, hky⟩, hxk⟩ := (wayBelow_iff.mp hxy) y
      (IsAlgebraicPreorder.nonempty_compact_wayBelow y)
      (IsAlgebraicPreorder.directedOn_compact_wayBelow y)
      (IsAlgebraicPreorder.isLUB_compact_wayBelow y) le_rfl
    exact ⟨k, hk, hxk, hky.le_of_preorder⟩
  · intro hinterp
    refine ⟨fun a ↦ ?_, fun a k₁ hk₁ k₂ hk₂ ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨x, hxa⟩ := IsContinuousPreorder.nonempty_wayBelow a
      obtain ⟨k, hk, _, hka⟩ := hinterp hxa
      exact ⟨k, hk, hk.wayBelow_of_le hka⟩
    · obtain ⟨x, hxa, hk₁x, hk₂x⟩ :=
        IsContinuousPreorder.directedOn_wayBelow a k₁ hk₁.2 k₂ hk₂.2
      obtain ⟨k, hk, hxk, hka⟩ := hinterp hxa
      exact ⟨k, ⟨hk, hk.wayBelow_of_le hka⟩, hk₁x.trans hxk, hk₂x.trans hxk⟩
    · refine ⟨fun _ hx ↦ hx.2.le_of_preorder, fun b hb ↦ ?_⟩
      refine (IsContinuousPreorder.isLUB_wayBelow a).2 fun x hxa ↦ ?_
      obtain ⟨k, hk, hxk, hka⟩ := hinterp hxa
      exact hxk.trans (hb ⟨hk, hk.wayBelow_of_le hka⟩)

/-- Algebraicity transfers along an order isomorphism. -/
theorem IsAlgebraicPreorder.of_orderIso {Q : Type*} [Preorder Q] [IsAlgebraicPreorder P]
    (e : P ≃o Q) : IsAlgebraicPreorder Q := by
  rw [isAlgebraicPreorder_iff_compact_le]
  have himg : ∀ q : Q, e '' {x : P | IsCompactElement x ∧ x ≤ e.symm q} =
      {y : Q | IsCompactElement y ∧ y ≤ q} := by
    intro q
    ext y
    refine ⟨?_, fun ⟨hyc, hyq⟩ ↦
      ⟨e.symm y, ⟨e.symm.isCompactElement hyc, e.symm.monotone hyq⟩, e.apply_symm_apply y⟩⟩
    rintro ⟨x, ⟨hxc, hxq⟩, rfl⟩
    exact ⟨e.isCompactElement hxc, e.le_symm_apply.mp hxq⟩
  obtain ⟨hne, hdir, hlub⟩ := isAlgebraicPreorder_iff_compact_le.mp ‹IsAlgebraicPreorder P›
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [← himg q]
    exact (hne (e.symm q)).image e
  · rw [← himg q]
    exact directedOn_image.mpr ((hdir (e.symm q)).mono fun _ _ h ↦ e.monotone h)
  · rw [← himg q]
    have hL := e.isLUB_image'.mpr (hlub (e.symm q))
    simpa [e.apply_symm_apply] using hL

/-- Algebraicity of preorders is invariant under order isomorphism. -/
theorem isAlgebraicPreorder_iff_of_orderIso {Q : Type*} [Preorder Q] (e : P ≃o Q) :
    IsAlgebraicPreorder P ↔ IsAlgebraicPreorder Q :=
  ⟨fun _ ↦ .of_orderIso e, fun _ ↦ .of_orderIso e.symm⟩

end AlgebraicPreorderAPI

/-- Every compactly generated complete lattice is an algebraic preorder. -/
theorem isAlgebraicPreorder_of_isCompactlyGenerated {L : Type*} [CompleteLattice L]
    [IsCompactlyGenerated L] : IsAlgebraicPreorder L := by
  rw [isAlgebraicPreorder_iff_compact_le]
  refine ⟨fun a ↦ ⟨⊥, IsCompactElement.bot, bot_le⟩, fun a k₁ hk₁ k₂ hk₂ ↦ ?_, fun a ↦ ?_⟩
  · exact ⟨k₁ ⊔ k₂, ⟨hk₁.1.sup hk₂.1, sup_le hk₁.2 hk₂.2⟩, le_sup_left, le_sup_right⟩
  · have h := isLUB_setOfPred_le_and_isCompactElement a
    simpa only [and_comm] using h

/-- Every preorder satisfying `WellFoundedGT` (no infinite strictly ascending chains) is
directed-complete. -/
theorem isDirectedComplete_of_wellFoundedGT {P : Type*} [Preorder P] [WellFoundedGT P] :
    IsDirectedComplete P where
  exists_isLUB D hne hdir := by
    obtain ⟨m, hm⟩ := ‹WellFoundedGT P›.exists_maximal D hne
    exact ⟨m, (hdir.maximal_iff_isGreatest.mp hm).isLUB⟩

/-- Every preorder satisfying `WellFoundedGT` is an algebraic preorder (every element is
compact). -/
theorem isAlgebraicPreorder_of_wellFoundedGT {P : Type*} [Preorder P] [WellFoundedGT P] :
    IsAlgebraicPreorder P := by
  rw [isAlgebraicPreorder_iff_compact_le]
  have hset : ∀ a : P, {x : P | IsCompactElement x ∧ x ≤ a} = Set.Iic a := fun a ↦ by
    ext x
    simp
  simp_rw [hset]
  exact ⟨fun a ↦ ⟨a, Set.mem_Iic.mpr le_rfl⟩,
    fun a x hx y hy ↦ ⟨a, Set.mem_Iic.mpr le_rfl, hx, hy⟩, fun a ↦ isLUB_Iic⟩

/-! ### Scott-Continuous Retracts -/

/-- A preorder `Q` is a *Scott-continuous retract* of a preorder `P` if there exist Scott-continuous
maps `f : P → Q` and `g : Q → P` satisfying `f ∘ g = id`. -/
def IsScottRetract (Q : Type u) (P : Type v) [Preorder Q] [Preorder P] : Prop :=
  ∃ (f : P → Q) (g : Q → P), ScottContinuous f ∧ ScottContinuous g ∧ f ∘ g = id

/-- Unfolding equation for `Order.IsScottRetract`. -/
theorem isScottRetract_def (Q : Type u) (P : Type v) [Preorder Q] [Preorder P] :
    IsScottRetract Q P =
      (∃ (f : P → Q) (g : Q → P), ScottContinuous f ∧ ScottContinuous g ∧ f ∘ g = id) :=
  rfl

/-- Characterization of `Order.IsScottRetract`. -/
@[simp, grind =]
theorem isScottRetract_iff {Q : Type u} {P : Type v} [Preorder Q] [Preorder P] :
    IsScottRetract Q P ↔
      ∃ (f : P → Q) (g : Q → P), ScottContinuous f ∧ ScottContinuous g ∧ f ∘ g = id :=
  Iff.rfl

namespace IsScottRetract

/-- Reflexivity of `Order.IsScottRetract`. -/
theorem refl (P : Type u) [Preorder P] : IsScottRetract P P :=
  ⟨id, id, ScottContinuous.id, ScottContinuous.id, rfl⟩

/-- Transitivity of `Order.IsScottRetract`. -/
theorem trans {Q : Type u} {P : Type v} {R : Type w} [Preorder Q] [Preorder P] [Preorder R]
    (hQP : IsScottRetract Q P) (hPR : IsScottRetract P R) : IsScottRetract Q R := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hfg₁⟩ := hQP
  obtain ⟨f₂, g₂, hf₂, hg₂, hfg₂⟩ := hPR
  refine ⟨f₁ ∘ f₂, g₂ ∘ g₁, hf₂.comp hf₁, hg₁.comp hg₂, ?_⟩
  funext q
  change f₁ (f₂ (g₂ (g₁ q))) = q
  rw [show f₂ (g₂ (g₁ q)) = (f₂ ∘ g₂) (g₁ q) from rfl, hfg₂, id_eq]
  exact congrFun hfg₁ q

/-- A Scott-continuous retract `Q` of `P` admits an injection `Q → P`. -/
theorem exists_injective {Q : Type u} {P : Type v} [Preorder Q] [Preorder P]
    (h : IsScottRetract Q P) : ∃ g : Q → P, Function.Injective g := by
  obtain ⟨f, g, _, _, hfg⟩ := h
  exact ⟨g, Function.HasLeftInverse.injective ⟨f, congrFun hfg⟩⟩

/-- A Scott-continuous retract `Q` of `P` admits a surjection `P → Q`. -/
theorem exists_surjective {Q : Type u} {P : Type v} [Preorder Q] [Preorder P]
    (h : IsScottRetract Q P) : ∃ f : P → Q, Function.Surjective f := by
  obtain ⟨f, g, _, _, hfg⟩ := h
  exact ⟨f, Function.HasRightInverse.surjective ⟨g, congrFun hfg⟩⟩

/-- Any Scott-continuous retract of a countable preorder is countable. -/
theorem countable {Q : Type u} {P : Type v} [Preorder Q] [Preorder P]
    [Countable P] (h : IsScottRetract Q P) : Countable Q := by
  obtain ⟨g, hg⟩ := h.exists_injective
  exact hg.countable

/-- An uncountable preorder cannot be a Scott-continuous retract of a countable preorder. -/
theorem not_of_countable_of_uncountable {Q : Type u} {P : Type v} [Preorder Q] [Preorder P]
    [Countable P] (hQ : ¬ Countable Q) : ¬ IsScottRetract Q P :=
  fun h ↦ hQ h.countable

/-- Any Scott-continuous retract of a directed-complete preorder is directed-complete. -/
theorem isDirectedComplete {Q : Type u} {P : Type v} [Preorder Q] [Preorder P]
    [IsDirectedComplete P] (h : IsScottRetract Q P) : IsDirectedComplete Q where
  exists_isLUB D hDne hDdir := by
    obtain ⟨f, g, hf, hg, hfg⟩ := h
    have hgne : (g '' D).Nonempty := hDne.image g
    have hgdir : DirectedOn (· ≤ ·) (g '' D) :=
      directedOn_image.mpr (hDdir.mono fun _ _ hab ↦ hg.monotone hab)
    obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB hgne hgdir
    have hflub : IsLUB (f '' (g '' D)) (f u) := hf hgne hgdir hu
    have himg : f '' (g '' D) = D := by
      rw [← Set.image_comp, hfg, Set.image_id]
    exact ⟨f u, himg ▸ hflub⟩

end IsScottRetract

end Order

/-! ### Topological Characterization of Scott-Continuous Retracts -/

namespace Topology.IsScott

/-- A preorder `Q` is a Scott-continuous retract of `P` if and only if there exist continuous maps
`f : C(P, Q)` and `g : C(Q, P)` (with respect to Scott topologies) satisfying
`f.comp g = ContinuousMap.id Q`. -/
theorem isScottRetract_iff_exists_continuousMap {Q : Type u} {P : Type v}
    [Preorder Q] [TopologicalSpace Q] [IsScott Q Set.univ]
    [Preorder P] [TopologicalSpace P] [IsScott P Set.univ] :
    Order.IsScottRetract Q P ↔ ∃ (f : C(P, Q)) (g : C(Q, P)), f.comp g = ContinuousMap.id Q := by
  constructor
  · rintro ⟨f, g, hf, hg, hfg⟩
    have hfc : Continuous f :=
      (scottContinuousOn_iff_continuous (α := P) (β := Q) (fun _ _ _ ↦ mem_univ _)).mp
        (scottContinuousOn_univ.mpr hf)
    have hgc : Continuous g :=
      (scottContinuousOn_iff_continuous (α := Q) (β := P) (fun _ _ _ ↦ mem_univ _)).mp
        (scottContinuousOn_univ.mpr hg)
    exact ⟨⟨f, hfc⟩, ⟨g, hgc⟩, ContinuousMap.ext fun q ↦ congrFun hfg q⟩
  · rintro ⟨f, g, hfg⟩
    have hf : ScottContinuous f :=
      scottContinuousOn_univ.mp
        ((scottContinuousOn_iff_continuous (α := P) (β := Q) (fun _ _ _ ↦ mem_univ _)).mpr
          f.continuous)
    have hg : ScottContinuous g :=
      scottContinuousOn_univ.mp
        ((scottContinuousOn_iff_continuous (α := Q) (β := P) (fun _ _ _ ↦ mem_univ _)).mpr
          g.continuous)
    exact ⟨f, g, hf, hg, funext fun q ↦ congrArg (fun φ : C(Q, Q) ↦ φ q) hfg⟩

/-- Intrinsic `Topology.WithScott` characterization of `Order.IsScottRetract`: `Q` is a
Scott-continuous retract of `P` if and only if there exist `f : C(WithScott P, WithScott Q)` and
`g : C(WithScott Q, WithScott P)` with `f.comp g = ContinuousMap.id (WithScott Q)`. -/
theorem isScottRetract_iff_exists_continuousMap_withScott {Q : Type u} {P : Type v}
    [Preorder Q] [Preorder P] :
    Order.IsScottRetract Q P ↔
      ∃ (f : C(WithScott P, WithScott Q)) (g : C(WithScott Q, WithScott P)),
        f.comp g = ContinuousMap.id (WithScott Q) := by
  rw [← isScottRetract_iff_exists_continuousMap (Q := WithScott Q) (P := WithScott P)]
  constructor
  · rintro ⟨f, g, hf, hg, hfg⟩
    refine ⟨WithScott.toScott ∘ f ∘ WithScott.ofScott,
      WithScott.toScott ∘ g ∘ WithScott.ofScott, ?_, ?_, ?_⟩
    · exact fun D hne hdir a hlub ↦ hf hne hdir hlub
    · exact fun D hne hdir a hlub ↦ hg hne hdir hlub
    · exact hfg
  · rintro ⟨f, g, hf, hg, hfg⟩
    refine ⟨WithScott.ofScott ∘ f ∘ WithScott.toScott,
      WithScott.ofScott ∘ g ∘ WithScott.toScott, ?_, ?_, ?_⟩
    · exact fun D hne hdir a hlub ↦ hf hne hdir hlub
    · exact fun D hne hdir a hlub ↦ hg hne hdir hlub
    · exact hfg

end Topology.IsScott

/-! ### Algebraic Ideal Completions and the Retract Theorem for Continuous DCPOs -/

namespace Order

namespace Ideal

private lemma mem_iff_exists_mem_of_isLUB {P : Type*} [Preorder P] {D : Set (Ideal P)}
    {U : Ideal P} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hlub : IsLUB D U) (x : P) :
    x ∈ U ↔ ∃ I ∈ D, x ∈ I := by
  rw [hlub.unique (isLUB_sUnionIdeal hne hdir), mem_sUnionIdeal_iff]

/-- In `Order.Ideal P` of any preorder `P`, every principal ideal `Order.Ideal.principal p` is a
compact element. (Named `isCompactElement_principal_of_preorder` to avoid colliding with the bounded
distributive lattice version `Order.Ideal.isCompactElement_principal` in
`PaperLib.Order.Frame.Regular`.) -/
theorem isCompactElement_principal_of_preorder {P : Type*} [Preorder P] (p : P) :
    IsCompactElement (Ideal.principal p) := by
  intro D U hne hdir hlub hpU
  have hp_mem : p ∈ U := principal_le_iff.mp hpU
  obtain ⟨I, hI, hpI⟩ := (mem_iff_exists_mem_of_isLUB hne hdir hlub p).mp hp_mem
  exact ⟨I, hI, principal_le_iff.mpr hpI⟩

/-- In `Order.Ideal P` of any preorder `P`, an ideal is a compact element if and only if it is
principal. -/
theorem isCompactElement_iff_exists_principal_of_preorder {P : Type*} [Preorder P] {I : Ideal P} :
    IsCompactElement I ↔ ∃ p : P, I = Ideal.principal p := by
  refine ⟨fun hI ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ isCompactElement_principal_of_preorder p⟩
  let 𝒟 : Set (Ideal P) := {Ideal.principal p | p ∈ I}
  have hne : 𝒟.Nonempty :=
    let ⟨p, hp⟩ := I.nonempty
    ⟨Ideal.principal p, p, hp, rfl⟩
  have hdir : DirectedOn (· ≤ ·) 𝒟 := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    obtain ⟨p, hp, hp₁p, hp₂p⟩ := I.directed p₁ hp₁ p₂ hp₂
    exact ⟨Ideal.principal p, ⟨p, hp, rfl⟩,
      principal_le_iff.mpr (mem_principal.mpr hp₁p),
      principal_le_iff.mpr (mem_principal.mpr hp₂p)⟩
  have hlub : IsLUB 𝒟 I :=
    ⟨fun _ ⟨_, hp, h⟩ ↦ h ▸ principal_le_iff.mpr hp,
      fun B hB p hp ↦ principal_le_iff.mp (hB ⟨p, hp, rfl⟩)⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hIp⟩ := hI 𝒟 I hne hdir hlub le_rfl
  exact ⟨p, le_antisymm hIp (principal_le_iff.mpr hp)⟩

/-- For any preorder `P`, the ideal completion `Order.Ideal P` is an algebraic preorder. -/
instance instIsAlgebraicPreorder {P : Type*} [Preorder P] : IsAlgebraicPreorder (Ideal P) := by
  rw [isAlgebraicPreorder_iff_compact_le]
  refine ⟨fun I ↦ ?_, fun I J₁ hJ₁ J₂ hJ₂ ↦ ?_, fun I ↦ ?_⟩
  · obtain ⟨p, hp⟩ := I.nonempty
    exact ⟨Ideal.principal p, isCompactElement_principal_of_preorder p, principal_le_iff.mpr hp⟩
  · obtain ⟨p₁, rfl⟩ := isCompactElement_iff_exists_principal_of_preorder.mp hJ₁.1
    obtain ⟨p₂, rfl⟩ := isCompactElement_iff_exists_principal_of_preorder.mp hJ₂.1
    obtain ⟨p, hp, hp₁p, hp₂p⟩ :=
      I.directed p₁ (principal_le_iff.mp hJ₁.2) p₂ (principal_le_iff.mp hJ₂.2)
    exact ⟨Ideal.principal p, ⟨isCompactElement_principal_of_preorder p, principal_le_iff.mpr hp⟩,
      principal_le_iff.mpr (mem_principal.mpr hp₁p),
      principal_le_iff.mpr (mem_principal.mpr hp₂p)⟩
  · exact ⟨fun _ hJ ↦ hJ.2, fun B hB p hp ↦
      principal_le_iff.mp (hB ⟨isCompactElement_principal_of_preorder p, principal_le_iff.mpr hp⟩)⟩

/-- **Gierz et al. Theorem I-4.17**: every continuous directed-complete partial order `P` is a
Scott-continuous retract of its algebraic ideal completion `Order.Ideal P`, via the directed
supremum retraction `I ↦ directedSup I` and the way-below section `a ↦ {x | WayBelow x a}`. -/
theorem isScottRetract_of_isContinuousPreorder (P : Type*) [PartialOrder P]
    [IsDirectedComplete P] [IsContinuousPreorder P] : IsScottRetract P (Ideal P) := by
  let f : Ideal P → P := fun I ↦ directedSup (I : Set P) I.nonempty I.directed
  let g : P → Ideal P := fun a ↦
    { carrier := {x : P | WayBelow x a}
      lower' := fun _ _ hxy hy ↦ hy.mono hxy le_rfl
      nonempty' := IsContinuousPreorder.nonempty_wayBelow a
      directed' := IsContinuousPreorder.directedOn_wayBelow a }
  have hf : ScottContinuous f := by
    intro D hDne hDdir U hDlub
    have hflub_I : ∀ I : Ideal P, IsLUB (I : Set P) (f I) :=
      fun I ↦ isLUB_directedSup I.nonempty I.directed
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨I, hID, rfl⟩
      exact (hflub_I I).2 fun x hx ↦ (hflub_I U).1 (hDlub.1 hID hx)
    · refine (hflub_I U).2 fun x hxU ↦ ?_
      obtain ⟨I, hID, hxI⟩ := (mem_iff_exists_mem_of_isLUB hDne hDdir hDlub x).mp hxU
      exact ((hflub_I I).1 hxI).trans (hb ⟨I, hID, rfl⟩)
  have hg : ScottContinuous g := by
    intro D hDne hDdir a hDlub
    refine ⟨?_, fun B hB x hxa ↦ ?_⟩
    · rintro _ ⟨d, hdD, rfl⟩ x hxd
      exact hxd.mono le_rfl (hDlub.1 hdD)
    · obtain ⟨y, hxy, hya⟩ := hxa.exists_between
      obtain ⟨d, hdD, hyd⟩ := (wayBelow_iff.mp hya) a hDne hDdir hDlub le_rfl
      exact hB ⟨d, hdD, rfl⟩ (hxy.mono le_rfl hyd)
  have hfg : f ∘ g = id := by
    ext a
    exact (isLUB_directedSup (g a).nonempty (g a).directed).unique
      (IsContinuousPreorder.isLUB_wayBelow a)
  exact ⟨f, g, hf, hg, hfg⟩

end Ideal

end Order

/-! ### The Unit Interval and `[Nontrivial]` Separating Witnesses -/

namespace unitInterval

/-- On the compact real unit interval `unitInterval = Set.Icc (0 : ℝ) 1`, `Order.WayBelow x y`
holds if and only if `x < y` or `x = 0`. -/
theorem wayBelow_iff {x y : unitInterval} : Order.WayBelow x y ↔ x < y ∨ x = 0 := by
  constructor
  · intro hxy
    by_contra hnot
    push Not at hnot
    obtain ⟨hyx, hx0⟩ := hnot
    have hx_pos : (0 : ℝ) < (x : ℝ) := Subtype.coe_lt_coe.mpr (bot_lt_iff_ne_bot.mpr hx0)
    let d : ℕ → unitInterval := fun n ↦
      ⟨((n + 1 : ℝ) / (n + 2 : ℝ)) * (x : ℝ), by
        have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hn2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
        have hfrac_nonneg : (0 : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by positivity
        have hfrac_le : (n + 1 : ℝ) / (n + 2 : ℝ) ≤ 1 := (div_le_one hn2).mpr (by linarith)
        exact ⟨mul_nonneg hfrac_nonneg x.2.1,
          (mul_le_of_le_one_left x.2.1 hfrac_le).trans x.2.2⟩⟩
    have hd_lt : ∀ n : ℕ, d n < x := fun n ↦ by
      rw [← Subtype.coe_lt_coe]
      have hn2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hfrac_lt : (n + 1 : ℝ) / (n + 2 : ℝ) < 1 := (div_lt_one hn2).mpr (by linarith)
      simpa [d] using mul_lt_of_lt_one_left hx_pos hfrac_lt
    have hd_mono : Monotone d := by
      intro m n hmn
      rw [← Subtype.coe_le_coe]
      have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
      have hn2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have hfrac : (m + 1 : ℝ) / (m + 2 : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by
        rw [div_le_div_iff₀ hm2 hn2]
        nlinarith
      exact mul_le_mul_of_nonneg_right hfrac x.2.1
    let D : Set unitInterval := Set.range d
    have hDne : D.Nonempty := ⟨d 0, 0, rfl⟩
    have hDdir : DirectedOn (· ≤ ·) D := hd_mono.isChain_range.directedOn
    have hDlub : IsLUB D x := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact (hd_lt n).le
      · by_contra hbx
        have hbx' : (b : ℝ) < (x : ℝ) := Subtype.coe_lt_coe.mpr (lt_of_not_ge hbx)
        have hgap : (0 : ℝ) < ((x : ℝ) - (b : ℝ)) / (x : ℝ) := div_pos (sub_pos.mpr hbx') hx_pos
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap
        have hn2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
        have hn1 : (1 : ℝ) / (n + 2 : ℝ) < ((x : ℝ) - (b : ℝ)) / (x : ℝ) := by
          refine lt_of_le_of_lt ?_ hn
          rw [one_div_le_one_div hn2 (by positivity)]
          linarith
        have hlt_dn : (b : ℝ) < (d n : ℝ) := by
          have h1 : (1 : ℝ) / (n + 2 : ℝ) * (x : ℝ) < (x : ℝ) - (b : ℝ) :=
            (lt_div_iff₀ hx_pos).mp hn1
          have hsub : (d n : ℝ) = (x : ℝ) - (1 : ℝ) / (n + 2 : ℝ) * (x : ℝ) := by
            dsimp [d]
            field_simp
            ring
          linarith
        exact not_le_of_gt hlt_dn (Subtype.coe_le_coe.mpr (hb ⟨n, rfl⟩))
    obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := (Order.wayBelow_iff.mp hxy) x hDne hDdir hDlub hyx
    exact not_lt_of_ge hxn (hd_lt n)
  · rintro (hxy | rfl)
    · rw [Order.wayBelow_iff_sSup]
      intro S _ _ hyS
      by_contra! hno
      exact not_le_of_gt hxy (hyS.trans (sSup_le fun s hs ↦ (hno s hs).le))
    · exact Order.bot_wayBelow y

/-- In `unitInterval`, `0` is the unique compact element. -/
theorem isCompactElement_iff {x : unitInterval} : IsCompactElement x ↔ x = 0 := by
  rw [← Order.wayBelow_self_iff_isCompactElement, wayBelow_iff]
  simp

/-- Negative `[Nontrivial]` witness: `unitInterval` is not an algebraic preorder. -/
theorem not_isAlgebraicPreorder : ¬ Order.IsAlgebraicPreorder unitInterval := by
  intro h
  have hlub := (Order.isAlgebraicPreorder_iff_compact_le.mp h).2.2 (1 : unitInterval)
  have hle : (1 : unitInterval) ≤ 0 := hlub.2 fun x hx ↦ by
    have hx0 : x = 0 := isCompactElement_iff.mp hx.1
    exact hx0.le
  have h10 : (1 : ℝ) ≤ 0 := Subtype.coe_le_coe.mpr hle
  linarith

/-- The unit interval `unitInterval` is uncountable. -/
theorem not_countable : ¬ Countable unitInterval := fun h ↦ by
  have hle : Cardinal.mk unitInterval ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr h
  rw [Cardinal.mk_unitInterval] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

end unitInterval

namespace Order

/-- Positive `[Nontrivial]` witness: `Bool` is a finite algebraic preorder. -/
theorem isAlgebraicPreorder_bool : IsAlgebraicPreorder Bool :=
  isAlgebraicPreorder_of_wellFoundedGT

/-- Positive `[Nontrivial]` witness: `(ℕ, ≤)` is an algebraic preorder (every element is
compact). -/
theorem isAlgebraicPreorder_nat : IsAlgebraicPreorder ℕ := by
  rw [isAlgebraicPreorder_iff_compact_le]
  have hset : ∀ a : ℕ, {x : ℕ | IsCompactElement x ∧ x ≤ a} = Set.Iic a := fun a ↦ by
    ext x
    simp [Nat.isCompactElement x]
  simp_rw [hset]
  exact ⟨fun a ↦ ⟨a, Set.mem_Iic.mpr le_rfl⟩,
    fun a x hx y hy ↦ ⟨a, Set.mem_Iic.mpr le_rfl, hx, hy⟩, fun a ↦ isLUB_Iic⟩

/-- Positive `[Nontrivial]` witness: the power-set lattice `Set ℕ` is a nontrivial algebraic
preorder. -/
theorem isAlgebraicPreorder_set_nat : IsAlgebraicPreorder (Set ℕ) :=
  isAlgebraicPreorder_of_isCompactlyGenerated

/-- Separating `[Nontrivial]` witness: `unitInterval` is a nontrivial directed-complete continuous
partial order that is not algebraic. -/
theorem exists_isDirectedComplete_isContinuousPreorder_not_isAlgebraicPreorder :
    ∃ (P : Type) (_ : PartialOrder P),
      Nontrivial P ∧ IsDirectedComplete P ∧ IsContinuousPreorder P ∧ ¬ IsAlgebraicPreorder P :=
  ⟨unitInterval, inferInstance, inferInstance, inferInstance, inferInstance,
    unitInterval.not_isAlgebraicPreorder⟩

end Order
