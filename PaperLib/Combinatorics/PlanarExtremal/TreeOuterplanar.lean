module

public import PaperLib.Combinatorics.PlanarExtremal.Outerplanar
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Topology.Path.Arc
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Noncrossing Linear Orderings and Outerplanarity of Finite Forests and Trees

This module introduces **noncrossing linear orderings** (`SimpleGraph.IsNoncrossingOrdering`) of
simple graphs, proves that every simple graph admitting a noncrossing real linear ordering is
outerplanar (`SimpleGraph.IsNoncrossingOrdering.isOuterplanar`) via a convex-cone apex drawing with
lower parabolic arcs, constructs a noncrossing ordering for every finite acyclic simple graph
(`SimpleGraph.IsAcyclic.exists_isNoncrossingOrdering`) by inductive leaf peeling, and concludes that
every finite forest and every finite tree is outerplanar
(`SimpleGraph.isOuterplanar_of_isAcyclic_of_finite`, `SimpleGraph.IsTree.isOuterplanar`).

## Main declarations

- `SimpleGraph.IsNoncrossingOrdering`, `SimpleGraph.isNoncrossingOrdering_def`,
  `SimpleGraph.isNoncrossingOrdering_iff`, `SimpleGraph.IsNoncrossingOrdering.injective`,
  `SimpleGraph.IsNoncrossingOrdering.noncrossing`, `SimpleGraph.IsNoncrossingOrdering.mono`,
  `SimpleGraph.IsNoncrossingOrdering.comp_strictMono`:
  noncrossing linear orderings on arbitrary linearly ordered codomains and their basic API.
- `SimpleGraph.IsNoncrossingOrdering.isOuterplanar`:
  any simple graph admitting a noncrossing real ordering is outerplanar.
- `SimpleGraph.IsAcyclic.exists_isNoncrossingOrdering`:
  every finite acyclic simple graph admits a noncrossing real linear ordering.
- `SimpleGraph.isOuterplanar_of_isAcyclic_of_finite`, `SimpleGraph.IsTree.isOuterplanar`:
  every finite forest (acyclic simple graph) and every finite tree is outerplanar.
- `SimpleGraph.isNoncrossingOrdering_pathGraph`, `SimpleGraph.isOuterplanar_starGraph`,
  `SimpleGraph.not_exists_isNoncrossingOrdering_completeGraph_fin4`:
  concrete positive and negative sharpness witnesses.
-/

public section

namespace SimpleGraph

open Complex Function Set PaperLib

/-! ### 1. Noncrossing linear orderings and their basic API -/

section NoncrossingOrdering

variable {V α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A function `f : V → α` into a linear order is a **noncrossing ordering** of a simple graph
`G` if `f` is injective and no two edges `a ~ b` and `c ~ d` of `G` strictly alternate in order
(`f a < f c < f b < f d`). -/
@[expose] def IsNoncrossingOrdering (G : SimpleGraph V) (f : V → α) : Prop :=
  Injective f ∧
    ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → f a < f b → f c < f d →
      ¬ (f a < f c ∧ f c < f b ∧ f b < f d)

/-- Definitional expansion of `SimpleGraph.IsNoncrossingOrdering`. -/
lemma isNoncrossingOrdering_def (G : SimpleGraph V) (f : V → α) :
    G.IsNoncrossingOrdering f =
      (Injective f ∧
        ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → f a < f b → f c < f d →
          ¬ (f a < f c ∧ f c < f b ∧ f b < f d)) := rfl

/-- Characterization of `SimpleGraph.IsNoncrossingOrdering`. -/
@[simp, grind =]
theorem isNoncrossingOrdering_iff {G : SimpleGraph V} {f : V → α} :
    G.IsNoncrossingOrdering f ↔
      Injective f ∧
        ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → f a < f b → f c < f d →
          ¬ (f a < f c ∧ f c < f b ∧ f b < f d) := Iff.rfl

/-- A noncrossing ordering is injective on vertices. -/
theorem IsNoncrossingOrdering.injective {G : SimpleGraph V} {f : V → α}
    (hf : G.IsNoncrossingOrdering f) : Injective f := hf.1

/-- Noncrossing edges cannot strictly interleave in a noncrossing ordering. -/
theorem IsNoncrossingOrdering.noncrossing {G : SimpleGraph V} {f : V → α}
    (hf : G.IsNoncrossingOrdering f) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (h1 : f a < f b) (h2 : f c < f d) :
    ¬ (f a < f c ∧ f c < f b ∧ f b < f d) := hf.2 hab hcd h1 h2

/-- A noncrossing ordering for `G` restricts to every spanning subgraph `H ≤ G`. -/
theorem IsNoncrossingOrdering.mono {H G : SimpleGraph V} (hle : H ≤ G) {f : V → α}
    (hf : G.IsNoncrossingOrdering f) : H.IsNoncrossingOrdering f :=
  ⟨hf.1, fun _ _ _ _ hab hcd ↦ hf.2 (hle hab) (hle hcd)⟩

/-- Post-composing a noncrossing ordering with a strictly monotone map yields a noncrossing
ordering. -/
theorem IsNoncrossingOrdering.comp_strictMono {G : SimpleGraph V} {f : V → α}
    (hf : G.IsNoncrossingOrdering f) {g : α → β} (hg : StrictMono g) :
    G.IsNoncrossingOrdering (g ∘ f) := by
  refine ⟨hg.injective.comp hf.1, fun a b c d hab hcd h1 h2 halt ↦ ?_⟩
  simp only [Function.comp_apply, hg.lt_iff_lt] at h1 h2 halt
  exact hf.2 hab hcd h1 h2 halt

end NoncrossingOrdering

/-! ### 2. Outerplanarity from a noncrossing real linear ordering -/

section OuterplanarFromOrdering

variable {V : Type*}

private noncomputable def orderingJoinVertex (f : V → ℝ) : Unit ⊕ V → ℂ
  | .inl _ => ⟨0, 1⟩
  | .inr v => ⟨f v, 0⟩

private lemma injective_orderingJoinVertex {f : V → ℝ} (hf : Injective f) :
    Injective (orderingJoinVertex f) := by
  rintro (a | u) (b | v) h
  · exact congrArg Sum.inl (Subsingleton.elim a b)
  · exfalso; have him := congrArg Complex.im h; simp [orderingJoinVertex] at him
  · exfalso; have him := congrArg Complex.im h; simp [orderingJoinVertex] at him
  · have hre := congrArg Complex.re h
    simp only [orderingJoinVertex] at hre
    exact congrArg Sum.inr (hf hre)

private def lowerParabolicArc (a b : ℝ) : _root_.Path (⟨a, 0⟩ : ℂ) ⟨b, 0⟩ where
  toFun t :=
    let x : ℝ := (1 - (t : ℝ)) * a + (t : ℝ) * b
    ⟨x, -(x - a) * (b - x)⟩
  continuous_toFun :=
    Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  source' := by apply Complex.ext <;> simp
  target' := by apply Complex.ext <;> simp

private lemma lowerParabolicArc_re (a b : ℝ) (t : unitInterval) :
    (lowerParabolicArc a b t).re = (1 - (t : ℝ)) * a + (t : ℝ) * b := rfl

private lemma lowerParabolicArc_im (a b : ℝ) (t : unitInterval) :
    (lowerParabolicArc a b t).im =
      -(((1 - (t : ℝ)) * a + (t : ℝ) * b) - a) * (b - ((1 - (t : ℝ)) * a + (t : ℝ) * b)) := rfl

private lemma injective_lowerParabolicArc {a b : ℝ} (hab : a ≠ b) :
    Injective (lowerParabolicArc a b) := by
  intro t₁ t₂ h
  have hre := congrArg Complex.re h
  simp only [lowerParabolicArc_re] at hre
  have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) * (b - a) = 0 := by linarith
  refine Subtype.ext ?_
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · linarith
  · exact (hab (by linarith)).elim

private lemma mem_lowerParabolicArc_image_Ioo {a b : ℝ} (hab : a ≠ b) {z : ℂ}
    (hz : z ∈ lowerParabolicArc a b '' Ioo (0 : unitInterval) 1) :
    min a b < z.re ∧ z.re < max a b ∧ z.im < 0 ∧
      z.im = -(z.re - min a b) * (max a b - z.re) := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  simp only [lowerParabolicArc_re, lowerParabolicArc_im]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    have hpos : 0 < ((t : ℝ) * (b - a)) * ((1 - (t : ℝ)) * (b - a)) :=
      mul_pos (mul_pos ht0 (by linarith)) (mul_pos (by linarith) (by linarith))
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by ring⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    have hpos : 0 < ((1 - (t : ℝ)) * (a - b)) * ((t : ℝ) * (a - b)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos ht0 (by linarith))
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by ring⟩

private lemma mem_spoke_segment_image_Ioo (f : V → ℝ) (v : V) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (orderingJoinVertex f (.inl ()))
      (orderingJoinVertex f (.inr v)) '' Ioo (0 : unitInterval) 1) :
    0 < z.im ∧ z.im < 1 ∧ z.re = (1 - z.im) * f v := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [orderingJoinVertex, Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im,
    smul_eq_mul]
  exact ⟨by linarith, by linarith, by ring⟩

private noncomputable def orderingJoinArc {G : SimpleGraph V} (f : V → ℝ) :
    ∀ ⦃x y : Unit ⊕ V⦄, ((⊤ : SimpleGraph Unit).join G).Adj x y →
      _root_.Path (orderingJoinVertex f x) (orderingJoinVertex f y)
  | .inl a, .inl b, h => ((join_adj_inl.mp h).ne (Subsingleton.elim a b)).elim
  | .inl a, .inr v, _ =>
    _root_.Path.segment (orderingJoinVertex f (.inl a)) (orderingJoinVertex f (.inr v))
  | .inr u, .inl b, _ =>
    _root_.Path.segment (orderingJoinVertex f (.inr u)) (orderingJoinVertex f (.inl b))
  | .inr u, .inr v, _ => lowerParabolicArc (f u) (f v)

private lemma orderingJoinArc_class {G : SimpleGraph V} {f : V → ℝ} (hf : Injective f)
    {x y : Unit ⊕ V} (h : ((⊤ : SimpleGraph Unit).join G).Adj x y) :
    Injective (orderingJoinArc f h) ∧
      ((∃ v : V, s(x, y) = s(.inl (), .inr v) ∧
          orderingJoinArc f h '' Ioo (0 : unitInterval) 1 =
            _root_.Path.segment (orderingJoinVertex f (.inl ()))
              (orderingJoinVertex f (.inr v)) '' Ioo (0 : unitInterval) 1) ∨
        (∃ u v : V, G.Adj u v ∧ f u < f v ∧ s(x, y) = s(.inr u, .inr v) ∧
          orderingJoinArc f h '' Ioo (0 : unitInterval) 1 =
            lowerParabolicArc (f u) (f v) '' Ioo (0 : unitInterval) 1)) := by
  rcases x with a | u <;> rcases y with b | v
  · exact ((join_adj_inl.mp h).ne (Subsingleton.elim a b)).elim
  · cases a
    have hne : orderingJoinVertex f (.inl ()) ≠ orderingJoinVertex f (.inr v) :=
      (injective_orderingJoinVertex hf).ne Sum.inl_ne_inr
    exact ⟨_root_.Path.segment_injective_of_ne hne, Or.inl ⟨v, rfl, rfl⟩⟩
  · cases b
    have hne : orderingJoinVertex f (.inr u) ≠ orderingJoinVertex f (.inl ()) :=
      (injective_orderingJoinVertex hf).ne Sum.inr_ne_inl
    refine ⟨_root_.Path.segment_injective_of_ne hne, Or.inl ⟨u, Sym2.eq_swap, ?_⟩⟩
    dsimp [orderingJoinArc]
    have hinj := _root_.Path.segment_injective_of_ne hne.symm
    rw [← _root_.Path.segment_symm (orderingJoinVertex f (.inl ())),
      ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
        ((_root_.Path.injective_symm_iff _).mpr hinj),
      ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hinj, _root_.Path.symm_range, pair_comm]
  · have huv : G.Adj u v := join_adj_inr.mp h
    have hne : f u ≠ f v := hf.ne (G.ne_of_adj huv)
    have hinj : Injective (lowerParabolicArc (f u) (f v)) := injective_lowerParabolicArc hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨hinj, Or.inr ⟨u, v, huv, hlt, rfl, rfl⟩⟩
    · have hioo :
          lowerParabolicArc (f u) (f v) '' Ioo (0 : unitInterval) 1 =
            lowerParabolicArc (f v) (f u) '' Ioo (0 : unitInterval) 1 := by
        ext z
        simp only [Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
          have ht1 : (t : ℝ) < 1 := ht.2
          refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩
          · change (0 : ℝ) < (unitInterval.symm t : ℝ)
            rw [unitInterval.coe_symm_eq]
            linarith
          · change (unitInterval.symm t : ℝ) < 1
            rw [unitInterval.coe_symm_eq]
            linarith
          · apply Complex.ext
            · simp only [lowerParabolicArc_re, unitInterval.coe_symm_eq]; ring
            · simp only [lowerParabolicArc_im, unitInterval.coe_symm_eq]; ring
        · rintro ⟨t, ht, rfl⟩
          have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
          have ht1 : (t : ℝ) < 1 := ht.2
          refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩
          · change (0 : ℝ) < (unitInterval.symm t : ℝ)
            rw [unitInterval.coe_symm_eq]
            linarith
          · change (unitInterval.symm t : ℝ) < 1
            rw [unitInterval.coe_symm_eq]
            linarith
          · apply Complex.ext
            · simp only [lowerParabolicArc_re, unitInterval.coe_symm_eq]; ring
            · simp only [lowerParabolicArc_im, unitInterval.coe_symm_eq]; ring
      exact ⟨hinj, Or.inr ⟨v, u, huv.symm, hgt, Sym2.eq_swap, hioo⟩⟩

private lemma parabolic_arc_disjoint_of_noncrossing {G : SimpleGraph V} {f : V → ℝ}
    (hf : G.IsNoncrossingOrdering f) {u₁ v₁ u₂ v₂ : V}
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂) (ho1 : f u₁ < f v₁) (ho2 : f u₂ < f v₂)
    (hne : s((.inr u₁ : Unit ⊕ V), .inr v₁) ≠ s(.inr u₂, .inr v₂)) :
    Disjoint (lowerParabolicArc (f u₁) (f v₁) '' Ioo (0 : unitInterval) 1)
      (lowerParabolicArc (f u₂) (f v₂) '' Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  obtain ⟨hmin₁, hmax₁, _, him₁⟩ := mem_lowerParabolicArc_image_Ioo ho1.ne hz₁
  obtain ⟨hmin₂, hmax₂, _, him₂⟩ := mem_lowerParabolicArc_image_Ioo ho2.ne hz₂
  rw [min_eq_left ho1.le] at hmin₁ him₁
  rw [max_eq_right ho1.le] at hmax₁ him₁
  rw [min_eq_left ho2.le] at hmin₂ him₂
  rw [max_eq_right ho2.le] at hmax₂ him₂
  have hprod : (z.re - f u₁) * (f v₁ - z.re) = (z.re - f u₂) * (f v₂ - z.re) := by
    have heq := him₁.symm.trans him₂
    linarith
  rcases lt_trichotomy (f u₁) (f u₂) with hu₁₂ | hu_eq | hu₂₁
  · have hv₂₁ : f v₂ ≤ f v₁ := by
      by_contra hlt
      exact hf.noncrossing h1 h2 ho1 ho2 ⟨hu₁₂, hmin₂.trans hmax₁, not_le.mp hlt⟩
    have hlt_prod : (z.re - f u₂) * (f v₂ - z.re) < (z.re - f u₁) * (f v₁ - z.re) :=
      mul_lt_mul_of_pos_of_nonneg' (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have hv_eq : f v₁ = f v₂ := by
      rw [hu_eq] at hprod
      have hpos : 0 < z.re - f u₂ := by linarith
      have hdiff : (z.re - f u₂) * (f v₁ - f v₂) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with hz0 | hv0
      · linarith
      · linarith
    have hu : u₁ = u₂ := hf.injective hu_eq
    have hv : v₁ = v₂ := hf.injective hv_eq
    exact hne (by rw [hu, hv])
  · have hv₁₂ : f v₁ ≤ f v₂ := by
      by_contra hlt
      exact hf.noncrossing h2 h1 ho2 ho1 ⟨hu₂₁, hmin₁.trans hmax₂, not_le.mp hlt⟩
    have hlt_prod : (z.re - f u₁) * (f v₁ - z.re) < (z.re - f u₂) * (f v₂ - z.re) :=
      mul_lt_mul_of_pos_of_nonneg' (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

/-- Every simple graph admitting a noncrossing real linear ordering `f : V → ℝ` is outerplanar. -/
theorem IsNoncrossingOrdering.isOuterplanar {G : SimpleGraph V} {f : V → ℝ}
    (hf : G.IsNoncrossingOrdering f) : PlanarExtremal.IsOuterplanar G := by
  rw [PlanarExtremal.isOuterplanar_iff]
  refine IsPlanarDrawing.of_unsymmetrized (injective_orderingJoinVertex hf.injective)
    (orderingJoinArc f) (fun _ _ h ↦ (orderingJoinArc_class hf.injective h).1) ?_ ?_
  · intro x y h w hz
    rcases (orderingJoinArc_class hf.injective h).2 with
        ⟨v, _, hioo⟩ | ⟨u, v, _, ho, _, hioo⟩
    · rw [hioo] at hz
      obtain ⟨him0, him1, _⟩ := mem_spoke_segment_image_Ioo f v hz
      rcases w with _ | w <;> simp only [orderingJoinVertex] at him0 him1 <;> linarith
    · rw [hioo] at hz
      obtain ⟨_, _, him_neg, _⟩ := mem_lowerParabolicArc_image_Ioo ho.ne hz
      rcases w with _ | w <;> simp only [orderingJoinVertex] at him_neg <;> linarith
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases (orderingJoinArc_class hf.injective h₁).2 with
        ⟨v₁, he₁, hioo₁⟩ | ⟨u₁, v₁, hadj₁, ho₁, he₁, hioo₁⟩ <;>
      rcases (orderingJoinArc_class hf.injective h₂).2 with
        ⟨v₂, he₂, hioo₂⟩ | ⟨u₂, v₂, hadj₂, ho₂, he₂, hioo₂⟩
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨_, him1, hre₁⟩ := mem_spoke_segment_image_Ioo f v₁ hz₁
      obtain ⟨_, _, hre₂⟩ := mem_spoke_segment_image_Ioo f v₂ hz₂
      have hpos : 0 < 1 - z.im := by linarith
      have hv : v₁ = v₂ := hf.injective (mul_left_cancel₀ hpos.ne' (hre₁.symm.trans hre₂))
      exact hne (he₁.trans (hv ▸ he₂.symm))
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨him_pos, _, _⟩ := mem_spoke_segment_image_Ioo f v₁ hz₁
      obtain ⟨_, _, him_neg, _⟩ := mem_lowerParabolicArc_image_Ioo ho₂.ne hz₂
      linarith
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨_, _, him_neg, _⟩ := mem_lowerParabolicArc_image_Ioo ho₁.ne hz₁
      obtain ⟨him_pos, _, _⟩ := mem_spoke_segment_image_Ioo f v₂ hz₂
      linarith
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      have hne_sub : s((.inr u₁ : Unit ⊕ V), .inr v₁) ≠ s(.inr u₂, .inr v₂) := fun hpair ↦
        hne (he₁.trans (hpair.trans he₂.symm))
      exact Set.disjoint_left.mp
        (parabolic_arc_disjoint_of_noncrossing hf hadj₁ hadj₂ ho₁ ho₂ hne_sub) hz₁ hz₂

end OuterplanarFromOrdering

/-! ### 3. Existence of noncrossing orderings for finite forests and trees -/

section ForestAndTree

variable {V : Type*}

private lemma exists_unique_neighbor_of_isAcyclic_ne_bot [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hne : G ≠ ⊥) : ∃ v u : V, G.Adj v u ∧ ∀ w : V, G.Adj v w → w = u := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter fun v : V ↦ ¬ G.IsIsolated v
  have hSne : S.Nonempty := by
    by_contra hbot
    rw [Finset.not_nonempty_iff_eq_empty] at hbot
    apply hne
    ext x y
    simp only [bot_adj, iff_false]
    intro hxy
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun hiso ↦ hiso y hxy⟩
    simp [hbot] at hxS
  have : Nonempty S := hSne.coe_sort
  let GS := G.induce (S : Set V)
  have hGS : GS.IsAcyclic := hG.induce (S : Set V)
  obtain ⟨⟨v, hvS⟩, hdeg⟩ := hGS.exists_degree_le_one
  have hvnot : ¬ G.IsIsolated v := (Finset.mem_filter.mp hvS).2
  obtain ⟨u, huv⟩ := exists_adj_iff_not_isIsolated.mpr hvnot
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun hiso ↦ hiso v huv.symm⟩
  refine ⟨v, u, huv, fun w hvw ↦ ?_⟩
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun hiso ↦ hiso v hvw.symm⟩
  have h1 : ⟨u, huS⟩ ∈ GS.neighborFinset ⟨v, hvS⟩ := (mem_neighborFinset GS _ _).mpr huv
  have h2 : ⟨w, hwS⟩ ∈ GS.neighborFinset ⟨v, hvS⟩ := (mem_neighborFinset GS _ _).mpr hvw
  rw [← card_neighborFinset_eq_degree] at hdeg
  exact congrArg Subtype.val (Finset.card_le_one.mp hdeg ⟨w, hwS⟩ h2 ⟨u, huS⟩ h1)

private lemma exists_isNoncrossingOrdering_of_isAcyclic_aux [Finite V] :
    ∀ m : ℕ, ∀ G : SimpleGraph V, G.IsAcyclic → G.edgeSet.ncard = m →
      ∃ f : V → ℝ, G.IsNoncrossingOrdering f := by
  classical
  let _ := Fintype.ofFinite V
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hG hm
    by_cases hbot : G = ⊥
    · subst hbot
      refine ⟨fun v ↦ ((Fintype.equivFin V v).val : ℝ), fun u v h ↦ ?_,
        fun a b _ _ hab ↦ False.elim hab⟩
      exact (Fintype.equivFin V).injective (Fin.ext (Nat.cast_injective (R := ℝ) h))
    · obtain ⟨v, u, hvu, huniq⟩ := exists_unique_neighbor_of_isAcyclic_ne_bot hG hbot
      let G' := G.deleteEdges {s(u, v)}
      have hG'_acyc : G'.IsAcyclic := hG.anti (deleteEdges_le _)
      have hlt : G'.edgeSet.ncard < m := by
        rw [← hm, ← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩)
        · rw [mem_edgeFinset] at he ⊢
          exact edgeSet_mono (deleteEdges_le {s(u, v)}) he
        · have hmem : s(u, v) ∈ G'.edgeFinset := by
            rw [heq, mem_edgeFinset]
            exact hvu.symm
          simp [G', mem_edgeFinset, mem_edgeSet] at hmem
      obtain ⟨f, hf⟩ := ih G'.edgeSet.ncard hlt G' hG'_acyc rfl
      let R : Finset V := Finset.univ.filter fun w : V ↦ f u < f w
      let δ : ℝ := if hR : R.Nonempty then (R.inf' hR fun w ↦ f w - f u) / 2 else 1
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        split_ifs with hR
        · obtain ⟨w₀, hw₀, hmin⟩ := R.exists_mem_eq_inf' hR (fun w ↦ f w - f u)
          have hlt_u : f u < f w₀ := (Finset.mem_filter.mp hw₀).2
          linarith
        · exact zero_lt_one
      have hgap : ∀ w : V, f u < f w → f u + δ < f w := by
        intro w hw
        have hwR : w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
        have hneR : R.Nonempty := ⟨w, hwR⟩
        have hδ_eq : δ = (R.inf' hneR fun x ↦ f x - f u) / 2 := by
          dsimp [δ]
          split_ifs
          rfl
        have hinf : R.inf' hneR (fun x ↦ f x - f u) ≤ f w - f u := Finset.inf'_le _ hwR
        linarith
      have hne_val : ∀ w : V, f w ≠ f u + δ := by
        intro w
        rcases le_or_gt (f w) (f u) with hle | hgt
        · linarith
        · exact (hgap w hgt).ne'
      let f' : V → ℝ := Function.update f v (f u + δ)
      have huv_ne : u ≠ v := G.ne_of_adj hvu.symm
      have hf'_eq : ∀ {x : V}, x ≠ v → f' x = f x := fun hx ↦ Function.update_of_ne hx _ f
      have hf'_u : f' u = f u := hf'_eq huv_ne
      have hf'_v : f' v = f u + δ := Function.update_self v (f u + δ) f
      have hv_iso : ∀ x : V, ¬ G'.Adj v x := by
        intro x hx
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hx
        have hxu : x = u := huniq x hx.1
        subst hxu
        exact hx.2 Sym2.eq_swap
      have hnot_v_left : ∀ {x y : V}, G'.Adj x y → x ≠ v := fun hx heq ↦
        hv_iso _ (heq ▸ hx)
      have hnot_v_right : ∀ {x y : V}, G'.Adj x y → y ≠ v := fun hx heq ↦
        hv_iso _ (heq ▸ hx.symm)
      have hadj_or : ∀ {x y : V}, G.Adj x y → G'.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
        intro x y hxy
        by_cases heq : s(x, y) = s(u, v)
        · right
          exact Sym2.eq_iff.mp heq
        · left
          exact deleteEdges_adj.mpr ⟨hxy, heq⟩
      refine ⟨f', ?_, ?_⟩
      · intro x y hxy
        dsimp [f'] at hxy
        by_cases hx : x = v <;> by_cases hy : y = v
        · exact hx.trans hy.symm
        · exfalso
          rw [hx, Function.update_self, Function.update_of_ne hy] at hxy
          exact hne_val y hxy.symm
        · exfalso
          rw [hy, Function.update_self, Function.update_of_ne hx] at hxy
          exact hne_val x hxy
        · rw [Function.update_of_ne hx, Function.update_of_ne hy] at hxy
          exact hf.injective hxy
      · intro a b c d hab hcd h1 h2 halt
        rcases hadj_or hab with hab' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hadj_or hcd with hcd' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hf'_eq (hnot_v_left hab'), hf'_eq (hnot_v_right hab')] at h1 halt
          rw [hf'_eq (hnot_v_left hcd'), hf'_eq (hnot_v_right hcd')] at h2 halt
          exact hf.noncrossing hab' hcd' h1 h2 halt
        · rw [hf'_u, hf'_v] at halt
          rw [hf'_eq (hnot_v_left hab'), hf'_eq (hnot_v_right hab')] at halt
          have := hgap b halt.2.1
          linarith
        · rw [hf'_u, hf'_v] at h2
          linarith
        · rw [hf'_u, hf'_v] at halt
          rw [hf'_eq (hnot_v_left hcd'), hf'_eq (hnot_v_right hcd')] at halt
          have := hgap c halt.1
          linarith
        · linarith
        · rw [hf'_u, hf'_v] at h2
          linarith
        · rw [hf'_u, hf'_v] at h1
          linarith
        · rw [hf'_u, hf'_v] at h1
          linarith
        · rw [hf'_u, hf'_v] at h1
          linarith

/-- Every finite acyclic simple graph (forest) admits a noncrossing real linear ordering. -/
theorem IsAcyclic.exists_isNoncrossingOrdering [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : ∃ f : V → ℝ, G.IsNoncrossingOrdering f :=
  exists_isNoncrossingOrdering_of_isAcyclic_aux G.edgeSet.ncard G hG rfl

/-- Every finite acyclic simple graph (forest) is outerplanar. -/
theorem isOuterplanar_of_isAcyclic_of_finite [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    PlanarExtremal.IsOuterplanar G := by
  obtain ⟨_, hf⟩ := hG.exists_isNoncrossingOrdering
  exact hf.isOuterplanar

/-- Every finite tree is outerplanar. -/
theorem IsTree.isOuterplanar [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    PlanarExtremal.IsOuterplanar G :=
  isOuterplanar_of_isAcyclic_of_finite hG.isAcyclic

end ForestAndTree

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness: `Fin.val : Fin n → ℕ` is a noncrossing ordering of `pathGraph n`. -/
theorem isNoncrossingOrdering_pathGraph (n : ℕ) :
    (pathGraph n).IsNoncrossingOrdering (Fin.val : Fin n → ℕ) := by
  refine ⟨Fin.val_injective, fun a b c d hab hcd h1 h2 halt ↦ ?_⟩
  rw [pathGraph_adj] at hab hcd
  omega

/-- Positive witness: every finite star graph `starGraph r` is outerplanar. -/
theorem isOuterplanar_starGraph {V : Type*} [Finite V] (r : V) :
    PlanarExtremal.IsOuterplanar (starGraph r) :=
  isOuterplanar_of_isAcyclic_of_finite (isAcyclic_starGraph r)

/-- Negative witness: `completeGraph (Fin 4)` ($K_4$) admits no noncrossing real linear
ordering. -/
theorem not_exists_isNoncrossingOrdering_completeGraph_fin4 :
    ¬ ∃ f : Fin 4 → ℝ, (completeGraph (Fin 4)).IsNoncrossingOrdering f := by
  rintro ⟨_, hf⟩
  exact PlanarExtremal.not_isOuterplanar_completeGraph_fin4 hf.isOuterplanar

end Witnesses

end SimpleGraph
