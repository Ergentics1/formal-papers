module

public import PaperLib.GroupTheory.Semigroup.BiIdeal
public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import PaperLib.GroupTheory.Semigroup.FiniteStructure
public import PaperLib.GroupTheory.Semigroup.Presentation
public import PaperLib.GroupTheory.Semigroup.TransformationGreen
public import PaperLib.GroupTheory.Semigroup.TransformationSemigroup
public import PaperLib.GroupTheory.Semigroup.UnitRegular
public import Mathlib.Order.Height

import Mathlib.Data.Fintype.Card

/-!
# Semigroup $\mathcal{R}$-Height, Green Posets, Inverse Semigroups, and Zero-Presentations

This module develops Green's $\mathcal{H}$-poset, chain heights for semigroups and subsets,
invariance and duality properties, heights of stable, inverse, and full transformation semigroups,
and presentations of semigroups with zero:

1. **Strict-chain bridges for `Set.chainHeight`**: `Set.isChain_lt_iff_le`,
   `Set.chainHeight_lt_eq_le`, `Set.le_chainHeight_iff_exists_strictMono_fin`, and
   `Set.chainHeight_le_of_strictMonoOn`.
2. **Green's $\mathcal{H}$-poset and ideal isomorphism**: `Semigroup.GreenHLE`,
   `Semigroup.GreenHPoset`, order isomorphisms under `MulEquiv` and `MulOpposite` (extending the
   `Semigroup.GreenJPoset` API from `FiniteStructure`), and
   `Semigroup.GreenRPoset.orderIsoPrincipalRightIdeals` identifying `GreenRPoset S` with principal
   right ideals under inclusion.
3. **Heights of semigroups and subsets**: `Semigroup.rHeight`, `Semigroup.lHeight`,
   `Semigroup.hHeight`, `Semigroup.jHeight`, `Semigroup.idempotentHeight`,
   `Semigroup.greenRSubsetHeight`, and `Semigroup.greenRContainedHeight`.
4. **Structural height theorems**: `Semigroup.IsRightSimple.rHeight_eq_one`,
   `Semigroup.IsStable.rHeight_le_jHeight`,
   `InverseSemigroup.rHeight_eq_idempotentHeight`,
   `InverseSemigroup.hHeight_eq_idempotentHeight`,
   `Semigroup.BicyclicMonoid.rHeight_eq_top`, `Semigroup.BicyclicMonoid.jHeight_eq_one`, and
   `Semigroup.endOp_rHeight_eq_card` / `Semigroup.endOp_hHeight_eq_card` for finite full
   transformation semigroups.
5. **Presentations of semigroups with zero**: `Semigroup.SemigroupWithZeroPresentation.con`,
   `Semigroup.PresentedSemigroupWithZero`, `Semigroup.PresentedSemigroupWithZero.lift`, and
   `Semigroup.PresentedSemigroupWithZero.mulEquivOfKer`, with a nontrivial finite witness.

## Main declarations

- `Set.isChain_lt_iff_le`, `Set.chainHeight_lt_eq_le`,
  `Set.le_chainHeight_iff_exists_strictMono_fin`, `Set.chainHeight_le_of_strictMonoOn`.
- `Semigroup.GreenHLE`, `Semigroup.GreenHPoset`,
  `Semigroup.GreenRPoset.orderIsoPrincipalRightIdeals`.
- `Semigroup.rHeight`, `Semigroup.lHeight`, `Semigroup.hHeight`, `Semigroup.jHeight`,
  `Semigroup.idempotentHeight`, `Semigroup.greenRSubsetHeight`,
  `Semigroup.greenRContainedHeight`.
- `Semigroup.IsStable.rHeight_le_jHeight`,
  `InverseSemigroup.greenRPosetOrderIsoIdempotentPoset`,
  `InverseSemigroup.rHeight_eq_idempotentHeight`,
  `InverseSemigroup.hHeight_eq_idempotentHeight`,
  `Semigroup.BicyclicMonoid.rHeight_eq_top`, `Semigroup.BicyclicMonoid.jHeight_eq_one`,
  `Semigroup.endOp_rHeight_eq_card`, `Semigroup.endOp_hHeight_eq_card`.
- `Semigroup.PresentedSemigroupWithZero`,
  `Semigroup.PresentedSemigroupWithZero.mulEquivOfKer`.
-/

@[expose] public section

/-! ### 1. Strict-Chain Bridges for `Set.chainHeight` -/

section ChainHeightAPI

private lemma exists_minimal_in_finset {α : Type*} [PartialOrder α] :
    ∀ (k : ℕ) (t : Finset α), t.card ≤ k → t.Nonempty → ∃ m ∈ t, ∀ x ∈ t, ¬ x < m := by
  classical
  intro k
  induction k with
  | zero =>
    intro t hk hne
    exfalso
    have hpos := Finset.card_pos.mpr hne
    omega
  | succ k ih =>
    intro t hk hne
    obtain ⟨a, ha⟩ := hne
    by_cases hmin : ∀ x ∈ t, ¬ x < a
    · exact ⟨a, ha, hmin⟩
    · push Not at hmin
      obtain ⟨b, hb, hba⟩ := hmin
      let t' : Finset α := t.filter (· < a)
      have ht'_sub : t' ⊂ t := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun hEq ↦ by
          have ha' : a ∈ t' := hEq.symm ▸ ha
          exact lt_irrefl a (Finset.mem_filter.mp ha').2⟩
      have hcard : t'.card ≤ k := by
        have := Finset.card_lt_card ht'_sub
        omega
      obtain ⟨m, hm, hm_min⟩ := ih t' hcard ⟨b, Finset.mem_filter.mpr ⟨hb, hba⟩⟩
      have hmt : m ∈ t := (Finset.mem_filter.mp hm).1
      have hma : m < a := (Finset.mem_filter.mp hm).2
      refine ⟨m, hmt, fun x hx hxm ↦ ?_⟩
      exact hm_min x (Finset.mem_filter.mpr ⟨hx, hxm.trans hma⟩) hxm

private lemma exists_strictMono_of_finset_isChain {α : Type*} [PartialOrder α] :
    ∀ (n : ℕ) (t : Finset α), t.card = n → IsChain (· < ·) (t : Set α) →
      ∃ f : Fin n → α, (∀ i, f i ∈ t) ∧ StrictMono f := by
  classical
  intro n
  induction n with
  | zero =>
    intro _ _ _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro t hcard hc
    have hne : t.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hm_min⟩ := exists_minimal_in_finset t.card t le_rfl hne
    have hcard' : (t.erase m).card = n := by rw [Finset.card_erase_of_mem hm]; omega
    have hc' : IsChain (· < ·) ((t.erase m : Finset α) : Set α) :=
      hc.mono (fun _ hx ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp hx)).2)
    obtain ⟨g, hg_mem, hg_mono⟩ := ih (t.erase m) hcard' hc'
    refine ⟨Fin.cons m g, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.cases hm (fun j ↦ ?_) i
      exact (Finset.mem_erase.mp (hg_mem j)).2
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' =>
          have hj_mem := Finset.mem_erase.mp (hg_mem j')
          have hcmp := hc hm hj_mem.2 hj_mem.1.symm
          exact hcmp.elim id fun hlt ↦ False.elim (hm_min _ hj_mem.2 hlt)
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.succ_pos _).not_gt
        | succ j' => exact hg_mono (Fin.succ_lt_succ_iff.mp hij)

/-- On any partial order, `IsChain (· < ·)` coincides with `IsChain (· ≤ ·)`. -/
theorem Set.isChain_lt_iff_le {α : Type*} [PartialOrder α] {t : Set α} :
    IsChain (· < ·) t ↔ IsChain (· ≤ ·) t :=
  ⟨fun h _ hx _ hy hxy ↦ (h hx hy hxy).imp LT.lt.le LT.lt.le,
   fun h _ hx _ hy hxy ↦ (h hx hy hxy).imp (fun hle ↦ lt_of_le_of_ne hle hxy)
     fun hle ↦ lt_of_le_of_ne hle hxy.symm⟩

/-- On any partial order, `Set.chainHeight (· < ·)` equals `Set.chainHeight (· ≤ ·)`. -/
theorem Set.chainHeight_lt_eq_le {α : Type*} [PartialOrder α] (s : Set α) :
    s.chainHeight (· < ·) = s.chainHeight (· ≤ ·) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t ↦ le_iSup_of_le ⟨t.1, t.2.1, Set.isChain_lt_iff_le.mp t.2.2⟩ le_rfl
  · refine iSup_le fun t ↦ le_iSup_of_le ⟨t.1, t.2.1, Set.isChain_lt_iff_le.mpr t.2.2⟩ le_rfl

/-- A finite bound `n ≤ s.chainHeight (· < ·)` holds iff `s` contains a strictly monotone image
of `Fin n`. -/
theorem Set.le_chainHeight_iff_exists_strictMono_fin {α : Type*} [PartialOrder α]
    {s : Set α} {n : ℕ} :
    (n : ℕ∞) ≤ s.chainHeight (· < ·) ↔ ∃ f : Fin n → α, (∀ i, f i ∈ s) ∧ StrictMono f := by
  constructor
  · intro hn
    obtain ⟨t, hts, ht_enc, ht_chain⟩ := Set.exists_isChain_of_le_chainHeight n hn
    have hfin : t.Finite := Set.finite_of_encard_eq_coe ht_enc
    have hcard : hfin.toFinset.card = n := by
      rw [Set.Finite.encard_eq_coe_toFinset_card hfin] at ht_enc
      exact Nat.cast_injective ht_enc
    have hchain' : IsChain (· < ·) (hfin.toFinset : Set α) := by
      simpa only [Set.Finite.coe_toFinset] using ht_chain
    obtain ⟨f, hf_mem, hf_mono⟩ := exists_strictMono_of_finset_isChain n hfin.toFinset hcard hchain'
    exact ⟨f, fun i ↦ hts (hfin.mem_toFinset.mp (hf_mem i)), hf_mono⟩
  · rintro ⟨f, hf_mem, hf_mono⟩
    have hsub : Set.range f ⊆ s := Set.range_subset_iff.mpr hf_mem
    have hc : IsChain (· < ·) (Set.range f) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact Or.inl (hf_mono hij)
      · exact False.elim (hne rfl)
      · exact Or.inr (hf_mono hij)
    have henc : (Set.range f).encard = n := by
      rw [hf_mono.injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact henc ▸ Set.encard_le_chainHeight_of_isChain s (Set.range f) hsub hc

/-- Any map preserving `<` strictly on `s` bounds `s.chainHeight (· < ·)` by
`t.chainHeight (· < ·)`. -/
theorem Set.chainHeight_le_of_strictMonoOn {α β : Type*} [PartialOrder α] [PartialOrder β]
    {s : Set α} {t : Set β} (φ : α → β) (hmem : ∀ x ∈ s, φ x ∈ t)
    (hmono : ∀ ⦃x y : α⦄, x ∈ s → y ∈ s → x < y → φ x < φ y) :
    s.chainHeight (· < ·) ≤ t.chainHeight (· < ·) := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_
  obtain ⟨f, hf_mem, hf_mono⟩ := Set.le_chainHeight_iff_exists_strictMono_fin.mp hn
  refine Set.le_chainHeight_iff_exists_strictMono_fin.mpr ⟨φ ∘ f, fun i ↦ hmem _ (hf_mem i), ?_⟩
  exact fun _ _ hij ↦ hmono (hf_mem _) (hf_mem _) (hf_mono hij)

end ChainHeightAPI

namespace Semigroup

/-! ### 2. Green's $\mathcal{H}$-Poset and Principal-Ideal Isomorphism -/

section GreenHPosetOnly

section GreenHLE

variable {S : Type*} [Semigroup S]

/-- Green's $\mathcal{H}$-preorder $a \le_{\mathcal{H}} b \iff a \le_{\mathcal{L}} b \land
a \le_{\mathcal{R}} b$. -/
def GreenHLE (a b : S) : Prop := GreenLLE a b ∧ GreenRLE a b

lemma greenHLE_def (a b : S) : GreenHLE a b = (GreenLLE a b ∧ GreenRLE a b) := rfl

@[simp, grind =] theorem greenHLE_iff {a b : S} :
    GreenHLE a b ↔ GreenLLE a b ∧ GreenRLE a b := Iff.rfl

@[refl] theorem GreenHLE.refl (a : S) : GreenHLE a a := ⟨GreenLLE.refl a, GreenRLE.refl a⟩

theorem GreenHLE.trans {a b c : S} (hab : GreenHLE a b) (hbc : GreenHLE b c) : GreenHLE a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

theorem GreenHLE.greenLLE {a b : S} (h : GreenHLE a b) : GreenLLE a b := h.1

theorem GreenHLE.greenRLE {a b : S} (h : GreenHLE a b) : GreenRLE a b := h.2

theorem GreenHLE.greenJLE {a b : S} (h : GreenHLE a b) : GreenJLE a b := h.1.greenJLE

theorem greenH_iff_greenHLE {a b : S} : GreenH a b ↔ GreenHLE a b ∧ GreenHLE b a :=
  ⟨fun ⟨⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩ ↦ ⟨⟨hl1, hr1⟩, ⟨hl2, hr2⟩⟩,
   fun ⟨⟨hl1, hr1⟩, ⟨hl2, hr2⟩⟩ ↦ ⟨⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩⟩

theorem GreenHLE.map {T : Type*} [Semigroup T] (f : S →ₙ* T) {a b : S} (h : GreenHLE a b) :
    GreenHLE (f a) (f b) := ⟨h.1.map f, h.2.map f⟩

@[grind =] theorem greenHLE_op_iff {a b : S} :
    GreenHLE (MulOpposite.op a) (MulOpposite.op b) ↔ GreenHLE a b :=
  (and_congr greenLLE_op_iff_greenRLE greenRLE_op_iff_greenLLE).trans and_comm

end GreenHLE

/-- The poset $S / \mathcal{H}$ of Green's $\mathcal{H}$-classes of $S$, ordered by
$H_a \le H_b \iff a \le_{\mathcal{L}} b \land a \le_{\mathcal{R}} b$. -/
def GreenHPoset (S : Type*) [Semigroup S] : Type _ := Quotient (greenHSetoid S)

namespace GreenHPoset

lemma def_eq (S : Type*) [Semigroup S] : GreenHPoset S = Quotient (greenHSetoid S) := rfl

section

variable {S : Type*} [Semigroup S]

/-- Canonical projection sending $a \in S$ to its $\mathcal{H}$-class $H_a$. -/
def mk (a : S) : GreenHPoset S := Quotient.mk (greenHSetoid S) a

lemma mk_def (a : S) : mk a = Quotient.mk (greenHSetoid S) a := rfl

/-- Lift an $\mathcal{H}$-invariant map `S → α` to `GreenHPoset S → α`. -/
def lift {α : Type*} (f : S → α) (hf : ∀ a b : S, GreenH a b → f a = f b) :
    GreenHPoset S → α :=
  Quotient.lift f hf

@[simp, grind =] theorem lift_mk {α : Type*} (f : S → α)
    (hf : ∀ a b : S, GreenH a b → f a = f b) (a : S) : lift f hf (mk a) = f a := rfl

@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : GreenHPoset S → Prop} (x : GreenHPoset S)
    (h : ∀ a : S, C (mk a)) : C x := Quotient.ind h x

theorem mk_surjective : Function.Surjective (mk (S := S)) := Quotient.mk_surjective

@[simp, grind =] theorem mk_eq_mk_iff {a b : S} : mk a = mk b ↔ GreenH a b := Quotient.eq

/-- Partial order on `GreenHPoset S` induced by `GreenHLE`. -/
instance instPartialOrder : PartialOrder (GreenHPoset S) where
  le := Quotient.lift₂ GreenHLE fun _ _ _ _ ha hb ↦ propext
    ⟨fun h ↦ (greenH_iff_greenHLE.mp ha).2.trans (h.trans (greenH_iff_greenHLE.mp hb).1),
     fun h ↦ (greenH_iff_greenHLE.mp ha).1.trans (h.trans (greenH_iff_greenHLE.mp hb).2)⟩
  le_refl x := x.inductionOn fun a ↦ GreenHLE.refl a
  le_trans x y z := x.inductionOn fun a ↦ y.inductionOn fun b ↦ z.inductionOn fun c hab hbc ↦
    GreenHLE.trans hab hbc
  le_antisymm x y := x.inductionOn fun a ↦ y.inductionOn fun b hab hba ↦
    Quotient.sound (greenH_iff_greenHLE.mpr ⟨hab, hba⟩)

@[simp, grind =] theorem le_iff {a b : S} : mk a ≤ mk b ↔ GreenHLE a b := Iff.rfl

@[simp, grind =] theorem lt_iff {a b : S} : mk a < mk b ↔ GreenHLE a b ∧ ¬ GreenHLE b a :=
  lt_iff_le_not_ge

end

end GreenHPoset

@[simp, grind =] theorem GreenRPoset.lt_iff {S : Type*} [Semigroup S] {a b : S} :
    GreenRPoset.mk a < GreenRPoset.mk b ↔ GreenRLE a b ∧ ¬ GreenRLE b a :=
  lt_iff_le_not_ge

@[simp, grind =] theorem GreenLPoset.lt_iff {S : Type*} [Semigroup S] {a b : S} :
    GreenLPoset.mk a < GreenLPoset.mk b ↔ GreenLLE a b ∧ ¬ GreenLLE b a :=
  lt_iff_le_not_ge

/-- The poset $S / \mathcal{R}$ is order-isomorphic to the poset of principal right ideals of $S$
ordered by inclusion. -/
noncomputable def GreenRPoset.orderIsoPrincipalRightIdeals (S : Type*) [Semigroup S] :
    GreenRPoset S ≃o {I : RightIdeal S // ∃ a : S, I = RightIdeal.principal a} where
  toFun := GreenRPoset.lift (fun a ↦ ⟨RightIdeal.principal a, a, rfl⟩) fun _ _ hab ↦
    Subtype.ext (RightIdeal.ext fun _ ↦
      ⟨fun hz ↦ GreenRLE.trans hz hab.1, fun hz ↦ GreenRLE.trans hz hab.2⟩)
  invFun p := GreenRPoset.mk p.2.choose
  left_inv x := x.inductionOn fun a ↦ by
    have hex : ∃ b : S, RightIdeal.principal a = RightIdeal.principal b := ⟨a, rfl⟩
    let b := hex.choose
    have hb : RightIdeal.principal b = RightIdeal.principal a := hex.choose_spec.symm
    refine GreenRPoset.mk_eq_mk_iff.mpr ⟨?_, ?_⟩
    · have hmem : b ∈ RightIdeal.principal a := by
        rw [← hb]; exact GreenRLE.refl b
      exact hmem
    · have hmem : a ∈ RightIdeal.principal b := by
        rw [hb]; exact GreenRLE.refl a
      exact hmem
  right_inv p := by
    obtain ⟨I, hI⟩ := p
    exact Subtype.ext hI.choose_spec.symm
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    change (RightIdeal.principal a ≤ RightIdeal.principal b) ↔ GreenRLE a b
    refine ⟨fun h ↦ h (GreenRLE.refl a), fun h z hz ↦ hz.trans h⟩

/-- Passing to `MulOpposite` preserves `GreenHPoset`. -/
def GreenHPoset.mulOppositeOrderIso (S : Type*) [Semigroup S] :
    GreenHPoset Sᵐᵒᵖ ≃o GreenHPoset S where
  toFun := GreenHPoset.lift (fun a ↦ GreenHPoset.mk a.unop) fun _ _ hab ↦
    GreenHPoset.mk_eq_mk_iff.mpr
      (greenH_op_iff.mp (by simpa only [MulOpposite.op_unop] using hab))
  invFun := GreenHPoset.lift (fun a ↦ GreenHPoset.mk (MulOpposite.op a)) fun _ _ hab ↦
    GreenHPoset.mk_eq_mk_iff.mpr (greenH_op_iff.mpr hab)
  left_inv x := x.inductionOn fun a ↦ by
    simp only [GreenHPoset.lift_mk, MulOpposite.op_unop]
  right_inv x := x.inductionOn fun a ↦ by
    simp only [GreenHPoset.lift_mk, MulOpposite.unop_op]
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    simp only [Equiv.coe_fn_mk, GreenHPoset.lift_mk, GreenHPoset.le_iff]
    simpa only [MulOpposite.op_unop] using
      (greenHLE_op_iff (a := a.unop) (b := b.unop)).symm

end GreenHPosetOnly

end Semigroup

namespace MulEquiv

section GreenHPosetEquivs

open Semigroup

@[grind =] theorem greenHLE_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) {a b : S} :
    GreenHLE (e a) (e b) ↔ GreenHLE a b :=
  and_congr e.greenLLE_iff e.greenRLE_iff

/-- Multiplicative equivalences induce order isomorphisms on `Semigroup.GreenHPoset`. -/
def greenHPosetOrderIso {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    GreenHPoset S ≃o GreenHPoset T where
  toFun := GreenHPoset.lift (fun a ↦ GreenHPoset.mk (e a)) fun _ _ hab ↦
    GreenHPoset.mk_eq_mk_iff.mpr (e.greenH_iff.mpr hab)
  invFun := GreenHPoset.lift (fun b ↦ GreenHPoset.mk (e.symm b)) fun _ _ hab ↦
    GreenHPoset.mk_eq_mk_iff.mpr (e.symm.greenH_iff.mpr hab)
  left_inv x := x.inductionOn fun a ↦ by simp
  right_inv y := y.inductionOn fun b ↦ by simp
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    simp only [Equiv.coe_fn_mk, GreenHPoset.lift_mk, GreenHPoset.le_iff, e.greenHLE_iff]

end GreenHPosetEquivs

end MulEquiv

namespace Semigroup

/-! ### 3. Heights of Semigroups and Ideal Subsets -/

section HeightDefinitions

/-- The $\mathcal{R}$-height $\HR(S)$ of a semigroup $S$: the chain height of `GreenRPoset S`. -/
noncomputable def rHeight (S : Type*) [Semigroup S] : ℕ∞ :=
  (Set.univ : Set (GreenRPoset S)).chainHeight (· < ·)

lemma rHeight_def (S : Type*) [Semigroup S] :
    rHeight S = (Set.univ : Set (GreenRPoset S)).chainHeight (· < ·) := rfl

/-- The $\mathcal{L}$-height $\HL(S)$ of a semigroup $S$: the chain height of `GreenLPoset S`. -/
noncomputable def lHeight (S : Type*) [Semigroup S] : ℕ∞ :=
  (Set.univ : Set (GreenLPoset S)).chainHeight (· < ·)

lemma lHeight_def (S : Type*) [Semigroup S] :
    lHeight S = (Set.univ : Set (GreenLPoset S)).chainHeight (· < ·) := rfl

/-- The $\mathcal{H}$-height $\HH(S)$ of a semigroup $S$: the chain height of `GreenHPoset S`. -/
noncomputable def hHeight (S : Type*) [Semigroup S] : ℕ∞ :=
  (Set.univ : Set (GreenHPoset S)).chainHeight (· < ·)

lemma hHeight_def (S : Type*) [Semigroup S] :
    hHeight S = (Set.univ : Set (GreenHPoset S)).chainHeight (· < ·) := rfl

/-- The $\mathcal{J}$-height $\HJ(S)$ of a semigroup $S$: the chain height of `GreenJPoset S`. -/
noncomputable def jHeight (S : Type*) [Semigroup S] : ℕ∞ :=
  (Set.univ : Set (GreenJPoset S)).chainHeight (· < ·)

lemma jHeight_def (S : Type*) [Semigroup S] :
    jHeight S = (Set.univ : Set (GreenJPoset S)).chainHeight (· < ·) := rfl

/-- The height of the poset $(E(S), \le_{\mathcal{E}})$ of idempotents of $S$. -/
noncomputable def idempotentHeight (S : Type*) [Semigroup S] : ℕ∞ :=
  (Set.univ : Set (IdempotentPoset S)).chainHeight (· < ·)

lemma idempotentHeight_def (S : Type*) [Semigroup S] :
    idempotentHeight S = (Set.univ : Set (IdempotentPoset S)).chainHeight (· < ·) := rfl

/-- The maximum length of a chain of $\mathcal{R}_S$-classes intersecting a subset $B \subseteq S$.
-/
noncomputable def greenRSubsetHeight {S : Type*} [Semigroup S] (B : Set S) : ℕ∞ :=
  (GreenRPoset.mk '' B).chainHeight (· < ·)

lemma greenRSubsetHeight_def {S : Type*} [Semigroup S] (B : Set S) :
    greenRSubsetHeight B = (GreenRPoset.mk '' B).chainHeight (· < ·) := rfl

/-- The maximum length of a chain of $\mathcal{R}_S$-classes completely contained in a subset
$A \subseteq S$. -/
noncomputable def greenRContainedHeight {S : Type*} [Semigroup S] (A : Set S) : ℕ∞ :=
  {c : GreenRPoset S | ∀ x : S, GreenRPoset.mk x = c → x ∈ A}.chainHeight (· < ·)

lemma greenRContainedHeight_def {S : Type*} [Semigroup S] (A : Set S) :
    greenRContainedHeight A =
      {c : GreenRPoset S | ∀ x : S, GreenRPoset.mk x = c → x ∈ A}.chainHeight (· < ·) := rfl

section BasicHeightLemmas

variable {S : Type*} [Semigroup S]

theorem le_rHeight_iff {n : ℕ} :
    (n : ℕ∞) ≤ rHeight S ↔
      ∃ f : Fin n → S, ∀ ⦃i j : Fin n⦄, i < j → GreenRLE (f i) (f j) ∧ ¬ GreenRLE (f j) (f i) := by
  rw [rHeight_def, Set.le_chainHeight_iff_exists_strictMono_fin]
  constructor
  · rintro ⟨f, -, hf⟩
    refine ⟨fun i ↦ Quotient.out (f i), fun i j hij ↦ ?_⟩
    have hlt := hf hij
    have hi : GreenRPoset.mk (Quotient.out (f i)) = f i := Quotient.out_eq (f i)
    have hj : GreenRPoset.mk (Quotient.out (f j)) = f j := Quotient.out_eq (f j)
    rw [← GreenRPoset.lt_iff, hi, hj]
    exact hlt
  · rintro ⟨f, hf⟩
    exact ⟨fun i ↦ GreenRPoset.mk (f i), fun _ ↦ trivial,
      fun _ _ hij ↦ GreenRPoset.lt_iff.mpr (hf hij)⟩

theorem le_greenRSubsetHeight_iff {B : Set S} {n : ℕ} :
    (n : ℕ∞) ≤ greenRSubsetHeight B ↔
      ∃ f : Fin n → S, (∀ i, f i ∈ B) ∧
        ∀ ⦃i j : Fin n⦄, i < j → GreenRLE (f i) (f j) ∧ ¬ GreenRLE (f j) (f i) := by
  rw [greenRSubsetHeight_def, Set.le_chainHeight_iff_exists_strictMono_fin]
  constructor
  · rintro ⟨f, hf_mem, hf_mono⟩
    choose g hgB hgf using hf_mem
    refine ⟨g, hgB, fun i j hij ↦ ?_⟩
    rw [← GreenRPoset.lt_iff, hgf i, hgf j]
    exact hf_mono hij
  · rintro ⟨f, hfB, hf_mono⟩
    exact ⟨fun i ↦ GreenRPoset.mk (f i), fun i ↦ ⟨f i, hfB i, rfl⟩,
      fun _ _ hij ↦ GreenRPoset.lt_iff.mpr (hf_mono hij)⟩

theorem greenRSubsetHeight_le_rHeight (B : Set S) : greenRSubsetHeight B ≤ rHeight S :=
  Set.chainHeight_mono (· < ·) _ _ (Set.subset_univ _)

theorem greenRSubsetHeight_univ : greenRSubsetHeight (Set.univ : Set S) = rHeight S := by
  rw [greenRSubsetHeight_def, rHeight_def, Set.image_univ_of_surjective GreenRPoset.mk_surjective]

theorem greenRContainedHeight_le_greenRSubsetHeight (A : Set S) :
    greenRContainedHeight A ≤ greenRSubsetHeight A := by
  refine Set.chainHeight_mono (· < ·) _ _ fun c hc ↦ ?_
  induction c using GreenRPoset.inductionOn with | h a =>
  exact ⟨a, hc a rfl, rfl⟩

/-- For any right ideal $A \subseteq S$, every $\mathcal{R}_S$-class intersecting $A$ is contained
in $A$, so `greenRContainedHeight A = greenRSubsetHeight A`. -/
theorem IsRightIdealSet.greenRContainedHeight_eq_greenRSubsetHeight {A : Set S}
    (hA : IsRightIdealSet A) : greenRContainedHeight A = greenRSubsetHeight A := by
  refine le_antisymm (greenRContainedHeight_le_greenRSubsetHeight A)
    (Set.chainHeight_mono (· < ·) _ _ ?_)
  rintro c ⟨a, ha, rfl⟩ x hx
  have hxa : GreenR x a := GreenRPoset.mk_eq_mk_iff.mp hx
  exact hA.greenRClass_subset ha hxa

theorem one_le_rHeight [Nonempty S] : 1 ≤ rHeight S := by
  rw [rHeight_def, Set.one_le_chainHeight_iff]
  exact ⟨GreenRPoset.mk (Classical.arbitrary S), Set.mem_univ _⟩

theorem one_le_greenRSubsetHeight {B : Set S} (hB : B.Nonempty) : 1 ≤ greenRSubsetHeight B := by
  rw [greenRSubsetHeight_def, Set.one_le_chainHeight_iff]
  exact hB.image _

theorem rHeight_le_one_iff : rHeight S ≤ 1 ↔ ∀ a b : S, GreenRLE a b → GreenR b a := by
  constructor
  · intro h a b hab
    refine ⟨?_, hab⟩
    by_contra hba
    have h2 : ((2 : ℕ) : ℕ∞) ≤ rHeight S :=
      le_rHeight_iff.mpr ⟨fun k ↦ if k = 0 then a else b, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp only
        · exact absurd hij (by decide)
        · exact ⟨hab, hba⟩
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)⟩
    exact absurd (h2.trans h) (by decide)
  · intro h
    by_contra hlt
    push Not at hlt
    have h2 : ((2 : ℕ) : ℕ∞) ≤ rHeight S := Order.add_one_le_of_lt hlt
    obtain ⟨f, hf⟩ := le_rHeight_iff.mp h2
    have h01 := hf (show (0 : Fin 2) < 1 by decide)
    exact h01.2 (h _ _ h01.1).1

/-- A nonempty right simple semigroup has $\HR(S) = 1$. -/
theorem IsRightSimple.rHeight_eq_one [Nonempty S] (hS : IsRightSimple S) : rHeight S = 1 :=
  le_antisymm (rHeight_le_one_iff.mpr fun a b _ ↦ hS b a) one_le_rHeight

/-- A nonempty simple semigroup has $\HJ(S) = 1$. -/
theorem IsSimple.jHeight_eq_one [Nonempty S] (hS : IsSimple S) : jHeight S = 1 := by
  have h1 : 1 ≤ jHeight S := by
    rw [jHeight_def, Set.one_le_chainHeight_iff]
    exact ⟨GreenJPoset.mk (Classical.arbitrary S), Set.mem_univ _⟩
  refine le_antisymm ?_ h1
  refine (Set.chainHeight_le_encard _ _).trans_eq ?_
  have hsub : Subsingleton (GreenJPoset S) := ⟨fun x y ↦
    x.inductionOn fun a ↦ y.inductionOn fun b ↦ GreenJPoset.mk_eq_mk_iff.mpr (hS a b)⟩
  have huniv : (Set.univ : Set (GreenJPoset S)) = {GreenJPoset.mk (Classical.arbitrary S)} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨Set.mem_univ _, fun y _ ↦ hsub.elim _ _⟩
  rw [huniv, Set.encard_singleton]

/-- For any nonempty semigroup with finite $\mathcal{R}$-height, $\HR(S)$ is realized as a positive
natural number. -/
theorem exists_nat_rHeight_eq [Nonempty S] (hfin : rHeight S ≠ ⊤) :
    ∃ n : ℕ, 1 ≤ n ∧ rHeight S = n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have h1 : 1 ≤ n := by
    have := hn ▸ one_le_rHeight (S := S)
    exact_mod_cast this
  exact ⟨n, h1, hn.symm⟩

/-- Opposite semigroup duality: $\HR(S^{\mathrm{op}}) = \HL(S)$. -/
theorem rHeight_op : rHeight Sᵐᵒᵖ = lHeight S := by
  rw [rHeight_def, lHeight_def]
  have e := GreenRPoset.mulOppositeOrderIsoGreenLPoset S
  let rel : ((· < ·) : GreenRPoset Sᵐᵒᵖ → GreenRPoset Sᵐᵒᵖ → Prop) ≃r
      ((· < ·) : GreenLPoset S → GreenLPoset S → Prop) := ⟨e.toEquiv, e.lt_iff_lt⟩
  have himg : rel '' Set.univ = Set.univ := Set.image_univ_of_surjective rel.surjective
  rw [← himg]
  exact (Set.chainHeight_eq_of_relIso _ rel).symm

/-- Opposite semigroup duality: $\HL(S^{\mathrm{op}}) = \HR(S)$. -/
theorem lHeight_op : lHeight Sᵐᵒᵖ = rHeight S := by
  rw [lHeight_def, rHeight_def]
  have e := GreenLPoset.mulOppositeOrderIsoGreenRPoset S
  let rel : ((· < ·) : GreenLPoset Sᵐᵒᵖ → GreenLPoset Sᵐᵒᵖ → Prop) ≃r
      ((· < ·) : GreenRPoset S → GreenRPoset S → Prop) := ⟨e.toEquiv, e.lt_iff_lt⟩
  have himg : rel '' Set.univ = Set.univ := Set.image_univ_of_surjective rel.surjective
  rw [← himg]
  exact (Set.chainHeight_eq_of_relIso _ rel).symm

/-- Opposite semigroup invariance: $\HH(S^{\mathrm{op}}) = \HH(S)$. -/
theorem hHeight_op : hHeight Sᵐᵒᵖ = hHeight S := by
  rw [hHeight_def, hHeight_def]
  have e := GreenHPoset.mulOppositeOrderIso S
  let rel : ((· < ·) : GreenHPoset Sᵐᵒᵖ → GreenHPoset Sᵐᵒᵖ → Prop) ≃r
      ((· < ·) : GreenHPoset S → GreenHPoset S → Prop) := ⟨e.toEquiv, e.lt_iff_lt⟩
  have himg : rel '' Set.univ = Set.univ := Set.image_univ_of_surjective rel.surjective
  rw [← himg]
  exact (Set.chainHeight_eq_of_relIso _ rel).symm

/-- Opposite semigroup invariance: $\HJ(S^{\mathrm{op}}) = \HJ(S)$. -/
theorem jHeight_op : jHeight Sᵐᵒᵖ = jHeight S := by
  rw [jHeight_def, jHeight_def]
  have e := GreenJPoset.mulOppositeOrderIso S
  let rel : ((· < ·) : GreenJPoset Sᵐᵒᵖ → GreenJPoset Sᵐᵒᵖ → Prop) ≃r
      ((· < ·) : GreenJPoset S → GreenJPoset S → Prop) := ⟨e.toEquiv, e.lt_iff_lt⟩
  have himg : rel '' Set.univ = Set.univ := Set.image_univ_of_surjective rel.surjective
  rw [← himg]
  exact (Set.chainHeight_eq_of_relIso _ rel).symm

end BasicHeightLemmas

end HeightDefinitions

end Semigroup

namespace MulEquiv

section HeightInvariance

open Semigroup

variable {S T : Type*} [Semigroup S] [Semigroup T]

/-- Multiplicative equivalences preserve $\mathcal{R}$-height. -/
theorem rHeight_eq (e : S ≃* T) : rHeight S = rHeight T := by
  rw [rHeight_def, rHeight_def]
  have iso := e.greenRPosetOrderIso
  have himg : iso '' Set.univ = Set.univ := Set.image_univ_of_surjective iso.surjective
  rw [← himg]
  exact (Set.chainHeight_eq_of_relIso _ ⟨iso.toEquiv, iso.lt_iff_lt⟩).symm

/-- Multiplicative equivalences preserve $\mathcal{L}$-height. -/
theorem lHeight_eq (e : S ≃* T) : lHeight S = lHeight T := by
  rw [lHeight_def, lHeight_def]
  have iso := e.greenLPosetOrderIso
  have himg : iso '' Set.univ = Set.univ := Set.image_univ_of_surjective iso.surjective
  rw [← himg]
  exact (Set.chainHeight_eq_of_relIso _ ⟨iso.toEquiv, iso.lt_iff_lt⟩).symm

/-- Multiplicative equivalences preserve $\mathcal{H}$-height. -/
theorem hHeight_eq (e : S ≃* T) : hHeight S = hHeight T := by
  rw [hHeight_def, hHeight_def]
  have iso := e.greenHPosetOrderIso
  have himg : iso '' Set.univ = Set.univ := Set.image_univ_of_surjective iso.surjective
  rw [← himg]
  exact (Set.chainHeight_eq_of_relIso _ ⟨iso.toEquiv, iso.lt_iff_lt⟩).symm

/-- Multiplicative equivalences preserve $\mathcal{J}$-height. -/
theorem jHeight_eq (e : S ≃* T) : jHeight S = jHeight T := by
  rw [jHeight_def, jHeight_def]
  have iso := e.greenJPosetOrderIso
  have himg : iso '' Set.univ = Set.univ := Set.image_univ_of_surjective iso.surjective
  rw [← himg]
  exact (Set.chainHeight_eq_of_relIso _ ⟨iso.toEquiv, iso.lt_iff_lt⟩).symm

end HeightInvariance

end MulEquiv

namespace Semigroup

/-! ### 4. Stability, Bicyclic Monoid, and Finite Transformation Semigroups -/

section StructuralHeights

/-- On any stable semigroup $S$, every strict $\mathcal{R}$-chain projects to a strict
$\mathcal{J}$-chain, so $\HR(S) \le \HJ(S)$. -/
theorem IsStable.rHeight_le_jHeight {S : Type*} [Semigroup S] (hS : IsStable S) :
    rHeight S ≤ jHeight S := by
  rw [rHeight_def, jHeight_def]
  refine Set.chainHeight_le_of_strictMonoOn
    (GreenRPoset.lift GreenJPoset.mk fun _ _ hR ↦
      GreenJPoset.mk_eq_mk_iff.mpr ⟨hR.1.greenJLE, hR.2.greenJLE⟩)
    (fun _ _ ↦ trivial) fun x y _ _ hxy ↦ ?_
  induction x using GreenRPoset.inductionOn with | h a =>
  induction y using GreenRPoset.inductionOn with | h b =>
  simp only [GreenRPoset.lt_iff, GreenRPoset.lift_mk, GreenJPoset.lt_iff] at hxy ⊢
  refine ⟨hxy.1.greenJLE, fun hba ↦ ?_⟩
  obtain ⟨u, hu⟩ := greenRLE_iff.mp hxy.1
  cases u with
  | one =>
    have hEq := WithOne.coe_inj.mp ((mul_one (b : WithOne S)).symm.trans hu)
    exact hxy.2 (hEq ▸ GreenRLE.refl b)
  | coe s =>
    have hmul : b * s = a := WithOne.coe_inj.mp ((WithOne.coe_mul b s).trans hu)
    have hJ : GreenJ a b := ⟨hxy.1.greenJLE, hba⟩
    rw [← hmul] at hJ
    have hR := (hS (a := b) (b := s)).1 hJ
    rw [hmul] at hR
    exact hxy.2 hR.2

/-- On any stable semigroup $S$, every strict $\mathcal{L}$-chain projects to a strict
$\mathcal{J}$-chain, so $\HL(S) \le \HJ(S)$. -/
theorem IsStable.lHeight_le_jHeight {S : Type*} [Semigroup S] (hS : IsStable S) :
    lHeight S ≤ jHeight S := by
  rw [lHeight_def, jHeight_def]
  refine Set.chainHeight_le_of_strictMonoOn
    (GreenLPoset.lift GreenJPoset.mk fun _ _ hL ↦
      GreenJPoset.mk_eq_mk_iff.mpr ⟨hL.1.greenJLE, hL.2.greenJLE⟩)
    (fun _ _ ↦ trivial) fun x y _ _ hxy ↦ ?_
  induction x using GreenLPoset.inductionOn with | h a =>
  induction y using GreenLPoset.inductionOn with | h b =>
  simp only [GreenLPoset.lt_iff, GreenLPoset.lift_mk, GreenJPoset.lt_iff] at hxy ⊢
  refine ⟨hxy.1.greenJLE, fun hba ↦ ?_⟩
  obtain ⟨u, hu⟩ := greenLLE_iff.mp hxy.1
  cases u with
  | one =>
    have hEq := WithOne.coe_inj.mp ((one_mul (b : WithOne S)).symm.trans hu)
    exact hxy.2 (hEq ▸ GreenLLE.refl b)
  | coe s =>
    have hmul : s * b = a := WithOne.coe_inj.mp ((WithOne.coe_mul s b).trans hu)
    have hJ : GreenJ a b := ⟨hxy.1.greenJLE, hba⟩
    rw [← hmul] at hJ
    have hL := (hS (a := b) (b := s)).2 hJ
    rw [hmul] at hL
    exact hxy.2 hL.2

/-- The bicyclic monoid has $\mathcal{J}$-height $1$. -/
theorem BicyclicMonoid.jHeight_eq_one : jHeight BicyclicMonoid = 1 :=
  BicyclicMonoid.isSimple.jHeight_eq_one

end StructuralHeights

end Semigroup

namespace InverseSemigroup

open Semigroup

section InverseSemigroupHeights

/-- In an inverse semigroup $S$, $a \le_{\mathcal{R}} b \iff a a^* \le_{\mathcal{E}} b b^*$. -/
theorem greenRLE_iff_mul_star_le {S : Type*} [InverseSemigroup S] {a b : S} :
    GreenRLE a b ↔
      (⟨a * star a, mul_star_self_mem_idempotents a⟩ : IdempotentPoset S) ≤
        ⟨b * star b, mul_star_self_mem_idempotents b⟩ := by
  rw [IdempotentPoset.le_iff_mul_eq_left]
  constructor
  · rintro ⟨u, hu⟩
    cases u with
    | one =>
      have hab := WithOne.coe_inj.mp ((mul_one (b : WithOne S)).symm.trans hu)
      subst hab
      exact mul_star_self_mem_idempotents b
    | coe s =>
      have hbs : b * s = a := WithOne.coe_inj.mp ((WithOne.coe_mul b s).trans hu)
      have hba : (b * star b) * a = a := by
        calc (b * star b) * a = (b * star b) * (b * s) := by rw [← hbs]
          _ = (b * star b * b) * s := by simp only [mul_assoc]
          _ = b * s := by rw [mul_star_mul_self]
          _ = a := hbs
      have hcomm := comm_of_idempotent (mul_star_self_mem_idempotents a)
        (mul_star_self_mem_idempotents b)
      change (a * star a) * (b * star b) = a * star a
      rw [hcomm, ← mul_assoc, hba]
  · intro hmul
    have hcomm := comm_of_idempotent (mul_star_self_mem_idempotents a)
      (mul_star_self_mem_idempotents b)
    have hba : (b * star b) * (a * star a) = a * star a := hcomm.symm.trans hmul
    refine greenRLE_iff.mpr ⟨(star b * (a * star a * a) : S), ?_⟩
    rw [← WithOne.coe_mul, WithOne.coe_inj]
    calc b * (star b * (a * star a * a)) = ((b * star b) * (a * star a)) * a := by
          simp only [mul_assoc]
      _ = (a * star a) * a := by rw [hba]
      _ = a := mul_star_mul_self a

/-- In an inverse semigroup $S$, $a \le_{\mathcal{L}} b \iff a^* a \le_{\mathcal{E}} b^* b$. -/
theorem greenLLE_iff_star_mul_le {S : Type*} [InverseSemigroup S] {a b : S} :
    GreenLLE a b ↔
      (⟨star a * a, star_mul_self_mem_idempotents a⟩ : IdempotentPoset S) ≤
        ⟨star b * b, star_mul_self_mem_idempotents b⟩ := by
  rw [IdempotentPoset.le_iff_mul_eq_left]
  constructor
  · rintro ⟨u, hu⟩
    cases u with
    | one =>
      have hab := WithOne.coe_inj.mp ((one_mul (b : WithOne S)).symm.trans hu)
      subst hab
      exact star_mul_self_mem_idempotents b
    | coe s =>
      have hsb : s * b = a := WithOne.coe_inj.mp ((WithOne.coe_mul s b).trans hu)
      have hab : a * (star b * b) = a := by
        calc a * (star b * b) = s * (b * star b * b) := by rw [← hsb]; simp only [mul_assoc]
          _ = s * b := by rw [mul_star_mul_self]
          _ = a := hsb
      change (star a * a) * (star b * b) = star a * a
      rw [mul_assoc, hab]
  · intro hmul
    refine greenLLE_iff.mpr ⟨(a * star a * a * star b : S), ?_⟩
    rw [← WithOne.coe_mul, WithOne.coe_inj]
    calc (a * star a * a * star b) * b = a * ((star a * a) * (star b * b)) := by
          simp only [mul_assoc]
      _ = a * (star a * a) := by rw [hmul]
      _ = a := by rw [← mul_assoc, mul_star_mul_self]

/-- Order isomorphism $S / \mathcal{R} \simeq_o E(S)$ for any inverse semigroup $S$, sending
$R_a \mapsto a a^*$. -/
def greenRPosetOrderIsoIdempotentPoset (S : Type*) [InverseSemigroup S] :
    GreenRPoset S ≃o IdempotentPoset S where
  toFun := GreenRPoset.lift (fun a ↦ ⟨a * star a, mul_star_self_mem_idempotents a⟩) fun _ _ hab ↦
    IdempotentPoset.ext (greenR_iff_mul_star_eq.mp hab)
  invFun e := GreenRPoset.mk e.val
  left_inv x := x.inductionOn fun a ↦ GreenRPoset.mk_eq_mk_iff.mpr (greenR_mul_star_self a).symm
  right_inv e := IdempotentPoset.ext (by
    change e.val * star e.val = e.val
    rw [star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq])
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    simp only [Equiv.coe_fn_mk, GreenRPoset.lift_mk, GreenRPoset.le_iff]
    exact greenRLE_iff_mul_star_le.symm

/-- Order isomorphism $S / \mathcal{L} \simeq_o E(S)$ for any inverse semigroup $S$, sending
$L_a \mapsto a^* a$. -/
def greenLPosetOrderIsoIdempotentPoset (S : Type*) [InverseSemigroup S] :
    GreenLPoset S ≃o IdempotentPoset S where
  toFun := GreenLPoset.lift (fun a ↦ ⟨star a * a, star_mul_self_mem_idempotents a⟩) fun _ _ hab ↦
    IdempotentPoset.ext (greenL_iff_star_mul_eq.mp hab)
  invFun e := GreenLPoset.mk e.val
  left_inv x := x.inductionOn fun a ↦ GreenLPoset.mk_eq_mk_iff.mpr (greenL_star_mul_self a).symm
  right_inv e := IdempotentPoset.ext (by
    change star e.val * e.val = e.val
    rw [star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq])
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦ by
    simp only [Equiv.coe_fn_mk, GreenLPoset.lift_mk, GreenLPoset.le_iff]
    exact greenLLE_iff_star_mul_le.symm

/-- For every inverse semigroup $S$, $\HR(S) = H(E(S))$. -/
theorem rHeight_eq_idempotentHeight (S : Type*) [InverseSemigroup S] :
    rHeight S = idempotentHeight S := by
  rw [rHeight_def, idempotentHeight_def]
  have iso := greenRPosetOrderIsoIdempotentPoset S
  have himg : iso '' Set.univ = Set.univ := Set.image_univ_of_surjective iso.surjective
  rw [← himg]
  exact (Set.chainHeight_eq_of_relIso _ ⟨iso.toEquiv, iso.lt_iff_lt⟩).symm

/-- For every inverse semigroup $S$, $\HL(S) = H(E(S))$. -/
theorem lHeight_eq_idempotentHeight (S : Type*) [InverseSemigroup S] :
    lHeight S = idempotentHeight S := by
  rw [lHeight_def, idempotentHeight_def]
  have iso := greenLPosetOrderIsoIdempotentPoset S
  have himg : iso '' Set.univ = Set.univ := Set.image_univ_of_surjective iso.surjective
  rw [← himg]
  exact (Set.chainHeight_eq_of_relIso _ ⟨iso.toEquiv, iso.lt_iff_lt⟩).symm

/-- For every inverse semigroup $S$, $H(E(S)) \le \HH(S)$. -/
theorem idempotentHeight_le_hHeight (S : Type*) [InverseSemigroup S] :
    idempotentHeight S ≤ hHeight S := by
  rw [idempotentHeight_def, hHeight_def]
  refine Set.chainHeight_le_of_strictMonoOn (fun e : IdempotentPoset S ↦ GreenHPoset.mk e.val)
    (fun _ _ ↦ trivial) fun e f _ _ hef ↦ ?_
  have hr : GreenRLE e.val f.val := by
    rw [greenRLE_iff_mul_star_le]
    simpa only [star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq,
      star_eq_self_of_mem_idempotents f.isIdempotent, f.isIdempotent.eq] using hef.le
  have hl : GreenLLE e.val f.val := by
    rw [greenLLE_iff_star_mul_le]
    simpa only [star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq,
      star_eq_self_of_mem_idempotents f.isIdempotent, f.isIdempotent.eq] using hef.le
  refine GreenHPoset.lt_iff.mpr ⟨⟨hl, hr⟩, fun hfe ↦ hef.ne ?_⟩
  have hle : f ≤ e := by
    have hr' := greenRLE_iff_mul_star_le.mp hfe.greenRLE
    simpa only [star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq,
      star_eq_self_of_mem_idempotents f.isIdempotent, f.isIdempotent.eq] using hr'
  exact le_antisymm hef.le hle

/-- Any inverse semigroup with finite idempotent height is completely semisimple. -/
theorem idempotentHeight_ne_top_imp_isCompletelySemisimple {S : Type*} [InverseSemigroup S]
    (hfin : idempotentHeight S ≠ ⊤) : IsCompletelySemisimple S := by
  rw [isCompletelySemisimple_iff_not_exists_injective_bicyclic]
  rintro ⟨φ, hinj⟩
  apply hfin
  rw [idempotentHeight_def, Set.chainHeight_eq_top_iff]
  intro n
  let f : Fin n → IdempotentPoset S := fun i ↦
    ⟨φ (BicyclicMonoid.idem (n - 1 - i.1)), by
      change φ (BicyclicMonoid.idem _) * φ (BicyclicMonoid.idem _) = φ (BicyclicMonoid.idem _)
      rw [← map_mul, BicyclicMonoid.idem_mul_idem, max_self]⟩
  have hf_mono : StrictMono f := fun i j hij ↦ by
    have hlt_ord : OrderDual.toDual (n - 1 - i.1) < OrderDual.toDual (n - 1 - j.1) := by
      change n - 1 - j.1 < n - 1 - i.1
      omega
    have hle_bc := BicyclicMonoid.idemOrderIso.map_rel_iff.mpr hlt_ord.le
    have hle_mul : BicyclicMonoid.idem (n - 1 - i.1) * BicyclicMonoid.idem (n - 1 - j.1) =
        BicyclicMonoid.idem (n - 1 - i.1) :=
      IdempotentPoset.le_iff_mul_eq_left.mp hle_bc
    have hle : f i ≤ f j := IdempotentPoset.le_iff_mul_eq_left.mpr <| by
      change φ (BicyclicMonoid.idem (n - 1 - i.1)) * φ (BicyclicMonoid.idem (n - 1 - j.1)) =
        φ (BicyclicMonoid.idem (n - 1 - i.1))
      rw [← map_mul, hle_mul]
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    have hbc_eq := hinj (congrArg IdempotentPoset.val hEq)
    have hnat : n - 1 - i.1 = n - 1 - j.1 :=
      congrArg BicyclicMonoid.left hbc_eq
    omega
  have hn : (n : ℕ∞) ≤ (Set.univ : Set (IdempotentPoset S)).chainHeight (· < ·) :=
    Set.le_chainHeight_iff_exists_strictMono_fin.mpr ⟨f, fun _ ↦ Set.mem_univ _, hf_mono⟩
  exact Set.exists_isChain_of_le_chainHeight n hn

/-- For any completely semisimple inverse semigroup $S$, $\HH(S) \le H(E(S))$. -/
theorem IsCompletelySemisimple.hHeight_le_idempotentHeight {S : Type*} [InverseSemigroup S]
    (hCS : IsCompletelySemisimple S) :
    hHeight S ≤ idempotentHeight S := by
  rw [hHeight_def, idempotentHeight_def]
  refine Set.chainHeight_le_of_strictMonoOn
    (GreenHPoset.lift (fun a ↦ (⟨a * star a, mul_star_self_mem_idempotents a⟩ : IdempotentPoset S))
      fun _ _ hab ↦ IdempotentPoset.ext (greenR_iff_mul_star_eq.mp hab.greenR))
    (fun _ _ ↦ trivial) fun x y _ _ hxy ↦ ?_
  induction x using GreenHPoset.inductionOn with | h a =>
  induction y using GreenHPoset.inductionOn with | h b =>
  simp only [GreenHPoset.lt_iff, GreenHPoset.lift_mk] at hxy ⊢
  have hle : (⟨a * star a, mul_star_self_mem_idempotents a⟩ : IdempotentPoset S) ≤
      ⟨b * star b, mul_star_self_mem_idempotents b⟩ :=
    greenRLE_iff_mul_star_le.mp hxy.1.greenRLE
  refine lt_of_le_of_ne hle fun hEq ↦ hxy.2 ?_
  have hr_eq : a * star a = b * star b := congrArg IdempotentPoset.val hEq
  have hR : GreenR a b := greenR_iff_mul_star_eq.mpr hr_eq
  have hD_ab : GreenD (star a * a) (star b * b) :=
    (greenL_star_mul_self a).symm.greenD.trans (hR.greenD.trans (greenL_star_mul_self b).greenD)
  have hl_le := greenLLE_iff_star_mul_le.mp hxy.1.greenLLE
  have hl_mul : (star a * a) * (star b * b) = star a * a :=
    IdempotentPoset.le_iff_mul_eq_left.mp hl_le
  have hl_mul' : (star b * b) * (star a * a) = star a * a :=
    (comm_of_idempotent (star_mul_self_mem_idempotents b)
      (star_mul_self_mem_idempotents a)).trans hl_mul
  have hl_eq := hCS.2 (star_mul_self_mem_idempotents a) (star_mul_self_mem_idempotents b)
    hD_ab hl_mul hl_mul'
  have hL : GreenL a b := greenL_iff_star_mul_eq.mpr hl_eq
  exact ⟨hL.2, hR.2⟩

/-- For every inverse semigroup $S$, $\HH(S) = H(E(S))$. -/
theorem hHeight_eq_idempotentHeight (S : Type*) [InverseSemigroup S] :
    hHeight S = idempotentHeight S := by
  by_cases htop : idempotentHeight S = ⊤
  · exact le_antisymm (le_top.trans_eq htop.symm) (htop ▸ idempotentHeight_le_hHeight S)
  · exact le_antisymm
      (IsCompletelySemisimple.hHeight_le_idempotentHeight
        (idempotentHeight_ne_top_imp_isCompletelySemisimple htop))
      (idempotentHeight_le_hHeight S)

/-- For every inverse semigroup $S$, $\HR(S) = \HL(S) = \HH(S) = H(E(S))$. -/
theorem rHeight_eq_lHeight_eq_hHeight (S : Type*) [InverseSemigroup S] :
    rHeight S = idempotentHeight S ∧
      lHeight S = idempotentHeight S ∧
      hHeight S = idempotentHeight S :=
  ⟨rHeight_eq_idempotentHeight S, lHeight_eq_idempotentHeight S, hHeight_eq_idempotentHeight S⟩

end InverseSemigroupHeights

end InverseSemigroup

namespace Semigroup

section BicyclicAndTransformationHeights

/-- The bicyclic monoid has $\mathcal{R}$-height $\infty$. -/
theorem BicyclicMonoid.rHeight_eq_top : rHeight BicyclicMonoid = ⊤ := by
  rw [InverseSemigroup.rHeight_eq_idempotentHeight, idempotentHeight_def,
    Set.chainHeight_eq_top_iff]
  intro n
  have hn : (n : ℕ∞) ≤ (Set.univ : Set (IdempotentPoset BicyclicMonoid)).chainHeight (· < ·) := by
    refine Set.le_chainHeight_iff_exists_strictMono_fin.mpr
      ⟨fun i ↦ BicyclicMonoid.idemOrderIso (OrderDual.toDual (n - 1 - i.1)), fun _ ↦ trivial,
        fun i j hij ↦ BicyclicMonoid.idemOrderIso.strictMono ?_⟩
    change n - 1 - j.1 < n - 1 - i.1
    omega
  exact Set.exists_isChain_of_le_chainHeight n hn

/-- The bicyclic monoid has $\mathcal{L}$-height $\infty$. -/
theorem BicyclicMonoid.lHeight_eq_top : lHeight BicyclicMonoid = ⊤ := by
  rw [InverseSemigroup.lHeight_eq_idempotentHeight,
    ← InverseSemigroup.rHeight_eq_idempotentHeight, BicyclicMonoid.rHeight_eq_top]

/-- The bicyclic monoid has $\mathcal{H}$-height $\infty$. -/
theorem BicyclicMonoid.hHeight_eq_top : hHeight BicyclicMonoid = ⊤ := by
  rw [InverseSemigroup.hHeight_eq_idempotentHeight,
    ← InverseSemigroup.rHeight_eq_idempotentHeight, BicyclicMonoid.rHeight_eq_top]

private lemma eq_of_setoid_le_of_quotient_card_eq {X : Type*} [Finite X] {p q : Setoid X}
    (hqp : q ≤ p) (hcard : Nat.card (Quotient p) = Nat.card (Quotient q)) : p = q := by
  classical
  let f : Quotient q → Quotient p := Quotient.lift (Quotient.mk p) fun x y h ↦
    Quotient.sound (hqp h)
  have hsurj : Function.Surjective f := fun c ↦
    Quotient.inductionOn c fun x ↦ ⟨Quotient.mk q x, rfl⟩
  have hbij : Function.Bijective f :=
    (Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard.symm⟩
  ext x y
  refine ⟨fun h ↦ ?_, fun h ↦ hqp h⟩
  have heq : f (Quotient.mk q x) = f (Quotient.mk q y) := Quotient.sound h
  exact Quotient.exact (hbij.1 heq)

private lemma natCard_range_lt_of_greenJLT {X : Type*} [Finite X] {α β : Function.End X}
    (hJ : GreenJLE (MulOpposite.op α) (MulOpposite.op β) ∧
      ¬ GreenJLE (MulOpposite.op β) (MulOpposite.op α)) :
    Nat.card ↑(Set.range α) < Nat.card ↑(Set.range β) := by
  have hle_card : Cardinal.mk ↑(Set.range α) ≤ Cardinal.mk ↑(Set.range β) :=
    endOp_greenJLE_iff_card_range_le.mp hJ.1
  have hne_card : Cardinal.mk ↑(Set.range α) ≠ Cardinal.mk ↑(Set.range β) := fun hEq ↦
    hJ.2 (endOp_greenJLE_iff_card_range_le.mpr hEq.symm.le)
  have hlt_card : Cardinal.mk ↑(Set.range α) < Cardinal.mk ↑(Set.range β) :=
    lt_of_le_of_ne hle_card hne_card
  rw [← Nat.cast_card (α := ↑(Set.range α)), ← Nat.cast_card (α := ↑(Set.range β)),
    Nat.cast_lt] at hlt_card
  exact hlt_card

private lemma endOp_strictR_imp_strictJ {X : Type*} [Finite X] {α β : Function.End X}
    (h : GreenRLE (MulOpposite.op α) (MulOpposite.op β) ∧
      ¬ GreenRLE (MulOpposite.op β) (MulOpposite.op α)) :
    GreenJLE (MulOpposite.op α) (MulOpposite.op β) ∧
      ¬ GreenJLE (MulOpposite.op β) (MulOpposite.op α) := by
  refine ⟨h.1.greenJLE, fun hba ↦ h.2 ?_⟩
  have hJ : GreenJ (MulOpposite.op α) (MulOpposite.op β) := ⟨h.1.greenJLE, hba⟩
  obtain ⟨e_range⟩ := Cardinal.eq.mp (endOp_greenJ_iff_card_range_eq.mp hJ)
  have hcard_q : Nat.card (Quotient (Setoid.ker α)) = Nat.card (Quotient (Setoid.ker β)) := by
    have eα := Setoid.quotientKerEquivRange α
    have eβ := Setoid.quotientKerEquivRange β
    rw [Nat.card_congr eα, Nat.card_congr eβ]
    exact Nat.card_congr e_range
  have hker_le : Setoid.ker β ≤ Setoid.ker α := endOp_greenRLE_iff_ker_le.mp h.1
  have hker_eq := eq_of_setoid_le_of_quotient_card_eq hker_le hcard_q
  exact endOp_greenRLE_iff_ker_le.mpr hker_eq.le

private lemma endOp_strictL_imp_strictJ {X : Type*} [Finite X] {α β : Function.End X}
    (h : GreenLLE (MulOpposite.op α) (MulOpposite.op β) ∧
      ¬ GreenLLE (MulOpposite.op β) (MulOpposite.op α)) :
    GreenJLE (MulOpposite.op α) (MulOpposite.op β) ∧
      ¬ GreenJLE (MulOpposite.op β) (MulOpposite.op α) := by
  refine ⟨h.1.greenJLE, fun hba ↦ h.2 ?_⟩
  have hJ : GreenJ (MulOpposite.op α) (MulOpposite.op β) := ⟨h.1.greenJLE, hba⟩
  obtain ⟨e_range⟩ := Cardinal.eq.mp (endOp_greenJ_iff_card_range_eq.mp hJ)
  have hsub : Set.range α ⊆ Set.range β := endOp_greenLLE_iff_range_subset.mp h.1
  have hbij : Function.Bijective (Set.inclusion hsub) :=
    (Set.inclusion_injective hsub).bijective_of_nat_card_le (Nat.card_congr e_range).ge
  have hEq : Set.range α = Set.range β := Set.Subset.antisymm hsub fun y hy ↦ by
    obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
    have hxy : x.1 = y := congrArg Subtype.val hx
    exact hxy ▸ x.2
  exact endOp_greenLLE_iff_range_subset.mpr hEq.symm.subset

private lemma endOp_strictH_imp_strictJ {X : Type*} [Finite X] {α β : Function.End X}
    (h : GreenHLE (MulOpposite.op α) (MulOpposite.op β) ∧
      ¬ GreenHLE (MulOpposite.op β) (MulOpposite.op α)) :
    GreenJLE (MulOpposite.op α) (MulOpposite.op β) ∧
      ¬ GreenJLE (MulOpposite.op β) (MulOpposite.op α) := by
  refine ⟨h.1.greenJLE, fun hba ↦ h.2 ?_⟩
  have hJ : GreenJ (MulOpposite.op α) (MulOpposite.op β) := ⟨h.1.greenJLE, hba⟩
  have hR_le : GreenRLE (MulOpposite.op α) (MulOpposite.op β) := h.1.greenRLE
  have hL_le : GreenLLE (MulOpposite.op α) (MulOpposite.op β) := h.1.greenLLE
  have hR_ge : GreenRLE (MulOpposite.op β) (MulOpposite.op α) := by
    by_contra hnot
    exact (endOp_strictR_imp_strictJ ⟨hR_le, hnot⟩).2 hJ.2
  have hL_ge : GreenLLE (MulOpposite.op β) (MulOpposite.op α) := by
    by_contra hnot
    exact (endOp_strictL_imp_strictJ ⟨hL_le, hnot⟩).2 hJ.2
  exact ⟨hL_ge, hR_ge⟩

private lemma endOp_jHeight_le_card (X : Type*) [Fintype X] [Nonempty X] :
    jHeight (EndRight X) ≤ Fintype.card X := by
  refine ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_
  rw [jHeight_def, Set.le_chainHeight_iff_exists_strictMono_fin] at hm
  obtain ⟨f, -, hf⟩ := hm
  let g : Fin m → ℕ := fun i ↦ Nat.card ↑(Set.range (Quotient.out (f i)).unop)
  have hg_mono : StrictMono g := fun i j hij ↦ by
    have hlt := hf hij
    have hi : GreenJPoset.mk (Quotient.out (f i)) = f i := Quotient.out_eq (f i)
    have hj : GreenJPoset.mk (Quotient.out (f j)) = f j := Quotient.out_eq (f j)
    rw [← hi, ← hj, GreenJPoset.lt_iff] at hlt
    exact natCard_range_lt_of_greenJLT (by simpa only [MulOpposite.op_unop] using hlt)
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    have h1 : 1 ≤ g ⟨0, hm_pos⟩ := by
      have : Nonempty ↑(Set.range (Quotient.out (f ⟨0, hm_pos⟩)).unop) :=
        ⟨⟨_, Classical.arbitrary X, rfl⟩⟩
      exact Nat.card_pos
    have hlast : g last ≤ Fintype.card X := by
      calc g last ≤ Nat.card X := Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = Fintype.card X := Nat.card_eq_fintype_card
    have hgap : ∀ i : Fin m, g ⟨0, hm_pos⟩ + i.1 ≤ g i := fun i ↦ by
      rcases i with ⟨k, hk⟩
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < m := Nat.lt_of_succ_lt hk
        have hlt := hg_mono (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
        have ih' := ih hk'
        dsimp only at ih' ⊢
        omega
    have hbound := hgap last
    change g ⟨0, hm_pos⟩ + (m - 1) ≤ g last at hbound
    exact_mod_cast (by omega : m ≤ Fintype.card X)

private lemma endOp_card_le_hHeight (X : Type*) [Fintype X] :
    (Fintype.card X : ℕ∞) ≤ hHeight (EndRight X) := by
  classical
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let n := Fintype.card X
  let clamp : Fin n → Function.End X := fun k x ↦
    e.symm ⟨min (e x).1 k.1, lt_of_le_of_lt (min_le_right _ _) k.2⟩
  have hmono : StrictMono fun k : Fin n ↦ GreenHPoset.mk (MulOpposite.op (clamp k)) := by
    intro k₁ k₂ hk
    have hr1 : Set.range (clamp k₁) ⊆ Set.range (clamp k₂) := by
      rintro y ⟨x, rfl⟩
      by_cases hx : (e x).1 ≤ k₁.1
      · refine ⟨x, ?_⟩
        dsimp only [clamp]
        congr 1; apply Fin.ext; dsimp only; omega
      · refine ⟨e.symm ⟨k₁.1, k₁.2⟩, ?_⟩
        dsimp only [clamp]
        congr 1; apply Fin.ext; simp only [Equiv.apply_symm_apply]; omega
    have hr2 : Setoid.ker (clamp k₂) ≤ Setoid.ker (clamp k₁) := fun x y hxy ↦ by
      change clamp k₁ x = clamp k₁ y
      change clamp k₂ x = clamp k₂ y at hxy
      have hmin := congrArg (fun z ↦ (e z).1) hxy
      dsimp only [clamp] at hmin
      simp only [Equiv.apply_symm_apply] at hmin
      dsimp only [clamp]
      congr 1; apply Fin.ext; dsimp only; omega
    have hnotR : ¬ Setoid.ker (clamp k₁) ≤ Setoid.ker (clamp k₂) := fun h ↦ by
      have h1 : clamp k₁ (e.symm k₁) = clamp k₁ (e.symm k₂) := by
        dsimp only [clamp]
        congr 1; apply Fin.ext; simp only [Equiv.apply_symm_apply]; omega
      have h2 : clamp k₂ (e.symm k₁) = clamp k₂ (e.symm k₂) := h h1
      have hval := congrArg (fun z ↦ (e z).1) h2
      dsimp only [clamp] at hval
      simp only [Equiv.apply_symm_apply] at hval
      omega
    rw [GreenHPoset.lt_iff]
    refine ⟨⟨endOp_greenLLE_iff_range_subset.mpr hr1, endOp_greenRLE_iff_ker_le.mpr hr2⟩,
      fun hle ↦ hnotR (endOp_greenRLE_iff_ker_le.mp hle.greenRLE)⟩
  rw [hHeight_def, Set.le_chainHeight_iff_exists_strictMono_fin]
  exact ⟨fun k ↦ GreenHPoset.mk (MulOpposite.op (clamp k)), fun _ ↦ trivial, hmono⟩

/-- For any finite nonempty type `X`, the full transformation monoid `EndRight X` satisfies
$\HR = \HL = \HH = \HJ = |X|$. -/
theorem endOp_heights_eq_card (X : Type*) [Fintype X] [Nonempty X] :
    rHeight (EndRight X) = Fintype.card X ∧
      lHeight (EndRight X) = Fintype.card X ∧
      hHeight (EndRight X) = Fintype.card X ∧
      jHeight (EndRight X) = Fintype.card X := by
  have hfin : Finite (EndRight X) :=
    Finite.of_equiv (X → X) ⟨MulOpposite.op, MulOpposite.unop, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hStable : IsStable (EndRight X) := @isStable_of_finite (EndRight X) _ hfin
  have hrj : rHeight (EndRight X) ≤ jHeight (EndRight X) := hStable.rHeight_le_jHeight
  have hlj : lHeight (EndRight X) ≤ jHeight (EndRight X) := hStable.lHeight_le_jHeight
  have hhj : hHeight (EndRight X) ≤ jHeight (EndRight X) := by
    rw [hHeight_def, jHeight_def]
    refine Set.chainHeight_le_of_strictMonoOn
      (GreenHPoset.lift GreenJPoset.mk fun _ _ hH ↦
        GreenJPoset.mk_eq_mk_iff.mpr ⟨hH.1.1.greenJLE, hH.1.2.greenJLE⟩)
      (fun _ _ ↦ trivial) fun x y _ _ hxy ↦ ?_
    induction x using GreenHPoset.inductionOn with | h a =>
    induction y using GreenHPoset.inductionOn with | h b =>
    simp only [GreenHPoset.lt_iff, GreenHPoset.lift_mk, GreenJPoset.lt_iff] at hxy ⊢
    rw [← MulOpposite.op_unop a, ← MulOpposite.op_unop b] at hxy ⊢
    exact endOp_strictH_imp_strictJ hxy
  have hhr : hHeight (EndRight X) ≤ rHeight (EndRight X) := by
    rw [hHeight_def, rHeight_def]
    refine Set.chainHeight_le_of_strictMonoOn
      (GreenHPoset.lift GreenRPoset.mk fun _ _ hH ↦ GreenRPoset.mk_eq_mk_iff.mpr hH.2)
      (fun _ _ ↦ trivial) fun x y _ _ hxy ↦ ?_
    induction x using GreenHPoset.inductionOn with | h a =>
    induction y using GreenHPoset.inductionOn with | h b =>
    simp only [GreenHPoset.lt_iff, GreenHPoset.lift_mk, GreenRPoset.lt_iff] at hxy ⊢
    rw [← MulOpposite.op_unop a, ← MulOpposite.op_unop b] at hxy ⊢
    refine ⟨hxy.1.greenRLE, fun hba ↦ ?_⟩
    have hJ : GreenJ (MulOpposite.op a.unop) (MulOpposite.op b.unop) :=
      (show GreenR (MulOpposite.op a.unop) (MulOpposite.op b.unop) from
        ⟨hxy.1.greenRLE, hba⟩).greenD.greenJ
    exact (endOp_strictH_imp_strictJ hxy).2 hJ.2
  have hhl : hHeight (EndRight X) ≤ lHeight (EndRight X) := by
    rw [hHeight_def, lHeight_def]
    refine Set.chainHeight_le_of_strictMonoOn
      (GreenHPoset.lift GreenLPoset.mk fun _ _ hH ↦ GreenLPoset.mk_eq_mk_iff.mpr hH.1)
      (fun _ _ ↦ trivial) fun x y _ _ hxy ↦ ?_
    induction x using GreenHPoset.inductionOn with | h a =>
    induction y using GreenHPoset.inductionOn with | h b =>
    simp only [GreenHPoset.lt_iff, GreenHPoset.lift_mk, GreenLPoset.lt_iff] at hxy ⊢
    rw [← MulOpposite.op_unop a, ← MulOpposite.op_unop b] at hxy ⊢
    refine ⟨hxy.1.greenLLE, fun hba ↦ ?_⟩
    have hJ : GreenJ (MulOpposite.op a.unop) (MulOpposite.op b.unop) :=
      (show GreenL (MulOpposite.op a.unop) (MulOpposite.op b.unop) from
        ⟨hxy.1.greenLLE, hba⟩).greenD.greenJ
    exact (endOp_strictH_imp_strictJ hxy).2 hJ.2
  have hj_le := endOp_jHeight_le_card X
  have hc_le := endOp_card_le_hHeight X
  refine ⟨le_antisymm (hrj.trans hj_le) (hc_le.trans hhr),
    le_antisymm (hlj.trans hj_le) (hc_le.trans hhl),
    le_antisymm (hhj.trans hj_le) hc_le,
    le_antisymm hj_le (hc_le.trans hhj)⟩

/-- For finite nonempty `X`, `EndRight X` has $\mathcal{R}$-height $|X|$. -/
theorem endOp_rHeight_eq_card (X : Type*) [Fintype X] [Nonempty X] :
    rHeight (EndRight X) = Fintype.card X := (endOp_heights_eq_card X).1

/-- For finite nonempty `X`, `EndRight X` has $\mathcal{L}$-height $|X|$. -/
theorem endOp_lHeight_eq_card (X : Type*) [Fintype X] [Nonempty X] :
    lHeight (EndRight X) = Fintype.card X := (endOp_heights_eq_card X).2.1

/-- For finite nonempty `X`, `EndRight X` has $\mathcal{H}$-height $|X|$. -/
theorem endOp_hHeight_eq_card (X : Type*) [Fintype X] [Nonempty X] :
    hHeight (EndRight X) = Fintype.card X := (endOp_heights_eq_card X).2.2.1

/-- For finite nonempty `X`, `EndRight X` has $\mathcal{J}$-height $|X|$. -/
theorem endOp_jHeight_eq_card (X : Type*) [Fintype X] [Nonempty X] :
    jHeight (EndRight X) = Fintype.card X := (endOp_heights_eq_card X).2.2.2

end BicyclicAndTransformationHeights

/-! ### 5. Presentations of Semigroups with Zero -/

namespace SemigroupWithZeroPresentation

/-- Congruence on `WithZero (FreeSemigroup X)` generated by a set of relations `R`. -/
def con {X : Type*} (R : Set (WithZero (FreeSemigroup X) × WithZero (FreeSemigroup X))) :
    Con (WithZero (FreeSemigroup X)) :=
  conGen fun u v ↦ (u, v) ∈ R

lemma con_def {X : Type*} (R : Set (WithZero (FreeSemigroup X) × WithZero (FreeSemigroup X))) :
    con R = conGen (fun u v ↦ (u, v) ∈ R) := rfl

lemma con_of_mem {X : Type*} {R : Set (WithZero (FreeSemigroup X) × WithZero (FreeSemigroup X))}
    {u v : WithZero (FreeSemigroup X)} (h : (u, v) ∈ R) : con R u v := ConGen.Rel.of u v h

/-- Evaluation homomorphism `WithZero (FreeSemigroup X) →ₙ* T` into any `SemigroupWithZero T`. -/
def eval {X T : Type*} [SemigroupWithZero T] (f : X → T) : WithZero (FreeSemigroup X) →ₙ* T where
  toFun
    | 0 => 0
    | (w : FreeSemigroup X) => FreeSemigroup.lift f w
  map_mul' u v := by
    cases u with
    | zero => change (0 : T) = 0 * _; rw [zero_mul]
    | coe w₁ =>
      cases v with
      | zero => change (0 : T) = _ * 0; rw [mul_zero]
      | coe w₂ =>
        change FreeSemigroup.lift f (w₁ * w₂) = FreeSemigroup.lift f w₁ * FreeSemigroup.lift f w₂
        exact map_mul (FreeSemigroup.lift f) w₁ w₂

@[simp, grind =] lemma eval_zero {X T : Type*} [SemigroupWithZero T] (f : X → T) :
    eval f 0 = 0 := rfl

@[simp, grind =] lemma eval_coe {X T : Type*} [SemigroupWithZero T] (f : X → T)
    (w : FreeSemigroup X) : eval f (w : WithZero (FreeSemigroup X)) = FreeSemigroup.lift f w := rfl

@[simp, grind =] lemma eval_of {X T : Type*} [SemigroupWithZero T] (f : X → T) (x : X) :
    eval f ((FreeSemigroup.of x : FreeSemigroup X) : WithZero (FreeSemigroup X)) = f x := rfl

end SemigroupWithZeroPresentation

/-- Semigroup with zero presented by generators `X` and relations `R` on
`WithZero (FreeSemigroup X)`. -/
def PresentedSemigroupWithZero {X : Type*}
    (R : Set (WithZero (FreeSemigroup X) × WithZero (FreeSemigroup X))) : Type _ :=
  (SemigroupWithZeroPresentation.con R).Quotient

namespace PresentedSemigroupWithZero

section BasicAPI

variable {X : Type*} {R : Set (WithZero (FreeSemigroup X) × WithZero (FreeSemigroup X))}

lemma def_eq :
    PresentedSemigroupWithZero R = (SemigroupWithZeroPresentation.con R).Quotient := rfl

/-- Semigroup structure on `PresentedSemigroupWithZero R`. -/
instance instSemigroup : Semigroup (PresentedSemigroupWithZero R) :=
  inferInstanceAs <| Semigroup (SemigroupWithZeroPresentation.con R).Quotient

/-- Canonical quotient map `WithZero (FreeSemigroup X) →ₙ* PresentedSemigroupWithZero R`. -/
def mk (R : Set (WithZero (FreeSemigroup X) × WithZero (FreeSemigroup X))) :
    WithZero (FreeSemigroup X) →ₙ* PresentedSemigroupWithZero R :=
  (SemigroupWithZeroPresentation.con R).mkMulHom

lemma mk_def : mk R = (SemigroupWithZeroPresentation.con R).mkMulHom := rfl

/-- Generator embedding `X → PresentedSemigroupWithZero R`. -/
def of (R : Set (WithZero (FreeSemigroup X) × WithZero (FreeSemigroup X))) (x : X) :
    PresentedSemigroupWithZero R :=
  mk R (FreeSemigroup.of x : FreeSemigroup X)

lemma of_def (x : X) : of R x = mk R (FreeSemigroup.of x : FreeSemigroup X) := rfl

/-- Absorbing zero element of `PresentedSemigroupWithZero R`. -/
instance instZero : Zero (PresentedSemigroupWithZero R) := ⟨mk R 0⟩

/-- `SemigroupWithZero` structure on `PresentedSemigroupWithZero R`. -/
instance instSemigroupWithZero : SemigroupWithZero (PresentedSemigroupWithZero R) where
  mul := (· * ·)
  mul_assoc := mul_assoc
  zero := 0
  zero_mul q := Quotient.inductionOn' q fun w ↦ by
    change mk R 0 * mk R w = mk R 0
    rw [← map_mul, zero_mul]
  mul_zero q := Quotient.inductionOn' q fun w ↦ by
    change mk R w * mk R 0 = mk R 0
    rw [← map_mul, mul_zero]

@[simp] theorem mk_zero : mk R 0 = 0 := rfl

@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : PresentedSemigroupWithZero R → Prop}
    (q : PresentedSemigroupWithZero R) (h : ∀ w : WithZero (FreeSemigroup X), C (mk R w)) :
    C q := Quotient.ind h q

theorem mk_eq_mk_iff {u v : WithZero (FreeSemigroup X)} :
    mk R u = mk R v ↔ SemigroupWithZeroPresentation.con R u v := Quotient.eq

theorem mk_eq_mk_of_mem {u v : WithZero (FreeSemigroup X)} (h : (u, v) ∈ R) :
    mk R u = mk R v :=
  mk_eq_mk_iff.mpr (SemigroupWithZeroPresentation.con_of_mem h)

@[ext] theorem ext {T : Type*} [SemigroupWithZero T] {φ ψ : PresentedSemigroupWithZero R →ₙ* T}
    (h0 : φ 0 = ψ 0) (h : ∀ x : X, φ (of R x) = ψ (of R x)) : φ = ψ := by
  ext q
  induction q using PresentedSemigroupWithZero.inductionOn with | h w =>
  cases w with
  | zero => exact h0
  | coe w =>
    induction w using FreeSemigroup.recOnMul with
    | ih1 x => exact h x
    | ih2 x y hx hy =>
      rw [WithZero.coe_mul, map_mul (mk R), map_mul φ, map_mul ψ, hx, hy]

/-- Universal property lifting `f : X → T` (respecting `R`) to
`PresentedSemigroupWithZero R →ₙ* T`. -/
def lift {T : Type*} [SemigroupWithZero T] (f : X → T)
    (hf : ∀ u v, (u, v) ∈ R →
      SemigroupWithZeroPresentation.eval f u = SemigroupWithZeroPresentation.eval f v) :
    PresentedSemigroupWithZero R →ₙ* T where
  toFun q := Con.liftOn q (SemigroupWithZeroPresentation.eval f) fun _ _ hab ↦
    (Con.conGen_le (c := Con.ker (SemigroupWithZeroPresentation.eval f))).mpr
      (fun u v huv ↦ hf u v huv) hab
  map_mul' q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun w₁ w₂ ↦ by
    change SemigroupWithZeroPresentation.eval f (w₁ * w₂) =
      SemigroupWithZeroPresentation.eval f w₁ * SemigroupWithZeroPresentation.eval f w₂
    exact map_mul (SemigroupWithZeroPresentation.eval f) w₁ w₂

@[simp, grind =] lemma lift_zero {T : Type*} [SemigroupWithZero T] (f : X → T)
    (hf : ∀ u v, (u, v) ∈ R →
      SemigroupWithZeroPresentation.eval f u = SemigroupWithZeroPresentation.eval f v) :
    lift f hf 0 = 0 := rfl

@[simp, grind =] lemma lift_mk {T : Type*} [SemigroupWithZero T] (f : X → T)
    (hf : ∀ u v, (u, v) ∈ R →
      SemigroupWithZeroPresentation.eval f u = SemigroupWithZeroPresentation.eval f v)
    (w : WithZero (FreeSemigroup X)) :
    lift f hf (mk R w) = SemigroupWithZeroPresentation.eval f w := rfl

@[simp, grind =] lemma lift_of {T : Type*} [SemigroupWithZero T] (f : X → T)
    (hf : ∀ u v, (u, v) ∈ R →
      SemigroupWithZeroPresentation.eval f u = SemigroupWithZeroPresentation.eval f v) (x : X) :
    lift f hf (of R x) = f x := rfl

/-- Surjection-with-kernel presentation criterion inducing
`PresentedSemigroupWithZero R ≃* T`. -/
noncomputable def mulEquivOfKer {T : Type*} [SemigroupWithZero T] (f : X → T)
    (hf : ∀ u v, (u, v) ∈ R →
      SemigroupWithZeroPresentation.eval f u = SemigroupWithZeroPresentation.eval f v)
    (hsurj : Function.Surjective (SemigroupWithZeroPresentation.eval f))
    (hker : ∀ u v, SemigroupWithZeroPresentation.eval f u =
      SemigroupWithZeroPresentation.eval f v → SemigroupWithZeroPresentation.con R u v) :
    PresentedSemigroupWithZero R ≃* T :=
  MulEquiv.ofBijective (lift f hf)
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using PresentedSemigroupWithZero.inductionOn with | h u =>
      induction q₂ using PresentedSemigroupWithZero.inductionOn with | h v =>
      exact mk_eq_mk_iff.mpr (hker u v h),
     fun t ↦ let ⟨w, hw⟩ := hsurj t; ⟨mk R w, hw⟩⟩

@[simp, grind =] lemma mulEquivOfKer_apply_of {T : Type*} [SemigroupWithZero T] (f : X → T)
    (hf : ∀ u v, (u, v) ∈ R →
      SemigroupWithZeroPresentation.eval f u = SemigroupWithZeroPresentation.eval f v)
    (hsurj : Function.Surjective (SemigroupWithZeroPresentation.eval f))
    (hker : ∀ u v, SemigroupWithZeroPresentation.eval f u =
      SemigroupWithZeroPresentation.eval f v → SemigroupWithZeroPresentation.con R u v)
    (x : X) : mulEquivOfKer f hf hsurj hker (of R x) = f x := rfl

end BasicAPI

end PresentedSemigroupWithZero

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` witness: in the $2$-element null semigroup `FinMonogenic 2 1`,
`0` (the idempotent) is strictly below the generator in `GreenRPoset`, giving $\HR = 2$. -/
theorem witness_finMonogenic_two_one_rHeight :
    Nontrivial (FinMonogenic 2 1) ∧ rHeight (FinMonogenic 2 1) = 2 := by
  refine ⟨nontrivial_finMonogenic_two_one, le_antisymm ?_ ?_⟩
  · rw [rHeight_def]
    refine (Set.chainHeight_le_encard _ _).trans ?_
    rw [← Set.image_univ_of_surjective (GreenRPoset.mk_surjective (S := FinMonogenic 2 1))]
    refine (Set.encard_image_le _ _).trans_eq ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, card_finMonogenic]
    norm_num
  · let z : FinMonogenic 2 1 := ⟨⟨1, by decide⟩⟩
    have hz_lt : GreenRLE z FinMonogenic.gen ∧ ¬ GreenRLE FinMonogenic.gen z := by
      refine ⟨greenRLE_iff.mpr ⟨(FinMonogenic.gen : FinMonogenic 2 1), ?_⟩, fun h ↦ ?_⟩
      · rw [← WithOne.coe_mul, WithOne.coe_inj]
        refine FinMonogenic.ext (Fin.ext ?_)
        rw [FinMonogenic.val_mul, FinMonogenic.val_gen, finMonogenicClamp_def]
        decide
      · obtain ⟨u, hu⟩ := greenRLE_iff.mp h
        cases u with
        | one =>
          have hEq := congrArg (fun a : FinMonogenic 2 1 ↦ a.val.1)
            (WithOne.coe_inj.mp ((mul_one (z : WithOne (FinMonogenic 2 1))).symm.trans hu))
          change z.val.1 = FinMonogenic.gen.val.1 at hEq
          rw [FinMonogenic.val_gen] at hEq
          exact absurd hEq (by decide)
        | coe s =>
          have hEq := congrArg (fun a : FinMonogenic 2 1 ↦ a.val.1)
            (WithOne.coe_inj.mp ((WithOne.coe_mul z s).trans hu))
          change (z * s).val.1 = FinMonogenic.gen.val.1 at hEq
          rw [FinMonogenic.val_mul, FinMonogenic.val_gen, finMonogenicClamp_def] at hEq
          change (if 1 + s.val.1 + 1 < ((2 : ℕ+) : ℕ) - 1 then 1 + s.val.1 + 1 else
            (((2 : ℕ+) : ℕ) - 1) + (1 + s.val.1 + 1 - (((2 : ℕ+) : ℕ) - 1)) % ((1 : ℕ+) : ℕ)) =
              0 at hEq
          norm_num at hEq
    refine le_rHeight_iff.mpr ⟨fun k ↦ if k = 0 then z else FinMonogenic.gen, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact absurd hij (by decide)
    · exact hz_lt
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

end NontrivialWitnesses

end Semigroup
