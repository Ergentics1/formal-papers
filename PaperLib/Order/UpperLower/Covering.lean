module

public import Mathlib.Order.JordanHolder
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear

/-!
# Covering Relations, Maximal Chains, and Composition Series of Lower Sets

This module develops covering relations and finite-length composition series in the distributive
lattice `LowerSet P` of lower sets of a partially ordered set `P`:

1. **Erasing a maximal element (`LowerSet.eraseMax`)**: for any partially ordered set `P`, lower set
   `I : LowerSet P`, and maximal element `t` of `I`, the difference `(I : Set P) \ {t}` forms a
   lower set `LowerSet.eraseMax I ht` satisfying the principal-ideal join and meet identities
   (`LowerSet.eraseMax_sup_Iic`, `LowerSet.eraseMax_inf_Iic`) and the unconditional covering
   relation `LowerSet.eraseMax_covBy`. Under `[WellFoundedGT P]` (and in particular `[Finite P]`),
   covering relations in `LowerSet P` are characterized precisely as deleting a maximal element
   (`LowerSet.covBy_iff_of_wellFoundedGT`, `LowerSet.covBy_iff`).
2. **Prefix chains and composition series of `LowerSet P`**: every linear extension
   `e : Fin (Fintype.card P) ≃ P` (`PaperLib.Order.UpperLower.exists_linearExtension`) of a finite
   poset `P` induces a strict covering chain `LowerSet.prefixChain` from `⊥` to `⊤` whose `k`-th
   step adjoins the maximal element `e k` (`LowerSet.maximal_apply_mem_prefixChain_succ`,
   `LowerSet.prefixChain_castSucc_eq_eraseMax`, `LowerSet.prefixChain_covBy`), packaged both as
   an existential maximal chain (`LowerSet.exists_maximalChain`) and as a
   `CompositionSeries (LowerSet P)` of length `Fintype.card P` (`LowerSet.prefixCompositionSeries`,
   `LowerSet.exists_compositionSeries`). By the Jordan–Hölder theorem on `LowerSet P`, every
   composition series from `⊥` to `⊤` has length `Fintype.card P`
   (`LowerSet.length_eq_card_of_compositionSeries`).
3. **Concrete `[Nontrivial]` witnesses**: positive covering steps, explicit length-`4` composition
   series, and a negative non-covering witness `¬ (⊥ : LowerSet (Bool × Bool)) ⋖ ⊤` on the
   nontrivial four-element diamond poset `Bool × Bool`.

## Main declarations

- `LowerSet.eraseMax`, `LowerSet.eraseMax_def`, `LowerSet.coe_eraseMax`,
  `LowerSet.mem_eraseMax_iff`, `LowerSet.eraseMax_le`, `LowerSet.eraseMax_lt`: lower set obtained
  by deleting a maximal element from a lower set.
- `LowerSet.maximal_self_mem_Iic`, `LowerSet.eraseMax_Iic_eq_Iio`, `LowerSet.eraseMax_sup_Iic`,
  `LowerSet.eraseMax_inf_Iic`: principal-ideal join and meet identities for maximal-element
  deletion.
- `LowerSet.eraseMax_covBy`, `LowerSet.covBy_iff_of_wellFoundedGT`, `LowerSet.covBy_iff`:
  covering-relation characterization in `LowerSet P`.
- `LowerSet.prefixChain`, `LowerSet.prefixChain_def`, `LowerSet.mem_prefixChain_iff`,
  `LowerSet.prefixChain_zero`, `LowerSet.prefixChain_last`,
  `LowerSet.maximal_apply_mem_prefixChain_succ`, `LowerSet.prefixChain_castSucc_eq_eraseMax`,
  `LowerSet.prefixChain_covBy`: prefix lower-set chain attached to a linear extension.
- `LowerSet.prefixCompositionSeries`, `LowerSet.prefixCompositionSeries_def`,
  `LowerSet.prefixCompositionSeries_length`, `LowerSet.prefixCompositionSeries_apply`,
  `LowerSet.prefixCompositionSeries_head`, `LowerSet.prefixCompositionSeries_last`:
  `CompositionSeries (LowerSet P)` induced by a linear extension.
- `PaperLib.Order.UpperLower.exists_linearExtension`, `LowerSet.exists_maximalChain`,
  `LowerSet.exists_compositionSeries`, `LowerSet.length_eq_card_of_compositionSeries`: existence of
  linear extensions, maximal chains, and Jordan–Hölder length equality for `LowerSet P`.
- `LowerSet.natCard_boolProd`, `LowerSet.boolProd_covBy_witness`,
  `LowerSet.not_covBy_bot_top_boolProd`, `LowerSet.boolProd_compositionSeries_length`: concrete
  `[Nontrivial]` witnesses on `Bool × Bool`.
-/

@[expose] public section

namespace LowerSet

/-! ### Erasing a Maximal Element from a Lower Set -/

section EraseMax

variable {P : Type*} [PartialOrder P]

/-- Removing a maximal element `t` from a lower set `I` in a partial order `P` yields a lower set
with underlying carrier `(I : Set P) \ {t}`. -/
def eraseMax (I : LowerSet P) {t : P} (ht : Maximal (· ∈ I) t) : LowerSet P where
  carrier := (I : Set P) \ {t}
  lower' := I.lower.erase fun _ hb htb ↦ le_antisymm (ht.le_of_ge hb htb) htb

/-- Definitional unfolding of `LowerSet.eraseMax`. -/
lemma eraseMax_def (I : LowerSet P) {t : P} (ht : Maximal (· ∈ I) t) :
    eraseMax I ht =
      ⟨(I : Set P) \ {t}, I.lower.erase fun _ hb htb ↦ le_antisymm (ht.le_of_ge hb htb) htb⟩ :=
  rfl

@[simp, grind =]
lemma coe_eraseMax (I : LowerSet P) {t : P} (ht : Maximal (· ∈ I) t) :
    ((eraseMax I ht : LowerSet P) : Set P) = (I : Set P) \ {t} :=
  rfl

@[simp, grind =]
lemma mem_eraseMax_iff (I : LowerSet P) {t : P} (ht : Maximal (· ∈ I) t) (x : P) :
    x ∈ eraseMax I ht ↔ x ∈ I ∧ x ≠ t :=
  Iff.rfl

/-- Erasing a maximal element `t` from a lower set `I` yields a lower set contained in `I`. -/
lemma eraseMax_le (I : LowerSet P) {t : P} (ht : Maximal (· ∈ I) t) :
    eraseMax I ht ≤ I :=
  Set.sdiff_subset

/-- Erasing a maximal element `t` from a lower set `I` strictly decreases the lower set. -/
lemma eraseMax_lt (I : LowerSet P) {t : P} (ht : Maximal (· ∈ I) t) :
    eraseMax I ht < I :=
  lt_of_le_of_ne (eraseMax_le I ht) fun h ↦ by
    have hmem : t ∈ eraseMax I ht := h.symm ▸ ht.prop
    exact (mem_eraseMax_iff I ht t).mp hmem |>.2 rfl

/-- Every element `t` of a partial order `P` is maximal in its principal lower set
`LowerSet.Iic t`. -/
lemma maximal_self_mem_Iic (t : P) : Maximal (· ∈ LowerSet.Iic t) t :=
  ⟨LowerSet.mem_Iic_iff.mpr le_rfl, fun _ hq _ ↦ LowerSet.mem_Iic_iff.mp hq⟩

/-- Erasing `t` from its principal lower set `LowerSet.Iic t` gives the strict principal lower set
`LowerSet.Iio t`. -/
@[simp, grind =]
lemma eraseMax_Iic_eq_Iio (t : P) :
    eraseMax (LowerSet.Iic t) (maximal_self_mem_Iic t) = LowerSet.Iio t := by
  ext x
  simp [lt_iff_le_and_ne]

/-- Principal-ideal join identity: if `t` is maximal in a lower set `I`, then joining
`eraseMax I ht` with `LowerSet.Iic t` recovers `I`. -/
theorem eraseMax_sup_Iic (I : LowerSet P) {t : P} (ht : Maximal (· ∈ I) t) :
    eraseMax I ht ⊔ LowerSet.Iic t = I := by
  ext x
  change x ∈ eraseMax I ht ∨ x ∈ LowerSet.Iic t ↔ x ∈ I
  simp only [mem_eraseMax_iff, LowerSet.mem_Iic_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro (⟨hx, _⟩ | hxt)
    · exact hx
    · exact I.lower hxt ht.prop
  · by_cases hxt : x = t
    · exact Or.inr hxt.le
    · exact Or.inl ⟨hx, hxt⟩

/-- Principal-ideal meet identity: if `t` is maximal in a lower set `I`, then intersecting
`eraseMax I ht` with `LowerSet.Iic t` yields `eraseMax (LowerSet.Iic t) _`. -/
theorem eraseMax_inf_Iic (I : LowerSet P) {t : P} (ht : Maximal (· ∈ I) t) :
    eraseMax I ht ⊓ LowerSet.Iic t =
      eraseMax (LowerSet.Iic t) (maximal_self_mem_Iic t) := by
  ext x
  change x ∈ eraseMax I ht ∧ x ∈ LowerSet.Iic t ↔
    x ∈ eraseMax (LowerSet.Iic t) (maximal_self_mem_Iic t)
  simp only [mem_eraseMax_iff, LowerSet.mem_Iic_iff]
  exact ⟨fun ⟨⟨_, hne⟩, hxt⟩ ↦ ⟨hxt, hne⟩, fun ⟨hxt, hne⟩ ↦ ⟨⟨I.lower hxt ht.prop, hne⟩, hxt⟩⟩

/-- Unconditional covering step: for any lower set `I` in a partial order `P` and any maximal
element `t` of `I`, `I` covers `eraseMax I ht` in `LowerSet P`. -/
theorem eraseMax_covBy (I : LowerSet P) {t : P} (ht : Maximal (· ∈ I) t) :
    eraseMax I ht ⋖ I := by
  refine ⟨eraseMax_lt I ht, fun J hlt₁ hlt₂ ↦ ?_⟩
  by_cases htJ : t ∈ J
  · refine hlt₂.ne (le_antisymm hlt₂.le fun x hxI ↦ ?_)
    by_cases hxt : x = t
    · exact hxt ▸ htJ
    · exact hlt₁.le ⟨hxI, hxt⟩
  · refine hlt₁.ne (le_antisymm hlt₁.le fun x hxJ ↦ ⟨hlt₂.le hxJ, ?_⟩)
    intro hxt
    exact htJ (hxt ▸ hxJ)

/-- Covering characterization in `LowerSet P` under `[WellFoundedGT P]`: a lower set `I₂` covers
`I₁` if and only if `I₁` is obtained from `I₂` by deleting a maximal element of `I₂`. -/
theorem covBy_iff_of_wellFoundedGT [WellFoundedGT P] {I₁ I₂ : LowerSet P} :
    I₁ ⋖ I₂ ↔ ∃ (t : P) (ht : Maximal (· ∈ I₂) t), I₁ = eraseMax I₂ ht := by
  refine ⟨fun hcov ↦ ?_, ?_⟩
  · have hne : ((I₂ : Set P) \ (I₁ : Set P)).Nonempty :=
      Set.sdiff_nonempty.mpr (not_le_of_gt hcov.lt)
    obtain ⟨t, ht_diff⟩ := ‹WellFoundedGT P›.exists_maximal ((I₂ : Set P) \ (I₁ : Set P)) hne
    have ht_max : Maximal (· ∈ I₂) t := by
      refine ⟨ht_diff.prop.1, fun u hu htu ↦ ?_⟩
      have hu_not : u ∉ I₁ := fun hu₁ ↦ ht_diff.prop.2 (I₁.lower htu hu₁)
      exact ht_diff.le_of_ge ⟨hu, hu_not⟩ htu
    have hle : I₁ ≤ eraseMax I₂ ht_max := fun x hx₁ ↦
      ⟨hcov.lt.le hx₁, fun hxt ↦ ht_diff.prop.2 (hxt ▸ hx₁)⟩
    have heq : I₁ = eraseMax I₂ ht_max :=
      ((hcov.eq_or_eq hle (eraseMax_le I₂ ht_max)).resolve_right
        (eraseMax_lt I₂ ht_max).ne).symm
    exact ⟨t, ht_max, heq⟩
  · rintro ⟨t, ht, rfl⟩
    exact eraseMax_covBy I₂ ht

/-- Covering characterization in `LowerSet P` for a finite partial order `P`: `I₁ ⋖ I₂` if and only
if `I₁ = eraseMax I₂ ht` for some maximal element `t` of `I₂`. -/
theorem covBy_iff [Finite P] {I₁ I₂ : LowerSet P} :
    I₁ ⋖ I₂ ↔ ∃ (t : P) (ht : Maximal (· ∈ I₂) t), I₁ = eraseMax I₂ ht :=
  covBy_iff_of_wellFoundedGT

end EraseMax

/-! ### Prefix Lower-Set Chains and Composition Series -/

section Chains

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- Given a linear extension `e : Fin (Fintype.card P) ≃ P` (`Monotone e.symm`) of a finite poset
`P`, `prefixChain he k` is the lower set of the first `k` elements of `P` in the order `e`. -/
def prefixChain {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm)
    (k : Fin (Fintype.card P + 1)) : LowerSet P where
  carrier := {x : P | (e.symm x : ℕ) < k}
  lower' _ _ hxy hx := lt_of_le_of_lt (Fin.le_def.mp (he hxy)) hx

/-- Definitional unfolding of `LowerSet.prefixChain`. -/
lemma prefixChain_def {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm)
    (k : Fin (Fintype.card P + 1)) :
    prefixChain he k =
      ⟨{x : P | (e.symm x : ℕ) < k},
        fun _ _ hxy hx ↦ lt_of_le_of_lt (Fin.le_def.mp (he hxy)) hx⟩ :=
  rfl

@[simp, grind =]
lemma mem_prefixChain_iff {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm)
    (k : Fin (Fintype.card P + 1)) (x : P) :
    x ∈ prefixChain he k ↔ (e.symm x : ℕ) < k :=
  Iff.rfl

@[simp, grind =]
lemma prefixChain_zero {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm) :
    prefixChain he 0 = ⊥ := by
  ext x
  simp

@[simp, grind =]
lemma prefixChain_last {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm) :
    prefixChain he (Fin.last (Fintype.card P)) = ⊤ := by
  ext x
  simp [(e.symm x).isLt]

/-- At each step `k`, the element `e k` is maximal in `prefixChain he k.succ`. -/
lemma maximal_apply_mem_prefixChain_succ {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm)
    (k : Fin (Fintype.card P)) :
    Maximal (· ∈ prefixChain he k.succ) (e k) := by
  refine ⟨by simp, fun y hy hky ↦ ?_⟩
  have h1 : (e.symm y : ℕ) ≤ k := Nat.lt_succ_iff.mp ((mem_prefixChain_iff he k.succ y).mp hy)
  have h2 : (k : ℕ) ≤ e.symm y := by
    simpa [Equiv.symm_apply_apply] using Fin.le_def.mp (he hky)
  have heq : e.symm y = k := Fin.ext (le_antisymm h1 h2)
  have hy_eq : y = e k := by
    simpa [heq] using (e.apply_symm_apply y).symm
  exact hy_eq.le

/-- Deleting the maximal element `e k` from `prefixChain he k.succ` recovers
`prefixChain he k.castSucc`. -/
lemma prefixChain_castSucc_eq_eraseMax {e : Fin (Fintype.card P) ≃ P}
    (he : Monotone e.symm) (k : Fin (Fintype.card P)) :
    prefixChain he k.castSucc =
      eraseMax (prefixChain he k.succ) (maximal_apply_mem_prefixChain_succ he k) := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_prefixChain_iff, mem_eraseMax_iff, mem_prefixChain_iff,
    Fin.val_castSucc, Fin.val_succ, Nat.lt_succ_iff]
  refine ⟨fun hx ↦ ⟨hx.le, fun hxe ↦ ?_⟩, fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle fun hval ↦ ?_⟩
  · subst hxe
    rw [e.symm_apply_apply] at hx
    exact lt_irrefl _ hx
  · exact hne (e.symm.injective (Fin.ext (hval.trans (by rw [e.symm_apply_apply]))))

/-- Each adjacent pair in `prefixChain he` is a covering step in `LowerSet P`. -/
lemma prefixChain_covBy {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm)
    (k : Fin (Fintype.card P)) :
    prefixChain he k.castSucc ⋖ prefixChain he k.succ := by
  rw [prefixChain_castSucc_eq_eraseMax he k]
  exact eraseMax_covBy _ _

/-- A linear extension `e` of a finite poset `P` induces a `CompositionSeries (LowerSet P)` of
length `Fintype.card P` running from `⊥` to `⊤`. -/
def prefixCompositionSeries {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm) :
    CompositionSeries (LowerSet P) where
  length := Fintype.card P
  toFun := prefixChain he
  step := prefixChain_covBy he

/-- Definitional unfolding of `LowerSet.prefixCompositionSeries`. -/
lemma prefixCompositionSeries_def {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm) :
    prefixCompositionSeries he =
      ⟨Fintype.card P, prefixChain he, prefixChain_covBy he⟩ :=
  rfl

@[simp, grind =]
lemma prefixCompositionSeries_length {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm) :
    (prefixCompositionSeries he).length = Fintype.card P :=
  rfl

@[simp, grind =]
lemma prefixCompositionSeries_apply {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm)
    (k : Fin (Fintype.card P + 1)) :
    prefixCompositionSeries he k = prefixChain he k :=
  rfl

@[simp, grind =]
lemma prefixCompositionSeries_head {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm) :
    (prefixCompositionSeries he).head = ⊥ :=
  prefixChain_zero he

@[simp, grind =]
lemma prefixCompositionSeries_last {e : Fin (Fintype.card P) ≃ P} (he : Monotone e.symm) :
    (prefixCompositionSeries he).last = ⊤ :=
  prefixChain_last he

end Chains

end LowerSet

namespace PaperLib.Order.UpperLower

/-- Every finite partial order `P` admits a linear extension `e : Fin (Fintype.card P) ≃ P` with
`Monotone e.symm`. -/
theorem exists_linearExtension (P : Type*) [PartialOrder P] [Fintype P] :
    ∃ e : Fin (Fintype.card P) ≃ P, Monotone e.symm := by
  let _ : Fintype (LinearExtension P) := ‹Fintype P›
  let iso : Fin (Fintype.card P) ≃o LinearExtension P :=
    Fintype.orderIsoFinOfCardEq (LinearExtension P) rfl
  refine ⟨iso.toEquiv, fun x y hxy ↦ ?_⟩
  exact iso.symm.monotone (toLinearExtension.monotone hxy)

end PaperLib.Order.UpperLower

namespace LowerSet

section Existence

/-- Maximal lower-set chain theorem: for any finite partial order `P` of cardinality
`N = Fintype.card P`, there exist a chain `I : Fin (N + 1) → LowerSet P` and a bijection
`e : Fin N ≃ P` running from `⊥` to `⊤` such that at each step `k`, `e k` is maximal in
`I k.succ`, `I k.castSucc = eraseMax (I k.succ) hk`, and `I k.castSucc ⋖ I k.succ`. -/
theorem exists_maximalChain (P : Type*) [PartialOrder P] [Fintype P] :
    ∃ (I : Fin (Fintype.card P + 1) → LowerSet P) (e : Fin (Fintype.card P) ≃ P),
      I 0 = ⊥ ∧
      I (Fin.last (Fintype.card P)) = ⊤ ∧
      ∀ k : Fin (Fintype.card P),
        ∃ hk : Maximal (· ∈ I k.succ) (e k),
          I k.castSucc = eraseMax (I k.succ) hk ∧
          I k.castSucc ⋖ I k.succ := by
  obtain ⟨e, he⟩ := PaperLib.Order.UpperLower.exists_linearExtension P
  refine ⟨prefixChain he, e, prefixChain_zero he, prefixChain_last he, fun k ↦
    ⟨maximal_apply_mem_prefixChain_succ he k,
      prefixChain_castSucc_eq_eraseMax he k,
      prefixChain_covBy he k⟩⟩

/-- Composition series of `LowerSet P`: every finite partial order `P` admits a
`CompositionSeries (LowerSet P)` from `⊥` to `⊤` of length `Fintype.card P`, together with a
bijection `e : Fin s.length ≃ P` identifying each covering step with deletion of the maximal
element `e k`. -/
theorem exists_compositionSeries (P : Type*) [PartialOrder P] [Fintype P] :
    ∃ (s : CompositionSeries (LowerSet P)) (e : Fin s.length ≃ P),
      s.length = Fintype.card P ∧
      s.head = ⊥ ∧
      s.last = ⊤ ∧
      ∀ k : Fin s.length,
        ∃ hk : Maximal (· ∈ s k.succ) (e k),
          s k.castSucc = eraseMax (s k.succ) hk := by
  obtain ⟨e, he⟩ := PaperLib.Order.UpperLower.exists_linearExtension P
  refine ⟨prefixCompositionSeries he, e, rfl, prefixCompositionSeries_head he,
    prefixCompositionSeries_last he, fun k ↦
      ⟨maximal_apply_mem_prefixChain_succ he k, prefixChain_castSucc_eq_eraseMax he k⟩⟩

/-- By the Jordan–Hölder theorem on the distributive lattice `LowerSet P`, every
`CompositionSeries (LowerSet P)` running from `⊥` to `⊤` has length equal to `Fintype.card P`. -/
theorem length_eq_card_of_compositionSeries (P : Type*) [PartialOrder P] [Fintype P]
    (s : CompositionSeries (LowerSet P)) (hhead : s.head = ⊥) (hlast : s.last = ⊤) :
    s.length = Fintype.card P := by
  obtain ⟨s₀, _, hlen, hhead₀, hlast₀, _⟩ := exists_compositionSeries P
  have heq : s.Equivalent s₀ :=
    CompositionSeries.jordan_holder s s₀ (hhead.trans hhead₀.symm) (hlast.trans hlast₀.symm)
  exact heq.length_eq.trans hlen

end Existence

/-! ### Concrete `[Nontrivial]` Witnesses on `Bool × Bool` -/

section Witnesses

private noncomputable def boolProdLowerSetEquiv :
    LowerSet (Bool × Bool) ≃ {S : Finset (Bool × Bool) // ∀ x ∈ S, ∀ y, y ≤ x → y ∈ S} where
  toFun I := ⟨(I : Set (Bool × Bool)).toFinite.toFinset, fun x hx y hyx ↦ by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact I.lower hyx hx⟩
  invFun S := ⟨(S.1 : Set (Bool × Bool)), fun x y hyx hx ↦ S.2 x hx y hyx⟩
  left_inv I := by ext x; simp
  right_inv S := by ext x; simp

/-- The four-element diamond poset `Bool × Bool` has cardinality `4` and exactly `6` lower sets. -/
theorem natCard_boolProd :
    Fintype.card (Bool × Bool) = 4 ∧ Nat.card (LowerSet (Bool × Bool)) = 6 := by
  refine ⟨by decide, ?_⟩
  rw [Nat.card_congr boolProdLowerSetEquiv, Nat.card_eq_fintype_card]
  decide

/-- Positive covering witness on the nontrivial four-element diamond poset `Bool × Bool`:
deleting the maximal element `(true, false)` from `LowerSet.Iic (true, false)` yields a covering
step `LowerSet.Iio (true, false) ⋖ LowerSet.Iic (true, false)`. -/
theorem boolProd_covBy_witness :
    LowerSet.Iio ((true, false) : Bool × Bool) ⋖ LowerSet.Iic (true, false) := by
  rw [← eraseMax_Iic_eq_Iio ((true, false) : Bool × Bool)]
  exact eraseMax_covBy _ _

/-- Negative non-covering witness on `Bool × Bool`: `⊥` is NOT covered by `⊤` in
`LowerSet (Bool × Bool)`, since `LowerSet.Iic (false, false)` lies strictly between them. -/
theorem not_covBy_bot_top_boolProd :
    ¬ ((⊥ : LowerSet (Bool × Bool)) ⋖ ⊤) := by
  intro hcov
  have hlt₁ : (⊥ : LowerSet (Bool × Bool)) < LowerSet.Iic (false, false) := LowerSet.bot_lt_Iic
  have hlt₂ : LowerSet.Iic ((false, false) : Bool × Bool) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hmem : ((true, true) : Bool × Bool) ∈ LowerSet.Iic (false, false) := htop ▸ trivial
    exact absurd (LowerSet.mem_Iic_iff.mp hmem) (by decide)
  exact hcov.2 hlt₁ hlt₂

/-- Every `CompositionSeries (LowerSet (Bool × Bool))` from `⊥` to `⊤` has length `4`, and at least
one such composition series exists. -/
theorem boolProd_compositionSeries_length :
    (∃ s : CompositionSeries (LowerSet (Bool × Bool)),
      s.head = ⊥ ∧ s.last = ⊤ ∧ s.length = 4) ∧
    (∀ s : CompositionSeries (LowerSet (Bool × Bool)),
      s.head = ⊥ → s.last = ⊤ → s.length = 4) := by
  have hcard : Fintype.card (Bool × Bool) = 4 := natCard_boolProd.1
  refine ⟨?_, fun s hhead hlast ↦
    (length_eq_card_of_compositionSeries (Bool × Bool) s hhead hlast).trans hcard⟩
  obtain ⟨s, _, hlen, hhead, hlast, _⟩ := exists_compositionSeries (Bool × Bool)
  exact ⟨s, hhead, hlast, hlen.trans hcard⟩

end Witnesses

end LowerSet
