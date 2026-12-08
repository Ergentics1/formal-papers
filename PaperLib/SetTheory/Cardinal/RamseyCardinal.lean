/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
public import PaperLib.SetTheory.IteratedProperForcing.CountableClub

import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Ramsey Cardinals, Generalized Stationarity on `Set A`, and Completely Jónsson Cardinals

This module develops Ramsey cardinals, generalized clubs and stationarity on `Set A`, and
completely Jónsson cardinals unconditionally under standard Lean axioms:

1. **Ramsey cardinals (`Cardinal.IsRamsey`)**: simultaneous finite-exponent monochromaticity on
   `lam.ord.ToType`, `< lam`-color equivalence (`Cardinal.IsRamsey.exists_homogeneous_of_card_lt`),
   regularity, strong limit property, strong inaccessibility (`Cardinal.IsRamsey.isInaccessible`),
   and non-existence at `0`, `ℵ₀`, `Order.succ μ`, and `ℵ₁`.
2. **Generalized clubs and stationarity on `Set A`**: finitary Skolem-closed families
   `Set.skolemClosureSets`, `Set.IsGenClub`, `Set.IsGenStationary`, binary/countable/diagonal
   club intersections, Fodor's pressing-down theorem
   (`Set.IsGenStationary.exists_mem_of_regressive`), and non-stationarity of `∅` and `{∅}`.
3. **Completely Jónsson cardinals (`Cardinal.IsCompletelyJonsson`)**: stationary inflation from
   `Set.CountableSubset (H_ θ : Set ZFSet.{u})` to `V_ lam.ord`, implication of the Jónsson
   property (`Cardinal.IsCompletelyJonsson.exists_ssubset_skolemClosureSets`), Larson's theorem
   that every Ramsey cardinal is completely Jónsson (`Cardinal.IsRamsey.isCompletelyJonsson`), and
   non-existence at `0`, `ℵ₀`, `ℵ₁`, `Order.succ θ` (for every regular `θ`), and every `ℵ_ n`.

## Main definitions

* `Cardinal.IsRamsey`: uncountable cardinal `lam` with simultaneous finite-exponent
  monochromatic subsets of `lam.ord.ToType` of size `lam` for every `2`-coloring.
* `Set.skolemClosureSets`, `Set.IsGenClub`, `Set.IsGenStationary`: finitary Skolem-closed
  families, generalized clubs, and generalized stationary families on `Set A`.
* `Cardinal.IsCompletelyJonsson`: cardinal `lam > ℵ₁` witnessing generalized stationary
  inflation from `[H(θ)]^≤ω` to `V_ lam.ord` for every regular uncountable `θ < lam`.

## Main results

* `Cardinal.IsRamsey.exists_homogeneous_of_card_lt`: `< lam`-color partition equivalence for
  Ramsey cardinals.
* `Cardinal.IsRamsey.isRegular`, `Cardinal.IsRamsey.isStrongLimit`,
  `Cardinal.IsRamsey.isInaccessible`: every Ramsey cardinal is strongly inaccessible.
* `Set.IsGenClub.inter`, `Set.countable_isGenClub_iInter`, `Set.isGenClub_diagInter`: closure of
  generalized clubs under binary, countable, and diagonal intersections.
* `Set.IsGenStationary.exists_mem_of_regressive`: Fodor's pressing-down theorem for generalized
  stationary families on `Set A`.
* `Cardinal.IsCompletelyJonsson.exists_ssubset_skolemClosureSets`: every completely Jónsson
  cardinal is Jónsson (admits a proper finitary Skolem-closed subset of full cardinality).
* `Cardinal.IsRamsey.isCompletelyJonsson`: Larson's theorem that every Ramsey cardinal is
  completely Jónsson.
* `Cardinal.not_isCompletelyJonsson_succ_of_isRegular`,
  `Cardinal.not_isCompletelyJonsson_aleph_one`,
  `Cardinal.not_isCompletelyJonsson_aleph_two`,
  `Cardinal.not_isCompletelyJonsson_aleph_nat`: successors of regular cardinals (and hence every
  `ℵ_ n` for `n : ℕ`, including `ℵ₁` and `ℵ₂`) are not completely Jónsson.

## References

* A. Kanamori, *The Higher Infinite*, Perspectives in Mathematical Logic, Springer-Verlag,
  Berlin, 1997, doi:10.1007/978-3-662-13167-1.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  doi:10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.
* P. B. Larson, *The Stationary Tower: Notes on a Course by W. Hugh Woodin*, University Lecture
  Series 32, American Mathematical Society, 2004, doi:10.1090/ulect/032.
* P. Erdős and A. Hajnal, *Non-existence of a two-valued σ-measure for the first uncountable
  inaccessible cardinal*, Acta Math. Acad. Sci. Hungar. 13 (1962), 223–226,
  doi:10.1007/bf02033641.
-/

public section

open scoped Cardinal Ordinal

universe u

namespace Cardinal

section Ramsey

/-- A cardinal `lam` is a *Ramsey cardinal* if `ℵ₀ < lam` and every `2`-coloring of the finite
subsets of `lam.ord.ToType` admits a subset `H` of cardinality `lam` that is monochromatic on
`n`-element subsets simultaneously for every `n : ℕ`. -/
@[expose] def IsRamsey (lam : Cardinal.{u}) : Prop :=
  ℵ₀ < lam ∧ ∀ c : Finset lam.ord.ToType → Fin 2, ∃ H : Set lam.ord.ToType, #H = lam ∧
    ∀ n : ℕ, ∃ i : Fin 2, ∀ s : Finset lam.ord.ToType, (s : Set _) ⊆ H → s.card = n → c s = i

/-- Unfolding equality for `Cardinal.IsRamsey`. -/
theorem isRamsey_def (lam : Cardinal.{u}) :
    IsRamsey lam = (ℵ₀ < lam ∧ ∀ c : Finset lam.ord.ToType → Fin 2,
      ∃ H : Set lam.ord.ToType, #H = lam ∧ ∀ n : ℕ, ∃ i : Fin 2,
        ∀ s : Finset lam.ord.ToType, (s : Set _) ⊆ H → s.card = n → c s = i) := rfl

/-- Characterization of `Cardinal.IsRamsey`. -/
theorem isRamsey_iff {lam : Cardinal.{u}} :
    lam.IsRamsey ↔ ℵ₀ < lam ∧ ∀ c : Finset lam.ord.ToType → Fin 2,
      ∃ H : Set lam.ord.ToType, #H = lam ∧ ∀ n : ℕ, ∃ i : Fin 2,
        ∀ s : Finset lam.ord.ToType, (s : Set _) ⊆ H → s.card = n → c s = i := Iff.rfl

/-- Every Ramsey cardinal is uncountable (`ℵ₀ < lam`). -/
theorem IsRamsey.aleph0_lt {lam : Cardinal.{u}} (h : lam.IsRamsey) : ℵ₀ < lam := h.1

private noncomputable def toOrdVal {o : Ordinal.{u}} (x : o.ToType) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := o)).symm x).1

private noncomputable abbrev mkOrdVal {o : Ordinal.{u}} (a : Ordinal.{u}) (ha : a < o) :
    o.ToType :=
  Ordinal.ToType.mk ⟨a, ha⟩

private lemma toOrdVal_lt {o : Ordinal.{u}} (x : o.ToType) : toOrdVal x < o :=
  ((Ordinal.ToType.mk (o := o)).symm x).2

@[simp] private lemma toOrdVal_mk {o a : Ordinal.{u}} (ha : a < o) :
    toOrdVal (mkOrdVal a ha) = a := by simp [toOrdVal]

private lemma toOrdVal_lt_iff {o : Ordinal.{u}} {x y : o.ToType} :
    toOrdVal x < toOrdVal y ↔ x < y := (Ordinal.ToType.mk (o := o)).symm.lt_iff_lt

private lemma toOrdVal_le_iff {o : Ordinal.{u}} {x y : o.ToType} :
    toOrdVal x ≤ toOrdVal y ↔ x ≤ y := (Ordinal.ToType.mk (o := o)).symm.le_iff_le

private lemma natCast_lt_ord_of_aleph0_lt {lam : Cardinal.{u}} (hlam : ℵ₀ < lam) (n : ℕ) :
    (n : Ordinal.{u}) < lam.ord :=
  (Ordinal.natCast_lt_omega0 n).trans (Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hlam)

private lemma one_lt_ord_of_aleph0_lt {lam : Cardinal.{u}} (hlam : ℵ₀ < lam) :
    (1 : Ordinal.{u}) < lam.ord :=
  Ordinal.one_lt_omega0.trans (Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hlam)

private lemma exists_orderEmbedding_of_card_eq {lam : Cardinal.{u}} {H : Set lam.ord.ToType}
    (hH : #H = lam) : Nonempty (lam.ord.ToType ↪o H) := by
  have hle : lam.ord ≤ Ordinal.type ((· < ·) : H → H → Prop) := by
    have h0 := Cardinal.ord_le_type ((· < ·) : H → H → Prop); rwa [hH] at h0
  let inc : Set.Iio lam.ord ↪o Set.Iio (Ordinal.type ((· < ·) : H → H → Prop)) :=
    OrderEmbedding.ofMapLEIff (fun x ↦ ⟨x.1, x.2.trans_le hle⟩) fun _ _ ↦ Iff.rfl
  let enumIso := OrderIso.ofRelIsoLT (Ordinal.enum ((· < ·) : H → H → Prop))
  exact ⟨Ordinal.ToType.mk.symm.toOrderEmbedding.trans (inc.trans enumIso.toOrderEmbedding)⟩

private lemma sort_append_of_lt {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (h : ∀ x ∈ s₁, ∀ y ∈ s₂, x < y) :
    (s₁ ∪ s₂).sort (· ≤ ·) = s₁.sort (· ≤ ·) ++ s₂.sort (· ≤ ·) :=
  (Finset.sortedLT_sort _).eq_of_mem_iff
    ((List.pairwise_append.mpr ⟨(Finset.sortedLT_sort s₁).pairwise,
      (Finset.sortedLT_sort s₂).pairwise, fun x hx y hy ↦
        h x ((Finset.mem_sort _).mp hx) y ((Finset.mem_sort _).mp hy)⟩).sortedLT)
    fun a ↦ by simp

private lemma pair_subset_of_mem {α : Type*} [DecidableEq α] {H : Set α} {x y : α}
    (hx : x ∈ H) (hy : y ∈ H) : (({x, y} : Finset α) : Set α) ⊆ H := by
  intro w hw; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | h
  · exact hx
  · exact (Finset.mem_singleton.mp h) ▸ hy

private lemma pair_orderEmbOfFin_eq {α : Type*} [LinearOrder α] {x y : α} (hxy : x < y)
    (hcard : ({x, y} : Finset α).card = 2) :
    ({x, y} : Finset α).orderEmbOfFin hcard ⟨0, by omega⟩ = x ∧
      ({x, y} : Finset α).orderEmbOfFin hcard ⟨1, by omega⟩ = y := by
  have hsort : ({x, y} : Finset α).sort (· ≤ ·) = [x, y] :=
    (Finset.sortedLT_sort _).eq_of_mem_iff (List.Pairwise.sortedLT (by simp [hxy])) (by simp)
  refine ⟨?_, ?_⟩ <;> rw [Finset.orderEmbOfFin_apply] <;> simp [hsort]

private lemma triple_card_eq {α : Type*} [LinearOrder α] {x y z : α} (hxy : x < y) (hyz : y < z) :
    ({x, y, z} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hxy.ne, (hxy.trans hyz).ne]), Finset.card_pair hyz.ne]

private lemma triple_subset_of_mem {α : Type*} [DecidableEq α] {H : Set α} {x y z : α}
    (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) : (({x, y, z} : Finset α) : Set α) ⊆ H := by
  intro w hw
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hw'
  · exact hx
  · exact pair_subset_of_mem hy hz (Finset.mem_coe.mpr hw')

private lemma triple_orderEmbOfFin_eq {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x < y) (hyz : y < z) (hcard : ({x, y, z} : Finset α).card = 3) :
    ({x, y, z} : Finset α).orderEmbOfFin hcard ⟨0, by omega⟩ = x ∧
      ({x, y, z} : Finset α).orderEmbOfFin hcard ⟨1, by omega⟩ = y ∧
      ({x, y, z} : Finset α).orderEmbOfFin hcard ⟨2, by omega⟩ = z := by
  have hsort : ({x, y, z} : Finset α).sort (· ≤ ·) = [x, y, z] :=
    (Finset.sortedLT_sort _).eq_of_mem_iff
      (List.Pairwise.sortedLT (by simp [hxy, hyz, hxy.trans hyz])) (by simp)
  refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.orderEmbOfFin_apply] <;> simp [hsort]

/-- **Multi-Color Equivalence for Ramsey Cardinals**: if `lam` is a Ramsey cardinal and `#α < lam`,
then every coloring `c : Finset lam.ord.ToType → α` admits a subset `H : Set lam.ord.ToType` of
cardinality `lam` that is monochromatic on `n`-element subsets for every `n : ℕ`. -/
theorem IsRamsey.exists_homogeneous_of_card_lt {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    {α : Type u} (hα : #α < lam) (c : Finset lam.ord.ToType → α) :
    ∃ H : Set lam.ord.ToType, #H = lam ∧
      ∀ n : ℕ, ∃ a : α, ∀ s : Finset lam.ord.ToType,
        (s : Set lam.ord.ToType) ⊆ H → s.card = n → c s = a := by
  classical
  -- Step 1: Reduce `α`-coloring to a `2`-coloring comparing the two sorted halves of `s`.
  let d : Finset lam.ord.ToType → Fin 2 := fun s ↦
    let L := s.sort (· ≤ ·); let m := s.card / 2
    if s.card = 2 * m ∧ c (L.take m).toFinset = c (L.drop m).toFinset then 0 else 1
  obtain ⟨H, hHcard, hHmono⟩ := hlam.2 d
  refine ⟨H, hHcard, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨c ∅, fun s _ hs ↦ ?_⟩; rw [Finset.card_eq_zero.mp hs]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  -- Step 2: Embed `lam.ord.ToType` into `H` and partition it into ordered `n`-element blocks.
  obtain ⟨e⟩ := exists_orderEmbedding_of_card_eq hHcard
  have hmul_prin := Ordinal.isPrincipal_mul_ord hlam.aleph0_lt.le
  have hadd_prin := Ordinal.isPrincipal_add_ord hlam.aleph0_lt.le
  have hn_ord_lt : (n : Ordinal.{u}) < lam.ord := natCast_lt_ord_of_aleph0_lt hlam.1 n
  have hidx_lt : ∀ (ξ : lam.ord.ToType) (k : Fin n),
      (n : Ordinal.{u}) * toOrdVal ξ + (k.val : Ordinal.{u}) < lam.ord := fun ξ k ↦
    hadd_prin (hmul_prin hn_ord_lt (toOrdVal_lt ξ)) ((Nat.cast_lt.mpr k.2).trans hn_ord_lt)
  let pt (ξ : lam.ord.ToType) (k : Fin n) : lam.ord.ToType :=
    (e (mkOrdVal ((n : Ordinal.{u}) * toOrdVal ξ + (k.val : Ordinal.{u})) (hidx_lt ξ k))).1
  have hpt_lt_within : ∀ ξ {k₁ k₂ : Fin n}, k₁ < k₂ → pt ξ k₁ < pt ξ k₂ := by
    intro ξ k₁ k₂ hk; refine ((Subtype.strictMono_coe _).comp e.strictMono) ?_
    rw [← toOrdVal_lt_iff, toOrdVal_mk, toOrdVal_mk]
    exact (Ordinal.isNormal_add_right _).strictMono (Nat.cast_lt.mpr hk)
  have hpt_lt_across : ∀ {ξ₁ ξ₂ : lam.ord.ToType}, ξ₁ < ξ₂ → ∀ k₁ k₂, pt ξ₁ k₁ < pt ξ₂ k₂ := by
    intro ξ₁ ξ₂ hξ k₁ k₂; refine ((Subtype.strictMono_coe _).comp e.strictMono) ?_
    rw [← toOrdVal_lt_iff, toOrdVal_mk, toOrdVal_mk]
    have hξ_ord : toOrdVal ξ₁ + 1 ≤ toOrdVal ξ₂ := Order.add_one_le_of_lt (toOrdVal_lt_iff.mpr hξ)
    calc (n : Ordinal.{u}) * toOrdVal ξ₁ + (k₁.val : Ordinal.{u})
        < (n : Ordinal.{u}) * toOrdVal ξ₁ + (n : Ordinal.{u}) :=
          (Ordinal.isNormal_add_right _).strictMono (Nat.cast_lt.mpr k₁.2)
      _ = (n : Ordinal.{u}) * (toOrdVal ξ₁ + 1) := (mul_add_one _ _).symm
      _ ≤ (n : Ordinal.{u}) * toOrdVal ξ₂ := mul_le_mul_right hξ_ord _
      _ ≤ (n : Ordinal.{u}) * toOrdVal ξ₂ + (k₂.val : Ordinal.{u}) := le_self_add
  let block (ξ : lam.ord.ToType) : Finset lam.ord.ToType := Finset.univ.image (pt ξ)
  have hblock_sub : ∀ ξ, (block ξ : Set lam.ord.ToType) ⊆ H := fun ξ x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact (e _).2
  have hblock_card : ∀ ξ, (block ξ).card = n := fun ξ ↦ by
    rw [Finset.card_image_of_injective _ (StrictMono.injective fun _ _ h ↦ hpt_lt_within ξ h),
      Finset.card_fin]
  have hd_union_eq : ∀ {s₁ s₂ : Finset lam.ord.ToType},
      s₁.card = n → s₂.card = n → (∀ x ∈ s₁, ∀ y ∈ s₂, x < y) →
        (d (s₁ ∪ s₂) = 0 ↔ c s₁ = c s₂) := by
    intro s₁ s₂ hs₁ hs₂ hlt
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ (hlt x hx₁ x hx₂).false
    have hcard : (s₁ ∪ s₂).card = 2 * n := by
      rw [Finset.card_union_of_disjoint hdisj, hs₁, hs₂, two_mul]
    have hlen₁ : (s₁.sort (· ≤ ·)).length = n := (Finset.length_sort _).trans hs₁
    dsimp only [d]
    rw [show (s₁ ∪ s₂).card / 2 = n by omega, sort_append_of_lt hlt, List.take_left' hlen₁,
      List.drop_left' hlen₁, Finset.sort_toFinset, Finset.sort_toFinset]
    simp [hcard]
  -- Step 3: Pigeonhole on `#α < lam` forces `d` to take color `0` on `[H]^(2n)`.
  obtain ⟨i₀, hi₀⟩ := hHmono (2 * n)
  have hd_zero_of_lt : ∀ {s₁ s₂ : Finset lam.ord.ToType},
      (s₁ : Set _) ⊆ H → (s₂ : Set _) ⊆ H → s₁.card = n → s₂.card = n →
      (∀ x ∈ s₁, ∀ y ∈ s₂, x < y) → d (s₁ ∪ s₂) = i₀ := by
    intro s₁ s₂ hsub₁ hsub₂ hs₁ hs₂ hlt
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ (hlt x hx₁ x hx₂).false
    refine hi₀ (s₁ ∪ s₂) (by rw [Finset.coe_union]; exact Set.union_subset hsub₁ hsub₂) ?_
    rw [Finset.card_union_of_disjoint hdisj, hs₁, hs₂, two_mul]
  have hi₀_zero : i₀ = 0 := by
    have hnot_inj : ¬ Function.Injective (fun ξ : lam.ord.ToType ↦ c (block ξ)) := fun hinj ↦ by
      have hle := Cardinal.mk_le_of_injective hinj
      rw [Cardinal.mk_toType, Cardinal.card_ord] at hle; exact hle.not_gt hα
    obtain ⟨ξ₁, ξ₂, hc_eq, hne⟩ := Function.not_injective_iff.mp hnot_inj
    wlog hξ : ξ₁ < ξ₂ generalizing ξ₁ ξ₂
    · exact this ξ₂ ξ₁ hc_eq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hξ) hne.symm)
    have hlt_blk : ∀ x ∈ block ξ₁, ∀ y ∈ block ξ₂, x < y := fun x hx y hy ↦ by
      rcases Finset.mem_image.mp hx with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨k₂, _, rfl⟩; exact hpt_lt_across hξ k₁ k₂
    exact (hd_zero_of_lt (hblock_sub ξ₁) (hblock_sub ξ₂) (hblock_card ξ₁) (hblock_card ξ₂)
      hlt_blk).symm.trans ((hd_union_eq (hblock_card ξ₁) (hblock_card ξ₂) hlt_blk).mpr hc_eq)
  -- Step 4: Compare any `s ∈ [H]^n` against `block ξ₀` via a dominating block `block ξ_top`.
  let ξ₀ : lam.ord.ToType := mkOrdVal 0 (Cardinal.ord_pos.mpr (aleph0_pos.trans hlam.1))
  refine ⟨c (block ξ₀), fun s hs_sub hs_card ↦ ?_⟩
  let U : Finset lam.ord.ToType := s ∪ block ξ₀
  have hU_ne : U.Nonempty :=
    (Finset.card_pos.mp ((hblock_card ξ₀).symm ▸ hn_pos)).mono Finset.subset_union_right
  let mU : lam.ord.ToType := U.max' hU_ne
  let ξ_top : lam.ord.ToType :=
    mkOrdVal (toOrdVal mU + 1) (hadd_prin (toOrdVal_lt mU) (one_lt_ord_of_aleph0_lt hlam.1))
  have hlt_top : ∀ x ∈ U, ∀ y ∈ block ξ_top, x < y := fun x hx y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    have hmU_lt_ξ : mU < ξ_top := by
      rw [← toOrdVal_lt_iff, toOrdVal_mk]; exact Order.lt_add_one_iff.mpr le_rfl
    have hid : ∀ z : lam.ord.ToType, z ≤ (e z).1 :=
      StrictMono.id_le ((Subtype.strictMono_coe _).comp e.strictMono)
    have hξ_le_pt : ξ_top ≤ pt ξ_top k := by
      refine le_trans ?_ (hid _); rw [← toOrdVal_le_iff, toOrdVal_mk (hidx_lt ξ_top k)]
      calc toOrdVal ξ_top = 1 * toOrdVal ξ_top := (one_mul _).symm
        _ ≤ (n : Ordinal.{u}) * toOrdVal ξ_top := mul_le_mul_left (Nat.one_le_cast.mpr hn_pos) _
        _ ≤ (n : Ordinal.{u}) * toOrdVal ξ_top + (k.val : Ordinal.{u}) := le_self_add
    exact ((Finset.le_max' U x hx).trans_lt hmU_lt_ξ).trans_le hξ_le_pt
  have h1 : c s = c (block ξ_top) := (hd_union_eq hs_card (hblock_card ξ_top)
      fun x hx ↦ hlt_top x (Finset.mem_union_left _ hx)).mp <|
    hi₀_zero ▸ hd_zero_of_lt hs_sub (hblock_sub ξ_top) hs_card (hblock_card ξ_top)
      fun x hx ↦ hlt_top x (Finset.mem_union_left _ hx)
  have h2 : c (block ξ₀) = c (block ξ_top) := (hd_union_eq (hblock_card ξ₀) (hblock_card ξ_top)
      fun x hx ↦ hlt_top x (Finset.mem_union_right _ hx)).mp <|
    hi₀_zero ▸ hd_zero_of_lt (hblock_sub ξ₀) (hblock_sub ξ_top) (hblock_card ξ₀)
      (hblock_card ξ_top) fun x hx ↦ hlt_top x (Finset.mem_union_right _ hx)
  exact h1.trans h2.symm

/-- Every Ramsey cardinal is regular. -/
theorem IsRamsey.isRegular {lam : Cardinal.{u}} (hlam : lam.IsRamsey) : lam.IsRegular := by
  classical
  -- Step 1: Assume `#C < lam` for a cofinal `C` and color pairs `{x < y}` by equality of bounds.
  refine ⟨hlam.aleph0_lt.le, le_of_not_gt fun hcof ↦ ?_⟩
  obtain ⟨C, hC_cof, hC_card⟩ := Order.exists_cof_eq lam.ord.ToType
  have hC_lt : #C < lam := by rwa [hC_card, ← Ordinal.cof_type, Ordinal.type_toType]
  choose idx hidx_mem hidx_le using fun x : lam.ord.ToType ↦ hC_cof x
  let d : Finset lam.ord.ToType → Fin 2 := fun s ↦
    if h2 : s.card = 2 then
      if idx (s.orderEmbOfFin h2 ⟨0, by omega⟩) = idx (s.orderEmbOfFin h2 ⟨1, by omega⟩)
      then 0 else 1
    else 0
  obtain ⟨H, hHcard, hHmono⟩ := hlam.2 d
  obtain ⟨i, hi⟩ := hHmono 2
  have hd_pair : ∀ {x y : lam.ord.ToType}, x ∈ H → y ∈ H → x < y →
      (if idx x = idx y then (0 : Fin 2) else 1) = i := by
    intro x y hx hy hxy
    have hcard : ({x, y} : Finset lam.ord.ToType).card = 2 := Finset.card_pair hxy.ne
    have hd_eq := hi {x, y} (pair_subset_of_mem hx hy) hcard
    obtain ⟨h0, h1⟩ := pair_orderEmbOfFin_eq hxy hcard
    dsimp only [d] at hd_eq; rwa [dite_eq_left hcard, h0, h1] at hd_eq
  -- Step 2: Color `0` bounds `H` below `idx x₀`; color `1` injects `H` into `C`.
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · have hH_ne : H.Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hHcard]
      exact (aleph0_pos.trans hlam.aleph0_lt).ne'
    obtain ⟨x₀, hx₀⟩ := hH_ne
    have hsub_Iic : H ⊆ Set.Iic (idx x₀) := fun x hx ↦ by
      rcases lt_trichotomy x x₀ with hlt | rfl | hgt
      · have hd0 := hd_pair hx hx₀ hlt
        by_cases heq : idx x = idx x₀
        · exact heq ▸ hidx_le x
        · rw [ite_eq_right heq] at hd0; exact absurd hd0.symm Fin.zero_ne_one
      · exact hidx_le x
      · have hd0 := hd_pair hx₀ hx hgt
        by_cases heq : idx x₀ = idx x
        · exact heq.symm ▸ hidx_le x
        · rw [ite_eq_right heq] at hd0; exact absurd hd0.symm Fin.zero_ne_one
    have hIic_lt : #(Set.Iic (idx x₀)) < lam := by
      rw [show Set.Iic (idx x₀) = insert (idx x₀) (Set.Iio (idx x₀)) by
        ext x; simp [le_iff_eq_or_lt]]
      exact mk_insert_le.trans_lt (add_lt_of_lt hlam.aleph0_lt.le
        ((mk_Iio_lt (idx x₀) (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType lam)) (one_lt_aleph0.trans hlam.aleph0_lt))
    have hcard_le := Cardinal.mk_le_mk_of_subset hsub_Iic
    rw [hHcard] at hcard_le; exact hcard_le.not_gt hIic_lt
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    have hinj : Function.Injective (fun x : H ↦ (⟨idx x.1, hidx_mem x.1⟩ : C)) := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hxy_sub
      have hxy : idx x = idx y := congrArg Subtype.val hxy_sub
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have hd1 := hd_pair hx hy hlt; rw [ite_eq_left hxy] at hd1; exact absurd hd1 Fin.zero_ne_one
      · rfl
      · have hd1 := hd_pair hy hx hgt; rw [ite_eq_left hxy.symm] at hd1
        exact absurd hd1 Fin.zero_ne_one
    have hle := Cardinal.mk_le_of_injective hinj
    rw [hHcard] at hle; exact hle.not_gt hC_lt

/-- Every Ramsey cardinal is a strong limit cardinal (`2 ^ μ < lam` for every `μ < lam`). -/
theorem IsRamsey.isStrongLimit {lam : Cardinal.{u}} (hlam : lam.IsRamsey) : lam.IsStrongLimit := by
  classical
  -- Step 1: Assume `lam ≤ 2 ^ μ` for some `μ < lam` and inject `lam.ord.ToType` into `2 ^ μ`.
  refine ⟨(aleph0_pos.trans hlam.aleph0_lt).ne', fun μ hμ ↦ lt_of_not_ge fun hle ↦ ?_⟩
  obtain ⟨f⟩ := (le_def _ _).mp (show #lam.ord.ToType ≤ #(μ.ord.ToType → Bool) by
    simpa [mk_ord_toType, mk_arrow, lift_id] using hle)
  have hex_diff :
      ∀ {x y : lam.ord.ToType}, x ≠ y → {i : μ.ord.ToType | f x i ≠ f y i}.Nonempty := by
    intro x y hxy; by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hxy (f.injective (funext fun i ↦ by_contra fun hne ↦
      Set.eq_empty_iff_forall_notMem.mp hemp i hne))
  let delta (x y : lam.ord.ToType) (hxy : x ≠ y) : μ.ord.ToType :=
    WellFounded.min wellFounded_lt {i : μ.ord.ToType | f x i ≠ f y i} (hex_diff hxy)
  have hdelta_mem : ∀ {x y : lam.ord.ToType} (hxy : x ≠ y),
      f x (delta x y hxy) ≠ f y (delta x y hxy) :=
    fun hxy ↦ WellFounded.min_mem wellFounded_lt _ (hex_diff hxy)
  have hdelta_min : ∀ {x y : lam.ord.ToType} (hxy : x ≠ y) {j : μ.ord.ToType},
      j < delta x y hxy → f x j = f y j := fun hxy _ hj ↦
    by_contra fun hne ↦ WellFounded.not_lt_min wellFounded_lt {i | f _ i ≠ f _ i} hne hj
  -- Step 2: Color pairs and triples into `Fin 4` via `delta` and obtain a homogeneous `H`.
  let c : Finset lam.ord.ToType → ULift.{u} (Fin 4) := fun s ↦ ULift.up <|
    if h2 : s.card = 2 then
      let x := s.orderEmbOfFin h2 ⟨0, by omega⟩; let y := s.orderEmbOfFin h2 ⟨1, by omega⟩
      have hxy : x < y := (s.orderEmbOfFin h2).strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      if f x (delta x y hxy.ne) = false then 0 else 1
    else if h3 : s.card = 3 then
      let x := s.orderEmbOfFin h3 ⟨0, by omega⟩; let y := s.orderEmbOfFin h3 ⟨1, by omega⟩
      let z := s.orderEmbOfFin h3 ⟨2, by omega⟩
      have hxy : x < y := (s.orderEmbOfFin h3).strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      have hyz : y < z := (s.orderEmbOfFin h3).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self 1))
      if delta x y hxy.ne < delta y z hyz.ne then 2 else 3
    else 0
  have hU4_lt : #(ULift.{u} (Fin 4)) < lam := by refine lt_trans ?_ hlam.aleph0_lt; simp
  obtain ⟨H, hHcard, hHmono⟩ := hlam.exists_homogeneous_of_card_lt hU4_lt c
  obtain ⟨e⟩ := exists_orderEmbedding_of_card_eq hHcard
  let g (ξ : lam.ord.ToType) : lam.ord.ToType := (e ξ).1
  have hg_mem : ∀ ξ, g ξ ∈ H := fun ξ ↦ (e ξ).2
  have hg_strict : StrictMono g := (Subtype.strictMono_coe _).comp e.strictMono
  obtain ⟨a₂, ha₂⟩ := hHmono 2; obtain ⟨a₃, ha₃⟩ := hHmono 3
  have hpair_eval : ∀ {x y : lam.ord.ToType} (hxy : x < y),
      c {x, y} = ULift.up (if f x (delta x y hxy.ne) = false then 0 else 1) := by
    intro x y hxy
    have hcard : ({x, y} : Finset lam.ord.ToType).card = 2 := Finset.card_pair hxy.ne
    obtain ⟨h0, h1⟩ := pair_orderEmbOfFin_eq hxy hcard
    dsimp only [c]; rw [dite_eq_left hcard]; congr 1
    have : ∀ (u v : lam.ord.ToType) (huv : u < v), u = x → v = y →
        (if f u (delta u v huv.ne) = false then (0 : Fin 4) else 1) =
        (if f x (delta x y hxy.ne) = false then 0 else 1) := by rintro _ _ _ rfl rfl; rfl
    exact this _ _ (({x, y} : Finset _).orderEmbOfFin hcard |>.strictMono
      (Fin.mk_lt_mk.mpr Nat.zero_lt_one)) h0 h1
  have hpair_same_dir : ∀ {x y z : lam.ord.ToType} (hxy : x < y) (hyz : y < z),
      x ∈ H → y ∈ H → z ∈ H → delta x y hxy.ne ≠ delta y z hyz.ne := by
    intro x y z hxy hyz hx hy hz hdel_eq
    have hc1 : c {x, y} = a₂ := ha₂ {x, y} (pair_subset_of_mem hx hy) (Finset.card_pair hxy.ne)
    have hc2 : c {y, z} = a₂ := ha₂ {y, z} (pair_subset_of_mem hy hz) (Finset.card_pair hyz.ne)
    have hfin : (if f x (delta x y hxy.ne) = false then (0 : Fin 4) else 1) =
        (if f y (delta y z hyz.ne) = false then 0 else 1) :=
      ULift.up.inj ((hpair_eval hxy).symm.trans (hc1.trans (hc2.symm.trans (hpair_eval hyz))))
    rw [← hdel_eq] at hfin
    have hdiff1 : f x (delta x y hxy.ne) ≠ f y (delta x y hxy.ne) := hdelta_mem hxy.ne
    cases hfx : f x (delta x y hxy.ne) <;> cases hfy : f y (delta x y hxy.ne)
    · exact hdiff1 (hfx.trans hfy.symm)
    · rw [hfx, hfy] at hfin; exact absurd hfin (by decide)
    · rw [hfx, hfy] at hfin; exact absurd hfin (by decide)
    · exact hdiff1 (hfx.trans hfy.symm)
  have htriple_eval : ∀ {x y z : lam.ord.ToType} (hxy : x < y) (hyz : y < z),
      c {x, y, z} = ULift.up (if delta x y hxy.ne < delta y z hyz.ne then 2 else 3) := by
    intro x y z hxy hyz
    have hcard := triple_card_eq hxy hyz
    obtain ⟨h0, h1, h2⟩ := triple_orderEmbOfFin_eq hxy hyz hcard
    dsimp only [c]; rw [dite_eq_right (by omega), dite_eq_left hcard]; congr 1
    have : ∀ (u v w : lam.ord.ToType) (huv : u < v) (hvw : v < w), u = x → v = y → w = z →
        (if delta u v huv.ne < delta v w hvw.ne then (2 : Fin 4) else 3) =
        (if delta x y hxy.ne < delta y z hyz.ne then 2 else 3) := by
      rintro _ _ _ _ _ rfl rfl rfl; rfl
    exact this _ _ _
      (({x, y, z} : Finset _).orderEmbOfFin hcard |>.strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one))
      (({x, y, z} : Finset _).orderEmbOfFin hcard |>.strictMono
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self 1)))
      h0 h1 h2
  -- Step 3: Well-foundedness of `μ.ord.ToType` rules out triple color `3`, forcing `delta` to rise.
  have ha₃_eq : a₃ = ULift.up 2 := by
    let seq (n : ℕ) : lam.ord.ToType := g (mkOrdVal n (natCast_lt_ord_of_aleph0_lt hlam.1 n))
    have hseq_mem : ∀ n, seq n ∈ H := fun _ ↦ hg_mem _
    have hseq_lt : ∀ {m n : ℕ}, m < n → seq m < seq n := fun hmn ↦ by
      refine hg_strict ?_
      rw [← toOrdVal_lt_iff, toOrdVal_mk, toOrdVal_mk]; exact Nat.cast_lt.mpr hmn
    have hc012 := ha₃ {seq 0, seq 1, seq 2}
      (triple_subset_of_mem (hseq_mem 0) (hseq_mem 1) (hseq_mem 2))
      (triple_card_eq (hseq_lt (by omega)) (hseq_lt (by omega)))
    rw [htriple_eval (hseq_lt (by omega)) (hseq_lt (by omega))] at hc012
    by_cases hlt012 : delta (seq 0) (seq 1) (hseq_lt (by omega)).ne <
        delta (seq 1) (seq 2) (hseq_lt (by omega)).ne
    · rw [ite_eq_left hlt012] at hc012; exact hc012.symm
    · rw [ite_eq_right hlt012] at hc012
      have hdesc : ∀ n : ℕ,
          delta (seq (n + 1)) (seq (n + 2)) (hseq_lt (by omega)).ne <
            delta (seq n) (seq (n + 1)) (hseq_lt (by omega)).ne := fun n ↦ by
        have hcn := ha₃ {seq n, seq (n + 1), seq (n + 2)}
          (triple_subset_of_mem (hseq_mem n) (hseq_mem (n + 1)) (hseq_mem (n + 2)))
          (triple_card_eq (hseq_lt (by omega)) (hseq_lt (by omega)))
        rw [htriple_eval (hseq_lt (by omega)) (hseq_lt (by omega)), ← hc012] at hcn
        refine lt_of_le_of_ne (not_lt.mp fun hlt_n ↦ ?_)
          (hpair_same_dir (hseq_lt (by omega)) (hseq_lt (by omega))
            (hseq_mem n) (hseq_mem (n + 1)) (hseq_mem (n + 2))).symm
        rw [ite_eq_left hlt_n] at hcn; exact absurd (ULift.up.inj hcn) (by decide)
      let dseq (n : ℕ) : μ.ord.ToType := delta (seq n) (seq (n + 1)) (hseq_lt (by omega)).ne
      obtain ⟨n₀, hn₀⟩ := WellFounded.min_mem wellFounded_lt (Set.range dseq) ⟨dseq 0, 0, rfl⟩
      exact (WellFounded.not_lt_min wellFounded_lt (Set.range dseq) ⟨n₀ + 1, rfl⟩
        (hn₀ ▸ hdesc n₀)).elim
  -- Step 4: Build a strictly monotone map `lam.ord.ToType → μ.ord.ToType`, refuting `μ < lam`.
  have hadd_prin := Ordinal.isPrincipal_add_ord hlam.aleph0_lt.le
  let next (ξ : lam.ord.ToType) : lam.ord.ToType :=
    mkOrdVal (toOrdVal ξ + 1) (hadd_prin (toOrdVal_lt ξ) (one_lt_ord_of_aleph0_lt hlam.1))
  have hg_lt_next : ∀ ξ, g ξ < g (next ξ) := fun ξ ↦ hg_strict <| by
    rw [← toOrdVal_lt_iff, toOrdVal_mk]; exact Order.lt_add_one_iff.mpr le_rfl
  have hdelta_step_lt : ∀ {x y z : lam.ord.ToType} (hxy : x < y) (hyz : y < z),
      x ∈ H → y ∈ H → z ∈ H → delta x y hxy.ne < delta y z hyz.ne := by
    intro x y z hxy hyz hx hy hz
    have hc_xyz := ha₃ {x, y, z} (triple_subset_of_mem hx hy hz) (triple_card_eq hxy hyz)
    rw [htriple_eval hxy hyz, ha₃_eq] at hc_xyz
    by_contra hnot; rw [ite_eq_right hnot] at hc_xyz; exact absurd (ULift.up.inj hc_xyz) (by decide)
  have hdelta_trans_eq : ∀ {x y z : lam.ord.ToType} (hxy : x < y) (hyz : y < z),
      x ∈ H → y ∈ H → z ∈ H → delta x z (hxy.trans hyz).ne = delta x y hxy.ne := by
    intro x y z hxy hyz hx hy hz
    have hxz : x < z := hxy.trans hyz
    have hlt_yz : delta x y hxy.ne < delta y z hyz.ne := hdelta_step_lt hxy hyz hx hy hz
    have hfxz : f x (delta x y hxy.ne) ≠ f z (delta x y hxy.ne) :=
      (hdelta_min hyz.ne hlt_yz) ▸ hdelta_mem hxy.ne
    refine le_antisymm (WellFoundedLT.min_le (s := {j : μ.ord.ToType | f x j ≠ f z j}) hfxz) ?_
    refine not_lt.mp fun hlt_xz ↦ hdelta_mem hxz.ne <|
      (hdelta_min hxy.ne hlt_xz).trans (hdelta_min hyz.ne (hlt_xz.trans hlt_yz))
  let φ (ξ : lam.ord.ToType) : μ.ord.ToType := delta (g ξ) (g (next ξ)) (hg_lt_next ξ).ne
  have hφ_strict : StrictMono φ := fun ξ₁ ξ₂ hξ ↦ by
    have hle_next : next ξ₁ ≤ ξ₂ := by
      rw [← toOrdVal_le_iff, toOrdVal_mk]; exact Order.add_one_le_of_lt (toOrdVal_lt_iff.mpr hξ)
    rcases eq_or_lt_of_le hle_next with heq | hlt
    · dsimp only [φ]
      have : ∀ (w : lam.ord.ToType), w = next ξ₁ →
          delta (g ξ₁) (g (next ξ₁)) (hg_lt_next ξ₁).ne <
            delta (g w) (g (next w)) (hg_lt_next w).ne := fun _ hw ↦
        hw ▸ hdelta_step_lt (hg_lt_next ξ₁) (hg_lt_next (next ξ₁))
          (hg_mem _) (hg_mem _) (hg_mem _)
      exact heq ▸ this ξ₂ heq.symm
    · dsimp only [φ]
      rw [← hdelta_trans_eq (hg_lt_next ξ₁) (hg_strict hlt) (hg_mem _) (hg_mem _) (hg_mem _)]
      exact hdelta_step_lt (hg_strict hξ) (hg_lt_next ξ₂) (hg_mem _) (hg_mem _) (hg_mem _)
  have hcard_le := Cardinal.mk_le_of_injective hφ_strict.injective
  rw [Cardinal.mk_toType, Cardinal.card_ord, Cardinal.mk_toType, Cardinal.card_ord] at hcard_le
  exact hcard_le.not_gt hμ

/-- Every Ramsey cardinal is strongly inaccessible (`Cardinal.IsInaccessible`). -/
theorem IsRamsey.isInaccessible {lam : Cardinal.{u}} (hlam : lam.IsRamsey) : lam.IsInaccessible :=
  ⟨hlam.aleph0_lt, hlam.isRegular.le_cof_ord, hlam.isStrongLimit.isStrongPrelimit⟩

/-- `0` is not a Ramsey cardinal. -/
theorem not_isRamsey_zero : ¬ IsRamsey (0 : Cardinal.{u}) :=
  fun h ↦ (aleph0_pos.trans h.aleph0_lt).false

/-- `ℵ₀` is not a Ramsey cardinal. -/
theorem not_isRamsey_aleph0 : ¬ IsRamsey (ℵ₀ : Cardinal.{u}) := fun h ↦ h.aleph0_lt.false

/-- No successor cardinal `Order.succ μ` is a Ramsey cardinal. -/
theorem not_isRamsey_succ (μ : Cardinal.{u}) : ¬ IsRamsey (Order.succ μ) :=
  fun h ↦ Order.not_isSuccLimit_succ μ h.isStrongLimit.isSuccLimit

/-- `ℵ₁` is not a Ramsey cardinal. -/
theorem not_isRamsey_aleph_one : ¬ IsRamsey (aleph 1 : Cardinal.{u}) :=
  succ_aleph0 ▸ not_isRamsey_succ ℵ₀

end Ramsey

end Cardinal

namespace Set

section GenStationary

variable {A : Type*}

/-- The family of subsets `X : Set A` closed under a finitary Skolem function `F : List A → A`. -/
@[expose] def skolemClosureSets (F : List A → A) : Set (Set A) :=
  {X : Set A | ∀ u : List A, (∀ a ∈ u, a ∈ X) → F u ∈ X}

/-- Unfolding equality for `Set.skolemClosureSets`. -/
theorem skolemClosureSets_def (F : List A → A) :
    skolemClosureSets F = {X : Set A | ∀ u : List A, (∀ a ∈ u, a ∈ X) → F u ∈ X} := rfl

/-- Membership characterization for `Set.skolemClosureSets`. -/
@[simp, grind =] theorem mem_skolemClosureSets_iff {F : List A → A} {X : Set A} :
    X ∈ skolemClosureSets F ↔ ∀ u : List A, (∀ a ∈ u, a ∈ X) → F u ∈ X := Iff.rfl

/-- `Set.univ` belongs to `skolemClosureSets F` for every `F : List A → A`. -/
theorem univ_mem_skolemClosureSets (F : List A → A) :
    (Set.univ : Set A) ∈ skolemClosureSets F := fun _ _ ↦ trivial

/-- A family `C : Set (Set A)` is a *generalized club* on `Set A` if it contains
`skolemClosureSets F` for some finitary Skolem function `F : List A → A`. -/
@[expose] def IsGenClub (C : Set (Set A)) : Prop := ∃ F : List A → A, skolemClosureSets F ⊆ C

/-- Unfolding equality for `Set.IsGenClub`. -/
theorem isGenClub_def (C : Set (Set A)) :
    IsGenClub C = ∃ F : List A → A, skolemClosureSets F ⊆ C := rfl

/-- Characterization of `Set.IsGenClub`. -/
theorem isGenClub_iff {C : Set (Set A)} :
    IsGenClub C ↔ ∃ F : List A → A, skolemClosureSets F ⊆ C := Iff.rfl

/-- `skolemClosureSets F` is a generalized club for every `F : List A → A`. -/
theorem isGenClub_skolemClosureSets (F : List A → A) :
    IsGenClub (skolemClosureSets F) := ⟨F, fun _ hx ↦ hx⟩

/-- `IsGenClub` is upward closed under subset inclusion on `Set (Set A)`. -/
theorem IsGenClub.mono {C₁ C₂ : Set (Set A)} (hC₁ : IsGenClub C₁) (hsub : C₁ ⊆ C₂) :
    IsGenClub C₂ := let ⟨F, hF⟩ := hC₁; ⟨F, hF.trans hsub⟩

/-- A family `S : Set (Set A)` is *generalized stationary* on `Set A` if for every finitary Skolem
function `F : List A → A`, there exists `X ∈ S` closed under `F`. -/
@[expose] def IsGenStationary (S : Set (Set A)) : Prop :=
  ∀ F : List A → A, ∃ X ∈ S, X ∈ skolemClosureSets F

/-- Unfolding equality for `Set.IsGenStationary`. -/
theorem isGenStationary_def (S : Set (Set A)) :
    IsGenStationary S = ∀ F : List A → A, ∃ X ∈ S, X ∈ skolemClosureSets F := rfl

/-- Characterization of `Set.IsGenStationary`. -/
theorem isGenStationary_iff {S : Set (Set A)} :
    IsGenStationary S ↔ ∀ F : List A → A, ∃ X ∈ S, X ∈ skolemClosureSets F := Iff.rfl

/-- `S` is generalized stationary on `Set A` if and only if `S` meets every generalized club on
`Set A`. -/
theorem isGenStationary_iff_forall_isGenClub {S : Set (Set A)} :
    IsGenStationary S ↔ ∀ C : Set (Set A), IsGenClub C → (S ∩ C).Nonempty :=
  ⟨fun hS _ ⟨F, hF⟩ ↦ let ⟨X, hXS, hXF⟩ := hS F; ⟨X, hXS, hF hXF⟩,
    fun h F ↦ let ⟨X, hXS, hXF⟩ := h (skolemClosureSets F) (isGenClub_skolemClosureSets F)
      ⟨X, hXS, hXF⟩⟩

/-- `IsGenStationary` is upward closed under subset inclusion on `Set (Set A)`. -/
theorem IsGenStationary.mono {S₁ S₂ : Set (Set A)} (hS₁ : IsGenStationary S₁) (hsub : S₁ ⊆ S₂) :
    IsGenStationary S₂ := fun F ↦ let ⟨X, hX₁, hXF⟩ := hS₁ F; ⟨X, hsub hX₁, hXF⟩

/-- `Set.univ` is generalized stationary on `Set A`. -/
theorem isGenStationary_univ : IsGenStationary (Set.univ : Set (Set A)) :=
  fun F ↦ ⟨Set.univ, trivial, univ_mem_skolemClosureSets F⟩

/-- Every generalized club `C` on any carrier `A` is generalized stationary. -/
theorem IsGenClub.isGenStationary {C : Set (Set A)} (hC : IsGenClub C) : IsGenStationary C :=
  let ⟨F₁, hF₁⟩ := hC
  fun F₂ ↦ ⟨Set.univ, hF₁ (univ_mem_skolemClosureSets F₁), univ_mem_skolemClosureSets F₂⟩

/-- Binary intersection of generalized clubs is a generalized club (unconditionally for any `A`). -/
theorem IsGenClub.inter {C₁ C₂ : Set (Set A)} (hC₁ : IsGenClub C₁) (hC₂ : IsGenClub C₂) :
    IsGenClub (C₁ ∩ C₂) := by
  classical
  obtain ⟨F₁, hF₁⟩ := hC₁; obtain ⟨F₂, hF₂⟩ := hC₂
  by_cases hne_A : Nonempty A
  · rcases subsingleton_or_nontrivial A with hsub | hnt
    · exact ⟨F₁, fun X hX ↦ ⟨hF₁ hX, hF₂ fun u _ ↦
        (Subsingleton.elim (F₁ []) (F₂ u)) ▸ hX [] (by simp)⟩⟩
    · -- Tag `F₁` and `F₂` via prefixes `[a₀, a₀]` and `[a₀, a₁]`, forcing `a₀, a₁ ∈ X`.
      obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
      let G : List A → A
        | [] => a₀ | [x] => if x = a₀ then a₁ else a₀
        | x :: y :: u => if x = a₀ ∧ y = a₀ then F₁ u else if x = a₀ ∧ y = a₁ then F₂ u else a₀
      refine ⟨G, fun X hX ↦ ?_⟩
      have ha₀ : a₀ ∈ X := by simpa [G] using hX [] (by simp)
      have ha₁ : a₁ ∈ X := by simpa [G, ha₀] using hX [a₀] (by simpa using ha₀)
      refine ⟨hF₁ fun u hu ↦ ?_, hF₂ fun u hu ↦ ?_⟩
      · simpa [G] using hX (a₀ :: a₀ :: u)
          (List.forall_mem_cons.mpr ⟨ha₀, List.forall_mem_cons.mpr ⟨ha₀, hu⟩⟩)
      · simpa [G, hne.symm] using hX (a₀ :: a₁ :: u)
          (List.forall_mem_cons.mpr ⟨ha₀, List.forall_mem_cons.mpr ⟨ha₁, hu⟩⟩)
  · exact (not_nonempty_iff.mp hne_A).elim (F₁ [])

/-- Intersecting a generalized stationary set with a generalized club yields a generalized
stationary set. -/
theorem IsGenStationary.inter_isGenClub {S C : Set (Set A)} (hS : IsGenStationary S)
    (hC : IsGenClub C) : IsGenStationary (S ∩ C) := by
  rw [isGenStationary_iff_forall_isGenClub] at hS ⊢
  intro D hD; rw [Set.inter_assoc]; exact hS (C ∩ D) (hC.inter hD)

private def decodePrefix [DecidableEq A] (a₀ a₁ : A) : List A → Option (ℕ × List A)
  | [] => none
  | x :: xs =>
      if x = a₁ then some (0, xs)
      else if x = a₀ then (decodePrefix a₀ a₁ xs).map fun p ↦ (p.1 + 1, p.2)
      else none

private lemma decodePrefix_replicate_append [DecidableEq A] {a₀ a₁ : A} (hne : a₀ ≠ a₁)
    (n : ℕ) (u : List A) :
    decodePrefix a₀ a₁ (List.replicate n a₀ ++ a₁ :: u) = some (n, u) := by
  induction n with
  | zero => simp [decodePrefix]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, decodePrefix, ite_eq_right hne, ite_eq_left rfl, ih]
    rfl

/-- Countable intersection of generalized clubs is a generalized club (unconditionally for any
`A`). -/
theorem countable_isGenClub_iInter {C : ℕ → Set (Set A)}
    (hC : ∀ n : ℕ, IsGenClub (C n)) : IsGenClub (⋂ n : ℕ, C n) := by
  classical
  choose F hF using hC
  by_cases hne_A : Nonempty A
  · rcases subsingleton_or_nontrivial A with hsub | hnt
    · exact ⟨F 0, fun X hX ↦ Set.mem_iInter.mpr fun n ↦ hF n fun u _ ↦
        (Subsingleton.elim (F 0 []) (F n u)) ▸ hX [] (by simp)⟩
    · obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
      let G : List A → A
        | [] => a₀ | [x] => if x = a₀ then a₁ else a₀
        | w => match decodePrefix a₀ a₁ w with | some (k + 1, u) => F k u | _ => a₀
      refine ⟨G, fun X hX ↦ Set.mem_iInter.mpr fun n ↦ hF n fun u hu ↦ ?_⟩
      have ha₀ : a₀ ∈ X := by simpa [G] using hX [] (by simp)
      have ha₁ : a₁ ∈ X := by simpa [G, ha₀] using hX [a₀] (by simpa using ha₀)
      let w : List A := a₀ :: (List.replicate n a₀ ++ a₁ :: u)
      have hw_mem : ∀ z ∈ w, z ∈ X := fun z hz ↦
        (List.mem_cons.mp hz).elim (· ▸ ha₀) fun hz' ↦
          (List.mem_append.mp hz').elim (fun h ↦ (List.eq_of_mem_replicate h) ▸ ha₀)
            fun h ↦ (List.mem_cons.mp h).elim (· ▸ ha₁) (hu z)
      have hdec : decodePrefix a₀ a₁ w = some (n + 1, u) := by
        rw [show w = List.replicate (n + 1) a₀ ++ a₁ :: u by
          rw [List.replicate_succ, List.cons_append]]
        exact decodePrefix_replicate_append hne (n + 1) u
      have hGw : G w = F n u := by
        rcases heq : List.replicate n a₀ ++ a₁ :: u with _ | ⟨y, zs⟩
        · have hlen := congrArg List.length heq; simp at hlen
        · have hw_eq : w = a₀ :: y :: zs := congrArg (a₀ :: ·) heq
          rw [hw_eq] at hdec ⊢; simp [G, hdec]
      exact hGw ▸ hX w hw_mem
  · exact (not_nonempty_iff.mp hne_A).elim (F 0 [])

/-- Diagonal intersection of generalized clubs `(C a)_{a : A}` on a nonempty carrier `A`:
`{X : Set A | ∀ a ∈ X, X ∈ C a}` is a generalized club. -/
theorem isGenClub_diagInter [Nonempty A] {C : A → Set (Set A)} (hC : ∀ a : A, IsGenClub (C a)) :
    IsGenClub {X : Set A | ∀ a ∈ X, X ∈ C a} := by
  choose F hF using hC; obtain ⟨a₀⟩ := ‹Nonempty A›
  exact ⟨fun | [] => a₀ | a :: u => F a u,
    fun X hX a ha ↦ hF a fun u hu ↦ hX (a :: u) (List.forall_mem_cons.mpr ⟨ha, hu⟩)⟩

/-- **Fodor's Pressing-Down Theorem for Generalized Stationary Families on `Set A`**: if
`S : Set (Set A)` is generalized stationary and `f : Set A → A` satisfies `f X ∈ X` for all
`X ∈ S`, then there exists `a : A` such that `{X ∈ S | f X = a}` is generalized stationary. -/
theorem IsGenStationary.exists_mem_of_regressive {S : Set (Set A)} (hS : IsGenStationary S)
    {f : Set A → A} (hf : ∀ X ∈ S, f X ∈ X) :
    ∃ a : A, IsGenStationary {X ∈ S | f X = a} := by
  by_cases hne_A : Nonempty A
  · by_contra! hnot
    have hclub : ∀ a : A, IsGenClub {X : Set A | X ∈ S → f X ≠ a} := fun a ↦ by
      have hnot_stat := hnot a
      rw [isGenStationary_iff] at hnot_stat; push Not at hnot_stat
      obtain ⟨F, hF⟩ := hnot_stat; exact ⟨F, fun X hXF hXS hfa ↦ hF X ⟨hXS, hfa⟩ hXF⟩
    obtain ⟨X, hXS, hXdiag⟩ := (isGenStationary_iff_forall_isGenClub.mp hS) _
      (isGenClub_diagInter hclub)
    exact hXdiag (f X) (hf X hXS) hXS rfl
  · exact (not_nonempty_iff.mp hne_A).elim (f Set.univ)

/-- `∅` is never generalized stationary on a nonempty carrier `A`. -/
theorem not_isGenStationary_empty [Nonempty A] : ¬ IsGenStationary (∅ : Set (Set A)) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›; rintro h; obtain ⟨X, hX, -⟩ := h (fun _ ↦ a₀); exact hX

/-- `{∅}` is never generalized stationary on a nonempty carrier `A`. -/
theorem not_isGenStationary_singleton_empty [Nonempty A] :
    ¬ IsGenStationary ({(∅ : Set A)} : Set (Set A)) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›; rintro h; obtain ⟨X, hX, hXF⟩ := h (fun _ ↦ a₀)
  rw [Set.mem_singleton_iff] at hX; subst hX; exact hXF [] (by simp)

end GenStationary

end Set

namespace Cardinal

section CompletelyJonsson

open scoped ZFSet

private def skolemHull {A : Type*} (F : List A → A) (Y : Set A) : Set A :=
  ⋃ n : ℕ, (fun Z : Set A ↦ Z ∪ {x : A | ∃ u : List A, (∀ a ∈ u, a ∈ Z) ∧ F u = x})^[n] Y

private lemma subset_skolemHull {A : Type*} (F : List A → A) (Y : Set A) :
    Y ⊆ skolemHull F Y := Set.subset_iUnion (fun n : ℕ ↦
  (fun Z : Set A ↦ Z ∪ {x : A | ∃ u : List A, (∀ a ∈ u, a ∈ Z) ∧ F u = x})^[n] Y) 0

private lemma skolemHull_mono {A : Type*} (F : List A → A) {Y₁ Y₂ : Set A} (hsub : Y₁ ⊆ Y₂) :
    skolemHull F Y₁ ⊆ skolemHull F Y₂ := Set.iUnion_mono fun n ↦ by
  induction n with
  | zero => exact hsub
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact Set.union_subset_union ih fun _ ⟨u, hu, hFu⟩ ↦ ⟨u, fun a ha ↦ ih (hu a ha), hFu⟩

private lemma skolemHull_mem_skolemClosureSets {A : Type*} (F : List A → A) (Y : Set A) :
    skolemHull F Y ∈ Set.skolemClosureSets F := by
  let step (Z : Set A) : Set A := Z ∪ {x : A | ∃ u : List A, (∀ a ∈ u, a ∈ Z) ∧ F u = x}
  have hmono : Monotone (fun n : ℕ ↦ step^[n] Y) := monotone_nat_of_le_succ fun n ↦ by
    rw [Function.iterate_succ_apply']; exact Set.subset_union_left
  intro u hu
  have hlist : ∀ v : List A, (∀ a ∈ v, a ∈ skolemHull F Y) →
      ∃ N : ℕ, ∀ a ∈ v, a ∈ step^[N] Y := by
    intro v hv; induction v with
    | nil => exact ⟨0, by simp⟩
    | cons a us ih =>
      obtain ⟨N₁, ha⟩ := Set.mem_iUnion.mp (hv a List.mem_cons_self)
      obtain ⟨N₂, hus⟩ := ih fun b hb ↦ hv b (List.mem_cons_of_mem a hb)
      exact ⟨max N₁ N₂, fun b hb ↦ (List.mem_cons.mp hb).elim
        (fun h ↦ h ▸ hmono (le_max_left _ _) ha) fun h ↦ hmono (le_max_right _ _) (hus b h)⟩
  obtain ⟨N, huN⟩ := hlist u hu; refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
  rw [Function.iterate_succ_apply']; exact Set.mem_union_right _ ⟨u, huN, rfl⟩

private lemma countable_skolemHull {A : Type*} (F : List A → A) {Y : Set A}
    (hY : Y.Countable) : (skolemHull F Y).Countable := by
  let step (Z : Set A) : Set A := Z ∪ {x : A | ∃ u : List A, (∀ a ∈ u, a ∈ Z) ∧ F u = x}
  refine Set.countable_iUnion fun n ↦ ?_
  induction n with
  | zero => exact hY
  | succ n ih =>
    rw [Function.iterate_succ_apply']; have : Countable (step^[n] Y) := ih.to_subtype
    refine ih.union
      ((Set.countable_range (fun w : List (step^[n] Y) ↦ F (w.map Subtype.val))).mono ?_)
    rintro _ ⟨u, hu, rfl⟩
    have hex : ∀ v : List A, (∀ a ∈ v, a ∈ step^[n] Y) →
        ∃ w : List (step^[n] Y), w.map Subtype.val = v := by
      intro v hv; induction v with
      | nil => exact ⟨[], rfl⟩
      | cons a vs ihv =>
        obtain ⟨w, hw⟩ := ihv fun b hb ↦ hv b (List.mem_cons_of_mem a hb)
        exact ⟨⟨a, hv a List.mem_cons_self⟩ :: w, congrArg (a :: ·) hw⟩
    obtain ⟨w, rfl⟩ := hex u hu; exact ⟨w, rfl⟩

private lemma skolemHull_union_eq_biUnion_finset {A : Type*} (F : List A → A) (M I : Set A) :
    skolemHull F (M ∪ I) =
      ⋃ (s : Finset A) (_ : (s : Set A) ⊆ I), skolemHull F (M ∪ (s : Set A)) := by
  classical
  let R : Set A := ⋃ (s : Finset A) (_ : (s : Set A) ⊆ I), skolemHull F (M ∪ (s : Set A))
  refine Set.Subset.antisymm ?_
    (Set.iUnion₂_subset fun s hs ↦ skolemHull_mono F (Set.union_subset_union_right M hs))
  have hMI_sub : M ∪ I ⊆ R := by
    rintro x (hxM | hxI)
    · exact Set.mem_iUnion₂.mpr ⟨∅, by simp, subset_skolemHull F _ (Set.mem_union_left _ hxM)⟩
    · exact Set.mem_iUnion₂.mpr ⟨{x}, by simpa using hxI,
        subset_skolemHull F _ (Set.mem_union_right _ (by simp))⟩
  have hR_closed : R ∈ Set.skolemClosureSets F := fun u hu ↦ by
    have hex : ∃ s : Finset A, (s : Set A) ⊆ I ∧
        ∀ a ∈ u, a ∈ skolemHull F (M ∪ (s : Set A)) := by
      induction u with
      | nil => exact ⟨∅, by simp, by simp⟩
      | cons a us ih =>
        obtain ⟨s₁, hs₁I, ha⟩ := Set.mem_iUnion₂.mp (hu a List.mem_cons_self)
        obtain ⟨s₂, hs₂I, hus⟩ := ih fun b hb ↦ hu b (List.mem_cons_of_mem a hb)
        exact ⟨s₁ ∪ s₂, by rw [Finset.coe_union]; exact Set.union_subset hs₁I hs₂I, fun b hb ↦
          (List.mem_cons.mp hb).elim
            (fun h ↦ h ▸ skolemHull_mono F (Set.union_subset_union_right M (by simp)) ha)
            fun h ↦ skolemHull_mono F (Set.union_subset_union_right M (by simp)) (hus b h)⟩
    obtain ⟨s, hsI, hus⟩ := hex
    exact Set.mem_iUnion₂.mpr ⟨s, hsI, skolemHull_mem_skolemClosureSets F _ u hus⟩
  refine Set.iUnion_subset fun n ↦ ?_
  induction n with
  | zero => exact hMI_sub
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Set.union_subset ih fun _ ⟨u, hu, hFu⟩ ↦ hFu ▸ hR_closed u fun a ha ↦ ih (hu a ha)

/-- A cardinal `lam` is *completely Jónsson* if `aleph 1 < lam` and for every uncountable regular
cardinal `θ < lam` and every stationary family `S` in `Set.CountableSubset (H_ θ : Set ZFSet.{u})`,
the family of subsets `X : Set (V_ lam.ord : Set ZFSet.{u})` whose trace on `H_ θ` belongs to `S`
and whose intersection with `lam.ord.toZFSet` has cardinality `lam` is generalized stationary on
`V_ lam.ord`. -/
@[expose] def IsCompletelyJonsson (lam : Cardinal.{u}) : Prop :=
  aleph 1 < lam ∧ ∀ θ : Cardinal.{u}, ℵ₀ < θ → θ < lam → θ.IsRegular →
    ∀ S : Set (Set.CountableSubset (H_ θ : Set ZFSet.{u})),
      Set.CountableSubset.IsStationary S → Set.IsGenStationary
        {X : Set (V_ lam.ord : Set ZFSet.{u}) |
          (∃ hcnt : {z : (H_ θ : Set ZFSet.{u}) | ∃ hV : z.1 ∈ V_ lam.ord,
              (⟨z.1, hV⟩ : (V_ lam.ord : Set ZFSet.{u})) ∈ X}.Countable,
            (⟨_, hcnt⟩ : Set.CountableSubset (H_ θ : Set ZFSet.{u})) ∈ S) ∧
          #{x : (V_ lam.ord : Set ZFSet.{u}) // x ∈ X ∧ x.1 ∈ lam.ord.toZFSet} =
            Cardinal.lift.{u + 1, u} lam}

/-- Unfolding equality for `Cardinal.IsCompletelyJonsson`. -/
theorem isCompletelyJonsson_def (lam : Cardinal.{u}) :
    IsCompletelyJonsson lam = (aleph 1 < lam ∧
      ∀ θ : Cardinal.{u}, ℵ₀ < θ → θ < lam → θ.IsRegular →
        ∀ S : Set (Set.CountableSubset (H_ θ : Set ZFSet.{u})),
          Set.CountableSubset.IsStationary S → Set.IsGenStationary
            {X : Set (V_ lam.ord : Set ZFSet.{u}) |
              (∃ hcnt : {z : (H_ θ : Set ZFSet.{u}) | ∃ hV : z.1 ∈ V_ lam.ord,
                  (⟨z.1, hV⟩ : (V_ lam.ord : Set ZFSet.{u})) ∈ X}.Countable,
                (⟨_, hcnt⟩ : Set.CountableSubset (H_ θ : Set ZFSet.{u})) ∈ S) ∧
              #{x : (V_ lam.ord : Set ZFSet.{u}) // x ∈ X ∧ x.1 ∈ lam.ord.toZFSet} =
                Cardinal.lift.{u + 1, u} lam}) := rfl

/-- Characterization of `Cardinal.IsCompletelyJonsson`. -/
theorem isCompletelyJonsson_iff {lam : Cardinal.{u}} :
    lam.IsCompletelyJonsson ↔ aleph 1 < lam ∧
      ∀ θ : Cardinal.{u}, ℵ₀ < θ → θ < lam → θ.IsRegular →
        ∀ S : Set (Set.CountableSubset (H_ θ : Set ZFSet.{u})),
          Set.CountableSubset.IsStationary S → Set.IsGenStationary
            {X : Set (V_ lam.ord : Set ZFSet.{u}) |
              (∃ hcnt : {z : (H_ θ : Set ZFSet.{u}) | ∃ hV : z.1 ∈ V_ lam.ord,
                  (⟨z.1, hV⟩ : (V_ lam.ord : Set ZFSet.{u})) ∈ X}.Countable,
                (⟨_, hcnt⟩ : Set.CountableSubset (H_ θ : Set ZFSet.{u})) ∈ S) ∧
              #{x : (V_ lam.ord : Set ZFSet.{u}) // x ∈ X ∧ x.1 ∈ lam.ord.toZFSet} =
                Cardinal.lift.{u + 1, u} lam} := Iff.rfl

/-- Every completely Jónsson cardinal is strictly greater than `ℵ₁` (`aleph 1 < lam`). -/
theorem IsCompletelyJonsson.aleph_one_lt {lam : Cardinal.{u}} (h : lam.IsCompletelyJonsson) :
    aleph 1 < lam := h.1

/-- Every completely Jónsson cardinal is uncountable (`ℵ₀ < lam`). -/
theorem IsCompletelyJonsson.aleph0_lt {lam : Cardinal.{u}} (h : lam.IsCompletelyJonsson) :
    ℵ₀ < lam := aleph0_lt_aleph_one.trans h.1

/-- `0` is not completely Jónsson. -/
theorem not_isCompletelyJonsson_zero : ¬ IsCompletelyJonsson (0 : Cardinal.{u}) :=
  fun h ↦ (aleph0_pos.trans h.aleph0_lt).false

/-- `ℵ₀` is not completely Jónsson. -/
theorem not_isCompletelyJonsson_aleph0 : ¬ IsCompletelyJonsson (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ h.aleph0_lt.false

/-- `ℵ₁` is not completely Jónsson. -/
theorem not_isCompletelyJonsson_aleph_one : ¬ IsCompletelyJonsson (aleph 1 : Cardinal.{u}) :=
  fun h ↦ h.aleph_one_lt.false

/-- **Every Ramsey Cardinal is Completely Jónsson** (Larson, *The Stationary Tower*, Remark 2.3.3):
for any Ramsey cardinal `lam`, any uncountable regular `θ < lam`, and any stationary subset `S` of
`Set.CountableSubset (H_ θ : Set ZFSet.{u})`, the family of subsets `X ⊆ V_ lam.ord` with trace in
`S` and `#(X ∩ lam) = lam` is generalized stationary. -/
theorem IsRamsey.isCompletelyJonsson {lam : Cardinal.{u}} (hlam : lam.IsRamsey) :
    lam.IsCompletelyJonsson := by
  classical
  have hlam_gt1 : aleph 1 < lam :=
    lt_of_le_of_ne (aleph_one_le_iff.mpr hlam.aleph0_lt) fun h ↦ not_isRamsey_aleph_one (h ▸ hlam)
  refine ⟨hlam_gt1, fun θ hθ_unc hθ_lt _ S hS F ↦ ?_⟩
  -- Step 1: Embed `H_ θ` and `lam.ord.ToType` into `V_ lam.ord` and bound profile colors `< lam`.
  let A := (V_ lam.ord : Set ZFSet.{u}); let B := (H_ θ : Set ZFSet.{u})
  have hB_sub_V : H_ θ ⊆ V_ lam.ord := (ZFSet.hereditarilyLt_subset_vonNeumann_ord θ).trans
    (ZFSet.vonNeumann_subset_of_le (Cardinal.ord_le_ord.mpr hθ_lt.le))
  let embB (z : B) : A := ⟨z.1, hB_sub_V z.2⟩
  have hembB_inj : Function.Injective embB :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : A → ZFSet.{u}) h)
  have hord_mem_V : ∀ ξ : lam.ord.ToType, (toOrdVal ξ).toZFSet ∈ V_ lam.ord := fun ξ ↦ by
    rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact toOrdVal_lt ξ
  let embOrd (ξ : lam.ord.ToType) : A := ⟨(toOrdVal ξ).toZFSet, hord_mem_V ξ⟩
  have hembOrd_inj : Function.Injective embOrd := fun _ _ h ↦
    (Ordinal.ToType.mk (o := lam.ord)).symm.injective <|
      Subtype.ext (Ordinal.toZFSet_injective (congrArg (Subtype.val : A → ZFSet.{u}) h))
  let BS : Type u := Shrink.{u} (H_ θ); let eBS : B ≃ BS := equivShrink.{u} (H_ θ)
  have hBS_card : #BS = (H_ θ).card := rfl
  have hHθ_card_lt : (H_ θ).card < lam := by
    rw [ZFSet.card_hereditarilyLt hθ_unc.le]
    exact (ciSup_le' fun μ : Set.Iio θ ↦ Cardinal.power_le_power_left two_ne_zero μ.2.le).trans_lt
      (hlam.isStrongLimit.isStrongPrelimit hθ_lt)
  have hBS_inf : Infinite BS := by
    rw [← Cardinal.aleph0_le_mk_iff, hBS_card]
    simpa [ZFSet.card_hereditarilyLt_aleph0] using
      ZFSet.card_mono (ZFSet.hereditarilyLt_mono hθ_unc.le)
  have hColor_lt : #(Finset BS → Set BS) < lam := by
    rw [Cardinal.mk_arrow, Cardinal.mk_set, Cardinal.mk_finset_of_infinite BS, hBS_card]
    simp only [Cardinal.lift_id]
    rw [← Cardinal.power_mul,
      Cardinal.mul_eq_self (hBS_card ▸ Cardinal.aleph0_le_mk_iff.mpr hBS_inf)]
    exact hlam.isStrongLimit.isStrongPrelimit hHθ_card_lt
  -- Step 2: Color `[lam.ord.ToType]^<ω` by `H_ θ`-trace profiles and extract a homogeneous `H`.
  let traceMap (s : Finset lam.ord.ToType) (a : Finset BS) : Set BS :=
    {y : BS | embB (eBS.symm y) ∈
      skolemHull F ((embB '' (eBS.symm '' (a : Set BS))) ∪ (embOrd '' (s : Set lam.ord.ToType)))}
  obtain ⟨H, hHcard, hHmono⟩ := hlam.exists_homogeneous_of_card_lt hColor_lt traceMap
  choose profile hprofile using hHmono
  obtain ⟨eH⟩ := exists_orderEmbedding_of_card_eq hHcard
  let canonFinset (n : ℕ) : Finset lam.ord.ToType :=
    (Finset.range n).image fun k : ℕ ↦ (eH (mkOrdVal (k : Ordinal.{u})
      (natCast_lt_ord_of_aleph0_lt hlam.1 k))).1
  have hcanon_sub : ∀ n, (canonFinset n : Set lam.ord.ToType) ⊆ H := fun n x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact (eH _).2
  have hcanon_card : ∀ n, (canonFinset n).card = n := fun n ↦ by
    rw [Finset.card_image_of_injective, Finset.card_range]
    refine StrictMono.injective fun i j hij ↦ ((Subtype.strictMono_coe _).comp eH.strictMono) ?_
    rw [← toOrdVal_lt_iff, toOrdVal_mk, toOrdVal_mk]; exact Nat.cast_lt.mpr hij
  have hprofile_cnt : ∀ (n : ℕ) (a : Finset BS), (eBS.symm '' profile n a).Countable := fun n a ↦ by
    rw [(hprofile n (canonFinset n) (hcanon_sub n) (hcanon_card n)).symm]
    exact Set.Countable.image ((countable_skolemHull F <|
      ((a.finite_toSet.image eBS.symm).image embB).countable.union
        ((canonFinset n).finite_toSet.image embOrd).countable).preimage
      (hembB_inj.comp eBS.symm.injective)) eBS.symm
  -- Step 3: Pick `M ∈ S` closed under the homogeneous trace profiles and inflate to `X`.
  let hSkol (u : List B) : Set.CountableSubset B :=
    ⟨⋃ n : ℕ, eBS.symm '' profile n (u.map eBS).toFinset,
      Set.countable_iUnion fun n ↦ hprofile_cnt n _⟩
  obtain ⟨M, hMS, hM_closed⟩ := hS (Set.CountableSubset.skolemClosedSet hSkol)
    (Set.CountableSubset.isClub_skolemClosedSet hSkol)
  let X : Set A := skolemHull F ((embB '' (M : Set B)) ∪ (embOrd '' H))
  refine ⟨X, ⟨?_, ?_⟩, skolemHull_mem_skolemClosureSets F _⟩
  · have htrace_eq : {z : B | ∃ hV : z.1 ∈ V_ lam.ord, (⟨z.1, hV⟩ : A) ∈ X} = (M : Set B) := by
      ext z
      refine ⟨fun ⟨_, hzX⟩ ↦ ?_, fun hzM ↦ ⟨hB_sub_V z.2, subset_skolemHull F _
        (Set.mem_union_left _ (Set.mem_image_of_mem embB hzM))⟩⟩
      dsimp only [X] at hzX; rw [skolemHull_union_eq_biUnion_finset, Set.mem_iUnion₂] at hzX
      obtain ⟨sA, hsA, hz_sA⟩ := hzX
      choose preOrd hpreOrd_mem hpreOrd_eq using fun x : sA ↦ hsA x.2
      let s : Finset lam.ord.ToType := sA.attach.image preOrd
      have hs_sub : (s : Set lam.ord.ToType) ⊆ H := fun ξ hξ ↦ by
        rcases Finset.mem_image.mp hξ with ⟨x, _, rfl⟩; exact hpreOrd_mem x
      have hsA_sub : (sA : Set A) ⊆ embOrd '' (s : Set lam.ord.ToType) := fun w hw ↦
        ⟨preOrd ⟨w, hw⟩,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩),
          hpreOrd_eq ⟨w, hw⟩⟩
      have hz_s : embB z ∈ skolemHull F ((embOrd '' (s : Set lam.ord.ToType)) ∪
          (embB '' (M : Set B))) := by
        rw [Set.union_comm]; exact skolemHull_mono F (Set.union_subset_union_right _ hsA_sub) hz_sA
      rw [skolemHull_union_eq_biUnion_finset, Set.mem_iUnion₂] at hz_s
      obtain ⟨tA, htA, hz_tA⟩ := hz_s
      choose preB hpreB_mem hpreB_eq using fun x : tA ↦ htA x.2
      let u : List B := tA.attach.toList.map preB
      have hu_mem : ∀ b ∈ u, b ∈ M := fun b hb ↦ by
        rcases List.mem_map.mp hb with ⟨x, _, rfl⟩; exact hpreB_mem x
      let a : Finset BS := (u.map eBS).toFinset
      have htA_sub : (tA : Set A) ⊆ embB '' (eBS.symm '' (a : Set BS)) := fun w hw ↦
        ⟨preB ⟨w, hw⟩, ⟨eBS (preB ⟨w, hw⟩), List.mem_toFinset.mpr (List.mem_map_of_mem
          (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ _)))),
          eBS.symm_apply_apply _⟩, hpreB_eq ⟨w, hw⟩⟩
      have hz_trace : eBS z ∈ traceMap s a := by
        refine Set.mem_ofPred_eq.mpr ?_; rw [eBS.symm_apply_apply, Set.union_comm]
        exact skolemHull_mono F (Set.union_subset_union_right _ htA_sub) hz_tA
      have hz_prof : eBS z ∈ profile s.card a := (hprofile s.card s hs_sub rfl) ▸ hz_trace
      exact hM_closed u hu_mem <|
        (show z ∈ ⋃ n : ℕ, eBS.symm '' profile n a from
          Set.mem_iUnion.mpr ⟨s.card, eBS z, hz_prof, eBS.symm_apply_apply z⟩)
    refine ⟨htrace_eq.symm ▸ M.countable_coe, ?_⟩
    have hsub_eq : (⟨_, htrace_eq.symm ▸ M.countable_coe⟩ : Set.CountableSubset B) = M :=
      SetLike.ext' htrace_eq
    rwa [hsub_eq]
  · -- Step 4: Verify `#(X ∩ lam.ord.toZFSet) = lift lam` via `embOrd '' H`.
    refine le_antisymm ?_ ?_
    · have hle_ord : #{x : A // x ∈ X ∧ x.1 ∈ lam.ord.toZFSet} ≤ #(lam.ord.toZFSet) :=
        Cardinal.mk_le_of_injective (f := fun x ↦ (⟨x.1.1, x.2.2⟩ : lam.ord.toZFSet)) fun _ _ hxy ↦
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : lam.ord.toZFSet → ZFSet.{u}) hxy))
      rwa [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet, Cardinal.card_ord] at hle_ord
    · rw [show Cardinal.lift.{u + 1, u} lam = #(ULift.{u + 1} H) by rw [Cardinal.mk_uLift, hHcard]]
      refine Cardinal.mk_le_of_injective
        (f := fun y : ULift.{u + 1} H ↦
          ⟨embOrd y.down.1,
            ⟨subset_skolemHull F _ (Set.mem_union_right _ ⟨y.down.1, y.down.2, rfl⟩),
              Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrdVal_lt y.down.1)⟩⟩) fun _ _ h ↦
        ULift.ext (Subtype.ext (hembOrd_inj (congrArg Subtype.val h)))

private lemma card_traceOrd_eq {lam : Cardinal.{u}} {X : Set (V_ lam.ord : Set ZFSet.{u})}
    (hX_card : #{x : (V_ lam.ord : Set ZFSet.{u}) // x ∈ X ∧ x.1 ∈ lam.ord.toZFSet} =
      Cardinal.lift.{u + 1, u} lam) :
    #{ξ : lam.ord.ToType | ∃ hV : (toOrdVal ξ).toZFSet ∈ V_ lam.ord,
      (⟨(toOrdVal ξ).toZFSet, hV⟩ : (V_ lam.ord : Set ZFSet.{u})) ∈ X} = lam := by
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq (by rw [mk_toType, card_ord])) ?_
  rw [← Cardinal.lift_le.{u + 1}, ← hX_card, ← Cardinal.mk_uLift]
  refine Cardinal.mk_le_of_injective (f := fun x ↦ ?_) fun x₁ x₂ h ↦ ?_
  · have hβ := Classical.choose_spec (Ordinal.mem_toZFSet_iff.mp x.2.2)
    refine ULift.up ⟨mkOrdVal _ hβ.1, ?_⟩
    change ∃ hV : (toOrdVal (mkOrdVal _ hβ.1)).toZFSet ∈ V_ lam.ord,
      (⟨(toOrdVal (mkOrdVal _ hβ.1)).toZFSet, hV⟩ : (V_ lam.ord : Set ZFSet.{u})) ∈ X
    rw [toOrdVal_mk hβ.1, hβ.2]; exact ⟨x.1.2, x.2.1⟩
  · have hβ₁ := Classical.choose_spec (Ordinal.mem_toZFSet_iff.mp x₁.2.2)
    have hβ₂ := Classical.choose_spec (Ordinal.mem_toZFSet_iff.mp x₂.2.2)
    have hord_eq : Classical.choose (Ordinal.mem_toZFSet_iff.mp x₁.2.2) =
        Classical.choose (Ordinal.mem_toZFSet_iff.mp x₂.2.2) := by
      simpa using congrArg toOrdVal (congrArg (fun w ↦ w.down.1) h)
    exact Subtype.ext (Subtype.ext
      (hβ₁.2.symm.trans ((congrArg Ordinal.toZFSet hord_eq).trans hβ₂.2)))

/-- Every completely Jónsson cardinal is Jónsson: for every finitary function
`F : List lam.ord.ToType → lam.ord.ToType`, there exists a proper `F`-closed subset
`X ⊂ Set.univ` of `lam.ord.ToType` of cardinality `lam`. -/
theorem IsCompletelyJonsson.exists_ssubset_skolemClosureSets {lam : Cardinal.{u}}
    (hlam : lam.IsCompletelyJonsson) (F : List lam.ord.ToType → lam.ord.ToType) :
    ∃ X : Set lam.ord.ToType, X ⊂ Set.univ ∧ #X = lam ∧ X ∈ Set.skolemClosureSets F := by
  classical
  let A := (V_ lam.ord : Set ZFSet.{u}); let B := (H_ (aleph 1 : Cardinal.{u}) : Set ZFSet.{u})
  have hord_mem_V : ∀ ξ : lam.ord.ToType, (toOrdVal ξ).toZFSet ∈ V_ lam.ord := fun ξ ↦ by
    rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact toOrdVal_lt ξ
  let embOrd (ξ : lam.ord.ToType) : A := ⟨(toOrdVal ξ).toZFSet, hord_mem_V ξ⟩
  let decode (a : A) : lam.ord.ToType :=
    if h : a.1 ∈ lam.ord.toZFSet then
      mkOrdVal (Classical.choose (Ordinal.mem_toZFSet_iff.mp h))
        (Classical.choose_spec (Ordinal.mem_toZFSet_iff.mp h)).1
    else mkOrdVal 0 (Cardinal.ord_pos.mpr (aleph0_pos.trans hlam.aleph0_lt))
  have hdecode_emb : ∀ ξ : lam.ord.ToType, decode (embOrd ξ) = ξ := fun ξ ↦ by
    have hmem : (embOrd ξ).1 ∈ lam.ord.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrdVal_lt ξ)
    dsimp only [decode]; rw [dite_eq_left hmem]
    have hspec := Classical.choose_spec (Ordinal.mem_toZFSet_iff.mp hmem)
    have hord_eq : Classical.choose (Ordinal.mem_toZFSet_iff.mp hmem) = toOrdVal ξ :=
      Ordinal.toZFSet_injective hspec.2
    exact (Ordinal.ToType.mk (o := lam.ord)).symm.injective
      (Subtype.ext (by simp [hord_eq, toOrdVal]))
  let FV (u : List A) : A := embOrd (F (u.map decode))
  have hS_stat : Set.CountableSubset.IsStationary (Set.univ : Set (Set.CountableSubset B)) :=
    (Set.CountableSubset.isClub_Ici ⊥).isStationary.mono (Set.subset_univ _)
  obtain ⟨X, ⟨⟨hX_cnt, _⟩, hX_card⟩, hXF⟩ := hlam.2 (aleph 1) aleph0_lt_aleph_one
    hlam.aleph_one_lt isRegular_aleph_one Set.univ hS_stat FV
  let Xord : Set lam.ord.ToType :=
    {ξ : lam.ord.ToType |
      ∃ hV : (toOrdVal ξ).toZFSet ∈ V_ lam.ord, (⟨(toOrdVal ξ).toZFSet, hV⟩ : A) ∈ X}
  refine ⟨Xord, ⟨Set.subset_univ _, fun huniv ↦ ?_⟩, card_traceOrd_eq hX_card, fun u hu ↦ ?_⟩
  · have hω₁_lt : (aleph 1 : Cardinal.{u}).ord < lam.ord :=
      Cardinal.ord_lt_ord.mpr hlam.aleph_one_lt
    have hmem_H : ∀ i : (aleph 1 : Cardinal.{u}).ord.ToType,
        (toOrdVal i).toZFSet ∈ H_ (aleph 1 : Cardinal.{u}) := fun i ↦ by
      rw [ZFSet.mem_hereditarilyLt_iff,
        (ZFSet.isOrdinal_toZFSet _).isTransitive.transitiveClosure_eq, Ordinal.card_toZFSet]
      exact Cardinal.lt_ord.mp (toOrdVal_lt i)
    let hitB (i : (aleph 1 : Cardinal.{u}).ord.ToType) :
        {z : B | ∃ hV : z.1 ∈ V_ lam.ord, (⟨z.1, hV⟩ : A) ∈ X} := by
      have hξ := huniv (Set.mem_univ (mkOrdVal (toOrdVal i) ((toOrdVal_lt i).trans hω₁_lt)))
      refine ⟨⟨(toOrdVal i).toZFSet, hmem_H i⟩, ?_⟩
      simpa [Xord] using hξ
    have hhitB_inj : Function.Injective hitB := fun i j hij ↦ by
      have hord_eq : toOrdVal i = toOrdVal j :=
        Ordinal.toZFSet_injective (congrArg (fun q ↦ q.1.1) hij)
      exact (Ordinal.ToType.mk (o := (aleph 1 : Cardinal.{u}).ord)).symm.injective
        (Subtype.ext hord_eq)
    have : Countable {z : B | ∃ hV : z.1 ∈ V_ lam.ord, (⟨z.1, hV⟩ : A) ∈ X} := hX_cnt.to_subtype
    have hcnt_dom : Countable (aleph 1 : Cardinal.{u}).ord.ToType := hhitB_inj.countable
    have hle_aleph0 : #(aleph 1 : Cardinal.{u}).ord.ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0
    rw [Cardinal.mk_toType, Cardinal.card_ord] at hle_aleph0
    exact hle_aleph0.not_gt Cardinal.aleph0_lt_aleph_one
  · have huX : ∀ a ∈ u.map embOrd, a ∈ X := by
      intro a ha; rcases List.mem_map.mp ha with ⟨ξ, hξ, rfl⟩
      obtain ⟨_, hξX⟩ := hu ξ hξ; exact hξX
    have hres : FV (u.map embOrd) ∈ X := hXF (u.map embOrd) huX
    have hmap : (u.map embOrd).map decode = u := by
      rw [List.map_map]; exact List.map_id'' hdecode_emb u
    refine ⟨hord_mem_V (F u), ?_⟩
    simpa [FV, hmap] using hres

/-- Negative witness at a successor of a regular cardinal: for every regular cardinal `θ`
(including `θ = ℵ₀`), `Order.succ θ` is not completely Jónsson. -/
theorem not_isCompletelyJonsson_succ_of_isRegular {θ : Cardinal.{u}}
    (hθ_reg : θ.IsRegular) : ¬ IsCompletelyJonsson (Order.succ θ) := by
  rcases eq_or_lt_of_le hθ_reg.aleph0_le with rfl | hθ_unc
  · rw [succ_aleph0]; exact not_isCompletelyJonsson_aleph_one
  classical
  intro hCJ
  -- Step 1: Encode injections `g_α : α ↪ θ.ord` in `V_ (succ θ).ord` via a binary Skolem map `F`.
  let lam := Order.succ θ; have hθ_lt : θ < lam := Order.lt_succ θ
  let A := (V_ lam.ord : Set ZFSet.{u}); let B := (H_ θ : Set ZFSet.{u})
  have hB_sub_V : H_ θ ⊆ V_ lam.ord := (ZFSet.hereditarilyLt_subset_vonNeumann_ord θ).trans
    (ZFSet.vonNeumann_subset_of_le (Cardinal.ord_le_ord.mpr hθ_lt.le))
  have h0_mem_V : (∅ : ZFSet.{u}) ∈ V_ lam.ord :=
    hB_sub_V (ZFSet.empty_mem_hereditarilyLt hθ_unc.le)
  have hθ_sub_B : θ.ord.toZFSet ⊆ H_ θ := fun z hz ↦ by
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    rw [ZFSet.mem_hereditarilyLt_iff,
      (ZFSet.isOrdinal_toZFSet β).isTransitive.transitiveClosure_eq, Ordinal.card_toZFSet]
    exact Cardinal.lt_ord.mp hβ
  have hex_inj : ∀ x : A, x.1 ∈ lam.ord.toZFSet →
      ∃ g : {y : A // y.1 ∈ x.1} → {z : ZFSet.{u} // z ∈ θ.ord.toZFSet},
        Function.Injective g := fun x hx ↦ by
    obtain ⟨α, hα, hx_eq⟩ := Ordinal.mem_toZFSet_iff.mp hx
    have hcard_le : #{y : A // y.1 ∈ x.1} ≤ #(θ.ord.toZFSet) := by
      have h1 : #{y : A // y.1 ∈ x.1} ≤ #(α.toZFSet) :=
        Cardinal.mk_le_of_injective
          (f := fun y ↦ (⟨y.1.1, by rw [hx_eq]; exact y.2⟩ : α.toZFSet)) fun _ _ h ↦
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : α.toZFSet → ZFSet.{u}) h))
      refine h1.trans ?_
      rw [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, Cardinal.lift_le,
        Ordinal.card_toZFSet, Ordinal.card_toZFSet, Cardinal.card_ord]
      exact Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hα)
    obtain ⟨g⟩ := (Cardinal.le_def _ _).mp hcard_le; exact ⟨g, g.injective⟩
  choose gInj hgInj using fun (x : {x : A // x.1 ∈ lam.ord.toZFSet}) ↦ hex_inj x.1 x.2
  let F : List A → A
    | [x, y] =>
        if h : x.1 ∈ lam.ord.toZFSet ∧ y.1 ∈ x.1 then
          let z := gInj ⟨x, h.1⟩ ⟨y, h.2⟩
          ⟨z.1, hB_sub_V (hθ_sub_B z.2)⟩
        else ⟨∅, h0_mem_V⟩
    | _ => ⟨∅, h0_mem_V⟩
  -- Step 2: Apply `hCJ` to `Set.univ` at `θ` to obtain an `F`-closed `X` with `|X ∩ lam| = lam`.
  have hS_stat : Set.CountableSubset.IsStationary (Set.univ : Set (Set.CountableSubset B)) :=
    (Set.CountableSubset.isClub_Ici ⊥).isStationary.mono (Set.subset_univ _)
  obtain ⟨X, ⟨⟨hX_cnt, _⟩, hX_card⟩, hXF⟩ := hCJ.2 θ hθ_unc hθ_lt hθ_reg Set.univ hS_stat F
  let Xord : Set lam.ord.ToType :=
    {ξ : lam.ord.ToType |
      ∃ hV : (toOrdVal ξ).toZFSet ∈ V_ lam.ord, (⟨(toOrdVal ξ).toZFSet, hV⟩ : A) ∈ X}
  have hXord_card : #Xord = lam := card_traceOrd_eq hX_card
  -- Step 3: Embed `ω₁` into `Xord`, injecting `ω₁` into the countable trace `X ∩ H_ θ`.
  obtain ⟨e⟩ := exists_orderEmbedding_of_card_eq hXord_card
  have hω₁_lt : (aleph 1 : Cardinal.{u}).ord < lam.ord :=
    Cardinal.ord_lt_ord.mpr ((Cardinal.aleph_one_le_iff.mpr hθ_unc).trans_lt hθ_lt)
  let topPt : lam.ord.ToType := (e (mkOrdVal (aleph 1 : Cardinal.{u}).ord hω₁_lt)).1
  obtain ⟨htop_V, htop_X⟩ := (e (mkOrdVal (aleph 1 : Cardinal.{u}).ord hω₁_lt)).2
  let xTop : A := ⟨(toOrdVal topPt).toZFSet, htop_V⟩
  have hxTop_ord : xTop.1 ∈ lam.ord.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrdVal_lt topPt)
  let subPt (i : (aleph 1 : Cardinal.{u}).ord.ToType) : lam.ord.ToType :=
    (e (mkOrdVal (toOrdVal i) ((toOrdVal_lt i).trans hω₁_lt))).1
  have hsub_lt : StrictMono subPt := fun i j hij ↦ by
    refine ((Subtype.strictMono_coe _).comp e.strictMono) ?_
    rw [← toOrdVal_lt_iff, toOrdVal_mk, toOrdVal_mk]; exact toOrdVal_lt_iff.mpr hij
  have hsub_mem : ∀ i, subPt i ∈ Xord := fun _ ↦ (e _).2
  let ySub (i : (aleph 1 : Cardinal.{u}).ord.ToType) : A :=
    ⟨(toOrdVal (subPt i)).toZFSet, (hsub_mem i).choose⟩
  have hy_in_xTop : ∀ i, (ySub i).1 ∈ xTop.1 := fun i ↦ by
    refine Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrdVal_lt_iff.mpr ?_)
    refine ((Subtype.strictMono_coe _).comp e.strictMono) ?_
    rw [← toOrdVal_lt_iff, toOrdVal_mk, toOrdVal_mk]; exact toOrdVal_lt i
  let hitB (i : (aleph 1 : Cardinal.{u}).ord.ToType) :
      {z : B | ∃ hV : z.1 ∈ V_ lam.ord, (⟨z.1, hV⟩ : A) ∈ X} := by
    let valA : A := F [xTop, ySub i]
    have hvalX : valA ∈ X := hXF [xTop, ySub i] fun a ha ↦
      (List.mem_cons.mp ha).elim (· ▸ htop_X) fun h ↦
        (List.mem_cons.mp h).elim (· ▸ (hsub_mem i).choose_spec) (by intro hc; cases hc)
    have hval_in_B : valA.1 ∈ H_ θ := by
      dsimp only [valA, F]; rw [dite_eq_left ⟨hxTop_ord, hy_in_xTop i⟩]
      exact hθ_sub_B (gInj _ _).2
    exact ⟨⟨valA.1, hval_in_B⟩, valA.2, hvalX⟩
  have hhitB_inj : Function.Injective hitB := fun i j hij ↦ by
    have hval_eq : (F [xTop, ySub i]).1 = (F [xTop, ySub j]).1 := congrArg (fun q ↦ q.1.1) hij
    dsimp only [F] at hval_eq
    rw [dite_eq_left ⟨hxTop_ord, hy_in_xTop i⟩, dite_eq_left ⟨hxTop_ord, hy_in_xTop j⟩] at hval_eq
    have hy_eq : ySub i = ySub j :=
      congrArg (Subtype.val : {y : A // y.1 ∈ xTop.1} → A)
        (hgInj ⟨xTop, hxTop_ord⟩ (Subtype.ext hval_eq))
    have hord_eq := Ordinal.toZFSet_injective (congrArg (Subtype.val : A → ZFSet.{u}) hy_eq)
    exact hsub_lt.injective <|
      (Ordinal.ToType.mk (o := lam.ord)).symm.injective (Subtype.ext hord_eq)
  have : Countable {z : B | ∃ hV : z.1 ∈ V_ lam.ord, (⟨z.1, hV⟩ : A) ∈ X} := hX_cnt.to_subtype
  have hcnt_dom : Countable (aleph 1 : Cardinal.{u}).ord.ToType := hhitB_inj.countable
  have hle_aleph0 : #(aleph 1 : Cardinal.{u}).ord.ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hle_aleph0
  exact hle_aleph0.not_gt Cardinal.aleph0_lt_aleph_one

/-- Negative witness: `ℵ₂` (`Cardinal.aleph 2`) is not completely Jónsson. -/
theorem not_isCompletelyJonsson_aleph_two : ¬ IsCompletelyJonsson (aleph 2 : Cardinal.{u}) := by
  have h2 : (aleph 2 : Cardinal.{u}) = Order.succ (aleph 1) := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two]
  exact h2 ▸ not_isCompletelyJonsson_succ_of_isRegular Cardinal.isRegular_aleph_one

/-- Negative witness: no finite aleph `ℵ_ n` (`n : ℕ`) is completely Jónsson. -/
theorem not_isCompletelyJonsson_aleph_nat (n : ℕ) :
    ¬ IsCompletelyJonsson (aleph (n : Ordinal.{u}) : Cardinal.{u}) := by
  cases n with
  | zero => simpa [Cardinal.aleph_zero] using not_isCompletelyJonsson_aleph0
  | succ k =>
    have hk_reg : (aleph (k : Ordinal.{u}) : Cardinal.{u}).IsRegular := by
      cases k with
      | zero => simpa [Cardinal.aleph_zero] using Cardinal.isRegular_aleph0
      | succ m =>
        have hm : (aleph ((m + 1 : ℕ) : Ordinal.{u}) : Cardinal.{u}) =
            Order.succ (aleph (m : Ordinal.{u})) := by
          rw [Nat.cast_add, Nat.cast_one, ← Cardinal.succ_aleph]
        rw [hm]
        exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph _)
    have hsucc : (aleph ((k + 1 : ℕ) : Ordinal.{u}) : Cardinal.{u}) =
        Order.succ (aleph (k : Ordinal.{u})) := by
      rw [Nat.cast_add, Nat.cast_one, ← Cardinal.succ_aleph]
    exact hsucc ▸ not_isCompletelyJonsson_succ_of_isRegular hk_reg

end CompletelyJonsson

end Cardinal
