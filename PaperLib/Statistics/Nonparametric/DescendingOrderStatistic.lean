module

public import PaperLib.Data.Fin.DescendingSort
public import PaperLib.Data.Fintype.OrderStatistic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Descending Order Statistics on Finite Index Types

Descending order statistics $\Gamma_\tau(a)$ for real-valued families $a : \kappa \to \mathbb{R}$
indexed by an arbitrary finite type $\kappa$, defined via the nonincreasing multiset sort of
$(a_i)_{i \in \kappa}$, together with counting characterizations, permutation invariance,
monotonicity, extremal identifications, duality bridges to `PaperLib.Fintype.orderStatistic` and
`Tuple.descendingSort`, Borel measurability, the conformal sample-augmentation equivalence, and
concrete distinct and tied witnesses on `Fin 3`, all proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.descOrderStat`, `ProbabilityTheory.descOrderStat_def`: the $\tau$-th largest
  value $\Gamma_\tau(a)$ of a finite real family $a : \kappa \to \mathbb{R}$.
- `ProbabilityTheory.descOrderStat_comp_equiv`, `ProbabilityTheory.descOrderStat_mem_range`:
  invariance under index bijections and membership in the range of $a$.
- `ProbabilityTheory.le_descOrderStat_iff`, `ProbabilityTheory.descOrderStat_le_iff`,
  `ProbabilityTheory.lt_descOrderStat_iff`, `ProbabilityTheory.descOrderStat_lt_iff`,
  `ProbabilityTheory.le_descOrderStat_iff_exists_finset`: counting and subset characterizations of
  $\Gamma_\tau(a)$.
- `ProbabilityTheory.card_ge_descOrderStat_ge`,
  `ProbabilityTheory.card_ge_descOrderStat_eq_of_injective`: cardinality of the upper level set
  $\{i \in \kappa \mid \Gamma_\tau(a) \le a_i\}$, with exact equality when $a$ is injective.
- `ProbabilityTheory.descOrderStat_antitone_tau`, `ProbabilityTheory.descOrderStat_mono_fun`,
  `ProbabilityTheory.descOrderStat_one_eq_sup'`, `ProbabilityTheory.descOrderStat_card_eq_inf'`:
  monotonicity in rank and in the family, and identification of extreme ranks with the maximum and
  minimum.
- `ProbabilityTheory.descOrderStat_eq_orderStatistic`,
  `ProbabilityTheory.descOrderStat_fin_eq_descendingSort`: canonical bridges to
  `PaperLib.Fintype.orderStatistic` and `Tuple.descendingSort`.
- `ProbabilityTheory.measurable_descOrderStat`: Borel measurability of $a \mapsto \Gamma_\tau(a)$
  on $\mathbb{R}^\kappa$.
- `ProbabilityTheory.descOrderStat_castSucc_le_iff`: sample-augmentation equivalence
  $\Gamma_\tau(a_1, \dots, a_n) \le a_{n+1} \iff \Gamma_\tau(a_1, \dots, a_n, a_{n+1}) \le a_{n+1}$.
- `ProbabilityTheory.descOrderStat_three_distinct`, `ProbabilityTheory.descOrderStat_three_tied`:
  concrete evaluation witnesses on `Fin 3` with distinct and tied entries.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace ProbabilityTheory

section Definition

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- The $\tau$-th largest value $\Gamma_\tau(a)$ of a finite real-valued family
$a : \kappa \to \mathbb{R}$, obtained by sorting the multiset $(a_i)_{i \in \kappa}$ in
nonincreasing order and taking the $(\tau - 1)$-st entry (defaulting to `0` when `τ` is out of
range `1 ≤ τ ≤ Fintype.card κ`). -/
def descOrderStat (a : κ → ℝ) (τ : ℕ) : ℝ :=
  ((Finset.univ.val.map a).sort (· ≥ ·)).getD (τ - 1) 0

/-- Definitional expansion of `descOrderStat`. -/
lemma descOrderStat_def (a : κ → ℝ) (τ : ℕ) :
    descOrderStat a τ = ((Finset.univ.val.map a).sort (· ≥ ·)).getD (τ - 1) 0 :=
  rfl

/-- `descOrderStat` is invariant under bijective reindexing of the finite index type. -/
@[simp, grind =]
theorem descOrderStat_comp_equiv (e : κ' ≃ κ) (a : κ → ℝ) (τ : ℕ) :
    descOrderStat (a ∘ e) τ = descOrderStat a τ := by
  have hmap : Finset.univ.val.map (a ∘ e) = Finset.univ.val.map a := by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  rw [descOrderStat_def, descOrderStat_def, hmap]

end Definition

section PrivateSortedBridge

variable {κ : Type*} [Fintype κ]

private lemma exists_equiv_antitone_sort (a : κ → ℝ) :
    ∃ e : Fin (Fintype.card κ) ≃ κ,
      Antitone (a ∘ e) ∧
      (Finset.univ.val.map a).sort (· ≥ ·) = List.ofFn (a ∘ e) := by
  let e₀ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let σ : Equiv.Perm (Fin (Fintype.card κ)) := Tuple.sortDesc (a ∘ e₀)
  let e : Fin (Fintype.card κ) ≃ κ := σ.trans e₀
  refine ⟨e, ?_, ?_⟩
  · simpa [e, Function.comp_assoc] using Tuple.antitone_sortDesc (a ∘ e₀)
  · have hanti : Antitone (a ∘ e) := by
      simpa [e, Function.comp_assoc] using Tuple.antitone_sortDesc (a ∘ e₀)
    have hperm : ((Finset.univ.val.map a).sort (· ≥ ·)).Perm (List.ofFn (a ∘ e)) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      have hof : (↑(List.ofFn (a ∘ e)) : Multiset ℝ) = Finset.univ.val.map (a ∘ e) := by
        rw [List.ofFn_eq_map, ← Multiset.map_coe]
        rfl
      rw [hof, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hanti.sortedGE_ofFn.pairwise

private lemma descOrderStat_eq_of_sort_eq_ofFn {a : κ → ℝ} {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ)
    {e : Fin (Fintype.card κ) ≃ κ}
    (hsort : (Finset.univ.val.map a).sort (· ≥ ·) = List.ofFn (a ∘ e)) :
    descOrderStat a τ = a (e ⟨τ - 1, by omega⟩) := by
  rw [descOrderStat_def, hsort, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  rfl

private lemma ncard_setOf_eq_card_filter_fin {P : κ → Prop} [DecidablePred P]
    (e : Fin (Fintype.card κ) ≃ κ) :
    Set.ncard {i : κ | P i} =
      (Finset.univ.filter fun j : Fin (Fintype.card κ) ↦ P (e j)).card := by
  classical
  have h1 : Set.ncard {i : κ | P i} = (Finset.univ.filter fun i : κ ↦ P i).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [h1]
  refine (Finset.card_equiv e ?_).symm
  intro j
  simp

end PrivateSortedBridge

section CountingAndOrder

variable {κ : Type*} [Fintype κ]

/-- For `1 ≤ τ ≤ Fintype.card κ`, the descending order statistic `descOrderStat a τ` attains the
value `a i` for some index `i : κ`. -/
theorem descOrderStat_mem_range (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    ∃ i : κ, descOrderStat a τ = a i := by
  obtain ⟨e, -, hsort⟩ := exists_equiv_antitone_sort a
  exact ⟨e ⟨τ - 1, by omega⟩, descOrderStat_eq_of_sort_eq_ofFn hτ1 hτn hsort⟩

/-- Counting characterization of lower bounds on `descOrderStat`: for `1 ≤ τ ≤ Fintype.card κ`
and `x : ℝ`, `x ≤ descOrderStat a τ` if and only if at least `τ` indices `i : κ` satisfy
`x ≤ a i`. -/
theorem le_descOrderStat_iff (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ)
    (x : ℝ) :
    x ≤ descOrderStat a τ ↔ τ ≤ Set.ncard {i : κ | x ≤ a i} := by
  classical
  obtain ⟨e, hanti, hsort⟩ := exists_equiv_antitone_sort a
  rw [descOrderStat_eq_of_sort_eq_ofFn hτ1 hτn hsort, ncard_setOf_eq_card_filter_fin e]
  have h := Tuple.lt_card_ge_iff_apply_ge_of_antitone (f := a ∘ e) (j := ⟨τ - 1, by omega⟩)
    (a := x) hanti
  simp only [Function.comp_apply] at h
  rw [← h]
  omega

/-- Counting characterization of upper bounds on `descOrderStat`: for `1 ≤ τ ≤ Fintype.card κ`
and `x : ℝ`, `descOrderStat a τ ≤ x` if and only if strictly fewer than `τ` indices `i : κ`
satisfy `x < a i`. -/
theorem descOrderStat_le_iff (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ)
    (x : ℝ) :
    descOrderStat a τ ≤ x ↔ Set.ncard {i : κ | x < a i} < τ := by
  classical
  obtain ⟨e, hanti, hsort⟩ := exists_equiv_antitone_sort a
  rw [descOrderStat_eq_of_sort_eq_ofFn hτ1 hτn hsort, ncard_setOf_eq_card_filter_fin e]
  have h := Tuple.lt_card_gt_iff_apply_gt_of_antitone (f := a ∘ e) (j := ⟨τ - 1, by omega⟩)
    (a := x) hanti
  simp only [Function.comp_apply] at h
  rw [← not_lt, ← h]
  omega

/-- Strict lower-bound counting characterization of `descOrderStat`: for `1 ≤ τ ≤ Fintype.card κ`
and `x : ℝ`, `x < descOrderStat a τ` if and only if at least `τ` indices `i : κ` satisfy
`x < a i`. -/
theorem lt_descOrderStat_iff (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ)
    (x : ℝ) :
    x < descOrderStat a τ ↔ τ ≤ Set.ncard {i : κ | x < a i} := by
  rw [← not_le, descOrderStat_le_iff a hτ1 hτn x, not_lt]

/-- Strict upper-bound counting characterization of `descOrderStat`: for `1 ≤ τ ≤ Fintype.card κ`
and `x : ℝ`, `descOrderStat a τ < x` if and only if strictly fewer than `τ` indices `i : κ`
satisfy `x ≤ a i`. -/
theorem descOrderStat_lt_iff (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ)
    (x : ℝ) :
    descOrderStat a τ < x ↔ Set.ncard {i : κ | x ≤ a i} < τ := by
  rw [← not_le, le_descOrderStat_iff a hτ1 hτn x, not_le]

/-- Subset characterization of lower bounds on `descOrderStat`: for `1 ≤ τ ≤ Fintype.card κ` and
`c : ℝ`, `c ≤ descOrderStat a τ` if and only if there exists a finite subset `S : Finset κ` of
cardinality at least `τ` on which `a` is bounded below by `c`. -/
theorem le_descOrderStat_iff_exists_finset (a : κ → ℝ) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) (c : ℝ) :
    c ≤ descOrderStat a τ ↔ ∃ S : Finset κ, τ ≤ S.card ∧ ∀ i ∈ S, c ≤ a i := by
  classical
  rw [le_descOrderStat_iff a hτ1 hτn c]
  have hcard : Set.ncard {i : κ | c ≤ a i} = (Finset.univ.filter fun i : κ ↦ c ≤ a i).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [hcard]
  constructor
  · intro h
    refine ⟨Finset.univ.filter fun i : κ ↦ c ≤ a i, h, fun i hi ↦ ?_⟩
    exact (Finset.mem_filter.mp hi).2
  · rintro ⟨S, hScard, hSle⟩
    refine hScard.trans (Finset.card_le_card fun i hi ↦ ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSle i hi⟩

/-- At least `τ` indices `i : κ` satisfy `descOrderStat a τ ≤ a i`. -/
theorem card_ge_descOrderStat_ge (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    τ ≤ Set.ncard {i : κ | descOrderStat a τ ≤ a i} :=
  (le_descOrderStat_iff a hτ1 hτn (descOrderStat a τ)).mp le_rfl

/-- When `a : κ → ℝ` is injective, exactly `τ` indices `i : κ` satisfy `descOrderStat a τ ≤ a i`. -/
theorem card_ge_descOrderStat_eq_of_injective {a : κ → ℝ} (ha : Function.Injective a) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    Set.ncard {i : κ | descOrderStat a τ ≤ a i} = τ := by
  classical
  obtain ⟨e, hanti, hsort⟩ := exists_equiv_antitone_sort a
  rw [descOrderStat_eq_of_sort_eq_ofFn hτ1 hτn hsort, ncard_setOf_eq_card_filter_fin e]
  have hstrict : StrictAnti (a ∘ e) :=
    hanti.strictAnti_of_injective (ha.comp e.injective)
  let j₀ : Fin (Fintype.card κ) := ⟨τ - 1, by omega⟩
  have hfilter :
      (Finset.univ.filter fun j : Fin (Fintype.card κ) ↦ a (e j₀) ≤ a (e j)) =
        Finset.univ.filter fun j : Fin (Fintype.card κ) ↦ j ≤ j₀ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hstrict.le_iff_ge
  rw [hfilter]
  have hIic :
      (Finset.univ.filter fun j : Fin (Fintype.card κ) ↦ j ≤ j₀) = Finset.Iic j₀ := by
    ext j
    simp
  rw [hIic, Fin.card_Iic]
  simp only [j₀]
  omega

/-- `descOrderStat a τ` is nonincreasing in the rank `τ` on `1 ≤ τ ≤ Fintype.card κ`. -/
theorem descOrderStat_antitone_tau (a : κ → ℝ) {τ₁ τ₂ : ℕ}
    (hτ1 : 1 ≤ τ₁) (hτ12 : τ₁ ≤ τ₂) (hτ2n : τ₂ ≤ Fintype.card κ) :
    descOrderStat a τ₂ ≤ descOrderStat a τ₁ := by
  rw [le_descOrderStat_iff a hτ1 (hτ12.trans hτ2n)]
  exact hτ12.trans (card_ge_descOrderStat_ge a (hτ1.trans hτ12) hτ2n)

/-- `descOrderStat a τ` is monotone in the family `a : κ → ℝ` for `1 ≤ τ ≤ Fintype.card κ`. -/
theorem descOrderStat_mono_fun {a b : κ → ℝ} {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) (hab : ∀ i : κ, a i ≤ b i) :
    descOrderStat a τ ≤ descOrderStat b τ := by
  rw [le_descOrderStat_iff b hτ1 hτn]
  refine (card_ge_descOrderStat_ge a hτ1 hτn).trans ?_
  exact Set.ncard_le_ncard (fun i hi ↦ le_trans hi (hab i)) (Set.toFinite _)

/-- On a nonempty finite index type, the first descending order statistic equals the maximum. -/
theorem descOrderStat_one_eq_sup' [Nonempty κ] (a : κ → ℝ) :
    descOrderStat a 1 = Finset.univ.sup' Finset.univ_nonempty a := by
  have h1n : 1 ≤ Fintype.card κ := Fintype.card_pos
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := descOrderStat_mem_range a le_rfl h1n
    rw [hi]
    exact Finset.le_sup' a (Finset.mem_univ i)
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [le_descOrderStat_iff a le_rfl h1n]
    have hmem : i ∈ ({j : κ | a i ≤ a j} : Set κ) := Set.mem_ofPred_eq.mpr le_rfl
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, hmem⟩

/-- On a nonempty finite index type, the last descending order statistic equals the minimum. -/
theorem descOrderStat_card_eq_inf' [Nonempty κ] (a : κ → ℝ) :
    descOrderStat a (Fintype.card κ) = Finset.univ.inf' Finset.univ_nonempty a := by
  have h1n : 1 ≤ Fintype.card κ := Fintype.card_pos
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro i _
    by_contra hlt
    push Not at hlt
    have hsub : {j : κ | a i < a j} ⊆ (Set.univ : Set κ) \ {i} := by
      intro j hj
      refine ⟨Set.mem_univ j, ?_⟩
      rintro rfl
      exact lt_irrefl (a j) (Set.mem_ofPred_eq.mp hj)
    have hcard_lt : Set.ncard {j : κ | a i < a j} < Fintype.card κ := by
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hdiff : Set.ncard ((Set.univ : Set κ) \ {i}) = Fintype.card κ - 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ i), Set.ncard_univ,
          Nat.card_eq_fintype_card]
      omega
    have hle := (descOrderStat_le_iff a h1n le_rfl (a i)).mpr hcard_lt
    exact not_lt_of_ge hle hlt
  · obtain ⟨i, hi⟩ := descOrderStat_mem_range a h1n le_rfl
    rw [hi]
    exact Finset.inf'_le a (Finset.mem_univ i)

/-- Reversal bridge identifying the `τ`-th largest descending order statistic on `κ` with the
`(Fintype.card κ - τ)`-th ascending order statistic `PaperLib.Fintype.orderStatistic`. -/
theorem descOrderStat_eq_orderStatistic (a : κ → ℝ) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    descOrderStat a τ = PaperLib.Fintype.orderStatistic ⟨Fintype.card κ - τ, by omega⟩ a := by
  classical
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [descOrderStat_le_iff a hτ1 hτn x, PaperLib.Fintype.orderStatistic_le_iff]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ))
    (p := fun i ↦ a i ≤ x)
  have hnot : (Finset.univ.filter fun i : κ ↦ ¬ a i ≤ x).card = Set.ncard {i : κ | x < a i} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [not_le]
  rw [Finset.card_univ, hnot] at hsum
  dsimp only
  omega

/-- Identification of `ProbabilityTheory.descOrderStat` on `Fin n` with entry `τ - 1` of
`Tuple.descendingSort`. -/
theorem descOrderStat_fin_eq_descendingSort {n : ℕ} (a : Fin n → ℝ) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n) :
    descOrderStat a τ = Tuple.descendingSort a ⟨τ - 1, by omega⟩ := by
  classical
  refine eq_of_forall_le_iff fun x ↦ ?_
  rw [le_descOrderStat_iff a hτ1 (by simpa using hτn) x, Tuple.le_descendingSort_iff]
  have hcard :
      Set.ncard {i : Fin n | x ≤ a i} = (Finset.univ.filter fun i : Fin n ↦ x ≤ a i).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [hcard]
  dsimp only
  omega

end CountingAndOrder

section Measurability

variable {κ : Type*} [Fintype κ]

/-- For `1 ≤ τ ≤ Fintype.card κ`, the descending order statistic `a ↦ descOrderStat a τ` is Borel
measurable on `κ → ℝ`. -/
@[fun_prop]
theorem measurable_descOrderStat {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    Measurable (fun a : κ → ℝ ↦ descOrderStat a τ) := by
  refine measurable_of_Ici fun c ↦ ?_
  have hpre :
      (fun a : κ → ℝ ↦ descOrderStat a τ) ⁻¹' Set.Ici c =
        ⋃ (S : Finset κ) (_ : τ ≤ S.card), ⋂ i ∈ S, {a : κ → ℝ | c ≤ a i} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq,
      exists_prop]
    exact le_descOrderStat_iff_exists_finset a hτ1 hτn c
  rw [hpre]
  refine MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ ?_
  refine MeasurableSet.biInter S.countable_toSet fun i _ ↦ ?_
  exact measurableSet_le measurable_const (measurable_pi_apply i)

end Measurability

section ConformalAugmentation

/-- Conformal sample-augmentation equivalence: for `1 ≤ τ ≤ n` and any `(n + 1)`-tuple
`a : Fin (n + 1) → ℝ`, the last entry `a (Fin.last n)` meets or exceeds the `τ`-th largest among
the first `n` entries if and only if it meets or exceeds the `τ`-th largest among all `n + 1`
entries. -/
theorem descOrderStat_castSucc_le_iff {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    (a : Fin (n + 1) → ℝ) :
    descOrderStat (fun i : Fin n ↦ a i.castSucc) τ ≤ a (Fin.last n) ↔
      descOrderStat a τ ≤ a (Fin.last n) := by
  rw [descOrderStat_le_iff (fun i : Fin n ↦ a i.castSucc) hτ1 (by simpa using hτn),
    descOrderStat_le_iff a hτ1 (by simpa using Nat.le_succ_of_le hτn)]
  have hcard :
      Set.ncard {i : Fin n | a (Fin.last n) < a i.castSucc} =
        Set.ncard {j : Fin (n + 1) | a (Fin.last n) < a j} := by
    have himg :
        Fin.castSucc '' {i : Fin n | a (Fin.last n) < a i.castSucc} =
          {j : Fin (n + 1) | a (Fin.last n) < a j} := by
      ext j
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hj
        refine Fin.lastCases ?_ (fun i hi ↦ ⟨i, hi, rfl⟩) j hj
        intro hfalse
        exact (lt_irrefl (a (Fin.last n)) (Set.mem_ofPred_eq.mp hfalse)).elim
    rw [← himg, Set.ncard_image_of_injective _ (Fin.castSucc_injective n)]
  rw [hcard]

end ConformalAugmentation

section Witnesses

/-- Concrete evaluation witness: the second largest entry of `![3, 1, 2]` is `2`. -/
theorem descOrderStat_three_distinct :
    descOrderStat (![3, 1, 2] : Fin 3 → ℝ) 2 = 2 := by
  have hle : descOrderStat (![3, 1, 2] : Fin 3 → ℝ) 2 ≤ 2 := by
    rw [descOrderStat_le_iff (![3, 1, 2] : Fin 3 → ℝ) (by decide) (by decide) 2]
    have hset : {i : Fin 3 | (2 : ℝ) < (![3, 1, 2] : Fin 3 → ℝ) i} = ({0} : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp; norm_num
    rw [hset, Set.ncard_singleton]
    decide
  have hge : (2 : ℝ) ≤ descOrderStat (![3, 1, 2] : Fin 3 → ℝ) 2 := by
    rw [le_descOrderStat_iff_exists_finset (![3, 1, 2] : Fin 3 → ℝ) (by decide) (by decide) 2]
    refine ⟨{0, 2}, by decide, fun i hi ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp; norm_num
  exact le_antisymm hle hge

/-- Concrete tie-handling witness: the second largest entry of `![2, 2, 1]` is `2`. -/
theorem descOrderStat_three_tied :
    descOrderStat (![2, 2, 1] : Fin 3 → ℝ) 2 = 2 := by
  have hle : descOrderStat (![2, 2, 1] : Fin 3 → ℝ) 2 ≤ 2 := by
    rw [descOrderStat_le_iff (![2, 2, 1] : Fin 3 → ℝ) (by decide) (by decide) 2]
    have hset : {i : Fin 3 | (2 : ℝ) < (![2, 2, 1] : Fin 3 → ℝ) i} = (∅ : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp
    rw [hset, Set.ncard_empty]
    decide
  have hge : (2 : ℝ) ≤ descOrderStat (![2, 2, 1] : Fin 3 → ℝ) 2 := by
    rw [le_descOrderStat_iff_exists_finset (![2, 2, 1] : Fin 3 → ℝ) (by decide) (by decide) 2]
    refine ⟨{0, 1}, by decide, fun i hi ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  exact le_antisymm hle hge

end Witnesses

end ProbabilityTheory
