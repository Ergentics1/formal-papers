module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Height.NumberField

import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Lehmer's Height Conjecture

Canonical formalization of D. H. Lehmer's 1933 conjecture on the lower bound for the Mahler
measure (equivalently, the absolute logarithmic Weil height) of nonzero algebraic numbers that are
not roots of unity.

For an algebraic element $\alpha$ of degree $d = [\mathbb{Q}(\alpha) : \mathbb{Q}]$ in a field
$F$ of characteristic zero, the Mahler measure $M(\alpha)$ and the absolute logarithmic Weil
height $h(\alpha) = \mathrm{absLogHeight}_1(\alpha)$ are related by
$\log M(\alpha) = d \cdot h(\alpha)$. By Kronecker's theorem, $h(\alpha) = 0$ if and only if
$\alpha = 0$ or $\alpha$ has finite multiplicative order. Lehmer asked whether there exists an
absolute constant $C > 0$ such that $d \cdot h(\alpha) > C$, equivalently
$C / d < h(\alpha)$, for every nonzero algebraic number $\alpha$ not of finite multiplicative
order.

## Main declarations

* `NumberField.LehmerConjectureOn`: Lehmer's lower-bound property restricted to a subset
  `S : Set F` of a characteristic-zero field `F`.
* `NumberField.LehmerConjecture`: Lehmer's conjecture for all elements of a characteristic-zero
  field `F`.
* `NumberField.lehmerConjectureOn_def`, `NumberField.lehmerConjecture_def`,
  `NumberField.lehmerConjecture_iff_lehmerConjectureOn_univ`,
  `NumberField.LehmerConjecture.lehmerConjectureOn`, `NumberField.LehmerConjectureOn.mono`,
  `NumberField.LehmerConjectureOn.union`, `NumberField.lehmerConjectureOn_empty`: unfolding
  identities and structural closure properties.
* `NumberField.lehmerConjectureOn_of_tendsto_mul_absLogHeight₁`: Northcott asymptotic reduction
  showing that `LehmerConjectureOn S` holds whenever `deg(α) * absLogHeight₁ α` grows without
  bound with `deg(α)` on nonzero non-torsion algebraic elements in `S`.
* `NumberField.lehmerConjectureOn_not_isIntegral`: unconditional proof of Lehmer's lower bound on
  non-integral algebraic numbers (`¬IsIntegral ℤ α`) with constant `Real.log 2 / 2`.
* `NumberField.lehmerConjectureOn_range_ratCast`, `NumberField.lehmerConjecture_rat`:
  unconditional proof of Lehmer's lower bound on rational elements in any characteristic-zero
  field `F` and for `F = ℚ`.
-/

public section

open Polynomial

namespace NumberField

section SubsetDefinition

variable {F : Type*} [Field F] [CharZero F]

/-- **Lehmer's conjecture on a subset.** A subset `S` of a field `F` of characteristic zero
satisfies Lehmer's height lower bound if there is an absolute constant `C > 0` such that every
nonzero algebraic element `α ∈ S` not of finite multiplicative order satisfies
`C / deg(α) < absLogHeight₁ α`, where `deg(α) = (minpoly ℚ α).natDegree`. -/
def LehmerConjectureOn (S : Set F) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ α ∈ S, α ≠ 0 → IsAlgebraic ℚ α → ¬IsOfFinOrder α →
    C / ((minpoly ℚ α).natDegree : ℝ) < absLogHeight₁ α

/-- Definitional unfolding of `NumberField.LehmerConjectureOn`. -/
theorem lehmerConjectureOn_def (S : Set F) :
    LehmerConjectureOn S ↔
      ∃ C : ℝ, 0 < C ∧ ∀ α ∈ S, α ≠ 0 → IsAlgebraic ℚ α → ¬IsOfFinOrder α →
        C / ((minpoly ℚ α).natDegree : ℝ) < absLogHeight₁ α :=
  Iff.rfl

end SubsetDefinition

section FieldDefinition

/-- **Lehmer's conjecture.** There exists an absolute constant `C > 0` such that every nonzero
algebraic element `α` of `F` not of finite multiplicative order satisfies
`C / deg(α) < absLogHeight₁ α` (equivalently `C < deg(α) * absLogHeight₁ α = log M(α)`).
D. H. Lehmer, *Factorization of certain cyclotomic functions*, Ann. of Math. (2) **34** (1933),
461–479. -/
def LehmerConjecture (F : Type*) [Field F] [CharZero F] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ α : F, α ≠ 0 → IsAlgebraic ℚ α → ¬IsOfFinOrder α →
    C / ((minpoly ℚ α).natDegree : ℝ) < absLogHeight₁ α

/-- Definitional unfolding of `NumberField.LehmerConjecture`. -/
theorem lehmerConjecture_def (F : Type*) [Field F] [CharZero F] :
    LehmerConjecture F ↔
      ∃ C : ℝ, 0 < C ∧ ∀ α : F, α ≠ 0 → IsAlgebraic ℚ α → ¬IsOfFinOrder α →
        C / ((minpoly ℚ α).natDegree : ℝ) < absLogHeight₁ α :=
  Iff.rfl

/-- `LehmerConjecture F` is equivalent to `LehmerConjectureOn Set.univ`. -/
theorem lehmerConjecture_iff_lehmerConjectureOn_univ (F : Type*) [Field F] [CharZero F] :
    LehmerConjecture F ↔ LehmerConjectureOn (Set.univ : Set F) := by
  simp [LehmerConjecture, LehmerConjectureOn]

end FieldDefinition

section ClosureProperties

variable {F : Type*} [Field F] [CharZero F]

/-- Global `LehmerConjecture F` implies `LehmerConjectureOn S` for every subset `S`. -/
theorem LehmerConjecture.lehmerConjectureOn (h : LehmerConjecture F) (S : Set F) :
    LehmerConjectureOn S := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun α _ h0 halg hfin ↦ h α h0 halg hfin⟩

/-- `LehmerConjectureOn` is downward monotone with respect to subset inclusion. -/
theorem LehmerConjectureOn.mono {S T : Set F} (hT : LehmerConjectureOn T) (hST : S ⊆ T) :
    LehmerConjectureOn S := by
  obtain ⟨C, hC, h⟩ := hT
  exact ⟨C, hC, fun α hα h0 halg hfin ↦ h α (hST hα) h0 halg hfin⟩

/-- `LehmerConjectureOn` is closed under binary unions. -/
theorem LehmerConjectureOn.union {S T : Set F} (hS : LehmerConjectureOn S)
    (hT : LehmerConjectureOn T) : LehmerConjectureOn (S ∪ T) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hS
  obtain ⟨C₂, hC₂, h₂⟩ := hT
  refine ⟨min C₁ C₂, lt_min hC₁ hC₂, ?_⟩
  rintro α (hα | hα) h0 halg hfin
  · calc min C₁ C₂ / ((minpoly ℚ α).natDegree : ℝ)
        ≤ C₁ / ((minpoly ℚ α).natDegree : ℝ) := by gcongr; exact min_le_left _ _
      _ < absLogHeight₁ α := h₁ α hα h0 halg hfin
  · calc min C₁ C₂ / ((minpoly ℚ α).natDegree : ℝ)
        ≤ C₂ / ((minpoly ℚ α).natDegree : ℝ) := by gcongr; exact min_le_right _ _
      _ < absLogHeight₁ α := h₂ α hα h0 halg hfin

/-- The empty subset vacuously satisfies `LehmerConjectureOn`. -/
theorem lehmerConjectureOn_empty : LehmerConjectureOn (∅ : Set F) :=
  ⟨1, zero_lt_one, by simp⟩

end ClosureProperties

section UnconditionalCriteria

variable {F : Type*} [Field F] [CharZero F]

/-- By Kronecker's theorem for the Mahler measure and `log M(α) = deg(α) * h(α)`, every nonzero
algebraic element not of finite multiplicative order satisfies `0 < deg(α) * h(α)`. -/
private lemma pos_natDegree_mul_absLogHeight₁ {α : F} (h0 : α ≠ 0) (halg : IsAlgebraic ℚ α)
    (hfin : ¬IsOfFinOrder α) :
    0 < ((minpoly ℚ α).natDegree : ℝ) * absLogHeight₁ α := by
  rw [← TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁]
  refine Real.log_pos ((TauCeti.one_le_mahlerMeasure α).lt_of_ne fun h ↦ ?_)
  rcases (TauCeti.mahlerMeasure_eq_one_iff halg).mp h.symm with rfl | ⟨n, hn, hpow⟩
  · exact h0 rfl
  · exact hfin (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)

/-- **Northcott asymptotic reduction for Lehmer's conjecture.** On any subset `S` of a
characteristic-zero field `F`, if `deg(α) * absLogHeight₁ α` grows without bound as `deg(α) → ∞`
over nonzero algebraic elements `α ∈ S` not of finite order, then `LehmerConjectureOn S` holds. -/
theorem lehmerConjectureOn_of_tendsto_mul_absLogHeight₁ {S : Set F}
    (hlim : ∀ M : ℝ, ∃ D : ℕ, ∀ α ∈ S, α ≠ 0 → IsAlgebraic ℚ α → ¬IsOfFinOrder α →
      D ≤ (minpoly ℚ α).natDegree → M ≤ ((minpoly ℚ α).natDegree : ℝ) * absLogHeight₁ α) :
    LehmerConjectureOn S := by
  classical
  obtain ⟨D, hD⟩ := hlim 1
  let E : Set F :=
    {α : F | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ D ∧ absMulHeight₁ α ≤ Real.exp 1}
  have hE : E.Finite := TauCeti.finite_setOf_absMulHeight₁_le D (Real.exp 1)
  let E₀ : Set F := {α ∈ E | α ∈ S ∧ α ≠ 0 ∧ ¬IsOfFinOrder α}
  have hE₀ : E₀.Finite := hE.subset fun _ h ↦ h.1
  let A : Finset ℝ :=
    insert 1 (hE₀.toFinset.image fun α ↦ ((minpoly ℚ α).natDegree : ℝ) * absLogHeight₁ α)
  have hAne : A.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hApos : ∀ x ∈ A, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hx' with ⟨α, hα, rfl⟩
      obtain ⟨⟨halg, -, -⟩, -, h0, hfin⟩ := hE₀.mem_toFinset.mp hα
      exact pos_natDegree_mul_absLogHeight₁ h0 halg hfin
  let m : ℝ := A.inf' hAne id
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hAne).mpr hApos
  refine ⟨m / 2, half_pos hm_pos, fun α hα h0 halg hfin ↦ ?_⟩
  have hd_pos : 0 < ((minpoly ℚ α).natDegree : ℝ) := by
    exact_mod_cast minpoly.natDegree_pos halg.isIntegral
  refine (div_lt_iff₀ hd_pos).mpr ?_
  rw [mul_comm]
  have hm_le_one : m ≤ 1 := Finset.inf'_le id (Finset.mem_insert_self _ _)
  by_cases hd : D ≤ (minpoly ℚ α).natDegree
  · calc m / 2 < m := half_lt_self hm_pos
      _ ≤ 1 := hm_le_one
      _ ≤ ((minpoly ℚ α).natDegree : ℝ) * absLogHeight₁ α := hD α hα h0 halg hfin hd
  · push Not at hd
    by_cases hH : Real.exp 1 < absMulHeight₁ α
    · have hlog : 1 < absLogHeight₁ α := by
        simpa [absLogHeight₁] using Real.log_lt_log (Real.exp_pos 1) hH
      have hd_one : (1 : ℝ) ≤ (minpoly ℚ α).natDegree := by
        exact_mod_cast minpoly.natDegree_pos halg.isIntegral
      calc m / 2 < m := half_lt_self hm_pos
        _ ≤ 1 := hm_le_one
        _ = 1 * 1 := (one_mul 1).symm
        _ ≤ ((minpoly ℚ α).natDegree : ℝ) * absLogHeight₁ α :=
          mul_le_mul hd_one hlog.le zero_le_one (zero_le_one.trans hd_one)
    · push Not at hH
      have hαE₀ : α ∈ E₀ := ⟨⟨halg, hd.le, hH⟩, hα, h0, hfin⟩
      have hmemA : ((minpoly ℚ α).natDegree : ℝ) * absLogHeight₁ α ∈ A :=
        Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (hE₀.mem_toFinset.mpr hαE₀))
      calc m / 2 < m := half_lt_self hm_pos
        _ ≤ ((minpoly ℚ α).natDegree : ℝ) * absLogHeight₁ α := Finset.inf'_le id hmemA

/-- **Lehmer's bound for non-integral algebraic numbers.** Every non-integral algebraic element
`α` in a characteristic-zero field `F` has primitive minimal polynomial leading coefficient
`a₀ ≥ 2`, hence Mahler measure `M(α) ≥ a₀ ≥ 2` and `deg(α) * absLogHeight₁ α ≥ log 2 > (log 2)/2`.
Thus `LehmerConjectureOn {α : F | ¬IsIntegral ℤ α}` holds unconditionally. -/
theorem lehmerConjectureOn_not_isIntegral :
    LehmerConjectureOn {α : F | ¬IsIntegral ℤ α} := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / 2, half_pos hlog2, fun α hnotint _ halg _ ↦ ?_⟩
  have ha_ge_two : (2 : ℤ) ≤ (TauCeti.primitiveMinpoly α).leadingCoeff := by
    by_contra hlt
    have ha_pos := TauCeti.leadingCoeff_primitiveMinpoly_pos α
    have ha_one : (TauCeti.primitiveMinpoly α).leadingCoeff = 1 := by omega
    exact hnotint ⟨TauCeti.primitiveMinpoly α, ha_one, TauCeti.aeval_primitiveMinpoly halg⟩
  have hM : (2 : ℝ) ≤ TauCeti.mahlerMeasure α := by
    calc (2 : ℝ) ≤ ((TauCeti.primitiveMinpoly α).leadingCoeff : ℝ) := by exact_mod_cast ha_ge_two
      _ ≤ TauCeti.mahlerMeasure α := TauCeti.leadingCoeff_le_mahlerMeasure α
  have hlogM : Real.log 2 ≤ ((minpoly ℚ α).natDegree : ℝ) * absLogHeight₁ α := by
    rw [← TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁]
    exact Real.log_le_log (by positivity) hM
  have hd_pos : 0 < ((minpoly ℚ α).natDegree : ℝ) := by
    exact_mod_cast minpoly.natDegree_pos halg.isIntegral
  refine (div_lt_iff₀ hd_pos).mpr ?_
  rw [mul_comm]
  exact (half_lt_self hlog2).trans_le hlogM

/-- **Lehmer's bound on rational elements.** Every nonzero rational number `q ≠ ±1` embedded into a
characteristic-zero field `F` has degree `1` and Mahler measure `max |num q| (den q) ≥ 2`, hence
`absLogHeight₁ (algebraMap ℚ F q) ≥ log 2 > (log 2)/2`. -/
theorem lehmerConjectureOn_range_ratCast :
    LehmerConjectureOn (Set.range (algebraMap ℚ F)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / 2, half_pos hlog2, ?_⟩
  rintro α ⟨q, rfl⟩ h0 _ hfin
  have hq0 : q ≠ 0 := fun h ↦ h0 (by simp [h])
  have hq1 : q ≠ 1 := fun h ↦ hfin (by simp [h])
  have hqm1 : q ≠ -1 := fun h ↦ by
    apply hfin
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, ?_⟩
    simp [h]
  have hmin : minpoly ℚ (algebraMap ℚ F q) = X - C q := by
    change minpoly ℚ (Algebra.ofId ℚ F q) = X - C q
    rw [minpoly.algHom_eq (Algebra.ofId ℚ F) (algebraMap ℚ F).injective q]
    exact minpoly.eq_X_sub_C ℚ q
  have hdeg : (minpoly ℚ (algebraMap ℚ F q)).natDegree = 1 := by
    rw [hmin, natDegree_X_sub_C]
  have hmax : (2 : ℕ) ≤ max q.num.natAbs q.den := by
    by_cases hden : q.den = 1
    · have hnum1 : q.num ≠ 1 := fun h ↦ hq1 (Rat.ext h hden)
      have hnumm1 : q.num ≠ -1 := fun h ↦ hqm1 (Rat.ext h hden)
      have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq0
      have : 2 ≤ q.num.natAbs := by omega
      exact this.trans (le_max_left _ _)
    · have hden_pos : 0 < q.den := q.den_pos
      have : 2 ≤ q.den := by omega
      exact this.trans (le_max_right _ _)
  have hM : (2 : ℝ) ≤ TauCeti.mahlerMeasure (algebraMap ℚ F q) := by
    have hcast : (algebraMap ℚ F q : F) = (q : F) := rfl
    rw [hcast, TauCeti.mahlerMeasure_ratCast]
    exact_mod_cast hmax
  have hlogM : Real.log 2 ≤ absLogHeight₁ (algebraMap ℚ F q) := by
    have h1 := Real.log_le_log (by positivity) hM
    rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁, hdeg, Nat.cast_one, one_mul] at h1
    exact h1
  rw [hdeg, Nat.cast_one, div_one]
  exact (half_lt_self hlog2).trans_le hlogM

/-- **Lehmer's conjecture over `ℚ`.** Over the rational numbers, Lehmer's lower bound holds
unconditionally with `C = Real.log 2 / 2`. -/
theorem lehmerConjecture_rat : LehmerConjecture ℚ := by
  rw [lehmerConjecture_iff_lehmerConjectureOn_univ]
  have huniv : Set.range (algebraMap ℚ ℚ) = (Set.univ : Set ℚ) := by
    ext q
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨q, rfl⟩⟩
  rw [← huniv]
  exact lehmerConjectureOn_range_ratCast

end UnconditionalCriteria

end NumberField
