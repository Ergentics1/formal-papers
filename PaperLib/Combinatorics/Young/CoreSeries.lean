module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Euler's Pentagonal Inverse and Core Partition Generating Series

This module establishes Euler's formal pentagonal inverse identity over arbitrary commutative rings
and develops the formal $p$-core generating power series and graded $p$-core / $p$-quotient
equivalences:

1. **Euler's pentagonal inverse identity**: over any commutative ring $R$, combining pentagonal
   reciprocity (`Nat.Partition.pentagonalSeries_mul_partitionSeries`) with the unit structure of
   `PowerSeries.pentagonalSeries R` identifies `(PowerSeries.pentagonalSeries R).invOfUnit 1` with
   `Nat.Partition.partitionSeries R` (`PowerSeries.invOfUnit_pentagonalSeries_eq_partitionSeries`).
2. **Formal $p$-core generating series**: `PowerSeries.pentagonalSeriesExpand`,
   `PowerSeries.pCorePowerSeries` ($\mathcal{F}_p(X) = E_p(X)^p E(X)^{-1} \in
   R\llbracket X \rrbracket$),
   and the integer coefficient sequence `PowerSeries.pCoreSeq` ($a_p(n) = [X^n]\mathcal{F}_p(X)$).
3. **Graded $p$-core / $p$-quotient equivalences and exact generating series**:
   `YoungDiagram.tupleSumCardStepEquiv`, `YoungDiagram.coreCardEquivPartition`, and
   `YoungDiagram.pCoreQuotientCardEquiv` lift the James–Kerber $p$-abacus decomposition to fixed
   weight $n$, proving the formal Cauchy product identity
   `PowerSeries.powerSeriesMk_numPCorePartitions_mul_expand_pow` and the exact generating-series
   theorem `PowerSeries.powerSeriesMk_numPCorePartitions_eq_pCorePowerSeries` ($c_p(n) = a_p(n)$
   for all $1 \le p$ and $n \in \mathbb{N}$).

## Main declarations

- `PowerSeries.invOfUnit_pentagonalSeries_eq_partitionSeries`,
  `PowerSeries.invOfUnit_pentagonalSeries_coeff`: Euler's pentagonal unit-inverse identities over
  any commutative ring $R$ (bridging `Nat.Partition.partitionSeries`).
- `PowerSeries.pentagonalSeriesExpand`, `PowerSeries.pCorePowerSeries`, `PowerSeries.pCoreSeq`:
  expanded Euler pentagonal power series, formal $p$-core generating power series over $R$, and
  its integer coefficient sequence.
- `YoungDiagram.tupleSumCardStepEquiv`, `YoungDiagram.coreCardEquivPartition`,
  `YoungDiagram.pCoreQuotientCardEquiv`: graded finite-weight equivalences for tuples of Young
  diagrams, $p$-core partitions, and the $p$-core / $p$-quotient decomposition.
- `PowerSeries.powerSeriesMk_numPCorePartitions_mul_expand_pow`,
  `PowerSeries.powerSeriesMk_numPCorePartitions_eq_pCorePowerSeries`,
  `PowerSeries.numPCorePartitions_eq_pCoreSeq`: formal Cauchy product and exact $p$-core
  generating-series and coefficient identities.
- `PowerSeries.pCoreSeq_one_one`, `PowerSeries.pCorePowerSeries_two_ne_one`,
  `PowerSeries.pCoreSeq_two_two`: concrete sharpness, nontriviality, and separation witnesses.
-/

public section

open scoped BigOperators

namespace PowerSeries

section CommRing

variable (R : Type*) [CommRing R]

/-- Over any commutative ring $R$, the formal unit inverse `(pentagonalSeries R).invOfUnit 1`
equals the ordinary partition generating series `Nat.Partition.partitionSeries R`. -/
theorem invOfUnit_pentagonalSeries_eq_partitionSeries :
    (pentagonalSeries R).invOfUnit 1 = Nat.Partition.partitionSeries R := by
  have hp := Nat.Partition.pentagonalSeries_mul_partitionSeries R
  have h := congrArg ((pentagonalSeries R).invOfUnit 1 * ·) hp
  rw [mul_one, ← mul_assoc, invOfUnit_mul _ 1 (constantCoeff_pentagonalSeries R), one_mul] at h
  exact h.symm

/-- The $n$-th coefficient of `(pentagonalSeries R).invOfUnit 1` equals $(p(n) : R)$. -/
@[simp, grind =]
theorem invOfUnit_pentagonalSeries_coeff (n : ℕ) :
    ((pentagonalSeries R).invOfUnit 1).coeff n = (Fintype.card n.Partition : R) := by
  rw [invOfUnit_pentagonalSeries_eq_partitionSeries, Nat.Partition.coeff_partitionSeries]

/-- The **$p$-fold expanded Euler pentagonal series** $E_p(X) \in R\llbracket X \rrbracket$, equal
to $E(X^p)$ for $p \ge 1$ and $1$ for $p = 0$. -/
noncomputable def pentagonalSeriesExpand (p : ℕ) : R⟦X⟧ :=
  if hp : p = 0 then 1 else expand p hp (pentagonalSeries R)

/-- Definitional formula for `PowerSeries.pentagonalSeriesExpand`. -/
theorem pentagonalSeriesExpand_def (p : ℕ) :
    pentagonalSeriesExpand R p =
      if hp : p = 0 then 1 else expand p hp (pentagonalSeries R) := (rfl)

/-- At $p = 0$, the expanded Euler pentagonal series `PowerSeries.pentagonalSeriesExpand` equals
$1$. -/
@[simp, grind =]
theorem pentagonalSeriesExpand_zero : pentagonalSeriesExpand R 0 = 1 := by
  simp [pentagonalSeriesExpand]

/-- For $p \ne 0$, `PowerSeries.pentagonalSeriesExpand` equals
`PowerSeries.expand p hp (pentagonalSeries R)`. -/
theorem pentagonalSeriesExpand_of_ne_zero {p : ℕ} (hp : p ≠ 0) :
    pentagonalSeriesExpand R p = expand p hp (pentagonalSeries R) := by
  simp [pentagonalSeriesExpand, hp]

/-- At $p = 1$, `PowerSeries.pentagonalSeriesExpand` coincides with
`PowerSeries.pentagonalSeries`. -/
@[simp, grind =]
theorem pentagonalSeriesExpand_one : pentagonalSeriesExpand R 1 = pentagonalSeries R := by
  ext n
  rw [pentagonalSeriesExpand_of_ne_zero R one_ne_zero, coeff_expand 1 one_ne_zero,
    ite_eq_left (one_dvd n), Nat.div_one]

/-- For every $p \in \mathbb{N}$, the constant coefficient of
`PowerSeries.pentagonalSeriesExpand` is $1$. -/
@[simp, grind =]
theorem constantCoeff_pentagonalSeriesExpand (p : ℕ) :
    constantCoeff (pentagonalSeriesExpand R p) = 1 := by
  by_cases hp : p = 0
  · subst hp
    rw [pentagonalSeriesExpand_zero, map_one]
  · rw [pentagonalSeriesExpand_of_ne_zero R hp, constantCoeff_expand,
      constantCoeff_pentagonalSeries]

/-- The **formal $p$-core generating power series**
$\mathcal{F}_p(X) = E_p(X)^p \cdot E(X)^{-1} \in R\llbracket X \rrbracket$. -/
noncomputable def pCorePowerSeries (p : ℕ) : R⟦X⟧ :=
  (pentagonalSeriesExpand R p) ^ p * (pentagonalSeries R).invOfUnit 1

/-- Definitional formula for `PowerSeries.pCorePowerSeries`. -/
@[grind =]
theorem pCorePowerSeries_def (p : ℕ) :
    pCorePowerSeries R p =
      (pentagonalSeriesExpand R p) ^ p * (pentagonalSeries R).invOfUnit 1 := (rfl)

/-- Formal product identity: $\mathcal{F}_p(X) \cdot E(X) = E_p(X)^p$ in
$R\llbracket X \rrbracket$. -/
@[simp, grind =]
theorem pCorePowerSeries_mul_pentagonalSeries (p : ℕ) :
    pCorePowerSeries R p * pentagonalSeries R = (pentagonalSeriesExpand R p) ^ p := by
  rw [pCorePowerSeries_def, mul_assoc,
    invOfUnit_mul (pentagonalSeries R) 1 (constantCoeff_pentagonalSeries R), mul_one]

/-- For every $p \in \mathbb{N}$, the constant coefficient of `PowerSeries.pCorePowerSeries` is
$1$. -/
@[simp, grind =]
theorem constantCoeff_pCorePowerSeries (p : ℕ) :
    constantCoeff (pCorePowerSeries R p) = 1 := by
  have h := congrArg constantCoeff (pCorePowerSeries_mul_pentagonalSeries R p)
  rw [map_mul, constantCoeff_pentagonalSeries, mul_one, map_pow,
    constantCoeff_pentagonalSeriesExpand, one_pow] at h
  exact h

/-- At $p = 1$, the formal $1$-core generating power series equals $1 \in
R\llbracket X \rrbracket$. -/
@[simp, grind =]
theorem pCorePowerSeries_one : pCorePowerSeries R 1 = 1 := by
  rw [pCorePowerSeries_def, pentagonalSeriesExpand_one, pow_one, mul_comm,
    invOfUnit_mul (pentagonalSeries R) 1 (constantCoeff_pentagonalSeries R)]

end CommRing

/-- The **$n$-th integer coefficient** $a_p(n) = [X^n]\mathcal{F}_p(X) \in \mathbb{Z}$ of the
formal $p$-core generating series `PowerSeries.pCorePowerSeries ℤ p`. -/
noncomputable def pCoreSeq (p n : ℕ) : ℤ :=
  (pCorePowerSeries ℤ p).coeff n

/-- Definitional formula for `PowerSeries.pCoreSeq`. -/
@[grind =]
theorem pCoreSeq_def (p n : ℕ) : pCoreSeq p n = (pCorePowerSeries ℤ p).coeff n := (rfl)

/-- For every $p \in \mathbb{N}$, $a_p(0) = 1$. -/
@[simp, grind =]
theorem pCoreSeq_zero (p : ℕ) : pCoreSeq p 0 = 1 := by
  rw [pCoreSeq_def, coeff_zero_eq_constantCoeff, constantCoeff_pCorePowerSeries]

end PowerSeries

/-! ### Graded finite-weight equivalences for $p$-cores and $p$-quotients -/

namespace YoungDiagram

private theorem cons_sum_card_eq {d b : ℕ} (ab : Finset.antidiagonal b)
    (μ : {μ : YoungDiagram // μ.card = ab.1.1})
    (ν : {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.1.2}) :
    ∑ r : Fin (d + 1), (Fin.cons (α := fun _ ↦ YoungDiagram) μ.1 ν.1 r).card = b := by
  rw [Fin.sum_univ_succ, Fin.cons_zero]
  simpa [Fin.cons_succ, μ.2, ν.2] using Finset.mem_antidiagonal.mp ab.2

private theorem tupleSumCardStepEquiv_rightInv {d b : ℕ}
    (x : Σ ab : Finset.antidiagonal b, {μ : YoungDiagram // μ.card = ab.1.1} ×
      {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.1.2}) :
    (⟨⟨((Fin.cons (α := fun _ ↦ YoungDiagram) x.2.1.1 x.2.2.1 0).card,
        ∑ r : Fin d, (Fin.cons (α := fun _ ↦ YoungDiagram) x.2.1.1 x.2.2.1 r.succ).card),
      Finset.mem_antidiagonal.mpr
        ((Fin.sum_univ_succ fun r ↦
          (Fin.cons (α := fun _ ↦ YoungDiagram) x.2.1.1 x.2.2.1 r).card).symm.trans
          (cons_sum_card_eq x.1 x.2.1 x.2.2))⟩,
      ⟨Fin.cons (α := fun _ ↦ YoungDiagram) x.2.1.1 x.2.2.1 0, rfl⟩,
      ⟨fun r ↦ Fin.cons (α := fun _ ↦ YoungDiagram) x.2.1.1 x.2.2.1 r.succ, rfl⟩⟩ :
      Σ ab : Finset.antidiagonal b, {μ : YoungDiagram // μ.card = ab.1.1} ×
        {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.1.2}) = x := by
  rcases x with ⟨⟨⟨_, _⟩, _⟩, ⟨_, hμ⟩, ⟨_, hν⟩⟩
  dsimp only at hμ hν ⊢
  subst hμ hν
  rfl

/-- Recursive peel-off equivalence decomposing a $(d + 1)$-tuple of Young diagrams of total weight
$b$ into its head diagram and tail $d$-tuple along `Finset.antidiagonal`. -/
def tupleSumCardStepEquiv (d b : ℕ) :
    {ν : Fin (d + 1) → YoungDiagram // ∑ r : Fin (d + 1), (ν r).card = b} ≃
      Σ ab : Finset.antidiagonal b, {μ : YoungDiagram // μ.card = ab.1.1} ×
        {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.1.2} where
  toFun ν :=
    ⟨⟨((ν.1 0).card, ∑ r : Fin d, (ν.1 r.succ).card),
      Finset.mem_antidiagonal.mpr ((Fin.sum_univ_succ fun r ↦ (ν.1 r).card).symm.trans ν.2)⟩,
      ⟨ν.1 0, rfl⟩, ⟨fun r ↦ ν.1 r.succ, rfl⟩⟩
  invFun x :=
    ⟨Fin.cons (α := fun _ ↦ YoungDiagram) x.2.1.1 x.2.2.1, cons_sum_card_eq x.1 x.2.1 x.2.2⟩
  left_inv ν := Subtype.ext (Fin.cons_self_tail ν.1)
  right_inv := tupleSumCardStepEquiv_rightInv

/-- Forward evaluation formula for `YoungDiagram.tupleSumCardStepEquiv`. -/
@[simp, grind =]
theorem tupleSumCardStepEquiv_apply (d b : ℕ)
    (ν : {ν : Fin (d + 1) → YoungDiagram // ∑ r : Fin (d + 1), (ν r).card = b}) :
    tupleSumCardStepEquiv d b ν =
      ⟨⟨((ν.1 0).card, ∑ r : Fin d, (ν.1 r.succ).card),
        Finset.mem_antidiagonal.mpr ((Fin.sum_univ_succ fun r ↦ (ν.1 r).card).symm.trans ν.2)⟩,
        ⟨ν.1 0, rfl⟩, ⟨fun r ↦ ν.1 r.succ, rfl⟩⟩ := (rfl)

/-- Inverse evaluation formula for `YoungDiagram.tupleSumCardStepEquiv`, prepending the head diagram
to the tail $d$-tuple via `Fin.cons`. -/
@[simp, grind =]
theorem tupleSumCardStepEquiv_symm_apply (d b : ℕ)
    (x : Σ ab : Finset.antidiagonal b, {μ : YoungDiagram // μ.card = ab.1.1} ×
      {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.1.2}) :
    ((tupleSumCardStepEquiv d b).symm x).1 = Fin.cons x.2.1.1 x.2.2.1 := (rfl)

private theorem finite_youngDiagram_card (m : ℕ) : Finite {μ : YoungDiagram // μ.card = m} :=
  Finite.of_equiv m.Partition equivPartition.symm

private theorem finite_tuple_sum_card :
    ∀ (d k : ℕ), Finite {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = k}
  | 0, _ => Finite.of_injective (fun _ ↦ ()) fun _ _ _ ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r)
  | d + 1, k => by
    have : ∀ ab : Finset.antidiagonal k, Finite ({μ : YoungDiagram // μ.card = ab.1.1} ×
        {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.1.2}) := fun ab ↦ by
      have := finite_youngDiagram_card ab.1.1
      have := finite_tuple_sum_card d ab.1.2
      infer_instance
    exact Finite.of_equiv _ (tupleSumCardStepEquiv d k).symm

/-- Canonical equivalence between $p$-core Young diagrams of size $a$ and $p$-core integer
partitions of $a$. -/
def coreCardEquivPartition (p a : ℕ) :
    {μ : {μ : YoungDiagram // μ.IsCore p} // μ.1.card = a} ≃
      {π : a.Partition // π.IsCore p} where
  toFun := fun ⟨⟨μ, hμ⟩, hc⟩ ↦
    ⟨μ.toPartition hc, Nat.Partition.isCore_iff.mpr ((ofPartition_toPartition hc).symm ▸ hμ)⟩
  invFun := fun ⟨π, hπ⟩ ↦ ⟨⟨ofPartition π, hπ⟩, card_ofPartition π⟩
  left_inv := fun ⟨⟨_, _⟩, hc⟩ ↦ Subtype.ext (Subtype.ext (ofPartition_toPartition hc))
  right_inv := fun ⟨_, _⟩ ↦ Subtype.ext toPartition_ofPartition

/-- Forward evaluation of `YoungDiagram.coreCardEquivPartition` on underlying partitions via
`YoungDiagram.toPartition`. -/
@[simp, grind =]
theorem coreCardEquivPartition_apply_val (p a : ℕ)
    (μ : {μ : {μ : YoungDiagram // μ.IsCore p} // μ.1.card = a}) :
    (coreCardEquivPartition p a μ).1 = μ.1.1.toPartition μ.2 := (rfl)

/-- Inverse evaluation of `YoungDiagram.coreCardEquivPartition` on underlying Young diagrams via
`YoungDiagram.ofPartition`. -/
@[simp, grind =]
theorem coreCardEquivPartition_symm_apply_val (p a : ℕ)
    (π : {π : a.Partition // π.IsCore p}) :
    ((coreCardEquivPartition p a).symm π).1.1 = ofPartition π.1 := (rfl)

private theorem finite_core_card (p a : ℕ) :
    Finite {μ : {μ : YoungDiagram // μ.IsCore p} // μ.1.card = a} :=
  Finite.of_equiv _ (coreCardEquivPartition p a).symm

private theorem card_core_card_eq_numPCorePartitions (p a : ℕ) :
    Nat.card {μ : {μ : YoungDiagram // μ.IsCore p} // μ.1.card = a} =
      Nat.Partition.numPCorePartitions p a := by
  rw [Nat.card_congr (coreCardEquivPartition p a), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.Partition.numPCorePartitions_def]

private theorem card_pCoreQuotientEquiv_symm_of_sum_eq {p n : ℕ} (hp : 1 ≤ p)
    (k : Fin (n / p + 1)) (μ₀ : {μ : YoungDiagram // μ.IsCore p}) (hμ₀ : μ₀.1.card = n - p * k.1)
    (ν : Fin p → YoungDiagram) (hν : ∑ r : Fin p, (ν r).card = k.1) :
    ((pCoreQuotientEquiv p hp).symm (μ₀, ν)).card = n := by
  have hk : k.1 * p ≤ n := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp k.2)
  have hw := card_eq_card_pCore_add_mul_sum_pQuotient p hp ((pCoreQuotientEquiv p hp).symm (μ₀, ν))
  rw [Equiv.apply_symm_apply] at hw
  rw [hw, hμ₀, hν, mul_comm p k.1, Nat.sub_add_cancel hk]

private theorem sum_card_pQuotient_lt_div_succ {p n : ℕ} (hp : 1 ≤ p) {μ : YoungDiagram}
    (hμ : μ.card = n) :
    ∑ r : Fin p, ((pCoreQuotientEquiv p hp μ).2 r).card < n / p + 1 := by
  have hw := card_eq_card_pCore_add_mul_sum_pQuotient p hp μ
  refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr ?_)
  rw [mul_comm]
  omega

private theorem card_pCore_eq_sub_mul_sum {p n : ℕ} (hp : 1 ≤ p) {μ : YoungDiagram}
    (hμ : μ.card = n) :
    (pCoreQuotientEquiv p hp μ).1.1.card =
      n - p * ∑ r : Fin p, ((pCoreQuotientEquiv p hp μ).2 r).card := by
  have := card_eq_card_pCore_add_mul_sum_pQuotient p hp μ
  omega

private theorem pCoreQuotientCardEquiv_leftInv {p n : ℕ} (hp : 1 ≤ p) :
    Function.LeftInverse
      (fun μ : {μ : YoungDiagram // μ.card = n} ↦
        (⟨⟨∑ r : Fin p, ((pCoreQuotientEquiv p hp μ.1).2 r).card,
            sum_card_pQuotient_lt_div_succ hp μ.2⟩,
          ⟨(pCoreQuotientEquiv p hp μ.1).1, card_pCore_eq_sub_mul_sum hp μ.2⟩,
          ⟨(pCoreQuotientEquiv p hp μ.1).2, rfl⟩⟩ :
          Σ k : Fin (n / p + 1),
            {μ₀ : {μ : YoungDiagram // μ.IsCore p} // μ₀.1.card = n - p * k.1} ×
              {ν : Fin p → YoungDiagram // ∑ r : Fin p, (ν r).card = k.1}))
      (fun x ↦ ⟨(pCoreQuotientEquiv p hp).symm (x.2.1.1, x.2.2.1),
        card_pCoreQuotientEquiv_symm_of_sum_eq hp x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2⟩) := by
  rintro ⟨⟨kval, hklt⟩, ⟨μ₀, hμ₀c⟩, ⟨ν, hνc⟩⟩
  dsimp only
  have heq := (pCoreQuotientEquiv p hp).apply_symm_apply (μ₀, ν)
  have hkval : ∑ r : Fin p,
      ((pCoreQuotientEquiv p hp ((pCoreQuotientEquiv p hp).symm (μ₀, ν))).2 r).card = kval :=
    (congrArg (fun g : Fin p → YoungDiagram ↦ ∑ r : Fin p, (g r).card)
      (congrArg Prod.snd heq)).trans hνc
  subst hkval
  exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext (Subtype.ext (congrArg Prod.fst heq))
    (Subtype.ext (congrArg Prod.snd heq))))

/-- **Graded $p$-core / $p$-quotient equivalence** decomposing Young diagrams of size $n$ (for
$1 \le p$) by quotient weight $0 \le k \le \lfloor n / p \rfloor$ into a $p$-core of size $n - p k$
and a $p$-tuple of Young diagrams of total weight $k$. -/
noncomputable def pCoreQuotientCardEquiv (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    (Σ k : Fin (n / p + 1),
      {μ₀ : {μ : YoungDiagram // μ.IsCore p} // μ₀.1.card = n - p * k.1} ×
        {ν : Fin p → YoungDiagram // ∑ r : Fin p, (ν r).card = k.1}) ≃
      {μ : YoungDiagram // μ.card = n} where
  toFun x :=
    ⟨(pCoreQuotientEquiv p hp).symm (x.2.1.1, x.2.2.1),
      card_pCoreQuotientEquiv_symm_of_sum_eq hp x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2⟩
  invFun μ :=
    ⟨⟨∑ r : Fin p, ((pCoreQuotientEquiv p hp μ.1).2 r).card,
      sum_card_pQuotient_lt_div_succ hp μ.2⟩,
      ⟨(pCoreQuotientEquiv p hp μ.1).1, card_pCore_eq_sub_mul_sum hp μ.2⟩,
      ⟨(pCoreQuotientEquiv p hp μ.1).2, rfl⟩⟩
  left_inv := pCoreQuotientCardEquiv_leftInv hp
  right_inv μ := Subtype.ext ((pCoreQuotientEquiv p hp).symm_apply_apply μ.1)

/-- Forward evaluation of `YoungDiagram.pCoreQuotientCardEquiv` on underlying Young diagrams via
`(YoungDiagram.pCoreQuotientEquiv p hp).symm`. -/
@[simp, grind =]
theorem pCoreQuotientCardEquiv_apply_val (p : ℕ) (hp : 1 ≤ p) (n : ℕ)
    (x : Σ k : Fin (n / p + 1),
      {μ₀ : {μ : YoungDiagram // μ.IsCore p} // μ₀.1.card = n - p * k.1} ×
        {ν : Fin p → YoungDiagram // ∑ r : Fin p, (ν r).card = k.1}) :
    (pCoreQuotientCardEquiv p hp n x).1 =
      (pCoreQuotientEquiv p hp).symm (x.2.1.1, x.2.2.1) := (rfl)

/-- The quotient-weight component of `(YoungDiagram.pCoreQuotientCardEquiv p hp n).symm` equals the
sum of sizes of the $p$-quotient diagrams. -/
@[simp, grind =]
theorem pCoreQuotientCardEquiv_symm_apply_fst_val (p : ℕ) (hp : 1 ≤ p) (n : ℕ)
    (μ : {μ : YoungDiagram // μ.card = n}) :
    ((pCoreQuotientCardEquiv p hp n).symm μ).1.1 =
      ∑ r : Fin p, ((pCoreQuotientEquiv p hp μ.1).2 r).card := (rfl)

end YoungDiagram

/-! ### Exact $p$-core generating power series and coefficient theorems -/

namespace PowerSeries

private theorem coeff_pow_partitionSeries (R : Type*) [CommRing R] :
    ∀ (d k : ℕ), ((Nat.Partition.partitionSeries R) ^ d).coeff k =
      (Nat.card {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = k} : R)
  | 0, k => by
    rw [pow_zero, coeff_one]
    by_cases hk : k = 0
    · subst hk
      have : Unique {ν : Fin 0 → YoungDiagram // ∑ r : Fin 0, (ν r).card = 0} :=
        ⟨⟨Fin.elim0, by simp⟩, fun _ ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r)⟩
      rw [ite_eq_left rfl, Nat.card_unique, Nat.cast_one]
    · have : IsEmpty {ν : Fin 0 → YoungDiagram // ∑ r : Fin 0, (ν r).card = k} :=
        ⟨fun ⟨_, h⟩ ↦ hk (by simpa using h.symm)⟩
      rw [ite_eq_right hk, Nat.card_eq_zero.mpr (Or.inl inferInstance), Nat.cast_zero]
  | d + 1, k => by
    rw [pow_succ', coeff_mul]
    have : ∀ ab : Finset.antidiagonal k, Finite ({μ : YoungDiagram // μ.card = ab.1.1} ×
        {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.1.2}) := fun ab ↦ by
      have := YoungDiagram.finite_youngDiagram_card ab.1.1
      have := YoungDiagram.finite_tuple_sum_card d ab.1.2
      infer_instance
    rw [Nat.card_congr (YoungDiagram.tupleSumCardStepEquiv d k), Nat.card_sigma,
      Finset.sum_coe_sort (Finset.antidiagonal k) (fun ab ↦
        Nat.card ({μ : YoungDiagram // μ.card = ab.1} ×
          {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.2})), Nat.cast_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    have := YoungDiagram.finite_youngDiagram_card ab.1
    have := YoungDiagram.finite_tuple_sum_card d ab.2
    rw [Nat.Partition.coeff_partitionSeries, coeff_pow_partitionSeries R d ab.2, Nat.card_prod,
      Nat.cast_mul, Nat.card_congr YoungDiagram.equivPartition,
      Nat.card_eq_fintype_card (α := ab.1.Partition)]

/-- **Formal $p$-core / $p$-quotient Cauchy product identity**: over any commutative ring $R$ and
for every integer $1 \le p$, multiplying $\sum_{n=0}^\infty c_p(n) X^n$ by
$P_R(X^p)^p$ yields $P_R(X)$ in $R\llbracket X \rrbracket$. -/
theorem powerSeriesMk_numPCorePartitions_mul_expand_pow (R : Type*) [CommRing R] {p : ℕ}
    (hp : 1 ≤ p) :
    PowerSeries.mk (fun n ↦ (Nat.Partition.numPCorePartitions p n : R)) *
        (expand p (Nat.ne_of_gt hp) (Nat.Partition.partitionSeries R)) ^ p =
      Nat.Partition.partitionSeries R := by
  have hp0 : p ≠ 0 := Nat.ne_of_gt hp
  ext n
  rw [← map_pow, coeff_mul, Nat.Partition.coeff_partitionSeries]
  have : ∀ k : Fin (n / p + 1),
      Finite ({μ₀ : {μ : YoungDiagram // μ.IsCore p} // μ₀.1.card = n - p * k.1} ×
        {ν : Fin p → YoungDiagram // ∑ r : Fin p, (ν r).card = k.1}) := fun k ↦ by
    have := YoungDiagram.finite_core_card p (n - p * k.1)
    have := YoungDiagram.finite_tuple_sum_card p k.1
    infer_instance
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr YoungDiagram.equivPartition,
    ← Nat.card_congr (YoungDiagram.pCoreQuotientCardEquiv p hp n), Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦
      Nat.card ({μ₀ : {μ : YoungDiagram // μ.IsCore p} // μ₀.1.card = n - p * k} ×
        {ν : Fin p → YoungDiagram // ∑ r : Fin p, (ν r).card = k})), Nat.cast_sum]
  simp_rw [coeff_mk, coeff_expand p hp0, mul_ite, mul_zero, ← Finset.sum_filter, Nat.card_prod,
    Nat.cast_mul, YoungDiagram.card_core_card_eq_numPCorePartitions,
    coeff_pow_partitionSeries R]
  symm
  refine Finset.sum_bij (fun k _ ↦ (n - p * k, p * k)) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.snd h)) (fun ⟨_, _⟩ hab ↦ ?_)
    (fun k _ ↦ by rw [Nat.mul_div_cancel_left k hp])
  · have hkp : k * p ≤ n :=
      (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [mul_comm] at hkp
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), dvd_mul_right p k⟩
  · obtain ⟨hab, k, rfl⟩ := Finset.mem_filter.mp hab
    have hk := Finset.mem_antidiagonal.mp hab
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr ?_)),
      by ext <;> omega⟩
    rw [mul_comm]
    omega

/-- **Generating power series of $p$-core partitions**: over any commutative ring $R$ and for every
integer $1 \le p$, $\sum_{n=0}^\infty c_p(n) X^n = \mathcal{F}_p(X) = E(X^p)^p E(X)^{-1}$ in
$R\llbracket X \rrbracket$. -/
theorem powerSeriesMk_numPCorePartitions_eq_pCorePowerSeries (R : Type*) [CommRing R] {p : ℕ}
    (hp : 1 ≤ p) :
    PowerSeries.mk (fun n ↦ (Nat.Partition.numPCorePartitions p n : R)) =
      pCorePowerSeries R p := by
  have hp0 : p ≠ 0 := Nat.ne_of_gt hp
  let P := Nat.Partition.partitionSeries R
  have hexp : expand p hp0 P * expand p hp0 (pentagonalSeries R) = 1 := by
    rw [← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries R, map_one]
  calc PowerSeries.mk (fun n ↦ (Nat.Partition.numPCorePartitions p n : R))
      = (PowerSeries.mk (fun n ↦ (Nat.Partition.numPCorePartitions p n : R)) *
          (expand p hp0 P) ^ p) * (expand p hp0 (pentagonalSeries R)) ^ p := by
        rw [mul_assoc, ← mul_pow, hexp, one_pow, mul_one]
    _ = pCorePowerSeries R p := by
        rw [powerSeriesMk_numPCorePartitions_mul_expand_pow R hp, pCorePowerSeries_def,
          pentagonalSeriesExpand_of_ne_zero R hp0, invOfUnit_pentagonalSeries_eq_partitionSeries,
          mul_comm]

/-- For every integer $1 \le p$ and every $n \in \mathbb{N}$, the combinatorial $p$-core partition
count $c_p(n)$ equals the $n$-th formal series coefficient `PowerSeries.pCoreSeq` at $(p, n)$. -/
theorem numPCorePartitions_eq_pCoreSeq {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (Nat.Partition.numPCorePartitions p n : ℤ) = pCoreSeq p n := by
  rw [pCoreSeq_def, ← powerSeriesMk_numPCorePartitions_eq_pCorePowerSeries ℤ hp, coeff_mk]

/-- For every $2 \le p$, the $1$-st coefficient $a_p(1)$ of the formal $p$-core generating series
equals $1$. -/
theorem pCoreSeq_one {p : ℕ} (hp : 2 ≤ p) : pCoreSeq p 1 = 1 := by
  rw [← numPCorePartitions_eq_pCoreSeq (by omega), Nat.Partition.numPCorePartitions_one hp]
  rfl

/-- Sharpness witness for `2 ≤ p` in `PowerSeries.pCoreSeq_one`: at $p = 1$, $a_1(1) = 0$
(since `pCorePowerSeries ℤ 1 = 1`). -/
theorem pCoreSeq_one_one : pCoreSeq 1 1 = 0 := by
  rw [pCoreSeq_def, pCorePowerSeries_one, coeff_one]
  simp

/-- Nontriviality witness: the formal $2$-core generating power series
`PowerSeries.pCorePowerSeries ℤ 2` is distinct from $1$ (its linear coefficient is $1$, whereas
that of $1$ is $0$). -/
theorem pCorePowerSeries_two_ne_one : pCorePowerSeries ℤ 2 ≠ 1 := by
  intro h
  have h1 : pCoreSeq 2 1 = 1 := pCoreSeq_one (by decide)
  rw [pCoreSeq_def, h, coeff_one] at h1
  simp at h1

/-- Separation witness at $p = 2$: $a_2(2) = 0$ (whereas $a_2(1) = 1$), since every partition of
$2$ has a cell of hook length $2$. -/
theorem pCoreSeq_two_two : pCoreSeq 2 2 = 0 := by
  rw [← numPCorePartitions_eq_pCoreSeq (by decide)]
  suffices Nat.Partition.numPCorePartitions 2 2 = 0 by simp [this]
  rw [Nat.Partition.numPCorePartitions_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hcore
  set μ := YoungDiagram.ofPartition π
  have hcard : μ.card = 2 := YoungDiagram.card_ofPartition π
  have hsum : ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i = 2 := by
    rw [← YoungDiagram.card_eq_sum_range_rowLen μ le_rfl, hcard]
  have hpos : ∀ i < μ.colLen 0, 1 ≤ μ.rowLen i := fun i hi ↦
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
  have hcol_le : μ.colLen 0 ≤ 2 := by
    have h1 : μ.colLen 0 ≤ ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i := by
      calc μ.colLen 0 = ∑ _i ∈ Finset.range (μ.colLen 0), 1 := by simp
        _ ≤ ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i :=
          Finset.sum_le_sum fun i hi ↦ hpos i (Finset.mem_range.mp hi)
    omega
  have hcol_pos : 1 ≤ μ.colLen 0 := by
    by_contra h0
    have : μ.colLen 0 = 0 := by omega
    simp [this] at hsum
  have h00 : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hcol_pos
  have hhl : μ.hookLength (0, 0) = 2 := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
    dsimp only
    have : μ.colLen 0 = 1 ∨ μ.colLen 0 = 2 := by omega
    rcases this with hc1 | hc2
    · rw [hc1, Finset.sum_range_one] at hsum; omega
    · rw [hc2, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      have := hpos 0 (by omega); have := hpos 1 (by omega); omega
  exact hcore (0, 0) h00 (by rw [hhl])

end PowerSeries

end
