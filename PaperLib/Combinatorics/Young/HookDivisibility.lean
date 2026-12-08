module

public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import PaperLib.Combinatorics.Young.Abacus
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Probability.Distributions.Gamma

import PaperLib.Combinatorics.Young.CoreSeries
import PaperLib.Combinatorics.Young.HookMultiplicity
import PaperLib.NumberTheory.QSeries.RamanujanTheta
import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
import Mathlib.Data.Finset.NatDivisors

/-!
# Hook-Length Divisibility, Quotient Generating Functions, and Small-Core Formulas

This module develops the enumerative, arithmetic, and analytic theory of $t$-divisible hook
lengths in Young diagrams (`YoungDiagram`) and integer partitions (`Nat.Partition`), following
James–Kerber, *The Representation Theory of the Symmetric Group* (1981), Granville–Ono, *Defect
zero $p$-blocks for finite simple groups*, Trans. Amer. Math. Soc. 348 (1996), Han, *The
Nekrasov–Okounkov hook length formula: refinement, elementary proof, extension and applications*,
Ann. Inst. Fourier 60 (2010), Han–Ono, *Hook lengths and $3$-cores*, Ann. Comb. 15 (2011), and
Griffin–Ono–Tsai, *Distributions of hook lengths in integer partitions*, Proc. Amer. Math. Soc.
Ser. B 9 (2022):

1. **Hook-divisibility cell sets and the James–Kerber $t$-quotient theorem**:
   `YoungDiagram.hookDivCells`, `YoungDiagram.hookDivCount`, `Nat.Partition.hookDivCount`, and
   `YoungDiagram.hookDivCount_eq_sum_card_pQuotient` ($\mathrm{hookDivCount}_t(\mu) =
   \sum_{r = 0}^{t - 1} |\nu_r|$), with weight bound $t \cdot \mathrm{hookDivCount}_t(\mu) \le
   |\mu|$.
2. **Colored-partition fiber formula, polynomial $P_t(n, X)$, and generating function**:
   `Nat.Partition.numPartitionsWithHookDivCount`, `Nat.Partition.numPartitionsWithHookDivCount_eq`
   ($p_t(m, n) = c_t(n - t m)\, p_{(t)}(m)$), `Nat.Partition.hookDivPoly`, and the complex
   analytic product identity `Nat.Partition.tsum_eval_hookDivPoly_eq_tprod`.
3. **Exact arithmetic of $2$-cores and $3$-cores**: Gauss's triangular-number formula
   (`Nat.Partition.numPCorePartitions_two`), Granville–Ono's Legendre divisor-sum formula
   (`Nat.Partition.numPCorePartitions_three_eq_sum_legendreSym`), vanishing and square-parity
   characterizations, and concrete benchmark witnesses.
4. **Gamma limiting distribution conjecture for $t \ge 4$**: defines the empirical CDF
   `Nat.Partition.hookDivCDF` of the rescaled statistic $\frac{(n - t\, h_t(\pi))\pi}{\sqrt{3(t -
   1)n}}$, states the Griffin–Ono–Tsai Gamma distribution conjecture
   `Nat.Partition.HookLengthGammaLimitConjecture` (convergence in distribution to
   `ProbabilityTheory.gammaMeasure`), proves its integral and nonnegative-axis equivalences, and
   proves unconditional lattice-sequence inhabitation
   (`Nat.Partition.exists_tendsto_hookDivLattice`).

## Main declarations

- `YoungDiagram.hookDivCells`, `YoungDiagram.hookDivCount`,
  `YoungDiagram.hookDivCount_eq_zero_iff_isCore`,
  `YoungDiagram.hookDivCount_eq_sum_card_pQuotient`, `YoungDiagram.mul_hookDivCount_le_card`,
  `YoungDiagram.hookDivCount_le_div`,
  `YoungDiagram.natCard_tuple_sum_card_eq_weightedPartitionCount`.
- `Nat.Partition.hookDivCount`, `Nat.Partition.numPartitionsWithHookDivCount`,
  `Nat.Partition.numPartitionsWithHookDivCount_eq`, `Nat.Partition.hookDivPoly`,
  `Nat.Partition.summable_eval_hookDivPoly_mul_pow`,
  `Nat.Partition.tsum_eval_hookDivPoly_eq_tprod`.
- `Nat.Partition.numPCorePartitions_two`,
  `Nat.Partition.numPCorePartitions_three_eq_sum_legendreSym`,
  `Nat.Partition.numPCorePartitions_three_eq_zero_iff`,
  `Nat.Partition.odd_numPCorePartitions_three_iff`,
  `Nat.Partition.numPCorePartitions_two_witnesses`,
  `Nat.Partition.numPCorePartitions_three_and_hookDiv_witnesses`.
- `Nat.Partition.hookDivCDF`, `Nat.Partition.hookDivCDF_eq_sum_numPartitionsWithHookDivCount`,
  `Nat.Partition.HookLengthGammaLimitConjecture`,
  `Nat.Partition.hookLengthGammaLimitConjecture_iff_integral`,
  `Nat.Partition.hookDivCDF_tendsto_of_neg`, `Nat.Partition.exists_tendsto_hookDivLattice`.
-/

public section

open Filter
open scoped BigOperators Topology

namespace YoungDiagram

/-! ### Hook-divisibility cell sets, counts, and the James–Kerber $t$-quotient theorem -/

/-- The finite set of cells of `μ` whose hook length is divisible by `t`. -/
def hookDivCells (t : ℕ) (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun c ↦ t ∣ μ.hookLength c

/-- Definitional formula for `YoungDiagram.hookDivCells`. -/
theorem hookDivCells_def (t : ℕ) (μ : YoungDiagram) :
    μ.hookDivCells t = μ.cells.filter fun c ↦ t ∣ μ.hookLength c := by rfl

@[simp, grind =]
theorem mem_hookDivCells {t : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ μ.hookDivCells t ↔ c ∈ μ ∧ t ∣ μ.hookLength c := by simp [hookDivCells_def]

@[simp, grind =]
theorem hookDivCells_bot (t : ℕ) : (⊥ : YoungDiagram).hookDivCells t = ∅ := by ext c; simp

@[simp, grind =]
theorem hookDivCells_zero (μ : YoungDiagram) : μ.hookDivCells 0 = ∅ := by
  ext c
  simp only [mem_hookDivCells, zero_dvd_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun _ ↦ (μ.hookLength_pos c).ne'

@[simp, grind =]
theorem hookDivCells_one (μ : YoungDiagram) : μ.hookDivCells 1 = μ.cells := by ext c; simp

/-- Transposition maps the $t$-divisible hook cells of `μ` onto those of `μ.transpose` by swapping
coordinates. -/
theorem hookDivCells_transpose (t : ℕ) (μ : YoungDiagram) :
    μ.transpose.hookDivCells t = (μ.hookDivCells t).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext c; rw [Finset.mem_map_equiv]
  simp only [mem_hookDivCells, mem_transpose, hookLength_transpose, Equiv.prodComm_symm,
    Equiv.prodComm_apply]

/-- The **$t$-divisible hook count** of a Young diagram `μ`: the number of cells of `μ` whose hook
length is divisible by `t`. -/
def hookDivCount (t : ℕ) (μ : YoungDiagram) : ℕ := (μ.hookDivCells t).card

/-- Definitional formula for `YoungDiagram.hookDivCount`. -/
theorem hookDivCount_def (t : ℕ) (μ : YoungDiagram) :
    μ.hookDivCount t = (μ.hookDivCells t).card := by rfl

@[simp, grind =]
theorem hookDivCount_bot (t : ℕ) : (⊥ : YoungDiagram).hookDivCount t = 0 := by
  rw [hookDivCount_def, hookDivCells_bot, Finset.card_empty]

@[simp, grind =]
theorem hookDivCount_zero (μ : YoungDiagram) : μ.hookDivCount 0 = 0 := by
  rw [hookDivCount_def, hookDivCells_zero, Finset.card_empty]

@[simp, grind =]
theorem hookDivCount_one (μ : YoungDiagram) : μ.hookDivCount 1 = μ.card := by
  rw [hookDivCount_def, hookDivCells_one]

@[simp, grind =]
theorem hookDivCount_transpose (t : ℕ) (μ : YoungDiagram) :
    μ.transpose.hookDivCount t = μ.hookDivCount t := by
  rw [hookDivCount_def, hookDivCount_def, hookDivCells_transpose, Finset.card_map]

/-- A Young diagram `μ` has zero $t$-divisible hooks if and only if `μ` is a $t$-core. -/
theorem hookDivCount_eq_zero_iff_isCore (t : ℕ) (μ : YoungDiagram) :
    μ.hookDivCount t = 0 ↔ μ.IsCore t := by
  rw [hookDivCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_hookDivCells, isCore_iff, not_and]

private def hookDivGapSet (t : ℕ) (μ : YoungDiagram) : Set (ℤ × ℕ) :=
  {bm | bm.1 ∈ Set.range μ.intBetaNumber ∧ 1 ≤ bm.2 ∧
    bm.1 - (t : ℤ) * (bm.2 : ℤ) ∉ Set.range μ.intBetaNumber}

private theorem bijOn_hookDivCells_hookDivGapSet {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    Set.BijOn (fun c : ℕ × ℕ ↦ (μ.intBetaNumber c.1, μ.hookLength c / t))
      (↑(μ.hookDivCells t)) (hookDivGapSet t μ) := by
  refine ⟨fun c hc ↦ ?_, ?_, fun ⟨b, m⟩ hbm ↦ ?_⟩
  · obtain ⟨hcμ, hdvd⟩ := mem_hookDivCells.mp hc
    have hpos := μ.hookLength_pos c
    have hmul := Nat.mul_div_cancel' hdvd
    have hm1 : 1 ≤ μ.hookLength c / t := by
      rcases Nat.eq_zero_or_pos (μ.hookLength c / t) with h0 | hp
      · rw [h0, mul_zero] at hmul; omega
      · exact hp
    have hnot := (μ.exists_mem_and_hookLength_eq_iff c.1 hpos).mp ⟨c.2, hcμ, rfl⟩
    exact ⟨⟨c.1, rfl⟩, hm1, by rwa [← hmul, Nat.cast_mul] at hnot⟩
  · rintro ⟨i₁, j₁⟩ hc₁ ⟨i₂, j₂⟩ hc₂ heq
    obtain ⟨hc₁μ, hdvd₁⟩ := mem_hookDivCells.mp hc₁
    obtain ⟨hc₂μ, hdvd₂⟩ := mem_hookDivCells.mp hc₂
    dsimp only at heq
    obtain rfl : i₁ = i₂ := μ.strictAnti_intBetaNumber.injective (congrArg Prod.fst heq)
    have hq : μ.hookLength (i₁, j₁) / t = μ.hookLength (i₁, j₂) / t := congrArg Prod.snd heq
    have hlen : μ.hookLength (i₁, j₁) = μ.hookLength (i₁, j₂) := by
      rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, hq]
    exact Prod.ext rfl (eq_of_hookLength_eq_row hc₁μ hc₂μ hlen)
  · obtain ⟨⟨i, rfl⟩, hm1, hnot⟩ := hbm
    have hnot' : μ.intBetaNumber i - ((t * m : ℕ) : ℤ) ∉ Set.range μ.intBetaNumber := by
      rwa [Nat.cast_mul]
    obtain ⟨j, hij, hlen⟩ := (μ.exists_mem_and_hookLength_eq_iff i (Nat.mul_pos ht hm1)).mpr hnot'
    refine ⟨(i, j), mem_hookDivCells.mpr ⟨hij, ⟨m, hlen⟩⟩, ?_⟩
    dsimp only
    rw [hlen, Nat.mul_div_cancel_left m ht]

private theorem natCard_hookDivGapSet {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    Nat.card (hookDivGapSet t μ) = μ.hookDivCount t := by
  rw [← Nat.card_congr (bijOn_hookDivCells_hookDivGapSet ht μ).equiv, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, hookDivCount_def]

private theorem finite_hookDivGapSet {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    Finite (hookDivGapSet t μ) :=
  Finite.of_equiv _ (bijOn_hookDivCells_hookDivGapSet ht μ).equiv

/-- **James–Kerber abacus theorem for $t$-divisible hooks**: for $1 \le t$ and any Young diagram
`μ`, the number of cells of `μ` with hook length divisible by $t$ equals the total weight of its
$t$-quotient diagrams under `YoungDiagram.pCoreQuotientEquiv`. -/
theorem hookDivCount_eq_sum_card_pQuotient {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.hookDivCount t = ∑ r : Fin t, ((pCoreQuotientEquiv t ht μ).2 r).card := by
  set ν := (pCoreQuotientEquiv t ht μ).2
  set c := μ.pAbacusCharge t ht
  have hmem (r : Fin t) (z : ℤ) :
      (t : ℤ) * (z + c r) + (r.1 : ℤ) ∈ Set.range μ.intBetaNumber ↔
        z ∈ Set.range (ν r).intBetaNumber := by
    rw [Set.mem_range, ← mem_abacusRunner_iff,
      abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv t ht μ r, mem_shiftedBetaSet_iff,
      Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
  have hequiv : (Σ r : Fin t, hookDivGapSet 1 (ν r)) ≃ hookDivGapSet t μ :=
    Equiv.ofBijective
      (fun x ↦ ⟨((t : ℤ) * (x.2.1.1 + c x.1) + (x.1.1 : ℤ), x.2.1.2),
        (hmem x.1 x.2.1.1).mpr x.2.2.1, x.2.2.2.1, fun hsub ↦ x.2.2.2.2 <| by
          have hrew : (t : ℤ) * (x.2.1.1 + c x.1) + (x.1.1 : ℤ) - (t : ℤ) * (x.2.1.2 : ℤ) =
              (t : ℤ) * ((x.2.1.1 - (x.2.1.2 : ℤ)) + c x.1) + (x.1.1 : ℤ) := by ring
          simpa [one_mul] using (hmem x.1 (x.2.1.1 - (x.2.1.2 : ℤ))).mp (hrew ▸ hsub)⟩)
      ⟨fun ⟨r₁, ⟨⟨q₁, m₁⟩, h₁⟩⟩ ⟨r₂, ⟨⟨q₂, m₂⟩, h₂⟩⟩ heq ↦ by
        have hfst := congrArg (fun y : hookDivGapSet t μ ↦ y.1.1) heq
        have hsnd : m₁ = m₂ := congrArg (fun y : hookDivGapSet t μ ↦ y.1.2) heq
        dsimp only at hfst hsnd; subst hsnd
        have hmod := congrArg (· % (t : ℤ)) hfst
        rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₁.2),
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₂.2)] at hmod
        obtain rfl : r₁ = r₂ := Fin.ext (Int.ofNat.inj hmod)
        have hq : q₁ = q₂ := by
          have := mul_left_cancel₀ (by omega : (t : ℤ) ≠ 0)
            (by linarith : (t : ℤ) * (q₁ + c r₁) = (t : ℤ) * (q₂ + c r₁))
          linarith
        subst hq; rfl,
      fun ⟨⟨b, m⟩, hb, hm1, hnot⟩ ↦ by
        have hr_nn : 0 ≤ b % (t : ℤ) := Int.emod_nonneg b (by omega)
        have hr_lt : (b % (t : ℤ)).toNat < t := by
          have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < t); omega
        let r : Fin t := ⟨(b % (t : ℤ)).toNat, hr_lt⟩
        let q : ℤ := b / (t : ℤ) - c r
        have hb_eq : (t : ℤ) * (q + c r) + (r.1 : ℤ) = b := by
          dsimp only [q, r]
          rw [sub_add_cancel, Int.toNat_of_nonneg hr_nn]
          exact Int.mul_ediv_add_emod b (t : ℤ)
        refine ⟨⟨r, ⟨(q, m), (hmem r q).mp (hb_eq.symm ▸ hb), hm1, fun hsub ↦ hnot ?_⟩⟩,
          Subtype.ext (Prod.ext hb_eq rfl)⟩
        have hrew : b - (t : ℤ) * (m : ℤ) = (t : ℤ) * ((q - (m : ℤ)) + c r) + (r.1 : ℤ) := by
          rw [← hb_eq]; ring
        exact hrew ▸ (hmem r (q - (m : ℤ))).mpr (by simpa [one_mul] using hsub)⟩
  have : ∀ r : Fin t, Finite (hookDivGapSet 1 (ν r)) :=
    fun r ↦ finite_hookDivGapSet le_rfl (ν r)
  rw [← natCard_hookDivGapSet ht μ, ← Nat.card_congr hequiv, Nat.card_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [natCard_hookDivGapSet le_rfl (ν r), hookDivCount_one]

/-- For every $t \in \mathbb{N}$ and Young diagram `μ`, $t \cdot \mathrm{hookDivCount}_t(\mu) \le
|\mu|$. -/
theorem mul_hookDivCount_le_card (t : ℕ) (μ : YoungDiagram) :
    t * μ.hookDivCount t ≤ μ.card := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [hookDivCount_eq_sum_card_pQuotient ht μ, card_eq_card_pCore_add_mul_sum_pQuotient t ht μ]
    exact Nat.le_add_left _ _

/-- For $1 \le t$, a Young diagram `μ` has at most $\lfloor |\mu| / t \rfloor$ cells of hook
length divisible by $t$. -/
theorem hookDivCount_le_div {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.hookDivCount t ≤ μ.card / t := by
  rw [Nat.le_div_iff_mul_le ht, mul_comm]; exact mul_hookDivCount_le_card t μ

private theorem finite_tuple_sum_card :
    ∀ (d k : ℕ), Finite {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = k}
  | 0, _ => Finite.of_injective (fun _ ↦ ()) fun _ _ _ ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r)
  | d + 1, k => by
    have : ∀ ab : Finset.antidiagonal k, Finite ({μ : YoungDiagram // μ.card = ab.1.1} ×
        {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.1.2}) := fun ab ↦ by
      have : Finite {μ : YoungDiagram // μ.card = ab.1.1} :=
        Finite.of_equiv _ equivPartition.symm
      have := finite_tuple_sum_card d ab.1.2
      infer_instance
    exact Finite.of_equiv _ (tupleSumCardStepEquiv d k).symm

/-- The number of $d$-tuples of Young diagrams of total weight $m$ equals the $d$-colored
partition count `Combinatorics.weightedPartitionCount (fun _ ↦ d) m`. -/
theorem natCard_tuple_sum_card_eq_weightedPartitionCount :
    ∀ (d m : ℕ), Nat.card {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = m} =
      Combinatorics.weightedPartitionCount (fun _ ↦ d) m
  | 0, m => by
    rw [Combinatorics.weightedPartitionCount_zero_fun]
    by_cases hm : m = 0
    · subst hm
      have : Unique {ν : Fin 0 → YoungDiagram // ∑ r : Fin 0, (ν r).card = 0} :=
        ⟨⟨Fin.elim0, by simp⟩, fun _ ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r)⟩
      rw [ite_eq_left rfl, Nat.card_unique]
    · have : IsEmpty {ν : Fin 0 → YoungDiagram // ∑ r : Fin 0, (ν r).card = m} :=
        ⟨fun ⟨_, h⟩ ↦ hm (by simpa using h.symm)⟩
      rw [ite_eq_right hm, Nat.card_eq_zero.mpr (Or.inl inferInstance)]
  | d + 1, m => by
    have hfin_yd (a : ℕ) : Finite {μ : YoungDiagram // μ.card = a} :=
      Finite.of_equiv _ equivPartition.symm
    have : ∀ ab : Finset.antidiagonal m, Finite ({μ : YoungDiagram // μ.card = ab.1.1} ×
        {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.1.2}) := fun ab ↦ by
      have := hfin_yd ab.1.1; have := finite_tuple_sum_card d ab.1.2; infer_instance
    rw [Nat.card_congr (tupleSumCardStepEquiv d m), Nat.card_sigma,
      Finset.sum_coe_sort (Finset.antidiagonal m) (fun ab ↦
        Nat.card ({μ : YoungDiagram // μ.card = ab.1} ×
          {ν : Fin d → YoungDiagram // ∑ r : Fin d, (ν r).card = ab.2})),
      show (fun _ : ℕ ↦ d + 1) = (fun k : ℕ ↦ (fun _ ↦ 1) k + (fun _ ↦ d) k) by
        ext; exact Nat.add_comm d 1,
      Combinatorics.weightedPartitionCount_add]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    have := hfin_yd ab.1; have := finite_tuple_sum_card d ab.2
    rw [Nat.card_prod, Nat.card_congr equivPartition, Nat.card_eq_fintype_card,
      Combinatorics.weightedPartitionCount_const_one,
      natCard_tuple_sum_card_eq_weightedPartitionCount d ab.2]

end YoungDiagram

/-! ### Partition hook-divisibility counts, generating polynomials, and analytic product -/

namespace Nat.Partition

/-- The **$t$-divisible hook count** of an integer partition `π`: the number of cells in
`YoungDiagram.ofPartition π` whose hook length is divisible by `t`. -/
def hookDivCount (t : ℕ) {n : ℕ} (π : n.Partition) : ℕ :=
  (YoungDiagram.ofPartition π).hookDivCount t

/-- Definitional formula for `Nat.Partition.hookDivCount`. -/
theorem hookDivCount_def (t : ℕ) {n : ℕ} (π : n.Partition) :
    π.hookDivCount t = (YoungDiagram.ofPartition π).hookDivCount t := by rfl

@[simp, grind =]
theorem hookDivCount_zero {n : ℕ} (π : n.Partition) : π.hookDivCount 0 = 0 := by
  rw [hookDivCount_def, YoungDiagram.hookDivCount_zero]

@[simp, grind =]
theorem hookDivCount_one {n : ℕ} (π : n.Partition) : π.hookDivCount 1 = n := by
  rw [hookDivCount_def, YoungDiagram.hookDivCount_one, YoungDiagram.card_ofPartition]

@[simp, grind =]
theorem hookDivCount_conjugate (t : ℕ) {n : ℕ} (π : n.Partition) :
    π.conjugate.hookDivCount t = π.hookDivCount t := by
  rw [hookDivCount_def, hookDivCount_def, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.hookDivCount_transpose]

/-- For every $t \in \mathbb{N}$ and partition `π` of `n`, $t \cdot \mathrm{hookDivCount}_t(\pi)
\le n$. -/
theorem mul_hookDivCount_le (t : ℕ) {n : ℕ} (π : n.Partition) :
    t * π.hookDivCount t ≤ n := by
  simpa [hookDivCount_def, YoungDiagram.card_ofPartition] using
    (YoungDiagram.ofPartition π).mul_hookDivCount_le_card t

/-- For $1 \le t$, every partition `π` of `n` satisfies $\mathrm{hookDivCount}_t(\pi) \le
\lfloor n / t \rfloor$. -/
theorem hookDivCount_le_div {t n : ℕ} (ht : 1 ≤ t) (π : n.Partition) :
    π.hookDivCount t ≤ n / t := by
  simpa [hookDivCount_def, YoungDiagram.card_ofPartition] using
    (YoungDiagram.ofPartition π).hookDivCount_le_div ht

/-- A partition `π` has zero $t$-divisible hooks if and only if `π` is a $t$-core. -/
theorem hookDivCount_eq_zero_iff_isCore (t : ℕ) {n : ℕ} (π : n.Partition) :
    π.hookDivCount t = 0 ↔ π.IsCore t :=
  (YoungDiagram.ofPartition π).hookDivCount_eq_zero_iff_isCore t

/-- The number $p_t(m, n)$ of integer partitions of `n` having exactly `m` cells of hook length
divisible by `t`. -/
noncomputable def numPartitionsWithHookDivCount (t m n : ℕ) : ℕ :=
  (Finset.univ.filter fun π : n.Partition ↦ π.hookDivCount t = m).card

/-- Definitional formula for `Nat.Partition.numPartitionsWithHookDivCount`. -/
theorem numPartitionsWithHookDivCount_def (t m n : ℕ) :
    numPartitionsWithHookDivCount t m n =
      (Finset.univ.filter fun π : n.Partition ↦ π.hookDivCount t = m).card := by rfl

/-- When $1 \le t$ and $n < t m$, no partition of `n` has `m` cells of $t$-divisible hook
length. -/
theorem numPartitionsWithHookDivCount_eq_zero_of_lt {t m n : ℕ} (_ht : 1 ≤ t) (h : n < t * m) :
    numPartitionsWithHookDivCount t m n = 0 := by
  rw [numPartitionsWithHookDivCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hπ
  have hle := mul_hookDivCount_le t π
  rw [hπ] at hle
  omega

/-- Summing $p_t(m, n)$ over $0 \le m \le \lfloor n / t \rfloor$ recovers $p(n)$ for $1 \le t$. -/
theorem sum_numPartitionsWithHookDivCount {t n : ℕ} (ht : 1 ≤ t) :
    ∑ m ∈ Finset.range (n / t + 1), numPartitionsWithHookDivCount t m n =
      Fintype.card n.Partition := by
  have hmaps : ∀ π ∈ (Finset.univ : Finset n.Partition),
      π.hookDivCount t ∈ Finset.range (n / t + 1) :=
    fun π _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hookDivCount_le_div ht π))
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]; rfl

/-- At $t = 0$, $p_0(m, n)$ equals $p(n)$ if $m = 0$ and $0$ otherwise. -/
theorem numPartitionsWithHookDivCount_zero_left (m n : ℕ) :
    numPartitionsWithHookDivCount 0 m n = if m = 0 then Fintype.card n.Partition else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [numPartitionsWithHookDivCount_def]
  · rw [ite_eq_right hm, numPartitionsWithHookDivCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro π _; simp [Ne.symm hm]

/-- At $m = 0$, $p_t(0, n)$ coincides with the $t$-core partition count $c_t(n)$. -/
theorem numPartitionsWithHookDivCount_zero_mid (t n : ℕ) :
    numPartitionsWithHookDivCount t 0 n = numPCorePartitions t n := by
  simp_rw [numPartitionsWithHookDivCount_def, hookDivCount_eq_zero_iff_isCore,
    numPCorePartitions_def]

/-- **Core–quotient / $t$-colored partition formula**: for $1 \le t$ and all $m, n \in
\mathbb{N}$, $p_t(m, n) = c_t(n - t m)\, p_{(t)}(m)$ if $t m \le n$ and $0$ otherwise. -/
theorem numPartitionsWithHookDivCount_eq {t : ℕ} (ht : 1 ≤ t) (m n : ℕ) :
    numPartitionsWithHookDivCount t m n =
      if t * m ≤ n then
        numPCorePartitions t (n - t * m) * Combinatorics.weightedPartitionCount (fun _ ↦ t) m
      else 0 := by
  by_cases hle : t * m ≤ n
  · rw [ite_eq_left hle]
    let e₁ : {π : n.Partition // π.hookDivCount t = m} ≃
        {μ : YoungDiagram // μ.card = n ∧ μ.hookDivCount t = m} :=
      { toFun := fun ⟨π, hπ⟩ ↦ ⟨YoungDiagram.ofPartition π, YoungDiagram.card_ofPartition π,
          by rwa [← hookDivCount_def]⟩
        invFun := fun ⟨μ, hc, hd⟩ ↦ ⟨μ.toPartition hc, by
          rw [hookDivCount_def, YoungDiagram.ofPartition_toPartition]; exact hd⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext YoungDiagram.toPartition_ofPartition
        right_inv := fun ⟨_, hc, _⟩ ↦ Subtype.ext (YoungDiagram.ofPartition_toPartition hc) }
    let e₂ : {μ : YoungDiagram // μ.card = n ∧ μ.hookDivCount t = m} ≃
        {μ₀ : {μ : YoungDiagram // μ.IsCore t} // μ₀.1.card = n - t * m} ×
          {ν : Fin t → YoungDiagram // ∑ r : Fin t, (ν r).card = m} :=
      { toFun := fun ⟨μ, hc, hd⟩ ↦
          let hsum : ∑ r : Fin t, ((YoungDiagram.pCoreQuotientEquiv t ht μ).2 r).card = m :=
            (YoungDiagram.hookDivCount_eq_sum_card_pQuotient ht μ).symm.trans hd
          (⟨(YoungDiagram.pCoreQuotientEquiv t ht μ).1, by
              have hw := YoungDiagram.card_eq_card_pCore_add_mul_sum_pQuotient t ht μ
              rw [hc, hsum] at hw; omega⟩,
           ⟨(YoungDiagram.pCoreQuotientEquiv t ht μ).2, hsum⟩)
        invFun := fun ⟨⟨μ₀, hμ₀⟩, ⟨ν, hν⟩⟩ ↦
          let μ := (YoungDiagram.pCoreQuotientEquiv t ht).symm (μ₀, ν)
          have heq := (YoungDiagram.pCoreQuotientEquiv t ht).apply_symm_apply (μ₀, ν)
          ⟨μ, by
            have hw := YoungDiagram.card_eq_card_pCore_add_mul_sum_pQuotient t ht μ
            rw [heq, hμ₀, hν, Nat.sub_add_cancel hle] at hw; exact hw,
           by rw [YoungDiagram.hookDivCount_eq_sum_card_pQuotient ht μ, heq, hν]⟩
        left_inv := fun ⟨μ, _, _⟩ ↦
          Subtype.ext ((YoungDiagram.pCoreQuotientEquiv t ht).symm_apply_apply μ)
        right_inv := fun ⟨⟨μ₀, _⟩, ⟨ν, _⟩⟩ ↦ by
          have heq := (YoungDiagram.pCoreQuotientEquiv t ht).apply_symm_apply (μ₀, ν)
          exact Prod.ext (Subtype.ext (congrArg Prod.fst heq))
            (Subtype.ext (congrArg Prod.snd heq)) }
    have : Finite {μ₀ : {μ : YoungDiagram // μ.IsCore t} // μ₀.1.card = n - t * m} :=
      Finite.of_equiv _ (YoungDiagram.coreCardEquivPartition t (n - t * m)).symm
    have := YoungDiagram.finite_tuple_sum_card t m
    rw [numPartitionsWithHookDivCount_def, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (e₁.trans e₂), Nat.card_prod,
      YoungDiagram.natCard_tuple_sum_card_eq_weightedPartitionCount,
      Nat.card_congr (YoungDiagram.coreCardEquivPartition t (n - t * m)),
      Nat.card_eq_fintype_card, Fintype.card_subtype, numPCorePartitions_def]
  · rw [ite_eq_right hle]
    exact numPartitionsWithHookDivCount_eq_zero_of_lt ht (lt_of_not_ge hle)

/-- The **hook-divisibility generating polynomial**
$P_t(n, X) = \sum_{\pi \vdash n} X^{\mathrm{hookDivCount}_t(\pi)} \in R[X]$. -/
noncomputable def hookDivPoly (R : Type*) [Semiring R] (t n : ℕ) : Polynomial R :=
  ∑ π : n.Partition, Polynomial.X ^ (π.hookDivCount t)

/-- Definitional formula for `Nat.Partition.hookDivPoly`. -/
theorem hookDivPoly_def (R : Type*) [Semiring R] (t n : ℕ) :
    hookDivPoly R t n = ∑ π : n.Partition, Polynomial.X ^ (π.hookDivCount t) := by rfl

/-- The $m$-th coefficient of `hookDivPoly R t n` equals $(p_t(m, n) : R)$. -/
theorem coeff_hookDivPoly (R : Type*) [Semiring R] (t n m : ℕ) :
    (hookDivPoly R t n).coeff m = (numPartitionsWithHookDivCount t m n : R) := by
  rw [hookDivPoly_def, ← Polynomial.lcoeff_apply (R := R) m, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Finset.sum_boole,
    numPartitionsWithHookDivCount_def]
  congr 2; ext π; simp [eq_comm]

/-- Evaluating `hookDivPoly R t n` at `x : R` sums `x ^ (π.hookDivCount t)` over
`π : n.Partition`. -/
theorem eval_hookDivPoly (R : Type*) [Semiring R] (t n : ℕ) (x : R) :
    Polynomial.eval x (hookDivPoly R t n) = ∑ π : n.Partition, x ^ (π.hookDivCount t) := by
  classical
  rw [hookDivPoly_def]
  refine Finset.induction_on (Finset.univ : Finset n.Partition) (by simp) fun π s hπ ih ↦ ?_
  rw [Finset.sum_insert hπ, Finset.sum_insert hπ, Polynomial.eval_add, Polynomial.eval_X_pow, ih]

@[simp, grind =]
theorem eval_one_hookDivPoly (R : Type*) [Semiring R] (t n : ℕ) :
    Polynomial.eval 1 (hookDivPoly R t n) = (Fintype.card n.Partition : R) := by
  rw [eval_hookDivPoly]; simp

/-- For $1 \le t$, the degree of `hookDivPoly R t n` is at most $\lfloor n / t \rfloor$. -/
theorem natDegree_hookDivPoly_le {R : Type*} [Semiring R] {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    (hookDivPoly R t n).natDegree ≤ n / t := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  rw [coeff_hookDivPoly, numPartitionsWithHookDivCount_eq_zero_of_lt ht]
  · simp
  · by_contra! hle
    have : m ≤ n / t := (Nat.le_div_iff_mul_le ht).mpr (by rwa [mul_comm])
    omega

private theorem eval_hookDivPoly_eq_sum_range {R : Type*} [Semiring R] {t : ℕ} (ht : 1 ≤ t)
    (n : ℕ) (x : R) :
    Polynomial.eval x (hookDivPoly R t n) =
      ∑ m ∈ Finset.range (n / t + 1), (numPartitionsWithHookDivCount t m n : R) * x ^ m := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_hookDivPoly_le ht n))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_hookDivPoly]

private theorem hasSum_eval_hookDivPoly_cauchy {t : ℕ} (ht : 1 ≤ t) {x q : ℂ} (hq : ‖q‖ < 1)
    (hxq : ‖x * q ^ t‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(numPCorePartitions t n : ℂ) * q ^ n‖) ∧
    Summable (fun n : ℕ ↦ Polynomial.eval x (hookDivPoly ℂ t n) * q ^ n) ∧
    (∑' n : ℕ, Polynomial.eval x (hookDivPoly ℂ t n) * q ^ n) =
      (∑' k : ℕ, (numPCorePartitions t k : ℂ) * q ^ k) *
        ∏' k : ℕ, ((1 - (x * q ^ t) ^ (k + 1)) ^ t)⁻¹ := by
  have ht0 : t ≠ 0 := by omega
  have hf_norm : Summable (fun k : ℕ ↦ ‖(numPCorePartitions t k : ℂ) * q ^ k‖) := by
    refine (Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Combinatorics.weightedPartitionCount_const_one, numPCorePartitions_def]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset k.Partition) _)
  let g : ℕ → ℂ := fun j ↦
    if t ∣ j then
      (Combinatorics.weightedPartitionCount (fun _ ↦ t) (j / t) : ℂ) * (x * q ^ t) ^ (j / t)
    else 0
  have hg_base := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    (Combinatorics.hasPolyWeightGrowth_const t) hxq
  have hg_supp : ∀ j ∉ Set.range (fun m : ℕ ↦ t * m), g j = 0 := fun j hj ↦ by
    have hnd : ¬ t ∣ j := fun ⟨m, hm⟩ ↦ hj ⟨m, hm.symm⟩
    simp [g, hnd]
  have hg_norm : Summable (fun j : ℕ ↦ ‖g j‖) := by
    rw [← (mul_right_injective₀ ht0).summable_iff (fun j hj ↦ by simp [hg_supp j hj])]
    refine hg_base.congr fun m ↦ ?_
    dsimp only [Function.comp_apply, g]
    rw [ite_eq_left (dvd_mul_right t m), Nat.mul_div_cancel_left m ht]
  have hg_tsum : (∑' j : ℕ, g j) = ∏' k : ℕ, ((1 - (x * q ^ t) ^ (k + 1)) ^ t)⁻¹ := by
    have h1 := Combinatorics.hasSum_complex_weightedPartitionCount_mul_pow_tprod
      (Combinatorics.hasPolyWeightGrowth_const t) hxq
    have h2 : HasSum (g ∘ fun m : ℕ ↦ t * m) (∏' k : ℕ, ((1 - (x * q ^ t) ^ (k + 1)) ^ t)⁻¹) :=
      h1.congr_fun fun m ↦ by
        dsimp only [Function.comp_apply, g]
        rw [ite_eq_left (dvd_mul_right t m), Nat.mul_div_cancel_left m ht]
    exact ((mul_right_injective₀ ht0).hasSum_iff hg_supp |>.mp h2).tsum_eq
  have hterm (n : ℕ) :
      (∑ kl ∈ Finset.antidiagonal n, ((numPCorePartitions t kl.1 : ℂ) * q ^ kl.1) * g kl.2) =
        Polynomial.eval x (hookDivPoly ℂ t n) * q ^ n := by
    rw [eval_hookDivPoly_eq_sum_range ht n x, Finset.sum_mul]
    symm
    have hfilter :
        (∑ kl ∈ Finset.antidiagonal n, ((numPCorePartitions t kl.1 : ℂ) * q ^ kl.1) * g kl.2) =
          ∑ kl ∈ (Finset.antidiagonal n).filter (fun kl ↦ t ∣ kl.2),
            ((numPCorePartitions t kl.1 : ℂ) * q ^ kl.1) * g kl.2 :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun kl hkl hnot ↦ by
        have hnd : ¬ t ∣ kl.2 := fun hd ↦ hnot (Finset.mem_filter.mpr ⟨hkl, hd⟩)
        simp [g, hnd]).symm
    rw [hfilter]
    refine Finset.sum_bij (fun m _ ↦ (n - t * m, t * m)) (fun m hm ↦ ?_)
      (fun m₁ _ m₂ _ h ↦ Nat.eq_of_mul_eq_mul_left ht (congrArg Prod.snd h))
      (fun ⟨a, b⟩ hab ↦ ?_) (fun m hm ↦ ?_)
    · have hle : t * m ≤ n := by
        have := (Nat.le_div_iff_mul_le ht).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        rwa [mul_comm] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hle),
        dvd_mul_right t m⟩
    · obtain ⟨hab, m, rfl⟩ := Finset.mem_filter.mp hab
      have := Finset.mem_antidiagonal.mp hab
      refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ht).mpr ?_)),
        by ext <;> omega⟩
      rw [mul_comm]; omega
    · have hle : t * m ≤ n := by
        have := (Nat.le_div_iff_mul_le ht).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        rwa [mul_comm] at this
      dsimp only [g]
      rw [ite_eq_left (dvd_mul_right t m), Nat.mul_div_cancel_left m ht,
        numPartitionsWithHookDivCount_eq ht m n, ite_eq_left hle, Nat.cast_mul, mul_pow,
        ← pow_mul, show q ^ n = q ^ (n - t * m) * q ^ (t * m) by
          rw [← pow_add, Nat.sub_add_cancel hle]]
      ring
  have hcauchy_sum := summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm hf_norm hg_norm)
  have hcauchy_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  exact ⟨hf_norm, hcauchy_sum.congr hterm, by rw [← tsum_congr hterm, ← hcauchy_eq, hg_tsum]⟩

/-- Complex summability of $\sum_{n = 0}^\infty P_t(n, x) q^n$ for $1 \le t$, $\lVert q \rVert <
1$, and $\lVert x q^t \rVert < 1$. -/
theorem summable_eval_hookDivPoly_mul_pow {t : ℕ} (ht : 1 ≤ t) {x q : ℂ} (hq : ‖q‖ < 1)
    (hxq : ‖x * q ^ t‖ < 1) :
    Summable (fun n : ℕ ↦ Polynomial.eval x (hookDivPoly ℂ t n) * q ^ n) :=
  (hasSum_eval_hookDivPoly_cauchy ht hq hxq).2.1

/-- **Complex analytic generating function for $t$-divisible hook counts** (Han's specialization):
for $1 \le t$ and $x, q \in \mathbb{C}$ with $\lVert q \rVert < 1$ and $\lVert x q^t \rVert < 1$,
\[
  \sum_{n = 0}^\infty P_t(n, x)\, q^n
    = \prod_{k = 0}^\infty
        \frac{(1 - q^{t(k + 1)})^t}{(1 - (x q^t)^{k + 1})^t (1 - q^{k + 1})}.
\] -/
theorem tsum_eval_hookDivPoly_eq_tprod {t : ℕ} (ht : 1 ≤ t) {x q : ℂ} (hq : ‖q‖ < 1)
    (hxq : ‖x * q ^ t‖ < 1) :
    (∑' n : ℕ, Polynomial.eval x (hookDivPoly ℂ t n) * q ^ n) =
      ∏' k : ℕ, (1 - q ^ (t * (k + 1))) ^ t /
        ((1 - (x * q ^ t) ^ (k + 1)) ^ t * (1 - q ^ (k + 1))) := by
  have hqt : ‖q ^ t‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have h1q : ‖(1 : ℂ) * q ^ t‖ < 1 := by simpa using hqt
  have hgen := (hasSum_eval_hookDivPoly_cauchy ht hq hxq).2.2
  have hat1 := (hasSum_eval_hookDivPoly_cauchy ht hq h1q).2.2
  simp only [eval_one_hookDivPoly, one_mul] at hat1
  rw [Combinatorics.tsum_complex_card_partition_eq_tprod hq] at hat1
  have hf₁ : Multipliable (fun k : ℕ ↦ (1 - q ^ (k + 1))⁻¹) := by
    simpa only [pow_one] using
      Combinatorics.multipliable_complex_inv_one_sub_pow
        Combinatorics.hasPolyWeightGrowth_const_one hq
  have hf₂ : Multipliable (fun k : ℕ ↦ ((1 - (q ^ t) ^ (k + 1)) ^ t)⁻¹) :=
    Combinatorics.multipliable_complex_inv_one_sub_pow (Combinatorics.hasPolyWeightGrowth_const t)
      hqt
  have hf₂0 : (∏' k : ℕ, ((1 - (q ^ t) ^ (k + 1)) ^ t)⁻¹) ≠ 0 :=
    Combinatorics.tprod_inv_one_sub_pow_ne_zero (Combinatorics.hasPolyWeightGrowth_const t) hqt
  have hf₂_inv : Multipliable (fun k : ℕ ↦ (((1 - (q ^ t) ^ (k + 1)) ^ t)⁻¹)⁻¹) :=
    hf₂.inv₀ hf₂0
  have hf₃ : Multipliable (fun k : ℕ ↦ ((1 - (x * q ^ t) ^ (k + 1)) ^ t)⁻¹) :=
    Combinatorics.multipliable_complex_inv_one_sub_pow (Combinatorics.hasPolyWeightGrowth_const t)
      hxq
  have hcore : (∑' k : ℕ, (numPCorePartitions t k : ℂ) * q ^ k) =
      (∏' k : ℕ, (1 - q ^ (k + 1))⁻¹) * ∏' k : ℕ, (((1 - (q ^ t) ^ (k + 1)) ^ t)⁻¹)⁻¹ := by
    rw [hf₂.tprod_inv₀ hf₂0, eq_mul_inv_iff_mul_eq₀ hf₂0]; exact hat1.symm
  rw [hgen, hcore, ← hf₁.tprod_mul hf₂_inv, ← (hf₁.mul hf₂_inv).tprod_mul hf₃]
  congr 1; funext k
  rw [inv_inv, ← pow_mul, div_eq_mul_inv, mul_inv]; ring

/-! ### Exact arithmetic formulas for $2$-cores and $3$-cores -/

/-- **Gauss's triangular-number formula for $2$-core partitions**: $c_2(k) = 1$ if
$k = \ell(\ell + 1)/2$ is a triangular number and $0$ otherwise. -/
theorem numPCorePartitions_two (k : ℕ) :
    numPCorePartitions 2 k =
      @ite ℕ (∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = k) (Classical.propDecidable _) 1 0 := by
  have hp2 : PowerSeries.pCorePowerSeries ℤ 2 = PowerSeries.ramanujanPsi ℤ := by
    refine (PowerSeries.isUnit_pentagonalSeries ℤ).mul_left_cancel ?_
    rw [mul_comm _ (PowerSeries.pCorePowerSeries ℤ 2),
      PowerSeries.pCorePowerSeries_mul_pentagonalSeries ℤ 2,
      PowerSeries.pentagonalSeriesExpand_of_ne_zero ℤ (NeZero.ne 2),
      PowerSeries.pentagonalSeries_mul_ramanujanPsi]
  refine Nat.cast_injective (R := ℤ) ?_
  have hc := congrArg (PowerSeries.coeff k)
    (PowerSeries.powerSeriesMk_numPCorePartitions_eq_pCorePowerSeries ℤ (p := 2) (by decide))
  rw [PowerSeries.coeff_mk, hp2] at hc; rw [hc]
  split_ifs with hex
  · obtain ⟨ℓ, rfl⟩ := hex; simp [PowerSeries.coeff_ramanujanPsi_tri]
  · push Not at hex; simp [PowerSeries.coeff_ramanujanPsi_eq_zero ℤ hex]

private theorem two_mul_sum_Icc_linear_aux (n : ℕ) (M r : ℤ) :
    2 * (∑ q ∈ Finset.Icc M (M + (n : ℤ)), (3 * q + r)) =
      ((n : ℤ) + 1) * (3 * (2 * M + (n : ℤ)) + 2 * r) := by
  have hsum : ∀ m : ℕ, 2 * (∑ k ∈ Finset.range (m + 1), (3 * (M + (k : ℤ)) + r)) =
      ((m : ℤ) + 1) * (3 * (2 * M + (m : ℤ)) + 2 * r) := fun m ↦ by
    induction m with
    | zero => simp; ring
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have himg : Finset.Icc M (M + (n : ℤ)) =
      (Finset.range (n + 1)).image (fun k : ℕ ↦ M + (k : ℤ)) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(q - M).toNat, by omega, by omega⟩, fun ⟨k, hk, hq⟩ ↦ by omega⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega), hsum n]

private theorem two_mul_sum_Icc_linear_sub {M a b : ℤ} (ha : M ≤ a) (hb : M ≤ b) (r : ℤ) :
    2 * ((∑ q ∈ Finset.Icc M a, (3 * q + r)) - ∑ q ∈ Finset.Icc M b, (3 * q + r)) =
      (a - b) * (3 * (a + b + 1) + 2 * r) := by
  have h1 := two_mul_sum_Icc_linear_aux (a - M).toNat M r
  have h2 := two_mul_sum_Icc_linear_aux (b - M).toNat M r
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h1
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h2
  linarith [show ((a - M) + 1) * (3 * (2 * M + (a - M)) + 2 * r) -
    ((b - M) + 1) * (3 * (2 * M + (b - M)) + 2 * r) =
    (a - b) * (3 * (a + b + 1) + 2 * r) by ring]

private theorem mayaCutoff_shiftedBetaSet_image (c : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ c - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + c ≤ B) :
    Abacus.mayaCutoffFinset (μ.shiftedBetaSet c) M B =
      (Finset.range (c - M + 1).toNat).image (fun i : ℕ ↦ μ.intBetaNumber i + c) := by
  ext q
  simp only [Abacus.mem_mayaCutoffFinset, YoungDiagram.mem_shiftedBetaSet_iff, Finset.mem_image,
    Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hqM, _⟩, ⟨i, hiq⟩⟩; subst hiq
    refine ⟨i, ?_, rfl⟩
    by_contra hge
    rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega)] at hqM; omega
  · rintro ⟨i, hi, hiq⟩; subst hiq
    have hle := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i)
    have hb := μ.intBetaNumber_apply i
    have hb0 := μ.intBetaNumber_apply 0
    exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩

private theorem mayaCutoff_interleave_three_rays (c : Fin 3 → ℤ) {M B : ℤ}
    (hB : ∀ r : Fin 3, c r ≤ B) :
    Abacus.mayaCutoffFinset
        (Abacus.interleaveRunners 3 (fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (c r)))
        (3 * M) (3 * B + 2) =
      (Finset.univ.sigma fun r : Fin 3 ↦ Finset.Icc M (c r)).image
        (fun rq ↦ 3 * rq.2 + (rq.1.1 : ℤ)) := by
  ext x
  simp only [Abacus.mem_mayaCutoffFinset, Abacus.mem_interleaveRunners_iff,
    YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_sigma,
    Finset.mem_univ, Finset.mem_Icc, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hxM, _⟩, ⟨r, q, hqc, hx⟩⟩; subst hx
    have : (r.1 : ℤ) < 3 := Int.ofNat_lt.mpr r.2
    have hqM : M ≤ q := by omega
    exact ⟨⟨r, q⟩, ⟨hqM, hqc⟩, rfl⟩
  · rintro ⟨⟨r, q⟩, ⟨hqM, hqc⟩, hx⟩
    dsimp only at hqM hqc hx; subst hx
    have : (r.1 : ℤ) < 3 := Int.ofNat_lt.mpr r.2
    have := hB r
    exact ⟨⟨by omega, by omega⟩, ⟨r, q, hqc, rfl⟩⟩

private theorem mul_three_add_fin_sigma_inj :
    Function.Injective (fun rq : Σ _ : Fin 3, ℤ ↦ 3 * rq.2 + (rq.1.1 : ℤ)) := by
  rintro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ h
  dsimp only at h
  have : (r₁.1 : ℤ) < 3 := Int.ofNat_lt.mpr r₁.2
  have : (r₂.1 : ℤ) < 3 := Int.ofNat_lt.mpr r₂.2
  have h1 : r₁.1 = r₂.1 := by omega
  have h2 : q₁ = q₂ := by omega
  exact Sigma.ext (Fin.ext h1) (heq_of_eq h2)

private theorem three_core_charge_sum_and_card (c : Fin 3 → ℤ) {c₀ : ℤ} {μ : YoungDiagram}
    (hS : μ.shiftedBetaSet c₀ =
      Abacus.interleaveRunners 3 (fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (c r))) :
    c₀ = c 0 + c 1 + c 2 + 2 ∧
      (c₀ = 0 →
        (μ.card : ℤ) =
          3 * ((c 1 + 1) ^ 2 + (c 1 + 1) * (c 2 + 1) + (c 2 + 1) ^ 2) -
            2 * (c 1 + 1) - (c 2 + 1)) := by
  let cbot : Fin 3 → ℤ := fun r ↦ if r.1 = 0 then 0 else -1
  have hbotS : (⊥ : YoungDiagram).shiftedBetaSet 0 =
      Abacus.interleaveRunners 3 (fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (cbot r)) := by
    ext x
    simp only [YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq,
      Abacus.mem_interleaveRunners_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨r, q, hq, hx⟩ ↦ ?_⟩
    · have hdiv := Int.mul_ediv_add_emod x 3
      rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h0 | h1 | h2
      · exact ⟨0, x / 3, by dsimp [cbot]; omega, by dsimp; omega⟩
      · exact ⟨1, x / 3, by dsimp [cbot]; omega, by dsimp; omega⟩
      · exact ⟨2, x / 3, by dsimp [cbot]; omega, by dsimp; omega⟩
    · fin_cases r <;> dsimp [cbot] at hq hx <;> omega
  let M : ℤ := min (-2) (min (c₀ - (μ.colLen 0 : ℤ)) (min (c 0) (min (c 1) (c 2))))
  let B : ℤ := max 0 (max ((μ.rowLen 0 : ℤ) + c₀) (max (c 0) (max (c 1) (c 2))))
  have hM_le : M ≤ -2 := min_le_left _ _
  have hB_ge : 0 ≤ B := le_max_left _ _
  have hM3 : 3 * M ≤ c₀ - (μ.colLen 0 : ℤ) := by
    have : M ≤ c₀ - (μ.colLen 0 : ℤ) := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hB3 : (μ.rowLen 0 : ℤ) + c₀ ≤ 3 * B + 2 := by
    have : (μ.rowLen 0 : ℤ) + c₀ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hMr (r : Fin 3) : M ≤ c r := by
    fin_cases r
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    · exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hBr (r : Fin 3) : c r ≤ B := by
    fin_cases r
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hcard_lhs :
      ((Abacus.mayaCutoffFinset (μ.shiftedBetaSet c₀) (3 * M) (3 * B + 2)).card : ℤ) =
        c₀ - 3 * M + 1 := by
    rw [mayaCutoff_shiftedBetaSet_image c₀ μ hM3 hB3,
      Finset.card_image_of_injective _ fun _ _ h ↦ μ.strictAnti_intBetaNumber.injective
        (by linarith), Finset.card_range, Int.toNat_of_nonneg (by linarith [hM3])]
  have hcard_rhs : ((Abacus.mayaCutoffFinset
      (Abacus.interleaveRunners 3 (fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (c r)))
      (3 * M) (3 * B + 2)).card : ℤ) = (c 0 + c 1 + c 2 + 2) - 3 * M + 1 := by
    rw [mayaCutoff_interleave_three_rays c hBr,
      Finset.card_image_of_injective _ mul_three_add_fin_sigma_inj, Finset.card_sigma,
      Fin.sum_univ_three, Nat.cast_add, Nat.cast_add,
      Int.card_Icc, Int.card_Icc, Int.card_Icc,
      Int.toNat_of_nonneg (by linarith [hMr 0]), Int.toNat_of_nonneg (by linarith [hMr 1]),
      Int.toNat_of_nonneg (by linarith [hMr 2])]
    ring
  have hc₀ : c₀ = c 0 + c 1 + c 2 + 2 := by rw [hS] at hcard_lhs; linarith
  refine ⟨hc₀, fun hc0 ↦ ?_⟩
  subst hc0
  have hM_bot : 3 * M ≤ 0 - ((⊥ : YoungDiagram).colLen 0 : ℤ) := by
    rw [YoungDiagram.colLen_bot, Nat.cast_zero]; linarith
  have hB_bot : ((⊥ : YoungDiagram).rowLen 0 : ℤ) + 0 ≤ 3 * B + 2 := by
    rw [YoungDiagram.rowLen_bot, Nat.cast_zero]; linarith
  have hMbotr (r : Fin 3) : M ≤ cbot r := by fin_cases r <;> dsimp [cbot] <;> linarith
  have hBbotr (r : Fin 3) : cbot r ≤ B := by fin_cases r <;> dsimp [cbot] <;> linarith
  have hsum_lhs :
      (∑ x ∈ Abacus.mayaCutoffFinset (μ.shiftedBetaSet 0) (3 * M) (3 * B + 2), x) -
      (∑ x ∈ Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet 0) (3 * M)
        (3 * B + 2), x) = (μ.card : ℤ) := by
    rw [mayaCutoff_shiftedBetaSet_image 0 μ hM3 hB3,
      mayaCutoff_shiftedBetaSet_image 0 ⊥ hM_bot hB_bot,
      Finset.sum_image (fun _ _ _ _ h ↦ μ.strictAnti_intBetaNumber.injective (by linarith)),
      Finset.sum_image
        (fun _ _ _ _ h ↦ (⊥ : YoungDiagram).strictAnti_intBetaNumber.injective (by linarith)),
      ← Finset.sum_sub_distrib]
    simp_rw [show ∀ i : ℕ, (μ.intBetaNumber i + 0) - ((⊥ : YoungDiagram).intBetaNumber i + 0) =
      (μ.rowLen i : ℤ) from fun _ ↦ by simp]
    have hlen : μ.colLen 0 ≤ (0 - 3 * M + 1).toNat := by
      have : ((μ.colLen 0 : ℕ) : ℤ) ≤ 0 - 3 * M + 1 := by linarith
      exact (Int.le_toNat (by linarith)).mpr this
    rw [← Nat.cast_sum, ← μ.card_eq_sum_range_rowLen hlen]
  rw [hS, hbotS, mayaCutoff_interleave_three_rays c hBr,
    mayaCutoff_interleave_three_rays cbot hBbotr,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_three_add_fin_sigma_inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ mul_three_add_fin_sigma_inj h),
    Finset.sum_sigma, Finset.sum_sigma, ← Finset.sum_sub_distrib, Fin.sum_univ_three] at hsum_lhs
  have hr0 := two_mul_sum_Icc_linear_sub (hMr 0) (hMbotr 0) 0
  have hr1 := two_mul_sum_Icc_linear_sub (hMr 1) (hMbotr 1) 1
  have hr2 := two_mul_sum_Icc_linear_sub (hMr 2) (hMbotr 2) 2
  have hcbot0 : cbot 0 = 0 := rfl
  have hcbot1 : cbot 1 = -1 := rfl
  have hcbot2 : cbot 2 = -1 := rfl
  rw [hcbot0] at hr0 hsum_lhs
  rw [hcbot1] at hr1 hsum_lhs
  rw [hcbot2] at hr2 hsum_lhs
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at hsum_lhs
  set d₁ : ℤ := c 1 + 1
  set d₂ : ℤ := c 2 + 1
  have hc0_eq : c 0 = -(d₁ + d₂) := by linarith
  have hc1_eq : c 1 = d₁ - 1 := by linarith
  have hc2_eq : c 2 = d₂ - 1 := by linarith
  have halg : (c 0 - 0) * (3 * (c 0 + 0 + 1) + 2 * 0) +
      (c 1 - -1) * (3 * (c 1 + -1 + 1) + 2 * 1) +
      (c 2 - -1) * (3 * (c 2 + -1 + 1) + 2 * 2) =
      2 * (3 * (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2) - 2 * d₁ - d₂) := by
    rw [hc0_eq, hc1_eq, hc2_eq]; ring
  linarith

private noncomputable def threeCoreChargeEquiv : {μ : YoungDiagram // μ.IsCore 3} ≃ ℤ × ℤ :=
  Equiv.ofBijective
    (fun μ ↦ (μ.1.pAbacusCharge 3 (by decide) 1 + 1, μ.1.pAbacusCharge 3 (by decide) 2 + 1))
    ⟨fun μ₁ μ₂ heq ↦ by
      set c₁ := μ₁.1.pAbacusCharge 3 (by decide)
      set c₂ := μ₂.1.pAbacusCharge 3 (by decide)
      have hS₁ : μ₁.1.shiftedBetaSet 0 =
          Abacus.interleaveRunners 3 (fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (c₁ r)) := by
        rw [← Abacus.interleaveRunners_abacusRunner (by decide : 1 ≤ 3) μ₁.1]
        congr 1; funext r
        exact YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore 3 (by decide) μ₁.2 r
      have hS₂ : μ₂.1.shiftedBetaSet 0 =
          Abacus.interleaveRunners 3 (fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (c₂ r)) := by
        rw [← Abacus.interleaveRunners_abacusRunner (by decide : 1 ≤ 3) μ₂.1]
        congr 1; funext r
        exact YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore 3 (by decide) μ₂.2 r
      have hc₁ := (three_core_charge_sum_and_card c₁ hS₁).1
      have hc₂ := (three_core_charge_sum_and_card c₂ hS₂).1
      have h1 : c₁ 1 + 1 = c₂ 1 + 1 := congrArg Prod.fst heq
      have h2 : c₁ 2 + 1 = c₂ 2 + 1 := congrArg Prod.snd heq
      have hceq : c₁ = c₂ := by
        funext ⟨r, hr⟩
        rcases r with _ | _ | _ | r
        · change c₁ 0 = c₂ 0; linarith
        · change c₁ 1 = c₂ 1; linarith
        · change c₁ 2 = c₂ 2; linarith
        · omega
      rw [hceq, ← hS₂] at hS₁
      exact Subtype.ext (YoungDiagram.shiftedBetaSet_inj.mp hS₁).2,
    fun ⟨d₁, d₂⟩ ↦ by
      let c : Fin 3 → ℤ :=
        fun r ↦ if r.1 = 0 then -(d₁ + d₂) else if r.1 = 1 then d₁ - 1 else d₂ - 1
      obtain ⟨⟨c₀, μ⟩, hS, _⟩ := Abacus.IsMayaSet.existsUnique_shiftedBetaSet
        (Abacus.isMayaSet_interleaveRunners (by decide : 1 ≤ 3)
          fun r ↦ Abacus.isMayaSet_shiftedBetaSet (c r) ⊥)
      dsimp only at hS
      have hc₀ : c₀ = 0 := by
        have hsum := (three_core_charge_sum_and_card c hS).1
        dsimp [c] at hsum; omega
      subst hc₀
      have hrun : ∀ r : Fin 3, μ.abacusRunner 3 r.1 = (⊥ : YoungDiagram).shiftedBetaSet (c r) :=
        fun r ↦ by
          ext q
          rw [YoungDiagram.mem_abacusRunner_iff, ← Set.mem_range,
            ← YoungDiagram.shiftedBetaSet_zero, hS, Abacus.mem_interleaveRunners_iff]
          refine ⟨fun ⟨r', q', hq', heq⟩ ↦ ?_, fun hq ↦ ⟨r, q, hq, rfl⟩⟩
          have : (r'.1 : ℤ) < 3 := Int.ofNat_lt.mpr r'.2
          have : (r.1 : ℤ) < 3 := Int.ofNat_lt.mpr r.2
          have hr_eq : r' = r := Fin.ext (by omega)
          subst hr_eq
          obtain rfl : q' = q := by omega
          exact hq'
      have hcore : μ.IsCore 3 :=
        (μ.isCore_iff_abacusRunner_pred_mem (by decide)).mpr fun r hr q hq ↦ by
          rw [hrun ⟨r, hr⟩, YoungDiagram.shiftedBetaSet_bot] at hq ⊢
          simp only [Set.mem_ofPred_eq] at hq ⊢; omega
      have hc_eq : ∀ r : Fin 3, μ.pAbacusCharge 3 (by decide) r = c r := fun r ↦ by
        have hr0 :=
          YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore 3 (by decide) hcore r
        exact (YoungDiagram.shiftedBetaSet_inj.mp (hr0.symm.trans (hrun r))).1
      refine ⟨⟨μ, hcore⟩, ?_⟩
      dsimp only; rw [hc_eq 1, hc_eq 2]; dsimp [c]; ext <;> omega⟩

private theorem card_eq_of_threeCoreChargeEquiv (μ : {μ : YoungDiagram // μ.IsCore 3}) :
    (μ.1.card : ℤ) =
      3 * ((threeCoreChargeEquiv μ).1 ^ 2 +
        (threeCoreChargeEquiv μ).1 * (threeCoreChargeEquiv μ).2 +
        (threeCoreChargeEquiv μ).2 ^ 2) -
        2 * (threeCoreChargeEquiv μ).1 - (threeCoreChargeEquiv μ).2 := by
  have hS : μ.1.shiftedBetaSet 0 = Abacus.interleaveRunners 3
      (fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (μ.1.pAbacusCharge 3 (by decide) r)) := by
    rw [← Abacus.interleaveRunners_abacusRunner (by decide : 1 ≤ 3) μ.1]
    congr 1; funext r
    exact YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore 3 (by decide) μ.2 r
  exact (three_core_charge_sum_and_card _ hS).2 rfl

private def eisensteinRot : Fin 6 → ℤ × ℤ → ℤ × ℤ
  | 0, (x, y) => (x, y)
  | 1, (x, y) => (-y, x + y)
  | 2, (x, y) => (-x - y, x)
  | 3, (x, y) => (-x, -y)
  | 4, (x, y) => (y, -x - y)
  | 5, (x, y) => (x + y, -x)

private theorem eisensteinRot_eval (i : Fin 6) (x y : ℤ) :
    (eisensteinRot i (x, y)).1 ^ 2 + (eisensteinRot i (x, y)).1 * (eisensteinRot i (x, y)).2 +
        (eisensteinRot i (x, y)).2 ^ 2 =
      x ^ 2 + x * y + y ^ 2 := by
  fin_cases i <;> dsimp only [eisensteinRot] <;> ring

private theorem kroneckerSym_neg_three_eq_legendreSym (z : ℤ) :
    TauCeti.kroneckerSym (-3) z = legendreSym 3 z := by
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-3 : ℤ) ≡ 1 [ZMOD 4]) z]
  exact (jacobiSym.legendreSym.to_jacobiSym (p := 3) (a := z)).symm

/-- **Granville–Ono Legendre divisor-sum formula for $3$-core partitions**: for every $k \in
\mathbb{N}$, $c_3(k) = \sum_{d \mid 3k + 1} \left(\frac{d}{3}\right)$. -/
theorem numPCorePartitions_three_eq_sum_legendreSym (k : ℕ) :
    (numPCorePartitions 3 k : ℤ) = ∑ d ∈ (3 * k + 1).divisors, legendreSym 3 d := by
  let f₀ : TauCeti.BinaryQuadraticForm ℤ := ⟨1, 1, 1⟩
  have ha : 0 < f₀.a := by decide
  have hD : f₀.discrim < 0 := by
    norm_num [f₀, TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
  have hmem_shell (v : ℤ × ℤ) :
      v ∈ f₀.reprShell (3 * k + 1) ↔ v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2 = 3 * (k : ℤ) + 1 := by
    rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
      TauCeti.BinaryQuadraticForm.eval_def]
    dsimp only [f₀]; push_cast; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let S₁ : Finset (ℤ × ℤ) :=
    (f₀.reprShell (3 * k + 1)).filter fun v ↦ v.1 % 3 = 1 ∧ v.2 % 3 = 0
  have hS₁_card : S₁.card = numPCorePartitions 3 k := by
    have heq_sub : {μ : {μ : YoungDiagram // μ.IsCore 3} // μ.1.card = k} ≃ {v // v ∈ S₁} :=
      Equiv.ofBijective
        (fun μ ↦
          let d := threeCoreChargeEquiv μ.1
          ⟨(1 - 3 * d.1, -3 * d.2), Finset.mem_filter.mpr ⟨(hmem_shell _).mpr <| by
            have hc := card_eq_of_threeCoreChargeEquiv μ.1
            rw [μ.2] at hc; dsimp only [d]
            linarith [show (1 - 3 * d.1) ^ 2 + (1 - 3 * d.1) * (-3 * d.2) + (-3 * d.2) ^ 2 =
              3 * (3 * (d.1 ^ 2 + d.1 * d.2 + d.2 ^ 2) - 2 * d.1 - d.2) + 1 by ring],
            by omega, by omega⟩⟩)
        ⟨fun μ₁ μ₂ h ↦ by
          have hv := Prod.mk.inj (Subtype.ext_iff.mp h)
          dsimp only at hv
          exact Subtype.ext (threeCoreChargeEquiv.injective (Prod.ext (by omega) (by omega))),
        fun ⟨⟨x, y⟩, hxy⟩ ↦ by
          obtain ⟨hsh, hx3, hy3⟩ := Finset.mem_filter.mp hxy
          have hev := (hmem_shell (x, y)).mp hsh
          let d₁ : ℤ := (1 - x) / 3; let d₂ : ℤ := -y / 3
          have hx_eq : x = 1 - 3 * d₁ := by omega
          have hy_eq : y = -3 * d₂ := by omega
          let μ₀ := threeCoreChargeEquiv.symm (d₁, d₂)
          have hμ_card : (μ₀.1.card : ℤ) = (k : ℤ) := by
            have hc := card_eq_of_threeCoreChargeEquiv μ₀
            rw [Equiv.apply_symm_apply] at hc; rw [hx_eq, hy_eq] at hev
            linarith [show (1 - 3 * d₁) ^ 2 + (1 - 3 * d₁) * (-3 * d₂) + (-3 * d₂) ^ 2 =
              3 * (3 * (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2) - 2 * d₁ - d₂) + 1 by ring]
          refine ⟨⟨μ₀, Int.ofNat.inj hμ_card⟩, Subtype.ext ?_⟩
          dsimp only; rw [Equiv.apply_symm_apply]; exact Prod.ext hx_eq.symm hy_eq.symm⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr heq_sub,
      Nat.card_congr (YoungDiagram.coreCardEquivPartition 3 k), Nat.card_eq_fintype_card,
      Fintype.card_subtype, numPCorePartitions_def]
  have hsix : f₀.reprCount (3 * k + 1) = 6 * S₁.card := by
    rw [TauCeti.BinaryQuadraticForm.reprCount_def, ← Fintype.card_fin 6, ← Finset.card_univ,
      ← Finset.card_product]
    symm
    refine Finset.card_bij (fun iv _ ↦ eisensteinRot iv.1 iv.2) (fun ⟨i, v⟩ hiv ↦ ?_)
      (fun ⟨i₁, x₁, y₁⟩ h₁ ⟨i₂, x₂, y₂⟩ h₂ heq ↦ ?_) (fun ⟨u, w⟩ huw ↦ ?_)
    · have hv := (Finset.mem_filter.mp (Finset.mem_product.mp hiv).2).1
      exact (hmem_shell _).mpr ((eisensteinRot_eval i v.1 v.2).trans ((hmem_shell v).mp hv))
    · obtain ⟨_, hx₁, hy₁⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h₁).2
      obtain ⟨_, hx₂, hy₂⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h₂).2
      dsimp only at hx₁ hy₁ hx₂ hy₂ heq
      have hp := Prod.mk.inj heq
      obtain ⟨hi, rfl, rfl⟩ : i₁.1 = i₂.1 ∧ x₁ = x₂ ∧ y₁ = y₂ := by
        fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [eisensteinRot] at hp ⊢ <;> omega
      exact Prod.ext (Fin.ext hi) rfl
    · have hev := (hmem_shell (u, w)).mp huw
      have hmod : ((u % 3) * (u % 3) + (u % 3) * (w % 3) + (w % 3) * (w % 3)) % 3 = 1 := by
        have h1 : (u ^ 2 + u * w + w ^ 2) % 3 = 1 := by rw [hev]; omega
        rw [sq, sq, Int.add_emod, Int.add_emod (u * u), Int.mul_emod u u, Int.mul_emod u w,
          Int.mul_emod w w] at h1
        simpa using h1
      have : 0 ≤ u % 3 ∧ u % 3 < 3 :=
        ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
      have : 0 ≤ w % 3 ∧ w % 3 < 3 :=
        ⟨Int.emod_nonneg w (by decide), Int.emod_lt_of_pos w (by decide)⟩
      have hrot (i j : Fin 6) (hi : (eisensteinRot j (u, w)).1 % 3 = 1)
          (hj : (eisensteinRot j (u, w)).2 % 3 = 0)
          (hinv : eisensteinRot i (eisensteinRot j (u, w)) = (u, w)) :
          ∃ a, ∃ (_ : a ∈ Finset.univ ×ˢ S₁), eisensteinRot a.1 a.2 = (u, w) :=
        ⟨(i, eisensteinRot j (u, w)), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨(hmem_shell _).mpr ((eisensteinRot_eval j u w).trans hev),
            hi, hj⟩⟩, hinv⟩
      rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with hu | hu | hu <;>
        rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with hw | hw | hw
      · rw [hu, hw] at hmod; omega
      · exact hrot 1 5 (by dsimp [eisensteinRot]; omega) (by dsimp [eisensteinRot]; omega)
          (by dsimp [eisensteinRot]; ext <;> omega)
      · exact hrot 4 2 (by dsimp [eisensteinRot]; omega) (by dsimp [eisensteinRot]; omega)
          (by dsimp [eisensteinRot]; ext <;> omega)
      · exact hrot 0 0 (by dsimp [eisensteinRot]; omega) (by dsimp [eisensteinRot]; omega) rfl
      · rw [hu, hw] at hmod; omega
      · exact hrot 5 1 (by dsimp [eisensteinRot]; omega) (by dsimp [eisensteinRot]; omega)
          (by dsimp [eisensteinRot]; ext <;> omega)
      · exact hrot 3 3 (by dsimp [eisensteinRot]; omega) (by dsimp [eisensteinRot]; omega)
          (by dsimp [eisensteinRot]; ext <;> omega)
      · exact hrot 2 4 (by dsimp [eisensteinRot]; omega) (by dsimp [eisensteinRot]; omega)
          (by dsimp [eisensteinRot]; ext <;> omega)
      · rw [hu, hw] at hmod; omega
  have heis := TauCeti.BinaryQuadraticForm.reprCount_mk_one_one_one (n := 3 * k + 1) (by omega)
  rw [hsix, hS₁_card, Nat.cast_mul, Nat.cast_ofNat] at heis
  have hdiv : (numPCorePartitions 3 k : ℤ) =
      ∑ d ∈ (3 * k + 1).divisors, TauCeti.kroneckerSym (-3) d := by linarith
  rw [hdiv]; exact Finset.sum_congr rfl fun d _ ↦ kroneckerSym_neg_three_eq_legendreSym d

private def legendreThreeConv (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, legendreSym 3 d

private theorem legendreThreeConv_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    legendreThreeConv (m * n) = legendreThreeConv m * legendreThreeConv n := by
  rw [legendreThreeConv, legendreThreeConv, legendreThreeConv, Nat.Coprime.divisors_mul hmn,
    Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, legendreSym 3 ↑(x.1.1 * x.1.2)) = _
  rw [Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun p : ℕ × ℕ ↦ legendreSym 3 ↑(p.1 * p.2)),
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only; rw [Nat.cast_mul, legendreSym.mul]

private theorem legendreThreeConv_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    legendreThreeConv (p ^ e) =
      if p % 3 = 1 then (e : ℤ) + 1
      else if p % 3 = 2 then (if Odd e then 0 else 1)
      else 1 := by
  rw [legendreThreeConv, Nat.sum_divisors_prime_pow hp]
  have hpow (i : ℕ) : legendreSym 3 ((p ^ i : ℕ) : ℤ) = (legendreSym 3 p) ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Nat.cast_mul, legendreSym.mul, ih, pow_succ]
  simp_rw [hpow]
  have hmod : legendreSym 3 (p : ℤ) = legendreSym 3 ((p % 3 : ℕ) : ℤ) := by
    rw [legendreSym.mod 3 (p : ℤ), ← Int.natCast_mod]
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h0 | h1 | h2
  · rw [hmod, h0]
    simp only [Nat.cast_zero, legendreSym.at_zero, show ¬ (0 = 1) by decide,
      show ¬ (0 = 2) by decide, ↓reduceIte]
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ zero_pow hi)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos e)) h)]; rfl
  · rw [hmod, h1]
    simp only [Nat.cast_one, legendreSym.at_one, ↓reduceIte, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add]
  · rw [hmod, h2]
    have hleg2 : legendreSym 3 (2 : ℤ) = -1 := by decide
    simp only [Nat.cast_ofNat, hleg2, show ¬ (2 = 1) by decide, ↓reduceIte]
    have hsum_even (j : ℕ) : ∑ i ∈ Finset.range (2 * j + 1), (-1 : ℤ) ^ i = 1 := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Odd.neg_one_pow ⟨j, rfl⟩,
          Even.neg_one_pow ⟨j + 1, by omega⟩]; norm_num
    rcases Nat.even_or_odd' e with ⟨j, rfl | rfl⟩
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr ⟨j, by omega⟩), hsum_even j]
    · rw [ite_eq_left ⟨j, rfl⟩, Finset.sum_range_succ, hsum_even j, Odd.neg_one_pow ⟨j, rfl⟩]
      norm_num

private theorem numPCorePartitions_three_eq_prod_primeFactors (k : ℕ) :
    (numPCorePartitions 3 k : ℤ) =
      ∏ p ∈ (3 * k + 1).primeFactors,
        legendreThreeConv (p ^ ((3 * k + 1).factorization p)) := by
  rw [numPCorePartitions_three_eq_sum_legendreSym, ← legendreThreeConv,
    Nat.multiplicative_factorization legendreThreeConv
      (fun _ _ ↦ legendreThreeConv_mul_of_coprime) (by simp [legendreThreeConv])
      (by omega : 3 * k + 1 ≠ 0),
    Finsupp.prod, Nat.support_factorization]

/-- **Granville–Ono vanishing criterion for $3$-core partitions**: $c_3(k) = 0$ if and only if
some prime $r \equiv 2 \pmod{3}$ divides $3k + 1$ to an odd multiplicity. -/
theorem numPCorePartitions_three_eq_zero_iff (k : ℕ) :
    numPCorePartitions 3 k = 0 ↔
      ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ Odd ((3 * k + 1).factorization r) := by
  rw [← Int.natCast_eq_zero, numPCorePartitions_three_eq_prod_primeFactors,
    Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨r, hr, hz⟩ ↦ ?_, fun ⟨r, hrp, hr2, hrodd⟩ ↦ ?_⟩
  · have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    rw [legendreThreeConv_prime_pow hrp] at hz
    split_ifs at hz with h1 h2 hodd
    · omega
    · exact ⟨r, hrp, h2, hodd⟩
    · omega
    · omega
  · have hpos : (3 * k + 1).factorization r ≠ 0 := by obtain ⟨m, hm⟩ := hrodd; omega
    refine ⟨r, Nat.support_factorization (3 * k + 1) ▸ Finsupp.mem_support_iff.mpr hpos, ?_⟩
    rw [legendreThreeConv_prime_pow hrp]; simp [hr2, hrodd]

private theorem odd_prod_int {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Int.odd_mul, ih, Finset.forall_mem_insert]

/-- **Parity characterization for $3$-core partitions**: $c_3(k)$ is odd if and only if $3k + 1$
is a perfect square. -/
theorem odd_numPCorePartitions_three_iff (k : ℕ) :
    Odd (numPCorePartitions 3 k) ↔ IsSquare (3 * k + 1) := by
  rw [← Int.odd_natCast, numPCorePartitions_three_eq_prod_primeFactors, odd_prod_int,
    Nat.isSquare_iff_even_factorization]
  have hp_mod3 (p : ℕ) (hp : p.Prime) (hdvd : p ∣ 3 * k + 1) : p % 3 = 1 ∨ p % 3 = 2 := by
    have hp3 : p % 3 ≠ 0 := fun h0 ↦ by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
      have hp_eq : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp ⟨q, hq⟩).symm
      subst hp_eq; omega
    omega
  have hodd_cast_succ (e : ℕ) : Odd ((e : ℤ) + 1) ↔ Even e := by
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m.toNat, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨(m : ℤ), by omega⟩⟩
    omega
  refine ⟨fun hall p hp ↦ ?_, fun hev p hp ↦ ?_⟩
  · by_cases hmem : p ∈ (3 * k + 1).primeFactors
    · have hodd := hall p hmem
      rw [legendreThreeConv_prime_pow hp] at hodd
      rcases hp_mod3 p hp (Nat.dvd_of_mem_primeFactors hmem) with h1 | h2
      · rwa [ite_eq_left h1, hodd_cast_succ] at hodd
      · simp only [h2, show ¬ (2 = 1) by decide, ↓reduceIte] at hodd
        by_contra hnot
        rw [Nat.not_even_iff_odd] at hnot; rw [ite_eq_left hnot] at hodd
        exact Int.not_odd_zero hodd
    · have hzero : (3 * k + 1).factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      rw [hzero]; exact ⟨0, rfl⟩
  · have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hevp := hev p hp_prime
    rw [legendreThreeConv_prime_pow hp_prime]
    rcases hp_mod3 p hp_prime (Nat.dvd_of_mem_primeFactors hp) with h1 | h2
    · rwa [ite_eq_left h1, hodd_cast_succ]
    · simp [h2, Nat.not_odd_iff_even.mpr hevp]

/-! ### Gamma limiting distribution conjecture for $t \ge 4$ hook lengths -/

open scoped Classical in
/-- The empirical cumulative distribution function of the rescaled $t$-divisible hook-count
statistic $\frac{(n - t\, h_t(\pi))\pi}{\sqrt{3(t - 1)n}}$ on uniformly random partitions
$\pi \vdash n$:
\[
  F_{t, n}(x)
    = \frac{1}{p(n)}
      \left|\left\{\pi \vdash n :
        \frac{(n - t\, h_t(\pi))\pi}{\sqrt{3(t - 1)n}} \le x\right\}\right|.
\] -/
noncomputable def hookDivCDF (t n : ℕ) (x : ℝ) : ℝ :=
  (((Finset.univ : Finset n.Partition).filter fun π ↦
    ((n : ℝ) - (t : ℝ) * (π.hookDivCount t : ℝ)) * Real.pi /
      Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) ≤ x).card : ℝ) /
    (Fintype.card n.Partition : ℝ)

open scoped Classical in
/-- Definitional formula for `Nat.Partition.hookDivCDF`. -/
theorem hookDivCDF_def (t n : ℕ) (x : ℝ) :
    hookDivCDF t n x =
      (((Finset.univ : Finset n.Partition).filter fun π ↦
        ((n : ℝ) - (t : ℝ) * (π.hookDivCount t : ℝ)) * Real.pi /
          Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) ≤ x).card : ℝ) /
        (Fintype.card n.Partition : ℝ) := by rfl

/-- The empirical CDF `hookDivCDF` is nonnegative. -/
theorem hookDivCDF_nonneg (t n : ℕ) (x : ℝ) : 0 ≤ hookDivCDF t n x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The empirical CDF `hookDivCDF` is at most $1$. -/
theorem hookDivCDF_le_one (t n : ℕ) (x : ℝ) : hookDivCDF t n x ≤ 1 := by
  classical
  rw [hookDivCDF_def]
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)

/-- The empirical CDF `hookDivCDF t n` is monotone in $x$. -/
theorem hookDivCDF_monotone (t n : ℕ) : Monotone (hookDivCDF t n) := by
  classical
  intro x y hxy
  rw [hookDivCDF_def, hookDivCDF_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun π hπ ↦ ?_)
  obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hπ
  exact Finset.mem_filter.mpr ⟨hmem, hle.trans hxy⟩

/-- The empirical CDF `hookDivCDF t n x` vanishes for every $x < 0$, since
$t\, h_t(\pi) \le n$ for every partition $\pi \vdash n$. -/
theorem hookDivCDF_eq_zero_of_neg (t n : ℕ) {x : ℝ} (hx : x < 0) :
    hookDivCDF t n x = 0 := by
  classical
  rw [hookDivCDF_def]
  have hempty :
      ((Finset.univ : Finset n.Partition).filter fun π ↦
        ((n : ℝ) - (t : ℝ) * (π.hookDivCount t : ℝ)) * Real.pi /
          Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) ≤ x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro π _
    have hle : (t : ℝ) * (π.hookDivCount t : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast mul_hookDivCount_le t π
    have hnn :
        0 ≤ ((n : ℝ) - (t : ℝ) * (π.hookDivCount t : ℝ)) * Real.pi /
          Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hle) Real.pi_pos.le) (Real.sqrt_nonneg _)
    linarith
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- The empirical CDF `hookDivCDF t n x` equals $1$ once $x$ dominates the maximum rescaled value
$\frac{n\pi}{\sqrt{3(t - 1)n}}$. -/
theorem hookDivCDF_eq_one_of_le (t n : ℕ) {x : ℝ}
    (hx : (n : ℝ) * Real.pi / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) ≤ x) :
    hookDivCDF t n x = 1 := by
  classical
  rw [hookDivCDF_def]
  have hall :
      ((Finset.univ : Finset n.Partition).filter fun π ↦
        ((n : ℝ) - (t : ℝ) * (π.hookDivCount t : ℝ)) * Real.pi /
          Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) ≤ x) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro π _
    have hsub : (n : ℝ) - (t : ℝ) * (π.hookDivCount t : ℝ) ≤ (n : ℝ) := by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t)
        (Nat.cast_nonneg (α := ℝ) (π.hookDivCount t))]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsub Real.pi_pos.le)
      (Real.sqrt_nonneg _)).trans hx
  have hcard_pos : (0 : ℝ) < (Fintype.card n.Partition : ℝ) := by
    have : Nonempty n.Partition := ⟨Nat.Partition.indiscrete n⟩
    exact_mod_cast Fintype.card_pos (α := n.Partition)
  rw [hall, Finset.card_univ, div_self hcard_pos.ne']

open scoped Classical in
/-- Fiber-sum representation of `hookDivCDF`: for $1 \le t$, the empirical CDF sums the fiber
probabilities $p_t(m, n) / p(n)$ over $0 \le m \le \lfloor n / t \rfloor$ with
$\frac{(n - t m)\pi}{\sqrt{3(t - 1)n}} \le x$. -/
theorem hookDivCDF_eq_sum_numPartitionsWithHookDivCount {t : ℕ} (ht : 1 ≤ t) (n : ℕ) (x : ℝ) :
    hookDivCDF t n x =
      (∑ m ∈ (Finset.range (n / t + 1)).filter (fun m : ℕ ↦
          ((n : ℝ) - (t : ℝ) * (m : ℝ)) * Real.pi /
            Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) ≤ x),
        (numPartitionsWithHookDivCount t m n : ℝ)) /
        (Fintype.card n.Partition : ℝ) := by
  rw [hookDivCDF_def]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  have hmaps :
      ∀ π ∈ (Finset.univ : Finset n.Partition).filter (fun π ↦
          ((n : ℝ) - (t : ℝ) * (π.hookDivCount t : ℝ)) * Real.pi /
            Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) ≤ x),
        π.hookDivCount t ∈ (Finset.range (n / t + 1)).filter (fun m : ℕ ↦
          ((n : ℝ) - (t : ℝ) * (m : ℝ)) * Real.pi /
            Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) ≤ x) := by
    intro π hπ
    obtain ⟨_, hle⟩ := Finset.mem_filter.mp hπ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hookDivCount_le_div ht π)), hle⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le := (Finset.mem_filter.mp hm).2
  rw [numPartitionsWithHookDivCount_def]
  congr 1
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hπ
  rwa [hπ]

/-- **Griffin–Ono–Tsai Gamma distribution conjecture for $t$-divisible hook lengths** (Proc. Amer.
Math. Soc. Ser. B 9 (2022)): for every integer $t \ge 4$ and every real $x \in \mathbb{R}$, the
empirical cumulative distribution function `Nat.Partition.hookDivCDF` of
$\frac{(n - t\, h_t(\pi))\pi}{\sqrt{3(t - 1)n}}$ converges as $n \to \infty$ to the cumulative
distribution function `ProbabilityTheory.cdf` of `ProbabilityTheory.gammaMeasure` with shape
$(t - 1) / 2$ and rate $\sqrt{(t - 1) / 2}$ (i.e. convergence in distribution to the Gamma law;
a pointwise local limit fails due to arithmetic oscillations of $c_t(k)$, e.g. at $t = 5$ where
$c_5(5^j - 1) / 5^j = 1$ whereas $c_5(2 \cdot 5^j - 1) / (2 \cdot 5^j) = 1/2$). -/
def HookLengthGammaLimitConjecture : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ x : ℝ,
    Filter.Tendsto (fun n : ℕ ↦ hookDivCDF t n x) Filter.atTop
      (nhds (ProbabilityTheory.cdf
        (ProbabilityTheory.gammaMeasure (((t : ℝ) - 1) / 2)
          (Real.sqrt (((t : ℝ) - 1) / 2))) x))

/-- Definitional unfolding of `Nat.Partition.HookLengthGammaLimitConjecture`. -/
theorem hookLengthGammaLimitConjecture_def :
    HookLengthGammaLimitConjecture =
      (∀ t : ℕ, 4 ≤ t → ∀ x : ℝ,
        Filter.Tendsto (fun n : ℕ ↦ hookDivCDF t n x) Filter.atTop
          (nhds (ProbabilityTheory.cdf
            (ProbabilityTheory.gammaMeasure (((t : ℝ) - 1) / 2)
              (Real.sqrt (((t : ℝ) - 1) / 2))) x))) := by rfl

@[simp]
theorem hookLengthGammaLimitConjecture_iff :
    HookLengthGammaLimitConjecture ↔
      ∀ t : ℕ, 4 ≤ t → ∀ x : ℝ,
        Filter.Tendsto (fun n : ℕ ↦ hookDivCDF t n x) Filter.atTop
          (nhds (ProbabilityTheory.cdf
            (ProbabilityTheory.gammaMeasure (((t : ℝ) - 1) / 2)
              (Real.sqrt (((t : ℝ) - 1) / 2))) x)) :=
  Iff.rfl

/-- Equivalent integral formulation of `Nat.Partition.HookLengthGammaLimitConjecture` in terms of
`ProbabilityTheory.gammaPDFReal`. -/
theorem hookLengthGammaLimitConjecture_iff_integral :
    HookLengthGammaLimitConjecture ↔
      ∀ t : ℕ, 4 ≤ t → ∀ x : ℝ,
        Filter.Tendsto (fun n : ℕ ↦ hookDivCDF t n x) Filter.atTop
          (nhds (∫ y in Set.Iic x,
            ProbabilityTheory.gammaPDFReal (((t : ℝ) - 1) / 2)
              (Real.sqrt (((t : ℝ) - 1) / 2)) y)) := by
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ forall_congr' fun x ↦ ?_
  have ha : (0 : ℝ) < ((t : ℝ) - 1) / 2 := by
    have : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  rw [ProbabilityTheory.cdf_gammaMeasure_eq_integral ha (Real.sqrt_pos.mpr ha) x]

/-- Unconditional CDF convergence on the negative half-line: for every integer $t \ge 2$ and real
$x < 0$, `hookDivCDF t n x` converges to the Gamma CDF at $x$ (both sides vanish identically). -/
theorem hookDivCDF_tendsto_of_neg {t : ℕ} (ht : 2 ≤ t) {x : ℝ} (hx : x < 0) :
    Filter.Tendsto (fun n : ℕ ↦ hookDivCDF t n x) Filter.atTop
      (nhds (ProbabilityTheory.cdf
        (ProbabilityTheory.gammaMeasure (((t : ℝ) - 1) / 2)
          (Real.sqrt (((t : ℝ) - 1) / 2))) x)) := by
  have ha : (0 : ℝ) < ((t : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hcdf0 :
      ProbabilityTheory.cdf
        (ProbabilityTheory.gammaMeasure (((t : ℝ) - 1) / 2)
          (Real.sqrt (((t : ℝ) - 1) / 2))) x = 0 := by
    rw [ProbabilityTheory.cdf_gammaMeasure_eq_integral ha (Real.sqrt_pos.mpr ha) x]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hy' : ¬ (0 : ℝ) ≤ y := by
      have : y ≤ x := hy
      linarith
    simp [ProbabilityTheory.gammaPDFReal, hy']
  rw [hcdf0]
  simp_rw [hookDivCDF_eq_zero_of_neg t _ hx]
  exact tendsto_const_nhds

/-- Restricting `Nat.Partition.HookLengthGammaLimitConjecture` to $x \ge 0$ is equivalent to the
full statement on $\mathbb{R}$, since convergence for $x < 0$ holds unconditionally. -/
theorem hookLengthGammaLimitConjecture_iff_nonneg :
    HookLengthGammaLimitConjecture ↔
      ∀ t : ℕ, 4 ≤ t → ∀ x : ℝ, 0 ≤ x →
        Filter.Tendsto (fun n : ℕ ↦ hookDivCDF t n x) Filter.atTop
          (nhds (ProbabilityTheory.cdf
            (ProbabilityTheory.gammaMeasure (((t : ℝ) - 1) / 2)
              (Real.sqrt (((t : ℝ) - 1) / 2))) x)) := by
  refine ⟨fun h t ht x _ ↦ h t ht x, fun h t ht x ↦ ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · exact hookDivCDF_tendsto_of_neg (by omega) hx
  · exact h t ht x hx

/-- **Lattice-sequence approximation for the rescaled hook-divisibility scale**: for every integer
$t \ge 2$ and real $x > 0$, there exists $m : \mathbb{N} \to \mathbb{N}$ satisfying $m_n \le
\lfloor n / t \rfloor$ eventually and $\frac{(n - t m_n)\pi}{\sqrt{3(t - 1)n}} \to x$ as
$n \to \infty$. -/
theorem exists_tendsto_hookDivLattice {t : ℕ} (ht : 2 ≤ t) {x : ℝ} (hx : 0 < x) :
    ∃ m : ℕ → ℕ,
      (∀ᶠ n in Filter.atTop, m n ≤ n / t) ∧
      Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - (t : ℝ) * (m n : ℝ)) * Real.pi /
        Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ))) Filter.atTop (nhds x) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < 3 * ((t : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  let c : ℝ := Real.sqrt (3 * ((t : ℝ) - 1)) * x / Real.pi
  have hc_pos : 0 < c := _root_.div_pos (mul_pos (Real.sqrt_pos.mpr ht1_pos) hx) Real.pi_pos
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) - c * Real.sqrt (n : ℝ)) / (t : ℝ)
  let m : ℕ → ℕ := fun n ↦ ⌊u n⌋₊
  let N₀ : ℕ := ⌊c ^ 2⌋₊ + 1
  have hxeq (n : ℕ) (hn1 : 1 ≤ n) :
      c * Real.sqrt (n : ℝ) * Real.pi / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) = x := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp only [c]; rw [Real.sqrt_mul ht1_pos.le]
    have : Real.sqrt (3 * ((t : ℝ) - 1)) ≠ 0 := (Real.sqrt_pos.mpr ht1_pos).ne'
    have : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  refine ⟨m, ?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    rcases lt_or_ge (u n) 0 with hlt | hge
    · simp [m, Nat.floor_of_nonpos hlt.le]
    · refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have h1 : ((m n * t : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        have := mul_le_mul_of_nonneg_right (Nat.floor_le hge) ht_pos.le
        rw [div_mul_cancel₀ _ ht_pos.ne'] at this
        linarith [mul_nonneg hc_pos.le (Real.sqrt_nonneg (n : ℝ))]
      exact_mod_cast h1
  · have hden_atTop :
        Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ))) Filter.atTop
          Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp
        (Filter.Tendsto.const_mul_atTop ht1_pos tendsto_natCast_atTop_atTop)
    have hupper_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ x + (t : ℝ) * Real.pi /
          Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ))) Filter.atTop (nhds x) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop hden_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_ <;>
      filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
    · have hn1 : 1 ≤ n := le_of_max_le_right hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hden_pos : 0 < Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos ht1_pos hn_pos)
      have hc2 : c ^ 2 < (n : ℝ) :=
        (Nat.lt_floor_add_one (c ^ 2)).trans_le (by exact_mod_cast le_of_max_le_left hn)
      have hcsqrt : c * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero hn_pos.le ?_
        rw [mul_pow, Real.sq_sqrt hn_pos.le, sq (n : ℝ)]
        exact mul_le_mul_of_nonneg_right hc2.le hn_pos.le
      have hml : (m n : ℝ) ≤ u n := Nat.floor_le (div_nonneg (sub_nonneg.mpr hcsqrt) ht_pos.le)
      have hsub : c * Real.sqrt (n : ℝ) ≤ (n : ℝ) - (t : ℝ) * (m n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hml ht_pos.le
        rw [mul_div_cancel₀ _ ht_pos.ne'] at this; linarith
      rw [← hxeq n hn1]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsub Real.pi_pos.le) hden_pos.le
    · have hn1 : 1 ≤ n := le_of_max_le_right hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hden_pos : 0 < Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos ht1_pos hn_pos)
      have hsub : (n : ℝ) - (t : ℝ) * (m n : ℝ) ≤ c * Real.sqrt (n : ℝ) + (t : ℝ) := by
        have := mul_lt_mul_of_pos_left (Nat.sub_one_lt_floor (u n)) ht_pos
        rw [mul_sub, mul_one, mul_div_cancel₀ _ ht_pos.ne'] at this; linarith
      rw [show x + (t : ℝ) * Real.pi / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) =
          (c * Real.sqrt (n : ℝ) + (t : ℝ)) * Real.pi /
            Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) by rw [add_mul, add_div, hxeq n hn1]]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsub Real.pi_pos.le) hden_pos.le

/-! ### Concrete benchmark and non-vacuity witnesses -/

/-- Concrete benchmark evaluations for $2$-core partition counts: $c_2(3) = 1$ (since $3 = 2 \cdot
3 / 2$ is triangular) whereas $c_2(2) = 0$. -/
theorem numPCorePartitions_two_witnesses :
    numPCorePartitions 2 3 = 1 ∧ numPCorePartitions 2 2 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [numPCorePartitions_two]; split_ifs with h
    · rfl
    · exact absurd ⟨2, by decide⟩ h
  · rw [numPCorePartitions_two]; split_ifs with h
    · exfalso; obtain ⟨ℓ, hℓ⟩ := h
      rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ 2 ≤ ℓ) with rfl | rfl | h2
      · simp at hℓ
      · simp at hℓ
      · have : 6 ≤ ℓ * (ℓ + 1) := by nlinarith
        omega
    · rfl

/-- Concrete benchmark evaluations for $3$-core partition counts and $2$-divisible hook fibers:
$c_3(2) = 2$ (witnessed by $(2)$ and $(1, 1)$), $c_3(3) = 0$ (since $3 \cdot 3 + 1 = 2 \cdot 5$),
$p_2(1, 3) = 2$, and $p_2(2, 4) = 5$. -/
theorem numPCorePartitions_three_and_hookDiv_witnesses :
    numPCorePartitions 3 2 = 2 ∧ numPCorePartitions 3 3 = 0 ∧
      numPartitionsWithHookDivCount 2 1 3 = 2 ∧ numPartitionsWithHookDivCount 2 2 4 = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := numPCorePartitions_three_eq_sum_legendreSym 2
    rw [show 3 * 2 + 1 = 7 by decide, Nat.Prime.divisors (by decide : Nat.Prime 7),
      Finset.sum_pair (by decide)] at h
    have h1 : legendreSym 3 ((1 : ℕ) : ℤ) = 1 := by decide
    have h7 : legendreSym 3 ((7 : ℕ) : ℤ) = 1 := by decide
    rw [h1, h7] at h; omega
  · rw [numPCorePartitions_three_eq_zero_iff]
    refine ⟨2, Nat.prime_two, by decide, 0, ?_⟩
    have : (10 : ℕ) = 2 * 5 := by decide
    rw [show 3 * 3 + 1 = 10 by decide, this, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]; rfl
  · rw [numPartitionsWithHookDivCount_eq (by decide : 1 ≤ 2) 1 3, ite_eq_left (by decide),
      show 3 - 2 * 1 = 1 by decide, numPCorePartitions_one (by decide),
      Combinatorics.weightedPartitionCount_one]
  · rw [numPartitionsWithHookDivCount_eq (by decide : 1 ≤ 2) 2 4, ite_eq_left (by decide),
      show 4 - 2 * 2 = 0 by decide, numPCorePartitions_zero, one_mul,
      Combinatorics.weightedPartitionCount_two]
    decide

end Nat.Partition

end
