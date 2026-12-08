module

public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Difference Residue Matching and Adjacent Residue Pair Bounds

This module develops fixed-difference matching sums, ordered and unordered adjacent residue pair
sums, and the residue difference graph on `ZMod q`, proving sharp linear-excess and quadratic
Motzkin–Straus upper bounds for residue weightings:

1. **Definitions and basic API**:
   - `ZMod.residueExcess`: total weight outside a maximum-weight residue class,
     `ν(x) = ∑ r, x r - max_r x r`.
   - `ZMod.residueMatchingSum`: fixed-difference matching sum
     `S_h(x) = ∑ r, min (x r) (x (r + h))`.
   - `ZMod.residueOrderedPairSum`: ordered adjacent pair sum `P_h(x) = ∑ r, x r * x (r + h)`.
   - `ZMod.residueDiffGraph`: simple graph on `ZMod q` joining distinct `r ≠ s` with `s = r + h`
     or `r = s + h`, together with its decidability, zero/negation, and degree-at-most-two API.
   - `ZMod.residuePairSum`: unordered adjacent pair sum `E_h(x)` defined via
     `SimpleGraph.symEdgeWeightSum` on `residueDiffGraph h`.
   - `ZMod.residueKappa`: prime-dependent threshold `κ_p = 1 / 3` (`p = 3`) or `1 / 4` (`p ≠ 3`).
2. **Cycle-telescoping matching bound**:
   `ZMod.residueMatchingSum_le_sum`, `ZMod.residueMatchingSum_le_addOrderOf_mul_residueExcess`, and
   `ZMod.residueMatchingSum_le_min`, proved by partitioning `ZMod (p ^ k)` into coset cycles of
   length `L = addOrderOf h ≥ p` and applying exact convex linear combinations on the cycle
   containing a global maximizer.
3. **Clique-freeness and quadratic residue pair bounds**:
   `ZMod.residueDiffGraph_cliqueFree_four`, `ZMod.residueDiffGraph_cliqueFree_three`,
   `ZMod.residuePairSum_le` (via `SimpleGraph.CliqueFree.dotProduct_adjMatrix_mulVec_le` and
   `SimpleGraph.dotProduct_adjMatrix_mulVec_eq_two_mul_edgeWeightSum`), the comparison
   identities `ZMod.residuePairSum_eq_residueOrderedPairSum_of_two_mul_ne_zero`,
   `ZMod.two_mul_residuePairSum_of_two_mul_eq_zero`, and
   `ZMod.residuePairSum_eq_residueOrderedPairSum_of_odd`, the odd-modulus adjacent-pair bound
   `ZMod.residueOrderedPairSum_le_one_third_of_odd`, and the full off-diagonal identity
   `ZMod.sum_ne_zero_residueOrderedPairSum`.
4. **Concrete tightness and sharpness witnesses**:
   exact evaluations on `ZMod 3` achieving `1 / 3` and `3 / 4` (for both branches of the matching
   bound and showing `p ≠ 3` is sharp for `CliqueFree 3` and `1 / 4`), and on `ZMod 4` achieving
   `1 / 4` and demonstrating `P_2 = 1 / 2 > 1 / 3` when `2 * h = 0`.

## Main declarations

- `ZMod.residueExcess`, `ZMod.residueExcess_def`, `ZMod.residueExcess_zero`,
  `ZMod.residueExcess_const`, `ZMod.residueExcess_nonneg`, `ZMod.residueExcess_le_sum`,
  `ZMod.residueExcess_eq_sum_erase`
- `ZMod.residueMatchingSum`, `ZMod.residueMatchingSum_def`,
  `ZMod.residueMatchingSum_zero_shift`, `ZMod.residueMatchingSum_zero`,
  `ZMod.residueMatchingSum_neg`, `ZMod.residueMatchingSum_nonneg`,
  `ZMod.residueMatchingSum_le_sum`
- `ZMod.residueOrderedPairSum`, `ZMod.residueOrderedPairSum_def`,
  `ZMod.residueOrderedPairSum_zero_shift`, `ZMod.residueOrderedPairSum_zero`,
  `ZMod.residueOrderedPairSum_neg`, `ZMod.residueOrderedPairSum_nonneg`,
  `ZMod.residueOrderedPairSum_smul`
- `ZMod.residueDiffGraph`, `ZMod.residueDiffGraph_adj`,
  `ZMod.instDecidableRelResidueDiffGraphAdj`, `ZMod.residueDiffGraph_zero`,
  `ZMod.residueDiffGraph_neg`, `ZMod.residueDiffGraph_neighborFinset_subset`,
  `ZMod.residueDiffGraph_neighborFinset_eq_of_ne_zero`, `ZMod.residueDiffGraph_degree_le_two`
- `ZMod.residuePairSum`, `ZMod.residuePairSum_def`, `ZMod.residuePairSum_zero_shift`,
  `ZMod.residuePairSum_zero`, `ZMod.residuePairSum_neg`, `ZMod.residuePairSum_smul`,
  `ZMod.residuePairSum_nonneg`
- `ZMod.residueKappa`, `ZMod.residueKappa_def`, `ZMod.residueKappa_three`,
  `ZMod.residueKappa_of_ne_three`, `ZMod.residueKappa_nonneg`, `ZMod.residueKappa_le_one_third`
- `ZMod.residueMatchingSum_le_addOrderOf_mul_residueExcess`, `ZMod.residueMatchingSum_le_min`
- `ZMod.residueDiffGraph_cliqueFree_four`,
  `ZMod.residueDiffGraph_cliqueFree_three_of_three_mul_ne_zero`,
  `ZMod.residueDiffGraph_cliqueFree_three`, `ZMod.residuePairSum_le`,
  `ZMod.residuePairSum_eq_residueOrderedPairSum_of_two_mul_ne_zero`,
  `ZMod.two_mul_residuePairSum_of_two_mul_eq_zero`,
  `ZMod.residuePairSum_eq_residueOrderedPairSum_of_odd`,
  `ZMod.residueOrderedPairSum_le_one_third_of_odd`, `ZMod.sum_ne_zero_residueOrderedPairSum`
- `ZMod.residueMatchingSum_zmod3_uniform_witness`,
  `ZMod.residueMatchingSum_zmod3_excess_witness`,
  `ZMod.residuePairSum_zmod3_tightness_witness`,
  `ZMod.residuePairSum_zmod4_tightness_witness`,
  `ZMod.residueOrderedPairSum_zmod4_sharpness_witness`
-/

@[expose] public section

namespace ZMod

open Finset

/-! ### 1. Definitions and Basic API -/

section ResidueMatchingAPI

/-- The **residue excess** `ν(x) = ∑ r, x r - max_r x r` of a real weighting `x : ZMod q → ℝ`,
equal to the total weight outside a maximum-weight residue class. -/
def residueExcess {q : ℕ} [NeZero q] (x : ZMod q → ℝ) : ℝ :=
  (∑ r : ZMod q, x r) - Finset.univ.sup' Finset.univ_nonempty x

/-- Definitional unfolding of `ZMod.residueExcess`. -/
theorem residueExcess_def {q : ℕ} [NeZero q] (x : ZMod q → ℝ) :
    residueExcess x = (∑ r : ZMod q, x r) - Finset.univ.sup' Finset.univ_nonempty x := rfl

/-- The residue excess of the identically zero weighting is `0`. -/
@[simp, grind =]
theorem residueExcess_zero {q : ℕ} [NeZero q] : residueExcess (0 : ZMod q → ℝ) = 0 := by
  rw [residueExcess_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (0 : ZMod q → ℝ) = 0 :=
    Finset.sup'_const Finset.univ_nonempty 0
  rw [hsup]
  simp

/-- Residue excess of a constant weighting `fun _ ↦ c` on `ZMod q`. -/
theorem residueExcess_const {q : ℕ} [NeZero q] (c : ℝ) :
    residueExcess (fun _ : ZMod q ↦ c) = ((q : ℝ) - 1) * c := by
  rw [residueExcess_def, Finset.sup'_const Finset.univ_nonempty c, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

/-- Expression of `ZMod.residueExcess x` as the sum over all residues other than a global
maximizer `r₀`. -/
theorem residueExcess_eq_sum_erase {q : ℕ} [NeZero q] {x : ZMod q → ℝ} {r₀ : ZMod q}
    (hr₀ : ∀ r, x r ≤ x r₀) :
    residueExcess x = ∑ r ∈ Finset.univ.erase r₀, x r := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = x r₀ := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun r _ ↦ hr₀ r
    · exact Finset.le_sup' x (Finset.mem_univ r₀)
  rw [residueExcess_def, hsup]
  have hadd := Finset.add_sum_erase Finset.univ x (Finset.mem_univ r₀)
  linarith

/-- Nonnegativity of `ZMod.residueExcess` for nonnegative residue weightings. -/
theorem residueExcess_nonneg {q : ℕ} [NeZero q] {x : ZMod q → ℝ} (hx : ∀ r, 0 ≤ x r) :
    0 ≤ residueExcess x := by
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  rw [residueExcess_def, hr₀]
  have hle : x r₀ ≤ ∑ r : ZMod q, x r :=
    Finset.single_le_sum (fun r _ ↦ hx r) (Finset.mem_univ r₀)
  linarith

/-- The residue excess of a nonnegative weighting is at most its total weight. -/
theorem residueExcess_le_sum {q : ℕ} [NeZero q] {x : ZMod q → ℝ} (hx : ∀ r, 0 ≤ x r) :
    residueExcess x ≤ ∑ r : ZMod q, x r := by
  rw [residueExcess_def]
  have hle : 0 ≤ Finset.univ.sup' Finset.univ_nonempty x :=
    (hx 0).trans (Finset.le_sup' x (Finset.mem_univ (0 : ZMod q)))
  linarith

/-- The **fixed-difference residue matching sum** `S_h(x) = ∑ r, min (x r) (x (r + h))` of a
real weighting `x : ZMod q → ℝ` along shift `h : ZMod q`. -/
def residueMatchingSum {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) : ℝ :=
  ∑ r : ZMod q, min (x r) (x (r + h))

/-- Definitional unfolding of `ZMod.residueMatchingSum`. -/
theorem residueMatchingSum_def {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) :
    residueMatchingSum h x = ∑ r : ZMod q, min (x r) (x (r + h)) := rfl

/-- At shift `h = 0`, `ZMod.residueMatchingSum 0 x` equals the total weight `∑ r, x r`. -/
@[simp, grind =]
theorem residueMatchingSum_zero_shift {q : ℕ} [NeZero q] (x : ZMod q → ℝ) :
    residueMatchingSum (0 : ZMod q) x = ∑ r : ZMod q, x r := by
  simp [residueMatchingSum_def]

/-- The matching sum of the identically zero weighting is `0`. -/
@[simp, grind =]
theorem residueMatchingSum_zero {q : ℕ} [NeZero q] (h : ZMod q) :
    residueMatchingSum h (0 : ZMod q → ℝ) = 0 := by
  simp [residueMatchingSum_def]

/-- Negating the shift preserves `ZMod.residueMatchingSum`. -/
@[simp, grind =]
theorem residueMatchingSum_neg {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) :
    residueMatchingSum (-h) x = residueMatchingSum h x := by
  rw [residueMatchingSum_def, residueMatchingSum_def]
  refine (Fintype.sum_equiv (Equiv.addRight h) (fun r ↦ min (x r) (x (r + h)))
    (fun r ↦ min (x r) (x (r + -h))) fun r ↦ ?_).symm
  simp [min_comm]

/-- Nonnegativity of `ZMod.residueMatchingSum` for nonnegative weightings. -/
theorem residueMatchingSum_nonneg {q : ℕ} [NeZero q] (h : ZMod q) {x : ZMod q → ℝ}
    (hx : ∀ r, 0 ≤ x r) :
    0 ≤ residueMatchingSum h x :=
  Finset.sum_nonneg fun r _ ↦ le_min (hx r) (hx (r + h))

/-- Trivial upper bound: `ZMod.residueMatchingSum h x ≤ ∑ r, x r`. -/
theorem residueMatchingSum_le_sum {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) :
    residueMatchingSum h x ≤ ∑ r : ZMod q, x r :=
  Finset.sum_le_sum fun _ _ ↦ min_le_left _ _

/-- The **ordered residue pair sum** `P_h(x) = ∑ r, x r * x (r + h)` of a real weighting
`x : ZMod q → ℝ` along shift `h : ZMod q`. -/
def residueOrderedPairSum {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) : ℝ :=
  ∑ r : ZMod q, x r * x (r + h)

/-- Definitional unfolding of `ZMod.residueOrderedPairSum`. -/
theorem residueOrderedPairSum_def {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) :
    residueOrderedPairSum h x = ∑ r : ZMod q, x r * x (r + h) := rfl

/-- At shift `h = 0`, `ZMod.residueOrderedPairSum 0 x` equals `∑ r, x r ^ 2`. -/
@[simp, grind =]
theorem residueOrderedPairSum_zero_shift {q : ℕ} [NeZero q] (x : ZMod q → ℝ) :
    residueOrderedPairSum (0 : ZMod q) x = ∑ r : ZMod q, x r ^ 2 := by
  simp [residueOrderedPairSum_def, sq]

/-- The ordered pair sum of the identically zero weighting is `0`. -/
@[simp, grind =]
theorem residueOrderedPairSum_zero {q : ℕ} [NeZero q] (h : ZMod q) :
    residueOrderedPairSum h (0 : ZMod q → ℝ) = 0 := by
  simp [residueOrderedPairSum_def]

/-- Negating the shift preserves `ZMod.residueOrderedPairSum`. -/
@[simp, grind =]
theorem residueOrderedPairSum_neg {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) :
    residueOrderedPairSum (-h) x = residueOrderedPairSum h x := by
  rw [residueOrderedPairSum_def, residueOrderedPairSum_def]
  refine (Fintype.sum_equiv (Equiv.addRight h) (fun r ↦ x r * x (r + h))
    (fun r ↦ x r * x (r + -h)) fun r ↦ ?_).symm
  simp [mul_comm]

/-- Nonnegativity of `ZMod.residueOrderedPairSum` for nonnegative weightings. -/
theorem residueOrderedPairSum_nonneg {q : ℕ} [NeZero q] (h : ZMod q) {x : ZMod q → ℝ}
    (hx : ∀ r, 0 ≤ x r) :
    0 ≤ residueOrderedPairSum h x :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (hx r) (hx (r + h))

/-- Scaling `x` by `c : ℝ` scales `ZMod.residueOrderedPairSum h x` by `c ^ 2`. -/
@[simp, grind =]
theorem residueOrderedPairSum_smul {q : ℕ} [NeZero q] (h : ZMod q) (c : ℝ) (x : ZMod q → ℝ) :
    residueOrderedPairSum h (c • x) = c ^ 2 * residueOrderedPairSum h x := by
  simp only [residueOrderedPairSum_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- The **residue difference graph** on `ZMod q` with shift `h : ZMod q`: two distinct residues
`r ≠ s` are adjacent whenever `s = r + h` or `r = s + h`. -/
def residueDiffGraph {q : ℕ} (h : ZMod q) : SimpleGraph (ZMod q) where
  Adj r s := r ≠ s ∧ (s = r + h ∨ r = s + h)
  symm := ⟨fun _ _ ⟨hne, hrel⟩ ↦ ⟨hne.symm, hrel.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `ZMod.residueDiffGraph`. -/
@[simp, grind =]
theorem residueDiffGraph_adj {q : ℕ} (h r s : ZMod q) :
    (residueDiffGraph h).Adj r s ↔ r ≠ s ∧ (s = r + h ∨ r = s + h) :=
  Iff.rfl

/-- Decidability of adjacency in `ZMod.residueDiffGraph`. -/
instance instDecidableRelResidueDiffGraphAdj {q : ℕ} (h : ZMod q) :
    DecidableRel (residueDiffGraph h).Adj :=
  fun r s ↦ inferInstanceAs (Decidable (r ≠ s ∧ (s = r + h ∨ r = s + h)))

/-- For shift `h = 0`, `ZMod.residueDiffGraph 0` is the edgeless graph `⊥`. -/
@[simp, grind =]
theorem residueDiffGraph_zero {q : ℕ} : residueDiffGraph (0 : ZMod q) = ⊥ := by
  ext r s
  simp [residueDiffGraph_adj, eq_comm]

/-- Negating the shift gives the same graph `ZMod.residueDiffGraph`. -/
@[simp, grind =]
theorem residueDiffGraph_neg {q : ℕ} (h : ZMod q) :
    residueDiffGraph (-h) = residueDiffGraph h := by
  ext r s
  simp only [residueDiffGraph_adj, and_congr_right_iff]
  intro _
  constructor <;> rintro (h1 | h2)
  · exact Or.inr (by rw [h1, add_assoc, neg_add_cancel, add_zero])
  · exact Or.inl (by rw [h2, add_assoc, neg_add_cancel, add_zero])
  · exact Or.inr (by rw [h1, add_assoc, add_neg_cancel, add_zero])
  · exact Or.inl (by rw [h2, add_assoc, add_neg_cancel, add_zero])

/-- Every neighbor of `r` in `ZMod.residueDiffGraph h` belongs to `{r + h, r - h}`. -/
theorem residueDiffGraph_neighborFinset_subset {q : ℕ} [NeZero q] (h r : ZMod q) :
    (residueDiffGraph h).neighborFinset r ⊆ {r + h, r - h} := by
  intro s hs
  rw [SimpleGraph.mem_neighborFinset, residueDiffGraph_adj] at hs
  rcases hs.2 with rfl | h2
  · simp
  · have hsub : s = r - h := eq_sub_of_add_eq h2.symm
    simp [hsub]

/-- When `h ≠ 0`, the neighborhood of `r` in `ZMod.residueDiffGraph h` is exactly
`{r + h, r - h}`. -/
theorem residueDiffGraph_neighborFinset_eq_of_ne_zero {q : ℕ} [NeZero q] {h : ZMod q}
    (hh : h ≠ 0) (r : ZMod q) :
    (residueDiffGraph h).neighborFinset r = {r + h, r - h} := by
  refine Finset.Subset.antisymm (residueDiffGraph_neighborFinset_subset h r) ?_
  intro s hs
  rw [SimpleGraph.mem_neighborFinset, residueDiffGraph_adj]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · refine ⟨fun h0 ↦ hh ?_, Or.inl rfl⟩
    simpa [eq_comm] using h0
  · refine ⟨fun h0 ↦ hh ?_, Or.inr ?_⟩
    · have hsub : r - h = r := h0.symm
      rw [sub_eq_self] at hsub
      exact hsub
    · ring

/-- Every vertex in `ZMod.residueDiffGraph h` has degree at most `2`. -/
theorem residueDiffGraph_degree_le_two {q : ℕ} [NeZero q] (h r : ZMod q) :
    (residueDiffGraph h).degree r ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card (residueDiffGraph_neighborFinset_subset h r)).trans
    (Finset.card_le_two)

/-- The **unordered residue pair sum** `E_h(x)` of a real weighting `x : ZMod q → ℝ` along
shift `h : ZMod q`, defined as the edge-weighted sum of `ZMod.residueDiffGraph h` with weight
`(r, s) ↦ x r * x s`. -/
noncomputable def residuePairSum {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) : ℝ :=
  (residueDiffGraph h).symEdgeWeightSum (fun u v ↦ x u * x v) (fun u v ↦ mul_comm (x u) (x v))

/-- Definitional unfolding of `ZMod.residuePairSum`. -/
theorem residuePairSum_def {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) :
    residuePairSum h x =
      (residueDiffGraph h).symEdgeWeightSum (fun u v ↦ x u * x v)
        (fun u v ↦ mul_comm (x u) (x v)) := rfl

/-- At shift `h = 0`, `ZMod.residuePairSum 0 x = 0`. -/
@[simp, grind =]
theorem residuePairSum_zero_shift {q : ℕ} [NeZero q] (x : ZMod q → ℝ) :
    residuePairSum (0 : ZMod q) x = 0 := by
  simp only [residuePairSum_def, residueDiffGraph_zero, SimpleGraph.edgeWeightSum_bot]

/-- The unordered residue pair sum vanishes on the identically zero weighting. -/
@[simp, grind =]
theorem residuePairSum_zero {q : ℕ} [NeZero q] (h : ZMod q) :
    residuePairSum h (0 : ZMod q → ℝ) = 0 := by
  rw [residuePairSum_def,
    (residueDiffGraph h).edgeWeightSum_congr _ (fun (_ _ : ZMod q) ↦ (rfl : (0 : ℝ) = 0))
      (fun _ _ _ ↦ by simp),
    (residueDiffGraph h).edgeWeightSum_const, mul_zero]

/-- Negating the shift preserves `ZMod.residuePairSum`. -/
@[simp, grind =]
theorem residuePairSum_neg {q : ℕ} [NeZero q] (h : ZMod q) (x : ZMod q → ℝ) :
    residuePairSum (-h) x = residuePairSum h x := by
  simp only [residuePairSum_def, SimpleGraph.edgeWeightSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact iff_of_eq (congrArg (fun G : SimpleGraph (ZMod q) ↦ G.Adj u v) (residueDiffGraph_neg h))

/-- Scaling `x` by `c : ℝ` scales `ZMod.residuePairSum h x` by `c ^ 2`. -/
@[simp, grind =]
theorem residuePairSum_smul {q : ℕ} [NeZero q] (h : ZMod q) (c : ℝ) (x : ZMod q → ℝ) :
    residuePairSum h (c • x) = c ^ 2 * residuePairSum h x := by
  rw [residuePairSum_def, residuePairSum_def,
    ← (residueDiffGraph h).edgeWeightSum_mul_left (c ^ 2) (fun u v ↦ mul_comm (x u) (x v))]
  refine (residueDiffGraph h).edgeWeightSum_congr _ _ fun u v _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Nonnegativity of `ZMod.residuePairSum` for nonnegative weightings. -/
theorem residuePairSum_nonneg {q : ℕ} [NeZero q] (h : ZMod q) {x : ZMod q → ℝ}
    (hx : ∀ r, 0 ≤ x r) :
    0 ≤ residuePairSum h x := by
  rw [residuePairSum_def]
  exact (residueDiffGraph h).edgeWeightSum_nonneg _ fun u v _ ↦ mul_nonneg (hx u) (hx v)

/-- The prime-dependent quadratic coefficient `κ_p`, equal to `1 / 3` for `p = 3` and `1 / 4`
otherwise. -/
noncomputable def residueKappa (p : ℕ) : ℝ := if p = 3 then 1 / 3 else 1 / 4

/-- Definitional unfolding of `ZMod.residueKappa`. -/
theorem residueKappa_def (p : ℕ) :
    residueKappa p = if p = 3 then 1 / 3 else 1 / 4 := rfl

/-- Evaluation of `ZMod.residueKappa` at `p = 3`. -/
@[simp, grind =]
theorem residueKappa_three : residueKappa 3 = 1 / 3 := by
  simp [residueKappa_def]

/-- Evaluation of `ZMod.residueKappa` for `p ≠ 3`. -/
@[simp, grind =]
theorem residueKappa_of_ne_three {p : ℕ} (hp : p ≠ 3) : residueKappa p = 1 / 4 := by
  simp [residueKappa_def, hp]

/-- `ZMod.residueKappa p` is always nonnegative. -/
theorem residueKappa_nonneg (p : ℕ) : 0 ≤ residueKappa p := by
  rw [residueKappa_def]
  split_ifs <;> norm_num

/-- `ZMod.residueKappa p` is always at most `1 / 3`. -/
theorem residueKappa_le_one_third (p : ℕ) : residueKappa p ≤ 1 / 3 := by
  rw [residueKappa_def]
  split_ifs <;> norm_num

end ResidueMatchingAPI

/-! ### 2. Cycle-Telescoping Matching Bound -/

section MatchingBound

private lemma sum_min_add_one_le_cycle {L : ℕ} [NeZero L] (hL : 2 ≤ L) (u : Fin L → ℝ) :
    ∑ i : Fin L, min (u i) (u (i + 1)) ≤
      (L : ℝ) / ((L : ℝ) - 1) * ∑ j ∈ Finset.univ.erase (0 : Fin L), u j := by
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
    linarith
  have hpt : ∀ i : Fin L,
      min (u i) (u (i + 1)) ≤
        (i.val : ℝ) / ((L : ℝ) - 1) * u i +
          ((L - 1 - i.val : ℕ) : ℝ) / ((L : ℝ) - 1) * u (i + 1) := by
    intro i
    set a : ℝ := (i.val : ℝ) / ((L : ℝ) - 1)
    set b : ℝ := ((L - 1 - i.val : ℕ) : ℝ) / ((L : ℝ) - 1)
    have ha_nn : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hL1_pos.le
    have hb_nn : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hL1_pos.le
    have hi_le : i.val ≤ L - 1 := Nat.le_pred_of_lt i.isLt
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, ← Nat.cast_add, add_tsub_cancel_of_le hi_le, Nat.cast_sub (by omega : 1 ≤ L),
        Nat.cast_one, div_self hL1_pos.ne']
    have h1 : a * min (u i) (u (i + 1)) ≤ a * u i :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ha_nn
    have h2 : b * min (u i) (u (i + 1)) ≤ b * u (i + 1) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hb_nn
    linarith [show min (u i) (u (i + 1)) = a * min (u i) (u (i + 1)) + b * min (u i) (u (i + 1)) by
      calc min (u i) (u (i + 1)) = (a + b) * min (u i) (u (i + 1)) := by rw [hab, one_mul]
      _ = _ := add_mul a b _]
  have hsum_le : ∑ i : Fin L, min (u i) (u (i + 1)) ≤
      (∑ i : Fin L, (i.val : ℝ) / ((L : ℝ) - 1) * u i) +
        (∑ i : Fin L, ((L - 1 - i.val : ℕ) : ℝ) / ((L : ℝ) - 1) * u (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hpt i
  have hshift :
      (∑ i : Fin L, ((L - 1 - i.val : ℕ) : ℝ) / ((L : ℝ) - 1) * u (i + 1)) =
        ∑ j : Fin L, ((L - 1 - (j - 1).val : ℕ) : ℝ) / ((L : ℝ) - 1) * u j := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin L)) _ _ fun i ↦ ?_
    simp
  rw [hshift, ← Finset.sum_add_distrib] at hsum_le
  have h1val : (1 : Fin L).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
  have hcoeff : ∀ j : Fin L,
      (j.val : ℝ) / ((L : ℝ) - 1) * u j +
        ((L - 1 - (j - 1).val : ℕ) : ℝ) / ((L : ℝ) - 1) * u j =
      if j = 0 then 0 else (L : ℝ) / ((L : ℝ) - 1) * u j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have h1ne : (1 : Fin L) ≠ 0 := by
        intro h0
        have hval0 := congrArg Fin.val h0
        rw [h1val, Fin.val_zero] at hval0
        omega
      have hneg1 : ((-1 : Fin L).val) = L - 1 := by
        rw [Fin.val_neg, ite_eq_right h1ne, h1val]
      simp [zero_sub, hneg1]
    · rw [ite_eq_right hj]
      have hj_pos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj)
      have h1le : (1 : Fin L) ≤ j := by
        rw [Fin.le_def, h1val]
        exact hj_pos
      have hj_sub : (j - 1).val = j.val - 1 := by
        rw [Fin.sub_val_of_le h1le, h1val]
      rw [hj_sub, ← add_mul, ← add_div, ← Nat.cast_add]
      have hnat : j.val + (L - 1 - (j.val - 1)) = L := by omega
      rw [hnat]
  have hrhs :
      (∑ j : Fin L, ((j.val : ℝ) / ((L : ℝ) - 1) * u j +
          ((L - 1 - (j - 1).val : ℕ) : ℝ) / ((L : ℝ) - 1) * u j)) =
        (L : ℝ) / ((L : ℝ) - 1) * ∑ j ∈ Finset.univ.erase (0 : Fin L), u j := by
    simp_rw [hcoeff]
    rw [Finset.mul_sum]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin L ↦ if j = 0 then (0 : ℝ) else (L : ℝ) / ((L : ℝ) - 1) * u j)
      (Finset.mem_univ (0 : Fin L))
    rw [ite_eq_left rfl, zero_add] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  exact hsum_le.trans_eq hrhs

/-- **Cycle-telescoping matching bound**: for any nonzero shift `h : ZMod q` and any nonnegative
weighting `x : ZMod q → ℝ`,
`residueMatchingSum h x ≤ (addOrderOf h : ℝ) / ((addOrderOf h : ℝ) - 1) * residueExcess x`. -/
theorem residueMatchingSum_le_addOrderOf_mul_residueExcess {q : ℕ} [NeZero q] {h : ZMod q}
    (hh : h ≠ 0) {x : ZMod q → ℝ} (hx : ∀ r, 0 ≤ x r) :
    residueMatchingSum h x ≤ (addOrderOf h : ℝ) / ((addOrderOf h : ℝ) - 1) * residueExcess x := by
  classical
  obtain ⟨r₀, -, hr₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  have hr₀_max : ∀ r : ZMod q, x r ≤ x r₀ := fun r ↦ hr₀_eq ▸ Finset.le_sup' x (Finset.mem_univ r)
  have hfin : IsOfFinAddOrder h := isOfFinAddOrder_of_finite h
  set L : ℕ := addOrderOf h
  have hL_pos : 0 < L := IsOfFinAddOrder.addOrderOf_pos hfin
  have hL_ne_one : L ≠ 1 := AddMonoid.addOrderOf_eq_one_iff.not.mpr hh
  have hL_two : 2 ≤ L := by omega
  have : NeZero L := ⟨hL_pos.ne'⟩
  let H : AddSubgroup (ZMod q) := AddSubgroup.zmultiples h
  let c₀ : ZMod q ⧸ H := QuotientAddGroup.mk r₀
  let rep : ZMod q ⧸ H → ZMod q := fun c ↦ if c = c₀ then r₀ else Quotient.out c
  have hmk_rep : ∀ c : ZMod q ⧸ H, QuotientAddGroup.mk (rep c) = c := by
    intro c
    dsimp [rep]
    split_ifs with hc
    · rw [hc]
    · exact Quotient.out_eq' c
  let φ : (ZMod q ⧸ H) × Fin L → ZMod q := fun p ↦ rep p.1 + (p.2 : ℕ) • h
  have hinj : Function.Injective φ := by
    rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
    dsimp [φ] at heq
    have hmk_eq := congrArg (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) heq
    have hmem₁ : ((i₁ : ℕ) • h) ∈ H := AddSubgroup.nsmul_mem H (AddSubgroup.mem_zmultiples h) _
    have hmem₂ : ((i₂ : ℕ) • h) ∈ H := AddSubgroup.nsmul_mem H (AddSubgroup.mem_zmultiples h) _
    have hq₁ : QuotientAddGroup.mk (rep c₁ + (i₁ : ℕ) • h) = c₁ := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr hmem₁, add_zero, hmk_rep]
    have hq₂ : QuotientAddGroup.mk (rep c₂ + (i₂ : ℕ) • h) = c₂ := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr hmem₂, add_zero, hmk_rep]
    rw [hq₁, hq₂] at hmk_eq
    subst hmk_eq
    have hsmul : (i₁ : ℕ) • h = (i₂ : ℕ) • h := add_left_cancel heq
    have hmod := hfin.nsmul_inj_mod.mp hsmul
    rw [Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
    exact Prod.ext rfl (Fin.ext hmod)
  have hsurj : Function.Surjective φ := by
    intro r
    let c : ZMod q ⧸ H := QuotientAddGroup.mk r
    have hsub : r - rep c ∈ H := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact (hmk_rep c).symm
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
    have hL_zpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL_pos
    have hkm_nn : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k hL_zpos.ne'
    have hkm_lt : k % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k hL_zpos
    let m : Fin L := ⟨(k % (L : ℤ)).toNat, by omega⟩
    refine ⟨(c, m), ?_⟩
    dsimp [φ, m]
    have hm_smul : (k % (L : ℤ)).toNat • h = r - rep c := by
      rw [← natCast_zsmul h (k % (L : ℤ)).toNat, Int.toNat_of_nonneg hkm_nn,
        mod_addOrderOf_zsmul, hk]
    rw [hm_smul, add_sub_cancel]
  let e : (ZMod q ⧸ H) × Fin L ≃ ZMod q := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  have he_step : ∀ c (i : Fin L), e (c, i) + h = e (c, i + 1) := by
    intro c i
    change rep c + (i : ℕ) • h + h = rep c + ((i + 1 : Fin L) : ℕ) • h
    rw [add_assoc, ← succ_nsmul]
    have hval : ((i + 1 : Fin L) : ℕ) = (i.val + 1) % L := by
      rw [Fin.val_add, Fin.val_one' (n := L), Nat.add_mod_mod]
    rw [hval, mod_addOrderOf_nsmul]
  have hmatch_eq :
      residueMatchingSum h x =
        ∑ c : ZMod q ⧸ H, ∑ i : Fin L, min (x (e (c, i))) (x (e (c, i + 1))) := by
    rw [residueMatchingSum_def,
      ← Fintype.sum_equiv e (fun p ↦ min (x (e p)) (x (e (p.1, p.2 + 1))))
        (fun r ↦ min (x r) (x (r + h))) (fun p ↦ by simp [he_step p.1 p.2])]
    exact Fintype.sum_prod_type (fun p ↦ min (x (e p)) (x (e (p.1, p.2 + 1))))
  have htot_eq :
      (∑ r : ZMod q, x r) = ∑ c : ZMod q ⧸ H, ∑ i : Fin L, x (e (c, i)) := by
    rw [← Fintype.sum_equiv e (fun p ↦ x (e p)) x fun _ ↦ rfl]
    exact Fintype.sum_prod_type (fun p ↦ x (e p))
  have hr₀_eq_e : e (c₀, 0) = r₀ := by
    change rep c₀ + (0 : ℕ) • h = r₀
    simp [rep]
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
    linarith
  have hratio_ge_one : 1 ≤ (L : ℝ) / ((L : ℝ) - 1) := by
    rw [one_le_div hL1_pos]
    linarith
  have hc₀_le :
      (∑ i : Fin L, min (x (e (c₀, i))) (x (e (c₀, i + 1)))) ≤
        (L : ℝ) / ((L : ℝ) - 1) * ((∑ i : Fin L, x (e (c₀, i))) - x r₀) := by
    have hcyc := sum_min_add_one_le_cycle hL_two (fun i ↦ x (e (c₀, i)))
    have herase :
        ∑ j ∈ Finset.univ.erase (0 : Fin L), x (e (c₀, j)) =
          (∑ i : Fin L, x (e (c₀, i))) - x r₀ := by
      have hadd := Finset.add_sum_erase Finset.univ (fun i : Fin L ↦ x (e (c₀, i)))
        (Finset.mem_univ (0 : Fin L))
      rw [hr₀_eq_e] at hadd
      linarith
    rwa [herase] at hcyc
  have hother_le : ∀ c : ZMod q ⧸ H, c ≠ c₀ →
      (∑ i : Fin L, min (x (e (c, i))) (x (e (c, i + 1)))) ≤
        (L : ℝ) / ((L : ℝ) - 1) * ∑ i : Fin L, x (e (c, i)) := by
    intro c _
    have h1 : (∑ i : Fin L, min (x (e (c, i))) (x (e (c, i + 1)))) ≤
        ∑ i : Fin L, x (e (c, i)) :=
      Finset.sum_le_sum fun i _ ↦ min_le_left _ _
    have hsum_nn : 0 ≤ ∑ i : Fin L, x (e (c, i)) :=
      Finset.sum_nonneg fun i _ ↦ hx (e (c, i))
    exact h1.trans (le_mul_of_one_le_left hsum_nn hratio_ge_one)
  have hsplit_tot := Finset.add_sum_erase Finset.univ
    (fun c : ZMod q ⧸ H ↦ ∑ i : Fin L, x (e (c, i))) (Finset.mem_univ c₀)
  rw [hmatch_eq]
  calc
    (∑ c : ZMod q ⧸ H, ∑ i : Fin L, min (x (e (c, i))) (x (e (c, i + 1))))
        = (∑ i : Fin L, min (x (e (c₀, i))) (x (e (c₀, i + 1)))) +
            ∑ c ∈ Finset.univ.erase c₀,
              ∑ i : Fin L, min (x (e (c, i))) (x (e (c, i + 1))) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)).symm
    _ ≤ (L : ℝ) / ((L : ℝ) - 1) * ((∑ i : Fin L, x (e (c₀, i))) - x r₀) +
          ∑ c ∈ Finset.univ.erase c₀,
            (L : ℝ) / ((L : ℝ) - 1) * ∑ i : Fin L, x (e (c, i)) := by
          refine add_le_add hc₀_le (Finset.sum_le_sum fun c hc ↦ ?_)
          exact hother_le c (Finset.ne_of_mem_erase hc)
    _ = (L : ℝ) / ((L : ℝ) - 1) *
          (((∑ i : Fin L, x (e (c₀, i))) +
            ∑ c ∈ Finset.univ.erase c₀, ∑ i : Fin L, x (e (c, i))) - x r₀) := by
          rw [← Finset.mul_sum]
          ring
    _ = (L : ℝ) / ((L : ℝ) - 1) * residueExcess x := by
          rw [hsplit_tot, ← htot_eq, residueExcess_eq_sum_erase hr₀_max]
          congr 1
          have hadd := Finset.add_sum_erase Finset.univ x (Finset.mem_univ r₀)
          linarith

/-- **Prime-power fixed-difference residue matching bound**: for `q = p ^ k` with `p` prime,
`1 ≤ k`, `h ≠ 0` in `ZMod q`, and `x ≥ 0`,
`residueMatchingSum h x ≤ min (∑ r, x r) ((p : ℝ) / ((p : ℝ) - 1) * residueExcess x)`. -/
theorem residueMatchingSum_le_min {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    [NeZero (p ^ k)] {h : ZMod (p ^ k)} (hh : h ≠ 0) {x : ZMod (p ^ k) → ℝ}
    (hx : ∀ r, 0 ≤ x r) :
    residueMatchingSum h x ≤
      min (∑ r : ZMod (p ^ k), x r) ((p : ℝ) / ((p : ℝ) - 1) * residueExcess x) := by
  refine le_min (residueMatchingSum_le_sum h x) ?_
  have hp_le_L : p ≤ addOrderOf h := by
    obtain ⟨k', hk_eq⟩ := Nat.exists_eq_add_of_le' hk
    subst hk_eq
    have hnsmul : (p ^ (k' + 1)) • h = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hdvd : addOrderOf h ∣ p ^ (k' + 1) := addOrderOf_dvd_of_nsmul_eq_zero hnsmul
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hm_ne_zero : m ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hm
      exact hh (AddMonoid.addOrderOf_eq_one_iff.mp hm)
    have hpm : p ^ 1 ≤ p ^ m := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hm_ne_zero)
    simpa [hm] using hpm
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hL1_pos : (0 : ℝ) < (addOrderOf h : ℝ) - 1 := by
    have : (1 : ℝ) < (addOrderOf h : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hp.one_lt hp_le_L
    linarith
  have hratio_le : (addOrderOf h : ℝ) / ((addOrderOf h : ℝ) - 1) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [div_le_div_iff₀ hL1_pos hp1_pos]
    have hpL_real : (p : ℝ) ≤ (addOrderOf h : ℝ) := by exact_mod_cast hp_le_L
    nlinarith
  have hstep := residueMatchingSum_le_addOrderOf_mul_residueExcess hh hx
  exact hstep.trans (mul_le_mul_of_nonneg_right hratio_le (residueExcess_nonneg hx))

end MatchingBound

/-! ### 3. Clique-Freeness and Quadratic Residue Pair Bounds -/

section ResiduePairBounds

/-- For every modulus `q : ℕ` and shift `h : ZMod q`, `ZMod.residueDiffGraph h` is `K₄`-free
because every vertex has at most two neighbors `r ± h`. -/
theorem residueDiffGraph_cliqueFree_four {q : ℕ} (h : ZMod q) :
    (residueDiffGraph h).CliqueFree 4 := by
  intro s hs
  have hpos : 0 < s.card := by
    rw [hs.card_eq]
    decide
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have hsub : s.erase a ⊆ ({a + h, a - h} : Finset (ZMod q)) := by
    intro b hb
    rw [Finset.mem_erase] at hb
    have hadj := hs.isClique ha hb.2 hb.1.symm
    rw [residueDiffGraph_adj] at hadj
    rcases hadj.2 with rfl | h2
    · simp
    · have hba : b = a - h := eq_sub_of_add_eq h2.symm
      simp [hba]
  have hcard_erase : (s.erase a).card = 3 := by
    rw [Finset.card_erase_of_mem ha, hs.card_eq]
  have hle : (s.erase a).card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-- Whenever `3 * h ≠ 0` in `ZMod q`, `ZMod.residueDiffGraph h` is triangle-free (`K₃`-free). -/
theorem residueDiffGraph_cliqueFree_three_of_three_mul_ne_zero {q : ℕ} {h : ZMod q}
    (h3 : 3 * h ≠ 0) :
    (residueDiffGraph h).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  rw [residueDiffGraph_adj] at hab hac hbc
  rcases hab.2 with rfl | hab2 <;> rcases hac.2 with rfl | hac2 <;>
      rcases hbc.2 with hbc1 | hbc2
  · exact hbc.1 rfl
  · exact hbc.1 rfl
  · exact h3 (by
      calc 3 * h = (c + h) + h + h - c := by ring
      _ = (a + h + h) - c := by rw [← hac2]
      _ = c - c := by rw [← hbc1]
      _ = 0 := sub_self c)
  · exact hab.1 (hac2.trans hbc2.symm)
  · exact hab.1 (add_right_cancel hbc1)
  · exact h3 (by
      calc 3 * h = (a + h + h) + h - a := by ring
      _ = b + h - a := by rw [← hbc2]
      _ = a - a := by rw [← hab2]
      _ = 0 := sub_self a)
  · exact hbc.1 (add_right_cancel (hab2.symm.trans hac2))
  · exact hbc.1 (add_right_cancel (hab2.symm.trans hac2))

/-- For a prime power `q = p ^ k` with `p ≠ 3` and `1 ≤ k`, `ZMod.residueDiffGraph h` is
triangle-free (`K₃`-free) for every nonzero shift `h : ZMod (p ^ k)`. -/
theorem residueDiffGraph_cliqueFree_three {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hp3 : p ≠ 3)
    {h : ZMod (p ^ k)} (hh : h ≠ 0) :
    (residueDiffGraph h).CliqueFree 3 := by
  have hunit : IsUnit ((3 : ℕ) : ZMod (p ^ k)) := by
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
    intro hdvd
    exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left hp.ne_one)
  have h3 : 3 * h ≠ 0 := by
    intro hzero
    exact hh (hunit.mul_right_eq_zero.mp (by simpa [Nat.cast_ofNat] using hzero))
  exact residueDiffGraph_cliqueFree_three_of_three_mul_ne_zero h3

private lemma two_mul_edgeWeightSum_eq_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    2 * G.symEdgeWeightSum (fun u v ↦ x u * x v) (fun u v ↦ mul_comm (x u) (x v)) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, x u * x v := by
  rw [← G.dotProduct_adjMatrix_mulVec_eq_two_mul_edgeWeightSum x]
  simp only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply, Finset.mul_sum]

/-- **Quadratic residue pair bound**: for `q = p ^ k` with `p` prime, `1 ≤ k`, `h ≠ 0` in
`ZMod (p ^ k)`, and `x ≥ 0`,
`residuePairSum h x ≤ residueKappa p * (∑ r, x r) ^ 2`. -/
theorem residuePairSum_le {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) [NeZero (p ^ k)]
    {h : ZMod (p ^ k)} (hh : h ≠ 0) {x : ZMod (p ^ k) → ℝ} (hx : ∀ r, 0 ≤ x r) :
    residuePairSum h x ≤ residueKappa p * (∑ r : ZMod (p ^ k), x r) ^ 2 := by
  by_cases hp3 : p = 3
  · subst hp3
    rw [residueKappa_three, residuePairSum_def]
    have hdot := (residueDiffGraph h).dotProduct_adjMatrix_mulVec_eq_two_mul_edgeWeightSum x
    have hms := (residueDiffGraph_cliqueFree_four h).dotProduct_adjMatrix_mulVec_le
      (by decide : 1 ≤ 3) hx
    norm_num at hms
    linarith
  · rw [residueKappa_of_ne_three hp3, residuePairSum_def]
    have hdot := (residueDiffGraph h).dotProduct_adjMatrix_mulVec_eq_two_mul_edgeWeightSum x
    have hms := (residueDiffGraph_cliqueFree_three hp hk hp3 hh).dotProduct_adjMatrix_mulVec_le
      (by decide : 1 ≤ 2) hx
    norm_num at hms
    linarith

/-- Whenever `2 * h ≠ 0` in `ZMod q`, the unordered residue pair sum equals the ordered residue
pair sum: `residuePairSum h x = residueOrderedPairSum h x`. -/
theorem residuePairSum_eq_residueOrderedPairSum_of_two_mul_ne_zero {q : ℕ} [NeZero q]
    {h : ZMod q} (hh : 2 * h ≠ 0) (x : ZMod q → ℝ) :
    residuePairSum h x = residueOrderedPairSum h x := by
  have hh0 : h ≠ 0 := by
    intro h0
    apply hh
    simp [h0]
  have h2sum : 2 * residuePairSum h x = 2 * residueOrderedPairSum h x := by
    rw [residuePairSum_def, two_mul_edgeWeightSum_eq_sum_neighborFinset]
    have hinner : ∀ r : ZMod q,
        (∑ s ∈ (residueDiffGraph h).neighborFinset r, x r * x s) =
          x r * x (r + h) + x r * x (r - h) := by
      intro r
      rw [residueDiffGraph_neighborFinset_eq_of_ne_zero hh0 r]
      have hne : r + h ≠ r - h := by
        intro heq
        apply hh
        have hsub : r + h - (r - h) = 0 := sub_eq_zero.mpr heq
        calc 2 * h = r + h - (r - h) := by ring
        _ = 0 := hsub
      exact Finset.sum_pair hne
    simp_rw [hinner, Finset.sum_add_distrib]
    have hreindex : (∑ r : ZMod q, x r * x (r - h)) = residueOrderedPairSum h x := by
      rw [residueOrderedPairSum_def]
      refine (Fintype.sum_equiv (Equiv.addRight h) (fun r ↦ x r * x (r + h))
        (fun r ↦ x r * x (r - h)) fun r ↦ ?_).symm
      simp [mul_comm]
    rw [hreindex, ← residueOrderedPairSum_def]
    ring
  linarith

/-- Whenever `h ≠ 0` and `2 * h = 0` in `ZMod q`, twice the unordered residue pair sum equals
the ordered residue pair sum: `2 * residuePairSum h x = residueOrderedPairSum h x`. -/
theorem two_mul_residuePairSum_of_two_mul_eq_zero {q : ℕ} [NeZero q]
    {h : ZMod q} (hh : h ≠ 0) (h2 : 2 * h = 0) (x : ZMod q → ℝ) :
    2 * residuePairSum h x = residueOrderedPairSum h x := by
  rw [residuePairSum_def, two_mul_edgeWeightSum_eq_sum_neighborFinset, residueOrderedPairSum_def]
  have hsub : ∀ r : ZMod q, r - h = r + h := by
    intro r
    have hneg : -h = h := by
      rw [neg_eq_iff_add_eq_zero, ← two_mul]
      exact h2
    rw [sub_eq_add_neg, hneg]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [residueDiffGraph_neighborFinset_eq_of_ne_zero hh r, hsub r, Finset.insert_eq_of_mem
    (Finset.mem_singleton_self _), Finset.sum_singleton]

/-- For an odd modulus `q` and any nonzero shift `h : ZMod q`,
`residuePairSum h x = residueOrderedPairSum h x`. -/
theorem residuePairSum_eq_residueOrderedPairSum_of_odd {q : ℕ} (hq : Odd q) [NeZero q]
    {h : ZMod q} (hh : h ≠ 0) (x : ZMod q → ℝ) :
    residuePairSum h x = residueOrderedPairSum h x := by
  have hh2 : 2 * h ≠ 0 := by
    rw [two_mul]
    exact (ZMod.add_self_eq_zero_iff_eq_zero hq).not.mpr hh
  exact residuePairSum_eq_residueOrderedPairSum_of_two_mul_ne_zero hh2 x

/-- **Odd-modulus adjacent-pair bound**: for every odd `q`, every nonzero `h : ZMod q`, and every
nonnegative weighting `x : ZMod q → ℝ`,
`residueOrderedPairSum h x ≤ (1 / 3 : ℝ) * (∑ r, x r) ^ 2`. -/
theorem residueOrderedPairSum_le_one_third_of_odd {q : ℕ} (hq : Odd q) [NeZero q]
    {h : ZMod q} (hh : h ≠ 0) {x : ZMod q → ℝ} (hx : ∀ r, 0 ≤ x r) :
    residueOrderedPairSum h x ≤ (1 / 3 : ℝ) * (∑ r : ZMod q, x r) ^ 2 := by
  rw [← residuePairSum_eq_residueOrderedPairSum_of_odd hq hh x, residuePairSum_def]
  have hdot := (residueDiffGraph h).dotProduct_adjMatrix_mulVec_eq_two_mul_edgeWeightSum x
  have hms := (residueDiffGraph_cliqueFree_four h).dotProduct_adjMatrix_mulVec_le
    (by decide : 1 ≤ 3) hx
  norm_num at hms
  linarith

/-- Summing `ZMod.residueOrderedPairSum h x` over all nonzero shifts `h ≠ 0` gives
`(∑ r, x r) ^ 2 - ∑ r, x r ^ 2`. -/
theorem sum_ne_zero_residueOrderedPairSum {q : ℕ} [NeZero q] (x : ZMod q → ℝ) :
    (∑ h ∈ Finset.univ.filter (· ≠ (0 : ZMod q)), residueOrderedPairSum h x) =
      (∑ r : ZMod q, x r) ^ 2 - ∑ r : ZMod q, x r ^ 2 := by
  have hall : (∑ h : ZMod q, residueOrderedPairSum h x) = (∑ r : ZMod q, x r) ^ 2 := by
    simp_rw [residueOrderedPairSum_def]
    rw [Finset.sum_comm]
    have hinner : ∀ r : ZMod q, (∑ h : ZMod q, x r * x (r + h)) = x r * ∑ s : ZMod q, x s := by
      intro r
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.addLeft r) _ x fun _ ↦ rfl
    simp_rw [hinner, ← Finset.sum_mul, sq]
  have hfilter : Finset.univ.filter (· ≠ (0 : ZMod q)) = Finset.univ.erase (0 : ZMod q) := by
    ext h
    simp
  rw [hfilter]
  have hsplit := Finset.add_sum_erase Finset.univ (fun h : ZMod q ↦ residueOrderedPairSum h x)
    (Finset.mem_univ (0 : ZMod q))
  rw [residueOrderedPairSum_zero_shift, hall] at hsplit
  linarith

end ResiduePairBounds

/-! ### 4. Concrete Tightness and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Uniform tightness witness on `ZMod 3` for `ZMod.residueMatchingSum_le_min`: uniform weights
`1 / 3` attain `1 = min 1 (3 / (3 - 1) * (2 / 3))`. -/
theorem residueMatchingSum_zmod3_uniform_witness :
    let x : ZMod 3 → ℝ := fun _ ↦ 1 / 3
    (∑ r : ZMod 3, x r) = 1 ∧
      residueExcess x = 2 / 3 ∧
      residueMatchingSum (1 : ZMod 3) x =
        min (∑ r : ZMod 3, x r) ((3 : ℝ) / ((3 : ℝ) - 1) * residueExcess x) := by
  intro x
  have hsum : (∑ r : ZMod 3, x r) = 1 := by
    simp only [x, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  have hexcess : residueExcess x = 2 / 3 := by
    rw [residueExcess_const]
    norm_num
  have hmatch : residueMatchingSum (1 : ZMod 3) x = 1 := by
    simp only [residueMatchingSum_def, x, min_self, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    norm_num
  refine ⟨hsum, hexcess, ?_⟩
  rw [hmatch, hsum, hexcess]
  norm_num

/-- Non-uniform excess tightness witness on `ZMod 3` for `ZMod.residueMatchingSum_le_min`:
weights `(1 / 2, 1 / 4, 1 / 4)` have excess `1 / 2` and attain
`S_1(x) = 3 / 4 = 3 / (3 - 1) * ν(x) < 1`. -/
theorem residueMatchingSum_zmod3_excess_witness :
    let x : ZMod 3 → ℝ := fun r ↦ if r = 0 then 1 / 2 else 1 / 4
    (∑ r : ZMod 3, x r) = 1 ∧
      residueExcess x = 1 / 2 ∧
      residueMatchingSum (1 : ZMod 3) x = (3 : ℝ) / ((3 : ℝ) - 1) * residueExcess x ∧
      (3 : ℝ) / ((3 : ℝ) - 1) * residueExcess x < ∑ r : ZMod 3, x r := by
  intro x
  have hsum : (∑ r : ZMod 3, x r) = 1 := by
    have h3 : (∑ r : ZMod 3, x r) = x 0 + x 1 + x 2 :=
      Fin.sum_univ_three (fun r : Fin 3 ↦ x (r : ZMod 3))
    rw [h3]
    norm_num [x, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
  have hmax : ∀ r : ZMod 3, x r ≤ x 0 := by
    intro r
    dsimp [x]
    split_ifs <;> norm_num
  have hexcess : residueExcess x = 1 / 2 := by
    rw [residueExcess_eq_sum_erase hmax]
    have hadd := Finset.add_sum_erase Finset.univ x (Finset.mem_univ (0 : ZMod 3))
    rw [hsum] at hadd
    have hx0 : x 0 = 1 / 2 := by simp [x]
    linarith
  have hmatch : residueMatchingSum (1 : ZMod 3) x = 3 / 4 := by
    rw [residueMatchingSum_def]
    let g : ZMod 3 → ℝ := fun r ↦ min (x r) (x (r + 1))
    rw [show (∑ r : ZMod 3, g r) = g 0 + g 1 + g 2 from Fin.sum_univ_three (fun r : Fin 3 ↦ g r)]
    dsimp [g]
    rw [show (0 + 1 : ZMod 3) = 1 from rfl, show (1 + 1 : ZMod 3) = 2 from rfl,
      show (2 + 1 : ZMod 3) = 0 from rfl]
    norm_num [x, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
  refine ⟨hsum, hexcess, ?_, ?_⟩
  · rw [hmatch, hexcess]; norm_num
  · rw [hsum, hexcess]; norm_num

/-- Tightness and sharpness witness on `ZMod 3`: uniform weights `1 / 3` with shift `1` achieve
both `residuePairSum (1 : ZMod 3) x = 1 / 3 = residueKappa 3 * 1 ^ 2` and
`residueOrderedPairSum (1 : ZMod 3) x = 1 / 3`, while showing
`¬ (residueDiffGraph (1 : ZMod 3)).CliqueFree 3` and `1 / 4 < residuePairSum (1 : ZMod 3) x`
(so `p ≠ 3` is sharp for `CliqueFree 3` and `1 / 4`). -/
theorem residuePairSum_zmod3_tightness_witness :
    let x : ZMod 3 → ℝ := fun _ ↦ 1 / 3
    (∑ r : ZMod 3, x r) = 1 ∧
      ¬ (residueDiffGraph (1 : ZMod 3)).CliqueFree 3 ∧
      residuePairSum (1 : ZMod 3) x = residueKappa 3 * (∑ r : ZMod 3, x r) ^ 2 ∧
      residueOrderedPairSum (1 : ZMod 3) x = (1 / 3 : ℝ) * (∑ r : ZMod 3, x r) ^ 2 ∧
      (1 / 4 : ℝ) < residuePairSum (1 : ZMod 3) x := by
  intro x
  have hsum : (∑ r : ZMod 3, x r) = 1 := by
    simp only [x, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; norm_num
  have hnotcf : ¬ (residueDiffGraph (1 : ZMod 3)).CliqueFree 3 :=
    fun hcf ↦ hcf Finset.univ (by decide)
  have hord : residueOrderedPairSum (1 : ZMod 3) x = 1 / 3 := by
    simp only [residueOrderedPairSum_def, x, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]; norm_num
  have hpair : residuePairSum (1 : ZMod 3) x = 1 / 3 := by
    rw [residuePairSum_eq_residueOrderedPairSum_of_odd (by decide : Odd 3)
      (by decide : (1 : ZMod 3) ≠ 0), hord]
  refine ⟨hsum, hnotcf, ?_, ?_, ?_⟩
  · rw [hpair, hsum, residueKappa_three]; norm_num
  · rw [hord, hsum]; norm_num
  · rw [hpair]; norm_num

/-- Tightness witness on `ZMod 4` (`p = 2`): uniform weights `1 / 4` with shift `1` achieve
`residuePairSum (1 : ZMod 4) x = 1 / 4 = residueKappa 2 * (∑ r, x r) ^ 2`. -/
theorem residuePairSum_zmod4_tightness_witness :
    let x : ZMod 4 → ℝ := fun _ ↦ 1 / 4
    (∑ r : ZMod 4, x r) = 1 ∧
      (residueDiffGraph (1 : ZMod 4)).CliqueFree 3 ∧
      residuePairSum (1 : ZMod 4) x = residueKappa 2 * (∑ r : ZMod 4, x r) ^ 2 := by
  intro x
  have hsum : (∑ r : ZMod 4, x r) = 1 := by
    simp only [x, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; norm_num
  have hcf : (residueDiffGraph (1 : ZMod 4)).CliqueFree 3 :=
    residueDiffGraph_cliqueFree_three Nat.prime_two (by decide : 1 ≤ 2) (by decide : 2 ≠ 3)
      (by decide : (1 : ZMod 4) ≠ 0)
  have hord : residueOrderedPairSum (1 : ZMod 4) x = 1 / 4 := by
    simp only [residueOrderedPairSum_def, x, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]; norm_num
  have hpair : residuePairSum (1 : ZMod 4) x = 1 / 4 := by
    rw [residuePairSum_eq_residueOrderedPairSum_of_two_mul_ne_zero
      (by decide : 2 * (1 : ZMod 4) ≠ 0), hord]
  refine ⟨hsum, hcf, ?_⟩
  rw [hpair, hsum, residueKappa_of_ne_three (by decide : 2 ≠ 3)]; norm_num

/-- Sharpness witness for `Odd q` / `2 * h ≠ 0`: in `ZMod 4` with shift `h = 2` (`2 * h = 0`) and
weights `(1 / 2, 0, 1 / 2, 0)`, `residuePairSum 2 w = 1 / 4 = residueKappa 2 * 1 ^ 2`, whereas
`residueOrderedPairSum 2 w = 1 / 2 > 1 / 3`. -/
theorem residueOrderedPairSum_zmod4_sharpness_witness :
    let w : ZMod 4 → ℝ := fun r ↦ if r = 0 ∨ r = 2 then 1 / 2 else 0
    (∑ r : ZMod 4, w r) = 1 ∧
      residuePairSum (2 : ZMod 4) w = residueKappa 2 * (∑ r : ZMod 4, w r) ^ 2 ∧
      (1 / 3 : ℝ) < residueOrderedPairSum (2 : ZMod 4) w := by
  intro w
  have hsum : (∑ r : ZMod 4, w r) = 1 := by
    rw [show (∑ r : ZMod 4, w r) = w 0 + w 1 + w 2 + w 3 from
      Fin.sum_univ_four (fun r : Fin 4 ↦ w (r : ZMod 4))]
    norm_num [w, show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
      show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide]
  have hord : residueOrderedPairSum (2 : ZMod 4) w = 1 / 2 := by
    rw [residueOrderedPairSum_def]
    let g : ZMod 4 → ℝ := fun r ↦ w r * w (r + 2)
    rw [show (∑ r : ZMod 4, g r) = g 0 + g 1 + g 2 + g 3 from
      Fin.sum_univ_four (fun r : Fin 4 ↦ g r)]
    dsimp [g]
    rw [show (0 + 2 : ZMod 4) = 2 from rfl, show (1 + 2 : ZMod 4) = 3 from rfl,
      show (2 + 2 : ZMod 4) = 0 from rfl, show (3 + 2 : ZMod 4) = 1 from rfl]
    norm_num [w, show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
      show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide]
  have hpair : residuePairSum (2 : ZMod 4) w = 1 / 4 := by
    have h2 := two_mul_residuePairSum_of_two_mul_eq_zero (by decide : (2 : ZMod 4) ≠ 0)
      (by decide : 2 * (2 : ZMod 4) = 0) w
    rw [hord] at h2
    linarith
  refine ⟨hsum, ?_, ?_⟩
  · rw [hpair, hsum, residueKappa_of_ne_three (by decide : 2 ≠ 3)]; norm_num
  · rw [hord]; norm_num

end ConcreteWitnesses

end ZMod
