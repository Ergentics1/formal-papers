module

public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# The Transposition Cayley Graph, Stanley--Biane Monotone Walks, and Cycle Grading

This module develops the graded metric geometry of the transposition Cayley graph $\Gamma_d$ on the
symmetric group $S_d = \mathrm{Perm}(\mathrm{Fin}\, d)$, Stanley--Biane edge labels and monotone
transposition walks, and right-multiplication cut--join orbit alternation:

1. **Transposition Cayley graph, Stanley--Biane labels, and monotone walks**: `transpositionSet`
   ($\mathcal{T}_d$ of size $\binom{d}{2}$), `transpositionCayleyGraph` ($\Gamma_d$), `cycleLevel`
   ($L_k$), `stanleyBianeLabel`, `stanleyBianeEdgeLabel`, equivalences between monotone graph walks,
   step lists, and tuples, and `monotoneWalkCount`, `monotoneWalkPowerSeries`, `monotoneWalkSeries`.
2. **Cut--join orbit alternation and contiguous cycle cuts**: right-multiplication orbit merging and
   splitting for `σ * Equiv.swap a b`, contiguous increasing cycles `contiguousCycle'`, and the
   $(n + 1)$-cycle cut factorization `finRotate_mul_swap_last`.
3. **Regularity, cycle grading, and geodesic distance**: $\binom{d}{2}$-regularity and connectedness
   of $\Gamma_d$, cycle-level decomposition of $S_d$, $\pm 1$ orbit alternation along edges, and
   exact geodesic distance $d_{\Gamma_d}(\rho, \sigma) = d - \mathrm{orb}(\rho^{-1}\sigma)$.

## Main declarations

- `Equiv.Perm.transpositionSet`, `Equiv.Perm.transpositionCayleyGraph`, `Equiv.Perm.cycleLevel`:
  transposition conjugacy class $\mathcal{T}_d$, Cayley graph $\Gamma_d$, and cycle-count levels.
- `Equiv.Perm.stanleyBianeLabel`, `Equiv.Perm.stanleyBianeEdgeLabel`,
  `Equiv.Perm.IsMonotoneCayleyWalk`, `Equiv.Perm.IsMonotoneSwapSteps`,
  `Equiv.Perm.monotoneCayleyWalkEquivSwapSteps`, `Equiv.Perm.monotoneSwapStepsEquivTuple`:
  Stanley--Biane labels and monotone walk equivalences.
- `Equiv.Perm.monotoneWalkCount`, `Equiv.Perm.monotoneWalkPowerSeries`,
  `Equiv.Perm.monotoneWalkSeries`: walk counts and generating series on $S_d$.
- `Equiv.Perm.contiguousCycle'`, `Equiv.Perm.finRotate_mul_swap_last`: contiguous increasing cycles
  and the canonical $(n + 1)$-cycle cut identity.
- `Equiv.Perm.transpositionCayleyGraph_isRegularOfDegree`,
  `Equiv.Perm.transpositionCayleyGraph_connected`, `Equiv.Perm.transpositionCayleyGraph_dist`:
  regularity, connectedness, and geodesic distance on $\Gamma_d$.
-/

public section

open scoped BigOperators

namespace Equiv.Perm

/-! ### Stanley--Biane labels, transposition set, and the transposition Cayley graph -/

/-- Computable decidability of `Equiv.Perm.IsSwap` on any finite type with decidable equality,
decided by `f.support.card = 2`. -/
local instance instDecidablePredIsSwap {α : Type*} [Fintype α] [DecidableEq α] :
    DecidablePred (@Equiv.Perm.IsSwap α _) :=
  fun f ↦ decidable_of_iff (f.support.card = 2) Equiv.Perm.card_support_eq_two

private lemma inv_eq_self_of_isSwap {α : Type*} [DecidableEq α] {τ : Equiv.Perm α}
    (hτ : τ.IsSwap) : τ⁻¹ = τ := by rcases hτ with ⟨a, b, -, rfl⟩; exact Equiv.swap_inv a b

private lemma mul_self_of_isSwap {α : Type*} [DecidableEq α] {τ : Equiv.Perm α}
    (hτ : τ.IsSwap) : τ * τ = 1 := by rcases hτ with ⟨a, b, -, rfl⟩; exact Equiv.swap_mul_self a b

/-- The **Stanley--Biane label** $\eta(\tau) \in \mathbb{N}$ of a permutation
$\tau \in \mathrm{Perm}(\mathrm{Fin}\, d)$, equal to the largest moved symbol in `τ.support`
(and `0` when `τ = 1`). On a transposition $(i \; j)$ with $i < j$, this equals $j$. -/
def stanleyBianeLabel {d : ℕ} (τ : Equiv.Perm (Fin d)) : ℕ := τ.support.sup Fin.val

/-- Explicit `Finset.sup` formula for `Equiv.Perm.stanleyBianeLabel`. -/
theorem stanleyBianeLabel_def {d : ℕ} (τ : Equiv.Perm (Fin d)) :
    stanleyBianeLabel τ = τ.support.sup Fin.val := (rfl)

@[simp, grind =]
theorem stanleyBianeLabel_one {d : ℕ} : stanleyBianeLabel (1 : Equiv.Perm (Fin d)) = 0 := by
  simp [stanleyBianeLabel_def]

@[simp, grind =]
theorem stanleyBianeLabel_inv {d : ℕ} (τ : Equiv.Perm (Fin d)) :
    stanleyBianeLabel τ⁻¹ = stanleyBianeLabel τ := by simp [stanleyBianeLabel_def]

/-- On a transposition `(i j)` with `i ≠ j`, the Stanley--Biane label is `max i.val j.val`. -/
@[simp, grind =]
theorem stanleyBianeLabel_swap {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    stanleyBianeLabel (Equiv.swap i j) = max i.val j.val := by
  rw [stanleyBianeLabel_def, Equiv.Perm.support_swap hij, Finset.sup_insert, Finset.sup_singleton]

/-- On an ordered transposition `(i j)` with `i < j`, the Stanley--Biane label is `j.val`. -/
theorem stanleyBianeLabel_swap_of_lt {d : ℕ} {i j : Fin d} (hij : i < j) :
    stanleyBianeLabel (Equiv.swap i j) = j.val := by
  rw [stanleyBianeLabel_swap hij.ne, max_eq_right (Fin.lt_def.mp hij).le]

/-- Every transposition on `Fin d` has strictly positive Stanley--Biane label. -/
theorem stanleyBianeLabel_pos_of_isSwap {d : ℕ} {τ : Equiv.Perm (Fin d)} (hτ : τ.IsSwap) :
    0 < stanleyBianeLabel τ := by
  rcases hτ with ⟨i, j, hij, rfl⟩
  have : i.val ≠ j.val := Fin.val_ne_of_ne hij
  rw [stanleyBianeLabel_swap hij]; omega

/-- Every transposition on `Fin d` has Stanley--Biane label strictly less than `d`. -/
theorem stanleyBianeLabel_lt_of_isSwap {d : ℕ} {τ : Equiv.Perm (Fin d)} (hτ : τ.IsSwap) :
    stanleyBianeLabel τ < d := by
  rcases hτ with ⟨i, j, hij, rfl⟩
  rw [stanleyBianeLabel_swap hij]; exact max_lt i.isLt j.isLt

/-- Every transposition `τ` on `Fin d` has a unique representation `τ = Equiv.swap i j` with
`i < j`, and its larger moved symbol satisfies `j.val = stanleyBianeLabel τ`. -/
theorem existsUnique_lt_swap_eq_of_isSwap {d : ℕ} {τ : Equiv.Perm (Fin d)} (hτ : τ.IsSwap) :
    ∃! p : Fin d × Fin d, p.1 < p.2 ∧ τ = Equiv.swap p.1 p.2 ∧ p.2.val = stanleyBianeLabel τ := by
  rcases hτ with ⟨a, b, hab, rfl⟩
  have hex : ∃ p : Fin d × Fin d, p.1 < p.2 ∧ Equiv.swap a b = Equiv.swap p.1 p.2 ∧
      p.2.val = stanleyBianeLabel (Equiv.swap a b) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), hlt, rfl, (stanleyBianeLabel_swap_of_lt hlt).symm⟩
    · exact ⟨(b, a), hgt, Equiv.swap_comm a b,
        by rw [Equiv.swap_comm a b, stanleyBianeLabel_swap_of_lt hgt]⟩
  obtain ⟨p, hp₁, hp₂, hp₃⟩ := hex
  refine ⟨p, ⟨hp₁, hp₂, hp₃⟩, fun q ⟨hq₁, hq₂, _⟩ ↦ ?_⟩
  have h2 : q.2 = p.2 := Fin.ext <| by
    rw [← stanleyBianeLabel_swap_of_lt hq₁, ← hq₂, hp₂, stanleyBianeLabel_swap_of_lt hp₁]
  have h1 : q.1 = p.1 := by
    have happ := congrArg (fun π : Equiv.Perm (Fin d) ↦ π p.2) (hq₂.symm.trans hp₂)
    rwa [← h2, Equiv.swap_apply_right, h2, Equiv.swap_apply_right] at happ
  exact Prod.ext h1 h2

/-- The conjugacy class $\mathcal{T}_d \subseteq S_d$ of all transpositions on `Fin d`. -/
def transpositionSet (d : ℕ) : Set (Equiv.Perm (Fin d)) := {τ | τ.IsSwap}

/-- Explicit set-comprehension formula for `Equiv.Perm.transpositionSet`. -/
theorem transpositionSet_def (d : ℕ) : transpositionSet d = {τ | τ.IsSwap} := (rfl)

@[simp, grind =]
theorem mem_transpositionSet_iff {d : ℕ} {τ : Equiv.Perm (Fin d)} :
    τ ∈ transpositionSet d ↔ τ.IsSwap := Iff.rfl

/-- Computable membership decidability for `Equiv.Perm.transpositionSet`. -/
instance instDecidableMemTranspositionSet (d : ℕ) : DecidablePred (· ∈ transpositionSet d) :=
  fun τ ↦ inferInstanceAs (Decidable τ.IsSwap)

theorem one_notMem_transpositionSet (d : ℕ) : (1 : Equiv.Perm (Fin d)) ∉ transpositionSet d := by
  rw [mem_transpositionSet_iff, ← Equiv.Perm.card_support_eq_two]; simp

@[grind =]
theorem inv_mem_transpositionSet_iff {d : ℕ} {τ : Equiv.Perm (Fin d)} :
    τ⁻¹ ∈ transpositionSet d ↔ τ ∈ transpositionSet d :=
  ⟨fun h ↦ by simpa using (inv_eq_self_of_isSwap h ▸ h : (τ⁻¹)⁻¹.IsSwap),
    fun h ↦ by rwa [inv_eq_self_of_isSwap h]⟩

/-- For `i ≠ j` in `Fin d`, `Equiv.swap i j` belongs to `transpositionSet d`. -/
theorem swap_mem_transpositionSet {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    Equiv.swap i j ∈ transpositionSet d := Equiv.Perm.swap_isSwap_iff.mpr hij

@[grind =]
theorem swap_mem_transpositionSet_iff {d : ℕ} {i j : Fin d} :
    Equiv.swap i j ∈ transpositionSet d ↔ i ≠ j := Equiv.Perm.swap_isSwap_iff

/-- Canonical computable bijection `(i, j) ↦ Equiv.swap i j` from ordered transposition pairs
`Equiv.Perm.transpositionPairs d` onto `{τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d}`. -/
def transpositionPairsEquiv (d : ℕ) :
    transpositionPairs d ≃ {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} where
  toFun p := ⟨Equiv.swap p.1.1 p.1.2,
    swap_mem_transpositionSet (mem_transpositionPairs_iff.mp p.2).ne⟩
  invFun τ :=
    let j : Fin d := ⟨stanleyBianeLabel τ.1,
      stanleyBianeLabel_lt_of_isSwap (mem_transpositionSet_iff.mp τ.2)⟩
    ⟨(τ.1 j, j), mem_transpositionPairs_iff.mpr <| by
      obtain ⟨⟨u, v⟩, ⟨huv, hτ, hv⟩, -⟩ :=
        existsUnique_lt_swap_eq_of_isSwap (mem_transpositionSet_iff.mp τ.2)
      have hj : j = v := Fin.ext hv.symm
      rw [hj, hτ, Equiv.swap_apply_right]; exact huv⟩
  left_inv p := by
    have hp : p.1.1 < p.1.2 := mem_transpositionPairs_iff.mp p.2
    have hj : (⟨stanleyBianeLabel (Equiv.swap p.1.1 p.1.2),
        stanleyBianeLabel_lt_of_isSwap
          (Equiv.Perm.swap_isSwap_iff.mpr hp.ne)⟩ : Fin d) = p.1.2 :=
      Fin.ext (stanleyBianeLabel_swap_of_lt hp)
    exact Subtype.ext (Prod.ext (by simp [hj]) hj)
  right_inv τ := by
    obtain ⟨⟨u, v⟩, ⟨_, hτ, hv⟩, -⟩ :=
      existsUnique_lt_swap_eq_of_isSwap (mem_transpositionSet_iff.mp τ.2)
    have hj : (⟨stanleyBianeLabel τ.1,
        stanleyBianeLabel_lt_of_isSwap (mem_transpositionSet_iff.mp τ.2)⟩ : Fin d) = v :=
      Fin.ext hv.symm
    apply Subtype.ext; simp only [hj]; rw [hτ, Equiv.swap_apply_right]

@[simp, grind =]
theorem coe_transpositionPairsEquiv_apply {d : ℕ} (p : transpositionPairs d) :
    ((transpositionPairsEquiv d p : {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d}) :
      Equiv.Perm (Fin d)) = Equiv.swap p.1.1 p.1.2 := (rfl)

@[simp, grind =]
theorem snd_val_transpositionPairsEquiv_symm_apply {d : ℕ}
    (τ : {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d}) :
    ((transpositionPairsEquiv d).symm τ).1.2.val = stanleyBianeLabel τ.1 := (rfl)

/-- There are $\binom{d}{2}$ elements in `{τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d}`. -/
@[grind =]
theorem card_transpositionSet_subtype (d : ℕ) :
    Fintype.card {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} = d.choose 2 := by
  rw [← Fintype.card_congr (transpositionPairsEquiv d), Fintype.card_coe, card_transpositionPairs]

/-- There are $\binom{d}{2}$ transpositions on `Fin d`. -/
theorem card_isSwap_subtype (d : ℕ) [DecidablePred (@Equiv.Perm.IsSwap (Fin d) _)] :
    Fintype.card {τ : Equiv.Perm (Fin d) // τ.IsSwap} = d.choose 2 := by
  rw [← Fintype.card_congr
      ((transpositionPairsEquiv d).trans
        (Equiv.subtypeEquivRight fun _ ↦ mem_transpositionSet_iff)),
    Fintype.card_coe, card_transpositionPairs]

/-- Set cardinality `(transpositionSet d).ncard = d.choose 2`. -/
@[simp, grind =]
theorem ncard_transpositionSet (d : ℕ) : (transpositionSet d).ncard = d.choose 2 := by
  rw [← Set.fintypeCard_eq_ncard]; exact card_transpositionSet_subtype d

/-- The **transposition Cayley graph** $\Gamma_d = \mathrm{Cay}(S_d, \mathcal{T}_d)$ on
`Equiv.Perm (Fin d)`. -/
def transpositionCayleyGraph (d : ℕ) : SimpleGraph (Equiv.Perm (Fin d)) :=
  SimpleGraph.mulCayley (transpositionSet d)

/-- Explicit `SimpleGraph.mulCayley` definition of `Equiv.Perm.transpositionCayleyGraph`. -/
theorem transpositionCayleyGraph_def (d : ℕ) :
    transpositionCayleyGraph d = SimpleGraph.mulCayley (transpositionSet d) := (rfl)

/-- Computable adjacency decidability for `Equiv.Perm.transpositionCayleyGraph`. -/
instance instDecidableRelTranspositionCayleyGraphAdj (d : ℕ) :
    DecidableRel (transpositionCayleyGraph d).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.mulCayley (transpositionSet d)).Adj)

/-- Two permutations `ρ, σ ∈ S_d` are adjacent in `transpositionCayleyGraph d` if and only if
`(ρ⁻¹ * σ).IsSwap`. -/
@[simp, grind =]
theorem transpositionCayleyGraph_adj {d : ℕ} {ρ σ : Equiv.Perm (Fin d)} :
    (transpositionCayleyGraph d).Adj ρ σ ↔ (ρ⁻¹ * σ).IsSwap := by
  rw [transpositionCayleyGraph_def, SimpleGraph.mulCayley_adj]
  have hinv : (σ⁻¹ * ρ)⁻¹ = ρ⁻¹ * σ := by simp [mul_inv_rev]
  rw [← inv_mem_transpositionSet_iff (τ := σ⁻¹ * ρ), hinv, or_self, mem_transpositionSet_iff]
  exact ⟨And.right, fun h ↦ ⟨fun hρσ ↦ one_notMem_transpositionSet d (by simpa [hρσ] using h), h⟩⟩

/-- Left-translation invariance of adjacency in `transpositionCayleyGraph d`. -/
theorem transpositionCayleyGraph_adj_mul_left {d : ℕ} (π ρ σ : Equiv.Perm (Fin d)) :
    (transpositionCayleyGraph d).Adj (π * ρ) (π * σ) ↔
      (transpositionCayleyGraph d).Adj ρ σ :=
  SimpleGraph.mulCayley_adj_mul_iff_right

/-- The $k$-th **cycle-count level** $L_k = \{\sigma \in S_d : k + \mathrm{orb}(\sigma) = d\}$. -/
def cycleLevel (d k : ℕ) : Set (Equiv.Perm (Fin d)) := {σ | k + TauCeti.orbitCount σ = d}

/-- Explicit set-comprehension formula for `Equiv.Perm.cycleLevel`. -/
theorem cycleLevel_def (d k : ℕ) :
    cycleLevel d k = {σ | k + TauCeti.orbitCount σ = d} := (rfl)

@[simp, grind =]
theorem mem_cycleLevel_iff {d k : ℕ} {σ : Equiv.Perm (Fin d)} :
    σ ∈ cycleLevel d k ↔ k + TauCeti.orbitCount σ = d := Iff.rfl

/-- Left-invariant **Stanley--Biane edge label** $\eta(\rho, \sigma) := \eta(\rho^{-1}\sigma)$
between permutations `ρ, σ : Equiv.Perm (Fin d)`. -/
def stanleyBianeEdgeLabel {d : ℕ} (ρ σ : Equiv.Perm (Fin d)) : ℕ :=
  stanleyBianeLabel (ρ⁻¹ * σ)

/-- Explicit formula for `Equiv.Perm.stanleyBianeEdgeLabel`. -/
theorem stanleyBianeEdgeLabel_def {d : ℕ} (ρ σ : Equiv.Perm (Fin d)) :
    stanleyBianeEdgeLabel ρ σ = stanleyBianeLabel (ρ⁻¹ * σ) := (rfl)

@[simp, grind =]
theorem stanleyBianeEdgeLabel_self {d : ℕ} (ρ : Equiv.Perm (Fin d)) :
    stanleyBianeEdgeLabel ρ ρ = 0 := by simp [stanleyBianeEdgeLabel_def]

/-- Symmetry $\eta(\rho, \sigma) = \eta(\sigma, \rho)$ of `Equiv.Perm.stanleyBianeEdgeLabel`. -/
theorem stanleyBianeEdgeLabel_symm {d : ℕ} (ρ σ : Equiv.Perm (Fin d)) :
    stanleyBianeEdgeLabel ρ σ = stanleyBianeEdgeLabel σ ρ := by
  rw [stanleyBianeEdgeLabel_def, stanleyBianeEdgeLabel_def, ← stanleyBianeLabel_inv, mul_inv_rev,
    inv_inv]

/-- Left-invariance $\eta(\pi\rho, \pi\sigma) = \eta(\rho, \sigma)$ of
`Equiv.Perm.stanleyBianeEdgeLabel`. -/
@[simp, grind =]
theorem stanleyBianeEdgeLabel_mul_left {d : ℕ} (π ρ σ : Equiv.Perm (Fin d)) :
    stanleyBianeEdgeLabel (π * ρ) (π * σ) = stanleyBianeEdgeLabel ρ σ := by
  rw [stanleyBianeEdgeLabel_def, stanleyBianeEdgeLabel_def, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

/-! ### Monotone Cayley walks, step lists, tuples, and walk generating series -/

/-- List of Stanley--Biane edge labels traversed along a walk in `transpositionCayleyGraph d`. -/
def cayleyWalkLabels {d : ℕ} {ρ σ : Equiv.Perm (Fin d)} :
    (transpositionCayleyGraph d).Walk ρ σ → List ℕ
  | .nil => []
  | @SimpleGraph.Walk.cons _ _ u v _ _ w => stanleyBianeEdgeLabel u v :: cayleyWalkLabels w

@[simp, grind =]
theorem cayleyWalkLabels_nil {d : ℕ} (ρ : Equiv.Perm (Fin d)) :
    cayleyWalkLabels (.nil : (transpositionCayleyGraph d).Walk ρ ρ) = [] := (rfl)

@[simp, grind =]
theorem cayleyWalkLabels_cons {d : ℕ} {ρ u σ : Equiv.Perm (Fin d)}
    (h : (transpositionCayleyGraph d).Adj ρ u) (w : (transpositionCayleyGraph d).Walk u σ) :
    cayleyWalkLabels (.cons h w) = stanleyBianeEdgeLabel ρ u :: cayleyWalkLabels w := (rfl)

@[simp, grind =]
theorem length_cayleyWalkLabels {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) :
    (cayleyWalkLabels w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Predicate asserting that a walk on `transpositionCayleyGraph d` has weakly increasing
Stanley--Biane edge labels $j_1 \le j_2 \le \dots \le j_r$. -/
def IsMonotoneCayleyWalk {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) : Prop := (cayleyWalkLabels w).Pairwise (· ≤ ·)

/-- Explicit definition of `Equiv.Perm.IsMonotoneCayleyWalk`. -/
theorem isMonotoneCayleyWalk_def {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) :
    IsMonotoneCayleyWalk w = (cayleyWalkLabels w).Pairwise (· ≤ ·) := (rfl)

@[simp, grind =]
theorem isMonotoneCayleyWalk_iff {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    {w : (transpositionCayleyGraph d).Walk ρ σ} :
    IsMonotoneCayleyWalk w ↔ (cayleyWalkLabels w).Pairwise (· ≤ ·) := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsMonotoneCayleyWalk`. -/
instance instDecidablePredIsMonotoneCayleyWalk {d : ℕ} {ρ σ : Equiv.Perm (Fin d)} :
    DecidablePred (@IsMonotoneCayleyWalk d ρ σ) :=
  fun w ↦ inferInstanceAs (Decidable ((cayleyWalkLabels w).Pairwise (· ≤ ·)))

/-- Predicate asserting that a list of permutations consists of transpositions whose
Stanley--Biane labels are weakly increasing. -/
def IsMonotoneSwapSteps {d : ℕ} (L : List (Equiv.Perm (Fin d))) : Prop :=
  (∀ τ ∈ L, τ.IsSwap) ∧ (L.map stanleyBianeLabel).Pairwise (· ≤ ·)

/-- Explicit definition of `Equiv.Perm.IsMonotoneSwapSteps`. -/
theorem isMonotoneSwapSteps_def {d : ℕ} (L : List (Equiv.Perm (Fin d))) :
    IsMonotoneSwapSteps L =
      ((∀ τ ∈ L, τ.IsSwap) ∧ (L.map stanleyBianeLabel).Pairwise (· ≤ ·)) := (rfl)

@[simp, grind =]
theorem isMonotoneSwapSteps_iff {d : ℕ} {L : List (Equiv.Perm (Fin d))} :
    IsMonotoneSwapSteps L ↔
      (∀ τ ∈ L, τ.IsSwap) ∧ (L.map stanleyBianeLabel).Pairwise (· ≤ ·) := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsMonotoneSwapSteps`. -/
instance instDecidablePredIsMonotoneSwapSteps {d : ℕ} : DecidablePred (@IsMonotoneSwapSteps d) :=
  fun L ↦ inferInstanceAs
    (Decidable ((∀ τ ∈ L, τ.IsSwap) ∧ (L.map stanleyBianeLabel).Pairwise (· ≤ ·)))

/-- Concatenation characterization of `Equiv.Perm.IsMonotoneSwapSteps`. -/
theorem isMonotoneSwapSteps_append {d : ℕ} {L₁ L₂ : List (Equiv.Perm (Fin d))} :
    IsMonotoneSwapSteps (L₁ ++ L₂) ↔ IsMonotoneSwapSteps L₁ ∧ IsMonotoneSwapSteps L₂ ∧
      ∀ τ₁ ∈ L₁, ∀ τ₂ ∈ L₂, stanleyBianeLabel τ₁ ≤ stanleyBianeLabel τ₂ := by
  simp only [isMonotoneSwapSteps_iff, List.mem_append, List.map_append, List.pairwise_append,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun ⟨h, h₁, h₂, h₁₂⟩ ↦
      ⟨⟨fun τ hτ ↦ h τ (Or.inl hτ), h₁⟩, ⟨fun τ hτ ↦ h τ (Or.inr hτ), h₂⟩, h₁₂⟩,
    fun ⟨⟨hs₁, h₁⟩, ⟨hs₂, h₂⟩, h₁₂⟩ ↦ ⟨fun τ hτ ↦ hτ.elim (hs₁ τ) (hs₂ τ), h₁, h₂, h₁₂⟩⟩

/-- Last-step characterization of `Equiv.Perm.IsMonotoneSwapSteps` on `L ++ [τ]`. -/
theorem isMonotoneSwapSteps_concat {d : ℕ} {L : List (Equiv.Perm (Fin d))}
    {τ : Equiv.Perm (Fin d)} : IsMonotoneSwapSteps (L ++ [τ]) ↔
      IsMonotoneSwapSteps L ∧ τ.IsSwap ∧ ∀ g ∈ L, stanleyBianeLabel g ≤ stanleyBianeLabel τ := by
  rw [isMonotoneSwapSteps_append]; simp

/-- List of transposition steps $\tau_s = \sigma_{s-1}^{-1}\sigma_s$ extracted from a walk on
`transpositionCayleyGraph d`. -/
def cayleyWalkSteps {d : ℕ} {ρ σ : Equiv.Perm (Fin d)} :
    (transpositionCayleyGraph d).Walk ρ σ → List (Equiv.Perm (Fin d))
  | .nil => []
  | @SimpleGraph.Walk.cons _ _ u v _ _ w => (u⁻¹ * v) :: cayleyWalkSteps w

@[simp, grind =]
theorem cayleyWalkSteps_nil {d : ℕ} (ρ : Equiv.Perm (Fin d)) :
    cayleyWalkSteps (.nil : (transpositionCayleyGraph d).Walk ρ ρ) = [] := (rfl)

@[simp, grind =]
theorem cayleyWalkSteps_cons {d : ℕ} {ρ u σ : Equiv.Perm (Fin d)}
    (h : (transpositionCayleyGraph d).Adj ρ u) (w : (transpositionCayleyGraph d).Walk u σ) :
    cayleyWalkSteps (.cons h w) = (ρ⁻¹ * u) :: cayleyWalkSteps w := (rfl)

@[simp, grind =]
theorem length_cayleyWalkSteps {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) :
    (cayleyWalkSteps w).length = w.length := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =]
theorem map_stanleyBianeLabel_cayleyWalkSteps {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) :
    (cayleyWalkSteps w).map stanleyBianeLabel = cayleyWalkLabels w := by
  induction w with | nil => rfl | cons _ _ ih => simp [stanleyBianeEdgeLabel_def, ih]

theorem isSwap_mem_cayleyWalkSteps {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) : ∀ τ ∈ cayleyWalkSteps w, τ.IsSwap := by
  induction w with
  | nil => simp
  | cons h _ ih =>
    exact fun τ hτ ↦ (List.mem_cons.mp hτ).elim (· ▸ transpositionCayleyGraph_adj.mp h) (ih τ)

@[simp, grind =]
theorem mul_prod_cayleyWalkSteps {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) : ρ * (cayleyWalkSteps w).prod = σ := by
  induction w with
  | nil => simp
  | cons _ _ ih => rw [cayleyWalkSteps_cons, List.prod_cons, ← mul_assoc, mul_inv_cancel_left, ih]

theorem isMonotoneSwapSteps_cayleyWalkSteps_iff {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) :
    IsMonotoneSwapSteps (cayleyWalkSteps w) ↔ IsMonotoneCayleyWalk w := by
  rw [isMonotoneSwapSteps_iff, isMonotoneCayleyWalk_iff, map_stanleyBianeLabel_cayleyWalkSteps,
    and_iff_right (isSwap_mem_cayleyWalkSteps w)]

private def walkOfSwapSteps {d : ℕ} :
    ∀ (L : List (Equiv.Perm (Fin d))) (ρ σ : Equiv.Perm (Fin d)),
      (∀ τ ∈ L, τ.IsSwap) → ρ * L.prod = σ → (transpositionCayleyGraph d).Walk ρ σ
  | [], _, _, _, hprod => SimpleGraph.Walk.nil.copy rfl (by simpa using hprod)
  | τ :: L, ρ, σ, hL, hprod =>
    .cons (by rw [transpositionCayleyGraph_adj, inv_mul_cancel_left]; exact hL τ List.mem_cons_self)
      (walkOfSwapSteps L (ρ * τ) σ (fun g hg ↦ hL g (List.mem_cons_of_mem _ hg))
        (by rwa [List.prod_cons, ← mul_assoc] at hprod))

private lemma cayleyWalkSteps_copy {d : ℕ} {u v u' v' : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk u v) (hu : u = u') (hv : v = v') :
    cayleyWalkSteps (w.copy hu hv) = cayleyWalkSteps w := by subst hu hv; rfl

private lemma support_walkOfSwapSteps {d : ℕ} (L : List (Equiv.Perm (Fin d)))
    (ρ σ : Equiv.Perm (Fin d)) (hL : ∀ τ ∈ L, τ.IsSwap) (hprod : ρ * L.prod = σ) :
    (walkOfSwapSteps L ρ σ hL hprod).support = L.scanl (· * ·) ρ := by
  induction L generalizing ρ with
  | nil =>
    have hρσ : ρ = σ := by simpa using hprod
    subst hρσ; simp [walkOfSwapSteps]
  | cons _ _ ih => simp [walkOfSwapSteps, ih]

private lemma scanl_cayleyWalkSteps {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) :
    (cayleyWalkSteps w).scanl (· * ·) ρ = w.support := by
  induction w with | nil => simp | cons _ _ ih => simp [mul_inv_cancel_left, ih]

private lemma cayleyWalkSteps_walkOfSwapSteps {d : ℕ} (L : List (Equiv.Perm (Fin d)))
    (ρ σ : Equiv.Perm (Fin d)) (hL : ∀ τ ∈ L, τ.IsSwap) (hprod : ρ * L.prod = σ) :
    cayleyWalkSteps (walkOfSwapSteps L ρ σ hL hprod) = L := by
  induction L generalizing ρ with
  | nil => simp [walkOfSwapSteps, cayleyWalkSteps_copy]
  | cons _ _ ih => simp [walkOfSwapSteps, ih]

private lemma walkOfSwapSteps_cayleyWalkSteps {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) :
    walkOfSwapSteps (cayleyWalkSteps w) ρ σ (isSwap_mem_cayleyWalkSteps w)
      (mul_prod_cayleyWalkSteps w) = w :=
  SimpleGraph.Walk.ext_support <| (support_walkOfSwapSteps ..).trans (scanl_cayleyWalkSteps w)

/-- Bijection between walks from `ρ` to `σ` on `transpositionCayleyGraph d` and transposition
lists `L` satisfying `ρ * L.prod = σ`. -/
def cayleyWalkStepsEquiv {d : ℕ} (ρ σ : Equiv.Perm (Fin d)) :
    (transpositionCayleyGraph d).Walk ρ σ ≃
      {L : List (Equiv.Perm (Fin d)) // (∀ τ ∈ L, τ.IsSwap) ∧ ρ * L.prod = σ} where
  toFun w := ⟨cayleyWalkSteps w, isSwap_mem_cayleyWalkSteps w, mul_prod_cayleyWalkSteps w⟩
  invFun L := walkOfSwapSteps L.1 ρ σ L.2.1 L.2.2
  left_inv := walkOfSwapSteps_cayleyWalkSteps
  right_inv L := Subtype.ext (cayleyWalkSteps_walkOfSwapSteps L.1 ρ σ L.2.1 L.2.2)

@[simp, grind =]
theorem coe_cayleyWalkStepsEquiv_apply {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) :
    ((cayleyWalkStepsEquiv ρ σ w :
      {L : List (Equiv.Perm (Fin d)) // (∀ τ ∈ L, τ.IsSwap) ∧ ρ * L.prod = σ}) :
      List (Equiv.Perm (Fin d))) = cayleyWalkSteps w := (rfl)

@[simp, grind =]
theorem length_cayleyWalkStepsEquiv_symm {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (L : {L : List (Equiv.Perm (Fin d)) // (∀ τ ∈ L, τ.IsSwap) ∧ ρ * L.prod = σ}) :
    ((cayleyWalkStepsEquiv ρ σ).symm L).length = L.1.length := by
  rw [← length_cayleyWalkSteps]
  exact congrArg List.length (cayleyWalkSteps_walkOfSwapSteps L.1 ρ σ L.2.1 L.2.2)

/-- Equivalence between length-`r` monotone walks on `transpositionCayleyGraph d` from `ρ` to `σ`
and length-`r` monotone transposition step lists `L` satisfying `ρ * L.prod = σ`. -/
def monotoneCayleyWalkEquivSwapSteps {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    {w : (transpositionCayleyGraph d).Walk ρ σ // w.length = r ∧ IsMonotoneCayleyWalk w} ≃
      {L : List (Equiv.Perm (Fin d)) //
        L.length = r ∧ IsMonotoneSwapSteps L ∧ ρ * L.prod = σ} where
  toFun w := ⟨cayleyWalkSteps w.1, (length_cayleyWalkSteps w.1).trans w.2.1,
    (isMonotoneSwapSteps_cayleyWalkSteps_iff w.1).mpr w.2.2, mul_prod_cayleyWalkSteps w.1⟩
  invFun L :=
    let w := walkOfSwapSteps L.1 ρ σ L.2.2.1.1 L.2.2.2
    have hsteps : cayleyWalkSteps w = L.1 :=
      cayleyWalkSteps_walkOfSwapSteps L.1 ρ σ L.2.2.1.1 L.2.2.2
    ⟨w, (length_cayleyWalkSteps w).symm.trans ((congrArg List.length hsteps).trans L.2.1),
      (isMonotoneSwapSteps_cayleyWalkSteps_iff w).mp (hsteps ▸ L.2.2.1)⟩
  left_inv w := Subtype.ext (walkOfSwapSteps_cayleyWalkSteps w.1)
  right_inv L := Subtype.ext (cayleyWalkSteps_walkOfSwapSteps L.1 ρ σ L.2.2.1.1 L.2.2.2)

/-- Equivalence between length-`r` monotone transposition step lists `L` satisfying
`ρ * L.prod = σ` and monotone transposition tuples `f : Fin r → {τ // τ ∈ transpositionSet d}`
multiplying from `ρ` to `σ`. -/
def monotoneSwapStepsEquivTuple {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    {L : List (Equiv.Perm (Fin d)) //
        L.length = r ∧ IsMonotoneSwapSteps L ∧ ρ * L.prod = σ} ≃
      {f : Fin r → {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} //
        Monotone (fun s : Fin r ↦ stanleyBianeLabel (f s).1) ∧
          ρ * (List.ofFn fun s : Fin r ↦ (f s).1).prod = σ} where
  toFun L :=
    let f : Fin r → {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} := fun s ↦
      ⟨L.1[s.val]'(s.isLt.trans_eq L.2.1.symm),
        mem_transpositionSet_iff.mpr (L.2.2.1.1 _ (List.getElem_mem _))⟩
    have hofFn : (List.ofFn fun s : Fin r ↦ (f s).1) = L.1 :=
      List.ext_getElem (by simp [L.2.1]) fun i _ _ ↦ by simp [f]
    ⟨f, ⟨fun a b hab ↦ by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hpair := L.2.2.1.2
          rw [← hofFn, List.map_ofFn, List.pairwise_ofFn] at hpair; exact hpair hlt,
      hofFn.symm ▸ L.2.2.2⟩⟩
  invFun f :=
    ⟨List.ofFn fun s : Fin r ↦ (f.1 s).1, by simp,
      ⟨fun τ hτ ↦ by
          obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hτ
          exact mem_transpositionSet_iff.mp (f.1 s).2,
        by rw [List.map_ofFn, List.pairwise_ofFn]; exact fun {i j} hij ↦ f.2.1 hij.le⟩, f.2.2⟩
  left_inv L := Subtype.ext <| List.ext_getElem (by simp [L.2.1]) fun _ _ _ ↦ by simp
  right_inv f := Subtype.ext <| funext fun s ↦ Subtype.ext (by simp)

/-- Composite equivalence between length-`r` monotone walks on `transpositionCayleyGraph d` from
`ρ` to `σ` and monotone transposition tuples `f : Fin r → {τ // τ ∈ transpositionSet d}`
multiplying from `ρ` to `σ`. -/
def monotoneCayleyWalkEquivTuple {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    {w : (transpositionCayleyGraph d).Walk ρ σ // w.length = r ∧ IsMonotoneCayleyWalk w} ≃
      {f : Fin r → {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} //
        Monotone (fun s : Fin r ↦ stanleyBianeLabel (f s).1) ∧
          ρ * (List.ofFn fun s : Fin r ↦ (f s).1).prod = σ} :=
  (monotoneCayleyWalkEquivSwapSteps r ρ σ).trans (monotoneSwapStepsEquivTuple r ρ σ)

/-- Last-step decomposition equivalence splitting an `(r + 1)`-step monotone transposition step
list from `1` to `σ` into its last transposition `τ` and its `r`-step prefix to `σ * τ`. -/
def monotoneSwapStepsSuccEquiv {d : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin d)) :
    {L : List (Equiv.Perm (Fin d)) //
        L.length = r + 1 ∧ IsMonotoneSwapSteps L ∧ L.prod = σ} ≃
      Σ τ : {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d},
        {L : List (Equiv.Perm (Fin d)) //
          L.length = r ∧ IsMonotoneSwapSteps L ∧
            (∀ g ∈ L, stanleyBianeLabel g ≤ stanleyBianeLabel τ.1) ∧ L.prod = σ * τ.1} where
  toFun L :=
    have hne : L.1 ≠ [] := fun h ↦ by have hl := L.2.1; simp [h] at hl
    let τ : Equiv.Perm (Fin d) := L.1.getLast hne
    let init : List (Equiv.Perm (Fin d)) := L.1.dropLast
    have hconcat : init ++ [τ] = L.1 := List.dropLast_append_getLast hne
    have hmono := isMonotoneSwapSteps_concat.mp (hconcat.symm ▸ L.2.2.1)
    have hprod : init.prod = σ * τ := by
      have hp : init.prod * τ = σ := by
        simpa [List.prod_append] using (congrArg List.prod hconcat).trans L.2.2.2
      rw [← hp, mul_assoc, mul_self_of_isSwap hmono.2.1, mul_one]
    ⟨⟨τ, mem_transpositionSet_iff.mpr hmono.2.1⟩,
      ⟨init, by simp [init, L.2.1], hmono.1, hmono.2.2, hprod⟩⟩
  invFun p :=
    ⟨p.2.1 ++ [p.1.1], by simp [p.2.2.1],
      isMonotoneSwapSteps_concat.mpr
        ⟨p.2.2.2.1, mem_transpositionSet_iff.mp p.1.2, p.2.2.2.2.1⟩,
      by rw [List.prod_append, List.prod_singleton, p.2.2.2.2.2, mul_assoc,
          mul_self_of_isSwap (mem_transpositionSet_iff.mp p.1.2), mul_one]⟩
  left_inv L :=
    Subtype.ext (List.dropLast_append_getLast (fun h ↦ by have hl := L.2.1; simp [h] at hl))
  right_inv p := by rcases p with ⟨τ, ⟨init, _, _, _, _⟩⟩; ext <;> simp

/-- Number $m^r(\rho, \sigma) \in \mathbb{N}$ of $r$-step monotone walks on
`transpositionCayleyGraph d` from `ρ` to `σ`. -/
def monotoneWalkCount {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) : ℕ :=
  (((transpositionCayleyGraph d).finsetWalkLength r ρ σ).filter IsMonotoneCayleyWalk).card

/-- Explicit filtered-walk-finset formula for `Equiv.Perm.monotoneWalkCount`. -/
theorem monotoneWalkCount_def {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r ρ σ =
      (((transpositionCayleyGraph d).finsetWalkLength r ρ σ).filter IsMonotoneCayleyWalk).card :=
  (rfl)

/-- Computable `Fintype` instance on length-`r` monotone walks in `transpositionCayleyGraph d`. -/
instance instFintypeMonotoneCayleyWalk {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    Fintype {w : (transpositionCayleyGraph d).Walk ρ σ //
      w.length = r ∧ IsMonotoneCayleyWalk w} :=
  Fintype.ofFinset (p := ({w | w.length = r ∧ IsMonotoneCayleyWalk w} : _root_.Set _))
    (((transpositionCayleyGraph d).finsetWalkLength r ρ σ).filter IsMonotoneCayleyWalk)
    fun w ↦ by rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff]; rfl

/-- Walk-subtype cardinality characterization of `Equiv.Perm.monotoneWalkCount`. -/
theorem monotoneWalkCount_eq_card_walk {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r ρ σ = Fintype.card
      {w : (transpositionCayleyGraph d).Walk ρ σ // w.length = r ∧ IsMonotoneCayleyWalk w} := by
  let s := ((transpositionCayleyGraph d).finsetWalkLength r ρ σ).filter IsMonotoneCayleyWalk
  let p : _root_.Set ((transpositionCayleyGraph d).Walk ρ σ) :=
    {w | w.length = r ∧ IsMonotoneCayleyWalk w}
  have hp : ∀ w, w ∈ s ↔ w ∈ p := fun w ↦ by
    rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff]; rfl
  exact (Fintype.card_ofFinset s hp).symm.trans
    (@Fintype.card_congr _ _ (Fintype.ofFinset s hp) (instFintypeMonotoneCayleyWalk r ρ σ)
      (Equiv.refl _))

/-- Tuple-subtype cardinality characterization of `Equiv.Perm.monotoneWalkCount`. -/
theorem monotoneWalkCount_eq_card_tuple {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r ρ σ = Fintype.card
      {f : Fin r → {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} //
        Monotone (fun s ↦ stanleyBianeLabel (f s).1) ∧
          ρ * (List.ofFn fun s ↦ (f s).1).prod = σ} := by
  rw [monotoneWalkCount_eq_card_walk]; exact Fintype.card_congr (monotoneCayleyWalkEquivTuple r ρ σ)

/-- Step-list `Nat.card` characterization of `Equiv.Perm.monotoneWalkCount`. -/
theorem monotoneWalkCount_eq_natCard_swapSteps {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r ρ σ = Nat.card {L : List (Equiv.Perm (Fin d)) //
      L.length = r ∧ IsMonotoneSwapSteps L ∧ ρ * L.prod = σ} := by
  rw [monotoneWalkCount_eq_card_walk, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (monotoneCayleyWalkEquivSwapSteps r ρ σ)

/-- Identity-based step-list `Nat.card` characterization of `Equiv.Perm.monotoneWalkCount`. -/
theorem monotoneWalkCount_one_eq_natCard_swapSteps {d : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r 1 σ = Nat.card {L : List (Equiv.Perm (Fin d)) //
      L.length = r ∧ IsMonotoneSwapSteps L ∧ L.prod = σ} := by
  rw [monotoneWalkCount_eq_natCard_swapSteps]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun L ↦ by simp)

@[simp, grind =]
theorem monotoneWalkCount_zero {d : ℕ} (ρ σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount 0 ρ σ = if ρ = σ then 1 else 0 := by
  rw [monotoneWalkCount_eq_card_tuple]
  split_ifs with h
  · subst h
    have : Unique {f : Fin 0 → {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} //
        Monotone (fun s ↦ stanleyBianeLabel (f s).1) ∧
          ρ * (List.ofFn fun s ↦ (f s).1).prod = ρ} :=
      { default := ⟨Fin.elim0, fun a ↦ a.elim0, by simp⟩
        uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun s ↦ s.elim0) }
    exact Fintype.card_unique
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, _, hprod⟩ ↦ h (by simpa using hprod)⟩

/-- Left-translation invariance $m^r(\pi\rho, \pi\sigma) = m^r(\rho, \sigma)$. -/
@[simp, grind =]
theorem monotoneWalkCount_mul_left {d : ℕ} (r : ℕ) (π ρ σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r (π * ρ) (π * σ) = monotoneWalkCount r ρ σ := by
  simp only [monotoneWalkCount_eq_card_tuple]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by rw [mul_assoc, mul_right_inj])

/-- Reduction to walks starting at the identity: $m^r(\rho, \sigma) = m^r(1, \rho^{-1}\sigma)$. -/
theorem monotoneWalkCount_eq_one_mul_inv {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r ρ σ = monotoneWalkCount r 1 (ρ⁻¹ * σ) := by
  simpa using (monotoneWalkCount_mul_left r ρ⁻¹ ρ σ).symm

/-- Formal monotone-walk generating power series $M(\sigma; x) \in R[[x]]$. -/
def monotoneWalkPowerSeries (R : Type*) [Semiring R] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) : PowerSeries R :=
  PowerSeries.mk fun r ↦ (monotoneWalkCount r 1 σ : R)

/-- Explicit `PowerSeries.mk` formula for `Equiv.Perm.monotoneWalkPowerSeries`. -/
theorem monotoneWalkPowerSeries_def (R : Type*) [Semiring R] {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    monotoneWalkPowerSeries R σ = PowerSeries.mk fun r ↦ (monotoneWalkCount r 1 σ : R) := (rfl)

@[simp, grind =]
theorem coeff_monotoneWalkPowerSeries (R : Type*) [Semiring R] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (r : ℕ) :
    PowerSeries.coeff r (monotoneWalkPowerSeries R σ) = (monotoneWalkCount r 1 σ : R) := by
  simp [monotoneWalkPowerSeries_def]

/-- Real monotone-walk generating series $M(\sigma; x) = \sum_{r=0}^\infty m^r(1, \sigma)\, x^r$. -/
noncomputable def monotoneWalkSeries {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : ℝ) : ℝ :=
  ∑' r : ℕ, (monotoneWalkCount r 1 σ : ℝ) * x ^ r

/-- Explicit `tsum` formula for `Equiv.Perm.monotoneWalkSeries`. -/
theorem monotoneWalkSeries_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : ℝ) :
    monotoneWalkSeries σ x = ∑' r : ℕ, (monotoneWalkCount r 1 σ : ℝ) * x ^ r := (rfl)

/-! ### Right-multiplication cut--join orbit alternation and contiguous increasing cycles -/

private lemma sameCycle_or_of_mul_swap {α : Type*} [DecidableEq α] {σ : Equiv.Perm α}
    {a b x y : α} (h : (σ * Equiv.swap a b).SameCycle x y) :
    σ.SameCycle x y ∨
      ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧ (σ.SameCycle y a ∨ σ.SameCycle y b)) := by
  rw [Equiv.mul_swap_eq_swap_mul] at h
  simpa only [Equiv.Perm.sameCycle_apply_right] using h.sameCycle_or_of_swap_mul

/-- Right-multiplying `σ` by `Equiv.swap a b` preserves `SameCycle x y` at every point `x` outside
the `σ`-orbits of `a` and `b`. -/
theorem sameCycle_mul_swap_iff_of_not_sameCycle_off {α : Type*} [DecidableEq α]
    {σ : Equiv.Perm α} {a b x y : α} (hxa : ¬ σ.SameCycle x a) (hxb : ¬ σ.SameCycle x b) :
    (σ * Equiv.swap a b).SameCycle x y ↔ σ.SameCycle x y := by
  refine ⟨fun h ↦ (sameCycle_or_of_mul_swap h).resolve_right fun hc ↦ hc.1.elim hxa hxb,
    fun h ↦ ?_⟩
  have hxa' : ¬ (σ * Equiv.swap a b).SameCycle x a :=
    fun hc ↦ (sameCycle_or_of_mul_swap hc).elim hxa fun h' ↦ h'.1.elim hxa hxb
  have hxb' : ¬ (σ * Equiv.swap a b).SameCycle x b :=
    fun hc ↦ (sameCycle_or_of_mul_swap hc).elim hxb fun h' ↦ h'.1.elim hxa hxb
  have hback : ((σ * Equiv.swap a b) * Equiv.swap a b).SameCycle x y := by
    rwa [mul_assoc, Equiv.swap_mul_self, mul_one]
  exact (sameCycle_or_of_mul_swap hback).resolve_right fun hc ↦ hc.1.elim hxa' hxb'

/-- **Cycle join (merged endpoints):** if `a` and `b` lie in distinct `σ`-cycles on a finite type,
then `a` and `b` lie in the same cycle of `σ * Equiv.swap a b`. -/
theorem sameCycle_mul_swap_self_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (h : ¬ σ.SameCycle a b) :
    (σ * Equiv.swap a b).SameCycle a b := by
  have h' : ¬ σ.SameCycle (σ a) (σ b) := by
    rwa [Equiv.Perm.sameCycle_apply_left, Equiv.Perm.sameCycle_apply_right]
  have hmerge := TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
    (σ.injective.mem_periodicPts (σ b)) h'
  rw [← Equiv.Perm.sameCycle_apply_left (f := σ * Equiv.swap a b),
    ← Equiv.Perm.sameCycle_apply_right (f := σ * Equiv.swap a b)]
  simpa [Equiv.mul_swap_eq_swap_mul] using hmerge.symm

/-- **Cycle join (complete orbit characterization):** if `a` and `b` lie in distinct `σ`-cycles on
a finite type, two points `x` and `y` share a cycle of `σ * Equiv.swap a b` if and only if they
already shared a cycle of `σ` or both lie in $O_a \cup O_b$. -/
theorem sameCycle_mul_swap_iff_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b x y : α} (h : ¬ σ.SameCycle a b) :
    (σ * Equiv.swap a b).SameCycle x y ↔
      σ.SameCycle x y ∨
        ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧ (σ.SameCycle y a ∨ σ.SameCycle y b)) := by
  refine ⟨sameCycle_or_of_mul_swap, ?_⟩
  have hab := sameCycle_mul_swap_self_of_not_sameCycle h
  have hab' : (Equiv.swap (σ a) (σ b) * σ).SameCycle (σ a) (σ b) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (σ.injective.mem_periodicPts (σ b))
      (by rwa [Equiv.Perm.sameCycle_apply_left, Equiv.Perm.sameCycle_apply_right])
  have hlift {u v : α} (huv : σ.SameCycle u v) : (σ * Equiv.swap a b).SameCycle u v := by
    rw [Equiv.mul_swap_eq_swap_mul]; exact hab'.swap_mul_of_sameCycle huv
  rintro (hxy | ⟨hx, hy⟩)
  · exact hlift hxy
  · exact (hx.elim hlift fun hxb ↦ (hlift hxb).trans hab.symm).trans
      (hy.elim hlift fun hyb ↦ (hlift hyb).trans hab.symm).symm

/-- **Cycle cut (split endpoints):** if `a ≠ b` lie in the same cycle of `σ`, then `a` and `b` lie
in distinct cycles of `σ * Equiv.swap a b`. -/
theorem not_sameCycle_mul_swap_of_ne_of_sameCycle {α : Type*} [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (hab : a ≠ b) (h : σ.SameCycle a b) :
    ¬ (σ * Equiv.swap a b).SameCycle a b := by
  intro hcon
  rw [← Equiv.Perm.sameCycle_apply_left (f := σ * Equiv.swap a b),
    ← Equiv.Perm.sameCycle_apply_right (f := σ * Equiv.swap a b)] at hcon
  exact TauCeti.not_sameCycle_swap_mul_of_ne_of_sameCycle (σ.injective.ne hab)
    (by rwa [Equiv.Perm.sameCycle_apply_left, Equiv.Perm.sameCycle_apply_right])
    (by simpa [Equiv.mul_swap_eq_swap_mul] using hcon.symm)

private def contiguousCycleNext {d : ℕ} (a len : ℕ) (h : a + len ≤ d) (x : Fin d) : Fin d :=
  if hx : a ≤ x.val ∧ x.val < a + len then
    if hx2 : x.val + 1 < a + len then ⟨x.val + 1, by omega⟩ else ⟨a, by omega⟩
  else x

private def contiguousCyclePrev {d : ℕ} (a len : ℕ) (h : a + len ≤ d) (x : Fin d) : Fin d :=
  if hx : a ≤ x.val ∧ x.val < a + len then
    if hx2 : a < x.val then ⟨x.val - 1, by omega⟩ else ⟨a + len - 1, by omega⟩
  else x

private lemma val_contiguousCycleNext {d : ℕ} (a len : ℕ) (h : a + len ≤ d) (x : Fin d) :
    (contiguousCycleNext a len h x).val = if a ≤ x.val ∧ x.val < a + len then
      if x.val + 1 < a + len then x.val + 1 else a else x.val := by
  unfold contiguousCycleNext; split_ifs <;> rfl

private lemma val_contiguousCyclePrev {d : ℕ} (a len : ℕ) (h : a + len ≤ d) (x : Fin d) :
    (contiguousCyclePrev a len h x).val = if a ≤ x.val ∧ x.val < a + len then
      if a < x.val then x.val - 1 else a + len - 1 else x.val := by
  unfold contiguousCyclePrev; split_ifs <;> rfl

/-- Contiguous increasing cycle $(a \; a + 1 \; \dots \; a + \mathrm{len} - 1)$ on `Fin d`
(for `a + len ≤ d`), equal to `1` when `len ≤ 1`. -/
def contiguousCycle' {d : ℕ} (a len : ℕ) (h : a + len ≤ d) : Equiv.Perm (Fin d) where
  toFun := contiguousCycleNext a len h
  invFun := contiguousCyclePrev a len h
  left_inv x := by ext; rw [val_contiguousCyclePrev, val_contiguousCycleNext]; split_ifs <;> omega
  right_inv x := by ext; rw [val_contiguousCycleNext, val_contiguousCyclePrev]; split_ifs <;> omega

/-- Explicit value formula for `Equiv.Perm.contiguousCycle'`. -/
private theorem contiguousCycle_def {d : ℕ} (a len : ℕ) (h : a + len ≤ d) (x : Fin d) :
    contiguousCycle' a len h x = if hx : a ≤ x.val ∧ x.val < a + len then
      if hx2 : x.val + 1 < a + len then ⟨x.val + 1, by omega⟩ else ⟨a, by omega⟩ else x := (rfl)

/-- Natural-number coordinate formula for `(contiguousCycle' a len h x).val`. -/
theorem val_contiguousCycle {d : ℕ} (a len : ℕ) (h : a + len ≤ d) (x : Fin d) :
    (contiguousCycle' a len h x).val = if a ≤ x.val ∧ x.val < a + len then
      if x.val + 1 < a + len then x.val + 1 else a else x.val := val_contiguousCycleNext a len h x

@[simp, grind =]
theorem contiguousCycle_zero {d : ℕ} (a : ℕ) (h : a + 0 ≤ d) : contiguousCycle' a 0 h = 1 := by
  ext x; rw [val_contiguousCycle]; simp only [coe_one, id_eq]; split_ifs <;> omega

@[simp, grind =]
theorem contiguousCycle_one {d : ℕ} (a : ℕ) (h : a + 1 ≤ d) : contiguousCycle' a 1 h = 1 := by
  ext x; rw [val_contiguousCycle]; simp only [coe_one, id_eq]; split_ifs <;> omega

@[simp, grind =]
theorem contiguousCycle_zero_self (d : ℕ) : contiguousCycle' 0 d (by omega) = finRotate d := by
  rcases d with _ | n
  · exact Subsingleton.elim _ _
  · ext ⟨x, hx⟩; by_cases hlt : x < n
    · rw [finRotate_of_lt hlt, val_contiguousCycle]; dsimp only; split_ifs <;> omega
    · obtain rfl : x = n := by omega
      rw [finRotate_last', val_contiguousCycle]; dsimp only; split_ifs <;> omega

theorem contiguousCycle_apply_of_notMem {d : ℕ} {a len : ℕ} (h : a + len ≤ d) {x : Fin d}
    (hx : ¬ (a ≤ x.val ∧ x.val < a + len)) : contiguousCycle' a len h x = x := by
  ext; rw [val_contiguousCycle, ite_eq_right_iff]; exact fun hmem ↦ absurd hmem hx

theorem contiguousCycle_apply_of_lt_end {d : ℕ} {a len : ℕ} (h : a + len ≤ d) {x : Fin d}
    (hx₁ : a ≤ x.val) (hx₂ : x.val + 1 < a + len) :
    (contiguousCycle' a len h x).val = x.val + 1 := by rw [val_contiguousCycle]; split_ifs <;> omega

theorem contiguousCycle_apply_end {d : ℕ} {a len : ℕ} (h : a + len ≤ d) (hlen : 1 ≤ len)
    {x : Fin d} (hx : x.val = a + len - 1) :
    (contiguousCycle' a len h x).val = a := by rw [val_contiguousCycle]; split_ifs <;> omega

/-- Disjoint intervals yield disjoint `Equiv.Perm.contiguousCycle'` permutations. -/
theorem disjoint_contiguousCycle {d : ℕ} {a₁ len₁ a₂ len₂ : ℕ}
    (h₁ : a₁ + len₁ ≤ d) (h₂ : a₂ + len₂ ≤ d) (hdisj : a₁ + len₁ ≤ a₂ ∨ a₂ + len₂ ≤ a₁) :
    Equiv.Perm.Disjoint (contiguousCycle' a₁ len₁ h₁) (contiguousCycle' a₂ len₂ h₂) := fun x ↦
  if hx₁ : a₁ ≤ x.val ∧ x.val < a₁ + len₁ then
    Or.inr (contiguousCycle_apply_of_notMem h₂ (by omega))
  else Or.inl (contiguousCycle_apply_of_notMem h₁ hx₁)

/-- Disjoint `Equiv.Perm.contiguousCycle'` permutations commute. -/
theorem commute_contiguousCycle {d : ℕ} {a₁ len₁ a₂ len₂ : ℕ}
    (h₁ : a₁ + len₁ ≤ d) (h₂ : a₂ + len₂ ≤ d) (hdisj : a₁ + len₁ ≤ a₂ ∨ a₂ + len₂ ≤ a₁) :
    Commute (contiguousCycle' a₁ len₁ h₁) (contiguousCycle' a₂ len₂ h₂) :=
  (disjoint_contiguousCycle h₁ h₂ hdisj).commute

/-- **Canonical $(n + 1)$-cycle cut factorization:** right-multiplying `finRotate (n + 1)` by
`(m n)` (`0 ≤ m < n`) splits it into `(0 ... m)` times `(m + 1 ... n)`. -/
theorem finRotate_mul_swap_last {n m : ℕ} (hm : m < n) :
    finRotate (n + 1) * Equiv.swap (⟨m, by omega⟩ : Fin (n + 1)) ⟨n, by omega⟩ =
      contiguousCycle' 0 (m + 1) (by omega) * contiguousCycle' (m + 1) (n - m) (by omega) := by
  ext x; rw [← contiguousCycle_zero_self (n + 1)]
  simp only [Equiv.Perm.mul_apply, val_contiguousCycle, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> (try dsimp only at *) <;> omega

/-- Orbit count of a nonempty contiguous increasing cycle `contiguousCycle' a len h` (`1 ≤ len`)
on `Fin d`: its single `len`-cycle plus `d - len` fixed points give `d + 1 - len` orbits. -/
theorem orbitCount_contiguousCycle {d : ℕ} {a len : ℕ} (h : a + len ≤ d) (hlen : 1 ≤ len) :
    TauCeti.orbitCount (contiguousCycle' a len h) = d + 1 - len := by
  obtain ⟨m, rfl⟩ : ∃ m, len = m + 1 := ⟨len - 1, by omega⟩
  induction m with
  | zero => rw [contiguousCycle_one, TauCeti.orbitCount_one, Nat.card_fin]; omega
  | succ m ih =>
    have hstep : contiguousCycle' a (m + 2) h =
        contiguousCycle' a (m + 1) (by omega) *
          Equiv.swap (⟨a + m, by omega⟩ : Fin d) ⟨a + m + 1, by omega⟩ := by
      ext x
      simp only [Equiv.Perm.mul_apply, val_contiguousCycle, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> (try dsimp only at *) <;> omega
    have hfix : contiguousCycle' a (m + 1) (by omega) (⟨a + m + 1, by omega⟩ : Fin d) =
        ⟨a + m + 1, by omega⟩ := contiguousCycle_apply_of_notMem (by omega) (by dsimp; omega)
    have hne : (⟨a + m, by omega⟩ : Fin d) ≠ ⟨a + m + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have horb := TauCeti.orbitCount_mul_swap_add_one hfix hne
    have hih := ih (by omega) (by omega)
    rw [hstep]; omega

/-! ### Regularity, cycle-count grading, and geodesic distance on $\Gamma_d$ -/

/-- Left-multiplication bijection `{τ : Perm (Fin d) // τ ∈ transpositionSet d} ≃ neighborSet ρ`
at a vertex `ρ` of `transpositionCayleyGraph d`. -/
def transpositionCayleyNeighborEquiv {d : ℕ} (ρ : Equiv.Perm (Fin d)) :
    {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} ≃
      (transpositionCayleyGraph d).neighborSet ρ where
  toFun τ := ⟨ρ * τ.1, by simp [SimpleGraph.mem_neighborSet, mem_transpositionSet_iff.mp τ.2]⟩
  invFun σ := ⟨ρ⁻¹ * σ.1, mem_transpositionSet_iff.mpr (transpositionCayleyGraph_adj.mp σ.2)⟩
  left_inv τ := Subtype.ext (inv_mul_cancel_left ρ τ.1)
  right_inv σ := Subtype.ext (mul_inv_cancel_left ρ σ.1)

@[simp, grind =]
theorem transpositionCayleyGraph_degree {d : ℕ} (ρ : Equiv.Perm (Fin d)) :
    (transpositionCayleyGraph d).degree ρ = d.choose 2 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr (transpositionCayleyNeighborEquiv ρ), card_transpositionSet_subtype]

/-- **Regularity of $\Gamma_d$:** `transpositionCayleyGraph d` is regular of degree `d.choose 2`. -/
theorem transpositionCayleyGraph_isRegularOfDegree (d : ℕ) :
    (transpositionCayleyGraph d).IsRegularOfDegree (d.choose 2) := transpositionCayleyGraph_degree

/-- **Connectedness of $\Gamma_d$:** `transpositionCayleyGraph d` is connected for all `d : ℕ`. -/
theorem transpositionCayleyGraph_connected (d : ℕ) :
    (transpositionCayleyGraph d).Connected where
  preconnected ρ σ := by
    obtain ⟨L, hL, hprod, -⟩ :=
      (ρ⁻¹ * σ).exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card
    exact ⟨(cayleyWalkStepsEquiv ρ σ).symm ⟨L, hL, by rw [hprod, mul_inv_cancel_left]⟩⟩

/-- Level zero $L_0$ consists solely of the identity permutation `1`. -/
@[simp]
theorem cycleLevel_zero (d : ℕ) : cycleLevel d 0 = {1} := by
  ext σ; simp only [mem_cycleLevel_iff, zero_add, _root_.Set.mem_singleton_iff]
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by simp [h]⟩
  have hlt := TauCeti.orbitCount_lt_card_of_ne_one hne; rw [Nat.card_fin] at hlt; omega

/-- Every cycle-count level $L_k$ (`k < d`) is nonempty, witnessed by `contiguousCycle' 0 (k+1)`. -/
theorem cycleLevel_nonempty {d k : ℕ} (hk : k < d) : (cycleLevel d k).Nonempty :=
  ⟨contiguousCycle' 0 (k + 1) (by omega), by
    rw [mem_cycleLevel_iff, orbitCount_contiguousCycle (by omega) (by omega)]; omega⟩

/-- The cycle-count levels `cycleLevel d k` ($k \in \mathbb{N}$) are pairwise disjoint. -/
theorem pairwiseDisjoint_cycleLevel (d : ℕ) :
    (_root_.Set.univ : Set ℕ).PairwiseDisjoint (cycleLevel d) := fun _ _ _ _ hk ↦
  _root_.Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hk <| by rw [mem_cycleLevel_iff] at h₁ h₂; omega

/-- For `1 ≤ d`, the nonempty levels $L_0, \dots, L_{d-1}$ partition $S_d$. -/
theorem biUnion_cycleLevel_eq_univ {d : ℕ} (hd : 1 ≤ d) :
    (⋃ k < d, cycleLevel d k) = _root_.Set.univ := by
  ext σ; simp only [_root_.Set.mem_iUnion, mem_cycleLevel_iff, _root_.Set.mem_univ, iff_true]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpos : 0 < TauCeti.orbitCount σ := σ.orbitCount_pos
  have hle : TauCeti.orbitCount σ ≤ d := by simpa [Nat.card_fin] using σ.orbitCount_le_card
  exact ⟨d - TauCeti.orbitCount σ, by omega, by omega⟩

/-- Every edge of `transpositionCayleyGraph d` changes `TauCeti.orbitCount` by $\pm 1$. -/
theorem orbitCount_eq_of_transpositionCayleyGraph_adj {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (hadj : (transpositionCayleyGraph d).Adj ρ σ) :
    TauCeti.orbitCount σ + 1 = TauCeti.orbitCount ρ ∨
      TauCeti.orbitCount ρ + 1 = TauCeti.orbitCount σ := by
  obtain ⟨a, b, hab, hswap⟩ := transpositionCayleyGraph_adj.mp hadj
  rw [show σ = ρ * Equiv.swap a b by rw [← hswap, mul_inv_cancel_left]]
  exact if hsc : ρ.SameCycle a b then
    Or.inr (TauCeti.orbitCount_mul_swap_of_sameCycle hab hsc).symm
  else Or.inl (TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle hsc)

/-- **Bipartite level grading of $\Gamma_d$:** every edge out of $L_k$ lands in $L_{k-1}$
(when $k \ge 1$) or in $L_{k+1}$; in particular, $\Gamma_d$ has no edges internal to $L_k$. -/
theorem mem_cycleLevel_of_transpositionCayleyGraph_adj {d k : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (hadj : (transpositionCayleyGraph d).Adj ρ σ) (hρ : ρ ∈ cycleLevel d k) :
    (0 < k ∧ σ ∈ cycleLevel d (k - 1)) ∨ σ ∈ cycleLevel d (k + 1) := by
  rw [mem_cycleLevel_iff] at hρ
  rcases orbitCount_eq_of_transpositionCayleyGraph_adj hadj with hjoin | hsplit
  · right; rw [mem_cycleLevel_iff]; omega
  · have hle : TauCeti.orbitCount σ ≤ d := by simpa [Nat.card_fin] using σ.orbitCount_le_card
    left; refine ⟨by omega, ?_⟩; rw [mem_cycleLevel_iff]; omega

/-- **Exact geodesic distance:** `dist ρ σ = d - orbitCount (ρ⁻¹ * σ)` on $\Gamma_d$. -/
@[simp, grind =]
theorem transpositionCayleyGraph_dist {d : ℕ} (ρ σ : Equiv.Perm (Fin d)) :
    (transpositionCayleyGraph d).dist ρ σ = d - TauCeti.orbitCount (ρ⁻¹ * σ) := by
  apply le_antisymm
  · obtain ⟨L, hL, hprod, hlen⟩ :=
      (ρ⁻¹ * σ).exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card
    let w := (cayleyWalkStepsEquiv ρ σ).symm ⟨L, hL, by rw [hprod, mul_inv_cancel_left]⟩
    have hwlen : w.length = d - TauCeti.orbitCount (ρ⁻¹ * σ) := by
      rw [length_cayleyWalkStepsEquiv_symm]; dsimp only; rw [Nat.card_fin] at hlen; omega
    exact hwlen ▸ SimpleGraph.dist_le w
  · obtain ⟨w, hw⟩ := (transpositionCayleyGraph_connected d).exists_walk_length_eq_dist ρ σ
    have hprod : (cayleyWalkSteps w).prod = ρ⁻¹ * σ :=
      eq_inv_mul_of_mul_eq (mul_prod_cayleyWalkSteps w)
    have hbound := TauCeti.card_le_orbitCount_add_length (isSwap_mem_cayleyWalkSteps w)
    rw [Nat.card_fin, hprod, length_cayleyWalkSteps, hw] at hbound; omega

/-- Additive form of geodesic distance on $\Gamma_d$: `dist ρ σ + orbitCount (ρ⁻¹ * σ) = d`. -/
theorem transpositionCayleyGraph_dist_add_orbitCount {d : ℕ} (ρ σ : Equiv.Perm (Fin d)) :
    (transpositionCayleyGraph d).dist ρ σ + TauCeti.orbitCount (ρ⁻¹ * σ) = d := by
  have hle : TauCeti.orbitCount (ρ⁻¹ * σ) ≤ d := by
    simpa [Nat.card_fin] using (ρ⁻¹ * σ).orbitCount_le_card
  rw [transpositionCayleyGraph_dist]; omega

/-- Partition-parts form of geodesic distance: `dist ρ σ = d - (ρ⁻¹ * σ).partition.parts.card`. -/
theorem transpositionCayleyGraph_dist_eq_sub_card_parts {d : ℕ} (ρ σ : Equiv.Perm (Fin d)) :
    (transpositionCayleyGraph d).dist ρ σ = d - (ρ⁻¹ * σ).partition.parts.card := by
  rw [transpositionCayleyGraph_dist, Equiv.Perm.orbitCount_eq_card_parts_partition]

end Equiv.Perm
