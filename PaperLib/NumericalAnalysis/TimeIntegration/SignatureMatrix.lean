module

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signature Matrices, Transversals, and Offset Duality for DAEs

Combinatorial theory of signature matrices `S : Matrix ι ι (WithBot ℤ)` for square
differential-algebraic equation (DAE) systems following Pryce's structural analysis (`Σ`-method).
Entries lie in `WithBot ℤ`, where `⊥` represents `-∞` (structural absence of a variable from an
equation) and finite entries represent highest derivative orders.

## Main declarations

- Signature matrices & transversals: `NumericalAnalysis.IsNonnegSignature`,
  `NumericalAnalysis.transversalVal`, `NumericalAnalysis.IsFiniteTransversal`,
  `NumericalAnalysis.sigVal`, `NumericalAnalysis.IsHighestValTransversal`,
  `NumericalAnalysis.isFiniteTransversal_iff_transversalVal_ne_bot`,
  `NumericalAnalysis.sigVal_ne_bot_iff_exists_isFiniteTransversal`,
  `NumericalAnalysis.exists_isHighestValTransversal_of_sigVal_ne_bot`.
- Offset vectors & structural index: `NumericalAnalysis.IsFeasibleOffsets`,
  `NumericalAnalysis.IsNormalizedOffsets`, `NumericalAnalysis.normalizeOffsets`,
  `NumericalAnalysis.structuralIndex`, `NumericalAnalysis.IsTightOffsets`.
- Weak duality, complementary slackness & HVT criteria:
  `NumericalAnalysis.transversalVal_le_offsets`, `NumericalAnalysis.sigVal_le_offsets`,
  `NumericalAnalysis.transversalVal_eq_offsets_iff`,
  `NumericalAnalysis.isTightOffsets_and_isHighestValTransversal_iff`,
  `NumericalAnalysis.isHighestValTransversal_refl_of_diag_eq`,
  `NumericalAnalysis.isTightOffsets_of_diag_eq`,
  `NumericalAnalysis.sigVal_eq_sum_diag_of_lowerTriangular`,
  `NumericalAnalysis.sigVal_eq_sum_diag_of_upperTriangular`.
- Lattice closure, canonical offsets & row-differentiation signature shifts:
  `NumericalAnalysis.IsFeasibleOffsets.inf`, `NumericalAnalysis.IsFeasibleOffsets.sup`,
  `NumericalAnalysis.IsTightOffsets.inf`, `NumericalAnalysis.IsTightOffsets.sup`,
  `NumericalAnalysis.IsCanonicalOffsets`, `NumericalAnalysis.IsCanonicalOffsets.eq`,
  `NumericalAnalysis.IsCanonicalOffsets.isNormalizedOffsets`,
  `NumericalAnalysis.exists_isCanonicalOffsets_of_exists_isTightOffsets`,
  `NumericalAnalysis.diffRowSig`, `NumericalAnalysis.diffMultiSig`,
  `NumericalAnalysis.sigVal_diffRowSig`, `NumericalAnalysis.sigVal_diffMultiSig`.
- Concrete `Fin 2` witnesses: `NumericalAnalysis.daeIndexOneSig`,
  `NumericalAnalysis.isCanonicalOffsets_daeIndexOneSig`, `NumericalAnalysis.daeIndexTwoSig`,
  `NumericalAnalysis.isCanonicalOffsets_daeIndexTwoSig`,
  `NumericalAnalysis.exists_signatureMatrix_witnesses`.
-/

@[expose] public section

namespace NumericalAnalysis

/-! ### Entrywise signature predicates, feasible offsets, and multi-row shifts -/

section Entrywise

variable {ι : Type*}

/-- A signature matrix `S : Matrix ι ι (WithBot ℤ)` has nonnegative finite entries when every entry
is either `⊥` (`-∞`) or at least `0`. -/
def IsNonnegSignature (S : Matrix ι ι (WithBot ℤ)) : Prop := ∀ i j, S i j = ⊥ ∨ 0 ≤ S i j

theorem isNonnegSignature_def (S : Matrix ι ι (WithBot ℤ)) :
    IsNonnegSignature S = ∀ i j, S i j = ⊥ ∨ 0 ≤ S i j := rfl

@[simp, grind =] theorem isNonnegSignature_iff {S : Matrix ι ι (WithBot ℤ)} :
    IsNonnegSignature S ↔ ∀ i j, S i j = ⊥ ∨ 0 ≤ S i j := Iff.rfl

/-- Any finite entry of a nonnegative signature matrix is at least `0`. -/
theorem IsNonnegSignature.nonneg_of_ne_bot {S : Matrix ι ι (WithBot ℤ)}
    (hS : IsNonnegSignature S) {i j : ι} (hij : S i j ≠ ⊥) : 0 ≤ S i j :=
  (hS i j).resolve_left hij

/-- Any finite entry of a nonnegative signature matrix arises by coercing a natural number. -/
theorem IsNonnegSignature.exists_nat_of_ne_bot {S : Matrix ι ι (WithBot ℤ)}
    (hS : IsNonnegSignature S) {i j : ι} (hij : S i j ≠ ⊥) :
    ∃ d : ℕ, S i j = ((d : ℤ) : WithBot ℤ) := by
  have hnn : 0 ≤ S i j := hS.nonneg_of_ne_bot hij
  rcases WithBot.ne_bot_iff_exists.mp hij with ⟨z, hz⟩
  rw [← hz] at hnn ⊢
  exact ⟨z.toNat, by rw [Int.toNat_of_nonneg (WithBot.coe_le_coe.mp hnn)]⟩

/-- `σ : Equiv.Perm ι` is a finite transversal of `S` if `S i (σ i) ≠ ⊥` for all `i`. -/
def IsFiniteTransversal (S : Matrix ι ι (WithBot ℤ)) (σ : Equiv.Perm ι) : Prop :=
  ∀ i, S i (σ i) ≠ ⊥

theorem isFiniteTransversal_def (S : Matrix ι ι (WithBot ℤ)) (σ : Equiv.Perm ι) :
    IsFiniteTransversal S σ = ∀ i, S i (σ i) ≠ ⊥ := rfl

@[simp, grind =] theorem isFiniteTransversal_iff {S : Matrix ι ι (WithBot ℤ)} {σ : Equiv.Perm ι} :
    IsFiniteTransversal S σ ↔ ∀ i, S i (σ i) ≠ ⊥ := Iff.rfl

/-- Offset vectors `(c, d)` are feasible (dual-valid) for `S` if `0 ≤ c i` for every equation `i`
and `S i j ≤ d j - c i` for every pair `(i, j)`. -/
def IsFeasibleOffsets (S : Matrix ι ι (WithBot ℤ)) (c d : ι → ℤ) : Prop :=
  (∀ i, 0 ≤ c i) ∧ ∀ i j, S i j ≤ ((d j - c i : ℤ) : WithBot ℤ)

theorem isFeasibleOffsets_def (S : Matrix ι ι (WithBot ℤ)) (c d : ι → ℤ) :
    IsFeasibleOffsets S c d =
      ((∀ i, 0 ≤ c i) ∧ ∀ i j, S i j ≤ ((d j - c i : ℤ) : WithBot ℤ)) := rfl

@[simp, grind =] theorem isFeasibleOffsets_iff {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} :
    IsFeasibleOffsets S c d ↔
      (∀ i, 0 ≤ c i) ∧ ∀ i j, S i j ≤ ((d j - c i : ℤ) : WithBot ℤ) := Iff.rfl

theorem IsFeasibleOffsets.nonneg_c {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (h : IsFeasibleOffsets S c d) (i : ι) : 0 ≤ c i := h.1 i

theorem IsFeasibleOffsets.entry_le {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (h : IsFeasibleOffsets S c d) (i j : ι) : S i j ≤ ((d j - c i : ℤ) : WithBot ℤ) := h.2 i j

/-- If `(c, d)` is feasible for `S` and `0 ≤ S i j`, then `0 ≤ d j`. -/
theorem IsFeasibleOffsets.nonneg_d_of_nonneg_entry {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (h : IsFeasibleOffsets S c d) {i j : ι} (hij : 0 ≤ S i j) : 0 ≤ d j := by
  have hsub : 0 ≤ d j - c i := WithBot.coe_le_coe.mp (hij.trans (h.entry_le i j))
  have hci : 0 ≤ c i := h.nonneg_c i
  omega

/-- Shifting both `c` and `d` upward by a nonnegative integer `m` preserves feasibility. -/
theorem IsFeasibleOffsets.add_const {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (h : IsFeasibleOffsets S c d) {m : ℤ} (hm : 0 ≤ m) :
    IsFeasibleOffsets S (fun i ↦ c i + m) (fun j ↦ d j + m) := by
  refine ⟨fun i ↦ add_nonneg (h.1 i) hm, fun i j ↦ ?_⟩
  rw [show (d j + m) - (c i + m) = d j - c i by ring]
  exact h.2 i j

/-- Pointwise minimum `(c ⊓ c', d ⊓ d')` of two feasible offset pairs is feasible. -/
theorem IsFeasibleOffsets.inf {S : Matrix ι ι (WithBot ℤ)} {c d c' d' : ι → ℤ}
    (h : IsFeasibleOffsets S c d) (h' : IsFeasibleOffsets S c' d') :
    IsFeasibleOffsets S (c ⊓ c') (d ⊓ d') := by
  refine ⟨fun i ↦ le_inf (h.1 i) (h'.1 i), fun i j ↦ ?_⟩
  rcases le_total (d j) (d' j) with hdj | hdj
  · refine (h.2 i j).trans (WithBot.coe_le_coe.mpr ?_)
    change d j - c i ≤ min (d j) (d' j) - min (c i) (c' i); omega
  · refine (h'.2 i j).trans (WithBot.coe_le_coe.mpr ?_)
    change d' j - c' i ≤ min (d j) (d' j) - min (c i) (c' i); omega

/-- Pointwise maximum `(c ⊔ c', d ⊔ d')` of two feasible offset pairs is feasible. -/
theorem IsFeasibleOffsets.sup {S : Matrix ι ι (WithBot ℤ)} {c d c' d' : ι → ℤ}
    (h : IsFeasibleOffsets S c d) (h' : IsFeasibleOffsets S c' d') :
    IsFeasibleOffsets S (c ⊔ c') (d ⊔ d') := by
  refine ⟨fun i ↦ (h.1 i).trans (le_sup_left (a := c i)), fun i j ↦ ?_⟩
  rcases le_total (c' i) (c i) with hci | hci
  · refine (h.2 i j).trans (WithBot.coe_le_coe.mpr ?_)
    change d j - c i ≤ max (d j) (d' j) - max (c i) (c' i); omega
  · refine (h'.2 i j).trans (WithBot.coe_le_coe.mpr ?_)
    change d' j - c' i ≤ max (d j) (d' j) - max (c i) (c' i); omega

/-- Multi-row differentiated signature matrix adding `(k i : ℤ)` to row `i`. -/
def diffMultiSig (k : ι → ℕ) (S : Matrix ι ι (WithBot ℤ)) : Matrix ι ι (WithBot ℤ) :=
  Matrix.of fun i j ↦ S i j + ((k i : ℤ) : WithBot ℤ)

theorem diffMultiSig_def (k : ι → ℕ) (S : Matrix ι ι (WithBot ℤ)) :
    diffMultiSig k S = Matrix.of fun i j ↦ S i j + ((k i : ℤ) : WithBot ℤ) := rfl

@[simp, grind =] theorem diffMultiSig_apply (k : ι → ℕ) (S : Matrix ι ι (WithBot ℤ)) (i j : ι) :
    diffMultiSig k S i j = S i j + ((k i : ℤ) : WithBot ℤ) := rfl

@[simp] theorem diffMultiSig_zero (S : Matrix ι ι (WithBot ℤ)) : diffMultiSig 0 S = S := by
  ext i j; simp

/-- When `(k i : ℤ) ≤ c i` for all `i`, shifting equation offsets to `c - k` preserves feasibility
for `diffMultiSig k S`. -/
theorem IsFeasibleOffsets.diffMultiSig {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (hv : IsFeasibleOffsets S c d) {k : ι → ℕ} (hk : ∀ i, (k i : ℤ) ≤ c i) :
    IsFeasibleOffsets (NumericalAnalysis.diffMultiSig k S) (fun i ↦ c i - k i) d := by
  refine ⟨fun i ↦ sub_nonneg.mpr (hk i), fun i j ↦ ?_⟩
  have hsub : ((d j - (c i - k i) : ℤ) : WithBot ℤ) =
      ((d j - c i : ℤ) : WithBot ℤ) + ((k i : ℤ) : WithBot ℤ) := by
    rw [← WithBot.coe_add]; congr 1; ring
  rw [diffMultiSig_apply, hsub]
  exact add_le_add (hv.entry_le i j) le_rfl

/-- An equation-offset vector `c : ι → ℤ` is normalized if `0 ≤ c i` for all `i` and, whenever `ι`
is nonempty, `c i = 0` for at least one `i`. -/
def IsNormalizedOffsets (c : ι → ℤ) : Prop := (∀ i, 0 ≤ c i) ∧ (Nonempty ι → ∃ i, c i = 0)

theorem isNormalizedOffsets_def (c : ι → ℤ) :
    IsNormalizedOffsets c = ((∀ i, 0 ≤ c i) ∧ (Nonempty ι → ∃ i, c i = 0)) := rfl

@[grind =] theorem isNormalizedOffsets_iff {c : ι → ℤ} :
    IsNormalizedOffsets c ↔ (∀ i, 0 ≤ c i) ∧ (Nonempty ι → ∃ i, c i = 0) := Iff.rfl

@[simp] theorem isNormalizedOffsets_zero : IsNormalizedOffsets (0 : ι → ℤ) :=
  ⟨fun _ ↦ le_rfl, fun ⟨i⟩ ↦ ⟨i, rfl⟩⟩

end Entrywise

section DecidableRowShift

variable {ι : Type*} [DecidableEq ι]

/-- Signature matrix update under differentiating row `r`: adds `1` to row `r` (keeping `⊥ + 1 = ⊥`)
and leaves all other rows unchanged. -/
def diffRowSig (r : ι) (S : Matrix ι ι (WithBot ℤ)) : Matrix ι ι (WithBot ℤ) :=
  Matrix.of fun i j ↦ if i = r then S i j + 1 else S i j

theorem diffRowSig_def (r : ι) (S : Matrix ι ι (WithBot ℤ)) :
    diffRowSig r S = Matrix.of fun i j ↦ if i = r then S i j + 1 else S i j := rfl

@[simp, grind =] theorem diffRowSig_apply (r : ι) (S : Matrix ι ι (WithBot ℤ)) (i j : ι) :
    diffRowSig r S i j = if i = r then S i j + 1 else S i j := rfl

theorem IsNonnegSignature.diffRowSig {S : Matrix ι ι (WithBot ℤ)}
    (hS : IsNonnegSignature S) (r : ι) :
    IsNonnegSignature (NumericalAnalysis.diffRowSig r S) := by
  intro i j; rw [diffRowSig_apply]; split_ifs
  · rcases hS i j with hbot | hnn
    · exact Or.inl (by simp [hbot])
    · exact Or.inr (add_nonneg hnn zero_le_one)
  · exact hS i j

theorem diffMultiSig_update_succ (k : ι → ℕ) (r : ι) (S : Matrix ι ι (WithBot ℤ)) :
    diffMultiSig (Function.update k r (k r + 1)) S = diffRowSig r (diffMultiSig k S) := by
  ext i j
  by_cases hir : i = r
  · subst hir
    simp only [diffMultiSig_apply, Function.update_self, Nat.cast_add, Nat.cast_one,
      WithBot.coe_add, WithBot.coe_one, diffRowSig_apply, ↓reduceIte, add_assoc]
  · simp [hir]

/-- When `1 ≤ c r`, decrementing `c r` by `1` preserves feasibility for `diffRowSig r S`. -/
theorem IsFeasibleOffsets.diffRowSig_of_one_le
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    {r : ι} (hcr : 1 ≤ c r) :
    IsFeasibleOffsets (NumericalAnalysis.diffRowSig r S) (Function.update c r (c r - 1)) d := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hir : i = r
    · subst hir; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne hir]; exact hv.nonneg_c i
  · by_cases hir : i = r
    · subst hir
      simp only [diffRowSig_apply, ↓reduceIte, Function.update_self]
      have hsub : ((d j - (c i - 1) : ℤ) : WithBot ℤ) = ((d j - c i : ℤ) : WithBot ℤ) + 1 := by
        rw [← WithBot.coe_one, ← WithBot.coe_add]; congr 1; ring
      rw [hsub]; exact add_le_add (hv.entry_le i j) le_rfl
    · simp only [diffRowSig_apply, hir, ↓reduceIte, Function.update_of_ne hir]
      exact hv.entry_le i j

/-- Unconditional offset update for differentiating row `r`: shifting `c i` by `+ 1` for `i ≠ r`
(keeping `c r`) and shifting every `d j` by `+ 1` preserves feasibility. -/
theorem IsFeasibleOffsets.diffRowSig_shift
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d) (r : ι) :
    IsFeasibleOffsets (NumericalAnalysis.diffRowSig r S)
      (Function.update (fun i ↦ c i + 1) r (c r)) (fun j ↦ d j + 1) := by
  have h1 : 1 ≤ c r + 1 := by have h0 := hv.nonneg_c r; omega
  simpa using (hv.add_const zero_le_one).diffRowSig_of_one_le (r := r) h1

/-- Induction principle on finite multi-indices `k : ι → ℕ` by single-coordinate increments. -/
theorem nat_multi_induction [Finite ι] {P : (ι → ℕ) → Prop}
    (h0 : P 0) (hstep : ∀ k r, P k → P (Function.update k r (k r + 1))) (k : ι → ℕ) : P k := by
  cases nonempty_fintype ι
  suffices h : ∀ n : ℕ, ∀ k : ι → ℕ, ∑ i, k i = n → P k from h (∑ i, k i) k rfl
  intro n
  induction n with
  | zero =>
    intro k hk
    exact (funext fun i ↦ (Finset.sum_eq_zero_iff.mp hk) i (Finset.mem_univ i)) ▸ h0
  | succ n ih =>
    intro k hk
    have hpos : ∃ r ∈ Finset.univ, 0 < k r := by
      by_contra! hall
      have hz : ∑ i, k i = 0 := Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall i hi)
      omega
    rcases hpos with ⟨r, _, hr⟩
    let k₀ := Function.update k r (k r - 1)
    have hsum₀ : ∑ i, k₀ i = n := by
      have h1 : ∑ i, k₀ i = (k r - 1) + ∑ x ∈ Finset.univ.erase r, k x := by
        rw [show k₀ = Function.update k r (k r - 1) from rfl,
          Finset.sum_update_of_mem (Finset.mem_univ r), Finset.sdiff_singleton_eq_erase]
      have h2 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ r)
      omega
    have hupd : Function.update k₀ r (k₀ r + 1) = k := by
      ext i; by_cases hir : i = r
      · subst hir; simp only [k₀, Function.update_self]; omega
      · simp [k₀, hir]
    exact hupd ▸ hstep k₀ r (ih k₀ hsum₀)

end DecidableRowShift

/-! ### Finite sums, transversal values, normalization, and structural index -/

section FintypeOnly

variable {ι : Type*} [Fintype ι]

/-- The transversal value `∑ i, S i (σ i)` of a permutation `σ : Equiv.Perm ι` in `S`. -/
def transversalVal (S : Matrix ι ι (WithBot ℤ)) (σ : Equiv.Perm ι) : WithBot ℤ := ∑ i, S i (σ i)

theorem transversalVal_def (S : Matrix ι ι (WithBot ℤ)) (σ : Equiv.Perm ι) :
    transversalVal S σ = ∑ i, S i (σ i) := rfl

@[simp] theorem transversalVal_refl (S : Matrix ι ι (WithBot ℤ)) :
    transversalVal S (Equiv.refl ι) = ∑ i, S i i := rfl

private lemma finset_sum_withBot_ne_bot_iff {α : Type*} (s : Finset α) (f : α → WithBot ℤ) :
    ∑ a ∈ s, f a ≠ ⊥ ↔ ∀ a ∈ s, f a ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, WithBot.add_ne_bot, ih, Finset.forall_mem_insert]

private lemma finset_sum_withBot_eq_coe {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∑ a ∈ s, ((f a : ℤ) : WithBot ℤ) = ((∑ a ∈ s, f a : ℤ) : WithBot ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, WithBot.coe_add]

/-- A permutation `σ` is a finite transversal of `S` iff its transversal value is not `⊥`. -/
theorem isFiniteTransversal_iff_transversalVal_ne_bot
    {S : Matrix ι ι (WithBot ℤ)} {σ : Equiv.Perm ι} :
    IsFiniteTransversal S σ ↔ transversalVal S σ ≠ ⊥ := by
  rw [isFiniteTransversal_iff, transversalVal_def, finset_sum_withBot_ne_bot_iff]; simp

/-- Shift `(c, d)` by subtracting `min_i c_i` from every coordinate so that `min_i c_i = 0`. -/
def normalizeOffsets [Nonempty ι] (c d : ι → ℤ) : (ι → ℤ) × (ι → ℤ) :=
  let m := Finset.univ.inf' Finset.univ_nonempty c
  (fun i ↦ c i - m, fun j ↦ d j - m)

theorem normalizeOffsets_def [Nonempty ι] (c d : ι → ℤ) : normalizeOffsets c d =
      (fun i ↦ c i - Finset.univ.inf' Finset.univ_nonempty c,
       fun j ↦ d j - Finset.univ.inf' Finset.univ_nonempty c) := rfl

@[simp, grind =] theorem normalizeOffsets_fst_apply [Nonempty ι] (c d : ι → ℤ) (i : ι) :
    (normalizeOffsets c d).1 i = c i - Finset.univ.inf' Finset.univ_nonempty c := rfl

@[simp, grind =] theorem normalizeOffsets_snd_apply [Nonempty ι] (c d : ι → ℤ) (j : ι) :
    (normalizeOffsets c d).2 j = d j - Finset.univ.inf' Finset.univ_nonempty c := rfl

@[grind =] theorem normalizeOffsets_sub_eq [Nonempty ι] (c d : ι → ℤ) (i j : ι) :
    (normalizeOffsets c d).2 j - (normalizeOffsets c d).1 i = d j - c i := by
  simp only [normalizeOffsets_fst_apply, normalizeOffsets_snd_apply]; ring

theorem normalizeOffsets_sum_sub_eq [Nonempty ι] (c d : ι → ℤ) :
    ∑ j, (normalizeOffsets c d).2 j - ∑ i, (normalizeOffsets c d).1 i =
      ∑ j, d j - ∑ i, c i := by
  simp only [normalizeOffsets_fst_apply, normalizeOffsets_snd_apply, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]; ring

/-- The equation-offset component of `normalizeOffsets c d` is always normalized. -/
@[simp] theorem isNormalizedOffsets_normalizeOffsets_fst [Nonempty ι] (c d : ι → ℤ) :
    IsNormalizedOffsets (normalizeOffsets c d).1 := by
  refine ⟨fun i ↦ ?_, fun _ ↦ ?_⟩
  · simp only [normalizeOffsets_fst_apply, sub_nonneg]
    exact Finset.inf'_le c (Finset.mem_univ i)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
    exact ⟨i₀, by simp [hi₀]⟩

/-- Normalizing a feasible offset pair `(c, d)` preserves feasibility. -/
theorem IsFeasibleOffsets.normalizeOffsets [Nonempty ι]
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (h : IsFeasibleOffsets S c d) :
    IsFeasibleOffsets S (NumericalAnalysis.normalizeOffsets c d).1
      (NumericalAnalysis.normalizeOffsets c d).2 := by
  refine ⟨(isNormalizedOffsets_normalizeOffsets_fst c d).1, fun i j ↦ ?_⟩
  rw [normalizeOffsets_sub_eq]; exact h.entry_le i j

/-- Pryce's structural index `ν_S(c, d)` of an offset pair `(c, d)`:
`max_i max(c_i, 0)` when every variable offset is positive (`0 < d j`, no algebraic variables),
and `max_i max(c_i, 0) + 1` when some variable offset satisfies `d j ≤ 0` (in particular,
`d j = 0` for an algebraic variable). -/
def structuralIndex (c d : ι → ℤ) : ℕ :=
  (Finset.univ.sup fun i ↦ (c i).toNat) + if ∃ j : ι, d j ≤ 0 then 1 else 0

theorem structuralIndex_def (c d : ι → ℤ) :
    structuralIndex c d =
      (Finset.univ.sup fun i ↦ (c i).toNat) + if ∃ j : ι, d j ≤ 0 then 1 else 0 := rfl

/-- When every variable offset is positive (`0 < d j`), `structuralIndex c d` equals
`max_i max(c_i, 0)`. -/
theorem structuralIndex_eq_sup_of_pos {c d : ι → ℤ} (hd : ∀ j, 0 < d j) :
    structuralIndex c d = Finset.univ.sup fun i ↦ (c i).toNat := by
  have hnot : ¬ ∃ j : ι, d j ≤ 0 := by push Not; exact hd
  simp [structuralIndex, hnot]

/-- When some variable offset satisfies `d j ≤ 0`, `structuralIndex c d` equals
`max_i max(c_i, 0) + 1`. -/
theorem structuralIndex_eq_sup_add_one_of_exists_le_zero {c d : ι → ℤ} (hd : ∃ j, d j ≤ 0) :
    structuralIndex c d = (Finset.univ.sup fun i ↦ (c i).toNat) + 1 := by
  simp [structuralIndex, hd]

/-- When some variable offset equals `0` (an algebraic variable), `structuralIndex c d` equals
`max_i max(c_i, 0) + 1`. -/
theorem structuralIndex_eq_sup_add_one_of_exists_eq_zero {c d : ι → ℤ} (hd : ∃ j, d j = 0) :
    structuralIndex c d = (Finset.univ.sup fun i ↦ (c i).toNat) + 1 :=
  structuralIndex_eq_sup_add_one_of_exists_le_zero (hd.imp fun _ hj ↦ hj.le)

@[simp, grind =]
theorem structuralIndex_zero (d : ι → ℤ) :
    structuralIndex (0 : ι → ℤ) d = if ∃ j : ι, d j ≤ 0 then 1 else 0 := by
  simp [structuralIndex]

theorem structuralIndex_zero_of_pos {d : ι → ℤ} (hd : ∀ j, 0 < d j) :
    structuralIndex (0 : ι → ℤ) d = 0 := by
  rw [structuralIndex_eq_sup_of_pos hd]; simp

theorem structuralIndex_zero_of_exists_eq_zero {d : ι → ℤ} (hd : ∃ j, d j = 0) :
    structuralIndex (0 : ι → ℤ) d = 1 := by
  rw [structuralIndex_eq_sup_add_one_of_exists_eq_zero hd]; simp

theorem toNat_le_structuralIndex (c d : ι → ℤ) (i : ι) : (c i).toNat ≤ structuralIndex c d :=
  (Finset.le_sup (f := fun k ↦ (c k).toNat) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)

/-- Every equation offset `c i` is bounded above by `(structuralIndex c d : ℤ)`. -/
theorem le_structuralIndex (c d : ι → ℤ) (i : ι) : c i ≤ (structuralIndex c d : ℤ) :=
  (Int.self_le_toNat (c i)).trans (Nat.cast_le.mpr (toNat_le_structuralIndex c d i))

/-- When `ι` is nonempty, `0 ≤ c i` for all `i`, and `0 < d j` for all `j`, some equation attains
`structuralIndex c d`. -/
theorem exists_eq_structuralIndex [Nonempty ι] {c d : ι → ℤ} (hc : ∀ i, 0 ≤ c i)
    (hd : ∀ j, 0 < d j) : ∃ i, c i = (structuralIndex c d : ℤ) := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i ↦ (c i).toNat
  exact ⟨i₀, by rw [structuralIndex_eq_sup_of_pos hd, hi₀, Int.toNat_of_nonneg (hc i₀)]⟩

/-- When `ι` is nonempty, `0 ≤ c i` for all `i`, and some variable offset satisfies `d j ≤ 0`,
some equation satisfies `c i + 1 = structuralIndex c d`. -/
theorem exists_add_one_eq_structuralIndex [Nonempty ι] {c d : ι → ℤ} (hc : ∀ i, 0 ≤ c i)
    (hd : ∃ j, d j ≤ 0) : ∃ i, c i + 1 = (structuralIndex c d : ℤ) := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i ↦ (c i).toNat
  refine ⟨i₀, ?_⟩
  rw [structuralIndex_eq_sup_add_one_of_exists_le_zero hd, Nat.cast_add, Nat.cast_one, hi₀,
    Int.toNat_of_nonneg (hc i₀)]

/-- Shifting a nonnegative offset pair `(c, d)` with an algebraic variable (`d j = 0`) upward by
`1` leaves `structuralIndex` unchanged: every shifted variable offset becomes positive while the
maximum equation offset increases by `1`. -/
theorem structuralIndex_add_one_of_exists_eq_zero [Nonempty ι] {c d : ι → ℤ}
    (hc : ∀ i, 0 ≤ c i) (hd_nonneg : ∀ j, 0 ≤ d j) (hd0 : ∃ j, d j = 0) :
    structuralIndex (fun i ↦ c i + 1) (fun j ↦ d j + 1) = structuralIndex c d := by
  have hd_pos : ∀ j, 0 < d j + 1 := fun j ↦ by have := hd_nonneg j; omega
  rw [structuralIndex_eq_sup_of_pos hd_pos,
    structuralIndex_eq_sup_add_one_of_exists_eq_zero hd0]
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    have hci : (c i + 1).toNat = (c i).toNat + 1 := by have := hc i; omega
    rw [hci]
    exact Nat.add_le_add_right (Finset.le_sup (f := fun k ↦ (c k).toNat) (Finset.mem_univ i)) 1
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i ↦ (c i).toNat
    have hci₀ : (c i₀ + 1).toNat = (c i₀).toNat + 1 := by have := hc i₀; omega
    rw [hi₀, ← hci₀]
    exact Finset.le_sup (f := fun k ↦ (c k + 1).toNat) (Finset.mem_univ i₀)

/-- Weak duality for a single permutation `σ`: `transversalVal S σ ≤ ∑ j, d j - ∑ i, c i`. -/
theorem transversalVal_le_offsets {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (hv : IsFeasibleOffsets S c d) (σ : Equiv.Perm ι) :
    transversalVal S σ ≤ ((∑ j, d j - ∑ i, c i : ℤ) : WithBot ℤ) := by
  have hsum : ∑ i, (d (σ i) - c i) = ∑ j, d j - ∑ i, c i := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ d]
  rw [← hsum, ← finset_sum_withBot_eq_coe, transversalVal_def]
  exact Finset.sum_le_sum fun i _ ↦ hv.entry_le i (σ i)

/-- Primal-dual equality along `σ`: `transversalVal S σ = ∑ j, d j - ∑ i, c i` iff
`S i (σ i) = d (σ i) - c i` for all `i`. -/
theorem transversalVal_eq_offsets_iff {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (hv : IsFeasibleOffsets S c d) (σ : Equiv.Perm ι) :
    transversalVal S σ = ((∑ j, d j - ∑ i, c i : ℤ) : WithBot ℤ) ↔
      ∀ i, S i (σ i) = ((d (σ i) - c i : ℤ) : WithBot ℤ) := by
  have hsum : ∑ i, (d (σ i) - c i) = ∑ j, d j - ∑ i, c i := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ d]
  constructor
  · intro heq
    have hfin : IsFiniteTransversal S σ :=
      isFiniteTransversal_iff_transversalVal_ne_bot.mpr (heq ▸ WithBot.coe_ne_bot)
    have hex : ∀ i, ∃ m : ℤ, (m : WithBot ℤ) = S i (σ i) := fun i ↦
      WithBot.ne_bot_iff_exists.mp (hfin i)
    choose m hm using hex
    have hle : ∀ i ∈ Finset.univ, m i ≤ d (σ i) - c i := fun i _ ↦ by
      have hi := hv.entry_le i (σ i); rw [← hm i] at hi; exact WithBot.coe_le_coe.mp hi
    have hsum_m : ∑ i, m i = ∑ i, (d (σ i) - c i) := by
      apply WithBot.coe_inj.mp
      rw [← finset_sum_withBot_eq_coe, hsum, ← heq, transversalVal_def]
      exact Finset.sum_congr rfl fun i _ ↦ hm i
    have heq_m := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_m
    intro i; rw [← hm i, heq_m i (Finset.mem_univ i)]
  · intro hall
    rw [transversalVal_def, ← hsum, ← finset_sum_withBot_eq_coe]
    exact Finset.sum_congr rfl fun i _ ↦ hall i

end FintypeOnly

/-! ### Structural value, highest-value transversals, tightness, and canonical offsets -/

section SigVal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The structural value `Val(S) = sup_σ transversalVal S σ` of a signature matrix `S`. -/
def sigVal (S : Matrix ι ι (WithBot ℤ)) : WithBot ℤ := Finset.univ.sup (transversalVal S)

theorem sigVal_def (S : Matrix ι ι (WithBot ℤ)) :
    sigVal S = Finset.univ.sup (transversalVal S) := rfl

/-- Every permutation's transversal value is bounded above by `sigVal S`. -/
theorem transversalVal_le_sigVal (S : Matrix ι ι (WithBot ℤ)) (σ : Equiv.Perm ι) :
    transversalVal S σ ≤ sigVal S := Finset.le_sup (f := transversalVal S) (Finset.mem_univ σ)

/-- A permutation `σ` is a highest-value transversal (HVT) of `S` if its transversal value is
finite (`≠ ⊥`) and equals `sigVal S`. -/
def IsHighestValTransversal (S : Matrix ι ι (WithBot ℤ)) (σ : Equiv.Perm ι) : Prop :=
  transversalVal S σ ≠ ⊥ ∧ transversalVal S σ = sigVal S

theorem isHighestValTransversal_def (S : Matrix ι ι (WithBot ℤ)) (σ : Equiv.Perm ι) :
    IsHighestValTransversal S σ = (transversalVal S σ ≠ ⊥ ∧ transversalVal S σ = sigVal S) := rfl

/-- Characterization of HVTs as finite transversals maximizing `transversalVal S`. -/
theorem isHighestValTransversal_iff {S : Matrix ι ι (WithBot ℤ)} {σ : Equiv.Perm ι} :
    IsHighestValTransversal S σ ↔
      IsFiniteTransversal S σ ∧ ∀ τ, transversalVal S τ ≤ transversalVal S σ := by
  rw [isHighestValTransversal_def, isFiniteTransversal_iff_transversalVal_ne_bot]
  refine and_congr_right fun _ ↦ ⟨fun h τ ↦ h ▸ transversalVal_le_sigVal S τ, fun h ↦ ?_⟩
  exact le_antisymm (transversalVal_le_sigVal S σ) (Finset.sup_le fun τ _ ↦ h τ)

theorem IsHighestValTransversal.isFiniteTransversal
    {S : Matrix ι ι (WithBot ℤ)} {σ : Equiv.Perm ι} (h : IsHighestValTransversal S σ) :
    IsFiniteTransversal S σ := (isHighestValTransversal_iff.mp h).1

theorem IsHighestValTransversal.sigVal_ne_bot
    {S : Matrix ι ι (WithBot ℤ)} {σ : Equiv.Perm ι} (h : IsHighestValTransversal S σ) :
    sigVal S ≠ ⊥ := h.2 ▸ h.1

/-- `sigVal S ≠ ⊥` if and only if `S` admits at least one finite transversal. -/
theorem sigVal_ne_bot_iff_exists_isFiniteTransversal {S : Matrix ι ι (WithBot ℤ)} :
    sigVal S ≠ ⊥ ↔ ∃ σ, IsFiniteTransversal S σ := by
  constructor
  · intro hne; by_contra! hall; apply hne
    rw [sigVal_def]; apply le_antisymm _ bot_le
    refine Finset.sup_le fun σ _ ↦ ?_
    exact (not_imp_comm.mp isFiniteTransversal_iff_transversalVal_ne_bot.mpr (hall σ)).le
  · rintro ⟨σ, hσ⟩ hbot
    exact isFiniteTransversal_iff_transversalVal_ne_bot.mp hσ
      (le_bot_iff.mp (hbot ▸ transversalVal_le_sigVal S σ))

/-- Every structurally nonsingular signature matrix (`sigVal S ≠ ⊥`) admits an HVT. -/
theorem exists_isHighestValTransversal_of_sigVal_ne_bot
    {S : Matrix ι ι (WithBot ℤ)} (h : sigVal S ≠ ⊥) : ∃ σ, IsHighestValTransversal S σ := by
  obtain ⟨σ, _, hσ⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨Equiv.refl ι, Finset.mem_univ _⟩ (transversalVal S)
  rw [← sigVal_def] at hσ
  exact ⟨σ, hσ.symm ▸ h, hσ.symm⟩

/-- A feasible offset pair `(c, d)` is tight for `S` if `sigVal S = ∑ j, d j - ∑ i, c i`. -/
def IsTightOffsets (S : Matrix ι ι (WithBot ℤ)) (c d : ι → ℤ) : Prop :=
  IsFeasibleOffsets S c d ∧ sigVal S = ((∑ j, d j - ∑ i, c i : ℤ) : WithBot ℤ)

theorem isTightOffsets_def (S : Matrix ι ι (WithBot ℤ)) (c d : ι → ℤ) : IsTightOffsets S c d =
      (IsFeasibleOffsets S c d ∧ sigVal S = ((∑ j, d j - ∑ i, c i : ℤ) : WithBot ℤ)) := rfl

@[simp, grind =]
theorem isTightOffsets_iff {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} : IsTightOffsets S c d ↔
      IsFeasibleOffsets S c d ∧ sigVal S = ((∑ j, d j - ∑ i, c i : ℤ) : WithBot ℤ) := Iff.rfl

theorem IsTightOffsets.isFeasibleOffsets {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (h : IsTightOffsets S c d) : IsFeasibleOffsets S c d := h.1

theorem IsTightOffsets.sigVal_ne_bot {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (h : IsTightOffsets S c d) : sigVal S ≠ ⊥ := h.2 ▸ WithBot.coe_ne_bot

/-- For any nonnegative signature matrix `S`, every tight offset pair `(c, d)` has nonnegative
variable offsets `0 ≤ d j`. -/
theorem IsTightOffsets.nonneg_d {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (hS : IsNonnegSignature S) (ht : IsTightOffsets S c d) (j : ι) : 0 ≤ d j := by
  obtain ⟨σ, hσ⟩ := exists_isHighestValTransversal_of_sigVal_ne_bot ht.sigVal_ne_bot
  have hne : S (σ.symm j) j ≠ ⊥ := by
    have h := hσ.isFiniteTransversal (σ.symm j)
    rwa [Equiv.apply_symm_apply] at h
  exact ht.1.nonneg_d_of_nonneg_entry (hS.nonneg_of_ne_bot hne)

/-- For a nonnegative signature matrix `S` and tight offsets `(c, d)`, `structuralIndex c d`
equals `max_i (c i).toNat + 1` if some `d j = 0` and `max_i (c i).toNat` otherwise. -/
theorem IsTightOffsets.structuralIndex_eq {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (hS : IsNonnegSignature S) (ht : IsTightOffsets S c d) :
    structuralIndex c d =
      (Finset.univ.sup fun i ↦ (c i).toNat) + if ∃ j : ι, d j = 0 then 1 else 0 := by
  have hiff : (∃ j : ι, d j ≤ 0) ↔ ∃ j : ι, d j = 0 :=
    ⟨fun ⟨j, hj⟩ ↦ ⟨j, le_antisymm hj (ht.nonneg_d hS j)⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.le⟩⟩
  rw [structuralIndex_def, if_congr hiff rfl rfl]

/-- Shifting both `c` and `d` upward by a nonnegative integer `m` preserves tightness. -/
theorem IsTightOffsets.add_const {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (h : IsTightOffsets S c d) {m : ℤ} (hm : 0 ≤ m) :
    IsTightOffsets S (fun i ↦ c i + m) (fun j ↦ d j + m) := by
  refine ⟨h.1.add_const hm, ?_⟩
  have hsum : ∑ j, (d j + m) - ∑ i, (c i + m) = ∑ j, d j - ∑ i, c i := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum]; exact h.2

/-- Normalizing a tight offset pair `(c, d)` preserves tightness. -/
theorem IsTightOffsets.normalizeOffsets [Nonempty ι]
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (h : IsTightOffsets S c d) :
    IsTightOffsets S (NumericalAnalysis.normalizeOffsets c d).1
      (NumericalAnalysis.normalizeOffsets c d).2 := by
  refine ⟨h.1.normalizeOffsets, ?_⟩
  rw [normalizeOffsets_sum_sub_eq]; exact h.2

/-- Differentiating row `r` adds `1` to every permutation's transversal value. -/
@[simp]
theorem transversalVal_diffRowSig (r : ι) (S : Matrix ι ι (WithBot ℤ)) (σ : Equiv.Perm ι) :
    transversalVal (diffRowSig r S) σ = transversalVal S σ + 1 := by
  rw [transversalVal_def, transversalVal_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ r),
    ← Finset.sum_erase_add Finset.univ (fun i ↦ S i (σ i)) (Finset.mem_univ r)]
  have herase :
      ∑ i ∈ Finset.univ.erase r, diffRowSig r S i (σ i) =
      ∑ i ∈ Finset.univ.erase r, S i (σ i) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  rw [herase, diffRowSig_apply]; simp [add_assoc]

/-- Differentiating row `r` increases `sigVal` by `1`. -/
@[simp] theorem sigVal_diffRowSig (r : ι) (S : Matrix ι ι (WithBot ℤ)) :
    sigVal (diffRowSig r S) = sigVal S + 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun σ _ ↦ ?_
    rw [transversalVal_diffRowSig]
    exact add_le_add (transversalVal_le_sigVal S σ) le_rfl
  · by_cases hbot : sigVal S = ⊥
    · rw [hbot]; exact bot_le
    · obtain ⟨σ, hσ⟩ := exists_isHighestValTransversal_of_sigVal_ne_bot hbot
      rw [← hσ.2, ← transversalVal_diffRowSig r S σ]
      exact transversalVal_le_sigVal (diffRowSig r S) σ

/-- Differentiating row `r` preserves highest-value transversals. -/
@[simp] theorem isHighestValTransversal_diffRowSig_iff
    (r : ι) (S : Matrix ι ι (WithBot ℤ)) (σ : Equiv.Perm ι) :
    IsHighestValTransversal (diffRowSig r S) σ ↔ IsHighestValTransversal S σ := by
  rw [isHighestValTransversal_def, isHighestValTransversal_def, transversalVal_diffRowSig,
    sigVal_diffRowSig]
  constructor
  · rintro ⟨hne, heq⟩
    have hneS : transversalVal S σ ≠ ⊥ := fun hb ↦ hne (by simp [hb])
    rcases WithBot.ne_bot_iff_exists.mp hneS with ⟨a, ha⟩
    have hneSig : sigVal S ≠ ⊥ := fun hb ↦ hne (by rw [heq, hb]; rfl)
    rcases WithBot.ne_bot_iff_exists.mp hneSig with ⟨b, hb⟩
    refine ⟨hneS, ?_⟩
    rw [← ha, ← hb] at heq ⊢
    have hab : a + 1 = b + 1 := WithBot.coe_inj.mp heq
    exact congrArg _ (by omega)
  · rintro ⟨hne, heq⟩
    refine ⟨?_, congrArg (· + 1) heq⟩
    rcases WithBot.ne_bot_iff_exists.mp hne with ⟨a, ha⟩
    rw [← ha]; exact WithBot.coe_ne_bot

/-- When `1 ≤ c r`, decrementing `c r` by `1` preserves tightness for `diffRowSig r S`. -/
theorem IsTightOffsets.diffRowSig_of_one_le
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (ht : IsTightOffsets S c d)
    {r : ι} (hcr : 1 ≤ c r) :
    IsTightOffsets (NumericalAnalysis.diffRowSig r S) (Function.update c r (c r - 1)) d := by
  refine ⟨ht.1.diffRowSig_of_one_le hcr, ?_⟩
  have hsum : ∑ i, Function.update c r (c r - 1) i = (∑ i, c i) - 1 := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ r), Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ r)]; ring
  rw [sigVal_diffRowSig, ht.2, hsum, ← WithBot.coe_one, ← WithBot.coe_add]
  congr 1; ring

theorem IsTightOffsets.diffRowSig_shift
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (ht : IsTightOffsets S c d) (r : ι) :
    IsTightOffsets (NumericalAnalysis.diffRowSig r S)
      (Function.update (fun i ↦ c i + 1) r (c r)) (fun j ↦ d j + 1) := by
  have h1 : 1 ≤ c r + 1 := by have h0 := ht.1.nonneg_c r; omega
  simpa using (ht.add_const zero_le_one).diffRowSig_of_one_le (r := r) h1

/-- Multi-row differentiation shifts `sigVal` upward by `∑ i, (k i : ℤ)`. -/
@[simp] theorem sigVal_diffMultiSig (k : ι → ℕ) (S : Matrix ι ι (WithBot ℤ)) :
    sigVal (diffMultiSig k S) = sigVal S + ((∑ i, (k i : ℤ) : ℤ) : WithBot ℤ) := by
  refine nat_multi_induction
    (P := fun k ↦ sigVal (diffMultiSig k S) = sigVal S + ((∑ i, (k i : ℤ) : ℤ) : WithBot ℤ))
    (by simp) (fun k₀ r ih ↦ ?_) k
  have hupd : (fun i ↦ (Function.update k₀ r (k₀ r + 1) i : ℤ)) =
      Function.update (fun i ↦ (k₀ i : ℤ)) r ((k₀ r : ℤ) + 1) := by
    ext i; by_cases hir : i = r <;> simp [hir]
  have hsum : ∑ i, (Function.update k₀ r (k₀ r + 1) i : ℤ) = ∑ i, (k₀ i : ℤ) + 1 := by
    rw [hupd, Finset.sum_update_of_mem (Finset.mem_univ r), Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase Finset.univ (fun i ↦ (k₀ i : ℤ)) (Finset.mem_univ r)]; ring
  rw [diffMultiSig_update_succ, sigVal_diffRowSig, ih, hsum, WithBot.coe_add, WithBot.coe_one,
    add_assoc]

/-- Multi-row differentiation preserves highest-value transversals. -/
@[simp] theorem isHighestValTransversal_diffMultiSig_iff
    (k : ι → ℕ) (S : Matrix ι ι (WithBot ℤ)) (σ : Equiv.Perm ι) :
    IsHighestValTransversal (diffMultiSig k S) σ ↔ IsHighestValTransversal S σ := by
  refine nat_multi_induction
    (P := fun k ↦ IsHighestValTransversal (diffMultiSig k S) σ ↔ IsHighestValTransversal S σ)
    (by simp) (fun k₀ r ih ↦ ?_) k
  rw [diffMultiSig_update_succ, isHighestValTransversal_diffRowSig_iff, ih]

/-- When `(k i : ℤ) ≤ c i` for all `i`, shifting equation offsets to `c - k` preserves tightness
for `diffMultiSig k S`. -/
theorem IsTightOffsets.diffMultiSig {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (ht : IsTightOffsets S c d) {k : ι → ℕ} (hk : ∀ i, (k i : ℤ) ≤ c i) :
    IsTightOffsets (NumericalAnalysis.diffMultiSig k S) (fun i ↦ c i - k i) d := by
  refine ⟨ht.1.diffMultiSig hk, ?_⟩
  rw [sigVal_diffMultiSig, ht.2, ← WithBot.coe_add, Finset.sum_sub_distrib]
  congr 1; ring

/-- Weak duality: for any feasible offset pair `(c, d)`, `sigVal S ≤ ∑ j, d j - ∑ i, c i`. -/
theorem sigVal_le_offsets {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (hv : IsFeasibleOffsets S c d) : sigVal S ≤ ((∑ j, d j - ∑ i, c i : ℤ) : WithBot ℤ) :=
  Finset.sup_le fun σ _ ↦ transversalVal_le_offsets hv σ

/-- If feasible `(c, d)` and permutation `σ` satisfy `transversalVal S σ = ∑ j, d j - ∑ i, c i`,
then `σ` is an HVT of `S` and `(c, d)` is tight for `S`. -/
theorem isHighestValTransversal_and_isTightOffsets_of_transversalVal_eq
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d) {σ : Equiv.Perm ι}
    (heq : transversalVal S σ = ((∑ j, d j - ∑ i, c i : ℤ) : WithBot ℤ)) :
    IsHighestValTransversal S σ ∧ IsTightOffsets S c d := by
  have hsig : sigVal S = ((∑ j, d j - ∑ i, c i : ℤ) : WithBot ℤ) :=
    le_antisymm (sigVal_le_offsets hv) (heq ▸ transversalVal_le_sigVal S σ)
  exact ⟨⟨heq ▸ WithBot.coe_ne_bot, heq.trans hsig.symm⟩, ⟨hv, hsig⟩⟩

/-- If feasible `(c, d)` satisfies `S i (σ i) = d (σ i) - c i` for all `i`, then `σ` is an HVT
and `(c, d)` is tight for `S`. -/
theorem isHighestValTransversal_and_isTightOffsets_of_forall_eq
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d) {σ : Equiv.Perm ι}
    (hall : ∀ i, S i (σ i) = ((d (σ i) - c i : ℤ) : WithBot ℤ)) :
    IsHighestValTransversal S σ ∧ IsTightOffsets S c d :=
  isHighestValTransversal_and_isTightOffsets_of_transversalVal_eq hv
    ((transversalVal_eq_offsets_iff hv σ).mpr hall)

/-- Pryce's Lemma A.1 (complementary slackness): given feasible `(c, d)` and an HVT `σ` of `S`,
`(c, d)` is tight for `S` if and only if `S i (σ i) = d (σ i) - c i` for every `i`. -/
theorem isTightOffsets_and_isHighestValTransversal_iff
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    {σ : Equiv.Perm ι} (hσ : IsHighestValTransversal S σ) :
    IsTightOffsets S c d ↔ ∀ i, S i (σ i) = ((d (σ i) - c i : ℤ) : WithBot ℤ) := by
  rw [isTightOffsets_iff, and_iff_right hv, ← hσ.2, transversalVal_eq_offsets_iff hv σ]

/-- Diagonal HVT criterion: if `(c, d)` is feasible for `S` and `S i i = d i - c i` for all `i`,
then `Equiv.refl ι` is an HVT of `S`. -/
theorem isHighestValTransversal_refl_of_diag_eq
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    (hdiag : ∀ i, S i i = ((d i - c i : ℤ) : WithBot ℤ)) :
    IsHighestValTransversal S (Equiv.refl ι) :=
  (isHighestValTransversal_and_isTightOffsets_of_forall_eq hv (σ := Equiv.refl ι) hdiag).1

/-- Diagonal tightness criterion: if `(c, d)` is feasible for `S` and `S i i = d i - c i` for all
`i`, then `(c, d)` is tight for `S`. -/
theorem isTightOffsets_of_diag_eq
    {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} (hv : IsFeasibleOffsets S c d)
    (hdiag : ∀ i, S i i = ((d i - c i : ℤ) : WithBot ℤ)) : IsTightOffsets S c d :=
  (isHighestValTransversal_and_isTightOffsets_of_forall_eq hv (σ := Equiv.refl ι) hdiag).2

/-! ### Lattice closure and canonical minimal offsets -/

/-- Pointwise minimum `(c ⊓ c', d ⊓ d')` of two tight offset pairs is tight. -/
theorem IsTightOffsets.inf {S : Matrix ι ι (WithBot ℤ)} {c d c' d' : ι → ℤ}
    (h : IsTightOffsets S c d) (h' : IsTightOffsets S c' d') :
    IsTightOffsets S (c ⊓ c') (d ⊓ d') := by
  obtain ⟨σ, hσ⟩ := exists_isHighestValTransversal_of_sigVal_ne_bot h.sigVal_ne_bot
  have heq := (isTightOffsets_and_isHighestValTransversal_iff h.1 hσ).mp h
  have heq' := (isTightOffsets_and_isHighestValTransversal_iff h'.1 hσ).mp h'
  refine (isHighestValTransversal_and_isTightOffsets_of_forall_eq (h.1.inf h'.1) (σ := σ) ?_).2
  intro i
  have hdiff : d (σ i) - c i = d' (σ i) - c' i := WithBot.coe_inj.mp ((heq i).symm.trans (heq' i))
  rw [heq i]; congr 1
  change d (σ i) - c i = min (d (σ i)) (d' (σ i)) - min (c i) (c' i); omega

/-- Pointwise maximum `(c ⊔ c', d ⊔ d')` of two tight offset pairs is tight. -/
theorem IsTightOffsets.sup {S : Matrix ι ι (WithBot ℤ)} {c d c' d' : ι → ℤ}
    (h : IsTightOffsets S c d) (h' : IsTightOffsets S c' d') :
    IsTightOffsets S (c ⊔ c') (d ⊔ d') := by
  obtain ⟨σ, hσ⟩ := exists_isHighestValTransversal_of_sigVal_ne_bot h.sigVal_ne_bot
  have heq := (isTightOffsets_and_isHighestValTransversal_iff h.1 hσ).mp h
  have heq' := (isTightOffsets_and_isHighestValTransversal_iff h'.1 hσ).mp h'
  refine (isHighestValTransversal_and_isTightOffsets_of_forall_eq (h.1.sup h'.1) (σ := σ) ?_).2
  intro i
  have hdiff : d (σ i) - c i = d' (σ i) - c' i := WithBot.coe_inj.mp ((heq i).symm.trans (heq' i))
  rw [heq i]; congr 1
  change d (σ i) - c i = max (d (σ i)) (d' (σ i)) - max (c i) (c' i); omega

/-- An offset pair `(c, d)` is canonical for `S` if it is tight and coordinatewise minimal among
all tight offset pairs of `S`. -/
def IsCanonicalOffsets (S : Matrix ι ι (WithBot ℤ)) (c d : ι → ℤ) : Prop :=
  IsTightOffsets S c d ∧
    ∀ c' d', IsTightOffsets S c' d' → (∀ i, c i ≤ c' i) ∧ (∀ j, d j ≤ d' j)

theorem isCanonicalOffsets_def (S : Matrix ι ι (WithBot ℤ)) (c d : ι → ℤ) :
    IsCanonicalOffsets S c d =
      (IsTightOffsets S c d ∧
        ∀ c' d', IsTightOffsets S c' d' → (∀ i, c i ≤ c' i) ∧ (∀ j, d j ≤ d' j)) := rfl

@[simp, grind =] theorem isCanonicalOffsets_iff {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ} :
    IsCanonicalOffsets S c d ↔
      IsTightOffsets S c d ∧
        ∀ c' d', IsTightOffsets S c' d' → (∀ i, c i ≤ c' i) ∧ (∀ j, d j ≤ d' j) := Iff.rfl

theorem IsCanonicalOffsets.isTightOffsets {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (h : IsCanonicalOffsets S c d) : IsTightOffsets S c d := h.1

/-- Canonical offsets are unique whenever they exist. -/
theorem IsCanonicalOffsets.eq {S : Matrix ι ι (WithBot ℤ)} {c d c' d' : ι → ℤ}
    (h : IsCanonicalOffsets S c d) (h' : IsCanonicalOffsets S c' d') : c = c' ∧ d = d' := by
  obtain ⟨hc1, hd1⟩ := h.2 c' d' h'.1
  obtain ⟨hc2, hd2⟩ := h'.2 c d h.1
  exact ⟨funext fun i ↦ le_antisymm (hc1 i) (hc2 i), funext fun j ↦ le_antisymm (hd1 j) (hd2 j)⟩

/-- Every canonical equation-offset vector `c` is automatically normalized. -/
theorem IsCanonicalOffsets.isNormalizedOffsets {S : Matrix ι ι (WithBot ℤ)} {c d : ι → ℤ}
    (h : IsCanonicalOffsets S c d) : IsNormalizedOffsets c := by
  refine ⟨h.1.1.1, fun hne ↦ ?_⟩
  have hle := (h.2 _ _ h.1.normalizeOffsets).1
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
  have hm_nonneg : 0 ≤ Finset.univ.inf' Finset.univ_nonempty c := hi₀.symm ▸ h.1.1.1 i₀
  have hi₀_le : c i₀ ≤ c i₀ - Finset.univ.inf' Finset.univ_nonempty c := hle i₀
  exact ⟨i₀, hi₀.symm.trans (by omega)⟩

/-- Existence of canonical minimal offsets: whenever `S` admits at least one tight offset pair,
`S` admits a unique canonical offset pair `(c*, d*)`. -/
theorem exists_isCanonicalOffsets_of_exists_isTightOffsets
    {S : Matrix ι ι (WithBot ℤ)} (hex : ∃ c d, IsTightOffsets S c d) :
    ∃ c d, IsCanonicalOffsets S c d := by
  rcases hex with ⟨c₀, d₀, ht₀⟩
  obtain ⟨σ, hσ⟩ := exists_isHighestValTransversal_of_sigVal_ne_bot ht₀.sigVal_ne_bot
  have hfin_col : ∀ j, ∃ m : ℤ, (m : WithBot ℤ) = S (σ.symm j) j := fun j ↦ by
    have hne : S (σ.symm j) (σ (σ.symm j)) ≠ ⊥ := hσ.isFiniteTransversal (σ.symm j)
    rw [Equiv.apply_symm_apply] at hne
    exact WithBot.ne_bot_iff_exists.mp hne
  choose m hm using hfin_col
  have hlow : ∀ {c' d'}, IsTightOffsets S c' d' → ∀ j, m j ≤ d' j := fun ht' j ↦ by
    have hle := ht'.1.entry_le (σ.symm j) j; rw [← hm j] at hle
    have h1 := WithBot.coe_le_coe.mp hle
    have h2 := ht'.1.nonneg_c (σ.symm j); omega
  let energy : (ι → ℤ) → (ι → ℤ) → ℤ := fun c' d' ↦ ∑ i, c' i + ∑ j, (d' j - m j)
  have henergy_nonneg : ∀ {c' d'}, IsTightOffsets S c' d' → 0 ≤ energy c' d' := fun ht' ↦
    add_nonneg (Finset.sum_nonneg fun i _ ↦ ht'.1.nonneg_c i)
      (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hlow ht' j))
  have henergy_lt : ∀ {c d c' d'},
      ((∃ i, c' i < c i) ∨ (∃ j, d' j < d j)) → energy (c ⊓ c') (d ⊓ d') < energy c d := by
    rintro c d c' d' (⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩)
    · exact add_lt_add_of_lt_of_le (Finset.sum_lt_sum (fun _ _ ↦ inf_le_left)
        ⟨i₀, Finset.mem_univ i₀, inf_lt_left.mpr (not_le_of_gt hi₀)⟩)
        (Finset.sum_le_sum fun j _ ↦ sub_le_sub_right inf_le_left (m j))
    · exact add_lt_add_of_le_of_lt (Finset.sum_le_sum fun _ _ ↦ inf_le_left)
        (Finset.sum_lt_sum (fun j _ ↦ sub_le_sub_right inf_le_left (m j))
          ⟨j₀, Finset.mem_univ j₀, sub_lt_sub_right (inf_lt_left.mpr (not_le_of_gt hj₀)) (m j₀)⟩)
  suffices hrec : ∀ n : ℕ, ∀ c d, IsTightOffsets S c d → (energy c d).toNat ≤ n →
      ∃ cStar dStar, IsCanonicalOffsets S cStar dStar from
    hrec (energy c₀ d₀).toNat c₀ d₀ ht₀ le_rfl
  intro n
  induction n with
  | zero =>
    intro c d ht hn
    refine ⟨c, d, ht, fun c' d' ht' ↦ ?_⟩; by_contra! hnot
    have hsplit : (∃ i, c' i < c i) ∨ (∃ j, d' j < d j) := by
      by_cases hc : ∀ i, c i ≤ c' i
      · exact Or.inr (hnot hc)
      · push Not at hc; exact Or.inl hc
    have hlt := henergy_lt hsplit
    have h0 := henergy_nonneg (ht.inf ht')
    have hnn := henergy_nonneg ht; omega
  | succ n ih =>
    intro c d ht hn
    by_cases hcan : IsCanonicalOffsets S c d
    · exact ⟨c, d, hcan⟩
    · rw [isCanonicalOffsets_iff, not_and] at hcan
      have hex' := hcan ht; push Not at hex'
      rcases hex' with ⟨c', d', ht', hnot⟩
      have hsplit : (∃ i, c' i < c i) ∨ (∃ j, d' j < d j) := by
        by_cases hc : ∀ i, c i ≤ c' i
        · exact Or.inr (hnot hc)
        · push Not at hc; exact Or.inl hc
      have hlt := henergy_lt hsplit
      have ht₁ : IsTightOffsets S (c ⊓ c') (d ⊓ d') := ht.inf ht'
      have hn₁ : (energy (c ⊓ c') (d ⊓ d')).toNat ≤ n := by
        have h0 := henergy_nonneg ht₁; have hcd := henergy_nonneg ht; omega
      exact ih (c ⊓ c') (d ⊓ d') ht₁ hn₁

end SigVal

/-! ### Triangular highest-value transversal criteria -/

section Triangular

private lemma exists_lt_perm_of_ne_refl {ι : Type*} [LinearOrder ι] [Finite ι]
    {σ : Equiv.Perm ι} (hσ : σ ≠ Equiv.refl ι) : ∃ i, i < σ i := by
  cases nonempty_fintype ι
  have hne_set : (Finset.univ.filter fun i ↦ σ i ≠ i).Nonempty := by
    by_contra hemp; apply hσ; ext i; by_contra hi
    exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let m := (Finset.univ.filter fun i ↦ σ i ≠ i).min' hne_set
  have hm_ne : σ m ≠ m := (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).2
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · exfalso
    have hsm_mem : σ m ∈ Finset.univ.filter fun i ↦ σ i ≠ i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hm_ne (σ.injective h)⟩
    exact not_lt_of_ge (Finset.min'_le _ _ hsm_mem) hlt
  · exact ⟨m, hgt⟩

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- For a lower-triangular signature matrix (`S i j = ⊥` for `i < j`), every non-identity
permutation has transversal value `⊥`. -/
theorem transversalVal_eq_bot_of_lowerTriangular {S : Matrix ι ι (WithBot ℤ)}
    (hlow : ∀ i j, i < j → S i j = ⊥) {σ : Equiv.Perm ι} (hσ : σ ≠ Equiv.refl ι) :
    transversalVal S σ = ⊥ := by
  obtain ⟨i, hi⟩ := exists_lt_perm_of_ne_refl hσ
  by_contra hne
  exact (isFiniteTransversal_iff_transversalVal_ne_bot.mpr hne i) (hlow i (σ i) hi)

/-- For an upper-triangular signature matrix (`S i j = ⊥` for `j < i`), every non-identity
permutation has transversal value `⊥`. -/
theorem transversalVal_eq_bot_of_upperTriangular {S : Matrix ι ι (WithBot ℤ)}
    (hupp : ∀ i j, j < i → S i j = ⊥) {σ : Equiv.Perm ι} (hσ : σ ≠ Equiv.refl ι) :
    transversalVal S σ = ⊥ := by
  have hsymm : σ.symm ≠ Equiv.refl ι := fun h ↦ hσ (by simpa using congrArg Equiv.symm h)
  obtain ⟨j, hj⟩ := exists_lt_perm_of_ne_refl hsymm
  by_contra hne
  have hfin := isFiniteTransversal_iff_transversalVal_ne_bot.mpr hne (σ.symm j)
  rw [Equiv.apply_symm_apply] at hfin
  exact hfin (hupp (σ.symm j) j hj)

/-- For a lower-triangular signature matrix, `sigVal S = ∑ i, S i i`. -/
theorem sigVal_eq_sum_diag_of_lowerTriangular {S : Matrix ι ι (WithBot ℤ)}
    (hlow : ∀ i j, i < j → S i j = ⊥) : sigVal S = ∑ i, S i i := by
  refine le_antisymm (Finset.sup_le fun σ _ ↦ ?_) (transversalVal_le_sigVal S (Equiv.refl ι))
  by_cases hσ : σ = Equiv.refl ι
  · subst hσ; exact le_rfl
  · rw [transversalVal_eq_bot_of_lowerTriangular hlow hσ]; exact bot_le

/-- For an upper-triangular signature matrix, `sigVal S = ∑ i, S i i`. -/
theorem sigVal_eq_sum_diag_of_upperTriangular {S : Matrix ι ι (WithBot ℤ)}
    (hupp : ∀ i j, j < i → S i j = ⊥) : sigVal S = ∑ i, S i i := by
  refine le_antisymm (Finset.sup_le fun σ _ ↦ ?_) (transversalVal_le_sigVal S (Equiv.refl ι))
  by_cases hσ : σ = Equiv.refl ι
  · subst hσ; exact le_rfl
  · rw [transversalVal_eq_bot_of_upperTriangular hupp hσ]; exact bot_le

/-- For a lower-triangular signature matrix with finite diagonal entries, `Equiv.refl ι` is an
HVT. -/
theorem isHighestValTransversal_refl_of_lowerTriangular {S : Matrix ι ι (WithBot ℤ)}
    (hlow : ∀ i j, i < j → S i j = ⊥) (hdiag : ∀ i, S i i ≠ ⊥) :
    IsHighestValTransversal S (Equiv.refl ι) :=
  ⟨isFiniteTransversal_iff_transversalVal_ne_bot.mp hdiag,
    (sigVal_eq_sum_diag_of_lowerTriangular hlow).symm⟩

/-- For an upper-triangular signature matrix with finite diagonal entries, `Equiv.refl ι` is an
HVT. -/
theorem isHighestValTransversal_refl_of_upperTriangular {S : Matrix ι ι (WithBot ℤ)}
    (hupp : ∀ i j, j < i → S i j = ⊥) (hdiag : ∀ i, S i i ≠ ⊥) :
    IsHighestValTransversal S (Equiv.refl ι) :=
  ⟨isFiniteTransversal_iff_transversalVal_ne_bot.mp hdiag,
    (sigVal_eq_sum_diag_of_upperTriangular hupp).symm⟩

end Triangular

/-! ### Concrete `Fin 2` positive and negative witnesses -/

/-- Canonical `Fin 2` signature matrix of a semi-explicit index-1 DAE (`S 0 0 = 1`, `S 0 1 = 0`,
`S 1 0 = 0`, `S 1 1 = 0`). -/
def daeIndexOneSig : Matrix (Fin 2) (Fin 2) (WithBot ℤ) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : WithBot ℤ) else 0

theorem daeIndexOneSig_def : daeIndexOneSig =
    Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 0 then (1 : WithBot ℤ) else 0 := rfl

@[simp, grind =] theorem daeIndexOneSig_apply (i j : Fin 2) :
    daeIndexOneSig i j = if i = 0 ∧ j = 0 then (1 : WithBot ℤ) else 0 := rfl

/-- Canonical offsets `(c, d) = (0, ![1, 0])` for `daeIndexOneSig`, having structural value `1`
and structural index `1` (`max_i c_i = 0` plus `1` from the algebraic variable `d 1 = 0`). -/
theorem isCanonicalOffsets_daeIndexOneSig : IsNonnegSignature daeIndexOneSig ∧
      IsHighestValTransversal daeIndexOneSig (Equiv.refl (Fin 2)) ∧
      sigVal daeIndexOneSig = 1 ∧
      IsCanonicalOffsets daeIndexOneSig 0 (fun j ↦ if j = 0 then 1 else 0) ∧
      structuralIndex (0 : Fin 2 → ℤ) (fun j : Fin 2 ↦ if j = 0 then (1 : ℤ) else 0) = 1 := by
  have hnonneg : IsNonnegSignature daeIndexOneSig := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  let d₀ : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 0
  have hfeas : IsFeasibleOffsets daeIndexOneSig 0 d₀ :=
    ⟨fun _ ↦ le_rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [d₀]⟩
  obtain ⟨hhvt, htight⟩ := isHighestValTransversal_and_isTightOffsets_of_forall_eq hfeas
    (σ := Equiv.refl (Fin 2)) fun i ↦ by fin_cases i <;> simp [d₀]
  have hsig1 : sigVal daeIndexOneSig = 1 := by rw [htight.2]; simp [d₀]
  have hcan : IsCanonicalOffsets daeIndexOneSig 0 d₀ := by
    refine ⟨htight, fun c' d' ht' ↦ ?_⟩
    have heq' := (isTightOffsets_and_isHighestValTransversal_iff ht'.1 hhvt).mp ht'
    have h00 : d' 0 - c' 0 = 1 := by simpa using heq' 0
    have h11 : d' 1 - c' 1 = 0 := by simpa using heq' 1
    have hc'0 : 0 ≤ c' 0 := ht'.1.nonneg_c 0
    have hc'1 : 0 ≤ c' 1 := ht'.1.nonneg_c 1
    exact ⟨fun i ↦ by fin_cases i <;> simp <;> omega,
      fun j ↦ by fin_cases j <;> simp [d₀] <;> omega⟩
  have hidx : structuralIndex (0 : Fin 2 → ℤ) d₀ = 1 :=
    structuralIndex_zero_of_exists_eq_zero ⟨1, by simp [d₀]⟩
  exact ⟨hnonneg, hhvt, hsig1, hcan, hidx⟩

/-- Canonical `Fin 2` signature matrix of a semi-explicit Hessenberg index-2 DAE
(`S 0 0 = 1`, `S 0 1 = 0`, `S 1 0 = 0`, `S 1 1 = ⊥`). -/
def daeIndexTwoSig : Matrix (Fin 2) (Fin 2) (WithBot ℤ) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (1 : WithBot ℤ) else 0)
    else (if j = 0 then (0 : WithBot ℤ) else ⊥)

theorem daeIndexTwoSig_def : daeIndexTwoSig = Matrix.of fun (i j : Fin 2) ↦
      if i = 0 then (if j = 0 then (1 : WithBot ℤ) else 0)
      else (if j = 0 then (0 : WithBot ℤ) else ⊥) := rfl

@[simp, grind =] theorem daeIndexTwoSig_apply (i j : Fin 2) : daeIndexTwoSig i j =
      if i = 0 then (if j = 0 then (1 : WithBot ℤ) else 0)
      else (if j = 0 then (0 : WithBot ℤ) else ⊥) := rfl

/-- Canonical offsets `(c, d) = (![0, 1], ![1, 0])` for `daeIndexTwoSig`, having structural value
`0` and structural index `2` (`max_i c_i = 1` plus `1` from the algebraic variable `d 1 = 0`). -/
theorem isCanonicalOffsets_daeIndexTwoSig : IsNonnegSignature daeIndexTwoSig ∧
      IsHighestValTransversal daeIndexTwoSig (Equiv.swap 0 1) ∧
      sigVal daeIndexTwoSig = 0 ∧
      IsCanonicalOffsets daeIndexTwoSig (fun i ↦ if i = 0 then 0 else 1)
        (fun j ↦ if j = 0 then 1 else 0) ∧
      structuralIndex (fun i : Fin 2 ↦ if i = 0 then (0 : ℤ) else 1)
        (fun j : Fin 2 ↦ if j = 0 then (1 : ℤ) else 0) = 2 := by
  have hnonneg : IsNonnegSignature daeIndexTwoSig := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  let c₀ : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 1
  let d₀ : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 0
  have hfeas : IsFeasibleOffsets daeIndexTwoSig c₀ d₀ :=
    ⟨fun i ↦ by fin_cases i <;> simp [c₀],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [c₀, d₀]⟩
  obtain ⟨hhvt, htight⟩ := isHighestValTransversal_and_isTightOffsets_of_forall_eq hfeas
    (σ := Equiv.swap 0 1) fun i ↦ by fin_cases i <;> simp [c₀, d₀]
  have hsig0 : sigVal daeIndexTwoSig = 0 := by rw [htight.2]; simp [c₀, d₀, Fin.sum_univ_two]
  have hcan : IsCanonicalOffsets daeIndexTwoSig c₀ d₀ := by
    refine ⟨htight, fun c' d' ht' ↦ ?_⟩
    have heq' := (isTightOffsets_and_isHighestValTransversal_iff ht'.1 hhvt).mp ht'
    have h01 : d' 1 - c' 0 = 0 := by simpa using heq' 0
    have h10 : d' 0 - c' 1 = 0 := by simpa using heq' 1
    have h00 : 1 ≤ d' 0 - c' 0 := by simpa using ht'.1.entry_le 0 0
    have hc'0 : 0 ≤ c' 0 := ht'.1.nonneg_c 0
    exact ⟨fun i ↦ by fin_cases i <;> simp [c₀] <;> omega,
      fun j ↦ by fin_cases j <;> simp [d₀] <;> omega⟩
  have hidx : structuralIndex c₀ d₀ = 2 := by
    rw [structuralIndex_eq_sup_add_one_of_exists_eq_zero ⟨1, by simp [d₀]⟩]
    simp [c₀, Fin.univ_succ]
  exact ⟨hnonneg, hhvt, hsig0, hcan, hidx⟩

/-- Non-vacuity and non-tautology witnesses on `Fin 2` for every signature-matrix predicate. -/
theorem exists_signatureMatrix_witnesses :
    (∃ S : Matrix (Fin 2) (Fin 2) (WithBot ℤ), IsNonnegSignature S) ∧
    (∃ S : Matrix (Fin 2) (Fin 2) (WithBot ℤ), ¬ IsNonnegSignature S) ∧
    (∃ (S : Matrix (Fin 2) (Fin 2) (WithBot ℤ)) (σ : Equiv.Perm (Fin 2)),
      IsHighestValTransversal S σ ∧ ¬ IsFiniteTransversal S (Equiv.refl (Fin 2))) ∧
    (∃ S : Matrix (Fin 2) (Fin 2) (WithBot ℤ), sigVal S = ⊥ ∧ ¬ ∃ c d, IsTightOffsets S c d) ∧
    (∃ (c d : Fin 2 → ℤ), IsFeasibleOffsets daeIndexOneSig c d ∧
      ¬ IsTightOffsets daeIndexOneSig c d ∧ ¬ IsNormalizedOffsets (fun _ : Fin 2 ↦ (1 : ℤ))) := by
  obtain ⟨hnn, _, hsig1, _, _⟩ := isCanonicalOffsets_daeIndexOneSig
  obtain ⟨_, hhvt₂, _, _, _⟩ := isCanonicalOffsets_daeIndexTwoSig
  refine ⟨⟨daeIndexOneSig, hnn⟩, ?_, ⟨daeIndexTwoSig, Equiv.swap 0 1, hhvt₂, fun h ↦ h 1 (by simp)⟩,
    ?_, ?_⟩
  · refine ⟨Matrix.of (fun _ _ ↦ ((-1 : ℤ) : WithBot ℤ)), fun h ↦ ?_⟩
    rcases h 0 0 with hbot | hge <;> [simp at hbot; simp at hge]
  · let Ssing : Matrix (Fin 2) (Fin 2) (WithBot ℤ) := Matrix.of fun _ j ↦ if j = 0 then 0 else ⊥
    have hbot : sigVal Ssing = ⊥ := le_antisymm (Finset.sup_le fun σ _ ↦
      (not_imp_comm.mp isFiniteTransversal_iff_transversalVal_ne_bot.mpr
        fun hf ↦ hf (σ.symm 1) (by simp [Ssing])).le) bot_le
    exact ⟨Ssing, hbot, fun ⟨_, _, ht⟩ ↦ ht.sigVal_ne_bot hbot⟩
  · refine ⟨fun _ ↦ 0, fun _ ↦ 1,
      ⟨fun _ ↦ le_rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩,
      fun ht ↦ ?_, fun hnorm ↦ ?_⟩
    · have h := ht.2; rw [hsig1] at h; simp at h
    · obtain ⟨_, hi⟩ := hnorm.2 inferInstance; exact one_ne_zero hi

end NumericalAnalysis
