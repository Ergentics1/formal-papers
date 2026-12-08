module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Bind
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Heffter Arrays, Quasi-Heffter Arrays, Simple Orderings, and Cycle Permutations

Foundational combinatorial and algebraic theory of partially filled arrays, quasi-Heffter arrays
`QH(m, n; h, k)`, Heffter arrays `H(m, n; h, k)`, totally filled rectangular Heffter arrays
`H(m, n)`, rank-one arrays over rings, simple and globally simple orderings, cycle permutations on
row and column entry sets, and compatible ordering pairs for Archdeacon biembeddings.

## Main declarations

- **Partially filled arrays**: `PartiallyFilledArray`, `partiallyFilledArray_def`, `ofMatrix`,
  `ofMatrix_apply`, `filledCells`, `filledCells_def`, `mem_filledCells_iff`,
  `filledCells_ofMatrix`, `rowFilledCount`, `rowFilledCount_def`, `rowFilledCount_ofMatrix`,
  `colFilledCount`, `colFilledCount_def`, `colFilledCount_ofMatrix`, `entries`, `entries_def`,
  `mem_entries_iff`, `entrySet`, `entrySet_def`, `mem_entrySet_iff`, `rowEntrySet`,
  `rowEntrySet_def`, `mem_rowEntrySet_iff`, `rowEntrySet_subset_entrySet`, `colEntrySet`,
  `colEntrySet_def`, `mem_colEntrySet_iff`, `colEntrySet_subset_entrySet`, `rowEntrySum`,
  `rowEntrySum_def`, `rowEntrySum_ofMatrix`, `colEntrySum`, `colEntrySum_def`,
  `colEntrySum_ofMatrix`.
- **Predicates**: `IsQuasiHeffterArray`, `isQuasiHeffterArray_def`, `isQuasiHeffterArray_iff`,
  `IsHeffterArray`, `isHeffterArray_def`, `isHeffterArray_iff`, `IsSquareHeffterArray`,
  `isSquareHeffterArray_def`, `isSquareHeffterArray_iff`, `IsRankOne`, `isRankOne_def`,
  `isRankOne_iff`, `isRankOne_ofMatrix_iff`, `IsRankOne.exists_ne_zero`, `IsRankOne.pos_dims`,
  `not_isRankOne_zero`, `isRankOne_ofMatrix_iff_ne_zero`.
- **Structural theorems**: `IsQuasiHeffterArray.card_entries_eq`, `IsQuasiHeffterArray.mul_eq_mul`,
  `IsQuasiHeffterArray.card_group_eq`, `IsQuasiHeffterArray.nodup_entries`,
  `IsQuasiHeffterArray.cell_inj`, `IsQuasiHeffterArray.zero_notMem_entrySet`,
  `IsQuasiHeffterArray.neg_notMem_entrySet`, `IsQuasiHeffterArray.mem_or_neg_mem`,
  `IsQuasiHeffterArray.entrySet_union_neg`, `IsQuasiHeffterArray.disjoint_entrySet_neg`,
  `isQuasiHeffterArray_iff_mem_or_neg`, `IsQuasiHeffterArray.card_rowEntrySet`,
  `IsQuasiHeffterArray.card_colEntrySet`, `IsQuasiHeffterArray.disjoint_rowEntrySet`,
  `IsQuasiHeffterArray.disjoint_colEntrySet`, `IsQuasiHeffterArray.biUnion_rowEntrySet`,
  `IsQuasiHeffterArray.biUnion_colEntrySet`, `IsHeffterArray.sum_rowEntrySet`,
  `IsHeffterArray.sum_colEntrySet`, `IsHeffterArray.three_le_of_pos`.
- **Orderings, cycles, and compatibility**: `SetOrdering`, `setOrdering_def`, `partialSum`,
  `partialSum_def`, `IsSimpleOrdering`, `isSimpleOrdering_def`, `isSimpleOrdering_iff`,
  `IsSimpleOrdering.sub_ne_zero`, `IsSimpleOrdering.sub_ne_zero_symm`,
  `isSimpleOrdering_iff_sub_ne_zero`, `IsSimpleOrdering.partialSum_ne_zero`, `cyclePerm`,
  `cyclePerm_apply`, `cyclePerm_symm_apply`, `cyclePerm_sameCycle`, `minimalPeriod_cyclePerm`,
  `sum_cyclePerm_orbit`, `coe_partitionPerm_apply_of_mem`, `rowPerm`, `coe_rowPerm_apply_of_mem`,
  `coe_rowPerm_symm_apply_of_mem`, `rowPerm_mem_rowEntrySet_iff`, `minimalPeriod_rowPerm`,
  `sum_rowPerm_orbit`, `colPerm`, `coe_colPerm_apply_of_mem`, `coe_colPerm_symm_apply_of_mem`,
  `colPerm_mem_colEntrySet_iff`, `minimalPeriod_colPerm`, `sum_colPerm_orbit`, `IsSingleCycle`,
  `isSingleCycle_def`, `isSingleCycle_iff`, `isSingleCycle_iff_minimalPeriod_eq_card`,
  `IsCompatibleOrdering`, `isCompatibleOrdering_def`, `isCompatibleOrdering_iff`,
  `isCompatibleOrdering_comm`, `naturalRowOrdering`, `reverseRowOrdering`, `naturalColOrdering`,
  `IsGloballySimple`, `isGloballySimple_def`, `isGloballySimple_iff`,
  `isGloballySimple_ofMatrix_iff`.

## Source correspondence

- Standard combinatorial foundations of Heffter arrays (Archdeacon 2015), quasi-Heffter arrays,
  simple and compatible orderings, and rank-one Heffter arrays (Buratti 2023).
-/

@[expose] public section

namespace HeffterArray

/-! ### 1. Partially filled arrays and matrix embeddings -/

/-- A partially filled `m × n` array with entries in `G`, represented by `Option G` cells. -/
abbrev PartiallyFilledArray (m n : ℕ) (G : Type*) : Type _ := Fin m → Fin n → Option G

/-- Definitional unfolding of `PartiallyFilledArray`. -/
lemma partiallyFilledArray_def (m n : ℕ) (G : Type*) :
    PartiallyFilledArray m n G = (Fin m → Fin n → Option G) := rfl

/-- View a totally filled `m × n` matrix `M : Fin m → Fin n → G` as a partially filled array. -/
def ofMatrix {m n : ℕ} {G : Type*} (M : Fin m → Fin n → G) : PartiallyFilledArray m n G :=
  fun i j ↦ some (M i j)

/-- Cell `(i, j)` of `ofMatrix M` holds `some (M i j)`. -/
@[simp, grind =]
lemma ofMatrix_apply {m n : ℕ} {G : Type*} (M : Fin m → Fin n → G) (i : Fin m) (j : Fin n) :
    ofMatrix M i j = some (M i j) := rfl

/-! ### 2. Filled cells, entries, entry sets, and row/column sums -/

private lemma card_filterMap_eq {α β : Type*} (f : α → Option β) (s : Multiset α) :
    (s.filterMap f).card = (s.filter fun a ↦ (f a).isSome).card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => cases ha : f a <;> simp [ha, ih, add_comm]

private lemma nodup_filterMap {α β : Type*} {f : α → Option β} {s : Multiset α}
    (hs : s.Nodup) (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, ∀ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (s.filterMap f).Nodup := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.nodup_cons] at hs
    have ih' := ih hs.2 fun a₁ ha₁ a₂ ha₂ b h₁ h₂ ↦
      hinj a₁ (Multiset.mem_cons_of_mem ha₁) a₂ (Multiset.mem_cons_of_mem ha₂) b h₁ h₂
    cases ha : f a with
    | none => simpa [ha] using ih'
    | some b =>
      rw [Multiset.filterMap_cons_some f a s ha, Multiset.nodup_cons]
      refine ⟨fun hb ↦ ?_, ih'⟩
      simp only [Multiset.mem_filterMap] at hb; obtain ⟨a', ha', ha'b⟩ := hb
      obtain rfl := hinj a (Multiset.mem_cons_self a s) a' (Multiset.mem_cons_of_mem ha') b ha ha'b
      exact hs.1 ha'

private lemma injective_of_nodup_filterMap {α β : Type*}
    {f : α → Option β} {s : Multiset α} (hnd : (s.filterMap f).Nodup)
    {a₁ a₂ : α} (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) {b : β}
    (h₁ : f a₁ = some b) (h₂ : f a₂ = some b) : a₁ = a₂ := by
  classical
  by_contra hne
  have hs₁ : a₁ ::ₘ s.erase a₁ = s := Multiset.cons_erase ha₁
  have ha₂' : a₂ ∈ s.erase a₁ := (Multiset.mem_erase_of_ne (Ne.symm hne)).mpr ha₂
  rw [← hs₁, Multiset.filterMap_cons_some f a₁ (s.erase a₁) h₁, Multiset.nodup_cons] at hnd
  exact hnd.1 (by simp only [Multiset.mem_filterMap]; exact ⟨a₂, ha₂', h₂⟩)

private lemma sum_filterMap_eq {α G : Type*} [AddCommMonoid G] (f : α → Option G)
    (s : Multiset α) : (s.filterMap f).sum = (s.map fun a ↦ (f a).getD 0).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => cases ha : f a <;> simp [ha, ih]

section ArrayOperations

variable {m n : ℕ} {G : Type*}

/-- The finset of filled coordinate pairs `(i, j) : Fin m × Fin n` of `A`. -/
def filledCells (A : PartiallyFilledArray m n G) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ (A p.1 p.2).isSome

/-- Definitional unfolding of `filledCells`. -/
lemma filledCells_def (A : PartiallyFilledArray m n G) :
    filledCells A = Finset.univ.filter fun p ↦ (A p.1 p.2).isSome := rfl

/-- Membership in `filledCells A` characterizes cells whose entry is `some _`. -/
@[simp, grind =] lemma mem_filledCells_iff {A : PartiallyFilledArray m n G} {p : Fin m × Fin n} :
    p ∈ filledCells A ↔ (A p.1 p.2).isSome := by simp [filledCells]

/-- Every cell of `ofMatrix M` is filled. -/
@[simp, grind =] lemma filledCells_ofMatrix (M : Fin m → Fin n → G) :
    filledCells (ofMatrix M) = Finset.univ := by ext p; simp

/-- The number of filled cells in row `i` of `A`. -/
def rowFilledCount (A : PartiallyFilledArray m n G) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (A i j).isSome).card

/-- Definitional unfolding of `rowFilledCount`. -/
lemma rowFilledCount_def (A : PartiallyFilledArray m n G) (i : Fin m) :
    rowFilledCount A i = (Finset.univ.filter fun j : Fin n ↦ (A i j).isSome).card := rfl

/-- Every row of `ofMatrix M` has `n` filled cells. -/
@[simp, grind =] lemma rowFilledCount_ofMatrix (M : Fin m → Fin n → G) (i : Fin m) :
    rowFilledCount (ofMatrix M) i = n := by simp [rowFilledCount]

/-- The number of filled cells in column `j` of `A`. -/
def colFilledCount (A : PartiallyFilledArray m n G) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ (A i j).isSome).card

/-- Definitional unfolding of `colFilledCount`. -/
lemma colFilledCount_def (A : PartiallyFilledArray m n G) (j : Fin n) :
    colFilledCount A j = (Finset.univ.filter fun i : Fin m ↦ (A i j).isSome).card := rfl

/-- Every column of `ofMatrix M` has `m` filled cells. -/
@[simp, grind =] lemma colFilledCount_ofMatrix (M : Fin m → Fin n → G) (j : Fin n) :
    colFilledCount (ofMatrix M) j = m := by simp [colFilledCount]

/-- The multiset of entries occurring in all filled cells of `A`. -/
def entries (A : PartiallyFilledArray m n G) : Multiset G :=
  (Finset.univ : Finset (Fin m × Fin n)).val.filterMap fun p ↦ A p.1 p.2

/-- Definitional unfolding of `entries`. -/
lemma entries_def (A : PartiallyFilledArray m n G) :
    entries A = (Finset.univ : Finset (Fin m × Fin n)).val.filterMap fun p ↦ A p.1 p.2 := rfl

/-- Membership in `entries A` characterizes elements appearing in at least one cell of `A`. -/
@[simp, grind =] lemma mem_entries_iff {A : PartiallyFilledArray m n G} {x : G} :
    x ∈ entries A ↔ ∃ i j, A i j = some x := by simp [entries]

/-- The number of entries of `A` equals the sum of the row filled counts. -/
lemma card_entries_eq_sum_rowFilledCount (A : PartiallyFilledArray m n G) :
    (entries A).card = ∑ i : Fin m, rowFilledCount A i := by
  rw [entries, card_filterMap_eq]
  change (Finset.univ.filter fun p : Fin m × Fin n ↦ (A p.1 p.2).isSome).card = _
  rw [Finset.card_filter, Fintype.sum_prod_type]; simp only [rowFilledCount, Finset.card_filter]

/-- The number of entries of `A` equals the sum of the column filled counts. -/
lemma card_entries_eq_sum_colFilledCount (A : PartiallyFilledArray m n G) :
    (entries A).card = ∑ j : Fin n, colFilledCount A j := by
  rw [entries, card_filterMap_eq]
  change (Finset.univ.filter fun p : Fin m × Fin n ↦ (A p.1 p.2).isSome).card = _
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  simp only [colFilledCount, Finset.card_filter]

/-- The finset of distinct entries occurring in `A`. -/
def entrySet [DecidableEq G] (A : PartiallyFilledArray m n G) : Finset G := (entries A).toFinset

/-- Definitional unfolding of `entrySet`. -/
lemma entrySet_def [DecidableEq G] (A : PartiallyFilledArray m n G) :
    entrySet A = (entries A).toFinset := rfl

/-- Membership in `entrySet A` characterizes elements appearing in at least one cell of `A`. -/
@[simp, grind =] lemma mem_entrySet_iff [DecidableEq G] {A : PartiallyFilledArray m n G} {x : G} :
    x ∈ entrySet A ↔ ∃ i j, A i j = some x := by simp [entrySet]

/-- The finset of distinct entries occurring in row `i` of `A`. -/
def rowEntrySet [DecidableEq G] (A : PartiallyFilledArray m n G) (i : Fin m) : Finset G :=
  ((Finset.univ : Finset (Fin n)).val.filterMap fun j ↦ A i j).toFinset

/-- Definitional unfolding of `rowEntrySet`. -/
lemma rowEntrySet_def [DecidableEq G] (A : PartiallyFilledArray m n G) (i : Fin m) :
    rowEntrySet A i = ((Finset.univ : Finset (Fin n)).val.filterMap fun j ↦ A i j).toFinset := rfl

/-- Membership in `rowEntrySet A i` characterizes elements appearing in row `i` of `A`. -/
@[simp, grind =] lemma mem_rowEntrySet_iff [DecidableEq G] {A : PartiallyFilledArray m n G}
    {i : Fin m} {x : G} : x ∈ rowEntrySet A i ↔ ∃ j, A i j = some x := by simp [rowEntrySet]

/-- Every entry in row `i` of `A` belongs to `entrySet A`. -/
lemma rowEntrySet_subset_entrySet [DecidableEq G] (A : PartiallyFilledArray m n G) (i : Fin m) :
    rowEntrySet A i ⊆ entrySet A := fun _ hx ↦
  let ⟨j, hj⟩ := mem_rowEntrySet_iff.mp hx; mem_entrySet_iff.mpr ⟨i, j, hj⟩

/-- The finset of distinct entries occurring in column `j` of `A`. -/
def colEntrySet [DecidableEq G] (A : PartiallyFilledArray m n G) (j : Fin n) : Finset G :=
  ((Finset.univ : Finset (Fin m)).val.filterMap fun i ↦ A i j).toFinset

/-- Definitional unfolding of `colEntrySet`. -/
lemma colEntrySet_def [DecidableEq G] (A : PartiallyFilledArray m n G) (j : Fin n) :
    colEntrySet A j = ((Finset.univ : Finset (Fin m)).val.filterMap fun i ↦ A i j).toFinset := rfl

/-- Membership in `colEntrySet A j` characterizes elements appearing in column `j` of `A`. -/
@[simp, grind =] lemma mem_colEntrySet_iff [DecidableEq G] {A : PartiallyFilledArray m n G}
    {j : Fin n} {x : G} : x ∈ colEntrySet A j ↔ ∃ i, A i j = some x := by simp [colEntrySet]

/-- Every entry in column `j` of `A` belongs to `entrySet A`. -/
lemma colEntrySet_subset_entrySet [DecidableEq G] (A : PartiallyFilledArray m n G) (j : Fin n) :
    colEntrySet A j ⊆ entrySet A := fun _ hx ↦
  let ⟨i, hi⟩ := mem_colEntrySet_iff.mp hx; mem_entrySet_iff.mpr ⟨i, j, hi⟩

/-- The sum of entries in row `i` of `A` (with empty cells contributing `0`). -/
def rowEntrySum [AddCommMonoid G] (A : PartiallyFilledArray m n G) (i : Fin m) : G :=
  ∑ j : Fin n, (A i j).getD 0

/-- Definitional unfolding of `rowEntrySum`. -/
lemma rowEntrySum_def [AddCommMonoid G] (A : PartiallyFilledArray m n G) (i : Fin m) :
    rowEntrySum A i = ∑ j : Fin n, (A i j).getD 0 := rfl

/-- The row entry sum of `ofMatrix M` at row `i` is `∑ j : Fin n, M i j`. -/
@[simp, grind =] lemma rowEntrySum_ofMatrix [AddCommMonoid G] (M : Fin m → Fin n → G) (i : Fin m) :
    rowEntrySum (ofMatrix M) i = ∑ j : Fin n, M i j := by simp [rowEntrySum]

/-- The sum of entries in column `j` of `A` (with empty cells contributing `0`). -/
def colEntrySum [AddCommMonoid G] (A : PartiallyFilledArray m n G) (j : Fin n) : G :=
  ∑ i : Fin m, (A i j).getD 0

/-- Definitional unfolding of `colEntrySum`. -/
lemma colEntrySum_def [AddCommMonoid G] (A : PartiallyFilledArray m n G) (j : Fin n) :
    colEntrySum A j = ∑ i : Fin m, (A i j).getD 0 := rfl

/-- The column entry sum of `ofMatrix M` at column `j` is `∑ i : Fin m, M i j`. -/
@[simp, grind =] lemma colEntrySum_ofMatrix [AddCommMonoid G] (M : Fin m → Fin n → G) (j : Fin n) :
    colEntrySum (ofMatrix M) j = ∑ i : Fin m, M i j := by simp [colEntrySum]

end ArrayOperations

/-! ### 3. Quasi-Heffter, Heffter, square Heffter, and rank-one predicates -/

section Predicates

section GroupPredicates

variable {m n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A partially filled `m × n` array `A` over a finite additive abelian group `G` is a
quasi-Heffter array `QH(m, n; h, k)` when every row has `h` filled cells, every column has `k`
filled cells, and the multiset of entries together with their negations equals `G \ {0}`. -/
def IsQuasiHeffterArray (A : PartiallyFilledArray m n G) (h k : ℕ) : Prop :=
  (∀ i : Fin m, rowFilledCount A i = h) ∧ (∀ j : Fin n, colFilledCount A j = k) ∧
    entries A + (entries A).map (- ·) = (Finset.univ.erase (0 : G)).val

/-- Definitional unfolding of `IsQuasiHeffterArray`. -/
lemma isQuasiHeffterArray_def (A : PartiallyFilledArray m n G) (h k : ℕ) :
    IsQuasiHeffterArray A h k =
      ((∀ i : Fin m, rowFilledCount A i = h) ∧ (∀ j : Fin n, colFilledCount A j = k) ∧
        entries A + (entries A).map (- ·) = (Finset.univ.erase (0 : G)).val) := rfl

/-- Characterization of `IsQuasiHeffterArray`. -/
@[simp, grind =] lemma isQuasiHeffterArray_iff {A : PartiallyFilledArray m n G} {h k : ℕ} :
    IsQuasiHeffterArray A h k ↔
      (∀ i : Fin m, rowFilledCount A i = h) ∧ (∀ j : Fin n, colFilledCount A j = k) ∧
        entries A + (entries A).map (- ·) = (Finset.univ.erase (0 : G)).val := Iff.rfl

/-- A partially filled `m × n` array `A` over `G` is a Heffter array `H(m, n; h, k)` when it is a
quasi-Heffter array `QH(m, n; h, k)` whose row sums and column sums all vanish. -/
def IsHeffterArray (A : PartiallyFilledArray m n G) (h k : ℕ) : Prop :=
  IsQuasiHeffterArray A h k ∧
    (∀ i : Fin m, rowEntrySum A i = 0) ∧ (∀ j : Fin n, colEntrySum A j = 0)

/-- Definitional unfolding of `IsHeffterArray`. -/
lemma isHeffterArray_def (A : PartiallyFilledArray m n G) (h k : ℕ) :
    IsHeffterArray A h k =
      (IsQuasiHeffterArray A h k ∧
        (∀ i : Fin m, rowEntrySum A i = 0) ∧ (∀ j : Fin n, colEntrySum A j = 0)) := rfl

/-- Characterization of `IsHeffterArray`. -/
@[simp, grind =] lemma isHeffterArray_iff {A : PartiallyFilledArray m n G} {h k : ℕ} :
    IsHeffterArray A h k ↔
      IsQuasiHeffterArray A h k ∧
        (∀ i : Fin m, rowEntrySum A i = 0) ∧ (∀ j : Fin n, colEntrySum A j = 0) := Iff.rfl

/-- Every Heffter array is in particular a quasi-Heffter array. -/
lemma IsHeffterArray.isQuasiHeffterArray {h k : ℕ} {A : PartiallyFilledArray m n G}
    (hA : IsHeffterArray A h k) : IsQuasiHeffterArray A h k := hA.1

/-- A totally filled rectangular Heffter array `H(m, n)`, i.e. `H(m, n; n, m)`. -/
def IsSquareHeffterArray (A : PartiallyFilledArray m n G) : Prop := IsHeffterArray A n m

/-- Definitional unfolding of `IsSquareHeffterArray`. -/
lemma isSquareHeffterArray_def (A : PartiallyFilledArray m n G) :
    IsSquareHeffterArray A = IsHeffterArray A n m := rfl

/-- Characterization of `IsSquareHeffterArray`. -/
@[simp, grind =] lemma isSquareHeffterArray_iff {A : PartiallyFilledArray m n G} :
    IsSquareHeffterArray A ↔ IsHeffterArray A n m := Iff.rfl

end GroupPredicates

/-- A totally filled `m × n` array `A` over a semiring `F` has rank one when it is a nonzero outer
product of a column vector `c : Fin m → F` and a row vector `X : Fin n → F`, i.e., there exist
`c : Fin m → F` and `X : Fin n → F` with `c i * X j ≠ 0` for some `(i, j)` such that
`A i j = some (c i * X j)` for all `(i, j)`. -/
def IsRankOne {m n : ℕ} {F : Type*} [Semiring F] (A : PartiallyFilledArray m n F) : Prop :=
  ∃ (c : Fin m → F) (X : Fin n → F),
    (∃ i : Fin m, ∃ j : Fin n, c i * X j ≠ 0) ∧ ∀ i j, A i j = some (c i * X j)

/-- Definitional unfolding of `IsRankOne`. -/
lemma isRankOne_def {m n : ℕ} {F : Type*} [Semiring F] (A : PartiallyFilledArray m n F) :
    IsRankOne A =
      (∃ (c : Fin m → F) (X : Fin n → F),
        (∃ i : Fin m, ∃ j : Fin n, c i * X j ≠ 0) ∧ ∀ i j, A i j = some (c i * X j)) :=
  rfl

/-- Characterization of `IsRankOne`. -/
@[simp, grind =] lemma isRankOne_iff {m n : ℕ} {F : Type*} [Semiring F]
    {A : PartiallyFilledArray m n F} :
    IsRankOne A ↔
      ∃ (c : Fin m → F) (X : Fin n → F),
        (∃ i : Fin m, ∃ j : Fin n, c i * X j ≠ 0) ∧ ∀ i j, A i j = some (c i * X j) :=
  Iff.rfl

/-- Matrix characterization of `IsRankOne (ofMatrix M)`. -/
lemma isRankOne_ofMatrix_iff {m n : ℕ} {F : Type*} [Semiring F] (M : Fin m → Fin n → F) :
    IsRankOne (ofMatrix M) ↔
      ∃ (c : Fin m → F) (X : Fin n → F),
        (∃ i : Fin m, ∃ j : Fin n, c i * X j ≠ 0) ∧ ∀ i j, M i j = c i * X j := by
  simp [IsRankOne]

/-- Every rank-one array has at least one nonzero filled entry. -/
lemma IsRankOne.exists_ne_zero {m n : ℕ} {F : Type*} [Semiring F]
    {A : PartiallyFilledArray m n F} (hA : IsRankOne A) :
    ∃ (i : Fin m) (j : Fin n) (x : F), A i j = some x ∧ x ≠ 0 := by
  rcases hA with ⟨c, X, ⟨i, j, hij⟩, hdef⟩
  exact ⟨i, j, c i * X j, hdef i j, hij⟩

/-- Every rank-one `m × n` array has positive dimensions `0 < m` and `0 < n`. -/
lemma IsRankOne.pos_dims {m n : ℕ} {F : Type*} [Semiring F]
    {A : PartiallyFilledArray m n F} (hA : IsRankOne A) : 0 < m ∧ 0 < n := by
  rcases hA with ⟨_, _, ⟨i, j, _⟩, _⟩
  exact ⟨i.pos, j.pos⟩

/-- The zero matrix never has rank one. -/
lemma not_isRankOne_zero {m n : ℕ} {F : Type*} [Semiring F] :
    ¬ IsRankOne (ofMatrix (0 : Fin m → Fin n → F)) := by
  rintro ⟨c, X, ⟨i, j, hij⟩, h0⟩
  exact hij (Option.some.inj (h0 i j)).symm

/-- Over a semiring with no zero divisors, `ofMatrix M` has rank one iff `M` is the outer product
of a nonzero column vector `c` and a nonzero row vector `X`. -/
lemma isRankOne_ofMatrix_iff_ne_zero {m n : ℕ} {F : Type*} [Semiring F] [NoZeroDivisors F]
    (M : Fin m → Fin n → F) :
    IsRankOne (ofMatrix M) ↔
      ∃ (c : Fin m → F) (X : Fin n → F), c ≠ 0 ∧ X ≠ 0 ∧ ∀ i j, M i j = c i * X j := by
  rw [isRankOne_ofMatrix_iff]
  constructor
  · rintro ⟨c, X, ⟨i, j, hij⟩, hM⟩
    exact ⟨c, X, fun hc ↦ hij (by simp [hc]), fun hX ↦ hij (by simp [hX]), hM⟩
  · rintro ⟨c, X, hc, hX, hM⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hX
    exact ⟨c, X, ⟨i, j, mul_ne_zero hi hj⟩, hM⟩

end Predicates

/-! ### 4. Structural theorems on quasi-Heffter and Heffter arrays -/

private lemma three_le_card_of_sum_eq_zero {G : Type*} [AddCommGroup G]
    {S : Finset G} (hpos : 0 < S.card) (h0 : (0 : G) ∉ S) (hneg : ∀ x ∈ S, -x ∉ S)
    (hsum : ∑ x ∈ S, x = 0) : 3 ≤ S.card := by
  classical
  by_contra! hlt
  have h12 : S.card = 1 ∨ S.card = 2 := by omega
  rcases h12 with hc1 | hc2
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.sum_singleton] at hsum; rw [hsum] at h0; exact h0 (Finset.mem_singleton_self 0)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
    rw [Finset.sum_pair hxy] at hsum
    have hyx : y = -x := eq_neg_of_add_eq_zero_right hsum
    apply hneg x (Finset.mem_insert_self x {y})
    rw [← hyx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)

section StructuralTheorems

variable {m n h k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : PartiallyFilledArray m n G}

/-- The total number of filled entries in a quasi-Heffter array `QH(m, n; h, k)` is `n * k`. -/
theorem IsQuasiHeffterArray.card_entries_eq (hA : IsQuasiHeffterArray A h k) :
    (entries A).card = n * k := by rw [card_entries_eq_sum_colFilledCount]; simp [hA.2.1]

/-- Counting filled cells by rows and by columns yields `m * h = n * k`. -/
theorem IsQuasiHeffterArray.mul_eq_mul (hA : IsQuasiHeffterArray A h k) : m * h = n * k := by
  have hrow : (entries A).card = m * h := by rw [card_entries_eq_sum_rowFilledCount]; simp [hA.1]
  exact hrow.symm.trans hA.card_entries_eq

/-- Any finite abelian group supporting a `QH(m, n; h, k)` has order `2 * n * k + 1`. -/
theorem IsQuasiHeffterArray.card_group_eq (hA : IsQuasiHeffterArray A h k) :
    Fintype.card G = 2 * n * k + 1 := by
  have hcard := congrArg Multiset.card hA.2.2
  rw [Multiset.card_add, Multiset.card_map, hA.card_entries_eq, Finset.card_val,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ] at hcard
  have htwo : 2 * n * k = n * k + n * k := by ring
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  omega

/-- The multiset of entries of a quasi-Heffter array has no duplicates. -/
theorem IsQuasiHeffterArray.nodup_entries (hA : IsQuasiHeffterArray A h k) : (entries A).Nodup := by
  have hnd : (entries A + (entries A).map (- ·)).Nodup := by
    rw [hA.2.2]; exact (Finset.univ.erase (0 : G)).nodup
  exact (Multiset.nodup_add.mp hnd).1

/-- Distinct filled cells of a quasi-Heffter array contain distinct group elements. -/
theorem IsQuasiHeffterArray.cell_inj (hA : IsQuasiHeffterArray A h k)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} {x : G}
    (h₁ : A i₁ j₁ = some x) (h₂ : A i₂ j₂ = some x) : i₁ = i₂ ∧ j₁ = j₂ :=
  Prod.ext_iff.mp (injective_of_nodup_filterMap hA.nodup_entries
    (Finset.mem_univ (i₁, j₁)) (Finset.mem_univ (i₂, j₂)) h₁ h₂)

/-- The identity `0 : G` never appears as an entry of a quasi-Heffter array. -/
theorem IsQuasiHeffterArray.zero_notMem_entrySet (hA : IsQuasiHeffterArray A h k) :
    (0 : G) ∉ entrySet A := by
  intro h0; rw [mem_entrySet_iff, ← mem_entries_iff] at h0
  have hmem : (0 : G) ∈ entries A + (entries A).map (- ·) := Multiset.mem_add.mpr (Or.inl h0)
  rw [hA.2.2] at hmem; exact Finset.notMem_erase (0 : G) Finset.univ hmem

/-- If `x` appears in a quasi-Heffter array, then `-x` does not appear in it. -/
theorem IsQuasiHeffterArray.neg_notMem_entrySet (hA : IsQuasiHeffterArray A h k) {x : G}
    (hx : x ∈ entrySet A) : -x ∉ entrySet A := by
  intro hnx; rw [mem_entrySet_iff, ← mem_entries_iff] at hx hnx
  have hnd : (entries A + (entries A).map (- ·)).Nodup := by
    rw [hA.2.2]; exact (Finset.univ.erase (0 : G)).nodup
  exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd).2.2
    hnx (Multiset.mem_map_of_mem (- ·) hx)

/-- Every nonzero element `x` of `G` satisfies `x ∈ entrySet A` or `-x ∈ entrySet A`. -/
theorem IsQuasiHeffterArray.mem_or_neg_mem (hA : IsQuasiHeffterArray A h k) {x : G}
    (hx : x ≠ 0) : x ∈ entrySet A ∨ -x ∈ entrySet A := by
  have hmem : x ∈ entries A + (entries A).map (- ·) := by
    rw [hA.2.2]; exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
  rcases Multiset.mem_add.mp hmem with h | h
  · exact Or.inl (mem_entrySet_iff.mpr (mem_entries_iff.mp h))
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp h
    rw [neg_neg]; exact Or.inr (mem_entrySet_iff.mpr (mem_entries_iff.mp hy))

/-- The union of `entrySet A` and `-entrySet A` is `G \ {0}`. -/
theorem IsQuasiHeffterArray.entrySet_union_neg (hA : IsQuasiHeffterArray A h k) :
    entrySet A ∪ (entrySet A).image (- ·) = Finset.univ.erase 0 := by
  ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro (hx | ⟨y, hy, rfl⟩)
    · rintro rfl; exact hA.zero_notMem_entrySet hx
    · intro hy0; rw [neg_eq_zero.mp hy0] at hy; exact hA.zero_notMem_entrySet hy
  · intro hx; rcases hA.mem_or_neg_mem hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨-x, h, neg_neg x⟩

/-- `entrySet A` and `-entrySet A` are disjoint. -/
theorem IsQuasiHeffterArray.disjoint_entrySet_neg (hA : IsQuasiHeffterArray A h k) :
    Disjoint (entrySet A) ((entrySet A).image (- ·)) := by
  rw [Finset.disjoint_left]; rintro x hx hnx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hnx; exact hA.neg_notMem_entrySet hy hx

/-- In a group of order `2 * n * k + 1`, an `(h, k)`-regular partially filled array is
quasi-Heffter if and only if every nonzero group element or its negation belongs to `entrySet A`. -/
theorem isQuasiHeffterArray_iff_mem_or_neg
    (hrow : ∀ i : Fin m, rowFilledCount A i = h) (hcol : ∀ j : Fin n, colFilledCount A j = k)
    (hcard : Fintype.card G = 2 * n * k + 1) :
    IsQuasiHeffterArray A h k ↔ ∀ x : G, x ≠ 0 → x ∈ entrySet A ∨ -x ∈ entrySet A := by
  refine ⟨fun hA _ hx ↦ hA.mem_or_neg_mem hx, fun hmem ↦ ⟨hrow, hcol, ?_⟩⟩
  set S : Finset G := entrySet A ∪ (entrySet A).image (- ·)
  have hsub : Finset.univ.erase (0 : G) ⊆ S := by
    intro x hx; rw [Finset.mem_erase] at hx
    rcases hmem x hx.1 with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-x, h, neg_neg x⟩)
  set nk : ℕ := n * k
  have hcard_entries : (entries A).card = nk := by
    rw [card_entries_eq_sum_colFilledCount]; simp [hcol, nk]
  have hcard_erase : (Finset.univ.erase (0 : G)).card = nk + nk := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ, hcard]
    dsimp [nk]; ring
  have hle_S : S.card ≤ (entrySet A).card + ((entrySet A).image (- ·)).card :=
    Finset.card_union_le _ _
  have hle_img : ((entrySet A).image (- ·)).card ≤ (entrySet A).card := Finset.card_image_le
  have hle_toFinset : (entrySet A).card ≤ (entries A).card :=
    Multiset.toFinset_card_le (entries A)
  have hcard_sub : (Finset.univ.erase (0 : G)).card ≤ S.card := Finset.card_le_card hsub
  have hS_eq : S = Finset.univ.erase (0 : G) :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hcard_entrySet : (entrySet A).card = (entries A).card := by omega
  have hnodup_entries : (entries A).Nodup := by
    rw [← Multiset.dedup_eq_self]
    exact Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) (le_of_eq hcard_entrySet.symm)
  have hdisj_fin : Disjoint (entrySet A) ((entrySet A).image (- ·)) := by
    have hunion : S.card + (entrySet A ∩ (entrySet A).image (- ·)).card =
        (entrySet A).card + ((entrySet A).image (- ·)).card :=
      Finset.card_union_add_card_inter (entrySet A) ((entrySet A).image (- ·))
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; omega
  have hdisj_ms : Disjoint (entries A) ((entries A).map (- ·)) := by
    rw [Multiset.disjoint_left]; intro x hx hnx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hnx
    exact Finset.disjoint_left.mp hdisj_fin (Multiset.mem_toFinset.mpr hx)
      (Finset.mem_image_of_mem (- ·) (Multiset.mem_toFinset.mpr hy))
  have hnodup_sum : (entries A + (entries A).map (- ·)).Nodup :=
    Multiset.nodup_add.mpr ⟨hnodup_entries, hnodup_entries.map neg_injective, hdisj_ms⟩
  rw [← Multiset.dedup_eq_self.mpr hnodup_sum]
  change ((entries A + (entries A).map (- ·)).toFinset).val = (Finset.univ.erase (0 : G)).val
  congr 1; ext x; simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map]
  rw [← hS_eq]; simp [S, entrySet]

private lemma nodup_rowEntries (hA : IsQuasiHeffterArray A h k) (i : Fin m) :
    (((Finset.univ : Finset (Fin n)).val.filterMap fun j ↦ A i j)).Nodup :=
  nodup_filterMap (Finset.univ : Finset (Fin n)).nodup fun _ _ _ _ _ h₁ h₂ ↦
    (hA.cell_inj h₁ h₂).2

private lemma nodup_colEntries (hA : IsQuasiHeffterArray A h k) (j : Fin n) :
    (((Finset.univ : Finset (Fin m)).val.filterMap fun i ↦ A i j)).Nodup :=
  nodup_filterMap (Finset.univ : Finset (Fin m)).nodup fun _ _ _ _ _ h₁ h₂ ↦
    (hA.cell_inj h₁ h₂).1

/-- Every row entry set of a `QH(m, n; h, k)` has cardinality `h`. -/
theorem IsQuasiHeffterArray.card_rowEntrySet (hA : IsQuasiHeffterArray A h k) (i : Fin m) :
    (rowEntrySet A i).card = h := by
  rw [rowEntrySet, Multiset.toFinset_card_of_nodup (nodup_rowEntries hA i), card_filterMap_eq]
  exact hA.1 i

/-- Every column entry set of a `QH(m, n; h, k)` has cardinality `k`. -/
theorem IsQuasiHeffterArray.card_colEntrySet (hA : IsQuasiHeffterArray A h k) (j : Fin n) :
    (colEntrySet A j).card = k := by
  rw [colEntrySet, Multiset.toFinset_card_of_nodup (nodup_colEntries hA j), card_filterMap_eq]
  exact hA.2.1 j

/-- Distinct rows of a quasi-Heffter array have disjoint entry sets. -/
theorem IsQuasiHeffterArray.disjoint_rowEntrySet (hA : IsQuasiHeffterArray A h k)
    {i₁ i₂ : Fin m} (hi : i₁ ≠ i₂) : Disjoint (rowEntrySet A i₁) (rowEntrySet A i₂) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨j₁, hj₁⟩ := mem_rowEntrySet_iff.mp hx₁; obtain ⟨j₂, hj₂⟩ := mem_rowEntrySet_iff.mp hx₂
  exact hi (hA.cell_inj hj₁ hj₂).1

/-- Distinct columns of a quasi-Heffter array have disjoint entry sets. -/
theorem IsQuasiHeffterArray.disjoint_colEntrySet (hA : IsQuasiHeffterArray A h k)
    {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) : Disjoint (colEntrySet A j₁) (colEntrySet A j₂) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨i₁, hi₁⟩ := mem_colEntrySet_iff.mp hx₁; obtain ⟨i₂, hi₂⟩ := mem_colEntrySet_iff.mp hx₂
  exact hj (hA.cell_inj hi₁ hi₂).2

/-- The entry set of a quasi-Heffter array is the union of its row entry sets. -/
theorem IsQuasiHeffterArray.biUnion_rowEntrySet (_hA : IsQuasiHeffterArray A h k) :
    Finset.univ.biUnion (rowEntrySet A) = entrySet A := by ext x; simp [Finset.mem_biUnion]

/-- The entry set of a quasi-Heffter array is the union of its column entry sets. -/
theorem IsQuasiHeffterArray.biUnion_colEntrySet (_hA : IsQuasiHeffterArray A h k) :
    Finset.univ.biUnion (colEntrySet A) = entrySet A := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_colEntrySet_iff, mem_entrySet_iff]
  exact exists_comm

/-- The sum of elements in each row entry set of a Heffter array is `0`. -/
theorem IsHeffterArray.sum_rowEntrySet (hA : IsHeffterArray A h k) (i : Fin m) :
    ∑ x ∈ rowEntrySet A i, x = 0 := by
  have hval : (rowEntrySet A i).val =
      (Finset.univ : Finset (Fin n)).val.filterMap fun j ↦ A i j :=
    Multiset.dedup_eq_self.mpr (nodup_rowEntries hA.1 i)
  rw [Finset.sum_eq_multiset_sum, hval, Multiset.map_id', sum_filterMap_eq]; exact hA.2.1 i

/-- The sum of elements in each column entry set of a Heffter array is `0`. -/
theorem IsHeffterArray.sum_colEntrySet (hA : IsHeffterArray A h k) (j : Fin n) :
    ∑ x ∈ colEntrySet A j, x = 0 := by
  have hval : (colEntrySet A j).val =
      (Finset.univ : Finset (Fin m)).val.filterMap fun i ↦ A i j :=
    Multiset.dedup_eq_self.mpr (nodup_colEntries hA.1 j)
  rw [Finset.sum_eq_multiset_sum, hval, Multiset.map_id', sum_filterMap_eq]; exact hA.2.2 j

/-- In any non-empty Heffter array (`0 < n` and `0 < k`), both `h` and `k` are at least `3`. -/
theorem IsHeffterArray.three_le_of_pos (hA : IsHeffterArray A h k) (hn : 0 < n) (hk : 0 < k) :
    3 ≤ h ∧ 3 ≤ k := by
  have hmul : m * h = n * k := hA.1.mul_eq_mul
  have hnk : 0 < n * k := Nat.mul_pos hn hk
  have hm : 0 < m := Nat.pos_of_mul_pos_right (hmul ▸ hnk)
  have hh : 0 < h := Nat.pos_of_mul_pos_left (hmul ▸ hnk)
  let i₀ : Fin m := ⟨0, hm⟩; let j₀ : Fin n := ⟨0, hn⟩
  refine ⟨?_, ?_⟩
  · rw [← hA.1.card_rowEntrySet i₀]
    exact three_le_card_of_sum_eq_zero (by rw [hA.1.card_rowEntrySet]; exact hh)
      (fun h0 ↦ hA.1.zero_notMem_entrySet (rowEntrySet_subset_entrySet A i₀ h0))
      (fun x hx hnx ↦ hA.1.neg_notMem_entrySet (rowEntrySet_subset_entrySet A i₀ hx)
        (rowEntrySet_subset_entrySet A i₀ hnx)) (hA.sum_rowEntrySet i₀)
  · rw [← hA.1.card_colEntrySet j₀]
    exact three_le_card_of_sum_eq_zero (by rw [hA.1.card_colEntrySet]; exact hk)
      (fun h0 ↦ hA.1.zero_notMem_entrySet (colEntrySet_subset_entrySet A j₀ h0))
      (fun x hx hnx ↦ hA.1.neg_notMem_entrySet (colEntrySet_subset_entrySet A j₀ hx)
        (colEntrySet_subset_entrySet A j₀ hnx)) (hA.sum_colEntrySet j₀)

end StructuralTheorems

/-! ### 5. Orderings, partial sums, cycle permutations, and compatibility -/

section OrderingsAndCycles

private lemma finRotate_pow_apply {n : ℕ} (t : ℕ) (i : Fin n) :
    have := i.neZero
    ((finRotate n ^ t) i) = i + ⟨t % n, Nat.mod_lt t i.pos⟩ := by
  have := i.neZero
  induction t with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply, Nat.zero_mod]; ext; simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply]; ext
    simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Nat.mod_add_mod]
    rw [Nat.add_assoc]

private lemma finRotate_pow_self {n : ℕ} (i : Fin n) : (finRotate n ^ n) i = i := by
  have := i.neZero; rw [finRotate_pow_apply]; ext; simp

section SetOrderings

variable {G : Type*}

/-- A linear ordering of a finite subset `S : Finset G`, represented as `Fin S.card ≃ S`. -/
abbrev SetOrdering (S : Finset G) : Type _ := Fin S.card ≃ S

/-- Definitional unfolding of `SetOrdering`. -/
lemma setOrdering_def (S : Finset G) : SetOrdering S = (Fin S.card ≃ S) := rfl

/-- The `(r.val + 1)`-th partial sum of an ordering `e : SetOrdering S`. -/
def partialSum [AddCommMonoid G] {S : Finset G} (e : SetOrdering S) (r : Fin S.card) : G :=
  ∑ i ∈ Finset.Iic r, (e i).1

/-- Definitional unfolding of `partialSum`. -/
lemma partialSum_def [AddCommMonoid G] {S : Finset G} (e : SetOrdering S) (r : Fin S.card) :
    partialSum e r = ∑ i ∈ Finset.Iic r, (e i).1 := rfl

/-- The final partial sum of `e : SetOrdering S` equals `∑ x ∈ S, x`. -/
lemma partialSum_eq_sum [AddCommMonoid G] {S : Finset G} (e : SetOrdering S)
    {r : Fin S.card} (hr : r.val + 1 = S.card) : partialSum e r = ∑ x ∈ S, x := by
  have hIic : Finset.Iic r = Finset.univ := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega
  rw [partialSum, hIic]
  exact (Fintype.sum_equiv e _ (fun x ↦ (x : G)) fun _ ↦ rfl).trans
    (Finset.sum_coe_sort S fun x ↦ x)

/-- An ordering `e : SetOrdering S` is simple when all its partial sums `partialSum e` are
pairwise distinct. -/
def IsSimpleOrdering [AddCommMonoid G] {S : Finset G} (e : SetOrdering S) : Prop :=
  Function.Injective (partialSum e)

/-- Definitional unfolding of `IsSimpleOrdering`. -/
lemma isSimpleOrdering_def [AddCommMonoid G] {S : Finset G} (e : SetOrdering S) :
    IsSimpleOrdering e = Function.Injective (partialSum e) := rfl

/-- Characterization of `IsSimpleOrdering`. -/
@[simp, grind =] lemma isSimpleOrdering_iff [AddCommMonoid G] {S : Finset G}
    {e : SetOrdering S} : IsSimpleOrdering e ↔ Function.Injective (partialSum e) := Iff.rfl

/-- For a simple ordering `e` with `a < b`, `partialSum e b - partialSum e a ≠ 0`. -/
theorem IsSimpleOrdering.sub_ne_zero [AddCommGroup G] {S : Finset G}
    {e : SetOrdering S} (he : IsSimpleOrdering e) (_hsum : ∑ x ∈ S, x = 0)
    {a b : Fin S.card} (hab : a < b) : partialSum e b - partialSum e a ≠ 0 :=
  _root_.sub_ne_zero.mpr (he.ne hab.ne.symm)

/-- For a simple ordering `e` with `a < b`, `partialSum e a - partialSum e b ≠ 0`. -/
theorem IsSimpleOrdering.sub_ne_zero_symm [AddCommGroup G] {S : Finset G}
    {e : SetOrdering S} (he : IsSimpleOrdering e) (_hsum : ∑ x ∈ S, x = 0)
    {a b : Fin S.card} (hab : a < b) : partialSum e a - partialSum e b ≠ 0 :=
  _root_.sub_ne_zero.mpr (he.ne hab.ne)

/-- An ordering `e` over an additive group is simple iff every proper difference of partial sums
is nonzero. -/
theorem isSimpleOrdering_iff_sub_ne_zero [AddCommGroup G] {S : Finset G} (e : SetOrdering S) :
    IsSimpleOrdering e ↔ ∀ a b : Fin S.card, a < b → partialSum e b - partialSum e a ≠ 0 := by
  refine ⟨fun he a b hab ↦ _root_.sub_ne_zero.mpr (he.ne hab.ne.symm), fun h a b hab ↦ ?_⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact False.elim (h a b hlt (_root_.sub_eq_zero.mpr hab.symm))
  · rfl
  · exact False.elim (h b a hgt (_root_.sub_eq_zero.mpr hab))

/-- For a simple zero-sum ordering `e`, every proper prefix sum (`r.val + 1 < S.card`) is
nonzero. -/
theorem IsSimpleOrdering.partialSum_ne_zero [AddCommGroup G] {S : Finset G}
    {e : SetOrdering S} (he : IsSimpleOrdering e) (hsum : ∑ x ∈ S, x = 0)
    {r : Fin S.card} (hr : r.val + 1 < S.card) : partialSum e r ≠ 0 := by
  have hS : 0 < S.card := lt_trans (Nat.succ_pos _) hr
  let lastIdx : Fin S.card := ⟨S.card - 1, Nat.sub_lt hS zero_lt_one⟩
  have hlast : partialSum e lastIdx = 0 :=
    (partialSum_eq_sum e (Nat.sub_add_cancel hS)).trans hsum
  have hne : r ≠ lastIdx := fun heq ↦ by
    have hv := congrArg Fin.val heq; simp only [lastIdx] at hv; omega
  rw [← hlast]; exact he.ne hne

/-- The cyclic permutation on `S` induced by `e : SetOrdering S`. -/
def cyclePerm {S : Finset G} (e : SetOrdering S) : Equiv.Perm S :=
  e.permCongr (finRotate S.card)

/-- Evaluation of `cyclePerm e` at `x : S`. -/
@[simp] lemma cyclePerm_apply {S : Finset G} (e : SetOrdering S) (x : S) :
    cyclePerm e x = e (finRotate S.card (e.symm x)) := rfl

/-- Evaluation of `(cyclePerm e).symm` at `x : S`. -/
@[simp] lemma cyclePerm_symm_apply {S : Finset G} (e : SetOrdering S) (x : S) :
    (cyclePerm e).symm x = e ((finRotate S.card).symm (e.symm x)) := rfl

private lemma cyclePerm_pow_apply {S : Finset G} (e : SetOrdering S) (t : ℕ) (x : S) :
    (cyclePerm e ^ t) x = e ((finRotate S.card ^ t) (e.symm x)) := by
  induction t with | zero => simp | succ t ih => simp [pow_succ', Equiv.Perm.mul_apply, ih]

/-- All elements of `S` lie in a single cycle of `cyclePerm e`. -/
@[simp] lemma cyclePerm_sameCycle {S : Finset G} (e : SetOrdering S) (x y : S) :
    (cyclePerm e).SameCycle x y := by
  have := (e.symm x).neZero
  refine ⟨((e.symm y - e.symm x).1 : ℤ), ?_⟩
  rw [zpow_natCast, cyclePerm_pow_apply, finRotate_pow_apply]
  have hfin : (⟨(e.symm y - e.symm x).1 % S.card, Nat.mod_lt _ (e.symm x).pos⟩ : Fin S.card) =
      e.symm y - e.symm x := Fin.ext (Nat.mod_eq_of_lt (e.symm y - e.symm x).isLt)
  rw [hfin, add_sub_cancel, Equiv.apply_symm_apply]

/-- Every element of `S` has minimal period `S.card` under `cyclePerm e`. -/
@[simp] lemma minimalPeriod_cyclePerm {S : Finset G} (e : SetOrdering S) (x : S) :
    Function.minimalPeriod (cyclePerm e) x = S.card := by
  have hpos : 0 < S.card := (e.symm x).pos
  have hper : Function.IsPeriodicPt (cyclePerm e) S.card x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, cyclePerm_pow_apply,
      finRotate_pow_self, Equiv.apply_symm_apply]
  refine Nat.dvd_antisymm hper.minimalPeriod_dvd ?_
  have hm_pos : 0 < Function.minimalPeriod (cyclePerm e) x :=
    Function.minimalPeriod_pos_of_mem_periodicPts ((cyclePerm e).injective.mem_periodicPts x)
  have hm_le : Function.minimalPeriod (cyclePerm e) x ≤ S.card :=
    Nat.le_of_dvd hpos hper.minimalPeriod_dvd
  by_contra hne
  have hlt : Function.minimalPeriod (cyclePerm e) x < S.card :=
    lt_of_le_of_ne hm_le fun heq ↦ hne (heq ▸ dvd_refl S.card)
  have hm_eq := Function.isPeriodicPt_minimalPeriod (cyclePerm e) x
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, cyclePerm_pow_apply,
    finRotate_pow_apply] at hm_eq
  have := (e.symm x).neZero
  have hm_eq' : e.symm x + ⟨Function.minimalPeriod (cyclePerm e) x % S.card, Nat.mod_lt _ hpos⟩ =
      e.symm x + 0 := by simpa using e.injective (hm_eq.trans (e.apply_symm_apply x).symm)
  have hv : (⟨Function.minimalPeriod (cyclePerm e) x % S.card, Nat.mod_lt _ hpos⟩ :
      Fin S.card).val = (0 : Fin S.card).val := congrArg Fin.val (add_left_cancel hm_eq')
  simp only [Fin.val_zero] at hv; rw [Nat.mod_eq_of_lt hlt] at hv; omega

/-- Summing along the full `S.card`-step orbit of `cyclePerm e` yields `∑ y ∈ S, y`. -/
@[simp] lemma sum_cyclePerm_orbit [AddCommMonoid G] {S : Finset G} (e : SetOrdering S) (x : S) :
    ∑ t : Fin S.card, ((cyclePerm e ^ t.val) x).1 = ∑ y ∈ S, y := by
  have := (e.symm x).neZero
  have hterm : ∀ t : Fin S.card,
      ((cyclePerm e ^ t.val) x).1 = (e (Equiv.addLeft (e.symm x) t)).1 := fun t ↦ by
    rw [cyclePerm_pow_apply, finRotate_pow_apply]; congr 2; ext; simp [Nat.mod_eq_of_lt t.isLt]
  simp_rw [hterm]
  rw [Equiv.sum_comp (Equiv.addLeft (e.symm x)) fun i ↦ (e i).1]
  exact (Fintype.sum_equiv e _ (fun y ↦ (y : G)) fun _ ↦ rfl).trans
    (Finset.sum_coe_sort S fun y ↦ y)

end SetOrderings

private lemma mem_of_mem_biUnion {ι G : Type*} [Fintype ι] [DecidableEq G]
    (B : ι → Finset G) {S : Finset G} (hU : Finset.univ.biUnion B = S)
    {x : G} (hx : x ∈ S) : ∃ i : ι, x ∈ B i := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Eq.mp (congrArg (x ∈ ·) hU.symm) hx)
  exact ⟨i, hi⟩

section PartitionPerms

variable {ι G : Type*} [Fintype ι] [DecidableEq G] {S : Finset G}
  (B : ι → Finset G) (hU : Finset.univ.biUnion B = S)

/-- Pointwise action on `S` of a family of block permutations `π` over a covering `B`. -/
noncomputable def partitionFun (π : ∀ i : ι, Equiv.Perm (B i)) (x : S) : S :=
  let hEx := Finset.mem_biUnion.mp (Eq.mp (congrArg (x.1 ∈ ·) hU.symm) x.2)
  let y := π (Classical.choose hEx) ⟨x.1, (Classical.choose_spec hEx).2⟩
  ⟨y.1, Eq.mp (congrArg (y.1 ∈ ·) hU) (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, y.2⟩)⟩

private lemma coe_partitionFun_of_mem (hD : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (π : ∀ i : ι, Equiv.Perm (B i)) {x : S} {i : ι} (hx : x.1 ∈ B i) :
    (partitionFun B hU π x).1 = (π i ⟨x.1, hx⟩).1 := by
  dsimp only [partitionFun]
  set hEx := Finset.mem_biUnion.mp (Eq.mp (congrArg (x.1 ∈ ·) hU.symm) x.2)
  obtain rfl : Classical.choose hEx = i :=
    hD.eq (Finset.not_disjoint_iff.mpr ⟨x.1, (Classical.choose_spec hEx).2, hx⟩)
  rfl

/-- Left inverse property for `partitionFun`. -/
lemma partitionFun_left_inv (hD : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (π : ∀ i : ι, Equiv.Perm (B i)) :
    Function.LeftInverse (partitionFun B hU fun i ↦ (π i).symm) (partitionFun B hU π) := by
  intro x; obtain ⟨i, hx⟩ := mem_of_mem_biUnion B hU x.2; ext
  have h1 := coe_partitionFun_of_mem B hU hD π hx
  have hmem : (partitionFun B hU π x).1 ∈ B i := h1 ▸ (π i ⟨x.1, hx⟩).2
  rw [coe_partitionFun_of_mem B hU hD (fun j ↦ (π j).symm) hmem]
  have hsub : (⟨(partitionFun B hU π x).1, hmem⟩ : B i) = π i ⟨x.1, hx⟩ := Subtype.ext h1
  rw [hsub, Equiv.symm_apply_apply]

/-- Assemble local permutations on the blocks of a disjoint `Finset.biUnion` partition into a
single permutation on the union. -/
noncomputable def partitionPerm (hD : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (π : ∀ i : ι, Equiv.Perm (B i)) : Equiv.Perm S where
  toFun := partitionFun B hU π
  invFun := partitionFun B hU fun i ↦ (π i).symm
  left_inv := partitionFun_left_inv B hU hD π
  right_inv := partitionFun_left_inv B hU hD fun i ↦ (π i).symm

/-- Value of `partitionPerm B hU hD π x` when `x.1 ∈ B i`. -/
lemma coe_partitionPerm_apply_of_mem (hD : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (π : ∀ i : ι, Equiv.Perm (B i)) {x : S} {i : ι} (hx : x.1 ∈ B i) :
    (partitionPerm B hU hD π x).1 = (π i ⟨x.1, hx⟩).1 :=
  coe_partitionFun_of_mem B hU hD π hx

private lemma partitionPerm_apply (hD : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (π : ∀ i : ι, Equiv.Perm (B i)) (x : S) :
    partitionPerm B hU hD π x = partitionFun B hU π x := rfl

private lemma partitionPerm_mem_iff (hD : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (π : ∀ i : ι, Equiv.Perm (B i)) (x : S) (i : ι) :
    (partitionPerm B hU hD π x).1 ∈ B i ↔ x.1 ∈ B i := by
  rw [partitionPerm_apply]; constructor
  · intro hpx; obtain ⟨i₀, hx₀⟩ := mem_of_mem_biUnion B hU x.2
    rw [coe_partitionFun_of_mem B hU hD π hx₀] at hpx
    obtain rfl : i₀ = i :=
      by_contra fun hne ↦ Finset.disjoint_left.mp (hD hne) (π i₀ ⟨x.1, hx₀⟩).2 hpx
    exact hx₀
  · intro hx; rw [coe_partitionFun_of_mem B hU hD π hx]; exact (π i ⟨x.1, hx⟩).2

private lemma partitionPerm_pow_apply (hD : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (π : ∀ i : ι, Equiv.Perm (B i)) {x : S} {i : ι} (hx : x.1 ∈ B i) (t : ℕ) :
    ((partitionPerm B hU hD π ^ t) x).1 = (((π i) ^ t) ⟨x.1, hx⟩).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, partitionPerm_apply]
    have hmem : ((partitionPerm B hU hD π ^ t) x).1 ∈ B i := ih ▸ (((π i) ^ t) ⟨x.1, hx⟩).2
    rw [coe_partitionFun_of_mem B hU hD π hmem]; congr 2; exact Subtype.ext ih

private lemma minimalPeriod_partitionPerm (hD : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (π : ∀ i : ι, Equiv.Perm (B i)) {x : S} {i : ι} (hx : x.1 ∈ B i) :
    Function.minimalPeriod (partitionPerm B hU hD π) x =
      Function.minimalPeriod (π i) ⟨x.1, hx⟩ := by
  have hper : ∀ t : ℕ, Function.IsPeriodicPt (partitionPerm B hU hD π) t x ↔
      Function.IsPeriodicPt (π i) t ⟨x.1, hx⟩ := fun t ↦ by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, Subtype.ext_iff,
      partitionPerm_pow_apply B hU hD π hx t]
  exact Nat.dvd_antisymm
    ((hper _).mpr (Function.isPeriodicPt_minimalPeriod (π i) ⟨x.1, hx⟩)).minimalPeriod_dvd
    ((hper _).mp
      (Function.isPeriodicPt_minimalPeriod (partitionPerm B hU hD π) x)).minimalPeriod_dvd

end PartitionPerms

section RowAndColPerms

variable {m n h k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : PartiallyFilledArray m n G}

/-- The row permutation on `entrySet A` assembled from row orderings `ωR`. -/
noncomputable def rowPerm (hA : IsQuasiHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i)) : Equiv.Perm (entrySet A) :=
  partitionPerm (rowEntrySet A) hA.biUnion_rowEntrySet
    (fun _ _ hij ↦ hA.disjoint_rowEntrySet hij) (fun i ↦ cyclePerm (ωR i))

/-- Value of `rowPerm hA ωR x` in `G` when `x.1 ∈ rowEntrySet A i`. -/
lemma coe_rowPerm_apply_of_mem (hA : IsQuasiHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i)) {x : entrySet A} {i : Fin m}
    (hx : x.1 ∈ rowEntrySet A i) : (rowPerm hA ωR x).1 = (cyclePerm (ωR i) ⟨x.1, hx⟩).1 :=
  coe_partitionFun_of_mem (rowEntrySet A) hA.biUnion_rowEntrySet
    (fun _ _ hij ↦ hA.disjoint_rowEntrySet hij) (fun j ↦ cyclePerm (ωR j)) hx

/-- Value of `(rowPerm hA ωR).symm x` in `G` when `x.1 ∈ rowEntrySet A i`. -/
lemma coe_rowPerm_symm_apply_of_mem (hA : IsQuasiHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i)) {x : entrySet A} {i : Fin m}
    (hx : x.1 ∈ rowEntrySet A i) :
    ((rowPerm hA ωR).symm x).1 = ((cyclePerm (ωR i)).symm ⟨x.1, hx⟩).1 :=
  coe_partitionFun_of_mem (rowEntrySet A) hA.biUnion_rowEntrySet
    (fun _ _ hij ↦ hA.disjoint_rowEntrySet hij) (fun j ↦ (cyclePerm (ωR j)).symm) hx

/-- `rowPerm hA ωR` preserves membership in each row entry set. -/
lemma rowPerm_mem_rowEntrySet_iff (hA : IsQuasiHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i)) (x : entrySet A) (i : Fin m) :
    (rowPerm hA ωR x).1 ∈ rowEntrySet A i ↔ x.1 ∈ rowEntrySet A i :=
  partitionPerm_mem_iff (rowEntrySet A) hA.biUnion_rowEntrySet
    (fun _ _ hij ↦ hA.disjoint_rowEntrySet hij) (fun j ↦ cyclePerm (ωR j)) x i

/-- Every element of `entrySet A` has minimal period `h` under `rowPerm hA ωR`. -/
@[simp] lemma minimalPeriod_rowPerm (hA : IsQuasiHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i)) (x : entrySet A) :
    Function.minimalPeriod (rowPerm hA ωR) x = h := by
  obtain ⟨i, hx⟩ := mem_of_mem_biUnion (rowEntrySet A) hA.biUnion_rowEntrySet x.2
  rw [rowPerm, minimalPeriod_partitionPerm (rowEntrySet A) hA.biUnion_rowEntrySet
    (fun _ _ hij ↦ hA.disjoint_rowEntrySet hij) (fun j ↦ cyclePerm (ωR j)) hx,
    minimalPeriod_cyclePerm, hA.card_rowEntrySet i]

/-- Summing along the `h`-step `rowPerm` orbit in a Heffter array yields `0`. -/
lemma sum_rowPerm_orbit (hA : IsHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i)) (x : entrySet A) :
    ∑ t : Fin h, ((rowPerm hA.1 ωR ^ t.val) x).1 = 0 := by
  obtain ⟨i, hx⟩ := mem_of_mem_biUnion (rowEntrySet A) hA.1.biUnion_rowEntrySet x.2
  have hterm : ∀ t : Fin h,
      ((rowPerm hA.1 ωR ^ t.val) x).1 = ((cyclePerm (ωR i) ^ t.val) ⟨x.1, hx⟩).1 :=
    fun t ↦ partitionPerm_pow_apply (rowEntrySet A) hA.1.biUnion_rowEntrySet
      (fun _ _ hij ↦ hA.1.disjoint_rowEntrySet hij) (fun j ↦ cyclePerm (ωR j)) hx t.val
  simp_rw [hterm]
  have heq : h = (rowEntrySet A i).card := (hA.1.card_rowEntrySet i).symm
  rw [Fintype.sum_equiv (finCongr heq)
    (fun t : Fin h ↦ ((cyclePerm (ωR i) ^ t.val) ⟨x.1, hx⟩).1)
    (fun t : Fin (rowEntrySet A i).card ↦ ((cyclePerm (ωR i) ^ t.val) ⟨x.1, hx⟩).1)
    (fun _ ↦ rfl), sum_cyclePerm_orbit, hA.sum_rowEntrySet i]

/-- The column permutation on `entrySet A` assembled from column orderings `ωC`. -/
noncomputable def colPerm (hA : IsQuasiHeffterArray A h k)
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j)) : Equiv.Perm (entrySet A) :=
  partitionPerm (colEntrySet A) hA.biUnion_colEntrySet
    (fun _ _ hij ↦ hA.disjoint_colEntrySet hij) (fun j ↦ cyclePerm (ωC j))

/-- Value of `colPerm hA ωC x` in `G` when `x.1 ∈ colEntrySet A j`. -/
lemma coe_colPerm_apply_of_mem (hA : IsQuasiHeffterArray A h k)
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j)) {x : entrySet A} {j : Fin n}
    (hx : x.1 ∈ colEntrySet A j) : (colPerm hA ωC x).1 = (cyclePerm (ωC j) ⟨x.1, hx⟩).1 :=
  coe_partitionFun_of_mem (colEntrySet A) hA.biUnion_colEntrySet
    (fun _ _ hij ↦ hA.disjoint_colEntrySet hij) (fun i ↦ cyclePerm (ωC i)) hx

/-- Value of `(colPerm hA ωC).symm x` in `G` when `x.1 ∈ colEntrySet A j`. -/
lemma coe_colPerm_symm_apply_of_mem (hA : IsQuasiHeffterArray A h k)
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j)) {x : entrySet A} {j : Fin n}
    (hx : x.1 ∈ colEntrySet A j) :
    ((colPerm hA ωC).symm x).1 = ((cyclePerm (ωC j)).symm ⟨x.1, hx⟩).1 :=
  coe_partitionFun_of_mem (colEntrySet A) hA.biUnion_colEntrySet
    (fun _ _ hij ↦ hA.disjoint_colEntrySet hij) (fun i ↦ (cyclePerm (ωC i)).symm) hx

/-- `colPerm hA ωC` preserves membership in each column entry set. -/
lemma colPerm_mem_colEntrySet_iff (hA : IsQuasiHeffterArray A h k)
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j)) (x : entrySet A) (j : Fin n) :
    (colPerm hA ωC x).1 ∈ colEntrySet A j ↔ x.1 ∈ colEntrySet A j :=
  partitionPerm_mem_iff (colEntrySet A) hA.biUnion_colEntrySet
    (fun _ _ hij ↦ hA.disjoint_colEntrySet hij) (fun i ↦ cyclePerm (ωC i)) x j

/-- Every element of `entrySet A` has minimal period `k` under `colPerm hA ωC`. -/
@[simp] lemma minimalPeriod_colPerm (hA : IsQuasiHeffterArray A h k)
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j)) (x : entrySet A) :
    Function.minimalPeriod (colPerm hA ωC) x = k := by
  obtain ⟨j, hx⟩ := mem_of_mem_biUnion (colEntrySet A) hA.biUnion_colEntrySet x.2
  rw [colPerm, minimalPeriod_partitionPerm (colEntrySet A) hA.biUnion_colEntrySet
    (fun _ _ hij ↦ hA.disjoint_colEntrySet hij) (fun i ↦ cyclePerm (ωC i)) hx,
    minimalPeriod_cyclePerm, hA.card_colEntrySet j]

/-- Summing along the `k`-step `colPerm` orbit in a Heffter array yields `0`. -/
lemma sum_colPerm_orbit (hA : IsHeffterArray A h k)
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j)) (x : entrySet A) :
    ∑ t : Fin k, ((colPerm hA.1 ωC ^ t.val) x).1 = 0 := by
  obtain ⟨j, hx⟩ := mem_of_mem_biUnion (colEntrySet A) hA.1.biUnion_colEntrySet x.2
  have hterm : ∀ t : Fin k,
      ((colPerm hA.1 ωC ^ t.val) x).1 = ((cyclePerm (ωC j) ^ t.val) ⟨x.1, hx⟩).1 :=
    fun t ↦ partitionPerm_pow_apply (colEntrySet A) hA.1.biUnion_colEntrySet
      (fun _ _ hij ↦ hA.1.disjoint_colEntrySet hij) (fun i ↦ cyclePerm (ωC i)) hx t.val
  simp_rw [hterm]
  have heq : k = (colEntrySet A j).card := (hA.1.card_colEntrySet j).symm
  rw [Fintype.sum_equiv (finCongr heq)
    (fun t : Fin k ↦ ((cyclePerm (ωC j) ^ t.val) ⟨x.1, hx⟩).1)
    (fun t : Fin (colEntrySet A j).card ↦ ((cyclePerm (ωC j) ^ t.val) ⟨x.1, hx⟩).1)
    (fun _ ↦ rfl), sum_cyclePerm_orbit, hA.sum_colEntrySet j]

end RowAndColPerms

/-- A permutation `σ : Equiv.Perm α` is a single cycle on `α` when every two elements of `α` lie
in the same cycle of `σ`. -/
def IsSingleCycle {α : Type*} (σ : Equiv.Perm α) : Prop := ∀ a b : α, σ.SameCycle a b

/-- Definitional unfolding of `IsSingleCycle`. -/
lemma isSingleCycle_def {α : Type*} (σ : Equiv.Perm α) :
    IsSingleCycle σ = ∀ a b : α, σ.SameCycle a b := rfl

/-- Characterization of `IsSingleCycle`. -/
@[simp, grind =] lemma isSingleCycle_iff {α : Type*} {σ : Equiv.Perm α} :
    IsSingleCycle σ ↔ ∀ a b : α, σ.SameCycle a b := Iff.rfl

/-- If some point `x : α` has minimal period `Fintype.card α` under `σ`, then `σ` is a single
cycle on `α`. -/
theorem isSingleCycle_of_minimalPeriod_eq_card {α : Type*} [Fintype α] {σ : Equiv.Perm α}
    (x : α) (hx : Function.minimalPeriod σ x = Fintype.card α) : IsSingleCycle σ := by
  suffices h : ∀ y : α, σ.SameCycle x y from fun a b ↦ (h a).symm.trans (h b)
  intro y
  let f : Fin (Function.minimalPeriod σ x) → α := fun t ↦ (σ ^ t.val) x
  have hinj : Function.Injective f := fun t₁ t₂ ht ↦ Fin.ext
    (Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := x) t₁.isLt t₂.isLt
      (by simpa [f, Equiv.Perm.coe_pow] using ht))
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin, hx]⟩
  obtain ⟨t, rfl⟩ := hbij.surjective y
  exact ⟨(t.val : ℤ), by simp [f]⟩

/-- Every point of a single-cycle permutation `σ` on a finite type has minimal period
`Fintype.card α`. -/
theorem IsSingleCycle.minimalPeriod_eq_card {α : Type*} [Fintype α] {σ : Equiv.Perm α}
    (hσ : IsSingleCycle σ) (x : α) : Function.minimalPeriod σ x = Fintype.card α := by
  classical
  refine le_antisymm Function.minimalPeriod_le_card ?_
  have hsub : Finset.univ ⊆ Finset.univ.image
      (fun t : Fin (Function.minimalPeriod σ x) ↦ (σ ^ t.val) x) := by
    intro y _; obtain ⟨m, rfl⟩ := (hσ x y).exists_nat_pow_eq
    have hp : 0 < Function.minimalPeriod σ x :=
      Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
    refine Finset.mem_image.mpr ⟨⟨m % Function.minimalPeriod σ x, Nat.mod_lt m hp⟩,
      Finset.mem_univ _, ?_⟩
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq]
  calc Fintype.card α = (Finset.univ : Finset α).card := Finset.card_univ.symm
    _ ≤ (Finset.univ.image
          (fun t : Fin (Function.minimalPeriod σ x) ↦ (σ ^ t.val) x)).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (Function.minimalPeriod σ x))).card := Finset.card_image_le
    _ = Function.minimalPeriod σ x := Finset.card_fin _

/-- On a nonempty finite type `α`, `σ` is a single cycle iff some point has minimal period
`Fintype.card α`. -/
theorem isSingleCycle_iff_exists_minimalPeriod_eq_card {α : Type*} [Fintype α] [Nonempty α]
    (σ : Equiv.Perm α) :
    IsSingleCycle σ ↔ ∃ x : α, Function.minimalPeriod σ x = Fintype.card α := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  exact ⟨fun hσ ↦ ⟨x₀, hσ.minimalPeriod_eq_card x₀⟩,
    fun ⟨x, hx⟩ ↦ isSingleCycle_of_minimalPeriod_eq_card x hx⟩

/-- On a nonempty finite type `α`, `σ` is a single cycle iff every point has minimal period
`Fintype.card α`. -/
theorem isSingleCycle_iff_minimalPeriod_eq_card {α : Type*} [Fintype α] [Nonempty α]
    (σ : Equiv.Perm α) :
    IsSingleCycle σ ↔ ∀ x : α, Function.minimalPeriod σ x = Fintype.card α := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  exact ⟨fun hσ x ↦ hσ.minimalPeriod_eq_card x,
    fun h ↦ isSingleCycle_of_minimalPeriod_eq_card x₀ (h x₀)⟩

/-- Two permutations `ωr, ωc` of `S` are compatible when their composition `ωc * ωr` is a single
cycle on `S`. -/
def IsCompatibleOrdering {G : Type*} {S : Finset G} (ωr ωc : Equiv.Perm S) : Prop :=
  IsSingleCycle (ωc * ωr)

/-- Definitional unfolding of `IsCompatibleOrdering`. -/
lemma isCompatibleOrdering_def {G : Type*} {S : Finset G} (ωr ωc : Equiv.Perm S) :
    IsCompatibleOrdering ωr ωc = IsSingleCycle (ωc * ωr) := rfl

/-- Characterization of `IsCompatibleOrdering`. -/
@[simp, grind =] lemma isCompatibleOrdering_iff {G : Type*} {S : Finset G}
    {ωr ωc : Equiv.Perm S} : IsCompatibleOrdering ωr ωc ↔ IsSingleCycle (ωc * ωr) := Iff.rfl

/-- Compatibility of `ωr` and `ωc` is symmetric (`ωc * ωr` is a single cycle iff `ωr * ωc` is). -/
lemma isCompatibleOrdering_comm {G : Type*} {S : Finset G} (ωr ωc : Equiv.Perm S) :
    IsCompatibleOrdering ωr ωc ↔ IsCompatibleOrdering ωc ωr := by
  have hconj : ∀ π₁ π₂ : Equiv.Perm S, IsSingleCycle (π₂ * π₁) → IsSingleCycle (π₁ * π₂) := by
    intro π₁ π₂ h a b
    obtain ⟨n, hn⟩ := h (π₁.symm a) (π₁.symm b)
    have hsemi : SemiconjBy π₁ (π₂ * π₁) (π₁ * π₂) := by simp [SemiconjBy, mul_assoc]
    have hpow := congrArg (fun f : Equiv.Perm S ↦ f (π₁.symm a)) (hsemi.zpow_right n).eq.symm
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at hpow
    exact ⟨n, by rw [hpow, hn, Equiv.apply_symm_apply]⟩
  exact ⟨hconj ωr ωc, hconj ωc ωr⟩

/-- Equivalence between `ι` and a finset `S` realized as the image of an injective map `f`. -/
noncomputable def equivOfInjectiveImage {ι G : Type*}
    (f : ι → G) (hf : Function.Injective f) (S : Finset G)
    (hS : ∀ x : G, x ∈ S ↔ ∃ i : ι, f i = x) : ι ≃ S where
  toFun i := ⟨f i, (hS (f i)).mpr ⟨i, rfl⟩⟩
  invFun x := Classical.choose ((hS x.1).mp x.2)
  left_inv i := hf (Classical.choose_spec ((hS (f i)).mp ((hS (f i)).mpr ⟨i, rfl⟩)))
  right_inv x := Subtype.ext (Classical.choose_spec ((hS x.1).mp x.2))

section MatrixOrderings

variable {m n : ℕ} {G : Type*} [DecidableEq G]

/-- Cardinality of `rowEntrySet (ofMatrix M) i` for a row-injective matrix `M`. -/
lemma card_rowEntrySet_ofMatrix (M : Fin m → Fin n → G) (i : Fin m)
    (hM : Function.Injective (M i)) : (rowEntrySet (ofMatrix M) i).card = n := by
  have himg : rowEntrySet (ofMatrix M) i = Finset.univ.image (M i) := by ext x; simp
  rw [himg, Finset.card_image_of_injective _ hM, Finset.card_fin]

/-- Cardinality of `colEntrySet (ofMatrix M) j` for a column-injective matrix `M`. -/
lemma card_colEntrySet_ofMatrix (M : Fin m → Fin n → G) (j : Fin n)
    (hM : Function.Injective fun i : Fin m ↦ M i j) : (colEntrySet (ofMatrix M) j).card = m := by
  have himg : colEntrySet (ofMatrix M) j = Finset.univ.image fun i : Fin m ↦ M i j := by
    ext x; simp
  rw [himg, Finset.card_image_of_injective _ hM, Finset.card_fin]

/-- The natural left-to-right ordering of row `i` of a row-injective matrix `M`. -/
noncomputable def naturalRowOrdering (M : Fin m → Fin n → G) (i : Fin m)
    (hM : Function.Injective (M i)) : SetOrdering (rowEntrySet (ofMatrix M) i) :=
  (finCongr (card_rowEntrySet_ofMatrix M i hM)).trans
    (equivOfInjectiveImage (M i) hM (rowEntrySet (ofMatrix M) i)
      fun x ↦ by simp [mem_rowEntrySet_iff])

/-- Evaluation of `naturalRowOrdering M i hM` at `r`. -/
@[simp] lemma coe_naturalRowOrdering_apply (M : Fin m → Fin n → G) (i : Fin m)
    (hM : Function.Injective (M i)) (r : Fin (rowEntrySet (ofMatrix M) i).card) :
    (naturalRowOrdering M i hM r).1 = M i (finCongr (card_rowEntrySet_ofMatrix M i hM) r) := rfl

/-- Evaluation of `(naturalRowOrdering M i hM).symm` on `M i j`. -/
@[simp] lemma naturalRowOrdering_symm_apply (M : Fin m → Fin n → G) (i : Fin m)
    (hM : Function.Injective (M i)) (j : Fin n) (hj : M i j ∈ rowEntrySet (ofMatrix M) i) :
    (naturalRowOrdering M i hM).symm ⟨M i j, hj⟩ =
      (finCongr (card_rowEntrySet_ofMatrix M i hM)).symm j := by
  apply (naturalRowOrdering M i hM).injective
  rw [Equiv.apply_symm_apply]; ext; rw [coe_naturalRowOrdering_apply, Equiv.apply_symm_apply]

/-- The reverse (right-to-left) ordering of row `i` of a row-injective matrix `M`. -/
noncomputable def reverseRowOrdering (M : Fin m → Fin n → G) (i : Fin m)
    (hM : Function.Injective (M i)) : SetOrdering (rowEntrySet (ofMatrix M) i) :=
  ((finCongr (card_rowEntrySet_ofMatrix M i hM)).trans Fin.revPerm).trans
    (equivOfInjectiveImage (M i) hM (rowEntrySet (ofMatrix M) i)
      fun x ↦ by simp [mem_rowEntrySet_iff])

/-- Evaluation of `reverseRowOrdering M i hM` at `r`. -/
@[simp] lemma coe_reverseRowOrdering_apply (M : Fin m → Fin n → G) (i : Fin m)
    (hM : Function.Injective (M i)) (r : Fin (rowEntrySet (ofMatrix M) i).card) :
    (reverseRowOrdering M i hM r).1 =
      M i (Fin.rev (finCongr (card_rowEntrySet_ofMatrix M i hM) r)) := rfl

/-- Evaluation of `(reverseRowOrdering M i hM).symm` on `M i j`. -/
@[simp] lemma reverseRowOrdering_symm_apply (M : Fin m → Fin n → G) (i : Fin m)
    (hM : Function.Injective (M i)) (j : Fin n) (hj : M i j ∈ rowEntrySet (ofMatrix M) i) :
    (reverseRowOrdering M i hM).symm ⟨M i j, hj⟩ =
      (finCongr (card_rowEntrySet_ofMatrix M i hM)).symm (Fin.rev j) := by
  apply (reverseRowOrdering M i hM).injective
  rw [Equiv.apply_symm_apply]; ext
  rw [coe_reverseRowOrdering_apply, Equiv.apply_symm_apply, Fin.rev_rev]

/-- The natural top-to-bottom ordering of column `j` of a column-injective matrix `M`. -/
noncomputable def naturalColOrdering (M : Fin m → Fin n → G) (j : Fin n)
    (hM : Function.Injective fun i : Fin m ↦ M i j) : SetOrdering (colEntrySet (ofMatrix M) j) :=
  (finCongr (card_colEntrySet_ofMatrix M j hM)).trans
    (equivOfInjectiveImage (fun i : Fin m ↦ M i j) hM (colEntrySet (ofMatrix M) j)
      fun x ↦ by simp [mem_colEntrySet_iff])

/-- Evaluation of `naturalColOrdering M j hM` at `r`. -/
@[simp] lemma coe_naturalColOrdering_apply (M : Fin m → Fin n → G) (j : Fin n)
    (hM : Function.Injective fun i : Fin m ↦ M i j)
    (r : Fin (colEntrySet (ofMatrix M) j).card) :
    (naturalColOrdering M j hM r).1 = M (finCongr (card_colEntrySet_ofMatrix M j hM) r) j := rfl

/-- Evaluation of `(naturalColOrdering M j hM).symm` on `M i j`. -/
@[simp] lemma naturalColOrdering_symm_apply (M : Fin m → Fin n → G) (j : Fin n)
    (hM : Function.Injective fun i : Fin m ↦ M i j) (i : Fin m)
    (hi : M i j ∈ colEntrySet (ofMatrix M) j) :
    (naturalColOrdering M j hM).symm ⟨M i j, hi⟩ =
      (finCongr (card_colEntrySet_ofMatrix M j hM)).symm i := by
  apply (naturalColOrdering M j hM).injective
  rw [Equiv.apply_symm_apply]; ext; rw [coe_naturalColOrdering_apply, Equiv.apply_symm_apply]

end MatrixOrderings

/-- The finset of filled column indices in row `i` of `A`. -/
def filledRowCols {m n : ℕ} {G : Type*} (A : PartiallyFilledArray m n G) (i : Fin m) :
    Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (A i j).isSome

/-- The finset of filled row indices in column `j` of `A`. -/
def filledColRows {m n : ℕ} {G : Type*} (A : PartiallyFilledArray m n G) (j : Fin n) :
    Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (A i j).isSome

/-- The `(r.val + 1)`-th left-to-right partial sum of the filled entries in row `i` of `A`. -/
noncomputable def rowNaturalPartialSum {m n : ℕ} {G : Type*} [AddCommMonoid G]
    (A : PartiallyFilledArray m n G) (i : Fin m) (r : Fin (rowFilledCount A i)) : G :=
  ∑ t ∈ Finset.Iic r, (A i ((filledRowCols A i).orderEmbOfFin rfl t)).getD 0

/-- The `(r.val + 1)`-th top-to-bottom partial sum of the filled entries in column `j` of `A`. -/
noncomputable def colNaturalPartialSum {m n : ℕ} {G : Type*} [AddCommMonoid G]
    (A : PartiallyFilledArray m n G) (j : Fin n) (r : Fin (colFilledCount A j)) : G :=
  ∑ t ∈ Finset.Iic r, (A ((filledColRows A j).orderEmbOfFin rfl t) j).getD 0

/-- A partially filled array `A` is globally simple when the natural left-to-right row partial
sums and natural top-to-bottom column partial sums are injective in every row and every column. -/
def IsGloballySimple {m n : ℕ} {G : Type*} [AddCommMonoid G]
    (A : PartiallyFilledArray m n G) : Prop :=
  (∀ i : Fin m, Function.Injective (rowNaturalPartialSum A i)) ∧
    (∀ j : Fin n, Function.Injective (colNaturalPartialSum A j))

/-- Definitional unfolding of `IsGloballySimple`. -/
lemma isGloballySimple_def {m n : ℕ} {G : Type*} [AddCommMonoid G]
    (A : PartiallyFilledArray m n G) :
    IsGloballySimple A =
      ((∀ i : Fin m, Function.Injective (rowNaturalPartialSum A i)) ∧
        (∀ j : Fin n, Function.Injective (colNaturalPartialSum A j))) := rfl

/-- Characterization of `IsGloballySimple`. -/
@[simp, grind =] lemma isGloballySimple_iff {m n : ℕ} {G : Type*} [AddCommMonoid G]
    {A : PartiallyFilledArray m n G} :
    IsGloballySimple A ↔
      (∀ i : Fin m, Function.Injective (rowNaturalPartialSum A i)) ∧
        (∀ j : Fin n, Function.Injective (colNaturalPartialSum A j)) := Iff.rfl

private lemma injective_univ_partialSum_iff {k c₁ c₂ : ℕ} {G : Type*} [AddCommMonoid G]
    (v : Fin k → G) (F : Finset (Fin k)) (hF : F = Finset.univ)
    (hc₁ : F.card = c₁) (hc₂ : c₂ = k)
    (g : Fin c₂ → G) (hg : ∀ r : Fin c₂, g r = v (finCongr hc₂ r)) :
    Function.Injective (fun r : Fin c₁ ↦ ∑ t ∈ Finset.Iic r, v (F.orderEmbOfFin hc₁ t)) ↔
      Function.Injective (fun r : Fin c₂ ↦ ∑ t ∈ Finset.Iic r, g t) := by
  have hcF : c₁ = k := hc₁.symm.trans (by rw [hF, Finset.card_univ, Fintype.card_fin])
  have hemb : F.orderEmbOfFin hc₁ = (finCongr hcF : Fin c₁ → Fin k) :=
    (Finset.orderEmbOfFin_unique hc₁ (fun _ ↦ hF ▸ Finset.mem_univ _)
      (fun _ _ hab ↦ hab)).symm
  let e : Fin c₁ ≃ Fin c₂ := (finCongr hcF).trans (finCongr hc₂).symm
  have hsum : ∀ r : Fin c₁, (∑ t ∈ Finset.Iic r, v (F.orderEmbOfFin hc₁ t)) =
      ∑ t ∈ Finset.Iic (e r), g t := by
    intro r; rw [hemb]
    refine Finset.sum_bij (fun t _ ↦ e t) (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ e.injective h)
      (fun s hs ↦ ⟨e.symm s, ?_, e.apply_symm_apply s⟩) (fun t _ ↦ ?_)
    · rw [Finset.mem_Iic, Fin.le_def] at ht ⊢; exact ht
    · rw [Finset.mem_Iic, Fin.le_def] at hs ⊢; exact hs
    · rw [hg]; rfl
  rw [(show (fun r : Fin c₁ ↦ ∑ t ∈ Finset.Iic r, v (F.orderEmbOfFin hc₁ t)) =
    (fun r : Fin c₂ ↦ ∑ t ∈ Finset.Iic r, g t) ∘ e from funext hsum), Equiv.injective_comp]

/-- For a matrix `M` with injective rows and columns, `ofMatrix M` is globally simple iff all
natural row orderings and natural column orderings are simple. -/
theorem isGloballySimple_ofMatrix_iff {m n : ℕ} {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (M : Fin m → Fin n → G)
    (hR : ∀ i : Fin m, Function.Injective (M i))
    (hC : ∀ j : Fin n, Function.Injective fun i : Fin m ↦ M i j) :
    IsGloballySimple (ofMatrix M) ↔
      (∀ i : Fin m, IsSimpleOrdering (naturalRowOrdering M i (hR i))) ∧
        (∀ j : Fin n, IsSimpleOrdering (naturalColOrdering M j (hC j))) := by
  have hrow : ∀ i : Fin m,
      Function.Injective (rowNaturalPartialSum (ofMatrix M) i) ↔
        IsSimpleOrdering (naturalRowOrdering M i (hR i)) := fun i ↦
    injective_univ_partialSum_iff (M i) (filledRowCols (ofMatrix M) i)
      (by ext j; simp [filledRowCols]) rfl (card_rowEntrySet_ofMatrix M i (hR i))
      (fun r ↦ (naturalRowOrdering M i (hR i) r).1)
      (fun r ↦ coe_naturalRowOrdering_apply M i (hR i) r)
  have hcol : ∀ j : Fin n,
      Function.Injective (colNaturalPartialSum (ofMatrix M) j) ↔
        IsSimpleOrdering (naturalColOrdering M j (hC j)) := fun j ↦
    injective_univ_partialSum_iff (fun i ↦ M i j) (filledColRows (ofMatrix M) j)
      (by ext i; simp [filledColRows]) rfl (card_colEntrySet_ofMatrix M j (hC j))
      (fun r ↦ (naturalColOrdering M j (hC j) r).1)
      (fun r ↦ coe_naturalColOrdering_apply M j (hC j) r)
  simp_rw [isGloballySimple_iff, hrow, hcol]

end OrderingsAndCycles

end HeffterArray
