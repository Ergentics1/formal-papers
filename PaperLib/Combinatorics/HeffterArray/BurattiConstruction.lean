module

public import PaperLib.Combinatorics.HeffterArray.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Dinitz--Mattern Compatible Orderings and Buratti's Rank-One Heffter Arrays

Combinatorial compatibility of row and column cycle permutations via the Dinitz--Mattern
construction and Buratti's rank-one globally simple Heffter arrays over finite fields of odd
order `2 * m * n + 1`.

## Main declarations

- **Dinitz--Mattern compatible orderings**: `dmRowStep`, `dmRowStep_def`, `dmRowStep_apply`,
  `dmRowStep_symm_apply`, `dmColStep`, `dmColStep_def`, `dmColStep_apply`,
  `dmColStep_symm_apply`, `isSingleCycle_dmColStep_mul_dmRowStep`,
  `row_injective_of_uncurry_injective`, `col_injective_of_uncurry_injective`,
  `dinitzMatternRowOrderings`, `dinitzMatternRowOrderings_def`,
  `dinitzMatternRowOrderings_of_lt`, `dinitzMatternRowOrderings_of_not_lt`,
  `dinitzMatternRowOrderings_zero`, `biUnion_rowEntrySet_ofMatrix`,
  `disjoint_rowEntrySet_ofMatrix`, `biUnion_colEntrySet_ofMatrix`,
  `disjoint_colEntrySet_ofMatrix`, `matrixRowPerm`, `coe_matrixRowPerm_apply_of_mem`,
  `matrixColPerm`, `coe_matrixColPerm_apply_of_mem`, `matrixRowPerm_eq_rowPerm`,
  `matrixColPerm_eq_colPerm`, `dinitzMattern_isCompatibleOrdering`,
  `natural_isCompatibleOrdering`.
- **Buratti's finite-field construction**: `burattiMatrix`, `burattiMatrix_def`,
  `burattiMatrix_apply`, `burattiArray`, `burattiArray_def`, `burattiArray_apply`,
  `burattiMatrix_row_injective`, `burattiMatrix_col_injective`, `burattiMatrix_injective`,
  `burattiMatrix_ne_neg`, `burattiArray_isRankOne`, `burattiArray_isQuasiHeffterArray`,
  `burattiArray_isSquareHeffterArray`, `burattiArray_isGloballySimple`,
  `exists_orderOf_eq_of_card_eq`, `witnessEps31`, `witnessXi31`,
  `burattiWitness_isSquareHeffterArray`, `burattiWitness_isRankOne`,
  `burattiWitness_isGloballySimple`.

## Source correspondence

- Dinitz--Mattern compatible ordering theorem for rectangular arrays (Dinitz--Mattern 2017).
- Buratti's rank-one globally simple Heffter array construction over finite fields (Buratti
  2023).
-/

@[expose] public section

namespace HeffterArray

/-! ### 1. Dinitz--Mattern compatible ordering theorem -/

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

private lemma finRotate_zpow_self (n : ℕ) [NeZero n] :
    (finRotate n ^ (n : ℤ) : Equiv.Perm (Fin n)) = 1 := by
  ext i
  rw [zpow_natCast, finRotate_pow_apply]
  simp [Nat.mod_self]

private lemma finCongr_finRotate {a b : ℕ} (h : a = b) (j : Fin b) :
    finCongr h (finRotate a ((finCongr h).symm j)) = finRotate b j := by
  subst h; rfl

private lemma fin_rev_finRotate_rev {n : ℕ} (j : Fin n) :
    Fin.rev (finRotate n (Fin.rev j)) = (finRotate n).symm j := by
  have hn : 0 < n := j.pos
  have : NeZero n := ⟨hn.ne'⟩
  apply (finRotate n).eq_symm_apply.mpr
  rw [finRotate_apply, finRotate_apply]
  ext
  simp only [Fin.val_rev, Fin.val_add, Fin.coe_ofNat_eq_mod]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
  · simp
  · rw [Nat.mod_eq_of_lt hn1]
    by_cases hj : j.val = 0
    · rw [hj, Nat.zero_add, Nat.sub_add_cancel hn, Nat.mod_self, Nat.zero_add,
        Nat.sub_add_cancel hn, Nat.mod_self]
    · have h1 : n - (j.val + 1) + 1 = n - j.val := by omega
      rw [h1, Nat.mod_eq_of_lt (Nat.sub_lt hn (Nat.pos_of_ne_zero hj))]
      have h2 : n - (n - j.val + 1) + 1 = j.val := by omega
      rw [h2, Nat.mod_eq_of_lt j.isLt]

/-- The row-step permutation on `Fin m × Fin n` in the Dinitz--Mattern construction: rotating
rows `0, ..., m - ℓ - 1` forward by `+1` and rows `m - ℓ, ..., m - 1` backward by `-1`. -/
def dmRowStep (m n ℓ : ℕ) : Equiv.Perm (Fin m × Fin n) where
  toFun p := (p.1, if p.1.val < m - ℓ then finRotate n p.2 else (finRotate n).symm p.2)
  invFun p := (p.1, if p.1.val < m - ℓ then (finRotate n).symm p.2 else finRotate n p.2)
  left_inv p := by
    rcases p with ⟨i, j⟩
    dsimp only
    split_ifs <;> simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨i, j⟩
    dsimp only
    split_ifs <;> simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Definitional unfolding of `dmRowStep`. -/
lemma dmRowStep_def (m n ℓ : ℕ) (p : Fin m × Fin n) :
    dmRowStep m n ℓ p =
      (p.1, if p.1.val < m - ℓ then finRotate n p.2 else (finRotate n).symm p.2) := rfl

/-- Evaluation of `dmRowStep m n ℓ` at `(i, j)`. -/
@[simp, grind =]
lemma dmRowStep_apply (m n ℓ : ℕ) (i : Fin m) (j : Fin n) :
    dmRowStep m n ℓ (i, j) =
      (i, if i.val < m - ℓ then finRotate n j else (finRotate n).symm j) := rfl

/-- Evaluation of `(dmRowStep m n ℓ).symm` at `(i, j)`. -/
@[simp]
lemma dmRowStep_symm_apply (m n ℓ : ℕ) (i : Fin m) (j : Fin n) :
    (dmRowStep m n ℓ).symm (i, j) =
      (i, if i.val < m - ℓ then (finRotate n).symm j else finRotate n j) := rfl

/-- The column-step permutation on `Fin m × Fin n` in the Dinitz--Mattern construction: advancing
each column downward by `+1` modulo `m`. -/
def dmColStep (m n : ℕ) : Equiv.Perm (Fin m × Fin n) :=
  Equiv.prodCongr (finRotate m) (Equiv.refl (Fin n))

/-- Definitional unfolding of `dmColStep`. -/
lemma dmColStep_def (m n : ℕ) :
    dmColStep m n = Equiv.prodCongr (finRotate m) (Equiv.refl (Fin n)) := rfl

/-- Evaluation of `dmColStep m n` at `(i, j)`. -/
@[simp, grind =]
lemma dmColStep_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    dmColStep m n (i, j) = (finRotate m i, j) := rfl

/-- Evaluation of `(dmColStep m n).symm` at `(i, j)`. -/
@[simp]
lemma dmColStep_symm_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    (dmColStep m n).symm (i, j) = ((finRotate m).symm i, j) := rfl

private def dmShift (m ℓ k : ℕ) : ℤ :=
  if k ≤ m - ℓ then (k : ℤ) else 2 * ((m - ℓ : ℕ) : ℤ) - (k : ℤ)

private lemma dmShift_zero (m ℓ : ℕ) : dmShift m ℓ 0 = 0 := by
  simp [dmShift]

private lemma dmShift_succ_of_lt {m ℓ k : ℕ} (hk : k < m - ℓ) :
    dmShift m ℓ (k + 1) = dmShift m ℓ k + 1 := by
  simp only [dmShift]
  split_ifs <;> omega

private lemma dmShift_succ_of_ge {m ℓ k : ℕ} (hk : ¬ k < m - ℓ) :
    dmShift m ℓ (k + 1) = dmShift m ℓ k - 1 := by
  simp only [dmShift]
  split_ifs <;> omega

private lemma dmShift_self {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    dmShift m ℓ m = (m : ℤ) - 2 * (ℓ : ℤ) := by
  have hsub : ((m - ℓ : ℕ) : ℤ) = (m : ℤ) - (ℓ : ℤ) := Nat.cast_sub hℓ
  simp only [dmShift]
  split_ifs <;> omega

private lemma dmProd_pow_apply {m n ℓ : ℕ} (hm : 0 < m) (k : ℕ) (hk : k ≤ m) (j₀ : Fin n) :
    ((dmColStep m n * dmRowStep m n ℓ) ^ k) (⟨0, hm⟩, j₀) =
      (⟨k % m, Nat.mod_lt k hm⟩, (finRotate n ^ dmShift m ℓ k) j₀) := by
  induction k with
  | zero => simp [dmShift_zero]
  | succ k ih =>
    have hk_lt : k < m := hk
    have hprev := ih (Nat.le_of_lt hk_lt)
    rw [pow_succ', Equiv.Perm.mul_apply, hprev, Equiv.Perm.mul_apply, dmRowStep_apply,
      dmColStep_apply]
    have hmod : (⟨k % m, Nat.mod_lt k hm⟩ : Fin m) = ⟨k, hk_lt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hk_lt)
    rw [hmod]
    ext1
    · have : NeZero m := ⟨hm.ne'⟩
      rw [finRotate_apply]
      ext
      simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
    · dsimp only
      split_ifs with hlt
      · rw [dmShift_succ_of_lt hlt, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      · rw [dmShift_succ_of_ge hlt, sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        rfl

private lemma prod_zpow_row_fiber {m n : ℕ} (i₀ : Fin m)
    (π : Equiv.Perm (Fin m × Fin n)) (f : Equiv.Perm (Fin n))
    (hstep : ∀ j₀ : Fin n, π (i₀, j₀) = (i₀, f j₀)) :
    ∀ (t : ℤ) (j₀ : Fin n), (π ^ t) (i₀, j₀) = (i₀, (f ^ t) j₀) := by
  have hnat : ∀ (g : Equiv.Perm (Fin m × Fin n)) (h : Equiv.Perm (Fin n)),
      (∀ j₀ : Fin n, g (i₀, j₀) = (i₀, h j₀)) →
      ∀ (k : ℕ) (j₀ : Fin n), (g ^ k) (i₀, j₀) = (i₀, (h ^ k) j₀) := by
    intro g h hg k
    induction k with
    | zero => intro j₀; rfl
    | succ k ih =>
      intro j₀
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hg, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hinv : ∀ j₀ : Fin n, π⁻¹ (i₀, j₀) = (i₀, f⁻¹ j₀) := by
    intro j₀
    apply π.injective
    change π (π.symm (i₀, j₀)) = π (i₀, f.symm j₀)
    rw [Equiv.apply_symm_apply, hstep, Equiv.apply_symm_apply]
  intro t j₀
  cases t with
  | ofNat k => exact hnat π f hstep k j₀
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc]
    exact hnat π⁻¹ f⁻¹ hinv (k + 1) j₀

/-- The Dinitz--Mattern grid permutation `dmColStep m n * dmRowStep m n ℓ` is a single `m * n`-cycle
on `Fin m × Fin n` whenever `0 < m`, `0 < n`, `ℓ ≤ m`, and `Nat.Coprime (m - 2 * ℓ).natAbs n`. -/
theorem isSingleCycle_dmColStep_mul_dmRowStep {m n ℓ : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hℓ : ℓ ≤ m)
    (hcop : Nat.Coprime (m - 2 * (ℓ : ℤ)).natAbs n) :
    IsSingleCycle (dmColStep m n * dmRowStep m n ℓ) := by
  rw [isSingleCycle_iff]
  have : NeZero n := ⟨hn.ne'⟩
  set σ : Equiv.Perm (Fin m × Fin n) := dmColStep m n * dmRowStep m n ℓ
  set d : ℤ := (m : ℤ) - 2 * (ℓ : ℤ)
  have hm_step : ∀ j₀ : Fin n,
      (σ ^ (m : ℤ)) (⟨0, hm⟩, j₀) = (⟨0, hm⟩, (finRotate n ^ d) j₀) := by
    intro j₀
    rw [zpow_natCast, dmProd_pow_apply hm m le_rfl j₀, dmShift_self hℓ]
    simp [Nat.mod_self, d]
  have hfib : ∀ (t : ℤ) (j₀ : Fin n),
      (σ ^ ((m : ℤ) * t)) (⟨0, hm⟩, j₀) = (⟨0, hm⟩, ((finRotate n ^ d) ^ t) j₀) := by
    intro t j₀
    rw [zpow_mul]
    exact prod_zpow_row_fiber ⟨0, hm⟩ (σ ^ (m : ℤ)) (finRotate n ^ d) hm_step t j₀
  have hbez : d * Int.gcdA d n + (n : ℤ) * Int.gcdB d n = 1 := by
    have hg := Int.gcd_eq_gcd_ab d n
    have hgcd : Int.gcd d n = 1 := hcop
    omega
  have hrow0 : ∀ j : Fin n, σ.SameCycle (⟨0, hm⟩, ⟨0, hn⟩) (⟨0, hm⟩, j) := by
    intro j
    refine ⟨(m : ℤ) * (Int.gcdA d n * (j.val : ℤ)), ?_⟩
    rw [hfib, ← zpow_mul]
    have hexp : d * (Int.gcdA d n * (j.val : ℤ)) =
        (j.val : ℤ) + (n : ℤ) * (-Int.gcdB d n * (j.val : ℤ)) := by
      linear_combination (j.val : ℤ) * hbez
    rw [hexp, zpow_add, zpow_mul, finRotate_zpow_self n, one_zpow, mul_one,
      zpow_natCast, finRotate_pow_apply]
    ext
    · rfl
    · simp [Nat.mod_eq_of_lt j.isLt]
  have hreach : ∀ p : Fin m × Fin n, σ.SameCycle (⟨0, hm⟩, ⟨0, hn⟩) p := by
    rintro ⟨i, j⟩
    let j₀ : Fin n := (finRotate n ^ (-dmShift m ℓ i.val)) j
    refine (hrow0 j₀).trans ⟨(i.val : ℤ), ?_⟩
    rw [zpow_natCast, dmProd_pow_apply hm i.val (Nat.le_of_lt i.isLt) j₀]
    ext
    · simp [Nat.mod_eq_of_lt i.isLt]
    · dsimp only [j₀]
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
  intro a b
  exact (hreach a).symm.trans (hreach b)

private lemma isSingleCycle_of_equiv {α β : Type*} (e : α ≃ β)
    {σ : Equiv.Perm α} {τ : Equiv.Perm β} (hconj : ∀ p : α, τ (e p) = e (σ p))
    (hσ : IsSingleCycle σ) : IsSingleCycle τ := by
  have hnat : ∀ (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β),
      (∀ p : α, π₂ (e p) = e (π₁ p)) →
      ∀ (k : ℕ) (p : α), (π₂ ^ k) (e p) = e ((π₁ ^ k) p) := by
    intro π₁ π₂ h k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [pow_succ', Equiv.Perm.mul_apply, ih, h, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hinv : ∀ p : α, τ⁻¹ (e p) = e (σ⁻¹ p) := by
    intro p
    apply τ.injective
    change τ (τ.symm (e p)) = τ (e (σ.symm p))
    rw [Equiv.apply_symm_apply, hconj, Equiv.apply_symm_apply]
  intro x y
  obtain ⟨k, hk⟩ := hσ (e.symm x) (e.symm y)
  refine ⟨k, ?_⟩
  rw [← e.apply_symm_apply x]
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hk ⊢
    rw [hnat σ τ hconj n (e.symm x), hk, e.apply_symm_apply]
  | negSucc n =>
    rw [zpow_negSucc]
    rw [zpow_negSucc] at hk
    rw [← inv_pow]
    rw [← inv_pow] at hk
    rw [hnat σ⁻¹ τ⁻¹ hinv (n + 1) (e.symm x), hk, e.apply_symm_apply]

/-- Row-injectivity of a cell-injective matrix `M : Fin m → Fin n → G`. -/
lemma row_injective_of_uncurry_injective {m n : ℕ} {G : Type*}
    (M : Fin m → Fin n → G) (hinj : Function.Injective (Function.uncurry M)) (i : Fin m) :
    Function.Injective (M i) :=
  fun _ _ h ↦ (Prod.ext_iff.mp (hinj (show Function.uncurry M (i, _) =
    Function.uncurry M (i, _) from h))).2

/-- Column-injectivity of a cell-injective matrix `M : Fin m → Fin n → G`. -/
lemma col_injective_of_uncurry_injective {m n : ℕ} {G : Type*}
    (M : Fin m → Fin n → G) (hinj : Function.Injective (Function.uncurry M)) (j : Fin n) :
    Function.Injective fun i : Fin m ↦ M i j :=
  fun _ _ h ↦ (Prod.ext_iff.mp (hinj (show Function.uncurry M (_, j) =
    Function.uncurry M (_, j) from h))).1

/-- The Dinitz--Mattern row orderings for a cell-injective `m × n` matrix `M` with parameter `ℓ`:
rows `0, ..., m - ℓ - 1` take the natural left-to-right ordering and rows `m - ℓ, ..., m - 1` take
the reverse right-to-left ordering. -/
noncomputable def dinitzMatternRowOrderings {m n : ℕ} {G : Type*} [DecidableEq G]
    (M : Fin m → Fin n → G) (hinj : Function.Injective (Function.uncurry M))
    (ℓ : ℕ) (i : Fin m) : SetOrdering (rowEntrySet (ofMatrix M) i) :=
  if i.val < m - ℓ then
    naturalRowOrdering M i (row_injective_of_uncurry_injective M hinj i)
  else
    reverseRowOrdering M i (row_injective_of_uncurry_injective M hinj i)

/-- Definitional unfolding of `dinitzMatternRowOrderings`. -/
lemma dinitzMatternRowOrderings_def {m n : ℕ} {G : Type*} [DecidableEq G]
    (M : Fin m → Fin n → G) (hinj : Function.Injective (Function.uncurry M))
    (ℓ : ℕ) (i : Fin m) :
    dinitzMatternRowOrderings M hinj ℓ i =
      if i.val < m - ℓ then
        naturalRowOrdering M i (row_injective_of_uncurry_injective M hinj i)
      else
        reverseRowOrdering M i (row_injective_of_uncurry_injective M hinj i) := rfl

/-- Evaluation of `dinitzMatternRowOrderings` on upper rows (`i.val < m - ℓ`). -/
@[simp]
lemma dinitzMatternRowOrderings_of_lt {m n : ℕ} {G : Type*} [DecidableEq G]
    (M : Fin m → Fin n → G) (hinj : Function.Injective (Function.uncurry M))
    (ℓ : ℕ) {i : Fin m} (hi : i.val < m - ℓ) :
    dinitzMatternRowOrderings M hinj ℓ i =
      naturalRowOrdering M i (row_injective_of_uncurry_injective M hinj i) := by
  rw [dinitzMatternRowOrderings_def, ite_eq_left_iff]
  exact fun h ↦ absurd hi h

/-- Evaluation of `dinitzMatternRowOrderings` on lower rows (`¬ i.val < m - ℓ`). -/
@[simp]
lemma dinitzMatternRowOrderings_of_not_lt {m n : ℕ} {G : Type*} [DecidableEq G]
    (M : Fin m → Fin n → G) (hinj : Function.Injective (Function.uncurry M))
    (ℓ : ℕ) {i : Fin m} (hi : ¬ i.val < m - ℓ) :
    dinitzMatternRowOrderings M hinj ℓ i =
      reverseRowOrdering M i (row_injective_of_uncurry_injective M hinj i) := by
  rw [dinitzMatternRowOrderings_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hi

/-- When `ℓ = 0`, `dinitzMatternRowOrderings` reduces to `naturalRowOrdering` in every row. -/
lemma dinitzMatternRowOrderings_zero {m n : ℕ} {G : Type*} [DecidableEq G]
    (M : Fin m → Fin n → G) (hinj : Function.Injective (Function.uncurry M)) (i : Fin m) :
    dinitzMatternRowOrderings M hinj 0 i =
      naturalRowOrdering M i (row_injective_of_uncurry_injective M hinj i) :=
  dinitzMatternRowOrderings_of_lt M hinj 0 (by omega)

/-- Row entry sets of `ofMatrix M` cover `entrySet (ofMatrix M)`. -/
lemma biUnion_rowEntrySet_ofMatrix {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) :
    Finset.univ.biUnion (rowEntrySet (ofMatrix M)) = entrySet (ofMatrix M) := by
  ext x
  simp [mem_entrySet_iff, mem_rowEntrySet_iff]

/-- Distinct rows of a cell-injective matrix have disjoint entry sets. -/
lemma disjoint_rowEntrySet_ofMatrix {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) (hinj : Function.Injective (Function.uncurry M)) :
    Pairwise fun i₁ i₂ : Fin m ↦
      Disjoint (rowEntrySet (ofMatrix M) i₁) (rowEntrySet (ofMatrix M) i₂) := by
  intro i₁ i₂ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  obtain ⟨j₁, h1⟩ := mem_rowEntrySet_iff.mp hx₁
  obtain ⟨j₂, h2⟩ := mem_rowEntrySet_iff.mp hx₂
  rw [ofMatrix_apply, Option.some.injEq] at h1 h2
  exact (Prod.ext_iff.mp (hinj (show Function.uncurry M (i₁, j₁) =
    Function.uncurry M (i₂, j₂) from h1.trans h2.symm))).1

/-- Column entry sets of `ofMatrix M` cover `entrySet (ofMatrix M)`. -/
lemma biUnion_colEntrySet_ofMatrix {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) :
    Finset.univ.biUnion (colEntrySet (ofMatrix M)) = entrySet (ofMatrix M) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_colEntrySet_iff, ofMatrix_apply,
    Option.some.injEq, true_and, mem_entrySet_iff]
  exact ⟨fun ⟨j, i, h⟩ ↦ ⟨i, j, h⟩, fun ⟨i, j, h⟩ ↦ ⟨j, i, h⟩⟩

/-- Distinct columns of a cell-injective matrix have disjoint entry sets. -/
lemma disjoint_colEntrySet_ofMatrix {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) (hinj : Function.Injective (Function.uncurry M)) :
    Pairwise fun j₁ j₂ : Fin n ↦
      Disjoint (colEntrySet (ofMatrix M) j₁) (colEntrySet (ofMatrix M) j₂) := by
  intro j₁ j₂ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  obtain ⟨i₁, h1⟩ := mem_colEntrySet_iff.mp hx₁
  obtain ⟨i₂, h2⟩ := mem_colEntrySet_iff.mp hx₂
  rw [ofMatrix_apply, Option.some.injEq] at h1 h2
  exact (Prod.ext_iff.mp (hinj (show Function.uncurry M (i₁, j₁) =
    Function.uncurry M (i₂, j₂) from h1.trans h2.symm))).2

/-- Row permutation on `entrySet (ofMatrix M)` assembled from row orderings `ωR` of a
cell-injective matrix `M`. -/
noncomputable def matrixRowPerm {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) (hinj : Function.Injective (Function.uncurry M))
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet (ofMatrix M) i)) :
    Equiv.Perm (entrySet (ofMatrix M)) :=
  partitionPerm (rowEntrySet (ofMatrix M)) (biUnion_rowEntrySet_ofMatrix M)
    (disjoint_rowEntrySet_ofMatrix M hinj) (fun i ↦ cyclePerm (ωR i))

/-- Value of `matrixRowPerm M hinj ωR x` when `x.1 ∈ rowEntrySet (ofMatrix M) i`. -/
lemma coe_matrixRowPerm_apply_of_mem {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) (hinj : Function.Injective (Function.uncurry M))
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet (ofMatrix M) i))
    {x : entrySet (ofMatrix M)} {i : Fin m} (hx : x.1 ∈ rowEntrySet (ofMatrix M) i) :
    (matrixRowPerm M hinj ωR x).1 = (cyclePerm (ωR i) ⟨x.1, hx⟩).1 :=
  coe_partitionPerm_apply_of_mem (rowEntrySet (ofMatrix M)) (biUnion_rowEntrySet_ofMatrix M)
    (disjoint_rowEntrySet_ofMatrix M hinj) (fun j ↦ cyclePerm (ωR j)) hx

/-- Column permutation on `entrySet (ofMatrix M)` assembled from column orderings `ωC` of a
cell-injective matrix `M`. -/
noncomputable def matrixColPerm {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) (hinj : Function.Injective (Function.uncurry M))
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet (ofMatrix M) j)) :
    Equiv.Perm (entrySet (ofMatrix M)) :=
  partitionPerm (colEntrySet (ofMatrix M)) (biUnion_colEntrySet_ofMatrix M)
    (disjoint_colEntrySet_ofMatrix M hinj) (fun j ↦ cyclePerm (ωC j))

/-- Value of `matrixColPerm M hinj ωC x` when `x.1 ∈ colEntrySet (ofMatrix M) j`. -/
lemma coe_matrixColPerm_apply_of_mem {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) (hinj : Function.Injective (Function.uncurry M))
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet (ofMatrix M) j))
    {x : entrySet (ofMatrix M)} {j : Fin n} (hx : x.1 ∈ colEntrySet (ofMatrix M) j) :
    (matrixColPerm M hinj ωC x).1 = (cyclePerm (ωC j) ⟨x.1, hx⟩).1 :=
  coe_partitionPerm_apply_of_mem (colEntrySet (ofMatrix M)) (biUnion_colEntrySet_ofMatrix M)
    (disjoint_colEntrySet_ofMatrix M hinj) (fun i ↦ cyclePerm (ωC i)) hx

/-- Agreement of `matrixRowPerm` and `rowPerm` on a quasi-Heffter matrix. -/
lemma matrixRowPerm_eq_rowPerm {m n h k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (M : Fin m → Fin n → G) (hinj : Function.Injective (Function.uncurry M))
    (hM : IsQuasiHeffterArray (ofMatrix M) h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet (ofMatrix M) i)) :
    matrixRowPerm M hinj ωR = rowPerm hM ωR := by
  ext x
  obtain ⟨i, _, hx⟩ :=
    Finset.mem_biUnion.mp (Eq.mp (congrArg (_ ∈ ·) (biUnion_rowEntrySet_ofMatrix M).symm) x.2)
  exact (coe_matrixRowPerm_apply_of_mem M hinj ωR hx).trans
    (coe_rowPerm_apply_of_mem hM ωR hx).symm

/-- Agreement of `matrixColPerm` and `colPerm` on a quasi-Heffter matrix. -/
lemma matrixColPerm_eq_colPerm {m n h k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (M : Fin m → Fin n → G) (hinj : Function.Injective (Function.uncurry M))
    (hM : IsQuasiHeffterArray (ofMatrix M) h k)
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet (ofMatrix M) j)) :
    matrixColPerm M hinj ωC = colPerm hM ωC := by
  ext x
  obtain ⟨j, _, hx⟩ :=
    Finset.mem_biUnion.mp (Eq.mp (congrArg (_ ∈ ·) (biUnion_colEntrySet_ofMatrix M).symm) x.2)
  exact (coe_matrixColPerm_apply_of_mem M hinj ωC hx).trans
    (coe_colPerm_apply_of_mem hM ωC hx).symm

/-- Dinitz--Mattern compatible ordering theorem: for any cell-injective `m × n` matrix `M` over
an arbitrary type `α` (`[DecidableEq α]`) and any `ℓ ≤ m` with `Nat.Coprime (m - 2 * ℓ).natAbs n`,
the Dinitz--Mattern row orderings and natural column orderings are compatible. -/
theorem dinitzMattern_isCompatibleOrdering {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) (hinj : Function.Injective (Function.uncurry M))
    (ℓ : ℕ) (hℓ : ℓ ≤ m) (hcop : Nat.Coprime (m - 2 * (ℓ : ℤ)).natAbs n) :
    IsCompatibleOrdering
      (matrixRowPerm M hinj (dinitzMatternRowOrderings M hinj ℓ))
      (matrixColPerm M hinj fun j ↦
        naturalColOrdering M j (col_injective_of_uncurry_injective M hinj j)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [isCompatibleOrdering_iff, isSingleCycle_iff]
    rintro ⟨_, h⟩
    simp [mem_entrySet_iff] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isCompatibleOrdering_iff, isSingleCycle_iff]
    rintro ⟨_, h⟩
    simp [mem_entrySet_iff] at h
  rw [isCompatibleOrdering_iff]
  let ωR := dinitzMatternRowOrderings M hinj ℓ
  let ωC := fun j ↦ naturalColOrdering M j (col_injective_of_uncurry_injective M hinj j)
  let e : Fin m × Fin n ≃ entrySet (ofMatrix M) :=
    equivOfInjectiveImage (Function.uncurry M) hinj (entrySet (ofMatrix M))
      fun x ↦ by simp [mem_entrySet_iff]
  have he_val : ∀ (i : Fin m) (j : Fin n), (e (i, j)).1 = M i j := fun _ _ ↦ rfl
  have hrow_step : ∀ p : Fin m × Fin n,
      matrixRowPerm M hinj ωR (e p) = e (dmRowStep m n ℓ p) := by
    rintro ⟨i, j⟩
    have hij : (e (i, j)).1 ∈ rowEntrySet (ofMatrix M) i := by
      rw [he_val, mem_rowEntrySet_iff]
      exact ⟨j, ofMatrix_apply M i j⟩
    ext
    rw [coe_matrixRowPerm_apply_of_mem M hinj ωR hij, cyclePerm_apply]
    dsimp only [ωR]
    have hRi := row_injective_of_uncurry_injective M hinj i
    have hij' : M i j ∈ rowEntrySet (ofMatrix M) i := hij
    have hsub : (⟨(e (i, j)).1, hij⟩ : rowEntrySet (ofMatrix M) i) = ⟨M i j, hij'⟩ :=
      Subtype.ext (he_val i j)
    by_cases hlt : i.val < m - ℓ
    · rw [dinitzMatternRowOrderings_of_lt M hinj ℓ hlt, hsub,
        naturalRowOrdering_symm_apply M i hRi j hij', coe_naturalRowOrdering_apply M i hRi,
        finCongr_finRotate (card_rowEntrySet_ofMatrix M i hRi), dmRowStep_apply, he_val]
      split_ifs
      rfl
    · rw [dinitzMatternRowOrderings_of_not_lt M hinj ℓ hlt, hsub,
        reverseRowOrdering_symm_apply M i hRi j hij', coe_reverseRowOrdering_apply M i hRi,
        finCongr_finRotate (card_rowEntrySet_ofMatrix M i hRi), fin_rev_finRotate_rev,
        dmRowStep_apply, he_val]
      split_ifs
      rfl
  have hcol_step : ∀ p : Fin m × Fin n,
      matrixColPerm M hinj ωC (e p) = e (dmColStep m n p) := by
    rintro ⟨i, j⟩
    have hij : (e (i, j)).1 ∈ colEntrySet (ofMatrix M) j := by
      rw [he_val, mem_colEntrySet_iff]
      exact ⟨i, ofMatrix_apply M i j⟩
    ext
    rw [coe_matrixColPerm_apply_of_mem M hinj ωC hij, cyclePerm_apply]
    have hCj := col_injective_of_uncurry_injective M hinj j
    have hij' : M i j ∈ colEntrySet (ofMatrix M) j := hij
    have hsub : (⟨(e (i, j)).1, hij⟩ : colEntrySet (ofMatrix M) j) = ⟨M i j, hij'⟩ :=
      Subtype.ext (he_val i j)
    dsimp only [ωC]
    rw [hsub, naturalColOrdering_symm_apply M j hCj i hij', coe_naturalColOrdering_apply M j hCj,
      finCongr_finRotate (card_colEntrySet_ofMatrix M j hCj), dmColStep_apply]
    rfl
  refine isSingleCycle_of_equiv e (fun p ↦ ?_)
    (isSingleCycle_dmColStep_mul_dmRowStep hm hn hℓ hcop)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hrow_step, hcol_step]

/-- When `Nat.Coprime m n`, the natural left-to-right row orderings and natural top-to-bottom
column orderings of a cell-injective `m × n` matrix `M` are compatible. -/
theorem natural_isCompatibleOrdering {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) (hinj : Function.Injective (Function.uncurry M))
    (hcop : Nat.Coprime m n) :
    IsCompatibleOrdering
      (matrixRowPerm M hinj fun i ↦
        naturalRowOrdering M i (row_injective_of_uncurry_injective M hinj i))
      (matrixColPerm M hinj fun j ↦
        naturalColOrdering M j (col_injective_of_uncurry_injective M hinj j)) := by
  have hrow : (fun i ↦ naturalRowOrdering M i (row_injective_of_uncurry_injective M hinj i)) =
      dinitzMatternRowOrderings M hinj 0 :=
    funext fun i ↦ (dinitzMatternRowOrderings_zero M hinj i).symm
  rw [hrow]
  exact dinitzMattern_isCompatibleOrdering M hinj 0 (Nat.zero_le m) (by simpa using hcop)

/-! ### 2. Buratti's finite-field rank-one construction -/

/-- Buratti's rank-one `m × n` matrix over a field `F` generated by units `ε, ξ : Fˣ`, with
`(i, j)`-entry `ε ^ i.val * ξ ^ j.val`. -/
def burattiMatrix (m n : ℕ) {F : Type*} [Field F] (ε ξ : Fˣ) (i : Fin m) (j : Fin n) : F :=
  (ε : F) ^ i.val * (ξ : F) ^ j.val

/-- Definitional unfolding of `burattiMatrix`. -/
lemma burattiMatrix_def (m n : ℕ) {F : Type*} [Field F] (ε ξ : Fˣ)
    (i : Fin m) (j : Fin n) :
    burattiMatrix m n ε ξ i j = (ε : F) ^ i.val * (ξ : F) ^ j.val := rfl

/-- Evaluation of `burattiMatrix m n ε ξ` at `(i, j)`. -/
@[simp, grind =]
lemma burattiMatrix_apply (m n : ℕ) {F : Type*} [Field F] (ε ξ : Fˣ)
    (i : Fin m) (j : Fin n) :
    burattiMatrix m n ε ξ i j = (ε : F) ^ i.val * (ξ : F) ^ j.val := rfl

/-- Buratti's totally filled `m × n` array over `F` associated with units `ε, ξ : Fˣ`. -/
def burattiArray (m n : ℕ) {F : Type*} [Field F] (ε ξ : Fˣ) : PartiallyFilledArray m n F :=
  ofMatrix (burattiMatrix m n ε ξ)

/-- Definitional unfolding of `burattiArray`. -/
lemma burattiArray_def (m n : ℕ) {F : Type*} [Field F] (ε ξ : Fˣ) :
    burattiArray m n ε ξ = ofMatrix (burattiMatrix m n ε ξ) := rfl

/-- Cell `(i, j)` of `burattiArray m n ε ξ` holds `some ((ε : F) ^ i.val * (ξ : F) ^ j.val)`. -/
@[simp, grind =]
lemma burattiArray_apply (m n : ℕ) {F : Type*} [Field F] (ε ξ : Fˣ)
    (i : Fin m) (j : Fin n) :
    burattiArray m n ε ξ i j = some ((ε : F) ^ i.val * (ξ : F) ^ j.val) := rfl

private lemma pow_inj_of_lt_orderOf {G : Type*} [Group G] {u : G} {a b : ℕ}
    (ha : a < orderOf u) (hb : b < orderOf u) (hab : u ^ a = u ^ b) : a = b := by
  have hlt : ∀ {x y : ℕ}, x < y → y < orderOf u → u ^ x ≠ u ^ y := by
    intro x y hxy hy heq
    have hpow : u ^ (y - x) = 1 := by
      apply mul_left_cancel (a := u ^ x)
      rw [← pow_add, Nat.add_sub_of_le hxy.le, heq, mul_one]
    exact pow_ne_one_of_lt_orderOf (Nat.sub_ne_zero_of_lt hxy) (by omega) hpow
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact False.elim (hlt h hb hab)
  · exact h
  · exact False.elim (hlt h ha hab.symm)

/-- Every row of `burattiMatrix m n ε ξ` is injective when `orderOf ξ = n`. -/
theorem burattiMatrix_row_injective {m n : ℕ} {F : Type*} [Field F] {ε ξ : Fˣ}
    (hξ : orderOf ξ = n) (i : Fin m) :
    Function.Injective (burattiMatrix m n ε ξ i) := by
  intro j₁ j₂ hij
  have hu : ε ^ i.val * ξ ^ j₁.val = ε ^ i.val * ξ ^ j₂.val :=
    Units.ext (by push_cast; exact hij)
  exact Fin.ext (pow_inj_of_lt_orderOf (hξ ▸ j₁.isLt) (hξ ▸ j₂.isLt) (mul_left_cancel hu))

/-- Every column of `burattiMatrix m n ε ξ` is injective when `orderOf ε = m`. -/
theorem burattiMatrix_col_injective {m n : ℕ} {F : Type*} [Field F] {ε ξ : Fˣ}
    (hε : orderOf ε = m) (j : Fin n) :
    Function.Injective fun i : Fin m ↦ burattiMatrix m n ε ξ i j := by
  intro i₁ i₂ hij
  have hu : ε ^ i₁.val * ξ ^ j.val = ε ^ i₂.val * ξ ^ j.val :=
    Units.ext (by push_cast; exact hij)
  exact Fin.ext (pow_inj_of_lt_orderOf (hε ▸ i₁.isLt) (hε ▸ i₂.isLt) (mul_right_cancel hu))

/-- Buratti's matrix `burattiMatrix m n ε ξ` is cell-injective when `orderOf ε = m`,
`orderOf ξ = n`, and `Nat.Coprime m n`. -/
theorem burattiMatrix_injective {m n : ℕ} {F : Type*} [Field F] {ε ξ : Fˣ}
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (hcop : Nat.Coprime m n) :
    Function.Injective (Function.uncurry (burattiMatrix m n ε ξ)) := by
  have hdvd : ∀ {a b : ℕ}, a < b → b < n → ξ ^ (a * m) ≠ ξ ^ (b * m) := by
    intro a b hab hbn heq
    have hpow : ξ ^ ((b - a) * m) = 1 := by
      apply mul_left_cancel (a := ξ ^ (a * m))
      rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le hab.le, heq, mul_one]
    have hdvd_n : n ∣ (b - a) * m := hξ ▸ orderOf_dvd_of_pow_eq_one hpow
    have hdvd_diff : n ∣ b - a := hcop.symm.dvd_of_dvd_mul_right hdvd_n
    have hle : n ≤ b - a := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hdvd_diff
    omega
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hij
  have hu : ε ^ i₁.val * ξ ^ j₁.val = ε ^ i₂.val * ξ ^ j₂.val :=
    Units.ext (by push_cast; exact hij)
  have hεm : ε ^ m = 1 := hε ▸ pow_orderOf_eq_one ε
  have hpow_side : ∀ (a : Fin m) (b : Fin n),
      (ε ^ a.val * ξ ^ b.val) ^ m = ξ ^ (b.val * m) := by
    intro a b
    rw [mul_pow, ← pow_mul, mul_comm a.val m, pow_mul, hεm, one_pow, one_mul, ← pow_mul]
  have hm_pow : ξ ^ (j₁.val * m) = ξ ^ (j₂.val * m) := by
    rw [← hpow_side i₁ j₁, ← hpow_side i₂ j₂, hu]
  have hj : j₁ = j₂ := by
    rcases Nat.lt_trichotomy j₁.val j₂.val with h | h | h
    · exact False.elim (hdvd h j₂.isLt hm_pow)
    · exact Fin.ext h
    · exact False.elim (hdvd h j₁.isLt hm_pow.symm)
  subst hj
  exact Prod.ext (burattiMatrix_col_injective hε j₁ hij) rfl

/-- No two entries of `burattiMatrix m n ε ξ` are negatives of each other when `m, n` are odd,
`orderOf ε = m`, `orderOf ξ = n`, and `Fintype.card F = 2 * m * n + 1`. -/
theorem burattiMatrix_ne_neg {m n : ℕ} {F : Type*} [Field F] [Fintype F] {ε ξ : Fˣ}
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcard : Fintype.card F = 2 * m * n + 1) :
    ∀ i j i' j', burattiMatrix m n ε ξ i j ≠ -burattiMatrix m n ε ξ i' j' := by
  intro i j i' j' hij
  have hpow := congrArg (· ^ (m * n)) hij
  have hεm : ε ^ m = 1 := hε ▸ pow_orderOf_eq_one ε
  have hξn : ξ ^ n = 1 := hξ ▸ pow_orderOf_eq_one ξ
  have hpow_unit : ∀ (a : Fin m) (b : Fin n),
      ((ε : F) ^ a.val * (ξ : F) ^ b.val) ^ (m * n) = 1 := by
    intro a b
    have h1 : ε ^ (a.val * (m * n)) = 1 := by
      rw [show a.val * (m * n) = m * (a.val * n) by ring, pow_mul, hεm, one_pow]
    have h2 : ξ ^ (b.val * (m * n)) = 1 := by
      rw [show b.val * (m * n) = n * (b.val * m) by ring, pow_mul, hξn, one_pow]
    calc ((ε : F) ^ a.val * (ξ : F) ^ b.val) ^ (m * n)
        = ((ε ^ (a.val * (m * n)) : Fˣ) : F) * ((ξ ^ (b.val * (m * n)) : Fˣ) : F) := by
            push_cast; ring
      _ = 1 := by rw [h1, h2]; simp
  rw [burattiMatrix_apply, burattiMatrix_apply, hpow_unit i j,
    (hm_odd.mul hn_odd).neg_pow, hpow_unit i' j'] at hpow
  have hchar : ringChar F ≠ 2 := by
    intro h2
    have hev := FiniteField.even_card_iff_char_two.mp h2
    rw [hcard, mul_assoc, Nat.mul_add_mod] at hev
    omega
  exact Ring.neg_one_ne_one_of_char_ne_two hchar hpow.symm

/-- Buratti's array `burattiArray m n ε ξ` has rank one for all `0 < m` and `0 < n`. -/
theorem burattiArray_isRankOne {m n : ℕ} {F : Type*} [Field F] (ε ξ : Fˣ)
    (hm : 0 < m) (hn : 0 < n) : IsRankOne (burattiArray m n ε ξ) := by
  rw [burattiArray_def, isRankOne_ofMatrix_iff]
  exact ⟨fun i ↦ (ε : F) ^ i.val, fun j ↦ (ξ : F) ^ j.val,
    ⟨⟨0, hm⟩, ⟨0, hn⟩, by simp⟩, fun _ _ ↦ rfl⟩

/-- Buratti's array `burattiArray m n ε ξ` is a quasi-Heffter array `QH(m, n; n, m)` whenever
`0 < m`, `0 < n`, `Odd m`, `Odd n`, `Nat.Coprime m n`, `Fintype.card F = 2 * m * n + 1`,
`orderOf ε = m`, and `orderOf ξ = n`. -/
theorem burattiArray_isQuasiHeffterArray {m n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {ε ξ : Fˣ}
    (hm : 0 < m) (hn : 0 < n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    IsQuasiHeffterArray (burattiArray m n ε ξ) n m := by
  let A := burattiArray m n ε ξ
  rw [burattiArray_def, isQuasiHeffterArray_iff_mem_or_neg (rowFilledCount_ofMatrix _)
    (colFilledCount_ofMatrix _) (by rw [hcard]; ring)]
  have himg : entrySet A =
      Finset.univ.image (Function.uncurry (burattiMatrix m n ε ξ)) := by
    ext x
    simp [A, burattiArray_def, mem_entrySet_iff]
  have hcard_entry : (entrySet A).card = m * n := by
    rw [himg, Finset.card_image_of_injective _ (burattiMatrix_injective hε hξ hcop),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdisj : Disjoint (entrySet A) ((entrySet A).image (- ·)) := by
    rw [Finset.disjoint_left]
    intro x hx hnx
    obtain ⟨i, j, hij⟩ := mem_entrySet_iff.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hnx
    obtain ⟨i', j', hij'⟩ := mem_entrySet_iff.mp hy
    simp only [A, burattiArray_def, ofMatrix_apply, Option.some.injEq] at hij hij'
    exact burattiMatrix_ne_neg hε hξ hm_odd hn_odd hcard i j i' j'
      (hij.trans (congrArg (- ·) hij'.symm))
  let S : Finset F := entrySet A ∪ (entrySet A).image (- ·)
  have hS_sub : S ⊆ Finset.univ.erase (0 : F) := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ x⟩
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, j, hij⟩ := mem_entrySet_iff.mp h
      simp only [A, burattiArray_def, ofMatrix_apply, Option.some.injEq] at hij
      rw [← hij, burattiMatrix_apply]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero ε)) (pow_ne_zero _ (Units.ne_zero ξ))
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i, j, hij⟩ := mem_entrySet_iff.mp hy
      simp only [A, burattiArray_def, ofMatrix_apply, Option.some.injEq] at hij
      rw [← hij, burattiMatrix_apply, neg_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero ε)) (pow_ne_zero _ (Units.ne_zero ξ))
  have hcard_pos : 0 < S.card := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdisj, hcard_entry]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hm hn) (Nat.le_add_right _ _)
  have hF_pos : 0 < Fintype.card F := by
    have hlt := lt_of_lt_of_le hcard_pos (Finset.card_le_card hS_sub)
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ] at hlt
    omega
  have hS_card : S.card = (Finset.univ.erase (0 : F)).card := by
    have hcard' : Fintype.card F = 2 * (m * n) + 1 := by rw [hcard, mul_assoc]
    have hsum_cards : (entrySet A).card + ((entrySet A).image (- ·)).card = Fintype.card F - 1 := by
      rw [Finset.card_image_of_injective _ neg_injective, hcard_entry]
      omega
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, ← hsum_cards]
    exact Finset.card_union_of_disjoint hdisj
  have hS_eq : S = Finset.univ.erase (0 : F) :=
    Finset.eq_of_subset_of_card_le hS_sub (le_of_eq hS_card.symm)
  intro x hx0
  have hxS : x ∈ S := hS_eq ▸ Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
  rcases Finset.mem_union.mp hxS with h | h
  · exact Or.inl h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    rw [neg_neg]
    exact Or.inr hy

private lemma sub_one_mul_sum_pow {F : Type*} [CommRing F] (u : F) (k : ℕ) :
    (u - 1) * (∑ t : Fin k, u ^ t.val) = u ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    ring

private lemma sub_one_mul_sum_Iic_pow {k : ℕ} {F : Type*} [CommRing F] (u : F) (r : Fin k) :
    (u - 1) * (∑ t ∈ Finset.Iic r, u ^ t.val) = u ^ (r.val + 1) - 1 := by
  have hbij : (∑ t ∈ Finset.Iic r, u ^ t.val) = ∑ s : Fin (r.val + 1), u ^ s.val := by
    refine Finset.sum_bij
      (fun t ht ↦ (⟨t.val, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp ht))⟩ :
        Fin (r.val + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun s _ ↦ ⟨⟨s.val, lt_of_lt_of_le s.isLt r.isLt⟩,
        Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp s.isLt)), Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, sub_one_mul_sum_pow]

private lemma sum_pow_eq_zero_of_orderOf {k : ℕ} {F : Type*} [Field F] {u : Fˣ}
    (hk : 1 < k) (hu : orderOf u = k) :
    ∑ t : Fin k, (u : F) ^ t.val = 0 := by
  have hu_ne : (u : F) - 1 ≠ 0 := by
    intro hsub
    have hu1 : u = 1 := Units.ext (sub_eq_zero.mp hsub)
    rw [hu1, orderOf_one] at hu
    omega
  apply mul_left_cancel₀ hu_ne
  rw [mul_zero, sub_one_mul_sum_pow]
  have huk : u ^ k = 1 := hu ▸ pow_orderOf_eq_one u
  have huk' : (u : F) ^ k = 1 := by rw [← Units.val_pow_eq_pow_val, huk, Units.val_one]
  rw [huk', sub_self]

private lemma partialSum_pow_injective {k : ℕ} {F : Type*} [Field F] {u : Fˣ}
    (hk : 1 < k) (hu : orderOf u = k) :
    Function.Injective fun r : Fin k ↦ ∑ t ∈ Finset.Iic r, (u : F) ^ t.val := by
  have hlt : ∀ {a b : ℕ}, a < b → b < k → u ^ (a + 1) = u ^ (b + 1) → False := by
    intro a b hab hbk heq
    have hpow : u ^ (b - a) = 1 := by
      apply mul_left_cancel (a := u ^ (a + 1))
      rw [← pow_add, show a + 1 + (b - a) = b + 1 by omega, heq, mul_one]
    exact pow_ne_one_of_lt_orderOf (Nat.sub_ne_zero_of_lt hab) (hu ▸ by omega) hpow
  intro r₁ r₂ hr
  have hmul := congrArg (((u : F) - 1) * ·) hr
  rw [sub_one_mul_sum_Iic_pow, sub_one_mul_sum_Iic_pow] at hmul
  have hpow : u ^ (r₁.val + 1) = u ^ (r₂.val + 1) :=
    Units.ext (by push_cast; exact sub_left_inj.mp hmul)
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hk
  rcases Nat.lt_trichotomy r₁.val r₂.val with h | h | h
  · exact False.elim (hlt h (by omega) hpow)
  · exact Fin.ext h
  · exact False.elim (hlt h (by omega) hpow.symm)

private lemma sum_Iic_finCongr {a b : ℕ} {F : Type*} [AddCommMonoid F] (h : a = b)
    (f : Fin b → F) (r : Fin a) :
    (∑ t ∈ Finset.Iic r, f (finCongr h t)) = ∑ s ∈ Finset.Iic (finCongr h r), f s := by
  refine Finset.sum_bij (fun t _ ↦ finCongr h t) (fun t ht ↦ ?_)
    (fun t₁ _ t₂ _ ht ↦ (finCongr h).injective ht)
    (fun s hs ↦ ⟨(finCongr h).symm s, ?_, (finCongr h).apply_symm_apply s⟩) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Iic, Fin.le_def] at ht ⊢; exact ht
  · rw [Finset.mem_Iic, Fin.le_def] at hs ⊢; exact hs

/-- Buratti's rank-one array `burattiArray m n ε ξ` is a totally filled rectangular Heffter array
`H(m, n)` whenever `1 < m`, `1 < n`, `Odd m`, `Odd n`, `Nat.Coprime m n`,
`Fintype.card F = 2 * m * n + 1`, `orderOf ε = m`, and `orderOf ξ = n`. -/
theorem burattiArray_isSquareHeffterArray {m n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {ε ξ : Fˣ}
    (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    IsSquareHeffterArray (burattiArray m n ε ξ) := by
  rw [isSquareHeffterArray_iff, isHeffterArray_iff]
  refine ⟨burattiArray_isQuasiHeffterArray (Nat.zero_lt_of_lt hm) (Nat.zero_lt_of_lt hn)
    hm_odd hn_odd hcop hcard hε hξ, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [burattiArray_def, rowEntrySum_ofMatrix]
    simp only [burattiMatrix_apply, ← Finset.mul_sum, sum_pow_eq_zero_of_orderOf hn hξ, mul_zero]
  · rw [burattiArray_def, colEntrySum_ofMatrix]
    simp only [burattiMatrix_apply, ← Finset.sum_mul, sum_pow_eq_zero_of_orderOf hm hε, zero_mul]

/-- Buratti's rank-one array `burattiArray m n ε ξ` is globally simple whenever `1 < m`, `1 < n`,
`orderOf ε = m`, and `orderOf ξ = n`. -/
theorem burattiArray_isGloballySimple {m n : ℕ} {F : Type*} [Field F] {ε ξ : Fˣ}
    (hm : 1 < m) (hn : 1 < n) (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    IsGloballySimple (burattiArray m n ε ξ) := by
  classical
  rw [burattiArray_def, isGloballySimple_ofMatrix_iff (burattiMatrix m n ε ξ)
    (burattiMatrix_row_injective hξ) (burattiMatrix_col_injective hε)]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [isSimpleOrdering_iff]
    let c := finCongr (card_rowEntrySet_ofMatrix (burattiMatrix m n ε ξ) i
      (burattiMatrix_row_injective hξ i))
    have hps : ∀ r : Fin (rowEntrySet (ofMatrix (burattiMatrix m n ε ξ)) i).card,
        partialSum (naturalRowOrdering (burattiMatrix m n ε ξ) i
          (burattiMatrix_row_injective hξ i)) r =
        (ε : F) ^ i.val * ∑ s ∈ Finset.Iic (c r), (ξ : F) ^ s.val := by
      intro r
      rw [partialSum_def]
      simp only [coe_naturalRowOrdering_apply, burattiMatrix_apply, ← Finset.mul_sum]
      rw [sum_Iic_finCongr _ (fun s : Fin n ↦ (ξ : F) ^ s.val) r]
    intro r₁ r₂ hr
    rw [hps r₁, hps r₂] at hr
    exact c.injective (partialSum_pow_injective hn hξ
      (mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero ε)) hr))
  · rw [isSimpleOrdering_iff]
    let c := finCongr (card_colEntrySet_ofMatrix (burattiMatrix m n ε ξ) j
      (burattiMatrix_col_injective hε j))
    have hps : ∀ r : Fin (colEntrySet (ofMatrix (burattiMatrix m n ε ξ)) j).card,
        partialSum (naturalColOrdering (burattiMatrix m n ε ξ) j
          (burattiMatrix_col_injective hε j)) r =
        (∑ s ∈ Finset.Iic (c r), (ε : F) ^ s.val) * (ξ : F) ^ j.val := by
      intro r
      rw [partialSum_def]
      simp only [coe_naturalColOrdering_apply, burattiMatrix_apply, ← Finset.sum_mul]
      rw [sum_Iic_finCongr _ (fun s : Fin m ↦ (ε : F) ^ s.val) r]
    intro r₁ r₂ hr
    rw [hps r₁, hps r₂] at hr
    exact c.injective (partialSum_pow_injective hm hε
      (mul_right_cancel₀ (pow_ne_zero _ (Units.ne_zero ξ)) hr))

private lemma exists_orderOf_eq_of_dvd {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd_dvd : d ∣ Fintype.card F - 1) (hF : 1 < Fintype.card F) :
    ∃ u : Fˣ, orderOf u = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
  obtain ⟨k, hk⟩ := hd_dvd
  have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ Nat.sub_pos_of_lt hF)
  refine ⟨g ^ k, ?_⟩
  rw [orderOf_pow g, hord, hk, Nat.gcd_eq_right (dvd_mul_left k d), Nat.mul_div_cancel d hk_pos]

/-- In any finite field `F` of cardinality `2 * m * n + 1` with `0 < m` and `0 < n`, there exist
units `ε, ξ : Fˣ` of multiplicative orders `orderOf ε = m` and `orderOf ξ = n`. -/
theorem exists_orderOf_eq_of_card_eq {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hm : 0 < m) (hn : 0 < n) (hcard : Fintype.card F = 2 * m * n + 1) :
    (∃ ε : Fˣ, orderOf ε = m) ∧ (∃ ξ : Fˣ, orderOf ξ = n) := by
  have hsub : Fintype.card F - 1 = 2 * m * n := by omega
  have hF : 1 < Fintype.card F := by
    have hpos : 0 < m * n := Nat.mul_pos hm hn
    rw [hcard, mul_assoc]
    omega
  refine ⟨exists_orderOf_eq_of_dvd ?_ hF, exists_orderOf_eq_of_dvd ?_ hF⟩
  · rw [hsub]; exact ⟨2 * n, by ring⟩
  · rw [hsub]; exact ⟨2 * m, by ring⟩

/-! ### 3. Concrete `3 × 5` witness over `ZMod 31` -/

/-- Local primality fact for `31`, providing the finite field structure on `ZMod 31`. -/
local instance instFactPrime31 : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- Unit `5` in `(ZMod 31)ˣ` of multiplicative order `3` for the `3 × 5` Buratti witness. -/
def witnessEps31 : (ZMod 31)ˣ := ⟨5, 25, by decide, by decide⟩

/-- Unit `2` in `(ZMod 31)ˣ` of multiplicative order `5` for the `3 × 5` Buratti witness. -/
def witnessXi31 : (ZMod 31)ˣ := ⟨2, 16, by decide, by decide⟩

private lemma orderOf_witnessEps31 : orderOf witnessEps31 = 3 :=
  (orderOf_eq_iff (by decide : 0 < 3)).mpr ⟨by decide, by decide⟩

private lemma orderOf_witnessXi31 : orderOf witnessXi31 = 5 :=
  (orderOf_eq_iff (by decide : 0 < 5)).mpr ⟨by decide, by decide⟩

/-- Concrete `3 × 5` Buratti array over `ZMod 31` is a square Heffter array `H(3, 5)`. -/
theorem burattiWitness_isSquareHeffterArray :
    IsSquareHeffterArray (burattiArray 3 5 witnessEps31 witnessXi31) :=
  burattiArray_isSquareHeffterArray (F := ZMod 31) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) orderOf_witnessEps31 orderOf_witnessXi31

/-- Concrete `3 × 5` Buratti array over `ZMod 31` has rank one. -/
theorem burattiWitness_isRankOne :
    IsRankOne (burattiArray 3 5 witnessEps31 witnessXi31) :=
  burattiArray_isRankOne (F := ZMod 31) witnessEps31 witnessXi31 (by decide) (by decide)

/-- Concrete `3 × 5` Buratti array over `ZMod 31` is globally simple. -/
theorem burattiWitness_isGloballySimple :
    IsGloballySimple (burattiArray 3 5 witnessEps31 witnessXi31) :=
  burattiArray_isGloballySimple (F := ZMod 31) (by decide) (by decide)
    orderOf_witnessEps31 orderOf_witnessXi31

end HeffterArray
