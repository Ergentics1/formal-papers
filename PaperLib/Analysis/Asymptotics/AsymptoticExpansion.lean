module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Poincaré Asymptotic Sequences and Asymptotic Expansions

This module develops Poincaré asymptotic sequences and asymptotic expansions of functions
`f : α → E` along an arbitrary filter `l : Filter α`, where `E` is a seminormed or normed vector
space over a normed field `𝕜`.

## Main definitions

- `PaperLib.Analysis.Asymptotics.IsAsymptoticSeq`: `φ : ℕ → α → E` satisfies `φ (n + 1) =o[l] φ n`
  for all `n`.
- `PaperLib.Analysis.Asymptotics.HasFiniteAsymptoticExpansion`:
  `f - ∑ k ∈ Finset.range (N + 1), a k • φ k =o[l] φ N`.
- `PaperLib.Analysis.Asymptotics.HasAsymptoticExpansion`:
  `HasFiniteAsymptoticExpansion l f a φ N` for all `N`.
- `PaperLib.Analysis.Asymptotics.IsAsymptoticallyEquivSeq`: `ψ n - φ n =o[l] φ N` whenever `n ≤ N`.

## Main results

- Transitivity and filter functoriality of `IsAsymptoticSeq`: `isLittleO_of_lt`, `isBigO_of_le`,
  `mono`, `comp_tendsto`.
- Big-O and cofinal characterizations: `HasAsymptoticExpansion.isBigO_remainder`,
  `hasAsymptoticExpansion_iff_forall_isBigO`, `hasAsymptoticExpansion_of_cofinal_isBigO`,
  `hasAsymptoticExpansion_of_cofinal_isBigO_succ`, `hasAsymptoticExpansion_of_cofinal_finite`.
- Leading-term equivalence with `IsEquivalent`: `hasFiniteAsymptoticExpansion_iff_isEquivalent`,
  `hasFiniteAsymptoticExpansion_iff_isEquivalent_mul`.
- Linearity, congruence, and filter monotonicity: `HasAsymptoticExpansion.{zero, add, neg, sub,
  smul, congr, mono, comp_tendsto}`.
- Uniqueness and same-expansion criteria: `not_isLittleO_self_of_frequently_ne_zero`,
  `HasAsymptoticExpansion.coeff_eq`, `hasAsymptoticExpansion_iff_sub_isLittleO`,
  `hasAsymptoticExpansion_iff_sub_isBigO`.
- Asymptotically equivalent scales: `IsAsymptoticallyEquivSeq.{refl, symm, trans, isAsymptoticSeq,
  hasAsymptoticExpansion_iff}`.
- Positive and negative witnesses: `isAsymptoticSeq_inv_pow_atTop`,
  `hasAsymptoticExpansion_inv_one_sub_inv`, `not_isAsymptoticSeq_const_one`.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Topology Asymptotics

namespace PaperLib.Analysis.Asymptotics

/-! ### Core definitions -/

section Defs

variable {α 𝕜 E : Type*}

/-- A sequence `φ : ℕ → α → E` is an asymptotic sequence along `l` if `φ (n + 1) =o[l] φ n` for
every `n : ℕ`. -/
def IsAsymptoticSeq [Norm E] (l : Filter α) (φ : ℕ → α → E) : Prop :=
  ∀ n : ℕ, φ (n + 1) =o[l] φ n

theorem isAsymptoticSeq_def [Norm E] (l : Filter α) (φ : ℕ → α → E) :
    IsAsymptoticSeq l φ = ∀ n : ℕ, φ (n + 1) =o[l] φ n := by rfl

theorem isAsymptoticSeq_iff [Norm E] {l : Filter α} {φ : ℕ → α → E} :
    IsAsymptoticSeq l φ ↔ ∀ n : ℕ, φ (n + 1) =o[l] φ n := Iff.rfl

/-- `f : α → E` has a finite asymptotic expansion of order `N` with coefficients `a : ℕ → 𝕜`
relative to `φ` along `l` if the remainder after `N + 1` terms is `o[l] (φ N)`. -/
def HasFiniteAsymptoticExpansion [SeminormedAddCommGroup E] [SMul 𝕜 E]
    (l : Filter α) (f : α → E) (a : ℕ → 𝕜) (φ : ℕ → α → E) (N : ℕ) : Prop :=
  (fun x ↦ f x - ∑ k ∈ Finset.range (N + 1), a k • φ k x) =o[l] φ N

theorem hasFiniteAsymptoticExpansion_def [SeminormedAddCommGroup E] [SMul 𝕜 E]
    (l : Filter α) (f : α → E) (a : ℕ → 𝕜) (φ : ℕ → α → E) (N : ℕ) :
    HasFiniteAsymptoticExpansion l f a φ N =
      ((fun x ↦ f x - ∑ k ∈ Finset.range (N + 1), a k • φ k x) =o[l] φ N) := by rfl

theorem hasFiniteAsymptoticExpansion_iff [SeminormedAddCommGroup E] [SMul 𝕜 E]
    {l : Filter α} {f : α → E} {a : ℕ → 𝕜} {φ : ℕ → α → E} {N : ℕ} :
    HasFiniteAsymptoticExpansion l f a φ N ↔
      (fun x ↦ f x - ∑ k ∈ Finset.range (N + 1), a k • φ k x) =o[l] φ N := Iff.rfl

/-- `f : α → E` has a Poincaré asymptotic expansion `∑ k, a k • φ k` along `l` if for every
`N : ℕ`, the remainder `f x - ∑ k ∈ Finset.range (N + 1), a k • φ k x` is `o[l] (φ N)`. -/
def HasAsymptoticExpansion [SeminormedAddCommGroup E] [SMul 𝕜 E]
    (l : Filter α) (f : α → E) (a : ℕ → 𝕜) (φ : ℕ → α → E) : Prop :=
  ∀ N : ℕ, (fun x ↦ f x - ∑ k ∈ Finset.range (N + 1), a k • φ k x) =o[l] φ N

theorem hasAsymptoticExpansion_def [SeminormedAddCommGroup E] [SMul 𝕜 E]
    (l : Filter α) (f : α → E) (a : ℕ → 𝕜) (φ : ℕ → α → E) :
    HasAsymptoticExpansion l f a φ =
      ∀ N : ℕ, (fun x ↦ f x - ∑ k ∈ Finset.range (N + 1), a k • φ k x) =o[l] φ N := by rfl

theorem hasAsymptoticExpansion_iff [SeminormedAddCommGroup E] [SMul 𝕜 E]
    {l : Filter α} {f : α → E} {a : ℕ → 𝕜} {φ : ℕ → α → E} :
    HasAsymptoticExpansion l f a φ ↔
      ∀ N : ℕ, (fun x ↦ f x - ∑ k ∈ Finset.range (N + 1), a k • φ k x) =o[l] φ N := Iff.rfl

theorem hasAsymptoticExpansion_iff_forall_finite [SeminormedAddCommGroup E] [SMul 𝕜 E]
    {l : Filter α} {f : α → E} {a : ℕ → 𝕜} {φ : ℕ → α → E} :
    HasAsymptoticExpansion l f a φ ↔ ∀ N : ℕ, HasFiniteAsymptoticExpansion l f a φ N := Iff.rfl

/-- Two sequences `φ, ψ : ℕ → α → E` are asymptotically equivalent along `l` if
`ψ n - φ n =o[l] φ N` for all `n ≤ N`. -/
def IsAsymptoticallyEquivSeq [SeminormedAddCommGroup E]
    (l : Filter α) (φ ψ : ℕ → α → E) : Prop :=
  ∀ n N : ℕ, n ≤ N → (fun x ↦ ψ n x - φ n x) =o[l] φ N

theorem isAsymptoticallyEquivSeq_def [SeminormedAddCommGroup E]
    (l : Filter α) (φ ψ : ℕ → α → E) :
    IsAsymptoticallyEquivSeq l φ ψ =
      ∀ n N : ℕ, n ≤ N → (fun x ↦ ψ n x - φ n x) =o[l] φ N := by rfl

theorem isAsymptoticallyEquivSeq_iff [SeminormedAddCommGroup E]
    {l : Filter α} {φ ψ : ℕ → α → E} :
    IsAsymptoticallyEquivSeq l φ ψ ↔
      ∀ n N : ℕ, n ≤ N → (fun x ↦ ψ n x - φ n x) =o[l] φ N := Iff.rfl

end Defs

/-! ### Properties of asymptotic sequences -/

section AsymptoticSeq

variable {α β E : Type*} [Norm E] {l l' : Filter α} {φ : ℕ → α → E}

/-- Transitivity of an asymptotic sequence: if `m < n`, then `φ n =o[l] φ m`. -/
theorem IsAsymptoticSeq.isLittleO_of_lt (h : IsAsymptoticSeq l φ) {m n : ℕ} (hmn : m < n) :
    φ n =o[l] φ m := by
  induction hmn with
  | refl => exact h m
  | step _ ih => exact (h _).trans ih

/-- Big-O monotonicity of an asymptotic sequence: if `m ≤ n`, then `φ n =O[l] φ m`. -/
theorem IsAsymptoticSeq.isBigO_of_le (h : IsAsymptoticSeq l φ) {m n : ℕ} (hmn : m ≤ n) :
    φ n =O[l] φ m := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact isBigO_refl _ _
  · exact (h.isLittleO_of_lt hlt).isBigO

/-- An asymptotic sequence along `l` remains an asymptotic sequence along any finer filter. -/
theorem IsAsymptoticSeq.mono (h : IsAsymptoticSeq l φ) (hl : l' ≤ l) :
    IsAsymptoticSeq l' φ :=
  fun n ↦ (h n).mono hl

/-- Pulling back an asymptotic sequence along a map tending to `l`. -/
theorem IsAsymptoticSeq.comp_tendsto {lβ : Filter β} {g : β → α}
    (h : IsAsymptoticSeq l φ) (hg : Tendsto g lβ l) :
    IsAsymptoticSeq lβ (fun n ↦ φ n ∘ g) :=
  fun n ↦ (h n).comp_tendsto hg

end AsymptoticSeq

/-! ### Big-O and cofinal characterizations -/

section Characterizations

variable {α 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {l : Filter α} {f : α → E} {a : ℕ → 𝕜} {φ : ℕ → α → E}

/-- Extracting a finite asymptotic expansion of order `N` from a full expansion. -/
theorem HasAsymptoticExpansion.finite (h : HasAsymptoticExpansion l f a φ) (N : ℕ) :
    HasFiniteAsymptoticExpansion l f a φ N :=
  h N

/-- The remainder before the `N`-th term is `O[l] (φ N)` from an order-`N` expansion. -/
theorem HasFiniteAsymptoticExpansion.isBigO_remainder {N : ℕ}
    (h : HasFiniteAsymptoticExpansion l f a φ N) :
    (fun x ↦ f x - ∑ k ∈ Finset.range N, a k • φ k x) =O[l] φ N := by
  have h1 : (fun x ↦ f x - ∑ k ∈ Finset.range (N + 1), a k • φ k x) =O[l] φ N := h.isBigO
  have h2 : (fun x ↦ a N • φ N x) =O[l] φ N := (isBigO_refl (φ N) l).const_smul_left (a N)
  refine (h1.add h2).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [Finset.sum_range_succ]; abel

/-- For every `N`, the remainder after `N` terms of an asymptotic expansion is `O[l] (φ N)`. -/
theorem HasAsymptoticExpansion.isBigO_remainder (h : HasAsymptoticExpansion l f a φ) (N : ℕ) :
    (fun x ↦ f x - ∑ k ∈ Finset.range N, a k • φ k x) =O[l] φ N :=
  (h.finite N).isBigO_remainder

/-- Big-O characterization of Poincaré asymptotic expansions relative to an asymptotic sequence. -/
theorem hasAsymptoticExpansion_iff_forall_isBigO (hφ : IsAsymptoticSeq l φ) :
    HasAsymptoticExpansion l f a φ ↔
      ∀ N : ℕ, (fun x ↦ f x - ∑ k ∈ Finset.range N, a k • φ k x) =O[l] φ N :=
  ⟨fun h N ↦ h.isBigO_remainder N, fun h N ↦ (h (N + 1)).trans_isLittleO (hφ N)⟩

private theorem isLittleO_sum_Ico {M N : ℕ} (hφ : IsAsymptoticSeq l φ) :
    (fun x ↦ ∑ k ∈ Finset.Ico (M + 1) N, a k • φ k x) =o[l] φ M := by
  have hsum : (∑ k ∈ Finset.Ico (M + 1) N, fun x ↦ a k • φ k x) =o[l] φ M :=
    IsLittleO.sum fun k hk ↦
      (hφ.isLittleO_of_lt (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1)).const_smul_left (a k)
  refine hsum.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  simp [Finset.sum_apply]

private theorem sub_sum_range_eq_add_Ico {M N : ℕ} (hMN : M ≤ N) (x : α) :
    f x - ∑ k ∈ Finset.range M, a k • φ k x =
      (f x - ∑ k ∈ Finset.range N, a k • φ k x) +
        ∑ k ∈ Finset.Ico M N, a k • φ k x := by
  have hsplit : ∑ k ∈ Finset.range N, a k • φ k x =
      (∑ k ∈ Finset.range M, a k • φ k x) + ∑ k ∈ Finset.Ico M N, a k • φ k x := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      not_lt_of_ge (Finset.mem_Ico.mp hk2).1 (Finset.mem_range.mp hk1))]
    congr 1; ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit]; abel

/-- Relative to an asymptotic sequence, a finite expansion of order `N` implies every lower order
`M ≤ N`. -/
theorem HasFiniteAsymptoticExpansion.mono_nat (hφ : IsAsymptoticSeq l φ) {M N : ℕ} (hMN : M ≤ N)
    (h : HasFiniteAsymptoticExpansion l f a φ N) :
    HasFiniteAsymptoticExpansion l f a φ M := by
  have h1 := h.trans_isBigO (hφ.isBigO_of_le hMN)
  have h2 : (fun x ↦ ∑ k ∈ Finset.Ico (M + 1) (N + 1), a k • φ k x) =o[l] φ M :=
    isLittleO_sum_Ico hφ
  refine (h1.add h2).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  exact (sub_sum_range_eq_add_Ico (Nat.succ_le_succ hMN) x).symm

/-- Cofinal big-O characterization: if the `N`-term remainder is `O[l] (φ N)` for arbitrarily
large `N`, then `f` has the full asymptotic expansion. -/
theorem hasAsymptoticExpansion_of_cofinal_isBigO (hφ : IsAsymptoticSeq l φ)
    (h : ∀ M : ℕ, ∃ N ≥ M, (fun x ↦ f x - ∑ k ∈ Finset.range N, a k • φ k x) =O[l] φ N) :
    HasAsymptoticExpansion l f a φ := by
  intro M
  rcases h (M + 1) with ⟨N, hMN, hN⟩
  have h1 := hN.trans_isLittleO (hφ.isLittleO_of_lt (Nat.lt_of_succ_le hMN))
  have h2 : (fun x ↦ ∑ k ∈ Finset.Ico (M + 1) N, a k • φ k x) =o[l] φ M :=
    isLittleO_sum_Ico hφ
  refine (h1.add h2).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  exact (sub_sum_range_eq_add_Ico hMN x).symm

/-- Cofinal big-O characterization with `range (N + 1)`. -/
theorem hasAsymptoticExpansion_of_cofinal_isBigO_succ (hφ : IsAsymptoticSeq l φ)
    (h : ∀ M : ℕ, ∃ N ≥ M, (fun x ↦ f x - ∑ k ∈ Finset.range (N + 1), a k • φ k x) =O[l] φ N) :
    HasAsymptoticExpansion l f a φ := by
  intro M
  rcases h (M + 1) with ⟨N, hMN, hN⟩
  have h1 := hN.trans_isLittleO (hφ.isLittleO_of_lt (Nat.lt_of_succ_le hMN))
  have h2 : (fun x ↦ ∑ k ∈ Finset.Ico (M + 1) (N + 1), a k • φ k x) =o[l] φ M :=
    isLittleO_sum_Ico hφ
  refine (h1.add h2).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  exact (sub_sum_range_eq_add_Ico (Nat.le_succ_of_le hMN) x).symm

/-- Cofinal little-o characterization: finite expansions of arbitrarily large order imply a full
asymptotic expansion. -/
theorem hasAsymptoticExpansion_of_cofinal_finite (hφ : IsAsymptoticSeq l φ)
    (h : ∀ M : ℕ, ∃ N ≥ M, HasFiniteAsymptoticExpansion l f a φ N) :
    HasAsymptoticExpansion l f a φ :=
  fun M ↦ let ⟨_, hMN, hN⟩ := h M; hN.mono_nat hφ hMN

end Characterizations

/-! ### Leading term and asymptotic equivalence -/

section LeadingTerm

variable {α 𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {l : Filter α} {f : α → E} {a : ℕ → 𝕜} {φ : ℕ → α → E}

/-- When `a N ≠ 0`, a finite asymptotic expansion of order `N` is equivalent to the asymptotic
equivalence of the `N`-th remainder with `a N • φ N`. -/
theorem hasFiniteAsymptoticExpansion_iff_isEquivalent {N : ℕ} (ha : a N ≠ 0) :
    HasFiniteAsymptoticExpansion l f a φ N ↔
      (fun x ↦ f x - ∑ k ∈ Finset.range N, a k • φ k x) ~[l] (fun x ↦ a N • φ N x) := by
  have hsub : (fun x ↦ f x - ∑ k ∈ Finset.range N, a k • φ k x) - (fun x ↦ a N • φ N x) =
      (fun x ↦ f x - ∑ k ∈ Finset.range (N + 1), a k • φ k x) := by
    ext x; simp only [Pi.sub_apply, Finset.sum_range_succ]; abel
  rw [hasFiniteAsymptoticExpansion_iff]
  refine ⟨fun h ↦ IsLittleO.isEquivalent ?_, fun h ↦ ?_⟩
  · rw [hsub]; exact (isLittleO_const_smul_right ha).mpr h
  · have ho := h.isLittleO; rw [hsub] at ho; exact (isLittleO_const_smul_right ha).mp ho

/-- Scalar specialization (`E = 𝕜`): when `a N ≠ 0`, a finite asymptotic expansion of order `N`
is equivalent to `(f - ∑_{k < N} a k • φ k) ~[l] (a N * φ N)`. -/
theorem hasFiniteAsymptoticExpansion_iff_isEquivalent_mul {f : α → 𝕜} {φ : ℕ → α → 𝕜}
    {N : ℕ} (ha : a N ≠ 0) :
    HasFiniteAsymptoticExpansion l f a φ N ↔
      (fun x ↦ f x - ∑ k ∈ Finset.range N, a k • φ k x) ~[l] (fun x ↦ a N * φ N x) :=
  hasFiniteAsymptoticExpansion_iff_isEquivalent ha

/-- At order `0` with `a 0 ≠ 0`, `HasFiniteAsymptoticExpansion l f a φ 0` is equivalent to
`f ~[l] (a 0 • φ 0)`. -/
theorem hasFiniteAsymptoticExpansion_zero_iff_isEquivalent (ha : a 0 ≠ 0) :
    HasFiniteAsymptoticExpansion l f a φ 0 ↔ f ~[l] (fun x ↦ a 0 • φ 0 x) := by
  simpa using hasFiniteAsymptoticExpansion_iff_isEquivalent (l := l) (f := f) (a := a) (φ := φ) ha

end LeadingTerm

/-! ### Linearity, congruence, and filter monotonicity -/

section Algebra

variable {α β 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {l l' : Filter α} {f g : α → E} {a b : ℕ → 𝕜} {φ : ℕ → α → E}

/-- The zero function has the zero asymptotic expansion relative to any sequence `φ`. -/
theorem HasAsymptoticExpansion.zero (l : Filter α) (φ : ℕ → α → E) :
    HasAsymptoticExpansion l (0 : α → E) (0 : ℕ → 𝕜) φ := by
  intro N; simpa using isLittleO_zero (φ N) l

/-- Asymptotic expansions are closed under addition. -/
theorem HasAsymptoticExpansion.add
    (hf : HasAsymptoticExpansion l f a φ) (hg : HasAsymptoticExpansion l g b φ) :
    HasAsymptoticExpansion l (f + g) (a + b) φ := by
  intro N
  refine ((hf N).add (hg N)).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

/-- Asymptotic expansions are closed under negation. -/
theorem HasAsymptoticExpansion.neg (hf : HasAsymptoticExpansion l f a φ) :
    HasAsymptoticExpansion l (-f) (-a) φ := by
  intro N
  refine (hf N).neg_left.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]; abel

/-- Asymptotic expansions are closed under subtraction. -/
theorem HasAsymptoticExpansion.sub
    (hf : HasAsymptoticExpansion l f a φ) (hg : HasAsymptoticExpansion l g b φ) :
    HasAsymptoticExpansion l (f - g) (a - b) φ := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hf.add hg.neg

/-- Asymptotic expansions are closed under scalar multiplication. -/
theorem HasAsymptoticExpansion.smul (hf : HasAsymptoticExpansion l f a φ) (c : 𝕜) :
    HasAsymptoticExpansion l (c • f) (c • a) φ := by
  intro N
  refine ((hf N).const_smul_left c).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  simp only [Pi.smul_apply, smul_sub, Finset.smul_sum, smul_eq_mul, mul_smul]

/-- Eventual equality of functions preserves asymptotic expansions. -/
theorem HasAsymptoticExpansion.congr
    (hf : HasAsymptoticExpansion l f a φ) (hfg : f =ᶠ[l] g) :
    HasAsymptoticExpansion l g a φ := by
  intro N
  refine (hf N).congr' (hfg.mono fun x hx ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [hx]

/-- Eventual equality yields equivalence of asymptotic expansions. -/
theorem hasAsymptoticExpansion_congr (hfg : f =ᶠ[l] g) :
    HasAsymptoticExpansion l f a φ ↔ HasAsymptoticExpansion l g a φ :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Asymptotic expansions are monotone under refining the filter. -/
theorem HasAsymptoticExpansion.mono (hf : HasAsymptoticExpansion l f a φ) (hl : l' ≤ l) :
    HasAsymptoticExpansion l' f a φ :=
  fun N ↦ (hf N).mono hl

/-- Pulling back an asymptotic expansion along a map tending to `l`. -/
theorem HasAsymptoticExpansion.comp_tendsto {lβ : Filter β} {u : β → α}
    (hf : HasAsymptoticExpansion l f a φ) (hu : Tendsto u lβ l) :
    HasAsymptoticExpansion lβ (f ∘ u) a (fun n ↦ φ n ∘ u) :=
  fun N ↦ (hf N).comp_tendsto hu

end Algebra

/-! ### Uniqueness of coefficients and same-expansion criteria -/

section Uniqueness

variable {α 𝕜 E : Type*}

/-- If `φ` is frequently nonzero along `l` in a normed additive group, then `¬ (φ =o[l] φ)`. -/
theorem not_isLittleO_self_of_frequently_ne_zero [NormedAddCommGroup E]
    {l : Filter α} {φ : α → E} (h : ∃ᶠ x in l, φ x ≠ 0) :
    ¬ (φ =o[l] φ) := by
  intro ho
  have hhalf : ∀ᶠ x in l, ‖φ x‖ ≤ (1 / 2 : ℝ) * ‖φ x‖ :=
    ho.def (by norm_num : (0 : ℝ) < 1 / 2)
  rcases (h.and_eventually hhalf).exists with ⟨x, hne, hle⟩
  have hpos : 0 < ‖φ x‖ := norm_pos_iff.mpr hne
  linarith

section SeminormedUniqueness

variable [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {l : Filter α} {f g : α → E} {a b : ℕ → 𝕜} {φ : ℕ → α → E}

/-- Uniqueness of coefficients up to order `N` when no basis function up to `N` is little-o of
itself. -/
theorem coeff_eq_of_forall_le_finite {N : ℕ}
    (ha : ∀ k ≤ N, HasFiniteAsymptoticExpansion l f a φ k)
    (hb : ∀ k ≤ N, HasFiniteAsymptoticExpansion l f b φ k)
    (hne : ∀ k ≤ N, ¬ (φ k =o[l] φ k)) :
    ∀ k ≤ N, a k = b k := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind n ih =>
    have hsub : (fun x ↦ ∑ j ∈ Finset.range (n + 1), (a j - b j) • φ j x) =o[l] φ n := by
      refine ((hb n hk).sub (ha n hk)).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    have hterm : (fun x ↦ (a n - b n) • φ n x) =o[l] φ n := by
      refine hsub.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only; rw [Finset.sum_range_succ]
      have hzero : ∑ j ∈ Finset.range n, (a j - b j) • φ j x = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        rw [ih j hjn (hjn.le.trans hk), sub_self, zero_smul]
      rw [hzero, zero_add]
    by_contra hne_ab
    have hdiff : a n - b n ≠ 0 := sub_ne_zero.mpr hne_ab
    have hself : φ n =o[l] φ n := by
      refine (hterm.const_smul_left (a n - b n)⁻¹).congr'
        (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only [Pi.smul_apply]; rw [inv_smul_smul₀ hdiff]
    exact hne n hk hself

/-- Uniqueness of coefficients of a Poincaré asymptotic expansion. -/
theorem HasAsymptoticExpansion.coeff_eq
    (ha : HasAsymptoticExpansion l f a φ) (hb : HasAsymptoticExpansion l f b φ)
    (hne : ∀ n : ℕ, ¬ (φ n =o[l] φ n)) :
    a = b :=
  funext fun n ↦ coeff_eq_of_forall_le_finite
    (fun k _ ↦ ha.finite k) (fun k _ ↦ hb.finite k) (fun k _ ↦ hne k) n le_rfl

/-- Two functions share the same asymptotic expansion relative to `φ` if and only if their
difference is `o[l] (φ n)` for every `n`. -/
theorem hasAsymptoticExpansion_iff_sub_isLittleO (hf : HasAsymptoticExpansion l f a φ) :
    HasAsymptoticExpansion l g a φ ↔ ∀ n : ℕ, (fun x ↦ g x - f x) =o[l] φ n := by
  refine ⟨fun hg n ↦ ?_, fun h n ↦ ?_⟩
  · refine ((hg n).sub (hf n)).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl; abel_nf
  · refine ((h n).add (hf n)).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl; abel_nf

/-- Relative to an asymptotic sequence, being `o[l] (φ n)` for every `n` is equivalent to being
`O[l] (φ n)` for every `n`. -/
theorem forall_isLittleO_iff_forall_isBigO {F : Type*} [Norm F]
    {h : α → F} (hφ : IsAsymptoticSeq l φ) :
    (∀ n : ℕ, h =o[l] φ n) ↔ ∀ n : ℕ, h =O[l] φ n :=
  ⟨fun ho n ↦ (ho n).isBigO, fun hO n ↦ (hO (n + 1)).trans_isLittleO (hφ n)⟩

/-- Relative to an asymptotic sequence, two functions share the same asymptotic expansion if and
only if their difference is `O[l] (φ n)` for every `n`. -/
theorem hasAsymptoticExpansion_iff_sub_isBigO (hφ : IsAsymptoticSeq l φ)
    (hf : HasAsymptoticExpansion l f a φ) :
    HasAsymptoticExpansion l g a φ ↔ ∀ n : ℕ, (fun x ↦ g x - f x) =O[l] φ n :=
  (hasAsymptoticExpansion_iff_sub_isLittleO hf).trans (forall_isLittleO_iff_forall_isBigO hφ)

end SeminormedUniqueness

/-- Uniqueness of coefficients in a normed additive group when each `φ n` is frequently nonzero
along `l`. -/
theorem HasAsymptoticExpansion.coeff_eq_of_frequently_ne_zero [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} {f : α → E} {a b : ℕ → 𝕜}
    {φ : ℕ → α → E} (ha : HasAsymptoticExpansion l f a φ) (hb : HasAsymptoticExpansion l f b φ)
    (hfreq : ∀ n : ℕ, ∃ᶠ x in l, φ n x ≠ 0) :
    a = b :=
  ha.coeff_eq hb fun n ↦ not_isLittleO_self_of_frequently_ne_zero (hfreq n)

end Uniqueness

/-! ### Asymptotically equivalent sequences -/

section EquivSeq

variable {α 𝕜 E : Type*}

section SeminormedEquivSeq

variable [SeminormedAddCommGroup E] {l : Filter α} {φ ψ χ : ℕ → α → E}

/-- Asymptotic equivalence of sequences is reflexive. -/
theorem IsAsymptoticallyEquivSeq.refl (l : Filter α) (φ : ℕ → α → E) :
    IsAsymptoticallyEquivSeq l φ φ :=
  fun _ N _ ↦ by simpa using isLittleO_zero (φ N) l

/-- Each term `ψ n` of an asymptotically equivalent sequence is `O[l] (φ n)`. -/
theorem IsAsymptoticallyEquivSeq.isBigO (h : IsAsymptoticallyEquivSeq l φ ψ) (n : ℕ) :
    ψ n =O[l] φ n := by
  have h1 : (fun x ↦ ψ n x - φ n x) =O[l] φ n := (h n n le_rfl).isBigO
  refine (h1.add (isBigO_refl (φ n) l)).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only; abel

/-- Each term `φ n` is `O[l] (ψ n)` for an asymptotically equivalent sequence `ψ`. -/
theorem IsAsymptoticallyEquivSeq.isBigO_symm (h : IsAsymptoticallyEquivSeq l φ ψ) (n : ℕ) :
    φ n =O[l] ψ n := by
  refine IsBigO.of_bound (2 : ℝ) ?_
  filter_upwards [(h n n le_rfl).def (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  have hrev : ‖φ n x‖ - ‖ψ n x‖ ≤ ‖ψ n x - φ n x‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le (φ n x) (ψ n x)
  linarith

/-- Each term `ψ n` is `Θ[l] (φ n)` for asymptotically equivalent sequences. -/
theorem IsAsymptoticallyEquivSeq.isTheta (h : IsAsymptoticallyEquivSeq l φ ψ) (n : ℕ) :
    ψ n =Θ[l] φ n :=
  ⟨h.isBigO n, h.isBigO_symm n⟩

/-- Asymptotic equivalence of sequences is symmetric. -/
theorem IsAsymptoticallyEquivSeq.symm (h : IsAsymptoticallyEquivSeq l φ ψ) :
    IsAsymptoticallyEquivSeq l ψ φ := by
  intro n N hnN
  have hneg : (fun x ↦ φ n x - ψ n x) =o[l] φ N := by
    refine (h n N hnN).neg_left.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only; abel
  exact hneg.trans_isBigO (h.isBigO_symm N)

/-- Asymptotic equivalence of sequences is transitive. -/
theorem IsAsymptoticallyEquivSeq.trans
    (h₁ : IsAsymptoticallyEquivSeq l φ ψ) (h₂ : IsAsymptoticallyEquivSeq l ψ χ) :
    IsAsymptoticallyEquivSeq l φ χ := by
  intro n N hnN
  have h2 : (fun x ↦ χ n x - ψ n x) =o[l] φ N := (h₂ n N hnN).trans_isBigO (h₁.isBigO N)
  refine (h2.add (h₁ n N hnN)).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only; abel

/-- Asymptotic equivalence preserves the asymptotic sequence property. -/
theorem IsAsymptoticallyEquivSeq.isAsymptoticSeq (hφ : IsAsymptoticSeq l φ)
    (h : IsAsymptoticallyEquivSeq l φ ψ) :
    IsAsymptoticSeq l ψ :=
  fun n ↦ ((h.isBigO (n + 1)).trans_isLittleO (hφ n)).trans_isBigO (h.isBigO_symm n)

/-- Asymptotically equivalent sequences yield the same finite asymptotic expansions. -/
theorem IsAsymptoticallyEquivSeq.hasFiniteAsymptoticExpansion_iff
    [NormedField 𝕜] [NormedSpace 𝕜 E] {f : α → E} {a : ℕ → 𝕜} {N : ℕ}
    (h : IsAsymptoticallyEquivSeq l φ ψ) :
    HasFiniteAsymptoticExpansion l f a φ N ↔ HasFiniteAsymptoticExpansion l f a ψ N := by
  suffices imp : ∀ {φ' ψ' : ℕ → α → E}, IsAsymptoticallyEquivSeq l φ' ψ' →
      HasFiniteAsymptoticExpansion l f a φ' N → HasFiniteAsymptoticExpansion l f a ψ' N from
    ⟨imp h, imp h.symm⟩
  intro φ' ψ' heq hf
  rw [PaperLib.Analysis.Asymptotics.hasFiniteAsymptoticExpansion_iff] at hf ⊢
  have hdiff : (fun x ↦ ∑ k ∈ Finset.range (N + 1), a k • (ψ' k x - φ' k x)) =o[l] φ' N := by
    have hsum : (∑ k ∈ Finset.range (N + 1), fun x ↦ a k • (ψ' k x - φ' k x)) =o[l] φ' N :=
      IsLittleO.sum fun k hk ↦
        (heq k N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_smul_left (a k)
    refine hsum.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    simp [Finset.sum_apply]
  have hrem : (fun x ↦ f x - ∑ k ∈ Finset.range (N + 1), a k • ψ' k x) =o[l] φ' N := by
    refine (hf.sub hdiff).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only; simp only [smul_sub, Finset.sum_sub_distrib]; abel
  exact hrem.trans_isBigO (heq.isBigO_symm N)

/-- Asymptotically equivalent sequences yield the same Poincaré asymptotic expansions. -/
theorem IsAsymptoticallyEquivSeq.hasAsymptoticExpansion_iff
    [NormedField 𝕜] [NormedSpace 𝕜 E] {f : α → E} {a : ℕ → 𝕜}
    (h : IsAsymptoticallyEquivSeq l φ ψ) :
    HasAsymptoticExpansion l f a φ ↔ HasAsymptoticExpansion l f a ψ :=
  forall_congr' fun _ ↦ h.hasFiniteAsymptoticExpansion_iff

end SeminormedEquivSeq

/-- Termwise `IsEquivalent` extracted from `IsAsymptoticallyEquivSeq` in a normed additive group. -/
theorem IsAsymptoticallyEquivSeq.isEquivalent [NormedAddCommGroup E] {l : Filter α}
    {φ ψ : ℕ → α → E} (h : IsAsymptoticallyEquivSeq l φ ψ) (n : ℕ) :
    ψ n ~[l] φ n :=
  IsLittleO.isEquivalent (h n n le_rfl)

end EquivSeq

/-! ### Non-degenerate positive and negative witnesses -/

section Witnesses

/-- The inverse power scale `x ↦ x⁻¹ ^ n` is an asymptotic sequence as `x → +∞`. -/
theorem isAsymptoticSeq_inv_pow_atTop :
    IsAsymptoticSeq (atTop : Filter ℝ) (fun n x ↦ x⁻¹ ^ n) := by
  intro n
  have hinv : (fun x : ℝ ↦ x⁻¹) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr tendsto_inv_atTop_zero
  have hmul := (isBigO_refl (fun x : ℝ ↦ x⁻¹ ^ n) atTop).mul_isLittleO hinv
  exact hmul.congr' (Eventually.of_forall fun x ↦ (pow_succ x⁻¹ n).symm)
    (Eventually.of_forall fun x ↦ mul_one _)

/-- The geometric series `∑_{k=0}^∞ x⁻¹ ^ k` is a Poincaré asymptotic expansion of
`x ↦ (1 - x⁻¹)⁻¹` as `x → +∞`. -/
theorem hasAsymptoticExpansion_inv_one_sub_inv :
    HasAsymptoticExpansion (atTop : Filter ℝ) (fun x ↦ (1 - x⁻¹)⁻¹)
      (fun _ ↦ (1 : ℝ)) (fun n x ↦ x⁻¹ ^ n) := by
  intro N
  have hfactor : Tendsto (fun x : ℝ ↦ x⁻¹ * (1 - x⁻¹)⁻¹) atTop (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ (1 - x⁻¹)⁻¹) atTop (𝓝 ((1 - (0 : ℝ))⁻¹)) :=
      (tendsto_const_nhds.sub tendsto_inv_atTop_zero).inv₀ (by norm_num)
    simpa using tendsto_inv_atTop_zero.mul hsub
  have ho : (fun x : ℝ ↦ x⁻¹ * (1 - x⁻¹)⁻¹ * x⁻¹ ^ N) =o[atTop] (fun x : ℝ ↦ x⁻¹ ^ N) := by
    have h1 : (fun x : ℝ ↦ x⁻¹ * (1 - x⁻¹)⁻¹) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).mpr hfactor
    simpa [one_mul] using h1.mul_isBigO (isBigO_refl (fun x : ℝ ↦ x⁻¹ ^ N) atTop)
  refine ho.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hne : (1 : ℝ) - x⁻¹ ≠ 0 := by
    intro h
    have hx1 : x = 1 := by simpa using congrArg Inv.inv (show x⁻¹ = 1 by linarith)
    linarith
  have hgeom : (∑ k ∈ Finset.range (N + 1), x⁻¹ ^ k) * (1 - x⁻¹) = 1 - x⁻¹ ^ (N + 1) := by
    have h := geom_sum_mul x⁻¹ (N + 1); linarith
  simp only [one_smul]
  have hsum : ∑ k ∈ Finset.range (N + 1), x⁻¹ ^ k = (1 - x⁻¹ ^ (N + 1)) * (1 - x⁻¹)⁻¹ := by
    rw [← hgeom, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [hsum, pow_succ']; ring

/-- The constant-one sequence is not an asymptotic sequence as `x → +∞`. -/
theorem not_isAsymptoticSeq_const_one :
    ¬ IsAsymptoticSeq (atTop : Filter ℝ) (fun _ (_ : ℝ) ↦ (1 : ℝ)) := by
  intro h
  have hfreq : ∃ᶠ (_ : ℝ) in atTop, (1 : ℝ) ≠ 0 :=
    (Eventually.of_forall fun _ ↦ one_ne_zero).frequently
  exact not_isLittleO_self_of_frequently_ne_zero hfreq (h 0)

end Witnesses

end PaperLib.Analysis.Asymptotics
