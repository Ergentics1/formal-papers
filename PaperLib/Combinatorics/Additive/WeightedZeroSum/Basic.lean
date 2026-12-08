module

public import CslibFrontier.Foundations.NumberTheory.Primality.Witness
public import Mathlib.Data.List.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Infix

/-!
# Weighted Zero-Sum Sequences, Weighted Davenport Constants, and Modular Lifting

Foundational theory of $A$-weighted zero-sum sequences, subsequences, and consecutive subsequences
(infixes) in additive commutative monoids equipped with a scalar action, the weighted Davenport
constant $D_A(M)$ and weighted consecutive zero-sum constant $C_A(M)$ together with $D$-extremal
and $C$-extremal sequences, prefix-sum pigeonhole bounds over finite abelian groups, and coprime
divisor and Chinese Remainder Theorem lifting for residue rings $\mathbb{Z}/n\mathbb{Z}$.

## Main declarations

* **Weighted zero-sum sequences, subsequences, and infixes**:
  `AddCommMonoid.IsWeightedZeroSumSeq`, `AddCommMonoid.HasWeightedZeroSumSubseq`,
  `AddCommMonoid.HasWeightedZeroSumInfix`, `AddCommMonoid.isWeightedZeroSumSeq_iff_fin`,
  `AddCommMonoid.IsWeightedZeroSumSeq.perm`, `List.Perm.isWeightedZeroSumSeq_iff`,
  `AddCommMonoid.HasWeightedZeroSumSubseq.perm`, `List.Perm.hasWeightedZeroSumSubseq_iff_of_perm`,
  `AddCommMonoid.HasWeightedZeroSumInfix.reverse`,
  `AddCommMonoid.hasWeightedZeroSumInfix_reverse_iff`,
  `AddCommMonoid.isWeightedZeroSumSeq_singleton_zero`,
  `AddCommMonoid.hasWeightedZeroSumInfix_of_zero_mem`,
  `AddCommMonoid.hasWeightedZeroSumSubseq_of_zero_mem`,
  `AddCommMonoid.IsWeightedZeroSumSeq.filter_ne_zero`,
  `AddCommMonoid.isWeightedZeroSumSeq_filter_ne_zero_iff`,
  `AddCommMonoid.IsWeightedZeroSumSeq.map`, `AddCommMonoid.IsWeightedZeroSumSeq.map_ringHom`,
  `AddCommMonoid.HasWeightedZeroSumSubseq.map_ringHom`,
  `AddCommMonoid.HasWeightedZeroSumInfix.map_ringHom`, `RingEquiv.isWeightedZeroSumSeq_map_iff`.
* **Weighted Davenport and consecutive zero-sum constants and extremal sequences**:
  `AddCommMonoid.weightedDavenportConst`, `AddCommMonoid.weightedConsecZeroSumConst`,
  `AddCommMonoid.IsDExtremalSeq`, `AddCommMonoid.IsCExtremalSeq`, `List.Perm.isDExtremalSeq_iff`,
  `AddCommMonoid.isCExtremalSeq_reverse_iff`, `AddCommMonoid.weightedDavenportConst_eq_one_iff`,
  `AddCommMonoid.weightedConsecZeroSumConst_eq_one_iff`,
  `AddCommMonoid.hasWeightedZeroSumInfix_of_card_le`, `AddCommMonoid.one_le_weightedDavenportConst`,
  `AddCommMonoid.one_le_weightedConsecZeroSumConst`,
  `AddCommMonoid.weightedDavenportConst_le_weightedConsecZeroSumConst`,
  `AddCommMonoid.weightedConsecZeroSumConst_le_card`, `AddCommMonoid.weightedDavenportConst_eq_iff`,
  `AddCommMonoid.weightedConsecZeroSumConst_eq_iff`, `AddCommMonoid.two_le_weightedDavenportConst`,
  `AddCommMonoid.two_le_weightedConsecZeroSumConst`, `AddCommMonoid.exists_isDExtremalSeq`,
  `AddCommMonoid.exists_isCExtremalSeq`,
  `AddCommMonoid.IsDExtremalSeq.of_subset_of_weightedDavenportConst_eq`,
  `AddCommMonoid.IsCExtremalSeq.of_subset_of_weightedConsecZeroSumConst_eq`,
  `AddCommMonoid.weightedZeroSum_zmod_four_witness`.
* **Modular divisibility, coprime-divisor lifting, and Chinese Remainder decoupling**:
  `ZMod.natCast_dvd_iff_castHom_eq_zero`, `ZMod.chineseRemainderUnits`,
  `ZMod.isWeightedZeroSumSeq_of_dvd_of_coprime`,
  `ZMod.hasWeightedZeroSumSubseq_of_dvd_of_coprime`,
  `ZMod.hasWeightedZeroSumInfix_of_dvd_of_coprime`,
  `ZMod.isWeightedZeroSumSeq_of_dvd_div_of_coprime`, `ZMod.isWeightedZeroSumSeq_of_coprime_mul`,
  `ZMod.isWeightedZeroSumSeq_iff_of_coprime_mul`, `ZMod.isWeightedZeroSumSeq_iff_of_image_eq_prod`,
  `ZMod.isWeightedZeroSumSeq_of_coprime_mul_units`,
  `ZMod.isWeightedZeroSumSeq_isUnit_iff_of_coprime_mul`.
-/

public section

open scoped List

private lemma sum_fin_length_map {α β M : Type*} [AddCommMonoid M] (f : α → β) (S : List α)
    (F : Fin (S.map f).length → M) :
    ∑ i : Fin (S.map f).length, F i = ∑ j : Fin S.length, F (j.cast (List.length_map f).symm) :=
  Finset.sum_bij (fun i _ ↦ i.cast (List.length_map f)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j _ ↦ ⟨j.cast (List.length_map f).symm, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

private lemma perm_filter_append_not {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.Perm (L.filter p ++ L.filter (fun x ↦ !p x))
  | [] => List.Perm.nil
  | x :: L => by
    have ih := perm_filter_append_not p L
    cases hpx : p x with
    | false => simpa [List.filter, hpx] using (ih.cons x).trans List.perm_middle.symm
    | true => simpa [List.filter, hpx] using ih.cons x

/-! ### 1. Weighted zero-sum sequences, subsequences, and infixes -/

namespace AddCommMonoid

section Basic

variable {R M : Type*} [AddCommMonoid M] [SMul R M] {A B : Set R} {S S₁ S₂ : List M}

/-- A finite sequence $S$ in an additive commutative monoid $M$ is an *$A$-weighted zero-sum
sequence* (for $A \subseteq R$) if $S$ is nonempty and admits a weight list $w$ of the same length
with entries in $A$ such that $\sum_i w_i \cdot S_i = 0$. -/
def IsWeightedZeroSumSeq (A : Set R) (S : List M) : Prop :=
  S ≠ [] ∧ ∃ w : List R, w.length = S.length ∧ (∀ a ∈ w, a ∈ A) ∧
    (List.zipWith (· • ·) w S).sum = 0

theorem isWeightedZeroSumSeq_def (A : Set R) (S : List M) :
    IsWeightedZeroSumSeq A S = (S ≠ [] ∧ ∃ w : List R, w.length = S.length ∧
      (∀ a ∈ w, a ∈ A) ∧ (List.zipWith (· • ·) w S).sum = 0) := by rfl

@[grind =] theorem isWeightedZeroSumSeq_iff :
    IsWeightedZeroSumSeq A S ↔ S ≠ [] ∧ ∃ w : List R, w.length = S.length ∧
      (∀ a ∈ w, a ∈ A) ∧ (List.zipWith (· • ·) w S).sum = 0 := by rfl

/-- A finite sequence $S$ in $M$ *has an $A$-weighted zero-sum subsequence* if some sublist $T$ of
$S$ is an $A$-weighted zero-sum sequence. -/
def HasWeightedZeroSumSubseq (A : Set R) (S : List M) : Prop :=
  ∃ T : List M, T <+ S ∧ IsWeightedZeroSumSeq A T

theorem hasWeightedZeroSumSubseq_def (A : Set R) (S : List M) :
    HasWeightedZeroSumSubseq A S = ∃ T : List M, T <+ S ∧ IsWeightedZeroSumSeq A T := by rfl

@[grind =] theorem hasWeightedZeroSumSubseq_iff :
    HasWeightedZeroSumSubseq A S ↔ ∃ T : List M, T <+ S ∧ IsWeightedZeroSumSeq A T := by rfl

/-- A finite sequence $S$ in $M$ *has an $A$-weighted consecutive zero-sum subsequence* (infix) if
some contiguous sublist $T$ of $S$ is an $A$-weighted zero-sum sequence. -/
def HasWeightedZeroSumInfix (A : Set R) (S : List M) : Prop :=
  ∃ T : List M, T <:+: S ∧ IsWeightedZeroSumSeq A T

theorem hasWeightedZeroSumInfix_def (A : Set R) (S : List M) :
    HasWeightedZeroSumInfix A S = ∃ T : List M, T <:+: S ∧ IsWeightedZeroSumSeq A T := by rfl

@[grind =] theorem hasWeightedZeroSumInfix_iff :
    HasWeightedZeroSumInfix A S ↔ ∃ T : List M, T <:+: S ∧ IsWeightedZeroSumSeq A T := by rfl

@[simp, grind .] theorem not_isWeightedZeroSumSeq_nil (A : Set R) :
    ¬ IsWeightedZeroSumSeq A ([] : List M) := fun h ↦ h.1 rfl

@[simp, grind .] theorem not_hasWeightedZeroSumSubseq_nil (A : Set R) :
    ¬ HasWeightedZeroSumSubseq A ([] : List M) := fun ⟨_, hT, hS⟩ ↦ hS.1 (List.sublist_nil.mp hT)

@[simp, grind .] theorem not_hasWeightedZeroSumInfix_nil (A : Set R) :
    ¬ HasWeightedZeroSumInfix A ([] : List M) := fun ⟨_, hT, hS⟩ ↦ hS.1 (List.infix_nil.mp hT)

/-- Every $A$-weighted zero-sum sequence is nonempty. -/
theorem IsWeightedZeroSumSeq.ne_nil (h : IsWeightedZeroSumSeq A S) : S ≠ [] := h.1

/-- Every $A$-weighted zero-sum sequence is an $A$-weighted zero-sum infix of itself. -/
theorem IsWeightedZeroSumSeq.hasWeightedZeroSumInfix (h : IsWeightedZeroSumSeq A S) :
    HasWeightedZeroSumInfix A S := ⟨S, List.infix_rfl, h⟩

/-- Every $A$-weighted zero-sum infix is an $A$-weighted zero-sum subsequence. -/
theorem HasWeightedZeroSumInfix.hasWeightedZeroSumSubseq (h : HasWeightedZeroSumInfix A S) :
    HasWeightedZeroSumSubseq A S := let ⟨T, hT, hS⟩ := h; ⟨T, hT.sublist, hS⟩

/-- Every $A$-weighted zero-sum sequence is an $A$-weighted zero-sum subsequence of itself. -/
theorem IsWeightedZeroSumSeq.hasWeightedZeroSumSubseq (h : IsWeightedZeroSumSeq A S) :
    HasWeightedZeroSumSubseq A S := h.hasWeightedZeroSumInfix.hasWeightedZeroSumSubseq

@[simp] theorem isWeightedZeroSumSeq_singleton_iff {x : M} :
    IsWeightedZeroSumSeq A [x] ↔ ∃ a ∈ A, a • x = 0 := by
  refine ⟨?_, fun ⟨a, ha, hax⟩ ↦
    ⟨List.cons_ne_nil _ _, [a], rfl, fun b hb ↦ (List.mem_singleton.mp hb) ▸ ha, by simp [hax]⟩⟩
  rintro ⟨-, _ | ⟨a, _ | _⟩, hwlen, hwA, hsum⟩ <;> simp at hwlen
  exact ⟨a, hwA a List.mem_cons_self, by simpa using hsum⟩

@[simp] theorem hasWeightedZeroSumSubseq_singleton_iff {x : M} :
    HasWeightedZeroSumSubseq A [x] ↔ ∃ a ∈ A, a • x = 0 := by
  refine ⟨fun ⟨T, hT, hS⟩ ↦ ?_, fun h ↦
    (isWeightedZeroSumSeq_singleton_iff.mpr h).hasWeightedZeroSumSubseq⟩
  rcases List.sublist_singleton.mp hT with rfl | rfl
  · exact absurd rfl hS.ne_nil
  · exact isWeightedZeroSumSeq_singleton_iff.mp hS

@[simp] theorem hasWeightedZeroSumInfix_singleton_iff {x : M} :
    HasWeightedZeroSumInfix A [x] ↔ ∃ a ∈ A, a • x = 0 :=
  ⟨fun h ↦ hasWeightedZeroSumSubseq_singleton_iff.mp h.hasWeightedZeroSumSubseq,
    fun h ↦ (isWeightedZeroSumSeq_singleton_iff.mpr h).hasWeightedZeroSumInfix⟩

theorem isWeightedZeroSumSeq_pair_iff {x₁ x₂ : M} :
    IsWeightedZeroSumSeq A [x₁, x₂] ↔ ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ • x₁ + a₂ • x₂ = 0 := by
  refine ⟨?_, fun ⟨a₁, ha₁, a₂, ha₂, hsum⟩ ↦ ⟨List.cons_ne_nil _ _, [a₁, a₂], rfl, ?_,
    by simpa [add_assoc] using hsum⟩⟩
  · rintro ⟨-, _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩, hwlen, hwA, hsum⟩ <;> simp at hwlen
    exact ⟨a₁, hwA _ List.mem_cons_self, a₂,
      hwA _ (List.mem_cons_of_mem _ List.mem_cons_self), by simpa using hsum⟩
  · intro b hb; rcases List.mem_cons.mp hb with rfl | hb
    · exact ha₁
    · exact List.mem_singleton.mp hb ▸ ha₂

theorem isWeightedZeroSumSeq_triple_iff {x₁ x₂ x₃ : M} :
    IsWeightedZeroSumSeq A [x₁, x₂, x₃] ↔
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, a₁ • x₁ + a₂ • x₂ + a₃ • x₃ = 0 := by
  refine ⟨?_, fun ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hsum⟩ ↦ ⟨List.cons_ne_nil _ _, [a₁, a₂, a₃], rfl, ?_,
    by simpa [add_assoc] using hsum⟩⟩
  · rintro ⟨-, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩, hwlen, hwA, hsum⟩ <;> simp at hwlen
    exact ⟨a₁, hwA _ List.mem_cons_self, a₂, hwA _ (List.mem_cons_of_mem _ List.mem_cons_self),
      a₃, hwA _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      by simpa [add_assoc] using hsum⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> assumption

/-- Indexed-sum equivalence: $S$ is an $A$-weighted zero-sum sequence iff $S \neq []$ and there
exists $w : \mathrm{Fin}\,S.\mathrm{length} \to R$ in $A$ with $\sum_i w(i) \cdot S[i] = 0$. -/
theorem isWeightedZeroSumSeq_iff_fin :
    IsWeightedZeroSumSeq A S ↔
      S ≠ [] ∧ ∃ w : Fin S.length → R, (∀ i, w i ∈ A) ∧ ∑ i : Fin S.length, w i • S[i] = 0 := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hwlen, hwA, hsum⟩
    refine ⟨fun i ↦ w[i.1]'(by omega), fun i ↦ hwA _ (List.getElem_mem _), ?_⟩
    have hzip : List.zipWith (· • ·) w S =
        List.ofFn (fun i : Fin S.length ↦ w[i.1]'(by omega) • S[i]) := by
      apply List.ext_getElem <;> simp [hwlen]
    rwa [hzip, Fin.sum_ofFn] at hsum
  · rintro ⟨w, hwA, hsum⟩
    refine ⟨List.ofFn w, List.length_ofFn, fun a ha ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact hwA i
    · have hzip : List.zipWith (· • ·) (List.ofFn w) S =
          List.ofFn (fun i : Fin S.length ↦ w i • S[i]) := by
        apply List.ext_getElem <;> simp
      rwa [hzip, Fin.sum_ofFn]

/-- A nonempty sequence whose scalar-multiplied sum by a single weight $a \in A$ vanishes is an
$A$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_of_const_weight (hS : S ≠ []) {a : R} (ha : a ∈ A)
    (hsum : (S.map (a • ·)).sum = 0) : IsWeightedZeroSumSeq A S := by
  refine ⟨hS, List.replicate S.length a, List.length_replicate,
    fun b hb ↦ (List.eq_of_mem_replicate hb) ▸ ha, ?_⟩
  have hzip : List.zipWith (· • ·) (List.replicate S.length a) S = S.map (a • ·) := by
    apply List.ext_getElem <;> simp
  rwa [hzip]

@[simp] theorem isWeightedZeroSumSeq_singleton_weight_iff {a : R} :
    IsWeightedZeroSumSeq ({a} : Set R) S ↔ S ≠ [] ∧ (S.map (a • ·)).sum = 0 := by
  refine ⟨fun ⟨hS, w, hwlen, hwA, hsum⟩ ↦ ⟨hS, ?_⟩,
    fun ⟨hS, hsum⟩ ↦ isWeightedZeroSumSeq_of_const_weight hS rfl hsum⟩
  have hw : w = List.replicate S.length a := by
    apply List.ext_getElem; · simp [hwlen]
    intro i hi₁ _; simpa using hwA w[i] (List.getElem_mem hi₁)
  subst hw
  have hzip : List.zipWith (· • ·) (List.replicate S.length a) S = S.map (a • ·) := by
    apply List.ext_getElem <;> simp
  rwa [← hzip]

/-- Enlarging the weight set preserves $A$-weighted zero-sum sequences. -/
theorem IsWeightedZeroSumSeq.mono (h : IsWeightedZeroSumSeq A S) (hAB : A ⊆ B) :
    IsWeightedZeroSumSeq B S :=
  let ⟨hS, w, hwlen, hwA, hsum⟩ := h; ⟨hS, w, hwlen, fun a ha ↦ hAB (hwA a ha), hsum⟩

/-- Enlarging the weight set preserves existence of weighted zero-sum subsequences. -/
theorem HasWeightedZeroSumSubseq.mono (h : HasWeightedZeroSumSubseq A S) (hAB : A ⊆ B) :
    HasWeightedZeroSumSubseq B S := let ⟨T, hTS, hT⟩ := h; ⟨T, hTS, hT.mono hAB⟩

/-- Enlarging the weight set preserves existence of weighted zero-sum infixes. -/
theorem HasWeightedZeroSumInfix.mono (h : HasWeightedZeroSumInfix A S) (hAB : A ⊆ B) :
    HasWeightedZeroSumInfix B S := let ⟨T, hTS, hT⟩ := h; ⟨T, hTS, hT.mono hAB⟩

/-- Concatenating two $A$-weighted zero-sum sequences yields an $A$-weighted zero-sum sequence. -/
theorem IsWeightedZeroSumSeq.append (h₁ : IsWeightedZeroSumSeq A S₁)
    (h₂ : IsWeightedZeroSumSeq A S₂) : IsWeightedZeroSumSeq A (S₁ ++ S₂) := by
  obtain ⟨hS₁, w₁, hwlen₁, hwA₁, hsum₁⟩ := h₁
  obtain ⟨-, w₂, hwlen₂, hwA₂, hsum₂⟩ := h₂
  refine ⟨List.append_ne_nil_of_left_ne_nil hS₁ S₂, w₁ ++ w₂, by simp [hwlen₁, hwlen₂],
    fun a ha ↦ (List.mem_append.mp ha).elim (hwA₁ a) (hwA₂ a), ?_⟩
  rw [List.zipWith_append hwlen₁, List.sum_append, hsum₁, hsum₂, add_zero]

/-- Monotonicity of `AddCommMonoid.HasWeightedZeroSumSubseq` along `List.Sublist`. -/
theorem HasWeightedZeroSumSubseq.sublist (h : HasWeightedZeroSumSubseq A S₁) (hsub : S₁ <+ S₂) :
    HasWeightedZeroSumSubseq A S₂ := let ⟨T, hTS₁, hT⟩ := h; ⟨T, hTS₁.trans hsub, hT⟩

/-- Monotonicity of `AddCommMonoid.HasWeightedZeroSumInfix` along `List.IsInfix`. -/
theorem HasWeightedZeroSumInfix.infix (h : HasWeightedZeroSumInfix A S₁) (hinf : S₁ <:+: S₂) :
    HasWeightedZeroSumInfix A S₂ := let ⟨T, hTS₁, hT⟩ := h; ⟨T, hTS₁.trans hinf, hT⟩

/-- Left-appending a list preserves `AddCommMonoid.HasWeightedZeroSumInfix`. -/
theorem HasWeightedZeroSumInfix.append_left (h : HasWeightedZeroSumInfix A S) (L : List M) :
    HasWeightedZeroSumInfix A (L ++ S) := h.infix ⟨L, [], by simp⟩

/-- Right-appending a list preserves `AddCommMonoid.HasWeightedZeroSumInfix`. -/
theorem HasWeightedZeroSumInfix.append_right (h : HasWeightedZeroSumInfix A S) (L : List M) :
    HasWeightedZeroSumInfix A (S ++ L) := h.infix ⟨[], L, by simp⟩

private lemma exists_perm_zipWith_sum_eq (hp : S₁.Perm S₂) :
    ∀ w₁ : List R, w₁.length = S₁.length → ∃ w₂ : List R, w₂.Perm w₁ ∧
      (List.zipWith (· • ·) w₂ S₂).sum = (List.zipWith (· • ·) w₁ S₁).sum := by
  induction hp with
  | nil =>
    rintro (_ | _) hw₁
    · exact ⟨[], List.Perm.nil, rfl⟩
    · simp at hw₁
  | cons x _ ih =>
    rintro (_ | ⟨a, u₁⟩) hw₁; · simp at hw₁
    obtain ⟨u₂, hpu, hsum⟩ := ih u₁ (Nat.succ.inj hw₁)
    exact ⟨a :: u₂, hpu.cons a, by simp [hsum]⟩
  | swap x y L =>
    rintro (_ | ⟨a, _ | ⟨b, v⟩⟩) hw₁
    · simp at hw₁
    · simp at hw₁
    · exact ⟨b :: a :: v, List.Perm.swap a b v, by simp [add_left_comm]⟩
  | trans hp₁ _ ih₁ ih₂ =>
    intro w₁ hw₁
    obtain ⟨w', hpw', hsum₁⟩ := ih₁ w₁ hw₁
    obtain ⟨w₂, hpw₂, hsum₂⟩ := ih₂ w' (hpw'.length_eq.trans (hw₁.trans hp₁.length_eq))
    exact ⟨w₂, hpw₂.trans hpw', hsum₂.trans hsum₁⟩

/-- Permuting a sequence preserves `AddCommMonoid.IsWeightedZeroSumSeq`. -/
theorem IsWeightedZeroSumSeq.perm (h : IsWeightedZeroSumSeq A S₁) (hp : S₁.Perm S₂) :
    IsWeightedZeroSumSeq A S₂ := by
  obtain ⟨hS₁, w₁, hwlen₁, hwA₁, hsum₁⟩ := h
  obtain ⟨w₂, hpw₂, hsum₂⟩ := exists_perm_zipWith_sum_eq hp w₁ hwlen₁
  refine ⟨?_, w₂, hpw₂.length_eq.trans (hwlen₁.trans hp.length_eq),
    fun a ha ↦ hwA₁ a (hpw₂.subset ha), hsum₂.trans hsum₁⟩
  rintro rfl; exact hS₁ (by simpa using hp)

private lemma exists_sublist_perm_of_perm {α : Type*} {L₁ L₂ : List α} (hp : L₁.Perm L₂) :
    ∀ {T : List α}, T <+ L₁ → ∃ T' : List α, T' <+ L₂ ∧ T.Perm T' := by
  induction hp with
  | nil => intro T hT; cases hT; exact ⟨[], .slnil, .nil⟩
  | cons x _ ih =>
    intro T hT; cases hT with
    | cons _ hsub => obtain ⟨T', hT's, hT'p⟩ := ih hsub; exact ⟨T', .cons x hT's, hT'p⟩
    | cons_cons _ hsub =>
      obtain ⟨U', hU's, hU'p⟩ := ih hsub; exact ⟨x :: U', .cons_cons x hU's, hU'p.cons x⟩
  | swap x y L =>
    intro T hT; cases hT with
    | cons _ hsub =>
      cases hsub with
      | cons _ hsub₂ => exact ⟨T, .cons _ (.cons _ hsub₂), .refl T⟩
      | cons_cons _ hsub₂ => exact ⟨_, .cons_cons _ (.cons _ hsub₂), .refl _⟩
    | cons_cons _ hsub =>
      cases hsub with
      | cons _ hsub₂ => exact ⟨_, .cons _ (.cons_cons _ hsub₂), .refl _⟩
      | cons_cons _ hsub₂ => exact ⟨_ :: _ :: _, .cons_cons _ (.cons_cons _ hsub₂), .swap _ _ _⟩
  | trans _ _ ih₁ ih₂ =>
    intro T hT
    obtain ⟨T₁, hT₁s, hT₁p⟩ := ih₁ hT
    obtain ⟨T₂, hT₂s, hT₂p⟩ := ih₂ hT₁s
    exact ⟨T₂, hT₂s, hT₁p.trans hT₂p⟩

/-- Permuting a sequence preserves `AddCommMonoid.HasWeightedZeroSumSubseq`. -/
theorem HasWeightedZeroSumSubseq.perm (h : HasWeightedZeroSumSubseq A S₁) (hp : S₁.Perm S₂) :
    HasWeightedZeroSumSubseq A S₂ :=
  let ⟨_, hTS₁, hT⟩ := h; let ⟨T', hT'S₂, hTp⟩ := exists_sublist_perm_of_perm hp hTS₁
  ⟨T', hT'S₂, hT.perm hTp⟩

/-- Reversing a sequence preserves `AddCommMonoid.HasWeightedZeroSumInfix`. -/
theorem HasWeightedZeroSumInfix.reverse (h : HasWeightedZeroSumInfix A S) :
    HasWeightedZeroSumInfix A S.reverse := by
  obtain ⟨T, ⟨L₁, L₂, rfl⟩, hT⟩ := h
  exact ⟨T.reverse, ⟨L₂.reverse, L₁.reverse, by simp [List.append_assoc]⟩,
    hT.perm T.reverse_perm.symm⟩

/-- Reversal invariance of `AddCommMonoid.HasWeightedZeroSumInfix`. -/
@[simp] theorem hasWeightedZeroSumInfix_reverse_iff :
    HasWeightedZeroSumInfix A S.reverse ↔ HasWeightedZeroSumInfix A S :=
  ⟨fun h ↦ List.reverse_reverse S ▸ h.reverse, HasWeightedZeroSumInfix.reverse⟩

end Basic

end AddCommMonoid

namespace List.Perm

/-- Permutation invariance of `AddCommMonoid.IsWeightedZeroSumSeq`. -/
theorem isWeightedZeroSumSeq_iff {R M : Type*} [AddCommMonoid M] [SMul R M]
    {A : Set R} {S₁ S₂ : List M} (hp : S₁.Perm S₂) :
    AddCommMonoid.IsWeightedZeroSumSeq A S₁ ↔ AddCommMonoid.IsWeightedZeroSumSeq A S₂ :=
  ⟨fun h ↦ h.perm hp, fun h ↦ h.perm hp.symm⟩

/-- Permutation invariance of `AddCommMonoid.HasWeightedZeroSumSubseq`. -/
theorem hasWeightedZeroSumSubseq_iff_of_perm {R M : Type*} [AddCommMonoid M] [SMul R M]
    {A : Set R} {S₁ S₂ : List M} (hp : S₁.Perm S₂) :
    AddCommMonoid.HasWeightedZeroSumSubseq A S₁ ↔ AddCommMonoid.HasWeightedZeroSumSubseq A S₂ :=
  ⟨fun h ↦ h.perm hp, fun h ↦ h.perm hp.symm⟩

end List.Perm

namespace AddCommMonoid

section SMulZeroClass

variable {R M : Type*} [AddCommMonoid M] [SMulZeroClass R M] {A : Set R} {T S : List M}

/-- For any nonempty weight set $A$, the singleton $[0]$ is an $A$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_singleton_zero (hA : A.Nonempty) :
    IsWeightedZeroSumSeq A [(0 : M)] :=
  let ⟨a, ha⟩ := hA; isWeightedZeroSumSeq_singleton_iff.mpr ⟨a, ha, smul_zero a⟩

/-- Any sequence containing $0$ has an $A$-weighted zero-sum infix whenever $A$ is nonempty. -/
theorem hasWeightedZeroSumInfix_of_zero_mem (hA : A.Nonempty) (h0 : (0 : M) ∈ S) :
    HasWeightedZeroSumInfix A S :=
  ⟨[0], (List.singleton_infix_iff 0 S).mpr h0, isWeightedZeroSumSeq_singleton_zero hA⟩

/-- Any sequence containing $0$ has an $A$-weighted zero-sum subsequence when $A$ is nonempty. -/
theorem hasWeightedZeroSumSubseq_of_zero_mem (hA : A.Nonempty) (h0 : (0 : M) ∈ S) :
    HasWeightedZeroSumSubseq A S :=
  (hasWeightedZeroSumInfix_of_zero_mem hA h0).hasWeightedZeroSumSubseq

/-- Every entry of a sequence without an $A$-weighted zero-sum infix ($A \neq \emptyset$) is
nonzero. -/
theorem ne_zero_of_mem_of_not_hasWeightedZeroSumInfix (hA : A.Nonempty)
    (hS : ¬ HasWeightedZeroSumInfix A S) {x : M} (hx : x ∈ S) : x ≠ 0 :=
  fun hx0 ↦ hS (hasWeightedZeroSumInfix_of_zero_mem hA (hx0 ▸ hx))

/-- Every entry of a sequence without an $A$-weighted zero-sum subsequence ($A \neq \emptyset$) is
nonzero. -/
theorem ne_zero_of_mem_of_not_hasWeightedZeroSumSubseq (hA : A.Nonempty)
    (hS : ¬ HasWeightedZeroSumSubseq A S) {x : M} (hx : x ∈ S) : x ≠ 0 :=
  fun hx0 ↦ hS (hasWeightedZeroSumSubseq_of_zero_mem hA (hx0 ▸ hx))

/-- Prepending $0$ preserves $A$-weighted zero-sum sequences when $A$ is nonempty. -/
theorem IsWeightedZeroSumSeq.cons_zero (h : IsWeightedZeroSumSeq A S) (hA : A.Nonempty) :
    IsWeightedZeroSumSeq A (0 :: S) := by
  simpa using (isWeightedZeroSumSeq_singleton_zero hA).append h

/-- Appending $[0]$ preserves $A$-weighted zero-sum sequences when $A$ is nonempty. -/
theorem IsWeightedZeroSumSeq.append_singleton_zero (h : IsWeightedZeroSumSeq A S)
    (hA : A.Nonempty) : IsWeightedZeroSumSeq A (S ++ [0]) :=
  h.append (isWeightedZeroSumSeq_singleton_zero hA)

/-- Stripping a leading $0$ from $0 :: S$ when $S \neq []$. -/
theorem IsWeightedZeroSumSeq.of_cons_zero (h : IsWeightedZeroSumSeq A (0 :: S)) (hS : S ≠ []) :
    IsWeightedZeroSumSeq A S := by
  obtain ⟨-, _ | ⟨a, w⟩, hwlen, hwA, hsum⟩ := h; · simp at hwlen
  exact ⟨hS, w, Nat.succ.inj hwlen, fun b hb ↦ hwA b (List.mem_cons_of_mem a hb),
    by simpa [smul_zero] using hsum⟩

/-- Stripping a trailing $0$ from $S \mathbin{++} [0]$ when $S \neq []$. -/
theorem IsWeightedZeroSumSeq.of_append_singleton_zero (h : IsWeightedZeroSumSeq A (S ++ [0]))
    (hS : S ≠ []) : IsWeightedZeroSumSeq A S :=
  (h.perm (List.perm_append_singleton 0 S)).of_cons_zero hS

theorem isWeightedZeroSumSeq_cons_zero_iff (hA : A.Nonempty) (hS : S ≠ []) :
    IsWeightedZeroSumSeq A (0 :: S) ↔ IsWeightedZeroSumSeq A S :=
  ⟨fun h ↦ h.of_cons_zero hS, fun h ↦ h.cons_zero hA⟩

theorem isWeightedZeroSumSeq_append_zero_iff (hA : A.Nonempty) (hS : S ≠ []) :
    IsWeightedZeroSumSeq A (S ++ [0]) ↔ IsWeightedZeroSumSeq A S :=
  ⟨fun h ↦ h.of_append_singleton_zero hS, fun h ↦ h.append_singleton_zero hA⟩

/-- Zero-padding: if $S$ is a permutation of $T \mathbin{++} Z$ where all entries of $Z$ are $0$
and $T$ is an $A$-weighted zero-sum sequence ($A \neq \emptyset$), then so is $S$. -/
theorem IsWeightedZeroSumSeq.of_sublist_of_zeros (hT : IsWeightedZeroSumSeq A T)
    (hA : A.Nonempty) {Z : List M} (hZ : ∀ z ∈ Z, z = 0) (hp : S.Perm (T ++ Z)) :
    IsWeightedZeroSumSeq A S := by
  suffices IsWeightedZeroSumSeq A (T ++ Z) from this.perm hp.symm
  clear hp; induction Z generalizing T with
  | nil => rwa [List.append_nil]
  | cons z Z ih =>
    obtain rfl := hZ z List.mem_cons_self
    simpa [List.append_assoc] using
      ih (hT.append_singleton_zero hA) (fun y hy ↦ hZ y (List.mem_cons_of_mem 0 hy))

/-- Boolean-filter zero stripping when every element rejected by $p : M \to \mathrm{Bool}$ is $0$
and $S.\mathrm{filter}\,p \neq []$. -/
theorem IsWeightedZeroSumSeq.filter_of_eq_zero {p : M → Bool} (h : IsWeightedZeroSumSeq A S)
    (hp : ∀ x ∈ S, p x = false → x = 0) (hne : S.filter p ≠ []) :
    IsWeightedZeroSumSeq A (S.filter p) := by
  obtain ⟨-, w, hwlen, hwA, hsum⟩ := h
  suffices ∀ (L : List M) (u : List R), u.length = L.length → (∀ a ∈ u, a ∈ A) →
      (∀ x ∈ L, p x = false → x = 0) →
      ∃ u' : List R, u'.length = (L.filter p).length ∧ (∀ a ∈ u', a ∈ A) ∧
        (List.zipWith (· • ·) u' (L.filter p)).sum = (List.zipWith (· • ·) u L).sum by
    obtain ⟨w', hw'len, hw'A, hsum'⟩ := this S w hwlen hwA hp
    exact ⟨hne, w', hw'len, hw'A, hsum'.trans hsum⟩
  intro L; induction L with
  | nil =>
    rintro (_ | _) hu _ _; · exact ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
    simp at hu
  | cons x L ih =>
    rintro (_ | ⟨a, u⟩) hu huA hpL; · simp at hu
    obtain ⟨u', hu'len, hu'A, hsum'⟩ := ih u (Nat.succ.inj hu)
      (fun b hb ↦ huA b (List.mem_cons_of_mem a hb))
      (fun y hy ↦ hpL y (List.mem_cons_of_mem x hy))
    cases hpx : p x with
    | false =>
      obtain rfl := hpL x List.mem_cons_self hpx
      exact ⟨u', by simpa [List.filter, hpx] using hu'len, hu'A,
        by simpa [List.filter, hpx, smul_zero] using hsum'⟩
    | true =>
      refine ⟨a :: u', by simpa [List.filter, hpx] using congrArg Nat.succ hu'len, ?_,
        by simpa [List.filter, hpx] using congrArg (a • x + ·) hsum'⟩
      intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
      · exact huA _ List.mem_cons_self
      · exact hu'A b hb'

theorem isWeightedZeroSumSeq_filter_iff_of_eq_zero {p : M → Bool} (hA : A.Nonempty)
    (hp : ∀ x ∈ S, p x = false → x = 0) (hne : S.filter p ≠ []) :
    IsWeightedZeroSumSeq A (S.filter p) ↔ IsWeightedZeroSumSeq A S := by
  refine ⟨fun h ↦ h.of_sublist_of_zeros hA ?_ (perm_filter_append_not p S),
    fun h ↦ h.filter_of_eq_zero hp hne⟩
  intro z hz; obtain ⟨hzS, hzF⟩ := List.mem_filter.mp hz
  exact hp z hzS (Bool.eq_false_iff.mpr fun htrue ↦ by simp [htrue] at hzF)

/-- Stripping all $0$ entries from an $A$-weighted zero-sum sequence preserves
`AddCommMonoid.IsWeightedZeroSumSeq` whenever the filtered list is nonempty. -/
theorem IsWeightedZeroSumSeq.filter_ne_zero [DecidableEq M] (h : IsWeightedZeroSumSeq A S)
    (hne : S.filter (· ≠ 0) ≠ []) : IsWeightedZeroSumSeq A (S.filter (· ≠ 0)) :=
  h.filter_of_eq_zero (fun _ _ hx ↦ not_not.mp (of_decide_eq_false hx)) hne

/-- Filtering out $0$ entries preserves `AddCommMonoid.IsWeightedZeroSumSeq` as an equivalence when
$A$ is nonempty and $S$ has at least one nonzero entry. -/
theorem isWeightedZeroSumSeq_filter_ne_zero_iff [DecidableEq M] (hA : A.Nonempty)
    (hne : S.filter (· ≠ 0) ≠ []) :
    IsWeightedZeroSumSeq A (S.filter (· ≠ 0)) ↔ IsWeightedZeroSumSeq A S :=
  isWeightedZeroSumSeq_filter_iff_of_eq_zero hA
    (fun _ _ hx ↦ not_not.mp (of_decide_eq_false hx)) hne

end SMulZeroClass

section Map

/-- Pushing forward an $A$-weighted zero-sum sequence along $\sigma : R \to R'$ and an equivariant
additive homomorphism $g : M \to_+ M'$. -/
theorem IsWeightedZeroSumSeq.map {R R' M M' : Type*} [AddCommMonoid M] [SMul R M]
    [AddCommMonoid M'] [SMul R' M'] {A : Set R} {S : List M} (h : IsWeightedZeroSumSeq A S)
    (σ : R → R') (g : M →+ M') (hσg : ∀ r x, g (r • x) = σ r • g x) :
    IsWeightedZeroSumSeq (σ '' A) (S.map g) := by
  rw [isWeightedZeroSumSeq_iff_fin] at h ⊢
  obtain ⟨hS, w, hwA, hsum⟩ := h
  refine ⟨by simpa using hS, fun i ↦ σ (w (i.cast (List.length_map g))),
    fun i ↦ ⟨_, hwA _, rfl⟩, ?_⟩
  calc ∑ i : Fin (S.map g).length, σ (w (i.cast (List.length_map g))) • (S.map g)[i]
      = ∑ j : Fin S.length, g (w j • S[j]) :=
        (sum_fin_length_map g S _).trans (Finset.sum_congr rfl fun j _ ↦ by simp [hσg])
    _ = 0 := by rw [← map_sum, hsum, map_zero]

/-- Pushing forward `AddCommMonoid.HasWeightedZeroSumSubseq` along an equivariant homomorphism. -/
theorem HasWeightedZeroSumSubseq.map {R R' M M' : Type*} [AddCommMonoid M] [SMul R M]
    [AddCommMonoid M'] [SMul R' M'] {A : Set R} {S : List M} (h : HasWeightedZeroSumSubseq A S)
    (σ : R → R') (g : M →+ M') (hσg : ∀ r x, g (r • x) = σ r • g x) :
    HasWeightedZeroSumSubseq (σ '' A) (S.map g) :=
  let ⟨T, hTS, hT⟩ := h; ⟨T.map g, hTS.map g, hT.map σ g hσg⟩

/-- Pushing forward `AddCommMonoid.HasWeightedZeroSumInfix` along an equivariant homomorphism. -/
theorem HasWeightedZeroSumInfix.map {R R' M M' : Type*} [AddCommMonoid M] [SMul R M]
    [AddCommMonoid M'] [SMul R' M'] {A : Set R} {S : List M} (h : HasWeightedZeroSumInfix A S)
    (σ : R → R') (g : M →+ M') (hσg : ∀ r x, g (r • x) = σ r • g x) :
    HasWeightedZeroSumInfix (σ '' A) (S.map g) :=
  let ⟨T, hTS, hT⟩ := h; ⟨T.map g, hTS.map g, hT.map σ g hσg⟩

/-- Pushing forward an $A$-weighted zero-sum sequence along a ring homomorphism. -/
theorem IsWeightedZeroSumSeq.map_ringHom {R S' : Type*} [NonAssocSemiring R] [NonAssocSemiring S']
    {A : Set R} {S : List R} (h : IsWeightedZeroSumSeq A S) (φ : R →+* S') :
    IsWeightedZeroSumSeq (φ '' A) (S.map φ) :=
  h.map φ φ.toAddMonoidHom fun r x ↦ map_mul φ r x

/-- Pushing forward `AddCommMonoid.HasWeightedZeroSumSubseq` along a ring homomorphism. -/
theorem HasWeightedZeroSumSubseq.map_ringHom {R S' : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S'] {A : Set R} {S : List R} (h : HasWeightedZeroSumSubseq A S)
    (φ : R →+* S') : HasWeightedZeroSumSubseq (φ '' A) (S.map φ) :=
  h.map φ φ.toAddMonoidHom fun r x ↦ map_mul φ r x

/-- Pushing forward `AddCommMonoid.HasWeightedZeroSumInfix` along a ring homomorphism. -/
theorem HasWeightedZeroSumInfix.map_ringHom {R S' : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S'] {A : Set R} {S : List R} (h : HasWeightedZeroSumInfix A S)
    (φ : R →+* S') : HasWeightedZeroSumInfix (φ '' A) (S.map φ) :=
  h.map φ φ.toAddMonoidHom fun r x ↦ map_mul φ r x

end Map

end AddCommMonoid

namespace RingEquiv

/-- Ring isomorphisms preserve and reflect `AddCommMonoid.IsWeightedZeroSumSeq`. -/
@[simp] theorem isWeightedZeroSumSeq_map_iff {R S' : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S'] (e : R ≃+* S') {A : Set R} {S : List R} :
    AddCommMonoid.IsWeightedZeroSumSeq (e '' A) (S.map e) ↔
      AddCommMonoid.IsWeightedZeroSumSeq A S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_ringHom e.toRingHom⟩
  have h' := h.map_ringHom e.symm.toRingHom
  have himg : (⇑e.symm.toRingHom '' (⇑e '' A)) = A := by ext x; simp
  have hmap : (S.map e).map ⇑e.symm.toRingHom = S := by simp [List.map_map, Function.comp_def]
  rwa [himg, hmap] at h'

end RingEquiv

/-! ### 2. Weighted Davenport and consecutive zero-sum constants and extremal sequences -/

namespace AddCommMonoid

section ConstantsExplicit

variable {R : Type*} (M : Type*) [AddCommMonoid M] [SMul R M]

/-- The *$A$-weighted Davenport constant* $D_A(M)$: the least positive integer $k \ge 1$ such that
every sequence of length $k$ in $M$ admits an $A$-weighted zero-sum subsequence (taking $0$ if no
such positive integer exists). -/
noncomputable def weightedDavenportConst (A : Set R) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumSubseq A S}

theorem weightedDavenportConst_def (A : Set R) : weightedDavenportConst M A =
    sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumSubseq A S} := by rfl

/-- The *$A$-weighted consecutive zero-sum constant* $C_A(M)$: the least positive integer $k \ge 1$
such that every sequence of length $k$ in $M$ admits an $A$-weighted zero-sum infix (taking $0$ if
no such positive integer exists). -/
noncomputable def weightedConsecZeroSumConst (A : Set R) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumInfix A S}

theorem weightedConsecZeroSumConst_def (A : Set R) : weightedConsecZeroSumConst M A =
    sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumInfix A S} := by rfl

end ConstantsExplicit

section ConstantsImplicit

variable {R M : Type*} [AddCommMonoid M] [SMul R M] {A B : Set R} {S S₁ S₂ : List M}

/-- A sequence $S$ in $M$ is *$D$-extremal* for $A \subseteq R$ if $|S| + 1 = D_A(M)$ and $S$ has
no $A$-weighted zero-sum subsequence. -/
def IsDExtremalSeq (A : Set R) (S : List M) : Prop :=
  S.length + 1 = weightedDavenportConst M A ∧ ¬ HasWeightedZeroSumSubseq A S

theorem isDExtremalSeq_def (A : Set R) (S : List M) : IsDExtremalSeq A S =
    (S.length + 1 = weightedDavenportConst M A ∧ ¬ HasWeightedZeroSumSubseq A S) := by rfl

@[grind =] theorem isDExtremalSeq_iff : IsDExtremalSeq A S ↔
    S.length + 1 = weightedDavenportConst M A ∧ ¬ HasWeightedZeroSumSubseq A S := by rfl

/-- A sequence $S$ in $M$ is *$C$-extremal* for $A \subseteq R$ if $|S| + 1 = C_A(M)$ and $S$ has
no $A$-weighted zero-sum infix. -/
def IsCExtremalSeq (A : Set R) (S : List M) : Prop :=
  S.length + 1 = weightedConsecZeroSumConst M A ∧ ¬ HasWeightedZeroSumInfix A S

theorem isCExtremalSeq_def (A : Set R) (S : List M) : IsCExtremalSeq A S =
    (S.length + 1 = weightedConsecZeroSumConst M A ∧ ¬ HasWeightedZeroSumInfix A S) := by rfl

@[grind =] theorem isCExtremalSeq_iff : IsCExtremalSeq A S ↔
    S.length + 1 = weightedConsecZeroSumConst M A ∧ ¬ HasWeightedZeroSumInfix A S := by rfl

/-- Every $D$-extremal sequence has length $D_A(M) - 1$. -/
theorem IsDExtremalSeq.length_eq_sub_one (h : IsDExtremalSeq A S) :
    S.length = weightedDavenportConst M A - 1 := by have := h.1; omega

/-- Every $C$-extremal sequence has length $C_A(M) - 1$. -/
theorem IsCExtremalSeq.length_eq_sub_one (h : IsCExtremalSeq A S) :
    S.length = weightedConsecZeroSumConst M A - 1 := by have := h.1; omega

/-- Permuting a $D$-extremal sequence preserves $D$-extremality. -/
theorem IsDExtremalSeq.perm (h : IsDExtremalSeq A S₁) (hp : S₁.Perm S₂) : IsDExtremalSeq A S₂ :=
  ⟨by rw [← hp.length_eq, h.1], mt hp.hasWeightedZeroSumSubseq_iff_of_perm.mpr h.2⟩

/-- Reversing a $C$-extremal sequence preserves $C$-extremality. -/
theorem IsCExtremalSeq.reverse (h : IsCExtremalSeq A S) : IsCExtremalSeq A S.reverse :=
  ⟨by simpa using h.1, mt hasWeightedZeroSumInfix_reverse_iff.mp h.2⟩

/-- Reversal invariance of `AddCommMonoid.IsCExtremalSeq`. -/
@[simp] theorem isCExtremalSeq_reverse_iff : IsCExtremalSeq A S.reverse ↔ IsCExtremalSeq A S :=
  ⟨fun h ↦ List.reverse_reverse S ▸ h.reverse, IsCExtremalSeq.reverse⟩

/-- Weight-subset transfer for $D$-extremal sequences when $A \subseteq B$ and
$D_A(M) = D_B(M)$. -/
theorem IsDExtremalSeq.of_subset_of_weightedDavenportConst_eq (h : IsDExtremalSeq B S)
    (hAB : A ⊆ B) (heq : weightedDavenportConst M A = weightedDavenportConst M B) :
    IsDExtremalSeq A S := ⟨h.1.trans heq.symm, fun hsub ↦ h.2 (hsub.mono hAB)⟩

/-- Weight-subset transfer for $C$-extremal sequences when $A \subseteq B$ and
$C_A(M) = C_B(M)$. -/
theorem IsCExtremalSeq.of_subset_of_weightedConsecZeroSumConst_eq (h : IsCExtremalSeq B S)
    (hAB : A ⊆ B) (heq : weightedConsecZeroSumConst M A = weightedConsecZeroSumConst M B) :
    IsCExtremalSeq A S := ⟨h.1.trans heq.symm, fun hinf ↦ h.2 (hinf.mono hAB)⟩

/-- Unconditional `sInf` upper bound on $D_A(M)$. -/
theorem weightedDavenportConst_le_of_forall {k : ℕ} (hk : 0 < k)
    (h : ∀ S : List M, S.length = k → HasWeightedZeroSumSubseq A S) :
    weightedDavenportConst M A ≤ k := Nat.sInf_le ⟨hk, h⟩

/-- Unconditional `sInf` upper bound on $C_A(M)$. -/
theorem weightedConsecZeroSumConst_le_of_forall {k : ℕ} (hk : 0 < k)
    (h : ∀ S : List M, S.length = k → HasWeightedZeroSumInfix A S) :
    weightedConsecZeroSumConst M A ≤ k := Nat.sInf_le ⟨hk, h⟩

/-- Below $D_A(M)$, there exists a sequence of length $k$ avoiding $A$-weighted zero-sum subseqs. -/
theorem exists_not_hasWeightedZeroSumSubseq_of_lt_weightedDavenportConst {k : ℕ}
    (hk : k < weightedDavenportConst M A) :
    ∃ S : List M, S.length = k ∧ ¬ HasWeightedZeroSumSubseq A S := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨[], rfl, not_hasWeightedZeroSumSubseq_nil A⟩
  · by_contra! h; exact hk.not_ge (weightedDavenportConst_le_of_forall hk0 h)

/-- Below $C_A(M)$, there exists a sequence of length $k$ avoiding $A$-weighted zero-sum infixes. -/
theorem exists_not_hasWeightedZeroSumInfix_of_lt_weightedConsecZeroSumConst {k : ℕ}
    (hk : k < weightedConsecZeroSumConst M A) :
    ∃ S : List M, S.length = k ∧ ¬ HasWeightedZeroSumInfix A S := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨[], rfl, not_hasWeightedZeroSumInfix_nil A⟩
  · by_contra! h; exact hk.not_ge (weightedConsecZeroSumConst_le_of_forall hk0 h)

/-- When the upper set for $D_A(M)$ is nonempty, sequences of length $\ge D_A(M)$ have an
$A$-weighted zero-sum subsequence. -/
theorem hasWeightedZeroSumSubseq_of_weightedDavenportConst_le_of_nonempty
    (hne : {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumSubseq A S}.Nonempty)
    (hle : weightedDavenportConst M A ≤ S.length) : HasWeightedZeroSumSubseq A S := by
  have hmem : weightedDavenportConst M A ∈
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumSubseq A S} :=
    Nat.sInf_mem hne
  exact (hmem.2 _ (List.length_take_of_le hle)).sublist (List.take_sublist _ S)

/-- When the upper set for $C_A(M)$ is nonempty, sequences of length $\ge C_A(M)$ have an
$A$-weighted zero-sum infix. -/
theorem hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le_of_nonempty
    (hne : {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumInfix A S}.Nonempty)
    (hle : weightedConsecZeroSumConst M A ≤ S.length) : HasWeightedZeroSumInfix A S := by
  have hmem : weightedConsecZeroSumConst M A ∈
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumInfix A S} :=
    Nat.sInf_mem hne
  exact (hmem.2 _ (List.length_take_of_le hle)).infix (List.take_prefix _ S).isInfix

/-- Anti-monotonicity of $D_A(M)$ in the weight set when the upper set for $A$ is nonempty. -/
theorem weightedDavenportConst_anti_of_nonempty (hAB : A ⊆ B)
    (hne : {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumSubseq A S}.Nonempty) :
    weightedDavenportConst M B ≤ weightedDavenportConst M A := by
  have hmem : weightedDavenportConst M A ∈
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumSubseq A S} :=
    Nat.sInf_mem hne
  exact weightedDavenportConst_le_of_forall hmem.1 fun S hS ↦ (hmem.2 S hS).mono hAB

/-- Anti-monotonicity of $C_A(M)$ in the weight set when the upper set for $A$ is nonempty. -/
theorem weightedConsecZeroSumConst_anti_of_nonempty (hAB : A ⊆ B)
    (hne : {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumInfix A S}.Nonempty) :
    weightedConsecZeroSumConst M B ≤ weightedConsecZeroSumConst M A := by
  have hmem : weightedConsecZeroSumConst M A ∈
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumInfix A S} :=
    Nat.sInf_mem hne
  exact weightedConsecZeroSumConst_le_of_forall hmem.1 fun S hS ↦ (hmem.2 S hS).mono hAB

end ConstantsImplicit

section ExtremalSMulZero

variable {R M : Type*} [AddCommMonoid M] [SMulZeroClass R M] {A : Set R} {S : List M}

/-- Every entry of a $D$-extremal sequence for a nonempty weight set $A$ is nonzero. -/
theorem IsDExtremalSeq.ne_zero_of_mem (h : IsDExtremalSeq A S) (hA : A.Nonempty) {x : M}
    (hx : x ∈ S) : x ≠ 0 := ne_zero_of_mem_of_not_hasWeightedZeroSumSubseq hA h.2 hx

/-- Every entry of a $C$-extremal sequence for a nonempty weight set $A$ is nonzero. -/
theorem IsCExtremalSeq.ne_zero_of_mem (h : IsCExtremalSeq A S) (hA : A.Nonempty) {x : M}
    (hx : x ∈ S) : x ≠ 0 := ne_zero_of_mem_of_not_hasWeightedZeroSumInfix hA h.2 hx

end ExtremalSMulZero

end AddCommMonoid

namespace List.Perm

/-- Permutation invariance of `AddCommMonoid.IsDExtremalSeq`. -/
theorem isDExtremalSeq_iff {R M : Type*} [AddCommMonoid M] [SMul R M]
    {A : Set R} {S₁ S₂ : List M} (hp : S₁.Perm S₂) :
    AddCommMonoid.IsDExtremalSeq A S₁ ↔ AddCommMonoid.IsDExtremalSeq A S₂ :=
  ⟨fun h ↦ h.perm hp, fun h ↦ h.perm hp.symm⟩

end List.Perm

namespace AddCommMonoid

section UnitalSemiring

variable {R : Type*} [NonAssocSemiring R] {A : Set R}

/-- For a unital (possibly non-associative) semiring $R$ acting on itself by left multiplication,
$D_A(R) = 1$ if and only if $0 \in A$. -/
@[grind =] theorem weightedDavenportConst_eq_one_iff :
    weightedDavenportConst R A = 1 ↔ (0 : R) ∈ A := by
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · have hne : {k : ℕ | 0 < k ∧ ∀ S : List R, S.length = k →
        HasWeightedZeroSumSubseq A S}.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [weightedDavenportConst_def, he] at h1
    have hmem : weightedDavenportConst R A ∈ _ := Nat.sInf_mem hne
    rw [h1] at hmem
    obtain ⟨a, ha, ha0⟩ := hasWeightedZeroSumSubseq_singleton_iff.mp (hmem.2 [(1 : R)] rfl)
    exact (show a = 0 by simpa using ha0) ▸ ha
  · have hmem1 : 1 ∈ {k : ℕ | 0 < k ∧ ∀ S : List R, S.length = k →
        HasWeightedZeroSumSubseq A S} := ⟨zero_lt_one, fun S hS ↦ by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hS
      exact hasWeightedZeroSumSubseq_singleton_iff.mpr ⟨0, h0, zero_mul x⟩⟩
    exact le_antisymm (Nat.sInf_le hmem1) (le_csInf ⟨1, hmem1⟩ fun _ hk ↦ hk.1)

/-- For a unital (possibly non-associative) semiring $R$ acting on itself by left multiplication,
$C_A(R) = 1$ if and only if $0 \in A$. -/
@[grind =] theorem weightedConsecZeroSumConst_eq_one_iff :
    weightedConsecZeroSumConst R A = 1 ↔ (0 : R) ∈ A := by
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · have hne : {k : ℕ | 0 < k ∧ ∀ S : List R, S.length = k →
        HasWeightedZeroSumInfix A S}.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [weightedConsecZeroSumConst_def, he] at h1
    have hmem : weightedConsecZeroSumConst R A ∈ _ := Nat.sInf_mem hne
    rw [h1] at hmem
    obtain ⟨a, ha, ha0⟩ := hasWeightedZeroSumInfix_singleton_iff.mp (hmem.2 [(1 : R)] rfl)
    exact (show a = 0 by simpa using ha0) ▸ ha
  · have hmem1 : 1 ∈ {k : ℕ | 0 < k ∧ ∀ S : List R, S.length = k →
        HasWeightedZeroSumInfix A S} := ⟨zero_lt_one, fun S hS ↦ by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hS
      exact hasWeightedZeroSumInfix_singleton_iff.mpr ⟨0, h0, zero_mul x⟩⟩
    exact le_antisymm (Nat.sInf_le hmem1) (le_csInf ⟨1, hmem1⟩ fun _ hk ↦ hk.1)

end UnitalSemiring

section ImplicitFinite

variable {R M : Type*} [AddCommGroup M] [Finite M] [SMul R M] {A B : Set R} {S : List M}

/-- Prefix-sum pigeonhole bound: in any finite additive abelian group $M$ with a nonempty weight
set $A \subseteq R$, every sequence $S$ of length $|M| \le |S|$ admits an $A$-weighted consecutive
zero-sum subsequence. -/
theorem hasWeightedZeroSumInfix_of_card_le (hA : A.Nonempty) (hS : Nat.card M ≤ S.length) :
    HasWeightedZeroSumInfix A S := by
  obtain ⟨a, ha⟩ := hA
  have : Fintype M := Fintype.ofFinite M
  let pref : Fin (S.length + 1) → M := fun k ↦ ((S.take k.1).map (a • ·)).sum
  have hcard : Fintype.card M < Fintype.card (Fin (S.length + 1)) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  suffices ∀ u v : Fin (S.length + 1), u < v → pref u = pref v → HasWeightedZeroSumInfix A S by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact this i j hlt hpref
    · exact absurd rfl hij
    · exact this j i hgt hpref.symm
  intro u v huv heq
  let T : List M := (S.drop u.1).take (v.1 - u.1)
  have hsplit : S.take v.1 = S.take u.1 ++ T := by
    have hv : v.1 = u.1 + (v.1 - u.1) := by omega
    conv_lhs => rw [hv, List.take_add]
  have hinf : T <:+: S := ⟨S.take u.1, S.drop v.1, by rw [← hsplit, List.take_append_drop]⟩
  have hTne : T ≠ [] := by
    apply List.length_pos_iff.mp
    have hvle : v.1 ≤ S.length := Nat.lt_succ_iff.mp v.2
    have hlt : u.1 < v.1 := huv
    simp only [T, List.length_take, List.length_drop]; omega
  have hTsum : (T.map (a • ·)).sum = 0 := by
    dsimp only [pref] at heq
    rw [hsplit, List.map_append, List.sum_append] at heq
    exact add_left_cancel (heq.symm.trans (add_zero _).symm)
  exact ⟨T, hinf, isWeightedZeroSumSeq_of_const_weight hTne ha hTsum⟩

/-- Every sequence $S$ in a finite abelian group $M$ of length $|M| \le |S|$ admits an $A$-weighted
zero-sum subsequence whenever $A$ is nonempty. -/
theorem hasWeightedZeroSumSubseq_of_card_le (hA : A.Nonempty) (hS : Nat.card M ≤ S.length) :
    HasWeightedZeroSumSubseq A S :=
  (hasWeightedZeroSumInfix_of_card_le hA hS).hasWeightedZeroSumSubseq

end ImplicitFinite

section ExplicitFinite

variable {R : Type*} (M : Type*) [AddCommGroup M] [Finite M] [SMul R M] {A : Set R}

/-- Defining upper set of $C_A(M)$ is nonempty for finite $M$ and nonempty $A$. -/
theorem weightedConsecZeroSumSet_nonempty (hA : A.Nonempty) :
    {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumInfix A S}.Nonempty :=
  ⟨Nat.card M, Nat.card_pos, fun _ hS ↦ hasWeightedZeroSumInfix_of_card_le hA hS.symm.le⟩

/-- Defining upper set of $D_A(M)$ is nonempty for finite $M$ and nonempty $A$. -/
theorem weightedDavenportSet_nonempty (hA : A.Nonempty) :
    {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → HasWeightedZeroSumSubseq A S}.Nonempty :=
  ⟨Nat.card M, Nat.card_pos, fun _ hS ↦ hasWeightedZeroSumSubseq_of_card_le hA hS.symm.le⟩

/-- Positivity of $D_A(M)$ for a finite abelian group $M$ and nonempty $A$. -/
theorem weightedDavenportConst_pos (hA : A.Nonempty) : 0 < weightedDavenportConst M A :=
  (Nat.sInf_mem (weightedDavenportSet_nonempty M hA)).1

/-- Positivity of $C_A(M)$ for a finite abelian group $M$ and nonempty $A$. -/
theorem weightedConsecZeroSumConst_pos (hA : A.Nonempty) : 0 < weightedConsecZeroSumConst M A :=
  (Nat.sInf_mem (weightedConsecZeroSumSet_nonempty M hA)).1

/-- Lower bound $1 \le D_A(M)$ for a finite abelian group $M$ and nonempty $A$. -/
theorem one_le_weightedDavenportConst (hA : A.Nonempty) : 1 ≤ weightedDavenportConst M A :=
  weightedDavenportConst_pos M hA

/-- Lower bound $1 \le C_A(M)$ for a finite abelian group $M$ and nonempty $A$. -/
theorem one_le_weightedConsecZeroSumConst (hA : A.Nonempty) : 1 ≤ weightedConsecZeroSumConst M A :=
  weightedConsecZeroSumConst_pos M hA

/-- Pigeonhole upper bound $C_A(M) \le |M|$ for a finite abelian group $M$ and nonempty $A$. -/
theorem weightedConsecZeroSumConst_le_card (hA : A.Nonempty) :
    weightedConsecZeroSumConst M A ≤ Nat.card M :=
  weightedConsecZeroSumConst_le_of_forall Nat.card_pos fun _ hS ↦
    hasWeightedZeroSumInfix_of_card_le hA hS.symm.le

end ExplicitFinite

section SpecsFinite

variable {R M : Type*} [AddCommGroup M] [Finite M] [SMul R M] {A B : Set R} {S : List M}

/-- Every sequence of length at least $D_A(M)$ in a finite abelian group $M$ ($A \neq \emptyset$)
admits an $A$-weighted zero-sum subsequence. -/
theorem hasWeightedZeroSumSubseq_of_weightedDavenportConst_le (hA : A.Nonempty)
    (hle : weightedDavenportConst M A ≤ S.length) : HasWeightedZeroSumSubseq A S :=
  hasWeightedZeroSumSubseq_of_weightedDavenportConst_le_of_nonempty
    (weightedDavenportSet_nonempty M hA) hle

/-- Every sequence of length at least $C_A(M)$ in a finite abelian group $M$ ($A \neq \emptyset$)
admits an $A$-weighted zero-sum infix. -/
theorem hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le (hA : A.Nonempty)
    (hle : weightedConsecZeroSumConst M A ≤ S.length) : HasWeightedZeroSumInfix A S :=
  hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le_of_nonempty
    (weightedConsecZeroSumSet_nonempty M hA) hle

theorem weightedDavenportConst_le_iff (hA : A.Nonempty) {k : ℕ} (hk : 0 < k) :
    weightedDavenportConst M A ≤ k ↔ ∀ S : List M, S.length = k → HasWeightedZeroSumSubseq A S :=
  ⟨fun hle _ hS ↦ hasWeightedZeroSumSubseq_of_weightedDavenportConst_le hA (hS ▸ hle),
    weightedDavenportConst_le_of_forall hk⟩

theorem weightedConsecZeroSumConst_le_iff (hA : A.Nonempty) {k : ℕ} (hk : 0 < k) :
    weightedConsecZeroSumConst M A ≤ k ↔ ∀ S : List M, S.length = k → HasWeightedZeroSumInfix A S :=
  ⟨fun hle _ hS ↦ hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le hA (hS ▸ hle),
    weightedConsecZeroSumConst_le_of_forall hk⟩

theorem lt_weightedDavenportConst_iff (hA : A.Nonempty) {k : ℕ} :
    k < weightedDavenportConst M A ↔
      ∃ S : List M, S.length = k ∧ ¬ HasWeightedZeroSumSubseq A S :=
  ⟨exists_not_hasWeightedZeroSumSubseq_of_lt_weightedDavenportConst, fun ⟨_, hlen, hnot⟩ ↦
    not_le.mp fun hle ↦
      hnot (hasWeightedZeroSumSubseq_of_weightedDavenportConst_le hA (hlen ▸ hle))⟩

theorem lt_weightedConsecZeroSumConst_iff (hA : A.Nonempty) {k : ℕ} :
    k < weightedConsecZeroSumConst M A ↔
      ∃ S : List M, S.length = k ∧ ¬ HasWeightedZeroSumInfix A S :=
  ⟨exists_not_hasWeightedZeroSumInfix_of_lt_weightedConsecZeroSumConst, fun ⟨_, hlen, hnot⟩ ↦
    not_le.mp fun hle ↦
      hnot (hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le hA (hlen ▸ hle))⟩

/-- Exact characterization of $D_A(M) = k$ via length-$k$ existence and length-$(k - 1)$
avoidance. -/
theorem weightedDavenportConst_eq_iff (hA : A.Nonempty) {k : ℕ} :
    weightedDavenportConst M A = k ↔
      0 < k ∧ (∀ S : List M, S.length = k → HasWeightedZeroSumSubseq A S) ∧
        ∃ S : List M, S.length = k - 1 ∧ ¬ HasWeightedZeroSumSubseq A S := by
  refine ⟨?_, fun ⟨hk, hup, hlow⟩ ↦ ?_⟩
  · rintro rfl; have hpos := weightedDavenportConst_pos M hA
    exact ⟨hpos, (weightedDavenportConst_le_iff hA hpos).mp le_rfl,
      (lt_weightedDavenportConst_iff hA).mp (Nat.sub_one_lt_of_lt hpos)⟩
  · have := (weightedDavenportConst_le_iff hA hk).mpr hup
    have := (lt_weightedDavenportConst_iff hA).mpr hlow; omega

/-- Exact characterization of $C_A(M) = k$ via length-$k$ existence and length-$(k - 1)$
avoidance. -/
theorem weightedConsecZeroSumConst_eq_iff (hA : A.Nonempty) {k : ℕ} :
    weightedConsecZeroSumConst M A = k ↔
      0 < k ∧ (∀ S : List M, S.length = k → HasWeightedZeroSumInfix A S) ∧
        ∃ S : List M, S.length = k - 1 ∧ ¬ HasWeightedZeroSumInfix A S := by
  refine ⟨?_, fun ⟨hk, hup, hlow⟩ ↦ ?_⟩
  · rintro rfl; have hpos := weightedConsecZeroSumConst_pos M hA
    exact ⟨hpos, (weightedConsecZeroSumConst_le_iff hA hpos).mp le_rfl,
      (lt_weightedConsecZeroSumConst_iff hA).mp (Nat.sub_one_lt_of_lt hpos)⟩
  · have := (weightedConsecZeroSumConst_le_iff hA hk).mpr hup
    have := (lt_weightedConsecZeroSumConst_iff hA).mpr hlow; omega

/-- Anti-monotonicity of $D_A(M)$ in the weight set ($A \subseteq B$, $A \neq \emptyset$). -/
theorem weightedDavenportConst_anti (hA : A.Nonempty) (hAB : A ⊆ B) :
    weightedDavenportConst M B ≤ weightedDavenportConst M A :=
  weightedDavenportConst_anti_of_nonempty hAB (weightedDavenportSet_nonempty M hA)

/-- Anti-monotonicity of $C_A(M)$ in the weight set ($A \subseteq B$, $A \neq \emptyset$). -/
theorem weightedConsecZeroSumConst_anti (hA : A.Nonempty) (hAB : A ⊆ B) :
    weightedConsecZeroSumConst M B ≤ weightedConsecZeroSumConst M A :=
  weightedConsecZeroSumConst_anti_of_nonempty hAB (weightedConsecZeroSumSet_nonempty M hA)

end SpecsFinite

section ComparisonExplicit

variable {R : Type*} (M : Type*) [AddCommGroup M] [Finite M] [SMul R M] {A : Set R}

/-- Fundamental comparison $D_A(M) \le C_A(M)$ for a finite abelian group $M$ and nonempty $A$. -/
theorem weightedDavenportConst_le_weightedConsecZeroSumConst (hA : A.Nonempty) :
    weightedDavenportConst M A ≤ weightedConsecZeroSumConst M A :=
  weightedDavenportConst_le_of_forall (weightedConsecZeroSumConst_pos M hA) fun _ hS ↦
    (hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le hA
      hS.symm.le).hasWeightedZeroSumSubseq

/-- Pigeonhole upper bound $D_A(M) \le |M|$ for a finite abelian group $M$ and nonempty $A$. -/
theorem weightedDavenportConst_le_card (hA : A.Nonempty) :
    weightedDavenportConst M A ≤ Nat.card M :=
  (weightedDavenportConst_le_weightedConsecZeroSumConst M hA).trans
    (weightedConsecZeroSumConst_le_card M hA)

end ComparisonExplicit

section FiniteRing

variable {R : Type*} [Ring R] [Finite R] {A : Set R}

/-- For a finite ring $R$ and nonempty weight set $A \subseteq R$ with $0 \notin A$,
$2 \le D_A(R)$. -/
theorem two_le_weightedDavenportConst (hA : A.Nonempty) (h0 : (0 : R) ∉ A) :
    2 ≤ weightedDavenportConst R A := by
  have := one_le_weightedDavenportConst R hA
  have := mt weightedDavenportConst_eq_one_iff.mp h0; omega

/-- For a finite ring $R$ and nonempty weight set $A \subseteq R$ with $0 \notin A$,
$2 \le C_A(R)$. -/
theorem two_le_weightedConsecZeroSumConst (hA : A.Nonempty) (h0 : (0 : R) ∉ A) :
    2 ≤ weightedConsecZeroSumConst R A := by
  have := one_le_weightedConsecZeroSumConst R hA
  have := mt weightedConsecZeroSumConst_eq_one_iff.mp h0; omega

/-- Existence of a $D$-extremal sequence of length $D_A(R) - 1$ in a finite ring $R$ when
$A \neq \emptyset$ and $0 \notin A$. -/
theorem exists_isDExtremalSeq (hA : A.Nonempty) (h0 : (0 : R) ∉ A) :
    ∃ S : List R, S.length = weightedDavenportConst R A - 1 ∧ IsDExtremalSeq A S := by
  have h2 := two_le_weightedDavenportConst hA h0
  obtain ⟨S, hlen, hnot⟩ := exists_not_hasWeightedZeroSumSubseq_of_lt_weightedDavenportConst
    (M := R) (A := A) (k := weightedDavenportConst R A - 1) (by omega)
  exact ⟨S, hlen, ⟨by omega, hnot⟩⟩

/-- Existence of a $C$-extremal sequence of length $C_A(R) - 1$ in a finite ring $R$ when
$A \neq \emptyset$ and $0 \notin A$. -/
theorem exists_isCExtremalSeq (hA : A.Nonempty) (h0 : (0 : R) ∉ A) :
    ∃ S : List R, S.length = weightedConsecZeroSumConst R A - 1 ∧ IsCExtremalSeq A S := by
  have h2 := two_le_weightedConsecZeroSumConst hA h0
  obtain ⟨S, hlen, hnot⟩ := exists_not_hasWeightedZeroSumInfix_of_lt_weightedConsecZeroSumConst
    (M := R) (A := A) (k := weightedConsecZeroSumConst R A - 1) (by omega)
  exact ⟨S, hlen, ⟨by omega, hnot⟩⟩

end FiniteRing

section ZModSanity

private theorem not_hasWeightedZeroSumSubseq_replicate_one_zmod (n : ℕ) [NeZero n] :
    ¬ HasWeightedZeroSumSubseq ({(1 : ZMod n)} : Set (ZMod n))
        (List.replicate (n - 1) (1 : ZMod n)) := by
  rintro ⟨T, hTsub, hTwzs⟩
  obtain ⟨hTne, hTsum⟩ := isWeightedZeroSumSeq_singleton_weight_iff.mp hTwzs
  have hTrep : T = List.replicate T.length (1 : ZMod n) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ List.eq_of_mem_replicate (hTsub.subset hx)⟩
  have hlen_pos : 0 < T.length := List.length_pos_iff.mpr hTne
  have hlen_le : T.length ≤ n - 1 := hTsub.length_le.trans_eq List.length_replicate
  rw [hTrep] at hTsum; simp only [one_smul, List.map_id', List.sum_replicate, nsmul_one] at hTsum
  have := Nat.le_of_dvd hlen_pos ((ZMod.natCast_eq_zero_iff T.length n).mp hTsum)
  have := NeZero.pos n; omega

@[simp] theorem weightedDavenportConst_singleton_one_zmod (n : ℕ) [NeZero n] :
    weightedDavenportConst (ZMod n) ({(1 : ZMod n)} : Set (ZMod n)) = n := by
  have hA : ({(1 : ZMod n)} : Set (ZMod n)).Nonempty := Set.singleton_nonempty _
  refine le_antisymm ((weightedDavenportConst_le_card (ZMod n) hA).trans_eq (Nat.card_zmod n)) ?_
  have := (lt_weightedDavenportConst_iff hA).mpr
    ⟨List.replicate (n - 1) 1, List.length_replicate,
      not_hasWeightedZeroSumSubseq_replicate_one_zmod n⟩
  have := NeZero.pos n; omega

@[simp] theorem weightedConsecZeroSumConst_singleton_one_zmod (n : ℕ) [NeZero n] :
    weightedConsecZeroSumConst (ZMod n) ({(1 : ZMod n)} : Set (ZMod n)) = n := by
  have hA : ({(1 : ZMod n)} : Set (ZMod n)).Nonempty := Set.singleton_nonempty _
  exact le_antisymm ((weightedConsecZeroSumConst_le_card (ZMod n) hA).trans_eq (Nat.card_zmod n))
    ((weightedDavenportConst_singleton_one_zmod n).symm.trans_le
      (weightedDavenportConst_le_weightedConsecZeroSumConst (ZMod n) hA))

/-- Concrete `[Nontrivial]` sanity benchmark on $\mathbb{Z}/4\mathbb{Z}$ with $A = \{1\}$:
$D_{\{1\}}(\mathbb{Z}/4\mathbb{Z}) = C_{\{1\}}(\mathbb{Z}/4\mathbb{Z}) = 4$, $[1, 1, 1]$ is both
$D$-extremal and $C$-extremal, and $[1, 1, 1, 1]$ is neither. -/
theorem weightedZeroSum_zmod_four_witness :
    Nontrivial (ZMod 4) ∧
      weightedDavenportConst (ZMod 4) ({(1 : ZMod 4)} : Set (ZMod 4)) = 4 ∧
      weightedConsecZeroSumConst (ZMod 4) ({(1 : ZMod 4)} : Set (ZMod 4)) = 4 ∧
      IsDExtremalSeq ({(1 : ZMod 4)} : Set (ZMod 4)) ([1, 1, 1] : List (ZMod 4)) ∧
      IsCExtremalSeq ({(1 : ZMod 4)} : Set (ZMod 4)) ([1, 1, 1] : List (ZMod 4)) ∧
      ¬ IsDExtremalSeq ({(1 : ZMod 4)} : Set (ZMod 4)) ([1, 1, 1, 1] : List (ZMod 4)) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  have hnotsub : ¬ HasWeightedZeroSumSubseq ({(1 : ZMod 4)} : Set (ZMod 4))
      ([1, 1, 1] : List (ZMod 4)) := not_hasWeightedZeroSumSubseq_replicate_one_zmod 4
  exact ⟨inferInstance, weightedDavenportConst_singleton_one_zmod 4,
    weightedConsecZeroSumConst_singleton_one_zmod 4, ⟨by simp, hnotsub⟩,
    ⟨by simp, fun h ↦ hnotsub h.hasWeightedZeroSumSubseq⟩,
    fun h ↦ by have := h.1; simp at this⟩

end ZModSanity

end AddCommMonoid

/-! ### 3. Modular divisibility, coprime-divisor lifting, and Chinese Remainder decoupling -/

namespace ZMod

/-- For any natural numbers $d \mid n$ and $x \in \mathbb{Z}/n\mathbb{Z}$,
$(d : \mathbb{Z}/n\mathbb{Z}) \mid x$ holds in $\mathbb{Z}/n\mathbb{Z}$ if and only if the
canonical projection $\mathrm{castHom}\,hd\,(\mathbb{Z}/d\mathbb{Z})\,x$ vanishes. -/
theorem natCast_dvd_iff_castHom_eq_zero {d n : ℕ} (hd : d ∣ n) (x : ZMod n) :
    (d : ZMod n) ∣ x ↔ ZMod.castHom hd (ZMod d) x = 0 := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hy; simp only [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k d).mp (by simpa using hx)
    exact ⟨(q : ZMod n), by push_cast; rfl⟩

private lemma crtCongr_apply {n m₁ m₂ : ℕ} (hn : n = m₁ * m₂) (hcop : m₁.Coprime m₂)
    {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} (x : ZMod n) :
    ((ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hcop)) x =
      (ZMod.castHom hm₁ (ZMod m₁) x, ZMod.castHom hm₂ (ZMod m₂) x) := by
  let e := (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hcop)
  exact Prod.ext
    (RingHom.congr_fun (RingHom.ext_zmod ((RingHom.fst _ _).comp e.toRingHom) _) x)
    (RingHom.congr_fun (RingHom.ext_zmod ((RingHom.snd _ _).comp e.toRingHom) _) x)

/-- The Chinese Remainder isomorphism on unit groups
$(\mathbb{Z}/(m_1 m_2)\mathbb{Z})^\times \simeq^* (\mathbb{Z}/m_1\mathbb{Z})^\times \times
(\mathbb{Z}/m_2\mathbb{Z})^\times$ for coprime $m_1, m_2$. -/
def chineseRemainderUnits {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    (ZMod (m₁ * m₂))ˣ ≃* (ZMod m₁)ˣ × (ZMod m₂)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits

theorem chineseRemainderUnits_def {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    chineseRemainderUnits hcop =
      (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits := by rfl

@[simp, grind =] theorem fst_chineseRemainderUnits_val {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    {hm₁ : m₁ ∣ m₁ * m₂} (u : (ZMod (m₁ * m₂))ˣ) :
    ((chineseRemainderUnits hcop u).1 : ZMod m₁) =
      ZMod.castHom hm₁ (ZMod m₁) (u : ZMod (m₁ * m₂)) :=
  congrArg Prod.fst (chineseRemainder_apply hcop u)

@[simp, grind =] theorem snd_chineseRemainderUnits_val {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    {hm₂ : m₂ ∣ m₁ * m₂} (u : (ZMod (m₁ * m₂))ˣ) :
    ((chineseRemainderUnits hcop u).2 : ZMod m₂) =
      ZMod.castHom hm₂ (ZMod m₂) (u : ZMod (m₁ * m₂)) :=
  congrArg Prod.snd (chineseRemainder_apply hcop u)

/-- Unit criterion across coprime factors $n = m_1 m_2$. -/
theorem isUnit_iff_castHom_and_castHom_of_coprime_mul {n m₁ m₂ : ℕ} (hn : n = m₁ * m₂)
    (hcop : m₁.Coprime m₂) {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} {x : ZMod n} :
    IsUnit x ↔ IsUnit (ZMod.castHom hm₁ (ZMod m₁) x) ∧ IsUnit (ZMod.castHom hm₂ (ZMod m₂) x) := by
  let e := (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hcop)
  have he : IsUnit x ↔ IsUnit (e x) := ⟨fun h ↦ h.map e, fun h ↦ by simpa using h.map e.symm⟩
  rw [he, crtCongr_apply hn hcop (hm₁ := hm₁) (hm₂ := hm₂) x, Prod.isUnit_iff]

section CoprimeDivisor

variable {n d m : ℕ}

/-- Coprime-divisor lifting of weighted zero-sum sequences: if $n = d m$ with $\gcd(d, m) = 1$,
every entry of $S$ in $\mathbb{Z}/n\mathbb{Z}$ is divisible by $d$, $B \subseteq \pi_m(A)$, and
$\pi_m(S)$ is a $B$-weighted zero-sum sequence in $\mathbb{Z}/m\mathbb{Z}$, then $S$ is an
$A$-weighted zero-sum sequence in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem isWeightedZeroSumSeq_of_dvd_of_coprime (hn : n = d * m) (hcop : d.Coprime m) {hm : m ∣ n}
    {A : Set (ZMod n)} {B : Set (ZMod m)} {S : List (ZMod n)} (hdvd : ∀ x ∈ S, (d : ZMod n) ∣ x)
    (hB : B ⊆ ZMod.castHom hm (ZMod m) '' A)
    (hS : AddCommMonoid.IsWeightedZeroSumSeq B (S.map (ZMod.castHom hm (ZMod m)))) :
    AddCommMonoid.IsWeightedZeroSumSeq A S := by
  rw [AddCommMonoid.isWeightedZeroSumSeq_iff_fin] at hS ⊢
  obtain ⟨hSne, wB, hwB, hsumB⟩ := hS
  choose w hwA hw_eq using fun i : Fin S.length ↦
    hB (hwB (i.cast (List.length_map (ZMod.castHom hm (ZMod m))).symm))
  refine ⟨by simpa using hSne, w, hwA, ?_⟩
  let e := (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hcop)
  have hd : d ∣ n := ⟨m, hn⟩
  apply e.injective
  rw [map_zero, crtCongr_apply hn hcop (hm₁ := hd) (hm₂ := hm)]
  ext
  · simp only [Prod.fst_zero, map_sum, smul_eq_mul, map_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(natCast_dvd_iff_castHom_eq_zero hd S[i]).mp (hdvd S[i] (List.getElem_mem i.2)), mul_zero]
  · simp only [Prod.snd_zero, map_sum, smul_eq_mul, map_mul, hw_eq]
    rw [← hsumB, sum_fin_length_map]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]

/-- Coprime-divisor lifting phrased via `ZMod.castHom hd (ZMod d) x = 0`. -/
theorem isWeightedZeroSumSeq_of_castHom_eq_zero_of_coprime (hn : n = d * m) (hcop : d.Coprime m)
    {hd : d ∣ n} {hm : m ∣ n} {A : Set (ZMod n)} {B : Set (ZMod m)} {S : List (ZMod n)}
    (hzero : ∀ x ∈ S, ZMod.castHom hd (ZMod d) x = 0) (hB : B ⊆ ZMod.castHom hm (ZMod m) '' A)
    (hS : AddCommMonoid.IsWeightedZeroSumSeq B (S.map (ZMod.castHom hm (ZMod m)))) :
    AddCommMonoid.IsWeightedZeroSumSeq A S :=
  isWeightedZeroSumSeq_of_dvd_of_coprime hn hcop
    (fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hd x).mpr (hzero x hx)) hB hS

/-- Coprime-divisor lifting of weighted zero-sum subsequences (`HasWeightedZeroSumSubseq`). -/
theorem hasWeightedZeroSumSubseq_of_dvd_of_coprime (hn : n = d * m) (hcop : d.Coprime m)
    {hm : m ∣ n} {A : Set (ZMod n)} {B : Set (ZMod m)} {S : List (ZMod n)}
    (hdvd : ∀ x ∈ S, (d : ZMod n) ∣ x) (hB : B ⊆ ZMod.castHom hm (ZMod m) '' A)
    (hS : AddCommMonoid.HasWeightedZeroSumSubseq B (S.map (ZMod.castHom hm (ZMod m)))) :
    AddCommMonoid.HasWeightedZeroSumSubseq A S := by
  obtain ⟨T', hT'sub, hT'wzs⟩ := hS; obtain ⟨T, hTsub, rfl⟩ := List.sublist_map_iff.mp hT'sub
  exact ⟨T, hTsub, isWeightedZeroSumSeq_of_dvd_of_coprime hn hcop
    (fun x hx ↦ hdvd x (hTsub.subset hx)) hB hT'wzs⟩

/-- Coprime-divisor lifting of weighted zero-sum infixes (`HasWeightedZeroSumInfix`). -/
theorem hasWeightedZeroSumInfix_of_dvd_of_coprime (hn : n = d * m) (hcop : d.Coprime m)
    {hm : m ∣ n} {A : Set (ZMod n)} {B : Set (ZMod m)} {S : List (ZMod n)}
    (hdvd : ∀ x ∈ S, (d : ZMod n) ∣ x) (hB : B ⊆ ZMod.castHom hm (ZMod m) '' A)
    (hS : AddCommMonoid.HasWeightedZeroSumInfix B (S.map (ZMod.castHom hm (ZMod m)))) :
    AddCommMonoid.HasWeightedZeroSumInfix A S := by
  obtain ⟨T', hT'inf, hT'wzs⟩ := hS; obtain ⟨T, hTinf, rfl⟩ := List.infix_map_iff.mp hT'inf
  exact ⟨T, hTinf, isWeightedZeroSumSeq_of_dvd_of_coprime hn hcop
    (fun x hx ↦ hdvd x (hTinf.sublist.subset hx)) hB hT'wzs⟩

/-- Quotient-modulus wrapper for coprime-divisor lifting with $d \mid n$ and $m = n / d$. -/
theorem isWeightedZeroSumSeq_of_dvd_div_of_coprime (hd : d ∣ n) (hcop : d.Coprime (n / d))
    {hm : n / d ∣ n} {A : Set (ZMod n)} {B : Set (ZMod (n / d))} {S : List (ZMod n)}
    (hdvd : ∀ x ∈ S, (d : ZMod n) ∣ x) (hB : B ⊆ ZMod.castHom hm (ZMod (n / d)) '' A)
    (hS : AddCommMonoid.IsWeightedZeroSumSeq B (S.map (ZMod.castHom hm (ZMod (n / d))))) :
    AddCommMonoid.IsWeightedZeroSumSeq A S :=
  isWeightedZeroSumSeq_of_dvd_of_coprime (Nat.mul_div_cancel' hd).symm hcop hdvd hB hS

/-- Quotient-modulus wrapper for coprime-divisor subsequence lifting with $d \mid n$. -/
theorem hasWeightedZeroSumSubseq_of_dvd_div_of_coprime (hd : d ∣ n) (hcop : d.Coprime (n / d))
    {hm : n / d ∣ n} {A : Set (ZMod n)} {B : Set (ZMod (n / d))} {S : List (ZMod n)}
    (hdvd : ∀ x ∈ S, (d : ZMod n) ∣ x) (hB : B ⊆ ZMod.castHom hm (ZMod (n / d)) '' A)
    (hS : AddCommMonoid.HasWeightedZeroSumSubseq B (S.map (ZMod.castHom hm (ZMod (n / d))))) :
    AddCommMonoid.HasWeightedZeroSumSubseq A S :=
  hasWeightedZeroSumSubseq_of_dvd_of_coprime (Nat.mul_div_cancel' hd).symm hcop hdvd hB hS

/-- Quotient-modulus wrapper for coprime-divisor infix lifting with $d \mid n$. -/
theorem hasWeightedZeroSumInfix_of_dvd_div_of_coprime (hd : d ∣ n) (hcop : d.Coprime (n / d))
    {hm : n / d ∣ n} {A : Set (ZMod n)} {B : Set (ZMod (n / d))} {S : List (ZMod n)}
    (hdvd : ∀ x ∈ S, (d : ZMod n) ∣ x) (hB : B ⊆ ZMod.castHom hm (ZMod (n / d)) '' A)
    (hS : AddCommMonoid.HasWeightedZeroSumInfix B (S.map (ZMod.castHom hm (ZMod (n / d))))) :
    AddCommMonoid.HasWeightedZeroSumInfix A S :=
  hasWeightedZeroSumInfix_of_dvd_of_coprime (Nat.mul_div_cancel' hd).symm hcop hdvd hB hS

end CoprimeDivisor

section CRT

variable {n m₁ m₂ : ℕ}

/-- Chinese Remainder product lifting: for $n = m_1 m_2$ with $\gcd(m_1, m_2) = 1$, if
$A_1 \times A_2 \subseteq (\pi_{m_1}, \pi_{m_2}) '' A$ and $\pi_{m_1}(S), \pi_{m_2}(S)$ are
$A_1$- and $A_2$-weighted zero-sum sequences, then $S$ is an $A$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_of_coprime_mul (hn : n = m₁ * m₂) (hcop : m₁.Coprime m₂)
    {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} {A : Set (ZMod n)} {A₁ : Set (ZMod m₁)} {A₂ : Set (ZMod m₂)}
    {S : List (ZMod n)}
    (hA : A₁ ×ˢ A₂ ⊆
      (fun x ↦ (ZMod.castHom hm₁ (ZMod m₁) x, ZMod.castHom hm₂ (ZMod m₂) x)) '' A)
    (hS₁ : AddCommMonoid.IsWeightedZeroSumSeq A₁ (S.map (ZMod.castHom hm₁ (ZMod m₁))))
    (hS₂ : AddCommMonoid.IsWeightedZeroSumSeq A₂ (S.map (ZMod.castHom hm₂ (ZMod m₂)))) :
    AddCommMonoid.IsWeightedZeroSumSeq A S := by
  rw [AddCommMonoid.isWeightedZeroSumSeq_iff_fin] at hS₁ hS₂ ⊢
  obtain ⟨hSne₁, w₁, hw₁, hsum₁⟩ := hS₁; obtain ⟨-, w₂, hw₂, hsum₂⟩ := hS₂
  choose w hwA hw_eq using fun i : Fin S.length ↦
    hA (show (w₁ (i.cast (List.length_map (ZMod.castHom hm₁ (ZMod m₁))).symm),
      w₂ (i.cast (List.length_map (ZMod.castHom hm₂ (ZMod m₂))).symm)) ∈ A₁ ×ˢ A₂ from
      ⟨hw₁ _, hw₂ _⟩)
  refine ⟨by simpa using hSne₁, w, hwA, ?_⟩
  let e := (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hcop)
  apply e.injective
  rw [map_zero, crtCongr_apply hn hcop (hm₁ := hm₁) (hm₂ := hm₂)]
  ext
  · simp only [Prod.fst_zero, map_sum, smul_eq_mul, map_mul]
    rw [← hsum₁, sum_fin_length_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfst : ZMod.cast (w j) = w₁ _ := congrArg Prod.fst (hw_eq j)
    simp [smul_eq_mul, hfst]
  · simp only [Prod.snd_zero, map_sum, smul_eq_mul, map_mul]
    rw [← hsum₂, sum_fin_length_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsnd : ZMod.cast (w j) = w₂ _ := congrArg Prod.snd (hw_eq j)
    simp [smul_eq_mul, hsnd]

/-- Exact Chinese Remainder product decoupling (`iff`) when membership in $A$ is characterized
componentwise modulo coprime factors $m_1$ and $m_2$. -/
theorem isWeightedZeroSumSeq_iff_of_coprime_mul (hn : n = m₁ * m₂) (hcop : m₁.Coprime m₂)
    {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} {A : Set (ZMod n)} {A₁ : Set (ZMod m₁)} {A₂ : Set (ZMod m₂)}
    {S : List (ZMod n)}
    (hA : ∀ x : ZMod n, x ∈ A ↔
      ZMod.castHom hm₁ (ZMod m₁) x ∈ A₁ ∧ ZMod.castHom hm₂ (ZMod m₂) x ∈ A₂) :
    AddCommMonoid.IsWeightedZeroSumSeq A S ↔
      AddCommMonoid.IsWeightedZeroSumSeq A₁ (S.map (ZMod.castHom hm₁ (ZMod m₁))) ∧
        AddCommMonoid.IsWeightedZeroSumSeq A₂ (S.map (ZMod.castHom hm₂ (ZMod m₂))) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hS₁, hS₂⟩ ↦ ?_⟩
  · exact (h.map_ringHom (ZMod.castHom hm₁ (ZMod m₁))).mono
      fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ ((hA x).mp hx).1
  · exact (h.map_ringHom (ZMod.castHom hm₂ (ZMod m₂))).mono
      fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ ((hA x).mp hx).2
  · refine isWeightedZeroSumSeq_of_coprime_mul hn hcop ?_ hS₁ hS₂
    rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩
    let e := (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hcop)
    have he := crtCongr_apply hn hcop (hm₁ := hm₁) (hm₂ := hm₂) (e.symm (a₁, a₂))
    rw [RingEquiv.apply_symm_apply] at he
    have h1 : ZMod.castHom hm₁ (ZMod m₁) (e.symm (a₁, a₂)) = a₁ := (congrArg Prod.fst he).symm
    have h2 : ZMod.castHom hm₂ (ZMod m₂) (e.symm (a₁, a₂)) = a₂ := (congrArg Prod.snd he).symm
    refine ⟨e.symm (a₁, a₂), (hA _).mpr ?_, he.symm⟩; rw [h1, h2]; exact ⟨ha₁, ha₂⟩

/-- Exact Chinese Remainder product decoupling (`iff`) phrased via image equality
$(\pi_{m_1}, \pi_{m_2}) '' A = A_1 \times A_2$. -/
theorem isWeightedZeroSumSeq_iff_of_image_eq_prod (hn : n = m₁ * m₂) (hcop : m₁.Coprime m₂)
    {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} {A : Set (ZMod n)} {A₁ : Set (ZMod m₁)} {A₂ : Set (ZMod m₂)}
    {S : List (ZMod n)}
    (hA : (fun x ↦ (ZMod.castHom hm₁ (ZMod m₁) x, ZMod.castHom hm₂ (ZMod m₂) x)) '' A =
      A₁ ×ˢ A₂) :
    AddCommMonoid.IsWeightedZeroSumSeq A S ↔
      AddCommMonoid.IsWeightedZeroSumSeq A₁ (S.map (ZMod.castHom hm₁ (ZMod m₁))) ∧
        AddCommMonoid.IsWeightedZeroSumSeq A₂ (S.map (ZMod.castHom hm₂ (ZMod m₂))) := by
  refine isWeightedZeroSumSeq_iff_of_coprime_mul hn hcop fun x ↦ ?_
  let e := (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hcop)
  have hfun : (fun y ↦ (ZMod.castHom hm₁ (ZMod m₁) y, ZMod.castHom hm₂ (ZMod m₂) y)) = ⇑e :=
    funext fun y ↦ (crtCongr_apply hn hcop (hm₁ := hm₁) (hm₂ := hm₂) y).symm
  have hx : e x ∈ e '' A ↔ x ∈ A := e.injective.mem_set_image
  rw [← hx, ← hfun, hA, Set.mem_prod, hfun, crtCongr_apply hn hcop (hm₁ := hm₁) (hm₂ := hm₂)]

/-- Unit-group Chinese Remainder product lifting via `ZMod.chineseRemainderUnits`. -/
theorem isWeightedZeroSumSeq_of_coprime_mul_units (hcop : m₁.Coprime m₂)
    {hm₁ : m₁ ∣ m₁ * m₂} {hm₂ : m₂ ∣ m₁ * m₂}
    {A : Set (ZMod (m₁ * m₂))} {A₁ : Set (ZMod m₁)} {A₂ : Set (ZMod m₂)}
    {S : List (ZMod (m₁ * m₂))} (hA₁_unit : A₁ ⊆ {x | IsUnit x}) (hA₂_unit : A₂ ⊆ {x | IsUnit x})
    (hU : (Units.val ⁻¹' A₁) ×ˢ (Units.val ⁻¹' A₂) ⊆
      chineseRemainderUnits hcop '' (Units.val ⁻¹' A))
    (hS₁ : AddCommMonoid.IsWeightedZeroSumSeq A₁ (S.map (ZMod.castHom hm₁ (ZMod m₁))))
    (hS₂ : AddCommMonoid.IsWeightedZeroSumSeq A₂ (S.map (ZMod.castHom hm₂ (ZMod m₂)))) :
    AddCommMonoid.IsWeightedZeroSumSeq A S := by
  refine isWeightedZeroSumSeq_of_coprime_mul rfl hcop ?_ hS₁ hS₂
  rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩
  obtain ⟨u₁, rfl⟩ := hA₁_unit ha₁; obtain ⟨u₂, rfl⟩ := hA₂_unit ha₂
  obtain ⟨u, huA, hu_eq⟩ :=
    hU (show (u₁, u₂) ∈ (Units.val ⁻¹' A₁) ×ˢ (Units.val ⁻¹' A₂) from ⟨ha₁, ha₂⟩)
  refine ⟨(u : ZMod (m₁ * m₂)), huA, Prod.ext ?_ ?_⟩
  · simpa [fst_chineseRemainderUnits_val hcop (hm₁ := hm₁)] using
      congrArg (fun p : (ZMod m₁)ˣ × (ZMod m₂)ˣ ↦ (p.1 : ZMod m₁)) hu_eq
  · simpa [snd_chineseRemainderUnits_val hcop (hm₂ := hm₂)] using
      congrArg (fun p : (ZMod m₁)ˣ × (ZMod m₂)ˣ ↦ (p.2 : ZMod m₂)) hu_eq

/-- Exact Chinese Remainder decoupling for full unit-weight sets across coprime factors
$n = m_1 m_2$. -/
theorem isWeightedZeroSumSeq_isUnit_iff_of_coprime_mul (hn : n = m₁ * m₂) (hcop : m₁.Coprime m₂)
    {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} {S : List (ZMod n)} :
    AddCommMonoid.IsWeightedZeroSumSeq {x : ZMod n | IsUnit x} S ↔
      AddCommMonoid.IsWeightedZeroSumSeq {x : ZMod m₁ | IsUnit x}
          (S.map (ZMod.castHom hm₁ (ZMod m₁))) ∧
        AddCommMonoid.IsWeightedZeroSumSeq {x : ZMod m₂ | IsUnit x}
          (S.map (ZMod.castHom hm₂ (ZMod m₂))) :=
  isWeightedZeroSumSeq_iff_of_coprime_mul hn hcop fun _ ↦
    isUnit_iff_castHom_and_castHom_of_coprime_mul hn hcop

end CRT

end ZMod
