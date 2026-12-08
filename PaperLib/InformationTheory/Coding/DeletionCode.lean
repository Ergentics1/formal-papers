/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.InformationTheory.Coding.AlonDeletionCode

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Floor

/-!
# Deletion-Correcting Codes and Finite-Alphabet $L^1$ / $L^\infty$ Codes

This module develops operational deletion-correcting codes via $(t, 0)$-deletion balls
`delSubBall x t 0`, proves their equivalence with `PaperLib.Set.IsDeletionCode` (for $t \le n$),
$(t, 0, 1)$ deletion-substitution list-decodability, and pure insertion-deletion correction,
establishes extremal deletion code cardinalities over $q$-ary and binary alphabets, and develops
finite-alphabet $L^1$ and $L^\infty$ error-correcting codes together with the exact box-partition
upper bound and attainment for $L^\infty$ codes. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Coding.IsDeletionCode`: operational $t$-deletion-correcting code predicate on `Fin n → α` via
  disjoint zero-substitution deletion balls `delSubBall x t 0`.
* `Coding.maxDeletionCodeCard`, `Coding.binaryMaxDeletionCodeCard`: extremal cardinalities of
  $q$-ary (`Fin q`) and binary (`ZMod 2`) $t$-deletion codes of block length $n$.
* `Coding.finL1Dist`, `Coding.finLInfDist`: Manhattan ($L^1$) and Chebyshev ($L^\infty$) metrics
  on finite-alphabet words `Fin n → Fin q`.
* `Coding.IsL1Code`, `Coding.IsLInfCode`: $L^1$ and $L^\infty$ minimum-distance code predicates on
  `Fin n → Fin q`.
* `Coding.maxL1CodeCard`, `Coding.maxLInfCodeCard`: extremal cardinalities of $q$-ary $L^1$ and
  $L^\infty$ codes of block length $n$ and minimum distance $d$.
* `Coding.residueZeroLInfCode`: zero-residue $L^\infty$ packing code
  $\{c \in \{0, \dots, q - 1\}^n : \forall j,\, c_j \equiv 0 \pmod{d}\}$.

## Main results

* `Coding.isDeletionCode_iff_set_isDeletionCode`,
  `Coding.isDeletionCode_iff_isListDecodableDelSub_of_finite`,
  `Coding.isDeletionCode_iff_isListDecodableDelSub`,
  `Coding.disjoint_delSubBall_zero_iff_lcsLength`, `Coding.isDeletionCode_iff_lcsLength`,
  `Coding.isDeletionCode_iff_insdelDist`, `Coding.isDeletionCode_iff_isInsdelCorrecting`:
  operational–subsequence, $1$-list-decoding, LCS, insdel-distance, and $t$-insdel-correcting
  equivalences for $t \le n$, together with separation for $t > n$
  (`Coding.isDeletionCode_univ_of_lt`, `Coding.not_isInsdelCorrecting_univ_of_lt`).
* `Coding.vtCode_isDeletionCode`, `Coding.vtCode_isListDecodableDelSub`,
  `Coding.exists_vtCode_ncard_ge_and_le_binaryMaxDeletionCodeCard`: single-deletion correction,
  list-decodability, and $\lceil 2^n / (n + 1) \rceil$ pigeonhole lower bound for binary
  Varshamov–Tenengolts codes `vtCode n a`.
* `Coding.IsDeletionCode.card_le_pow_sub`, `Coding.maxDeletionCodeCard_le_pow_sub`,
  `Coding.maxDeletionCodeCard_zero`, `Coding.maxDeletionCodeCard_self`,
  `Coding.maxDeletionCodeCard_of_lt`, `Coding.binaryMaxDeletionCodeCard_eq_maxDeletionCodeCard`:
  prefix upper bound $D_q(n, t) \le q^{n - t}$ and boundary values.
* `Coding.finLInfDist_le_finL1Dist`, `Coding.finL1Dist_le_mul_finLInfDist`,
  `Coding.IsLInfCode.isL1Code`, `Coding.maxLInfCodeCard_le_maxL1CodeCard`: metric comparison and
  extremal inclusion between $L^\infty$ and $L^1$ codes.
* `Coding.IsLInfCode.card_le_ceil_div_pow`, `Coding.maxLInfCodeCard_le_ceil_div_pow`,
  `Coding.residueZeroLInfCode_isLInfCode`, `Coding.ncard_residueZeroLInfCode_eq`,
  `Coding.maxLInfCodeCard_eq_ceil_div_pow`: box-partition upper bound and exact attainment
  `maxLInfCodeCard q n d = Nat.ceil ((q : ℚ) / d) ^ n` for $1 \le q$ and $1 \le d$.
* `Coding.vtCode_four_zero_isDeletionCode`, `Coding.not_isDeletionCode_univ_fin_two_zmod_two`,
  `Coding.maxLInfCodeCard_five_two_three`, `Coding.maxLInfCodeCard_five_two_three_witness`:
  concrete positive, negative, and sharpness witnesses.

## References

* V. I. Levenshteĭn, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Soviet Physics Doklady **10** (1965), 707–710, Zbl 0149.15905.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, 1977, ISBN 0-444-85193-3,
  doi:10.1016/s0924-6509(08)x7030-8.
* R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
  ISBN 0-521-84504-1, doi:10.1017/cbo9780511808968.

## Tags

deletion code, insertion-deletion code, Varshamov-Tenengolts code, L1 code, L-infinity code,
box partition
-/

public section

open scoped List

namespace Coding

open TauCeti (delSubBall mem_delSubBall_def IsListDecodableDelSub isListDecodableDelSub_def
  vtCode mem_vtCode_iff vtSyndrome)

/-! ### Private helper lemmas for finset card, sublists, and extremal code sizes -/

private lemma card_univ_fin_fun (q n : ℕ) :
    (Finset.univ : Finset (Fin n → Fin q)).card = q ^ n := by
  simp

private lemma card_le_sup_card_filter {α : Type*} [Fintype α]
    (P : Finset α → Prop) [DecidablePred P] {C : Finset α} (hC : P C) :
    C.card ≤ (Finset.univ.filter P).sup Finset.card :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)

private lemma ncard_le_sup_card_filter {α : Type*} [Fintype α]
    (P : Set α → Prop) {C : Set α} (hC : P C) :
    C.ncard ≤ by
      classical
      exact (Finset.univ.filter fun D : Finset α ↦ P (D : Set α)).sup Finset.card := by
  classical
  have hfin : C.Finite := Set.toFinite C
  rw [Set.ncard_eq_toFinset_card C hfin]
  exact card_le_sup_card_filter _ (by simpa using hC)

private lemma exists_card_eq_sup_card_filter {α : Type*} [Fintype α]
    (P : Finset α → Prop) [DecidablePred P] (h0 : P ∅) :
    ∃ C : Finset α, P C ∧ C.card = (Finset.univ.filter P).sup Finset.card := by
  let ℱ : Finset (Finset α) := Finset.univ.filter P
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image ℱ Finset.card hne
  have hCP : P C := (Finset.mem_filter.mp hC).2
  exact ⟨C, hCP, le_antisymm (card_le_sup_card_filter P hCP) (Finset.sup_le hmax)⟩

/-! ### Deletion-correcting codes and operational equivalences -/

section DeletionCodes

section

variable {n : ℕ} {α : Type*} [DecidableEq α]

/-- A code $C \subseteq \alpha^n$ is a *$t$-deletion code* if distinct codewords $x \neq y$ in
$C$ have disjoint $t$-deletion zero-substitution error balls `delSubBall x t 0` and
`delSubBall y t 0`. -/
@[expose]
def IsDeletionCode (C : Set (Fin n → α)) (t : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (delSubBall x t 0) (delSubBall y t 0)

/-- Definitional unfolding of `Coding.IsDeletionCode`. -/
theorem isDeletionCode_def (C : Set (Fin n → α)) (t : ℕ) :
    IsDeletionCode C t =
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (delSubBall x t 0) (delSubBall y t 0)) :=
  rfl

/-- Equivalence characterization of `Coding.IsDeletionCode`. -/
@[simp, grind =]
theorem isDeletionCode_iff {C : Set (Fin n → α)} {t : ℕ} :
    IsDeletionCode C t ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (delSubBall x t 0) (delSubBall y t 0) :=
  Iff.rfl

end

/-- The empty code is a $t$-deletion code for every $t$. -/
theorem isDeletionCode_empty {n : ℕ} (α : Type*) [DecidableEq α] (t : ℕ) :
    IsDeletionCode (∅ : Set (Fin n → α)) t := by
  simp

private lemma ofFn_comp_orderEmb_sublist {n m : ℕ} {α : Type*}
    (x : Fin n → α) (f : Fin m ↪o Fin n) :
    List.ofFn (x ∘ f) <+ List.ofFn x := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨(Fin.castOrderIso (List.length_ofFn (f := x ∘ f))).toOrderEmbedding.trans
    (f.trans (Fin.castOrderIso (List.length_ofFn (f := x)).symm).toOrderEmbedding), fun i ↦ ?_⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn]
  exact congrArg (fun k : Fin m ↦ x (f k)) (Fin.ext rfl)

private lemma exists_orderEmb_of_sublist_ofFn {n m : ℕ} {α : Type*}
    {w : List α} {x : Fin n → α} (hw : w <+ List.ofFn x) (hm : m ≤ w.length) :
    ∃ ι : Fin m ↪o Fin n, ∀ r : Fin m, x (ι r) = w[r.val] := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hw
  let ι : Fin m ↪o Fin n :=
    (Fin.castLEOrderEmb hm).trans
      (e.trans (Fin.castOrderIso List.length_ofFn).toOrderEmbedding)
  refine ⟨ι, fun r ↦ ?_⟩
  have hget := he (Fin.castLE hm r)
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at hget
  have hidx : ι r = ⟨(e (Fin.castLE hm r)).val,
      Nat.lt_of_lt_of_eq (e (Fin.castLE hm r)).isLt List.length_ofFn⟩ :=
    Fin.ext rfl
  rw [hidx]
  exact hget.symm

variable {n : ℕ} {α : Type*} [DecidableEq α]

/-- Every singleton code $\{x\}$ is a $t$-deletion code for every $t$. -/
theorem isDeletionCode_singleton (x : Fin n → α) (t : ℕ) :
    IsDeletionCode ({x} : Set (Fin n → α)) t := by
  simp

/-- Any subcode of a $t$-deletion code is a $t$-deletion code. -/
theorem IsDeletionCode.subset {C₁ C₂ : Set (Fin n → α)} {t : ℕ} (hsub : C₁ ⊆ C₂)
    (h : IsDeletionCode C₂ t) : IsDeletionCode C₁ t :=
  fun x hx y hy hne ↦ h x (hsub hx) y (hsub hy) hne

private lemma mem_delSubBall_zero_iff_sublist {t : ℕ} (ht : t ≤ n)
    (x : Fin n → α) (z : Fin (n - t) → α) :
    z ∈ delSubBall x t 0 ↔ List.ofFn z <+ List.ofFn x := by
  rw [mem_delSubBall_def]
  constructor
  · rintro ⟨_, ι, hdist⟩
    have hcomp : x ∘ ι = z := hammingDist_eq_zero.mp (Nat.le_zero.mp hdist)
    exact hcomp ▸ ofFn_comp_orderEmb_sublist x ι
  · intro hsub
    obtain ⟨ι, hι⟩ := exists_orderEmb_of_sublist_ofFn (m := n - t) hsub (by simp)
    have hcomp : x ∘ ι = z := funext fun r ↦ (hι r).trans (by simp)
    exact ⟨ht, ι, by simp [hcomp]⟩

/-- **Operational–subsequence equivalence**: for $t \le n$, disjointness of $t$-deletion
balls `delSubBall x t 0` coincides with `PaperLib.Set.IsDeletionCode C t`. -/
theorem isDeletionCode_iff_set_isDeletionCode {C : Set (Fin n → α)} {t : ℕ} (ht : t ≤ n) :
    IsDeletionCode C t ↔ PaperLib.Set.IsDeletionCode C t := by
  rw [isDeletionCode_iff]
  constructor
  · intro h c hc c' hc' y hlen h₁ h₂
    by_contra hne
    let z : Fin (n - t) → α := fun i ↦ y[i.val]'(by rw [hlen]; exact i.isLt)
    have hzy : List.ofFn z = y := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [z]
    exact Set.disjoint_left.mp (h c hc c' hc' hne)
      ((mem_delSubBall_zero_iff_sublist ht c z).mpr (hzy ▸ h₁))
      ((mem_delSubBall_zero_iff_sublist ht c' z).mpr (hzy ▸ h₂))
  · intro h c hc c' hc' hne
    rw [Set.disjoint_left]
    intro z hzc hzc'
    exact hne (h c hc c' hc' (List.ofFn z) (List.length_ofFn (f := z))
      ((mem_delSubBall_zero_iff_sublist ht c z).mp hzc)
      ((mem_delSubBall_zero_iff_sublist ht c' z).mp hzc'))

/-- For $t \le n$, two words $x, y \in \alpha^n$ have disjoint $t$-deletion balls if and only if
their longest common subsequence has length at most $n - t - 1$. -/
theorem disjoint_delSubBall_zero_iff_lcsLength {t : ℕ} (ht : t ≤ n)
    (x y : Fin n → α) :
    Disjoint (delSubBall x t 0) (delSubBall y t 0) ↔
      List.lcsLength (List.ofFn x) (List.ofFn y) + t + 1 ≤ n := by
  constructor
  · intro hdisj
    by_contra hlt
    have hle : n - t ≤ List.lcsLength (List.ofFn x) (List.ofFn y) := by omega
    let s : List α := List.lcs (List.ofFn x) (List.ofFn y)
    have hsx : s <+ List.ofFn x := List.lcs_sublist_left _ _
    have hsy : s <+ List.ofFn y := List.lcs_sublist_right _ _
    have hslen : n - t ≤ s.length := by simpa [s, List.length_lcs] using hle
    let w : List α := s.take (n - t)
    have hwlen : w.length = n - t := List.length_take_of_le hslen
    let z : Fin (n - t) → α := fun i ↦ w[i.val]'(by omega)
    have hzw : List.ofFn z = w := List.ext_getElem (by simp [hwlen]) fun i _ _ ↦ by simp [z]
    have hzx : List.ofFn z <+ List.ofFn x := hzw ▸ (List.take_sublist _ _).trans hsx
    have hzy : List.ofFn z <+ List.ofFn y := hzw ▸ (List.take_sublist _ _).trans hsy
    exact Set.disjoint_left.mp hdisj
      ((mem_delSubBall_zero_iff_sublist ht x z).mpr hzx)
      ((mem_delSubBall_zero_iff_sublist ht y z).mpr hzy)
  · intro hlcs
    rw [Set.disjoint_left]
    intro z hzx hzy
    have hsubx := (mem_delSubBall_zero_iff_sublist ht x z).mp hzx
    have hsuby := (mem_delSubBall_zero_iff_sublist ht y z).mp hzy
    have hle := List.length_le_lcsLength_of_sublist hsubx hsuby
    rw [List.length_ofFn] at hle
    omega

/-- **LCS characterization of deletion codes**: for $t \le n$, a code $C \subseteq \alpha^n$ is a
$t$-deletion code if and only if $\mathrm{LCS}(x, y) + t + 1 \le n$ for all distinct
$x, y \in C$. -/
theorem isDeletionCode_iff_lcsLength {C : Set (Fin n → α)} {t : ℕ} (ht : t ≤ n) :
    IsDeletionCode C t ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → List.lcsLength (List.ofFn x) (List.ofFn y) + t + 1 ≤ n :=
  (isDeletionCode_iff_set_isDeletionCode ht).trans
    (PaperLib.Set.isDeletionCode_iff_lcsLength ht)

/-- **Insdel-distance characterization of deletion codes**: for $t \le n$, a code
$C \subseteq \alpha^n$ is a $t$-deletion code if and only if every pair of distinct codewords
$x, y \in C$ satisfies $\mathrm{ID}(x, y) \ge 2 t + 2$. -/
theorem isDeletionCode_iff_insdelDist {C : Set (Fin n → α)} {t : ℕ} (ht : t ≤ n) :
    IsDeletionCode C t ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        2 * t + 2 ≤ PaperLib.List.insdelDist (List.ofFn x) (List.ofFn y) := by
  rw [isDeletionCode_iff_lcsLength ht]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦ ?_
  have hid := PaperLib.List.insdelDist_add_two_mul_lcsLength (List.ofFn x) (List.ofFn y)
  rw [List.length_ofFn, List.length_ofFn] at hid
  omega

/-- **Deletion-insdel equivalence**: for $t \le n$, a code $C \subseteq \alpha^n$ is a
$t$-deletion code if and only if it is $t$-insdel-correcting
(`PaperLib.Set.IsInsdelCorrecting C t`). -/
theorem isDeletionCode_iff_isInsdelCorrecting {C : Set (Fin n → α)} {t : ℕ} (ht : t ≤ n) :
    IsDeletionCode C t ↔ PaperLib.Set.IsInsdelCorrecting C t :=
  (isDeletionCode_iff_set_isDeletionCode ht).trans
    (PaperLib.Set.isDeletionCode_iff_isInsdelCorrecting ht)

/-- When $t > n$, every code $C \subseteq \alpha^n$ (in particular `Set.univ`) is vacuously a
$t$-deletion code because `delSubBall x t 0 = ∅`. -/
theorem isDeletionCode_univ_of_lt {t : ℕ} (ht : n < t) :
    IsDeletionCode (Set.univ : Set (Fin n → α)) t := by
  intro x _ y _ _
  have hemp : delSubBall x t 0 = ∅ := by
    ext z
    rw [mem_delSubBall_def]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hle, _⟩
    omega
  simp [hemp]

/-- When $t > n$, the full space `Set.univ : Set (Fin n → α)` is vacuously $(t, 0, 1)$
list-decodable for deletions. -/
theorem isListDecodableDelSub_univ_of_lt {t : ℕ} (ht : n < t) :
    IsListDecodableDelSub (Set.univ : Set (Fin n → α)) t 0 1 := by
  intro y
  have hemp : {x : Fin n → α | y ∈ delSubBall x t 0} = ∅ := by
    ext x
    rw [Set.mem_ofPred_eq, mem_delSubBall_def]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hle, _⟩
    omega
  simp [hemp]

/-- Monotonicity of `IsDeletionCode` in the deletion radius $t$ (for $t_2 \le n$). -/
theorem IsDeletionCode.mono {C : Set (Fin n → α)} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (ht₂ : t₂ ≤ n)
    (h : IsDeletionCode C t₂) : IsDeletionCode C t₁ :=
  (isDeletionCode_iff_set_isDeletionCode (ht.trans ht₂)).mpr
    (((isDeletionCode_iff_set_isDeletionCode ht₂).mp h).mono ht)

/-- Every code $C \subseteq \alpha^n$ is a $0$-deletion code. -/
theorem isDeletionCode_zero (C : Set (Fin n → α)) : IsDeletionCode C 0 :=
  (isDeletionCode_iff_set_isDeletionCode (Nat.zero_le n)).mpr (PaperLib.Set.isDeletionCode_zero C)

/-- Equivalence between $t$-deletion correction and $(t, 0, 1)$ deletion-substitution
list-decodability (`IsListDecodableDelSub`) for finite codes. -/
theorem isDeletionCode_iff_isListDecodableDelSub_of_finite {C : Set (Fin n → α)}
    (hC : C.Finite) (t : ℕ) :
    IsDeletionCode C t ↔ IsListDecodableDelSub C t 0 1 := by
  rw [isDeletionCode_iff, TauCeti.isListDecodableDelSub_iff_finite_and_ncard]
  constructor
  · intro hdel y
    have hSfin : {x ∈ C | y ∈ delSubBall x t 0}.Finite :=
      hC.subset (Set.sep_subset C fun x ↦ y ∈ delSubBall x t 0)
    refine ⟨hSfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hSfin, Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    by_contra hne
    exact Set.disjoint_left.mp (hdel x₁ hx₁.1 x₂ hx₂.1 hne) hx₁.2 hx₂.2
  · intro hlist x₁ hx₁ x₂ hx₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hSfin : {x ∈ C | y ∈ delSubBall x t 0}.Finite :=
      hC.subset (Set.sep_subset C fun x ↦ y ∈ delSubBall x t 0)
    have hpair : ({x₁, x₂} : Set (Fin n → α)) ⊆ {x ∈ C | y ∈ delSubBall x t 0} := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · exact ⟨hx₁, hy₁⟩
      · rw [Set.mem_singleton_iff.mp hx2]
        exact ⟨hx₂, hy₂⟩
    have hcard := (Set.ncard_le_ncard hpair hSfin).trans (hlist y).2
    rw [Set.ncard_pair hne] at hcard
    omega

/-- Equivalence between $t$-deletion correction and $(t, 0, 1)$ deletion-substitution
list-decodability (`IsListDecodableDelSub`) over a finite alphabet. -/
theorem isDeletionCode_iff_isListDecodableDelSub [Finite α] (C : Set (Fin n → α)) (t : ℕ) :
    IsDeletionCode C t ↔ IsListDecodableDelSub C t 0 1 :=
  isDeletionCode_iff_isListDecodableDelSub_of_finite (Set.toFinite C) t

/-- Every classical binary Varshamov–Tenengolts code $\mathrm{VT}_n(a)$ is a $1$-deletion
code. -/
theorem vtCode_isDeletionCode (n : ℕ) (a : ZMod (n + 1)) :
    IsDeletionCode (vtCode n a) 1 := by
  cases n with
  | zero =>
    intro x _ y _ hne
    exact absurd (Subsingleton.elim x y) hne
  | succ m =>
    exact (isDeletionCode_iff_set_isDeletionCode (Nat.succ_pos m)).mpr
      (PaperLib.isDeletionCode_vtCode (m + 1) a)

/-- Every classical binary Varshamov–Tenengolts code $\mathrm{VT}_n(a)$ is $(1, 0, 1)$
list-decodable for single deletions. -/
theorem vtCode_isListDecodableDelSub (n : ℕ) (a : ZMod (n + 1)) :
    IsListDecodableDelSub (vtCode n a) 1 0 1 :=
  (isDeletionCode_iff_isListDecodableDelSub (vtCode n a) 1).mp (vtCode_isDeletionCode n a)

end DeletionCodes

/-- **Converse separation for $t > n$**: whenever $1 \le n$, $n < t$, and $\alpha$ contains at
least two distinct symbols $a \neq b$, the full space $\alpha^n$ is $t$-deletion-correcting
(`isDeletionCode_univ_of_lt`) yet is **not** $t$-insdel-correcting
(`PaperLib.Set.IsInsdelCorrecting`). -/
theorem not_isInsdelCorrecting_univ_of_lt {n : ℕ} {α : Type*} (hn : 1 ≤ n) {t : ℕ} (ht : n < t)
    {a b : α} (hab : a ≠ b) :
    ¬ PaperLib.Set.IsInsdelCorrecting (Set.univ : Set (Fin n → α)) t := by
  classical
  rw [PaperLib.Set.isInsdelCorrecting_iff_lcsLength]
  push Not
  let x : Fin n → α := fun _ ↦ a
  let y : Fin n → α := fun _ ↦ b
  refine ⟨x, Set.mem_univ x, y, Set.mem_univ y, ?_, ?_⟩
  · intro hxy
    exact hab (congrFun hxy ⟨0, by omega⟩)
  · have hlcs : List.lcsLength (List.ofFn x) (List.ofFn y) = 0 := by
      obtain ⟨w, hwx, hwy, hwlen⟩ :=
        List.exists_sublist_length_eq_lcsLength (List.ofFn x) (List.ofFn y)
      rw [← hwlen, List.length_eq_zero_iff]
      cases w with
      | nil => rfl
      | cons c u =>
        exfalso
        have hcx : c ∈ List.ofFn x := hwx.subset (List.mem_cons_self ..)
        have hcy : c ∈ List.ofFn y := hwy.subset (List.mem_cons_self ..)
        rw [List.mem_ofFn] at hcx hcy
        obtain ⟨_, rfl⟩ := hcx
        obtain ⟨_, hji⟩ := hcy
        exact hab hji.symm
    omega

/-! ### Extremal $q$-ary and binary deletion code cardinalities -/

section MaxDeletionCodeCard

/-- The maximum cardinality of a $t$-deletion code of length $n$ over the $q$-ary alphabet
`Fin q`. -/
@[expose]
noncomputable def maxDeletionCodeCard (q n t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
    IsDeletionCode (C : Set (Fin n → Fin q)) t).sup Finset.card

/-- Definitional unfolding of `Coding.maxDeletionCodeCard`. -/
theorem maxDeletionCodeCard_def (q n t : ℕ) :
    maxDeletionCodeCard q n t =
      @Finset.sup ℕ (Finset (Fin n → Fin q)) _ _
        (@Finset.filter (Finset (Fin n → Fin q))
          (fun C ↦ IsDeletionCode (C : Set (Fin n → Fin q)) t)
          (Classical.decPred _) Finset.univ)
        Finset.card := by
  classical
  rfl

/-- Every finite $q$-ary $t$-deletion code has cardinality at most
`maxDeletionCodeCard q n t`. -/
theorem IsDeletionCode.card_le_maxDeletionCodeCard {q n t : ℕ}
    {C : Finset (Fin n → Fin q)} (hC : IsDeletionCode (C : Set (Fin n → Fin q)) t) :
    C.card ≤ maxDeletionCodeCard q n t := by
  classical
  exact card_le_sup_card_filter _ hC

/-- Every $q$-ary $t$-deletion code has `Set.ncard` at most `maxDeletionCodeCard q n t`. -/
theorem IsDeletionCode.ncard_le_maxDeletionCodeCard {q n t : ℕ}
    {C : Set (Fin n → Fin q)} (hC : IsDeletionCode C t) :
    C.ncard ≤ maxDeletionCodeCard q n t := by
  classical
  exact ncard_le_sup_card_filter (fun D ↦ IsDeletionCode D t) hC

/-- Existence of an optimal $q$-ary $t$-deletion code attaining `maxDeletionCodeCard q n t`. -/
theorem exists_isDeletionCode_card_eq_maxDeletionCodeCard (q n t : ℕ) :
    ∃ C : Finset (Fin n → Fin q),
      IsDeletionCode (C : Set (Fin n → Fin q)) t ∧ C.card = maxDeletionCodeCard q n t := by
  classical
  exact exists_card_eq_sup_card_filter _ (by simp)

/-- The maximum cardinality of a binary $t$-deletion code of length $n$ over `ZMod 2`. -/
@[expose]
noncomputable def binaryMaxDeletionCodeCard (n t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → ZMod 2) ↦
    IsDeletionCode (C : Set (Fin n → ZMod 2)) t).sup Finset.card

/-- Definitional unfolding of `Coding.binaryMaxDeletionCodeCard`. -/
theorem binaryMaxDeletionCodeCard_def (n t : ℕ) :
    binaryMaxDeletionCodeCard n t =
      @Finset.sup ℕ (Finset (Fin n → ZMod 2)) _ _
        (@Finset.filter (Finset (Fin n → ZMod 2))
          (fun C ↦ IsDeletionCode (C : Set (Fin n → ZMod 2)) t)
          (Classical.decPred _) Finset.univ)
        Finset.card := by
  classical
  rfl

/-- Every finite binary $t$-deletion code has cardinality at most
`binaryMaxDeletionCodeCard n t`. -/
theorem IsDeletionCode.card_le_binaryMaxDeletionCodeCard {n t : ℕ}
    {C : Finset (Fin n → ZMod 2)} (hC : IsDeletionCode (C : Set (Fin n → ZMod 2)) t) :
    C.card ≤ binaryMaxDeletionCodeCard n t := by
  classical
  exact card_le_sup_card_filter _ hC

/-- Every binary $t$-deletion code has `Set.ncard` at most `binaryMaxDeletionCodeCard n t`. -/
theorem IsDeletionCode.ncard_le_binaryMaxDeletionCodeCard {n t : ℕ}
    {C : Set (Fin n → ZMod 2)} (hC : IsDeletionCode C t) :
    C.ncard ≤ binaryMaxDeletionCodeCard n t := by
  classical
  exact ncard_le_sup_card_filter (fun D ↦ IsDeletionCode D t) hC

/-- Existence of an optimal binary $t$-deletion code attaining
`binaryMaxDeletionCodeCard n t`. -/
theorem exists_isDeletionCode_card_eq_binaryMaxDeletionCodeCard (n t : ℕ) :
    ∃ C : Finset (Fin n → ZMod 2),
      IsDeletionCode (C : Set (Fin n → ZMod 2)) t ∧ C.card = binaryMaxDeletionCodeCard n t := by
  classical
  exact exists_card_eq_sup_card_filter _ (by simp)

/-- Identification of binary and $2$-ary extremal deletion code cardinalities:
`binaryMaxDeletionCodeCard n t = maxDeletionCodeCard 2 n t`. -/
theorem binaryMaxDeletionCodeCard_eq_maxDeletionCodeCard (n t : ℕ) :
    binaryMaxDeletionCodeCard n t = maxDeletionCodeCard 2 n t := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_card_eq_binaryMaxDeletionCodeCard n t
    exact hcard ▸ hC.card_le_maxDeletionCodeCard
  · obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_card_eq_maxDeletionCodeCard 2 n t
    exact hcard ▸ hC.card_le_binaryMaxDeletionCodeCard

/-- Prefix projection bound: for $t \le n$, every finite $q$-ary $t$-deletion code
$C \subseteq \{0, \dots, q - 1\}^n$ has cardinality at most $q^{n - t}$. -/
theorem IsDeletionCode.card_le_pow_sub {q n t : ℕ} (ht : t ≤ n)
    {C : Finset (Fin n → Fin q)} (hC : IsDeletionCode (C : Set (Fin n → Fin q)) t) :
    C.card ≤ q ^ (n - t) := by
  let ι : Fin (n - t) ↪o Fin n := Fin.castLEOrderEmb (Nat.sub_le n t)
  let pref : (Fin n → Fin q) → (Fin (n - t) → Fin q) := fun x ↦ x ∘ ι
  have hmem : ∀ x : Fin n → Fin q, pref x ∈ delSubBall x t 0 := by
    intro x
    rw [mem_delSubBall_def]
    exact ⟨ht, ι, by simp [pref]⟩
  have hinj : Set.InjOn pref (C : Set (Fin n → Fin q)) := by
    intro x hx y hy hxy
    by_contra hne
    exact Set.disjoint_left.mp (hC x hx y hy hne) (hmem x) (hxy ▸ hmem y)
  calc C.card
      ≤ (Finset.univ : Finset (Fin (n - t) → Fin q)).card :=
        Finset.card_le_card_of_injOn pref (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = q ^ (n - t) := card_univ_fin_fun q (n - t)

/-- For $t \le n$, the extremal $q$-ary $t$-deletion code cardinality satisfies
`maxDeletionCodeCard q n t ≤ q ^ (n - t)`. -/
theorem maxDeletionCodeCard_le_pow_sub (q : ℕ) {n t : ℕ} (ht : t ≤ n) :
    maxDeletionCodeCard q n t ≤ q ^ (n - t) := by
  obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_card_eq_maxDeletionCodeCard q n t
  exact hcard ▸ hC.card_le_pow_sub ht

/-- Boundary value at $t = 0$: `maxDeletionCodeCard q n 0 = q ^ n`. -/
theorem maxDeletionCodeCard_zero (q n : ℕ) :
    maxDeletionCodeCard q n 0 = q ^ n := by
  refine le_antisymm ?_ ?_
  · simpa using maxDeletionCodeCard_le_pow_sub q (Nat.zero_le n)
  · have huniv : IsDeletionCode ((Finset.univ : Finset (Fin n → Fin q)) : Set (Fin n → Fin q)) 0 :=
      isDeletionCode_zero _
    exact card_univ_fin_fun q n ▸ huniv.card_le_maxDeletionCodeCard

/-- Boundary value at $t = n$ for $1 \le q$: `maxDeletionCodeCard q n n = 1`. -/
theorem maxDeletionCodeCard_self {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    maxDeletionCodeCard q n n = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using maxDeletionCodeCard_le_pow_sub q le_rfl
  · let x₀ : Fin n → Fin q := fun _ ↦ ⟨0, hq⟩
    let C : Finset (Fin n → Fin q) := {x₀}
    have hC : IsDeletionCode (C : Set (Fin n → Fin q)) n := by simp [C]
    simpa [C] using hC.card_le_maxDeletionCodeCard

/-- Boundary value for $t > n$: `maxDeletionCodeCard q n t = q ^ n`. -/
theorem maxDeletionCodeCard_of_lt (q : ℕ) {n t : ℕ} (ht : n < t) :
    maxDeletionCodeCard q n t = q ^ n := by
  have huniv : IsDeletionCode ((Finset.univ : Finset (Fin n → Fin q)) : Set (Fin n → Fin q)) t := by
    rw [Finset.coe_univ]
    exact isDeletionCode_univ_of_lt ht
  refine le_antisymm ?_ (card_univ_fin_fun q n ▸ huniv.card_le_maxDeletionCodeCard)
  obtain ⟨C, _, hCcard⟩ := exists_isDeletionCode_card_eq_maxDeletionCodeCard q n t
  calc maxDeletionCodeCard q n t
      = C.card := hCcard.symm
    _ ≤ (Finset.univ : Finset (Fin n → Fin q)).card := Finset.card_le_univ C
    _ = q ^ n := card_univ_fin_fun q n

end MaxDeletionCodeCard

/-! ### Finite-alphabet $L^1$ and $L^\infty$ distances and codes -/

section FinL1LInfDistances

/-- The $\ell_1$ (Manhattan) distance $\sum_{j=0}^{n-1} |x_j - y_j|$ between two finite-alphabet
words $x, y \in \{0, \dots, q - 1\}^n$. -/
@[expose]
def finL1Dist {q n : ℕ} (x y : Fin n → Fin q) : ℕ :=
  Combinatorics.Grid.intL1Dist (fun j ↦ (x j).val) (fun j ↦ (y j).val)

/-- Definitional unfolding of `Coding.finL1Dist`. -/
theorem finL1Dist_def {q n : ℕ} (x y : Fin n → Fin q) :
    finL1Dist x y =
      Combinatorics.Grid.intL1Dist (fun j ↦ (x j).val) (fun j ↦ (y j).val) :=
  rfl

/-- Reflexivity of `Coding.finL1Dist`. -/
@[simp, grind =]
theorem finL1Dist_self {q n : ℕ} (x : Fin n → Fin q) : finL1Dist x x = 0 :=
  Combinatorics.Grid.intL1Dist_self _

/-- Symmetry of `Coding.finL1Dist`. -/
theorem finL1Dist_comm {q n : ℕ} (x y : Fin n → Fin q) : finL1Dist x y = finL1Dist y x :=
  Combinatorics.Grid.intL1Dist_comm _ _

/-- `Coding.finL1Dist` vanishes if and only if the two words are equal. -/
@[simp, grind =]
theorem finL1Dist_eq_zero_iff {q n : ℕ} {x y : Fin n → Fin q} :
    finL1Dist x y = 0 ↔ x = y := by
  rw [finL1Dist_def, Combinatorics.Grid.intL1Dist_eq_zero_iff]
  refine ⟨fun h ↦ funext fun j ↦ Fin.ext (Int.ofNat.inj (congrFun h j)),
    fun h ↦ h ▸ rfl⟩

/-- Triangle inequality for `Coding.finL1Dist`. -/
theorem finL1Dist_triangle {q n : ℕ} (x y z : Fin n → Fin q) :
    finL1Dist x z ≤ finL1Dist x y + finL1Dist y z :=
  Combinatorics.Grid.intL1Dist_triangle _ _ _

/-- Explicit coordinate-sum formula for `Coding.finL1Dist`. -/
theorem finL1Dist_eq_sum {q n : ℕ} (x y : Fin n → Fin q) :
    finL1Dist x y = ∑ j : Fin n, ((x j).val - (y j).val : ℤ).natAbs := by
  rw [finL1Dist_def, Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
  rfl

/-- The $\ell_\infty$ (Chebyshev) distance $\max_{0 \le j < n} |x_j - y_j|$ between two
finite-alphabet words $x, y \in \{0, \dots, q - 1\}^n$. -/
@[expose]
def finLInfDist {q n : ℕ} (x y : Fin n → Fin q) : ℕ :=
  Combinatorics.Grid.intLInfDist (fun j ↦ (x j).val) (fun j ↦ (y j).val)

/-- Definitional unfolding of `Coding.finLInfDist`. -/
theorem finLInfDist_def {q n : ℕ} (x y : Fin n → Fin q) :
    finLInfDist x y =
      Combinatorics.Grid.intLInfDist (fun j ↦ (x j).val) (fun j ↦ (y j).val) :=
  rfl

/-- Reflexivity of `Coding.finLInfDist`. -/
@[simp, grind =]
theorem finLInfDist_self {q n : ℕ} (x : Fin n → Fin q) : finLInfDist x x = 0 :=
  Combinatorics.Grid.intLInfDist_self _

/-- Symmetry of `Coding.finLInfDist`. -/
theorem finLInfDist_comm {q n : ℕ} (x y : Fin n → Fin q) : finLInfDist x y = finLInfDist y x :=
  Combinatorics.Grid.intLInfDist_comm _ _

/-- Coordinatewise characterization of `finLInfDist x y ≤ r`. -/
theorem finLInfDist_le_iff {q n : ℕ} {x y : Fin n → Fin q} {r : ℕ} :
    finLInfDist x y ≤ r ↔ ∀ j : Fin n, ((x j).val - (y j).val : ℤ).natAbs ≤ r :=
  Combinatorics.Grid.intLInfDist_le_iff

/-- Every coordinate difference $|x_j - y_j|$ is bounded above by `finLInfDist x y`. -/
theorem natAbs_sub_le_finLInfDist {q n : ℕ} (x y : Fin n → Fin q) (j : Fin n) :
    ((x j).val - (y j).val : ℤ).natAbs ≤ finLInfDist x y :=
  finLInfDist_le_iff.mp le_rfl j

/-- `Coding.finLInfDist` vanishes if and only if the two words are equal. -/
@[simp, grind =]
theorem finLInfDist_eq_zero_iff {q n : ℕ} {x y : Fin n → Fin q} :
    finLInfDist x y = 0 ↔ x = y := by
  rw [finLInfDist_def, Combinatorics.Grid.intLInfDist_eq_zero_iff]
  refine ⟨fun h ↦ funext fun j ↦ Fin.ext (Int.ofNat.inj (congrFun h j)),
    fun h ↦ h ▸ rfl⟩

/-- Triangle inequality for `Coding.finLInfDist`. -/
theorem finLInfDist_triangle {q n : ℕ} (x y z : Fin n → Fin q) :
    finLInfDist x z ≤ finLInfDist x y + finLInfDist y z :=
  Combinatorics.Grid.intLInfDist_triangle _ _ _

/-- Metric comparison $d_\infty(x, y) \le d_1(x, y)$ on $\{0, \dots, q - 1\}^n$. -/
theorem finLInfDist_le_finL1Dist {q n : ℕ} (x y : Fin n → Fin q) :
    finLInfDist x y ≤ finL1Dist x y :=
  Combinatorics.Grid.intLInfDist_le_intL1Dist _ _

/-- Metric comparison $d_1(x, y) \le n \, d_\infty(x, y)$ on $\{0, \dots, q - 1\}^n$. -/
theorem finL1Dist_le_mul_finLInfDist {q n : ℕ} (x y : Fin n → Fin q) :
    finL1Dist x y ≤ n * finLInfDist x y :=
  Combinatorics.Grid.intL1Dist_le_mul_intLInfDist _ _

end FinL1LInfDistances

section L1AndLInfCodes

/-- A code $C \subseteq \{0, \dots, q - 1\}^n$ is an *$L^1$-code of minimum distance $d$* if
every pair of distinct codewords $x \neq y$ in $C$ satisfies $d_1(x, y) \ge d$. -/
@[expose]
def IsL1Code {q n : ℕ} (C : Set (Fin n → Fin q)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ finL1Dist x y

/-- Definitional unfolding of `Coding.IsL1Code`. -/
theorem isL1Code_def {q n : ℕ} (C : Set (Fin n → Fin q)) (d : ℕ) :
    IsL1Code C d = (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ finL1Dist x y) :=
  rfl

/-- Equivalence characterization of `Coding.IsL1Code`. -/
@[simp, grind =]
theorem isL1Code_iff {q n : ℕ} {C : Set (Fin n → Fin q)} {d : ℕ} :
    IsL1Code C d ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ finL1Dist x y :=
  Iff.rfl

/-- The empty code is an $L^1$-code for every minimum distance $d$. -/
theorem isL1Code_empty (q n d : ℕ) : IsL1Code (∅ : Set (Fin n → Fin q)) d := by
  simp

/-- Every singleton code $\{x\}$ is an $L^1$-code for every minimum distance $d$. -/
theorem isL1Code_singleton {q n : ℕ} (x : Fin n → Fin q) (d : ℕ) :
    IsL1Code ({x} : Set (Fin n → Fin q)) d := by
  simp

/-- Every code is an $L^1$-code of minimum distance $0$. -/
theorem isL1Code_zero {q n : ℕ} (C : Set (Fin n → Fin q)) : IsL1Code C 0 := by
  simp

/-- Monotonicity of `IsL1Code` in the minimum distance threshold $d$. -/
theorem IsL1Code.mono {q n : ℕ} {C : Set (Fin n → Fin q)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : IsL1Code C d₂) : IsL1Code C d₁ :=
  fun x hx y hy hne ↦ hd.trans (h x hx y hy hne)

/-- Any subcode of an $L^1$-code of minimum distance $d$ is an $L^1$-code of distance $d$. -/
theorem IsL1Code.subset {q n : ℕ} {C₁ C₂ : Set (Fin n → Fin q)} {d : ℕ} (hsub : C₁ ⊆ C₂)
    (h : IsL1Code C₂ d) : IsL1Code C₁ d :=
  fun x hx y hy hne ↦ h x (hsub hx) y (hsub hy) hne

/-- The maximum cardinality of an $L^1$-code of length $n$ and minimum distance $d$ over
`Fin q`. -/
@[expose]
noncomputable def maxL1CodeCard (q n d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
    IsL1Code (C : Set (Fin n → Fin q)) d).sup Finset.card

/-- Definitional unfolding of `Coding.maxL1CodeCard`. -/
theorem maxL1CodeCard_def (q n d : ℕ) :
    maxL1CodeCard q n d =
      @Finset.sup ℕ (Finset (Fin n → Fin q)) _ _
        (@Finset.filter (Finset (Fin n → Fin q))
          (fun C ↦ IsL1Code (C : Set (Fin n → Fin q)) d)
          (Classical.decPred _) Finset.univ)
        Finset.card := by
  classical
  rfl

/-- Every finite $L^1$-code of minimum distance $d$ has cardinality at most
`maxL1CodeCard q n d`. -/
theorem IsL1Code.card_le_maxL1CodeCard {q n d : ℕ} {C : Finset (Fin n → Fin q)}
    (hC : IsL1Code (C : Set (Fin n → Fin q)) d) : C.card ≤ maxL1CodeCard q n d := by
  classical
  exact card_le_sup_card_filter _ hC

/-- Every $L^1$-code of minimum distance $d$ has `Set.ncard` at most `maxL1CodeCard q n d`. -/
theorem IsL1Code.ncard_le_maxL1CodeCard {q n d : ℕ} {C : Set (Fin n → Fin q)}
    (hC : IsL1Code C d) : C.ncard ≤ maxL1CodeCard q n d := by
  classical
  exact ncard_le_sup_card_filter (fun D ↦ IsL1Code D d) hC

/-- Existence of an optimal $L^1$-code attaining `maxL1CodeCard q n d`. -/
theorem exists_isL1Code_card_eq_maxL1CodeCard (q n d : ℕ) :
    ∃ C : Finset (Fin n → Fin q),
      IsL1Code (C : Set (Fin n → Fin q)) d ∧ C.card = maxL1CodeCard q n d := by
  classical
  exact exists_card_eq_sup_card_filter _ (by simp)

/-- Antitonicity of `maxL1CodeCard` in the minimum distance threshold $d$. -/
theorem maxL1CodeCard_anti (q n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxL1CodeCard q n d₂ ≤ maxL1CodeCard q n d₁ := by
  obtain ⟨C, hC, hcard⟩ := exists_isL1Code_card_eq_maxL1CodeCard q n d₂
  exact hcard ▸ (hC.mono hd).card_le_maxL1CodeCard

/-- A code $C \subseteq \{0, \dots, q - 1\}^n$ is an *$L^\infty$-code of minimum distance $d$*
if every pair of distinct codewords $x \neq y$ in $C$ satisfies $d_\infty(x, y) \ge d$. -/
@[expose]
def IsLInfCode {q n : ℕ} (C : Set (Fin n → Fin q)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ finLInfDist x y

/-- Definitional unfolding of `Coding.IsLInfCode`. -/
theorem isLInfCode_def {q n : ℕ} (C : Set (Fin n → Fin q)) (d : ℕ) :
    IsLInfCode C d = (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ finLInfDist x y) :=
  rfl

/-- Equivalence characterization of `Coding.IsLInfCode`. -/
@[simp, grind =]
theorem isLInfCode_iff {q n : ℕ} {C : Set (Fin n → Fin q)} {d : ℕ} :
    IsLInfCode C d ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ finLInfDist x y :=
  Iff.rfl

/-- The empty code is an $L^\infty$-code for every minimum distance $d$. -/
theorem isLInfCode_empty (q n d : ℕ) : IsLInfCode (∅ : Set (Fin n → Fin q)) d := by
  simp

/-- Every singleton code $\{x\}$ is an $L^\infty$-code for every minimum distance $d$. -/
theorem isLInfCode_singleton {q n : ℕ} (x : Fin n → Fin q) (d : ℕ) :
    IsLInfCode ({x} : Set (Fin n → Fin q)) d := by
  simp

/-- Every code is an $L^\infty$-code of minimum distance $0$. -/
theorem isLInfCode_zero {q n : ℕ} (C : Set (Fin n → Fin q)) : IsLInfCode C 0 := by
  simp

/-- Monotonicity of `IsLInfCode` in the minimum distance threshold $d$. -/
theorem IsLInfCode.mono {q n : ℕ} {C : Set (Fin n → Fin q)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : IsLInfCode C d₂) : IsLInfCode C d₁ :=
  fun x hx y hy hne ↦ hd.trans (h x hx y hy hne)

/-- Any subcode of an $L^\infty$-code of minimum distance $d$ is an $L^\infty$-code of distance
$d$. -/
theorem IsLInfCode.subset {q n : ℕ} {C₁ C₂ : Set (Fin n → Fin q)} {d : ℕ} (hsub : C₁ ⊆ C₂)
    (h : IsLInfCode C₂ d) : IsLInfCode C₁ d :=
  fun x hx y hy hne ↦ h x (hsub hx) y (hsub hy) hne

/-- Every $L^\infty$-code of minimum distance $d$ is also an $L^1$-code of minimum distance $d$,
since $d_\infty(x, y) \le d_1(x, y)$. -/
theorem IsLInfCode.isL1Code {q n d : ℕ} {C : Set (Fin n → Fin q)} (h : IsLInfCode C d) :
    IsL1Code C d :=
  fun x hx y hy hne ↦ (h x hx y hy hne).trans (finLInfDist_le_finL1Dist x y)

/-- The maximum cardinality of an $L^\infty$-code of length $n$ and minimum distance $d$ over
`Fin q`. -/
@[expose]
noncomputable def maxLInfCodeCard (q n d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
    IsLInfCode (C : Set (Fin n → Fin q)) d).sup Finset.card

/-- Definitional unfolding of `Coding.maxLInfCodeCard`. -/
theorem maxLInfCodeCard_def (q n d : ℕ) :
    maxLInfCodeCard q n d =
      @Finset.sup ℕ (Finset (Fin n → Fin q)) _ _
        (@Finset.filter (Finset (Fin n → Fin q))
          (fun C ↦ IsLInfCode (C : Set (Fin n → Fin q)) d)
          (Classical.decPred _) Finset.univ)
        Finset.card := by
  classical
  rfl

/-- Every finite $L^\infty$-code of minimum distance $d$ has cardinality at most
`maxLInfCodeCard q n d`. -/
theorem IsLInfCode.card_le_maxLInfCodeCard {q n d : ℕ} {C : Finset (Fin n → Fin q)}
    (hC : IsLInfCode (C : Set (Fin n → Fin q)) d) : C.card ≤ maxLInfCodeCard q n d := by
  classical
  exact card_le_sup_card_filter _ hC

/-- Every $L^\infty$-code of minimum distance $d$ has `Set.ncard` at most
`maxLInfCodeCard q n d`. -/
theorem IsLInfCode.ncard_le_maxLInfCodeCard {q n d : ℕ} {C : Set (Fin n → Fin q)}
    (hC : IsLInfCode C d) : C.ncard ≤ maxLInfCodeCard q n d := by
  classical
  exact ncard_le_sup_card_filter (fun D ↦ IsLInfCode D d) hC

/-- Existence of an optimal $L^\infty$-code attaining `maxLInfCodeCard q n d`. -/
theorem exists_isLInfCode_card_eq_maxLInfCodeCard (q n d : ℕ) :
    ∃ C : Finset (Fin n → Fin q),
      IsLInfCode (C : Set (Fin n → Fin q)) d ∧ C.card = maxLInfCodeCard q n d := by
  classical
  exact exists_card_eq_sup_card_filter _ (by simp)

/-- Antitonicity of `maxLInfCodeCard` in the minimum distance threshold $d$. -/
theorem maxLInfCodeCard_anti (q n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxLInfCodeCard q n d₂ ≤ maxLInfCodeCard q n d₁ := by
  obtain ⟨C, hC, hcard⟩ := exists_isLInfCode_card_eq_maxLInfCodeCard q n d₂
  exact hcard ▸ (hC.mono hd).card_le_maxLInfCodeCard

/-- Comparison between extremal $L^\infty$ and $L^1$ code cardinalities:
`maxLInfCodeCard q n d ≤ maxL1CodeCard q n d`. -/
theorem maxLInfCodeCard_le_maxL1CodeCard (q n d : ℕ) :
    maxLInfCodeCard q n d ≤ maxL1CodeCard q n d := by
  obtain ⟨C, hC, hcard⟩ := exists_isLInfCode_card_eq_maxLInfCodeCard q n d
  exact hcard ▸ hC.isL1Code.card_le_maxL1CodeCard

end L1AndLInfCodes

/-! ### Box-partition upper bound and exact attainment for $L^\infty$ codes -/

section LInfBoxPartition

private lemma ceil_div_le_iff (q : ℕ) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    Nat.ceil ((q : ℚ) / d) ≤ m ↔ q ≤ m * d := by
  rw [Nat.ceil_le, div_le_iff₀ (by positivity : (0 : ℚ) < d)]
  exact_mod_cast Iff.rfl

private lemma add_sub_div_le_iff (q : ℕ) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (q + d - 1) / d ≤ m ↔ q ≤ m * d := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [Nat.div_eq_of_lt (by omega : d - 1 < d)]
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
    omega

/-- Exact integer ceiling division formula: for $1 \le d$,
$\lceil q / d \rceil = (q + d - 1) / d$. -/
theorem nat_ceil_div_eq_add_sub_div (q : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Nat.ceil ((q : ℚ) / d) = (q + d - 1) / d :=
  le_antisymm
    ((ceil_div_le_iff q hd _).mpr ((add_sub_div_le_iff q hd _).mp le_rfl))
    ((add_sub_div_le_iff q hd _).mpr ((ceil_div_le_iff q hd _).mp le_rfl))

/-- **Box-partition upper bound for finite $L^\infty$-codes**: for $1 \le q$ and $1 \le d$, every
finite $L^\infty$-code $C \subseteq \{0, \dots, q - 1\}^n$ of minimum distance $d$ satisfies
$|C| \le ((q + d - 1) / d)^n$. -/
theorem IsLInfCode.card_le_add_sub_div_pow {q n d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d)
    {C : Finset (Fin n → Fin q)} (hC : IsLInfCode (C : Set (Fin n → Fin q)) d) :
    C.card ≤ ((q + d - 1) / d) ^ n := by
  let m : ℕ := (q + d - 1) / d
  let boxMap : (Fin n → Fin q) → (Fin n → Fin m) := fun x j ↦
    ⟨(x j).val / d, by
      have hdiv : (x j).val / d ≤ (q - 1) / d := Nat.div_le_div_right (by omega)
      have hadd : (q - 1 + d) / d = (q - 1) / d + 1 := Nat.add_div_right (q - 1) hd
      have hsub : q - 1 + d = q + d - 1 := by omega
      rw [hsub] at hadd
      omega⟩
  have hinj : Set.InjOn boxMap (C : Set (Fin n → Fin q)) := by
    intro x hx y hy hxy
    by_contra hne
    have hdist : d ≤ finLInfDist x y := hC x hx y hy hne
    have hcoord : ∀ j : Fin n, ((x j).val - (y j).val : ℤ).natAbs ≤ d - 1 := by
      intro j
      have hj : (x j).val / d = (y j).val / d := congrArg Fin.val (congrFun hxy j)
      have hdx := Nat.div_add_mod (x j).val d
      have hdy := Nat.div_add_mod (y j).val d
      have hmx := Nat.mod_lt (x j).val hd
      have hmy := Nat.mod_lt (y j).val hd
      rw [hj] at hdx
      omega
    have hle : finLInfDist x y ≤ d - 1 := finLInfDist_le_iff.mpr hcoord
    omega
  calc C.card
      ≤ (Finset.univ : Finset (Fin n → Fin m)).card :=
        Finset.card_le_card_of_injOn boxMap (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = ((q + d - 1) / d) ^ n := card_univ_fin_fun m n

/-- **Box-partition upper bound (rational ceiling form) for finite $L^\infty$-codes**: for
$1 \le q$ and $1 \le d$, $|C| \le \lceil q / d \rceil^n$. -/
theorem IsLInfCode.card_le_ceil_div_pow {q n d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d)
    {C : Finset (Fin n → Fin q)} (hC : IsLInfCode (C : Set (Fin n → Fin q)) d) :
    C.card ≤ Nat.ceil ((q : ℚ) / d) ^ n := by
  rw [nat_ceil_div_eq_add_sub_div q hd]
  exact hC.card_le_add_sub_div_pow hq hd

/-- **Box-partition upper bound on `maxLInfCodeCard` (integer ceiling form)**: for $1 \le q$
and $1 \le d$, `maxLInfCodeCard q n d ≤ ((q + d - 1) / d) ^ n`. -/
theorem maxLInfCodeCard_le_add_sub_div_pow {q n d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    maxLInfCodeCard q n d ≤ ((q + d - 1) / d) ^ n := by
  classical
  rw [maxLInfCodeCard]
  exact Finset.sup_le fun C hC ↦ (Finset.mem_filter.mp hC).2.card_le_add_sub_div_pow hq hd

/-- **Box-partition upper bound on `maxLInfCodeCard`**: for $1 \le q$ and $1 \le d$,
`maxLInfCodeCard q n d ≤ Nat.ceil ((q : ℚ) / d) ^ n`. -/
theorem maxLInfCodeCard_le_ceil_div_pow {q n d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    maxLInfCodeCard q n d ≤ Nat.ceil ((q : ℚ) / d) ^ n := by
  rw [nat_ceil_div_eq_add_sub_div q hd]
  exact maxLInfCodeCard_le_add_sub_div_pow hq hd

/-- The zero-residue $L^\infty$ code
$\{c \in \{0, \dots, q - 1\}^n : \forall j,\; c_j \equiv 0 \pmod d\}$. -/
@[expose]
def residueZeroLInfCode (q n d : ℕ) : Set (Fin n → Fin q) :=
  {c : Fin n → Fin q | ∀ j : Fin n, (c j).val % d = 0}

/-- Definitional unfolding of `Coding.residueZeroLInfCode`. -/
theorem residueZeroLInfCode_def (q n d : ℕ) :
    residueZeroLInfCode q n d = {c : Fin n → Fin q | ∀ j : Fin n, (c j).val % d = 0} :=
  rfl

/-- Membership characterization for `Coding.residueZeroLInfCode`. -/
@[simp, grind =]
theorem mem_residueZeroLInfCode_iff {q n d : ℕ} {c : Fin n → Fin q} :
    c ∈ residueZeroLInfCode q n d ↔ ∀ j : Fin n, (c j).val % d = 0 :=
  Iff.rfl

/-- The zero-residue code `residueZeroLInfCode q n d` has minimum $L^\infty$ distance at least
$d$. -/
theorem residueZeroLInfCode_isLInfCode (q n d : ℕ) :
    IsLInfCode (residueZeroLInfCode q n d) d := by
  intro x hx y hy hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hval : (x j).val ≠ (y j).val := fun h ↦ hj (Fin.ext h)
  have hdx : (x j).val = ((x j).val / d) * d :=
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hx j))).symm
  have hdy : (y j).val = ((y j).val / d) * d :=
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hy j))).symm
  have hqne : (x j).val / d ≠ (y j).val / d := fun h ↦ hval (by rw [hdx, hdy, h])
  have habs_pos : 1 ≤ (((x j).val / d : ℕ) - ((y j).val / d : ℕ) : ℤ).natAbs := by omega
  have hmul_abs : (((x j).val : ℤ) - ((y j).val : ℤ)).natAbs =
      (((x j).val / d : ℕ) - ((y j).val / d : ℕ) : ℤ).natAbs * d := by
    have hsub : ((x j).val : ℤ) - ((y j).val : ℤ) =
        (((x j).val / d : ℕ) - ((y j).val / d : ℕ) : ℤ) * (d : ℤ) := by
      have hdxz : ((x j).val : ℤ) = (((x j).val / d : ℕ) : ℤ) * (d : ℤ) := by exact_mod_cast hdx
      have hdyz : ((y j).val : ℤ) = (((y j).val / d : ℕ) : ℤ) * (d : ℤ) := by exact_mod_cast hdy
      rw [hdxz, hdyz]
      ring
    rw [hsub, Int.natAbs_mul, Int.natAbs_natCast]
  calc d = 1 * d := (one_mul d).symm
    _ ≤ (((x j).val / d : ℕ) - ((y j).val / d : ℕ) : ℤ).natAbs * d :=
        Nat.mul_le_mul_right d habs_pos
    _ = (((x j).val : ℤ) - ((y j).val : ℤ)).natAbs := hmul_abs.symm
    _ ≤ finLInfDist x y := natAbs_sub_le_finLInfDist x y j

/-- Exact cardinality of the zero-residue $L^\infty$ code for $1 \le q$ and $1 \le d$:
`(residueZeroLInfCode q n d).ncard = Nat.ceil ((q : ℚ) / d) ^ n`. -/
theorem ncard_residueZeroLInfCode_eq {q n d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    (residueZeroLInfCode q n d).ncard = Nat.ceil ((q : ℚ) / d) ^ n := by
  let m : ℕ := (q + d - 1) / d
  let gridMap : (Fin n → Fin m) → (Fin n → Fin q) := fun z j ↦
    ⟨(z j).val * d, by
      have hmul : ((z j).val + 1) * d ≤ m * d := Nat.mul_le_mul_right d (z j).isLt
      have hdiv : m * d ≤ q + d - 1 := Nat.div_mul_le_self (q + d - 1) d
      rw [Nat.add_mul, one_mul] at hmul
      omega⟩
  have hinj : Function.Injective gridMap := by
    intro z₁ z₂ h
    ext j
    exact Nat.eq_of_mul_eq_mul_right hd (congrArg Fin.val (congrFun h j))
  have hrange : Set.range gridMap = residueZeroLInfCode q n d := by
    ext c
    rw [Set.mem_range, mem_residueZeroLInfCode_iff]
    constructor
    · rintro ⟨z, rfl⟩ j
      exact Nat.mul_mod_left (z j).val d
    · intro hc
      have hlt_m : ∀ j : Fin n, (c j).val / d < m := by
        intro j
        by_contra hge
        have hlt_div : q + d - 1 < m * d + d := Nat.lt_div_mul_add hd
        have hdiv_eq : ((c j).val / d) * d = (c j).val :=
          Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hc j))
        have hmul : m * d ≤ ((c j).val / d) * d := Nat.mul_le_mul_right d (Nat.not_lt.mp hge)
        omega
      refine ⟨fun j ↦ ⟨(c j).val / d, hlt_m j⟩, funext fun j ↦ Fin.ext ?_⟩
      dsimp [gridMap]
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hc j))
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    m, nat_ceil_div_eq_add_sub_div q hd]

/-- **Exact attainment of the $L^\infty$ box-partition bound (integer ceiling form)**: for
$1 \le q$ and $1 \le d$, `maxLInfCodeCard q n d = ((q + d - 1) / d) ^ n`. -/
theorem maxLInfCodeCard_eq_add_sub_div_pow {q n d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    maxLInfCodeCard q n d = ((q + d - 1) / d) ^ n := by
  refine le_antisymm (maxLInfCodeCard_le_add_sub_div_pow hq hd) ?_
  have hcard := (residueZeroLInfCode_isLInfCode q n d).ncard_le_maxLInfCodeCard
  rw [ncard_residueZeroLInfCode_eq hq hd, nat_ceil_div_eq_add_sub_div q hd] at hcard
  exact hcard

/-- **Exact attainment of the $L^\infty$ box-partition bound**: for $1 \le q$ and $1 \le d$,
`maxLInfCodeCard q n d = Nat.ceil ((q : ℚ) / d) ^ n`. -/
theorem maxLInfCodeCard_eq_ceil_div_pow {q n d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    maxLInfCodeCard q n d = Nat.ceil ((q : ℚ) / d) ^ n := by
  rw [nat_ceil_div_eq_add_sub_div q hd]
  exact maxLInfCodeCard_eq_add_sub_div_pow hq hd

/-- Fiberwise pigeonhole bound: if $f$ maps $S$ into $T$ with $|T| \ge 1$, then some fiber
$f^{-1}(b) \cap S$ ($b \in T$) has cardinality at least $\lceil |S| / |T| \rceil$. -/
theorem nat_ceil_div_le_card_fiber_of_mapsTo {α β : Type*} [DecidableEq β]
    {S : Finset α} {T : Finset β} (hT : 0 < T.card) (f : α → β)
    (hf : ∀ x ∈ S, f x ∈ T) :
    ∃ b ∈ T, Nat.ceil ((S.card : ℚ) / T.card) ≤ (S.filter fun x ↦ f x = b).card := by
  by_contra h
  push Not at h
  set m : ℕ := Nat.ceil ((S.card : ℚ) / T.card)
  rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
  · obtain ⟨b, hb⟩ := Finset.card_pos.mp hT
    have hm0 : m = 0 := by simp [m, hS0]
    exact absurd (hm0 ▸ Nat.zero_le _) (not_le_of_gt (h b hb))
  · have hmpos : 1 ≤ m := by
      rw [Nat.succ_le_iff, Nat.ceil_pos]
      exact div_pos (Nat.cast_pos.mpr hSpos) (Nat.cast_pos.mpr hT)
    have hsum : S.card ≤ (m - 1) * T.card := by
      rw [Finset.card_eq_sum_card_fiberwise hf]
      calc ∑ b ∈ T, (S.filter fun x ↦ f x = b).card
        _ ≤ ∑ _ ∈ T, (m - 1) := Finset.sum_le_sum fun b hb ↦ by
            have := h b hb
            omega
        _ = T.card * (m - 1) := by simp
        _ = (m - 1) * T.card := Nat.mul_comm _ _
    have hle : m ≤ m - 1 := (ceil_div_le_iff S.card hT (m - 1)).mpr hsum
    omega

/-- Upper bound for every binary Varshamov–Tenengolts code:
`(vtCode n a).ncard ≤ binaryMaxDeletionCodeCard n 1`. -/
theorem vtCode_ncard_le_binaryMaxDeletionCodeCard (n : ℕ) (a : ZMod (n + 1)) :
    (vtCode n a).ncard ≤ binaryMaxDeletionCodeCard n 1 :=
  (vtCode_isDeletionCode n a).ncard_le_binaryMaxDeletionCodeCard

/-- Pigeonhole lower bound for binary Varshamov–Tenengolts codes: for every length
$n \in \mathbb{N}$, there exists $a \in \mathbb{Z}_{n+1}$ with
$\lceil 2^n / (n + 1) \rceil \le |\mathrm{VT}_n(a)|$. -/
theorem exists_vtCode_ncard_ge_ceil_div (n : ℕ) :
    ∃ a : ZMod (n + 1),
      Nat.ceil ((2 ^ n : ℚ) / (n + 1)) ≤ (vtCode n a).ncard := by
  have hT : 0 < (Finset.univ : Finset (ZMod (n + 1))).card := by simp
  obtain ⟨a, _, ha⟩ := nat_ceil_div_le_card_fiber_of_mapsTo
    (S := (Finset.univ : Finset (Fin n → ZMod 2)))
    (T := (Finset.univ : Finset (ZMod (n + 1)))) hT
    (fun x ↦ (vtSyndrome 1 x : ZMod (n + 1))) (fun _ _ ↦ Finset.mem_univ _)
  refine ⟨a, ?_⟩
  have hcardS : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp
  have hcardT : ((Finset.univ : Finset (ZMod (n + 1))).card : ℚ) = n + 1 := by simp
  rw [hcardS, hcardT] at ha
  have hset : vtCode n a =
      (((Finset.univ : Finset (Fin n → ZMod 2)).filter
        fun x ↦ (vtSyndrome 1 x : ZMod (n + 1)) = a) : Set (Fin n → ZMod 2)) := by
    ext x
    simp [mem_vtCode_iff]
  rw [hset, Set.ncard_coe_finset]
  simpa using ha

/-- Combined Varshamov–Tenengolts single-deletion cardinality bounds: for every length
$n \in \mathbb{N}$, there exists $a \in \mathbb{Z}_{n+1}$ with
$\lceil 2^n / (n + 1) \rceil \le |\mathrm{VT}_n(a)| \le D(n, 1)$. -/
theorem exists_vtCode_ncard_ge_and_le_binaryMaxDeletionCodeCard (n : ℕ) :
    ∃ a : ZMod (n + 1),
      Nat.ceil ((2 ^ n : ℚ) / (n + 1)) ≤ (vtCode n a).ncard ∧
        (vtCode n a).ncard ≤ binaryMaxDeletionCodeCard n 1 := by
  obtain ⟨a, ha⟩ := exists_vtCode_ncard_ge_ceil_div n
  exact ⟨a, ha, vtCode_ncard_le_binaryMaxDeletionCodeCard n a⟩

end LInfBoxPartition

/-! ### Concrete positive and sharpness witnesses -/

section ConcreteWitnesses

/-- Positive witness: the classical binary Varshamov–Tenengolts code $\mathrm{VT}_4(0)$ is a
$1$-deletion code. -/
theorem vtCode_four_zero_isDeletionCode :
    IsDeletionCode (vtCode 4 0) 1 :=
  vtCode_isDeletionCode 4 0

/-- Negative witness: the full binary space $\mathbb{F}_2^2$ is not a $1$-deletion code, since
the distinct words $00$ and $01$ share the deleted subsequence $0$. -/
theorem not_isDeletionCode_univ_fin_two_zmod_two :
    ¬ IsDeletionCode (Set.univ : Set (Fin 2 → ZMod 2)) 1 := by
  intro hdel
  let x : Fin 2 → ZMod 2 := ![0, 0]
  let y : Fin 2 → ZMod 2 := ![0, 1]
  have hne : x ≠ y := by
    intro h
    have h1 : x 1 = y 1 := congrFun h 1
    revert h1
    decide
  let ι : Fin (2 - 1) ↪o Fin 2 := OrderEmbedding.ofStrictMono
    (fun _ : Fin (2 - 1) ↦ (0 : Fin 2)) (fun a b h ↦ absurd (Fin.lt_def.mp h) (by omega))
  let z : Fin (2 - 1) → ZMod 2 := fun _ ↦ 0
  have hzx : z ∈ delSubBall x 1 0 := by
    rw [mem_delSubBall_def]
    refine ⟨by omega, ι, ?_⟩
    have hcomp : x ∘ ι = z := funext fun _ ↦ rfl
    simp [hcomp]
  have hzy : z ∈ delSubBall y 1 0 := by
    rw [mem_delSubBall_def]
    refine ⟨by omega, ι, ?_⟩
    have hcomp : y ∘ ι = z := funext fun _ ↦ rfl
    simp [hcomp]
  exact Set.disjoint_left.mp (hdel x (Set.mem_univ x) y (Set.mem_univ y) hne) hzx hzy

/-- Exact box-partition value at $q = 5$, $n = 2$, $d = 3$: `maxLInfCodeCard 5 2 3 = 4`. -/
theorem maxLInfCodeCard_five_two_three :
    maxLInfCodeCard 5 2 3 = 4 := by
  rw [maxLInfCodeCard_eq_add_sub_div_pow (by omega) (by omega)]
  norm_num

/-- Sharpness witness for the $L^\infty$ box-partition bound at $q = 5$, $n = 2$, $d = 3$:
there exists an explicit $4$-element $L^\infty$-code of minimum distance $3$ in
$\{0, \dots, 4\}^2$ attaining `maxLInfCodeCard 5 2 3 = 4`. -/
theorem maxLInfCodeCard_five_two_three_witness :
    ∃ C : Finset (Fin 2 → Fin 5),
      IsLInfCode (C : Set (Fin 2 → Fin 5)) 3 ∧
      C.card = 4 ∧
      maxLInfCodeCard 5 2 3 = 4 := by
  obtain ⟨C, hC, hcard⟩ := exists_isLInfCode_card_eq_maxLInfCodeCard 5 2 3
  exact ⟨C, hC, hcard.trans maxLInfCodeCard_five_two_three, maxLInfCodeCard_five_two_three⟩

end ConcreteWitnesses

end Coding
