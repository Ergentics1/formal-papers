module

public import PaperLib.Algebra.Semiring.MNSeminearring.Defs

/-!
# Subseminearrings and Ideals of $(m, n)$-Seminearrings

This module develops $(m, n)$-subseminearrings and $i$-$(m, n)$-ideals (including left, right, and
two-sided $(m, n)$-ideals) for arbitrary $t$-$(m, n)$-seminearrings $(R, f, g)$, together with their
closure characterizations, induced subseminearring structures on subtypes, and arbitrary nonempty
intersection closure.

## Main definitions

- `PaperLib.MNSeminearring.IsSubseminearring`:
  predicate on a subset `S : Set R` asserting that `S` is nonempty and closed under `add` and
  `mul`, equivalently that `(S, f|_S, g|_S)` is a $t$-$(m, n)$-seminearring.
- `PaperLib.MNSeminearring.IsSubseminearring.toMNSeminearring`:
  induced $t$-$(m, n)$-seminearring structure on the subtype `S`.
- `PaperLib.MNSeminearring.IsSlotIdeal`, `PaperLib.MNSeminearring.IsLeftIdeal`,
  `PaperLib.MNSeminearring.IsRightIdeal`, `PaperLib.MNSeminearring.IsIdeal`:
  $i$-$(m, n)$-ideals, left (left-absorbing, slot `n - 1`) and right (right-absorbing,
  slot `0`) $(m, n)$-ideals, and two-sided $(m, n)$-ideals.

## Main results

- `PaperLib.MNSeminearring.exists_restricted_mnSeminearring_iff`:
  characterization of subseminearrings via nonemptiness and closure under `add` and `mul`.
- `PaperLib.MNSeminearring.isSubseminearring_iInter`,
  `PaperLib.MNSeminearring.isSubseminearring_sInter`:
  arbitrary nonempty intersection of subseminearrings is a subseminearring.
- `PaperLib.MNSeminearring.isIdeal_iff_add_and_absorb`:
  characterization of $(m, n)$-ideals via nonemptiness, closure under `add`, and slot absorption.
- `PaperLib.MNSeminearring.isIdeal_iInter`, `PaperLib.MNSeminearring.isIdeal_sInter`:
  arbitrary nonempty intersection of $(m, n)$-ideals is an $(m, n)$-ideal.

## References

- G. Crombez, *On $(n, m)$-rings*, Abhandlungen aus dem Mathematischen Seminar der Universität
  Hamburg **37** (1972), 180–199, DOI:10.1007/bf02999695.
- H. J. Weinert, *Seminearrings, seminearfields and their semigroup-theoretical background*,
  Semigroup Forum **24** (1982), 231–254, DOI:10.1007/bf02572770.
- U. Hebisch and H. J. Weinert, *Semirings*, World Scientific, 1998, DOI:10.1142/3903.
- J. S. Golan, *Semirings and their Applications*, Springer, 1999,
  DOI:10.1007/978-94-015-9333-5.
-/

public section

namespace PaperLib

namespace MNSeminearring

universe u

section Subseminearring

variable {R : Type u} {m n : ℕ} {t : Fin n} (S : MNSeminearring R m n t)

/-- A subset `A : Set R` is a *$t$-$(m, n)$-subseminearring* of `S` if `A` is nonempty and
closed under `S.add` and `S.mul` (so that the restrictions of `S.add` and `S.mul` to `A` form a
$t$-$(m, n)$-seminearring). -/
@[expose] def IsSubseminearring (A : Set R) : Prop :=
  A.Nonempty ∧
    (∀ a : Fin m → R, (∀ i, a i ∈ A) → S.add a ∈ A) ∧
    (∀ b : Fin n → R, (∀ j, b j ∈ A) → S.mul b ∈ A)

theorem isSubseminearring_def (A : Set R) :
    S.IsSubseminearring A ↔
      A.Nonempty ∧
        (∀ a : Fin m → R, (∀ i, a i ∈ A) → S.add a ∈ A) ∧
        (∀ b : Fin n → R, (∀ j, b j ∈ A) → S.mul b ∈ A) :=
  Iff.rfl

variable {S}

/-- Nonemptiness of a subseminearring. -/
theorem IsSubseminearring.nonempty {A : Set R} (hA : S.IsSubseminearring A) : A.Nonempty :=
  hA.1

/-- Closure of a subseminearring under `S.add`. -/
theorem IsSubseminearring.add_mem {A : Set R} (hA : S.IsSubseminearring A)
    {a : Fin m → R} (ha : ∀ i, a i ∈ A) :
    S.add a ∈ A :=
  hA.2.1 a ha

/-- Closure of a subseminearring under `S.mul`. -/
theorem IsSubseminearring.mul_mem {A : Set R} (hA : S.IsSubseminearring A)
    {b : Fin n → R} (hb : ∀ j, b j ∈ A) :
    S.mul b ∈ A :=
  hA.2.2 b hb

/-- A subseminearring `A` carries a canonical restricted $t$-$(m, n)$-seminearring structure on
the subtype `↥A`. -/
@[expose] def IsSubseminearring.toMNSeminearring {A : Set R} (hA : S.IsSubseminearring A) :
    MNSeminearring A m n t where
  nonempty := hA.1.to_subtype
  add := fun a => ⟨S.add (fun i => (a i).1), hA.add_mem fun i => (a i).2⟩
  mul := fun b => ⟨S.mul (fun j => (b j).1), hA.mul_mem fun j => (b j).2⟩
  add_assoc := by
    intro x i j
    apply Subtype.ext
    dsimp only
    rw [show (fun r => (PolyadicOp.spliceOuter x i
          ⟨S.add (fun r => (PolyadicOp.slice x i r).1),
            hA.add_mem fun r => (PolyadicOp.slice x i r).2⟩ r).1) =
          PolyadicOp.spliceOuter (Subtype.val ∘ x) i
            (S.add (PolyadicOp.slice (Subtype.val ∘ x) i)) from
        PolyadicOp.map_spliceOuter Subtype.val x i _,
      show (fun r => (PolyadicOp.spliceOuter x j
          ⟨S.add (fun r => (PolyadicOp.slice x j r).1),
            hA.add_mem fun r => (PolyadicOp.slice x j r).2⟩ r).1) =
          PolyadicOp.spliceOuter (Subtype.val ∘ x) j
            (S.add (PolyadicOp.slice (Subtype.val ∘ x) j)) from
        PolyadicOp.map_spliceOuter Subtype.val x j _]
    exact S.add_assoc (Subtype.val ∘ x) i j
  mul_assoc := by
    intro x i j
    apply Subtype.ext
    dsimp only
    rw [show (fun r => (PolyadicOp.spliceOuter x i
          ⟨S.mul (fun r => (PolyadicOp.slice x i r).1),
            hA.mul_mem fun r => (PolyadicOp.slice x i r).2⟩ r).1) =
          PolyadicOp.spliceOuter (Subtype.val ∘ x) i
            (S.mul (PolyadicOp.slice (Subtype.val ∘ x) i)) from
        PolyadicOp.map_spliceOuter Subtype.val x i _,
      show (fun r => (PolyadicOp.spliceOuter x j
          ⟨S.mul (fun r => (PolyadicOp.slice x j r).1),
            hA.mul_mem fun r => (PolyadicOp.slice x j r).2⟩ r).1) =
          PolyadicOp.spliceOuter (Subtype.val ∘ x) j
            (S.mul (PolyadicOp.slice (Subtype.val ∘ x) j)) from
        PolyadicOp.map_spliceOuter Subtype.val x j _]
    exact S.mul_assoc (Subtype.val ∘ x) i j
  mul_distrib := by
    intro a b
    apply Subtype.ext
    dsimp only
    have hL : (fun r => (PolyadicOp.replaceAt b t
        ⟨S.add (fun k => (a k).1), hA.add_mem fun k => (a k).2⟩ r).1) =
        PolyadicOp.replaceAt (fun r => (b r).1) t (S.add (fun k => (a k).1)) :=
      PolyadicOp.map_replaceAt Subtype.val b t _
    have hR : (fun k => S.mul (fun r => (PolyadicOp.replaceAt b t (a k) r).1)) =
        (fun k => S.mul (PolyadicOp.replaceAt (fun r => (b r).1) t (a k).1)) := by
      funext k
      congr 1
      exact PolyadicOp.map_replaceAt Subtype.val b t (a k)
    rw [hL, hR]
    exact S.mul_distrib (fun k => (a k).1) (fun r => (b r).1)

@[simp, grind =]
theorem IsSubseminearring.toMNSeminearring_add_val {A : Set R} (hA : S.IsSubseminearring A)
    (a : Fin m → A) :
    (hA.toMNSeminearring.add a).1 = S.add (fun i => (a i).1) :=
  rfl

@[simp, grind =]
theorem IsSubseminearring.toMNSeminearring_mul_val {A : Set R} (hA : S.IsSubseminearring A)
    (b : Fin n → A) :
    (hA.toMNSeminearring.mul b).1 = S.mul (fun j => (b j).1) :=
  rfl

/-- Intrinsic characterization: a nonempty subset `A` of `R` admits a $t$-$(m, n)$-seminearring
structure whose operations agree with the restrictions of `S.add` and `S.mul` if and only if
`A` is closed under `S.add` and `S.mul`. -/
theorem exists_restricted_mnSeminearring_iff {A : Set R} (hne : A.Nonempty) :
    (∃ S' : MNSeminearring A m n t,
        (∀ a : Fin m → A, (S'.add a).1 = S.add (fun i => (a i).1)) ∧
        (∀ b : Fin n → A, (S'.mul b).1 = S.mul (fun j => (b j).1))) ↔
      (∀ a : Fin m → R, (∀ i, a i ∈ A) → S.add a ∈ A) ∧
      (∀ b : Fin n → R, (∀ j, b j ∈ A) → S.mul b ∈ A) := by
  constructor
  · rintro ⟨S', hadd, hmul⟩
    constructor
    · intro a ha
      have h := hadd (fun i => ⟨a i, ha i⟩)
      rw [← h]
      exact (S'.add (fun i => ⟨a i, ha i⟩)).2
    · intro b hb
      have h := hmul (fun j => ⟨b j, hb j⟩)
      rw [← h]
      exact (S'.mul (fun j => ⟨b j, hb j⟩)).2
  · rintro ⟨hadd, hmul⟩
    have hA : S.IsSubseminearring A := ⟨hne, hadd, hmul⟩
    exact ⟨hA.toMNSeminearring, fun _ => rfl, fun _ => rfl⟩

/-- The whole carrier `Set.univ` is a subseminearring of `S`. -/
theorem isSubseminearring_univ (S : MNSeminearring R m n t) :
    S.IsSubseminearring Set.univ :=
  ⟨let ⟨x⟩ := S.nonempty; ⟨x, trivial⟩, fun _ _ => trivial, fun _ _ => trivial⟩

/-- Any nonempty indexed intersection of subseminearrings of `S` is a subseminearring of `S`. -/
theorem isSubseminearring_iInter {ι : Type*} (F : ι → Set R)
    (hF : ∀ α : ι, S.IsSubseminearring (F α))
    (hne : (⋂ α : ι, F α).Nonempty) :
    S.IsSubseminearring (⋂ α : ι, F α) := by
  refine ⟨hne, ?_, ?_⟩
  · intro a ha
    rw [Set.mem_iInter]
    intro α
    exact (hF α).add_mem fun i => Set.mem_iInter.mp (ha i) α
  · intro b hb
    rw [Set.mem_iInter]
    intro α
    exact (hF α).mul_mem fun j => Set.mem_iInter.mp (hb j) α

/-- Any nonempty `sInter` of a family of subseminearrings of `S` is a subseminearring of `S`. -/
theorem isSubseminearring_sInter (C : Set (Set R))
    (hC : ∀ A ∈ C, S.IsSubseminearring A)
    (hne : (⋂₀ C).Nonempty) :
    S.IsSubseminearring (⋂₀ C) := by
  refine ⟨hne, ?_, ?_⟩
  · intro a ha
    rw [Set.mem_sInter]
    intro A hA
    exact (hC A hA).add_mem fun i => Set.mem_sInter.mp (ha i) A hA
  · intro b hb
    rw [Set.mem_sInter]
    intro A hA
    exact (hC A hA).mul_mem fun j => Set.mem_sInter.mp (hb j) A hA

end Subseminearring

section Ideal

variable {R : Type u} {m n : ℕ} {t : Fin n} (S : MNSeminearring R m n t)

/-- A subset `I : Set R` is an *$i$-$(m, n)$-ideal* of `S` (for slot `i : Fin n`) if `I` is a
subseminearring of `S` absorbing multiplication at slot `i`: for every `b : Fin n → R` and every
`x ∈ I`, `S.mul (replaceAt b i x) ∈ I`. -/
@[expose] def IsSlotIdeal (i : Fin n) (I : Set R) : Prop :=
  S.IsSubseminearring I ∧
    ∀ (b : Fin n → R) (x : R), x ∈ I → S.mul (PolyadicOp.replaceAt b i x) ∈ I

theorem isSlotIdeal_def (i : Fin n) (I : Set R) :
    S.IsSlotIdeal i I ↔
      S.IsSubseminearring I ∧
        ∀ (b : Fin n → R) (x : R), x ∈ I → S.mul (PolyadicOp.replaceAt b i x) ∈ I :=
  Iff.rfl

/-- Equivalent formulation of `IsSlotIdeal` using `insertAt` on `(n - 1)`-tuples. -/
theorem isSlotIdeal_iff_insertAt (i : Fin n) (I : Set R) :
    S.IsSlotIdeal i I ↔
      S.IsSubseminearring I ∧
        ∀ (b : Fin (n - 1) → R) (x : R), x ∈ I → S.mul (PolyadicOp.insertAt b i x) ∈ I := by
  constructor
  · rintro ⟨hsub, habs⟩
    refine ⟨hsub, fun b x hx => ?_⟩
    have h := habs (PolyadicOp.insertAt b i x) x hx
    simpa [PolyadicOp.replaceAt_insertAt] using h
  · rintro ⟨hsub, habs⟩
    refine ⟨hsub, fun b x hx => ?_⟩
    let b' : Fin (n - 1) → R := fun r =>
      if r.val < i.val then b ⟨r.val, by omega⟩ else b ⟨r.val + 1, by omega⟩
    have hEq : PolyadicOp.replaceAt b i x = PolyadicOp.insertAt b' i x := by
      ext r
      by_cases hlt : r.val < i.val
      · have hne : r ≠ i := fun he => by subst he; omega
        rw [PolyadicOp.replaceAt_of_ne _ _ hne, PolyadicOp.insertAt_apply_lt _ _ _ _ hlt]
        dsimp [b']
        rw [ite_eq_left hlt]
      · by_cases heq : r.val = i.val
        · have hr : r = i := Fin.ext heq
          subst hr
          rw [PolyadicOp.replaceAt_self, PolyadicOp.insertAt_apply_self]
        · have hne : r ≠ i := fun he => heq (congrArg Fin.val he)
          have hgt : i.val < r.val := by omega
          rw [PolyadicOp.replaceAt_of_ne _ _ hne, PolyadicOp.insertAt_apply_gt _ _ _ _ hgt]
          dsimp [b']
          rw [ite_eq_right (by omega : ¬ r.val - 1 < i.val)]
          congr 1
          ext
          dsimp
          omega
    rw [hEq]
    exact habs b' x hx

/-- A *left $(m, n)$-ideal* of `S` is an $n$-$(m, n)$-ideal (0-based slot `⟨n - 1, _⟩`),
absorbing multiplication on the left: `S.mul (replaceAt b ⟨n - 1, _⟩ x) ∈ I` for all
`b : Fin n → R` and `x ∈ I` (so `R · I ⊆ I` when `n = 2`, matching `IsLeftDistributive`). -/
@[expose] def IsLeftIdeal [NeZero n] (I : Set R) : Prop :=
  S.IsSlotIdeal ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ I

/-- A *right $(m, n)$-ideal* of `S` is a $1$-$(m, n)$-ideal (0-based slot `0 : Fin n`),
absorbing multiplication on the right: `S.mul (replaceAt b 0 x) ∈ I` for all
`b : Fin n → R` and `x ∈ I` (so `I · R ⊆ I` when `n = 2`, matching `IsRightDistributive`). -/
@[expose] def IsRightIdeal [NeZero n] (I : Set R) : Prop :=
  S.IsSlotIdeal 0 I

/-- A two-sided *$(m, n)$-ideal* of `S` is a subset that is an $i$-$(m, n)$-ideal for every
slot `i : Fin n`. -/
@[expose] def IsIdeal (I : Set R) : Prop :=
  ∀ i : Fin n, S.IsSlotIdeal i I

theorem isLeftIdeal_def [NeZero n] (I : Set R) :
    S.IsLeftIdeal I ↔
      S.IsSlotIdeal ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ I :=
  Iff.rfl

theorem isRightIdeal_def [NeZero n] (I : Set R) :
    S.IsRightIdeal I ↔ S.IsSlotIdeal 0 I :=
  Iff.rfl

theorem isIdeal_def (I : Set R) :
    S.IsIdeal I ↔ ∀ i : Fin n, S.IsSlotIdeal i I :=
  Iff.rfl

variable {S}

/-- Every $(m, n)$-ideal is a subseminearring (requiring `1 ≤ n` so at least one slot exists). -/
theorem IsIdeal.isSubseminearring {I : Set R} (hI : S.IsIdeal I) :
    S.IsSubseminearring I :=
  (hI t).1

/-- An $(m, n)$-ideal is nonempty. -/
theorem IsIdeal.nonempty {I : Set R} (hI : S.IsIdeal I) : I.Nonempty :=
  hI.isSubseminearring.nonempty

/-- An $(m, n)$-ideal is closed under `S.add`. -/
theorem IsIdeal.add_mem {I : Set R} (hI : S.IsIdeal I) {a : Fin m → R} (ha : ∀ k, a k ∈ I) :
    S.add a ∈ I :=
  hI.isSubseminearring.add_mem ha

/-- An $(m, n)$-ideal absorbs `S.mul` at every slot `i : Fin n`. -/
theorem IsIdeal.mul_replaceAt_mem {I : Set R} (hI : S.IsIdeal I) (i : Fin n)
    (b : Fin n → R) {x : R} (hx : x ∈ I) :
    S.mul (PolyadicOp.replaceAt b i x) ∈ I :=
  (hI i).2 b x hx

/-- If `I` is an $(m, n)$-ideal and any entry `b i` lies in `I`, then `S.mul b ∈ I`. -/
theorem IsIdeal.mul_mem_of_exists {I : Set R} (hI : S.IsIdeal I) (b : Fin n → R)
    (i : Fin n) (hi : b i ∈ I) :
    S.mul b ∈ I := by
  have h := hI.mul_replaceAt_mem i b hi
  rwa [PolyadicOp.replaceAt_eq_self] at h

/-- Characterization of $(m, n)$-ideals: a nonempty subset `I` of `R` is an $(m, n)$-ideal of `S`
if and only if `I` is closed under `S.add` and absorbs `S.mul` in every slot `i : Fin n`. -/
theorem isIdeal_iff_add_and_absorb {I : Set R} (hne : I.Nonempty) :
    S.IsIdeal I ↔
      (∀ a : Fin m → R, (∀ k, a k ∈ I) → S.add a ∈ I) ∧
      (∀ (i : Fin n) (b : Fin n → R) (x : R), x ∈ I → S.mul (PolyadicOp.replaceAt b i x) ∈ I) := by
  constructor
  · intro hI
    exact ⟨fun a ha => hI.add_mem ha, fun i b x hx => hI.mul_replaceAt_mem i b hx⟩
  · rintro ⟨hadd, habs⟩ i
    refine ⟨⟨hne, hadd, fun b hb => ?_⟩, habs i⟩
    have h := habs t b (b t) (hb t)
    rwa [PolyadicOp.replaceAt_eq_self] at h

/-- Equivalent characterization of $(m, n)$-ideals using `insertAt` on `(n - 1)`-tuples. -/
theorem isIdeal_iff_add_and_insertAt {I : Set R} (hne : I.Nonempty) :
    S.IsIdeal I ↔
      (∀ a : Fin m → R, (∀ k, a k ∈ I) → S.add a ∈ I) ∧
      (∀ (i : Fin n) (b : Fin (n - 1) → R) (x : R),
        x ∈ I → S.mul (PolyadicOp.insertAt b i x) ∈ I) := by
  constructor
  · intro hI
    refine ⟨fun a ha => hI.add_mem ha, fun i b x hx => ?_⟩
    exact ((S.isSlotIdeal_iff_insertAt i I).mp (hI i)).2 b x hx
  · rintro ⟨hadd, habs⟩ i
    refine (S.isSlotIdeal_iff_insertAt i I).mpr ⟨⟨hne, hadd, fun b hb => ?_⟩, habs i⟩
    let b' : Fin (n - 1) → R := fun r =>
      if r.val < t.val then b ⟨r.val, by omega⟩ else b ⟨r.val + 1, by omega⟩
    have hEq : PolyadicOp.insertAt b' t (b t) = b := by
      ext r
      by_cases hlt : r.val < t.val
      · rw [PolyadicOp.insertAt_apply_lt _ _ _ _ hlt]
        dsimp [b']
        rw [ite_eq_left hlt]
      · by_cases heq : r.val = t.val
        · have hr : r = t := Fin.ext heq
          subst hr
          rw [PolyadicOp.insertAt_apply_self]
        · have hgt : t.val < r.val := by omega
          rw [PolyadicOp.insertAt_apply_gt _ _ _ _ hgt]
          dsimp [b']
          rw [ite_eq_right (by omega : ¬ r.val - 1 < t.val)]
          congr 1
          ext
          dsimp
          omega
    rw [← hEq]
    exact habs t b' (b t) (hb t)

/-- The whole carrier `Set.univ` is an $(m, n)$-ideal of `S`. -/
theorem isIdeal_univ (S : MNSeminearring R m n t) :
    S.IsIdeal Set.univ :=
  fun _ => ⟨S.isSubseminearring_univ, fun _ _ _ => trivial⟩

/-- Any nonempty indexed intersection of $i$-$(m, n)$-ideals is an $i$-$(m, n)$-ideal. -/
theorem isSlotIdeal_iInter {ι : Type*} (i : Fin n) (F : ι → Set R)
    (hF : ∀ α : ι, S.IsSlotIdeal i (F α))
    (hne : (⋂ α : ι, F α).Nonempty) :
    S.IsSlotIdeal i (⋂ α : ι, F α) := by
  refine ⟨isSubseminearring_iInter F (fun α => (hF α).1) hne, fun b x hx => ?_⟩
  rw [Set.mem_iInter]
  intro α
  exact (hF α).2 b x (Set.mem_iInter.mp hx α)

/-- Any nonempty indexed intersection of $(m, n)$-ideals of `S` is an $(m, n)$-ideal of `S`. -/
theorem isIdeal_iInter {ι : Type*} (F : ι → Set R)
    (hF : ∀ α : ι, S.IsIdeal (F α))
    (hne : (⋂ α : ι, F α).Nonempty) :
    S.IsIdeal (⋂ α : ι, F α) :=
  fun i => isSlotIdeal_iInter i F (fun α => hF α i) hne

/-- Any nonempty `sInter` of a family of $(m, n)$-ideals of `S` is an $(m, n)$-ideal of `S`. -/
theorem isIdeal_sInter (C : Set (Set R))
    (hC : ∀ I ∈ C, S.IsIdeal I)
    (hne : (⋂₀ C).Nonempty) :
    S.IsIdeal (⋂₀ C) := by
  intro i
  refine ⟨isSubseminearring_sInter C (fun I hI => (hC I hI).isSubseminearring) hne,
    fun b x hx => ?_⟩
  rw [Set.mem_sInter]
  intro I hI
  exact (hC I hI).mul_replaceAt_mem i b (Set.mem_sInter.mp hx I hI)

/-- Every two-sided $(m, n)$-ideal is a left $(m, n)$-ideal. -/
theorem IsIdeal.isLeftIdeal [NeZero n] {I : Set R} (hI : S.IsIdeal I) :
    S.IsLeftIdeal I :=
  hI _

/-- Every two-sided $(m, n)$-ideal is a right $(m, n)$-ideal. -/
theorem IsIdeal.isRightIdeal [NeZero n] {I : Set R} (hI : S.IsIdeal I) :
    S.IsRightIdeal I :=
  hI 0

/-- Any nonempty indexed intersection of left $(m, n)$-ideals is a left $(m, n)$-ideal. -/
theorem isLeftIdeal_iInter [NeZero n] {ι : Type*} (F : ι → Set R)
    (hF : ∀ α : ι, S.IsLeftIdeal (F α))
    (hne : (⋂ α : ι, F α).Nonempty) :
    S.IsLeftIdeal (⋂ α : ι, F α) :=
  isSlotIdeal_iInter _ F hF hne

/-- Any nonempty indexed intersection of right $(m, n)$-ideals is a right $(m, n)$-ideal. -/
theorem isRightIdeal_iInter [NeZero n] {ι : Type*} (F : ι → Set R)
    (hF : ∀ α : ι, S.IsRightIdeal (F α))
    (hne : (⋂ α : ι, F α).Nonempty) :
    S.IsRightIdeal (⋂ α : ι, F α) :=
  isSlotIdeal_iInter 0 F hF hne

end Ideal

/-- For binary multiplication (`n = 2`), a subset is a two-sided $(m, 2)$-ideal if and only if it
is both a left $(m, 2)$-ideal and a right $(m, 2)$-ideal. -/
theorem isIdeal_two_iff {R : Type u} {m : ℕ} {t : Fin 2} (S : MNSeminearring R m 2 t)
    (I : Set R) :
    S.IsIdeal I ↔ S.IsLeftIdeal I ∧ S.IsRightIdeal I := by
  constructor
  · intro hI
    exact ⟨hI.isLeftIdeal, hI.isRightIdeal⟩
  · rintro ⟨hL, hR⟩ ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hR
    | 1, _ => exact hL

/-- In `ofSemiring R m 2 t`, a subset `I` is a left $(m, 2)$-ideal if and only if it is a
subseminearring closed under left multiplication by `R` (`r * x ∈ I` for all `r ∈ R`, `x ∈ I`). -/
theorem isLeftIdeal_ofSemiring_two_iff {R : Type u} [Semiring R] {m : ℕ} {t : Fin 2}
    (I : Set R) :
    (ofSemiring R m 2 t).IsLeftIdeal I ↔
      (ofSemiring R m 2 t).IsSubseminearring I ∧ ∀ r x : R, x ∈ I → r * x ∈ I := by
  constructor
  · rintro ⟨hsub, habs⟩
    refine ⟨hsub, fun r x hx => ?_⟩
    have h := habs (fun _ => r) x hx
    simpa [ofSemiring_mul, List.ofFn_succ, PolyadicOp.replaceAt] using h
  · rintro ⟨hsub, hmul⟩
    refine ⟨hsub, fun b x hx => ?_⟩
    simpa [ofSemiring_mul, List.ofFn_succ, PolyadicOp.replaceAt] using hmul (b 0) x hx

/-- In `ofSemiring R m 2 t`, a subset `I` is a right $(m, 2)$-ideal if and only if it is a
subseminearring closed under right multiplication by `R` (`x * r ∈ I` for all `x ∈ I`, `r ∈ R`). -/
theorem isRightIdeal_ofSemiring_two_iff {R : Type u} [Semiring R] {m : ℕ} {t : Fin 2}
    (I : Set R) :
    (ofSemiring R m 2 t).IsRightIdeal I ↔
      (ofSemiring R m 2 t).IsSubseminearring I ∧ ∀ x r : R, x ∈ I → x * r ∈ I := by
  constructor
  · rintro ⟨hsub, habs⟩
    refine ⟨hsub, fun x r hx => ?_⟩
    have h := habs (fun _ => r) x hx
    simpa [ofSemiring_mul, List.ofFn_succ, PolyadicOp.replaceAt] using h
  · rintro ⟨hsub, hmul⟩
    refine ⟨hsub, fun b x hx => ?_⟩
    simpa [ofSemiring_mul, List.ofFn_succ, PolyadicOp.replaceAt] using hmul x (b 1) hx

end MNSeminearring

end PaperLib
