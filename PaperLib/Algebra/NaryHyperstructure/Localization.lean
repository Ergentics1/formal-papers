module

public import PaperLib.Algebra.NaryHyperstructure.Expansion
public import PaperLib.Algebra.NaryHyperstructure.RadicalPrimary

import PaperLib.Algebra.NaryHyperstructure.Examples
import PaperLib.Algebra.Hyperstructure.KrasnerQuotient

/-!
# Localization of Commutative Krasner (m, n)-Hyperrings

This module develops localizations of commutative Krasner `(m, n)`-hyperrings at `n`-ary
multiplicative subsets on top of `PaperLib.Algebra.NaryHyperstructure.Expansion` and
`PaperLib.Algebra.NaryHyperstructure.RadicalPrimary` under standard Lean axioms:

1. **`n`-ary multiplicative subsets (`IsNaryMultiplicative`)**: subsets `S ⊆ G` containing `1` and
   closed under `NaryMul.nmul`, with binary characterization `isNaryMultiplicative_iff_nmulBin`
   and closure under `nmulBin`, `nmulFinset`, and `nmulPow`.
2. **Localization type and equivalence (`locSetoid`, `NaryLocalization`,
   `NaryLocalization.mk`)**: equivalence relation `NaryLocalization.rel` on `G × S`, induction
   principles `ind` and `ind₂`, equality characterization `mk_eq_mk_iff`, and denominator
   cancellation `mk_mul_den_eq`.
3. **Commutative Krasner `(m, n)`-hyperring structure
   (`NaryLocalization.instCommKrasnerMnHyperring`)**: common-denominator `m`-ary hyperaddition
   `haddN_mk` and `haddN_mk_same`, `n`-ary multiplication `nmul_mk`, derived binary calculus
   (`mk_zero`, `mk_one`, `mk_self`, `neg_mk`, `nmulBin_mk`, `nmulPow_mk`), and zero criterion
   `mk_eq_zero_iff`.
4. **Localization homomorphism, extended hyperideals, and localized expansions**:
   `NaryLocalization.locHom`, `NaryHyperideal.loc` (`mem_loc_iff`, `mem_loc_mk_iff`, `loc_mono`,
   `loc_bot`, `loc_top`, `loc_inf`, `loc_ne_top_iff`, `le_comap_locHom_loc`, `loc_comap_locHom`,
   `radical_loc`), and `HyperidealExpansion.loc` (`loc_apply`, `loc_bot_le`, `loc_loc_le`,
   `loc_apply_loc_of_comap_eq`, `loc_id`, `loc_rad`, `loc_top`, `loc_mono`,
   `IsIntersectionPreserving.loc`).
5. **Nontrivial and multivalued witnesses**: `exists_nontrivial_naryLocalization` on
   `DiscreteHyper ℤ`, `exists_multivalued_naryLocalization` on `IccUnit 1`, and
   `exists_multivalued_loc_rad_nontrivial` on `NatSignHyper` for all `m, n ≥ 2`.

## Main definitions

- `NaryHyper.IsNaryMultiplicative`: `n`-ary multiplicative subsets of `G`.
- `NaryHyper.NaryLocalization.rel`, `NaryHyper.locSetoid`, `NaryHyper.NaryLocalization`,
  `NaryHyper.NaryLocalization.mk`, `NaryHyper.NaryLocalization.out`,
  `NaryHyper.NaryLocalization.instCommKrasnerMnHyperring`: fraction equivalence, quotient carrier,
  and localized commutative Krasner `(m, n)`-hyperring structure.
- `NaryHyper.NaryLocalization.locHom`, `NaryHyper.NaryHyperideal.loc`,
  `NaryHyper.HyperidealExpansion.loc`: canonical localization homomorphism, extended hyperideals,
  and localized hyperideal expansions.

## Main results

- `NaryHyper.isNaryMultiplicative_iff_nmulBin`, `NaryHyper.IsNaryMultiplicative.nmulBin_mem`,
  `NaryHyper.IsNaryMultiplicative.nmulFinset_mem`, `NaryHyper.IsNaryMultiplicative.nmulPow_mem`
- `NaryHyper.NaryLocalization.ind`, `NaryHyper.NaryLocalization.ind₂`,
  `NaryHyper.NaryLocalization.mk_eq_mk_iff`, `NaryHyper.NaryLocalization.mk_mul_den_eq`,
  `NaryHyper.NaryLocalization.haddN_mk`, `NaryHyper.NaryLocalization.haddN_mk_same`,
  `NaryHyper.NaryLocalization.nmul_mk`, `NaryHyper.NaryLocalization.mk_zero`,
  `NaryHyper.NaryLocalization.mk_one`, `NaryHyper.NaryLocalization.mk_self`,
  `NaryHyper.NaryLocalization.neg_mk`, `NaryHyper.NaryLocalization.nmulBin_mk`,
  `NaryHyper.NaryLocalization.nmulPow_mk`, `NaryHyper.NaryLocalization.mk_eq_zero_iff`
- `NaryHyper.NaryLocalization.locHom_apply`, `NaryHyper.NaryHyperideal.mem_loc_iff`,
  `NaryHyper.NaryHyperideal.mem_loc_mk_iff`, `NaryHyper.NaryHyperideal.loc_mono`,
  `NaryHyper.NaryHyperideal.loc_bot`, `NaryHyper.NaryHyperideal.loc_top`,
  `NaryHyper.NaryHyperideal.loc_inf`, `NaryHyper.NaryHyperideal.loc_ne_top_iff`,
  `NaryHyper.NaryHyperideal.le_comap_locHom_loc`, `NaryHyper.NaryHyperideal.loc_comap_locHom`,
  `NaryHyper.NaryHyperideal.radical_loc`
- `NaryHyper.HyperidealExpansion.loc_apply`, `NaryHyper.HyperidealExpansion.loc_bot_le`,
  `NaryHyper.HyperidealExpansion.loc_loc_le`,
  `NaryHyper.HyperidealExpansion.loc_apply_loc_of_comap_eq`,
  `NaryHyper.HyperidealExpansion.loc_id`, `NaryHyper.HyperidealExpansion.loc_rad`,
  `NaryHyper.HyperidealExpansion.loc_top`, `NaryHyper.HyperidealExpansion.loc_mono`,
  `NaryHyper.HyperidealExpansion.IsIntersectionPreserving.loc`
- `NaryHyper.exists_nontrivial_naryLocalization`, `NaryHyper.exists_multivalued_naryLocalization`,
  `NaryHyper.exists_multivalued_loc_rad_nontrivial`

## References

- R. Ameri, A. Kordi, and Š. Hošková-Mayerová, *Multiplicative hyperring of fractions and coprime
  hyperideals*, An. Ştiinţ. Univ. "Ovidius" Constanţa Ser. Mat. (2017),
  `doi:10.1515/auom-2017-0001`.
- S. Mirvakili and B. Davvaz, *Relations on Krasner $(m,n)$-hyperrings*, European J. Combin.
  **31** (2010), no. 3, 790–802, `doi:10.1016/j.ejc.2009.07.006`.
- R. Ameri and M. Norouzi, *Prime and primary hyperideals in Krasner $(m, n)$-hyperrings*,
  European J. Combin. **34** (2013), no. 2, 379–390, `doi:10.1016/j.ejc.2012.08.002`.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  ISBN `9780201003611`.
-/

public section

namespace NaryHyper

/-! ### Section 1: `n`-ary Multiplicative Subsets (`IsNaryMultiplicative`) -/

/-- A subset `S ⊆ G` is `n`-ary multiplicative if `1 ∈ S` and `S` is closed under
`NaryMul.nmul`. -/
@[expose] def IsNaryMultiplicative (G : Type*) (n : ℕ) [Zero G] [NaryMonoidWithZero G n]
    (S : Set G) : Prop :=
  (1 : G) ∈ S ∧ ∀ v : Fin n → G, (∀ i, v i ∈ S) → NaryMul.nmul v ∈ S

/-- Definitional unfolding of `IsNaryMultiplicative`. -/
lemma isNaryMultiplicative_def (G : Type*) (n : ℕ) [Zero G] [NaryMonoidWithZero G n]
    (S : Set G) :
    IsNaryMultiplicative G n S =
      ((1 : G) ∈ S ∧ ∀ v : Fin n → G, (∀ i, v i ∈ S) → NaryMul.nmul v ∈ S) := rfl

section MultiplicativeAPI
open CommKrasnerMnHyperring (nmulBin nmulFinset nmulPow)
variable {G : Type*} {n : ℕ} [Zero G] [NaryMonoidWithZero G n]

/-- An `n`-ary multiplicative subset contains `1`. -/
theorem IsNaryMultiplicative.one_mem {S : Set G} (hS : IsNaryMultiplicative G n S) :
    (1 : G) ∈ S := hS.1

/-- An `n`-ary multiplicative subset is closed under `NaryMul.nmul`. -/
theorem IsNaryMultiplicative.nmul_mem {S : Set G} (hS : IsNaryMultiplicative G n S)
    {v : Fin n → G} (hv : ∀ i, v i ∈ S) : NaryMul.nmul v ∈ S := hS.2 v hv

/-- An `n`-ary multiplicative subset is closed under derived binary multiplication `nmulBin`. -/
theorem IsNaryMultiplicative.nmulBin_mem {S : Set G} (hS : IsNaryMultiplicative G n S)
    {x y : G} (hx : x ∈ S) (hy : y ∈ S) : nmulBin (n := n) x y ∈ S := by
  rw [CommKrasnerMnHyperring.nmulBin_def]
  refine hS.nmul_mem fun j ↦ ?_
  simp only [NaryHyper.pairPad_apply]; split_ifs
  · exact hx
  · exact hy
  · exact hS.one_mem

/-- An `n`-ary multiplicative subset is closed under binary powers `nmulPow`. -/
theorem IsNaryMultiplicative.nmulPow_mem {S : Set G} (hS : IsNaryMultiplicative G n S)
    {x : G} (hx : x ∈ S) (r : ℕ) : nmulPow (n := n) x r ∈ S := by
  induction r with
  | zero => simpa using hS.one_mem
  | succ r ih => rw [CommKrasnerMnHyperring.nmulPow_succ]; exact hS.nmulBin_mem ih hx

private lemma list_foldr_nmulBin_mem {S : Set G} (h1 : (1 : G) ∈ S)
    (hbin : ∀ x ∈ S, ∀ y ∈ S, nmulBin (n := n) x y ∈ S) :
    ∀ l : List G, (∀ a ∈ l, a ∈ S) → l.foldr (nmulBin (n := n)) 1 ∈ S
  | [], _ => h1
  | a :: l, hl => hbin a (hl a (by simp)) _
      (list_foldr_nmulBin_mem h1 hbin l fun b hb ↦ hl b (by simp [hb]))

section CommMultiplicative
variable [CommNarySemigroup G n]

/-- Binary characterization of `IsNaryMultiplicative` via `nmulBin` in a commutative `n`-ary
monoid with zero. -/
theorem isNaryMultiplicative_iff_nmulBin {S : Set G} :
    IsNaryMultiplicative G n S ↔
      (1 : G) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, nmulBin (n := n) x y ∈ S := by
  refine ⟨fun hS ↦ ⟨hS.one_mem, fun _ hx _ hy ↦ hS.nmulBin_mem hx hy⟩, fun ⟨h1, hbin⟩ ↦ ?_⟩
  refine ⟨h1, fun v hv ↦ ?_⟩
  rw [CommKrasnerMnHyperring.nmul_eq_list_foldr]
  refine list_foldr_nmulBin_mem h1 hbin (List.ofFn v) fun a ha ↦ ?_
  rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact hv i

/-- An `n`-ary multiplicative subset is closed under finite `nmulFinset` products. -/
theorem IsNaryMultiplicative.nmulFinset_mem {S : Set G} (hS : IsNaryMultiplicative G n S)
    {ι : Type*} (I : Finset ι) {f : ι → G} (hf : ∀ i ∈ I, f i ∈ S) :
    nmulFinset (n := n) I f ∈ S := by
  classical
  induction I using Finset.induction with
  | empty => simpa using hS.one_mem
  | insert a I ha ih =>
    rw [CommKrasnerMnHyperring.nmulFinset_insert ha]
    exact hS.nmulBin_mem (hf a (Finset.mem_insert_self a I))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end CommMultiplicative
end MultiplicativeAPI

/-! ### Section 2: Localization Equivalence and Type (`NaryLocalization`) -/

namespace NaryLocalization
section Relation
open CommKrasnerMnHyperring (nmulBin)
variable {G : Type*} {n : ℕ}

/-- Localization equivalence relation on `G × S`: `(x, s) ~ (y, u)` iff there exists `t ∈ S`
with `nmulBin t (nmulBin x u) = nmulBin t (nmulBin y s)`. -/
@[expose] def rel [NaryMul G n] [One G] (S : Set G) (p q : G × S) : Prop :=
  ∃ t ∈ S, nmulBin (n := n) t (nmulBin (n := n) p.1 q.2.1) =
    nmulBin (n := n) t (nmulBin (n := n) q.1 p.2.1)

/-- Definitional unfolding of `NaryLocalization.rel`. -/
lemma rel_def [NaryMul G n] [One G] (S : Set G) (p q : G × S) :
    rel (n := n) S p q = (∃ t ∈ S, nmulBin (n := n) t (nmulBin (n := n) p.1 q.2.1) =
      nmulBin (n := n) t (nmulBin (n := n) q.1 p.2.1)) := rfl

/-- Symmetry of `NaryLocalization.rel`. -/
theorem rel_symm [NaryMul G n] [One G] (S : Set G) {p q : G × S} (hpq : rel (n := n) S p q) :
    rel (n := n) S q p := by
  rcases hpq with ⟨t, ht, hteq⟩; exact ⟨t, ht, hteq.symm⟩

section RelationEqv
variable [Zero G] [NaryMonoidWithZero G n]

/-- Reflexivity of `NaryLocalization.rel`. -/
theorem rel_refl (S : Set G) (hS : IsNaryMultiplicative G n S) (p : G × S) :
    rel (n := n) S p p := ⟨1, hS.one_mem, rfl⟩

/-- Transitivity of `NaryLocalization.rel`. -/
theorem rel_trans [CommNarySemigroup G n] (S : Set G) (hS : IsNaryMultiplicative G n S)
    {p q r : G × S} (hpq : rel (n := n) S p q) (hqr : rel (n := n) S q r) :
    rel (n := n) S p r := by
  rcases hpq with ⟨t₁, ht₁, h₁⟩; rcases hqr with ⟨t₂, ht₂, h₂⟩
  let _ : Std.Commutative (nmulBin (n := n) (G := G)) := ⟨CommKrasnerMnHyperring.nmulBin_comm⟩
  let _ : Std.Associative (nmulBin (n := n) (G := G)) := ⟨CommKrasnerMnHyperring.nmulBin_assoc⟩
  refine ⟨nmulBin (n := n) (nmulBin (n := n) t₁ t₂) q.2.1,
    hS.nmulBin_mem (hS.nmulBin_mem ht₁ ht₂) q.2.2, ?_⟩
  calc nmulBin (n := n) (nmulBin (n := n) (nmulBin (n := n) t₁ t₂) q.2.1)
        (nmulBin (n := n) p.1 r.2.1)
      = nmulBin (n := n) (nmulBin (n := n) t₂ r.2.1)
          (nmulBin (n := n) t₁ (nmulBin (n := n) p.1 q.2.1)) := by ac_rfl
    _ = nmulBin (n := n) (nmulBin (n := n) t₁ p.2.1)
          (nmulBin (n := n) t₂ (nmulBin (n := n) q.1 r.2.1)) := by rw [h₁]; ac_rfl
    _ = nmulBin (n := n) (nmulBin (n := n) (nmulBin (n := n) t₁ t₂) q.2.1)
          (nmulBin (n := n) r.1 p.2.1) := by rw [h₂]; ac_rfl

end RelationEqv
end Relation
end NaryLocalization

/-- The `Setoid` on `G × S` induced by `NaryLocalization.rel`. -/
@[expose] def locSetoid {G : Type*} {n : ℕ} [Zero G] [NaryMonoidWithZero G n]
    [CommNarySemigroup G n] (S : Set G) (hS : IsNaryMultiplicative G n S) : Setoid (G × S) where
  r := NaryLocalization.rel (n := n) S
  iseqv :=
    ⟨NaryLocalization.rel_refl S hS, NaryLocalization.rel_symm S, NaryLocalization.rel_trans S hS⟩

/-- The localization `S⁻¹ G` of a commutative Krasner `(m, n)`-hyperring `G` at an `n`-ary
multiplicative subset `S`. -/
@[expose] def NaryLocalization (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n]
    (S : Set G) (hS : IsNaryMultiplicative G n S) :=
  Quotient (locSetoid S hS)

namespace NaryLocalization

section QuotientAPI
open CommKrasnerMnHyperring (nmulBin)
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
  {S : Set G} {hS : IsNaryMultiplicative G n S}

/-- Canonical fraction `mk x s = x / s` in `NaryLocalization G m n S hS`. -/
@[expose] def mk (x : G) (s : S) : NaryLocalization G m n S hS :=
  Quotient.mk (locSetoid S hS) (x, s)

/-- Induction principle for `NaryLocalization` by fractions `mk x s`. -/
@[elab_as_elim] theorem ind {C : NaryLocalization G m n S hS → Prop}
    (h : ∀ (x : G) (s : S), C (mk x s)) (q : NaryLocalization G m n S hS) : C q :=
  Quotient.ind (fun ⟨x, s⟩ ↦ h x s) q

/-- Binary induction principle for `NaryLocalization` by fractions `mk x s`. -/
@[elab_as_elim] theorem ind₂ {C : NaryLocalization G m n S hS → NaryLocalization G m n S hS → Prop}
    (h : ∀ (x₁ : G) (s₁ : S) (x₂ : G) (s₂ : S), C (mk x₁ s₁) (mk x₂ s₂))
    (q₁ q₂ : NaryLocalization G m n S hS) : C q₁ q₂ :=
  Quotient.ind₂ (fun ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ ↦ h x₁ s₁ x₂ s₂) q₁ q₂

/-- Every element of `NaryLocalization G m n S hS` admits a representative fraction `mk x s`. -/
theorem exists_rep (q : NaryLocalization G m n S hS) :
    ∃ (x : G) (s : S), mk (hS := hS) x s = q := q.ind fun x s ↦ ⟨x, s, rfl⟩

/-- Chosen representative `(x, s) : G × S` for a fraction `q : NaryLocalization G m n S hS`. -/
noncomputable def out (q : NaryLocalization G m n S hS) : G × S := Quotient.out q

/-- The fraction formed by `out q` equals `q`. -/
@[simp] theorem mk_out (q : NaryLocalization G m n S hS) :
    mk (hS := hS) (out q).1 (out q).2 = q := Quotient.out_eq q

/-- Equality characterization for fractions `mk x₁ s₁ = mk x₂ s₂` in `NaryLocalization`. -/
theorem mk_eq_mk_iff {x₁ x₂ : G} {s₁ s₂ : S} :
    mk (hS := hS) x₁ s₁ = mk (hS := hS) x₂ s₂ ↔
      ∃ t ∈ S, nmulBin (n := n) t (nmulBin (n := n) x₁ s₂.1) =
        nmulBin (n := n) t (nmulBin (n := n) x₂ s₁.1) := Quotient.eq (r := locSetoid S hS)

/-- Multiplying numerator and denominator by `t ∈ S` preserves the fraction `mk x s`. -/
theorem mk_mul_den_eq (x : G) (s : S) {t : G} (ht : t ∈ S) :
    mk (hS := hS) (nmulBin (n := n) x t) ⟨nmulBin (n := n) s.1 t, hS.nmulBin_mem s.2 ht⟩ =
      mk (hS := hS) x s := by
  rw [mk_eq_mk_iff]; refine ⟨1, hS.one_mem, ?_⟩
  simp only [CommKrasnerMnHyperring.one_nmulBin]
  rw [CommKrasnerMnHyperring.nmulBin_assoc, CommKrasnerMnHyperring.nmulBin_comm t s.1,
    ← CommKrasnerMnHyperring.nmulBin_assoc]

end QuotientAPI

/-! ### Section 3: Commutative Krasner `(m, n)`-Hyperring Structure on `NaryLocalization` -/

section HyperringConstruction
open CommKrasnerMnHyperring (nmulBin nmulFinset nmulPow)
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
  {S : Set G} {hS : IsNaryMultiplicative G n S}

private lemma nmulBin_nmul (u v : Fin n → G) :
    nmulBin (n := n) (NaryMul.nmul u) (NaryMul.nmul v) =
      NaryMul.nmul (fun i ↦ nmulBin (n := n) (u i) (v i)) := by
  rw [← CommKrasnerMnHyperring.nmulFinset_univ_eq_nmul,
    ← CommKrasnerMnHyperring.nmulFinset_univ_eq_nmul,
    ← CommKrasnerMnHyperring.nmulFinset_univ_eq_nmul, CommKrasnerMnHyperring.nmulFinset_nmulBin]

private lemma nmulFinset_const {ι : Type*} (I : Finset ι) (c : G) :
    nmulFinset (n := n) I (fun _ ↦ c) = nmulPow (n := n) c I.card := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    rw [CommKrasnerMnHyperring.nmulFinset_insert ha, ih, Finset.card_insert_of_notMem ha,
      CommKrasnerMnHyperring.nmulPow_succ, CommKrasnerMnHyperring.nmulBin_comm]

private lemma exists_common_den {k : ℕ} (v : Fin k → NaryLocalization G m n S hS) :
    ∃ (u : Fin k → G) (d : S), ∀ i : Fin k, v i = mk (hS := hS) (u i) d := by
  classical
  let x := fun i ↦ (out (v i)).1; let s := fun i ↦ (out (v i)).2
  let P : S := ⟨nmulFinset (n := n) Finset.univ (fun r ↦ (s r).1),
    hS.nmulFinset_mem Finset.univ fun r _ ↦ (s r).2⟩
  refine ⟨fun i ↦ nmulBin (n := n) (x i)
    (nmulFinset (n := n) (Finset.univ.erase i) (fun r ↦ (s r).1)), P, fun i ↦ ?_⟩
  have hPi : P = ⟨nmulBin (n := n) (s i).1
      (nmulFinset (n := n) (Finset.univ.erase i) (fun r ↦ (s r).1)),
      hS.nmulBin_mem (s i).2 (hS.nmulFinset_mem (Finset.univ.erase i) fun r _ ↦ (s r).2)⟩ :=
    Subtype.ext (CommKrasnerMnHyperring.nmulFinset_erase (Finset.mem_univ i) fun r ↦ (s r).1)
  rw [← mk_out (v i), hPi]
  exact (mk_mul_den_eq (x i) (s i)
    (hS.nmulFinset_mem (Finset.univ.erase i) fun r _ ↦ (s r).2)).symm

private noncomputable def rawHaddN (v : Fin m → NaryLocalization G m n S hS) :
    Set (NaryLocalization G m n S hS) :=
  (fun z ↦ mk (hS := hS) z
    ⟨nmulFinset (n := n) Finset.univ (fun k ↦ (out (v k)).2.1),
      hS.nmulFinset_mem Finset.univ fun k _ ↦ (out (v k)).2.2⟩) ''
    NaryHyperAdd.haddN (fun j ↦ nmulBin (n := n) (out (v j)).1
      (nmulFinset (n := n) (Finset.univ.erase j) (fun k ↦ (out (v k)).2.1)))

private noncomputable def rawNmul (v : Fin n → NaryLocalization G m n S hS) :
    NaryLocalization G m n S hS :=
  mk (hS := hS) (NaryMul.nmul fun i ↦ (out (v i)).1)
    ⟨NaryMul.nmul fun i ↦ (out (v i)).2.1, hS.nmul_mem fun i ↦ (out (v i)).2.2⟩

private noncomputable def rawNeg (q : NaryLocalization G m n S hS) :
    NaryLocalization G m n S hS :=
  Quotient.lift (fun p : G × S ↦ mk (hS := hS) (-p.1) p.2) (fun _ _ hpq ↦ by
    rcases hpq with ⟨t, ht, h⟩
    rw [mk_eq_mk_iff]
    exact ⟨t, ht, by simp only [CommKrasnerMnHyperring.neg_nmulBin,
      CommKrasnerMnHyperring.nmulBin_neg, h]⟩) q

private lemma nmul_mk_congr {x₁ x₂ : Fin n → G} {s₁ s₂ : Fin n → S}
    (h : ∀ i : Fin n, rel (n := n) S (x₁ i, s₁ i) (x₂ i, s₂ i)) :
    mk (hS := hS) (NaryMul.nmul x₁)
        ⟨NaryMul.nmul (fun i ↦ (s₁ i).1), hS.nmul_mem fun i ↦ (s₁ i).2⟩ =
      mk (hS := hS) (NaryMul.nmul x₂)
        ⟨NaryMul.nmul (fun i ↦ (s₂ i).1), hS.nmul_mem fun i ↦ (s₂ i).2⟩ := by
  choose t ht hteq using h; rw [mk_eq_mk_iff]
  refine ⟨NaryMul.nmul t, hS.nmul_mem ht, ?_⟩
  rw [nmulBin_nmul, nmulBin_nmul, nmulBin_nmul, nmulBin_nmul]
  exact congrArg NaryMul.nmul (funext hteq)

private lemma image_haddN_scale (u : Fin m → G) (d : S) {t : G} (ht : t ∈ S) :
    (fun z ↦ mk (hS := hS) z ⟨nmulBin (n := n) d.1 t, hS.nmulBin_mem d.2 ht⟩) ''
        NaryHyperAdd.haddN (fun j ↦ nmulBin (n := n) (u j) t) =
      (fun z ↦ mk (hS := hS) z d) '' NaryHyperAdd.haddN u := by
  rw [← CommKrasnerMnHyperring.haddN_nmulBin u t, Set.image_image]
  exact Set.image_congr fun z _ ↦ mk_mul_den_eq z d ht

private lemma haddN_mk_congr {x₁ x₂ : Fin m → G} {s₁ s₂ : Fin m → S}
    (h : ∀ j : Fin m, rel (n := n) S (x₁ j, s₁ j) (x₂ j, s₂ j)) :
    (fun z ↦ mk (hS := hS) z ⟨nmulFinset (n := n) Finset.univ (fun k ↦ (s₁ k).1),
          hS.nmulFinset_mem Finset.univ fun k _ ↦ (s₁ k).2⟩) ''
        NaryHyperAdd.haddN (fun j ↦ nmulBin (n := n) (x₁ j)
          (nmulFinset (n := n) (Finset.univ.erase j) (fun k ↦ (s₁ k).1))) =
      (fun z ↦ mk (hS := hS) z ⟨nmulFinset (n := n) Finset.univ (fun k ↦ (s₂ k).1),
          hS.nmulFinset_mem Finset.univ fun k _ ↦ (s₂ k).2⟩) ''
        NaryHyperAdd.haddN (fun j ↦ nmulBin (n := n) (x₂ j)
          (nmulFinset (n := n) (Finset.univ.erase j) (fun k ↦ (s₂ k).1))) := by
  classical
  choose t ht hteq using h
  let P₁ := nmulFinset (n := n) Finset.univ (fun k ↦ (s₁ k).1)
  let P₂ := nmulFinset (n := n) Finset.univ (fun k ↦ (s₂ k).1)
  let T := nmulFinset (n := n) Finset.univ t
  have hP₁ : P₁ ∈ S := hS.nmulFinset_mem Finset.univ fun k _ ↦ (s₁ k).2
  have hP₂ : P₂ ∈ S := hS.nmulFinset_mem Finset.univ fun k _ ↦ (s₂ k).2
  have hT : T ∈ S := hS.nmulFinset_mem Finset.univ fun k _ ↦ ht k
  let A₁ := nmulBin (n := n) T P₂; let A₂ := nmulBin (n := n) T P₁
  have hA₁ : A₁ ∈ S := hS.nmulBin_mem hT hP₂; have hA₂ : A₂ ∈ S := hS.nmulBin_mem hT hP₁
  rw [← image_haddN_scale (hS := hS) _ ⟨P₁, hP₁⟩ hA₁,
    ← image_haddN_scale (hS := hS) _ ⟨P₂, hP₂⟩ hA₂]
  let _ : Std.Commutative (nmulBin (n := n) (G := G)) := ⟨CommKrasnerMnHyperring.nmulBin_comm⟩
  let _ : Std.Associative (nmulBin (n := n) (G := G)) := ⟨CommKrasnerMnHyperring.nmulBin_assoc⟩
  have hden : (⟨nmulBin (n := n) P₁ A₁, hS.nmulBin_mem hP₁ hA₁⟩ : S) =
      ⟨nmulBin (n := n) P₂ A₂, hS.nmulBin_mem hP₂ hA₂⟩ :=
    Subtype.ext (by dsimp [A₁, A₂]; ac_rfl)
  have hnum : (fun j : Fin m ↦ nmulBin (n := n) (nmulBin (n := n) (x₁ j)
        (nmulFinset (n := n) (Finset.univ.erase j) (fun k ↦ (s₁ k).1))) A₁) =
      fun j : Fin m ↦ nmulBin (n := n) (nmulBin (n := n) (x₂ j)
        (nmulFinset (n := n) (Finset.univ.erase j) (fun k ↦ (s₂ k).1))) A₂ := by
    ext j
    let R₁ := nmulFinset (n := n) (Finset.univ.erase j) (fun k ↦ (s₁ k).1)
    let R₂ := nmulFinset (n := n) (Finset.univ.erase j) (fun k ↦ (s₂ k).1)
    let Tj := nmulFinset (n := n) (Finset.univ.erase j) t
    have hP₁j : P₁ = nmulBin (n := n) (s₁ j).1 R₁ :=
      CommKrasnerMnHyperring.nmulFinset_erase (n := n) (Finset.mem_univ j) (fun k ↦ (s₁ k).1)
    have hP₂j : P₂ = nmulBin (n := n) (s₂ j).1 R₂ :=
      CommKrasnerMnHyperring.nmulFinset_erase (n := n) (Finset.mem_univ j) (fun k ↦ (s₂ k).1)
    have hTj : T = nmulBin (n := n) (t j) Tj :=
      CommKrasnerMnHyperring.nmulFinset_erase (n := n) (Finset.mem_univ j) t
    dsimp only [A₁, A₂]
    calc nmulBin (n := n) (nmulBin (n := n) (x₁ j) R₁) (nmulBin (n := n) T P₂)
        = nmulBin (n := n) (nmulBin (n := n) R₁ (nmulBin (n := n) R₂ Tj))
            (nmulBin (n := n) (t j) (nmulBin (n := n) (x₁ j) (s₂ j).1)) := by
          rw [hP₂j, hTj]; ac_rfl
      _ = nmulBin (n := n) (nmulBin (n := n) R₁ (nmulBin (n := n) R₂ Tj))
            (nmulBin (n := n) (t j) (nmulBin (n := n) (x₂ j) (s₁ j).1)) := by rw [hteq j]
      _ = nmulBin (n := n) (nmulBin (n := n) (x₂ j) R₂) (nmulBin (n := n) T P₁) := by
          rw [hP₁j, hTj]; ac_rfl
  rw [hden, hnum]

private lemma haddN_mk_same_aux (u : Fin m → G) (d : S) :
    (fun z ↦ mk (hS := hS) z ⟨nmulFinset (n := n) Finset.univ (fun _ : Fin m ↦ d.1),
          hS.nmulFinset_mem Finset.univ fun _ _ ↦ d.2⟩) ''
        NaryHyperAdd.haddN (fun j : Fin m ↦ nmulBin (n := n) (u j)
          (nmulFinset (n := n) (Finset.univ.erase j) (fun _ : Fin m ↦ d.1))) =
      (fun z ↦ mk (hS := hS) z d) '' NaryHyperAdd.haddN u := by
  classical
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  let t : G := nmulPow (n := n) d.1 (m - 1)
  have ht : t ∈ S := hS.nmulPow_mem d.2 (m - 1)
  have hP : (⟨nmulFinset (n := n) Finset.univ (fun _ : Fin m ↦ d.1),
      hS.nmulFinset_mem Finset.univ fun _ _ ↦ d.2⟩ : S) =
      ⟨nmulBin (n := n) d.1 t, hS.nmulBin_mem d.2 ht⟩ := by
    apply Subtype.ext; dsimp only
    rw [nmulFinset_const, Finset.card_fin]
    calc nmulPow (n := n) d.1 m
        = nmulPow (n := n) d.1 ((m - 1) + 1) := congrArg (nmulPow (n := n) d.1) (by omega)
      _ = nmulBin (n := n) d.1 t := by
        rw [CommKrasnerMnHyperring.nmulPow_succ, CommKrasnerMnHyperring.nmulBin_comm]
  have hPj : ∀ j : Fin m,
      nmulFinset (n := n) (Finset.univ.erase j) (fun _ : Fin m ↦ d.1) = t := fun j ↦ by
    rw [nmulFinset_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hleft :
      (fun z ↦ mk (hS := hS) z ⟨nmulFinset (n := n) Finset.univ (fun _ : Fin m ↦ d.1),
          hS.nmulFinset_mem Finset.univ fun _ _ ↦ d.2⟩) =
      fun z ↦ mk (hS := hS) z ⟨nmulBin (n := n) d.1 t, hS.nmulBin_mem d.2 ht⟩ :=
    funext fun z ↦ by rw [hP]
  rw [hleft]; simp_rw [hPj]; exact image_haddN_scale u d ht

private lemma rawHaddN_eq_same {v : Fin m → NaryLocalization G m n S hS}
    {u : Fin m → G} {d : S} (hv : ∀ j : Fin m, v j = mk (hS := hS) (u j) d) :
    rawHaddN v = (fun z ↦ mk (hS := hS) z d) '' NaryHyperAdd.haddN u :=
  (haddN_mk_congr fun j ↦ Quotient.exact ((mk_out (v j)).trans (hv j))).trans
    (haddN_mk_same_aux u d)

private lemma rawNmul_eq_mk {v : Fin n → NaryLocalization G m n S hS}
    {x : Fin n → G} {s : Fin n → S} (hv : ∀ i : Fin n, v i = mk (hS := hS) (x i) (s i)) :
    rawNmul v = mk (hS := hS) (NaryMul.nmul x)
        ⟨NaryMul.nmul fun i ↦ (s i).1, hS.nmul_mem fun i ↦ (s i).2⟩ :=
  nmul_mk_congr fun i ↦ Quotient.exact ((mk_out (v i)).trans (hv i))

private lemma rawHaddN_assoc (i j : Fin m)
    (v : Fin (m + (m - 1)) → NaryLocalization G m n S hS) :
    (⋃ y ∈ rawHaddN (NaryHyper.innerSlice m i v),
        rawHaddN (NaryHyper.outerSlice m i y v)) =
      ⋃ y ∈ rawHaddN (NaryHyper.innerSlice m j v),
        rawHaddN (NaryHyper.outerSlice m j y v) := by
  obtain ⟨u, d, hv⟩ := exists_common_den v
  have hside : ∀ p : Fin m,
      (⋃ y ∈ rawHaddN (NaryHyper.innerSlice m p v), rawHaddN (NaryHyper.outerSlice m p y v)) =
        (fun z ↦ mk (hS := hS) z d) ''
          ⋃ x ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m p u),
            NaryHyperAdd.haddN (NaryHyper.outerSlice m p x u) := fun p ↦ by
    have hin : ∀ k, NaryHyper.innerSlice m p v k = mk (hS := hS) (NaryHyper.innerSlice m p u k) d :=
      fun k ↦ hv _
    have hout : ∀ x : G, rawHaddN (NaryHyper.outerSlice m p (mk (hS := hS) x d) v) =
        (fun z ↦ mk (hS := hS) z d) '' NaryHyperAdd.haddN (NaryHyper.outerSlice m p x u) :=
      fun x ↦ rawHaddN_eq_same fun k ↦ by
        simp only [NaryHyper.outerSlice_apply]; split_ifs <;> [exact hv _; rfl; exact hv _]
    rw [rawHaddN_eq_same hin]; ext q; constructor
    · intro hq; rw [Set.mem_iUnion₂] at hq
      rcases hq with ⟨y, ⟨x, hx, rfl⟩, hqy⟩; rw [hout x] at hqy
      rcases hqy with ⟨z, hz, rfl⟩; exact ⟨z, Set.mem_iUnion₂.mpr ⟨x, hx, hz⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩; rw [Set.mem_iUnion₂] at hz
      rcases hz with ⟨x, hx, hz⟩
      refine Set.mem_iUnion₂.mpr ⟨mk (hS := hS) x d, ⟨x, hx, rfl⟩, ?_⟩
      rw [hout x]; exact ⟨z, hz, rfl⟩
  rw [hside i, hside j, CanonicalNaryHypergroup.haddN_assoc i j u]

private lemma rawNmul_assoc (i j : Fin n)
    (v : Fin (n + (n - 1)) → NaryLocalization G m n S hS) :
    rawNmul (NaryHyper.outerSlice n i (rawNmul (NaryHyper.innerSlice n i v)) v) =
      rawNmul (NaryHyper.outerSlice n j (rawNmul (NaryHyper.innerSlice n j v)) v) := by
  let x := fun r ↦ (out (v r)).1; let s := fun r ↦ (out (v r)).2
  have hv : ∀ r, v r = mk (hS := hS) (x r) (s r) := fun r ↦ (mk_out (v r)).symm
  have hside : ∀ p : Fin n,
      rawNmul (NaryHyper.outerSlice n p (rawNmul (NaryHyper.innerSlice n p v)) v) =
        mk (hS := hS)
          (NaryMul.nmul (NaryHyper.outerSlice n p (NaryMul.nmul (NaryHyper.innerSlice n p x)) x))
          ⟨NaryMul.nmul (NaryHyper.outerSlice n p
            (NaryMul.nmul (NaryHyper.innerSlice n p fun r ↦ (s r).1)) fun r ↦ (s r).1),
            hS.nmul_mem fun k ↦ by
              simp only [NaryHyper.outerSlice_apply]
              split_ifs <;> [exact (s _).2; exact hS.nmul_mem fun _ ↦ (s _).2; exact (s _).2]⟩ :=
    fun p ↦ by
      let sIn : S := ⟨NaryMul.nmul (NaryHyper.innerSlice n p fun r ↦ (s r).1),
        hS.nmul_mem fun _ ↦ (s _).2⟩
      have hin : rawNmul (NaryHyper.innerSlice n p v) =
          mk (hS := hS) (NaryMul.nmul (NaryHyper.innerSlice n p x)) sIn :=
        rawNmul_eq_mk fun _ ↦ hv _
      refine (rawNmul_eq_mk (x := NaryHyper.outerSlice n p
          (NaryMul.nmul (NaryHyper.innerSlice n p x)) x)
        (s := NaryHyper.outerSlice n p sIn s) fun k ↦ ?_).trans ?_
      · simp only [NaryHyper.outerSlice_apply]; split_ifs <;> [exact hv _; exact hin; exact hv _]
      · congr 1; apply Subtype.ext; dsimp only; congr 1; ext k
        simp only [NaryHyper.outerSlice_apply]; split_ifs <;> rfl
  rw [hside i, hside j]; congr 1
  · exact NarySemigroup.nmul_assoc i j x
  · exact Subtype.ext (NarySemigroup.nmul_assoc i j fun r ↦ (s r).1)

private lemma rawNmul_haddN (v : Fin n → NaryLocalization G m n S hS)
    (u : Fin m → NaryLocalization G m n S hS) :
    let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) (NaryMonoidWithZero.two_le_n (G := G))⟩
    (fun z ↦ rawNmul (Function.update v i₀ z)) '' rawHaddN u =
      rawHaddN (fun k ↦ rawNmul (Function.update v i₀ (u k))) := by
  intro i₀
  let x := fun i ↦ (out (v i)).1; let s := fun i ↦ (out (v i)).2
  have hv : ∀ i, v i = mk (hS := hS) (x i) (s i) := fun i ↦ (mk_out (v i)).symm
  obtain ⟨y, d, hu⟩ := exists_common_den u
  let D : S := ⟨NaryMul.nmul fun i ↦ (Function.update s i₀ d i).1,
    hS.nmul_mem fun i ↦ (Function.update s i₀ d i).2⟩
  have hmul : ∀ w : G, rawNmul (Function.update v i₀ (mk (hS := hS) w d)) =
      mk (hS := hS) (NaryMul.nmul (Function.update x i₀ w)) D := fun w ↦
    rawNmul_eq_mk fun i ↦ by
      by_cases h : i = i₀ <;> [subst h; skip] <;> simp [Function.update_of_ne, *]
  have hleft :
      (fun z ↦ rawNmul (Function.update v i₀ z)) '' rawHaddN u =
        (fun r ↦ mk (hS := hS) r D) ''
          NaryHyperAdd.haddN (fun j ↦ NaryMul.nmul (Function.update x i₀ (y j))) := by
    rw [rawHaddN_eq_same hu, Set.image_image]; simp_rw [hmul]
    rw [← Set.image_image (fun r ↦ mk (hS := hS) r D)
      (fun w ↦ NaryMul.nmul (Function.update x i₀ w)), CommKrasnerMnHyperring.nmul_haddN x y]
  have hright :
      rawHaddN (fun k ↦ rawNmul (Function.update v i₀ (u k))) =
        (fun r ↦ mk (hS := hS) r D) ''
          NaryHyperAdd.haddN (fun j ↦ NaryMul.nmul (Function.update x i₀ (y j))) :=
    rawHaddN_eq_same fun j ↦ rawNmul_eq_mk fun i ↦ by
      by_cases h : i = i₀ <;> [subst h; skip] <;> simp [Function.update_of_ne, *]
  exact hleft.trans hright.symm

/-- Commutative Krasner `(m, n)`-hyperring structure on `NaryLocalization G m n S hS`. -/
noncomputable instance instCommKrasnerMnHyperring :
    CommKrasnerMnHyperring (NaryLocalization G m n S hS) m n where
  haddN v :=
    (fun z ↦ mk (hS := hS) z
      ⟨nmulFinset (n := n) Finset.univ (fun k ↦ (out (v k)).2.1),
        hS.nmulFinset_mem Finset.univ fun k _ ↦ (out (v k)).2.2⟩) ''
      NaryHyperAdd.haddN (fun j ↦ nmulBin (n := n) (out (v j)).1
        (nmulFinset (n := n) (Finset.univ.erase j) (fun k ↦ (out (v k)).2.1)))
  zero := mk (hS := hS) 0 ⟨1, hS.one_mem⟩
  neg := Quotient.lift (fun p : G × S ↦ mk (hS := hS) (-p.1) p.2) fun _ _ hpq ↦ by
    rcases hpq with ⟨t, ht, hteq⟩; rw [mk_eq_mk_iff]
    exact ⟨t, ht, by simp only [CommKrasnerMnHyperring.neg_nmulBin,
      CommKrasnerMnHyperring.nmulBin_neg, hteq]⟩
  one := mk (hS := hS) 1 ⟨1, hS.one_mem⟩
  nmul v :=
    mk (hS := hS) (NaryMul.nmul fun i ↦ (out (v i)).1)
      ⟨NaryMul.nmul fun i ↦ (out (v i)).2.1, hS.nmul_mem fun i ↦ (out (v i)).2.2⟩
  two_le_m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  haddN_nonempty v := by
    obtain ⟨u, d, hv⟩ := exists_common_den v
    change (rawHaddN v).Nonempty; rw [rawHaddN_eq_same hv]
    exact (CanonicalNaryHypergroup.haddN_nonempty u).image _
  haddN_assoc i j v := by exact rawHaddN_assoc i j v
  haddN_zero a := by
    refine ind (fun x d ↦ ?_) a
    have h0d : mk (hS := hS) 0 ⟨1, hS.one_mem⟩ = mk (hS := hS) 0 d := by
      rw [mk_eq_mk_iff]; exact ⟨1, hS.one_mem, by simp⟩
    have hpad : ∀ j : Fin m,
        NaryHyper.singlePad (n := m) (mk (hS := hS) 0 ⟨1, hS.one_mem⟩) (mk (hS := hS) x d) j =
          mk (hS := hS) (NaryHyper.singlePad (n := m) 0 x j) d := fun j ↦ by
      simp only [NaryHyper.singlePad_apply]; split_ifs <;> [rfl; exact h0d]
    change rawHaddN (NaryHyper.singlePad (n := m) (mk (hS := hS) 0 ⟨1, hS.one_mem⟩)
      (mk (hS := hS) x d)) = {mk (hS := hS) x d}
    rw [rawHaddN_eq_same hpad, CanonicalNaryHypergroup.haddN_zero, Set.image_singleton]
  zero_mem_haddN_neg a := by
    refine ind (fun x d ↦ ?_) a
    have h0d : mk (hS := hS) 0 ⟨1, hS.one_mem⟩ = mk (hS := hS) 0 d := by
      rw [mk_eq_mk_iff]; exact ⟨1, hS.one_mem, by simp⟩
    have hpad : ∀ j : Fin m, NaryHyper.pairPad (n := m) (mk (hS := hS) 0 ⟨1, hS.one_mem⟩)
        (mk (hS := hS) x d) (mk (hS := hS) (-x) d) j =
          mk (hS := hS) (NaryHyper.pairPad (n := m) 0 x (-x) j) d := fun j ↦ by
      simp only [NaryHyper.pairPad_apply]; split_ifs <;> [rfl; rfl; exact h0d]
    change mk (hS := hS) 0 ⟨1, hS.one_mem⟩ ∈ rawHaddN (NaryHyper.pairPad (n := m)
      (mk (hS := hS) 0 ⟨1, hS.one_mem⟩) (mk (hS := hS) x d) (mk (hS := hS) (-x) d))
    rw [rawHaddN_eq_same hpad, h0d]
    exact ⟨0, CanonicalNaryHypergroup.zero_mem_haddN_neg x, rfl⟩
  neg_zero := by
    change mk (hS := hS) (-0) ⟨1, hS.one_mem⟩ = mk (hS := hS) 0 ⟨1, hS.one_mem⟩
    rw [CanonicalNaryHypergroup.neg_zero]
  mem_haddN_rev {v z} hz i := by
    obtain ⟨u, d, hv⟩ := exists_common_den v
    change z ∈ rawHaddN v at hz; rw [rawHaddN_eq_same hv] at hz
    rcases hz with ⟨w, hw, rfl⟩
    have hvec : ∀ j : Fin m, NaryHyper.revVec i (mk (hS := hS) w d) (fun k ↦ rawNeg (v k)) j =
        mk (hS := hS) (NaryHyper.revVec i w (fun k ↦ -u k) j) d := fun j ↦ by
      simp only [NaryHyper.revVec_apply]; split_ifs <;> [rfl; (rw [hv]; rfl); (rw [hv]; rfl)]
    change v i ∈ rawHaddN (NaryHyper.revVec i (mk (hS := hS) w d) (fun k ↦ rawNeg (v k)))
    rw [rawHaddN_eq_same hvec, hv i]
    exact ⟨u i, CanonicalNaryHypergroup.mem_haddN_rev hw i, rfl⟩
  nmul_assoc i j v := by exact rawNmul_assoc i j v
  two_le_n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  nmul_one i a := by
    refine ind (fun x s ↦ ?_) a
    change rawNmul (Function.update (fun _ ↦ mk (hS := hS) 1 ⟨1, hS.one_mem⟩) i
      (mk (hS := hS) x s)) = mk (hS := hS) x s
    refine (rawNmul_eq_mk (x := Function.update (fun _ ↦ (1 : G)) i x)
      (s := Function.update (fun _ ↦ (⟨1, hS.one_mem⟩ : S)) i s) fun j ↦ ?_).trans ?_
    · simp only [Function.update_apply]; split_ifs <;> rfl
    · congr 1
      · exact NaryMonoidWithZero.nmul_one i x
      · apply Subtype.ext; dsimp only
        have hs : (fun j : Fin n ↦ (Function.update (fun _ ↦ (⟨1, hS.one_mem⟩ : S)) i s j).1) =
            Function.update (fun _ ↦ (1 : G)) i s.1 := by
          ext j; simp only [Function.update_apply]; split_ifs <;> rfl
        rw [hs, NaryMonoidWithZero.nmul_one]
  nmul_eq_zero_of_eq_zero {v i} hi := by
    let x : Fin n → G := fun j ↦ (out (v j)).1
    have hvi : mk (hS := hS) (x i) (out (v i)).2 = mk (hS := hS) 0 ⟨1, hS.one_mem⟩ :=
      (mk_out (v i)).trans hi
    rw [mk_eq_mk_iff] at hvi; rcases hvi with ⟨t, ht, htx⟩
    simp only [CommKrasnerMnHyperring.nmulBin_one, CommKrasnerMnHyperring.zero_nmulBin,
      CommKrasnerMnHyperring.nmulBin_zero] at htx
    change mk (hS := hS) (NaryMul.nmul x) _ = mk (hS := hS) 0 ⟨1, hS.one_mem⟩
    rw [mk_eq_mk_iff]; refine ⟨t, ht, ?_⟩
    simp only [CommKrasnerMnHyperring.nmulBin_one, CommKrasnerMnHyperring.zero_nmulBin,
      CommKrasnerMnHyperring.nmulBin_zero]
    rw [NaryHyperideal.nmul_eq_nmulBin_update x i, ← CommKrasnerMnHyperring.nmulBin_assoc, htx,
      CommKrasnerMnHyperring.zero_nmulBin]
  nmul_perm v σ := by
    change rawNmul (v ∘ σ) = rawNmul v
    refine (rawNmul_eq_mk (x := (fun k ↦ (out (v k)).1) ∘ σ)
      (s := (fun k ↦ (out (v k)).2) ∘ σ) fun i ↦ (mk_out _).symm).trans ?_
    congr 1
    · exact CommNarySemigroup.nmul_perm (fun k ↦ (out (v k)).1) σ
    · exact Subtype.ext (CommNarySemigroup.nmul_perm (fun k ↦ (out (v k)).2.1) σ)
  nmul_haddN v u := by exact rawNmul_haddN v u

/-- `m`-ary hyperaddition of fractions in `NaryLocalization` via common denominator. -/
theorem haddN_mk (x : Fin m → G) (s : Fin m → S) :
    NaryHyperAdd.haddN (fun j ↦ mk (hS := hS) (x j) (s j)) =
      (fun z ↦ mk (hS := hS) z ⟨nmulFinset (n := n) Finset.univ (fun k ↦ (s k).1),
          hS.nmulFinset_mem Finset.univ fun k _ ↦ (s k).2⟩) ''
        NaryHyperAdd.haddN (fun j ↦ nmulBin (n := n) (x j)
          (nmulFinset (n := n) (Finset.univ.erase j) (fun k ↦ (s k).1))) :=
  haddN_mk_congr fun j ↦ Quotient.exact (mk_out (mk (hS := hS) (x j) (s j)))

/-- Common-denominator specialization of `m`-ary hyperaddition on `NaryLocalization`:
`haddN (fun j ↦ mk (u j) d) = (fun z ↦ mk z d) '' haddN u`. -/
theorem haddN_mk_same (u : Fin m → G) (d : S) :
    NaryHyperAdd.haddN (fun j ↦ mk (hS := hS) (u j) d) =
      (fun z ↦ mk (hS := hS) z d) '' NaryHyperAdd.haddN u :=
  rawHaddN_eq_same fun _ ↦ rfl

/-- `n`-ary multiplication of fractions in `NaryLocalization`. -/
theorem nmul_mk (x : Fin n → G) (s : Fin n → S) :
    NaryMul.nmul (fun i ↦ mk (hS := hS) (x i) (s i)) = mk (hS := hS) (NaryMul.nmul x)
        ⟨NaryMul.nmul (fun i ↦ (s i).1), hS.nmul_mem fun i ↦ (s i).2⟩ :=
  rawNmul_eq_mk fun _ ↦ rfl

/-- Any fraction with numerator `0` equals `0` in `NaryLocalization`. -/
@[simp] theorem mk_zero (s : S) : mk (hS := hS) 0 s = 0 := by
  change mk (hS := hS) 0 s = mk (hS := hS) 0 ⟨1, hS.one_mem⟩
  rw [mk_eq_mk_iff]; exact ⟨1, hS.one_mem, by simp⟩

/-- The unit fraction `mk 1 ⟨1, hS.one_mem⟩` equals `1` in `NaryLocalization`. -/
@[simp] theorem mk_one : mk (hS := hS) 1 ⟨1, hS.one_mem⟩ = 1 := rfl

/-- Any fraction `mk s.1 s` with matching numerator and denominator equals `1`. -/
@[simp] theorem mk_self (s : S) : mk (hS := hS) s.1 s = 1 := by
  change mk (hS := hS) s.1 s = mk (hS := hS) 1 ⟨1, hS.one_mem⟩
  rw [mk_eq_mk_iff]; exact ⟨1, hS.one_mem, by simp⟩

/-- Negation of a fraction in `NaryLocalization`: `-(mk x s) = mk (-x) s`. -/
@[simp] theorem neg_mk (x : G) (s : S) : -(mk (hS := hS) x s) = mk (-x) s := rfl

/-- Derived binary multiplication of fractions in `NaryLocalization`. -/
@[simp] theorem nmulBin_mk (x y : G) (s t : S) :
    nmulBin (n := n) (mk (hS := hS) x s) (mk (hS := hS) y t) =
      mk (nmulBin (n := n) x y) ⟨nmulBin (n := n) s.1 t.1, hS.nmulBin_mem s.2 t.2⟩ := by
  rw [CommKrasnerMnHyperring.nmulBin_def (mk (hS := hS) x s) (mk (hS := hS) y t),
    CommKrasnerMnHyperring.nmulBin_def x y]
  have hpad : NaryHyper.pairPad (n := n) (1 : NaryLocalization G m n S hS)
        (mk (hS := hS) x s) (mk (hS := hS) y t) =
      fun j ↦ mk (hS := hS) (NaryHyper.pairPad (n := n) 1 x y j)
        (NaryHyper.pairPad (n := n) ⟨1, hS.one_mem⟩ s t j) := by
    ext j; simp only [NaryHyper.pairPad_apply]; split_ifs <;> rfl
  rw [hpad, nmul_mk]; congr 1; apply Subtype.ext; dsimp only
  have hs : (fun j : Fin n ↦ (NaryHyper.pairPad (n := n) ⟨1, hS.one_mem⟩ s t j).1) =
      NaryHyper.pairPad (n := n) 1 s.1 t.1 := by
    ext j; simp only [NaryHyper.pairPad_apply]; split_ifs <;> rfl
  rw [hs, ← CommKrasnerMnHyperring.nmulBin_def s.1 t.1]

/-- Binary-iterated `n`-ary powers of fractions in `NaryLocalization`. -/
@[simp] theorem nmulPow_mk (x : G) (s : S) (r : ℕ) :
    nmulPow (n := n) (mk (hS := hS) x s) r =
      mk (nmulPow (n := n) x r) ⟨nmulPow (n := n) s.1 r, hS.nmulPow_mem s.2 r⟩ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [CommKrasnerMnHyperring.nmulPow_succ, ih, nmulBin_mk]
    simp [CommKrasnerMnHyperring.nmulPow_succ]

/-- Characterization of when a fraction `mk x s` equals `0` in `NaryLocalization`. -/
theorem mk_eq_zero_iff {x : G} {s : S} :
    mk (hS := hS) x s = 0 ↔ ∃ t ∈ S, nmulBin (n := n) t x = 0 := by
  change mk (hS := hS) x s = mk (hS := hS) 0 ⟨1, hS.one_mem⟩ ↔ _
  rw [mk_eq_mk_iff]; simp

end HyperringConstruction

/-! ### Section 4: Canonical Localization Homomorphism, Extended Hyperideals, and Expansion -/

section Homomorphism
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Canonical localization homomorphism `G → S⁻¹ G`, sending `x` to `mk x ⟨1, hS.one_mem⟩`. -/
@[expose] noncomputable def locHom (S : Set G) (hS : IsNaryMultiplicative G n S) :
    KrasnerMnHom G (NaryLocalization G m n S hS) m n where
  toFun x := mk (hS := hS) x ⟨1, hS.one_mem⟩
  map_zero' := mk_zero ⟨1, hS.one_mem⟩
  map_one' := mk_one
  image_haddN' v := (haddN_mk_same v ⟨1, hS.one_mem⟩).symm
  map_nmul' v := by
    change mk (hS := hS) (NaryMul.nmul v) ⟨1, hS.one_mem⟩ =
      NaryMul.nmul (fun i ↦ mk (hS := hS) (v i) ⟨1, hS.one_mem⟩)
    rw [nmul_mk]; congr 1; exact Subtype.ext NaryMonoidWithZero.nmul_const_one.symm

/-- Evaluation of `NaryLocalization.locHom`. -/
@[simp] theorem locHom_apply (S : Set G) (hS : IsNaryMultiplicative G n S) (x : G) :
    locHom (m := m) S hS x = mk (hS := hS) x ⟨1, hS.one_mem⟩ := rfl

end Homomorphism
end NaryLocalization

namespace NaryHyperideal
section Localization
open CommKrasnerMnHyperring (nmulBin nmulFinset)
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Extension `S⁻¹ A` of a hyperideal `A` to `NaryLocalization G m n S hS`. -/
@[expose] noncomputable def loc {S : Set G} (hS : IsNaryMultiplicative G n S)
    (A : NaryHyperideal G m n) : NaryHyperideal (NaryLocalization G m n S hS) m n where
  carrier := {q | ∃ a ∈ A, ∃ s : S, q = NaryLocalization.mk a s}
  zero_mem' := ⟨0, A.zero_mem, ⟨1, hS.one_mem⟩, (NaryLocalization.mk_zero _).symm⟩
  neg_mem' := by rintro _ ⟨a, ha, s, rfl⟩; exact ⟨-a, A.neg_mem ha, s, NaryLocalization.neg_mk a s⟩
  haddN_mem' := by
    intro v hv z hz; choose a ha s hvs using hv
    have hv_eq : v = fun j ↦ NaryLocalization.mk (hS := hS) (a j) (s j) := funext hvs
    rw [hv_eq, NaryLocalization.haddN_mk] at hz; rcases hz with ⟨w, hw, rfl⟩
    exact ⟨w, A.haddN_mem (fun j ↦ NaryHyperideal.nmulBin_mem_left (ha j) _) hw, _, rfl⟩
  nmul_mem' := by
    rintro v ⟨i, a, ha, s, his⟩
    choose x t hvt using fun j : Fin n ↦ NaryLocalization.exists_rep (v j)
    let x' := Function.update x i a; let t' := Function.update t i s
    have hv_eq : v = fun j ↦ NaryLocalization.mk (hS := hS) (x' j) (t' j) := by
      ext j; by_cases hj : j = i
      · subst hj; simp [x', t', his]
      · simp [x', t', Function.update_of_ne hj, hvt j]
    rw [hv_eq, NaryLocalization.nmul_mk]
    refine ⟨NaryMul.nmul x', A.nmul_mem ⟨i, ?_⟩, _, rfl⟩; simp [x', ha]

/-- Membership characterization for `NaryHyperideal.loc`. -/
theorem mem_loc_iff {S : Set G} (hS : IsNaryMultiplicative G n S) {A : NaryHyperideal G m n}
    {q : NaryLocalization G m n S hS} :
    q ∈ A.loc hS ↔ ∃ a ∈ A, ∃ s : S, q = NaryLocalization.mk a s := Iff.rfl

/-- Membership characterization for fractions in `NaryHyperideal.loc`. -/
theorem mem_loc_mk_iff {S : Set G} (hS : IsNaryMultiplicative G n S) {A : NaryHyperideal G m n}
    {x : G} {s : S} :
    NaryLocalization.mk (hS := hS) x s ∈ A.loc hS ↔ ∃ t ∈ S, nmulBin (n := n) t x ∈ A := by
  constructor
  · rintro ⟨a, ha, u, hmk⟩; rw [NaryLocalization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨t, ht, hteq⟩
    refine ⟨nmulBin (n := n) t u.1, hS.nmulBin_mem ht u.2, ?_⟩
    rw [CommKrasnerMnHyperring.nmulBin_assoc, CommKrasnerMnHyperring.nmulBin_comm u.1 x, hteq,
      CommKrasnerMnHyperring.nmulBin_comm a s.1, ← CommKrasnerMnHyperring.nmulBin_assoc]
    exact nmulBin_mem_right _ ha
  · rintro ⟨t, ht, htx⟩
    refine ⟨nmulBin (n := n) t x, htx, ⟨nmulBin (n := n) s.1 t, hS.nmulBin_mem s.2 ht⟩, ?_⟩
    rw [CommKrasnerMnHyperring.nmulBin_comm t x]
    exact (NaryLocalization.mk_mul_den_eq x s ht).symm

/-- Monotonicity of `NaryHyperideal.loc`. -/
theorem loc_mono {S : Set G} (hS : IsNaryMultiplicative G n S) {A B : NaryHyperideal G m n}
    (hAB : A ≤ B) : A.loc hS ≤ B.loc hS := by
  rintro _ ⟨a, ha, s, rfl⟩; exact ⟨a, hAB ha, s, rfl⟩

/-- Properness criterion for extended hyperideals: `A.loc hS ≠ ⊤` iff `A` is disjoint from
`S`. -/
theorem loc_ne_top_iff {S : Set G} (hS : IsNaryMultiplicative G n S) {A : NaryHyperideal G m n} :
    A.loc hS ≠ ⊤ ↔ Disjoint (A : Set G) S := by
  rw [ne_top_iff_one_notMem, ← NaryLocalization.mk_one (hS := hS), mem_loc_mk_iff,
    Set.disjoint_left]
  simp only [CommKrasnerMnHyperring.nmulBin_one, SetLike.mem_coe, not_exists, not_and]
  exact ⟨fun h x hxA hxS ↦ h x hxS hxA, fun h x hxS hxA ↦ h hxA hxS⟩

/-- Every hyperideal `J` of `NaryLocalization G m n S hS` is the extension of its pullback along
`NaryLocalization.locHom S hS`. -/
theorem loc_comap_locHom {S : Set G} (hS : IsNaryMultiplicative G n S)
    (J : NaryHyperideal (NaryLocalization G m n S hS) m n) :
    (J.comap (NaryLocalization.locHom S hS)).loc hS = J := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, ha, s, rfl⟩; rw [mem_comap, NaryLocalization.locHom_apply] at ha
    have hmul : NaryLocalization.mk (hS := hS) a s =
        nmulBin (n := n) (NaryLocalization.mk (hS := hS) a ⟨1, hS.one_mem⟩)
          (NaryLocalization.mk (hS := hS) 1 s) := by
      rw [NaryLocalization.nmulBin_mk, CommKrasnerMnHyperring.nmulBin_one]
      exact congrArg (NaryLocalization.mk a)
        (Subtype.ext (CommKrasnerMnHyperring.one_nmulBin s.1).symm)
    rw [hmul]; exact nmulBin_mem_left ha _
  · intro q hq; obtain ⟨a, s, rfl⟩ := NaryLocalization.exists_rep q
    refine ⟨a, ?_, s, rfl⟩; rw [mem_comap, NaryLocalization.locHom_apply]
    have hmul : NaryLocalization.mk (hS := hS) a ⟨1, hS.one_mem⟩ =
        nmulBin (n := n) (NaryLocalization.mk (hS := hS) a s)
          (NaryLocalization.mk (hS := hS) s.1 ⟨1, hS.one_mem⟩) := by
      rw [NaryLocalization.nmulBin_mk]
      have hs : (⟨nmulBin (n := n) s.1 1, hS.nmulBin_mem s.2 hS.one_mem⟩ : S) =
          ⟨nmulBin (n := n) 1 s.1, hS.nmulBin_mem hS.one_mem s.2⟩ := Subtype.ext (by simp)
      rw [hs]; exact (NaryLocalization.mk_mul_den_eq a ⟨1, hS.one_mem⟩ s.2).symm
    rw [hmul]; exact nmulBin_mem_left hq _

/-- Extending `⊥` yields `⊥` in `NaryLocalization`. -/
@[simp] theorem loc_bot {S : Set G} (hS : IsNaryMultiplicative G n S) :
    (⊥ : NaryHyperideal G m n).loc hS = ⊥ := by
  ext q
  simp only [mem_loc_iff, mem_bot]
  constructor
  · rintro ⟨a, rfl, s, rfl⟩
    exact NaryLocalization.mk_zero s
  · rintro rfl
    exact ⟨0, rfl, ⟨1, hS.one_mem⟩, (NaryLocalization.mk_zero _).symm⟩

/-- Extending `⊤` yields `⊤` in `NaryLocalization`. -/
@[simp] theorem loc_top {S : Set G} (hS : IsNaryMultiplicative G n S) :
    (⊤ : NaryHyperideal G m n).loc hS = ⊤ :=
  eq_top_iff_one_mem.mpr ⟨1, mem_top 1, ⟨1, hS.one_mem⟩, rfl⟩

/-- Hyperideal extension distributes over binary meets: `(A ⊓ B).loc hS = A.loc hS ⊓ B.loc hS`. -/
theorem loc_inf {S : Set G} (hS : IsNaryMultiplicative G n S) (A B : NaryHyperideal G m n) :
    (A ⊓ B).loc hS = A.loc hS ⊓ B.loc hS := by
  refine le_antisymm (le_inf (loc_mono hS inf_le_left) (loc_mono hS inf_le_right)) ?_
  intro q hq
  obtain ⟨x, s, rfl⟩ := NaryLocalization.exists_rep q
  rw [mem_inf, mem_loc_mk_iff, mem_loc_mk_iff] at hq
  rcases hq with ⟨⟨t₁, ht₁, hx₁⟩, ⟨t₂, ht₂, hx₂⟩⟩
  rw [mem_loc_mk_iff]
  refine ⟨nmulBin (n := n) t₁ t₂, hS.nmulBin_mem ht₁ ht₂, mem_inf.mpr ⟨?_, ?_⟩⟩
  · rw [CommKrasnerMnHyperring.nmulBin_comm t₁ t₂, CommKrasnerMnHyperring.nmulBin_assoc]
    exact nmulBin_mem_right t₂ hx₁
  · rw [CommKrasnerMnHyperring.nmulBin_assoc]
    exact nmulBin_mem_right t₁ hx₂

/-- Every hyperideal `A` is contained in the contraction of its extension `A.loc hS`. -/
theorem le_comap_locHom_loc {S : Set G} (hS : IsNaryMultiplicative G n S)
    (A : NaryHyperideal G m n) :
    A ≤ (A.loc hS).comap (NaryLocalization.locHom S hS) :=
  fun x hx ↦ ⟨x, hx, ⟨1, hS.one_mem⟩, rfl⟩

private lemma nmulPow_nmulBin (x y : G) (r : ℕ) :
    CommKrasnerMnHyperring.nmulPow (n := n) (nmulBin (n := n) x y) r =
      nmulBin (n := n) (CommKrasnerMnHyperring.nmulPow (n := n) x r)
        (CommKrasnerMnHyperring.nmulPow (n := n) y r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [CommKrasnerMnHyperring.nmulPow_succ, ih, CommKrasnerMnHyperring.nmulBin_assoc]
    congr 1
    rw [← CommKrasnerMnHyperring.nmulBin_assoc (CommKrasnerMnHyperring.nmulPow (n := n) y r) x y,
      CommKrasnerMnHyperring.nmulBin_comm (CommKrasnerMnHyperring.nmulPow (n := n) y r) x,
      CommKrasnerMnHyperring.nmulBin_assoc]

/-- Localization commutes with taking radicals: `(A.loc hS).radical = A.radical.loc hS`. -/
theorem radical_loc {S : Set G} (hS : IsNaryMultiplicative G n S) (A : NaryHyperideal G m n) :
    (A.loc hS).radical = A.radical.loc hS := by
  ext q
  obtain ⟨x, s, rfl⟩ := NaryLocalization.exists_rep q
  rw [mem_loc_mk_iff]
  constructor
  · intro hq
    rw [mem_radical_iff_exists_nmulPow_pos] at hq
    rcases hq with ⟨r, hr, hpow⟩
    rcases Nat.exists_eq_add_of_le' hr with ⟨k, rfl⟩
    rw [NaryLocalization.nmulPow_mk, mem_loc_mk_iff] at hpow
    rcases hpow with ⟨t, ht, htx⟩
    refine ⟨t, ht, mem_radical_iff_exists_nmulPow.mpr ⟨k + 1, ?_⟩⟩
    rw [nmulPow_nmulBin, CommKrasnerMnHyperring.nmulPow_succ, CommKrasnerMnHyperring.nmulBin_assoc]
    exact nmulBin_mem_right _ htx
  · rintro ⟨t, ht, hx⟩
    rw [mem_radical_iff_exists_nmulPow] at hx
    rcases hx with ⟨r, hr⟩
    rw [nmulPow_nmulBin] at hr
    refine mem_radical_iff_exists_nmulPow.mpr ⟨r, ?_⟩
    rw [NaryLocalization.nmulPow_mk, mem_loc_mk_iff]
    exact ⟨CommKrasnerMnHyperring.nmulPow (n := n) t r, hS.nmulPow_mem ht r, hr⟩

end Localization
end NaryHyperideal

namespace HyperidealExpansion
section Localization
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Localization `δ.loc S hS` of a hyperideal expansion `δ` on `G` to `NaryLocalization G m n S hS`,
defined by `J ↦ (δ (J.comap (NaryLocalization.locHom S hS))).loc hS`. -/
@[expose] noncomputable def loc (δ : HyperidealExpansion G m n) (S : Set G)
    (hS : IsNaryMultiplicative G n S) :
    HyperidealExpansion (NaryLocalization G m n S hS) m n where
  toFun J := (δ (J.comap (NaryLocalization.locHom S hS))).loc hS
  le_apply' J := (NaryHyperideal.loc_comap_locHom hS J).symm.trans_le
    (NaryHyperideal.loc_mono hS (δ.le_apply _))
  mono' hJ := NaryHyperideal.loc_mono hS (δ.mono (NaryHyperideal.comap_mono _ hJ))

/-- Evaluation of `HyperidealExpansion.loc`. -/
@[simp] theorem loc_apply (δ : HyperidealExpansion G m n) (S : Set G)
    (hS : IsNaryMultiplicative G n S) (J : NaryHyperideal (NaryLocalization G m n S hS) m n) :
    δ.loc S hS J = (δ (J.comap (NaryLocalization.locHom S hS))).loc hS := rfl

/-- Extending `δ ⊥` is contained in evaluating the localized expansion `δ.loc S hS` at `⊥`. -/
theorem loc_bot_le (δ : HyperidealExpansion G m n) (S : Set G)
    (hS : IsNaryMultiplicative G n S) : (δ ⊥).loc hS ≤ (δ.loc S hS) ⊥ := by
  rw [loc_apply]; exact NaryHyperideal.loc_mono hS (δ.mono (NaryHyperideal.bot_le _))

/-- Extending `δ A` is contained in evaluating the localized expansion `δ.loc S hS` at `A.loc hS`.
-/
theorem loc_loc_le (δ : HyperidealExpansion G m n) (S : Set G)
    (hS : IsNaryMultiplicative G n S) (A : NaryHyperideal G m n) :
    (δ A).loc hS ≤ (δ.loc S hS) (A.loc hS) := by
  rw [loc_apply]
  exact NaryHyperideal.loc_mono hS (δ.mono (NaryHyperideal.le_comap_locHom_loc hS A))

/-- When `A` is saturated with respect to `S` (`(A.loc hS).comap (locHom S hS) = A`),
`(δ.loc S hS) (A.loc hS) = (δ A).loc hS`. -/
theorem loc_apply_loc_of_comap_eq (δ : HyperidealExpansion G m n) (S : Set G)
    (hS : IsNaryMultiplicative G n S) {A : NaryHyperideal G m n}
    (h : (A.loc hS).comap (NaryLocalization.locHom S hS) = A) :
    (δ.loc S hS) (A.loc hS) = (δ A).loc hS := by
  rw [loc_apply, h]

/-- Localization preserves the identity expansion `HyperidealExpansion.id`. -/
@[simp] theorem loc_id (S : Set G) (hS : IsNaryMultiplicative G n S) :
    (HyperidealExpansion.id G m n).loc S hS =
      HyperidealExpansion.id (NaryLocalization G m n S hS) m n :=
  DFunLike.ext _ _ fun J ↦ by
    rw [loc_apply, id_apply, id_apply, NaryHyperideal.loc_comap_locHom]

/-- Localization commutes with the radical expansion `HyperidealExpansion.rad`. -/
@[simp] theorem loc_rad (S : Set G) (hS : IsNaryMultiplicative G n S) :
    (HyperidealExpansion.rad G m n).loc S hS =
      HyperidealExpansion.rad (NaryLocalization G m n S hS) m n :=
  DFunLike.ext _ _ fun J ↦ by
    rw [loc_apply, rad_apply, rad_apply, ← NaryHyperideal.radical_loc,
      NaryHyperideal.loc_comap_locHom]

/-- Localization preserves the top expansion `HyperidealExpansion.top`. -/
@[simp] theorem loc_top (S : Set G) (hS : IsNaryMultiplicative G n S) :
    (HyperidealExpansion.top G m n).loc S hS =
      HyperidealExpansion.top (NaryLocalization G m n S hS) m n :=
  DFunLike.ext _ _ fun _ ↦ by
    rw [loc_apply, top_apply, top_apply, NaryHyperideal.loc_top]

/-- Localization of hyperideal expansions is monotone. -/
theorem loc_mono {δ γ : HyperidealExpansion G m n} (h : δ ≤ γ) (S : Set G)
    (hS : IsNaryMultiplicative G n S) : δ.loc S hS ≤ γ.loc S hS := fun J ↦ by
  rw [loc_apply, loc_apply]
  exact NaryHyperideal.loc_mono hS (h (J.comap (NaryLocalization.locHom S hS)))

/-- Localization preserves intersection-preserving hyperideal expansions. -/
theorem IsIntersectionPreserving.loc {δ : HyperidealExpansion G m n}
    (hδ : δ.IsIntersectionPreserving) (S : Set G) (hS : IsNaryMultiplicative G n S) :
    (δ.loc S hS).IsIntersectionPreserving := fun J₁ J₂ ↦ by
  rw [loc_apply, NaryHyperideal.comap_inf, hδ, NaryHyperideal.loc_inf, ← loc_apply, ← loc_apply]

end Localization
end HyperidealExpansion

/-! ### Section 5: Nontrivial and Multivalued Localization Witnesses -/

section Witnesses

private lemma two_pow_mod_three_ne_zero : ∀ k : ℕ, ((2 : ℤ) ^ k) % 3 ≠ 0
  | 0 => by omega
  | k + 1 => by have ih := two_pow_mod_three_ne_zero k; rw [pow_succ]; omega

/-- Nontrivial localization witness on `DiscreteHyper ℤ` at `S = {2^k | k ∈ ℕ}`: the localization
is nontrivial, `(⊥).loc hS ≠ ⊤`, and `spanSingleton ⟨3⟩` remains proper after localization. -/
theorem exists_nontrivial_naryLocalization (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (S : Set G)
      (hS : IsNaryMultiplicative G n S) (A : NaryHyperideal G m n),
      Nontrivial (NaryLocalization G m n S hS) ∧
        (⊥ : NaryHyperideal G m n).loc hS ≠ ⊤ ∧ A ≠ ⊥ ∧ A.loc hS ≠ ⊤ := by
  let S : Set (DiscreteHyper ℤ) := {x | ∃ k : ℕ, x.val = (2 : ℤ) ^ k}
  have hS : IsNaryMultiplicative (DiscreteHyper ℤ) n S := by
    rw [isNaryMultiplicative_iff_nmulBin]
    refine ⟨⟨0, rfl⟩, fun x ⟨a, ha⟩ y ⟨b, hb⟩ ↦ ⟨a + b, ?_⟩⟩
    rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul, ha, hb, pow_add]
  let A : NaryHyperideal (DiscreteHyper ℤ) m n :=
    NaryHyperideal.spanSingleton (m := m) (n := n) (⟨3⟩ : DiscreteHyper ℤ)
  have hA_top : A.loc hS ≠ ⊤ := by
    rw [NaryHyperideal.loc_ne_top_iff, Set.disjoint_left]
    rintro z hzA ⟨k, hk⟩; rw [SetLike.mem_coe, NaryHyperideal.mem_spanSingleton] at hzA
    rcases hzA with ⟨r, hr⟩; have hv := congrArg DiscreteHyper.val hr
    rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul] at hv
    have hmul : r.val * 3 = (2 : ℤ) ^ k := hv.trans hk
    exact two_pow_mod_three_ne_zero k (by omega)
  have hbot_top : (⊥ : NaryHyperideal (DiscreteHyper ℤ) m n).loc hS ≠ ⊤ := fun htop ↦
    hA_top (top_unique (htop ▸ NaryHyperideal.loc_mono hS (NaryHyperideal.bot_le A)))
  have h01 : (0 : NaryLocalization (DiscreteHyper ℤ) m n S hS) ≠ 1 := fun h ↦
    hbot_top (NaryHyperideal.eq_top_iff_one_mem.mpr (h ▸ NaryHyperideal.zero_mem _))
  have hAne : A ≠ ⊥ := fun hbot ↦ by
    have h3 : (⟨3⟩ : DiscreteHyper ℤ) ∈ (⊥ : NaryHyperideal (DiscreteHyper ℤ) m n) :=
      hbot ▸ NaryHyperideal.mem_spanSingleton_self _
    rw [NaryHyperideal.mem_bot] at h3; cases congrArg DiscreteHyper.val h3
  exact ⟨DiscreteHyper ℤ, inferInstance, S, hS, A, ⟨0, 1, h01⟩, hbot_top, hAne, hA_top⟩

/-- Multivalued localization witness on `IccUnit 1` at `S = {x | x ≠ 0}`: the localized
hyperring is nontrivial, `(⊥).loc hS ≠ ⊤`, and `m`-ary hyperaddition of `1` is nontrivial. -/
theorem exists_multivalued_naryLocalization (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (S : Set G)
      (hS : IsNaryMultiplicative G n S),
      Nontrivial (NaryLocalization G m n S hS) ∧
        (⊥ : NaryHyperideal G m n).loc hS ≠ ⊤ ∧
        (NaryHyperAdd.haddN (fun _ : Fin m ↦ (1 : NaryLocalization G m n S hS))).Nontrivial := by
  let _ : CommKrasnerMnHyperring (IccUnit 1) m n := IccUnit.instCommKrasnerMnHyperring
  let S : Set (IccUnit 1) := {x | x ≠ 0}
  have hS : IsNaryMultiplicative (IccUnit 1) n S := by
    rw [isNaryMultiplicative_iff_nmulBin]
    refine ⟨IccUnit.zero_ne_one.symm, fun x hx y hy hxy ↦ ?_⟩
    rw [IccUnit.nmulBin_eq] at hxy
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hxy with rfl | rfl <;> [exact hx rfl; exact hy rfl]
  have hbot_top : (⊥ : NaryHyperideal (IccUnit 1) m n).loc hS ≠ ⊤ := by
    rw [NaryHyperideal.loc_ne_top_iff, Set.disjoint_left]
    intro x hx hxS; rw [SetLike.mem_coe, NaryHyperideal.mem_bot] at hx; exact hxS hx
  have h01 : (0 : NaryLocalization (IccUnit 1) m n S hS) ≠ 1 := fun h ↦
    hbot_top (NaryHyperideal.eq_top_iff_one_mem.mpr (h ▸ NaryHyperideal.zero_mem _))
  have h1_mem : ∀ z : IccUnit 1, NaryLocalization.mk (hS := hS) z ⟨1, hS.one_mem⟩ ∈
      NaryHyperAdd.haddN (fun _ : Fin m ↦ (1 : NaryLocalization (IccUnit 1) m n S hS)) := by
    intro z
    have hfun : (fun _ : Fin m ↦ (1 : NaryLocalization (IccUnit 1) m n S hS)) =
        fun _ ↦ NaryLocalization.mk (hS := hS) 1 ⟨1, hS.one_mem⟩ :=
      funext fun _ ↦ NaryLocalization.mk_one.symm
    rw [hfun, NaryLocalization.haddN_mk_same]; refine ⟨z, ?_, rfl⟩
    rw [IccUnit.haddN_const_one]; exact Set.mem_univ z
  refine ⟨IccUnit 1, inferInstance, S, hS, ⟨0, 1, h01⟩, hbot_top, 0,
    by rw [← NaryLocalization.mk_zero ⟨1, hS.one_mem⟩]; exact h1_mem 0,
    1, by rw [← NaryLocalization.mk_one]; exact h1_mem 1, h01⟩

/-- Nontrivial genuinely multivalued localized radical-expansion witness for all `m, n ≥ 2`: in the
binary-lifted sign hyperring `NatSignHyper` localized at `S = {x | ¬ (2 ∣ x.val)}`, the extended
hyperideal `A.loc hS` for `A = {x | 4 ∣ x.val}` satisfies `(rad G m n).loc S hS (A.loc hS) ≠
A.loc hS` and `(rad G m n).loc S hS (A.loc hS) ≠ ⊤`, while `haddN (pairPad 0 1 1) = {⟨2⟩, 0}` is
nontrivial. -/
theorem exists_multivalued_loc_rad_nontrivial (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (S : Set G)
      (hS : IsNaryMultiplicative G n S) (A : NaryHyperideal G m n),
      (∃ v : Fin m → G, (NaryHyperAdd.haddN v).Nontrivial) ∧
        (HyperidealExpansion.rad G m n).loc S hS (A.loc hS) ≠ A.loc hS ∧
        (HyperidealExpansion.rad G m n).loc S hS (A.loc hS) ≠ ⊤ := by
  let instMn : CommKrasnerMnHyperring NatSignHyper m n :=
    CommKrasnerHyperring.toCommKrasnerMnHyperring NatSignHyper m n
  let _ := instMn
  let _ : NaryMonoidWithZero NatSignHyper n := instMn.toNaryMonoidWithZero
  let _ : CommNarySemigroup NatSignHyper n := instMn.toCommNarySemigroup
  let S : Set NatSignHyper := {x : NatSignHyper | ¬ (2 ∣ x.val)}
  have hS : IsNaryMultiplicative NatSignHyper n S := by
    rw [isNaryMultiplicative_iff_nmulBin]
    refine ⟨by change ¬ (2 ∣ (1 : NatSignHyper).val); rw [NatSignHyper.val_one]; decide, ?_⟩
    rintro ⟨u⟩ hu ⟨v⟩ hv hmul
    change ¬ (2 ∣ u) at hu
    change ¬ (2 ∣ v) at hv
    change 2 ∣ (CommKrasnerMnHyperring.nmulBin (n := n) (⟨u⟩ : NatSignHyper) ⟨v⟩).val at hmul
    rw [CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq, NatSignHyper.val_mul] at hmul
    have hmulm : (u * v) % 2 = 0 := Nat.mod_eq_zero_of_dvd hmul
    have hu1 : u % 2 = 1 := by omega
    have hv1 : v % 2 = 1 := by omega
    rw [Nat.mul_mod, hu1, hv1] at hmulm
    cases hmulm
  let A : NaryHyperideal NatSignHyper m n :=
    NaryHyperideal.ofBinary {x : NatSignHyper | 4 ∣ x.val}
      (by change 4 ∣ (0 : NatSignHyper).val; simp)
      (fun {x} hx ↦ by simpa using hx)
      (fun {x y} hx hy z hz ↦ by
        change z ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x y) at hz
        rw [CommKrasnerHyperring.toCommKrasnerMnHyperring_haddN_pairPad_eq] at hz
        rcases x with ⟨u⟩; rcases y with ⟨v⟩
        rw [NatSignHyper.hadd_mk, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        change 4 ∣ z.val
        rcases hz with rfl | rfl
        · exact Nat.dvd_add hx hy
        · change 4 ∣ Nat.dist u v
          rw [Nat.dist]
          exact Nat.dvd_add (Nat.dvd_sub hx hy) (Nat.dvd_sub hy hx))
      (fun r {x} hx ↦ by
        change 4 ∣ (CommKrasnerMnHyperring.nmulBin (n := n) r x).val
        rw [CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq, NatSignHyper.val_mul]
        exact dvd_mul_of_dvd_right hx r.val)
  have hmemA : ∀ x : NatSignHyper, x ∈ A ↔ 4 ∣ x.val := fun _ ↦ Iff.rfl
  have hpow : ∀ (v : ℕ) (r : ℕ),
      CommKrasnerMnHyperring.nmulPow (n := n) (⟨v⟩ : NatSignHyper) r = ⟨v ^ r⟩ := by
    intro v r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [CommKrasnerMnHyperring.nmulPow_succ, ih,
        CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq, ← NatSignHyper.mk_mul,
        pow_succ]
  refine ⟨NatSignHyper, instMn, S, hS, A,
    ⟨NaryHyper.pairPad (n := m) 0 1 1, by
      rw [CommKrasnerHyperring.toCommKrasnerMnHyperring_haddN_pairPad_eq]
      exact NatSignHyper.nontrivial_hadd_one_one⟩, ?_, ?_⟩
  · intro heq
    let q : NaryLocalization NatSignHyper m n S hS :=
      NaryLocalization.mk (hS := hS) (⟨2⟩ : NatSignHyper) ⟨1, hS.one_mem⟩
    have hq_rad : q ∈ (HyperidealExpansion.rad NatSignHyper m n).loc S hS (A.loc hS) := by
      rw [HyperidealExpansion.loc_rad, HyperidealExpansion.rad_apply, NaryHyperideal.radical_loc,
        NaryHyperideal.mem_loc_mk_iff]
      refine ⟨1, hS.one_mem, NaryHyperideal.mem_radical_iff_exists_nmulPow.mpr ⟨2, ?_⟩⟩
      rw [CommKrasnerMnHyperring.one_nmulBin, hpow 2 2, hmemA]
      decide
    rw [heq, NaryHyperideal.mem_loc_mk_iff] at hq_rad
    rcases hq_rad with ⟨⟨u⟩, huS, hu2⟩
    change ¬ (2 ∣ u) at huS
    rw [hmemA, CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq,
      NatSignHyper.val_mul] at hu2
    change 4 ∣ u * 2 at hu2
    exact huS (by omega)
  · rw [HyperidealExpansion.loc_rad, HyperidealExpansion.rad_apply, ne_eq,
      NaryHyperideal.radical_eq_top, ← ne_eq, NaryHyperideal.loc_ne_top_iff, Set.disjoint_left]
    rintro ⟨u⟩ huA huS
    rw [SetLike.mem_coe, hmemA] at huA
    change 4 ∣ u at huA
    change ¬ (2 ∣ u) at huS
    exact huS (by omega)

end Witnesses
end NaryHyper

end
