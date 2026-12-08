module

public import PaperLib.Algebra.NaryHyperstructure.Expansion
public import PaperLib.Algebra.NaryHyperstructure.RadicalPrimary

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import PaperLib.Algebra.NaryHyperstructure.Examples
import Mathlib.Tactic.NormNum

/-!
# Quotient Krasner `(m, n)`-Hyperrings, Correspondence, and Quotient Expansions

This module develops the quotient theory for commutative Krasner `(m, n)`-hyperrings by
hyperideals `A : NaryHyperideal G m n` under standard Lean axioms:

1. **Hyperideal congruence and quotient carrier (`HyperQuotient.rel`, `HyperQuotient.quotSetoid`,
   `HyperQuotient`, `HyperQuotient.mk`)**: equivalence via reversibility and associativity,
   coset characterization `∃ a ∈ A, x ∈ haddN (pairPad 0 y a)`, induction principles, and
   `mk A x = 0 ↔ x ∈ A`.
2. **Quotient Krasner `(m, n)`-hyperring structure**: `CommKrasnerMnHyperring` on
   `HyperQuotient A` with `mk` evaluation laws on `0`, `1`, `-`, `haddN`, `nmul`, `nmulBin`,
   `nmulPow`, and `iterNmul`.
3. **Quotient homomorphism and correspondence (`HyperQuotient.mkHom`,
   `HyperQuotient.idealOrderIso`)**: surjective `mkHom A` with kernel `A`, lattice isomorphism
   `{B // A ≤ B} ≃o NaryHyperideal (HyperQuotient A) m n` preserving primality and maximality,
   contraction-extension cancellation, and domain characterization.
4. **Quotient hyperideal expansion (`HyperidealExpansion.quotient`)**: induced expansion
   `C ↦ (δ (C.comap (mkHom A))).map (mkHom A)` with automatic compatibility
   `isCompatHom_quotient`, uniqueness among compatible expansions, preservation of `id`, `top`,
   `rad`, composition, monotonicity, and intersection preservation.
5. **Nontrivial and multivalued quotient witnesses**: `exists_nontrivial_hyperQuotient`
   (`DiscreteHyper ℤ` mod `6ℤ`), `exists_multivalued_hyperQuotient` (`IccUnit 1` mod `[0, 1/2]`),
   and `exists_multivalued_quotient_rad_nontrivial` (`NatSignHyper` mod `4ℕ`).

## Main definitions
- `NaryHyper.HyperQuotient.rel`, `NaryHyper.HyperQuotient.quotSetoid`,
  `NaryHyper.HyperQuotient`, `NaryHyper.HyperQuotient.mk`: hyperideal congruence and quotient
  carrier `G / A`.
- `NaryHyper.HyperQuotient.instCommKrasnerMnHyperring`: quotient `CommKrasnerMnHyperring`
  structure on `HyperQuotient A`.
- `NaryHyper.HyperQuotient.mkHom`, `NaryHyper.HyperQuotient.idealOrderIso`: canonical quotient
  homomorphism and lattice correspondence isomorphism.
- `NaryHyper.HyperidealExpansion.quotient`: quotient hyperideal expansion `δ.quotient A`.

## Main results
- `NaryHyper.HyperQuotient.rel_def`, `NaryHyper.HyperQuotient.rel_refl`,
  `NaryHyper.HyperQuotient.rel_symm`, `NaryHyper.HyperQuotient.rel_trans`,
  `NaryHyper.HyperQuotient.rel_iff_exists_mem_haddN`, `NaryHyper.HyperQuotient.ind`,
  `NaryHyper.HyperQuotient.ind₂`, `NaryHyper.HyperQuotient.mk_surjective`,
  `NaryHyper.HyperQuotient.mk_eq_mk_iff`, `NaryHyper.HyperQuotient.mk_zero`,
  `NaryHyper.HyperQuotient.mk_eq_zero_iff`, `NaryHyper.HyperQuotient.mk_one`,
  `NaryHyper.HyperQuotient.neg_mk`, `NaryHyper.HyperQuotient.haddN_mk`,
  `NaryHyper.HyperQuotient.mem_haddN_mk_iff`, `NaryHyper.HyperQuotient.mk_mem_haddN_mk_iff`,
  `NaryHyper.HyperQuotient.nmul_mk`, `NaryHyper.HyperQuotient.nmulBin_mk`,
  `NaryHyper.HyperQuotient.nmulPow_mk`, `NaryHyper.HyperQuotient.iterNmul_mk`
- `NaryHyper.HyperQuotient.mkHom_apply`, `NaryHyper.HyperQuotient.mkHom_surjective`,
  `NaryHyper.HyperQuotient.ker_mkHom`, `NaryHyper.HyperQuotient.map_mkHom_self`,
  `NaryHyper.HyperQuotient.idealOrderIso_apply`,
  `NaryHyper.HyperQuotient.idealOrderIso_symm_apply`,
  `NaryHyper.HyperQuotient.mem_idealOrderIso`,
  `NaryHyper.HyperQuotient.mem_idealOrderIso_symm`, `NaryHyper.HyperQuotient.idealOrderIso_bot`,
  `NaryHyper.HyperQuotient.idealOrderIso_top`,
  `NaryHyper.HyperQuotient.idealOrderIso_symm_bot`,
  `NaryHyper.HyperQuotient.idealOrderIso_symm_top`,
  `NaryHyper.NaryHyperideal.comap_mkHom_map_eq`,
  `NaryHyper.NaryHyperideal.map_mkHom_ne_top_iff`,
  `NaryHyper.HyperQuotient.idealOrderIso_isPrime_iff`,
  `NaryHyper.HyperQuotient.idealOrderIso_isMaximal_iff`,
  `NaryHyper.HyperQuotient.isNaryHyperdomain_iff_isPrime`
- `NaryHyper.HyperidealExpansion.quotient_apply`, `NaryHyper.HyperidealExpansion.quotient_bot`,
  `NaryHyper.HyperidealExpansion.quotient_map_eq`,
  `NaryHyper.HyperidealExpansion.isCompatHom_quotient`,
  `NaryHyper.HyperidealExpansion.isCompatHom_mkHom_iff_eq_quotient`,
  `NaryHyper.HyperidealExpansion.quotient_id`, `NaryHyper.HyperidealExpansion.quotient_top`,
  `NaryHyper.HyperidealExpansion.quotient_comp`, `NaryHyper.HyperidealExpansion.quotient_rad`,
  `NaryHyper.HyperidealExpansion.quotient_mono`,
  `NaryHyper.HyperidealExpansion.IsIntersectionPreserving.quotient`
- `NaryHyper.exists_nontrivial_hyperQuotient`, `NaryHyper.exists_multivalued_hyperQuotient`,
  `NaryHyper.exists_multivalued_quotient_rad_nontrivial`

## References

- S. Mirvakili and B. Davvaz, *Relations on Krasner $(m, n)$-hyperrings*, European J. Combin.
  **31** (2010), no. 3, 790–802, `doi:10.1016/j.ejc.2009.07.006`.
- S. Mirvakili and B. Davvaz, *Applications of the $\alpha^*$-relation to Krasner hyperrings*,
  J. Algebra **362** (2012), 145–156, `doi:10.1016/j.jalgebra.2012.04.011`.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  ISBN `9780201003611`.
- R. Ameri and M. Norouzi, *Prime and primary hyperideals in Krasner $(m, n)$-hyperrings*,
  European J. Combin. **34** (2013), no. 2, 379–390, `doi:10.1016/j.ejc.2012.08.002`.
-/

public section

namespace NaryHyper

/-! ### Private Derived-Binary and Congruence Helpers -/

section PrivateHelpers

private lemma mem_haddList_haddSet_local {H : Type*} [AddCanonicalHypergroup H] :
    ∀ (l₁ l₂ : List H) (hl : l₁.length = l₂.length) (c : List H) (hc : c.length = l₁.length),
      (∀ i (hi : i < c.length),
        c[i] ∈ HyperAdd.hadd (l₁[i]'(hc ▸ hi)) (l₂[i]'(hl ▸ hc ▸ hi))) →
      haddList c ⊆ haddSet (haddList l₁) (haddList l₂)
  | [], [], _, [], _, _ => by simp
  | a :: l₁, b :: l₂, hl, c₀ :: c, hc, hmem => by
    simp only [List.length_cons, Nat.succ.injEq] at hl hc
    have hc₀ : c₀ ∈ HyperAdd.hadd a b := hmem 0 (by simp)
    have hrest : haddList c ⊆ haddSet (haddList l₁) (haddList l₂) :=
      mem_haddList_haddSet_local l₁ l₂ hl c hc fun i hi ↦ by
        simpa only [List.getElem_cons_succ] using hmem (i + 1) (Nat.succ_lt_succ hi)
    rw [Polygroup.haddList_cons, Polygroup.haddList_cons, Polygroup.haddList_cons,
      ← haddSet_singleton_left, ← haddSet_singleton_left, ← haddSet_singleton_left]
    intro z hz
    rcases mem_haddSet_iff.mp hz with ⟨u, hu, w, hw, hzw⟩
    rw [Set.mem_singleton_iff] at hu; subst u
    have hmem_z : z ∈ haddSet (HyperAdd.hadd a b) (haddSet (haddList l₁) (haddList l₂)) :=
      mem_haddSet_iff.mpr ⟨c₀, hc₀, w, hrest hw, hzw⟩
    have hassoc : haddSet (haddSet {a} {b}) (haddSet (haddList l₁) (haddList l₂)) =
        haddSet (haddSet {a} (haddList l₁)) (haddSet {b} (haddList l₂)) := by
      rw [AddMartyHypergroup.haddSet_assoc, ← AddMartyHypergroup.haddSet_assoc {b},
        AddCanonicalHypergroup.haddSet_comm {b} (haddList l₁),
        AddMartyHypergroup.haddSet_assoc, ← AddMartyHypergroup.haddSet_assoc]
    rwa [← hassoc, haddSet_singleton_singleton]

private lemma exists_mem_haddN_pairPad_assoc {G : Type*} {m n : ℕ}
    [CommKrasnerMnHyperring G m n] {x y z a b : G}
    (hx : x ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 y a))
    (hy : y ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 z b)) :
    ∃ c ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 b a),
      x ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 z c) := by
  let _inst := CommKrasnerMnHyperring.toCommKrasnerHyperring G m n
  have hx' : x ∈ @haddRight G _ (HyperAdd.hadd z b) a :=
    (@mem_haddRight_iff G _ (HyperAdd.hadd z b) a x).mpr ⟨y, hy, hx⟩
  rw [@Polygroup.hadd_assoc G _ z b a] at hx'
  exact (@mem_haddLeft_iff G _ z x (HyperAdd.hadd b a)).mp hx'

end PrivateHelpers

/-! ### Section 1: Hyperideal Congruence and Quotient Type -/

namespace HyperQuotient

section Congruence
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- The hyperideal congruence relation on `G` modulo `A`: `rel A x y` holds when
`haddN (pairPad 0 x (-y))` meets `A`. -/
@[expose] def rel (A : NaryHyperideal G m n) (x y : G) : Prop :=
  (NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x (-y)) ∩ (A : Set G)).Nonempty

/-- Definitional unfolding of `HyperQuotient.rel`. -/
lemma rel_def (A : NaryHyperideal G m n) (x y : G) :
    rel A x y =
      (NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x (-y)) ∩ (A : Set G)).Nonempty :=
  rfl

/-- Reflexivity of `HyperQuotient.rel`. -/
theorem rel_refl (A : NaryHyperideal G m n) (x : G) : rel A x x :=
  ⟨0, CanonicalNaryHypergroup.zero_mem_haddN_neg x, A.zero_mem⟩

/-- Coset membership characterization of `HyperQuotient.rel`: `rel A x y` holds if and only if
`x ∈ haddN (pairPad 0 y a)` for some `a ∈ A`. -/
theorem rel_iff_exists_mem_haddN {A : NaryHyperideal G m n} {x y : G} :
    rel A x y ↔ ∃ a ∈ A, x ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 y a) := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  let i₀ : Fin m := ⟨0, by omega⟩
  constructor
  · rintro ⟨a, haH, haA⟩
    refine ⟨a, haA, ?_⟩
    have hrev := CanonicalNaryHypergroup.mem_haddN_rev haH i₀
    have hvec : NaryHyper.revVec i₀ a (fun j ↦ -(NaryHyper.pairPad (n := m) 0 x (-y) j)) =
        NaryHyper.pairPad (n := m) 0 a y := by
      ext k; rcases k with ⟨_ | _ | k, _⟩ <;>
        simp [i₀, CanonicalNaryHypergroup.neg_neg]
    have hp0 : NaryHyper.pairPad (n := m) 0 x (-y) i₀ = x := by simp [i₀]
    rw [hp0, hvec, ← NaryHyper.pairPad_comp_swap_zero_one hm 0 y a,
      CanonicalNaryHypergroup.haddN_perm] at hrev
    exact hrev
  · rintro ⟨a, haA, hx⟩
    rw [← NaryHyper.pairPad_comp_swap_zero_one hm 0 a y,
      CanonicalNaryHypergroup.haddN_perm] at hx
    have hrev := CanonicalNaryHypergroup.mem_haddN_rev hx i₀
    have hvec : NaryHyper.revVec i₀ x (fun j ↦ -(NaryHyper.pairPad (n := m) 0 a y j)) =
        NaryHyper.pairPad (n := m) 0 x (-y) := by
      ext k; rcases k with ⟨_ | _ | k, _⟩ <;> simp [i₀]
    have hp0 : NaryHyper.pairPad (n := m) 0 a y i₀ = a := by simp [i₀]
    rw [hp0, hvec] at hrev
    exact ⟨a, hrev, haA⟩

/-- Symmetry of `HyperQuotient.rel`. -/
theorem rel_symm {A : NaryHyperideal G m n} {x y : G} (h : rel A x y) : rel A y x := by
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  rcases h with ⟨a, haH, haA⟩
  refine ⟨-a, ?_, A.neg_mem haA⟩
  have hneg := CanonicalNaryHypergroup.image_neg_haddN (NaryHyper.pairPad (n := m) 0 x (-y))
  have hmem : -a ∈ NaryHyperAdd.haddN (fun j ↦ -(NaryHyper.pairPad (n := m) 0 x (-y) j)) :=
    hneg ▸ ⟨a, haH, rfl⟩
  have hpad : (fun j ↦ -(NaryHyper.pairPad (n := m) 0 x (-y) j)) =
      NaryHyper.pairPad (n := m) 0 (-x) y := by
    ext k; rcases k with ⟨_ | _ | k, _⟩ <;> simp [CanonicalNaryHypergroup.neg_neg]
  rwa [hpad, ← NaryHyper.pairPad_comp_swap_zero_one hm 0 y (-x),
    CanonicalNaryHypergroup.haddN_perm] at hmem

/-- Transitivity of `HyperQuotient.rel`. -/
theorem rel_trans {A : NaryHyperideal G m n} {x y z : G} (hxy : rel A x y) (hyz : rel A y z) :
    rel A x z := by
  rcases rel_iff_exists_mem_haddN.mp hxy with ⟨a, haA, hx⟩
  rcases rel_iff_exists_mem_haddN.mp hyz with ⟨b, hbA, hy⟩
  rcases exists_mem_haddN_pairPad_assoc hx hy with ⟨c, hcba, hxz⟩
  exact rel_iff_exists_mem_haddN.mpr ⟨c, A.haddN_pairPad_mem hbA haA hcba, hxz⟩

/-- The `Setoid` on `G` induced by a hyperideal `A : NaryHyperideal G m n`. -/
@[expose] def quotSetoid (A : NaryHyperideal G m n) : Setoid G where
  r := rel A
  iseqv := ⟨rel_refl A, rel_symm, rel_trans⟩

end Congruence
end HyperQuotient

/-- The quotient Krasner `(m, n)`-hyperring carrier `G / A` modulo a hyperideal
`A : NaryHyperideal G m n`. -/
@[expose] def HyperQuotient {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
    (A : NaryHyperideal G m n) : Type _ :=
  Quotient (HyperQuotient.quotSetoid A)

namespace HyperQuotient

section QuotientAPI
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- The canonical quotient projection `G → HyperQuotient A`. -/
@[expose] def mk (A : NaryHyperideal G m n) (x : G) : HyperQuotient A :=
  Quotient.mk (quotSetoid A) x

/-- Induction principle on `HyperQuotient A` reducing to representatives `mk A x`. -/
@[elab_as_elim] theorem ind {A : NaryHyperideal G m n} {motive : HyperQuotient A → Prop}
    (h : ∀ x : G, motive (mk A x)) (q : HyperQuotient A) : motive q :=
  Quotient.ind h q

/-- Binary induction principle on `HyperQuotient A` reducing to pairs `mk A x`, `mk A y`. -/
@[elab_as_elim] theorem ind₂ {A : NaryHyperideal G m n}
    {motive : HyperQuotient A → HyperQuotient A → Prop}
    (h : ∀ x y : G, motive (mk A x) (mk A y)) (q₁ q₂ : HyperQuotient A) : motive q₁ q₂ :=
  Quotient.ind₂ h q₁ q₂

/-- The canonical quotient map `HyperQuotient.mk A` is surjective. -/
theorem mk_surjective (A : NaryHyperideal G m n) : Function.Surjective (mk A) :=
  Quotient.mk_surjective

/-- Two elements have equal classes in `HyperQuotient A` iff they satisfy `rel A`. -/
theorem mk_eq_mk_iff {A : NaryHyperideal G m n} {x y : G} :
    mk A x = mk A y ↔ rel A x y :=
  Quotient.eq

end QuotientAPI

/-! ### Section 2: Quotient Krasner `(m, n)`-Hyperring Structure -/

section WellDefinedHelpers
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

private lemma image_mk_haddN_congr (A : NaryHyperideal G m n) {v₁ v₂ : Fin m → G}
    (hrel : ∀ i : Fin m, rel A (v₁ i) (v₂ i)) :
    mk A '' NaryHyperAdd.haddN v₁ = mk A '' NaryHyperAdd.haddN v₂ := by
  suffices hsub : ∀ u₁ u₂ : Fin m → G, (∀ i : Fin m, rel A (u₁ i) (u₂ i)) →
      mk A '' NaryHyperAdd.haddN u₁ ⊆ mk A '' NaryHyperAdd.haddN u₂ from
    Set.Subset.antisymm (hsub v₁ v₂ hrel) (hsub v₂ v₁ fun i ↦ rel_symm (hrel i))
  intro u₁ u₂ hu y hy
  rcases hy with ⟨z₁, hz₁, rfl⟩
  choose a haA hmem using fun i ↦ rel_iff_exists_mem_haddN.mp (hu i)
  let _inst := CommKrasnerMnHyperring.toCommKrasnerHyperring G m n
  rw [NaryHyperideal.haddN_eq_haddList] at hz₁
  have hlist_sub : @haddList G _ _ (List.ofFn u₁) ⊆
      @haddSet G _ (@haddList G _ _ (List.ofFn u₂)) (@haddList G _ _ (List.ofFn a)) :=
    mem_haddList_haddSet_local (List.ofFn u₂) (List.ofFn a) (by simp) (List.ofFn u₁) (by simp)
      fun i hi ↦ by
        simp only [List.length_ofFn] at hi
        simp only [List.getElem_ofFn]
        exact hmem ⟨i, hi⟩
  rcases (@mem_haddSet_iff G _ _ _ z₁).mp (hlist_sub hz₁) with ⟨z₂, hz₂, s, hs, hz₁s⟩
  rw [← NaryHyperideal.haddN_eq_haddList] at hz₂ hs
  have hsA : s ∈ A := A.haddN_mem haA hs
  have hrel_z : rel A z₁ z₂ := rel_iff_exists_mem_haddN.mpr ⟨s, hsA, hz₁s⟩
  exact ⟨z₂, hz₂, (Quotient.sound hrel_z).symm⟩

private lemma rel_nmulBin_left (A : NaryHyperideal G m n) {x₁ x₂ : G} (y : G) (hx : rel A x₁ x₂) :
    rel A (CommKrasnerMnHyperring.nmulBin (n := n) x₁ y)
      (CommKrasnerMnHyperring.nmulBin (n := n) x₂ y) := by
  rcases hx with ⟨a, haH, haA⟩
  refine ⟨CommKrasnerMnHyperring.nmulBin (n := n) a y, ?_, A.nmulBin_mem_left haA y⟩
  have himg : CommKrasnerMnHyperring.nmulBin (n := n) a y ∈
      (CommKrasnerMnHyperring.nmulBin (n := n) · y) ''
        NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x₁ (-x₂)) := ⟨a, haH, rfl⟩
  rw [CommKrasnerMnHyperring.haddN_nmulBin] at himg
  have hpad : (fun j ↦ CommKrasnerMnHyperring.nmulBin (n := n)
        (NaryHyper.pairPad (n := m) 0 x₁ (-x₂) j) y) =
      NaryHyper.pairPad (n := m) 0 (CommKrasnerMnHyperring.nmulBin (n := n) x₁ y)
        (-(CommKrasnerMnHyperring.nmulBin (n := n) x₂ y)) := by
    ext j; simp only [NaryHyper.pairPad_apply]
    split_ifs <;> simp [CommKrasnerMnHyperring.neg_nmulBin]
  rwa [hpad] at himg

private lemma rel_nmulBin (A : NaryHyperideal G m n) {x₁ x₂ y₁ y₂ : G}
    (hx : rel A x₁ x₂) (hy : rel A y₁ y₂) :
    rel A (CommKrasnerMnHyperring.nmulBin (n := n) x₁ y₁)
      (CommKrasnerMnHyperring.nmulBin (n := n) x₂ y₂) := by
  refine rel_trans (rel_nmulBin_left A y₁ hx) ?_
  rw [CommKrasnerMnHyperring.nmulBin_comm x₂ y₁, CommKrasnerMnHyperring.nmulBin_comm x₂ y₂]
  exact rel_nmulBin_left A x₂ hy

private lemma rel_list_foldr_nmulBin (A : NaryHyperideal G m n) :
    ∀ (l₁ l₂ : List G) (hl : l₁.length = l₂.length),
      (∀ i (hi : i < l₁.length), rel A l₁[i] (l₂[i]'(hl ▸ hi))) →
      rel A (l₁.foldr (CommKrasnerMnHyperring.nmulBin (n := n)) 1)
        (l₂.foldr (CommKrasnerMnHyperring.nmulBin (n := n)) 1)
  | [], [], _, _ => rel_refl A 1
  | _ :: l₁, _ :: l₂, hl, hmem => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    exact rel_nmulBin A (hmem 0 (by simp))
      (rel_list_foldr_nmulBin A l₁ l₂ hl fun i hi ↦ by
        simpa only [List.getElem_cons_succ] using hmem (i + 1) (Nat.succ_lt_succ hi))

private lemma rel_nmul (A : NaryHyperideal G m n) {v₁ v₂ : Fin n → G}
    (hrel : ∀ i : Fin n, rel A (v₁ i) (v₂ i)) :
    rel A (NaryMul.nmul v₁) (NaryMul.nmul v₂) := by
  rw [CommKrasnerMnHyperring.nmul_eq_list_foldr, CommKrasnerMnHyperring.nmul_eq_list_foldr]
  exact rel_list_foldr_nmulBin A (List.ofFn v₁) (List.ofFn v₂) (by simp) fun i hi ↦ by
    simp only [List.length_ofFn] at hi; simp only [List.getElem_ofFn]; exact hrel ⟨i, hi⟩

end WellDefinedHelpers

section AlgebraicInstances
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Additive zero element `mk A 0` on `HyperQuotient A`. -/
instance instZero (A : NaryHyperideal G m n) : Zero (HyperQuotient A) := ⟨mk A 0⟩

/-- Evaluating `mk A 0` gives `0 : HyperQuotient A`. -/
@[simp] theorem mk_zero {A : NaryHyperideal G m n} : mk A 0 = 0 := rfl

/-- Characterization of the zero class: `mk A x = 0` if and only if `x ∈ A`. -/
theorem mk_eq_zero_iff {A : NaryHyperideal G m n} {x : G} : mk A x = 0 ↔ x ∈ A := by
  rw [← mk_zero, mk_eq_mk_iff, rel_def, CanonicalNaryHypergroup.neg_zero,
    NaryHyper.pairPad_right_eq, CanonicalNaryHypergroup.haddN_zero, Set.singleton_inter_nonempty]
  rfl

/-- Multiplicative identity `mk A 1` on `HyperQuotient A`. -/
instance instOne (A : NaryHyperideal G m n) : One (HyperQuotient A) := ⟨mk A 1⟩

/-- Evaluating `mk A 1` gives `1 : HyperQuotient A`. -/
@[simp] theorem mk_one {A : NaryHyperideal G m n} : mk A 1 = 1 := rfl

/-- Additive negation on `HyperQuotient A` lifting `x ↦ -x`. -/
instance instNeg (A : NaryHyperideal G m n) : Neg (HyperQuotient A) where
  neg := Quotient.lift (fun x ↦ mk A (-x)) fun x y hxy ↦ by
    apply Quotient.sound
    rcases hxy with ⟨a, haH, haA⟩
    refine ⟨-a, ?_, A.neg_mem haA⟩
    have hneg := CanonicalNaryHypergroup.image_neg_haddN (NaryHyper.pairPad (n := m) 0 x (-y))
    have hmem : -a ∈ NaryHyperAdd.haddN (fun j ↦ -(NaryHyper.pairPad (n := m) 0 x (-y) j)) :=
      hneg ▸ ⟨a, haH, rfl⟩
    have hpad : (fun j ↦ -(NaryHyper.pairPad (n := m) 0 x (-y) j)) =
        NaryHyper.pairPad (n := m) 0 (-x) (-(-y)) := by
      ext k; rcases k with ⟨_ | _ | k, _⟩ <;> simp
    rwa [hpad] at hmem

/-- Negation commutes with the quotient map `HyperQuotient.mk`. -/
@[simp] theorem neg_mk {A : NaryHyperideal G m n} (x : G) : -(mk A x) = mk A (-x) := rfl

/-- `m`-ary hyperaddition on `HyperQuotient A`. -/
instance instNaryHyperAdd (A : NaryHyperideal G m n) : NaryHyperAdd (HyperQuotient A) m where
  haddN v :=
    {y : HyperQuotient A |
      ∃ u : Fin m → G, (∀ i, mk A (u i) = v i) ∧ y ∈ mk A '' NaryHyperAdd.haddN u}

/-- Evaluation of `NaryHyperAdd.haddN` on lifted tuples `fun i ↦ mk A (v i)`. -/
theorem haddN_mk {A : NaryHyperideal G m n} (v : Fin m → G) :
    NaryHyperAdd.haddN (fun i ↦ mk A (v i)) = mk A '' NaryHyperAdd.haddN v := by
  ext y
  change (∃ u : Fin m → G, (∀ i, mk A (u i) = mk A (v i)) ∧ y ∈ mk A '' NaryHyperAdd.haddN u) ↔
    y ∈ mk A '' NaryHyperAdd.haddN v
  constructor
  · rintro ⟨u, hu, hy⟩
    rwa [image_mk_haddN_congr A fun i ↦ mk_eq_mk_iff.mp (hu i)] at hy
  · intro hy
    exact ⟨v, fun _ ↦ rfl, hy⟩

/-- Membership characterization for `NaryHyperAdd.haddN` on lifted tuples in `HyperQuotient A`. -/
theorem mem_haddN_mk_iff {A : NaryHyperideal G m n} {v : Fin m → G} {y : HyperQuotient A} :
    y ∈ NaryHyperAdd.haddN (fun i ↦ mk A (v i)) ↔
      ∃ z ∈ NaryHyperAdd.haddN v, mk A z = y := by
  rw [haddN_mk, Set.mem_image]

/-- Equivalence-relation membership characterization for `mk A z ∈ haddN (fun i ↦ mk A (v i))`. -/
theorem mk_mem_haddN_mk_iff {A : NaryHyperideal G m n} {v : Fin m → G} {z : G} :
    mk A z ∈ NaryHyperAdd.haddN (fun i ↦ mk A (v i)) ↔
      ∃ w ∈ NaryHyperAdd.haddN v, rel A z w := by
  rw [mem_haddN_mk_iff]
  constructor
  · rintro ⟨w, hw, h⟩; exact ⟨w, hw, mk_eq_mk_iff.mp h.symm⟩
  · rintro ⟨w, hw, h⟩; exact ⟨w, hw, (mk_eq_mk_iff.mpr h).symm⟩

/-- `n`-ary multiplication on `HyperQuotient A` lifted from `G`. -/
noncomputable instance instNaryMul (A : NaryHyperideal G m n) : NaryMul (HyperQuotient A) n where
  nmul v := by
    classical
    exact mk A (NaryMul.nmul fun i ↦ Classical.choose (mk_surjective A (v i)))

/-- Evaluation of `NaryMul.nmul` on lifted tuples `fun i ↦ mk A (v i)`. -/
theorem nmul_mk {A : NaryHyperideal G m n} (v : Fin n → G) :
    NaryMul.nmul (fun i ↦ mk A (v i)) = mk A (NaryMul.nmul v) := by
  apply Quotient.sound
  exact rel_nmul A fun i ↦
    mk_eq_mk_iff.mp (Classical.choose_spec (mk_surjective A (mk A (v i))))

private lemma lift_tuple {A : NaryHyperideal G m n} {k : ℕ} (v : Fin k → HyperQuotient A) :
    ∃ u : Fin k → G, (fun i ↦ mk A (u i)) = v := by
  classical
  exact ⟨fun i ↦ Classical.choose (mk_surjective A (v i)),
    funext fun i ↦ Classical.choose_spec (mk_surjective A (v i))⟩

/-- Every quotient `HyperQuotient A` of a commutative Krasner `(m, n)`-hyperring by a hyperideal
`A` forms a commutative Krasner `(m, n)`-hyperring. -/
noncomputable instance instCommKrasnerMnHyperring (A : NaryHyperideal G m n) :
    CommKrasnerMnHyperring (HyperQuotient A) m n where
  toNaryHyperAdd := instNaryHyperAdd A
  toZero := instZero A
  toNeg := instNeg A
  toNaryMul := instNaryMul A
  toOne := instOne A
  two_le_m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  haddN_nonempty v := by
    obtain ⟨u, rfl⟩ := lift_tuple v
    rw [haddN_mk]
    exact (CanonicalNaryHypergroup.haddN_nonempty u).image (mk A)
  haddN_assoc i j v := by
    obtain ⟨u, rfl⟩ := lift_tuple v
    have hside : ∀ k : Fin m,
        (⋃ x ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m k fun r ↦ mk A (u r)),
            NaryHyperAdd.haddN (NaryHyper.outerSlice m k x fun r ↦ mk A (u r))) =
          mk A '' ⋃ a ∈ NaryHyperAdd.haddN (NaryHyper.innerSlice m k u),
            NaryHyperAdd.haddN (NaryHyper.outerSlice m k a u) := fun k ↦ by
      rw [show NaryHyper.innerSlice m k (fun r ↦ mk A (u r)) =
          fun l ↦ mk A (NaryHyper.innerSlice m k u l) from
        NaryHyper.comp_innerSlice m k (mk A) u, haddN_mk, Set.biUnion_image]
      simp_rw [fun a ↦ show NaryHyperAdd.haddN (NaryHyper.outerSlice m k (mk A a) fun r ↦
            mk A (u r)) = mk A '' NaryHyperAdd.haddN (NaryHyper.outerSlice m k a u) from by
          rw [show NaryHyper.outerSlice m k (mk A a) (fun r ↦ mk A (u r)) =
              fun r ↦ mk A (NaryHyper.outerSlice m k a u r) from
            (NaryHyper.comp_outerSlice m k (mk A) a u).symm, haddN_mk],
        Set.image_iUnion₂]
    rw [hside i, hside j, CanonicalNaryHypergroup.haddN_assoc i j u]
  haddN_zero a := by
    induction a using HyperQuotient.ind with
    | _ a =>
      rw [← mk_zero, show NaryHyper.singlePad (n := m) (mk A 0) (mk A a) =
          fun j ↦ mk A (NaryHyper.singlePad (n := m) 0 a j) from
        (NaryHyper.comp_singlePad (mk A) 0 a).symm, haddN_mk,
        CanonicalNaryHypergroup.haddN_zero, Set.image_singleton]
  zero_mem_haddN_neg a := by
    induction a using HyperQuotient.ind with
    | _ a =>
      rw [← mk_zero, neg_mk, show NaryHyper.pairPad (n := m) (mk A 0) (mk A a) (mk A (-a)) =
          fun j ↦ mk A (NaryHyper.pairPad (n := m) 0 a (-a) j) from
        (NaryHyper.comp_pairPad (mk A) 0 a (-a)).symm, mem_haddN_mk_iff]
      exact ⟨0, CanonicalNaryHypergroup.zero_mem_haddN_neg a, rfl⟩
  neg_zero := by rw [← mk_zero, neg_mk, CanonicalNaryHypergroup.neg_zero]
  mem_haddN_rev {v z} hz i := by
    obtain ⟨u, rfl⟩ := lift_tuple v
    rcases mem_haddN_mk_iff.mp hz with ⟨w, hw, rfl⟩
    simp_rw [neg_mk]
    rw [show NaryHyper.revVec i (mk A w) (fun j ↦ mk A (-u j)) =
        fun j ↦ mk A (NaryHyper.revVec i w (fun k ↦ -u k) j) from
      (NaryHyper.comp_revVec (mk A) i w (fun k ↦ -u k)).symm, mem_haddN_mk_iff]
    exact ⟨u i, CanonicalNaryHypergroup.mem_haddN_rev hw i, rfl⟩
  nmul_assoc i j v := by
    obtain ⟨u, rfl⟩ := lift_tuple v
    have hside : ∀ k : Fin n,
        NaryMul.nmul (NaryHyper.outerSlice n k
          (NaryMul.nmul (NaryHyper.innerSlice n k fun r ↦ mk A (u r)))
          fun r ↦ mk A (u r)) =
          mk A (NaryMul.nmul (NaryHyper.outerSlice n k
            (NaryMul.nmul (NaryHyper.innerSlice n k u)) u)) := fun k ↦ by
      rw [show NaryHyper.innerSlice n k (fun r ↦ mk A (u r)) =
          fun l ↦ mk A (NaryHyper.innerSlice n k u l) from
        NaryHyper.comp_innerSlice n k (mk A) u, nmul_mk,
        show NaryHyper.outerSlice n k (mk A (NaryMul.nmul (NaryHyper.innerSlice n k u)))
            (fun r ↦ mk A (u r)) =
          fun r ↦ mk A (NaryHyper.outerSlice n k
            (NaryMul.nmul (NaryHyper.innerSlice n k u)) u r) from
        (NaryHyper.comp_outerSlice n k (mk A) _ u).symm, nmul_mk]
    rw [hside i, hside j, NarySemigroup.nmul_assoc i j u]
  two_le_n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  nmul_one i a := by
    induction a using HyperQuotient.ind with
    | _ a =>
      rw [← mk_one, show Function.update (fun _ ↦ mk A 1) i (mk A a) =
          fun j ↦ mk A (Function.update (fun _ ↦ (1 : G)) i a j) from by
        ext k; by_cases hk : k = i <;> simp [hk], nmul_mk, NaryMonoidWithZero.nmul_one]
  nmul_eq_zero_of_eq_zero {v i} hi := by
    obtain ⟨u, rfl⟩ := lift_tuple v
    rw [nmul_mk, mk_eq_zero_iff]; rw [mk_eq_zero_iff] at hi; exact A.nmul_mem ⟨i, hi⟩
  nmul_perm v σ := by
    obtain ⟨u, rfl⟩ := lift_tuple v
    change NaryMul.nmul (fun i ↦ mk A ((u ∘ ⇑σ) i)) = NaryMul.nmul (fun i ↦ mk A (u i))
    rw [nmul_mk (u ∘ ⇑σ), nmul_mk u, CommNarySemigroup.nmul_perm]
  nmul_haddN v u := by
    obtain ⟨v', rfl⟩ := lift_tuple v; obtain ⟨u', rfl⟩ := lift_tuple u
    let i₀ : Fin n :=
      ⟨0, Nat.lt_of_lt_of_le (by decide) (NaryMonoidWithZero.two_le_n (G := G) (n := n))⟩
    have hlhs : ∀ x : G, NaryMul.nmul (Function.update (fun i ↦ mk A (v' i)) i₀ (mk A x)) =
        mk A (NaryMul.nmul (Function.update v' i₀ x)) := fun x ↦ by
      rw [show Function.update (fun i ↦ mk A (v' i)) i₀ (mk A x) =
          fun i ↦ mk A (Function.update v' i₀ x i) from by
        ext k; by_cases hk : k = i₀ <;> simp [hk], nmul_mk]
    change (fun x ↦ NaryMul.nmul (Function.update (fun i ↦ mk A (v' i)) i₀ x)) ''
        NaryHyperAdd.haddN (fun i ↦ mk A (u' i)) =
      NaryHyperAdd.haddN fun j ↦
        NaryMul.nmul (Function.update (fun i ↦ mk A (v' i)) i₀ (mk A (u' j)))
    rw [haddN_mk, Set.image_image, funext hlhs, funext fun j ↦ hlhs (u' j), haddN_mk,
      ← Set.image_image (g := mk A) (f := fun x ↦ NaryMul.nmul (Function.update v' i₀ x)),
      CommKrasnerMnHyperring.nmul_haddN v' u']

/-- Evaluation of `nmulBin` on `HyperQuotient A` classes. -/
@[simp] theorem nmulBin_mk {A : NaryHyperideal G m n} (x y : G) :
    CommKrasnerMnHyperring.nmulBin (n := n) (mk A x) (mk A y) =
      mk A (CommKrasnerMnHyperring.nmulBin (n := n) x y) := by
  rw [CommKrasnerMnHyperring.nmulBin_def, CommKrasnerMnHyperring.nmulBin_def, ← mk_one]
  have hpad : NaryHyper.pairPad (n := n) (mk A 1) (mk A x) (mk A y) =
      fun i ↦ mk A (NaryHyper.pairPad (n := n) 1 x y i) :=
    (NaryHyper.comp_pairPad (mk A) 1 x y).symm
  rw [hpad, nmul_mk]

/-- Evaluation of `nmulPow` on `HyperQuotient A` classes. -/
@[simp] theorem nmulPow_mk {A : NaryHyperideal G m n} (x : G) (r : ℕ) :
    CommKrasnerMnHyperring.nmulPow (n := n) (mk A x) r =
      mk A (CommKrasnerMnHyperring.nmulPow (n := n) x r) := by
  induction r with
  | zero => simp
  | succ r ih => simp [ih]

/-- Evaluation of `iterNmul` on tuples of `HyperQuotient A` classes. -/
@[simp] theorem iterNmul_mk {A : NaryHyperideal G m n} (l : ℕ) (v : Fin (l * (n - 1) + 1) → G) :
    CommKrasnerMnHyperring.iterNmul (n := n) l (fun i ↦ mk A (v i)) =
      mk A (CommKrasnerMnHyperring.iterNmul (n := n) l v) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [CommKrasnerMnHyperring.iterNmul_succ, CommKrasnerMnHyperring.iterNmul_succ, ← nmul_mk]
    congr 1; ext j
    split_ifs
    · exact ih _
    · rfl

end AlgebraicInstances

/-! ### Section 3: Canonical Quotient Homomorphism and Lattice Correspondence -/

section HomAndIso
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- The canonical surjective unital good homomorphism `G → HyperQuotient A`. -/
@[expose] def mkHom (A : NaryHyperideal G m n) : KrasnerMnHom G (HyperQuotient A) m n where
  toFun := mk A
  map_zero' := mk_zero
  map_one' := mk_one
  image_haddN' v := (haddN_mk v).symm
  map_nmul' v := (nmul_mk v).symm

/-- Evaluation of `HyperQuotient.mkHom`. -/
@[simp] theorem mkHom_apply {A : NaryHyperideal G m n} (x : G) : mkHom A x = mk A x := rfl

/-- The canonical quotient homomorphism `HyperQuotient.mkHom A` is surjective. -/
theorem mkHom_surjective (A : NaryHyperideal G m n) : Function.Surjective (mkHom A) :=
  mk_surjective A

/-- The kernel of `HyperQuotient.mkHom A` is `A`. -/
@[simp] theorem ker_mkHom {A : NaryHyperideal G m n} : (mkHom A).ker = A := by
  ext x
  rw [KrasnerMnHom.mem_ker, mkHom_apply, mk_eq_zero_iff]

/-- Pushforward of `A` itself along `HyperQuotient.mkHom A` is `⊥`. -/
@[simp] theorem map_mkHom_self (A : NaryHyperideal G m n) :
    A.map (mkHom A) (mkHom_surjective A) = ⊥ := by
  ext y
  rw [NaryHyperideal.mem_map_iff, NaryHyperideal.mem_bot]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mkHom_apply, mk_eq_zero_iff]
    exact hx
  · rintro rfl
    exact ⟨0, A.zero_mem, (mkHom A).map_zero⟩

/-- Lattice correspondence theorem for Krasner `(m, n)`-hyperrings: hyperideals of
`HyperQuotient A` correspond order-isomorphically to hyperideals of `G` containing `A`. -/
@[expose] noncomputable def idealOrderIso (A : NaryHyperideal G m n) :
    {B : NaryHyperideal G m n // A ≤ B} ≃o NaryHyperideal (HyperQuotient A) m n where
  toFun B := B.1.map (mkHom A) (mkHom_surjective A)
  invFun C := ⟨C.comap (mkHom A), fun x hx ↦ by
    rw [NaryHyperideal.mem_comap, mkHom_apply, mk_eq_zero_iff.mpr hx]
    exact C.zero_mem⟩
  left_inv B := Subtype.ext (NaryHyperideal.comap_map_eq_of_ker_le (mkHom_surjective A)
    (by rw [ker_mkHom]; exact B.2))
  right_inv C := NaryHyperideal.map_comap_eq (mkHom A) (mkHom_surjective A) C
  map_rel_iff' {B₁ B₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ NaryHyperideal.map_mono (mkHom A) (mkHom_surjective A) h⟩
    have hcomap := NaryHyperideal.comap_mono (mkHom A) h
    change (B₁.1.map (mkHom A) (mkHom_surjective A)).comap (mkHom A) ≤
        (B₂.1.map (mkHom A) (mkHom_surjective A)).comap (mkHom A) at hcomap
    rwa [NaryHyperideal.comap_map_eq_of_ker_le (mkHom_surjective A) (by rw [ker_mkHom]; exact B₁.2),
      NaryHyperideal.comap_map_eq_of_ker_le (mkHom_surjective A)
        (by rw [ker_mkHom]; exact B₂.2)] at hcomap

/-- Forward evaluation of `HyperQuotient.idealOrderIso`. -/
theorem idealOrderIso_apply (A : NaryHyperideal G m n) (B : {B : NaryHyperideal G m n // A ≤ B}) :
    idealOrderIso A B = B.1.map (mkHom A) (mkHom_surjective A) := rfl

/-- Inverse evaluation of `HyperQuotient.idealOrderIso`. -/
theorem idealOrderIso_symm_apply (A : NaryHyperideal G m n)
    (C : NaryHyperideal (HyperQuotient A) m n) :
    ((idealOrderIso A).symm C : NaryHyperideal G m n) = C.comap (mkHom A) := rfl

/-- Membership characterization for `HyperQuotient.idealOrderIso`. -/
@[simp] theorem mem_idealOrderIso {A : NaryHyperideal G m n}
    {B : {B : NaryHyperideal G m n // A ≤ B}} {y : HyperQuotient A} :
    y ∈ idealOrderIso A B ↔ ∃ x ∈ B.1, mk A x = y :=
  Iff.rfl

/-- Membership characterization for `(HyperQuotient.idealOrderIso A).symm`. -/
@[simp] theorem mem_idealOrderIso_symm {A : NaryHyperideal G m n}
    {C : NaryHyperideal (HyperQuotient A) m n} {x : G} :
    x ∈ ((idealOrderIso A).symm C : NaryHyperideal G m n) ↔ mk A x ∈ C :=
  Iff.rfl

/-- `idealOrderIso A` sends `⟨A, le_rfl⟩` to `⊥`. -/
@[simp] theorem idealOrderIso_bot (A : NaryHyperideal G m n) :
    idealOrderIso A ⟨A, le_rfl⟩ = ⊥ :=
  map_mkHom_self A

/-- `idealOrderIso A` sends `⟨⊤, le_top A⟩` to `⊤`. -/
@[simp] theorem idealOrderIso_top (A : NaryHyperideal G m n) :
    idealOrderIso A ⟨⊤, NaryHyperideal.le_top A⟩ = ⊤ :=
  NaryHyperideal.map_top (mkHom A) (mkHom_surjective A)

/-- `(idealOrderIso A).symm` sends `⊥` to `⟨A, le_rfl⟩`. -/
theorem idealOrderIso_symm_bot (A : NaryHyperideal G m n) :
    (idealOrderIso A).symm ⊥ = ⟨A, le_rfl⟩ :=
  Subtype.ext ker_mkHom

/-- `(idealOrderIso A).symm` sends `⊤` to `⟨⊤, le_top A⟩`. -/
@[simp] theorem idealOrderIso_symm_top (A : NaryHyperideal G m n) :
    (idealOrderIso A).symm ⊤ = ⟨⊤, NaryHyperideal.le_top A⟩ :=
  Subtype.ext (NaryHyperideal.comap_top (mkHom A))

end HomAndIso
end HyperQuotient

namespace NaryHyperideal

section QuotientMap
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Contraction-extension cancellation along the canonical quotient map `HyperQuotient.mkHom A`
when `A ≤ B`. -/
theorem comap_mkHom_map_eq {A B : NaryHyperideal G m n} (hAB : A ≤ B) :
    (B.map (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A)).comap
      (HyperQuotient.mkHom A) = B :=
  comap_map_eq_of_ker_le (HyperQuotient.mkHom_surjective A)
    (by rw [HyperQuotient.ker_mkHom]; exact hAB)

/-- Pushforward along `HyperQuotient.mkHom A` preserves properness for hyperideals containing
`A`. -/
theorem map_mkHom_ne_top_iff {A B : NaryHyperideal G m n} (hAB : A ≤ B) :
    B.map (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A) ≠ ⊤ ↔ B ≠ ⊤ := by
  constructor
  · intro h htop
    rw [htop, map_top] at h
    exact h rfl
  · intro hB
    exact map_ne_top_of_ker_le (HyperQuotient.mkHom_surjective A)
      (by rw [HyperQuotient.ker_mkHom]; exact hAB) hB

end QuotientMap
end NaryHyperideal

namespace HyperQuotient

section QuotientSpec
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- `idealOrderIso A` preserves `n`-ary primality. -/
theorem idealOrderIso_isPrime_iff {A : NaryHyperideal G m n}
    {B : {B : NaryHyperideal G m n // A ≤ B}} :
    (idealOrderIso A B).IsPrime ↔ B.1.IsPrime := by
  constructor
  · intro hP
    have hc := NaryHyperideal.IsPrime.comap (ψ := mkHom A) hP
    rwa [idealOrderIso_apply, NaryHyperideal.comap_mkHom_map_eq B.2] at hc
  · intro hB
    rw [NaryHyperideal.isPrime_iff_nmulBin]
    refine ⟨(NaryHyperideal.map_mkHom_ne_top_iff B.2).mpr hB.ne_top, fun q₁ q₂ hq ↦ ?_⟩
    induction q₁ using HyperQuotient.ind with | _ x =>
    induction q₂ using HyperQuotient.ind with | _ y =>
    rw [nmulBin_mk, ← mkHom_apply] at hq
    have hxy : CommKrasnerMnHyperring.nmulBin (n := n) x y ∈
        (B.1.map (mkHom A) (mkHom_surjective A)).comap (mkHom A) := hq
    rw [NaryHyperideal.comap_mkHom_map_eq B.2] at hxy
    rcases hB.mem_or_mem hxy with hx | hy
    · exact Or.inl (NaryHyperideal.mem_map_of_mem (mkHom_surjective A) hx)
    · exact Or.inr (NaryHyperideal.mem_map_of_mem (mkHom_surjective A) hy)

/-- `idealOrderIso A` preserves maximality. -/
theorem idealOrderIso_isMaximal_iff {A : NaryHyperideal G m n}
    {B : {B : NaryHyperideal G m n // A ≤ B}} :
    (idealOrderIso A B).IsMaximal ↔ B.1.IsMaximal := by
  constructor
  · rintro ⟨hne, hmax⟩
    refine ⟨(NaryHyperideal.map_mkHom_ne_top_iff B.2).mp hne, fun D hBD ↦ ?_⟩
    rcases hmax (idealOrderIso A ⟨D, B.2.trans hBD⟩)
        (NaryHyperideal.map_mono (mkHom A) (mkHom_surjective A) hBD) with h1 | h2
    · exact Or.inl (congrArg Subtype.val ((idealOrderIso A).injective h1))
    · exact Or.inr (congrArg Subtype.val
        ((idealOrderIso A).injective (h2.trans (idealOrderIso_top A).symm)))
  · rintro ⟨hne, hmax⟩
    refine ⟨(NaryHyperideal.map_mkHom_ne_top_iff B.2).mpr hne, fun C hBC ↦ ?_⟩
    have hBcomap : B.1 ≤ C.comap (mkHom A) := by
      have h1 := NaryHyperideal.comap_mono (mkHom A) hBC
      rwa [idealOrderIso_apply, NaryHyperideal.comap_mkHom_map_eq B.2] at h1
    rcases hmax (C.comap (mkHom A)) hBcomap with heq | heq
    · exact Or.inl (by
        rw [← NaryHyperideal.map_comap_eq (mkHom A) (mkHom_surjective A) C, heq]; rfl)
    · exact Or.inr (by
        rw [← NaryHyperideal.map_comap_eq (mkHom A) (mkHom_surjective A) C, heq,
          NaryHyperideal.map_top])

/-- `HyperQuotient A` is an `n`-ary hyperintegral domain if and only if `A` is `n`-ary prime. -/
theorem isNaryHyperdomain_iff_isPrime (A : NaryHyperideal G m n) :
    IsNaryHyperdomain (HyperQuotient A) m n ↔ A.IsPrime := by
  rw [isNaryHyperdomain_iff_bot_isPrime, ← idealOrderIso_bot A, idealOrderIso_isPrime_iff]

end QuotientSpec
end HyperQuotient

/-! ### Section 4: Quotient Hyperideal Expansion (`HyperidealExpansion.quotient`) -/

namespace HyperidealExpansion

section QuotientExpansion
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

private lemma ker_mkHom_le_comap (A : NaryHyperideal G m n)
    (C : NaryHyperideal (HyperQuotient A) m n) :
    (HyperQuotient.mkHom A).ker ≤ C.comap (HyperQuotient.mkHom A) := by
  rw [HyperQuotient.ker_mkHom]
  intro x hx
  rw [NaryHyperideal.mem_comap, HyperQuotient.mkHom_apply, HyperQuotient.mk_eq_zero_iff.mpr hx]
  exact C.zero_mem

/-- The quotient hyperideal expansion `δ.quotient A` on `HyperQuotient A` induced by
`δ : HyperidealExpansion G m n`, sending `C ↦ (δ (C.comap (mkHom A))).map (mkHom A)`. -/
@[expose] noncomputable def quotient (δ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) :
    HyperidealExpansion (HyperQuotient A) m n where
  toFun C :=
    (δ (C.comap (HyperQuotient.mkHom A))).map (HyperQuotient.mkHom A)
      (HyperQuotient.mkHom_surjective A)
  le_apply' C := by
    have hmap := NaryHyperideal.map_mono (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A)
      (δ.le_apply (C.comap (HyperQuotient.mkHom A)))
    rwa [NaryHyperideal.map_comap_eq] at hmap
  mono' hC :=
    NaryHyperideal.map_mono (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A)
      (δ.mono (NaryHyperideal.comap_mono (HyperQuotient.mkHom A) hC))

/-- Evaluation of `HyperidealExpansion.quotient`. -/
@[simp] theorem quotient_apply (δ : HyperidealExpansion G m n) (A : NaryHyperideal G m n)
    (C : NaryHyperideal (HyperQuotient A) m n) :
    δ.quotient A C =
      (δ (C.comap (HyperQuotient.mkHom A))).map (HyperQuotient.mkHom A)
        (HyperQuotient.mkHom_surjective A) := rfl

/-- Evaluating `δ.quotient A` at `⊥` yields the image of `δ A` in `HyperQuotient A`. -/
theorem quotient_bot (δ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) :
    δ.quotient A ⊥ =
      (δ A).map (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A) := by
  rw [quotient_apply]; exact congrArg (fun I ↦ (δ I).map _ _) HyperQuotient.ker_mkHom

/-- Evaluating `δ.quotient A` on the image of `B ≥ A` yields the image of `δ B`. -/
theorem quotient_map_eq (δ : HyperidealExpansion G m n) {A B : NaryHyperideal G m n} (hAB : A ≤ B) :
    δ.quotient A (B.map (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A)) =
      (δ B).map (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A) := by
  rw [quotient_apply, NaryHyperideal.comap_mkHom_map_eq hAB]

/-- Every canonical quotient homomorphism `HyperQuotient.mkHom A` is automatically compatible
with `δ` and `δ.quotient A`. -/
theorem isCompatHom_quotient (δ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) :
    IsCompatHom δ (δ.quotient A) (HyperQuotient.mkHom A) := fun C ↦ by
  rw [quotient_apply]
  exact (NaryHyperideal.comap_map_eq_of_ker_le (HyperQuotient.mkHom_surjective A)
    ((ker_mkHom_le_comap A C).trans (δ.le_apply _))).symm

/-- Compatibility of `HyperQuotient.mkHom A` with `δ` and `γ` uniquely determines
`γ = δ.quotient A`. -/
theorem isCompatHom_mkHom_iff_eq_quotient (δ : HyperidealExpansion G m n)
    (A : NaryHyperideal G m n) (γ : HyperidealExpansion (HyperQuotient A) m n) :
    IsCompatHom δ γ (HyperQuotient.mkHom A) ↔ γ = δ.quotient A := by
  refine ⟨fun hcompat ↦ DFunLike.ext γ (δ.quotient A) fun C ↦ ?_,
    fun h ↦ h ▸ isCompatHom_quotient δ A⟩
  have heq := hcompat.map_eq (HyperQuotient.mkHom_surjective A) (ker_mkHom_le_comap A C)
  rwa [NaryHyperideal.map_comap_eq, ← quotient_apply] at heq

/-- Quotient expansion preserves the identity expansion. -/
@[simp] theorem quotient_id (A : NaryHyperideal G m n) :
    (HyperidealExpansion.id G m n).quotient A = HyperidealExpansion.id (HyperQuotient A) m n :=
  DFunLike.ext _ _ fun C ↦ by rw [quotient_apply, id_apply, id_apply, NaryHyperideal.map_comap_eq]

/-- Quotient expansion preserves the top expansion. -/
@[simp] theorem quotient_top (A : NaryHyperideal G m n) :
    (HyperidealExpansion.top G m n).quotient A =
      HyperidealExpansion.top (HyperQuotient A) m n :=
  DFunLike.ext _ _ fun C ↦ by rw [quotient_apply, top_apply, top_apply, NaryHyperideal.map_top]

/-- Quotient expansion commutes with composition of hyperideal expansions. -/
theorem quotient_comp (δ γ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) :
    (δ.comp γ).quotient A = (δ.quotient A).comp (γ.quotient A) :=
  DFunLike.ext _ _ fun C ↦ by
    rw [quotient_apply, comp_apply, comp_apply, quotient_apply, quotient_apply,
      NaryHyperideal.comap_map_eq_of_ker_le (HyperQuotient.mkHom_surjective A)
        ((ker_mkHom_le_comap A C).trans (γ.le_apply _))]

/-- Quotient expansion preserves the radical expansion `HyperidealExpansion.rad`. -/
@[simp] theorem quotient_rad (A : NaryHyperideal G m n) :
    (HyperidealExpansion.rad G m n).quotient A = HyperidealExpansion.rad (HyperQuotient A) m n :=
  ((isCompatHom_mkHom_iff_eq_quotient (HyperidealExpansion.rad G m n) A
      (HyperidealExpansion.rad (HyperQuotient A) m n)).mp
    (isCompatHom_rad (HyperQuotient.mkHom A))).symm

/-- Quotient expansion is monotone with respect to the pointwise expansion order. -/
theorem quotient_mono {δ γ : HyperidealExpansion G m n} (h : δ ≤ γ) (A : NaryHyperideal G m n) :
    δ.quotient A ≤ γ.quotient A :=
  le_iff.mpr fun C ↦
    NaryHyperideal.map_mono (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A)
      (le_iff.mp h (C.comap (HyperQuotient.mkHom A)))

/-- Quotient expansion preserves intersection preservation. -/
theorem IsIntersectionPreserving.quotient {δ : HyperidealExpansion G m n}
    (hδ : δ.IsIntersectionPreserving) (A : NaryHyperideal G m n) :
    (δ.quotient A).IsIntersectionPreserving := by
  intro C₁ C₂
  have hψ : Function.Surjective (HyperQuotient.mkHom A) := HyperQuotient.mkHom_surjective A
  have hcomap : (δ.quotient A C₁ ⊓ δ.quotient A C₂).comap (HyperQuotient.mkHom A) =
      δ ((C₁ ⊓ C₂).comap (HyperQuotient.mkHom A)) := by
    rw [NaryHyperideal.comap_inf, quotient_apply, quotient_apply,
      NaryHyperideal.comap_map_eq_of_ker_le hψ
        ((NaryHyperideal.ker_le_comap (HyperQuotient.mkHom A) C₁).trans (δ.le_apply _)),
      NaryHyperideal.comap_map_eq_of_ker_le hψ
        ((NaryHyperideal.ker_le_comap (HyperQuotient.mkHom A) C₂).trans (δ.le_apply _)),
      ← hδ (C₁.comap (HyperQuotient.mkHom A)) (C₂.comap (HyperQuotient.mkHom A)),
      ← NaryHyperideal.comap_inf]
  rw [quotient_apply, ← hcomap, NaryHyperideal.map_comap_eq]

end QuotientExpansion
end HyperidealExpansion

/-! ### Section 5: Nontrivial and Multivalued Quotient Witnesses -/

section Witnesses

/-- Nontrivial quotient witness: in `DiscreteHyper ℤ` modulo `6ℤ`, the quotient hyperideal `A`
satisfies `A ≠ ⊥`, `A ≠ ⊤`, `Nontrivial (HyperQuotient A)`, and `(mkHom A).ker = A`. -/
theorem exists_nontrivial_hyperQuotient (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (A : NaryHyperideal G m n),
      A ≠ ⊥ ∧ A ≠ ⊤ ∧ Nontrivial (HyperQuotient A) ∧
        (HyperQuotient.mkHom A).ker = A := by
  let I₆ : Ideal ℤ := Ideal.span {(6 : ℤ)}
  let A : NaryHyperideal (DiscreteHyper ℤ) m n := (DiscreteHyper.idealOrderIso ℤ m n).symm I₆
  have h6 : (⟨6⟩ : DiscreteHyper ℤ) ∈ A :=
    (DiscreteHyper.mem_idealOrderIso_symm ℤ m n).mpr
      (Ideal.subset_span (Set.mem_singleton (6 : ℤ)))
  have h1not : (1 : DiscreteHyper ℤ) ∉ A := fun h1 ↦ by
    have hmem : (1 : ℤ) ∈ I₆ := (DiscreteHyper.mem_idealOrderIso_symm ℤ m n).mp h1
    rw [Ideal.mem_span_singleton] at hmem; omega
  refine ⟨DiscreteHyper ℤ, inferInstance, A, fun hbot ↦ ?_,
    NaryHyperideal.ne_top_iff_one_notMem.mpr h1not, ⟨0, 1, fun h01 ↦ ?_⟩, HyperQuotient.ker_mkHom⟩
  · rw [hbot, NaryHyperideal.mem_bot] at h6
    have hv : (6 : ℤ) = 0 := congrArg DiscreteHyper.val h6; omega
  · rw [← HyperQuotient.mk_one, eq_comm, HyperQuotient.mk_eq_zero_iff] at h01; exact h1not h01

private lemma iccUnit_haddList_le_half :
    ∀ l : List (IccUnit 1), (∀ u ∈ l, u.val ≤ 1 / 2) →
      ∀ w ∈ @haddList (IccUnit 1) IccUnit.instHyperAdd IccUnit.instZero l, w.val ≤ 1 / 2
  | [], _, w, hw => by
    rw [@haddList_nil (IccUnit 1) IccUnit.instHyperAdd IccUnit.instZero,
      Set.mem_singleton_iff] at hw
    rw [hw]; simp
  | u :: us, hl, w, hw => by
    rw [Polygroup.haddList_cons, mem_haddLeft_iff] at hw
    rcases hw with ⟨b, hb, hwb⟩
    have hu : u.val ≤ 1 / 2 := hl u (by simp)
    have hbus := iccUnit_haddList_le_half us (fun v hv ↦ hl v (by simp [hv])) b hb
    rw [IccUnit.mem_hadd_iff] at hwb
    rcases hwb with ⟨_, hle⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact hle.trans hu
    · exact hbus
    · exact hu

/-- Multivalued quotient witness: in `IccUnit 1` modulo `A = [0, 1/2]`, `A` is a nonzero proper
hyperideal whose quotient `HyperQuotient A` is nontrivial and retains multivalued `m`-ary
hyperaddition `1 + ⋯ + 1 = Set.univ`. -/
theorem exists_multivalued_hyperQuotient (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (A : NaryHyperideal G m n),
      A ≠ ⊥ ∧ A ≠ ⊤ ∧ Nontrivial (HyperQuotient A) ∧
        (@NaryHyperAdd.haddN (HyperQuotient A) m _
          (fun _ : Fin m ↦ (1 : HyperQuotient A))).Nontrivial := by
  let _ : CommKrasnerMnHyperring (IccUnit 1) m n := IccUnit.instCommKrasnerMnHyperring
  let A : NaryHyperideal (IccUnit 1) m n :=
    NaryHyperideal.ofBinary {p : IccUnit 1 | p.val ≤ 1 / 2}
      (by simp) (fun {p} hp ↦ hp)
      (fun {p q} hp hq z hz ↦ by
        change z ∈ @NaryHyperAdd.haddN (IccUnit 1) m IccUnit.instNaryHyperAdd _ at hz
        rw [IccUnit.haddN_eq] at hz
        exact iccUnit_haddList_le_half _ (fun u hu ↦ by
          rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
          simp only [NaryHyper.pairPad_apply]; split_ifs <;> first | exact hp | exact hq | simp)
          z hz)
      (fun r {p} hp ↦ by
        change (CommKrasnerMnHyperring.nmulBin (n := n) r p).val ≤ 1 / 2
        rw [IccUnit.nmulBin_eq, IccUnit.val_mul_one]
        exact (mul_le_of_le_one_left p.nonneg r.le_bound).trans hp)
  have h1not : (1 : IccUnit 1) ∉ A := fun h1 ↦ by
    change (1 : IccUnit 1).val ≤ 1 / 2 at h1; rw [IccUnit.val_one] at h1; norm_num at h1
  have hnt : Nontrivial (HyperQuotient A) := ⟨0, 1, fun h01 ↦ by
    rw [← HyperQuotient.mk_one, eq_comm, HyperQuotient.mk_eq_zero_iff] at h01; exact h1not h01⟩
  refine ⟨IccUnit 1, inferInstance, A, fun hbot ↦ ?_,
    NaryHyperideal.ne_top_iff_one_notMem.mpr h1not, hnt, ?_⟩
  · have hhalf : IccUnit.ofReal 1 (1 / 2) (by norm_num) (by norm_num) ∈ A := by
      change (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl
    rw [hbot, NaryHyperideal.mem_bot] at hhalf
    have hv : (1 / 2 : ℝ) = 0 := congrArg IccUnit.val hhalf; norm_num at hv
  · have huniv : NaryHyperAdd.haddN (fun _ : Fin m ↦ (1 : HyperQuotient A)) = Set.univ := by
      rw [show (fun _ : Fin m ↦ (1 : HyperQuotient A)) =
          fun _ ↦ HyperQuotient.mk A (1 : IccUnit 1) from rfl,
        HyperQuotient.haddN_mk, IccUnit.haddN_const_one]
      exact Set.image_univ_of_surjective (HyperQuotient.mk_surjective A)
    rw [huniv]; obtain ⟨q₀, q₁, hne⟩ := hnt; exact ⟨q₀, Set.mem_univ q₀, q₁, Set.mem_univ q₁, hne⟩

/-- Genuinely multivalued quotient radical expansion witness for all `m, n ≥ 2`: in the
binary-lifted sign hyperring `NatSignHyper` modulo the hyperideal `A = {x | 4 ∣ x.val}`,
`haddN (pairPad 0 1 1)` is nontrivial and `(rad.quotient A) ⊥` contains the nonzero class
`mkHom A ⟨2⟩` while excluding `1`, so `(rad.quotient A) ⊥ ≠ ⊥` and `(rad.quotient A) ⊥ ≠ ⊤`. -/
theorem exists_multivalued_quotient_rad_nontrivial (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (A : NaryHyperideal G m n),
      (∃ v : Fin m → G, (NaryHyperAdd.haddN v).Nontrivial) ∧
        (HyperidealExpansion.rad G m n).quotient A ⊥ ≠ ⊥ ∧
        (HyperidealExpansion.rad G m n).quotient A ⊥ ≠ ⊤ := by
  let _ : CommKrasnerMnHyperring NatSignHyper m n :=
    CommKrasnerHyperring.toCommKrasnerMnHyperring NatSignHyper m n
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
  have h2rad : (⟨2⟩ : NatSignHyper) ∈ A.radical := by
    rw [NaryHyperideal.mem_radical_iff_exists_nmulPow]
    refine ⟨2, ?_⟩
    rw [hpow 2 2, hmemA]
    decide
  refine ⟨NatSignHyper, inferInstance, A,
    ⟨NaryHyper.pairPad (n := m) 0 1 1, by
      rw [CommKrasnerHyperring.toCommKrasnerMnHyperring_haddN_pairPad_eq]
      exact NatSignHyper.nontrivial_hadd_one_one⟩, ?_, ?_⟩
  · intro hbot
    have hmem :
        HyperQuotient.mkHom A ⟨2⟩ ∈ (HyperidealExpansion.rad NatSignHyper m n).quotient A ⊥ := by
      rw [HyperidealExpansion.quotient_bot, HyperidealExpansion.rad_apply]
      exact NaryHyperideal.mem_map_of_mem (HyperQuotient.mkHom_surjective A) h2rad
    rw [hbot, NaryHyperideal.mem_bot, HyperQuotient.mkHom_apply, HyperQuotient.mk_eq_zero_iff,
      hmemA] at hmem
    exact absurd hmem (by decide)
  · rw [HyperidealExpansion.quotient_bot, HyperidealExpansion.rad_apply,
      NaryHyperideal.map_mkHom_ne_top_iff (NaryHyperideal.le_radical A)]
    exact mt NaryHyperideal.radical_eq_top.mp
      (NaryHyperideal.ne_top_iff_one_notMem.mpr (by rw [hmemA, NatSignHyper.val_one]; decide))

end Witnesses
end NaryHyper

end
