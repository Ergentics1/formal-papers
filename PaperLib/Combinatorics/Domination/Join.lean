module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph

/-!
# Domination Numbers and Domination Polynomials of Complete Joins

Dominating sets, domination numbers, and domination polynomials for complete joins `G.join H`
on `V ⊕ W`, together with evaluations on disjoint unions of edges `cliqueUnion (fun _ : Fin l ↦ 2)`
and friendship graphs `SimpleGraph.friendshipGraph l = K_1 ∨ l K_2`.

## Main declarations

- **Dominating sets in complete joins**: `SimpleGraph.isDominatingSet_join_iff`,
  `SimpleGraph.isDominatingSet_join_disjSum_iff`,
  `SimpleGraph.isDominatingSet_join_iff_of_nonempty`,
  `SimpleGraph.isDominatingSet_join_disjSum_iff_of_nonempty`,
  `SimpleGraph.Iso.joinOfIsEmptyLeft`, `SimpleGraph.Iso.joinOfIsEmptyRight`.
- **Domination numbers of complete joins**: `SimpleGraph.dominationNumber_join_le_two`,
  `SimpleGraph.dominationNumber_join_eq_one_iff`,
  `SimpleGraph.dominationNumber_join_eq_two_iff`,
  `SimpleGraph.dominationNumber_join_eq_two_of_ne_one`.
- **Domination polynomials of complete joins**: `SimpleGraph.dominationPolynomial_join`,
  `SimpleGraph.dominationPolynomial_join_top_fin_one`,
  `SimpleGraph.dominationPolynomial_join_of_isEmpty_left`,
  `SimpleGraph.dominationPolynomial_join_of_isEmpty_right`.
- **Edge unions and friendship graphs**: `SimpleGraph.cliqueUnionTwoIsoSigmaGraph`,
  `SimpleGraph.dominationPolynomial_cliqueUnion_two`,
  `SimpleGraph.dominationPolynomial_friendshipGraph`.
- **Boundary cases and sharpness witnesses**:
  `SimpleGraph.dominationPolynomial_join_bot_empty_top_fin_two`,
  `SimpleGraph.dominationPolynomial_join_bot_empty_top_fin_two_ne`,
  `SimpleGraph.dominationPolynomial_friendshipGraph_zero`,
  `SimpleGraph.dominationPolynomial_friendshipGraph_zero_ne`,
  `SimpleGraph.dominationPolynomial_join_bot_fin_two_witness`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Dominating Sets in Complete Joins -/

section DominatingSets

variable {V W : Type*}

/-- A vertex set `S : Set (V ⊕ W)` dominates the complete join `G.join H` if and only if
either the right slice `Sum.inr ⁻¹' S` is nonempty or the left slice dominates `G`, and
symmetrically either `Sum.inl ⁻¹' S` is nonempty or the right slice dominates `H`. -/
@[simp]
theorem isDominatingSet_join_iff (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G.join H).IsDominatingSet S ↔
      ((Sum.inr ⁻¹' S).Nonempty ∨ G.IsDominatingSet (Sum.inl ⁻¹' S)) ∧
        ((Sum.inl ⁻¹' S).Nonempty ∨ H.IsDominatingSet (Sum.inr ⁻¹' S)) := by
  simp only [isDominatingSet_iff]
  constructor
  · intro h
    constructor
    · by_cases hR : (Sum.inr ⁻¹' S).Nonempty
      · exact Or.inl hR
      · refine Or.inr fun u ↦ ?_
        rcases h (.inl u) with hu | ⟨y, hy, hadj⟩
        · exact Or.inl hu
        · rcases y with v | w
          · exact Or.inr ⟨v, hy, join_adj_inl.mp hadj⟩
          · exact absurd ⟨w, hy⟩ hR
    · by_cases hL : (Sum.inl ⁻¹' S).Nonempty
      · exact Or.inl hL
      · refine Or.inr fun w ↦ ?_
        rcases h (.inr w) with hw | ⟨y, hy, hadj⟩
        · exact Or.inl hw
        · rcases y with v | w'
          · exact absurd ⟨v, hy⟩ hL
          · exact Or.inr ⟨w', hy, join_adj_inr.mp hadj⟩
  · rintro ⟨h1, h2⟩ (u | w)
    · rcases h1 with ⟨w, hw⟩ | hG
      · exact Or.inr ⟨.inr w, hw, join_adj_inl_inr u w⟩
      · rcases hG u with hu | ⟨v, hv, hadj⟩
        · exact Or.inl hu
        · exact Or.inr ⟨.inl v, hv, join_adj_inl.mpr hadj⟩
    · rcases h2 with ⟨v, hv⟩ | hH
      · exact Or.inr ⟨.inl v, hv, join_adj_inr_inl w v⟩
      · rcases hH w with hw | ⟨w', hw', hadj⟩
        · exact Or.inl hw
        · exact Or.inr ⟨.inr w', hw', join_adj_inr.mpr hadj⟩

private lemma preimage_inl_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by ext; simp

private lemma preimage_inr_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by ext; simp

/-- A disjoint-sum finset `s.disjSum t` dominates `G.join H` iff `t.Nonempty ∨ G.IsDominatingSet s`
and `s.Nonempty ∨ H.IsDominatingSet t`. -/
lemma isDominatingSet_join_disjSum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Finset V) (t : Finset W) :
    (G.join H).IsDominatingSet ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) ↔
      (t.Nonempty ∨ G.IsDominatingSet (s : Set V)) ∧
        (s.Nonempty ∨ H.IsDominatingSet (t : Set W)) := by
  rw [isDominatingSet_join_iff, preimage_inl_coe_disjSum, preimage_inr_coe_disjSum,
    Finset.coe_nonempty, Finset.coe_nonempty]

/-- When both vertex types `V` and `W` are nonempty, `S` dominates `G.join H` iff both slices are
nonempty, or `S` lies in `V` and dominates `G`, or `S` lies in `W` and dominates `H`. -/
theorem isDominatingSet_join_iff_of_nonempty [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G.join H).IsDominatingSet S ↔
      ((Sum.inl ⁻¹' S).Nonempty ∧ (Sum.inr ⁻¹' S).Nonempty) ∨
        (Sum.inr ⁻¹' S = ∅ ∧ G.IsDominatingSet (Sum.inl ⁻¹' S)) ∨
        (Sum.inl ⁻¹' S = ∅ ∧ H.IsDominatingSet (Sum.inr ⁻¹' S)) := by
  rw [isDominatingSet_join_iff]
  set S₁ : Set V := Sum.inl ⁻¹' S
  set S₂ : Set W := Sum.inr ⁻¹' S
  by_cases h1 : S₁.Nonempty <;> by_cases h2 : S₂.Nonempty
  · simp [h1, h2]
  · rw [Set.not_nonempty_iff_eq_empty] at h2
    simp [h1, h2]
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    simp [h1, h2]
  · rw [Set.not_nonempty_iff_eq_empty] at h1 h2
    simp [h1, h2, isDominatingSet_empty_iff, not_isEmpty_of_nonempty]

/-- Finset form of `SimpleGraph.isDominatingSet_join_iff_of_nonempty`. -/
lemma isDominatingSet_join_disjSum_iff_of_nonempty [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (s : Finset V) (t : Finset W) :
    (G.join H).IsDominatingSet ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) ↔
      (s.Nonempty ∧ t.Nonempty) ∨
        (t = ∅ ∧ G.IsDominatingSet (s : Set V)) ∨
        (s = ∅ ∧ H.IsDominatingSet (t : Set W)) := by
  rw [isDominatingSet_join_iff_of_nonempty, preimage_inl_coe_disjSum, preimage_inr_coe_disjSum,
    Finset.coe_nonempty, Finset.coe_nonempty, Finset.coe_eq_empty, Finset.coe_eq_empty]

/-- When the left vertex type `V` is empty, `G.join H` is canonically isomorphic to `H`. -/
def Iso.joinOfIsEmptyLeft [IsEmpty V] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.join H ≃g H where
  toFun
    | .inl u => isEmptyElim u
    | .inr w => w
  invFun := Sum.inr
  left_inv
    | .inl u => isEmptyElim u
    | .inr _ => rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | w
    · exact isEmptyElim u
    · rcases y with v | w'
      · exact isEmptyElim v
      · simp

@[simp]
lemma Iso.joinOfIsEmptyLeft_apply_inr [IsEmpty V] (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) : (Iso.joinOfIsEmptyLeft G H) (.inr w) = w := rfl

@[simp]
lemma Iso.joinOfIsEmptyLeft_symm_apply [IsEmpty V] (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) : (Iso.joinOfIsEmptyLeft G H).symm w = .inr w := rfl

/-- When the right vertex type `W` is empty, `G.join H` is canonically isomorphic to `G`. -/
def Iso.joinOfIsEmptyRight [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.join H ≃g G where
  toFun
    | .inl u => u
    | .inr w => isEmptyElim w
  invFun := Sum.inl
  left_inv
    | .inl _ => rfl
    | .inr w => isEmptyElim w
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | w
    · rcases y with v | w'
      · simp
      · exact isEmptyElim w'
    · exact isEmptyElim w

@[simp]
lemma Iso.joinOfIsEmptyRight_apply_inl [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) : (Iso.joinOfIsEmptyRight G H) (.inl u) = u := rfl

@[simp]
lemma Iso.joinOfIsEmptyRight_symm_apply [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) : (Iso.joinOfIsEmptyRight G H).symm u = .inl u := rfl

end DominatingSets

/-! ### 2. Domination Numbers of Complete Joins -/

section DominationNumber

variable {V W : Type*}

/-- Every complete join of two nonempty finite graphs has domination number at most `2`. -/
theorem dominationNumber_join_le_two [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).dominationNumber ≤ 2 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w⟩ := ‹Nonempty W›
  have hdom :
      (G.join H).IsDominatingSet
        ((({v} : Finset V).disjSum ({w} : Finset W) : Finset (V ⊕ W)) : Set (V ⊕ W)) :=
    (G.isDominatingSet_join_disjSum_iff H {v} {w}).mpr
      ⟨Or.inl (Finset.singleton_nonempty w), Or.inl (Finset.singleton_nonempty v)⟩
  exact ((G.join H).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by simp)

private lemma dominationNumber_join_eq_one_of_left [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.dominationNumber = 1) :
    (G.join H).dominationNumber = 1 := by
  obtain ⟨s, hs, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [hG] at hcard
  have hs_ne : s.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
  have : Nonempty (V ⊕ W) := ⟨.inl hs_ne.choose⟩
  have hdom :
      (G.join H).IsDominatingSet ((s.disjSum (∅ : Finset W) : Finset (V ⊕ W)) : Set (V ⊕ W)) :=
    (G.isDominatingSet_join_disjSum_iff H s ∅).mpr ⟨Or.inr hs, Or.inl hs_ne⟩
  refine le_antisymm ?_ (G.join H).one_le_dominationNumber_of_nonempty
  exact ((G.join H).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by simp [hcard])

/-- A complete join `G.join H` has domination number `1` if and only if at least one of `G` or
`H` has domination number `1`. -/
theorem dominationNumber_join_eq_one_iff [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).dominationNumber = 1 ↔ G.dominationNumber = 1 ∨ H.dominationNumber = 1 := by
  constructor
  · intro h1
    obtain ⟨S, hS, hcard⟩ := (G.join H).exists_isDominatingSet_card_eq_dominationNumber
    rw [h1] at hcard
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    have hjoin := (G.isDominatingSet_join_iff H (({x} : Finset (V ⊕ W)) : Set (V ⊕ W))).mp hS
    rcases x with u | w
    · have : Nonempty V := ⟨u⟩
      have hu_pre :
          Sum.inl ⁻¹' (({Sum.inl u} : Finset (V ⊕ W)) : Set (V ⊕ W)) =
            (({u} : Finset V) : Set V) := by
        ext; simp
      have hw_pre :
          Sum.inr ⁻¹' (({Sum.inl u} : Finset (V ⊕ W)) : Set (V ⊕ W)) = ∅ := by
        ext; simp
      rw [hu_pre, hw_pre] at hjoin
      have hG : G.IsDominatingSet (({u} : Finset V) : Set V) := hjoin.1.resolve_left (by simp)
      exact Or.inl <| le_antisymm
        ((G.dominationNumber_le_of_isDominatingSet hG).trans_eq (Finset.card_singleton u))
        G.one_le_dominationNumber_of_nonempty
    · have : Nonempty W := ⟨w⟩
      have hu_pre :
          Sum.inl ⁻¹' (({Sum.inr w} : Finset (V ⊕ W)) : Set (V ⊕ W)) = ∅ := by
        ext; simp
      have hw_pre :
          Sum.inr ⁻¹' (({Sum.inr w} : Finset (V ⊕ W)) : Set (V ⊕ W)) =
            (({w} : Finset W) : Set W) := by
        ext; simp
      rw [hu_pre, hw_pre] at hjoin
      have hH : H.IsDominatingSet (({w} : Finset W) : Set W) := hjoin.2.resolve_left (by simp)
      exact Or.inr <| le_antisymm
        ((H.dominationNumber_le_of_isDominatingSet hH).trans_eq (Finset.card_singleton w))
        H.one_le_dominationNumber_of_nonempty
  · rintro (hG | hH)
    · exact dominationNumber_join_eq_one_of_left G H hG
    · rw [(Iso.joinComm (G := G) (H := H)).dominationNumber_eq]
      exact dominationNumber_join_eq_one_of_left H G hH

/-- For nonempty finite graphs `G` and `H`, `(G.join H).dominationNumber = 2` iff neither `G`
nor `H` has domination number `1`. -/
theorem dominationNumber_join_eq_two_iff [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).dominationNumber = 2 ↔ G.dominationNumber ≠ 1 ∧ H.dominationNumber ≠ 1 := by
  have h1 : 1 ≤ (G.join H).dominationNumber := (G.join H).one_le_dominationNumber_of_nonempty
  have h2 : (G.join H).dominationNumber ≤ 2 := G.dominationNumber_join_le_two H
  rw [← not_or, ← G.dominationNumber_join_eq_one_iff H]
  omega

/-- If neither nonempty finite graph `G` nor `H` has domination number `1`, then `G.join H` has
domination number `2`. -/
theorem dominationNumber_join_eq_two_of_ne_one [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : G.dominationNumber ≠ 1) (hH : H.dominationNumber ≠ 1) :
    (G.join H).dominationNumber = 2 :=
  (G.dominationNumber_join_eq_two_iff H).mpr ⟨hG, hH⟩

end DominationNumber

/-! ### 3. Domination Polynomials of Complete Joins -/

section DominationPolynomial

variable {V W : Type*}

private lemma sum_finset_X_pow_card (α : Type*) [Fintype α] :
    ∑ s : Finset α, (Polynomial.X : Polynomial ℤ) ^ s.card =
      (1 + Polynomial.X) ^ Fintype.card α := by
  classical
  have hprod := Finset.prod_one_add (s := (Finset.univ : Finset α))
    (f := fun _ ↦ (Polynomial.X : Polynomial ℤ))
  simpa [Finset.prod_const, Finset.card_univ] using hprod.symm

private lemma sum_nonempty_finset_X_pow_card (α : Type*) [Fintype α] :
    ∑ s : Finset α, (if s.Nonempty then (Polynomial.X : Polynomial ℤ) ^ s.card else 0) =
      (1 + Polynomial.X) ^ Fintype.card α - 1 := by
  classical
  have hsplit : ∑ s : Finset α, (Polynomial.X : Polynomial ℤ) ^ s.card =
      1 + ∑ s : Finset α,
        (if s.Nonempty then (Polynomial.X : Polynomial ℤ) ^ s.card else 0) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun s : Finset α ↦ (Polynomial.X : Polynomial ℤ) ^ s.card) (Finset.mem_univ ∅)]
    simp only [Finset.card_empty, pow_zero]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s
    simp [Finset.nonempty_iff_ne_empty]
  rw [sum_finset_X_pow_card] at hsplit
  exact eq_sub_of_add_eq' hsplit.symm

private lemma dominationPolynomial_eq_sum_univ_ite [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun S : Finset V ↦ G.IsDominatingSet (S : Set V)] :
    G.dominationPolynomial =
      ∑ S : Finset V, if G.IsDominatingSet (S : Set V) then Polynomial.X ^ S.card else 0 := by
  rw [G.dominationPolynomial_eq_sum_dominatingFinsets, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp

private lemma sum_finset_sum_equiv [Fintype V] [Fintype W] (f : Finset (V ⊕ W) → Polynomial ℤ) :
    ∑ S : Finset (V ⊕ W), f S = ∑ s : Finset V, ∑ t : Finset W, f (s.disjSum t) := by
  let e : Finset V × Finset W ≃ Finset (V ⊕ W) :=
    { toFun := fun p ↦ p.1.disjSum p.2
      invFun := fun S ↦ (S.toLeft, S.toRight)
      left_inv := fun _ ↦ Prod.ext Finset.toLeft_disjSum Finset.toRight_disjSum
      right_inv := fun _ ↦ Finset.toLeft_disjSum_toRight }
  calc ∑ S : Finset (V ⊕ W), f S
      = ∑ p : Finset V × Finset W, f (p.1.disjSum p.2) :=
        Fintype.sum_equiv e.symm f _ fun S ↦ by simp [e, Finset.toLeft_disjSum_toRight]
    _ = ∑ s : Finset V, ∑ t : Finset W, f (s.disjSum t) := Fintype.sum_prod_type _

/-- **Domination polynomial of a complete join**: for nonempty finite graphs `G` and `H`,
$$D(G \vee H, x) = \bigl((1 + x)^{|V|} - 1\bigr)\bigl((1 + x)^{|W|} - 1\bigr)
  + D(G, x) + D(H, x).$$ -/
theorem dominationPolynomial_join [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).dominationPolynomial =
      ((1 + Polynomial.X) ^ Fintype.card V - 1) *
        ((1 + Polynomial.X) ^ Fintype.card W - 1) +
        G.dominationPolynomial + H.dominationPolynomial := by
  classical
  rw [dominationPolynomial_eq_sum_univ_ite, sum_finset_sum_equiv]
  have hterm (s : Finset V) (t : Finset W) :
      (if (G.join H).IsDominatingSet ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W))
        then (Polynomial.X : Polynomial ℤ) ^ (s.disjSum t).card else 0) =
      (if s.Nonempty then Polynomial.X ^ s.card else 0) *
        (if t.Nonempty then Polynomial.X ^ t.card else 0) +
      (if t = ∅ ∧ G.IsDominatingSet (s : Set V) then Polynomial.X ^ s.card else 0) +
      (if s = ∅ ∧ H.IsDominatingSet (t : Set W) then Polynomial.X ^ t.card else 0) := by
    simp only [isDominatingSet_join_disjSum_iff_of_nonempty]
    by_cases hs : s.Nonempty <;> by_cases ht : t.Nonempty
    · have hs0 : s ≠ ∅ := hs.ne_empty
      have ht0 : t ≠ ∅ := ht.ne_empty
      simp [hs, ht, hs0, ht0, Finset.card_disjSum, pow_add]
    · have hs0 : s ≠ ∅ := hs.ne_empty
      rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simp [hs, hs0]
    · have ht0 : t ≠ ∅ := ht.ne_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp [ht, ht0]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs ht
      subst hs; subst ht
      simp [isDominatingSet_empty_iff, not_isEmpty_of_nonempty]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum1 :
      ∑ s : Finset V, ∑ t : Finset W,
        (if s.Nonempty then (Polynomial.X : Polynomial ℤ) ^ s.card else 0) *
          (if t.Nonempty then Polynomial.X ^ t.card else 0) =
      ((1 + Polynomial.X) ^ Fintype.card V - 1) *
        ((1 + Polynomial.X) ^ Fintype.card W - 1) := by
    rw [← Fintype.sum_mul_sum, sum_nonempty_finset_X_pow_card, sum_nonempty_finset_X_pow_card]
  have hsum2 :
      ∑ s : Finset V, ∑ t : Finset W,
        (if t = ∅ ∧ G.IsDominatingSet (s : Set V)
          then (Polynomial.X : Polynomial ℤ) ^ s.card else 0) =
      G.dominationPolynomial := by
    rw [dominationPolynomial_eq_sum_univ_ite]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [ite_and]
  have hsum3 :
      ∑ s : Finset V, ∑ t : Finset W,
        (if s = ∅ ∧ H.IsDominatingSet (t : Set W)
          then (Polynomial.X : Polynomial ℤ) ^ t.card else 0) =
      H.dominationPolynomial := by
    rw [Finset.sum_comm, dominationPolynomial_eq_sum_univ_ite]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [ite_and]
  rw [hsum1, hsum2, hsum3]

private lemma dominationPolynomial_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).dominationPolynomial = Polynomial.X := by
  convert dominationPolynomial_of_unique (⊤ : SimpleGraph (Fin 1))

/-- Domination polynomial of the cone $K_1 \vee H$ over any nonempty finite graph `H`:
$$D(K_1 \vee H, x) = x (1 + x)^{|W|} + D(H, x).$$ -/
theorem dominationPolynomial_join_top_fin_one [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    ((⊤ : SimpleGraph (Fin 1)).join H).dominationPolynomial =
      Polynomial.X * (1 + Polynomial.X) ^ Fintype.card W + H.dominationPolynomial := by
  rw [dominationPolynomial_join, Fintype.card_fin, dominationPolynomial_top_fin_one]
  ring

/-- When `V` is empty, `D(G.join H, x) = D(H, x)`. -/
@[simp]
lemma dominationPolynomial_join_of_isEmpty_left [Fintype V] [IsEmpty V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).dominationPolynomial = H.dominationPolynomial :=
  (Iso.joinOfIsEmptyLeft G H).dominationPolynomial_eq

/-- When `W` is empty, `D(G.join H, x) = D(G, x)`. -/
@[simp]
lemma dominationPolynomial_join_of_isEmpty_right [Fintype V] [Fintype W] [IsEmpty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).dominationPolynomial = G.dominationPolynomial :=
  (Iso.joinOfIsEmptyRight G H).dominationPolynomial_eq

end DominationPolynomial

/-! ### 4. Disjoint Unions of Edges and Friendship Graphs -/

section Friendship

/-- Canonical graph isomorphism identifying the disjoint union of `l` edges
`cliqueUnion (fun _ : Fin l ↦ 2)` with the indexed disjoint union of `l` copies of $K_2$. -/
def cliqueUnionTwoIsoSigmaGraph (l : ℕ) :
    cliqueUnion (fun _ : Fin l ↦ 2) ≃g sigmaGraph (fun _ : Fin l ↦ (⊤ : SimpleGraph (Fin 2))) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, sigmaGraph_adj_of_fst_ne]

@[simp]
lemma cliqueUnionTwoIsoSigmaGraph_apply (l : ℕ) (x : Σ _ : Fin l, Fin 2) :
    cliqueUnionTwoIsoSigmaGraph l x = x := rfl

@[simp]
lemma cliqueUnionTwoIsoSigmaGraph_symm_apply (l : ℕ) (x : Σ _ : Fin l, Fin 2) :
    (cliqueUnionTwoIsoSigmaGraph l).symm x = x := rfl

/-- The domination polynomial of `l` disjoint edges $\ell K_2$ is $(2x + x^2)^l$. -/
theorem dominationPolynomial_cliqueUnion_two (l : ℕ) :
    (cliqueUnion (fun _ : Fin l ↦ 2)).dominationPolynomial =
      (2 * Polynomial.X + Polynomial.X ^ 2) ^ l := by
  rw [(cliqueUnionTwoIsoSigmaGraph l).dominationPolynomial_eq, dominationPolynomial_sigmaGraph,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, dominationPolynomial_top_fin_two,
    add_comm (Polynomial.X ^ 2) (2 * Polynomial.X)]

/-- **Domination polynomial of the friendship graph** $F_\ell = K_1 \vee \ell K_2$ for `l ≥ 1`:
$$D(F_\ell, x) = (2x + x^2)^\ell + x(1 + x)^{2\ell}.$$ -/
theorem dominationPolynomial_friendshipGraph {l : ℕ} (hl : 1 ≤ l) :
    (friendshipGraph l).dominationPolynomial =
      (2 * Polynomial.X + Polynomial.X ^ 2) ^ l + Polynomial.X * (1 + Polynomial.X) ^ (2 * l) := by
  have : Nonempty (Σ _ : Fin l, Fin 2) := ⟨⟨⟨0, hl⟩, 0⟩⟩
  rw [friendshipGraph_def, joinCliqueUnion_def, dominationPolynomial_join_top_fin_one,
    card_cliqueUnion_verts, dominationPolynomial_cliqueUnion_two]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [mul_comm l 2, add_comm]

end Friendship

/-! ### 5. Boundary Cases and Sharpness Witnesses -/

section Witnesses

/-- Boundary evaluation on an empty left factor:
`((⊥ : SimpleGraph Empty).join (⊤ : SimpleGraph (Fin 2))).dominationPolynomial = x^2 + 2x`. -/
theorem dominationPolynomial_join_bot_empty_top_fin_two :
    ((⊥ : SimpleGraph Empty).join (⊤ : SimpleGraph (Fin 2))).dominationPolynomial =
      Polynomial.X ^ 2 + 2 * Polynomial.X := by
  rw [dominationPolynomial_join_of_isEmpty_left, dominationPolynomial_top_fin_two]

/-- Sharpness witness for `[Nonempty V]` in `SimpleGraph.dominationPolynomial_join`:
on `(⊥ : SimpleGraph Empty).join (⊤ : SimpleGraph (Fin 2))`, the join domination polynomial
`x^2 + 2x` differs from the nonempty formula `((1 + x)^0 - 1)((1 + x)^2 - 1) + 1 + (x^2 + 2x)`
at constant term (`0 ≠ 1`). -/
theorem dominationPolynomial_join_bot_empty_top_fin_two_ne :
    ((⊥ : SimpleGraph Empty).join (⊤ : SimpleGraph (Fin 2))).dominationPolynomial ≠
      ((1 + Polynomial.X) ^ Fintype.card Empty - 1) *
        ((1 + Polynomial.X) ^ Fintype.card (Fin 2) - 1) +
        (⊥ : SimpleGraph Empty).dominationPolynomial +
        (⊤ : SimpleGraph (Fin 2)).dominationPolynomial := by
  rw [dominationPolynomial_join_bot_empty_top_fin_two, Fintype.card_empty, pow_zero, sub_self,
    zero_mul, zero_add, dominationPolynomial_of_isEmpty, dominationPolynomial_top_fin_two]
  intro heq
  have h0 := congrArg (Polynomial.eval 0) heq
  simp at h0

/-- Boundary evaluation at `l = 0`: `(friendshipGraph 0).dominationPolynomial = x`, since
`friendshipGraph 0 ≃g K_1`. -/
theorem dominationPolynomial_friendshipGraph_zero :
    (friendshipGraph 0).dominationPolynomial = Polynomial.X := by
  rw [friendshipGraphZeroIsoTopOne.dominationPolynomial_eq, dominationPolynomial_top_fin_one]

/-- Sharpness witness for `1 ≤ l` in `SimpleGraph.dominationPolynomial_friendshipGraph`: at `l = 0`,
`D(F_0, x) = x ≠ 1 + x = (2x + x^2)^0 + x(1 + x)^0`. -/
theorem dominationPolynomial_friendshipGraph_zero_ne :
    (friendshipGraph 0).dominationPolynomial ≠
      (2 * Polynomial.X + Polynomial.X ^ 2) ^ 0 + Polynomial.X * (1 + Polynomial.X) ^ (2 * 0) := by
  rw [dominationPolynomial_friendshipGraph_zero]
  intro heq
  have h0 := congrArg (Polynomial.eval 0) heq
  simp at h0

/-- Concrete `[Nontrivial]` witness for `dominationNumber_join_eq_two_of_ne_one` and
`dominationPolynomial_join` on $C_4 \cong \overline{K_2} \vee \overline{K_2}$: its domination
number is `2` and its domination polynomial is `x^4 + 4x^3 + 6x^2`. -/
theorem dominationPolynomial_join_bot_fin_two_witness :
    let G := (⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))
    G.dominationNumber = 2 ∧
      G.dominationPolynomial =
        Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 := by
  intro G
  have hne : (⊥ : SimpleGraph (Fin 2)).dominationNumber ≠ 1 := by
    rw [dominationNumber_bot_fin_two]
    decide
  refine ⟨dominationNumber_join_eq_two_of_ne_one _ _ hne hne, ?_⟩
  rw [dominationPolynomial_join, Fintype.card_fin, dominationPolynomial_bot_fin_two]
  ring

end Witnesses

end SimpleGraph
