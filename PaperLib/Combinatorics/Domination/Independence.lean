module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
public import PaperLib.Combinatorics.SimpleGraph.CoreOps.NamedFamilies
public import PaperLib.Combinatorics.SimpleGraph.IndependenceRecurrence
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.PathCover.Neighborhood
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.FieldTheory.Separable

/-!
# Independence Polynomials, Hoede–Li Recurrences, and Cycle Roots

Theory of the graph independence polynomial $I(G, x) = \sum_{k \ge 0} i_k(G) x^k$
(`SimpleGraph.independencePolynomial`) on `SimpleGraph`: connected-component factorization,
low-degree coefficients ($i_0, i_1, i_2, i_3$), degree and leading coefficient, Hoede–Li (1994)
vertex and edge deletion recurrences, Hopkins–Staton (1984) formulas for paths and cycles, the
Chebyshev bridge (`S`, `C`), Alikhani–Peng (2011) cycle roots and $\mathbb{Q}$-squarefreeness,
non-vanishing at $-1$, $-1/3$, $-1/2$, and concrete witnesses.

## Main declarations

- **Factorization**: `SimpleGraph.independencePolynomial_sigmaGraph`,
  `SimpleGraph.independencePolynomial_eq_prod_connectedComponents`,
  `SimpleGraph.independencePolynomial_eq_prod_toSimpleGraph`.
- **Coefficients & degree**: `SimpleGraph.coeff_independencePolynomial_nonneg`,
  `SimpleGraph.coeff_zero_independencePolynomial`, `PaperLib.SimpleGraph.indepSetCount_one`,
  `SimpleGraph.coeff_one_independencePolynomial`, `SimpleGraph.indepSetCount_two_eq`,
  `SimpleGraph.intCast_indepSetCount_two_eq`, `SimpleGraph.coeff_two_independencePolynomial`,
  `SimpleGraph.indepSetCount_three_eq`, `SimpleGraph.coeff_three_independencePolynomial`,
  `PaperLib.SimpleGraph.indepSetCount_indepNum_pos`,
  `PaperLib.SimpleGraph.indepSetCount_eq_zero_of_indepNum_lt`,
  `SimpleGraph.natDegree_independencePolynomial`, `SimpleGraph.leadingCoeff_independencePolynomial`,
  `SimpleGraph.leadingCoeff_independencePolynomial_pos`,
  `PaperLib.SimpleGraph.independencePolynomial_ne_zero`.
- **Hoede–Li**:
  `PaperLib.SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood`,
  `SimpleGraph.independencePolynomial_eq_deleteEdges_sub_X_sq_mul`.
- **Paths & cycles**: `SimpleGraph.independencePolynomial_pathGraph_zero`,
  `SimpleGraph.independencePolynomial_pathGraph_one`,
  `SimpleGraph.independencePolynomial_pathGraph_succ_succ`,
  `SimpleGraph.independencePolynomial_cycleGraph_eq_pathGraph`,
  `PaperLib.SimpleGraph.indepSetCount_pathGraph`, `SimpleGraph.indepSetCount_pathGraph_of_pos`,
  `SimpleGraph.indepSetCount_pathGraph_of_le`, `SimpleGraph.indepSetCount_cycleGraph_mul`,
  `SimpleGraph.indepSetCount_cycleGraph`, `SimpleGraph.indepNum_pathGraph`,
  `SimpleGraph.indepNum_cycleGraph`, `SimpleGraph.leadingCoeff_independencePolynomial_pathGraph`,
  `SimpleGraph.leadingCoeff_independencePolynomial_cycleGraph`.
- **Chebyshev & cycle roots**: `SimpleGraph.aeval_neg_inv_sq_independencePolynomial_pathGraph`,
  `SimpleGraph.aeval_neg_inv_sq_independencePolynomial_cycleGraph`, `SimpleGraph.cycleRoot`,
  `SimpleGraph.cycleRoot_def`, `SimpleGraph.cycleRoot_lt_zero`,
  `SimpleGraph.strictAntiOn_cycleRoot`, `SimpleGraph.aeval_cycleRoot_cycleGraph`,
  `SimpleGraph.mem_rootSet_independencePolynomial_cycleGraph_iff`,
  `SimpleGraph.mem_rootSet_complex_independencePolynomial_cycleGraph_iff`,
  `SimpleGraph.squarefree_map_rat_independencePolynomial_cycleGraph`,
  `SimpleGraph.eval_neg_one_independencePolynomial_cycleGraph_ne_zero`,
  `SimpleGraph.aeval_neg_one_independencePolynomial_cycleGraph_ne_zero`,
  `SimpleGraph.aeval_neg_one_div_three_cycleGraph_ne_zero_of_even`,
  `SimpleGraph.aeval_neg_one_div_two_cycleGraph_ne_zero_of_odd`.
- **Witnesses**: `SimpleGraph.independencePolynomial_pathGraph_three`,
  `SimpleGraph.independencePolynomial_cycleGraph_three`,
  `SimpleGraph.independencePolynomial_cycleGraph_four`,
  `SimpleGraph.independencePolynomial_cycleGraph_five`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Connected-Component Factorization -/

section Factorization

/-- The independence polynomial is multiplicative over finite indexed disjoint unions:
$I(\bigsqcup_i G_i, x) = \prod_i I(G_i, x)$. -/
theorem independencePolynomial_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).independencePolynomial = ∏ i : ι, (G i).independencePolynomial := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (U : α → Type _) [∀ i, Fintype (U i)] (H : ∀ i, SimpleGraph (U i)),
        (sigmaGraph H).independencePolynomial = ∏ i : α, (H i).independencePolynomial)
    ?_ ?_ ?_ ι W G
  · intro α β _ e ih U _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := (sigmaGraphCongrIso e fun i ↦
      (Iso.refl : H (e i) ≃g H (e i))).independencePolynomial_eq
    rw [← heq, ih (fun i ↦ U (e i)) (fun i ↦ H (e i))]
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  · intro U _ H
    simp
  · intro α _ ih U _ H
    rw [(sigmaGraphOptionIso H).independencePolynomial_eq, independencePolynomial_sum,
      ih (fun i ↦ U (some i)) (fun i ↦ H (some i)), Fintype.prod_option]

/-- The independence polynomial of a finite graph equals the product of the independence
polynomials of its connected components. -/
theorem independencePolynomial_eq_prod_connectedComponents {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.independencePolynomial =
      ∏ c : G.ConnectedComponent, (G.induce c.supp).independencePolynomial := by
  rw [G.connectedComponentSigmaIso.independencePolynomial_eq, independencePolynomial_sigmaGraph]
  rfl

/-- Connected-component factorization of the independence polynomial stated via
`ConnectedComponent.toSimpleGraph`. -/
theorem independencePolynomial_eq_prod_toSimpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c] :
    G.independencePolynomial =
      ∏ c : G.ConnectedComponent, c.toSimpleGraph.independencePolynomial := by
  rw [G.connectedComponentSigmaIso.independencePolynomial_eq, independencePolynomial_sigmaGraph]

end Factorization

/-! ### 2. Low-Degree Coefficients, Independence Number, and Leading Coefficient -/

section CoefficientsAndDegree

variable {V : Type*}

/-- Every coefficient of `SimpleGraph.independencePolynomial` is nonnegative. -/
theorem coeff_independencePolynomial_nonneg [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ G.independencePolynomial.coeff k := by
  rw [coeff_independencePolynomial G k]
  exact Int.natCast_nonneg _

/-- The constant coefficient of `SimpleGraph.independencePolynomial` is `1`. -/
theorem coeff_zero_independencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial.coeff 0 = 1 := by
  rw [coeff_independencePolynomial G 0, G.indepSetCount_zero, Nat.cast_one]

/-- The linear coefficient of `SimpleGraph.independencePolynomial` is $|V|$. -/
theorem coeff_one_independencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial.coeff 1 = (Fintype.card V : ℤ) := by
  rw [coeff_independencePolynomial G 1, indepSetCount_one G, Nat.card_eq_fintype_card]

private lemma sym2_toFinset_injOn_edgeFinset [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : Set.InjOn (Sym2.toFinset : Sym2 V → Finset V) G.edgeFinset := by
  intro e₁ he₁ e₂ he₂ h
  have he1' : e₁ ∈ G.edgeSet := mem_edgeFinset.mp (Finset.mem_coe.mp he₁)
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have hab : a ≠ b := (he1' : G.Adj a b).ne
  have ha : a ∈ ({c, d} : Finset V) := by simpa [h] using (by simp : a ∈ s(a, b).toFinset)
  have hb : b ∈ ({c, d} : Finset V) := by simpa [h] using (by simp : b ∈ s(a, b).toFinset)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl hab | rfl | exact Sym2.eq_swap

/-- The number of 2-element independent sets is $\binom{|V|}{2} - |E(G)|$. -/
theorem indepSetCount_two_eq [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.nIndepSetCount 2 = (Fintype.card V).choose 2 - G.edgeFinset.card := by
  classical
  rw [indepSetCount_eq_card_indepSetFinset]
  let P2 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 2
  have hpart := Finset.card_filter_add_card_filter_not (s := P2)
    (fun I : Finset V ↦ G.IsIndepSet (I : Set V))
  have hind : P2.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V)) = G.indepSetFinset 2 := by
    ext I; simp [P2, mem_indepSetFinset_iff, isNIndepSet_iff, Finset.mem_powersetCard, and_comm]
  have hedge : (P2.filter fun I : Finset V ↦ ¬ G.IsIndepSet (I : Set V)).card =
      G.edgeFinset.card := by
    refine (Finset.card_bij (fun e _ ↦ e.toFinset) (fun e he ↦ ?_)
      (fun e₁ he₁ e₂ he₂ h ↦ sym2_toFinset_injOn_edgeFinset G he₁ he₂ h) (fun I hI ↦ ?_)).symm
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, G.card_toFinset_mem_edgeFinset ⟨e, he⟩⟩, fun hindI ↦ ?_⟩
      have hed : e ∈ G.edgeSet := mem_edgeFinset.mp he
      induction e using Sym2.ind with | _ a b =>
      exact hindI (by simp) (by simp) (hed : G.Adj a b).ne hed
    · rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hI.1.2
      have hadj : G.Adj a b := by
        by_contra hnot
        refine hI.2 fun x hx y hy hxy hadj' ↦ ?_
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact hxy rfl | exact hnot hadj' | exact hnot hadj'.symm
      exact ⟨s(a, b), mem_edgeFinset.mpr hadj, by ext; simp⟩
  rw [hind, hedge, Finset.card_powersetCard, Finset.card_univ] at hpart; omega

/-- Integer-cast form of `indepSetCount_two_eq`:
$(i_2(G) : \mathbb{Z}) = \binom{|V|}{2} - |E(G)|$. -/
theorem intCast_indepSetCount_two_eq [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    (G.nIndepSetCount 2 : ℤ) = ((Fintype.card V).choose 2 : ℤ) - (G.edgeFinset.card : ℤ) := by
  rw [G.indepSetCount_two_eq]
  have hle : G.edgeFinset.card ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
  omega

/-- The quadratic coefficient of `SimpleGraph.independencePolynomial` is
$\binom{|V|}{2} - |E(G)|$. -/
theorem coeff_two_independencePolynomial [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.independencePolynomial.coeff 2 =
      ((Fintype.card V).choose 2 : ℤ) - (G.edgeFinset.card : ℤ) := by
  rw [coeff_independencePolynomial G 2, G.intCast_indepSetCount_two_eq]

private lemma card_powersetCard_three_filter_edge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (((Finset.univ : Finset V).powersetCard 3).filter (fun S ↦ e.toFinset ⊆ S)).card =
      Fintype.card V - 2 := by
  have he2 : e.toFinset.card = 2 := G.card_toFinset_mem_edgeFinset ⟨e, he⟩
  rw [← show ((Finset.univ \ e.toFinset).powersetCard 1).card = Fintype.card V - 2 by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, he2, Nat.choose_one_right]]
  refine Finset.card_bij (fun S _ ↦ S \ e.toFinset) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_)
    (fun T hT ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, he2]⟩
  · rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
      ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2, h]
  · rw [Finset.mem_powersetCard] at hT; obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hT.2
    have hwT : w ∉ e.toFinset := (Finset.mem_sdiff.mp (hT.1 (Finset.mem_singleton_self w))).2
    refine ⟨insert w e.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hwT, he2]⟩,
      Finset.subset_insert w _⟩, Finset.ext fun x ↦ ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.elim id fun h ↦ absurd h hne, fun hx ↦ ⟨Or.inl hx, hx ▸ hwT⟩⟩

private lemma sum_choose_two_edgesIn_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard 3,
        (G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S)).card.choose 2 =
      ∑ v : V, (G.degree v).choose 2 := by
  let P3 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 3
  let edgesIn (S : Finset V) := G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S)
  rw [show ∑ S ∈ P3, (edgesIn S).card.choose 2 =
        (P3.sigma fun S ↦ (edgesIn S).powersetCard 2).card by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_powersetCard _ _).symm,
    show ∑ v : V, (G.degree v).choose 2 =
        ((Finset.univ : Finset V).sigma fun v ↦ (G.neighborFinset v).powersetCard 2).card by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [Finset.card_powersetCard, card_neighborFinset_eq_degree]]
  refine (Finset.card_bij
    (fun ⟨v, W⟩ _ ↦ ⟨insert v W, W.image fun w ↦ s(v, w)⟩) ?_ ?_ ?_).symm
  · rintro ⟨v, W⟩ hm
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard, true_and] at hm
    have hvW : v ∉ W := fun hv ↦ G.notMem_neighborFinset_self v (hm.1 hv)
    have hinj : Set.InjOn (fun w ↦ s(v, w)) W := fun w₁ hw₁ _ _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; exact absurd (h ▸ hw₁) hvW]
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hvW, hm.2]⟩,
      Finset.mem_powersetCard.mpr ⟨fun e he ↦ ?_, by rw [Finset.card_image_of_injOn hinj, hm.2]⟩⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr ((G.mem_neighborFinset v w).mp (hm.1 hw)), fun z hz ↦ ?_⟩
    simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hw
  · rintro ⟨v₁, W₁⟩ h₁ ⟨v₂, W₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard, true_and] at h₁ h₂
    have hv₁ : v₁ ∉ W₁ := fun hv ↦ G.notMem_neighborFinset_self v₁ (h₁.1 hv)
    have hv₂ : v₂ ∉ W₂ := fun hv ↦ G.notMem_neighborFinset_self v₂ (h₂.1 hv)
    have himg : W₁.image (fun w ↦ s(v₁, w)) = W₂.image (fun w ↦ s(v₂, w)) :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h₁.2
    obtain ⟨_, _, ha'⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem _ (by simp : a ∈ _))
    obtain ⟨_, _, hb'⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem _ (by simp : b ∈ _))
    have ha2 : v₂ ∈ s(v₁, a) := by rw [← ha']; simp
    have hb2 : v₂ ∈ s(v₁, b) := by rw [← hb']; simp
    simp only [Sym2.mem_iff] at ha2 hb2
    have hv12 : v₁ = v₂ := by
      rcases ha2 with rfl | rfl <;> [rfl; rcases hb2 with rfl | rfl <;> [rfl; exact absurd rfl hab]]
    subst hv12
    refine Sigma.ext rfl (heq_of_eq (Finset.ext fun w ↦ ?_))
    by_cases hw : w = v₁
    · subst hw; simp [hv₁, hv₂]
    · simpa [hw] using Finset.ext_iff.mp (congrArg Sigma.fst heq) w
  · rintro ⟨S, P⟩ hm
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, P3] at hm
    obtain ⟨⟨_, hS3⟩, hPsub, hP2⟩ := hm
    obtain ⟨e₁, e₂, he12, rfl⟩ := Finset.card_eq_two.mp hP2
    have hm₁ := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self e₁ {e₂}))
    have hm₂ := Finset.mem_filter.mp
      (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)))
    have hint : 0 < (e₁.toFinset ∩ e₂.toFinset).card := by
      have hc₁ : e₁.toFinset.card = 2 := G.card_toFinset_mem_edgeFinset ⟨e₁, hm₁.1⟩
      have hc₂ : e₂.toFinset.card = 2 := G.card_toFinset_mem_edgeFinset ⟨e₂, hm₂.1⟩
      have hun := (Finset.card_le_card (Finset.union_subset hm₁.2 hm₂.2)).trans_eq hS3
      have := Finset.card_union_add_card_inter e₁.toFinset e₂.toFinset; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hint
    rw [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_toFinset] at hv
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    simp only [Sym2.mem_iff] at hv
    have pick : ∀ {x y : V}, s(x, y) ∈ edgesIn S → v = x ∨ v = y →
        ∃ w, s(x, y) = s(v, w) ∧ G.Adj v w ∧ w ∈ S := fun {x y} hm hxy ↦ by
      have hmf := Finset.mem_filter.mp hm
      rcases hxy with rfl | rfl
      · exact ⟨y, rfl, mem_edgeFinset.mp hmf.1, hmf.2 (by simp)⟩
      · exact ⟨x, Sym2.eq_swap, (mem_edgeFinset.mp hmf.1).symm, hmf.2 (by simp)⟩
    obtain ⟨w₁, hw₁, hadj₁, hw₁S⟩ := pick (hPsub (Finset.mem_insert_self _ _)) hv.1
    obtain ⟨w₂, hw₂, hadj₂, hw₂S⟩ :=
      pick (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hv.2
    rw [hw₁, hw₂] at he12 ⊢
    have hw12 : w₁ ≠ w₂ := fun h ↦ he12 (congrArg (fun z ↦ s(v, z)) h)
    have hvS : v ∈ S := hm₁.2 (by rw [hw₁]; simp)
    have hS_eq : insert v ({w₁, w₂} : Finset V) = S := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hS3, Finset.card_insert_of_notMem (by simp [hadj₁.ne, hadj₂.ne]),
          Finset.card_pair hw12]
    have hW_mem : ({w₁, w₂} : Finset V) ∈ (G.neighborFinset v).powersetCard 2 := by
      rw [Finset.mem_powersetCard]; refine ⟨fun x hx ↦ ?_, Finset.card_pair hw12⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hadj₁, hadj₂]
    exact ⟨⟨v, {w₁, w₂}⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hW_mem⟩,
      Sigma.ext hS_eq (heq_of_eq (by ext e; simp))⟩

private lemma edgesIn_three_facts [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hS3 : S.card = 3) :
    let edgesIn := G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S)
    edgesIn.card ≤ 3 ∧
      (edgesIn.card = 0 ↔ S ∈ G.indepSetFinset 3) ∧
      (edgesIn.card = 3 ↔ S ∈ G.cliqueFinset 3) := by
  intro edgesIn
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS3
  let T : Finset (Sym2 V) := {s(a, b), s(a, c), s(b, c)}
  have hsubT : edgesIn ⊆ T := fun e he ↦ by
    have hm := Finset.mem_filter.mp he; have hed : e ∈ G.edgeSet := mem_edgeFinset.mp hm.1
    induction e using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := (hed : G.Adj x y).ne
    have hx : x ∈ ({a, b, c} : Finset V) := hm.2 (by simp)
    have hy : y ∈ ({a, b, c} : Finset V) := hm.2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [T, Sym2.eq_swap] at hxy ⊢
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
  refine ⟨(Finset.card_le_card hsubT).trans_eq hTcard, ?_, ?_⟩
  · rw [mem_indepSetFinset_iff, isNIndepSet_iff, Finset.card_eq_zero]
    refine ⟨fun h0 ↦ ⟨fun x hx y hy _ hadj ↦ ?_, hS3⟩, fun ⟨hind, _⟩ ↦ ?_⟩
    · have hm : s(x, y) ∈ edgesIn := Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, fun z hz ↦ by
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩
      rw [h0] at hm; exact Finset.notMem_empty _ hm
    · rw [Finset.eq_empty_iff_forall_notMem]; intro e he; have hm := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ x y =>
      have hadj : G.Adj x y := mem_edgeFinset.mp hm.1
      exact hind (hm.2 (by simp)) (hm.2 (by simp)) hadj.ne hadj
  · rw [mem_cliqueFinset_iff, is3Clique_triple_iff]
    refine ⟨fun h3 ↦ ?_, fun ⟨hab', hac', hbc'⟩ ↦ ?_⟩
    · have hm : ∀ e ∈ T, e ∈ G.edgeFinset := fun e he ↦ (Finset.mem_filter.mp
        ((Finset.eq_of_subset_of_card_le hsubT (hTcard.symm ▸ h3.ge)) ▸ he)).1
      exact ⟨mem_edgeFinset.mp (hm s(a, b) (by simp [T])),
        mem_edgeFinset.mp (hm s(a, c) (by simp [T])),
        mem_edgeFinset.mp (hm s(b, c) (by simp [T]))⟩
    · have hTsub : T ⊆ edgesIn := fun e he ↦ by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;>
          refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by assumption), fun z hz ↦ ?_⟩ <;>
          (simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp)
      exact le_antisymm ((Finset.card_le_card hsubT).trans_eq hTcard)
        (hTcard.symm ▸ Finset.card_le_card hTsub)

/-- Exact signed formula for the number of 3-element independent sets in a finite graph:
$i_3(G) = \binom{|V|}{3} - |E(G)|(|V| - 2) + \sum_{v \in V} \binom{\deg(v)}{2} - |K_3(G)|$. -/
theorem indepSetCount_three_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.nIndepSetCount 3 : ℤ) =
      ((Fintype.card V).choose 3 : ℤ) -
        (G.edgeFinset.card : ℤ) * ((Fintype.card V : ℤ) - 2) +
        (∑ v : V, ((G.degree v).choose 2 : ℤ)) - ((G.cliqueFinset 3).card : ℤ) := by
  classical
  rw [indepSetCount_eq_card_indepSetFinset]
  let P3 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 3
  let edgesIn (S : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S)
  have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) →
      (if P then (1 : ℤ) else 0) = if Q then 1 else 0 := fun P Q _ _ h ↦ by
    by_cases hP : P <;> simp [hP, h.mp, mt h.mpr]
  have hpoint : ∀ S ∈ P3, (if S ∈ G.indepSetFinset 3 then (1 : ℤ) else 0) =
      1 - ((edgesIn S).card : ℤ) + (((edgesIn S).card.choose 2 : ℕ) : ℤ) -
        (if S ∈ G.cliqueFinset 3 then (1 : ℤ) else 0) := fun S hS ↦ by
    obtain ⟨_, hind, hcl⟩ := edgesIn_three_facts G (Finset.mem_powersetCard.mp hS).2
    rw [hite _ _ hind.symm, hite _ _ hcl.symm]; interval_cases (edgesIn S).card <;> norm_num
  have hsum := Finset.sum_congr (rfl : P3 = P3) hpoint
  have hfilter : ∀ (Q : Finset (Finset V)), (∀ S ∈ Q, S.card = 3) →
      ∑ S ∈ P3, (if S ∈ Q then (1 : ℤ) else 0) = (Q.card : ℤ) := fun Q hQ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, P3]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hQ S h, h⟩⟩
  have hLHS := hfilter (G.indepSetFinset 3) fun S hS ↦ (mem_indepSetFinset_iff.mp hS).card_eq
  have hT4 := hfilter (G.cliqueFinset 3) fun S hS ↦ (mem_cliqueFinset_iff.mp hS).card_eq
  have hT1 : ∑ _S ∈ P3, (1 : ℤ) = ((Fintype.card V).choose 3 : ℤ) := by
    simp [P3, Finset.card_powersetCard]
  have hT2 : ∑ S ∈ P3, ((edgesIn S).card : ℤ) =
      (G.edgeFinset.card : ℤ) * ((Fintype.card V : ℤ) - 2) := by
    have hnat : ∑ S ∈ P3, (edgesIn S).card = G.edgeFinset.card * (Fintype.card V - 2) := by
      calc ∑ S ∈ P3, (edgesIn S).card
          = ∑ S ∈ P3, ∑ e ∈ G.edgeFinset, (if e.toFinset ⊆ S then 1 else 0) :=
            Finset.sum_congr rfl fun S _ ↦ by rw [Finset.card_filter]
        _ = ∑ e ∈ G.edgeFinset, ∑ S ∈ P3, (if e.toFinset ⊆ S then 1 else 0) := Finset.sum_comm
        _ = ∑ _e ∈ G.edgeFinset, (Fintype.card V - 2) := Finset.sum_congr rfl fun e he ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact card_powersetCard_three_filter_edge G e he
        _ = G.edgeFinset.card * (Fintype.card V - 2) := by simp [Finset.sum_const, smul_eq_mul]
    by_cases hE : G.edgeFinset = ∅
    · rw [hE, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact Finset.sum_eq_zero fun S _ ↦ by simp [edgesIn, hE]
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have h2le : 2 ≤ Fintype.card V :=
        (G.card_toFinset_mem_edgeFinset ⟨e, he⟩) ▸ e.toFinset.card_le_univ
      have hz := congrArg (Nat.cast (R := ℤ)) hnat; push_cast [h2le] at hz; exact hz
  have hT3 : ∑ S ∈ P3, (((edgesIn S).card.choose 2 : ℕ) : ℤ) =
      ∑ v : V, ((G.degree v).choose 2 : ℤ) := by
    have hz := congrArg (Nat.cast (R := ℤ)) (sum_choose_two_edgesIn_eq G)
    push_cast at hz; exact hz
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum; linarith

/-- The cubic coefficient of `SimpleGraph.independencePolynomial` via vertex count, edges,
degrees, and triangles. -/
theorem coeff_three_independencePolynomial [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.independencePolynomial.coeff 3 =
      ((Fintype.card V).choose 3 : ℤ) -
        (G.edgeFinset.card : ℤ) * ((Fintype.card V : ℤ) - 2) +
        (∑ v : V, ((G.degree v).choose 2 : ℤ)) - ((G.cliqueFinset 3).card : ℤ) := by
  rw [coeff_independencePolynomial G 3, G.indepSetCount_three_eq]

/-- The degree of `SimpleGraph.independencePolynomial` equals the independence number
$\alpha(G)$. -/
@[simp]
theorem natDegree_independencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial.natDegree = G.indepNum := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_independencePolynomial G k, indepSetCount_eq_zero_of_indepNum_lt hk, Nat.cast_zero]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_independencePolynomial G G.indepNum]
    exact Nat.cast_ne_zero.mpr (indepSetCount_indepNum_pos G).ne'

/-- The leading coefficient of `SimpleGraph.independencePolynomial` equals $i_{\alpha(G)}(G)$. -/
theorem leadingCoeff_independencePolynomial [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial.leadingCoeff = (G.nIndepSetCount G.indepNum : ℤ) := by
  rw [Polynomial.leadingCoeff, G.natDegree_independencePolynomial, coeff_independencePolynomial G]

/-- The leading coefficient of `SimpleGraph.independencePolynomial` is strictly positive. -/
theorem leadingCoeff_independencePolynomial_pos [Fintype V] (G : SimpleGraph V) :
    0 < G.independencePolynomial.leadingCoeff := by
  rw [G.leadingCoeff_independencePolynomial]
  exact_mod_cast indepSetCount_indepNum_pos G

end CoefficientsAndDegree

/-! ### 3. Hoede–Li Vertex and Edge Deletion Recurrences -/

section HoedeLiRecurrences

variable {V : Type*}

private lemma independencePolynomial_induce_eq_sum_filter [Fintype V] (G : SimpleGraph V)
    (S : Set V) [Fintype S] [DecidablePred fun I : Finset V ↦ (I : Set V) ⊆ S] :
    (G.induce S).independencePolynomial =
      ∑ I ∈ G.indepFinsets.filter (fun I : Finset V ↦ (I : Set V) ⊆ S),
        Polynomial.X ^ I.card := by
  classical
  let e : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [independencePolynomial_def]
  refine Finset.sum_bij (fun J _ ↦ J.map e) (fun J hJ ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_injective e h) (fun I hI ↦ ?_) (fun _ _ ↦ by rw [Finset.card_map])
  · rw [Finset.mem_filter, mem_indepFinsets]
    have hJind := ((G.induce S).mem_indepFinsets J).mp hJ
    refine ⟨fun a ha b hb hab hadj ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact hJind hx hy (fun h ↦ hab (congrArg Subtype.val h)) hadj
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx); exact y.2
  · rw [Finset.mem_filter, mem_indepFinsets] at hI
    refine ⟨I.preimage e e.injective.injOn, ((G.induce S).mem_indepFinsets _).mpr
      fun x hx y hy hxy hadj ↦ ?_, Finset.ext fun w ↦ ?_⟩
    · simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, e,
        Function.Embedding.coeFn_mk] at hx hy
      exact hI.1 hx hy (fun h ↦ hxy (Subtype.ext h)) hadj
    · simp only [Finset.mem_map, Finset.mem_preimage, e, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_x, hx, hxw⟩ ↦ hxw ▸ hx, fun hw ↦ ⟨⟨w, hI.2 hw⟩, hw, rfl⟩⟩

/-- **Hoede–Li edge deletion recurrence.** For any edge $\{u, v\}$ of a finite graph `G`,
$I(G, x) = I(G - e, x) - x^2\,I(G - (N(u) \cup N(v)), x)$. -/
theorem independencePolynomial_eq_deleteEdges_sub_X_sq_mul [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) [Fintype ↑(G.neighborSet u ∪ G.neighborSet v)ᶜ] :
    G.independencePolynomial =
      (G.deleteEdges {s(u, v)}).independencePolynomial -
        Polynomial.X ^ 2 *
          (G.induce (G.neighborSet u ∪ G.neighborSet v)ᶜ).independencePolynomial := by
  classical
  let H := G.deleteEdges {s(u, v)}
  have huv_not : ∀ J : Finset V, (J : Set V) ⊆ (G.neighborSet u ∪ G.neighborSet v)ᶜ →
      u ∉ insert v J ∧ v ∉ J := fun J hsub ↦ ⟨fun hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hm <;>
      [exact huv.ne rfl; exact hsub hm (Or.inr huv.symm)], fun hm ↦ hsub hm (Or.inl huv)⟩
  have hH_eq : H.independencePolynomial = G.independencePolynomial + Polynomial.X ^ 2 *
      (G.induce (G.neighborSet u ∪ G.neighborSet v)ᶜ).independencePolynomial := by
    rw [independencePolynomial_def, independencePolynomial_def,
      independencePolynomial_induce_eq_sum_filter G (G.neighborSet u ∪ G.neighborSet v)ᶜ,
      Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not H.indepFinsets (fun I ↦ ¬ (u ∈ I ∧ v ∈ I))]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext I; simp only [Finset.mem_filter, mem_indepFinsets, H]
      refine ⟨fun ⟨hHI, hnot⟩ a ha b hb hab hadj ↦ ?_, fun hGI ↦ ⟨?_, fun ⟨hu, hv⟩ ↦ ?_⟩⟩
      · have hnotH : ¬ (G.deleteEdges {s(u, v)}).Adj a b := hHI ha hb hab
        rw [deleteEdges_adj, not_and, not_not] at hnotH
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp (hnotH hadj)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot ⟨ha, hb⟩
        · exact hnot ⟨hb, ha⟩
      · exact fun a ha b hb hab hadj ↦ hGI ha hb hab (deleteEdges_le _ hadj)
      · exact hGI hu hv huv.ne huv
    · refine (Finset.sum_bij (fun J _ ↦ insert u (insert v J)) (fun J hJ ↦ ?_)
        (fun J₁ hJ₁ J₂ hJ₂ h ↦ ?_) (fun I hI ↦ ?_) (fun J hJ ↦ ?_)).symm
      · rw [Finset.mem_filter, mem_indepFinsets] at hJ
        rw [Finset.mem_filter, mem_indepFinsets, not_not]
        refine ⟨fun a ha b hb hab hadj ↦ ?_, by simp, by simp⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rw [deleteEdges_adj] at hadj
        have hnot_uv : ∀ x ∈ J, ¬ G.Adj u x ∧ ¬ G.Adj v x := fun x hx ↦ by
          simpa only [Set.mem_compl_iff, Set.mem_union, mem_neighborSet, not_or] using hJ.2 hx
        rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;> first
          | exact hab rfl | exact hadj.2 rfl | exact hadj.2 Sym2.eq_swap
          | exact (hnot_uv _ (by assumption)).1 hadj.1 | exact (hnot_uv _ (by assumption)).2 hadj.1
          | exact (hnot_uv _ (by assumption)).1 hadj.1.symm
          | exact (hnot_uv _ (by assumption)).2 hadj.1.symm | exact hJ.1 ha hb hab hadj.1
      · rw [Finset.mem_filter] at hJ₁ hJ₂
        have h1 := congrArg (fun S : Finset V ↦ S.erase u) h
        rw [Finset.erase_insert (huv_not J₁ hJ₁.2).1,
          Finset.erase_insert (huv_not J₂ hJ₂.2).1] at h1
        simpa [(huv_not J₁ hJ₁.2).2, (huv_not J₂ hJ₂.2).2] using
          congrArg (fun S : Finset V ↦ S.erase v) h1
      · rw [Finset.mem_filter, mem_indepFinsets, not_not] at hI
        refine ⟨(I.erase u).erase v, Finset.mem_filter.mpr ⟨(G.mem_indepFinsets _).mpr ?_,
            fun w hw ↦ ?_⟩, ?_⟩
        · intro a ha b hb hab hadj
          simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff,
            Finset.mem_coe] at ha hb
          have hne_uv : s(a, b) ≠ s(u, v) := fun hsym ↦ by
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact ha.1.2 rfl
            · exact ha.2 rfl
          exact hI.1 ha.1.1 hb.1.1 hab (deleteEdges_adj.mpr ⟨hadj, hne_uv⟩)
        · simp only [Finset.mem_coe, Finset.mem_erase] at hw
          simp only [Set.mem_compl_iff, Set.mem_union, mem_neighborSet, not_or]
          refine ⟨fun hadj ↦ hI.1 hI.2.1 hw.2.2 (Ne.symm hw.2.1)
              (deleteEdges_adj.mpr ⟨hadj, fun h ↦ ?_⟩),
            fun hadj ↦ hI.1 hI.2.2 hw.2.2 (Ne.symm hw.1)
              (deleteEdges_adj.mpr ⟨hadj, fun h ↦ ?_⟩)⟩
          · rcases Sym2.eq_iff.mp h with ⟨_, hvw⟩ | ⟨_, hwu⟩ <;> [exact hw.1 hvw; exact hw.2.1 hwu]
          · rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hwu⟩ <;>
              [exact huv.ne hvu.symm; exact hw.2.1 hwu]
        · rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.ne.symm, hI.2.2⟩),
            Finset.insert_erase hI.2.1]
      · rw [Finset.mem_filter] at hJ
        rw [Finset.card_insert_of_notMem (huv_not J hJ.2).1,
          Finset.card_insert_of_notMem (huv_not J hJ.2).2]; ring
  exact eq_sub_of_add_eq hH_eq.symm

end HoedeLiRecurrences

/-! ### 4. Paths, Cycles, and Hopkins–Staton Formulas -/

section PathsAndCycles

/-- The independence polynomial of the empty path `pathGraph 0` is `1`. -/
theorem independencePolynomial_pathGraph_zero :
    (pathGraph 0).independencePolynomial = 1 :=
  independencePolynomial_isEmpty (pathGraph 0)

/-- The independence polynomial of the single-vertex path `pathGraph 1` is $1 + x$. -/
@[simp]
theorem independencePolynomial_pathGraph_one :
    (pathGraph 1).independencePolynomial = 1 + Polynomial.X := by
  classical
  have hind : (pathGraph 1).indepFinsets = {∅, {0}} := by
    ext I
    simp only [mem_indepFinsets, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
    · have hsub := Finset.subset_univ I
      rw [Finset.univ_unique] at hsub
      exact Finset.subset_singleton_iff.mp hsub
    · rcases h with rfl | rfl <;> simp [IsIndepSet]
  rw [independencePolynomial_def, hind, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp

private def pathGraphDeleteLastIso (m : ℕ) :
    (pathGraph (m + 2)).deleteVertex (Fin.last (m + 1)) ≃g pathGraph (m + 1) where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val, by
        have hlt := x.isLt; have hne : x.val ≠ m + 1 := fun h ↦ hx (Fin.ext h); omega⟩
      invFun := fun i ↦ ⟨i.castSucc, Fin.ne_of_lt i.castSucc_lt_last⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by intro ⟨_, _⟩ ⟨_, _⟩; simp [pathGraph_adj]

private def pathGraphDeleteClosedLastIso (m : ℕ) :
    (pathGraph (m + 2)).deleteClosedNeighborhood (Fin.last (m + 1)) ≃g pathGraph m where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val, by
        simp only [mem_closedNeighborSet, pathGraph_adj, not_or] at hx
        have hlt := x.isLt; have hne1 : x.val ≠ m + 1 := fun h ↦ hx.1 (Fin.ext h)
        have hne2 : x.val + 1 ≠ m + 1 := hx.2.2; omega⟩
      invFun := fun i ↦ ⟨⟨i.val, by omega⟩, fun hmem ↦ by
        simp only [mem_closedNeighborSet, pathGraph_adj] at hmem
        rcases hmem with heq | hadj
        · have := congrArg Fin.val heq; dsimp at this; omega
        · dsimp at hadj; omega⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by intro ⟨_, _⟩ ⟨_, _⟩; simp [pathGraph_adj]

/-- Fibonacci-type recurrence for path independence polynomials:
$I(P_{m+2}, x) = I(P_{m+1}, x) + x\,I(P_m, x)$. -/
theorem independencePolynomial_pathGraph_succ_succ (m : ℕ) :
    (pathGraph (m + 2)).independencePolynomial =
      (pathGraph (m + 1)).independencePolynomial +
        Polynomial.X * (pathGraph m).independencePolynomial := by
  classical
  rw [independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood
      (pathGraph (m + 2)) (Fin.last (m + 1)),
    (pathGraphDeleteLastIso m).independencePolynomial_eq,
    (pathGraphDeleteClosedLastIso m).independencePolynomial_eq]

private lemma fin_sub_val_eq_one_iff_of_pos {n : ℕ} {a b : Fin n} (ha : 1 ≤ a.val) :
    (a - b).val = 1 ↔ b.val + 1 = a.val := by
  rcases le_or_gt b a with hba | hab
  · rw [Fin.sub_val_of_le hba]; omega
  · rw [Fin.coe_sub_iff_lt.mpr hab]; have := b.isLt; omega

private def cycleGraphDeleteZeroIso {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).deleteVertex ⟨0, by omega⟩ ≃g pathGraph (n - 1) where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val - 1, by
        have _h0 : x.val ≠ 0 := fun h ↦ hx (Fin.ext h); omega⟩
      invFun := fun i ↦ ⟨⟨i.val + 1, by omega⟩, by simp [Fin.ext_iff]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| Fin.ext <| by
        have h0 : x.val ≠ 0 := fun h ↦ hx (Fin.ext h); dsimp; omega
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨⟨a, ha⟩, ha0⟩ ⟨⟨b, hb⟩, hb0⟩
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h ↦ ha0 (Fin.ext h)
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h ↦ hb0 (Fin.ext h)
    simp only [Equiv.coe_fn_mk, pathGraph_adj, deleteVertex_adj, cycleGraph_adj',
      fin_sub_val_eq_one_iff_of_pos (a := (⟨a, ha⟩ : Fin n)) ha1,
      fin_sub_val_eq_one_iff_of_pos (a := (⟨b, hb⟩ : Fin n)) hb1]
    omega

private lemma cycleGraph_notMem_closedNeighborSet_zero {n : ℕ} (hn : 3 ≤ n) {x : Fin n}
    (hx : x ∉ (cycleGraph n).closedNeighborSet ⟨0, by omega⟩) : 2 ≤ x.val ∧ x.val < n - 1 := by
  simp only [mem_closedNeighborSet, cycleGraph_adj', not_or] at hx
  have hx0 : x.val ≠ 0 := fun h ↦ hx.1 (Fin.ext h)
  have hx1 : x.val ≠ 1 := fun h ↦ hx.2.2 <| by
    rw [fin_sub_val_eq_one_iff_of_pos (a := x) (by omega)]; dsimp; omega
  have hxn1 : x.val ≠ n - 1 := fun hn1 ↦ hx.2.1 <| by
    rw [Fin.coe_sub_iff_lt.mpr (show (⟨0, by omega⟩ : Fin n) < x by
      simp [Fin.lt_def, hn1]; omega)]
    dsimp; omega
  have hlt := x.isLt; omega

private def cycleGraphDeleteClosedZeroIso {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).deleteClosedNeighborhood ⟨0, by omega⟩ ≃g pathGraph (n - 3) where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val - 2, by
        have := cycleGraph_notMem_closedNeighborSet_zero hn hx; omega⟩
      invFun := fun i ↦ ⟨⟨i.val + 2, by omega⟩, fun hmem ↦ by
        simp only [mem_closedNeighborSet, cycleGraph_adj'] at hmem
        rcases hmem with heq | hadj | hadj
        · have := congrArg Fin.val heq; dsimp at this; omega
        · rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def])] at hadj; dsimp at hadj; omega
        · rw [fin_sub_val_eq_one_iff_of_pos (a := (⟨i.val + 2, by omega⟩ : Fin n))
            (by dsimp; omega)] at hadj
          dsimp at hadj; omega⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| Fin.ext <| by
        have := cycleGraph_notMem_closedNeighborSet_zero hn hx; dsimp; omega
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨⟨a, ha⟩, ha0⟩ ⟨⟨b, hb⟩, hb0⟩
    have ha2 := cycleGraph_notMem_closedNeighborSet_zero hn ha0
    have hb2 := cycleGraph_notMem_closedNeighborSet_zero hn hb0
    dsimp only at ha2 hb2
    simp only [Equiv.coe_fn_mk, pathGraph_adj, deleteClosedNeighborhood_adj, cycleGraph_adj',
      fin_sub_val_eq_one_iff_of_pos (a := (⟨a, ha⟩ : Fin n)) (by dsimp; omega),
      fin_sub_val_eq_one_iff_of_pos (a := (⟨b, hb⟩ : Fin n)) (by dsimp; omega)]
    omega

/-- Cycle independence polynomial expressed via path independence polynomials: for $n \ge 3$,
$I(C_n, x) = I(P_{n-1}, x) + x\,I(P_{n-3}, x)$. -/
theorem independencePolynomial_cycleGraph_eq_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).independencePolynomial =
      (pathGraph (n - 1)).independencePolynomial +
        Polynomial.X * (pathGraph (n - 3)).independencePolynomial := by
  classical
  rw [independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood
      (cycleGraph n) ⟨0, by omega⟩,
    (cycleGraphDeleteZeroIso hn).independencePolynomial_eq,
    (cycleGraphDeleteClosedZeroIso hn).independencePolynomial_eq]

end PathsAndCycles
end SimpleGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- **Hopkins–Staton formula for paths**: $i_k(P_n) = \binom{n + 1 - k}{k}$ for all
$n, k \in \mathbb{N}$ (written $n + 1 - k$ to avoid natural-number underflow at $n = 0, k = 1$). -/
theorem indepSetCount_pathGraph (n k : ℕ) :
    (pathGraph n).nIndepSetCount k = (n + 1 - k).choose k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · have hle := (pathGraph 0).indepSetCount_le_choose (k + 1)
      rw [Fintype.card_fin, Nat.choose_zero_succ] at hle
      rw [Nat.eq_zero_of_le_zero hle]; simp [Nat.choose_eq_zero_of_lt]
  | one =>
    have hc : (pathGraph 1).nIndepSetCount k =
        ((pathGraph 1).independencePolynomial.coeff k).toNat := by
      rw [coeff_independencePolynomial, Int.toNat_natCast]
    rw [hc, independencePolynomial_pathGraph_one]
    rcases k with _ | _ | k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
  | more m ih1 ih2 =>
    rcases k with _ | k
    · simp
    · have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff (k + 1))
        (independencePolynomial_pathGraph_succ_succ m)
      simp only [coeff_independencePolynomial, Polynomial.coeff_add,
        Polynomial.coeff_X_mul] at hcoeff
      have hnat : (pathGraph (m + 2)).nIndepSetCount (k + 1) =
          (pathGraph (m + 1)).nIndepSetCount (k + 1) + (pathGraph m).nIndepSetCount k := by
        exact_mod_cast hcoeff
      rw [hnat, ih2 (k + 1), ih1 k, show m + 1 + 1 - (k + 1) = m + 1 - k by omega]
      by_cases hk : k ≤ m + 1
      · rw [show m + 2 + 1 - (k + 1) = (m + 1 - k) + 1 by omega, Nat.choose_succ_succ, add_comm]
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [show m + 1 - (k' + 1) = 0 by omega, show m + 2 + 1 - (k' + 1 + 1) = 0 by omega]
        simp [Nat.choose_zero_succ]

end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph

section PathsAndCycles

/-- For $1 \le n$, $i_k(P_n) = \binom{n - k + 1}{k}$ for all $k \in \mathbb{N}$. -/
theorem indepSetCount_pathGraph_of_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (pathGraph n).nIndepSetCount k = (n - k + 1).choose k := by
  rw [indepSetCount_pathGraph]
  rcases le_or_gt k n with h | h
  · rw [show n + 1 - k = n - k + 1 by omega]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [show n + 1 - (k' + 2) = 0 by omega, show n - (k' + 2) + 1 = 1 by omega,
      Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (by omega : 1 < k' + 2)]

/-- For $k \le n$, $i_k(P_n) = \binom{n - k + 1}{k}$. -/
theorem indepSetCount_pathGraph_of_le {n k : ℕ} (hk : k ≤ n) :
    (pathGraph n).nIndepSetCount k = (n - k + 1).choose k := by
  rw [indepSetCount_pathGraph, show n + 1 - k = n - k + 1 by omega]

/-- **Hopkins–Staton formula for cycles (multiplicative form)**: for $n \ge 3$ and $k \ge 1$,
$k \, i_k(C_n) = n \binom{n - k - 1}{k - 1}$. -/
theorem indepSetCount_cycleGraph_mul {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    k * (cycleGraph n).nIndepSetCount k = n * (n - k - 1).choose (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff (k' + 1))
    (independencePolynomial_cycleGraph_eq_pathGraph hn)
  simp only [coeff_independencePolynomial, Polynomial.coeff_add,
    Polynomial.coeff_X_mul] at hcoeff
  have hnat : (cycleGraph n).nIndepSetCount (k' + 1) =
      (pathGraph (n - 1)).nIndepSetCount (k' + 1) + (pathGraph (n - 3)).nIndepSetCount k' := by
    exact_mod_cast hcoeff
  rw [hnat, indepSetCount_pathGraph, indepSetCount_pathGraph,
    show n - 1 + 1 - (k' + 1) = n - (k' + 1) by omega,
    show n - 3 + 1 - k' = n - (k' + 1) - 1 by omega, Nat.add_sub_cancel]
  by_cases hle : k' + 1 ≤ n - 1
  · set a := n - (k' + 1) - 1
    rw [show n - (k' + 1) = a + 1 by omega, show n = (a + 1) + (k' + 1) by omega,
      Nat.mul_add, mul_comm (k' + 1) ((a + 1).choose (k' + 1)), ← Nat.add_one_mul_choose_eq a k']
    ring
  · obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    rw [show n - (k'' + 1 + 1) - 1 = 0 by omega, show n - (k'' + 1 + 1) = 0 by omega,
      Nat.choose_zero_succ, Nat.choose_zero_succ]
    ring

/-- **Hopkins–Staton formula for cycles**: for $n \ge 3$ and $k \ge 1$,
$i_k(C_n) = \frac{n}{k} \binom{n - k - 1}{k - 1}$. -/
theorem indepSetCount_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (cycleGraph n).nIndepSetCount k = n * (n - k - 1).choose (k - 1) / k :=
  Nat.eq_div_of_mul_eq_right (by omega) (indepSetCount_cycleGraph_mul hn hk)

/-- The leading coefficient of $I(P_n, x)$ is `1` when `n` is odd and `n / 2 + 1` when `n` is
even. -/
theorem leadingCoeff_independencePolynomial_pathGraph (n : ℕ) :
    (pathGraph n).independencePolynomial.leadingCoeff =
      if Odd n then 1 else ((n / 2 : ℕ) : ℤ) + 1 := by
  rw [leadingCoeff_independencePolynomial, indepNum_pathGraph, indepSetCount_pathGraph]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [Nat.not_odd_iff_even.mpr ⟨m, rfl⟩, ↓reduceIte]
    rw [show (m + m + 1) / 2 = m by omega, show (m + m) / 2 = m by omega,
      show m + m + 1 - m = m + 1 by omega, Nat.choose_succ_self_right]
    push_cast; ring
  · simp only [show Odd (2 * m + 1) from ⟨m, rfl⟩, ↓reduceIte]
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega, Nat.choose_self]; rfl

/-- The leading coefficient of $I(C_n, x)$ ($n \ge 3$) is `n` when `n` is odd and `2` when `n` is
even. -/
theorem leadingCoeff_independencePolynomial_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).independencePolynomial.leadingCoeff =
      if Odd n then (n : ℤ) else 2 := by
  rw [leadingCoeff_independencePolynomial, CoreOps.indepNum_cycleGraph hn]
  have hmul := indepSetCount_cycleGraph_mul hn (by omega : 1 ≤ n / 2)
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [Nat.not_odd_iff_even.mpr ⟨m, rfl⟩, ↓reduceIte]
    rw [show (m + m) / 2 = m by omega] at hmul ⊢
    rw [show m + m - m - 1 = m - 1 by omega, Nat.choose_self, mul_one] at hmul
    rw [Nat.mul_left_cancel (by omega : 0 < m) (hmul.trans (by omega : m + m = m * 2))]; rfl
  · simp only [show Odd (2 * m + 1) from ⟨m, rfl⟩, ↓reduceIte]
    rw [show (2 * m + 1) / 2 = m by omega] at hmul ⊢
    rw [show 2 * m + 1 - m - 1 = m by omega, ← Nat.choose_symm (by omega : m - 1 ≤ m),
      show m - (m - 1) = 1 by omega, Nat.choose_one_right, mul_comm (2 * m + 1) m] at hmul
    rw [Nat.mul_left_cancel (by omega : 0 < m) hmul]

end PathsAndCycles

/-! ### 5. Chebyshev Bridge and Alikhani–Peng Cycle Roots -/

section ChebyshevAndRoots

/-- **Chebyshev bridge for paths.** Over any field `K` and nonzero `y : K`,
$y^{m+1} I(P_m, -1/y^2) = S_{m+1}(y)$. -/
theorem aeval_neg_inv_sq_independencePolynomial_pathGraph {K : Type*} [Field K]
    {y : K} (hy : y ≠ 0) (m : ℕ) :
    y ^ (m + 1) * Polynomial.aeval (-1 / y ^ 2) (pathGraph m).independencePolynomial =
      (Polynomial.Chebyshev.S K ((m : ℤ) + 1)).eval y := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [independencePolynomial_pathGraph_one, map_add, map_one, Polynomial.aeval_X,
      show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, Polynomial.Chebyshev.S_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    field_simp; ring
  | more m ih1 ih2 =>
    rw [independencePolynomial_pathGraph_succ_succ, map_add, map_mul, Polynomial.aeval_X]
    have hstep : y ^ (m + 2 + 1) *
        (Polynomial.aeval (-1 / y ^ 2) (pathGraph (m + 1)).independencePolynomial +
          (-1 / y ^ 2) * Polynomial.aeval (-1 / y ^ 2) (pathGraph m).independencePolynomial) =
        y * (y ^ (m + 1 + 1) *
            Polynomial.aeval (-1 / y ^ 2) (pathGraph (m + 1)).independencePolynomial) -
          y ^ (m + 1) * Polynomial.aeval (-1 / y ^ 2) (pathGraph m).independencePolynomial := by
      field_simp; ring
    rw [hstep, ih2, ih1]
    have hS := congrArg (fun p : Polynomial K ↦ p.eval y)
      (Polynomial.Chebyshev.S_add_two K ((m : ℤ) + 1))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hS
    push_cast at hS ⊢; rw [show (m : ℤ) + 2 + 1 = (m : ℤ) + 1 + 2 by ring, hS]

/-- **Chebyshev bridge for cycles.** Over any field `K`, nonzero `y : K`, and $n \ge 3$,
$y^n I(C_n, -1/y^2) = C_n(y)$. -/
theorem aeval_neg_inv_sq_independencePolynomial_cycleGraph {K : Type*} [Field K]
    {y : K} (hy : y ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    y ^ n * Polynomial.aeval (-1 / y ^ 2) (cycleGraph n).independencePolynomial =
      (Polynomial.Chebyshev.C K (n : ℤ)).eval y := by
  rw [independencePolynomial_cycleGraph_eq_pathGraph hn, map_add, map_mul, Polynomial.aeval_X]
  have hy1 : y ^ n = y ^ ((n - 1) + 1) := by rw [show (n - 1) + 1 = n by omega]
  have hy2 : y ^ n * (-1 / y ^ 2) = -(y ^ ((n - 3) + 1)) := by
    nth_rw 1 [show n = (n - 3) + 1 + 2 by omega]; field_simp; ring
  have hsplit : y ^ n *
      (Polynomial.aeval (-1 / y ^ 2) (pathGraph (n - 1)).independencePolynomial +
        (-1 / y ^ 2) * Polynomial.aeval (-1 / y ^ 2) (pathGraph (n - 3)).independencePolynomial) =
      y ^ ((n - 1) + 1) *
          Polynomial.aeval (-1 / y ^ 2) (pathGraph (n - 1)).independencePolynomial -
        y ^ ((n - 3) + 1) *
          Polynomial.aeval (-1 / y ^ 2) (pathGraph (n - 3)).independencePolynomial := by
    rw [mul_add, ← mul_assoc, hy2, hy1]; ring
  rw [hsplit, aeval_neg_inv_sq_independencePolynomial_pathGraph hy (n - 1),
    aeval_neg_inv_sq_independencePolynomial_pathGraph hy (n - 3)]
  have hC_eq : Polynomial.Chebyshev.C K (n : ℤ) =
      Polynomial.Chebyshev.S K (n : ℤ) - Polynomial.Chebyshev.S K ((n : ℤ) - 2) := by
    have h' : Polynomial.Chebyshev.C K ((n : ℤ) - 1 + 1) =
        Polynomial.Chebyshev.S K ((n : ℤ) - 1 + 1) -
          Polynomial.Chebyshev.S K ((n : ℤ) - 1 - 1) := by
      linear_combination -Polynomial.Chebyshev.S_eq_X_mul_S_add_C K ((n : ℤ) - 1) +
        Polynomial.Chebyshev.S_add_one K ((n : ℤ) - 1)
    simpa [sub_add_cancel, sub_sub] using h'
  rw [show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega,
    show ((n - 3 : ℕ) : ℤ) + 1 = (n : ℤ) - 2 by omega, hC_eq, Polynomial.eval_sub]

/-- The $i$-th Alikhani–Peng root of the cycle independence polynomial $I(C_n, x)$:
$r_{n, i} = -1 / (2 + 2 \cos((2i - 1)\pi / n))$. -/
noncomputable def cycleRoot (n i : ℕ) : ℝ :=
  -1 / (2 + 2 * Real.cos ((2 * (i : ℝ) - 1) * Real.pi / n))

lemma cycleRoot_def (n i : ℕ) :
    cycleRoot n i = -1 / (2 + 2 * Real.cos ((2 * (i : ℝ) - 1) * Real.pi / n)) := by rfl

private lemma cycleRoot_angle_mem_Ioo {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n / 2) :
    (2 * (i : ℝ) - 1) * Real.pi / n ∈ Set.Ioo 0 Real.pi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hi1' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have h2in : 2 * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ n)
  refine ⟨div_pos (mul_pos (by linarith) Real.pi_pos) hn_pos, ?_⟩
  rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]

private lemma two_add_two_cos_cycleRoot_pos {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n / 2) :
    0 < 2 + 2 * Real.cos ((2 * (i : ℝ) - 1) * Real.pi / n) := by
  have hang := cycleRoot_angle_mem_Ioo hi1 hin
  have hlt := Real.strictAntiOn_cos ⟨hang.1.le, hang.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hang.2
  rw [Real.cos_pi] at hlt; linarith

/-- Every Alikhani–Peng root $r_{n, i}$ ($1 \le i \le \lfloor n / 2 \rfloor$) is strictly
negative. -/
theorem cycleRoot_lt_zero {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n / 2) : cycleRoot n i < 0 := by
  rw [cycleRoot_def]
  exact div_neg_of_neg_of_pos (by norm_num) (two_add_two_cos_cycleRoot_pos hi1 hin)

/-- On $\{1, \dots, \lfloor n / 2 \rfloor\}$, `cycleRoot n` is strictly decreasing (hence
injective). -/
theorem strictAntiOn_cycleRoot (n : ℕ) : StrictAntiOn (cycleRoot n) (Set.Icc 1 (n / 2)) := by
  intro i hi j hj hij
  have hi_ang := cycleRoot_angle_mem_Ioo hi.1 hi.2
  have hj_ang := cycleRoot_angle_mem_Ioo hj.1 hj.2
  have hi1 := hi.1; have hj2 := hj.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hang_lt : (2 * (i : ℝ) - 1) * Real.pi / n < (2 * (j : ℝ) - 1) * Real.pi / n := by
    rw [div_lt_div_iff_of_pos_right hn_pos]; nlinarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos ⟨hi_ang.1.le, hi_ang.2.le⟩ ⟨hj_ang.1.le, hj_ang.2.le⟩ hang_lt
  simpa only [cycleRoot_def, neg_div] using neg_lt_neg
    (one_div_lt_one_div_of_lt (two_add_two_cos_cycleRoot_pos hj.1 hj.2) (by linarith))

/-- Every `cycleRoot n i` ($1 \le i \le \lfloor n / 2 \rfloor$) is a root of $I(C_n, x)$ for
$n \ge 3$. -/
theorem aeval_cycleRoot_cycleGraph {n i : ℕ} (hn : 3 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n / 2) :
    Polynomial.aeval (cycleRoot n i) (cycleGraph n).independencePolynomial = 0 := by
  let θ : ℝ := (2 * (i : ℝ) - 1) * Real.pi / (2 * n)
  have hang := cycleRoot_angle_mem_Ioo hi1 hin
  have h2θ : 2 * θ = (2 * (i : ℝ) - 1) * Real.pi / n := by dsimp [θ]; ring
  have hy_ne : 2 * Real.cos θ ≠ 0 :=
    (mul_pos two_pos (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hang.1], by linarith [hang.2]⟩)).ne'
  have hy_sq : (2 * Real.cos θ) ^ 2 = 2 + 2 * Real.cos ((2 * (i : ℝ) - 1) * Real.pi / n) := by
    rw [← h2θ, Real.cos_two_mul]; ring
  have hbridge := aeval_neg_inv_sq_independencePolynomial_cycleGraph hy_ne hn
  rw [show -1 / (2 * Real.cos θ) ^ 2 = cycleRoot n i by rw [hy_sq, cycleRoot_def],
    Polynomial.Chebyshev.C_two_mul_real_cos] at hbridge
  push_cast at hbridge
  have hnθ_zero : Real.cos ((n : ℝ) * θ) = 0 := Real.cos_eq_zero_iff.mpr ⟨(i : ℤ) - 1, by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp [θ]; push_cast; field_simp; ring⟩
  rw [hnθ_zero, mul_zero] at hbridge
  exact (mul_eq_zero.mp hbridge).resolve_left (pow_ne_zero n hy_ne)

private lemma natDegree_map_cycleGraph_eq {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).independencePolynomial.map (Int.castRingHom K)).natDegree = n / 2 := by
  rw [Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom K) Int.cast_injective,
    natDegree_independencePolynomial, CoreOps.indepNum_cycleGraph hn]

private lemma card_image_cycleRoot (n : ℕ) :
    ((Finset.Icc 1 (n / 2)).image (cycleRoot n)).card = n / 2 := by
  rw [Finset.card_image_of_injOn ((strictAntiOn_cycleRoot n).injOn.mono (by simp)), Nat.card_Icc]
  omega

private lemma aroots_toFinset_cycleGraph_eq {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (f : ℝ →+* K) (hf : Function.Injective f) {n : ℕ} (hn : 3 ≤ n)
    (hroot : ∀ i, 1 ≤ i → i ≤ n / 2 →
      Polynomial.aeval (f (cycleRoot n i)) (cycleGraph n).independencePolynomial = 0) :
    ((cycleGraph n).independencePolynomial.aroots K).toFinset =
      (Finset.Icc 1 (n / 2)).image (fun i ↦ f (cycleRoot n i)) := by
  classical
  let p := (cycleGraph n).independencePolynomial
  let S : Finset K := (Finset.Icc 1 (n / 2)).image (fun i ↦ f (cycleRoot n i))
  have hsub : S ⊆ (p.aroots K).toFinset := fun y hy ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy; rw [Finset.mem_Icc] at hi
    rw [← Finset.mem_coe, ← Polynomial.rootSet_def,
      Polynomial.mem_rootSet_of_ne (independencePolynomial_ne_zero (cycleGraph n))]
    exact hroot i hi.1 hi.2
  have hinj : Set.InjOn (fun i ↦ f (cycleRoot n i)) (Finset.Icc 1 (n / 2)) := fun a ha b hb h ↦
    (strictAntiOn_cycleRoot n).injOn (by simpa using ha) (by simpa using hb) (hf h)
  have hScard : S.card = n / 2 := by rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hrcard : (p.aroots K).toFinset.card ≤ n / 2 :=
    (Multiset.toFinset_card_le _).trans <|
      (Polynomial.card_roots' _).trans_eq (natDegree_map_cycleGraph_eq hn)
  exact (Finset.eq_of_subset_of_card_le hsub (hrcard.trans_eq hScard.symm)).symm

/-- **Alikhani–Peng root theorem (real version).** For $n \ge 3$, the real roots of $I(C_n, x)$
are precisely `cycleRoot n i` for $1 \le i \le \lfloor n / 2 \rfloor$. -/
theorem mem_rootSet_independencePolynomial_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) {x : ℝ} :
    x ∈ (cycleGraph n).independencePolynomial.rootSet ℝ ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ n / 2 ∧ x = cycleRoot n i := by
  have heq := aroots_toFinset_cycleGraph_eq (RingHom.id ℝ) Function.injective_id hn
    fun i hi1 hin ↦ aeval_cycleRoot_cycleGraph hn hi1 hin
  change x ∈ (((cycleGraph n).independencePolynomial.aroots ℝ).toFinset : Set ℝ) ↔ _
  rw [heq]; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_Icc, RingHom.id_apply]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi.1, hi.2, h.symm⟩, fun ⟨i, h1, h2, h⟩ ↦ ⟨i, ⟨h1, h2⟩, h.symm⟩⟩

/-- **Alikhani–Peng root theorem (complex version).** For $n \ge 3$, every complex root of
$I(C_n, x)$ is real and equals `cycleRoot n i` for some $1 \le i \le \lfloor n / 2 \rfloor$. -/
theorem mem_rootSet_complex_independencePolynomial_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) {z : ℂ} :
    z ∈ (cycleGraph n).independencePolynomial.rootSet ℂ ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ n / 2 ∧ z = (cycleRoot n i : ℂ) := by
  have heq := aroots_toFinset_cycleGraph_eq Complex.ofRealHom Complex.ofReal_injective hn
    fun i hi1 hin ↦ by
      have hcomp : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
        RingHom.ext_int _ _
      rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
        aeval_cycleRoot_cycleGraph hn hi1 hin, map_zero]
  change z ∈ (((cycleGraph n).independencePolynomial.aroots ℂ).toFinset : Set ℂ) ↔ _
  rw [heq]; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_Icc, Complex.ofRealHom_eq_coe]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi.1, hi.2, h.symm⟩, fun ⟨i, h1, h2, h⟩ ↦ ⟨i, ⟨h1, h2⟩, h.symm⟩⟩

/-- For $n \ge 3$, the cycle independence polynomial is squarefree over $\mathbb{Q}$. -/
theorem squarefree_map_rat_independencePolynomial_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    Squarefree ((cycleGraph n).independencePolynomial.map (Int.castRingHom ℚ)) := by
  classical
  let p := (cycleGraph n).independencePolynomial
  let q : Polynomial ℚ := p.map (Int.castRingHom ℚ)
  have hq_deg : q.natDegree = n / 2 := natDegree_map_cycleGraph_eq hn
  have hq_ne : q ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr (independencePolynomial_ne_zero _)
  have hq_map : q.map (algebraMap ℚ ℝ) = p.map (Int.castRingHom ℝ) := by
    rw [Polynomial.map_map]; congr 1
  have hfin_eq : (p.aroots ℝ).toFinset = (Finset.Icc 1 (n / 2)).image (cycleRoot n) := by
    simpa using aroots_toFinset_cycleGraph_eq (RingHom.id ℝ) Function.injective_id hn
      fun i hi1 hin ↦ aeval_cycleRoot_cycleGraph hn hi1 hin
  have hcard_roots : (q.map (algebraMap ℚ ℝ)).roots.card = (q.map (algebraMap ℚ ℝ)).natDegree := by
    have hle := Polynomial.card_roots' (q.map (algebraMap ℚ ℝ))
    have hdeg_real : (q.map (algebraMap ℚ ℝ)).natDegree = n / 2 :=
      hq_map ▸ natDegree_map_cycleGraph_eq hn
    have hge : n / 2 ≤ (q.map (algebraMap ℚ ℝ)).roots.card := by
      rw [← card_image_cycleRoot n, ← hfin_eq, hq_map,
        Subsingleton.elim (Int.castRingHom ℝ) (algebraMap ℤ ℝ)]
      exact Multiset.toFinset_card_le _
    omega
  have hcard_fin : Fintype.card (q.rootSet ℝ) = q.natDegree := by
    have hrootSet : q.rootSet ℝ = p.rootSet ℝ := by
      simp only [Polynomial.rootSet_def, Polynomial.aroots_def, hq_map,
        Subsingleton.elim (Int.castRingHom ℝ) (algebraMap ℤ ℝ)]
    rw [← Nat.card_eq_fintype_card, hrootSet, hq_deg, Nat.card_eq_fintype_card]
    simp only [Polynomial.rootSet_def, Finset.coe_sort_coe, Fintype.card_coe, hfin_eq]
    exact card_image_cycleRoot n
  exact ((Polynomial.card_rootSet_eq_natDegree_iff_of_splits hq_ne
    (Polynomial.splits_iff_card_roots.mpr hcard_roots)).mp hcard_fin).squarefree

private lemma aeval_intCast_real (p : Polynomial ℤ) (k : ℤ) :
    Polynomial.aeval (k : ℝ) p = ((p.eval k : ℤ) : ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma cycleGraph_aeval_neg_inv_sq_pi_div_ne_zero {n d : ℕ} (hn : 3 ≤ n) (hd : 0 < d)
    (hy : 2 * Real.cos (Real.pi / d) ≠ 0)
    (hdiv : ∀ k : ℤ, 2 * (n : ℤ) ≠ (d : ℤ) * (2 * k + 1)) :
    Polynomial.aeval (-1 / (2 * Real.cos (Real.pi / d)) ^ 2)
      (cycleGraph n).independencePolynomial ≠ 0 := by
  intro hev
  have hbridge := aeval_neg_inv_sq_independencePolynomial_cycleGraph hy hn
  rw [hev, mul_zero, Polynomial.Chebyshev.C_two_mul_real_cos] at hbridge
  push_cast at hbridge
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp
    (by linarith : Real.cos ((n : ℝ) * (Real.pi / d)) = 0)
  have hpi := congrArg (fun t : ℝ ↦ t / Real.pi) hk
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [Real.pi_ne_zero] at hpi
  exact hdiv k (by exact_mod_cast (by linarith : 2 * (n : ℝ) = (d : ℝ) * (2 * (k : ℝ) + 1)))

/-- Over $\mathbb{Z}$, $I(C_n, -1) \ne 0$ for all $n \ge 3$. -/
theorem eval_neg_one_independencePolynomial_cycleGraph_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).independencePolynomial.eval (-1 : ℤ) ≠ 0 := by
  intro hev
  have hy : 2 * Real.cos (Real.pi / 3) ≠ 0 := by rw [Real.cos_pi_div_three]; norm_num
  have hne := cycleGraph_aeval_neg_inv_sq_pi_div_ne_zero hn (d := 3) (by decide) hy fun k hk ↦ by
    norm_num at hk; omega
  apply hne
  rw [show -1 / (2 * Real.cos (Real.pi / (3 : ℕ))) ^ 2 = ((-1 : ℤ) : ℝ) by
      push_cast; rw [Real.cos_pi_div_three]; norm_num,
    aeval_intCast_real, hev, Int.cast_zero]

/-- For $n \ge 3$, $I(C_n, -1) \ne 0$ in $\mathbb{R}$. -/
theorem aeval_neg_one_independencePolynomial_cycleGraph_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    Polynomial.aeval (-1 : ℝ) (cycleGraph n).independencePolynomial ≠ 0 := by
  intro hev; apply eval_neg_one_independencePolynomial_cycleGraph_ne_zero hn
  rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, aeval_intCast_real] at hev; exact_mod_cast hev

/-- For even $n \ge 3$, $I(C_n, -1/3) \ne 0$ in $\mathbb{R}$. -/
theorem aeval_neg_one_div_three_cycleGraph_ne_zero_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    Polynomial.aeval (-1 / 3 : ℝ) (cycleGraph n).independencePolynomial ≠ 0 := by
  have hy : 2 * Real.cos (Real.pi / (6 : ℕ)) = Real.sqrt 3 := by
    push_cast; rw [Real.cos_pi_div_six]; ring
  have hne := cycleGraph_aeval_neg_inv_sq_pi_div_ne_zero hn (d := 6) (by decide)
    (by rw [hy]; positivity) fun k hk ↦ by obtain ⟨m, rfl⟩ := heven; norm_num at hk; omega
  rwa [hy, Real.sq_sqrt (by norm_num)] at hne

/-- For odd $n \ge 3$, $I(C_n, -1/2) \ne 0$ in $\mathbb{R}$. -/
theorem aeval_neg_one_div_two_cycleGraph_ne_zero_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Polynomial.aeval (-1 / 2 : ℝ) (cycleGraph n).independencePolynomial ≠ 0 := by
  have hy : 2 * Real.cos (Real.pi / (4 : ℕ)) = Real.sqrt 2 := by
    push_cast; rw [Real.cos_pi_div_four]; ring
  have hne := cycleGraph_aeval_neg_inv_sq_pi_div_ne_zero hn (d := 4) (by decide)
    (by rw [hy]; positivity) fun k hk ↦ by obtain ⟨m, rfl⟩ := hodd; norm_num at hk; omega
  rwa [hy, Real.sq_sqrt (by norm_num)] at hne

end ChebyshevAndRoots

/-! ### 6. Concrete Witnesses -/

section Witnesses

private lemma independencePolynomial_pathGraph_two :
    (pathGraph 2).independencePolynomial = 1 + 2 * Polynomial.X := by
  rw [independencePolynomial_pathGraph_succ_succ 0, independencePolynomial_pathGraph_one,
    independencePolynomial_pathGraph_zero]; ring

/-- Concrete witness for `pathGraph 3`: $I(P_3, x) = 1 + 3x + x^2$. -/
theorem independencePolynomial_pathGraph_three :
    (pathGraph 3).independencePolynomial = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [independencePolynomial_pathGraph_succ_succ 1, independencePolynomial_pathGraph_two,
    independencePolynomial_pathGraph_one]; ring

/-- Concrete witness for `cycleGraph 3`: $I(C_3, x) = 1 + 3x$. -/
theorem independencePolynomial_cycleGraph_three :
    (cycleGraph 3).independencePolynomial = 1 + 3 * Polynomial.X := by
  rw [independencePolynomial_cycleGraph_eq_pathGraph (by omega),
    independencePolynomial_pathGraph_two, independencePolynomial_pathGraph_zero]; ring

/-- Concrete witness for `cycleGraph 4`: $I(C_4, x) = 1 + 4x + 2x^2$. -/
theorem independencePolynomial_cycleGraph_four :
    (cycleGraph 4).independencePolynomial = 1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  rw [independencePolynomial_cycleGraph_eq_pathGraph (by omega),
    independencePolynomial_pathGraph_three, independencePolynomial_pathGraph_one]; ring

/-- Concrete witness for `cycleGraph 5`: $I(C_5, x) = 1 + 5x + 5x^2$. -/
theorem independencePolynomial_cycleGraph_five :
    (cycleGraph 5).independencePolynomial = 1 + 5 * Polynomial.X + 5 * Polynomial.X ^ 2 := by
  have h4 : (pathGraph 4).independencePolynomial = 1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
    rw [independencePolynomial_pathGraph_succ_succ 2, independencePolynomial_pathGraph_three,
      independencePolynomial_pathGraph_two]; ring
  rw [independencePolynomial_cycleGraph_eq_pathGraph (by omega), h4,
    independencePolynomial_pathGraph_two]; ring

end Witnesses

end SimpleGraph
