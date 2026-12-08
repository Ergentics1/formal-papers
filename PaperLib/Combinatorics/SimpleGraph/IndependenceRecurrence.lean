module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Independence Recurrence, Log-Concavity, and Unimodality Conjectures

Reusable Layer-3 theory for the vertex-deletion recurrence of independent-set counts and
independence polynomials, degree and positivity properties of the independence polynomial,
box-product independence numbers, unimodality and log-concavity of independent-set sequences,
broken log-concavity indices, and canonical formulations of the Alavi–Malde–Schwenk–Erdős
tree/forest unimodality conjectures and the Kadrawi–Levit conjecture on canonical Mathlib
`SimpleGraph` carriers.

Note that `SimpleGraph.indepNum_sum` (`(G ⊕g H).indepNum = G.indepNum + H.indepNum`) is already
exported by `PaperLib.Combinatorics.ErdosHajnal.Basic` (transitively via
`PaperLib.Combinatorics.Domination.Contraction`).

## Main declarations

- **Vertex-deletion recurrence**:
  `PaperLib.SimpleGraph.indepSetCount_succ_eq_deleteVertex_add_deleteClosedNeighborhood`,
  `PaperLib.SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood`.
- **Positivity, support, and degree**:
  `PaperLib.SimpleGraph.indepSetCount_pos_of_le_indepNum`,
  `PaperLib.SimpleGraph.indepSetCount_eq_zero_of_indepNum_lt`,
  `PaperLib.SimpleGraph.indepSetCount_pos_iff_le_indepNum`,
  `PaperLib.SimpleGraph.indepSetCount_indepNum_pos`,
  `PaperLib.SimpleGraph.indepSetCount_one`, `PaperLib.SimpleGraph.independencePolynomial_ne_zero`,
  `PaperLib.SimpleGraph.degree_independencePolynomial_eq_indepNum`,
  `PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum`.
- **Box-product independence number**: `PaperLib.SimpleGraph.indepNum_bot_boxProd`.
- **Unimodality, log-concavity, and broken indices**:
  `PaperLib.SimpleGraph.IsUnimodalIndepSeq`,
  `PaperLib.SimpleGraph.Iso.isUnimodalIndepSeq_iff`,
  `PaperLib.SimpleGraph.IsLogConcaveIndepSeq`,
  `PaperLib.SimpleGraph.Iso.isLogConcaveIndepSeq_iff`,
  `PaperLib.SimpleGraph.IsLogConcaveBrokenAt`,
  `PaperLib.SimpleGraph.Iso.isLogConcaveBrokenAt_iff`,
  `PaperLib.SimpleGraph.isLogConcaveBrokenAt_iff_isStrictLogConvexAt`,
  `PaperLib.SimpleGraph.IsLogConcaveBrokenAt.not_isLogConcaveIndepSeq`,
  `PaperLib.SimpleGraph.isLogConcaveIndepSeq_iff_not_exists_isLogConcaveBrokenAt`,
  `PaperLib.SimpleGraph.isLogConcaveIndepSeq_iff_isLogConcaveSeq`,
  `PaperLib.SimpleGraph.IsLogConcaveIndepSeq.isUnimodalIndepSeq`,
  `PaperLib.SimpleGraph.hasLogConcaveCoeffsAt_independencePolynomial_iff`,
  `PaperLib.SimpleGraph.IsLogConcaveIndepSeq.sum`,
  `PaperLib.SimpleGraph.IsLogConcaveIndepSeq.bot_boxProd`.
- **Open conjectures**:
  `PaperLib.SimpleGraph.AlaviMaldeSchwenkErdosTreeUnimodalityConjecture`,
  `PaperLib.SimpleGraph.AlaviMaldeSchwenkErdosForestUnimodalityConjecture`,
  `PaperLib.SimpleGraph.KadrawiLevitConjecture`.
- **Nontrivial concrete witnesses**:
  `PaperLib.SimpleGraph.indepSetCount_bot`, `PaperLib.SimpleGraph.isLogConcaveIndepSeq_bot`,
  `PaperLib.SimpleGraph.isLogConcaveIndepSeq_top`,
  `PaperLib.SimpleGraph.isUnimodalIndepSeq_bot_fin_three`,
  `PaperLib.SimpleGraph.not_isLogConcaveBrokenAt_bot_fin_three`,
  `PaperLib.SimpleGraph.brokenLogConcaveGraph`
  (a 10-vertex witness $K_7 + \overline{K_3}$ that is unimodal yet fails log-concavity at
  $k = 2$).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Vertex-Deletion Recurrence -/

section VertexDeletionRecurrence

variable {V : Type*}

private def subtypeNeValEmb (v : V) : {x : V // x ≠ v} ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private def subtypeClosedComplValEmb (G : SimpleGraph V) (v : V) :
    {x : V // x ∉ G.closedNeighborSet v} ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private noncomputable def indepSuccEquivSum (G : SimpleGraph V) (v : V) (k : ℕ) :
    {I : Finset V // G.IsNIndepSet (k + 1) I} ≃
      {J : Finset {x : V // x ≠ v} // (G.deleteVertex v).IsNIndepSet (k + 1) J} ⊕
        {K : Finset {x : V // x ∉ G.closedNeighborSet v} //
          (G.deleteClosedNeighborhood v).IsNIndepSet k K} := by
  classical
  let fNe := subtypeNeValEmb v
  let fCl := subtypeClosedComplValEmb G v
  refine
    { toFun := fun ⟨I, hI⟩ ↦
        if hv : v ∈ I then
          Sum.inr ⟨I.preimage fCl fCl.injective.injOn, ?_, ?_⟩
        else
          Sum.inl ⟨I.preimage fNe fNe.injective.injOn, ?_, ?_⟩
      invFun := fun
        | Sum.inl ⟨J, hJ⟩ => ⟨J.map fNe, ?_, ?_⟩
        | Sum.inr ⟨K, hK⟩ => ⟨insert v (K.map fCl), ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x hx y hy hxy hadj
    simp only [Finset.mem_coe, Finset.mem_preimage, fCl, subtypeClosedComplValEmb] at hx hy
    exact hI.isIndepSet hx hy (fun h ↦ hxy (Subtype.ext h)) hadj
  · have hmap : (I.preimage fCl fCl.injective.injOn).map fCl = I.erase v := by
      ext w
      simp only [Finset.mem_map, Finset.mem_preimage, fCl, subtypeClosedComplValEmb,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right,
        Finset.mem_erase, mem_closedNeighborSet, not_or]
      refine ⟨fun ⟨⟨hwne, _⟩, hwI⟩ ↦ ⟨hwne, hwI⟩, fun ⟨hwne, hwI⟩ ↦ ⟨⟨hwne, fun hadj ↦ ?_⟩, hwI⟩⟩
      exact hI.isIndepSet hv hwI hwne.symm hadj
    rw [← Finset.card_map fCl, hmap, Finset.card_erase_of_mem hv, hI.card_eq]
    omega
  · intro x hx y hy hxy hadj
    simp only [Finset.mem_coe, Finset.mem_preimage, fNe, subtypeNeValEmb] at hx hy
    exact hI.isIndepSet hx hy (fun h ↦ hxy (Subtype.ext h)) hadj
  · have hmap : (I.preimage fNe fNe.injective.injOn).map fNe = I := by
      ext w
      simp only [Finset.mem_map, Finset.mem_preimage, fNe, subtypeNeValEmb,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hwI⟩ ↦ hwI, fun hwI ↦ ⟨fun h ↦ hv (h ▸ hwI), hwI⟩⟩
    rw [← Finset.card_map fNe, hmap, hI.card_eq]
  · intro a ha b hb hab hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    exact hJ.isIndepSet ha' hb' (fun h ↦ hab (congrArg fNe h)) hadj
  · rw [Finset.card_map, hJ.card_eq]
  · intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe] at ha hb
    rcases ha with ha_eq | ⟨a', ha', rfl⟩ <;> rcases hb with hb_eq | ⟨b', hb', rfl⟩
    · exact hab (ha_eq.trans hb_eq.symm)
    · rw [ha_eq] at hadj; exact b'.2 ((G.mem_closedNeighborSet v b'.1).mpr (Or.inr hadj))
    · rw [hb_eq] at hadj; exact a'.2 ((G.mem_closedNeighborSet v a'.1).mpr (Or.inr hadj.symm))
    · exact hK.isIndepSet ha' hb' (fun h ↦ hab (congrArg fCl h)) hadj
  · have hvnot : v ∉ K.map fCl := by
      simp only [Finset.mem_map, fCl, subtypeClosedComplValEmb, Function.Embedding.coeFn_mk,
        not_exists, not_and]
      intro x _ hx
      exact x.2 ((G.mem_closedNeighborSet v x.1).mpr (Or.inl hx))
    rw [Finset.card_insert_of_notMem hvnot, Finset.card_map, hK.card_eq]
  · rintro ⟨I, hI⟩
    dsimp only
    by_cases hv : v ∈ I <;> split_ifs
    · apply Subtype.ext; ext w
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, fCl,
        subtypeClosedComplValEmb, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
        exists_eq_right, mem_closedNeighborSet, not_or]
      refine ⟨fun h ↦ h.elim (fun hw ↦ hw ▸ hv) (fun h ↦ h.2), fun hwI ↦ ?_⟩
      by_cases hwv : w = v
      · exact Or.inl hwv
      · exact Or.inr ⟨⟨hwv, fun hadj ↦ hI.isIndepSet hv hwI (Ne.symm hwv) hadj⟩, hwI⟩
    · apply Subtype.ext; ext w
      simp only [Finset.mem_map, Finset.mem_preimage, fNe, subtypeNeValEmb,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hwI⟩ ↦ hwI, fun hwI ↦ ⟨fun h ↦ hv (h ▸ hwI), hwI⟩⟩
  · rintro (⟨J, hJ⟩ | ⟨K, hK⟩)
    · have hvnot : v ∉ J.map fNe := by
        simp only [Finset.mem_map, fNe, subtypeNeValEmb, Function.Embedding.coeFn_mk, not_exists,
          not_and]
        exact fun x _ hx ↦ x.2 hx
      dsimp only; split_ifs
      exact congrArg Sum.inl (Subtype.ext (Finset.preimage_map fNe J))
    · have hmem : v ∈ insert v (K.map fCl) := Finset.mem_insert_self v _
      dsimp only; split_ifs
      apply congrArg Sum.inr; apply Subtype.ext; ext x
      simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map, fCl,
        subtypeClosedComplValEmb, Function.Embedding.coeFn_mk]
      refine ⟨?_, fun hxK ↦ Or.inr ⟨x, hxK, rfl⟩⟩
      rintro (hx | ⟨y, hyK, hyx⟩)
      · exact absurd ((G.mem_closedNeighborSet v x.1).mpr (Or.inl hx)) x.2
      · exact (Subtype.ext hyx) ▸ hyK

/-- **Vertex-deletion recurrence** for independent-set counts: for any vertex `v` of a finite graph
`G` and `k : ℕ`, partitioning `(k + 1)`-independent sets into those excluding `v` and those
containing `v` gives $i_{k+1}(G) = i_{k+1}(G - v) + i_k(G - N[v])$. -/
theorem indepSetCount_succ_eq_deleteVertex_add_deleteClosedNeighborhood [Finite V]
    (G : SimpleGraph V) (v : V) (k : ℕ) :
    G.nIndepSetCount (k + 1) =
      (G.deleteVertex v).nIndepSetCount (k + 1) +
        (G.deleteClosedNeighborhood v).nIndepSetCount k := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [indepSetCount_def, indepSetCount_def, indepSetCount_def,
    Nat.card_congr (indepSuccEquivSum G v k), Nat.card_sum]

/-- **Vertex-deletion recurrence** for the independence polynomial:
$$I(G; X) = I(G - v; X) + X\,I(G - N[v]; X).$$ -/
theorem independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype {x : V // x ≠ v}]
    [Fintype {x : V // x ∉ G.closedNeighborSet v}] :
    G.independencePolynomial =
      (G.deleteVertex v).independencePolynomial +
        Polynomial.X * (G.deleteClosedNeighborhood v).independencePolynomial := by
  ext k
  rcases k with _ | k
  · simp [coeff_independencePolynomial]
  · simp [coeff_independencePolynomial,
      indepSetCount_succ_eq_deleteVertex_add_deleteClosedNeighborhood G v k]

end VertexDeletionRecurrence

/-! ### 2. Positivity, Support, and Degree of `independencePolynomial` -/

section SupportAndDegree

variable {V : Type*}

/-- Every size `k ≤ G.indepNum` is realized by at least one independent set in a finite graph `G`.
-/
theorem indepSetCount_pos_of_le_indepNum [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ G.indepNum) : 0 < G.nIndepSetCount k := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq (hk.trans hI.card_eq.ge)
  have hJ : G.IsNIndepSet k J := ⟨hI.isIndepSet.mono (Finset.coe_subset.mpr hJI), hJcard⟩
  have : Nonempty {S : Finset V // G.IsNIndepSet k S} := ⟨⟨J, hJ⟩⟩
  rw [indepSetCount_def]
  exact Nat.card_pos

/-- No independent set in a finite graph `G` has size strictly exceeding `G.indepNum`. -/
theorem indepSetCount_eq_zero_of_indepNum_lt [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.indepNum < k) : G.nIndepSetCount k = 0 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have : IsEmpty {S : Finset V // G.IsNIndepSet k S} :=
    ⟨fun ⟨S, hS⟩ ↦ absurd (hS.card_eq ▸ hS.isIndepSet.card_le_indepNum) hk.not_ge⟩
  rw [indepSetCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero]

/-- A finite graph `G` has a `k`-independent set iff `k ≤ G.indepNum`. -/
theorem indepSetCount_pos_iff_le_indepNum [Finite V] {G : SimpleGraph V} {k : ℕ} :
    0 < G.nIndepSetCount k ↔ k ≤ G.indepNum :=
  ⟨fun hpos ↦ by_contra fun hk ↦
    (Nat.pos_iff_ne_zero.mp hpos) (indepSetCount_eq_zero_of_indepNum_lt (not_le.mp hk)),
    indepSetCount_pos_of_le_indepNum⟩

/-- Every finite graph has at least one maximum independent set (`0 < G.nIndepSetCount G.indepNum`).
-/
theorem indepSetCount_indepNum_pos [Finite V] (G : SimpleGraph V) :
    0 < G.nIndepSetCount G.indepNum :=
  indepSetCount_pos_of_le_indepNum le_rfl

/-- Every singleton vertex subset is a `1`-independent set, so `G.nIndepSetCount 1 = Nat.card V`. -/
theorem indepSetCount_one (G : SimpleGraph V) : G.nIndepSetCount 1 = Nat.card V := by
  classical
  rw [indepSetCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ (Finset.card_eq_one.mp hI.card_eq).choose
      invFun := fun v ↦ ⟨{v}, ⟨by simp [IsIndepSet], Finset.card_singleton v⟩⟩
      left_inv := fun ⟨I, hI⟩ ↦ Subtype.ext (Finset.card_eq_one.mp hI.card_eq).choose_spec.symm
      right_inv := fun v ↦ by
        dsimp only
        set c := (Finset.card_eq_one.mp (Finset.card_singleton v)).choose
        have hv : ({v} : Finset V) = {c} :=
          (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec
        exact (Finset.singleton_inj.mp hv).symm }

/-- The independence polynomial of any finite graph is nonzero (its constant coefficient is `1`). -/
theorem independencePolynomial_ne_zero [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h
  simp [coeff_independencePolynomial] at h0

/-- The degree of `G.independencePolynomial` equals `G.indepNum`. -/
theorem degree_independencePolynomial_eq_indepNum [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial.degree = G.indepNum := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    have hlt : G.indepNum < m := by exact_mod_cast hm
    rw [coeff_independencePolynomial, indepSetCount_eq_zero_of_indepNum_lt hlt, Nat.cast_zero]
  · refine Polynomial.le_degree_of_ne_zero ?_
    rw [coeff_independencePolynomial]
    exact_mod_cast (indepSetCount_indepNum_pos G).ne'

/-- The natural degree of `G.independencePolynomial` equals `G.indepNum`. -/
theorem natDegree_independencePolynomial_eq_indepNum [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial.natDegree = G.indepNum :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_independencePolynomial_eq_indepNum G)

end SupportAndDegree

/-! ### 3. Box-Product Independence Number -/

section BoxProdIndepNum

/-- The independence number of `m` disjoint copies `(⊥ : SimpleGraph (Fin m)) □ G` equals
`m * G.indepNum`. -/
theorem indepNum_bot_boxProd {V : Type*} [Finite V] (m : ℕ) (G : SimpleGraph V) :
    ((⊥ : SimpleGraph (Fin m)) □ G).indepNum = m * G.indepNum := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [← natDegree_independencePolynomial_eq_indepNum, independencePolynomial_bot_boxProd,
    Polynomial.natDegree_pow' (pow_ne_zero m (Polynomial.leadingCoeff_ne_zero.mpr
      (independencePolynomial_ne_zero G))), natDegree_independencePolynomial_eq_indepNum]

end BoxProdIndepNum

/-! ### 4. Unimodality, Log-Concavity, and Broken Indices -/

section SequenceProperties

variable {V W : Type*}

private lemma isUnimodalFin_congr_len {a b : ℕ} {f g : ℕ → ℕ} (hab : a = b)
    (hfg : ∀ k, f k = g k) :
    IsUnimodalFin (fun i : Fin a ↦ f i) ↔ IsUnimodalFin (fun i : Fin b ↦ g i) := by
  have hfun : f = g := funext hfg
  subst hab hfun
  rfl

private lemma isLogConcaveFin_congr_len {a b : ℕ} {f g : ℕ → ℕ} (hab : a = b)
    (hfg : ∀ k, f k = g k) :
    IsLogConcaveFin (fun i : Fin a ↦ f i) ↔ IsLogConcaveFin (fun i : Fin b ↦ g i) := by
  have hfun : f = g := funext hfg
  subst hab hfun
  rfl

/-- A simple graph `G` has a **unimodal independent-set sequence** if the sequence
`k ↦ G.nIndepSetCount k` on `0, ..., G.indepNum` satisfies `IsUnimodalFin`. -/
@[expose] def IsUnimodalIndepSeq (G : SimpleGraph V) : Prop :=
  IsUnimodalFin (fun i : Fin (G.indepNum + 1) ↦ G.nIndepSetCount i)

/-- Definitional equation for `PaperLib.SimpleGraph.IsUnimodalIndepSeq`. -/
lemma isUnimodalIndepSeq_def (G : SimpleGraph V) :
    IsUnimodalIndepSeq G = IsUnimodalFin (fun i : Fin (G.indepNum + 1) ↦ G.nIndepSetCount i) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsUnimodalIndepSeq`. -/
@[simp, grind =]
lemma isUnimodalIndepSeq_iff {G : SimpleGraph V} :
    IsUnimodalIndepSeq G ↔ IsUnimodalFin (fun i : Fin (G.indepNum + 1) ↦ G.nIndepSetCount i) :=
  Iff.rfl

/-- Graph isomorphisms preserve unimodality of the independent-set sequence. -/
theorem Iso.isUnimodalIndepSeq_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsUnimodalIndepSeq G ↔ IsUnimodalIndepSeq H :=
  isUnimodalFin_congr_len (congrArg (· + 1) (indepNum_congr e)) e.indepSetCount_eq

/-- A simple graph `G` has a **log-concave independent-set sequence** if the sequence
`k ↦ G.nIndepSetCount k` on `0, ..., G.indepNum` satisfies `IsLogConcaveFin`. -/
@[expose] def IsLogConcaveIndepSeq (G : SimpleGraph V) : Prop :=
  IsLogConcaveFin (fun i : Fin (G.indepNum + 1) ↦ G.nIndepSetCount i)

/-- Definitional equation for `PaperLib.SimpleGraph.IsLogConcaveIndepSeq`. -/
lemma isLogConcaveIndepSeq_def (G : SimpleGraph V) :
    IsLogConcaveIndepSeq G = IsLogConcaveFin (fun i : Fin (G.indepNum + 1) ↦ G.nIndepSetCount i) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsLogConcaveIndepSeq`. -/
@[simp, grind =]
lemma isLogConcaveIndepSeq_iff {G : SimpleGraph V} :
    IsLogConcaveIndepSeq G ↔ IsLogConcaveFin (fun i : Fin (G.indepNum + 1) ↦ G.nIndepSetCount i) :=
  Iff.rfl

/-- Graph isomorphisms preserve log-concavity of the independent-set sequence. -/
theorem Iso.isLogConcaveIndepSeq_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsLogConcaveIndepSeq G ↔ IsLogConcaveIndepSeq H :=
  isLogConcaveFin_congr_len (congrArg (· + 1) (indepNum_congr e)) e.indepSetCount_eq

/-- The independent-set sequence of a graph `G` **breaks log-concavity at index `k`** if
`1 ≤ k`, `k + 1 ≤ G.indepNum`, and $i_k(G)^2 < i_{k - 1}(G)\,i_{k + 1}(G)$. -/
@[expose] def IsLogConcaveBrokenAt (G : SimpleGraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧ k + 1 ≤ G.indepNum ∧
    G.nIndepSetCount k ^ 2 < G.nIndepSetCount (k - 1) * G.nIndepSetCount (k + 1)

/-- Definitional equation for `PaperLib.SimpleGraph.IsLogConcaveBrokenAt`. -/
lemma isLogConcaveBrokenAt_def (G : SimpleGraph V) (k : ℕ) :
    IsLogConcaveBrokenAt G k =
      (1 ≤ k ∧ k + 1 ≤ G.indepNum ∧
        G.nIndepSetCount k ^ 2 < G.nIndepSetCount (k - 1) * G.nIndepSetCount (k + 1)) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsLogConcaveBrokenAt`. -/
@[grind =]
lemma isLogConcaveBrokenAt_iff {G : SimpleGraph V} {k : ℕ} :
    IsLogConcaveBrokenAt G k ↔
      1 ≤ k ∧ k + 1 ≤ G.indepNum ∧
        G.nIndepSetCount k ^ 2 < G.nIndepSetCount (k - 1) * G.nIndepSetCount (k + 1) := Iff.rfl

/-- Graph isomorphisms preserve broken log-concavity indices. -/
theorem Iso.isLogConcaveBrokenAt_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    IsLogConcaveBrokenAt G k ↔ IsLogConcaveBrokenAt H k := by
  rw [PaperLib.SimpleGraph.isLogConcaveBrokenAt_iff,
    PaperLib.SimpleGraph.isLogConcaveBrokenAt_iff,
    indepNum_congr e, e.indepSetCount_eq, e.indepSetCount_eq, e.indepSetCount_eq]

/-- Breaking log-concavity at `k` is equivalent to strict log-convexity of `G.nIndepSetCount` at
`k` (since positive `i_{k + 1}(G)` forces `k + 1 ≤ G.indepNum`). -/
theorem isLogConcaveBrokenAt_iff_isStrictLogConvexAt [Finite V] (G : SimpleGraph V) (k : ℕ) :
    IsLogConcaveBrokenAt G k ↔ IsStrictLogConvexAt G.nIndepSetCount k := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
  by_contra hnot
  have h0 : G.nIndepSetCount (k + 1) = 0 := indepSetCount_eq_zero_of_indepNum_lt (not_le.mp hnot)
  have hlt := h.2
  rw [h0, mul_zero] at hlt
  exact Nat.not_lt_zero _ hlt

/-- A broken log-concavity witness refutes `IsLogConcaveIndepSeq G`. -/
theorem IsLogConcaveBrokenAt.not_isLogConcaveIndepSeq {G : SimpleGraph V} {k : ℕ}
    (hk : IsLogConcaveBrokenAt G k) : ¬ IsLogConcaveIndepSeq G := by
  rcases hk with ⟨hk1, hk2, hk3⟩
  intro hlc
  have hstep := hlc (k - 1) (by omega)
  dsimp only at hstep
  rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hstep
  exact hk3.not_ge hstep

/-- A graph has a log-concave independent-set sequence iff no index breaks log-concavity. -/
theorem isLogConcaveIndepSeq_iff_not_exists_isLogConcaveBrokenAt (G : SimpleGraph V) :
    IsLogConcaveIndepSeq G ↔ ¬ ∃ k : ℕ, IsLogConcaveBrokenAt G k := by
  refine ⟨fun h ⟨k, hk⟩ ↦ hk.not_isLogConcaveIndepSeq h, fun h k hk ↦ ?_⟩
  by_contra hnot
  refine h ⟨k + 1, by omega, by omega, ?_⟩
  simpa using not_le.mp hnot

/-- For a finite graph `G`, log-concavity on `0, ..., G.indepNum` is equivalent to global
log-concavity of `G.nIndepSetCount : ℕ → ℕ`. -/
theorem isLogConcaveIndepSeq_iff_isLogConcaveSeq [Finite V] (G : SimpleGraph V) :
    IsLogConcaveIndepSeq G ↔ IsLogConcaveSeq G.nIndepSetCount := by
  refine ⟨fun h n hn ↦ ?_, fun h ↦ h.isLogConcaveFin (G.indepNum + 1)⟩
  by_cases hn_le : n + 1 ≤ G.indepNum
  · exact (isLogConcaveFin_iff_forall_isLogConcaveAt G.nIndepSetCount (G.indepNum + 1)).mp h n hn
      (by omega)
  · have h0 : G.nIndepSetCount (n + 1) = 0 :=
      indepSetCount_eq_zero_of_indepNum_lt (not_le.mp hn_le)
    rw [isLogConcaveAt_iff, h0, mul_zero]
    exact ⟨hn, Nat.zero_le _⟩

/-- Every finite graph with a log-concave independent-set sequence has a unimodal independent-set
sequence. -/
theorem IsLogConcaveIndepSeq.isUnimodalIndepSeq [Finite V] {G : SimpleGraph V}
    (hG : IsLogConcaveIndepSeq G) : IsUnimodalIndepSeq G := by
  let a : Fin (G.indepNum + 1) → ℤ := fun i ↦ (G.nIndepSetCount i : ℤ)
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ Nat.cast_nonneg _
  have hnoz : HasNoInternalZerosFin a := hasNoInternalZerosFin_of_pos fun i ↦
    Nat.cast_pos.mpr (indepSetCount_pos_of_le_indepNum (Nat.lt_succ_iff.mp i.2))
  have hlc : IsLogConcaveFin a := fun k hk ↦ by dsimp only [a]; exact_mod_cast hG k hk
  obtain ⟨m, hm1, hm2⟩ := hlc.isUnimodalFin (Nat.succ_pos G.indepNum) ha0 hnoz
  refine ⟨m, fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
  · exact Int.ofNat_le.mp (hm1 i j hij hjm)
  · exact Int.ofNat_le.mp (hm2 i j hmi hij)

/-- Coefficient log-concavity of `G.independencePolynomial` up to degree `G.indepNum` is equivalent
to `IsLogConcaveIndepSeq G`. -/
theorem hasLogConcaveCoeffsAt_independencePolynomial_iff [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial.HasLogConcaveCoeffsAt G.indepNum ↔ IsLogConcaveIndepSeq G := by
  rw [Polynomial.hasLogConcaveCoeffsAt_iff, isLogConcaveIndepSeq_iff]
  have hdeg : G.independencePolynomial.degree ≤ G.indepNum :=
    (degree_independencePolynomial_eq_indepNum G).le
  have hnn : ∀ i : Fin (G.indepNum + 1), 0 ≤ G.independencePolynomial.coeff i := fun i ↦ by
    rw [coeff_independencePolynomial]; exact Nat.cast_nonneg _
  have hnoz : HasNoInternalZerosFin (fun i : Fin (G.indepNum + 1) ↦
      G.independencePolynomial.coeff i) := by
    refine hasNoInternalZerosFin_of_pos fun i ↦ ?_
    rw [coeff_independencePolynomial]
    exact Nat.cast_pos.mpr (indepSetCount_pos_of_le_indepNum (Nat.lt_succ_iff.mp i.2))
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ⟨hdeg, hnn, hnoz, fun k hk ↦ ?_⟩⟩
  · have := h.2.2.2 k hk
    simp only [coeff_independencePolynomial] at this
    exact_mod_cast this
  · simp only [coeff_independencePolynomial]
    exact_mod_cast h k hk

/-- Log-concavity of the independent-set sequence is closed under disjoint graph sums `G ⊕g H`. -/
theorem IsLogConcaveIndepSeq.sum [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsLogConcaveIndepSeq G) (hH : IsLogConcaveIndepSeq H) :
    IsLogConcaveIndepSeq (G ⊕g H) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W := Fintype.ofFinite W
  rw [← hasLogConcaveCoeffsAt_independencePolynomial_iff, independencePolynomial_sum, indepNum_sum]
  exact ((hasLogConcaveCoeffsAt_independencePolynomial_iff G).mpr hG).mul
    ((hasLogConcaveCoeffsAt_independencePolynomial_iff H).mpr hH)

/-- Log-concavity of the independent-set sequence is closed under `m`-copy disjoint box products
`(⊥ : SimpleGraph (Fin m)) □ G`. -/
theorem IsLogConcaveIndepSeq.bot_boxProd [Finite V] (m : ℕ) {G : SimpleGraph V}
    (hG : IsLogConcaveIndepSeq G) :
    IsLogConcaveIndepSeq ((⊥ : SimpleGraph (Fin m)) □ G) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [← hasLogConcaveCoeffsAt_independencePolynomial_iff, independencePolynomial_bot_boxProd,
    indepNum_bot_boxProd]
  have hGp : G.independencePolynomial.HasLogConcaveCoeffsAt G.indepNum :=
    (hasLogConcaveCoeffsAt_independencePolynomial_iff G).mpr hG
  induction m with
  | zero =>
    rw [pow_zero, zero_mul]
    exact Polynomial.hasUltraLogConcaveCoeffsAt_zero_one.hasLogConcaveCoeffsAt
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hGp

end SequenceProperties

/-! ### 5. Unimodality and Broken Log-Concavity Conjectures -/

section OpenConjectures

/-- The **Alavi–Malde–Schwenk–Erdős Tree Unimodality Conjecture** (Y. Alavi, P. J. Malde,
A. J. Schwenk, and P. Erdős, *The vertex independence sequence of a graph is not constrained*,
Congr. Numer. 58 (1987), Problem 3): the independent-set sequence of every finite tree is unimodal.
-/
@[expose] def AlaviMaldeSchwenkErdosTreeUnimodalityConjecture : Prop :=
  ∀ {n : ℕ} (T : SimpleGraph (Fin n)), T.IsTree → IsUnimodalIndepSeq T

/-- Definitional equation for
`PaperLib.SimpleGraph.AlaviMaldeSchwenkErdosTreeUnimodalityConjecture`. -/
lemma alaviMaldeSchwenkErdosTreeUnimodalityConjecture_def :
    AlaviMaldeSchwenkErdosTreeUnimodalityConjecture =
      (∀ {n : ℕ} (T : SimpleGraph (Fin n)), T.IsTree → IsUnimodalIndepSeq T) := rfl

/-- Characterization of
`PaperLib.SimpleGraph.AlaviMaldeSchwenkErdosTreeUnimodalityConjecture`. -/
lemma alaviMaldeSchwenkErdosTreeUnimodalityConjecture_iff :
    AlaviMaldeSchwenkErdosTreeUnimodalityConjecture ↔
      ∀ {n : ℕ} (T : SimpleGraph (Fin n)), T.IsTree → IsUnimodalIndepSeq T := Iff.rfl

/-- Universe-polymorphic elimination of the Alavi–Malde–Schwenk–Erdős tree unimodality conjecture
to any finite vertex type `V : Type u`. -/
theorem AlaviMaldeSchwenkErdosTreeUnimodalityConjecture.isUnimodalIndepSeq.{u}
    (h : AlaviMaldeSchwenkErdosTreeUnimodalityConjecture) {V : Type u} [Finite V]
    (T : SimpleGraph V) (hT : T.IsTree) : IsUnimodalIndepSeq T := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let T' : SimpleGraph (Fin (Fintype.card V)) := T.comap e.symm
  let iso : T ≃g T' := (Iso.comap e.symm T).symm
  exact (Iso.isUnimodalIndepSeq_iff iso).mpr (h T' (iso.isTree_iff.mp hT))

/-- The **Alavi–Malde–Schwenk–Erdős Forest Unimodality Conjecture** (Y. Alavi, P. J. Malde,
A. J. Schwenk, and P. Erdős, *The vertex independence sequence of a graph is not constrained*,
Congr. Numer. 58 (1987), Problem 3): the independent-set sequence of every finite forest (acyclic
graph) is unimodal. -/
@[expose] def AlaviMaldeSchwenkErdosForestUnimodalityConjecture : Prop :=
  ∀ {n : ℕ} (F : SimpleGraph (Fin n)), F.IsAcyclic → IsUnimodalIndepSeq F

/-- Definitional equation for
`PaperLib.SimpleGraph.AlaviMaldeSchwenkErdosForestUnimodalityConjecture`. -/
lemma alaviMaldeSchwenkErdosForestUnimodalityConjecture_def :
    AlaviMaldeSchwenkErdosForestUnimodalityConjecture =
      (∀ {n : ℕ} (F : SimpleGraph (Fin n)), F.IsAcyclic → IsUnimodalIndepSeq F) := rfl

/-- Characterization of
`PaperLib.SimpleGraph.AlaviMaldeSchwenkErdosForestUnimodalityConjecture`. -/
lemma alaviMaldeSchwenkErdosForestUnimodalityConjecture_iff :
    AlaviMaldeSchwenkErdosForestUnimodalityConjecture ↔
      ∀ {n : ℕ} (F : SimpleGraph (Fin n)), F.IsAcyclic → IsUnimodalIndepSeq F := Iff.rfl

/-- Universe-polymorphic elimination of the Alavi–Malde–Schwenk–Erdős forest unimodality conjecture
to any finite vertex type `V : Type u`. -/
theorem AlaviMaldeSchwenkErdosForestUnimodalityConjecture.isUnimodalIndepSeq.{u}
    (h : AlaviMaldeSchwenkErdosForestUnimodalityConjecture) {V : Type u} [Finite V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) : IsUnimodalIndepSeq F := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F' : SimpleGraph (Fin (Fintype.card V)) := F.comap e.symm
  let iso : F ≃g F' := (Iso.comap e.symm F).symm
  exact (Iso.isUnimodalIndepSeq_iff iso).mpr (h F' (iso.isAcyclic_iff.mp hF))

/-- The forest unimodality conjecture implies the tree unimodality conjecture. -/
theorem AlaviMaldeSchwenkErdosForestUnimodalityConjecture.treeConjecture
    (h : AlaviMaldeSchwenkErdosForestUnimodalityConjecture) :
    AlaviMaldeSchwenkErdosTreeUnimodalityConjecture :=
  fun T hT ↦ h T hT.isAcyclic

/-- The **Kadrawi–Levit Conjecture** (O. Kadrawi and V. E. Levit, *The independence polynomial of
trees is not always log-concave starting from order 26*, arXiv:2305.01784 (2023)): for every integer
$\ell \ge 1$, there exists a finite tree $T$ with $\alpha(T) > \ell$ whose independent-set sequence
breaks log-concavity at index $\alpha(T) - \ell$. -/
@[expose] def KadrawiLevitConjecture : Prop :=
  ∀ ⦃ℓ : ℕ⦄, 1 ≤ ℓ → ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
    T.IsTree ∧ ℓ < T.indepNum ∧ IsLogConcaveBrokenAt T (T.indepNum - ℓ)

/-- Definitional equation for `PaperLib.SimpleGraph.KadrawiLevitConjecture`. -/
lemma kadrawiLevitConjecture_def :
    KadrawiLevitConjecture =
      (∀ ⦃ℓ : ℕ⦄, 1 ≤ ℓ → ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
        T.IsTree ∧ ℓ < T.indepNum ∧ IsLogConcaveBrokenAt T (T.indepNum - ℓ)) := rfl

/-- Characterization of `PaperLib.SimpleGraph.KadrawiLevitConjecture`. -/
lemma kadrawiLevitConjecture_iff :
    KadrawiLevitConjecture ↔
      ∀ ⦃ℓ : ℕ⦄, 1 ≤ ℓ → ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
        T.IsTree ∧ ℓ < T.indepNum ∧ IsLogConcaveBrokenAt T (T.indepNum - ℓ) := Iff.rfl

/-- Universe-polymorphic instantiation of `PaperLib.SimpleGraph.KadrawiLevitConjecture` into
`Type u`. -/
theorem KadrawiLevitConjecture.exists_tree.{u} (h : KadrawiLevitConjecture)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (V : Type u) (_ : Fintype V) (T : SimpleGraph V),
      T.IsTree ∧ ℓ < T.indepNum ∧ IsLogConcaveBrokenAt T (T.indepNum - ℓ) := by
  obtain ⟨n, T, hT, hlt, hbr⟩ := h hℓ
  let V : Type u := ULift.{u} (Fin n)
  let T' : SimpleGraph V := T.comap Equiv.ulift
  let iso : T' ≃g T := Iso.comap Equiv.ulift T
  refine ⟨V, inferInstance, T', iso.isTree_iff.mpr hT, ?_, ?_⟩
  · rwa [indepNum_congr iso]
  · rw [indepNum_congr iso]
    exact (Iso.isLogConcaveBrokenAt_iff iso _).mpr hbr

end OpenConjectures

/-! ### 6. Nontrivial Concrete Witnesses -/

section Witnesses

/-- In an edgeless finite graph on `V`, `indepSetCount k = (Nat.card V).choose k`. -/
theorem indepSetCount_bot {V : Type*} [Finite V] (k : ℕ) :
    (⊥ : SimpleGraph V).nIndepSetCount k = (Nat.card V).choose k := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [indepSetCount_def, Nat.card_eq_fintype_card]
  conv_rhs => rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_powersetCard,
    ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI.card_eq⟩⟩
      invFun := fun ⟨I, hI⟩ ↦ ⟨I, ⟨fun _ _ _ _ _ h ↦ h, (Finset.mem_powersetCard.mp hI).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The independent-set sequence of any finite edgeless graph is log-concave. -/
theorem isLogConcaveIndepSeq_bot {V : Type*} [Finite V] :
    IsLogConcaveIndepSeq (⊥ : SimpleGraph V) := by
  rw [isLogConcaveIndepSeq_iff]
  have hind : (⊥ : SimpleGraph V).indepNum = Nat.card V := by
    rw [← cliqueNum_compl, compl_bot, cliqueNum_top]
  intro k hk
  dsimp only
  rw [indepSetCount_bot, indepSetCount_bot, indepSetCount_bot]
  have h := (isUltraLogConcaveFin_choose ℤ (Nat.card V)).isLogConcaveFin k (by omega)
  exact_mod_cast h

/-- The independent-set sequence of any finite complete graph is log-concave (its independence
number is at most `1`). -/
theorem isLogConcaveIndepSeq_top {V : Type*} [Finite V] :
    IsLogConcaveIndepSeq (⊤ : SimpleGraph V) := by
  have hind : (⊤ : SimpleGraph V).indepNum ≤ 1 := by
    cases isEmpty_or_nonempty V
    · rw [← cliqueNum_compl, cliqueNum_of_isEmpty]; exact Nat.zero_le 1
    · rw [← cliqueNum_compl, compl_top, cliqueNum_bot]
  exact isLogConcaveFin_of_le_two (Nat.succ_le_succ hind) _

/-- Nontrivial witness: the edgeless graph on `Fin 3` has a unimodal independent-set sequence. -/
theorem isUnimodalIndepSeq_bot_fin_three :
    IsUnimodalIndepSeq (⊥ : SimpleGraph (Fin 3)) :=
  (isLogConcaveIndepSeq_bot (V := Fin 3)).isUnimodalIndepSeq

/-- Nontrivial witness: log-concavity never breaks in the edgeless graph on `Fin 3`. -/
theorem not_isLogConcaveBrokenAt_bot_fin_three (k : ℕ) :
    ¬ IsLogConcaveBrokenAt (⊥ : SimpleGraph (Fin 3)) k :=
  fun hk ↦ hk.not_isLogConcaveIndepSeq isLogConcaveIndepSeq_bot

/-- The 10-vertex join $K_7 + \overline{K_3}$ on `Fin 7 ⊕ Fin 3`, the minimum-order graph whose
independent-set sequence `(1, 10, 3, 1)` is unimodal yet fails log-concavity at index `2`. -/
@[expose] def brokenLogConcaveGraph : SimpleGraph (Fin 7 ⊕ Fin 3) where
  Adj
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr _, Sum.inr _ => False
  symm.symm
    | Sum.inl _, Sum.inl _, h => h.symm
    | Sum.inl _, Sum.inr _, _ => trivial
    | Sum.inr _, Sum.inl _, _ => trivial
    | Sum.inr _, Sum.inr _, h => h
  loopless.irrefl
    | Sum.inl _, h => h rfl
    | Sum.inr _, h => h

private lemma brokenLogConcaveGraph_subset_inr_of_two_le {I : Finset (Fin 7 ⊕ Fin 3)}
    (hI : brokenLogConcaveGraph.IsIndepSet (I : Set (Fin 7 ⊕ Fin 3))) (hcard : 2 ≤ I.card) :
    ∀ x ∈ I, ∃ j : Fin 3, x = Sum.inr j := by
  intro x hx
  rcases x with i | j
  · obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne hcard (Sum.inl i)
    exfalso
    rcases y with i' | j'
    · exact hI hx hy hxy.symm (show i ≠ i' from fun h ↦ hxy (congrArg Sum.inl h.symm))
    · exact hI hx hy hxy.symm trivial
  · exact ⟨j, rfl⟩

private lemma brokenLogConcaveGraph_indepSetCount_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    brokenLogConcaveGraph.nIndepSetCount k = (3 : ℕ).choose k := by
  classical
  let f : Fin 3 ↪ Fin 7 ⊕ Fin 3 := ⟨Sum.inr, Sum.inr_injective⟩
  rw [indepSetCount_def, Nat.card_eq_fintype_card]
  conv_rhs => rw [← Fintype.card_fin 3, ← Finset.card_univ, ← Finset.card_powersetCard,
    ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ ⟨I.preimage f f.injective.injOn, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨T.map f, ?_, ?_⟩
      left_inv := fun ⟨I, hI⟩ ↦ Subtype.ext ?_
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext (Finset.preimage_map f T) }
  · have hsub := brokenLogConcaveGraph_subset_inr_of_two_le hI.isIndepSet (hI.card_eq ▸ hk)
    have hmap : (I.preimage f f.injective.injOn).map f = I := by
      ext x
      simp only [Finset.mem_map, Finset.mem_preimage, f, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ let ⟨j, hj⟩ := hsub x hx; ⟨j, hj ▸ hx, hj.symm⟩⟩
    rw [← Finset.card_map f, hmap, hI.card_eq]
  · intro a ha b hb _ hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, f, Function.Embedding.coeFn_mk]
      at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    exact hadj
  · rw [Finset.card_map, (Finset.mem_powersetCard.mp hT).2]
  · have hsub := brokenLogConcaveGraph_subset_inr_of_two_le hI.isIndepSet (hI.card_eq ▸ hk)
    ext x
    simp only [Finset.mem_map, Finset.mem_preimage, f, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ let ⟨j, hj⟩ := hsub x hx; ⟨j, hj ▸ hx, hj.symm⟩⟩

/-- `brokenLogConcaveGraph` ($K_7 + \overline{K_3}$) has independence number `3`. -/
theorem brokenLogConcaveGraph_indepNum : brokenLogConcaveGraph.indepNum = 3 := by
  refine le_antisymm ?_ ?_
  · by_cases h2 : 2 ≤ brokenLogConcaveGraph.indepNum
    · have hpos := indepSetCount_indepNum_pos brokenLogConcaveGraph
      rw [brokenLogConcaveGraph_indepSetCount_of_two_le h2] at hpos
      by_contra hgt
      rw [Nat.choose_eq_zero_of_lt (not_le.mp hgt)] at hpos
      exact Nat.lt_irrefl 0 hpos
    · omega
  · have hpos : 0 < brokenLogConcaveGraph.nIndepSetCount 3 := by
      rw [brokenLogConcaveGraph_indepSetCount_of_two_le (by decide)]; decide
    exact indepSetCount_pos_iff_le_indepNum.mp hpos

/-- `brokenLogConcaveGraph` breaks log-concavity at index `2` ($3^2 = 9 < 10 \cdot 1$). -/
theorem brokenLogConcaveGraph_isLogConcaveBrokenAt_two :
    IsLogConcaveBrokenAt brokenLogConcaveGraph 2 := by
  rw [isLogConcaveBrokenAt_iff, brokenLogConcaveGraph_indepNum, indepSetCount_one,
    brokenLogConcaveGraph_indepSetCount_of_two_le (by decide),
    brokenLogConcaveGraph_indepSetCount_of_two_le (by decide)]
  norm_num

/-- `brokenLogConcaveGraph` does not have a log-concave independent-set sequence. -/
theorem not_isLogConcaveIndepSeq_brokenLogConcaveGraph :
    ¬ IsLogConcaveIndepSeq brokenLogConcaveGraph :=
  brokenLogConcaveGraph_isLogConcaveBrokenAt_two.not_isLogConcaveIndepSeq

/-- `brokenLogConcaveGraph` still has a unimodal independent-set sequence `(1, 10, 3, 1)` with mode
at index `1`. -/
theorem isUnimodalIndepSeq_brokenLogConcaveGraph :
    IsUnimodalIndepSeq brokenLogConcaveGraph := by
  rw [isUnimodalIndepSeq_iff]
  have h1 : brokenLogConcaveGraph.nIndepSetCount 1 = 10 := by rw [indepSetCount_one]; simp
  have h2 : brokenLogConcaveGraph.nIndepSetCount 2 = 3 := by
    rw [brokenLogConcaveGraph_indepSetCount_of_two_le (by decide)]; decide
  have h3 : brokenLogConcaveGraph.nIndepSetCount 3 = 1 := by
    rw [brokenLogConcaveGraph_indepSetCount_of_two_le (by decide)]; decide
  refine ⟨⟨1, by rw [brokenLogConcaveGraph_indepNum]; decide⟩,
    IsModeOfFin.of_adjacent (fun i hi him ↦ ?_) (fun j hj hmj ↦ ?_)⟩
  · have hi0 : i.1 = 0 := by change i.1 < 1 at him; omega
    dsimp only; rw [hi0, zero_add, indepSetCount_zero, h1]; decide
  · have hj_lt : j.1 + 1 < 4 := by simpa [brokenLogConcaveGraph_indepNum] using hj
    have hj_ge : 1 ≤ j.1 := by change 1 ≤ j.1 at hmj; exact hmj
    dsimp only
    rcases Nat.eq_or_lt_of_le hj_ge with hj1 | hj2
    · rw [← hj1, h1, h2]; decide
    · rw [show j.1 = 2 by omega, h2, h3]; decide

/-- Nontrivial separation witnesses: graphs with log-concave independent-set sequences exist, and
graphs with unimodal yet non-log-concave independent-set sequences also exist. -/
theorem exists_nontrivial_indepSeq_logConcave_and_broken :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Nontrivial V ∧ IsLogConcaveIndepSeq G) ∧
      (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (k : ℕ),
        Nontrivial V ∧ IsUnimodalIndepSeq G ∧ IsLogConcaveBrokenAt G k ∧
          ¬ IsLogConcaveIndepSeq G) :=
  ⟨⟨Fin 3, inferInstance, ⊥, inferInstance, isLogConcaveIndepSeq_bot⟩,
    ⟨Fin 7 ⊕ Fin 3, inferInstance, brokenLogConcaveGraph, 2, inferInstance,
      isUnimodalIndepSeq_brokenLogConcaveGraph, brokenLogConcaveGraph_isLogConcaveBrokenAt_two,
      not_isLogConcaveIndepSeq_brokenLogConcaveGraph⟩⟩

end Witnesses

end PaperLib.SimpleGraph
