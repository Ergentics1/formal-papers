module

public import PaperLib.Combinatorics.ErdosHajnal.Basic

/-!
# Independent-Set Counts and the Kleitman–Winston Container Bound

Reusable Layer-3 combinatorics defining the independent-set count $i_k(G)$ on canonical Mathlib
`SimpleGraph` carriers and proving the Kleitman–Winston container upper bound for graphs whose
large induced subgraphs always contain a high-degree vertex.

## Main declarations

- `SimpleGraph.nIndepSetCount`, `SimpleGraph.indepSetCount_def`,
  `SimpleGraph.indepSetCount_eq_card_indepSetFinset`, `SimpleGraph.indepSetCount_zero`,
  `SimpleGraph.indepSetCount_le_choose`, `SimpleGraph.Iso.indepSetCount_eq`.
- `SimpleGraph.kleitman_winston_container_bound`: Kleitman–Winston container bound
  $i_k(G) \le \sum_{j = 0}^{\min(r, k)} \binom{n}{j} \binom{m}{k - j}$ for
  $r = \lfloor \delta^{-1} \ln(n / m) \rfloor + 1$.
- `SimpleGraph.kleitman_winston_of_not_isEpsSparse`: direct formulation from absence of
  $\delta$-sparse induced subgraphs on at least $m$ vertices.
- Nontrivial witnesses: `SimpleGraph.indepSetCount_top_fin_two`,
  `SimpleGraph.indepSetCount_bot_fin_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Independent-Set Counts -/

section IndepSetCount

variable {V W : Type*}

/-- The number $i_k(G)$ of independent sets of cardinality `k` in a simple graph `G`. -/
noncomputable def nIndepSetCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {I : Finset V // G.IsNIndepSet k I}

lemma indepSetCount_def (G : SimpleGraph V) (k : ℕ) :
    G.nIndepSetCount k = Nat.card {I : Finset V // G.IsNIndepSet k I} := rfl

/-- On a finite decidable graph, `nIndepSetCount` agrees with the cardinality of
`SimpleGraph.indepSetFinset`. -/
lemma indepSetCount_eq_card_indepSetFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : G.nIndepSetCount k = (G.indepSetFinset k).card := by
  rw [indepSetCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

@[simp, grind =]
lemma indepSetCount_zero (G : SimpleGraph V) : G.nIndepSetCount 0 = 1 := by
  rw [indepSetCount_def]
  have : Unique {I : Finset V // G.IsNIndepSet 0 I} :=
    ⟨⟨⟨∅, ⟨by simp, by simp⟩⟩⟩, fun ⟨I, hI⟩ ↦ Subtype.ext (Finset.card_eq_zero.mp hI.card_eq)⟩
  exact Nat.card_unique

lemma indepSetCount_le_choose [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.nIndepSetCount k ≤ (Fintype.card V).choose k := by
  classical
  rw [indepSetCount_eq_card_indepSetFinset]
  calc (G.indepSetFinset k).card
      ≤ ((Finset.univ : Finset V).powersetCard k).card := Finset.card_le_card fun I hI ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, (mem_indepSetFinset_iff.mp hI).card_eq⟩
    _ = (Fintype.card V).choose k := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- Graph isomorphisms preserve independent-set counts. -/
lemma Iso.indepSetCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.nIndepSetCount k = H.nIndepSetCount k := by
  classical
  rw [indepSetCount_def, indepSetCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ ⟨I.map e.toEquiv.toEmbedding,
        ⟨fun a ha b hb hab hadj ↦ ?_, by simpa using hI.card_eq⟩⟩
      invFun := fun ⟨I, hI⟩ ↦ ⟨I.map e.symm.toEquiv.toEmbedding,
        ⟨fun a ha b hb hab hadj ↦ ?_, by simpa using hI.card_eq⟩⟩
      left_inv := fun ⟨I, _⟩ ↦ by
        apply Subtype.ext; ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
          fun hx ↦ ⟨e.toEquiv x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      right_inv := fun ⟨I, _⟩ ↦ by
        apply Subtype.ext; ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
          fun hx ↦ ⟨e.symm.toEquiv x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩ }
  · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact hI.isIndepSet ha' hb' (fun h ↦ hab (congrArg e h)) (e.map_rel_iff.mp hadj)
  · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact hI.isIndepSet ha' hb' (fun h ↦ hab (congrArg e.symm h)) (e.symm.map_rel_iff.mp hadj)

end IndepSetCount

/-! ### 2. Kleitman–Winston Container Bound -/

section ContainerBound

variable {V : Type*}

private noncomputable def neighborInKW (G : SimpleGraph V) (u : V) (B : Finset V) : Finset V := by
  classical
  exact B.filter (fun w ↦ G.Adj u w)

private lemma mem_neighborInKW {G : SimpleGraph V} {u w : V} {B : Finset V} :
    w ∈ neighborInKW G u B ↔ w ∈ B ∧ G.Adj u w := by
  classical
  simp [neighborInKW]

private lemma induce_neighborSet_ncard_eq_kw (G : SimpleGraph V) (S : Finset V)
    (v : (S : Set V)) :
    ((G.induce (S : Set V)).neighborSet v).ncard = (neighborInKW G v.1 S).card := by
  classical
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
  congr 1; ext w
  simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, Finset.mem_coe,
    exists_and_right, exists_eq_right, exists_prop, mem_neighborInKW]

private noncomputable def indepSetsIn (G : SimpleGraph V) (T : Finset V) (k : ℕ) :
    Finset (Finset V) := by
  classical
  exact (T.powersetCard k).filter (fun I ↦ G.IsIndepSet (I : Set V))

private lemma card_indepSetsIn_univ [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (indepSetsIn G Finset.univ k).card = G.nIndepSetCount k := by
  classical
  rw [indepSetCount_eq_card_indepSetFinset]
  congr 1; ext I
  simp [indepSetsIn, mem_indepSetFinset_iff, isNIndepSet_iff, and_comm]

private lemma kw_pascal_sum (n m r k : ℕ) :
    (∑ j ∈ Finset.range (min r k + 1), n.choose j * m.choose (k - j)) +
      (∑ j ∈ Finset.range (min (r + 1) (k + 1) + 1), n.choose j * m.choose (k + 1 - j)) =
      ∑ j ∈ Finset.range (min (r + 1) (k + 1) + 1), (n + 1).choose j * m.choose (k + 1 - j) := by
  have hmin : min (r + 1) (k + 1) = min r k + 1 := Nat.succ_min_succ r k
  rw [hmin]
  have hL : ∑ j ∈ Finset.range (min r k + 1 + 1), n.choose j * m.choose (k + 1 - j) =
      n.choose 0 * m.choose (k + 1) +
        ∑ j ∈ Finset.range (min r k + 1), n.choose (j + 1) * m.choose (k - j) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
  have hR : ∑ j ∈ Finset.range (min r k + 1 + 1), (n + 1).choose j * m.choose (k + 1 - j) =
      (n + 1).choose 0 * m.choose (k + 1) +
        ∑ j ∈ Finset.range (min r k + 1), (n + 1).choose (j + 1) * m.choose (k - j) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
  rw [hL, hR]
  have hsum : (∑ j ∈ Finset.range (min r k + 1), n.choose j * m.choose (k - j)) +
      (∑ j ∈ Finset.range (min r k + 1), n.choose (j + 1) * m.choose (k - j)) =
      ∑ j ∈ Finset.range (min r k + 1), (n + 1).choose (j + 1) * m.choose (k - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, Nat.choose_succ_succ]
  simp only [Nat.choose_zero_right]
  linarith

private lemma card_indepSetsIn_le (G : SimpleGraph V) {δ : ℝ} (hδ1 : δ ≤ 1) (m : ℕ) :
    ∀ (N : ℕ) (T : Finset V) (r k : ℕ), T.card = N →
      (∀ U ⊆ T, m ≤ U.card → ∃ w : (U : Set V),
        δ * (U.card : ℝ) ≤ (((G.induce (U : Set V)).neighborSet w).ncard : ℝ)) →
      (1 - δ) ^ r * (T.card : ℝ) ≤ (m : ℝ) →
      (indepSetsIn G T k).card ≤
        ∑ j ∈ Finset.range (min r k + 1), T.card.choose j * m.choose (k - j) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro T r k hN hdeg hdecay
    by_cases hTm : T.card ≤ m
    · have h1 : (indepSetsIn G T k).card ≤ T.card.choose k :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_powersetCard])
      have h2 : T.card.choose k ≤ T.card.choose 0 * m.choose (k - 0) := by
        simpa using Nat.choose_le_choose k hTm
      have h3 : T.card.choose 0 * m.choose (k - 0) ≤
          ∑ j ∈ Finset.range (min r k + 1), T.card.choose j * m.choose (k - j) :=
        Finset.single_le_sum (f := fun j ↦ T.card.choose j * m.choose (k - j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _))
      exact h1.trans (h2.trans h3)
    · push Not at hTm
      rcases r with _ | r'
      · exfalso
        simp only [pow_zero, one_mul] at hdecay
        have : (m : ℝ) < (T.card : ℝ) := by exact_mod_cast hTm
        linarith
      · rcases k with _ | k'
        · have h1 : (indepSetsIn G T 0).card ≤ 1 :=
            (Finset.card_filter_le _ _).trans (by simp)
          simpa using h1
        · obtain ⟨w, hw_deg⟩ := hdeg T Finset.Subset.rfl hTm.le
          let T' := T.erase w.1
          let N_w := neighborInKW G w.1 T
          have hw_not_Nw : w.1 ∉ N_w := fun h ↦ G.loopless.irrefl w.1 (mem_neighborInKW.mp h).2
          have hins_sub : insert w.1 N_w ⊆ T :=
            Finset.insert_subset w.2 fun _ h ↦ (mem_neighborInKW.mp h).1
          let U := T \ insert w.1 N_w
          have hUT' : U ⊆ T' := fun x hx ↦ by
            simp only [U, Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
            exact Finset.mem_erase.mpr ⟨hx.2.1, hx.1⟩
          have hT'T : T' ⊆ T := Finset.erase_subset w.1 T
          have hT'c : T'.card + 1 = T.card := by
            rw [Finset.card_erase_of_mem w.2]; omega
          have hUc_nat : U.card + (1 + N_w.card) = T.card := by
            have h := Finset.card_sdiff_add_card_eq_card hins_sub
            rw [Finset.card_insert_of_notMem hw_not_Nw, add_comm N_w.card 1] at h
            exact h
          have hNw_ge : δ * (T.card : ℝ) ≤ (N_w.card : ℝ) := by
            rwa [induce_neighborSet_ncard_eq_kw] at hw_deg
          have hU_r : (U.card : ℝ) ≤ (1 - δ) * (T.card : ℝ) := by
            have : (U.card : ℝ) + (1 + (N_w.card : ℝ)) = (T.card : ℝ) := by exact_mod_cast hUc_nat
            linarith
          have hU_decay : (1 - δ) ^ r' * (U.card : ℝ) ≤ (m : ℝ) := by
            calc (1 - δ) ^ r' * (U.card : ℝ)
                ≤ (1 - δ) ^ r' * ((1 - δ) * (T.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hU_r (pow_nonneg (by linarith) r')
              _ = (1 - δ) ^ (r' + 1) * (T.card : ℝ) := by rw [pow_succ]; ring
              _ ≤ (m : ℝ) := hdecay
          have hT'_decay : (1 - δ) ^ (r' + 1) * (T'.card : ℝ) ≤ (m : ℝ) :=
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hT'T))
              (pow_nonneg (by linarith) (r' + 1))).trans hdecay
          have hihU := ih U.card (by have := Finset.card_le_card hUT'; omega) U r' k' rfl
            (fun S hSU ↦ hdeg S (hSU.trans (hUT'.trans hT'T))) hU_decay
          have hihT' := ih T'.card (by omega) T' (r' + 1) (k' + 1) rfl
            (fun S hST' ↦ hdeg S (hST'.trans hT'T)) hT'_decay
          let A := (indepSetsIn G T (k' + 1)).filter (fun I ↦ w.1 ∈ I)
          let B := (indepSetsIn G T (k' + 1)).filter (fun I ↦ w.1 ∉ I)
          have hAB : A.card + B.card = (indepSetsIn G T (k' + 1)).card :=
            Finset.card_filter_add_card_filter_not (fun I ↦ w.1 ∈ I)
          have hB_le : B.card ≤ (indepSetsIn G T' (k' + 1)).card :=
            Finset.card_le_card fun I hI ↦ by
              simp only [B, indepSetsIn, Finset.mem_filter, Finset.mem_powersetCard] at hI ⊢
              exact ⟨⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hI.2 (h ▸ hx), hI.1.1.1 hx⟩,
                hI.1.1.2⟩, hI.1.2⟩
          have hA_le : A.card ≤ (indepSetsIn G U k').card := by
            refine Finset.card_le_card_of_injOn (fun I ↦ I.erase w.1) (fun I hI ↦ ?_)
              (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
            · simp only [Finset.mem_coe, A, indepSetsIn, Finset.mem_filter,
                Finset.mem_powersetCard] at hI ⊢
              obtain ⟨⟨⟨hIT, hIc⟩, hIind⟩, hwI⟩ := hI
              refine ⟨⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hwI, hIc]; omega⟩,
                hIind.mono (fun x hx ↦ Finset.erase_subset w.1 I hx)⟩
              obtain ⟨hxw, hxI⟩ := Finset.mem_erase.mp hx
              simp only [U, N_w, Finset.mem_sdiff, Finset.mem_insert, mem_neighborInKW, not_or]
              exact ⟨hIT hxI, hxw, fun h ↦ hIind hwI hxI hxw.symm h.2⟩
            · dsimp only at heq
              simp only [Finset.mem_coe, A, Finset.mem_filter] at hI₁ hI₂
              rw [← Finset.insert_erase hI₁.2, heq, Finset.insert_erase hI₂.2]
          have hA_bound : A.card ≤
              ∑ j ∈ Finset.range (min r' k' + 1), T'.card.choose j * m.choose (k' - j) :=
            hA_le.trans (hihU.trans (Finset.sum_le_sum fun j _ ↦
              Nat.mul_le_mul_right _ (Nat.choose_le_choose j (Finset.card_le_card hUT'))))
          calc (indepSetsIn G T (k' + 1)).card
              = A.card + B.card := hAB.symm
            _ ≤ (∑ j ∈ Finset.range (min r' k' + 1), T'.card.choose j * m.choose (k' - j)) +
                  (∑ j ∈ Finset.range (min (r' + 1) (k' + 1) + 1),
                    T'.card.choose j * m.choose (k' + 1 - j)) :=
                Nat.add_le_add hA_bound (hB_le.trans hihT')
            _ = ∑ j ∈ Finset.range (min (r' + 1) (k' + 1) + 1),
                  T.card.choose j * m.choose (k' + 1 - j) := by
                rw [kw_pascal_sum, hT'c]

/-- **Kleitman–Winston Container Bound.** If every induced subgraph `G[U]` on at least `m` vertices
has a vertex of internal degree at least $\delta |U|$ (where $0 < \delta \le 1$ and
$1 \le m \le |V(G)|$), then for $r = \lfloor \delta^{-1}\ln(|V(G)| / m) \rfloor + 1$ and every
$k \in \mathbb{N}$,
$$i_k(G) \le \sum_{j = 0}^{\min(r, k)} \binom{|V(G)|}{j}\binom{m}{k - j}.$$ -/
theorem kleitman_winston_container_bound [Fintype V] (G : SimpleGraph V)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card V)
    (hdeg : ∀ U : Finset V, m ≤ U.card →
      ∃ w : (U : Set V), δ * (U.card : ℝ) ≤ (((G.induce (U : Set V)).neighborSet w).ncard : ℝ))
    (k : ℕ) :
    G.nIndepSetCount k ≤
      ∑ j ∈ Finset.range
          (min (Nat.floor (δ⁻¹ * Real.log ((Fintype.card V : ℝ) / m)) + 1) k + 1),
        (Fintype.card V).choose j * m.choose (k - j) := by
  let n := Fintype.card V
  let r := Nat.floor (δ⁻¹ * Real.log ((n : ℝ) / m)) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_gt : δ⁻¹ * Real.log ((n : ℝ) / m) < (r : ℝ) := by
    dsimp [r]; push_cast; exact Nat.lt_floor_add_one _
  have hδr : Real.log ((n : ℝ) / m) < δ * (r : ℝ) := by
    have h := mul_lt_mul_of_pos_left hr_gt hδ0
    rwa [← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul] at h
  have hdecay : (1 - δ) ^ r * ((Finset.univ : Finset V).card : ℝ) ≤ (m : ℝ) := by
    rw [Finset.card_univ]
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have h2 : (1 - δ) ^ r ≤ Real.exp (-(δ * (r : ℝ))) := by
      calc (1 - δ) ^ r
          ≤ (Real.exp (-δ)) ^ r := pow_le_pow_left₀ (by linarith) h1 r
        _ = Real.exp (-(δ * (r : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (-(δ * (r : ℝ))) ≤ (m : ℝ) / (n : ℝ) := by
      calc Real.exp (-(δ * (r : ℝ)))
          ≤ Real.exp (-Real.log ((n : ℝ) / m)) := Real.exp_le_exp.mpr (by linarith)
        _ = (m : ℝ) / (n : ℝ) := by
            rw [Real.exp_neg, Real.exp_log (div_pos hn_pos hm_pos), inv_div]
    calc (1 - δ) ^ r * (n : ℝ)
        ≤ ((m : ℝ) / (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (h2.trans h3) hn_pos.le
      _ = (m : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
  rw [← card_indepSetsIn_univ]
  simpa only [Finset.card_univ] using
    card_indepSetsIn_le G hδ1 m n Finset.univ r k (by simp [n]) (fun U _ ↦ hdeg U) hdecay

/-- Kleitman–Winston container bound formulated directly from absence of $\delta$-sparse induced
subgraphs on at least `m` vertices. -/
theorem kleitman_winston_of_not_isEpsSparse [Fintype V] (G : SimpleGraph V)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card V)
    (hsp : ∀ U : Finset V, m ≤ U.card → ¬ (G.induce (U : Set V)).IsEpsSparse δ) (k : ℕ) :
    G.nIndepSetCount k ≤
      ∑ j ∈ Finset.range
          (min (Nat.floor (δ⁻¹ * Real.log ((Fintype.card V : ℝ) / m)) + 1) k + 1),
        (Fintype.card V).choose j * m.choose (k - j) :=
  kleitman_winston_container_bound G hδ0 hδ1 hm1 hmn (fun U hU ↦ by
    have h := hsp U hU
    rw [isEpsSparse_def] at h; push Not at h
    obtain ⟨w, hw⟩ := h
    rw [show (Nat.card (U : Set V) : ℝ) = (U.card : ℝ) by simp] at hw
    exact ⟨w, hw.le⟩) k

end ContainerBound

/-! ### 3. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial witness for `SimpleGraph.nIndepSetCount`: $K_2$ has no independent sets of size 2. -/
theorem indepSetCount_top_fin_two : (⊤ : SimpleGraph (Fin 2)).nIndepSetCount 2 = 0 := by
  rw [indepSetCount_eq_card_indepSetFinset]; decide

/-- Nontrivial witness for `SimpleGraph.nIndepSetCount`: $\overline{K_2}$ has 1 independent set of
size 2. -/
theorem indepSetCount_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).nIndepSetCount 2 = 1 := by
  rw [indepSetCount_eq_card_indepSetFinset]; decide

end Witnesses

end SimpleGraph
