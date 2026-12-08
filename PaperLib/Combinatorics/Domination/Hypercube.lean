module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Domination Numbers of Hypercube Graphs

Prism decompositions, sphere-packing and double-counting lower bounds, and exact domination
numbers for the Harary–Livingston ($d = 2^r - 1$) and van Wee ($d = 2^r$) families of binary
hypercube graphs `SimpleGraph.hypercubeGraph`, proved under standard Lean axioms.

## Main declarations

- **Hypercube prism isomorphisms and box-product lifting**:
  `SimpleGraph.hypercubeGraphOneIsoTopFinTwo`,
  `SimpleGraph.hypercubeGraphSuccIsoBoxProdTopFinTwo`,
  `SimpleGraph.isDominatingSet_boxProd_prod_univ`,
  `SimpleGraph.dominationNumber_boxProd_le_mul_card`,
  `SimpleGraph.dominationNumber_hypercubeGraph_succ_le`.
- **Closed-neighborhood volume and Harary–Livingston theorem ($Q_{2^r - 1}$)**:
  `SimpleGraph.card_closedNeighborFinset_hypercubeGraph`,
  `SimpleGraph.two_pow_le_succ_mul_card_of_isDominatingSet_hypercubeGraph`,
  `SimpleGraph.two_pow_le_succ_mul_dominationNumber_hypercubeGraph`,
  `SimpleGraph.dominationNumber_hypercubeGraph_pow_two_sub_one`.
- **van Wee's even-dimension lower bound and exact formula ($Q_{2^r}$)**:
  `SimpleGraph.even_card_inter_closedNeighborFinset_hypercubeGraph`,
  `SimpleGraph.two_pow_le_mul_card_of_isDominatingSet_hypercubeGraph_of_even`,
  `SimpleGraph.two_pow_le_mul_dominationNumber_hypercubeGraph_of_even`,
  `SimpleGraph.dominationNumber_hypercubeGraph_pow_two`.
- **Base-case and hypothesis-sharpness witnesses**:
  `SimpleGraph.dominationNumber_hypercubeGraph_zero`,
  `SimpleGraph.dominationNumber_hypercubeGraph_one`,
  `SimpleGraph.dominationNumber_hypercubeGraph_two`,
  `SimpleGraph.dominationNumber_hypercubeGraph_three`,
  `SimpleGraph.dominationNumber_hypercubeGraph_four`,
  `SimpleGraph.not_two_pow_le_mul_dominationNumber_hypercubeGraph_three`,
  `SimpleGraph.not_two_pow_le_mul_dominationNumber_hypercubeGraph_zero`.
-/

public section

namespace SimpleGraph

/-! ### 1. Hypercube Prism Isomorphisms and Box-Product Domination Lifting -/

section Prism

/-- Canonical graph isomorphism $Q_1 \simeq_g K_2$ between the $1$-dimensional hypercube
`SimpleGraph.hypercubeGraph 1` and the complete graph `⊤ : SimpleGraph (Fin 2)`. -/
@[expose]
def hypercubeGraphOneIsoTopFinTwo : hypercubeGraph 1 ≃g (⊤ : SimpleGraph (Fin 2)) :=
  (uniformHammingGraphTwoIsoHypercubeGraph 1).symm.trans
    (hammingGraphUniqueIsoTop (Fin 1) (Fin 2))

theorem hypercubeGraphOneIsoTopFinTwo_def :
    hypercubeGraphOneIsoTopFinTwo =
      (uniformHammingGraphTwoIsoHypercubeGraph 1).symm.trans
        (hammingGraphUniqueIsoTop (Fin 1) (Fin 2)) := rfl

@[simp, grind =]
theorem hypercubeGraphOneIsoTopFinTwo_apply (x : Fin 1 → Bool) :
    hypercubeGraphOneIsoTopFinTwo x = finTwoEquiv.symm (x 0) := rfl

@[simp, grind =]
theorem hypercubeGraphOneIsoTopFinTwo_symm_apply (a : Fin 2) :
    hypercubeGraphOneIsoTopFinTwo.symm a = Function.const (Fin 1) (finTwoEquiv a) := rfl

/-- Prism isomorphism $Q_{d + 1} \simeq_g Q_d \mathbin{\square} K_2$ identifying the
$(d + 1)$-dimensional hypercube with the Cartesian box product of `SimpleGraph.hypercubeGraph d`
and `⊤ : SimpleGraph (Fin 2)`. -/
@[expose]
def hypercubeGraphSuccIsoBoxProdTopFinTwo (d : ℕ) :
    hypercubeGraph (d + 1) ≃g hypercubeGraph d □ (⊤ : SimpleGraph (Fin 2)) :=
  (hypercubeGraphAddIsoBoxProd d 1).trans
    { toEquiv := (Equiv.refl (Fin d → Bool)).prodCongr hypercubeGraphOneIsoTopFinTwo.toEquiv
      map_rel_iff' := by
        rintro ⟨a, b⟩ ⟨c, e⟩
        change (hypercubeGraph d □ ⊤).Adj (a, hypercubeGraphOneIsoTopFinTwo b)
            (c, hypercubeGraphOneIsoTopFinTwo e) ↔
          (hypercubeGraph d □ hypercubeGraph 1).Adj (a, b) (c, e)
        rw [boxProd_adj, boxProd_adj, hypercubeGraphOneIsoTopFinTwo.map_adj_iff,
          hypercubeGraphOneIsoTopFinTwo.injective.eq_iff] }

@[simp, grind =]
theorem hypercubeGraphSuccIsoBoxProdTopFinTwo_apply (d : ℕ) (x : Fin (d + 1) → Bool) :
    hypercubeGraphSuccIsoBoxProdTopFinTwo d x =
      (fun i ↦ x (Fin.castAdd 1 i), finTwoEquiv.symm (x (Fin.natAdd d 0))) := rfl

@[simp, grind =]
theorem hypercubeGraphSuccIsoBoxProdTopFinTwo_symm_apply (d : ℕ)
    (p : (Fin d → Bool) × Fin 2) :
    (hypercubeGraphSuccIsoBoxProdTopFinTwo d).symm p =
      Sum.elim p.1 (Function.const (Fin 1) (finTwoEquiv p.2)) ∘ finSumFinEquiv.symm := rfl

/-- If `S` dominates `G`, then `S ×ˢ Set.univ` dominates the Cartesian box product `G □ H` for
every graph `H`. -/
theorem isDominatingSet_boxProd_prod_univ {V W : Type*} {G : SimpleGraph V} (H : SimpleGraph W)
    {S : Set V} (hS : G.IsDominatingSet S) :
    (G □ H).IsDominatingSet (S ×ˢ Set.univ) := by
  rw [isDominatingSet_iff] at hS ⊢
  rintro ⟨u, w⟩
  rcases hS u with hu | ⟨v, hv, hadj⟩
  · exact Or.inl ⟨hu, Set.mem_univ w⟩
  · exact Or.inr ⟨(v, w), ⟨hv, Set.mem_univ w⟩, boxProd_adj_left.mpr hadj⟩

/-- The domination number of a Cartesian box product `G □ H` is at most
`G.dominationNumber * Fintype.card W`. -/
theorem dominationNumber_boxProd_le_mul_card {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).dominationNumber ≤ G.dominationNumber * Fintype.card W := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hdom : (G □ H).IsDominatingSet
      ((D ×ˢ (Finset.univ : Finset W) : Finset (V × W)) : Set (V × W)) := by
    rw [Finset.coe_product, Finset.coe_univ]
    exact isDominatingSet_boxProd_prod_univ H hD
  calc (G □ H).dominationNumber
      ≤ (D ×ˢ (Finset.univ : Finset W)).card :=
        (G □ H).dominationNumber_le_of_isDominatingSet hdom
    _ = G.dominationNumber * Fintype.card W := by
        rw [Finset.card_product, hcard, Finset.card_univ]

/-- Doubling upper bound $\gamma(Q_{d + 1}) \le 2\,\gamma(Q_d)$ obtained by lifting a minimum
dominating set of $Q_d$ across the prism isomorphism
`SimpleGraph.hypercubeGraphSuccIsoBoxProdTopFinTwo`. -/
theorem dominationNumber_hypercubeGraph_succ_le (d : ℕ) :
    (hypercubeGraph (d + 1)).dominationNumber ≤ 2 * (hypercubeGraph d).dominationNumber := by
  rw [(hypercubeGraphSuccIsoBoxProdTopFinTwo d).dominationNumber_eq]
  calc (hypercubeGraph d □ (⊤ : SimpleGraph (Fin 2))).dominationNumber
      ≤ (hypercubeGraph d).dominationNumber * Fintype.card (Fin 2) :=
        dominationNumber_boxProd_le_mul_card (hypercubeGraph d) (⊤ : SimpleGraph (Fin 2))
    _ = 2 * (hypercubeGraph d).dominationNumber := by rw [Fintype.card_fin, mul_comm]

end Prism

/-! ### 2. Closed Neighborhoods and Harary–Livingston Formula for $Q_{2^r - 1}$ -/

section HararyLivingston

/-- Every closed neighborhood in the $m$-dimensional hypercube $Q_m$ has cardinality `m + 1`. -/
@[simp]
theorem card_closedNeighborFinset_hypercubeGraph {m : ℕ} (x : Fin m → Bool) :
    ((hypercubeGraph m).closedNeighborFinset x).card = m + 1 := by
  rw [closedNeighborFinset_def, Finset.card_insert_of_notMem (by simp),
    card_neighborFinset_eq_degree, degree_hypercubeGraph]

/-- Sphere-packing cardinality bound for any dominating finset `D` of
`SimpleGraph.hypercubeGraph m`: `2 ^ m ≤ (m + 1) * D.card`. -/
theorem two_pow_le_succ_mul_card_of_isDominatingSet_hypercubeGraph {m : ℕ}
    {D : Finset (Fin m → Bool)}
    (hD : (hypercubeGraph m).IsDominatingSet (D : Set (Fin m → Bool))) :
    2 ^ m ≤ (m + 1) * D.card := by
  have huniv :=
    ((hypercubeGraph m).isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ D).mp hD
  calc 2 ^ m
      = (Finset.univ : Finset (Fin m → Bool)).card := by simp [Fintype.card_pi]
    _ = ((hypercubeGraph m).finsetClosedNeighborFinset D).card := by rw [huniv]
    _ = (D.biUnion (hypercubeGraph m).closedNeighborFinset).card := by
        rw [finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    _ ≤ ∑ x ∈ D, ((hypercubeGraph m).closedNeighborFinset x).card := Finset.card_biUnion_le
    _ = (m + 1) * D.card := by simp [Nat.mul_comm]

/-- Sphere-packing lower bound $2^m \le (m + 1)\,\gamma(Q_m)$ on the domination number of
$Q_m$. -/
theorem two_pow_le_succ_mul_dominationNumber_hypercubeGraph (m : ℕ) :
    2 ^ m ≤ (m + 1) * (hypercubeGraph m).dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := (hypercubeGraph m).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  exact two_pow_le_succ_mul_card_of_isDominatingSet_hypercubeGraph hD

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (show n + 2 < 2 from hn) (by omega)

private def boolEquivZModTwo : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by rcases zmod_two_eq_zero_or_one z with rfl | rfl <;> rfl

private lemma boolEquivZModTwo_not (b : Bool) :
    boolEquivZModTwo (!b) = boolEquivZModTwo b + 1 := by
  cases b <;> decide

private def cubeWordEquivZModTwo (m : ℕ) : (Fin m → Bool) ≃ (Fin m → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ boolEquivZModTwo

private lemma cubeWordEquivZModTwo_update_not {m : ℕ} (y : Fin m → Bool) (i : Fin m) :
    cubeWordEquivZModTwo m (Function.update y i (!y i)) =
      cubeWordEquivZModTwo m y + Pi.single i 1 := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp [cubeWordEquivZModTwo, boolEquivZModTwo_not]
  · simp [cubeWordEquivZModTwo, hki]

private def hammingCol (r : ℕ) (i : Fin (2 ^ r - 1)) (j : Fin r) : ZMod 2 :=
  if Nat.testBit (i.1 + 1) j.1 then 1 else 0

private def hammingSyndrome (r : ℕ) : (Fin (2 ^ r - 1) → ZMod 2) →+ (Fin r → ZMod 2) where
  toFun v j := ∑ i : Fin (2 ^ r - 1), v i * hammingCol r i j
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp [add_mul, Finset.sum_add_distrib]

private lemma hammingSyndrome_single (r : ℕ) (i : Fin (2 ^ r - 1)) (c : ZMod 2) :
    hammingSyndrome r (Pi.single i c) = fun j ↦ c * hammingCol r i j := by
  ext j
  simp only [hammingSyndrome, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro i' hi'
    simp [hi']

private lemma hammingCol_pow_two_sub_one {r : ℕ} (j : Fin r) :
    hammingCol r ⟨2 ^ j.1 - 1, by
      have hlt : 2 ^ j.1 < 2 ^ r := Nat.pow_lt_pow_right (by decide) j.2
      have hpos : 1 ≤ 2 ^ j.1 := Nat.one_le_pow j.1 2 (by decide)
      omega⟩ = Pi.single j 1 := by
  have hpos : 1 ≤ 2 ^ j.1 := Nat.one_le_pow j.1 2 (by decide)
  ext k
  simp only [hammingCol, Nat.sub_add_cancel hpos, Nat.testBit_two_pow]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
    simp [hval, Ne.symm hjk]

private lemma hammingSyndrome_surjective (r : ℕ) : Function.Surjective (hammingSyndrome r) := by
  intro s
  let idx : Fin r → Fin (2 ^ r - 1) := fun j ↦
    ⟨2 ^ j.1 - 1, by
      have hlt : 2 ^ j.1 < 2 ^ r := Nat.pow_lt_pow_right (by decide) j.2
      have hpos : 1 ≤ 2 ^ j.1 := Nat.one_le_pow j.1 2 (by decide)
      omega⟩
  refine ⟨∑ j : Fin r, Pi.single (idx j) (s j), ?_⟩
  rw [map_sum]
  have hterm : ∀ j : Fin r, hammingSyndrome r (Pi.single (idx j) (s j)) = Pi.single j (s j) := by
    intro j
    rw [hammingSyndrome_single, hammingCol_pow_two_sub_one j]
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  simp_rw [hterm]
  exact Finset.univ_sum_single s

private lemma card_ker_hammingSyndrome (r : ℕ) :
    Fintype.card (hammingSyndrome r).ker = 2 ^ (2 ^ r - r - 1) := by
  have hquot : Nat.card ((Fin (2 ^ r - 1) → ZMod 2) ⧸ (hammingSyndrome r).ker) = 2 ^ r := by
    rw [Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective (hammingSyndrome r)
        (hammingSyndrome_surjective r)).toEquiv]
    simp [Nat.card_eq_fintype_card]
  have hlagr := (hammingSyndrome r).ker.card_mul_index
  rw [AddSubgroup.index_eq_card, hquot] at hlagr
  have hdom : Nat.card (Fin (2 ^ r - 1) → ZMod 2) = 2 ^ (2 ^ r - r - 1) * 2 ^ r := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← pow_add]
    congr 1
    have hlt := r.lt_two_pow_self
    omega
  rw [hdom] at hlagr
  rw [← Nat.card_eq_fintype_card]
  exact Nat.mul_right_cancel (by positivity) hlagr

private def bitsToNat : ∀ {r : ℕ}, (Fin r → ZMod 2) → ℕ
  | 0, _ => 0
  | _ + 1, s => (if s 0 = 1 then 1 else 0) + 2 * bitsToNat (fun j ↦ s j.succ)

private lemma bitsToNat_lt_two_pow : ∀ {r : ℕ} (s : Fin r → ZMod 2), bitsToNat s < 2 ^ r
  | 0, _ => by simp [bitsToNat]
  | r + 1, s => by
    have ih := bitsToNat_lt_two_pow (fun j : Fin r ↦ s j.succ)
    have hb : (if s 0 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    simp only [bitsToNat]; omega

private lemma bitsToNat_eq_zero_iff : ∀ {r : ℕ} (s : Fin r → ZMod 2), bitsToNat s = 0 ↔ s = 0
  | 0, s => by
    simp [bitsToNat, Subsingleton.elim s 0]
  | r + 1, s => by
    simp only [bitsToNat]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : (if s 0 = 1 then 1 else 0) = 0 := by omega
      have htail_nat : bitsToNat (fun j : Fin r ↦ s j.succ) = 0 := by omega
      have hs0 : s 0 = 0 := by
        rcases zmod_two_eq_zero_or_one (s 0) with hzero | hone
        · exact hzero
        · simp [hone] at h0
      have htail : (fun j : Fin r ↦ s j.succ) = 0 := (bitsToNat_eq_zero_iff _).mp htail_nat
      ext j
      refine Fin.cases hs0 (fun j' ↦ ?_) j
      exact congrFun htail j'
    · subst h
      have hz : (fun j : Fin r ↦ (0 : Fin (r + 1) → ZMod 2) j.succ) = 0 := rfl
      rw [hz, (bitsToNat_eq_zero_iff (0 : Fin r → ZMod 2)).mpr rfl]
      simp

private lemma testBit_bitsToNat :
    ∀ {r : ℕ} (s : Fin r → ZMod 2) (j : Fin r),
      Nat.testBit (bitsToNat s) j.1 = decide (s j = 1)
  | 0, _, j => Fin.elim0 j
  | r + 1, s, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [bitsToNat, Fin.val_zero, Nat.testBit_zero]
      by_cases hs0 : s 0 = 1 <;> simp [hs0, Nat.add_mul_mod_self_left]
    · simp only [bitsToNat, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if s 0 = 1 then 1 else 0) + 2 * bitsToNat (fun k : Fin r ↦ s k.succ)) / 2 =
          bitsToNat (fun k : Fin r ↦ s k.succ) := by
        split_ifs <;> omega
      rw [hdiv]
      exact testBit_bitsToNat (fun k : Fin r ↦ s k.succ) j'

private lemma exists_hammingCol_eq {r : ℕ} {s : Fin r → ZMod 2} (hs : s ≠ 0) :
    ∃ i : Fin (2 ^ r - 1), hammingCol r i = s := by
  have hne : bitsToNat s ≠ 0 := mt (bitsToNat_eq_zero_iff s).mp hs
  have hlt : bitsToNat s < 2 ^ r := bitsToNat_lt_two_pow s
  refine ⟨⟨bitsToNat s - 1, by omega⟩, ?_⟩
  ext j
  have hadd : bitsToNat s - 1 + 1 = bitsToNat s := by omega
  simp only [hammingCol, hadd, testBit_bitsToNat, decide_eq_true_eq]
  rcases zmod_two_eq_zero_or_one (s j) with h | h <;> simp [h]

private lemma zmod_two_pi_add_self {n : ℕ} (s : Fin n → ZMod 2) : s + s = 0 := by
  ext j
  change s j + s j = 0
  rcases zmod_two_eq_zero_or_one (s j) with h | h <;> rw [h] <;> rfl

private lemma exists_isDominatingSet_hypercubeGraph_pow_two_sub_one (r : ℕ) :
    ∃ D : Finset (Fin (2 ^ r - 1) → Bool),
      (hypercubeGraph (2 ^ r - 1)).IsDominatingSet (D : Set (Fin (2 ^ r - 1) → Bool)) ∧
        D.card = 2 ^ (2 ^ r - r - 1) := by
  classical
  let m := 2 ^ r - 1
  let D : Finset (Fin m → Bool) :=
    Finset.univ.filter fun x ↦ cubeWordEquivZModTwo m x ∈ (hammingSyndrome r).ker
  refine ⟨D, ?_, ?_⟩
  · rw [isDominatingSet_iff]
    intro y
    refine or_iff_not_imp_left.mpr fun hy ↦ ?_
    have hnotmem : cubeWordEquivZModTwo m y ∉ (hammingSyndrome r).ker := by
      simpa [D] using hy
    rw [AddMonoidHom.mem_ker] at hnotmem
    obtain ⟨i, hi⟩ := exists_hammingCol_eq hnotmem
    refine ⟨Function.update y i (!y i), ?_,
      hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩⟩
    have hker :
        cubeWordEquivZModTwo m (Function.update y i (!y i)) ∈ (hammingSyndrome r).ker := by
      rw [AddMonoidHom.mem_ker, cubeWordEquivZModTwo_update_not, map_add,
        hammingSyndrome_single]
      have h1 : (fun j ↦ (1 : ZMod 2) * hammingCol r i j) =
          hammingSyndrome r (cubeWordEquivZModTwo m y) := by
        simpa using hi
      rw [h1]
      exact zmod_two_pi_add_self _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker⟩
  · have hequiv : {x : Fin m → Bool // x ∈ D} ≃ (hammingSyndrome r).ker :=
      (cubeWordEquivZModTwo m).subtypeEquiv fun x ↦ by simp [D]
    rw [← Fintype.card_coe, Fintype.card_congr hequiv, card_ker_hammingSyndrome r]

/-- **Harary–Livingston theorem** (1993): for every `1 ≤ r`, the $(2^r - 1)$-dimensional hypercube
graph admits a perfect binary Hamming dominating code and has exact domination number
$\gamma(Q_{2^r - 1}) = 2^{2^r - r - 1}$. -/
theorem dominationNumber_hypercubeGraph_pow_two_sub_one (r : ℕ) (hr : 1 ≤ r) :
    (hypercubeGraph (2 ^ r - 1)).dominationNumber = 2 ^ (2 ^ r - r - 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hD, hcard⟩ := exists_isDominatingSet_hypercubeGraph_pow_two_sub_one r
    exact hcard ▸ (hypercubeGraph (2 ^ r - 1)).dominationNumber_le_of_isDominatingSet hD
  · have hlow := two_pow_le_succ_mul_dominationNumber_hypercubeGraph (2 ^ r - 1)
    have h2 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    have hsub : 2 ^ r - 1 + 1 = 2 ^ r := by omega
    rw [hsub] at hlow
    have hpow : 2 ^ (2 ^ r - 1) = 2 ^ r * 2 ^ (2 ^ r - r - 1) := by
      rw [← pow_add]
      congr 1
      have hlt := r.lt_two_pow_self
      omega
    rw [hpow] at hlow
    exact Nat.le_of_mul_le_mul_left hlow (by positivity)

end HararyLivingston

/-! ### 3. van Wee's Even-Dimension Lower Bound and Exact Value for $Q_{2^r}$ -/

section VanWee

private lemma even_card_of_involutive_ne {α : Type*} (S : Finset α)
    (f : α → α) (hinv : Function.Involutive f) (hmem : ∀ x ∈ S, f x ∈ S)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact Even.zero
    · have hfa : f a ∈ S := hmem a ha
      have hne_a : f a ≠ a := hne a ha
      let S' := (S.erase a).erase (f a)
      have ha_er : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
      have hcard : S.card = S'.card + 2 := by
        have h1 := Finset.card_erase_add_one ha
        have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one ha_er
        omega
      have hS'_even : Even S'.card := by
        refine ih S'.card (by omega) S' (fun x hx ↦ ?_) (fun x hx ↦ hne x ?_) rfl
        · have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          have hfxa : f x ≠ a := fun h ↦ by
            have hxa : x = f a := by rw [← hinv x, h]
            exact (Finset.mem_erase.mp hx).1 hxa
          have hfxfa : f x ≠ f a := fun h ↦
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 (hinv.injective h)
          exact Finset.mem_erase.mpr ⟨hfxfa, Finset.mem_erase.mpr ⟨hfxa, hmem x hxS⟩⟩
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      rw [hcard]
      exact hS'_even.add (by decide)

private lemma mem_closedNeighborFinset_hypercubeGraph_iff_hammingDist_le_one {m : ℕ}
    (x y : Fin m → Bool) :
    y ∈ (hypercubeGraph m).closedNeighborFinset x ↔ hammingDist x y ≤ 1 := by
  rw [mem_closedNeighborFinset, hypercubeGraph_adj_iff_hammingDist_eq_one, eq_comm,
    ← hammingDist_eq_zero]
  omega

private lemma mem_closedNeighborFinset_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    u ∈ G.closedNeighborFinset v ↔ v ∈ G.closedNeighborFinset u := by
  simp [mem_closedNeighborFinset, eq_comm, adj_comm]

/-- For any two distinct vertices `z ≠ d` in `SimpleGraph.hypercubeGraph m`, the intersection of
their closed neighborhoods has even cardinality, witnessed by the fixed-point-free involution
`w ↦ fun i ↦ Bool.xor (Bool.xor (z i) (d i)) (w i)`. -/
theorem even_card_inter_closedNeighborFinset_hypercubeGraph {m : ℕ} {z d : Fin m → Bool}
    (hzd : z ≠ d) :
    Even ((hypercubeGraph m).closedNeighborFinset z ∩
      (hypercubeGraph m).closedNeighborFinset d).card := by
  let φ : (Fin m → Bool) → (Fin m → Bool) := fun w i ↦ Bool.xor (Bool.xor (z i) (d i)) (w i)
  have hinv : Function.Involutive φ := fun w ↦ by
    ext i; dsimp only [φ]; cases z i <;> cases d i <;> cases w i <;> rfl
  have hdist_z : ∀ w, hammingDist z (φ w) = hammingDist d w := fun w ↦ by
    simp only [hammingDist, φ]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases z i <;> cases d i <;> cases w i <;> decide
  have hdist_d : ∀ w, hammingDist d (φ w) = hammingDist z w := fun w ↦ by
    simp only [hammingDist, φ]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases z i <;> cases d i <;> cases w i <;> decide
  refine even_card_of_involutive_ne _ φ hinv (fun w hw ↦ ?_) (fun w _ hfix ↦ ?_)
  · rw [Finset.mem_inter, mem_closedNeighborFinset_hypercubeGraph_iff_hammingDist_le_one,
      mem_closedNeighborFinset_hypercubeGraph_iff_hammingDist_le_one] at hw ⊢
    rw [hdist_z, hdist_d]
    exact ⟨hw.2, hw.1⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hzd
    have hwi := congrFun hfix i
    dsimp only [φ] at hwi
    revert hi hwi
    cases z i <;> cases d i <;> cases w i <;> decide

private noncomputable def covCount {m : ℕ} (D : Finset (Fin m → Bool)) (x : Fin m → Bool) : ℕ :=
  (D.filter fun d ↦ d ∈ (hypercubeGraph m).closedNeighborFinset x).card

private lemma one_le_covCount {m : ℕ} {D : Finset (Fin m → Bool)}
    (hD : (hypercubeGraph m).IsDominatingSet (D : Set (Fin m → Bool))) (x : Fin m → Bool) :
    1 ≤ covCount D x := by
  rw [covCount, Finset.one_le_card]
  rcases isDominatingSet_iff.mp hD x with hx | ⟨d, hd, hadj⟩
  · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx, self_mem_closedNeighborFinset _ x⟩⟩
  · exact ⟨d, Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp hd, (mem_closedNeighborFinset _ x d).mpr (Or.inr hadj)⟩⟩

private lemma sum_covCount {m : ℕ} (D : Finset (Fin m → Bool)) :
    ∑ x : Fin m → Bool, covCount D x = (m + 1) * D.card := by
  simp only [covCount, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ d ∈ D, (∑ x : Fin m → Bool,
      if d ∈ (hypercubeGraph m).closedNeighborFinset x then 1 else 0) = m + 1 := by
    intro d _
    simp_rw [mem_closedNeighborFinset_comm (hypercubeGraph m) d]
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      card_closedNeighborFinset_hypercubeGraph]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma even_sum_closedNeighborFinset_covCount {m : ℕ} (D : Finset (Fin m → Bool))
    {z : Fin m → Bool} (hz : z ∉ D) :
    Even (∑ y ∈ (hypercubeGraph m).closedNeighborFinset z, covCount D y) := by
  have heq : (∑ y ∈ (hypercubeGraph m).closedNeighborFinset z, covCount D y) =
      ∑ d ∈ D, ((hypercubeGraph m).closedNeighborFinset z ∩
        (hypercubeGraph m).closedNeighborFinset d).card := by
    simp only [covCount, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [mem_closedNeighborFinset_comm (hypercubeGraph m) d]
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  rw [heq]
  refine Finset.even_sum _ fun d hd ↦ ?_
  have hzd : z ≠ d := fun h ↦ hz (h ▸ hd)
  exact even_card_inter_closedNeighborFinset_hypercubeGraph hzd

private lemma one_le_sum_closedNeighborFinset_covCount_sub_one {m : ℕ} (heven : Even m)
    {D : Finset (Fin m → Bool)}
    (hD : (hypercubeGraph m).IsDominatingSet (D : Set (Fin m → Bool)))
    {z : Fin m → Bool} (hz : z ∉ D) :
    1 ≤ ∑ y ∈ (hypercubeGraph m).closedNeighborFinset z, (covCount D y - 1) := by
  have hadd : (∑ y ∈ (hypercubeGraph m).closedNeighborFinset z, (covCount D y - 1)) + (m + 1) =
      ∑ y ∈ (hypercubeGraph m).closedNeighborFinset z, covCount D y := by
    rw [← card_closedNeighborFinset_hypercubeGraph z, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h1 := one_le_covCount hD y
    omega
  obtain ⟨k, rfl⟩ := heven
  obtain ⟨l, hl⟩ := even_sum_closedNeighborFinset_covCount D hz
  omega

private lemma card_compl_filter_closedNeighborFinset {m : ℕ} (D : Finset (Fin m → Bool))
    (y : Fin m → Bool) :
    ((Dᶜ).filter fun z ↦ z ∈ (hypercubeGraph m).closedNeighborFinset y).card =
      m + 1 - covCount D y := by
  have hpart :
      ((Dᶜ).filter fun z ↦ z ∈ (hypercubeGraph m).closedNeighborFinset y).card + covCount D y =
        m + 1 := by
    rw [covCount, ← card_closedNeighborFinset_hypercubeGraph y]
    have h1 : ((Dᶜ).filter fun z ↦ z ∈ (hypercubeGraph m).closedNeighborFinset y) =
        ((hypercubeGraph m).closedNeighborFinset y).filter (fun z ↦ ¬ z ∈ D) := by
      ext z; simp [and_comm]
    have h2 : (D.filter fun z ↦ z ∈ (hypercubeGraph m).closedNeighborFinset y) =
        ((hypercubeGraph m).closedNeighborFinset y).filter (fun z ↦ z ∈ D) := by
      ext z; simp [and_comm]
    rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not]
  omega

/-- **van Wee's dominating-set cardinality bound** (1988): for every even dimension `2 ≤ m` and
every dominating finset `D` of `SimpleGraph.hypercubeGraph m`, one has `2 ^ m ≤ m * D.card`. -/
theorem two_pow_le_mul_card_of_isDominatingSet_hypercubeGraph_of_even {m : ℕ} (hm : 2 ≤ m)
    (heven : Even m) {D : Finset (Fin m → Bool)}
    (hD : (hypercubeGraph m).IsDominatingSet (D : Set (Fin m → Bool))) :
    2 ^ m ≤ m * D.card := by
  classical
  have hstep1 : 2 ^ m - D.card ≤
      ∑ z ∈ Dᶜ, ∑ y ∈ (hypercubeGraph m).closedNeighborFinset z, (covCount D y - 1) := by
    have hcard_compl : (Dᶜ).card = 2 ^ m - D.card := by
      rw [Finset.card_compl, Fintype.card_pi]
      simp
    rw [← hcard_compl, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun z hz ↦
      one_le_sum_closedNeighborFinset_covCount_sub_one heven hD (Finset.mem_compl.mp hz)
  have hswap :
      (∑ z ∈ Dᶜ, ∑ y ∈ (hypercubeGraph m).closedNeighborFinset z, (covCount D y - 1)) =
        ∑ y : Fin m → Bool, (covCount D y - 1) * (m + 1 - covCount D y) := by
    have hlhs :
        (∑ z ∈ Dᶜ, ∑ y ∈ (hypercubeGraph m).closedNeighborFinset z, (covCount D y - 1)) =
          ∑ z ∈ Dᶜ, ∑ y : Fin m → Bool,
            if y ∈ (hypercubeGraph m).closedNeighborFinset z then covCount D y - 1 else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [mem_closedNeighborFinset_comm (hypercubeGraph m) y]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
      card_compl_filter_closedNeighborFinset]
  have hquad :
      ∑ y : Fin m → Bool, (covCount D y - 1) * (m + 1 - covCount D y) ≤
        (m - 1) * ∑ y : Fin m → Bool, (covCount D y - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hc : covCount D y ≤ 1
    · have hz : covCount D y - 1 = 0 := by omega
      simp [hz]
    · have hle : m + 1 - covCount D y ≤ m - 1 := by omega
      calc (covCount D y - 1) * (m + 1 - covCount D y)
          ≤ (covCount D y - 1) * (m - 1) := Nat.mul_le_mul_left _ hle
        _ = (m - 1) * (covCount D y - 1) := mul_comm _ _
  have hsum_sub :
      (∑ y : Fin m → Bool, (covCount D y - 1)) + 2 ^ m = (m + 1) * D.card := by
    have huniv : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp [Fintype.card_pi]
    rw [← huniv, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← sum_covCount D]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h1 := one_le_covCount hD y
    omega
  have hD_le : D.card ≤ 2 ^ m :=
    D.card_le_univ.trans_eq (by simp [Fintype.card_pi])
  have hchain : 2 ^ m - D.card ≤ (m - 1) * ((m + 1) * D.card - 2 ^ m) := by
    have hsub_eq : (∑ y : Fin m → Bool, (covCount D y - 1)) = (m + 1) * D.card - 2 ^ m := by
      omega
    exact (hswap ▸ hstep1).trans (hsub_eq ▸ hquad)
  have hsp : 2 ^ m ≤ (m + 1) * D.card := by omega
  have h1m : 1 ≤ m := by omega
  have hZ : (2 ^ m : ℤ) - (D.card : ℤ) ≤
      ((m : ℤ) - 1) * (((m : ℤ) + 1) * (D.card : ℤ) - (2 ^ m : ℤ)) := by
    have hc : ((2 ^ m - D.card : ℕ) : ℤ) ≤
        (((m - 1) * ((m + 1) * D.card - 2 ^ m) : ℕ) : ℤ) := Int.ofNat_le.mpr hchain
    rwa [Nat.cast_sub hD_le, Nat.cast_mul, Nat.cast_sub h1m, Nat.cast_sub hsp,
      Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hc
  have hring : ((m : ℤ) - 1) * (((m : ℤ) + 1) * (D.card : ℤ) - (2 ^ m : ℤ)) -
      ((2 ^ m : ℤ) - (D.card : ℤ)) =
        (m : ℤ) * ((m : ℤ) * (D.card : ℤ)) - (m : ℤ) * (2 ^ m : ℤ) := by ring
  have hmulZ : (m : ℤ) * (2 ^ m : ℤ) ≤ (m : ℤ) * ((m : ℤ) * (D.card : ℤ)) := by linarith
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  have hleZ : (2 ^ m : ℤ) ≤ (m : ℤ) * (D.card : ℤ) :=
    le_of_mul_le_mul_left hmulZ hmZ
  exact_mod_cast hleZ

/-- **van Wee's theorem** (1988): for every even dimension `2 ≤ m`, the domination number of the
$m$-dimensional hypercube satisfies $2^m \le m\,\gamma(Q_m)$. -/
theorem two_pow_le_mul_dominationNumber_hypercubeGraph_of_even (m : ℕ) (hm : 2 ≤ m)
    (heven : Even m) :
    2 ^ m ≤ m * (hypercubeGraph m).dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := (hypercubeGraph m).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  exact two_pow_le_mul_card_of_isDominatingSet_hypercubeGraph_of_even hm heven hD

/-- **van Wee's exact formula** (1988): for every `1 ≤ r`, the $2^r$-dimensional hypercube graph
has exact domination number $\gamma(Q_{2^r}) = 2^{2^r - r}$. -/
theorem dominationNumber_hypercubeGraph_pow_two (r : ℕ) (hr : 1 ≤ r) :
    (hypercubeGraph (2 ^ r)).dominationNumber = 2 ^ (2 ^ r - r) := by
  refine le_antisymm ?_ ?_
  · have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hsucc : 2 ^ r - 1 + 1 = 2 ^ r := Nat.sub_add_cancel hpos
    calc (hypercubeGraph (2 ^ r)).dominationNumber
        = (hypercubeGraph (2 ^ r - 1 + 1)).dominationNumber := by rw [hsucc]
      _ ≤ 2 * (hypercubeGraph (2 ^ r - 1)).dominationNumber :=
          dominationNumber_hypercubeGraph_succ_le (2 ^ r - 1)
      _ = 2 * 2 ^ (2 ^ r - r - 1) := by
          rw [dominationNumber_hypercubeGraph_pow_two_sub_one r hr]
      _ = 2 ^ (2 ^ r - r) := by
          rw [← pow_succ']
          congr 1
          have hlt := r.lt_two_pow_self
          omega
  · have hm : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    have heven : Even (2 ^ r) := by
      refine ⟨2 ^ (r - 1), ?_⟩
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
      ring
    have hlow := two_pow_le_mul_dominationNumber_hypercubeGraph_of_even (2 ^ r) hm heven
    have hpow : 2 ^ (2 ^ r) = 2 ^ r * 2 ^ (2 ^ r - r) := by
      rw [← pow_add]
      congr 1
      have hlt := r.lt_two_pow_self
      omega
    rw [hpow] at hlow
    exact Nat.le_of_mul_le_mul_left hlow (by positivity)

end VanWee

/-! ### 4. Base-Case and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Base case $d = 0$: the $0$-cube $Q_0$ has a unique vertex and domination number `1`. -/
theorem dominationNumber_hypercubeGraph_zero : (hypercubeGraph 0).dominationNumber = 1 :=
  le_antisymm
    ((hypercubeGraph 0).dominationNumber_le_card.trans_eq (by simp))
    (hypercubeGraph 0).one_le_dominationNumber_of_nonempty

/-- Base case $r = 1$ of Harary–Livingston ($Q_1$): $\gamma(Q_1) = 1$. -/
theorem dominationNumber_hypercubeGraph_one : (hypercubeGraph 1).dominationNumber = 1 := by
  simpa using dominationNumber_hypercubeGraph_pow_two_sub_one 1 le_rfl

/-- Base case $r = 1$ of van Wee ($Q_2$): $\gamma(Q_2) = 2$. -/
theorem dominationNumber_hypercubeGraph_two : (hypercubeGraph 2).dominationNumber = 2 := by
  simpa using dominationNumber_hypercubeGraph_pow_two 1 le_rfl

/-- Base case $r = 2$ of Harary–Livingston ($Q_3$): $\gamma(Q_3) = 2$. -/
theorem dominationNumber_hypercubeGraph_three : (hypercubeGraph 3).dominationNumber = 2 := by
  simpa using dominationNumber_hypercubeGraph_pow_two_sub_one 2 (by decide)

/-- Base case $r = 2$ of van Wee ($Q_4$): $\gamma(Q_4) = 4$. -/
theorem dominationNumber_hypercubeGraph_four : (hypercubeGraph 4).dominationNumber = 4 := by
  simpa using dominationNumber_hypercubeGraph_pow_two 2 (by decide)

/-- Hypothesis-sharpness witness for `Even m` in
`SimpleGraph.two_pow_le_mul_dominationNumber_hypercubeGraph_of_even`: at odd dimension $m = 3$,
$2^3 = 8 > 6 = 3\,\gamma(Q_3)$. -/
theorem not_two_pow_le_mul_dominationNumber_hypercubeGraph_three :
    ¬ 2 ^ 3 ≤ 3 * (hypercubeGraph 3).dominationNumber := by
  rw [dominationNumber_hypercubeGraph_three]
  omega

/-- Hypothesis-sharpness witness for `2 ≤ m` in
`SimpleGraph.two_pow_le_mul_dominationNumber_hypercubeGraph_of_even`: at even dimension $m = 0$,
$2^0 = 1 > 0 = 0\,\gamma(Q_0)$. -/
theorem not_two_pow_le_mul_dominationNumber_hypercubeGraph_zero :
    ¬ 2 ^ 0 ≤ 0 * (hypercubeGraph 0).dominationNumber := by
  rw [dominationNumber_hypercubeGraph_zero]
  omega

end Witnesses

end SimpleGraph
