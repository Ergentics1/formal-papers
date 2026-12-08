module

public import PaperLib.Combinatorics.Domination.PerfectCode
public import PaperLib.Combinatorics.SimpleGraph.KnodelGraph.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Structural Domination Bounds on Bipartite Regular Graphs and Knödel Graphs

Structural lower and upper bounds on the domination number `SimpleGraph.dominationNumber` of
finite regular bipartite graphs and Knödel graphs `SimpleGraph.knodelGraph`, together with the
Haynes–Hedetniemi–Slater characterization of efficient dominating sets (perfect codes).

## Main declarations

- **Berge lower bounds**:
  `SimpleGraph.ceil_card_div_maxDegree_add_one_le_dominationNumber`,
  `SimpleGraph.ceil_card_div_add_one_le_dominationNumber_of_isRegularOfDegree`,
  `SimpleGraph.rat_ceil_card_div_maxDegree_add_one_le_dominationNumber`,
  `SimpleGraph.rat_ceil_div_log_le_dominationNumber_knodelGraph`.
- **Minimum dominating sets (`γ`-sets) and efficient domination**:
  `SimpleGraph.IsGammaSet`, `SimpleGraph.isGammaSet_def`, `SimpleGraph.isGammaSet_iff`,
  `SimpleGraph.IsGammaSet.isDominatingSet`, `SimpleGraph.IsGammaSet.ncard_eq`,
  `SimpleGraph.exists_isGammaSet`, `SimpleGraph.IsPerfectCode.isGammaSet`,
  `SimpleGraph.isPerfectCode_of_dominationNumber_mul_eq_card`,
  `SimpleGraph.isPerfectCode_of_dominationNumber_eq_card_div`,
  `SimpleGraph.degree_eq_maxDegree_of_dominationNumber_mul_eq_card`.
- **Bipartite regular parity and remainder obstructions**:
  `SimpleGraph.ncard_inter_eq_of_isPerfectCode_of_isBipartiteWith`,
  `SimpleGraph.even_dominationNumber_and_partition_of_isRegularOfDegree_of_isBipartite`,
  `SimpleGraph.even_dominationNumber_and_parity_partition_knodelGraph`,
  `SimpleGraph.two_mul_add_one_lt_dominationNumber_of_isRegularOfDegree_of_isBipartite`,
  `SimpleGraph.two_mul_add_one_lt_dominationNumber_knodelGraph`.
- **Half-modulus reduction, quarter upper bounds, and evaluations**:
  `SimpleGraph.isDominatingSet_generalKnodelGraph_of_halfModulus`,
  `SimpleGraph.dominationNumber_knodelGraph_le_of_halfModulus`,
  `SimpleGraph.isDominatingSet_knodelGraph_mod_eight`,
  `SimpleGraph.dominationNumber_knodelGraph_le_div_four_of_eight_dvd`,
  `SimpleGraph.dominationNumber_knodelGraph_le_div_four_add_one`,
  `SimpleGraph.knodelGraph_ten_dominationNumber`,
  `SimpleGraph.knodelGraph_sixteen_dominationNumber`,
  `SimpleGraph.knodelGraph_twentyfour_dominationNumber`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Berge Lower Bounds in Ceiling-Division and Rational Forms -/

section BergeBounds

/-- Berge's degree lower bound on the domination number in natural-number ceiling-division form:
`(|V| + Δ(G)) / (Δ(G) + 1) ≤ γ(G)`. -/
theorem ceil_card_div_maxDegree_add_one_le_dominationNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V + G.maxDegree) / (G.maxDegree + 1) ≤ G.dominationNumber := by
  have hberge := G.card_le_dominationNumber_mul_maxDegree_add_one
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos _), Nat.mul_comm, Nat.succ_eq_add_one,
    Nat.add_sub_cancel]
  exact Nat.add_le_add_right hberge _

/-- Berge's regularity lower bound on the domination number in ceiling-division form: if `G` is
`r`-regular, then `(|V| + r) / (r + 1) ≤ γ(G)`. -/
theorem ceil_card_div_add_one_le_dominationNumber_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    (Fintype.card V + r) / (r + 1) ≤ G.dominationNumber := by
  have hberge := card_le_dominationNumber_mul_add_one_of_isRegularOfDegree hreg
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos _), Nat.mul_comm, Nat.succ_eq_add_one,
    Nat.add_sub_cancel]
  exact Nat.add_le_add_right hberge _

/-- Berge's degree lower bound on the domination number in rational-ceiling form:
`Nat.ceil ((|V| : ℚ) / (Δ(G) + 1 : ℚ)) ≤ γ(G)`. -/
theorem rat_ceil_card_div_maxDegree_add_one_le_dominationNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.ceil ((Fintype.card V : ℚ) / (G.maxDegree + 1 : ℚ)) ≤ G.dominationNumber := by
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  exact_mod_cast G.card_le_dominationNumber_mul_maxDegree_add_one

/-- Rational-ceiling form of Berge's lower bound for even-order Knödel graphs `knodelGraph n`. -/
theorem rat_ceil_div_log_le_dominationNumber_knodelGraph {n : ℕ} (hn : Even n) :
    Nat.ceil ((n : ℚ) / (Nat.log 2 n + 1 : ℚ)) ≤ (knodelGraph n).dominationNumber := by
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  have hreg : (knodelGraph n).IsRegularOfDegree (Nat.log 2 n) :=
    isRegularOfDegree_generalKnodelGraph_of_le hn le_rfl
  have hberge := card_le_dominationNumber_mul_add_one_of_isRegularOfDegree hreg
  rw [Fintype.card_fin] at hberge
  exact_mod_cast hberge

end BergeBounds

/-! ### 2. Minimum Dominating Sets (`γ`-Sets) and Efficient Domination -/

section GammaSets

/-- A vertex subset `D` is a **`γ`-set** (minimum dominating set) of a finite simple graph `G` if
`D` dominates `G` and has cardinality `D.ncard = G.dominationNumber`. -/
def IsGammaSet {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsDominatingSet D ∧ D.ncard = G.dominationNumber

/-- Definitional unfolding of `SimpleGraph.IsGammaSet`. -/
theorem isGammaSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Set V) :
    G.IsGammaSet D = (G.IsDominatingSet D ∧ D.ncard = G.dominationNumber) :=
  rfl

@[simp, grind =]
theorem isGammaSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Set V} :
    G.IsGammaSet D ↔ G.IsDominatingSet D ∧ D.ncard = G.dominationNumber :=
  Iff.rfl

/-- Every `γ`-set of `G` is a dominating set of `G`. -/
theorem IsGammaSet.isDominatingSet {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Set V}
    (h : G.IsGammaSet D) : G.IsDominatingSet D :=
  h.1

/-- Every `γ`-set of `G` has cardinality equal to `G.dominationNumber`. -/
theorem IsGammaSet.ncard_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Set V}
    (h : G.IsGammaSet D) : D.ncard = G.dominationNumber :=
  h.2

/-- Every finite simple graph admits at least one `γ`-set. -/
theorem exists_isGammaSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Set V, G.IsGammaSet D := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  exact ⟨(S : Set V), hS, by rw [Set.ncard_coe_finset, hcard]⟩

/-- Every perfect code of a finite simple graph `G` is a `γ`-set of `G`. -/
theorem IsPerfectCode.isGammaSet {V : Type*} [Fintype V] {G : SimpleGraph V} {C : Set V}
    (hC : G.IsPerfectCode C) : G.IsGammaSet C :=
  ⟨hC.isDominatingSet, by rw [← Nat.card_coe_set_eq, hC.dominationNumber_eq]⟩

private lemma pairwiseDisjoint_of_card_biUnion_eq_sum {ι α : Type*} [DecidableEq α]
    {S : Finset ι} {t : ι → Finset α}
    (hbi : (S.biUnion t).card = ∑ u ∈ S, (t u).card) :
    (S : Set ι).PairwiseDisjoint t := by
  classical
  intro u₁ hu₁ u₂ hu₂ hne
  by_contra hdisj
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hdisj
  have hu₂' : u₂ ∈ S.erase u₁ := Finset.mem_erase.mpr ⟨hne.symm, hu₂⟩
  let S' := (S.erase u₁).erase u₂
  have hS : insert u₁ (insert u₂ S') = S := by
    rw [Finset.insert_erase hu₂', Finset.insert_erase hu₁]
  have hu₁_not : u₁ ∉ insert u₂ S' := by simp [S', hne]
  have hu₂_not : u₂ ∉ S' := Finset.notMem_erase u₂ _
  have hsum : ∑ u ∈ S, (t u).card = (t u₁).card + ((t u₂).card + ∑ u ∈ S', (t u).card) := by
    rw [← hS, Finset.sum_insert hu₁_not, Finset.sum_insert hu₂_not]
  have hbiS : S.biUnion t = t u₁ ∪ (t u₂ ∪ S'.biUnion t) := by
    rw [← hS, Finset.biUnion_insert, Finset.biUnion_insert]
  have hinter : 1 ≤ (t u₁ ∩ (t u₂ ∪ S'.biUnion t)).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx₁, Finset.mem_union_left _ hx₂⟩⟩
  have hunion1 : (t u₁ ∪ (t u₂ ∪ S'.biUnion t)).card +
      (t u₁ ∩ (t u₂ ∪ S'.biUnion t)).card = (t u₁).card + (t u₂ ∪ S'.biUnion t).card :=
    Finset.card_union_add_card_inter _ _
  have hunion2 : (t u₂ ∪ S'.biUnion t).card ≤ (t u₂).card + (S'.biUnion t).card :=
    Finset.card_union_le _ _
  have hbi' : (S'.biUnion t).card ≤ ∑ u ∈ S', (t u).card := Finset.card_biUnion_le
  have hbi'' : (t u₁ ∪ (t u₂ ∪ S'.biUnion t)).card =
      (t u₁).card + ((t u₂).card + ∑ u ∈ S', (t u).card) := by
    rw [← hbiS, ← hsum, hbi]
  omega

private lemma closedNeighborFinset_biUnion_and_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : (G.maxDegree + 1) * G.dominationNumber = Fintype.card V)
    {D : Set V} [Fintype D] (hD : G.IsGammaSet D) :
    let S := D.toFinset
    (S.biUnion G.closedNeighborFinset).card = ∑ v ∈ S, (G.closedNeighborFinset v).card ∧
      ∑ v ∈ S, (G.closedNeighborFinset v).card = ∑ _v ∈ S, (G.maxDegree + 1) := by
  intro S
  have hdom : G.IsDominatingSet (S : Set V) := (Set.coe_toFinset D).symm ▸ hD.isDominatingSet
  have hScard : S.card = G.dominationNumber := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, hD.ncard_eq]
  have huniv : (Finset.univ : Finset V) = S.biUnion G.closedNeighborFinset := by
    rw [← (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S).mp hdom,
      G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  have h1 : Fintype.card V = (S.biUnion G.closedNeighborFinset).card := by
    rw [← Finset.card_univ, huniv]
  have h2 : (S.biUnion G.closedNeighborFinset).card ≤ ∑ v ∈ S, (G.closedNeighborFinset v).card :=
    Finset.card_biUnion_le
  have h3 : ∑ v ∈ S, (G.closedNeighborFinset v).card ≤ ∑ _v ∈ S, (G.maxDegree + 1) :=
    Finset.sum_le_sum fun v _ ↦ by
      rw [closedNeighborFinset_def]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (G.degree_le_maxDegree v) 1)
  have h4 : ∑ _v ∈ S, (G.maxDegree + 1) = Fintype.card V := by
    rw [Finset.sum_const, smul_eq_mul, hScard, Nat.mul_comm, hcard]
  omega

/-- **Haynes–Hedetniemi–Slater characterization of efficient dominating sets** (product form):
if `(Δ(G) + 1) * γ(G) = |V|`, then every `γ`-set `D` of `G` is a perfect code of `G`. -/
theorem isPerfectCode_of_dominationNumber_mul_eq_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : (G.maxDegree + 1) * G.dominationNumber = Fintype.card V)
    {D : Set V} (hD : G.IsGammaSet D) : G.IsPerfectCode D := by
  classical
  obtain ⟨hbi, -⟩ := closedNeighborFinset_biUnion_and_sum_eq G hcard hD
  have hpairS : (D.toFinset : Set V).PairwiseDisjoint G.closedNeighborFinset :=
    pairwiseDisjoint_of_card_biUnion_eq_sum hbi
  have hpairD : D.PairwiseDisjoint G.closedNeighborSet := by
    intro u hu v hv huv
    have hdisj := hpairS ((Set.mem_toFinset).mpr hu) ((Set.mem_toFinset).mpr hv) huv
    change Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v)
    rw [← coe_closedNeighborFinset, ← coe_closedNeighborFinset, Finset.disjoint_coe]
    exact hdisj
  have hunion : (⋃ c ∈ D, G.closedNeighborSet c) = Set.univ := by
    rw [← G.setClosedNeighborSet_eq_biUnion_closedNeighborSet,
      ← G.isDominatingSet_iff_setClosedNeighborSet_eq_univ]
    exact hD.isDominatingSet
  exact isPerfectCode_iff_pairwiseDisjoint_closedNeighborSet.mpr ⟨hpairD, hunion⟩

/-- **Haynes–Hedetniemi–Slater characterization of efficient dominating sets** (exact quotient
form): if `(Δ(G) + 1) ∣ |V|` and `γ(G) = |V| / (Δ(G) + 1)`, then every `γ`-set `D` of `G` is a
perfect code of `G`. -/
theorem isPerfectCode_of_dominationNumber_eq_card_div {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdvd : (G.maxDegree + 1) ∣ Fintype.card V)
    (hdom : G.dominationNumber = Fintype.card V / (G.maxDegree + 1))
    {D : Set V} (hD : G.IsGammaSet D) : G.IsPerfectCode D :=
  isPerfectCode_of_dominationNumber_mul_eq_card G
    (by rw [hdom, Nat.mul_div_cancel' hdvd]) hD

/-- When `(Δ(G) + 1) * γ(G) = |V|`, every vertex in a `γ`-set `D` has maximum degree `Δ(G)`. -/
theorem degree_eq_maxDegree_of_dominationNumber_mul_eq_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : (G.maxDegree + 1) * G.dominationNumber = Fintype.card V)
    {D : Set V} (hD : G.IsGammaSet D) {v : V} (hv : v ∈ D) :
    G.degree v = G.maxDegree := by
  classical
  obtain ⟨-, hsum⟩ := closedNeighborFinset_biUnion_and_sum_eq G hcard hD
  have hle : ∀ u ∈ D.toFinset, (G.closedNeighborFinset u).card ≤ G.maxDegree + 1 := fun u _ ↦ by
    rw [closedNeighborFinset_def]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (G.degree_le_maxDegree u) 1)
  have heq : (G.closedNeighborFinset v).card = G.maxDegree + 1 :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum v ((Set.mem_toFinset).mpr hv)
  rw [closedNeighborFinset_def,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree] at heq
  omega

end GammaSets

/-! ### 3. Bipartite Regular Parity and Remainder Obstructions -/

section BipartiteRegularObstructions

private lemma exists_isBipartiteWith_union_eq_univ {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) :
    ∃ X Y : Set V, G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ := by
  obtain ⟨c, hc⟩ := hbip
  refine ⟨{v | c v = 0}, {v | c v = 1}, ⟨Set.disjoint_left.mpr fun v h0 h1 ↦ by simp_all,
    fun v w hadj ↦ ?_⟩, Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
  · have hne : c v ≠ c w := hc hadj
    have hcv : c v = 0 ∨ c v = 1 := by omega
    have hcw : c w = 0 ∨ c w = 1 := by omega
    rcases hcv with hcv | hcv <;> rcases hcw with hcw | hcw
    · exact absurd (hcv.trans hcw.symm) hne
    · exact Or.inl ⟨hcv, hcw⟩
    · exact Or.inr ⟨hcv, hcw⟩
    · exact absurd (hcv.trans hcw.symm) hne
  · change c v = 0 ∨ c v = 1
    omega

private lemma ncard_eq_of_isBipartiteWith_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hreg : G.IsRegularOfDegree k) {X Y : Set V} (hXY : G.IsBipartiteWith X Y) :
    X.ncard = Y.ncard := by
  classical
  let Xf : Finset V := X.toFinset
  let Yf : Finset V := Y.toFinset
  have hXYf : G.IsBipartiteWith (Xf : Set V) (Yf : Set V) := by
    rw [Set.coe_toFinset, Set.coe_toFinset]
    exact hXY
  have hsum := isBipartiteWith_sum_degrees_eq hXYf
  simp only [hreg.degree_eq, Finset.sum_const, smul_eq_mul] at hsum
  have hcard : Xf.card = Yf.card := Nat.mul_right_cancel hk hsum
  rw [← Set.ncard_coe_finset Xf, ← Set.ncard_coe_finset Yf, Set.coe_toFinset,
    Set.coe_toFinset] at hcard
  exact hcard

private lemma ncard_add_ncard_eq_card_of_disjoint_of_union_eq_univ {V : Type*} [Fintype V]
    {X Y : Set V} (hdisj : Disjoint X Y) (hcov : X ∪ Y = Set.univ) :
    X.ncard + Y.ncard = Fintype.card V := by
  classical
  let Xf : Finset V := X.toFinset
  let Yf : Finset V := Y.toFinset
  have hdisjf : Disjoint Xf Yf := by
    rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
    exact hdisj
  have hunion : Xf ∪ Yf = Finset.univ := by
    rw [← Finset.coe_inj, Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset, Finset.coe_univ]
    exact hcov
  have h1 : X.ncard = Xf.card := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have h2 : Y.ncard = Yf.card := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [h1, h2, ← Finset.card_union_of_disjoint hdisjf, hunion, Finset.card_univ]

private lemma ncard_eq_ncard_add_ncard_mul_of_isPerfectCode {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) {C : Set V} (hC : G.IsPerfectCode C) :
    Y.ncard = (C ∩ Y).ncard + (C ∩ X).ncard * k := by
  classical
  let Yf : Finset V := Y.toFinset
  let CX : Finset V := (C ∩ X).toFinset
  let CY : Finset V := (C ∩ Y).toFinset
  have hpair : (CX : Set V).PairwiseDisjoint (fun v ↦ G.neighborFinset v) := by
    intro u₁ hu₁ u₂ hu₂ hne
    have hu₁C : u₁ ∈ C := ((Set.mem_toFinset).mp hu₁).1
    have hu₂C : u₂ ∈ C := ((Set.mem_toFinset).mp hu₂).1
    have hdisj := (hC.pairwiseDisjoint_closedNeighborSet hu₁C hu₂C hne).mono
      (G.neighborSet_subset_closedNeighborSet u₁) (G.neighborSet_subset_closedNeighborSet u₂)
    change Disjoint (G.neighborFinset u₁) (G.neighborFinset u₂)
    rw [← Finset.disjoint_coe, coe_neighborFinset, coe_neighborFinset]
    exact hdisj
  have hdisj : Disjoint CY (CX.biUnion fun v ↦ G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro y hyCY hybi
    rw [Finset.mem_biUnion] at hybi
    obtain ⟨u, huCX, hyN⟩ := hybi
    have hyC : y ∈ C := ((Set.mem_toFinset).mp hyCY).1
    have huC : u ∈ C := ((Set.mem_toFinset).mp huCX).1
    have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hyN
    by_cases huy : u = y
    · exact G.loopless.irrefl y (huy ▸ hadj)
    · exact hC.isIndepSet huC hyC huy hadj
  have hunion : Yf = CY ∪ CX.biUnion fun v ↦ G.neighborFinset v := by
    ext y
    simp only [Yf, CY, CX, Finset.mem_union, Finset.mem_biUnion, Set.mem_toFinset,
      Set.mem_inter_iff, mem_neighborFinset]
    refine ⟨fun hyY ↦ ?_, fun h ↦ ?_⟩
    · by_cases hyC : y ∈ C
      · exact Or.inl ⟨hyC, hyY⟩
      · obtain ⟨u, ⟨huC, hyu⟩, -⟩ := hC.existsUnique_adj hyC
        have huX : u ∈ X := hXY.mem_of_mem_adj' hyY hyu.symm
        exact Or.inr ⟨u, ⟨huC, huX⟩, hyu.symm⟩
    · rcases h with ⟨_, hyY⟩ | ⟨u, ⟨_, huX⟩, huy⟩
      · exact hyY
      · exact hXY.mem_of_mem_adj huX huy
  have hcard : Yf.card = CY.card + CX.card * k := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
    simp [G.card_neighborFinset_eq_degree, hreg.degree_eq]
  rw [← Set.ncard_coe_finset Yf, ← Set.ncard_coe_finset CY, ← Set.ncard_coe_finset CX,
    Set.coe_toFinset, Set.coe_toFinset, Set.coe_toFinset] at hcard
  exact hcard

private lemma ncard_le_card_add_card_mul_of_isDominatingSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) [DecidablePred (· ∈ X)]
    [DecidablePred (· ∈ Y)] {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) :
    Y.ncard ≤ (S.filter (· ∈ Y)).card + (S.filter (· ∈ X)).card * k := by
  classical
  let Yf : Finset V := Y.toFinset
  let SX : Finset V := S.filter (· ∈ X)
  let SY : Finset V := S.filter (· ∈ Y)
  have hsub : Yf ⊆ SY ∪ SX.biUnion fun v ↦ G.neighborFinset v := by
    intro y hy
    have hyY : y ∈ Y := (Set.mem_toFinset).mp hy
    rw [Finset.mem_union, Finset.mem_biUnion]
    rcases isDominatingSet_iff.mp hS y with hyS | ⟨u, huS, hyu⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hyS, hyY⟩)
    · have huX : u ∈ X := hXY.mem_of_mem_adj' hyY hyu.symm
      exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨huS, huX⟩, (G.mem_neighborFinset u y).mpr hyu.symm⟩
  have hcard : Yf.card ≤ SY.card + SX.card * k := by
    calc
      Yf.card ≤ (SY ∪ SX.biUnion fun v ↦ G.neighborFinset v).card := Finset.card_le_card hsub
      _ ≤ SY.card + (SX.biUnion fun v ↦ G.neighborFinset v).card := Finset.card_union_le _ _
      _ ≤ SY.card + ∑ u ∈ SX, (G.neighborFinset u).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ = SY.card + SX.card * k := by
          simp [G.card_neighborFinset_eq_degree, hreg.degree_eq]
  rw [← Set.ncard_coe_finset Yf, Set.coe_toFinset] at hcard
  exact hcard

/-- In a `k`-regular bipartite graph with `k ≥ 2`, every perfect code `C` meets both parts
`(X, Y)` of any bipartition in equal cardinality: `|C ∩ X| = |C ∩ Y|`. -/
theorem ncard_inter_eq_of_isPerfectCode_of_isBipartiteWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hreg : G.IsRegularOfDegree k) {X Y : Set V} (hXY : G.IsBipartiteWith X Y)
    {C : Set V} (hC : G.IsPerfectCode C) :
    (C ∩ X).ncard = (C ∩ Y).ncard := by
  have hY : Y.ncard = (C ∩ Y).ncard + (C ∩ X).ncard * k :=
    ncard_eq_ncard_add_ncard_mul_of_isPerfectCode hreg hXY hC
  have hX : X.ncard = (C ∩ X).ncard + (C ∩ Y).ncard * k :=
    ncard_eq_ncard_add_ncard_mul_of_isPerfectCode hreg hXY.symm hC
  have hXYcard : X.ncard = Y.ncard :=
    ncard_eq_of_isBipartiteWith_of_isRegularOfDegree (by omega) hreg hXY
  have h1k : 1 ≤ k := by omega
  have hmul : (C ∩ X).ncard * (k - 1) = (C ∩ Y).ncard * (k - 1) := by
    zify [h1k]
    linarith
  exact Nat.mul_right_cancel (by omega : 0 < k - 1) hmul

/-- **Bipartite regular parity and equal-partition theorem**: if `G` is a finite `k`-regular
bipartite graph with `k ≥ 2`, `(k + 1) ∣ |V|`, and `γ(G) = |V| / (k + 1)`, then `γ(G)` is even
and every `γ`-set `D` of `G` satisfies `|D ∩ X| = |D ∩ Y|` for every covering bipartition
`(X, Y)` of `G`. -/
theorem even_dominationNumber_and_partition_of_isRegularOfDegree_of_isBipartite
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree k) (hbip : G.IsBipartite)
    (hdvd : (k + 1) ∣ Fintype.card V)
    (hdom : G.dominationNumber = Fintype.card V / (k + 1)) :
    Even G.dominationNumber ∧
      ∀ {D : Set V}, G.IsGammaSet D →
        ∀ {X Y : Set V}, G.IsBipartiteWith X Y → X ∪ Y = Set.univ →
          (D ∩ X).ncard = (D ∩ Y).ncard := by
  have hpart : ∀ {D : Set V}, G.IsGammaSet D →
      ∀ {X Y : Set V}, G.IsBipartiteWith X Y → X ∪ Y = Set.univ →
        (D ∩ X).ncard = (D ∩ Y).ncard := by
    intro D hD X Y hXY _
    rcases isEmpty_or_nonempty V with hem | hne
    · have h1 : D ∩ X = ∅ := Set.eq_empty_of_isEmpty _
      have h2 : D ∩ Y = ∅ := Set.eq_empty_of_isEmpty _
      rw [h1, h2]
    · have hmax : G.maxDegree = k := hreg.maxDegree_eq
      have hC : G.IsPerfectCode D :=
        isPerfectCode_of_dominationNumber_eq_card_div G (hmax ▸ hdvd) (hmax ▸ hdom) hD
      exact ncard_inter_eq_of_isPerfectCode_of_isBipartiteWith hk hreg hXY hC
  refine ⟨?_, hpart⟩
  obtain ⟨D, hD⟩ := G.exists_isGammaSet
  obtain ⟨X, Y, hXY, hcov⟩ := exists_isBipartiteWith_union_eq_univ hbip
  have hEq := hpart hD hXY hcov
  have hsum : (D ∩ X).ncard + (D ∩ Y).ncard = D.ncard := by
    classical
    have hdisj : Disjoint (D ∩ X).toFinset (D ∩ Y).toFinset := by
      rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
      exact hXY.disjoint.mono Set.inter_subset_right Set.inter_subset_right
    have hunion : (D ∩ X).toFinset ∪ (D ∩ Y).toFinset = D.toFinset := by
      rw [← Finset.coe_inj, Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset,
        Set.coe_toFinset, ← Set.inter_union_distrib_left, hcov, Set.inter_univ]
    have h1 : (D ∩ X).ncard = (D ∩ X).toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have h2 : (D ∩ Y).ncard = (D ∩ Y).toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have h3 : D.ncard = D.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [h1, h2, h3, ← Finset.card_union_of_disjoint hdisj, hunion]
  rw [← hD.ncard_eq, ← hsum, ← hEq, ← two_mul]
  exact even_two_mul _

/-- Specialization of the bipartite regular parity and equal-partition theorem to Knödel graphs
`knodelGraph n` for even `n ≥ 6` with `(⌊log₂ n⌋ + 1) ∣ n` attaining `γ(W_n) = n / (⌊log₂ n⌋ + 1)`.
-/
theorem even_dominationNumber_and_parity_partition_knodelGraph {n : ℕ}
    (hn : Even n) (hn6 : 6 ≤ n) (hdvd : (Nat.log 2 n + 1) ∣ n)
    (hdom : (knodelGraph n).dominationNumber = n / (Nat.log 2 n + 1)) :
    Even (knodelGraph n).dominationNumber ∧
      ∀ {D : Set (Fin n)}, (knodelGraph n).IsGammaSet D →
        (D ∩ knodelEvenVertices n).ncard = (D ∩ knodelOddVertices n).ncard := by
  have hk : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)
  have hreg : (knodelGraph n).IsRegularOfDegree (Nat.log 2 n) :=
    isRegularOfDegree_knodelGraph hn
  have hbip : (knodelGraph n).IsBipartite := isBipartite_knodelGraph hn
  obtain ⟨heven, hpart⟩ :=
    even_dominationNumber_and_partition_of_isRegularOfDegree_of_isBipartite (knodelGraph n)
      hk hreg hbip (by simpa using hdvd) (by simpa using hdom)
  exact ⟨heven, fun hD ↦ hpart hD (isBipartiteWith_knodelGraph_parity hn)
    (knodelEvenVertices_union_knodelOddVertices n)⟩

private lemma add_mul_le_of_add_le_of_le {a b j k : ℕ} (hk : 2 ≤ k)
    (hab : a + b ≤ 2 * j + 1) (ha : a ≤ j) :
    b + a * k ≤ j * (k + 1) + 1 := by
  have hmul : a * (k - 1) ≤ j * (k - 1) := Nat.mul_le_mul_right _ ha
  zify [show 1 ≤ k by omega] at hmul hab ⊢
  linarith

/-- **Bipartite regular remainder lower bound**: if `G` is a finite `k`-regular bipartite graph
with `k ≥ 2` and `|V| = 2j(k + 1) + r` for `4 ≤ r < k + 1`, then
`2j + 1 < γ(G)` and `2j + 1 = (|V| + k) / (k + 1)`. -/
theorem two_mul_add_one_lt_dominationNumber_of_isRegularOfDegree_of_isBipartite
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k j r : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree k) (hbip : G.IsBipartite)
    (hn : Fintype.card V = 2 * j * (k + 1) + r) (hr4 : 4 ≤ r) (hrk : r < k + 1) :
    2 * j + 1 < G.dominationNumber ∧ 2 * j + 1 = (Fintype.card V + k) / (k + 1) := by
  refine ⟨?_, ?_⟩
  · by_contra! hle
    classical
    obtain ⟨S, hS, hScard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    obtain ⟨X, Y, hXY, hcov⟩ := exists_isBipartiteWith_union_eq_univ hbip
    have hXYcard : X.ncard = Y.ncard :=
      ncard_eq_of_isBipartiteWith_of_isRegularOfDegree (by omega) hreg hXY
    have hsum : X.ncard + Y.ncard = Fintype.card V :=
      ncard_add_ncard_eq_card_of_disjoint_of_union_eq_univ hXY.disjoint hcov
    have hassoc : 2 * j * (k + 1) = 2 * (j * (k + 1)) := Nat.mul_assoc 2 j (k + 1)
    have hYge : j * (k + 1) + 2 ≤ Y.ncard := by omega
    have hXge : j * (k + 1) + 2 ≤ X.ncard := by omega
    let SX : Finset V := S.filter (· ∈ X)
    let SY : Finset V := S.filter (· ∈ Y)
    have hSsum : SX.card + SY.card = S.card := by
      have hdisj : Disjoint SX SY := Finset.disjoint_filter.mpr fun v _ hvX hvY ↦
        Set.disjoint_left.mp hXY.disjoint hvX hvY
      have hunion : SX ∪ SY = S := by
        ext v
        simp only [SX, SY, Finset.mem_union, Finset.mem_filter]
        rcases hcov.symm ▸ Set.mem_univ v with hv | hv <;> simp [hv] <;> tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hYle : Y.ncard ≤ SY.card + SX.card * k :=
      ncard_le_card_add_card_mul_of_isDominatingSet hreg hXY hS
    have hXle : X.ncard ≤ SX.card + SY.card * k :=
      ncard_le_card_add_card_mul_of_isDominatingSet hreg hXY.symm hS
    rcases le_or_gt SX.card j with hSX | hSX
    · have hbound := add_mul_le_of_add_le_of_le hk (by omega : SX.card + SY.card ≤ 2 * j + 1) hSX
      omega
    · have hSY : SY.card ≤ j := by omega
      have hbound := add_mul_le_of_add_le_of_le hk (by omega : SY.card + SX.card ≤ 2 * j + 1) hSY
      omega
  · have hdecomp : Fintype.card V + k = (k + 1) * (2 * j + 1) + (r - 1) := by
      zify [show 1 ≤ r by omega]
      linarith
    rw [hdecomp, Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt (by omega), add_zero]

/-- Specialization of the bipartite regular remainder lower bound to Knödel graphs `knodelGraph n`:
if `n ≥ 6` is even and `n = 2j(⌊log₂ n⌋ + 1) + r` with `4 ≤ r < ⌊log₂ n⌋ + 1`, then
`2j + 1 < γ(W_n)` and `2j + 1 = (n + ⌊log₂ n⌋) / (⌊log₂ n⌋ + 1)`. -/
theorem two_mul_add_one_lt_dominationNumber_knodelGraph {n j r : ℕ}
    (hn : Even n) (hn6 : 6 ≤ n)
    (hdecomp : n = 2 * j * (Nat.log 2 n + 1) + r)
    (hr4 : 4 ≤ r) (hrk : r < Nat.log 2 n + 1) :
    2 * j + 1 < (knodelGraph n).dominationNumber ∧
      2 * j + 1 = (n + Nat.log 2 n) / (Nat.log 2 n + 1) := by
  have hk : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)
  have hreg : (knodelGraph n).IsRegularOfDegree (Nat.log 2 n) :=
    isRegularOfDegree_knodelGraph hn
  have hbip : (knodelGraph n).IsBipartite := isBipartite_knodelGraph hn
  simpa using two_mul_add_one_lt_dominationNumber_of_isRegularOfDegree_of_isBipartite
    (knodelGraph n) hk hreg hbip (by simpa using hdecomp) hr4 hrk

end BipartiteRegularObstructions

/-! ### 4. Half-Modulus Reduction and General Quarter Upper Bounds -/

section QuarterUpperBounds

private def halfEvenMap (M : ℕ) (u : Fin M) : Fin (2 * M) := ⟨2 * u.val, by omega⟩

private def halfOddMap (M : ℕ) (v : Fin M) : Fin (2 * M) := ⟨2 * v.val + 1, by omega⟩

private lemma halfEvenMap_injective (M : ℕ) : Function.Injective (halfEvenMap M) :=
  fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [halfEvenMap] at hv; omega)

private lemma halfOddMap_injective (M : ℕ) : Function.Injective (halfOddMap M) :=
  fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [halfOddMap] at hv; omega)

private lemma two_mul_add_one_modEq_two_mul {a b M : ℕ} (h : a ≡ b [MOD M]) :
    2 * a + 1 ≡ 2 * b + 1 [MOD 2 * M] := by
  rw [Nat.ModEq] at h ⊢
  conv_lhs => rw [← Nat.div_add_mod a M]
  conv_rhs => rw [← Nat.div_add_mod b M]
  rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 M, Nat.mul_add_mod]
  rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 M, Nat.mul_add_mod, h]

private lemma halfModulus_adj_step {M m : ℕ} {x y : Fin (2 * M)} {a b t : ℕ}
    (ht : t ∈ Finset.Icc 1 m) (hsum : x.val + y.val = 2 * (a + b) + 1)
    (hmod : a + b ≡ 2 ^ (t - 1) - 1 [MOD M]) :
    (generalKnodelGraph m (2 * M)).Adj x y := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp ht).1
  have hpow : 2 ^ (s + 1) - 1 = 2 * (2 ^ s - 1) + 1 := by
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    rw [Nat.pow_add, Nat.pow_one]
    omega
  have hmod2 : (x.val + y.val) % (2 * M) = (2 ^ (s + 1) - 1) % (2 * M) := by
    rw [hsum, hpow]
    exact two_mul_add_one_modEq_two_mul (by simpa using hmod)
  exact (generalKnodelGraph_adj_iff_of_even (even_two_mul M) x y).mpr ⟨s + 1, ht, hmod2⟩

/-- **Bipartite half-modulus reduction**: if `U, W ⊆ Fin M` satisfy the half-modulus covering
conditions with respect to exponents `t ∈ Finset.Icc 1 m`, then
`{2u | u ∈ U} ∪ {2v + 1 | v ∈ W}` is a dominating set of `generalKnodelGraph m (2 * M)` of
cardinality `U.card + W.card`. -/
theorem isDominatingSet_generalKnodelGraph_of_halfModulus {M m : ℕ}
    {U W : Finset (Fin M)}
    (hW : ∀ v : Fin M, v ∉ W →
      ∃ u ∈ U, ∃ t ∈ Finset.Icc 1 m, u.val + v.val ≡ 2 ^ (t - 1) - 1 [MOD M])
    (hU : ∀ u : Fin M, u ∉ U →
      ∃ v ∈ W, ∃ t ∈ Finset.Icc 1 m, u.val + v.val ≡ 2 ^ (t - 1) - 1 [MOD M]) :
    ∃ D : Finset (Fin (2 * M)),
      (generalKnodelGraph m (2 * M)).IsDominatingSet (D : Set (Fin (2 * M))) ∧
        D.card = U.card + W.card ∧
        ∀ x ∈ D, (∃ u ∈ U, x.val = 2 * u.val) ∨ (∃ v ∈ W, x.val = 2 * v.val + 1) := by
  let evenEmb : Fin M ↪ Fin (2 * M) := ⟨halfEvenMap M, halfEvenMap_injective M⟩
  let oddEmb : Fin M ↪ Fin (2 * M) := ⟨halfOddMap M, halfOddMap_injective M⟩
  let D : Finset (Fin (2 * M)) := U.map evenEmb ∪ W.map oddEmb
  have hdisj : Disjoint (U.map evenEmb) (W.map oddEmb) := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    rw [Finset.mem_map] at hxU hxW
    obtain ⟨u, _, rfl⟩ := hxU
    obtain ⟨v, _, hv⟩ := hxW
    have hval := congrArg Fin.val hv
    dsimp [evenEmb, oddEmb, halfEvenMap, halfOddMap] at hval
    omega
  refine ⟨D, isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hxD ↦ ?_, ?_,
    fun x hxD ↦ ?_⟩
  · have hxD' : x ∉ D := fun h ↦ hxD h
    rcases Nat.mod_two_eq_zero_or_one x.val with hpar | hpar
    · let u : Fin M := ⟨x.val / 2, by omega⟩
      have heven : evenEmb u = x := Fin.ext (by dsimp [evenEmb, halfEvenMap, u]; omega)
      have huU : u ∉ U := fun hu ↦
        hxD' (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, heven⟩))
      obtain ⟨v, hvW, t, ht, hmod⟩ := hU u huU
      refine ⟨oddEmb v, Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨v, hvW, rfl⟩)), ?_⟩
      exact halfModulus_adj_step ht (by dsimp [oddEmb, halfOddMap, u]; omega) hmod
    · let v : Fin M := ⟨x.val / 2, by omega⟩
      have hodd : oddEmb v = x := Fin.ext (by dsimp [oddEmb, halfOddMap, v]; omega)
      have hvW : v ∉ W := fun hv ↦
        hxD' (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v, hv, hodd⟩))
      obtain ⟨u, huU, t, ht, hmod⟩ := hW v hvW
      refine ⟨evenEmb u, Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨u, huU, rfl⟩)), ?_⟩
      exact halfModulus_adj_step ht (by dsimp [evenEmb, halfEvenMap, v]; omega) hmod
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  · simp only [D, evenEmb, oddEmb, halfEvenMap, halfOddMap, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hxD
    rcases hxD with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩

/-- Domination-number upper bound induced by the bipartite half-modulus reduction when
`m ≤ ⌊log₂(2M)⌋`. -/
theorem dominationNumber_knodelGraph_le_of_halfModulus {M m : ℕ}
    (hmlog : m ≤ Nat.log 2 (2 * M)) {U W : Finset (Fin M)}
    (hW : ∀ v : Fin M, v ∉ W →
      ∃ u ∈ U, ∃ t ∈ Finset.Icc 1 m, u.val + v.val ≡ 2 ^ (t - 1) - 1 [MOD M])
    (hU : ∀ u : Fin M, u ∉ U →
      ∃ v ∈ W, ∃ t ∈ Finset.Icc 1 m, u.val + v.val ≡ 2 ^ (t - 1) - 1 [MOD M]) :
    (knodelGraph (2 * M)).dominationNumber ≤ U.card + W.card := by
  obtain ⟨D, hD, hcard, -⟩ := isDominatingSet_generalKnodelGraph_of_halfModulus hW hU
  exact ((knodelGraph (2 * M)).dominationNumber_le_of_isDominatingSet
    (hD.of_le (generalKnodelGraph_le_knodelGraph hmlog))).trans_eq hcard

private def modFourFinset (M a len : ℕ) (hbound : ∀ k < len, 4 * k + a < M) : Finset (Fin M) :=
  (Finset.range len).attach.image fun k ↦ ⟨4 * k.1 + a, hbound k.1 (Finset.mem_range.mp k.2)⟩

private lemma card_modFourFinset (M a len : ℕ) (hbound : ∀ k < len, 4 * k + a < M) :
    (modFourFinset M a len hbound).card = len := by
  rw [modFourFinset, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by
    have hv := congrArg Fin.val h; dsimp at hv; omega)), Finset.card_attach, Finset.card_range]

private lemma mem_modFourFinset {M a len : ℕ} {hbound : ∀ k < len, 4 * k + a < M}
    {x : Fin M} :
    x ∈ modFourFinset M a len hbound ↔ ∃ k < len, x.val = 4 * k + a := by
  simp only [modFourFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  exact ⟨fun ⟨k, hk, hEq⟩ ↦ ⟨k, hk, congrArg Fin.val hEq.symm⟩,
    fun ⟨k, hk, hEq⟩ ↦ ⟨k, hk, Fin.ext hEq.symm⟩⟩

private lemma mk_mem_modFourFinset {M a len : ℕ} (hbound : ∀ k < len, 4 * k + a < M)
    (k : ℕ) (hk : k < len) :
    (⟨4 * k + a, hbound k hk⟩ : Fin M) ∈ modFourFinset M a len hbound :=
  mem_modFourFinset.mpr ⟨k, hk, rfl⟩

private lemma card_insert_modFourFinset {M a len x : ℕ} (hx : x < M)
    (hbound : ∀ k < len, 4 * k + a < M) (hmod : ∀ k < len, x ≠ 4 * k + a) :
    (insert (⟨x, hx⟩ : Fin M) (modFourFinset M a len hbound)).card = len + 1 := by
  rw [Finset.card_insert_of_notMem (by
    rw [mem_modFourFinset]
    rintro ⟨k, hk, h⟩
    exact hmod k hk (by simpa using h)), card_modFourFinset]

private lemma div_four_decomp (x : ℕ) : ∃ k r, x = 4 * k + r ∧ r < 4 :=
  ⟨x / 4, x % 4, (Nat.div_add_mod x 4).symm, Nat.mod_lt x (by decide)⟩

private lemma div_four_decomp_notMem {M a len : ℕ} {hbound : ∀ k < len, 4 * k + a < M}
    {x : Fin M} (hx : x ∉ modFourFinset M a len hbound) :
    ∃ k r, x.val = 4 * k + r ∧ r < 4 ∧ ∀ i < len, x.val ≠ 4 * i + a := by
  obtain ⟨k, r, hkr, hr4⟩ := div_four_decomp x.val
  exact ⟨k, r, hkr, hr4, fun i hi hEq ↦ hx (mem_modFourFinset.mpr ⟨i, hi, hEq⟩)⟩

private lemma modEq_or_of_eq {s M : ℕ} (h : s = 0 ∨ s = 1 ∨ s = 3) :
    s ≡ 0 [MOD M] ∨ s ≡ 1 [MOD M] ∨ s ≡ 3 [MOD M] := by
  rcases h with rfl | rfl | rfl <;> simp [Nat.ModEq]

private lemma mem_modFour_add_eq (M a len k v c : ℕ) (hk : k < len)
    {hbound : ∀ i < len, 4 * i + a < M}
    (hs : 4 * k + a + v = M + c) (hc : c = 0 ∨ c = 1 ∨ c = 3) :
    ∃ u ∈ modFourFinset M a len hbound,
      u.val + v ≡ 0 [MOD M] ∨ u.val + v ≡ 1 [MOD M] ∨ u.val + v ≡ 3 [MOD M] := by
  refine ⟨⟨4 * k + a, hbound k hk⟩, mk_mem_modFourFinset hbound k hk, ?_⟩
  simp only [Nat.ModEq]
  rw [hs, Nat.add_mod_left]
  exact modEq_or_of_eq hc

private lemma mem_modFour_add_eq' (M a len k u c : ℕ) (hk : k < len)
    {hbound : ∀ i < len, 4 * i + a < M}
    (hs : u + (4 * k + a) = M + c) (hc : c = 0 ∨ c = 1 ∨ c = 3) :
    ∃ v ∈ modFourFinset M a len hbound,
      u + v.val ≡ 0 [MOD M] ∨ u + v.val ≡ 1 [MOD M] ∨ u + v.val ≡ 3 [MOD M] := by
  simpa only [Nat.add_comm u] using
    mem_modFour_add_eq M a len k u c hk (by omega) hc

private lemma exists_t_icc_three_of_modEq_in {s M : ℕ}
    (hs : s ≡ 0 [MOD M] ∨ s ≡ 1 [MOD M] ∨ s ≡ 3 [MOD M]) :
    ∃ t ∈ Finset.Icc 1 3, s ≡ 2 ^ (t - 1) - 1 [MOD M] := by
  rcases hs with h0 | h1 | h3
  · exact ⟨1, by decide, by simpa using h0⟩
  · exact ⟨2, by decide, by simpa using h1⟩
  · exact ⟨3, by decide, by simpa using h3⟩

private lemma knodelGraph_dominationNumber_le_of_halfModulus_three {M : ℕ} (hM : 4 ≤ M)
    {U W : Finset (Fin M)}
    (hW : ∀ v : Fin M, v ∉ W →
      ∃ u ∈ U, u.val + v.val ≡ 0 [MOD M] ∨
        u.val + v.val ≡ 1 [MOD M] ∨ u.val + v.val ≡ 3 [MOD M])
    (hU : ∀ u : Fin M, u ∉ U →
      ∃ v ∈ W, u.val + v.val ≡ 0 [MOD M] ∨
        u.val + v.val ≡ 1 [MOD M] ∨ u.val + v.val ≡ 3 [MOD M]) :
    (knodelGraph (2 * M)).dominationNumber ≤ U.card + W.card := by
  have hm3 : 3 ≤ Nat.log 2 (2 * M) :=
    (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)
  exact dominationNumber_knodelGraph_le_of_halfModulus hm3
    (fun v hv ↦ let ⟨u, hu, hmod⟩ := hW v hv; ⟨u, hu, exists_t_icc_three_of_modEq_in hmod⟩)
    (fun u hu ↦ let ⟨v, hv, hmod⟩ := hU u hu; ⟨v, hv, exists_t_icc_three_of_modEq_in hmod⟩)

private lemma halfModulus_three_case0 (q : ℕ) (hq : 1 ≤ q) :
    (∀ v : Fin (4 * q), v ∉ modFourFinset (4 * q) 2 q (fun k hk ↦ by omega) →
      ∃ u ∈ modFourFinset (4 * q) 0 q (fun k hk ↦ by omega),
        u.val + v.val ≡ 0 [MOD 4 * q] ∨
          u.val + v.val ≡ 1 [MOD 4 * q] ∨ u.val + v.val ≡ 3 [MOD 4 * q]) ∧
    (∀ u : Fin (4 * q), u ∉ modFourFinset (4 * q) 0 q (fun k hk ↦ by omega) →
      ∃ v ∈ modFourFinset (4 * q) 2 q (fun k hk ↦ by omega),
        u.val + v.val ≡ 0 [MOD 4 * q] ∨
          u.val + v.val ≡ 1 [MOD 4 * q] ∨ u.val + v.val ≡ 3 [MOD 4 * q]) := by
  refine ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨k, r, hkr, hr4, hne⟩ := div_four_decomp_notMem hv
    have hr2 : r ≠ 2 := fun hr2 ↦ hne k (by omega) (by omega)
    have hr : r = 0 ∨ r = 1 ∨ r = 3 := by omega
    by_cases hk0 : k = 0
    · exact ⟨⟨0, by omega⟩, mk_mem_modFourFinset _ 0 (by omega), modEq_or_of_eq (by dsimp; omega)⟩
    · exact mem_modFour_add_eq (4 * q) 0 q (q - k) v.val r (by omega) (by omega) hr
  · obtain ⟨k, r, hkr, hr4, hne⟩ := div_four_decomp_notMem hu
    have hr0 : r ≠ 0 := fun hr0 ↦ hne k (by omega) (by omega)
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | hr23
    · by_cases hk0 : k = 0
      · exact ⟨⟨2, by omega⟩, mk_mem_modFourFinset _ 0 (by omega), modEq_or_of_eq (by dsimp; omega)⟩
      · exact mem_modFour_add_eq' (4 * q) 2 q (q - k) u.val 3 (by omega) (by omega) (by decide)
    · exact mem_modFour_add_eq' (4 * q) 2 q (q - 1 - k) u.val (r - 2) (by omega) (by omega)
        (by omega)

/-- For every `n ≥ 8` divisible by `8`, the modular residue set
`{x : Fin n | x.val % 8 = 0 ∨ x.val % 8 = 5}` is a dominating set of `knodelGraph n`. -/
theorem isDominatingSet_knodelGraph_mod_eight {n : ℕ} (hdvd : 8 ∣ n) (hn8 : 8 ≤ n) :
    (knodelGraph n).IsDominatingSet {x : Fin n | x.val % 8 = 0 ∨ x.val % 8 = 5} := by
  obtain ⟨q, rfl⟩ := hdvd
  have hm3 : 3 ≤ Nat.log 2 (8 * q) := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)
  obtain ⟨hW, hU⟩ := halfModulus_three_case0 q (by omega)
  obtain ⟨D, hD, -, hmem⟩ := isDominatingSet_generalKnodelGraph_of_halfModulus
    (fun v hv ↦ let ⟨u, hu, hmod⟩ := hW v hv; ⟨u, hu, exists_t_icc_three_of_modEq_in hmod⟩)
    (fun u hu ↦ let ⟨v, hv, hmod⟩ := hU u hu; ⟨v, hv, exists_t_icc_three_of_modEq_in hmod⟩)
  have hmemD : ∀ z : Fin (2 * (4 * q)), z ∈ D → z.val % 8 = 0 ∨ z.val % 8 = 5 := fun z hz ↦ by
    rcases hmem z hz with ⟨u, hu, _⟩ | ⟨v, hv, _⟩
    · obtain ⟨k, _, _⟩ := mem_modFourFinset.mp hu; omega
    · obtain ⟨k, _, _⟩ := mem_modFourFinset.mp hv; omega
  rw [isDominatingSet_iff]
  intro x
  let x' : Fin (2 * (4 * q)) := ⟨x.val, by omega⟩
  rcases isDominatingSet_iff.mp hD x' with hx'D | ⟨y', hy'D, hadj'⟩
  · exact Or.inl (hmemD x' hx'D)
  · obtain ⟨t, ht, hmod⟩ := (generalKnodelGraph_adj_iff_of_even (even_two_mul _) x' y').mp hadj'
    exact Or.inr ⟨⟨y'.val, by omega⟩, hmemD y' hy'D,
      (knodelGraph_adj_iff_of_even ⟨4 * q, by omega⟩ x _).mpr
        ⟨t, Finset.Icc_subset_Icc_right hm3 ht,
          by simpa [x', show 2 * (4 * q) = 8 * q by omega] using hmod⟩⟩

/-- **Exact quarter upper bound when `8 ∣ n`**: for every `n ≥ 8` divisible by `8`,
`γ(W_n) ≤ n / 4`. -/
theorem dominationNumber_knodelGraph_le_div_four_of_eight_dvd {n : ℕ}
    (hdvd : 8 ∣ n) (hn8 : 8 ≤ n) :
    (knodelGraph n).dominationNumber ≤ n / 4 := by
  obtain ⟨q, rfl⟩ := hdvd
  obtain ⟨hW, hU⟩ := halfModulus_three_case0 q (by omega)
  have hle := knodelGraph_dominationNumber_le_of_halfModulus_three (by omega : 4 ≤ 4 * q) hW hU
  rw [card_modFourFinset, card_modFourFinset] at hle
  rw [show 8 * q = 2 * (4 * q) by omega]; omega

private lemma halfModulus_three_case1 (q : ℕ) (hq : 1 ≤ q) :
    (∀ v : Fin (4 * q + 1), v ∉ modFourFinset (4 * q + 1) 3 q (fun j hj ↦ by omega) →
      ∃ u ∈ insert (⟨1, by omega⟩ : Fin (4 * q + 1))
          (modFourFinset (4 * q + 1) 4 q (fun k hk ↦ by omega)),
        u.val + v.val ≡ 0 [MOD 4 * q + 1] ∨
          u.val + v.val ≡ 1 [MOD 4 * q + 1] ∨ u.val + v.val ≡ 3 [MOD 4 * q + 1]) ∧
    (∀ u : Fin (4 * q + 1), u ∉ insert (⟨1, by omega⟩ : Fin (4 * q + 1))
        (modFourFinset (4 * q + 1) 4 q (fun k hk ↦ by omega)) →
      ∃ v ∈ modFourFinset (4 * q + 1) 3 q (fun j hj ↦ by omega),
        u.val + v.val ≡ 0 [MOD 4 * q + 1] ∨
          u.val + v.val ≡ 1 [MOD 4 * q + 1] ∨ u.val + v.val ≡ 3 [MOD 4 * q + 1]) := by
  refine ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨j, r, hjr, hr4, hne⟩ := div_four_decomp_notMem hv
    have hr3 : r ≠ 3 := fun hr3 ↦ hne j (by omega) (by omega)
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | hr12
    · by_cases hj0 : j = 0
      · exact ⟨⟨1, by omega⟩, Finset.mem_insert_self _ _, modEq_or_of_eq (by dsimp; omega)⟩
      · obtain ⟨u, hu, hmod⟩ :=
          mem_modFour_add_eq (4 * q + 1) 4 q (q - j) v.val 3 (by omega) (by omega) (by decide)
        exact ⟨u, Finset.mem_insert_of_mem hu, hmod⟩
    · obtain ⟨u, hu, hmod⟩ := mem_modFour_add_eq (4 * q + 1) 4 q (q - 1 - j) v.val (r - 1)
        (by omega) (by omega) (by omega)
      exact ⟨u, Finset.mem_insert_of_mem hu, hmod⟩
  · have hne1 : u.val ≠ 1 :=
      fun h ↦ hu ((Fin.ext h : u = ⟨1, by omega⟩) ▸ Finset.mem_insert_self _ _)
    obtain ⟨k, r, hkr, hr4, hne⟩ :=
      div_four_decomp_notMem (fun h ↦ hu (Finset.mem_insert_of_mem h))
    have hr0 : ¬ (1 ≤ k ∧ (r = 0)) := fun ⟨hk1, hr0⟩ ↦ hne (k - 1) (by omega) (by omega)
    by_cases hu0 : u.val = 0
    · exact ⟨⟨3, by omega⟩, mk_mem_modFourFinset _ 0 (by omega), modEq_or_of_eq (by dsimp; omega)⟩
    · rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | hr23
      · exact mem_modFour_add_eq' (4 * q + 1) 3 q (q - k) u.val 3 (by omega) (by omega) (by decide)
      · exact mem_modFour_add_eq' (4 * q + 1) 3 q (q - 1 - k) u.val (r - 2) (by omega) (by omega)
          (by omega)

private lemma halfModulus_three_case2 (q : ℕ) (hq : 1 ≤ q) :
    ∀ v : Fin (4 * q + 2), v ∉ modFourFinset (4 * q + 2) 0 (q + 1) (fun k hk ↦ by omega) →
      ∃ u ∈ modFourFinset (4 * q + 2) 0 (q + 1) (fun k hk ↦ by omega),
        u.val + v.val ≡ 0 [MOD 4 * q + 2] ∨
          u.val + v.val ≡ 1 [MOD 4 * q + 2] ∨ u.val + v.val ≡ 3 [MOD 4 * q + 2] := by
  intro v hv
  obtain ⟨k, r, hkr, hr4, hne⟩ := div_four_decomp_notMem hv
  have hr0 : r ≠ 0 := fun hr0 ↦ hne k (by omega) (by omega)
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | hr23
  · by_cases hk0 : k = 0
    · exact ⟨⟨0, by omega⟩, mk_mem_modFourFinset _ 0 (by omega), modEq_or_of_eq (by dsimp; omega)⟩
    · exact mem_modFour_add_eq (4 * q + 2) 0 (q + 1) (q + 1 - k) v.val 3 (by omega) (by omega)
        (by decide)
  · exact mem_modFour_add_eq (4 * q + 2) 0 (q + 1) (q - k) v.val (r - 2) (by omega) (by omega)
      (by omega)

private lemma halfModulus_three_case3 (q : ℕ) (hq : 1 ≤ q) :
    (∀ v : Fin (4 * q + 3), v ∉ insert (⟨2, by omega⟩ : Fin (4 * q + 3))
        (modFourFinset (4 * q + 3) 5 q (fun j hj ↦ by omega)) →
      ∃ u ∈ modFourFinset (4 * q + 3) 0 (q + 1) (fun k hk ↦ by omega),
        u.val + v.val ≡ 0 [MOD 4 * q + 3] ∨
          u.val + v.val ≡ 1 [MOD 4 * q + 3] ∨ u.val + v.val ≡ 3 [MOD 4 * q + 3]) ∧
    (∀ u : Fin (4 * q + 3), u ∉ modFourFinset (4 * q + 3) 0 (q + 1) (fun k hk ↦ by omega) →
      ∃ v ∈ insert (⟨2, by omega⟩ : Fin (4 * q + 3))
          (modFourFinset (4 * q + 3) 5 q (fun j hj ↦ by omega)),
        u.val + v.val ≡ 0 [MOD 4 * q + 3] ∨
          u.val + v.val ≡ 1 [MOD 4 * q + 3] ∨ u.val + v.val ≡ 3 [MOD 4 * q + 3]) := by
  refine ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩
  · have hne2 : v.val ≠ 2 :=
      fun h ↦ hv ((Fin.ext h : v = ⟨2, by omega⟩) ▸ Finset.mem_insert_self _ _)
    obtain ⟨j, r, hjr, hr4, hne⟩ :=
      div_four_decomp_notMem (fun h ↦ hv (Finset.mem_insert_of_mem h))
    have hr1 : ¬ (1 ≤ j ∧ (r = 1)) := fun ⟨hj1, hr1⟩ ↦ hne (j - 1) (by omega) (by omega)
    have hr20 : ¬ (j = 0 ∧ (r = 2)) := fun ⟨hj0, hr2⟩ ↦ hne2 (by omega)
    rcases Nat.lt_trichotomy r 2 with hrlt | rfl | hrgt
    · by_cases hj0 : j = 0
      · exact ⟨⟨0, by omega⟩, mk_mem_modFourFinset _ 0 (by omega), modEq_or_of_eq (by dsimp; omega)⟩
      · obtain rfl : r = 0 := by omega
        exact mem_modFour_add_eq (4 * q + 3) 0 (q + 1) (q + 1 - j) v.val 1 (by omega) (by omega)
          (by decide)
    · exact mem_modFour_add_eq (4 * q + 3) 0 (q + 1) (q + 1 - j) v.val 3 (by omega) (by omega)
        (by decide)
    · exact mem_modFour_add_eq (4 * q + 3) 0 (q + 1) (q - j) v.val 0 (by omega) (by omega)
        (by decide)
  · obtain ⟨k, r, hkr, hr4, hne⟩ := div_four_decomp_notMem hu
    have hr0 : r ≠ 0 := fun hr0 ↦ hne k (by omega) (by omega)
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | hr23
    · by_cases hk0 : k = 0
      · exact ⟨⟨2, by omega⟩, Finset.mem_insert_self _ _, modEq_or_of_eq (by dsimp; omega)⟩
      · obtain ⟨v, hv, hmod⟩ :=
          mem_modFour_add_eq' (4 * q + 3) 5 q (q - k) u.val 3 (by omega) (by omega) (by decide)
        exact ⟨v, Finset.mem_insert_of_mem hv, hmod⟩
    · by_cases hkq : k = q
      · refine ⟨⟨2, by omega⟩, Finset.mem_insert_self _ _, ?_⟩
        simp only [Nat.ModEq]
        rw [show u.val + (⟨2, by omega⟩ : Fin (4 * q + 3)).val = (4 * q + 3) + 1 by dsimp; omega,
          Nat.add_mod_left]
        exact modEq_or_of_eq (by decide)
      · obtain ⟨v, hv, hmod⟩ := mem_modFour_add_eq' (4 * q + 3) 5 q (q - 1 - k) u.val (r - 2)
          (by omega) (by omega) (by omega)
        exact ⟨v, Finset.mem_insert_of_mem hv, hmod⟩

/-- **General quarter-plus-one upper bound**: for every even `n ≥ 6`, `γ(W_n) ≤ n / 4 + 1`. -/
theorem dominationNumber_knodelGraph_le_div_four_add_one {n : ℕ} (hn : Even n) (hn6 : 6 ≤ n) :
    (knodelGraph n).dominationNumber ≤ n / 4 + 1 := by
  by_cases hn6_eq : n = 6
  · subst hn6_eq; rw [knodelGraph_six_dominationNumber]
  · obtain ⟨M, rfl⟩ := even_iff_two_dvd.mp hn
    have hM4 : 4 ≤ M := by omega
    rcases (by omega : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3) with
      hr0 | hr1 | hr2 | hr3
    · obtain ⟨q, rfl⟩ : ∃ q, M = 4 * q := ⟨M / 4, by omega⟩
      obtain ⟨hW, hU⟩ := halfModulus_three_case0 q (by omega)
      have hle := knodelGraph_dominationNumber_le_of_halfModulus_three (by omega : 4 ≤ 4 * q) hW hU
      rw [card_modFourFinset, card_modFourFinset] at hle; omega
    · obtain ⟨q, rfl⟩ : ∃ q, M = 4 * q + 1 := ⟨M / 4, by omega⟩
      obtain ⟨hW, hU⟩ := halfModulus_three_case1 q (by omega)
      have hle := knodelGraph_dominationNumber_le_of_halfModulus_three (by omega) hW hU
      rw [card_insert_modFourFinset (by omega) _ (fun k _ ↦ by omega), card_modFourFinset] at hle
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, M = 4 * q + 2 := ⟨M / 4, by omega⟩
      have hZ := halfModulus_three_case2 q (by omega)
      have hle := knodelGraph_dominationNumber_le_of_halfModulus_three (by omega) hZ
        (fun u hu ↦ let ⟨v, hv, hmod⟩ := hZ u hu; ⟨v, hv, Nat.add_comm v.val u.val ▸ hmod⟩)
      rw [card_modFourFinset] at hle; omega
    · obtain ⟨q, rfl⟩ : ∃ q, M = 4 * q + 3 := ⟨M / 4, by omega⟩
      obtain ⟨hW, hU⟩ := halfModulus_three_case3 q (by omega)
      have hle := knodelGraph_dominationNumber_le_of_halfModulus_three (by omega) hW hU
      rw [card_modFourFinset, card_insert_modFourFinset (by omega) _ (fun j _ ↦ by omega)] at hle
      omega

/-- Exact domination number `γ(W_{10}) = 3`, showing tightness of the quarter-plus-one upper
bound at `n = 10`. -/
theorem knodelGraph_ten_dominationNumber : (knodelGraph 10).dominationNumber = 3 := by
  have hge := ceil_div_log_le_dominationNumber_knodelGraph (by decide : Even 10)
  have hle := dominationNumber_knodelGraph_le_div_four_add_one (by decide : Even 10) (by decide)
  have hlog : Nat.log 2 10 = 3 := by decide
  rw [hlog] at hge; omega

/-- Exact domination number `γ(W_{16}) = 4`, showing tightness of both Berge's lower bound and the
`8 ∣ n` quarter upper bound at `n = 16`. -/
theorem knodelGraph_sixteen_dominationNumber : (knodelGraph 16).dominationNumber = 4 := by
  have hge := ceil_div_log_le_dominationNumber_knodelGraph (by decide : Even 16)
  have hle := dominationNumber_knodelGraph_le_div_four_of_eight_dvd
    (n := 16) (by decide) (by decide)
  have hlog : Nat.log 2 16 = 4 := by decide
  rw [hlog] at hge; omega

/-- Exact domination number `γ(W_{24}) = 6`, combining the bipartite regular remainder lower bound
(`5 < γ(W_{24})`) with the `8 ∣ n` quarter upper bound (`γ(W_{24}) ≤ 6`). -/
theorem knodelGraph_twentyfour_dominationNumber : (knodelGraph 24).dominationNumber = 6 := by
  have hlog : Nat.log 2 24 = 4 := by decide
  have hlt := (two_mul_add_one_lt_dominationNumber_knodelGraph (j := 2) (by decide : Even 24)
    (by decide) (by rw [hlog]) (by decide : 4 ≤ 4) (by rw [hlog]; decide)).1
  have hle := dominationNumber_knodelGraph_le_div_four_of_eight_dvd
    (n := 24) (by decide) (by decide)
  omega

end QuarterUpperBounds

end SimpleGraph
