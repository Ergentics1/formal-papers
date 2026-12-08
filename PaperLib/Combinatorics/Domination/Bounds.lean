module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import PaperLib.Combinatorics.SimpleGraph.Irredundance.Basic
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Extremal Domination Bounds, Private Neighbors, and Self-Centered Complements

Reusable combinatorics on canonical Mathlib `SimpleGraph` carriers extending
`PaperLib.Combinatorics.Domination.Basic` (together with
`PaperLib.Combinatorics.SimpleGraph.Irredundance.Basic`,
`PaperLib.Combinatorics.Domination.SuperDominationGallai`,
`PaperLib.Combinatorics.VertexSpan.Metric`, and
`PaperLib.Combinatorics.SimpleGraph.WienerIndex`)
with Ore's minimal dominating set private-neighbor characterization, classical extremal domination
bounds (edgeless equality, Ore, Berge–Walikar, Brigham–Chinn–Dutton, and the Jaeger–Payan
complement product inequality $\gamma(G)\,\gamma(\overline{G}) \le |V(G)|$), and complementary
self-centered graphs $\mathrm{SCC}(t)$.

## Main declarations

- **Private neighbors and Ore's minimal dominating set theorem**:
  `SimpleGraph.isMinimalDominatingSet_of_dominationNumber`,
  `SimpleGraph.isMinimalDominatingSet_iff_forall_privateNeighborSet_nonempty`,
  `SimpleGraph.extPrivateNeighborSet_nonempty_of_isMinimalDominatingSet`.
- **Classical and extremal domination bounds**:
  `SimpleGraph.dominationNumber_eq_card_iff_eq_bot`, `SimpleGraph.two_mul_dominationNumber_le_card`,
  `SimpleGraph.dominationNumber_le_card_sub_maxDegree`,
  `SimpleGraph.ediam_le_two_of_three_le_compl_dominationNumber`,
  `SimpleGraph.connected_of_three_le_compl_dominationNumber`,
  `SimpleGraph.diam_le_two_of_three_le_compl_dominationNumber`,
  `SimpleGraph.dominationNumber_mul_compl_le_card`.
- **Complementary self-centered graphs**:
  `SimpleGraph.IsCompSelfCentered`, `SimpleGraph.isCompSelfCentered_def`,
  `SimpleGraph.isCompSelfCentered_iff`, `SimpleGraph.IsCompSelfCentered.isSelfCentered`,
  `SimpleGraph.isCompSelfCentered_iff_connected_toNat`, `SimpleGraph.IsCompSelfCentered.compl`,
  `SimpleGraph.IsCompSelfCentered.congr`.
- **Nontrivial witnesses**: `SimpleGraph.isCompSelfCentered_cycleGraph_five`,
  `SimpleGraph.not_isCompSelfCentered_top_fin_three`,
  `SimpleGraph.not_isCompSelfCentered_bot_fin_three`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Ore's Minimal Dominating Set Characterization -/

section PrivateNeighbors

variable {V : Type*}

/-- Every dominating finset of minimum cardinality `G.dominationNumber` is minimal dominating. -/
theorem isMinimalDominatingSet_of_dominationNumber [Fintype V] {G : SimpleGraph V}
    {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) (hcard : D.card = G.dominationNumber) :
    PaperLib.SimpleGraph.IsMinimalDominatingSet G (D : Set V) := by
  classical
  rw [PaperLib.SimpleGraph.isMinimalDominatingSet_iff_not_sdiff]
  refine ⟨hD, fun v hv hdel ↦ ?_⟩
  have hvD : v ∈ D := Finset.mem_coe.mp hv
  have hsub : ((D.erase v : Finset V) : Set V) = (D : Set V) \ {v} := by simp
  have hle := G.dominationNumber_le_of_isDominatingSet (hsub ▸ hdel)
  have hlt := Finset.card_erase_lt_of_mem hvD
  omega

/-- **Ore's minimal dominating set theorem**: a dominating set `D` of `G` is minimal dominating
if and only if every vertex `v ∈ D` has at least one private neighbor with respect to `D`. -/
theorem isMinimalDominatingSet_iff_forall_privateNeighborSet_nonempty {G : SimpleGraph V}
    {D : Set V} (hD : G.IsDominatingSet D) :
    PaperLib.SimpleGraph.IsMinimalDominatingSet G D ↔
      ∀ v ∈ D, (PaperLib.SimpleGraph.privateNeighborSet G v D).Nonempty := by
  rw [PaperLib.SimpleGraph.isMinimalDominatingSet_iff_not_sdiff]
  refine ⟨fun ⟨_, hmin⟩ v hv ↦ ?_, fun hpn ↦ ⟨hD, fun v hv hdel ↦ ?_⟩⟩
  · have hndel := hmin v hv
    rw [isDominatingSet_iff] at hndel
    push Not at hndel
    obtain ⟨w, hw_not, hno_adj⟩ := hndel
    refine ⟨w, (PaperLib.SimpleGraph.mem_privateNeighborSet G v w D).mpr
      ⟨?_, fun hwD ↦ ?_, fun u hu huv ↦ ?_⟩⟩
    · by_cases hwv : w = v
      · exact Or.inl hwv
      · obtain ⟨z, hzD, hadj⟩ :=
          (isDominatingSet_iff.mp hD w).resolve_left fun hmem ↦ hw_not ⟨hmem, hwv⟩
        by_cases hzv : z = v
        · exact Or.inr (hzv ▸ hadj.symm)
        · exact absurd hadj (hno_adj z ⟨hzD, hzv⟩)
    · by_contra hwv
      exact hw_not ⟨hwD, hwv⟩
    · exact fun hadj ↦ hno_adj u ⟨hu, huv⟩ hadj.symm
  · obtain ⟨w, hw⟩ := hpn v hv
    rw [PaperLib.SimpleGraph.mem_privateNeighborSet] at hw
    by_cases hw_diff : w ∈ D \ {v}
    · exact hw_diff.2 (hw.2.1 hw_diff.1)
    · obtain ⟨u, hu_diff, hadj⟩ := (isDominatingSet_iff.mp hdel w).resolve_left hw_diff
      exact hw.2.2 u hu_diff.1 hu_diff.2 hadj.symm

/-- If `D` is a minimal dominating set of `G` and `v ∈ D` has a neighbor in `D`, then `v` has at
least one external private neighbor outside `D`. -/
theorem extPrivateNeighborSet_nonempty_of_isMinimalDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : PaperLib.SimpleGraph.IsMinimalDominatingSet G D) {v : V} (hv : v ∈ D)
    (hadj : ∃ u ∈ D, G.Adj v u) :
    (PaperLib.SimpleGraph.extPrivateNeighborSet G v D).Nonempty := by
  obtain ⟨w, hw⟩ :=
    (isMinimalDominatingSet_iff_forall_privateNeighborSet_nonempty hD.1).mp hD v hv
  obtain ⟨u, huD, hvu⟩ := hadj
  exact ⟨w, PaperLib.SimpleGraph.mem_extPrivateNeighborSet_of_adj huD hvu hw⟩

end PrivateNeighbors

/-! ### 2. Elementary Bounds, Diameter Bound, and Jaeger–Payan Inequality -/

section DominationBounds

variable {V : Type*}

private lemma exists_not_adj_of_card_lt [Fintype V] (G : SimpleGraph V) {S : Finset V}
    (hS : S.card < G.dominationNumber) : ∃ w : V, w ∉ S ∧ ∀ x ∈ S, ¬ G.Adj w x := by
  have hndom : ¬ G.IsDominatingSet (S : Set V) := fun hdom ↦
    Nat.not_lt_of_ge (G.dominationNumber_le_of_isDominatingSet hdom) hS
  rw [isDominatingSet_iff] at hndom
  push Not at hndom
  exact hndom

private lemma adj_of_not_compl_adj {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    (hn : ¬ Gᶜ.Adj u v) : G.Adj u v := by
  by_contra h; exact hn ⟨hne, h⟩

/-- A finite graph has domination number equal to its vertex count if and only if it is edgeless.
-/
theorem dominationNumber_eq_card_iff_eq_bot [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber = Fintype.card V ↔ G = ⊥ := by
  classical
  refine ⟨fun hcard ↦ ?_, fun hbot ↦ ?_⟩
  · by_contra hne
    have hex : ∃ u v : V, G.Adj u v := by
      by_contra hno; push Not at hno
      exact hne (SimpleGraph.ext (funext₂ fun u v ↦ propext (iff_false_intro (hno u v))))
    obtain ⟨u, v, huv⟩ := hex
    let S : Finset V := Finset.univ.erase u
    have hS : G.IsDominatingSet (S : Set V) := by
      refine isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ ?_
      have hwu : w = u := by
        by_contra hne_u
        exact hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_u, Finset.mem_univ w⟩))
      subst hwu
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩), huv⟩
    have hle := G.dominationNumber_le_of_isDominatingSet hS
    have hScard : S.card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  · subst hbot; exact dominationNumber_bot

/-- **Ore's theorem (1962)**: every finite graph without isolated vertices satisfies
$2\,\gamma(G) \le |V(G)|$. -/
theorem two_mul_dominationNumber_le_card [Fintype V] {G : SimpleGraph V}
    (h : ∀ v : V, ∃ u : V, G.Adj v u) : 2 * G.dominationNumber ≤ Fintype.card V :=
  ((G.isIsolateFree_iff).mpr h).two_mul_dominationNumber_le_card

/-- **Berge–Walikar upper bound**: every finite graph satisfies
$\gamma(G) \le |V(G)| - \Delta(G)$. -/
theorem dominationNumber_le_card_sub_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.dominationNumber ≤ Fintype.card V - G.maxDegree := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    let S : Finset V := Finset.univ \ G.neighborFinset v
    have hvS : v ∈ (S : Set V) := Finset.mem_coe.mpr
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, G.notMem_neighborFinset_self v⟩)
    have hS : G.IsDominatingSet (S : Set V) := by
      refine isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_
      have huN : u ∈ G.neighborFinset v := by
        by_contra hu_not
        exact hu (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩))
      exact ⟨v, hvS, ((G.mem_neighborFinset v u).mp huN).symm⟩
    have hcard : S.card = Fintype.card V - G.maxDegree := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        G.card_neighborFinset_eq_degree v, ← hv]
    exact (G.dominationNumber_le_of_isDominatingSet hS).trans_eq hcard

/-- **Brigham–Chinn–Dutton (1988)**: if $3 \le \gamma(\overline{G})$, then `G` has extended
diameter at most `2`. -/
theorem ediam_le_two_of_three_le_compl_dominationNumber [Fintype V] {G : SimpleGraph V}
    (h : 3 ≤ Gᶜ.dominationNumber) : G.ediam ≤ 2 := by
  classical
  refine ediam_le_of_edist_le fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · rw [edist_eq_one_iff_adj.mpr hadj]; decide
    · obtain ⟨w, hwS, hno⟩ := exists_not_adj_of_card_lt Gᶜ
        (lt_of_le_of_lt (Finset.card_le_two (a := u) (b := v)) h)
      have huw := adj_of_not_compl_adj (fun heq ↦ hwS (by simp [heq]))
        fun hc ↦ hno u (by simp) hc.symm
      have hvw := adj_of_not_compl_adj (fun heq ↦ hwS (by simp [heq]))
        fun hc ↦ hno v (by simp) hc.symm
      exact (edist_le (Walk.cons huw (Walk.cons hvw.symm Walk.nil))).trans_eq (by simp)

/-- If $3 \le \gamma(\overline{G})$, then `G` is connected. -/
theorem connected_of_three_le_compl_dominationNumber [Fintype V] {G : SimpleGraph V}
    (h : 3 ≤ Gᶜ.dominationNumber) : G.Connected := by
  have hpos : 0 < Fintype.card V := lt_of_lt_of_le (by decide) (h.trans Gᶜ.dominationNumber_le_card)
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  exact G.connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (ediam_le_two_of_three_le_compl_dominationNumber h))

/-- If $3 \le \gamma(\overline{G})$, then `G` has diameter at most `2`. -/
theorem diam_le_two_of_three_le_compl_dominationNumber [Fintype V] {G : SimpleGraph V}
    (h : 3 ≤ Gᶜ.dominationNumber) : G.diam ≤ 2 :=
  ENat.toNat_le_of_le_natCast (ediam_le_two_of_three_le_compl_dominationNumber h)

/-! #### Jaeger–Payan Complement Product Theorem -/

private lemma exists_finset_cover_of_card_le_mul :
    ∀ t : ℕ, ∀ {m : ℕ}, 1 ≤ m → ∀ A : Finset V, A.card ≤ m * t →
      ∃ ℱ : Finset (Finset V), ℱ.card ≤ t ∧
        (∀ S ∈ ℱ, S.Nonempty ∧ S ⊆ A ∧ S.card ≤ m) ∧
        ∀ w ∈ A, ∃ S ∈ ℱ, w ∈ S
  | 0, _, _, A, hcard => by
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hA
    exact ⟨∅, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | t + 1, m, hm, A, hcard => by
    classical
    by_cases hle : A.card ≤ m
    · by_cases hne : A.Nonempty
      · refine ⟨{A}, by simp, fun S hS ↦ ?_, fun w hw ↦ ⟨A, Finset.mem_singleton_self A, hw⟩⟩
        rw [Finset.mem_singleton.mp hS]; exact ⟨hne, Finset.Subset.rfl, hle⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
        exact ⟨∅, Nat.zero_le _, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
          fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    · obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq (le_of_not_ge hle)
      have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ hm)
      have hA' : (A \ S).card ≤ m * t := by
        rw [Finset.card_sdiff_of_subset hSA, hScard]; rw [Nat.mul_succ] at hcard; omega
      obtain ⟨ℱ', hℱ'card, hℱ'prop, hℱ'cov⟩ :=
        exists_finset_cover_of_card_le_mul t hm (A \ S) hA'
      refine ⟨insert S ℱ',
        (Finset.card_insert_le S ℱ').trans (Nat.add_le_add_right hℱ'card 1),
        fun T hT ↦ ?_, fun w hw ↦ ?_⟩
      · rcases Finset.mem_insert.mp hT with rfl | hT'
        · exact ⟨hSne, hSA, hScard.le⟩
        · obtain ⟨hne, hsub, hc⟩ := hℱ'prop T hT'
          exact ⟨hne, hsub.trans Finset.sdiff_subset, hc⟩
      · by_cases hwS : w ∈ S
        · exact ⟨S, Finset.mem_insert_self S ℱ', hwS⟩
        · obtain ⟨T, hT', hwT⟩ := hℱ'cov w (Finset.mem_sdiff.mpr ⟨hw, hwS⟩)
          exact ⟨T, Finset.mem_insert_of_mem hT', hwT⟩

private lemma core_degree_bound [Fintype V] (G : SimpleGraph V)
    (hr : 2 ≤ G.dominationNumber) (hk : 2 ≤ Gᶜ.dominationNumber) (u : V) :
    (G.dominationNumber - 1) * (Gᶜ.dominationNumber - 2) + 1 ≤ (G.neighborSet u).ncard := by
  classical
  rw [G.ncard_neighborSet]
  by_contra hlt
  set A := G.neighborFinset u
  have hAcard : A.card ≤ (G.dominationNumber - 1) * (Gᶜ.dominationNumber - 2) := by
    rw [G.card_neighborFinset_eq_degree u]; omega
  obtain ⟨ℱ, hℱcard, hℱprop, hℱcov⟩ :=
    exists_finset_cover_of_card_le_mul (Gᶜ.dominationNumber - 2) (by omega) A hAcard
  have hmiss : ∀ S : ℱ, ∃ z : V, z ∉ S.1 ∧ ∀ x ∈ S.1, ¬ G.Adj z x := fun S ↦
    exists_not_adj_of_card_lt G (lt_of_le_of_lt (hℱprop S.1 S.2).2.2 (by omega))
  choose z hz using hmiss
  set T : Finset V := insert u (ℱ.attach.image fun S ↦ z S)
  have hT_le : T.card ≤ 1 + ℱ.card := calc
    T.card ≤ (ℱ.attach.image fun S ↦ z S).card + 1 := Finset.card_insert_le _ _
    _ ≤ ℱ.attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = 1 + ℱ.card := by rw [Finset.card_attach, add_comm]
  obtain ⟨w, hwT, hno⟩ := exists_not_adj_of_card_lt Gᶜ (by omega : T.card < Gᶜ.dominationNumber)
  have huw := adj_of_not_compl_adj (fun heq ↦ hwT (by simp [T, heq]))
    fun hc ↦ hno u (Finset.mem_insert_self u _) hc.symm
  obtain ⟨S, hS, hwS⟩ := hℱcov w ((G.mem_neighborFinset u w).mpr huw)
  have hzT : z ⟨S, hS⟩ ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_attach ℱ ⟨S, hS⟩))
  have hadj_zw := adj_of_not_compl_adj (fun heq ↦ hwT (by rwa [← heq]))
    fun hc ↦ hno (z ⟨S, hS⟩) hzT hc.symm
  exact (hz ⟨S, hS⟩).2 w hwS hadj_zw

private lemma jaeger_payan_four_le [Fintype V] (G : SimpleGraph V)
    (hr : 4 ≤ G.dominationNumber) (hk : 4 ≤ Gᶜ.dominationNumber) :
    G.dominationNumber * Gᶜ.dominationNumber ≤ Fintype.card V := by
  classical
  have hpos : 0 < Fintype.card V :=
    lt_of_lt_of_le (by decide) (hr.trans G.dominationNumber_le_card)
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hpos
  have hdegG : ∀ v : V,
      (G.dominationNumber - 1) * (Gᶜ.dominationNumber - 2) + 1 ≤ G.degree v := fun v ↦ by
    have h := core_degree_bound G (by omega) (by omega) v
    rwa [G.ncard_neighborSet] at h
  have hdegC : ∀ v : V,
      (Gᶜ.dominationNumber - 1) * (G.dominationNumber - 2) + 1 ≤ Gᶜ.degree v := fun v ↦ by
    have h := core_degree_bound Gᶜ (by omega) (by simpa [compl_compl] using by omega) v
    simpa [Gᶜ.ncard_neighborSet, compl_compl] using h
  have hcompl : ∀ v : V, G.degree v + Gᶜ.degree v + 1 = Fintype.card V := fun v ↦ by
    have hlt := G.degree_lt_card_verts v; have hdc := G.degree_compl (v := v); omega
  let a := G.dominationNumber - 4
  let b := Gᶜ.dominationNumber - 4
  have ha : G.dominationNumber = a + 4 := by omega
  have hb : Gᶜ.dominationNumber = b + 4 := by omega
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨ha0, hb0⟩ := hab
    have hr4 : G.dominationNumber = 4 := by omega
    have hk4 : Gᶜ.dominationNumber = 4 := by omega
    rw [hr4, hk4]
    by_contra hlt
    have hn15 : Fintype.card V = 15 := by
      have h1 := hdegG u; have h2 := hdegC u; have h3 := hcompl u; rw [hr4, hk4] at h1 h2; omega
    have hreg : ∀ v : V, G.degree v = 7 := fun v ↦ by
      have h1 := hdegG v; have h2 := hdegC v; have h3 := hcompl v; rw [hr4, hk4] at h1 h2; omega
    have hsum : ∑ _v : V, 7 = 2 * G.edgeFinset.card := by
      simpa [hreg] using G.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_const, Finset.card_univ, hn15, smul_eq_mul] at hsum
    omega
  · have h1 := hdegG u; have h2 := hdegC u; have h3 := hcompl u
    rw [ha, hb] at h1 h2 ⊢
    have h1' : (a + 3) * (b + 2) + 1 ≤ G.degree u := by simpa using h1
    have h2' : (b + 3) * (a + 2) + 1 ≤ Gᶜ.degree u := by simpa using h2
    have hge1 : 1 ≤ a ∨ 1 ≤ b := by omega
    rcases hge1 with ha1 | hb1 <;> nlinarith

private lemma jaeger_payan_three_sublemma_a [Fintype V] (G : SimpleGraph V)
    (hr : G.dominationNumber = 3) (hk : 3 ≤ Gᶜ.dominationNumber)
    (hn : Fintype.card V < 3 * Gᶜ.dominationNumber)
    (u : V) (hu : (Gᶜ.neighborSet u).ncard = Gᶜ.dominationNumber) : False := by
  classical
  set R := Gᶜ.neighborFinset u
  set A := G.neighborFinset u
  have hRcard : R.card = Gᶜ.dominationNumber := by
    rw [Gᶜ.card_neighborFinset_eq_degree, ← Gᶜ.ncard_neighborSet, hu]
  have hAcard : A.card ≤ 2 * Gᶜ.dominationNumber - 2 := by
    have hcompl := G.degree_compl (v := u); have hlt := G.degree_lt_card_verts u
    have hRdeg : Gᶜ.degree u = Gᶜ.dominationNumber := by simpa [Gᶜ.ncard_neighborSet] using hu
    have hAdeg : A.card = G.degree u := G.card_neighborFinset_eq_degree u
    omega
  have hpart : ∀ v : V, v = u ∨ v ∈ A ∨ v ∈ R := fun v ↦ by
    by_cases hvu : v = u
    · exact Or.inl hvu
    · by_cases hadj : G.Adj u v
      · exact Or.inr (Or.inl ((G.mem_neighborFinset u v).mpr hadj))
      · exact Or.inr (Or.inr ((Gᶜ.mem_neighborFinset u v).mpr ⟨Ne.symm hvu, hadj⟩))
  have hp_exists : ∀ x : R, ∃ z ∈ A, z ≠ x.1 ∧ ¬ G.Adj x.1 z ∧ ∀ y ∈ R, y ≠ x.1 → G.Adj z y := by
    intro ⟨x, hxR⟩
    have hcard_lt : (R.erase x).card < Gᶜ.dominationNumber := by
      rw [Finset.card_erase_of_mem hxR, hRcard]; omega
    obtain ⟨z, hz_not, hno_c⟩ := exists_not_adj_of_card_lt Gᶜ hcard_lt
    have hzu : z ≠ u := fun hzu' ↦ by
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxR, hRcard]; omega)
      exact hno_c y hy (hzu' ▸ (Gᶜ.mem_neighborFinset u y).mp (Finset.mem_erase.mp hy).2)
    have h2lt : ({u, z} : Finset V).card < G.dominationNumber := by
      rw [hr]; exact lt_of_le_of_lt Finset.card_le_two (by decide)
    obtain ⟨w, hw_not, hno_g⟩ := exists_not_adj_of_card_lt G h2lt
    have hwu : w ≠ u := fun h ↦ hw_not (by simp [h])
    have hwz : w ≠ z := fun h ↦ hw_not (by simp [h])
    have hwR : w ∈ R := (Gᶜ.mem_neighborFinset u w).mpr
      ⟨hwu.symm, fun h ↦ hno_g u (by simp) h.symm⟩
    have hwx : w = x := by
      by_contra hne
      exact hno_c w (Finset.mem_erase.mpr ⟨hne, hwR⟩) ⟨hwz.symm, fun h ↦ hno_g z (by simp) h.symm⟩
    have hzR : z ∉ R := fun hzR' ↦ hz_not (Finset.mem_erase.mpr ⟨hwx ▸ hwz.symm, hzR'⟩)
    have hzA : z ∈ A := by
      rcases hpart z with rfl | hzA | hzR'
      · exact absurd rfl hzu
      · exact hzA
      · exact absurd hzR' hzR
    refine ⟨z, hzA, hwx ▸ hwz.symm, fun h ↦ hno_g z (by simp) (hwx ▸ h), fun y hyR hyx ↦ ?_⟩
    have hy_er := Finset.mem_erase.mpr ⟨hyx, hyR⟩
    exact adj_of_not_compl_adj (fun heq ↦ hz_not (heq ▸ hy_er)) (hno_c y hy_er)
  choose p hpA hpne hpnadj hpadj using hp_exists
  have hp_inj : Function.Injective p := fun x₁ x₂ heq ↦ by
    by_contra hne
    have hx_ne : x₂.1 ≠ x₁.1 := fun h ↦ hne (Subtype.ext h.symm)
    have h1 := hpadj x₁ x₂.1 x₂.2 hx_ne
    rw [heq] at h1
    exact hpnadj x₂ h1.symm
  set P : Finset V := R.attach.image p
  have hPA : P ⊆ A := fun w hw ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw; exact hpA x
  have hPcard : P.card = Gᶜ.dominationNumber := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_attach, hRcard]
  set B : Finset V := A \ P
  have hBcard : B.card ≤ Gᶜ.dominationNumber - 2 := by
    rw [Finset.card_sdiff_of_subset hPA, hPcard]; omega
  set T : Finset V := insert u B
  have hT_le : T.card ≤ 1 + B.card := by
    rw [add_comm]; exact Finset.card_insert_le u B
  obtain ⟨w, hwT, hno_T⟩ := exists_not_adj_of_card_lt Gᶜ (by omega : T.card < Gᶜ.dominationNumber)
  have hwA : w ∈ A := (G.mem_neighborFinset u w).mpr
    (adj_of_not_compl_adj (fun h ↦ hwT (h ▸ Finset.mem_insert_self u B))
      fun hc ↦ hno_T u (Finset.mem_insert_self u B) hc.symm)
  have hwP : w ∈ P := by
    by_contra hwP_not
    exact hwT (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hwA, hwP_not⟩))
  obtain ⟨⟨x, hxR⟩, _, hwx⟩ := Finset.mem_image.mp hwP
  have hdom_pair : G.IsDominatingSet (({w, x} : Finset V) : Set V) := by
    refine isDominatingSet_iff.mpr fun v ↦ or_iff_not_imp_left.mpr fun hv ↦ ?_
    have hvw : v ≠ w := fun h ↦ hv (by simp [h])
    have hvx : v ≠ x := fun h ↦ hv (by simp [h])
    rcases hpart v with rfl | hvA | hvR
    · exact ⟨w, by simp, (G.mem_neighborFinset v w).mp hwA⟩
    · by_cases hvP : v ∈ P
      · obtain ⟨⟨y, hyR⟩, _, hvy⟩ := Finset.mem_image.mp hvP
        have hyx : y ≠ x := fun hyx_eq ↦ hvw (hvy.symm.trans (hyx_eq ▸ hwx))
        exact ⟨x, by simp, hvy ▸ hpadj ⟨y, hyR⟩ x hxR hyx.symm⟩
      · exact ⟨w, by simp, adj_of_not_compl_adj hvw
          (fun hc ↦ hno_T v (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hvA, hvP⟩)) hc.symm)⟩
    · exact ⟨w, by simp, (hwx ▸ hpadj ⟨x, hxR⟩ v hvR hvx).symm⟩
  have hle3 := G.dominationNumber_le_of_isDominatingSet hdom_pair
  have hcard2 := Finset.card_le_two (a := w) (b := x)
  omega

private lemma jaeger_payan_three_sublemma_b_pair [Fintype V] (G : SimpleGraph V)
    (hr : G.dominationNumber = 3) (hk : 3 ≤ Gᶜ.dominationNumber)
    (u : V) (hAcard : (G.neighborSet u).ncard = 2 * Gᶜ.dominationNumber - 3)
    (P : Finset V) (hPA : (P : Set V) ⊆ G.neighborSet u) (hPcard : P.card = 2)
    (z : V) (hzno : ∀ a ∈ P, ¬ G.Adj z a) :
    ∀ a₀ ∈ G.neighborSet u \ (P : Set V), G.Adj z a₀ := by
  classical
  intro a₀ ha₀
  set A := G.neighborFinset u
  have hPA' : P ⊆ A := fun w hw ↦ (G.mem_neighborFinset u w).mpr (hPA hw)
  have hAcard' : A.card = 2 * Gᶜ.dominationNumber - 3 := by
    rw [G.card_neighborFinset_eq_degree u, ← G.ncard_neighborSet, hAcard]
  have ha₀' : a₀ ∈ A \ P :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u a₀).mpr ha₀.1, ha₀.2⟩
  set M : Finset V := (A \ P).erase a₀
  have hMcard : M.card ≤ 2 * (Gᶜ.dominationNumber - 3) := by
    rw [Finset.card_erase_of_mem ha₀', Finset.card_sdiff_of_subset hPA', hAcard', hPcard]; omega
  obtain ⟨𝒬, h𝒬card, h𝒬prop, h𝒬cov⟩ :=
    exists_finset_cover_of_card_le_mul (Gᶜ.dominationNumber - 3) (by decide) M hMcard
  have hmiss : ∀ Q : 𝒬, ∃ q : V, q ∉ Q.1 ∧ ∀ x ∈ Q.1, ¬ G.Adj q x := fun Q ↦
    exists_not_adj_of_card_lt G (lt_of_le_of_lt (h𝒬prop Q.1 Q.2).2.2 (by rw [hr]; decide))
  choose q hq using hmiss
  set T : Finset V := insert u (insert z (𝒬.attach.image fun Q ↦ q Q))
  have hT_le : T.card ≤ 2 + 𝒬.card := calc
    T.card ≤ (insert z (𝒬.attach.image fun Q ↦ q Q)).card + 1 := Finset.card_insert_le _ _
    _ ≤ ((𝒬.attach.image fun Q ↦ q Q).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ ≤ (𝒬.attach.card + 1) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le 1) 1
    _ = 2 + 𝒬.card := by rw [Finset.card_attach]; omega
  obtain ⟨w, hwT, hno⟩ := exists_not_adj_of_card_lt Gᶜ (by omega : T.card < Gᶜ.dominationNumber)
  have hwA : w ∈ A := (G.mem_neighborFinset u w).mpr
    (adj_of_not_compl_adj (fun h ↦ hwT (h ▸ Finset.mem_insert_self _ _))
      fun hc ↦ hno u (Finset.mem_insert_self _ _) hc.symm)
  have hwz : w ≠ z := fun h ↦
    hwT (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
  have hwP : w ∉ P := fun hwP' ↦ hzno w hwP'
    (adj_of_not_compl_adj hwz.symm
      fun hc ↦ hno z (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hc.symm)
  have hwM : w ∉ M := fun hwM' ↦ by
    obtain ⟨Q, hQ, hwQ⟩ := h𝒬cov w hwM'
    have hqT : q ⟨Q, hQ⟩ ∈ T := Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_attach 𝒬 ⟨Q, hQ⟩)))
    have hadj_qw := adj_of_not_compl_adj (fun h ↦ hwT (by rwa [← h]))
      fun hc ↦ hno (q ⟨Q, hQ⟩) hqT hc.symm
    exact (hq ⟨Q, hQ⟩).2 w hwQ hadj_qw
  have hwa₀ : w = a₀ := by
    by_contra hne; exact hwM (Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨hwA, hwP⟩⟩)
  subst hwa₀
  exact adj_of_not_compl_adj hwz.symm
    fun hc ↦ hno z (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hc.symm

private lemma jaeger_payan_three_sublemma_b_k3 [Fintype V] (G : SimpleGraph V)
    (hr : G.dominationNumber = 3) (hk : Gᶜ.dominationNumber = 3)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard = 3) (u : V) : False := by
  classical
  set A := G.neighborFinset u
  set R := Gᶜ.neighborFinset u
  have hAcard : A.card = 3 := by
    rw [G.card_neighborFinset_eq_degree u, ← G.ncard_neighborSet, hdeg u]
  have hpair : ∀ P : Finset V, P ⊆ A → P.card = 2 → ∀ z : V,
      (∀ a ∈ P, ¬ G.Adj z a) → ∀ a₀ ∈ A \ P, G.Adj z a₀ := fun P hPA hPcard z hzno a₀ ha₀ ↦
    jaeger_payan_three_sublemma_b_pair G hr (by omega) u (by rw [hk]; exact hdeg u)
      P (fun w hw ↦ (G.mem_neighborFinset u w).mp (hPA hw)) hPcard z hzno a₀
      ⟨(G.mem_neighborFinset u a₀).mp (Finset.mem_sdiff.mp ha₀).1, (Finset.mem_sdiff.mp ha₀).2⟩
  have hA_adj : ∀ v ∈ A, ∃ w ∈ A, G.Adj v w := fun v hvA ↦ by
    by_contra hno; push Not at hno
    have hPcard : (A.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvA, hAcard]
    have hadj_vv := hpair (A.erase v) (Finset.erase_subset v A) hPcard v
      (fun a ha ↦ hno a (Finset.erase_subset v A ha)) v
      (Finset.mem_sdiff.mpr ⟨hvA, Finset.notMem_erase v A⟩)
    exact G.loopless.irrefl v hadj_vv
  obtain ⟨x, y, z, hxy, hxz, hyz, hAeq⟩ := Finset.card_eq_three.mp hAcard
  have hmem : x ∈ A ∧ y ∈ A ∧ z ∈ A := by rw [hAeq]; simp
  have hadj_pair : ∀ v ∈ A, ∃ w ∈ A.erase v, G.Adj v w := fun v hvA ↦ by
    obtain ⟨w, hwA, hvw⟩ := hA_adj v hvA
    exact ⟨w, Finset.mem_erase.mpr ⟨fun h ↦ G.loopless.irrefl v (h ▸ hvw), hwA⟩, hvw⟩
  have hstar : ∃ b ∈ A, ∀ w ∈ A.erase b, G.Adj b w := by
    have hpair_mem : ∀ v ∈ A, ∀ w ∈ A.erase v, G.Adj v w →
        (v = x → w = y ∨ w = z) ∧ (v = y → w = x ∨ w = z) ∧ (v = z → w = x ∨ w = y) := by
      intro v _ w hw hvw
      rw [hAeq] at hw
      have hne := (Finset.mem_erase.mp hw).1
      rcases Finset.mem_insert.mp (Finset.mem_erase.mp hw).2 with rfl | hw'
      · refine ⟨fun h ↦ absurd h.symm hne, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl⟩
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ absurd h.symm hne, fun _ ↦ Or.inr rfl⟩
        · have hwz_eq := Finset.mem_singleton.mp hw''
          exact ⟨fun _ ↦ Or.inr hwz_eq, fun _ ↦ Or.inr hwz_eq,
            fun h ↦ absurd h.symm (hwz_eq ▸ hne)⟩
    have hbuild : ∀ {b c d : V}, b ∈ A → (A = {b, c, d}) → G.Adj b c → G.Adj b d →
        ∃ b' ∈ A, ∀ w ∈ A.erase b', G.Adj b' w := fun {b c d} hbA hEq hbc hbd ↦ by
      refine ⟨b, hbA, fun w hw ↦ ?_⟩
      rw [hEq] at hw
      rcases Finset.mem_insert.mp (Finset.mem_erase.mp hw).2 with hwb | hw'
      · exact absurd hwb (Finset.mem_erase.mp hw).1
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact hbc
        · rw [Finset.mem_singleton.mp hw'']; exact hbd
    by_cases hxy_adj : G.Adj x y
    · by_cases hxz_adj : G.Adj x z
      · exact hbuild hmem.1 hAeq hxy_adj hxz_adj
      · obtain ⟨w, hw, hzw⟩ := hadj_pair z hmem.2.2
        have hwy : w = y := by
          rcases (hpair_mem z hmem.2.2 w hw hzw).2.2 rfl with rfl | rfl
          · exact absurd hzw.symm hxz_adj
          · rfl
        have hyz_adj : G.Adj y z := (hwy ▸ hzw).symm
        exact hbuild hmem.2.1 (by rw [hAeq]; ext t; simp [or_left_comm]) hxy_adj.symm hyz_adj
    · obtain ⟨w₁, hw₁, hxw₁⟩ := hadj_pair x hmem.1
      have hw₁z : w₁ = z := by
        rcases (hpair_mem x hmem.1 w₁ hw₁ hxw₁).1 rfl with rfl | rfl
        · exact absurd hxw₁ hxy_adj
        · rfl
      have hxz_adj : G.Adj x z := hw₁z ▸ hxw₁
      obtain ⟨w₂, hw₂, hyw₂⟩ := hadj_pair y hmem.2.1
      have hw₂z : w₂ = z := by
        rcases (hpair_mem y hmem.2.1 w₂ hw₂ hyw₂).2.1 rfl with rfl | rfl
        · exact absurd hyw₂.symm hxy_adj
        · rfl
      have hyz_adj : G.Adj y z := hw₂z ▸ hyw₂
      exact hbuild hmem.2.2 (by rw [hAeq]; ext t; simp [or_comm, or_left_comm])
        hxz_adj.symm hyz_adj.symm
  obtain ⟨b, hbA, hbadj⟩ := hstar
  have hno_bR : ∀ v ∈ R, ¬ G.Adj b v := by
    let N := insert u (A.erase b)
    have hNsub : N ⊆ G.neighborFinset b := fun w hw ↦ by
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with hwu | hw'
      · exact hwu ▸ ((G.mem_neighborFinset u b).mp hbA).symm
      · exact hbadj w hw'
    have hu_not : u ∉ A.erase b := fun hu' ↦
      G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.erase_subset b A hu'))
    have hNcard : N.card = 3 := by
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_erase_of_mem hbA, hAcard]
    have hdegb : G.degree b = 3 := by simpa [G.ncard_neighborSet] using hdeg b
    have hNeq : N = G.neighborFinset b := Finset.eq_of_subset_of_card_le hNsub
      (by rw [G.card_neighborFinset_eq_degree b, hdegb, hNcard])
    intro v hvR hbv
    have hvN : v ∈ N := hNeq ▸ (G.mem_neighborFinset b v).mpr hbv
    rcases Finset.mem_insert.mp hvN with hvu | hv'
    · have huu : Gᶜ.Adj u u := by simpa [hvu] using (Gᶜ.mem_neighborFinset u v).mp hvR
      exact Gᶜ.loopless.irrefl u huu
    · exact ((Gᶜ.mem_neighborFinset u v).mp hvR).2
        ((G.mem_neighborFinset u v).mp (Finset.erase_subset b A hv'))
  have hdom_er : G.IsDominatingSet ((A.erase b : Finset V) : Set V) := by
    refine isDominatingSet_iff.mpr fun v ↦ or_iff_not_imp_left.mpr fun hv ↦ ?_
    by_cases hvu : v = u
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbA, hAcard]; decide)
      exact ⟨a, Finset.mem_coe.mpr ha,
        hvu ▸ (G.mem_neighborFinset u a).mp (Finset.erase_subset b A ha)⟩
    · by_cases hvA : v ∈ A
      · have hvb : v = b := by
          by_contra hne; exact hv (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hvA⟩))
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbA, hAcard]; decide)
        exact ⟨a, Finset.mem_coe.mpr ha, hvb ▸ hbadj a ha⟩
      · have hvR : v ∈ R := (Gᶜ.mem_neighborFinset u v).mpr ⟨Ne.symm hvu, fun h ↦
          hvA ((G.mem_neighborFinset u v).mpr h)⟩
        by_contra hno; push Not at hno
        have hPcard : (A.erase b).card = 2 := by rw [Finset.card_erase_of_mem hbA, hAcard]
        have hbv := hpair (A.erase b) (Finset.erase_subset b A) hPcard v
          (fun a ha ↦ hno a (Finset.mem_coe.mpr ha)) b
          (Finset.mem_sdiff.mpr ⟨hbA, Finset.notMem_erase b A⟩)
        exact hno_bR v hvR hbv.symm
  have hle := G.dominationNumber_le_of_isDominatingSet hdom_er
  rw [Finset.card_erase_of_mem hbA, hAcard, hr] at hle
  omega

private lemma jaeger_payan_three_sublemma_b [Fintype V] (G : SimpleGraph V)
    (hr : G.dominationNumber = 3) (hk : 3 ≤ Gᶜ.dominationNumber)
    (hn : Fintype.card V < 3 * Gᶜ.dominationNumber)
    (hgt : ∀ u : V, Gᶜ.dominationNumber + 1 ≤ (Gᶜ.neighborSet u).ncard) : False := by
  classical
  have hle_card : 3 ≤ Fintype.card V := hk.trans Gᶜ.dominationNumber_le_card
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hle_card)
  have hdegG : ∀ v : V, G.degree v = 2 * Gᶜ.dominationNumber - 3 := fun v ↦ by
    have h1 := core_degree_bound G (by omega) (by omega) v
    have h2 := hgt v; have h3 := G.degree_compl (v := v); have h4 := G.degree_lt_card_verts v
    rw [G.ncard_neighborSet, hr] at h1; rw [Gᶜ.ncard_neighborSet] at h2; omega
  by_cases hk3 : Gᶜ.dominationNumber = 3
  · exact jaeger_payan_three_sublemma_b_k3 G hr hk3
      (fun v ↦ by rw [G.ncard_neighborSet, hdegG v, hk3]) u
  · have hk4 : 4 ≤ Gᶜ.dominationNumber := by omega
    set A := G.neighborFinset u
    set R := Gᶜ.neighborFinset u
    have hAcard : A.card = 2 * Gᶜ.dominationNumber - 3 := by
      rw [G.card_neighborFinset_eq_degree u, hdegG u]
    have hRcard : R.card = Gᶜ.dominationNumber + 1 := by
      have h1 := hgt u; have h2 := G.degree_compl (v := u); have h3 := G.degree_lt_card_verts u
      have h4 := hdegG u
      have hRc : R.card = Gᶜ.degree u := by simp [R]
      rw [Gᶜ.ncard_neighborSet] at h1
      omega
    have hpair : ∀ P : Finset V, P ⊆ A → P.card = 2 → ∀ z : V,
        (∀ a ∈ P, ¬ G.Adj z a) → ∀ a₀ ∈ A \ P, G.Adj z a₀ := fun P hPA hPcard z hzno a₀ ha₀ ↦
      jaeger_payan_three_sublemma_b_pair G hr hk u (by rw [G.ncard_neighborSet]; exact hdegG u)
        P (fun w hw ↦ (G.mem_neighborFinset u w).mp (hPA hw)) hPcard z hzno a₀
        ⟨(G.mem_neighborFinset u a₀).mp (Finset.mem_sdiff.mp ha₀).1, (Finset.mem_sdiff.mp ha₀).2⟩
    have hR_lb : ∀ z ∈ R, 2 * Gᶜ.dominationNumber - 5 ≤ (A.filter fun a ↦ G.Adj z a).card := by
      intro z _
      have hnon : (A.filter fun a ↦ ¬ G.Adj z a).card ≤ 2 := by
        by_contra hge
        obtain ⟨T, hTsub, hTcard⟩ :=
          Finset.exists_subset_card_eq (s := A.filter fun a ↦ ¬ G.Adj z a) (by omega : 3 ≤ _)
        obtain ⟨a₁, a₂, a₃, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
        let P : Finset V := {a₁, a₂}
        have hPT : ∀ w ∈ P, w ∈ T := fun w hw ↦ by
          rw [hTeq]; rcases Finset.mem_insert.mp hw with rfl | hw'
          · simp
          · rw [Finset.mem_singleton.mp hw']; simp
        have hPA : P ⊆ A := fun w hw ↦ (Finset.mem_filter.mp (hTsub (hPT w hw))).1
        have hzno : ∀ a ∈ P, ¬ G.Adj z a := fun a ha ↦
          (Finset.mem_filter.mp (hTsub (hPT a ha))).2
        have ha₃T : a₃ ∈ T := by rw [hTeq]; simp
        have ha₃AP : a₃ ∈ A \ P := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp (hTsub ha₃T)).1, by simp [P, h13.symm, h23.symm]⟩
        exact (Finset.mem_filter.mp (hTsub ha₃T)).2
          (hpair P hPA (Finset.card_pair h12) z hzno a₃ ha₃AP)
      have hsum := Finset.card_filter_add_card_filter_not (s := A) (p := fun a ↦ G.Adj z a)
      omega
    have hA_ub : ∀ a ∈ A, (R.filter fun z ↦ G.Adj a z).card ≤ 1 := by
      intro a haA
      have hnon : ((A.erase a).filter fun b ↦ ¬ G.Adj a b).card ≤ 1 := by
        by_contra hge
        obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq
          (s := (A.erase a).filter fun b ↦ ¬ G.Adj a b) (by omega : 2 ≤ _)
        have hPA : P ⊆ A := fun w hw ↦ Finset.erase_subset a A (Finset.mem_filter.mp (hPsub hw)).1
        have haP : a ∉ P := fun haP' ↦ Finset.notMem_erase a A (Finset.mem_filter.mp (hPsub haP')).1
        have haa := hpair P hPA hPcard a (fun b hb ↦ (Finset.mem_filter.mp (hPsub hb)).2)
          a (Finset.mem_sdiff.mpr ⟨haA, haP⟩)
        exact G.loopless.irrefl a haa
      have hsum_er :=
        Finset.card_filter_add_card_filter_not (s := A.erase a) (p := fun b ↦ G.Adj a b)
      have hA_adj_lb :
          2 * Gᶜ.dominationNumber - 5 ≤ ((A.erase a).filter fun b ↦ G.Adj a b).card := by
        rw [Finset.card_erase_of_mem haA, hAcard] at hsum_er; omega
      set N1 := insert u ((A.erase a).filter fun b ↦ G.Adj a b)
      set N2 := R.filter fun z ↦ G.Adj a z
      have hN1sub : N1 ⊆ G.neighborFinset a := fun w hw ↦ by
        rw [G.mem_neighborFinset]
        rcases Finset.mem_insert.mp hw with hwu | hw'
        · exact hwu ▸ ((G.mem_neighborFinset u a).mp haA).symm
        · exact (Finset.mem_filter.mp hw').2
      have hN2sub : N2 ⊆ G.neighborFinset a := fun z hz ↦
        (G.mem_neighborFinset a z).mpr (Finset.mem_filter.mp hz).2
      have hdisj : Disjoint N1 N2 := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        have hwR : w ∈ R := (Finset.mem_filter.mp hw2).1
        rcases Finset.mem_insert.mp hw1 with hwu | hw'
        · have huu : Gᶜ.Adj u u := by simpa [hwu] using (Gᶜ.mem_neighborFinset u w).mp hwR
          exact Gᶜ.loopless.irrefl u huu
        · exact ((Gᶜ.mem_neighborFinset u w).mp hwR).2
            ((G.mem_neighborFinset u w).mp (Finset.erase_subset a A (Finset.mem_filter.mp hw').1))
      have hcard_le : N1.card + N2.card ≤ (G.neighborFinset a).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hN1sub hN2sub)
      have hu_not : u ∉ (A.erase a).filter (fun b ↦ G.Adj a b) := fun hu' ↦
        G.loopless.irrefl u ((G.mem_neighborFinset u u).mp
          (Finset.erase_subset a A (Finset.mem_filter.mp hu').1))
      have hN1card : N1.card = 1 + ((A.erase a).filter fun b ↦ G.Adj a b).card := by
        rw [Finset.card_insert_of_notMem hu_not, add_comm]
      have hdega : (G.neighborFinset a).card = 2 * Gᶜ.dominationNumber - 3 := by
        rw [G.card_neighborFinset_eq_degree a, hdegG a]
      omega
    have hdouble :
        ∑ z ∈ R, (A.filter fun a ↦ G.Adj z a).card =
          ∑ a ∈ A, (R.filter fun z ↦ G.Adj a z).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun z _ ↦ by simp [G.adj_comm]
    have hLHS : R.card * (2 * Gᶜ.dominationNumber - 5) ≤
        ∑ z ∈ R, (A.filter fun a ↦ G.Adj z a).card := by
      calc R.card * (2 * Gᶜ.dominationNumber - 5)
          = ∑ _z ∈ R, (2 * Gᶜ.dominationNumber - 5) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ R, (A.filter fun a ↦ G.Adj z a).card := Finset.sum_le_sum hR_lb
    have hRHS : ∑ a ∈ A, (R.filter fun z ↦ G.Adj a z).card ≤ A.card := by
      calc ∑ a ∈ A, (R.filter fun z ↦ G.Adj a z).card
          ≤ ∑ _a ∈ A, 1 := Finset.sum_le_sum hA_ub
        _ = A.card := by simp
    rw [hRcard] at hLHS; rw [hAcard] at hRHS
    have h_ineq : (Gᶜ.dominationNumber + 1) * (2 * Gᶜ.dominationNumber - 5) ≤
        2 * Gᶜ.dominationNumber - 3 := hLHS.trans (hdouble ▸ hRHS)
    let c := Gᶜ.dominationNumber - 4
    have hc : Gᶜ.dominationNumber = c + 4 := by omega
    rw [hc] at h_ineq
    have h_ineq' : (c + 5) * (2 * c + 3) ≤ 2 * c + 5 := by
      simpa [show 2 * (c + 4) - 5 = 2 * c + 3 by omega,
        show 2 * (c + 4) - 3 = 2 * c + 5 by omega] using h_ineq
    nlinarith

private lemma jaeger_payan_three_le [Fintype V] (G : SimpleGraph V)
    (hr : G.dominationNumber = 3) (hk : 3 ≤ Gᶜ.dominationNumber) :
    3 * Gᶜ.dominationNumber ≤ Fintype.card V := by
  by_contra hlt
  have hlt' : Fintype.card V < 3 * Gᶜ.dominationNumber := by omega
  by_cases h_ex : ∃ u : V, (Gᶜ.neighborSet u).ncard = Gᶜ.dominationNumber
  · obtain ⟨u, hu⟩ := h_ex
    exact jaeger_payan_three_sublemma_a G hr hk hlt' u hu
  · push Not at h_ex
    have hgt : ∀ u : V, Gᶜ.dominationNumber + 1 ≤ (Gᶜ.neighborSet u).ncard := fun u ↦ by
      have h0 := core_degree_bound Gᶜ (by omega)
        (by simpa [compl_compl] using (by omega : 2 ≤ G.dominationNumber)) u
      have h1 : Gᶜ.dominationNumber ≤ (Gᶜ.neighborSet u).ncard := by
        rw [compl_compl, hr] at h0; omega
      have h2 := h_ex u
      omega
    exact jaeger_payan_three_sublemma_b G hr hk hlt' hgt

/-- **Jaeger–Payan theorem (1972)**: every finite graph satisfies
$\gamma(G)\,\gamma(\overline{G}) \le |V(G)|$. -/
theorem dominationNumber_mul_compl_le_card [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber * Gᶜ.dominationNumber ≤ Fintype.card V := by
  classical
  have hGcard := G.dominationNumber_le_card
  have hCcard := Gᶜ.dominationNumber_le_card
  by_cases hr1 : G.dominationNumber ≤ 1
  · calc G.dominationNumber * Gᶜ.dominationNumber
        ≤ 1 * Gᶜ.dominationNumber := Nat.mul_le_mul_right _ hr1
      _ = Gᶜ.dominationNumber := one_mul _
      _ ≤ Fintype.card V := hCcard
  · by_cases hk1 : Gᶜ.dominationNumber ≤ 1
    · calc G.dominationNumber * Gᶜ.dominationNumber
          ≤ G.dominationNumber * 1 := Nat.mul_le_mul_left _ hk1
        _ = G.dominationNumber := mul_one _
        _ ≤ Fintype.card V := hGcard
    · by_cases hr2 : G.dominationNumber = 2
      · rw [hr2]
        refine two_mul_dominationNumber_le_card (G := Gᶜ) fun v ↦ ?_
        by_contra hno; push Not at hno
        have hvuniv := G.isIsolated_compl_iff_isUniversal.mp hno
        have hdom : G.IsDominatingSet (({v} : Finset V) : Set V) :=
          isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦
            ⟨v, by simp, (hvuniv (fun heq ↦ hu (by simp [heq]))).symm⟩
        have hle1 := (G.dominationNumber_le_of_isDominatingSet hdom).trans_eq
          (Finset.card_singleton v)
        omega
      · by_cases hk2 : Gᶜ.dominationNumber = 2
        · rw [hk2, mul_comm]
          refine two_mul_dominationNumber_le_card (G := G) fun v ↦ ?_
          by_contra hno; push Not at hno
          have hvuniv := G.isUniversal_compl_iff_isIsolated.mpr hno
          have hdom : Gᶜ.IsDominatingSet (({v} : Finset V) : Set V) :=
            isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦
              ⟨v, by simp, (hvuniv (fun heq ↦ hu (by simp [heq]))).symm⟩
          have hle1 :=
            (Gᶜ.dominationNumber_le_of_isDominatingSet hdom).trans_eq (Finset.card_singleton v)
          omega
        · by_cases hr3 : G.dominationNumber = 3
          · rw [hr3]; exact jaeger_payan_three_le G hr3 (by omega)
          · by_cases hk3 : Gᶜ.dominationNumber = 3
            · rw [hk3, mul_comm]
              simpa [compl_compl] using jaeger_payan_three_le Gᶜ hk3
                (by simpa [compl_compl] using (by omega : 3 ≤ G.dominationNumber))
            · exact jaeger_payan_four_le G (by omega) (by omega)

end DominationBounds

/-! ### 3. Complementary Self-Centered Graphs -/

section ComplementarySelfCentered

variable {V W : Type*}

/-- A graph `G` is **complementary self-centered** with parameter `t`, written `G ∈ SCC(t)`, if
both `G` and `Gᶜ` are self-centered with radius and extended diameter equal to `t`. -/
def IsCompSelfCentered (G : SimpleGraph V) (t : ℕ) : Prop :=
  G.radius = t ∧ G.ediam = t ∧ Gᶜ.radius = t ∧ Gᶜ.ediam = t

lemma isCompSelfCentered_def (G : SimpleGraph V) (t : ℕ) :
    G.IsCompSelfCentered t = (G.radius = t ∧ G.ediam = t ∧ Gᶜ.radius = t ∧ Gᶜ.ediam = t) := rfl

@[simp, grind =]
lemma isCompSelfCentered_iff (G : SimpleGraph V) (t : ℕ) :
    G.IsCompSelfCentered t ↔ G.radius = t ∧ G.ediam = t ∧ Gᶜ.radius = t ∧ Gᶜ.ediam = t := Iff.rfl

/-- Every `t`-complementary self-centered graph is `t`-self-centered. -/
lemma IsCompSelfCentered.isSelfCentered {G : SimpleGraph V} {t : ℕ}
    (h : G.IsCompSelfCentered t) : G.IsSelfCentered t := by
  have : Nonempty V := by
    by_contra hne
    have : IsEmpty V := not_nonempty_iff.mp hne
    have hr := h.1
    rw [radius_eq_top_of_isEmpty] at hr
    exact ENat.top_ne_natCast t hr
  exact isSelfCentered_iff_radius_eq_and_ediam_eq.mpr ⟨h.1, h.2.1⟩

/-- Complementary self-centeredness is invariant under graph complementation. -/
lemma IsCompSelfCentered.compl {G : SimpleGraph V} {t : ℕ} (h : G.IsCompSelfCentered t) :
    Gᶜ.IsCompSelfCentered t := by
  rw [isCompSelfCentered_iff, compl_compl]
  exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

/-- Complementary self-centeredness is invariant under graph isomorphism. -/
lemma IsCompSelfCentered.congr {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ}
    (hG : G.IsCompSelfCentered t) (e : G ≃g H) : H.IsCompSelfCentered t := by
  rw [isCompSelfCentered_iff, e.radius_eq, e.ediam_eq, e.compl.radius_eq, e.compl.ediam_eq]
  exact hG

/-- For `1 ≤ t`, `G.IsCompSelfCentered t` is equivalent to connectedness of `G` and `Gᶜ`
together with all four `ℕ`-valued metric invariants `radius.toNat` and `diam` equaling `t`. -/
theorem isCompSelfCentered_iff_connected_toNat {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) :
    G.IsCompSelfCentered t ↔
      G.Connected ∧ Gᶜ.Connected ∧ G.radius.toNat = t ∧ G.diam = t ∧
        Gᶜ.radius.toNat = t ∧ Gᶜ.diam = t := by
  rw [isCompSelfCentered_iff]
  refine ⟨fun ⟨hr, hd, hcr, hcd⟩ ↦ ?_, fun ⟨hG, _, hr, hd, hcr, hcd⟩ ↦ ?_⟩
  · have hne : Nonempty V := by
      by_contra h
      have he : IsEmpty V := not_nonempty_iff.mp h
      rw [radius_eq_top_of_isEmpty] at hr
      exact ENat.top_ne_natCast t hr
    refine ⟨G.connected_of_ediam_ne_top (hd ▸ ENat.natCast_ne_top t),
      Gᶜ.connected_of_ediam_ne_top (hcd ▸ ENat.natCast_ne_top t), ?_, ?_, ?_, ?_⟩
    · simp [hr]
    · simp [diam, hd]
    · simp [hcr]
    · simp [diam, hcd]
  · have hed := G.ediam_ne_top_of_diam_ne_zero (by omega)
    have hced := Gᶜ.ediam_ne_top_of_diam_ne_zero (by omega)
    have : Nonempty V := hG.nonempty
    have hrad : G.radius ≠ ⊤ := ne_top_of_le_ne_top hed G.radius_le_ediam
    have hcrad : Gᶜ.radius ≠ ⊤ := ne_top_of_le_ne_top hced Gᶜ.radius_le_ediam
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← ENat.natCast_toNat hrad, hr]
    · rw [← G.natCast_diam_eq_ediam_iff.mpr hed, hd]
    · rw [← ENat.natCast_toNat hcrad, hcr]
    · rw [← Gᶜ.natCast_diam_eq_ediam_iff.mpr hced, hcd]

end ComplementarySelfCentered

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

private def cycleGraphFiveComplIso : cycleGraph 5 ≃g (cycleGraph 5)ᶜ where
  toFun i := 2 * i
  invFun i := 3 * i
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- Positive witness for `SimpleGraph.IsCompSelfCentered`: $C_5 \in \mathrm{SCC}(2)$. -/
theorem isCompSelfCentered_cycleGraph_five : (cycleGraph 5).IsCompSelfCentered 2 := by
  have hrad : (cycleGraph 5).radius = 2 := by simpa using radius_cycleGraph (n := 5) (by decide)
  have hed : (cycleGraph 5).ediam = 2 := by
    rw [ediam]
    have hfn : (fun u : Fin 5 ↦ (cycleGraph 5).eccent u) = fun _ ↦ (2 : ℕ∞) := by
      ext u; simpa using eccent_cycleGraph u
    rw [hfn, ciSup_const]
  rw [isCompSelfCentered_iff, cycleGraphFiveComplIso.radius_eq, cycleGraphFiveComplIso.ediam_eq]
  exact ⟨hrad, hed, hrad, hed⟩

/-- Negative witness for `SimpleGraph.IsCompSelfCentered`: $K_3 \notin \mathrm{SCC}(2)$. -/
theorem not_isCompSelfCentered_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsCompSelfCentered 2 := by
  rw [isCompSelfCentered_iff, radius_top]; decide

/-- Negative witness for `SimpleGraph.IsCompSelfCentered`: $\overline{K_3} \notin \mathrm{SCC}(2)$.
-/
theorem not_isCompSelfCentered_bot_fin_three :
    ¬ (⊥ : SimpleGraph (Fin 3)).IsCompSelfCentered 2 := by
  rw [isCompSelfCentered_iff, radius_bot]; decide

end Witnesses

end SimpleGraph
