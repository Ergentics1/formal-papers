module

public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.SimpleGraph.InducedDegenerate
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Probability.Combinatorics.ExtremalGraph.Independence
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Alon--Kahn--Seymour Degree Bounds, Degeneracy Ratios, and Girth--Forest Conjectures

This module develops the quantitative Alon--Kahn--Seymour degree-sum lower bound on maximum
induced $d$-degenerate subgraphs (`SimpleGraph.inducedDegenerateNum`), tangent and average-degree
corollaries, indexed disjoint-union and edge-subdivision degeneracy calculus, the infimal
degeneracy-to-induced-subgraph ratio $\alpha_d(k) = \inf_{d^*(G) = k} a_d(G)/|V(G)|$
(`SimpleGraph.degeneracyInducedRatioInf`), unconditional girth-$3$ forest-edge bounds, and the
canonical open conjectures of Clow--Kim--Stacho (`SimpleGraph.TwoDegenerateInducedForestConjecture`,
`SimpleGraph.DegeneracyInducedRatioConjecture`, `SimpleGraph.GirthInducedForestRatioConjecture`).

## Main declarations

- **Alon--Kahn--Seymour & tangent bounds**:
  `SimpleGraph.sum_min_one_div_degree_add_one_le_inducedDegenerateNum`,
  `SimpleGraph.card_div_sum_degree_div_card_add_one_le_inducedDegenerateNum`,
  `SimpleGraph.IsSubgraphDegenerate.sum_degree_div_card_le`,
  `SimpleGraph.IsSubgraphDegenerate.sum_degree_div_card_lt`,
  `SimpleGraph.IsSubgraphDegenerate.mul_inducedDegenerateNum_ge_two_mul`,
  `SimpleGraph.eleven_card_sub_two_edges_le_twelve_inducedDegenerateNum_two`,
  `SimpleGraph.fortyfive_card_sub_six_edges_le_sixtyfour_inducedDegenerateNum_two`.
- **Disjoint unions, subdivisions, and girth-$3$ forest bounds**:
  `SimpleGraph.instDecidableRelDisjointUnionAdj`, `SimpleGraph.IsSubgraphDegenerate.disjointUnion`,
  `SimpleGraph.inducedDegenerateNum_disjointUnion`, `SimpleGraph.degeneracy_disjointUnion`,
  `SimpleGraph.card_edgeFinset_disjointUnion`, `SimpleGraph.le_egirth_disjointUnion`,
  `SimpleGraph.sum_min_one_div_degree_add_one_disjointUnion_top`,
  `SimpleGraph.IsSubgraphDegenerate.subdivideEdge`,
  `SimpleGraph.feedbackVertexNum_cycleGraph`, `SimpleGraph.inducedDegenerateNum_one_cycleGraph`,
  `SimpleGraph.three_mul_card_le_three_mul_inducedDegenerateNum_add_card_edgeFinset`.
- **Infimal ratio $\alpha_d(k)$**: `SimpleGraph.degeneracyInducedRatioInf`,
  `SimpleGraph.degeneracyInducedRatioInf_def`,
  `SimpleGraph.degeneracyInducedRatioInf_eq_sInf_type`,
  `SimpleGraph.degeneracyInducedRatioInf_le`, `SimpleGraph.le_degeneracyInducedRatioInf`,
  `SimpleGraph.div_le_degeneracyInducedRatioInf`,
  `SimpleGraph.degeneracyInducedRatioInf_le_div_add_one`,
  `SimpleGraph.degeneracyInducedRatioInf_one_bounds`,
  `SimpleGraph.degeneracyInducedRatioInf_one_three`,
  `SimpleGraph.degeneracy_subdivideEdge_completeGraph_fin_four`,
  `SimpleGraph.inducedDegenerateNum_one_subdivideEdge_completeGraph_fin_four`,
  `SimpleGraph.degeneracyInducedRatioInf_one_two_le_three_fifths`.
- **Open conjectures & base cases**:
  `SimpleGraph.TwoDegenerateInducedForestConjecture`,
  `SimpleGraph.DegeneracyInducedRatioConjectureFor`,
  `SimpleGraph.DegeneracyInducedRatioConjecture`,
  `SimpleGraph.degeneracyInducedRatioConjectureFor_three_one`,
  `SimpleGraph.not_degeneracyInducedRatioConjectureFor_two_one`,
  `SimpleGraph.GirthInducedForestRatioConjectureFor`,
  `SimpleGraph.GirthInducedForestRatioConjecture`,
  `SimpleGraph.girthInducedForestRatioConjectureFor_iff_forall_fin`,
  `SimpleGraph.girthInducedForestRatioConjecture_iff_forall_fin`,
  `SimpleGraph.girthInducedForestRatioConjectureFor_three`,
  `SimpleGraph.card_sub_card_edgeFinset_div_eq_inducedDegenerateNum_disjointUnion_cycleGraph`,
  `SimpleGraph.not_girthInducedForestRatio_lt_div`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Alon--Kahn--Seymour Degree-Sum Lower Bound and Tangent Corollaries -/

section AlonKahnSeymour

variable {V : Type*}

private lemma card_filter_lt_eq_min_of_perm {n : ℕ} (T : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (d : ℕ) :
    (T.filter fun b ↦ (T.filter fun w ↦ σ w < σ b).card ≤ d).card = min T.card (d + 1) := by
  let r : Fin n → ℕ := fun b ↦ (T.filter fun w ↦ σ w < σ b).card
  have hr_lt : ∀ b ∈ T, r b < T.card := fun b hb ↦ by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ T, fun heq ↦ ?_⟩)
    have hmem : b ∈ T.filter fun w ↦ σ w < σ b := by rw [heq]; exact hb
    exact (lt_irrefl (σ b)) (Finset.mem_filter.mp hmem).2
  have hr_inj : Set.InjOn r (T : Set (Fin n)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    by_contra hne
    have hlt_card : ∀ {a b : Fin n}, a ∈ T → σ a < σ b → r a < r b := fun {a b} ha hab ↦
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun w hw ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hab⟩,
          fun heqf ↦ by
            have hmem : a ∈ T.filter fun w ↦ σ w < σ a := by
              rw [heqf]; exact Finset.mem_filter.mpr ⟨ha, hab⟩
            exact (lt_irrefl (σ a)) (Finset.mem_filter.mp hmem).2⟩)
    rcases lt_or_gt_of_ne (σ.injective.ne hne) with hlt | hlt
    · exact (hlt_card hb₁ hlt).ne heq
    · exact (hlt_card hb₂ hlt).ne heq.symm
  have himg_eq : T.image r = Finset.range T.card := by
    refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (hr_lt b hb)
    · rw [Finset.card_range, Finset.card_image_of_injOn hr_inj]
  have hbij : (T.filter fun b ↦ r b ≤ d).card = ((T.image r).filter fun m ↦ m ≤ d).card := by
    rw [← Finset.card_image_of_injOn (hr_inj.mono (Finset.filter_subset _ T))]
    congr 1; ext m; simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨b, ⟨hbT, hrb⟩, h⟩ ↦ ⟨⟨b, hbT, h⟩, h ▸ hrb⟩,
      fun ⟨⟨b, hbT, h⟩, hrb⟩ ↦ ⟨b, ⟨hbT, h ▸ hrb⟩, h⟩⟩
  rw [hbij, himg_eq]
  have hrange : (Finset.range T.card).filter (fun m ↦ m ≤ d) =
      Finset.range (min T.card (d + 1)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hrange, Finset.card_range]

private lemma card_filter_swap_lt_eq {n : ℕ} (T : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    {x y : Fin n} (hx : x ∈ T) (hy : y ∈ T) (d : ℕ) :
    (T.filter fun w ↦ (σ * Equiv.swap x y) w < (σ * Equiv.swap x y) x).card ≤ d ↔
      (T.filter fun w ↦ σ w < σ y).card ≤ d := by
  have hswapT : ∀ z ∈ T, Equiv.swap x y z ∈ T := fun z hz ↦ by
    rcases eq_or_ne z x with rfl | h1
    · simpa using hy
    · rcases eq_or_ne z y with rfl | h2
      · simpa using hx
      · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hz
  have hcard : (T.filter fun w ↦ (σ * Equiv.swap x y) w < (σ * Equiv.swap x y) x).card =
      (T.filter fun w ↦ σ w < σ y).card := by
    refine Finset.card_bij (fun w _ ↦ Equiv.swap x y w) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ (Equiv.swap x y).injective h) (fun u hu ↦ ?_)
    · rw [Finset.mem_filter] at hw ⊢
      exact ⟨hswapT w hw.1, by simpa [Equiv.Perm.mul_apply] using hw.2⟩
    · rw [Finset.mem_filter] at hu
      refine ⟨Equiv.swap x y u, Finset.mem_filter.mpr ⟨hswapT u hu.1, ?_⟩,
        (Equiv.swap x y).symm_apply_apply u⟩
      simpa [Equiv.Perm.mul_apply] using hu.2
  rw [hcard]

private lemma sum_perm_filter_lt_eq_min_mul_card_perm {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : ℕ) (v : Fin n) :
    (G.degree v + 1) *
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ((insert v (G.neighborFinset v)).filter fun w ↦ σ w < σ v).card ≤ d).card =
      Fintype.card (Equiv.Perm (Fin n)) * min (G.degree v + 1) (d + 1) := by
  classical
  let T : Finset (Fin n) := insert v (G.neighborFinset v)
  have hv_mem : v ∈ T := Finset.mem_insert_self v _
  have hTcard : T.card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree]
  have hterm : ∀ b ∈ T,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        (T.filter fun w ↦ σ w < σ b).card ≤ d).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        (T.filter fun w ↦ σ w < σ v).card ≤ d).card := fun b hb ↦ by
    refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap v b)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun _ _ _ _ h ↦ mul_right_cancel h) fun σ' hσ' ↦
        ⟨σ' * Equiv.swap v b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by ext x; simp⟩
    · exact (card_filter_swap_lt_eq T σ hv_mem hb d).mpr (Finset.mem_filter.mp hσ).2
    · rw [Equiv.swap_comm v b]
      exact (card_filter_swap_lt_eq T σ' hb hv_mem d).mpr (Finset.mem_filter.mp hσ').2
  have hsum_swap :
      (∑ b ∈ T, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          (T.filter fun w ↦ σ w < σ b).card ≤ d).card) =
        ∑ _σ : Equiv.Perm (Fin n), min T.card (d + 1) := by
    calc (∑ b ∈ T, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            (T.filter fun w ↦ σ w < σ b).card ≤ d).card)
        = ∑ b ∈ T, ∑ σ : Equiv.Perm (Fin n),
            (if (T.filter fun w ↦ σ w < σ b).card ≤ d then 1 else 0) :=
          Finset.sum_congr rfl fun b _ ↦ Finset.card_filter _ _
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ b ∈ T,
            (if (T.filter fun w ↦ σ w < σ b).card ≤ d then 1 else 0) := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), (T.filter fun b ↦ (T.filter fun w ↦ σ w < σ b).card ≤ d).card :=
          Finset.sum_congr rfl fun σ _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ _σ : Equiv.Perm (Fin n), min T.card (d + 1) :=
          Finset.sum_congr rfl fun σ _ ↦ card_filter_lt_eq_min_of_perm T σ d
  calc (G.degree v + 1) *
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          (T.filter fun w ↦ σ w < σ v).card ≤ d).card
      = ∑ _b ∈ T, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          (T.filter fun w ↦ σ w < σ v).card ≤ d).card := by simp [hTcard]
    _ = ∑ b ∈ T, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          (T.filter fun w ↦ σ w < σ b).card ≤ d).card :=
        Finset.sum_congr rfl fun b hb ↦ (hterm b hb).symm
    _ = ∑ _σ : Equiv.Perm (Fin n), min T.card (d + 1) := hsum_swap
    _ = Fintype.card (Equiv.Perm (Fin n)) * min (G.degree v + 1) (d + 1) := by simp [hTcard]

private lemma sum_min_one_div_degree_add_one_le_fin {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : ℕ) :
    ∑ v : Fin n, min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1)) ≤
      (G.inducedDegenerateNum d : ℝ) := by
  classical
  let S : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ ↦
    Finset.univ.filter fun v ↦ ((insert v (G.neighborFinset v)).filter fun w ↦ σ w < σ v).card ≤ d
  have hS_deg : ∀ σ : Equiv.Perm (Fin n), (S σ).card ≤ G.inducedDegenerateNum d := fun σ ↦ by
    refine IsSubgraphDegenerate.card_le_inducedDegenerateNum fun U hUfin hUne ↦ ?_
    let T : Finset (Fin n) := hUfin.toFinset.image Subtype.val
    obtain ⟨u, hu⟩ := hUne
    have hTne : T.Nonempty := ⟨u.1, Finset.mem_image.mpr ⟨u, hUfin.mem_toFinset.mpr hu, rfl⟩⟩
    obtain ⟨v₀, hv₀T, hv₀max⟩ := Finset.exists_max_image T (fun v ↦ σ v) hTne
    obtain ⟨u₀, hu₀U, rfl⟩ := Finset.mem_image.mp hv₀T
    refine ⟨u₀, hUfin.mem_toFinset.mp hu₀U, ?_⟩
    have hsub : Subtype.val '' {w ∈ U | (G.induce (S σ : Set (Fin n))).Adj u₀ w} ⊆
        (((S σ).filter fun w ↦ σ w < σ u₀.1 ∧ G.Adj w u₀.1 : Finset (Fin n)) : Set (Fin n)) := by
      rintro w ⟨w', ⟨hw'U, hadj⟩, rfl⟩
      have hw'T : w'.1 ∈ T := Finset.mem_image.mpr ⟨w', hUfin.mem_toFinset.mpr hw'U, rfl⟩
      have hadj' : G.Adj w'.1 u₀.1 := (hadj : G.Adj u₀.1 w'.1).symm
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨w'.2, lt_of_le_of_ne (hv₀max w'.1 hw'T) (σ.injective.ne hadj'.ne), hadj'⟩)
    have hcard_le : ((S σ).filter fun w ↦ σ w < σ u₀.1 ∧ G.Adj w u₀.1).card ≤ d := by
      refine (Finset.card_le_card fun w hw ↦ ?_).trans (Finset.mem_filter.mp u₀.2).2
      have hwf := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem ((G.mem_neighborFinset u₀.1 w).mpr hwf.2.2.symm), hwf.2.1⟩
    calc {w ∈ U | (G.induce (S σ : Set (Fin n))).Adj u₀ w}.ncard
        = (Subtype.val '' {w ∈ U | (G.induce (S σ : Set (Fin n))).Adj u₀ w}).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (((S σ).filter fun w ↦ σ w < σ u₀.1 ∧ G.Adj w u₀.1 : Finset (Fin n)) :
            Set (Fin n)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((S σ).filter fun w ↦ σ w < σ u₀.1 ∧ G.Adj w u₀.1).card := Set.ncard_coe_finset _
      _ ≤ d := hcard_le
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ v : Fin n,
      N * min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1)) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ v ∈ S σ).card : ℝ) := fun v ↦ by
    have hdeg_pos : (0 : ℝ) < (G.degree v : ℝ) + 1 := by positivity
    have hmin_eq : min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1)) =
        ((min (G.degree v + 1) (d + 1) : ℕ) : ℝ) / ((G.degree v : ℝ) + 1) := by
      rw [Nat.cast_min, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        ← min_div_div_right hdeg_pos.le, div_self hdeg_pos.ne']
    have hcast : ((G.degree v : ℝ) + 1) * ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ((insert v (G.neighborFinset v)).filter fun w ↦ σ w < σ v).card ≤ d).card : ℝ) =
        N * ((min (G.degree v + 1) (d + 1) : ℕ) : ℝ) := by
      dsimp only [N]
      exact_mod_cast sum_perm_filter_lt_eq_min_mul_card_perm G d v
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ v ∈ S σ) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ((insert v (G.neighborFinset v)).filter fun w ↦ σ w < σ v).card ≤ d := by
      ext σ; simp [S]
    rw [hmin_eq, ← mul_div_assoc, div_eq_iff hdeg_pos.ne', hfilt]
    nlinarith
  have hcnt : (∑ v : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ v ∈ S σ).card) =
      ∑ σ : Equiv.Perm (Fin n), (S σ).card := by
    calc (∑ v : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ v ∈ S σ).card)
        = ∑ v : Fin n, ∑ σ : Equiv.Perm (Fin n), (if v ∈ S σ then 1 else 0) :=
          Finset.sum_congr rfl fun v _ ↦ Finset.card_filter _ _
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ v : Fin n, (if v ∈ S σ then 1 else 0) := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), (S σ).card :=
          Finset.sum_congr rfl fun σ _ ↦ by simp [Finset.sum_ite_mem]
  have hsum : N * ∑ v : Fin n, min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1)) ≤
      N * (G.inducedDegenerateNum d : ℝ) := by
    rw [Finset.mul_sum]
    have hrew : (∑ v : Fin n, N * min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1))) =
        ∑ σ : Equiv.Perm (Fin n), ((S σ).card : ℝ) := by
      calc (∑ v : Fin n, N * min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1)))
          = ∑ v : Fin n, ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ v ∈ S σ).card : ℝ) :=
            Finset.sum_congr rfl fun v _ ↦ hterm v
        _ = ((∑ v : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ v ∈ S σ).card :
              ℕ) : ℝ) := by rw [Nat.cast_sum]
        _ = ((∑ σ : Equiv.Perm (Fin n), (S σ).card : ℕ) : ℝ) := by rw [hcnt]
        _ = ∑ σ : Equiv.Perm (Fin n), ((S σ).card : ℝ) := by rw [Nat.cast_sum]
    rw [hrew]
    calc (∑ σ : Equiv.Perm (Fin n), ((S σ).card : ℝ))
        ≤ ∑ _σ : Equiv.Perm (Fin n), (G.inducedDegenerateNum d : ℝ) :=
          Finset.sum_le_sum fun σ _ ↦ Nat.cast_le.mpr (hS_deg σ)
      _ = N * (G.inducedDegenerateNum d : ℝ) := by simp [N]
  exact (mul_le_mul_iff_right₀ hNpos).mp hsum

/-- **Alon--Kahn--Seymour degree-sum lower bound**: for every finite simple graph `G` and
`d : ℕ`, `∑ v, min 1 ((d + 1) / (G.degree v + 1)) ≤ G.inducedDegenerateNum d`. -/
theorem sum_min_one_div_degree_add_one_le_inducedDegenerateNum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    ∑ v : V, min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1)) ≤
      (G.inducedDegenerateNum d : ℝ) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  let iso : G' ≃g G := ⟨e, Iff.rfl⟩
  have hdeg : ∀ i : Fin (Fintype.card V), G'.degree i = G.degree (e i) :=
    fun i ↦ (iso.degree_eq i).symm
  rw [← iso.inducedDegenerateNum_eq d,
    ← Fintype.sum_equiv e (fun i ↦ min (1 : ℝ) (((d : ℝ) + 1) / ((G'.degree i : ℝ) + 1)))
      (fun v ↦ min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1))) fun i ↦ by rw [hdeg i]]
  exact sum_min_one_div_degree_add_one_le_fin G' d

/-- **Alon--Kahn--Seymour average-degree corollary**: every nonempty finite simple graph `G` whose
average degree `(∑ v, G.degree v) / |V|` is at least `2 * d` satisfies
`(d + 1) * |V| / ((∑ v, G.degree v) / |V| + 1) ≤ a_d(G)`. -/
theorem card_div_sum_degree_div_card_add_one_le_inducedDegenerateNum [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (havg : 2 * (d : ℝ) ≤ (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)) :
    (((d : ℝ) + 1) * (Fintype.card V : ℝ)) /
        ((∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) + 1) ≤
      (G.inducedDegenerateNum d : ℝ) := by
  set D : ℝ := (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  have hD_nonneg : 0 ≤ D :=
    div_nonneg (Finset.sum_nonneg fun v _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_deg : ∑ v : V, (G.degree v : ℝ) = D * n := (div_mul_cancel₀ _ hn_pos.ne').symm
  have haks := sum_min_one_div_degree_add_one_le_inducedDegenerateNum G d
  by_cases hquad : 0 ≤ D ^ 2 - 2 * (d : ℝ) * D - (d : ℝ)
  · have hpoint : ∀ x : ℕ,
        (((d : ℝ) + 1) / (D + 1) - ((d : ℝ) + 1) / (D + 1) ^ 2 * ((x : ℝ) - D)) ≤
          min (1 : ℝ) (((d : ℝ) + 1) / ((x : ℝ) + 1)) := fun x ↦ by
      refine le_min ?_ ?_
      · have hx : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
        have hrew : ((d : ℝ) + 1) / (D + 1) - ((d : ℝ) + 1) / (D + 1) ^ 2 * ((x : ℝ) - D) =
            ((d : ℝ) + 1) * (2 * D + 1 - (x : ℝ)) / (D + 1) ^ 2 := by field_simp; ring
        rw [hrew, div_le_one (by positivity)]; nlinarith
      · rw [← sub_nonneg]
        have hrew : ((d : ℝ) + 1) / ((x : ℝ) + 1) -
            (((d : ℝ) + 1) / (D + 1) - ((d : ℝ) + 1) / (D + 1) ^ 2 * ((x : ℝ) - D)) =
            ((d : ℝ) + 1) * ((x : ℝ) - D) ^ 2 / (((x : ℝ) + 1) * (D + 1) ^ 2) := by
          field_simp; ring
        rw [hrew]; positivity
    calc (((d : ℝ) + 1) * n) / (D + 1)
        = ∑ v : V, (((d : ℝ) + 1) / (D + 1) -
            ((d : ℝ) + 1) / (D + 1) ^ 2 * ((G.degree v : ℝ) - D)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, hsum_deg]
          field_simp [hn_pos.ne']; ring
      _ ≤ ∑ v : V, min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1)) :=
          Finset.sum_le_sum fun v _ ↦ hpoint (G.degree v)
      _ ≤ (G.inducedDegenerateNum d : ℝ) := haks
  · have hlt : D ^ 2 - 2 * (d : ℝ) * D - (d : ℝ) < 0 := lt_of_not_ge hquad
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
      rw [hd_eq] at hlt; simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero] at hlt
      nlinarith [sq_nonneg D]
    have hD_pos : 0 < D := by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos; linarith
    have hD_lt : D < 2 * (d : ℝ) + 1 := by
      have hprod : 2 * (d : ℝ) * (D - 2 * (d : ℝ)) ≤ D * (D - 2 * (d : ℝ)) := by nlinarith
      nlinarith
    have hDd : 0 ≤ D - (d : ℝ) := by linarith
    have hpoint : ∀ x : ℕ,
        (1 : ℝ) - (D - (d : ℝ)) / (D * (D + 1)) * (x : ℝ) ≤
          min (1 : ℝ) (((d : ℝ) + 1) / ((x : ℝ) + 1)) := fun x ↦ by
      refine le_min ?_ ?_
      · have h0 : 0 ≤ (D - (d : ℝ)) / (D * (D + 1)) * (x : ℝ) :=
          mul_nonneg (div_nonneg hDd (by positivity)) (Nat.cast_nonneg x)
        linarith
      · rw [← sub_nonneg]
        have hrew : ((d : ℝ) + 1) / ((x : ℝ) + 1) -
            (1 - (D - (d : ℝ)) / (D * (D + 1)) * (x : ℝ)) =
            (((x : ℝ) - D) * ((D - (d : ℝ)) * (x : ℝ) - (d : ℝ) * (D + 1))) /
              (D * (D + 1) * ((x : ℝ) + 1)) := by field_simp; ring
        rw [hrew]
        refine div_nonneg ?_ (by positivity)
        rcases le_or_gt x (2 * d) with hxle | hxgt
        · have hxle' : (x : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hxle
          have hd1 : (d : ℝ) * (x : ℝ) ≤ (d : ℝ) * (2 * (d : ℝ)) := by nlinarith
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)
        · have hxge : 2 * (d : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hxgt
          exact mul_nonneg (by linarith) (by nlinarith)
    calc (((d : ℝ) + 1) * n) / (D + 1)
        = ∑ v : V, ((1 : ℝ) - (D - (d : ℝ)) / (D * (D + 1)) * (G.degree v : ℝ)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, hsum_deg]
          field_simp [hD_pos.ne']; ring
      _ ≤ ∑ v : V, min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1)) :=
          Finset.sum_le_sum fun v _ ↦ hpoint (G.degree v)
      _ ≤ (G.inducedDegenerateNum d : ℝ) := haks

/-- Every finite $k$-subgraph-degenerate graph has average degree `(∑ v, G.degree v) / |V|` at
most `2 * k`. -/
theorem IsSubgraphDegenerate.sum_degree_div_card_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : G.IsSubgraphDegenerate k) :
    (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) ≤ 2 * (k : ℝ) := by
  cases isEmpty_or_nonempty V
  · simp
  · rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    have hle : ∑ v : V, G.degree v ≤ 2 * k * Fintype.card V := calc
      ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
      _ ≤ 2 * (k * Fintype.card V) := Nat.mul_le_mul_left 2 hk.isDegenerate.card_edgeFinset_le
      _ = 2 * k * Fintype.card V := (mul_assoc _ _ _).symm
    exact_mod_cast hle

/-- Every nonempty finite $k$-subgraph-degenerate graph with `0 < k` has average degree
`(∑ v, G.degree v) / |V|` strictly less than `2 * k`. -/
theorem IsSubgraphDegenerate.sum_degree_div_card_lt [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hkpos : 0 < k) (hk : G.IsSubgraphDegenerate k) :
    (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) < 2 * (k : ℝ) := by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have hlt : ∑ v : V, G.degree v < 2 * k * Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hedge := hk.isDegenerate.card_edgeFinset_le_mul_sub_one
    have hmul : k * (Fintype.card V - 1) + k = k * Fintype.card V := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel Fintype.card_pos]
    have hlt_e : #G.edgeFinset < k * Fintype.card V := by omega
    rw [hsum, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hlt_e (by decide)
  exact_mod_cast hlt

/-- Alon--Kahn--Seymour / Clow--Kim--Stacho `(2k + 1)` average-degree comparison for `k`-degenerate
graphs (`d ≤ k`): `(d + 1) * |V| ≤ (2 * k + 1) * G.inducedDegenerateNum d`. -/
theorem IsSubgraphDegenerate.mul_inducedDegenerateNum_ge_two_mul [Fintype V] {G : SimpleGraph V}
    {d k : ℕ} (hdk : d ≤ k) (hk : G.IsSubgraphDegenerate k) :
    (d + 1) * Fintype.card V ≤ (2 * k + 1) * G.inducedDegenerateNum d :=
  (mul_inducedDegenerateNum_ge_of_isSubgraphDegenerate hk d).trans
    (Nat.mul_le_mul_right _ (by omega))

/-- Quadratic tangent minorant at `x = 5` for `d = 2` applied to Alon--Kahn--Seymour:
`11 * |V| - 2 * |E| ≤ 12 * a_2(G)`. -/
theorem eleven_card_sub_two_edges_le_twelve_inducedDegenerateNum_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (11 : ℤ) * Fintype.card V - 2 * #G.edgeFinset ≤ 12 * G.inducedDegenerateNum 2 := by
  have hpoint : ∀ x : ℕ,
      (11 - (x : ℝ)) / 12 ≤ min (1 : ℝ) (((2 : ℝ) + 1) / ((x : ℝ) + 1)) := fun x ↦ by
    refine le_min (by have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x; linarith) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [sq_nonneg ((x : ℝ) - 5)]
  have hsum : ∑ v : V, ((11 - (G.degree v : ℝ)) / 12) ≤ (G.inducedDegenerateNum 2 : ℝ) :=
    (Finset.sum_le_sum fun v _ ↦ hpoint (G.degree v)).trans
      (sum_min_one_div_degree_add_one_le_inducedDegenerateNum G 2)
  have hdeg : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsum' : ((11 * Fintype.card V : ℝ) - 2 * (#G.edgeFinset : ℝ)) / 12 ≤
      (G.inducedDegenerateNum 2 : ℝ) := by
    calc ((11 * Fintype.card V : ℝ) - 2 * (#G.edgeFinset : ℝ)) / 12
        = ∑ v : V, ((11 - (G.degree v : ℝ)) / 12) := by
          simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, hdeg]
          ring
      _ ≤ (G.inducedDegenerateNum 2 : ℝ) := hsum
  exact_mod_cast show (11 : ℝ) * (Fintype.card V : ℝ) - 2 * (#G.edgeFinset : ℝ) ≤
      12 * (G.inducedDegenerateNum 2 : ℝ) by linarith

/-- Quadratic tangent minorant at `x = 7` for `d = 2` applied to Alon--Kahn--Seymour:
`45 * |V| - 6 * |E| ≤ 64 * a_2(G)`. -/
theorem fortyfive_card_sub_six_edges_le_sixtyfour_inducedDegenerateNum_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (45 : ℤ) * Fintype.card V - 6 * #G.edgeFinset ≤ 64 * G.inducedDegenerateNum 2 := by
  have hpoint : ∀ x : ℕ,
      (3 * (15 - (x : ℝ))) / 64 ≤ min (1 : ℝ) (((2 : ℝ) + 1) / ((x : ℝ) + 1)) := fun x ↦ by
    refine le_min (by have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x; linarith) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [sq_nonneg ((x : ℝ) - 7)]
  have hsum : ∑ v : V, ((3 * (15 - (G.degree v : ℝ))) / 64) ≤
      (G.inducedDegenerateNum 2 : ℝ) :=
    (Finset.sum_le_sum fun v _ ↦ hpoint (G.degree v)).trans
      (sum_min_one_div_degree_add_one_le_inducedDegenerateNum G 2)
  have hdeg : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsum' : ((45 * Fintype.card V : ℝ) - 6 * (#G.edgeFinset : ℝ)) / 64 ≤
      (G.inducedDegenerateNum 2 : ℝ) := by
    calc ((45 * Fintype.card V : ℝ) - 6 * (#G.edgeFinset : ℝ)) / 64
        = ∑ v : V, ((3 * (15 - (G.degree v : ℝ))) / 64) := by
          simp only [← Finset.sum_div, Finset.sum_sub_distrib, mul_sub, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hdeg]
          ring
      _ ≤ (G.inducedDegenerateNum 2 : ℝ) := hsum
  exact_mod_cast show (45 : ℝ) * (Fintype.card V : ℝ) - 6 * (#G.edgeFinset : ℝ) ≤
      64 * (G.inducedDegenerateNum 2 : ℝ) by linarith

end AlonKahnSeymour

/-! ### 2. Disjoint Unions, Subdivisions, and Girth-3 Forest Reduction -/

section StructuralOperations

/-- Decidable adjacency for `SimpleGraph.disjointUnion` when the index type has decidable
equality and each component graph has decidable adjacency. -/
instance instDecidableRelDisjointUnionAdj {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (SimpleGraph.disjointUnion G).Adj := fun x y ↦
  if h : x.1 = y.1 then
    decidable_of_iff ((G x.1).Adj x.2 (h ▸ y.2)) ⟨fun ha ↦ ⟨h, ha⟩, fun ⟨_, ha⟩ ↦ ha⟩
  else isFalse fun ⟨heq, _⟩ ↦ h heq

/-- An indexed disjoint union of `d`-subgraph-degenerate simple graphs is
`d`-subgraph-degenerate. -/
theorem IsSubgraphDegenerate.disjointUnion {ι : Type*} {W : ι → Type*}
    {G : ∀ i, SimpleGraph (W i)} {d : ℕ} (h : ∀ i, (G i).IsSubgraphDegenerate d) :
    (SimpleGraph.disjointUnion G).IsSubgraphDegenerate d := by
  intro S hSfin ⟨⟨i₀, v₀⟩, hv₀S⟩
  let Si : Set (W i₀) := Sigma.mk i₀ ⁻¹' S
  obtain ⟨u, huSi, hcard⟩ := h i₀ Si (hSfin.preimage sigma_mk_injective.injOn) ⟨v₀, hv₀S⟩
  refine ⟨⟨i₀, u⟩, huSi, ?_⟩
  have himg : {w ∈ S | (SimpleGraph.disjointUnion G).Adj ⟨i₀, u⟩ w} =
      Sigma.mk i₀ '' {z ∈ Si | (G i₀).Adj u z} := by
    ext ⟨j, w⟩
    simp only [Set.mem_ofPred_eq, disjointUnion_adj, Set.mem_image]
    refine ⟨fun ⟨hwS, heq, hadj⟩ ↦ ?_, ?_⟩
    · subst heq; exact ⟨w, ⟨hwS, hadj⟩, rfl⟩
    · rintro ⟨z, ⟨hzSi, hadj⟩, hmk⟩; obtain ⟨rfl, rfl⟩ := Sigma.mk.inj hmk; exact ⟨hzSi, rfl, hadj⟩
  rw [himg, Set.ncard_image_of_injective _ sigma_mk_injective]
  exact hcard

/-- The maximum induced `d`-degenerate subgraph order is additive over finite indexed disjoint
unions `SimpleGraph.disjointUnion`. -/
theorem inducedDegenerateNum_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) (d : ℕ) :
    (SimpleGraph.disjointUnion G).inducedDegenerateNum d =
      ∑ i : ι, (G i).inducedDegenerateNum d := by
  classical
  have : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ :=
      (SimpleGraph.disjointUnion G).exists_finset_isSubgraphDegenerate_induce_card_eq d
    let fiber (i : ι) : Finset (W i) :=
      S.preimage (Sigma.mk i) (fun _ _ _ _ h ↦ by cases h; rfl)
    have hmap : S = Finset.univ.biUnion fun i ↦ (fiber i).map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
      ext ⟨i, u⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hu ↦ ⟨i, u, Finset.mem_preimage.mpr hu, rfl⟩,
        by rintro ⟨j, v, hv, h⟩; cases h; exact Finset.mem_preimage.mp hv⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι)
        (fun i ↦ (fiber i).map ⟨Sigma.mk i, sigma_mk_injective⟩) := by
      intro i _ j _ hij; refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hxi
      obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hxj
      exact hij (congrArg Sigma.fst hv).symm
    have hcard : S.card = ∑ i : ι, (fiber i).card := by
      rw [hmap, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
    rw [← hScard, hcard]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let emb : (G i).induce (fiber i : Set (W i)) ↪g
        (SimpleGraph.disjointUnion G).induce (S : Set (Σ j, W j)) :=
      { toFun := fun u ↦ ⟨⟨i, u.1⟩, Finset.mem_preimage.mp u.2⟩
        inj' := fun u v h ↦ Subtype.ext (sigma_mk_injective (congrArg Subtype.val h))
        map_rel_iff' := fun {u v} ↦ SimpleGraph.disjointUnion_adj_mk_mk G i u.1 v.1 }
    exact (hS.of_embedding emb).card_le_inducedDegenerateNum
  · choose f hf using fun i : ι ↦ (G i).exists_finset_isSubgraphDegenerate_induce_card_eq d
    let S : Finset (Σ i, W i) := Finset.univ.sigma f
    have hiso : (SimpleGraph.disjointUnion G).induce (S : Set (Σ i, W i)) ≃g
        SimpleGraph.disjointUnion fun i ↦ (G i).induce ((f i : Finset (W i)) : Set (W i)) :=
      { toFun := fun ⟨⟨i, u⟩, hu⟩ ↦ ⟨i, ⟨u, (Finset.mem_sigma.mp hu).2⟩⟩
        invFun := fun ⟨i, ⟨u, hu⟩⟩ ↦ ⟨⟨i, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hu⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        map_rel_iff' := by
          rintro ⟨⟨i, u⟩, hu⟩ ⟨⟨j, v⟩, hv⟩
          simp only [induce_adj, disjointUnion_adj, Equiv.coe_fn_mk]
          exact ⟨by rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩, by rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩⟩ }
    have hSdeg :
        ((SimpleGraph.disjointUnion G).induce (S : Set (Σ i, W i))).IsSubgraphDegenerate d :=
      hiso.isSubgraphDegenerate_iff.mpr (IsSubgraphDegenerate.disjointUnion fun i ↦ (hf i).2)
    have hcardS : S.card = ∑ i : ι, (G i).inducedDegenerateNum d := by
      rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).1
    simpa [hcardS] using hSdeg.card_le_inducedDegenerateNum

/-- The degeneracy of a finite indexed disjoint union equals the supremum of component
degeneracies. -/
theorem degeneracy_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (SimpleGraph.disjointUnion G).degeneracy = Finset.univ.sup fun i ↦ (G i).degeneracy := by
  refine le_antisymm ?_ ?_
  · rw [degeneracy_le_iff_of_finite]
    exact IsSubgraphDegenerate.disjointUnion fun i ↦
      ((G i).degeneracy_le_iff_of_finite).mp
        (Finset.le_sup (f := fun i ↦ (G i).degeneracy) (Finset.mem_univ i))
  · refine Finset.sup_le fun i _ ↦ ?_
    let f : G i ↪g SimpleGraph.disjointUnion G :=
      { toFun := fun u ↦ ⟨i, u⟩
        inj' := sigma_mk_injective
        map_rel_iff' := fun {u v} ↦ SimpleGraph.disjointUnion_adj_mk_mk G i u v }
    exact degeneracy_le_of_embedding f

private lemma degree_disjointUnion_mk {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj]
    (i : ι) (u : W i) :
    (SimpleGraph.disjointUnion G).degree ⟨i, u⟩ = (G i).degree u := by
  symm
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ ⟨i, x⟩) ?_ (fun _ _ _ _ h ↦ sigma_mk_injective h) ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact (SimpleGraph.disjointUnion_adj_mk_mk G i u x).mpr hx
  · rintro ⟨j, y⟩ hy
    rw [mem_neighborFinset] at hy
    obtain ⟨hji, hadj⟩ := (disjointUnion_adj G ⟨i, u⟩ ⟨j, y⟩).mp hy
    dsimp only at hji hadj
    cases hji
    exact ⟨y, (mem_neighborFinset _ _ _).mpr hadj, rfl⟩

/-- Edge cardinality is additive over finite indexed disjoint unions. -/
theorem card_edgeFinset_disjointUnion {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj] :
    #(SimpleGraph.disjointUnion G).edgeFinset = ∑ i : ι, #(G i).edgeFinset := by
  have heq : (∑ v : Σ i, W i, (SimpleGraph.disjointUnion G).degree v) =
      ∑ i : ι, ∑ u : W i, (G i).degree u := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦
      degree_disjointUnion_mk G i u
  rw [(SimpleGraph.disjointUnion G).sum_degrees_eq_twice_card_edges] at heq
  simp_rw [fun i ↦ (G i).sum_degrees_eq_twice_card_edges, ← Finset.mul_sum] at heq
  omega

private lemma walkOfDisjointUnion_exists {ι : Type*} {W : ι → Type*}
    {G : ∀ i, SimpleGraph (W i)} {i : ι} {x y : Σ j, W j}
    (p : (SimpleGraph.disjointUnion G).Walk x y) (hx : x.1 = i) (hy : y.1 = i) :
    ∃ q : (G i).Walk (hx ▸ x.2) (hy ▸ y.2),
      q.length = p.length ∧
      q.support.map (fun u ↦ (⟨i, u⟩ : Σ j, W j)) = p.support := by
  induction p with
  | @nil z =>
    rcases z with ⟨j, u⟩
    dsimp only at hx hy; subst hx
    exact ⟨.nil, rfl, rfl⟩
  | @cons x y z hadj p' ih =>
    rcases x with ⟨j, u⟩; rcases y with ⟨m, w⟩
    dsimp only at hx; subst hx
    rcases hadj with ⟨hm, hadj'⟩
    dsimp only at hm hadj'; subst hm
    obtain ⟨q', hlen, hsupp⟩ := ih rfl hy
    exact ⟨.cons hadj' q', by rw [Walk.length_cons, hlen]; rfl,
      by rw [Walk.support_cons, List.map_cons, hsupp]; rfl⟩

/-- An indexed disjoint union has extended girth at least `k` whenever every component does. -/
theorem le_egirth_disjointUnion {ι : Type*} {W : ι → Type*} {G : ∀ i, SimpleGraph (W i)}
    {k : ℕ∞} (hk : ∀ i, k ≤ (G i).egirth) : k ≤ (SimpleGraph.disjointUnion G).egirth := by
  refine le_egirth.mpr fun ⟨i, a⟩ w hw ↦ ?_
  obtain ⟨q, hlen, hsupp⟩ := walkOfDisjointUnion_exists w rfl rfl
  let emb : G i →g SimpleGraph.disjointUnion G := ⟨fun u ↦ ⟨i, u⟩, fun h ↦ ⟨rfl, h⟩⟩
  have hmap_eq : q.map emb = w := Walk.ext_support (by rw [Walk.support_map]; exact hsupp)
  have hqcyc : q.IsCycle := Walk.IsCycle.of_map (f := emb) (hmap_eq ▸ hw)
  exact (hk i).trans (hlen ▸ hqcyc.egirth_le_length)

/-- **Tightness of Alon--Kahn--Seymour on disjoint unions of cliques**: for any finite family of
cliques, equality holds in `SimpleGraph.sum_min_one_div_degree_add_one_le_inducedDegenerateNum`. -/
theorem sum_min_one_div_degree_add_one_disjointUnion_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) (d : ℕ) :
    ∑ v : (Σ i : ι, Fin (s i)),
        min (1 : ℝ) (((d : ℝ) + 1) /
          (((SimpleGraph.disjointUnion fun i ↦ (⊤ : SimpleGraph (Fin (s i)))).degree v : ℝ) +
            1)) =
      ((SimpleGraph.disjointUnion fun i ↦ (⊤ : SimpleGraph (Fin (s i)))).inducedDegenerateNum d :
        ℝ) := by
  classical
  let G := SimpleGraph.disjointUnion fun i : ι ↦ (⊤ : SimpleGraph (Fin (s i)))
  have hdeg : ∀ i : ι, ∀ u : Fin (s i), G.degree ⟨i, u⟩ + 1 = s i := fun i u ↦ by
    rw [degree_disjointUnion_mk, complete_graph_degree, Fintype.card_fin]
    have := u.isLt; omega
  rw [Fintype.sum_sigma, inducedDegenerateNum_disjointUnion]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ u : Fin (s i),
      min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree ⟨i, u⟩ : ℝ) + 1)) =
        min (1 : ℝ) (((d : ℝ) + 1) / (s i : ℝ)) := fun u ↦ by
    have hcast : ((G.degree ⟨i, u⟩ : ℝ) + 1) = (s i : ℝ) := by exact_mod_cast hdeg i u
    rw [hcast]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inducedDegenerateNum_top_of_finite, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos (s i) with hs0 | hspos
  · simp [hs0]
  · have hs_pos : (0 : ℝ) < (s i : ℝ) := Nat.cast_pos.mpr hspos
    rw [Nat.cast_min, Nat.cast_add, Nat.cast_one]
    calc (s i : ℝ) * min (1 : ℝ) (((d : ℝ) + 1) / (s i : ℝ))
        = (s i : ℝ) * min ((s i : ℝ) / (s i : ℝ)) (((d : ℝ) + 1) / (s i : ℝ)) := by
          rw [div_self hs_pos.ne']
      _ = (s i : ℝ) * (min (s i : ℝ) ((d : ℝ) + 1) / (s i : ℝ)) := by
          rw [min_div_div_right hs_pos.le]
      _ = min (s i : ℝ) ((d : ℝ) + 1) := mul_div_cancel₀ _ hs_pos.ne'

/-- Elementary edge subdivision preserves `d`-subgraph-degeneracy whenever `2 ≤ d`. -/
theorem IsSubgraphDegenerate.subdivideEdge {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hd : 2 ≤ d) (hG : G.IsSubgraphDegenerate d) (e : Sym2 V) :
    (G.subdivideEdge e).IsSubgraphDegenerate d := by
  classical
  intro S hSfin hSne
  by_cases hr : Sum.inr () ∈ S
  · refine ⟨Sum.inr (), hr, ?_⟩
    rcases e with ⟨a, b⟩
    have hsub : {w ∈ S | (G.subdivideEdge s(a, b)).Adj (Sum.inr ()) w} ⊆
        ({Sum.inl a, Sum.inl b} : Set (V ⊕ Unit)) := by
      rintro (x | ⟨⟩) hw
      · simpa [Sym2.mem_iff] using (subdivideEdge_adj_inr_inl G s(a, b) () x).mp hw.2
      · exact (subdivideEdge_adj_inr_inr G s(a, b) () () hw.2).elim
    calc {w ∈ S | (G.subdivideEdge s(a, b)).Adj (Sum.inr ()) w}.ncard
        ≤ ({Sum.inl a, Sum.inl b} : Set (V ⊕ Unit)).ncard :=
          Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)
      _ ≤ ({Sum.inl b} : Set (V ⊕ Unit)).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ d := by simp; omega
  · let S₀ : Set V := Sum.inl ⁻¹' S
    have hS₀fin : S₀.Finite := hSfin.preimage Sum.inl_injective.injOn
    have hS₀ne : S₀.Nonempty := by
      obtain ⟨(x | ⟨⟩), hw⟩ := hSne
      · exact ⟨x, hw⟩
      · exact (hr hw).elim
    obtain ⟨v, hv, hcard⟩ := hG S₀ hS₀fin hS₀ne
    refine ⟨Sum.inl v, hv, ?_⟩
    have hsub : {w ∈ S | (G.subdivideEdge e).Adj (Sum.inl v) w} ⊆
        Sum.inl '' {u ∈ S₀ | G.Adj v u} := by
      rintro (u | ⟨⟩) hw
      · exact ⟨u, ⟨hw.1, ((subdivideEdge_adj_inl_inl G e v u).mp hw.2).1⟩, rfl⟩
      · exact (hr hw.1).elim
    calc {w ∈ S | (G.subdivideEdge e).Adj (Sum.inl v) w}.ncard
        ≤ (Sum.inl '' {u ∈ S₀ | G.Adj v u}).ncard :=
          Set.ncard_le_ncard hsub ((hS₀fin.sep (G.Adj v)).image Sum.inl)
      _ = {u ∈ S₀ | G.Adj v u}.ncard := Set.ncard_image_of_injective _ Sum.inl_injective
      _ ≤ d := hcard

/-- For every `k ≥ 3`, the cycle graph `cycleGraph k` has feedback vertex number `1`. -/
theorem feedbackVertexNum_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).feedbackVertexNum = 1 := by
  have : NeZero k := ⟨by omega⟩
  have hfvs : (cycleGraph k).IsFeedbackVertexSet ({(0 : Fin k)} : Set (Fin k)) := by
    rw [isFeedbackVertexSet_iff]
    refine isAcyclic_of_forall_adj_le_eq (fun v : ({(0 : Fin k)}ᶜ : Set (Fin k)) ↦ v.1.val) ?_
    have hstep : ∀ {v u : ({(0 : Fin k)}ᶜ : Set (Fin k))},
        (cycleGraph k).Adj v.1 u.1 → u.1.val ≤ v.1.val → v.1 = u.1 + 1 := fun {v u} hadj hle ↦ by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with huv | hvu
      · exfalso
        have hval : u.1.val = (v.1.val + 1) % k := by
          rw [huv, Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ k)]
        rcases eq_or_lt_of_le (by omega : v.1.val + 1 ≤ k) with heq | hlt'
        · rw [heq, Nat.mod_self] at hval; exact u.2 (Fin.ext hval)
        · rw [Nat.mod_eq_of_lt hlt'] at hval; omega
      · exact hvu
    intro v u w hvu hvw hleu hlew
    exact Subtype.ext (add_right_cancel ((hstep hvu hleu).symm.trans (hstep hvw hlew)))
  refine le_antisymm (by simpa using hfvs.feedbackVertexNum_le) ?_
  have hnot : ¬ (cycleGraph k).IsFeedbackVertexSet ∅ := by
    rw [isFeedbackVertexSet_empty]; exact not_isAcyclic_cycleGraph hk
  have hne : (cycleGraph k).feedbackVertexNum ≠ 0 :=
    fun h0 ↦ hnot (isFeedbackVertexSet_empty.mpr (feedbackVertexNum_eq_zero.mp h0))
  exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)

/-- For every `k ≥ 3`, `(cycleGraph k).inducedDegenerateNum 1 = k - 1`. -/
theorem inducedDegenerateNum_one_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).inducedDegenerateNum 1 = k - 1 := by
  have hadd := (cycleGraph k).inducedDegenerateNum_one_add_toNat_feedbackVertexNum
  rw [feedbackVertexNum_cycleGraph hk, ENat.toNat_one, Fintype.card_fin] at hadd
  omega

private lemma cycle_component_fvs_of_degree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 2)
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) :
    let S : Finset V := c.support.toFinset
    3 ≤ S.card ∧ G.IsCompClosed (S : Set V) ∧ (∀ v ∈ S, G.degree v = 2) ∧
      (G.induce (S : Set V)).IsFeedbackVertexSet
        ({⟨a, List.mem_toFinset.mpr c.start_mem_support⟩} : Set (S : Set V)) := by
  have hnbr_eq : ∀ u ∈ c.support, c.toSubgraph.neighborSet u = G.neighborSet u := fun u hu ↦
    Set.eq_of_subset_of_ncard_le (fun _ hw ↦ c.toSubgraph.adj_sub hw)
      (by rw [hc.ncard_neighborSet_toSubgraph_eq_two hu, G.ncard_neighborSet]; exact hdeg u)
      (Set.toFinite _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc3 : 3 ≤ c.length := hc.three_le_length
    have hsub :
        ({c.getVert 1, c.getVert 2, c.getVert c.length} : Finset V) ⊆ c.support.toFinset := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (c.getVert_mem_support _)
    have h12 : c.getVert 1 ≠ c.getVert 2 :=
      hc.getVert_injOn.ne (by simp; omega) (by simp; omega) (by omega)
    have h13 : c.getVert 1 ≠ c.getVert c.length :=
      hc.getVert_injOn.ne (by simp; omega) (by simp; omega) (by omega)
    have h23 : c.getVert 2 ≠ c.getVert c.length :=
      hc.getVert_injOn.ne (by simp; omega) (by simp; omega) (by omega)
    have hnotmem : c.getVert 1 ∉ ({c.getVert 2, c.getVert c.length} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h13⟩
    calc 3 = ({c.getVert 1, c.getVert 2, c.getVert c.length} : Finset V).card := by
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair h23]
      _ ≤ c.support.toFinset.card := Finset.card_le_card hsub
  · intro u v hu hadj
    rw [Finset.mem_coe, List.mem_toFinset] at hu ⊢
    have hv : v ∈ c.toSubgraph.neighborSet u := (hnbr_eq u hu).symm ▸ hadj
    exact c.mem_support_of_adj_toSubgraph hv.symm
  · intro u hu
    rw [List.mem_toFinset] at hu
    rw [← G.ncard_neighborSet, ← hnbr_eq u hu, hc.ncard_neighborSet_toSubgraph_eq_two hu]
  · rw [isFeedbackVertexSet_iff]
    let V0 := ↥(({⟨a, List.mem_toFinset.mpr c.start_mem_support⟩}ᶜ :
      Set (c.support.toFinset : Set V)))
    let idx : V0 → ℕ := fun x ↦
      Classical.choose (c.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp x.1.2))
    have hidx : ∀ x : V0, c.getVert (idx x) = x.1.1 ∧ 1 ≤ idx x ∧ idx x < c.length := fun x ↦ by
      have hs := Classical.choose_spec
        (c.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp x.1.2))
      have hne : x.1.1 ≠ a := fun h ↦ x.2 (Subtype.ext h)
      have hne_end : idx x ≠ 0 ∧ idx x ≠ c.length := by
        simpa [hs.1, hne] using (hc.getVert_endpoint_iff hs.2).not
      exact ⟨hs.1, Nat.one_le_iff_ne_zero.mpr hne_end.1, lt_of_le_of_ne hs.2 hne_end.2⟩
    refine isAcyclic_of_forall_adj_le_eq idx fun x y z hxy hxz hy hz ↦ ?_
    have hprev : ∀ {w : V0}, G.Adj x.1.1 w.1.1 → idx w ≤ idx x →
        w.1.1 = c.getVert (idx x - 1) := fun {w} hxw hle ↦ by
      obtain ⟨hx_v, hx1, hxlt⟩ := hidx x
      obtain ⟨hw_v, hw1, hwlt⟩ := hidx w
      have hwmem : w.1.1 ∈ c.toSubgraph.neighborSet (c.getVert (idx x)) := by
        rw [hx_v, hnbr_eq x.1.1 (List.mem_toFinset.mp x.1.2)]; exact hxw
      rw [hc.neighborSet_toSubgraph_internal (by omega) hxlt] at hwmem
      rcases hwmem with h1 | h2
      · exact h1
      · exfalso
        have hne_len : idx x + 1 ≠ c.length := fun hlen ↦
          w.2 (Subtype.ext (h2.trans ((congrArg c.getVert hlen).trans c.getVert_length)))
        have hinj := hc.getVert_injOn (by simp; omega) (by simp; omega)
          (hw_v.trans h2)
        omega
    exact Subtype.ext (Subtype.ext ((hprev hxy hy).trans (hprev hxz hz).symm))

private lemma card_edgeFinset_compClosed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : G.IsCompClosed (S : Set V)) :
    2 * #G.edgeFinset = ∑ v ∈ S, G.degree v + 2 * #(G.induce (Sᶜ : Set V)).edgeFinset := by
  have hsum : ∑ v : V, G.degree v = ∑ v ∈ S, G.degree v + ∑ v ∈ Sᶜ, G.degree v := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hcomp : ∑ v ∈ Sᶜ, G.degree v = ∑ v : (Sᶜ : Set V), (G.induce (Sᶜ : Set V)).degree v := by
    refine Finset.sum_bij (fun v hv ↦ (⟨v, Finset.mem_compl.mp hv⟩ : (Sᶜ : Set V)))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun v _ ↦ ⟨v.1, Finset.mem_compl.mpr v.2, rfl⟩) fun v hv ↦ ?_
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun w hw ↦ ⟨w, hS.compl (Finset.mem_compl.mp hv) ((mem_neighborFinset G v w).mp hw)⟩)
      (fun w hw ↦ (mem_neighborFinset (G.induce (Sᶜ : Set V)) _ _).mpr
        ((mem_neighborFinset G v w).mp hw))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.1, (mem_neighborFinset G v w.1).mpr
        ((mem_neighborFinset (G.induce (Sᶜ : Set V)) ⟨v, Finset.mem_compl.mp hv⟩ w).mp hw),
        Subtype.ext rfl⟩)
  rw [← G.sum_degrees_eq_twice_card_edges, hsum, hcomp,
    (G.induce (Sᶜ : Set V)).sum_degrees_eq_twice_card_edges]

private lemma card_edgeFinset_eq_degree_add_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #G.edgeFinset = G.degree v + #(G.induce {x : V | x ≠ v}).edgeFinset := by
  let emb : Sym2 {x : V | x ≠ v} ↪ Sym2 V :=
    Function.Embedding.sym2Map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : Disjoint (G.incidenceFinset v) ((G.induce {x : V | x ≠ v}).edgeFinset.map emb) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he2
    have hmem : v ∈ emb e' := (mem_incidenceFinset.mp he1).2
    rcases Sym2.mem_map.mp hmem with ⟨x, _, hxv⟩
    exact x.2 hxv
  have heq : G.edgeFinset =
      G.incidenceFinset v ∪ (G.induce {x : V | x ≠ v}).edgeFinset.map emb := by
    ext e
    simp only [Finset.mem_union, Finset.mem_map]
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, mem_incidenceFinset, mk'_mem_incidenceSet_iff,
      emb, Function.Embedding.sym2Map_apply]
    constructor
    · intro hab
      by_cases ha : a = v
      · exact Or.inl ⟨hab, Or.inl ha.symm⟩
      · by_cases hb : b = v
        · exact Or.inl ⟨hab, Or.inr hb.symm⟩
        · exact Or.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
    · rintro (⟨hab, _⟩ | ⟨e', he', heq'⟩)
      · exact hab
      · induction e' using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk, Function.Embedding.coeFn_mk, Sym2.eq_iff] at heq'
        rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he'
        · exact he'.symm
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, G.card_incidenceFinset_eq_degree]

private lemma three_mul_toNat_fvs_le_card_edgeFinset_aux :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 3 * G.feedbackVertexNum.toNat ≤ #G.edgeFinset := by
  intro n V _ G _ hcard
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hv3 : ∃ v : V, 3 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hv3
      let V' := ↥({x : V | x ≠ v} : Set V)
      let G' : SimpleGraph V' := G.induce {x : V | x ≠ v}
      have hcard' : Fintype.card V' = n - 1 := by
        have hcomp : Fintype.card {x : V // ¬ x = v} = Fintype.card V - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        exact hcomp.trans (by omega)
      have hih := ih (n - 1) (by have := Fintype.card_pos_iff.mpr ⟨v⟩; omega) V' G' hcard'
      have hedge := card_edgeFinset_eq_degree_add_induce_ne G v
      have hedge_eq : #(G.induce {x : V | x ≠ v}).edgeFinset = #G'.edgeFinset := by
        simp only [← card_edgeSet, ← Nat.card_eq_fintype_card]; rfl
      rw [hedge_eq] at hedge
      have hfvs : G.feedbackVertexNum.toNat ≤ 1 + G'.feedbackVertexNum.toNat := by
        obtain ⟨T', hT'card, hT'⟩ := G'.feedbackVertexNum_exists
        let T : Set V := insert v (Subtype.val '' T')
        have hTfvs : G.IsFeedbackVertexSet T := by
          rw [isFeedbackVertexSet_iff]
          let emb : G.induce Tᶜ ↪g G'.induce T'ᶜ :=
            { toFun := fun ⟨x, hx⟩ ↦
                ⟨⟨x, fun hxv ↦ hx (hxv ▸ Set.mem_insert v _)⟩,
                  fun hxT' ↦ hx (Set.mem_insert_of_mem v ⟨_, hxT', rfl⟩)⟩
              inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
              map_rel_iff' := by intro _ _; rfl }
          exact (isFeedbackVertexSet_iff.mp hT').comap emb.toHom emb.injective
        have hTenc : T.encard ≤ 1 + T'.encard := calc
          T.encard ≤ (Subtype.val '' T').encard + 1 := Set.encard_insert_le _ v
          _ = 1 + T'.encard := by rw [Subtype.val_injective.encard_image, add_comm]
        rw [hT'card] at hTenc
        have hle := hTfvs.feedbackVertexNum_le.trans hTenc
        rw [← ENat.natCast_le_natCast, Nat.cast_add, Nat.cast_one,
          ENat.natCast_toNat G.feedbackVertexNum_ne_top_of_finite,
          ENat.natCast_toNat G'.feedbackVertexNum_ne_top_of_finite]
        exact hle
      omega
    · push Not at hv3
      have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ Nat.lt_succ_iff.mp (hv3 v)
      by_cases hacyc : G.IsAcyclic
      · rw [feedbackVertexNum_eq_zero.mpr hacyc, ENat.toNat_zero]; simp
      · obtain ⟨a, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hacyc
        obtain ⟨hS3, hSclosed, hSdeg, hSfvs⟩ := cycle_component_fvs_of_degree_le_two hdeg2 hc
        let S : Finset V := c.support.toFinset
        let V' := ↥(Sᶜ : Set V)
        let G' : SimpleGraph V' := G.induce (Sᶜ : Set V)
        have hS3' : 3 ≤ S.card := hS3
        have hcard_lt : Fintype.card V' < n := by
          have hsub : (Sᶜ : Finset V).card + S.card = Fintype.card V :=
            Finset.card_compl_add_card S
          have hcoe : Fintype.card V' = (Sᶜ : Finset V).card := by
            simp only [V', ← Finset.coe_compl]; exact Fintype.card_coe _
          omega
        have hih := ih (Fintype.card V') hcard_lt V' G' rfl
        have hfvs_eq := hSclosed.feedbackVertexNum_eq_add
        have hfvs_S : (G.induce (S : Set V)).feedbackVertexNum.toNat ≤ 1 := by
          have hle := hSfvs.feedbackVertexNum_le
          rw [Set.encard_singleton] at hle
          exact ENat.toNat_le_of_le_natCast hle
        have htoNat_eq : G.feedbackVertexNum.toNat =
            (G.induce (S : Set V)).feedbackVertexNum.toNat + G'.feedbackVertexNum.toNat := by
          rw [hfvs_eq, ENat.toNat_add feedbackVertexNum_ne_top_of_finite
            feedbackVertexNum_ne_top_of_finite]
        have h2E := card_edgeFinset_compClosed G hSclosed
        have h2E_eq : #(G.induce (Sᶜ : Set V)).edgeFinset = #G'.edgeFinset := by
          simp only [← card_edgeSet, ← Nat.card_eq_fintype_card]; rfl
        rw [h2E_eq] at h2E
        have hsumS : ∑ v ∈ S, G.degree v = 2 * S.card := by
          calc ∑ v ∈ S, G.degree v = ∑ _v ∈ S, 2 := Finset.sum_congr rfl fun v hv ↦ hSdeg v hv
            _ = 2 * S.card := by simp [mul_comm]
        rw [hsumS] at h2E
        have hE_add : #G.edgeFinset = S.card + #G'.edgeFinset := by omega
        omega

/-- **Unconditional girth-`3` forest-edge bound** (`k = 3` base case of the girth-forest
conjecture): every finite simple graph `G` satisfies
`3 * Fintype.card V ≤ 3 * G.inducedDegenerateNum 1 + #G.edgeFinset` (equivalently
`Fintype.card V - #G.edgeFinset / 3 ≤ G.inducedDegenerateNum 1`). -/
theorem three_mul_card_le_three_mul_inducedDegenerateNum_add_card_edgeFinset {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    3 * Fintype.card V ≤ 3 * G.inducedDegenerateNum 1 + #G.edgeFinset := by
  classical
  have h1 := three_mul_toNat_fvs_le_card_edgeFinset_aux (Fintype.card V) V G rfl
  have h2 := G.inducedDegenerateNum_one_add_toNat_feedbackVertexNum
  omega

end StructuralOperations

/-! ### 3. The Infimal Degeneracy-to-Induced Ratio `SimpleGraph.degeneracyInducedRatioInf` -/

section DegeneracyRatioInf

/-- The infimal induced-`d`-degenerate subgraph ratio
$\alpha_d(k) := \inf \{ a_d(G) / |V(G)| : G \text{ finite nonempty}, d^*(G) = k \}$. -/
noncomputable def degeneracyInducedRatioInf (d k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)),
    G.degeneracy = k ∧ r = (G.inducedDegenerateNum d : ℝ) / (n : ℝ)}

/-- Definitional expansion of `SimpleGraph.degeneracyInducedRatioInf`. -/
theorem degeneracyInducedRatioInf_def (d k : ℕ) :
    degeneracyInducedRatioInf d k =
      sInf {r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)),
        G.degeneracy = k ∧ r = (G.inducedDegenerateNum d : ℝ) / (n : ℝ)} := rfl

private lemma ratioSet_nonempty (d k : ℕ) :
    ({r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)),
      G.degeneracy = k ∧ r = (G.inducedDegenerateNum d : ℝ) / (n : ℝ)}).Nonempty := by
  refine ⟨(((⊤ : SimpleGraph (Fin (k + 1))).inducedDegenerateNum d : ℝ) / (k + 1 : ℕ)),
    k + 1, Nat.succ_pos k, (⊤ : SimpleGraph (Fin (k + 1))), ?_, rfl⟩
  rw [degeneracy_top_of_finite, Nat.card_fin]; omega

private lemma ratioSet_bddBelow (d k : ℕ) :
    BddBelow {r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)),
      G.degeneracy = k ∧ r = (G.inducedDegenerateNum d : ℝ) / (n : ℝ)} :=
  ⟨0, by rintro r ⟨n, _, G, _, rfl⟩; positivity⟩

/-- Universe-polymorphic characterization of `SimpleGraph.degeneracyInducedRatioInf`: taking the
infimum over all finite nonempty graphs `G : SimpleGraph V` (`V : Type u`) with `G.degeneracy = k`
yields the exact same real number. -/
theorem degeneracyInducedRatioInf_eq_sInf_type.{u} (d k : ℕ) :
    degeneracyInducedRatioInf d k =
      sInf {r : ℝ | ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
        G.degeneracy = k ∧ r = (G.inducedDegenerateNum d : ℝ) / (Fintype.card V : ℝ)} := by
  rw [degeneracyInducedRatioInf_def]
  congr 1; ext r; constructor
  · rintro ⟨n, hn, G, hdeg, rfl⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let iso : G.comap (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n) ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
    refine ⟨ULift.{u} (Fin n), inferInstance, inferInstance, _, iso.degeneracy_eq.trans hdeg, ?_⟩
    rw [iso.inducedDegenerateNum_eq, Fintype.card_congr Equiv.ulift, Fintype.card_fin]
  · rintro ⟨V, _, _, G, hdeg, rfl⟩
    let e := (Fintype.equivFin V).symm; let iso : G.comap e ≃g G := ⟨e, Iff.rfl⟩
    refine ⟨Fintype.card V, Fintype.card_pos, G.comap e, iso.degeneracy_eq.trans hdeg, ?_⟩
    rw [iso.inducedDegenerateNum_eq]

/-- For every finite nonempty graph `G` with `G.degeneracy = k`,
`degeneracyInducedRatioInf d k ≤ G.inducedDegenerateNum d / Fintype.card V`. -/
theorem degeneracyInducedRatioInf_le {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {d k : ℕ} (hdeg : G.degeneracy = k) :
    degeneracyInducedRatioInf d k ≤ (G.inducedDegenerateNum d : ℝ) / (Fintype.card V : ℝ) := by
  rw [degeneracyInducedRatioInf_def]
  refine csInf_le (ratioSet_bddBelow d k) ?_
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let iso : G.comap e ≃g G := ⟨e, Iff.rfl⟩
  refine ⟨Fintype.card V, Fintype.card_pos, G.comap e, iso.degeneracy_eq.trans hdeg, ?_⟩
  rw [iso.inducedDegenerateNum_eq]

/-- Lower-bound criterion for `SimpleGraph.degeneracyInducedRatioInf`: any uniform lower bound on
`(G.inducedDegenerateNum d : ℝ) / n` across finite nonempty graphs `G : SimpleGraph (Fin n)` of
degeneracy `k` bounds `degeneracyInducedRatioInf d k` from below. -/
theorem le_degeneracyInducedRatioInf {d k : ℕ} {c : ℝ}
    (hc : ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)),
      G.degeneracy = k → c ≤ (G.inducedDegenerateNum d : ℝ) / (n : ℝ)) :
    c ≤ degeneracyInducedRatioInf d k := by
  rw [degeneracyInducedRatioInf_def]
  refine le_csInf (ratioSet_nonempty d k) ?_
  rintro r ⟨n, hn, G, hdeg, rfl⟩
  exact hc n hn G hdeg

/-- Clow--Kim--Stacho general lower bound on `degeneracyInducedRatioInf`:
`(d + 1) / (k + d + 1) ≤ degeneracyInducedRatioInf d k`. -/
theorem div_le_degeneracyInducedRatioInf (d k : ℕ) :
    ((d : ℝ) + 1) / ((k : ℝ) + (d : ℝ) + 1) ≤ degeneracyInducedRatioInf d k := by
  refine le_degeneracyInducedRatioInf fun n hn G hdeg ↦ ?_
  have hnat := mul_inducedDegenerateNum_ge_of_isSubgraphDegenerate
    (hdeg ▸ G.isSubgraphDegenerate_degeneracy_of_finite) d
  rw [Fintype.card_fin] at hnat
  have hcast : ((d : ℝ) + 1) * (n : ℝ) ≤
      ((k : ℝ) + (d : ℝ) + 1) * (G.inducedDegenerateNum d : ℝ) := by exact_mod_cast hnat
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hn)]
  linarith

/-- Complete-graph upper bound on `degeneracyInducedRatioInf`: for `d ≤ k`,
`degeneracyInducedRatioInf d k ≤ (d + 1) / (k + 1)`. -/
theorem degeneracyInducedRatioInf_le_div_add_one {d k : ℕ} (hdk : d ≤ k) :
    degeneracyInducedRatioInf d k ≤ ((d : ℝ) + 1) / ((k : ℝ) + 1) := by
  have hdeg : (⊤ : SimpleGraph (Fin (k + 1))).degeneracy = k := by
    rw [degeneracy_top_of_finite, Nat.card_fin]; omega
  have hle := degeneracyInducedRatioInf_le (d := d) hdeg
  have ha : (⊤ : SimpleGraph (Fin (k + 1))).inducedDegenerateNum d = d + 1 := by
    rw [inducedDegenerateNum_top_of_finite, Fintype.card_fin]
    exact min_eq_right (by omega)
  rw [ha, Fintype.card_fin] at hle
  simpa [Nat.cast_add, Nat.cast_one] using hle

/-- Two-sided bounds on `degeneracyInducedRatioInf 1 k`:
`2 / (k + 2) ≤ degeneracyInducedRatioInf 1 k ≤ 2 / (k + 1)` for all `k : ℕ`. -/
theorem degeneracyInducedRatioInf_one_bounds (k : ℕ) :
    2 / ((k : ℝ) + 2) ≤ degeneracyInducedRatioInf 1 k ∧
      degeneracyInducedRatioInf 1 k ≤ 2 / ((k : ℝ) + 1) := by
  refine ⟨?_, ?_⟩
  · have h := div_le_degeneracyInducedRatioInf 1 k
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num,
      show (k : ℝ) + ((1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by norm_num; ring] at h
    exact h
  · cases k with
    | zero =>
      have hdeg : (⊤ : SimpleGraph (Fin 1)).degeneracy = 0 := by
        rw [degeneracy_top_of_finite, Nat.card_fin]
      have hle := degeneracyInducedRatioInf_le (d := 1) hdeg
      have ha : (⊤ : SimpleGraph (Fin 1)).inducedDegenerateNum 1 = 1 := by
        rw [inducedDegenerateNum_top_of_finite, Fintype.card_fin]; decide
      rw [ha, Fintype.card_fin] at hle
      norm_num at hle ⊢
      exact hle.trans (by norm_num)
    | succ m =>
      have h := degeneracyInducedRatioInf_le_div_add_one (d := 1) (k := m + 1) (by omega)
      rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at h
      simpa [Nat.cast_add, Nat.cast_one] using h

/-- Exact value `degeneracyInducedRatioInf 1 3 = 1 / 2`. -/
theorem degeneracyInducedRatioInf_one_three : degeneracyInducedRatioInf 1 3 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have h := degeneracyInducedRatioInf_le_div_add_one (d := 1) (k := 3) (by omega)
    norm_num at h ⊢; exact h
  · refine le_degeneracyInducedRatioInf fun n hn G hdeg ↦ ?_
    have hadd := card_le_inducedDegenerateNum_add_of_isSubgraphDegenerate (d := 1) (k := 3)
      (by omega) (hdeg ▸ G.isSubgraphDegenerate_degeneracy_of_finite)
    have heq : G.inducedDegenerateNum (3 - 1 - 1) = G.inducedDegenerateNum 1 := rfl
    rw [Fintype.card_fin, heq] at hadd
    have hcast : (n : ℝ) ≤ 2 * (G.inducedDegenerateNum 1 : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * G.inducedDegenerateNum 1)
    rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hn)]
    linarith

private instance instDecidableRelSubdivideEdgeAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    DecidableRel (G.subdivideEdge e).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (G.Adj x y ∧ s(x, y) ≠ e))
  | .inl x, .inr () => inferInstanceAs (Decidable (x ∈ e))
  | .inr (), .inl y => inferInstanceAs (Decidable (y ∈ e))
  | .inr (), .inr () => isFalse fun h ↦ h

private lemma not_isAcyclic_induce_of_cycle3 {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hacyc : (G.induce S).IsAcyclic) {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) (h1 : x ≠ y) (h2 : y ≠ z)
    (h3 : z ≠ x) : False := by
  let f : Copy (cycleGraph 3) (G.induce S) :=
    { toHom :=
        { toFun
            | 0 => ⟨x, hx⟩
            | 1 => ⟨y, hy⟩
            | 2 => ⟨z, hz⟩
          map_rel' := fun {a b} hadj ↦ by
            fin_cases a <;> fin_cases b <;> rw [cycleGraph_adj] at hadj <;>
              first
              | exact absurd hadj (by decide)
              | exact hxy | exact hxy.symm
              | exact hyz | exact hyz.symm
              | exact hzx | exact hzx.symm }
      injective' := fun a b hab ↦ by
        have h' := congrArg Subtype.val hab
        fin_cases a <;> fin_cases b <;>
          first
          | rfl
          | exact absurd h' h1 | exact absurd h'.symm h1
          | exact absurd h' h2 | exact absurd h'.symm h2
          | exact absurd h' h3 | exact absurd h'.symm h3 }
  exact not_isAcyclic_cycleGraph (by decide : 3 ≤ 3) (hacyc.comap f.toHom f.injective)

private lemma not_isAcyclic_induce_of_cycle4 {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hacyc : (G.induce S).IsAcyclic) {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : False := by
  let f : Copy (cycleGraph 4) (G.induce S) :=
    { toHom :=
        { toFun
            | 0 => ⟨a, ha⟩
            | 1 => ⟨b, hb⟩
            | 2 => ⟨c, hc⟩
            | 3 => ⟨d, hd⟩
          map_rel' := fun {u v} hadj ↦ by
            fin_cases u <;> fin_cases v <;> rw [cycleGraph_adj] at hadj <;>
              first
              | exact absurd hadj (by decide)
              | exact hab | exact hab.symm | exact hbc | exact hbc.symm
              | exact hcd | exact hcd.symm | exact hda | exact hda.symm }
      injective' := fun u v huv ↦ by
        have h' := congrArg Subtype.val huv
        fin_cases u <;> fin_cases v <;>
          first
          | rfl
          | exact absurd h' h1 | exact absurd h'.symm h1
          | exact absurd h' h2 | exact absurd h'.symm h2
          | exact absurd h' h3 | exact absurd h'.symm h3
          | exact absurd h' h4 | exact absurd h'.symm h4
          | exact absurd h' h5 | exact absurd h'.symm h5
          | exact absurd h' h6 | exact absurd h'.symm h6 }
  exact not_isAcyclic_cycleGraph (by decide : 3 ≤ 4) (hacyc.comap f.toHom f.injective)

/-- The `1`-edge subdivision of `K₄` has degeneracy `2`. -/
theorem degeneracy_subdivideEdge_completeGraph_fin_four :
    ((completeGraph (Fin 4)).subdivideEdge s(0, 1)).degeneracy = 2 := by
  let K4' := (completeGraph (Fin 4)).subdivideEdge s(0, 1)
  have hle2 : K4'.degeneracy ≤ 2 := by
    let ord : Fin 5 ≃ Fin 4 ⊕ Unit :=
      { toFun | 0 => .inl 2 | 1 => .inl 3 | 2 => .inl 0 | 3 => .inl 1 | 4 => .inr ()
        invFun | .inl 0 => 2 | .inl 1 => 3 | .inl 2 => 0 | .inl 3 => 1 | .inr () => 4
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun | .inl x => by fin_cases x <;> rfl | .inr () => rfl }
    have hord : K4'.IsDegeneracyOrdering 2 ord := by
      rw [isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
      intro i; fin_cases i <;> decide
    exact hord.isSubgraphDegenerate.degeneracy_le
  have hnot1 : ¬ K4'.degeneracy ≤ 1 := by
    rw [degeneracy_le_iff_of_finite, isSubgraphDegenerate_one_iff_isAcyclic]
    intro hacyc
    exact not_isAcyclic_induce_of_cycle3 ((hacyc.induce Set.univ))
      (Set.mem_univ (Sum.inl 0)) (Set.mem_univ (Sum.inl 2)) (Set.mem_univ (Sum.inl 3))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact le_antisymm hle2 (Nat.lt_of_not_ge hnot1)

/-- The `1`-edge subdivision of `K₄` has maximum induced forest order `a₁(K₄') = 3`. -/
theorem inducedDegenerateNum_one_subdivideEdge_completeGraph_fin_four :
    ((completeGraph (Fin 4)).subdivideEdge s(0, 1)).inducedDegenerateNum 1 = 3 := by
  let K4' := (completeGraph (Fin 4)).subdivideEdge s(0, 1)
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ := K4'.exists_finset_isSubgraphDegenerate_induce_card_eq 1
    rw [← hScard]
    by_contra! hgt
    have hacyc : (K4'.induce (S : Set (Fin 4 ⊕ Unit))).IsAcyclic :=
      isSubgraphDegenerate_one_iff_isAcyclic.mp hS
    have hall : ∀ v : Fin 4 ⊕ Unit, v ∉ S → ∀ w : Fin 4 ⊕ Unit, w ≠ v → w ∈ S := fun v hv w hw ↦ by
      by_contra hwS
      have hsub : S ⊆ (Finset.univ.erase v).erase w := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hzw ↦ hwS (hzw ▸ hz),
          Finset.mem_erase.mpr ⟨fun hzv ↦ hv (hzv ▸ hz), Finset.mem_univ z⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hle
      omega
    by_cases h2 : Sum.inl 2 ∈ S
    · by_cases h3 : Sum.inl 3 ∈ S
      · by_cases h0 : Sum.inl 0 ∈ S
        · exact not_isAcyclic_induce_of_cycle3 hacyc h0 h2 h3
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact not_isAcyclic_induce_of_cycle3 hacyc (hall _ h0 (Sum.inl 1) (by decide)) h2 h3
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact not_isAcyclic_induce_of_cycle4 hacyc
          (hall _ h3 (Sum.inl 0) (by decide)) (hall _ h3 (Sum.inr ()) (by decide))
          (hall _ h3 (Sum.inl 1) (by decide)) h2
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isAcyclic_induce_of_cycle4 hacyc
        (hall _ h2 (Sum.inl 0) (by decide)) (hall _ h2 (Sum.inr ()) (by decide))
        (hall _ h2 (Sum.inl 1) (by decide)) (hall _ h2 (Sum.inl 3) (by decide))
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · let S : Finset (Fin 4 ⊕ Unit) := {Sum.inl 0, Sum.inl 1, Sum.inl 2}
    have hSacyc : (K4'.induce (S : Set (Fin 4 ⊕ Unit))).IsAcyclic := by
      refine isAcyclic_of_forall_adj_le_eq (fun v : (S : Set (Fin 4 ⊕ Unit)) ↦
        match v.1 with | Sum.inl 0 => (0 : ℕ) | Sum.inl 2 => 1 | _ => 2) ?_
      rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv huw hvle hwle
      rw [induce_adj] at huv huw
      dsimp only [K4'] at huv huw hvle hwle
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv hw
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl <;>
        first
        | rfl
        | exact absurd huv (by decide)
        | exact absurd huw (by decide)
        | exact absurd hvle (by decide)
        | exact absurd hwle (by decide)
    have hcard : S.card = 3 := by decide
    calc 3 = S.card := hcard.symm
      _ ≤ K4'.inducedDegenerateNum 1 :=
        hSacyc.isSubgraphDegenerate_one.card_le_inducedDegenerateNum

/-- `K₄` with one edge subdivided witnesses `degeneracyInducedRatioInf 1 2 ≤ 3 / 5 < 2 / 3`. -/
theorem degeneracyInducedRatioInf_one_two_le_three_fifths :
    degeneracyInducedRatioInf 1 2 ≤ 3 / 5 := by
  have hle := degeneracyInducedRatioInf_le (d := 1)
    degeneracy_subdivideEdge_completeGraph_fin_four
  rw [inducedDegenerateNum_one_subdivideEdge_completeGraph_fin_four, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit] at hle
  norm_num at hle ⊢
  exact hle

end DegeneracyRatioInf

/-! ### 4. Open Conjectures, Unconditional Base Cases, and Tightness -/

section OpenConjectures

/-- **Clow--Kim--Stacho Conjecture (2-degenerate induced forest ratio)**:
$\alpha_1(2) = \frac{3}{5}$. -/
def TwoDegenerateInducedForestConjecture : Prop :=
  degeneracyInducedRatioInf 1 2 = 3 / 5

/-- Definitional expansion of `SimpleGraph.TwoDegenerateInducedForestConjecture`. -/
theorem twoDegenerateInducedForestConjecture_def :
    TwoDegenerateInducedForestConjecture = (degeneracyInducedRatioInf 1 2 = 3 / 5) := rfl

/-- Characterization of `SimpleGraph.TwoDegenerateInducedForestConjecture`. -/
@[simp, grind =]
theorem twoDegenerateInducedForestConjecture_iff :
    TwoDegenerateInducedForestConjecture ↔ degeneracyInducedRatioInf 1 2 = 3 / 5 := Iff.rfl

/-- **Clow--Kim--Stacho Conjecture (individual parameter pair `(k, d)`)**:
$\alpha_d(k) = \frac{d + 1}{k + 1}$. -/
def DegeneracyInducedRatioConjectureFor (k d : ℕ) : Prop :=
  degeneracyInducedRatioInf d k = ((d : ℝ) + 1) / ((k : ℝ) + 1)

/-- Definitional expansion of `SimpleGraph.DegeneracyInducedRatioConjectureFor`. -/
theorem degeneracyInducedRatioConjectureFor_def (k d : ℕ) :
    DegeneracyInducedRatioConjectureFor k d =
      (degeneracyInducedRatioInf d k = ((d : ℝ) + 1) / ((k : ℝ) + 1)) := rfl

/-- Characterization of `SimpleGraph.DegeneracyInducedRatioConjectureFor`. -/
@[simp, grind =]
theorem degeneracyInducedRatioConjectureFor_iff (k d : ℕ) :
    DegeneracyInducedRatioConjectureFor k d ↔
      degeneracyInducedRatioInf d k = ((d : ℝ) + 1) / ((k : ℝ) + 1) := Iff.rfl

/-- **Clow--Kim--Stacho Conjecture (clique optimality for `k ≥ 3`)**: for every `k ≥ 3` and
`d < k`, $\alpha_d(k) = \frac{d + 1}{k + 1}$. -/
def DegeneracyInducedRatioConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ d : ℕ, d < k → DegeneracyInducedRatioConjectureFor k d

/-- Definitional expansion of `SimpleGraph.DegeneracyInducedRatioConjecture`. -/
theorem degeneracyInducedRatioConjecture_def :
    DegeneracyInducedRatioConjecture =
      ∀ k : ℕ, 3 ≤ k → ∀ d : ℕ, d < k → DegeneracyInducedRatioConjectureFor k d := rfl

/-- Unconditional base case (under standard Lean axioms) `(k, d) = (3, 1)` of
  `DegeneracyInducedRatioConjecture`. -/
theorem degeneracyInducedRatioConjectureFor_three_one :
    DegeneracyInducedRatioConjectureFor 3 1 := by
  rw [degeneracyInducedRatioConjectureFor_def, degeneracyInducedRatioInf_one_three]
  norm_num

/-- Sharpness of `3 ≤ k`: `DegeneracyInducedRatioConjectureFor 2 1` is unconditionally false
because `degeneracyInducedRatioInf 1 2 ≤ 3 / 5 < 2 / 3`. -/
theorem not_degeneracyInducedRatioConjectureFor_two_one :
    ¬ DegeneracyInducedRatioConjectureFor 2 1 := by
  rw [degeneracyInducedRatioConjectureFor_def]
  intro h
  have hle := degeneracyInducedRatioInf_one_two_le_three_fifths
  rw [h] at hle
  norm_num at hle

/-- **Clow--Kim--Stacho Girth--Forest Conjecture (fixed girth lower bound `k`)**: every finite
simple graph `G` with extended girth `(k : ℕ∞) ≤ G.egirth` satisfies
`Fintype.card V - Nat.card G.edgeSet / k ≤ G.inducedDegenerateNum 1`. -/
def GirthInducedForestRatioConjectureFor.{u} (k : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (k : ℕ∞) ≤ G.egirth →
      (Fintype.card V : ℝ) - (Nat.card G.edgeSet : ℝ) / (k : ℝ) ≤
        (G.inducedDegenerateNum 1 : ℝ)

/-- Definitional expansion of `SimpleGraph.GirthInducedForestRatioConjectureFor`. -/
theorem girthInducedForestRatioConjectureFor_def.{u} (k : ℕ) :
    GirthInducedForestRatioConjectureFor.{u} k =
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        (k : ℕ∞) ≤ G.egirth →
          (Fintype.card V : ℝ) - (Nat.card G.edgeSet : ℝ) / (k : ℝ) ≤
            (G.inducedDegenerateNum 1 : ℝ) := rfl

/-- Characterization of `SimpleGraph.GirthInducedForestRatioConjectureFor`. -/
@[simp, grind =]
theorem girthInducedForestRatioConjectureFor_iff.{u} (k : ℕ) :
    GirthInducedForestRatioConjectureFor.{u} k ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        (k : ℕ∞) ≤ G.egirth →
          (Fintype.card V : ℝ) - (Nat.card G.edgeSet : ℝ) / (k : ℝ) ≤
            (G.inducedDegenerateNum 1 : ℝ) := Iff.rfl

/-- **Clow--Kim--Stacho Girth--Forest Conjecture**: for all `k ≥ 3`, every finite simple graph of
extended girth at least `k` satisfies `a₁(G) ≥ |V(G)| - |E(G)| / k`. -/
def GirthInducedForestRatioConjecture.{u} : Prop :=
  ∀ k : ℕ, 3 ≤ k → GirthInducedForestRatioConjectureFor.{u} k

/-- Definitional expansion of `SimpleGraph.GirthInducedForestRatioConjecture`. -/
theorem girthInducedForestRatioConjecture_def.{u} :
    GirthInducedForestRatioConjecture.{u} =
      ∀ k : ℕ, 3 ≤ k → GirthInducedForestRatioConjectureFor.{u} k := rfl

/-- Universe-polymorphic invariance of `GirthInducedForestRatioConjectureFor`: the statement on
`Type u` is equivalent to its `Fin n` concrete version. -/
theorem girthInducedForestRatioConjectureFor_iff_forall_fin.{u} (k : ℕ) :
    GirthInducedForestRatioConjectureFor.{u} k ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (k : ℕ∞) ≤ G.egirth →
        (n : ℝ) - (Nat.card G.edgeSet : ℝ) / (k : ℝ) ≤ (G.inducedDegenerateNum 1 : ℝ) := by
  constructor
  · intro h n G hg
    let iso : G.comap (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n) ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
    have hV := h (ULift.{u} (Fin n)) _ (by rwa [← iso.egirth_eq] at hg)
    have hEdge : Nat.card (G.comap (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)).edgeSet =
        Nat.card G.edgeSet := by
      classical
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet, card_edgeSet]
      exact iso.card_edgeFinset_eq
    rwa [iso.inducedDegenerateNum_eq, Fintype.card_congr Equiv.ulift, Fintype.card_fin, hEdge] at hV
  · intro h V _ G hg
    let e := (Fintype.equivFin V).symm; let iso : G.comap e ≃g G := ⟨e, Iff.rfl⟩
    have hfin := h (Fintype.card V) (G.comap e) (by rwa [← iso.egirth_eq] at hg)
    have hEdge : Nat.card (G.comap e).edgeSet = Nat.card G.edgeSet := by
      classical
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet, card_edgeSet]
      exact iso.card_edgeFinset_eq
    rwa [iso.inducedDegenerateNum_eq, hEdge] at hfin

/-- Universe-polymorphic invariance of `GirthInducedForestRatioConjecture`. -/
theorem girthInducedForestRatioConjecture_iff_forall_fin.{u} :
    GirthInducedForestRatioConjecture.{u} ↔
      ∀ k : ℕ, 3 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (k : ℕ∞) ≤ G.egirth →
        (n : ℝ) - (Nat.card G.edgeSet : ℝ) / (k : ℝ) ≤ (G.inducedDegenerateNum 1 : ℝ) :=
  forall₂_congr fun k _ ↦ girthInducedForestRatioConjectureFor_iff_forall_fin k

/-- Unconditional standard Lean axioms `k = 3` case of `GirthInducedForestRatioConjectureFor`. -/
theorem girthInducedForestRatioConjectureFor_three.{u} :
    GirthInducedForestRatioConjectureFor.{u} 3 := by
  classical
  intro V _ G _
  have h := three_mul_card_le_three_mul_inducedDegenerateNum_add_card_edgeFinset G
  rw [Nat.card_eq_fintype_card, G.card_edgeSet]
  have hcast : (3 : ℝ) * (Fintype.card V : ℝ) ≤
      3 * (G.inducedDegenerateNum 1 : ℝ) + (#G.edgeFinset : ℝ) := by exact_mod_cast h
  linarith

/-- **Tightness of `GirthInducedForestRatioConjecture`**: for every `k ≥ 3` and `t : ℕ`, the
disjoint union of `t` cycles `cycleGraph k` has extended girth at least `k` (equal to `k` when
`0 < t`) and satisfies equality `|V| - |E| / k = a₁(G)`. -/
theorem card_sub_card_edgeFinset_div_eq_inducedDegenerateNum_disjointUnion_cycleGraph
    {k : ℕ} (hk : 3 ≤ k) (t : ℕ) :
    let U := SimpleGraph.disjointUnion fun _ : Fin t ↦ cycleGraph k
    (k : ℕ∞) ≤ U.egirth ∧
      (Fintype.card (Σ _ : Fin t, Fin k) : ℝ) - (#U.edgeFinset : ℝ) / (k : ℝ) =
        (U.inducedDegenerateNum 1 : ℝ) := by
  intro U
  refine ⟨le_egirth_disjointUnion fun _ ↦ (egirth_cycleGraph_of_three_le hk).symm.le, ?_⟩
  rw [card_edgeFinset_disjointUnion, inducedDegenerateNum_disjointUnion, Fintype.card_sigma]
  simp only [Fintype.card_fin, card_edgeFinset_cycleGraph hk,
    inducedDegenerateNum_one_cycleGraph hk, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  push_cast [show 1 ≤ k by omega]; field_simp [hk_pos.ne']

/-- Sharpness against relaxing `k`: for every `k ≥ 3` and `m > k`, the girth-`k` graph
`cycleGraph k` violates `|V| - |E| / m ≤ a₁(G)`. -/
theorem not_girthInducedForestRatio_lt_div {k m : ℕ} (hk : 3 ≤ k) (hkm : k < m) :
    ¬ ((Fintype.card (Fin k) : ℝ) - (#(cycleGraph k).edgeFinset : ℝ) / (m : ℝ) ≤
        ((cycleGraph k).inducedDegenerateNum 1 : ℝ)) := by
  rw [Fintype.card_fin, card_edgeFinset_cycleGraph hk, inducedDegenerateNum_one_cycleGraph hk]
  push_cast [show 1 ≤ k by omega]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkm' : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
  have hmpos : (0 : ℝ) < (m : ℝ) := hkpos.trans hkm'
  intro hle; have hdiv : (1 : ℝ) ≤ (k : ℝ) / (m : ℝ) := by linarith
  rw [one_le_div hmpos] at hdiv; linarith

end OpenConjectures

end SimpleGraph
