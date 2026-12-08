module

public import PaperLib.Combinatorics.Domination.Basic

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Fractional Graph Domination and Fractional Packing

Reusable Layer-3 foundations for fractional domination and fractional packing on finite simple
graphs (`SimpleGraph`), weak and strong linear-programming duality via
`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`, degree bounds,
and concrete witnesses.

## Main declarations

- **Closed-neighborhood sums**: `SimpleGraph.closedNeighborSum`,
  `SimpleGraph.closedNeighborSum_def`, `SimpleGraph.closedNeighborSum_eq_sum_closedNeighborFinset`,
  `SimpleGraph.closedNeighborSum_const`, `SimpleGraph.ncard_closedNeighborSet_eq_degree_add_one`,
  `SimpleGraph.sum_mul_closedNeighborSum_eq`, `SimpleGraph.sum_closedNeighborSum_eq_sum_ncard_mul`,
  `SimpleGraph.sum_closedNeighborSum_eq_sum_degree_add_one_mul`,
  `SimpleGraph.Iso.closedNeighborSum_comp`.
- **Fractional domination**: `SimpleGraph.IsFracDomination`, `SimpleGraph.isFracDomination_def`,
  `SimpleGraph.isFracDomination_iff`, `SimpleGraph.isFracDomination_indicator_iff`,
  `SimpleGraph.fracDominationNumber`, `SimpleGraph.fracDominationNumber_def`,
  `SimpleGraph.fracDominationNumber_le_of_isFracDomination`,
  `SimpleGraph.le_fracDominationNumber_of_forall`, `SimpleGraph.fracDominationNumber_nonneg`,
  `SimpleGraph.fracDominationNumber_le_card`, `SimpleGraph.one_le_fracDominationNumber_of_nonempty`,
  `SimpleGraph.fracDominationNumber_eq_zero_iff`, `SimpleGraph.fracDominationNumber_mono`,
  `SimpleGraph.Iso.fracDominationNumber_eq`, `SimpleGraph.fracDominationNumber_le_dominationNumber`.
- **Fractional packing**: `SimpleGraph.IsFracPacking`, `SimpleGraph.isFracPacking_def`,
  `SimpleGraph.isFracPacking_iff`, `SimpleGraph.isFracPacking_iff_nonneg_closedNeighborSum_le_one`,
  `SimpleGraph.fracPackingNumber`, `SimpleGraph.fracPackingNumber_def`,
  `SimpleGraph.le_fracPackingNumber_of_isFracPacking`,
  `SimpleGraph.fracPackingNumber_le_of_forall`, `SimpleGraph.fracPackingNumber_nonneg`,
  `SimpleGraph.fracPackingNumber_le_card`, `SimpleGraph.one_le_fracPackingNumber_of_nonempty`,
  `SimpleGraph.fracPackingNumber_eq_zero_iff`, `SimpleGraph.fracPackingNumber_mono`,
  `SimpleGraph.Iso.fracPackingNumber_eq`.
- **Weak and strong LP duality**: `SimpleGraph.IsFracPacking.sum_le_sum_of_isFracDomination`,
  `SimpleGraph.IsFracPacking.sum_le_fracDominationNumber`,
  `SimpleGraph.fracPackingNumber_le_fracDominationNumber`,
  `SimpleGraph.IsFracDomination.sum_eq_sum_iff_of_isFracPacking`,
  `SimpleGraph.exists_isFracDomination_and_isFracPacking_sum_eq`,
  `SimpleGraph.fracPackingNumber_eq_fracDominationNumber`,
  `SimpleGraph.exists_isFracDomination_sum_eq_fracDominationNumber`,
  `SimpleGraph.exists_isFracPacking_sum_eq_fracPackingNumber`.
- **Degree bounds**: `SimpleGraph.card_div_one_add_maxDegree_le_fracDominationNumber`,
  `SimpleGraph.fracDominationNumber_le_card_div_one_add_minDegree`,
  `SimpleGraph.fracDominationNumber_eq_card_div_of_isRegularOfDegree`.
- **Nontrivial witnesses**: `SimpleGraph.fracDominationNumber_top_fin_two`,
  `SimpleGraph.fracDominationNumber_cycleGraph_five`,
  `SimpleGraph.dominationNumber_cycleGraph_five`,
  `SimpleGraph.fracDominationNumber_lt_dominationNumber_cycleGraph_five`,
  `SimpleGraph.exists_isFracDomination_nontrivial`,
  `SimpleGraph.exists_not_isFracDomination_nontrivial`,
  `SimpleGraph.exists_isFracPacking_nontrivial`,
  `SimpleGraph.exists_not_isFracPacking_nontrivial`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Closed-Neighborhood Sums -/

section ClosedNeighborSum

variable {V W : Type*} [Fintype V]

/-- The sum of vertex weights `f : V → ℝ` over the closed neighborhood $N_G[v]$ of `v` in `G`,
defined without `[DecidableEq V]` or `[DecidableRel G.Adj]`. -/
noncomputable def closedNeighborSum (G : SimpleGraph V) (f : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ (Set.toFinite (G.closedNeighborSet v)).toFinset, f u

lemma closedNeighborSum_def (G : SimpleGraph V) (f : V → ℝ) (v : V) :
    G.closedNeighborSum f v = ∑ u ∈ (Set.toFinite (G.closedNeighborSet v)).toFinset, f u :=
  rfl

/-- Bridge lemma identifying `closedNeighborSum` with a sum over `closedNeighborFinset` when
`[DecidableEq V]` is available. -/
theorem closedNeighborSum_eq_sum_closedNeighborFinset [DecidableEq V]
    (G : SimpleGraph V) (f : V → ℝ) (v : V) :
    G.closedNeighborSum f v = ∑ u ∈ G.closedNeighborFinset v, f u := by
  rw [closedNeighborSum_def]
  exact Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl

/-- Bridge lemma expanding `closedNeighborSum` as a filtered indicator sum over all vertices. -/
lemma closedNeighborSum_eq_sum_ite (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (f : V → ℝ) (v : V) :
    G.closedNeighborSum f v = ∑ u : V, if u = v ∨ G.Adj v u then f u else 0 := by
  rw [closedNeighborSum_eq_sum_closedNeighborFinset, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl

@[simp] lemma closedNeighborSum_zero (G : SimpleGraph V) (v : V) :
    G.closedNeighborSum 0 v = 0 := by simp [closedNeighborSum_def]

@[simp] lemma closedNeighborSum_add (G : SimpleGraph V) (f g : V → ℝ) (v : V) :
    G.closedNeighborSum (f + g) v = G.closedNeighborSum f v + G.closedNeighborSum g v := by
  simp [closedNeighborSum_def, Finset.sum_add_distrib]

@[simp] lemma closedNeighborSum_smul (G : SimpleGraph V) (c : ℝ) (f : V → ℝ) (v : V) :
    G.closedNeighborSum (c • f) v = c * G.closedNeighborSum f v := by
  simp [closedNeighborSum_def, Finset.mul_sum]

/-- Summing a constant weight `c` over $N_G[v]$ yields `|N_G[v]| * c`. -/
@[simp] theorem closedNeighborSum_const (G : SimpleGraph V) (c : ℝ) (v : V) :
    G.closedNeighborSum (fun _ ↦ c) v = ((G.closedNeighborSet v).ncard : ℝ) * c := by
  rw [closedNeighborSum_def, Finset.sum_const, nsmul_eq_mul]
  congr 2; rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

lemma closedNeighborSum_congr {G : SimpleGraph V} {f g : V → ℝ} {v : V}
    (h : ∀ u ∈ G.closedNeighborSet v, f u = g u) :
    G.closedNeighborSum f v = G.closedNeighborSum g v := by
  rw [closedNeighborSum_def, closedNeighborSum_def]
  exact Finset.sum_congr rfl fun u hu ↦ h u ((Set.Finite.mem_toFinset _).mp hu)

lemma closedNeighborSum_nonneg {G : SimpleGraph V} {f : V → ℝ} {v : V}
    (hf : ∀ u ∈ G.closedNeighborSet v, 0 ≤ f u) : 0 ≤ G.closedNeighborSum f v := by
  rw [closedNeighborSum_def]
  exact Finset.sum_nonneg fun u hu ↦ hf u ((Set.Finite.mem_toFinset _).mp hu)

@[gcongr]
lemma closedNeighborSum_mono {G : SimpleGraph V} {f g : V → ℝ} {v : V}
    (h : ∀ u ∈ G.closedNeighborSet v, f u ≤ g u) :
    G.closedNeighborSum f v ≤ G.closedNeighborSum g v := by
  rw [closedNeighborSum_def, closedNeighborSum_def]
  exact Finset.sum_le_sum fun u hu ↦ h u ((Set.Finite.mem_toFinset _).mp hu)

@[gcongr]
lemma closedNeighborSum_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) {f : V → ℝ} {v : V}
    (hf : ∀ u ∈ H.closedNeighborSet v, 0 ≤ f u) :
    G.closedNeighborSum f v ≤ H.closedNeighborSum f v := by
  rw [closedNeighborSum_def, closedNeighborSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun u hu _ ↦ hf u ((Set.Finite.mem_toFinset _).mp hu)
  intro u hu
  rw [Set.Finite.mem_toFinset] at hu ⊢
  exact G.closedNeighborSet_mono hGH v hu

lemma le_closedNeighborSum_of_mem {G : SimpleGraph V} {f : V → ℝ} {v : V}
    (hf : ∀ u ∈ G.closedNeighborSet v, 0 ≤ f u) {w : V} (hw : w ∈ G.closedNeighborSet v) :
    f w ≤ G.closedNeighborSum f v := by
  rw [closedNeighborSum_def]
  exact Finset.single_le_sum (fun u hu ↦ hf u ((Set.Finite.mem_toFinset _).mp hu))
    ((Set.Finite.mem_toFinset _).mpr hw)

lemma apply_le_closedNeighborSum {G : SimpleGraph V} {f : V → ℝ} {v : V}
    (hf : ∀ u ∈ G.closedNeighborSet v, 0 ≤ f u) : f v ≤ G.closedNeighborSum f v :=
  le_closedNeighborSum_of_mem hf (G.self_mem_closedNeighborSet v)

lemma closedNeighborSum_le_sum {G : SimpleGraph V} {f : V → ℝ} (hf : ∀ u, 0 ≤ f u) (v : V) :
    G.closedNeighborSum f v ≤ ∑ u : V, f u := by
  rw [closedNeighborSum_def]
  exact Finset.sum_le_univ_sum_of_nonneg hf

@[simp]
lemma closedNeighborSum_bot (f : V → ℝ) (v : V) :
    (⊥ : SimpleGraph V).closedNeighborSum f v = f v := by
  classical
  rw [closedNeighborSum_eq_sum_closedNeighborFinset, closedNeighborFinset_bot,
    Finset.sum_singleton]

@[simp]
lemma closedNeighborSum_top (f : V → ℝ) (v : V) :
    (⊤ : SimpleGraph V).closedNeighborSum f v = ∑ u : V, f u := by
  classical
  rw [closedNeighborSum_eq_sum_closedNeighborFinset, closedNeighborFinset_top]

/-- Graph isomorphism commutes with `closedNeighborSum`. -/
lemma Iso.closedNeighborSum_comp [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : W → ℝ) (v : V) :
    G.closedNeighborSum (g ∘ e) v = H.closedNeighborSum g (e v) := by
  classical
  rw [closedNeighborSum_eq_sum_closedNeighborFinset,
    closedNeighborSum_eq_sum_closedNeighborFinset]
  refine Finset.sum_nbij (fun u ↦ e u) (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ h ↦ e.injective h) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_closedNeighborFinset] at hu ⊢
    exact hu.imp (fun h ↦ congrArg e h) (fun h ↦ e.map_adj_iff.mpr h)
  · refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [Finset.mem_coe, mem_closedNeighborFinset] at hw ⊢
    rcases hw with rfl | hw
    · exact Or.inl (e.symm_apply_apply v)
    · exact Or.inr (e.map_adj_iff.mp (by simpa using hw))

lemma Iso.closedNeighborSum_comp_symm [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : V → ℝ) (v : V) :
    H.closedNeighborSum (f ∘ e.symm) (e v) = G.closedNeighborSum f v := by
  simpa [Function.comp_def] using (e.closedNeighborSum_comp (f ∘ e.symm) v).symm

end ClosedNeighborSum

section ClosedNeighborCard

variable {V : Type*}

/-- The cardinality of the closed neighborhood $N_G[v]$ equals `G.degree v + 1`. -/
theorem ncard_closedNeighborSet_eq_degree_add_one (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    (G.closedNeighborSet v).ncard = G.degree v + 1 := by
  rw [closedNeighborSet_def,
    Set.ncard_insert_of_notMem (by simp) (Set.toFinite (G.neighborSet v)),
    ncard_neighborSet]

end ClosedNeighborCard

section ClosedNeighborSumDouble

variable {V : Type*} [Fintype V]

/-- Double-sum symmetry for closed-neighborhood sums:
$\sum_v g(v) \sum_{u \in N[v]} f(u) = \sum_u f(u) \sum_{v \in N[u]} g(v)$. -/
theorem sum_mul_closedNeighborSum_eq (G : SimpleGraph V) (f g : V → ℝ) :
    ∑ v : V, g v * G.closedNeighborSum f v = ∑ u : V, f u * G.closedNeighborSum g u := by
  classical
  have hsum : ∀ (h : V → ℝ) (v : V),
      G.closedNeighborSum h v = ∑ u : V, if u ∈ G.closedNeighborSet v then h u else 0 := by
    intro h v
    rw [closedNeighborSum_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u; simp
  calc
    ∑ v : V, g v * G.closedNeighborSum f v
        = ∑ v : V, ∑ u : V, if u ∈ G.closedNeighborSet v then g v * f u else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hsum f v, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    _ = ∑ u : V, ∑ v : V, if v ∈ G.closedNeighborSet u then f u * g v else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          have heq : u ∈ G.closedNeighborSet v ↔ v ∈ G.closedNeighborSet u := by
            simp [mem_closedNeighborSet, eq_comm, adj_comm]
          by_cases h : v ∈ G.closedNeighborSet u
          · simp [heq.mpr h, h, mul_comm]
          · simp [heq.not.mpr h, h]
    _ = ∑ u : V, f u * G.closedNeighborSum g u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hsum g u, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

/-- Double-counting closed-neighborhood sums yields vertex weights scaled by $|N_G[u]|$. -/
theorem sum_closedNeighborSum_eq_sum_ncard_mul (G : SimpleGraph V) (f : V → ℝ) :
    ∑ v : V, G.closedNeighborSum f v = ∑ u : V, ((G.closedNeighborSet u).ncard : ℝ) * f u := by
  simpa [closedNeighborSum_const, mul_comm] using sum_mul_closedNeighborSum_eq G f (fun _ ↦ 1)

/-- Double-counting closed-neighborhood sums in terms of `1 + G.degree u`. -/
theorem sum_closedNeighborSum_eq_sum_degree_add_one_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) :
    ∑ v : V, G.closedNeighborSum f v = ∑ u : V, (1 + (G.degree u : ℝ)) * f u := by
  rw [sum_closedNeighborSum_eq_sum_ncard_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ncard_closedNeighborSet_eq_degree_add_one, Nat.cast_add, Nat.cast_one, add_comm]

end ClosedNeighborSumDouble

/-! ### 2. Fractional Dominating Functions and Fractional Domination Number -/

section FracDomination

variable {V W : Type*} [Fintype V]

/-- A function `f : V → ℝ` is a **fractional dominating function** of `G` if `0 ≤ f v ≤ 1` for
every vertex `v` and `1 ≤ ∑ u ∈ N_G[v], f u` for every vertex `v`. -/
def IsFracDomination (G : SimpleGraph V) (f : V → ℝ) : Prop :=
  (∀ v, f v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v, 1 ≤ G.closedNeighborSum f v

lemma isFracDomination_def (G : SimpleGraph V) (f : V → ℝ) :
    G.IsFracDomination f = ((∀ v, f v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v, 1 ≤ G.closedNeighborSum f v) :=
  rfl

@[simp, grind =]
lemma isFracDomination_iff (G : SimpleGraph V) (f : V → ℝ) :
    G.IsFracDomination f ↔
      (∀ v, f v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v, 1 ≤ G.closedNeighborSum f v :=
  Iff.rfl

lemma IsFracDomination.mem_Icc {G : SimpleGraph V} {f : V → ℝ} (hf : G.IsFracDomination f)
    (v : V) : f v ∈ Set.Icc (0 : ℝ) 1 := hf.1 v

lemma IsFracDomination.nonneg {G : SimpleGraph V} {f : V → ℝ} (hf : G.IsFracDomination f)
    (v : V) : 0 ≤ f v := (hf.1 v).1

lemma IsFracDomination.le_one {G : SimpleGraph V} {f : V → ℝ} (hf : G.IsFracDomination f)
    (v : V) : f v ≤ 1 := (hf.1 v).2

lemma IsFracDomination.one_le_closedNeighborSum {G : SimpleGraph V} {f : V → ℝ}
    (hf : G.IsFracDomination f) (v : V) : 1 ≤ G.closedNeighborSum f v := hf.2 v

lemma IsFracDomination.sum_nonneg {G : SimpleGraph V} {f : V → ℝ} (hf : G.IsFracDomination f) :
    0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ ↦ hf.nonneg v

lemma IsFracDomination.sum_le_card {G : SimpleGraph V} {f : V → ℝ} (hf : G.IsFracDomination f) :
    ∑ v : V, f v ≤ Fintype.card V :=
  (Finset.sum_le_sum fun v _ ↦ hf.le_one v).trans_eq (by simp)

/-- The constant function `1` is a fractional dominating function of every finite simple graph. -/
theorem isFracDomination_one (G : SimpleGraph V) : G.IsFracDomination (fun _ ↦ 1) :=
  ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun v ↦
    le_closedNeighborSum_of_mem (fun _ _ ↦ zero_le_one) (G.self_mem_closedNeighborSet v)⟩

/-- The indicator function of a finset `S` is a fractional dominating function iff `S` is a
dominating set of `G`. -/
theorem isFracDomination_indicator_iff [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    G.IsFracDomination (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ↔ G.IsDominatingSet (S : Set V) := by
  rw [isFracDomination_iff, isDominatingSet_iff]
  refine ⟨fun ⟨_, hsum⟩ u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_,
    fun hS ↦ ⟨fun v ↦ by split_ifs <;> norm_num, fun v ↦ ?_⟩⟩
  · by_contra! hno
    have hzero : G.closedNeighborSum (fun v ↦ if v ∈ S then (1 : ℝ) else 0) u = 0 := by
      rw [closedNeighborSum_eq_sum_closedNeighborFinset]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [mem_closedNeighborFinset] at hw
      have hwS : w ∉ S := by
        rcases hw with rfl | hadj
        · exact hu
        · exact fun hm ↦ hno w hm hadj
      simp [hwS]
    linarith [hsum u]
  · rcases hS v with hv | ⟨w, hwS, hadj⟩
    · have hle := apply_le_closedNeighborSum (G := G)
        (f := fun u ↦ if u ∈ S then (1 : ℝ) else 0) (v := v) (fun _ _ ↦ by split_ifs <;> norm_num)
      simpa [Finset.mem_coe.mp hv] using hle
    · have hmem : w ∈ G.closedNeighborSet v := (G.mem_closedNeighborSet v w).mpr (Or.inr hadj)
      have hle := le_closedNeighborSum_of_mem (G := G)
        (f := fun u ↦ if u ∈ S then (1 : ℝ) else 0) (v := v)
        (fun _ _ ↦ by split_ifs <;> norm_num) hmem
      simpa [Finset.mem_coe.mp hwS] using hle

lemma IsFracDomination.mono {G : SimpleGraph V} {f g : V → ℝ} (hf : G.IsFracDomination f)
    (hfg : ∀ v, f v ≤ g v) (hg1 : ∀ v, g v ≤ 1) : G.IsFracDomination g :=
  ⟨fun v ↦ ⟨(hf.nonneg v).trans (hfg v), hg1 v⟩, fun v ↦
    (hf.one_le_closedNeighborSum v).trans (closedNeighborSum_mono fun u _ ↦ hfg u)⟩

lemma IsFracDomination.of_le {G H : SimpleGraph V} {f : V → ℝ} (hf : G.IsFracDomination f)
    (hGH : G ≤ H) : H.IsFracDomination f :=
  ⟨hf.1, fun v ↦ (hf.one_le_closedNeighborSum v).trans
    (closedNeighborSum_mono_graph hGH fun u _ ↦ hf.nonneg u)⟩

lemma Iso.isFracDomination_comp_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : W → ℝ) :
    G.IsFracDomination (g ∘ e) ↔ H.IsFracDomination g := by
  simp only [isFracDomination_iff, Function.comp_apply, e.closedNeighborSum_comp,
    e.surjective.forall]

lemma isFracDomination_bot_iff (f : V → ℝ) :
    (⊥ : SimpleGraph V).IsFracDomination f ↔ ∀ v, f v = 1 := by
  rw [isFracDomination_iff]
  refine ⟨fun ⟨hIcc, hsum⟩ v ↦ le_antisymm (hIcc v).2 (by simpa using hsum v), fun h ↦ ?_⟩
  simp [h]

lemma isFracDomination_top_iff (f : V → ℝ) :
    (⊤ : SimpleGraph V).IsFracDomination f ↔
      (∀ v, f v ∈ Set.Icc (0 : ℝ) 1) ∧ (IsEmpty V ∨ 1 ≤ ∑ v : V, f v) := by
  rw [isFracDomination_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [closedNeighborSum_top]
  rcases isEmpty_or_nonempty V with hem | hne
  · simp [hem]
  · simp

/-- The **fractional domination number** $\gamma_f(G)$ of a finite simple graph `G`: the infimum
of $\sum_{v \in V} f(v)$ over all fractional dominating functions `f : V → ℝ`. -/
noncomputable def fracDominationNumber (G : SimpleGraph V) : ℝ :=
  sInf {w : ℝ | ∃ f : V → ℝ, G.IsFracDomination f ∧ ∑ v : V, f v = w}

lemma fracDominationNumber_def (G : SimpleGraph V) :
    G.fracDominationNumber =
      sInf {w : ℝ | ∃ f : V → ℝ, G.IsFracDomination f ∧ ∑ v : V, f v = w} :=
  rfl

private lemma bddBelow_fracDomination_weights (G : SimpleGraph V) :
    BddBelow {w : ℝ | ∃ f : V → ℝ, G.IsFracDomination f ∧ ∑ v : V, f v = w} :=
  ⟨0, by rintro w ⟨f, hf, rfl⟩; exact hf.sum_nonneg⟩

private lemma nonempty_fracDomination_weights (G : SimpleGraph V) :
    {w : ℝ | ∃ f : V → ℝ, G.IsFracDomination f ∧ ∑ v : V, f v = w}.Nonempty :=
  ⟨Fintype.card V, fun _ ↦ 1, G.isFracDomination_one, by simp⟩

lemma fracDominationNumber_le_of_isFracDomination {G : SimpleGraph V} {f : V → ℝ}
    (hf : G.IsFracDomination f) : G.fracDominationNumber ≤ ∑ v : V, f v :=
  csInf_le (bddBelow_fracDomination_weights G) ⟨f, hf, rfl⟩

lemma le_fracDominationNumber_of_forall {G : SimpleGraph V} {c : ℝ}
    (h : ∀ f : V → ℝ, G.IsFracDomination f → c ≤ ∑ v : V, f v) :
    c ≤ G.fracDominationNumber :=
  le_csInf (nonempty_fracDomination_weights G) (by rintro w ⟨f, hf, rfl⟩; exact h f hf)

lemma fracDominationNumber_nonneg (G : SimpleGraph V) : 0 ≤ G.fracDominationNumber :=
  le_fracDominationNumber_of_forall fun _ hf ↦ hf.sum_nonneg

lemma fracDominationNumber_le_card (G : SimpleGraph V) :
    G.fracDominationNumber ≤ Fintype.card V := by
  simpa using G.fracDominationNumber_le_of_isFracDomination G.isFracDomination_one

lemma one_le_fracDominationNumber_of_nonempty [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.fracDominationNumber := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact le_fracDominationNumber_of_forall fun f hf ↦
    (hf.one_le_closedNeighborSum v).trans (closedNeighborSum_le_sum hf.nonneg v)

@[simp] lemma fracDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.fracDominationNumber = 0 :=
  le_antisymm (G.fracDominationNumber_le_card.trans_eq (by simp)) G.fracDominationNumber_nonneg

@[grind =] lemma fracDominationNumber_eq_zero_iff (G : SimpleGraph V) :
    G.fracDominationNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ ?_, fun _ ↦ G.fracDominationNumber_of_isEmpty⟩
  linarith [G.one_le_fracDominationNumber_of_nonempty]

@[gcongr] lemma fracDominationNumber_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    H.fracDominationNumber ≤ G.fracDominationNumber :=
  le_fracDominationNumber_of_forall fun _ hf ↦
    H.fracDominationNumber_le_of_isFracDomination (hf.of_le hGH)

/-- Graph isomorphism preserves the fractional domination number. -/
theorem Iso.fracDominationNumber_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.fracDominationNumber = H.fracDominationNumber := by
  refine le_antisymm ?_ ?_
  · refine H.le_fracDominationNumber_of_forall fun g hg ↦ ?_
    have hle :=
      G.fracDominationNumber_le_of_isFracDomination ((e.isFracDomination_comp_iff g).mpr hg)
    rwa [← Fintype.sum_equiv e.toEquiv (g ∘ e) g fun _ ↦ rfl]
  · refine G.le_fracDominationNumber_of_forall fun f hf ↦ ?_
    have hle := H.fracDominationNumber_le_of_isFracDomination
      ((e.symm.isFracDomination_comp_iff f).mpr hf)
    rwa [← Fintype.sum_equiv e.symm.toEquiv (f ∘ e.symm) f fun _ ↦ rfl]

@[simp]
lemma fracDominationNumber_bot : (⊥ : SimpleGraph V).fracDominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).fracDominationNumber_le_card ?_
  refine le_fracDominationNumber_of_forall fun f hf ↦ ?_
  simp [(isFracDomination_bot_iff f).mp hf]

@[simp]
lemma fracDominationNumber_top [Nonempty V] : (⊤ : SimpleGraph V).fracDominationNumber = 1 := by
  classical
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_fracDominationNumber_of_nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hf : (⊤ : SimpleGraph V).IsFracDomination (fun v ↦ if v = v₀ then (1 : ℝ) else 0) := by
    rw [isFracDomination_top_iff]
    refine ⟨fun v ↦ by split_ifs <;> norm_num, Or.inr ?_⟩
    simp
  simpa using (⊤ : SimpleGraph V).fracDominationNumber_le_of_isFracDomination hf

/-- Fractional domination relaxes integral domination: $\gamma_f(G) \le \gamma(G)$. -/
theorem fracDominationNumber_le_dominationNumber (G : SimpleGraph V) :
    G.fracDominationNumber ≤ (G.dominationNumber : ℝ) := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hf : G.IsFracDomination (fun v ↦ if v ∈ S then (1 : ℝ) else 0) :=
    (G.isFracDomination_indicator_iff S).mpr hS
  simpa [Finset.sum_ite_mem, Finset.univ_inter, hcard] using
    G.fracDominationNumber_le_of_isFracDomination hf

end FracDomination

/-! ### 3. Fractional Packing Functions and Fractional Packing Number -/

section FracPacking

variable {V W : Type*} [Fintype V]

/-- A function `g : V → ℝ` is a **fractional packing function** of `G` if `0 ≤ g v ≤ 1` for every
vertex `v` and `∑ u ∈ N_G[v], g u ≤ 1` for every vertex `v`. -/
def IsFracPacking (G : SimpleGraph V) (g : V → ℝ) : Prop :=
  (∀ v, g v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v, G.closedNeighborSum g v ≤ 1

lemma isFracPacking_def (G : SimpleGraph V) (g : V → ℝ) :
    G.IsFracPacking g = ((∀ v, g v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v, G.closedNeighborSum g v ≤ 1) :=
  rfl

@[simp, grind =]
lemma isFracPacking_iff (G : SimpleGraph V) (g : V → ℝ) :
    G.IsFracPacking g ↔
      (∀ v, g v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v, G.closedNeighborSum g v ≤ 1 :=
  Iff.rfl

/-- Since $v \in N_G[v]$, nonnegativity and `closedNeighborSum g v ≤ 1` automatically force
`g v ≤ 1`. -/
theorem isFracPacking_iff_nonneg_closedNeighborSum_le_one (G : SimpleGraph V) (g : V → ℝ) :
    G.IsFracPacking g ↔ (∀ v, 0 ≤ g v) ∧ ∀ v, G.closedNeighborSum g v ≤ 1 := by
  refine ⟨fun ⟨hIcc, hsum⟩ ↦ ⟨fun v ↦ (hIcc v).1, hsum⟩, fun ⟨h0, hsum⟩ ↦ ?_⟩
  refine ⟨fun v ↦ ⟨h0 v, ?_⟩, hsum⟩
  exact (apply_le_closedNeighborSum (G := G) (f := g) (v := v) fun u _ ↦ h0 u).trans (hsum v)

lemma IsFracPacking.mem_Icc {G : SimpleGraph V} {g : V → ℝ} (hg : G.IsFracPacking g) (v : V) :
    g v ∈ Set.Icc (0 : ℝ) 1 := hg.1 v

lemma IsFracPacking.nonneg {G : SimpleGraph V} {g : V → ℝ} (hg : G.IsFracPacking g) (v : V) :
    0 ≤ g v := (hg.1 v).1

lemma IsFracPacking.le_one {G : SimpleGraph V} {g : V → ℝ} (hg : G.IsFracPacking g) (v : V) :
    g v ≤ 1 := (hg.1 v).2

lemma IsFracPacking.closedNeighborSum_le_one {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsFracPacking g) (v : V) : G.closedNeighborSum g v ≤ 1 := hg.2 v

lemma IsFracPacking.sum_nonneg {G : SimpleGraph V} {g : V → ℝ} (hg : G.IsFracPacking g) :
    0 ≤ ∑ v : V, g v := Finset.sum_nonneg fun v _ ↦ hg.nonneg v

lemma IsFracPacking.sum_le_card {G : SimpleGraph V} {g : V → ℝ} (hg : G.IsFracPacking g) :
    ∑ v : V, g v ≤ Fintype.card V :=
  (Finset.sum_le_sum fun v _ ↦ hg.le_one v).trans_eq (by simp)

/-- The identically zero function is a fractional packing of every finite simple graph. -/
theorem isFracPacking_zero (G : SimpleGraph V) : G.IsFracPacking 0 :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun v ↦ by simp⟩

lemma IsFracPacking.mono {G : SimpleGraph V} {f g : V → ℝ} (hg : G.IsFracPacking g)
    (hf0 : ∀ v, 0 ≤ f v) (hfg : ∀ v, f v ≤ g v) : G.IsFracPacking f := by
  rw [isFracPacking_iff_nonneg_closedNeighborSum_le_one]
  exact ⟨hf0, fun v ↦
    (closedNeighborSum_mono fun u _ ↦ hfg u).trans (hg.closedNeighborSum_le_one v)⟩

lemma IsFracPacking.of_le {G H : SimpleGraph V} {g : V → ℝ} (hg : H.IsFracPacking g)
    (hGH : G ≤ H) : G.IsFracPacking g :=
  ⟨hg.1, fun v ↦ (closedNeighborSum_mono_graph hGH fun u _ ↦ hg.nonneg u).trans
    (hg.closedNeighborSum_le_one v)⟩

lemma Iso.isFracPacking_comp_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : W → ℝ) :
    G.IsFracPacking (g ∘ e) ↔ H.IsFracPacking g := by
  simp only [isFracPacking_iff, Function.comp_apply, e.closedNeighborSum_comp,
    e.surjective.forall]

lemma isFracPacking_bot_iff (g : V → ℝ) :
    (⊥ : SimpleGraph V).IsFracPacking g ↔ ∀ v, g v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [isFracPacking_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v ↦ by simpa using (h v).2⟩⟩

lemma isFracPacking_top_iff (g : V → ℝ) :
    (⊤ : SimpleGraph V).IsFracPacking g ↔ (∀ v, 0 ≤ g v) ∧ ∑ v : V, g v ≤ 1 := by
  rw [isFracPacking_iff_nonneg_closedNeighborSum_le_one]
  refine and_congr_right fun h0 ↦ ?_
  simp only [closedNeighborSum_top]
  rcases isEmpty_or_nonempty V with hem | hne
  · simp
  · obtain ⟨v⟩ := hne
    exact ⟨fun h ↦ h v, fun h _ ↦ h⟩

/-- The **fractional packing number** $\rho_f(G)$ of a finite simple graph `G`: the supremum of
$\sum_{v \in V} g(v)$ over all fractional packing functions `g : V → ℝ`. -/
noncomputable def fracPackingNumber (G : SimpleGraph V) : ℝ :=
  sSup {w : ℝ | ∃ g : V → ℝ, G.IsFracPacking g ∧ ∑ v : V, g v = w}

lemma fracPackingNumber_def (G : SimpleGraph V) :
    G.fracPackingNumber = sSup {w : ℝ | ∃ g : V → ℝ, G.IsFracPacking g ∧ ∑ v : V, g v = w} :=
  rfl

private lemma bddAbove_fracPacking_weights (G : SimpleGraph V) :
    BddAbove {w : ℝ | ∃ g : V → ℝ, G.IsFracPacking g ∧ ∑ v : V, g v = w} :=
  ⟨Fintype.card V, by rintro w ⟨g, hg, rfl⟩; exact hg.sum_le_card⟩

private lemma nonempty_fracPacking_weights (G : SimpleGraph V) :
    {w : ℝ | ∃ g : V → ℝ, G.IsFracPacking g ∧ ∑ v : V, g v = w}.Nonempty :=
  ⟨0, 0, G.isFracPacking_zero, by simp⟩

lemma le_fracPackingNumber_of_isFracPacking {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsFracPacking g) : ∑ v : V, g v ≤ G.fracPackingNumber :=
  le_csSup (bddAbove_fracPacking_weights G) ⟨g, hg, rfl⟩

lemma fracPackingNumber_le_of_forall {G : SimpleGraph V} {c : ℝ}
    (h : ∀ g : V → ℝ, G.IsFracPacking g → ∑ v : V, g v ≤ c) :
    G.fracPackingNumber ≤ c :=
  csSup_le (nonempty_fracPacking_weights G) (by rintro w ⟨g, hg, rfl⟩; exact h g hg)

lemma fracPackingNumber_nonneg (G : SimpleGraph V) : 0 ≤ G.fracPackingNumber := by
  simpa using G.le_fracPackingNumber_of_isFracPacking G.isFracPacking_zero

lemma fracPackingNumber_le_card (G : SimpleGraph V) : G.fracPackingNumber ≤ Fintype.card V :=
  fracPackingNumber_le_of_forall fun _ hg ↦ hg.sum_le_card

lemma one_le_fracPackingNumber_of_nonempty [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.fracPackingNumber := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let g : V → ℝ := fun v ↦ if v = v₀ then 1 else 0
  have hg : G.IsFracPacking g := by
    rw [isFracPacking_iff_nonneg_closedNeighborSum_le_one]
    refine ⟨fun v ↦ by dsimp [g]; split_ifs <;> norm_num, fun v ↦ ?_⟩
    exact (closedNeighborSum_le_sum (fun u ↦ by dsimp [g]; split_ifs <;> norm_num) v).trans_eq
      (by simp [g])
  simpa [g] using G.le_fracPackingNumber_of_isFracPacking hg

@[simp] lemma fracPackingNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.fracPackingNumber = 0 :=
  le_antisymm (G.fracPackingNumber_le_card.trans_eq (by simp)) G.fracPackingNumber_nonneg

@[grind =] lemma fracPackingNumber_eq_zero_iff (G : SimpleGraph V) :
    G.fracPackingNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ ?_, fun _ ↦ G.fracPackingNumber_of_isEmpty⟩
  linarith [G.one_le_fracPackingNumber_of_nonempty]

@[gcongr] lemma fracPackingNumber_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    H.fracPackingNumber ≤ G.fracPackingNumber :=
  H.fracPackingNumber_le_of_forall fun _ hg ↦
    G.le_fracPackingNumber_of_isFracPacking (hg.of_le hGH)

/-- Graph isomorphism preserves the fractional packing number. -/
theorem Iso.fracPackingNumber_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.fracPackingNumber = H.fracPackingNumber := by
  refine le_antisymm ?_ ?_
  · refine G.fracPackingNumber_le_of_forall fun f hf ↦ ?_
    have hle := H.le_fracPackingNumber_of_isFracPacking
      ((e.symm.isFracPacking_comp_iff f).mpr hf)
    rwa [← Fintype.sum_equiv e.symm.toEquiv (f ∘ e.symm) f fun _ ↦ rfl]
  · refine H.fracPackingNumber_le_of_forall fun g hg ↦ ?_
    have hle := G.le_fracPackingNumber_of_isFracPacking ((e.isFracPacking_comp_iff g).mpr hg)
    rwa [← Fintype.sum_equiv e.toEquiv (g ∘ e) g fun _ ↦ rfl]

@[simp]
lemma fracPackingNumber_bot : (⊥ : SimpleGraph V).fracPackingNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).fracPackingNumber_le_card ?_
  have hg : (⊥ : SimpleGraph V).IsFracPacking (fun _ ↦ 1) :=
    (isFracPacking_bot_iff (fun _ ↦ 1)).mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
  simpa using (⊥ : SimpleGraph V).le_fracPackingNumber_of_isFracPacking hg

@[simp]
lemma fracPackingNumber_top [Nonempty V] : (⊤ : SimpleGraph V).fracPackingNumber = 1 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_fracPackingNumber_of_nonempty
  exact fracPackingNumber_le_of_forall fun g hg ↦ ((isFracPacking_top_iff g).mp hg).2

end FracPacking

/-! ### 4. Weak and Strong LP Duality -/

section Duality

variable {V : Type*} [Fintype V]

/-- **Weak LP duality** (pointwise): the total weight of any fractional packing `g` is at most
the total weight of any fractional dominating function `f`. -/
theorem IsFracPacking.sum_le_sum_of_isFracDomination {G : SimpleGraph V} {g f : V → ℝ}
    (hg : G.IsFracPacking g) (hf : G.IsFracDomination f) : ∑ v : V, g v ≤ ∑ v : V, f v := by
  calc
    ∑ v : V, g v ≤ ∑ v : V, g v * G.closedNeighborSum f v :=
      Finset.sum_le_sum fun v _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (hf.one_le_closedNeighborSum v) (hg.nonneg v)
    _ = ∑ u : V, f u * G.closedNeighborSum g u := G.sum_mul_closedNeighborSum_eq f g
    _ ≤ ∑ u : V, f u :=
      Finset.sum_le_sum fun u _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (hg.closedNeighborSum_le_one u) (hf.nonneg u)

/-- Any fractional packing weight bounds `G.fracDominationNumber` from below. -/
theorem IsFracPacking.sum_le_fracDominationNumber {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsFracPacking g) : ∑ v : V, g v ≤ G.fracDominationNumber :=
  le_fracDominationNumber_of_forall fun _ hf ↦ hg.sum_le_sum_of_isFracDomination hf

/-- **Weak LP duality**: $\rho_f(G) \le \gamma_f(G)$. -/
theorem fracPackingNumber_le_fracDominationNumber (G : SimpleGraph V) :
    G.fracPackingNumber ≤ G.fracDominationNumber :=
  fracPackingNumber_le_of_forall fun _ hg ↦ hg.sum_le_fracDominationNumber

/-- **Complementary slackness** for fractional domination and fractional packing: `f` and `g`
attain equal total weights iff every vertex with `0 < f v` has tight packing constraint
`closedNeighborSum g v = 1` and every vertex with `0 < g v` has tight domination constraint
`closedNeighborSum f v = 1`. -/
theorem IsFracDomination.sum_eq_sum_iff_of_isFracPacking {G : SimpleGraph V} {f g : V → ℝ}
    (hf : G.IsFracDomination f) (hg : G.IsFracPacking g) :
    ∑ v : V, f v = ∑ v : V, g v ↔
      (∀ v : V, 0 < f v → G.closedNeighborSum g v = 1) ∧
        (∀ v : V, 0 < g v → G.closedNeighborSum f v = 1) := by
  have h1 : ∀ v ∈ (Finset.univ : Finset V), g v ≤ g v * G.closedNeighborSum f v := fun v _ ↦ by
    simpa using mul_le_mul_of_nonneg_left (hf.one_le_closedNeighborSum v) (hg.nonneg v)
  have h2 : ∀ u ∈ (Finset.univ : Finset V), f u * G.closedNeighborSum g u ≤ f u := fun u _ ↦ by
    simpa using mul_le_mul_of_nonneg_left (hg.closedNeighborSum_le_one u) (hf.nonneg u)
  constructor
  · intro heq
    have hsum1 := Finset.sum_le_sum h1
    have hsum2 := Finset.sum_le_sum h2
    have hmid := G.sum_mul_closedNeighborSum_eq f g
    have hv_eq := (Finset.sum_eq_sum_iff_of_le h1).mp (by linarith)
    have hu_eq := (Finset.sum_eq_sum_iff_of_le h2).mp (by linarith)
    refine ⟨fun u hupos ↦ mul_left_cancel₀ hupos.ne'
        (by simpa using hu_eq u (Finset.mem_univ u)),
      fun v hvpos ↦ mul_left_cancel₀ hvpos.ne'
        (by simpa using (hv_eq v (Finset.mem_univ v)).symm)⟩
  · rintro ⟨hu_tight, hv_tight⟩
    have hleft : ∑ v : V, g v = ∑ v : V, g v * G.closedNeighborSum f v :=
      Finset.sum_congr rfl fun v _ ↦ by
        rcases (hg.nonneg v).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [hv_tight v hpos, mul_one]
    have hright : ∑ u : V, f u * G.closedNeighborSum g u = ∑ u : V, f u :=
      Finset.sum_congr rfl fun u _ ↦ by
        rcases (hf.nonneg u).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [hu_tight u hpos, mul_one]
    rw [← hright, ← G.sum_mul_closedNeighborSum_eq f g, ← hleft]

end Duality

section DualityStrong

variable {V : Type*}

private noncomputable def closedNeighborMatrix (G : SimpleGraph V) : Matrix V V ℝ := by
  classical exact Matrix.of fun v u ↦ if u ∈ G.closedNeighborSet v then 1 else 0

private lemma closedNeighborMatrix_transpose (G : SimpleGraph V) :
    (closedNeighborMatrix G)ᵀ = closedNeighborMatrix G := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, closedNeighborMatrix, Matrix.of_apply]
  have h : v ∈ G.closedNeighborSet u ↔ u ∈ G.closedNeighborSet v := by
    simp [mem_closedNeighborSet, eq_comm, adj_comm]
  simp [h]

variable [Fintype V]

private lemma closedNeighborMatrix_mulVec (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    (closedNeighborMatrix G *ᵥ x) v = G.closedNeighborSum x v := by
  classical
  simp only [Matrix.mulVec, dotProduct, closedNeighborMatrix, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  rw [closedNeighborSum_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u; simp

/-- **Strong LP duality** (coupled attainment): every finite simple graph admits a fractional
dominating function `f` and a fractional packing `g` of equal total weight. -/
theorem exists_isFracDomination_and_isFracPacking_sum_eq (G : SimpleGraph V) :
    ∃ f g : V → ℝ, G.IsFracDomination f ∧ G.IsFracPacking g ∧ ∑ v : V, f v = ∑ v : V, g v := by
  let A := closedNeighborMatrix G
  let ones : V → ℝ := fun _ ↦ 1
  have hP : ∃ x : V → ℝ, LinearProgramming.IsIneqPrimalFeasible A ones x := by
    refine ⟨ones, LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun v ↦ ?_, fun _ ↦ zero_le_one⟩⟩
    dsimp [A, ones]
    rw [closedNeighborMatrix_mulVec]
    exact G.isFracDomination_one.one_le_closedNeighborSum v
  have hD : ∃ y : V → ℝ, LinearProgramming.IsIneqDualFeasible A ones y := by
    refine ⟨0, LinearProgramming.isIneqDualFeasible_iff.mpr ⟨fun v ↦ ?_, fun _ ↦ le_rfl⟩⟩
    dsimp [A, ones]
    rw [closedNeighborMatrix_transpose, closedNeighborMatrix_mulVec, closedNeighborSum_zero]
    exact zero_le_one
  obtain ⟨x, y, hxOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hxFeas := hxOpt.isIneqPrimalFeasible
  have hyFeas := hyOpt.isIneqDualFeasible
  let f : V → ℝ := fun v ↦ min (x v) 1
  have hf : G.IsFracDomination f := by
    refine ⟨fun v ↦ ⟨le_min (hxFeas.nonneg v) zero_le_one, min_le_right _ _⟩, fun v ↦ ?_⟩
    by_cases hge : ∃ u ∈ G.closedNeighborSet v, 1 ≤ x u
    · obtain ⟨u, hu, hux⟩ := hge
      have hfu : f u = 1 := min_eq_right hux
      exact hfu ▸ le_closedNeighborSum_of_mem (fun w _ ↦ le_min (hxFeas.nonneg w) zero_le_one) hu
    · push Not at hge
      have hcongr : G.closedNeighborSum f v = G.closedNeighborSum x v :=
        closedNeighborSum_congr fun u hu ↦ min_eq_left (hge u hu).le
      rw [hcongr, ← closedNeighborMatrix_mulVec]
      exact hxFeas.le_mulVec v
  have hy : G.IsFracPacking y := by
    rw [isFracPacking_iff_nonneg_closedNeighborSum_le_one]
    refine ⟨hyFeas.nonneg, fun v ↦ ?_⟩
    have hv := hyFeas.le v
    rwa [closedNeighborMatrix_transpose, closedNeighborMatrix_mulVec] at hv
  have hsum_eq : ∑ v : V, f v = ∑ v : V, y v := by
    have hlow : ∑ v : V, y v ≤ ∑ v : V, f v := hy.sum_le_sum_of_isFracDomination hf
    have hupp : ∑ v : V, f v ≤ ∑ v : V, x v :=
      Finset.sum_le_sum fun v _ ↦ min_le_left (x v) 1
    have hxy : ∑ v : V, x v = ∑ v : V, y v := by simpa [ones, dotProduct] using hEq
    exact le_antisymm (hupp.trans_eq hxy) hlow
  exact ⟨f, y, hf, hy, hsum_eq⟩

/-- **Strong LP duality**: $\rho_f(G) = \gamma_f(G)$ for every finite simple graph `G`. -/
theorem fracPackingNumber_eq_fracDominationNumber (G : SimpleGraph V) :
    G.fracPackingNumber = G.fracDominationNumber := by
  refine le_antisymm G.fracPackingNumber_le_fracDominationNumber ?_
  obtain ⟨f, g, hf, hg, heq⟩ := G.exists_isFracDomination_and_isFracPacking_sum_eq
  calc
    G.fracDominationNumber ≤ ∑ v : V, f v := G.fracDominationNumber_le_of_isFracDomination hf
    _ = ∑ v : V, g v := heq
    _ ≤ G.fracPackingNumber := G.le_fracPackingNumber_of_isFracPacking hg

/-- Every finite simple graph attains its fractional domination number at some fractional
dominating function. -/
theorem exists_isFracDomination_sum_eq_fracDominationNumber (G : SimpleGraph V) :
    ∃ f : V → ℝ, G.IsFracDomination f ∧ ∑ v : V, f v = G.fracDominationNumber := by
  obtain ⟨f, g, hf, hg, heq⟩ := G.exists_isFracDomination_and_isFracPacking_sum_eq
  refine ⟨f, hf, le_antisymm ?_ (G.fracDominationNumber_le_of_isFracDomination hf)⟩
  exact heq.trans_le hg.sum_le_fracDominationNumber

/-- Every finite simple graph attains its fractional packing number at some fractional packing
function. -/
theorem exists_isFracPacking_sum_eq_fracPackingNumber (G : SimpleGraph V) :
    ∃ g : V → ℝ, G.IsFracPacking g ∧ ∑ v : V, g v = G.fracPackingNumber := by
  obtain ⟨f, g, hf, hg, heq⟩ := G.exists_isFracDomination_and_isFracPacking_sum_eq
  refine ⟨g, hg, le_antisymm (G.le_fracPackingNumber_of_isFracPacking hg) ?_⟩
  rw [← heq, G.fracPackingNumber_eq_fracDominationNumber]
  exact G.fracDominationNumber_le_of_isFracDomination hf

end DualityStrong

/-! ### 5. Degree Bounds and Regular Graphs -/

section DegreeBounds

variable {V : Type*} [Fintype V]

/-- Degree lower bound on fractional domination: $|V| / (1 + \Delta(G)) \le \gamma_f(G)$. -/
theorem card_div_one_add_maxDegree_le_fracDominationNumber (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) / (1 + (G.maxDegree : ℝ)) ≤ G.fracDominationNumber := by
  let g : V → ℝ := fun _ ↦ 1 / (1 + (G.maxDegree : ℝ))
  have hden : (0 : ℝ) < 1 + (G.maxDegree : ℝ) := by positivity
  have hg : G.IsFracPacking g := by
    rw [isFracPacking_iff_nonneg_closedNeighborSum_le_one]
    refine ⟨fun _ ↦ by positivity, fun v ↦ ?_⟩
    rw [closedNeighborSum_const, ncard_closedNeighborSet_eq_degree_add_one, one_div,
      ← div_eq_mul_inv, div_le_one hden]
    have hdeg : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
    push_cast
    linarith
  have hsum : ∑ _v : V, g _v = (Fintype.card V : ℝ) / (1 + (G.maxDegree : ℝ)) := by
    simp [g, div_eq_mul_inv]
  exact hsum ▸ hg.sum_le_fracDominationNumber

/-- Degree upper bound on fractional domination: $\gamma_f(G) \le |V| / (1 + \delta(G))$. -/
theorem fracDominationNumber_le_card_div_one_add_minDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.fracDominationNumber ≤ (Fintype.card V : ℝ) / (1 + (G.minDegree : ℝ)) := by
  let f : V → ℝ := fun _ ↦ 1 / (1 + (G.minDegree : ℝ))
  have hden : (0 : ℝ) < 1 + (G.minDegree : ℝ) := by positivity
  have hf : G.IsFracDomination f := by
    refine ⟨fun _ ↦ ⟨by positivity, div_le_one hden |>.mpr (by linarith)⟩, fun v ↦ ?_⟩
    rw [closedNeighborSum_const, ncard_closedNeighborSet_eq_degree_add_one, one_div,
      ← div_eq_mul_inv, one_le_div hden]
    have hdeg : (G.minDegree : ℝ) ≤ G.degree v := Nat.cast_le.mpr (G.minDegree_le_degree v)
    push_cast
    linarith
  have hsum : ∑ _v : V, f _v = (Fintype.card V : ℝ) / (1 + (G.minDegree : ℝ)) := by
    simp [f, div_eq_mul_inv]
  exact hsum ▸ G.fracDominationNumber_le_of_isFracDomination hf

/-- Exact formula for $r$-regular graphs: $\gamma_f(G) = |V| / (1 + r)$. -/
theorem fracDominationNumber_eq_card_div_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.fracDominationNumber = (Fintype.card V : ℝ) / (1 + (r : ℝ)) := by
  let f : V → ℝ := fun _ ↦ 1 / (1 + (r : ℝ))
  have hden : (0 : ℝ) < 1 + (r : ℝ) := by positivity
  have hsum_v : ∀ v : V, G.closedNeighborSum f v = 1 := fun v ↦ by
    rw [closedNeighborSum_const, ncard_closedNeighborSet_eq_degree_add_one, hreg v,
      Nat.cast_add, Nat.cast_one, add_comm, one_div, mul_inv_cancel₀ hden.ne']
  have hf : G.IsFracDomination f :=
    ⟨fun _ ↦ ⟨by positivity, div_le_one hden |>.mpr (by linarith)⟩, fun v ↦ (hsum_v v).ge⟩
  have hg : G.IsFracPacking f := by
    rw [isFracPacking_iff_nonneg_closedNeighborSum_le_one]
    exact ⟨fun _ ↦ by positivity, fun v ↦ (hsum_v v).le⟩
  have hsum : ∑ _v : V, f _v = (Fintype.card V : ℝ) / (1 + (r : ℝ)) := by
    simp [f, div_eq_mul_inv]
  exact le_antisymm (hsum ▸ G.fracDominationNumber_le_of_isFracDomination hf)
    (hsum ▸ hg.sum_le_fracDominationNumber)

end DegreeBounds

/-! ### 6. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial witness for fractional domination: $\gamma_f(K_2) = 1$. -/
theorem fracDominationNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).fracDominationNumber = 1 :=
  fracDominationNumber_top

/-- Nontrivial witness for fractional domination: $\gamma_f(C_5) = 5/3$. -/
theorem fracDominationNumber_cycleGraph_five :
    (cycleGraph 5).fracDominationNumber = 5 / 3 := by
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 2)
  rw [fracDominationNumber_eq_card_div_of_isRegularOfDegree hreg]
  norm_num

/-- Integral domination number of $C_5$ is $2$. -/
theorem dominationNumber_cycleGraph_five : (cycleGraph 5).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · refine (cycleGraph 5).dominationNumber_le_of_isDominatingSet (S := {0, 2})
      (isDominatingSet_iff.mpr fun u ↦ ?_)
    fin_cases u
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, by decide⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨2, by simp, by decide⟩
    · exact Or.inr ⟨0, by simp, by decide⟩
  · obtain ⟨S, hS, hcard⟩ := (cycleGraph 5).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    by_contra! hlt
    have hcard01 : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcard01 with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.coe_empty, isDominatingSet_empty_iff] at hS
      exact hS.false 0
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hS (v + 2)).resolve_left (by simp)
      obtain rfl : v = w := (Finset.mem_singleton.mp hw).symm
      fin_cases v <;> revert hadj <;> decide

/-- Strict separation between fractional and integral domination on $C_5$:
$\gamma_f(C_5) = 5/3 < 2 = \gamma(C_5)$. -/
theorem fracDominationNumber_lt_dominationNumber_cycleGraph_five :
    (cycleGraph 5).fracDominationNumber < ((cycleGraph 5).dominationNumber : ℝ) := by
  rw [fracDominationNumber_cycleGraph_five, dominationNumber_cycleGraph_five]
  norm_num

/-- Positive witness for `SimpleGraph.IsFracDomination` on any nontrivial finite vertex type. -/
theorem exists_isFracDomination_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    ∃ f : V → ℝ, (∀ v, 0 < f v) ∧ 2 ≤ ∑ v : V, f v ∧ G.IsFracDomination f := by
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_, G.isFracDomination_one⟩
  simpa using (show (2 : ℝ) ≤ (Fintype.card V : ℝ) from by exact_mod_cast Fintype.one_lt_card)

/-- Negative witness for `SimpleGraph.IsFracDomination` on any nontrivial finite vertex type: the
zero weight lies in `[0, 1]^V` yet fails neighborhood domination. -/
theorem exists_not_isFracDomination_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    ∃ f : V → ℝ, (∀ v, f v ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ G.IsFracDomination f := by
  refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun h ↦ ?_⟩
  obtain ⟨v, _, _⟩ := exists_pair_ne V
  have hv := h.one_le_closedNeighborSum v
  simp only [closedNeighborSum_zero] at hv
  norm_num at hv

/-- Positive witness for `SimpleGraph.IsFracPacking` on any nontrivial finite vertex type: uniform
weight `1 / |V|` is strictly positive everywhere and sums to `1`. -/
theorem exists_isFracPacking_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    ∃ f : V → ℝ, (∀ v, 0 < f v) ∧ G.IsFracPacking f := by
  let f : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨f, fun _ ↦ inv_pos.mpr hcard, ?_⟩
  rw [isFracPacking_iff_nonneg_closedNeighborSum_le_one]
  refine ⟨fun _ ↦ by positivity, fun v ↦ ?_⟩
  exact (closedNeighborSum_le_sum (fun _ ↦ by positivity) v).trans_eq
    (by simp [f, hcard.ne'])

/-- Negative witness for `SimpleGraph.IsFracPacking` on any nontrivial finite vertex type. -/
theorem exists_not_isFracPacking_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    ∃ f : V → ℝ, (∀ v, 0 ≤ f v) ∧ ¬ G.IsFracPacking f := by
  refine ⟨fun _ ↦ 2, fun _ ↦ by norm_num, fun h ↦ ?_⟩
  obtain ⟨v, _, _⟩ := exists_pair_ne V
  have hv := h.le_one v
  norm_num at hv

/-- Box-constrained negative witness for `SimpleGraph.IsFracPacking` on $K_V$ for nontrivial
`V`: `fun _ ↦ 1` lies in `[0, 1]^V` yet violates the closed-neighborhood packing bound. -/
theorem not_isFracPacking_one_top {V : Type*} [Fintype V] [Nontrivial V] :
    ¬ (⊤ : SimpleGraph V).IsFracPacking (fun _ ↦ 1) := by
  intro h
  have hsum := ((isFracPacking_top_iff (fun _ ↦ 1)).mp h).2
  have hcard : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  linarith

end Witnesses

end SimpleGraph
