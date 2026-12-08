module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import PaperLib.Combinatorics.SpectralGraph.RestrictedCheeger
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.Cheeger
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Stationary Lazy Random Walks and Avoidance Bounds

This module formalizes stationary lazy random walks on finite simple graphs, connects their
finite-horizon path measures to `TauCeti.Probability.markovChainLaw`, proves the
Krivelevich–Nenadov spectral avoidance bound in terms of `SimpleGraph.edgeIsoperimetric` and
`SimpleGraph.maxDegree`, and deduces the partial connected hitting-set corollary:

1. **One-step transition kernel and stationary distribution (`lazyWalkStepProb`,
   `lazyStationaryProb`)**: at each vertex `u`, the walk stays at `u` with probability `1 / 2`
   (or `1` if `u` is isolated) and moves to each neighbor of `u` with probability
   `1 / (2 * deg_H(u))`; the degree-proportional distribution `lazyStationaryProb` is reversible
   and stationary (`sum_lazyWalkStepProb_stationary`).
2. **Finite-horizon path and avoidance probabilities (`lazyWalkPathProb`, `lazyWalkAvoidProb`)**:
   product path weights over `Fin (t + 1) → V`, total mass `1`, connectivity of the induced
   subgraph on the image of any positive-probability trajectory
   (`connected_image_of_lazyWalkPathProb_pos`), and total mass `lazyWalkAvoidProb W t` of paths
   avoiding `W : Finset V` up to time `t`.
3. **Markov-chain law bridge (`lazyStationaryPMF`, `lazyWalkStepPMF`, `lazyWalkKernel`,
   `lazyWalkLaw`)**: realizes the stationary lazy walk on `[DiscreteMeasurableSpace V]` via
   `ProbabilityTheory.Kernel.ofPMF` and `TauCeti.Probability.markovChainLaw`, identifying
   `lazyWalkAvoidProb W t` with the exact cylinder-event probability
   `markovChainLaw_lazyWalk_avoid_eq`.
4. **Krivelevich–Nenadov avoidance bound and partial connected hitting sets
   (`lazyWalkAvoidProb_le`, `exists_connected_meet_card_le`)**: compares `H.edgeIsoperimetric`
   against `H.cheegerConstant`, applies `SimpleGraph.Connected.cheegerConstant_sq_div_two_le`
   to bound the second eigenvalue `H.normAdjEigenvalue ⟨1, _⟩` of the normalized adjacency
   operator (conjugate via `D^{1/2}` to `H.normWalkMatrix`), iterates the `degInner` Rayleigh
   contraction for the unsymmetrized lazy transition operator `P = (I + D⁻¹ A) / 2` over
   `W`-avoiding vectors, and extracts a connected subset `T` of size at most `t + 1` hitting at
   least `q * (1 - exp (-α ^ 3 * w * t / (8 * N)))` target sets.

## Main declarations

- `PaperLib.SimpleGraph.lazyWalkStepProb`, `PaperLib.SimpleGraph.lazyWalkStepProb_def`,
  `PaperLib.SimpleGraph.lazyWalkStepProb_nonneg`,
  `PaperLib.SimpleGraph.sum_lazyWalkStepProb_eq_one`,
  `PaperLib.SimpleGraph.lazyWalkStepProb_pos_iff`.
- `PaperLib.SimpleGraph.lazyStationaryProb`, `PaperLib.SimpleGraph.lazyStationaryProb_def`,
  `PaperLib.SimpleGraph.lazyStationaryProb_nonneg`,
  `PaperLib.SimpleGraph.sum_lazyStationaryProb_eq_one`,
  `PaperLib.SimpleGraph.sum_lazyStationaryProb_eq_one_of_maxDegree_pos`,
  `PaperLib.SimpleGraph.sum_lazyStationaryProb_eq_one_of_nonempty`,
  `PaperLib.SimpleGraph.lazyStationaryProb_mul_lazyWalkStepProb_comm`,
  `PaperLib.SimpleGraph.sum_lazyWalkStepProb_stationary`.
- `PaperLib.SimpleGraph.lazyWalkPathProb`, `PaperLib.SimpleGraph.lazyWalkPathProb_def`,
  `PaperLib.SimpleGraph.lazyWalkPathProb_nonneg`,
  `PaperLib.SimpleGraph.sum_lazyWalkPathProb_eq_one`,
  `PaperLib.SimpleGraph.lazyWalkPathProb_pos_adj_or_eq`,
  `PaperLib.SimpleGraph.connected_image_of_lazyWalkPathProb_pos`.
- `PaperLib.SimpleGraph.lazyWalkAvoidProb`, `PaperLib.SimpleGraph.lazyWalkAvoidProb_def`,
  `PaperLib.SimpleGraph.lazyWalkAvoidProb_nonneg`, `PaperLib.SimpleGraph.lazyWalkAvoidProb_le_one`.
- `PaperLib.SimpleGraph.lazyStationaryPMF`, `PaperLib.SimpleGraph.lazyWalkStepPMF`,
  `PaperLib.SimpleGraph.lazyWalkKernel`, `PaperLib.SimpleGraph.lazyWalkLaw`,
  `PaperLib.SimpleGraph.lazyWalkLaw_prefix_singleton`,
  `PaperLib.SimpleGraph.lazyWalkLaw_avoid_eq`, `PaperLib.SimpleGraph.lazyWalkLaw_real_avoid_eq`,
  `PaperLib.SimpleGraph.markovChainLaw_lazyWalk_avoid_eq`.
- `PaperLib.SimpleGraph.edgeIsoperimetric_div_maxDegree_le_cheegerConstant`,
  `PaperLib.SimpleGraph.lazyWalkAvoidProb_le`,
  `PaperLib.SimpleGraph.exists_connected_meet_card_le`,
  `PaperLib.SimpleGraph.exists_connected_meet_card_le_nat`,
  `PaperLib.SimpleGraph.exists_connected_meet_card_le_of_nat`.
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. One-Step Lazy Walk Kernel and Stationary Distribution -/

section OneStep

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- One-step transition probability `P_H(u, v)` of the lazy random walk on `H`: stays at `u`
with probability `1 / 2` (or `1` when `H.degree u = 0`) and steps to each neighbor with
probability `1 / (2 * H.degree u)`. -/
noncomputable def lazyWalkStepProb (u v : V) : ℝ :=
  if H.degree u = 0 then (if u = v then 1 else 0)
  else if u = v then 1 / 2
  else if H.Adj u v then 1 / (2 * (H.degree u : ℝ)) else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.lazyWalkStepProb`. -/
theorem lazyWalkStepProb_def (u v : V) :
    lazyWalkStepProb H u v =
      if H.degree u = 0 then (if u = v then 1 else 0)
      else if u = v then 1 / 2
      else if H.Adj u v then 1 / (2 * (H.degree u : ℝ)) else 0 := by
  rw [lazyWalkStepProb]

/-- Diagonal transition probability `P_H(u, u)` of the lazy random walk. -/
@[simp, grind =]
theorem lazyWalkStepProb_self (u : V) :
    lazyWalkStepProb H u u = if H.degree u = 0 then 1 else 1 / 2 := by
  rw [lazyWalkStepProb_def]
  by_cases h : H.degree u = 0 <;> simp [h]

/-- Off-diagonal transition probability `P_H(u, v)` along an edge `H.Adj u v`. -/
@[simp, grind =]
theorem lazyWalkStepProb_of_adj {u v : V} (hadj : H.Adj u v) :
    lazyWalkStepProb H u v = 1 / (2 * (H.degree u : ℝ)) := by
  have hdeg : H.degree u ≠ 0 := (hadj.degree_pos_left).ne'
  simp [lazyWalkStepProb_def, hdeg, hadj.ne, hadj]

/-- Vanishing of `P_H(u, v)` for distinct non-adjacent vertices. -/
@[simp, grind =]
theorem lazyWalkStepProb_of_ne_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬ H.Adj u v) :
    lazyWalkStepProb H u v = 0 := by
  rw [lazyWalkStepProb_def]
  split_ifs <;> rfl

/-- Nonnegativity of `PaperLib.SimpleGraph.lazyWalkStepProb`. -/
theorem lazyWalkStepProb_nonneg (u v : V) : 0 ≤ lazyWalkStepProb H u v := by
  rw [lazyWalkStepProb_def]
  split_ifs <;> positivity

/-- Row stochasticity of `PaperLib.SimpleGraph.lazyWalkStepProb`: every row sums to `1`. -/
theorem sum_lazyWalkStepProb_eq_one (u : V) :
    ∑ v : V, lazyWalkStepProb H u v = 1 := by
  by_cases hdeg : H.degree u = 0
  · have hrow : ∀ v : V, lazyWalkStepProb H u v = if u = v then 1 else 0 := fun v ↦ by
      simp [lazyWalkStepProb_def, hdeg]
    simp [hrow]
  · have hdeg_pos : (0 : ℝ) < H.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      lazyWalkStepProb_self H u, ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
    have hrest :
        ∑ v ∈ Finset.univ.erase u, lazyWalkStepProb H u v =
          ∑ v ∈ H.neighborFinset u, (1 / (2 * (H.degree u : ℝ))) := by
      have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
        Finset.mem_erase.mpr ⟨((H.mem_neighborFinset u v).mp hv).ne', Finset.mem_univ v⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        exact lazyWalkStepProb_of_adj H ((H.mem_neighborFinset u v).mp hv)
      · intro v hv hnot
        have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        have hnadj : ¬ H.Adj u v := fun hadj ↦ hnot ((H.mem_neighborFinset u v).mpr hadj)
        exact lazyWalkStepProb_of_ne_not_adj H hne hnadj
    rw [hrest, Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul]
    field_simp [hdeg_pos.ne']
    ring

/-- Entrywise upper bound `lazyWalkStepProb H u v ≤ 1`. -/
theorem lazyWalkStepProb_le_one (u v : V) : lazyWalkStepProb H u v ≤ 1 := by
  have hle : lazyWalkStepProb H u v ≤ ∑ w : V, lazyWalkStepProb H u w :=
    Finset.single_le_sum (fun w _ ↦ lazyWalkStepProb_nonneg H u w) (Finset.mem_univ v)
  exact hle.trans_eq (sum_lazyWalkStepProb_eq_one H u)

/-- Exact positivity characterization of `PaperLib.SimpleGraph.lazyWalkStepProb`. -/
@[simp, grind =]
theorem lazyWalkStepProb_pos_iff (u v : V) :
    0 < lazyWalkStepProb H u v ↔ u = v ∨ H.Adj u v := by
  refine ⟨fun hpos ↦ ?_, fun hor ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    rw [lazyWalkStepProb_of_ne_not_adj H hnot.1 hnot.2] at hpos
    exact lt_irrefl 0 hpos
  · rcases hor with rfl | hadj
    · rw [lazyWalkStepProb_self H]
      split_ifs <;> norm_num
    · rw [lazyWalkStepProb_of_adj H hadj]
      have hdeg : (0 : ℝ) < H.degree u := Nat.cast_pos.mpr hadj.degree_pos_left
      positivity

end OneStep

section Stationary

variable {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]

private lemma nonempty_of_maxDegree_pos (hΔ : 1 ≤ H.maxDegree) : Nonempty V := by
  by_contra hnot
  have hemp : (Finset.univ : Finset V) = ∅ :=
    Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hnot)
  have h0 : H.maxDegree = 0 := by simp [SimpleGraph.maxDegree, hemp]
  omega

/-- Stationary distribution `π_H(v)` of the lazy random walk on `H`: `deg_H(v) / (2 |E(H)|)`
whenever `H` has at least one edge, and the uniform distribution `1 / |V|` on edgeless graphs. -/
noncomputable def lazyStationaryProb (v : V) : ℝ :=
  if H.edgeFinset.card = 0 then (1 : ℝ) / (Fintype.card V : ℝ)
  else (H.degree v : ℝ) / (2 * (H.edgeFinset.card : ℝ))

/-- Definitional expansion of `PaperLib.SimpleGraph.lazyStationaryProb`. -/
theorem lazyStationaryProb_def (v : V) :
    lazyStationaryProb H v =
      if H.edgeFinset.card = 0 then (1 : ℝ) / (Fintype.card V : ℝ)
      else (H.degree v : ℝ) / (2 * (H.edgeFinset.card : ℝ)) := by
  rw [lazyStationaryProb]

/-- On any graph with at least one edge, `lazyStationaryProb H v = deg_H(v) / (2 |E(H)|)`. -/
theorem lazyStationaryProb_eq_of_edgeFinset_pos (hE : 0 < H.edgeFinset.card) (v : V) :
    lazyStationaryProb H v = (H.degree v : ℝ) / (2 * (H.edgeFinset.card : ℝ)) := by
  rw [lazyStationaryProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hE.ne']

/-- On any graph with `1 ≤ H.maxDegree`, `lazyStationaryProb H v = deg_H(v) / (2 |E(H)|)`. -/
theorem lazyStationaryProb_eq_of_maxDegree_pos (hΔ : 1 ≤ H.maxDegree) (v : V) :
    lazyStationaryProb H v = (H.degree v : ℝ) / (2 * (H.edgeFinset.card : ℝ)) := by
  have : Nonempty V := nonempty_of_maxDegree_pos H hΔ
  obtain ⟨u, hu⟩ := H.exists_maximal_degree_vertex
  have hdeg_pos : 0 < H.degree u := by omega
  have hsum : 0 < ∑ w : V, H.degree w :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨u, Finset.mem_univ u, hdeg_pos⟩
  have hE : 0 < H.edgeFinset.card := by
    have hs := H.sum_degrees_eq_twice_card_edges
    omega
  exact lazyStationaryProb_eq_of_edgeFinset_pos H hE v

/-- Nonnegativity of `PaperLib.SimpleGraph.lazyStationaryProb`. -/
theorem lazyStationaryProb_nonneg (v : V) : 0 ≤ lazyStationaryProb H v := by
  rw [lazyStationaryProb_def]
  split_ifs <;> positivity

/-- Normalization `∑ v, lazyStationaryProb H v = 1` whenever `0 < H.edgeFinset.card`. -/
theorem sum_lazyStationaryProb_eq_one (hE : 0 < H.edgeFinset.card) :
    ∑ v : V, lazyStationaryProb H v = 1 := by
  simp_rw [lazyStationaryProb_eq_of_edgeFinset_pos H hE, ← Finset.sum_div, ← Nat.cast_sum,
    H.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  have hden : (2 : ℝ) * (H.edgeFinset.card : ℝ) ≠ 0 := by positivity
  exact div_self hden

/-- Normalization `∑ v, lazyStationaryProb H v = 1` whenever `1 ≤ H.maxDegree`. -/
theorem sum_lazyStationaryProb_eq_one_of_maxDegree_pos (hΔ : 1 ≤ H.maxDegree) :
    ∑ v : V, lazyStationaryProb H v = 1 := by
  have : Nonempty V := nonempty_of_maxDegree_pos H hΔ
  obtain ⟨u, hu⟩ := H.exists_maximal_degree_vertex
  have hdeg_pos : 0 < H.degree u := by omega
  have hsum : 0 < ∑ w : V, H.degree w :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨u, Finset.mem_univ u, hdeg_pos⟩
  have hE : 0 < H.edgeFinset.card := by
    have hs := H.sum_degrees_eq_twice_card_edges
    omega
  exact sum_lazyStationaryProb_eq_one H hE

/-- Normalization `∑ v, lazyStationaryProb H v = 1` on any nonempty finite vertex type. -/
theorem sum_lazyStationaryProb_eq_one_of_nonempty [Nonempty V] :
    ∑ v : V, lazyStationaryProb H v = 1 := by
  by_cases hE : H.edgeFinset.card = 0
  · simp_rw [lazyStationaryProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hE h, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_one_div_cancel hcard
  · exact sum_lazyStationaryProb_eq_one H (Nat.pos_of_ne_zero hE)

/-- Pointwise upper bound `lazyStationaryProb H v ≤ 1`. -/
theorem lazyStationaryProb_le_one (v : V) : lazyStationaryProb H v ≤ 1 := by
  have : Nonempty V := ⟨v⟩
  have hle : lazyStationaryProb H v ≤ ∑ w : V, lazyStationaryProb H w :=
    Finset.single_le_sum (fun w _ ↦ lazyStationaryProb_nonneg H w) (Finset.mem_univ v)
  exact hle.trans_eq (sum_lazyStationaryProb_eq_one_of_nonempty H)

/-- Detailed balance (reversibility): `π_H(u) P_H(u, v) = π_H(v) P_H(v, u)` for all `u, v`. -/
theorem lazyStationaryProb_mul_lazyWalkStepProb_comm [DecidableEq V] (u v : V) :
    lazyStationaryProb H u * lazyWalkStepProb H u v =
      lazyStationaryProb H v * lazyWalkStepProb H v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · by_cases hadj : H.Adj u v
    · have hE : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), H.mem_edgeFinset.mpr hadj⟩
      rw [lazyStationaryProb_eq_of_edgeFinset_pos H hE u,
        lazyStationaryProb_eq_of_edgeFinset_pos H hE v,
        lazyWalkStepProb_of_adj H hadj, lazyWalkStepProb_of_adj H hadj.symm]
      have hdu : (H.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hadj.degree_pos_left.ne'
      have hdv : (H.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hadj.symm.degree_pos_left.ne'
      field_simp [hdu, hdv]
    · have hnadj1 : ¬ H.Adj u v := hadj
      have hnadj2 : ¬ H.Adj v u := fun h ↦ hadj h.symm
      rw [lazyWalkStepProb_of_ne_not_adj H huv hnadj1,
        lazyWalkStepProb_of_ne_not_adj H (Ne.symm huv) hnadj2, mul_zero, mul_zero]

/-- Stationarity of `lazyStationaryProb H` for `lazyWalkStepProb H`:
`∑ u, π_H(u) P_H(u, v) = π_H(v)`. -/
theorem sum_lazyWalkStepProb_stationary [DecidableEq V] (v : V) :
    ∑ u : V, lazyStationaryProb H u * lazyWalkStepProb H u v = lazyStationaryProb H v := by
  simp_rw [lazyStationaryProb_mul_lazyWalkStepProb_comm H _ v, ← Finset.mul_sum,
    sum_lazyWalkStepProb_eq_one H v, mul_one]

end Stationary

/-! ### 2. Finite-Horizon Path and Avoidance Probabilities -/

private def pathCons {V : Type*} {t : ℕ} (u : V) (y : Fin t → V) : Fin (t + 1) → V :=
  Fin.cons u y

@[simp]
private lemma pathCons_zero {V : Type*} {t : ℕ} (u : V) (y : Fin t → V) :
    pathCons u y 0 = u := rfl

@[simp]
private lemma pathCons_succ {V : Type*} {t : ℕ} (u : V) (y : Fin t → V) (j : Fin t) :
    pathCons u y j.succ = y j := rfl

@[simp]
private lemma pathCons_one {V : Type*} {t : ℕ} (u : V) (y : Fin (t + 1) → V) :
    pathCons u y 1 = y 0 := rfl

private def finConsEquiv (V : Type*) (t : ℕ) : (V × (Fin t → V)) ≃ (Fin (t + 1) → V) where
  toFun p := pathCons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp [pathCons]
  right_inv x := Fin.cons_self_tail x

@[simp]
private lemma finConsEquiv_apply (V : Type*) (t : ℕ) (p : V × (Fin t → V)) :
    finConsEquiv V t p = pathCons p.1 p.2 := rfl

section PathAndAvoid

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Stationary probability of a length-`t` lazy random walk trajectory `x : Fin (t + 1) → V`. -/
noncomputable def lazyWalkPathProb (t : ℕ) (x : Fin (t + 1) → V) : ℝ :=
  lazyStationaryProb H (x 0) * ∏ j : Fin t, lazyWalkStepProb H (x j.castSucc) (x j.succ)

/-- Definitional expansion of `PaperLib.SimpleGraph.lazyWalkPathProb`. -/
theorem lazyWalkPathProb_def (t : ℕ) (x : Fin (t + 1) → V) :
    lazyWalkPathProb H t x =
      lazyStationaryProb H (x 0) *
        ∏ j : Fin t, lazyWalkStepProb H (x j.castSucc) (x j.succ) := by
  rw [lazyWalkPathProb]

/-- Length-`0` path probability reduces to `lazyStationaryProb H (x 0)`. -/
@[simp]
theorem lazyWalkPathProb_zero (x : Fin 1 → V) :
    lazyWalkPathProb H 0 x = lazyStationaryProb H (x 0) := by
  simp [lazyWalkPathProb_def]

/-- One-step recursion for `lazyWalkPathProb H` along `Fin.cons u y`. -/
theorem lazyWalkPathProb_succ (t : ℕ) (u : V) (y : Fin (t + 1) → V) :
    lazyWalkPathProb H (t + 1) (Fin.cons u y) =
      lazyStationaryProb H u * lazyWalkStepProb H u (y 0) *
        ∏ j : Fin t, lazyWalkStepProb H (y j.castSucc) (y j.succ) := by
  rw [lazyWalkPathProb_def, Fin.cons_zero, Fin.prod_univ_succ]
  have h1 : (Fin.cons u y : Fin (t + 2) → V) 1 = y 0 := rfl
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, h1, Fin.cons_succ,
    Fin.castSucc_succ, mul_assoc]

/-- Nonnegativity of `PaperLib.SimpleGraph.lazyWalkPathProb`. -/
theorem lazyWalkPathProb_nonneg (t : ℕ) (x : Fin (t + 1) → V) :
    0 ≤ lazyWalkPathProb H t x :=
  mul_nonneg (lazyStationaryProb_nonneg H (x 0))
    (Finset.prod_nonneg fun _ _ ↦ lazyWalkStepProb_nonneg H _ _)

private lemma sum_pathTailProd_eq_one (t : ℕ) (u : V) :
    (∑ y : Fin t → V,
      ∏ j : Fin t, lazyWalkStepProb H (pathCons u y j.castSucc) (pathCons u y j.succ)) = 1 := by
  induction t generalizing u with
  | zero =>
      simp
  | succ t ih =>
      rw [← Equiv.sum_comp (finConsEquiv V t), Fintype.sum_prod_type]
      have hterm : ∀ w : V, ∀ z : Fin t → V,
          (∏ j : Fin (t + 1),
            lazyWalkStepProb H (pathCons u (pathCons w z) j.castSucc)
              (pathCons u (pathCons w z) j.succ)) =
            lazyWalkStepProb H u w *
              ∏ j : Fin t, lazyWalkStepProb H (pathCons w z j.castSucc) (pathCons w z j.succ) :=
        fun w z ↦ by
          rw [Fin.prod_univ_succ]
          simp [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_succ]
      simp_rw [finConsEquiv_apply, hterm, ← Finset.mul_sum, ih, mul_one,
        sum_lazyWalkStepProb_eq_one H u]

/-- Total probability of all length-`t` lazy random walk paths equals `1` when `[Nonempty V]`. -/
theorem sum_lazyWalkPathProb_eq_one_of_nonempty [Nonempty V] (t : ℕ) :
    ∑ x : Fin (t + 1) → V, lazyWalkPathProb H t x = 1 := by
  rw [← Equiv.sum_comp (finConsEquiv V t), Fintype.sum_prod_type]
  simp_rw [finConsEquiv_apply, lazyWalkPathProb_def, pathCons_zero, ← Finset.mul_sum,
    sum_pathTailProd_eq_one H t, mul_one, sum_lazyStationaryProb_eq_one_of_nonempty H]

/-- Total probability of all length-`t` lazy random walk paths equals `1` when
`0 < H.edgeFinset.card`. -/
theorem sum_lazyWalkPathProb_eq_one (hE : 0 < H.edgeFinset.card) (t : ℕ) :
    ∑ x : Fin (t + 1) → V, lazyWalkPathProb H t x = 1 := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hE
  cases e using Sym2.ind with | _ u _ =>
    have : Nonempty V := ⟨u⟩
    exact sum_lazyWalkPathProb_eq_one_of_nonempty H t

/-- Total probability of all length-`t` lazy random walk paths equals `1` when `1 ≤ H.maxDegree`. -/
theorem sum_lazyWalkPathProb_eq_one_of_maxDegree_pos (hΔ : 1 ≤ H.maxDegree) (t : ℕ) :
    ∑ x : Fin (t + 1) → V, lazyWalkPathProb H t x = 1 := by
  have : Nonempty V := nonempty_of_maxDegree_pos H hΔ
  exact sum_lazyWalkPathProb_eq_one_of_nonempty H t

/-- Every positive-probability lazy walk trajectory takes only lazy or adjacent steps. -/
theorem lazyWalkPathProb_pos_adj_or_eq {t : ℕ} {x : Fin (t + 1) → V}
    (hx : 0 < lazyWalkPathProb H t x) :
    ∀ j : Fin t, x j.castSucc = x j.succ ∨ H.Adj (x j.castSucc) (x j.succ) := by
  intro j
  refine (lazyWalkStepProb_pos_iff H _ _).mp ?_
  by_contra hnot
  have hle : lazyWalkStepProb H (x j.castSucc) (x j.succ) ≤ 0 := not_lt.mp hnot
  have heq0 : lazyWalkStepProb H (x j.castSucc) (x j.succ) = 0 :=
    le_antisymm hle (lazyWalkStepProb_nonneg H _ _)
  have hprod0 : (∏ k : Fin t, lazyWalkStepProb H (x k.castSucc) (x k.succ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) heq0
  rw [lazyWalkPathProb_def, hprod0, mul_zero] at hx
  exact lt_irrefl 0 hx

/-- The image `Finset.univ.image x` of any positive-probability lazy walk trajectory induces a
connected subgraph of `H`. -/
theorem connected_image_of_lazyWalkPathProb_pos {t : ℕ} {x : Fin (t + 1) → V}
    (hx : 0 < lazyWalkPathProb H t x) :
    (H.induce ((Finset.univ.image x : Finset V) : Set V)).Connected := by
  let S : Finset V := Finset.univ.image x
  let G := H.induce (S : Set V)
  have hmem : ∀ i : Fin (t + 1), x i ∈ (S : Set V) := fun i ↦
    Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hreach_nat : ∀ (k : ℕ) (hk : k < t + 1),
      G.Reachable ⟨x 0, hmem 0⟩ ⟨x ⟨k, hk⟩, hmem ⟨k, hk⟩⟩ := by
    intro k
    induction k with
    | zero =>
        intro _hk
        exact Reachable.refl _
    | succ k ih =>
        intro hk1
        let j : Fin t := ⟨k, by omega⟩
        have hstep := lazyWalkPathProb_pos_adj_or_eq H hx j
        have ih' := ih (by omega)
        have _hc1 : (⟨k, by omega⟩ : Fin (t + 1)) = j.castSucc := rfl
        have _hc2 : (⟨k + 1, hk1⟩ : Fin (t + 1)) = j.succ := rfl
        rcases hstep with heq | hadj
        · have hsub : (⟨x ⟨k, by omega⟩, hmem ⟨k, by omega⟩⟩ : ↑(S : Set V)) =
              ⟨x ⟨k + 1, hk1⟩, hmem ⟨k + 1, hk1⟩⟩ :=
            Subtype.ext heq
          exact hsub ▸ ih'
        · have hadjG : G.Adj ⟨x ⟨k, by omega⟩, hmem ⟨k, by omega⟩⟩
              ⟨x ⟨k + 1, hk1⟩, hmem ⟨k + 1, hk1⟩⟩ := hadj
          exact ih'.trans hadjG.reachable
  have hne : Nonempty ↑(S : Set V) := ⟨⟨x 0, hmem 0⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨ia, _, hia⟩ := Finset.mem_image.mp (Finset.mem_coe.mp a.2)
  obtain ⟨ib, _, hib⟩ := Finset.mem_image.mp (Finset.mem_coe.mp b.2)
  have ha_eq : a = ⟨x ⟨ia.1, ia.isLt⟩, hmem ⟨ia.1, ia.isLt⟩⟩ := Subtype.ext hia.symm
  have hb_eq : b = ⟨x ⟨ib.1, ib.isLt⟩, hmem ⟨ib.1, ib.isLt⟩⟩ := Subtype.ext hib.symm
  rw [ha_eq, hb_eq]
  exact (hreach_nat ia.1 ia.isLt).symm.trans (hreach_nat ib.1 ib.isLt)

/-- Probability that a stationary lazy random walk `(X_0, ..., X_t)` avoids `W : Finset V` at
every step `j : Fin (t + 1)`. -/
noncomputable def lazyWalkAvoidProb (W : Finset V) (t : ℕ) : ℝ :=
  ∑ x : Fin (t + 1) → V, if (∀ j : Fin (t + 1), x j ∉ W) then lazyWalkPathProb H t x else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.lazyWalkAvoidProb`. -/
theorem lazyWalkAvoidProb_def (W : Finset V) (t : ℕ) :
    lazyWalkAvoidProb H W t =
      ∑ x : Fin (t + 1) → V,
        if (∀ j : Fin (t + 1), x j ∉ W) then lazyWalkPathProb H t x else 0 := by
  rw [lazyWalkAvoidProb]

/-- Nonnegativity of `PaperLib.SimpleGraph.lazyWalkAvoidProb`. -/
theorem lazyWalkAvoidProb_nonneg (W : Finset V) (t : ℕ) : 0 ≤ lazyWalkAvoidProb H W t := by
  rw [lazyWalkAvoidProb_def]
  exact Finset.sum_nonneg fun x _ ↦ by
    split_ifs <;> [exact lazyWalkPathProb_nonneg H t x; exact le_rfl]

/-- Universal upper bound `lazyWalkAvoidProb H W t ≤ 1`. -/
theorem lazyWalkAvoidProb_le_one (W : Finset V) (t : ℕ) : lazyWalkAvoidProb H W t ≤ 1 := by
  by_cases hV : Nonempty V
  · rw [lazyWalkAvoidProb_def, ← sum_lazyWalkPathProb_eq_one_of_nonempty H t]
    exact Finset.sum_le_sum fun x _ ↦ by
      split_ifs <;> [exact le_rfl; exact lazyWalkPathProb_nonneg H t x]
  · have hemp : IsEmpty (Fin (t + 1) → V) := ⟨fun x ↦ hV ⟨x 0⟩⟩
    rw [lazyWalkAvoidProb_def, Finset.univ_eq_empty, Finset.sum_empty]
    exact zero_le_one

/-- Avoiding the empty set has probability `1` on any nonempty graph. -/
@[simp]
theorem lazyWalkAvoidProb_empty [Nonempty V] (t : ℕ) : lazyWalkAvoidProb H ∅ t = 1 := by
  simp [lazyWalkAvoidProb_def, sum_lazyWalkPathProb_eq_one_of_nonempty H t]

/-- Avoiding `Finset.univ` has probability `0`. -/
@[simp]
theorem lazyWalkAvoidProb_univ (t : ℕ) : lazyWalkAvoidProb H Finset.univ t = 0 := by
  simp [lazyWalkAvoidProb_def]

/-- Antitonicity of `lazyWalkAvoidProb H` in the forbidden vertex subset `W`. -/
theorem lazyWalkAvoidProb_anti {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) (t : ℕ) :
    lazyWalkAvoidProb H W₂ t ≤ lazyWalkAvoidProb H W₁ t := by
  rw [lazyWalkAvoidProb_def, lazyWalkAvoidProb_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact False.elim (h1 fun j hj ↦ h2 j (hW hj))
  · exact lazyWalkPathProb_nonneg H t x
  · exact le_rfl

end PathAndAvoid

/-! ### 3. Bridge to `TauCeti.Probability.markovChainLaw` -/

section MarkovChainBridge

section PMFs

variable {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The stationary distribution `lazyStationaryProb H` packaged as a `PMF V`. -/
noncomputable def lazyStationaryPMF [Nonempty V] : PMF V :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (lazyStationaryProb H v)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ lazyStationaryProb_nonneg H v,
      sum_lazyStationaryProb_eq_one_of_nonempty H, ENNReal.ofReal_one]

/-- Evaluation of `lazyStationaryPMF H` at `v`. -/
@[simp, grind =]
theorem lazyStationaryPMF_apply [Nonempty V] (v : V) :
    lazyStationaryPMF H v = ENNReal.ofReal (lazyStationaryProb H v) := by
  rw [lazyStationaryPMF]; rfl

end PMFs

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The one-step lazy transition row `lazyWalkStepProb H u` packaged as a `PMF V`. -/
noncomputable def lazyWalkStepPMF (u : V) : PMF V :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (lazyWalkStepProb H u v)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ lazyWalkStepProb_nonneg H u v,
      sum_lazyWalkStepProb_eq_one H u, ENNReal.ofReal_one]

/-- Evaluation of `lazyWalkStepPMF H u` at `v`. -/
@[simp, grind =]
theorem lazyWalkStepPMF_apply (u v : V) :
    lazyWalkStepPMF H u v = ENNReal.ofReal (lazyWalkStepProb H u v) := by
  rw [lazyWalkStepPMF]; rfl

/-- The one-step lazy transition kernel `ProbabilityTheory.Kernel V V` on a discrete measurable
state space. -/
noncomputable def lazyWalkKernel [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    ProbabilityTheory.Kernel V V :=
  ProbabilityTheory.Kernel.ofPMF (lazyWalkStepPMF H)

/-- Singleton transition mass of `lazyWalkKernel H`. -/
@[simp, grind =]
theorem lazyWalkKernel_apply_singleton [MeasurableSpace V] [DiscreteMeasurableSpace V] (u v : V) :
    lazyWalkKernel H u {v} = ENNReal.ofReal (lazyWalkStepProb H u v) := by
  rw [lazyWalkKernel, ProbabilityTheory.Kernel.ofPMF_apply_singleton, lazyWalkStepPMF_apply]

scoped instance instIsMarkovKernelLazyWalkKernel
    [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    ProbabilityTheory.IsMarkovKernel (lazyWalkKernel H) := by
  rw [lazyWalkKernel]
  infer_instance

/-- Path law of the stationary lazy random walk on `ℕ → V` via
`TauCeti.Probability.markovChainLaw`. -/
noncomputable def lazyWalkLaw [MeasurableSpace V] [DiscreteMeasurableSpace V] [Nonempty V] :
    MeasureTheory.Measure (ℕ → V) :=
  TauCeti.Probability.markovChainLaw (lazyStationaryPMF H).toMeasure (lazyWalkKernel H)

/-- Definitional expansion of `PaperLib.SimpleGraph.lazyWalkLaw`. -/
theorem lazyWalkLaw_def [MeasurableSpace V] [DiscreteMeasurableSpace V] [Nonempty V] :
    lazyWalkLaw H =
      TauCeti.Probability.markovChainLaw (lazyStationaryPMF H).toMeasure (lazyWalkKernel H) := by
  rw [lazyWalkLaw]

scoped instance instIsProbabilityMeasureLazyWalkLaw
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [Nonempty V] :
    MeasureTheory.IsProbabilityMeasure (lazyWalkLaw H) := by
  rw [lazyWalkLaw_def]
  infer_instance

/-- Cylinder mass of a finite prefix `(X 0, ..., X t) = x` under `lazyWalkLaw H`. -/
theorem lazyWalkLaw_prefix_singleton [MeasurableSpace V] [DiscreteMeasurableSpace V] [Nonempty V]
    (t : ℕ) (x : Fin (t + 1) → V) :
    lazyWalkLaw H {ω : ℕ → V | ∀ j : Fin (t + 1), ω j = x j} =
      ENNReal.ofReal (lazyWalkPathProb H t x) := by
  let π : (ℕ → V) → (Fin (t + 1) → V) := fun ω j ↦ ω j.1
  have hπ : Measurable π := by fun_prop
  have hpre : {ω : ℕ → V | ∀ j : Fin (t + 1), ω j = x j} = π ⁻¹' {x} := by
    ext ω
    simp [π, funext_iff]
  rw [lazyWalkLaw_def, hpre, ← Measure.map_apply hπ (measurableSet_singleton x),
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), lazyStationaryPMF_apply]
  simp_rw [lazyWalkKernel_apply_singleton]
  have hprod : ∀ (s : Finset (Fin t)) (f : Fin t → ℝ), (∀ j ∈ s, 0 ≤ f j) →
      (∏ j ∈ s, ENNReal.ofReal (f j)) = ENNReal.ofReal (∏ j ∈ s, f j) := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj),
          ENNReal.ofReal_mul (hf a (Finset.mem_cons_self a s))]
  rw [lazyWalkPathProb_def, ENNReal.ofReal_mul (lazyStationaryProb_nonneg H (x 0)),
    hprod Finset.univ _ fun j _ ↦ lazyWalkStepProb_nonneg H _ _]

/-- `ℝ≥0∞`-valued cylinder probability of avoiding `W` up to time `t` under `lazyWalkLaw H`. -/
theorem lazyWalkLaw_avoid_eq [MeasurableSpace V] [DiscreteMeasurableSpace V] [Nonempty V]
    (W : Finset V) (t : ℕ) :
    lazyWalkLaw H {ω : ℕ → V | ∀ j : Fin (t + 1), ω j ∉ W} =
      ENNReal.ofReal (lazyWalkAvoidProb H W t) := by
  let π : (ℕ → V) → (Fin (t + 1) → V) := fun ω j ↦ ω j.1
  have hπ : Measurable π := by fun_prop
  let F : Finset (Fin (t + 1) → V) := Finset.univ.filter fun x ↦ ∀ j : Fin (t + 1), x j ∉ W
  have hpre : {ω : ℕ → V | ∀ j : Fin (t + 1), ω j ∉ W} =
      π ⁻¹' (⋃ x ∈ F, ({x} : Set (Fin (t + 1) → V))) := by
    ext ω
    simp [π, F]
  have hmeas : MeasurableSet (⋃ x ∈ F, ({x} : Set (Fin (t + 1) → V))) :=
    Finset.measurableSet_biUnion F fun x _ ↦ measurableSet_singleton x
  have hdisj : (F : Set (Fin (t + 1) → V)).PairwiseDisjoint
      (fun x ↦ ({x} : Set (Fin (t + 1) → V))) := fun x _ y _ hxy ↦
    Set.disjoint_singleton.mpr hxy
  rw [hpre, ← Measure.map_apply hπ hmeas,
    measure_biUnion_finset hdisj fun x _ ↦ measurableSet_singleton x]
  have hterm : ∀ x : Fin (t + 1) → V,
      ((lazyWalkLaw H).map π) {x} = ENNReal.ofReal (lazyWalkPathProb H t x) := fun x ↦ by
    rw [Measure.map_apply hπ (measurableSet_singleton x)]
    have h1 : π ⁻¹' {x} = {ω : ℕ → V | ∀ j : Fin (t + 1), ω j = x j} := by
      ext ω; simp [π, funext_iff]
    rw [h1, lazyWalkLaw_prefix_singleton H t x]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ lazyWalkPathProb_nonneg H t x,
    lazyWalkAvoidProb_def, ← Finset.sum_filter]

/-- Real-valued probability of avoiding `W` up to time `t` under `lazyWalkLaw H`. -/
theorem lazyWalkLaw_real_avoid_eq [MeasurableSpace V] [DiscreteMeasurableSpace V] [Nonempty V]
    (W : Finset V) (t : ℕ) :
    (lazyWalkLaw H).real {ω : ℕ → V | ∀ j : Fin (t + 1), ω j ∉ W} = lazyWalkAvoidProb H W t := by
  rw [Measure.real_def, lazyWalkLaw_avoid_eq H W t,
    ENNReal.toReal_ofReal (lazyWalkAvoidProb_nonneg H W t)]

/-- Explicit identification of `lazyWalkAvoidProb H W t` with the cylinder probability under
`TauCeti.Probability.markovChainLaw`. -/
theorem markovChainLaw_lazyWalk_avoid_eq [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Nonempty V] (W : Finset V) (t : ℕ) :
    (TauCeti.Probability.markovChainLaw (lazyStationaryPMF H).toMeasure
      (ProbabilityTheory.Kernel.ofPMF (lazyWalkStepPMF H))).real
      {ω : ℕ → V | ∀ j : Fin (t + 1), ω j ∉ W} = lazyWalkAvoidProb H W t :=
  lazyWalkLaw_real_avoid_eq H W t

end MarkovChainBridge

/-! ### 4. Krivelevich–Nenadov Avoidance Lemma and Partial Connected Hitting Sets -/

section AvoidanceAndHitting

private lemma compl_nonempty_of_ne_univ {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} (hSn : S ≠ Finset.univ) : Sᶜ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hSn
  ext v
  simp only [Finset.mem_univ, iff_true]
  by_contra hv
  have hmem : v ∈ Sᶜ := Finset.mem_compl.mpr hv
  rw [h] at hmem
  exact Finset.notMem_empty v hmem

/-- Comparison between the unnormalized and normalized Cheeger constants:
`H.edgeIsoperimetric / H.maxDegree ≤ H.cheegerConstant`. -/
theorem edgeIsoperimetric_div_maxDegree_le_cheegerConstant {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 2 ≤ Fintype.card V)
    (hΔ : 1 ≤ H.maxDegree) (hdeg : ∀ v : V, 0 < H.degree v) :
    H.edgeIsoperimetric / (H.maxDegree : ℝ) ≤ H.cheegerConstant := by
  have hne := H.cheegerCuts_nonempty_of_degree_pos hcard hdeg
  obtain ⟨S, hS, hvol_le, heq⟩ := H.exists_edgeExpansion_eq_cheegerConstant hne
  obtain ⟨hSne, hSn⟩ := (H.mem_cheegerCuts_iff_of_degree_pos hdeg S).mp hS
  have hΔ_pos : (0 : ℝ) < H.maxDegree := Nat.cast_pos.mpr hΔ
  have hvolS_pos : (0 : ℝ) < vol H S := Nat.cast_pos.mpr (H.vol_pos_of_nonempty hdeg hSne)
  have hcc_eq : H.cheegerConstant = (H.edgeCutCount S : ℝ) / (vol H S : ℝ) := by
    rw [← heq, H.edgeExpansion_def, min_eq_left (Nat.cast_le.mpr hvol_le)]
  have hvol_bound : ∀ T : Finset V, (vol H T : ℝ) ≤ (H.maxDegree : ℝ) * (T.card : ℝ) := by
    intro T
    rw [H.vol_def, Nat.cast_sum]
    exact (Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (H.degree_le_maxDegree v)).trans_eq
      (by simp [mul_comm])
  have hiso_mul : H.edgeIsoperimetric * (vol H S : ℝ) ≤
      (H.maxDegree : ℝ) * (H.edgeCutCount S : ℝ) := by
    by_cases h2 : 2 * S.card ≤ Fintype.card V
    · have hcut := H.edgeIsoperimetric_le_div hSne.card_pos h2
      rw [outCutArcCount_toDigraph_eq_edgeCutCount,
        le_div_iff₀ (Nat.cast_pos.mpr hSne.card_pos)] at hcut
      calc H.edgeIsoperimetric * (vol H S : ℝ)
          ≤ H.edgeIsoperimetric * ((H.maxDegree : ℝ) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (hvol_bound S) H.edgeIsoperimetric_nonneg
        _ = (H.maxDegree : ℝ) * (H.edgeIsoperimetric * (S.card : ℝ)) := by ring
        _ ≤ (H.maxDegree : ℝ) * (H.edgeCutCount S : ℝ) :=
            mul_le_mul_of_nonneg_left hcut hΔ_pos.le
    · have hSnec : Sᶜ.Nonempty := compl_nonempty_of_ne_univ hSn
      have h2c : 2 * Sᶜ.card ≤ Fintype.card V := by rw [Finset.card_compl]; omega
      have hcut := H.edgeIsoperimetric_le_div hSnec.card_pos h2c
      rw [outCutArcCount_toDigraph_eq_edgeCutCount, H.edgeCutCount_compl,
        le_div_iff₀ (Nat.cast_pos.mpr hSnec.card_pos)] at hcut
      have hvol_compl : (vol H S : ℝ) ≤ (H.maxDegree : ℝ) * (Sᶜ.card : ℝ) :=
        (Nat.cast_le.mpr hvol_le).trans (hvol_bound Sᶜ)
      calc H.edgeIsoperimetric * (vol H S : ℝ)
          ≤ H.edgeIsoperimetric * ((H.maxDegree : ℝ) * (Sᶜ.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hvol_compl H.edgeIsoperimetric_nonneg
        _ = (H.maxDegree : ℝ) * (H.edgeIsoperimetric * (Sᶜ.card : ℝ)) := by ring
        _ ≤ (H.maxDegree : ℝ) * (H.edgeCutCount S : ℝ) :=
            mul_le_mul_of_nonneg_left hcut hΔ_pos.le
  rw [hcc_eq, div_le_div_iff₀ hΔ_pos hvolS_pos]
  linarith

private noncomputable def lazyWalkOp {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (f : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, lazyWalkStepProb H u v * f v

private lemma lazyWalkOp_eq_of_degree_pos {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : ∀ v : V, 0 < H.degree v) (f : V → ℝ) :
    lazyWalkOp H f = (1 / 2 : ℝ) • (f + H.normWalkMatrix *ᵥ f) := by
  ext u
  rw [lazyWalkOp, Pi.smul_apply, smul_eq_mul, Pi.add_apply, H.normWalkMatrix_mulVec_apply f u,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), lazyWalkStepProb_self H u,
    ite_eq_right_iff.mpr fun h ↦ absurd h (hdeg u).ne']
  have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
    Finset.mem_erase.mpr ⟨((H.mem_neighborFinset u v).mp hv).ne', Finset.mem_univ v⟩
  have hrest :
      ∑ v ∈ Finset.univ.erase u, lazyWalkStepProb H u v * f v =
        ∑ v ∈ H.neighborFinset u, (1 / (2 * (H.degree u : ℝ))) * f v := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [lazyWalkStepProb_of_adj H ((H.mem_neighborFinset u v).mp hv)]
    · intro v hv hnot
      have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hnadj : ¬ H.Adj u v := fun hadj ↦ hnot ((H.mem_neighborFinset u v).mpr hadj)
      rw [lazyWalkStepProb_of_ne_not_adj H hne hnadj, zero_mul]
  rw [hrest, ← Finset.mul_sum]
  ring

private lemma degInner_normWalkMatrix_self_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (f : V → ℝ) :
    H.degInner (H.normWalkMatrix *ᵥ f) (H.normWalkMatrix *ᵥ f) ≤ H.degInner f f := by
  rw [H.degInner_def, H.degInner_def]
  have hpt : ∀ u : V,
      (H.normWalkMatrix *ᵥ f) u * (H.normWalkMatrix *ᵥ f) u * (H.degree u : ℝ) ≤
        ∑ v ∈ H.neighborFinset u, f v ^ 2 := by
    intro u
    rw [H.normWalkMatrix_mulVec_apply f u]
    by_cases hu : H.degree u = 0
    · simp only [hu, Nat.cast_zero, _root_.inv_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hupos : (0 : ℝ) < H.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (H.neighborFinset u) (fun _ ↦ (1 : ℝ)) f
      simp only [one_mul, one_pow, Finset.sum_const, H.card_neighborFinset_eq_degree,
        nsmul_eq_mul, mul_one] at hcs
      have hmul :
          ((H.degree u : ℝ)⁻¹ * ∑ v ∈ H.neighborFinset u, f v) *
              ((H.degree u : ℝ)⁻¹ * ∑ v ∈ H.neighborFinset u, f v) * (H.degree u : ℝ) =
            (∑ v ∈ H.neighborFinset u, f v) ^ 2 / (H.degree u : ℝ) := by
        field_simp [hupos.ne']
      rw [hmul, div_le_iff₀ hupos, mul_comm]
      exact hcs
  refine (Finset.sum_le_sum fun u _ ↦ hpt u).trans_eq ?_
  have hswap : (∑ u : V, ∑ v ∈ H.neighborFinset u, f v ^ 2) =
      ∑ u : V, ∑ v : V, if H.Adj u v then f v ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [H.degree_eq_sum_if_adj (R := ℝ) v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hadj : H.Adj u v
  · simp [hadj, hadj.symm, sq]
  · have hnadj : ¬ H.Adj v u := fun h ↦ hadj h.symm
    simp [hadj, hnadj]

private lemma degInner_lazyWalkOp_self_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : ∀ v : V, 0 < H.degree v) (f : V → ℝ) :
    H.degInner (lazyWalkOp H f) (lazyWalkOp H f) ≤ H.degInner f (lazyWalkOp H f) := by
  simp_rw [lazyWalkOp_eq_of_degree_pos H hdeg f, H.degInner_smul_left, H.degInner_smul_right,
    H.degInner_add_left, H.degInner_add_right, H.degInner_comm (H.normWalkMatrix *ᵥ f) f]
  linarith [degInner_normWalkMatrix_self_le H f]

private lemma degInner_lazyWalkOp_le_of_vanish {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 2 ≤ Fintype.card V)
    (hΔ : 1 ≤ H.maxDegree) (hiso : 0 < H.edgeIsoperimetric) (W : Finset V)
    {f : V → ℝ} (hfW : ∀ w ∈ W, f w = 0) :
    H.degInner f (lazyWalkOp H f) ≤
      (1 - H.edgeIsoperimetric ^ 3 * (W.card : ℝ) /
        (4 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ))) * H.degInner f f := by
  have hdeg : ∀ v : V, 0 < H.degree v := fun v ↦ by
    have h := hiso.trans_le (H.edgeIsoperimetric_le_degree hcard v)
    exact Nat.cast_pos.mp h
  have hconn : H.Connected := H.connected_of_edgeIsoperimetric_pos hiso
  set M₂ : ℝ := (vol H Finset.univ : ℝ)
  have hM2_pos : 0 < M₂ :=
    Nat.cast_pos.mpr (H.vol_pos_of_nonempty hdeg ⟨hconn.nonempty.some, Finset.mem_univ _⟩)
  have h11 : H.degInner (1 : V → ℝ) 1 = M₂ := by
    simp [M₂, degInner_def, vol_def]
  let c : ℝ := H.degInner f 1 / M₂
  let g : V → ℝ := f - c • (1 : V → ℝ)
  have hg1 : H.degInner g 1 = 0 := by
    rw [H.degInner_sub_left, H.degInner_smul_left, h11, div_mul_cancel₀ _ hM2_pos.ne', sub_self]
  have hff_eq : H.degInner f f = c ^ 2 * M₂ + H.degInner g g := by
    have hgg : H.degInner g g = H.degInner f f - c ^ 2 * M₂ := by
      rw [H.degInner_sub_left, H.degInner_sub_right, H.degInner_sub_right,
        H.degInner_smul_left, H.degInner_smul_right, H.degInner_smul_left,
        H.degInner_smul_right, H.degInner_comm 1 f, h11]
      have hcM : c * M₂ = H.degInner f 1 := div_mul_cancel₀ _ hM2_pos.ne'
      rw [← hcM]
      ring
    linarith
  have hfPf_eq : H.degInner f (H.normWalkMatrix *ᵥ f) =
      c ^ 2 * M₂ + H.degInner g (H.normWalkMatrix *ᵥ g) := by
    have hfg : f = g + c • (1 : V → ℝ) := by simp [g]
    conv_lhs => rw [hfg, Matrix.mulVec_add, Matrix.mulVec_smul, H.normWalkMatrix_mulVec_one hdeg]
    rw [H.degInner_add_left, H.degInner_add_right, H.degInner_add_right,
      H.degInner_smul_left, H.degInner_smul_right, H.degInner_smul_left, H.degInner_smul_right,
      H.degInner_comm 1 (H.normWalkMatrix *ᵥ g), ← H.degInner_normWalkMatrix_comm g 1,
      H.normWalkMatrix_mulVec_one hdeg, hg1, h11]
    ring
  set μ₁ : ℝ := H.normAdjEigenvalue ⟨1, hcard⟩
  have hray1 : H.degInner g (H.normWalkMatrix *ᵥ g) ≤ μ₁ * H.degInner g g :=
    hconn.degInner_normWalkMatrix_le_normAdjEigenvalue_one hcard hg1
  have h1_sub_μ1_nn : 0 ≤ 1 - μ₁ := sub_nonneg.mpr (H.normAdjEigenvalue_le_one ⟨1, hcard⟩)
  let wCompl : V → ℝ := fun u ↦ if u ∈ W then 0 else 1
  have hf_wCompl : H.degInner f 1 = H.degInner f wCompl := by
    rw [H.degInner_def, H.degInner_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ W
    · simp [wCompl, hu, hfW u hu]
    · simp [wCompl, hu]
  have hwCompl_sq : H.degInner wCompl wCompl = M₂ - (vol H W : ℝ) := by
    have hsum_vc : H.degInner wCompl wCompl = (vol H Wᶜ : ℝ) := by
      rw [H.degInner_def, H.vol_def, Nat.cast_sum]
      have h1 : ∀ u : V, wCompl u * wCompl u * (H.degree u : ℝ) =
          if u ∈ Wᶜ then (H.degree u : ℝ) else 0 := fun u ↦ by
        by_cases hu : u ∈ W <;> simp [wCompl, hu]
      simp_rw [h1, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
    have hpart : (vol H W : ℝ) + (vol H Wᶜ : ℝ) = M₂ := by
      simpa [M₂] using congrArg (Nat.cast (R := ℝ)) (vol_add_vol_compl H W)
    linarith
  have hc_bound : c ^ 2 * M₂ ≤ H.degInner f f * (1 - (vol H W : ℝ) / M₂) := by
    have hcs := H.degInner_sq_le f wCompl
    rw [← hf_wCompl, hwCompl_sq] at hcs
    have hc2 : c ^ 2 * M₂ = (H.degInner f 1) ^ 2 / M₂ := by
      dsimp only [c]
      field_simp [hM2_pos.ne']
    rw [hc2, div_le_iff₀ hM2_pos]
    have hmul_eq : H.degInner f f * (1 - (vol H W : ℝ) / M₂) * M₂ =
        H.degInner f f * (M₂ - (vol H W : ℝ)) := by
      field_simp [hM2_pos.ne']
    exact hcs.trans_eq hmul_eq.symm
  have hwalk_bound :
      H.degInner f (H.normWalkMatrix *ᵥ f) ≤
        (1 - (1 - μ₁) * ((vol H W : ℝ) / M₂)) * H.degInner f f := by
    have hgg_eq : H.degInner g g = H.degInner f f - c ^ 2 * M₂ := by linarith
    rw [hfPf_eq]
    rw [hgg_eq] at hray1
    have h2 : (1 - μ₁) * (c ^ 2 * M₂) ≤
        (1 - μ₁) * (H.degInner f f * (1 - (vol H W : ℝ) / M₂)) :=
      mul_le_mul_of_nonneg_left hc_bound h1_sub_μ1_nn
    linarith
  have hcheeger_gap :
      (H.edgeIsoperimetric / (H.maxDegree : ℝ)) ^ 2 / 4 ≤ (1 - μ₁) / 2 := by
    have h1 : H.edgeIsoperimetric / (H.maxDegree : ℝ) ≤ H.cheegerConstant :=
      edgeIsoperimetric_div_maxDegree_le_cheegerConstant H hcard hΔ hdeg
    have h2 : (H.edgeIsoperimetric / (H.maxDegree : ℝ)) ^ 2 ≤ H.cheegerConstant ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : H.cheegerConstant ^ 2 / 2 ≤ 1 - μ₁ :=
      hconn.cheegerConstant_sq_div_two_le hcard
    linarith
  have hvolW_lb : H.edgeIsoperimetric * (W.card : ℝ) ≤ (vol H W : ℝ) := by
    rw [H.vol_def, Nat.cast_sum]
    calc H.edgeIsoperimetric * (W.card : ℝ)
        = ∑ _w ∈ W, H.edgeIsoperimetric := by simp [mul_comm]
      _ ≤ ∑ w ∈ W, (H.degree w : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ H.edgeIsoperimetric_le_degree hcard w
  have hM2_ub : M₂ ≤ (H.maxDegree : ℝ) * (Fintype.card V : ℝ) := by
    rw [show M₂ = (vol H Finset.univ : ℝ) from rfl, H.vol_def, Nat.cast_sum]
    exact (Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (H.degree_le_maxDegree v)).trans_eq
      (by simp [mul_comm])
  have hΔ_pos : (0 : ℝ) < H.maxDegree := Nat.cast_pos.mpr hΔ
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hmeasure_lb :
      H.edgeIsoperimetric * (W.card : ℝ) / ((H.maxDegree : ℝ) * (Fintype.card V : ℝ)) ≤
        (vol H W : ℝ) / M₂ := by
    rw [div_le_div_iff₀ (mul_pos hΔ_pos hN_pos) hM2_pos]
    calc H.edgeIsoperimetric * (W.card : ℝ) * M₂
        ≤ (vol H W : ℝ) * M₂ := mul_le_mul_of_nonneg_right hvolW_lb hM2_pos.le
      _ ≤ (vol H W : ℝ) * ((H.maxDegree : ℝ) * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hM2_ub (Nat.cast_nonneg _)
  have hprod_lb :
      H.edgeIsoperimetric ^ 3 * (W.card : ℝ) /
          (4 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ)) ≤
        ((1 - μ₁) / 2) * ((vol H W : ℝ) / M₂) := by
    have hmul := mul_le_mul hcheeger_gap hmeasure_lb (by positivity)
      (div_nonneg h1_sub_μ1_nn (by norm_num))
    have hlhs :
        (H.edgeIsoperimetric / (H.maxDegree : ℝ)) ^ 2 / 4 *
            (H.edgeIsoperimetric * (W.card : ℝ) / ((H.maxDegree : ℝ) * (Fintype.card V : ℝ))) =
          H.edgeIsoperimetric ^ 3 * (W.card : ℝ) /
            (4 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ)) := by
      field_simp [hΔ_pos.ne', hN_pos.ne']
    exact hlhs ▸ hmul
  have hlazy_eq : H.degInner f (lazyWalkOp H f) =
      (1 / 2 : ℝ) * (H.degInner f f + H.degInner f (H.normWalkMatrix *ᵥ f)) := by
    rw [lazyWalkOp_eq_of_degree_pos H hdeg f, H.degInner_smul_right, H.degInner_add_right]
  have hff_nn : 0 ≤ H.degInner f f := H.degInner_self_nonneg f
  calc H.degInner f (lazyWalkOp H f)
      = (1 / 2 : ℝ) * (H.degInner f f + H.degInner f (H.normWalkMatrix *ᵥ f)) := hlazy_eq
    _ ≤ (1 / 2 : ℝ) *
          (H.degInner f f + (1 - (1 - μ₁) * ((vol H W : ℝ) / M₂)) * H.degInner f f) := by
        linarith
    _ = (1 - ((1 - μ₁) / 2) * ((vol H W : ℝ) / M₂)) * H.degInner f f := by ring
    _ ≤ (1 - H.edgeIsoperimetric ^ 3 * (W.card : ℝ) /
          (4 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ))) * H.degInner f f :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left hprod_lb 1) hff_nn

private noncomputable def lazyAvoidVec {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Finset V) : ℕ → V → ℝ
  | 0, v => if v ∈ W then 0 else 1
  | k + 1, v => if v ∈ W then 0 else lazyWalkOp H (lazyAvoidVec H W k) v

private lemma lazyAvoidVec_mem_W {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Finset V) (k : ℕ) {w : V} (hw : w ∈ W) :
    lazyAvoidVec H W k w = 0 := by
  cases k <;> simp [lazyAvoidVec, hw]

private lemma lazyAvoidVec_zero_mul {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Finset V) (k : ℕ) (v : V) :
    lazyAvoidVec H W 0 v * lazyAvoidVec H W k v = lazyAvoidVec H W k v := by
  by_cases hv : v ∈ W
  · simp [lazyAvoidVec, hv, lazyAvoidVec_mem_W H W k hv]
  · simp [lazyAvoidVec, hv]

private lemma lazyAvoidVec_eq_sum_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Finset V) (t : ℕ) (u : V) :
    lazyAvoidVec H W t u =
      ∑ y : Fin t → V,
        if (∀ j : Fin (t + 1), pathCons u y j ∉ W) then
          ∏ j : Fin t, lazyWalkStepProb H (pathCons u y j.castSucc) (pathCons u y j.succ)
        else 0 := by
  induction t generalizing u with
  | zero =>
      simp [lazyAvoidVec]
  | succ t ih =>
      have hsplit :
          (∑ y : Fin (t + 1) → V,
            if (∀ j : Fin (t + 2), pathCons u y j ∉ W) then
              ∏ j : Fin (t + 1),
                lazyWalkStepProb H (pathCons u y j.castSucc) (pathCons u y j.succ)
            else 0) =
            ∑ p : V × (Fin t → V),
              (if u ∈ W then (0 : ℝ) else lazyWalkStepProb H u p.1) *
                (if (∀ j : Fin (t + 1), pathCons p.1 p.2 j ∉ W) then
                  ∏ j : Fin t,
                    lazyWalkStepProb H (pathCons p.1 p.2 j.castSucc) (pathCons p.1 p.2 j.succ)
                else 0) := by
        refine (Fintype.sum_equiv (finConsEquiv V t) _ _ ?_).symm
        rintro ⟨w, z⟩
        change
          (if u ∈ W then (0 : ℝ) else lazyWalkStepProb H u w) *
              (if (∀ j : Fin (t + 1), pathCons w z j ∉ W) then
                ∏ j : Fin t, lazyWalkStepProb H (pathCons w z j.castSucc) (pathCons w z j.succ)
              else 0) =
            if (∀ j : Fin (t + 2), pathCons u (pathCons w z) j ∉ W) then
              ∏ j : Fin (t + 1),
                lazyWalkStepProb H (pathCons u (pathCons w z) j.castSucc)
                  (pathCons u (pathCons w z) j.succ)
            else 0
        have hiff : (∀ j : Fin (t + 2), pathCons u (pathCons w z) j ∉ W) ↔
            u ∉ W ∧ (∀ j : Fin (t + 1), pathCons w z j ∉ W) := by
          rw [Fin.forall_fin_succ]
          simp
        by_cases hu : u ∈ W
        · have hnot : ¬ (∀ j : Fin (t + 2), pathCons u (pathCons w z) j ∉ W) := by
            rw [hiff]; exact fun h ↦ h.1 hu
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hu hn, zero_mul,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        · by_cases hwz : ∀ j : Fin (t + 1), pathCons w z j ∉ W
          · have hall : ∀ j : Fin (t + 2), pathCons u (pathCons w z) j ∉ W := hiff.mpr ⟨hu, hwz⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu,
              ite_eq_left_iff.mpr fun hn ↦ absurd hwz hn,
              ite_eq_left_iff.mpr fun hn ↦ absurd hall hn, Fin.prod_univ_succ]
            simp [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_succ]
          · have hnot : ¬ (∀ j : Fin (t + 2), pathCons u (pathCons w z) j ∉ W) := by
              rw [hiff]; exact fun h ↦ hwz h.2
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwz, mul_zero,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      rw [hsplit, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← ih]
      by_cases hu : u ∈ W
      · simp [lazyAvoidVec, hu]
      · simp [lazyAvoidVec, hu, lazyWalkOp]

private lemma lazyWalkAvoidProb_eq_degInner_div {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hE : 0 < H.edgeFinset.card) (W : Finset V) (t : ℕ) :
    lazyWalkAvoidProb H W t =
      H.degInner (lazyAvoidVec H W 0) (lazyAvoidVec H W t) / (vol H Finset.univ : ℝ) := by
  rw [lazyWalkAvoidProb_def]
  have hsplit :
      (∑ x : Fin (t + 1) → V,
        if (∀ j : Fin (t + 1), x j ∉ W) then lazyWalkPathProb H t x else 0) =
        ∑ p : V × (Fin t → V),
          if (∀ j : Fin (t + 1), pathCons p.1 p.2 j ∉ W) then
            lazyWalkPathProb H t (pathCons p.1 p.2)
          else 0 :=
    (Fintype.sum_equiv (finConsEquiv V t) _ _ fun ⟨_, _⟩ ↦ rfl).symm
  rw [hsplit, Fintype.sum_prod_type]
  have hsum_u : ∀ u : V,
      (∑ y : Fin t → V,
        if (∀ j : Fin (t + 1), pathCons u y j ∉ W) then
          lazyWalkPathProb H t (pathCons u y)
        else 0) =
        lazyStationaryProb H u * lazyAvoidVec H W t u := fun u ↦ by
    rw [lazyAvoidVec_eq_sum_avoid H W t u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : ∀ j : Fin (t + 1), pathCons u y j ∉ W
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hy hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hy hn, lazyWalkPathProb_def, pathCons_zero]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hy,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hy, mul_zero]
  have hsum1 :
      (∑ u : V, ∑ y : Fin t → V,
        if (∀ j : Fin (t + 1), pathCons u y j ∉ W) then
          lazyWalkPathProb H t (pathCons u y)
        else 0) =
        ∑ u : V, lazyStationaryProb H u * lazyAvoidVec H W t u :=
    Finset.sum_congr rfl fun u _ ↦ hsum_u u
  rw [hsum1, H.degInner_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  conv_lhs => rw [← lazyAvoidVec_zero_mul H W t u]
  rw [lazyStationaryProb_eq_of_edgeFinset_pos H hE u]
  have hvol : (vol H Finset.univ : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast H.vol_univ
  rw [hvol]
  ring

/-- **Krivelevich–Nenadov Stationary Lazy Random Walk Avoidance Lemma**: on a finite simple graph
`H` with `N = Fintype.card V ≥ 2` and `H.maxDegree ≥ 1`, the probability that a length-`t` (`t ≥ 1`)
stationary lazy random walk avoids `W : Finset V` is at most
`exp (-H.edgeIsoperimetric ^ 3 * W.card * t / (8 * H.maxDegree ^ 3 * N))`. -/
theorem lazyWalkAvoidProb_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 2 ≤ Fintype.card V)
    (hΔ : 1 ≤ H.maxDegree) (W : Finset V) (t : ℕ) (ht : 1 ≤ t) :
    lazyWalkAvoidProb H W t ≤
      Real.exp (-(H.edgeIsoperimetric ^ 3 * (W.card : ℝ) * (t : ℝ)) /
        (8 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rcases eq_or_lt_of_le H.edgeIsoperimetric_nonneg with h0 | hiso_pos
  · rw [← h0]
    simp [lazyWalkAvoidProb_le_one H W (m + 1)]
  · have hdeg : ∀ v : V, 0 < H.degree v := fun v ↦
      Nat.cast_pos.mp (hiso_pos.trans_le (H.edgeIsoperimetric_le_degree hcard v))
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hiso_le_Δ : H.edgeIsoperimetric ≤ (H.maxDegree : ℝ) :=
      (H.edgeIsoperimetric_le_degree hcard v₀).trans
        (Nat.cast_le.mpr (H.degree_le_maxDegree v₀))
    have hΔ_pos : (0 : ℝ) < H.maxDegree := Nat.cast_pos.mpr hΔ
    have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
    have hE : 0 < H.edgeFinset.card := by
      have hs := H.sum_degrees_eq_twice_card_edges
      have hpos : 0 < ∑ v : V, H.degree v :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨v₀, Finset.mem_univ v₀, hdeg v₀⟩
      omega
    set x : ℝ :=
      H.edgeIsoperimetric ^ 3 * (W.card : ℝ) /
        (4 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ))
    have _hx_nn : 0 ≤ x := by positivity
    have hx_le_one : x ≤ 1 := by
      have h1 : H.edgeIsoperimetric ^ 3 ≤ (H.maxDegree : ℝ) ^ 3 :=
        pow_le_pow_left₀ hiso_pos.le hiso_le_Δ 3
      have h2 : (W.card : ℝ) ≤ (Fintype.card V : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_univ W)
      have hnum : H.edgeIsoperimetric ^ 3 * (W.card : ℝ) ≤
          (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (pow_nonneg hΔ_pos.le 3)
      rw [div_le_one (by positivity)]
      nlinarith [mul_pos (pow_pos hΔ_pos 3) hN_pos]
    have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx_le_one
    have hstep_norm : ∀ k : ℕ,
        H.degInner (lazyAvoidVec H W (k + 1)) (lazyAvoidVec H W (k + 1)) ≤
          (1 - x) * H.degInner (lazyAvoidVec H W k) (lazyAvoidVec H W k) := fun k ↦ by
      have hpt : ∀ v : V,
          lazyAvoidVec H W (k + 1) v * lazyAvoidVec H W (k + 1) v * (H.degree v : ℝ) ≤
            lazyWalkOp H (lazyAvoidVec H W k) v * lazyWalkOp H (lazyAvoidVec H W k) v *
              (H.degree v : ℝ) := fun v ↦ by
        by_cases hv : v ∈ W
        · simp only [lazyAvoidVec, hv, ↓reduceIte, zero_mul]
          exact mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
        · simp [lazyAvoidVec, hv]
      have hle1 : H.degInner (lazyAvoidVec H W (k + 1)) (lazyAvoidVec H W (k + 1)) ≤
          H.degInner (lazyWalkOp H (lazyAvoidVec H W k)) (lazyWalkOp H (lazyAvoidVec H W k)) := by
        rw [H.degInner_def, H.degInner_def]
        exact Finset.sum_le_sum fun v _ ↦ hpt v
      have hle2 := degInner_lazyWalkOp_self_le H hdeg (lazyAvoidVec H W k)
      have hle3 := degInner_lazyWalkOp_le_of_vanish H hcard hΔ hiso_pos W
        (fun w hw ↦ lazyAvoidVec_mem_W H W k hw)
      exact (hle1.trans hle2).trans hle3
    have hnorm_pow : ∀ k : ℕ,
        H.degInner (lazyAvoidVec H W k) (lazyAvoidVec H W k) ≤
          (1 - x) ^ k * (vol H Finset.univ : ℝ) := by
      intro k
      induction k with
      | zero =>
          rw [pow_zero, one_mul, H.degInner_def, H.vol_def, Nat.cast_sum]
          refine Finset.sum_le_sum fun v _ ↦ ?_
          by_cases hv : v ∈ W
          · simp [lazyAvoidVec, hv]
          · simp [lazyAvoidVec, hv]
      | succ k ih =>
          calc H.degInner (lazyAvoidVec H W (k + 1)) (lazyAvoidVec H W (k + 1))
              ≤ (1 - x) * H.degInner (lazyAvoidVec H W k) (lazyAvoidVec H W k) := hstep_norm k
            _ ≤ (1 - x) * ((1 - x) ^ k * (vol H Finset.univ : ℝ)) :=
                mul_le_mul_of_nonneg_left ih h1x_nn
            _ = (1 - x) ^ (k + 1) * (vol H Finset.univ : ℝ) := by rw [pow_succ']; ring
    set M₂ : ℝ := (vol H Finset.univ : ℝ)
    have hM2_pos : 0 < M₂ := Nat.cast_pos.mpr (H.vol_pos_of_nonempty hdeg ⟨v₀, Finset.mem_univ v₀⟩)
    have h0_le : H.degInner (lazyAvoidVec H W 0) (lazyAvoidVec H W 0) ≤ M₂ := by
      simpa [M₂] using hnorm_pow 0
    have hsq_avoid : (lazyWalkAvoidProb H W (m + 1)) ^ 2 ≤ (1 - x) ^ (m + 1) := by
      rw [lazyWalkAvoidProb_eq_degInner_div H hE W (m + 1), div_pow,
        div_le_iff₀ (sq_pos_of_pos hM2_pos)]
      have hcs := H.degInner_sq_le (lazyAvoidVec H W 0) (lazyAvoidVec H W (m + 1))
      have hprod : H.degInner (lazyAvoidVec H W 0) (lazyAvoidVec H W 0) *
          H.degInner (lazyAvoidVec H W (m + 1)) (lazyAvoidVec H W (m + 1)) ≤
          M₂ * ((1 - x) ^ (m + 1) * M₂) :=
        mul_le_mul h0_le (hnorm_pow (m + 1)) (H.degInner_self_nonneg _) hM2_pos.le
      nlinarith
    have hexp_pow : (1 - x) ^ (m + 1) ≤ Real.exp (-((m + 1 : ℕ) : ℝ) * x) := by
      have h1 : 1 - x ≤ Real.exp (-x) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
      have h2 : (1 - x) ^ (m + 1) ≤ (Real.exp (-x)) ^ (m + 1) :=
        pow_le_pow_left₀ h1x_nn h1 (m + 1)
      rwa [← Real.exp_nat_mul, mul_neg, ← neg_mul] at h2
    have hexp_sq :
        (Real.exp (-(H.edgeIsoperimetric ^ 3 * (W.card : ℝ) * ((m + 1 : ℕ) : ℝ)) /
          (8 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ)))) ^ 2 =
          Real.exp (-((m + 1 : ℕ) : ℝ) * x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [x]
      push_cast
      ring
    have hsq_le : (lazyWalkAvoidProb H W (m + 1)) ^ 2 ≤
        (Real.exp (-(H.edgeIsoperimetric ^ 3 * (W.card : ℝ) * ((m + 1 : ℕ) : ℝ)) /
          (8 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ)))) ^ 2 :=
      hsq_avoid.trans (hexp_pow.trans_eq hexp_sq.symm)
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le hsq_le

/-- **Partial Connected Hitting Set via Stationary Lazy Random Walks**: for any graph `H` on
`N = Fintype.card V ≥ 2` vertices with `H.maxDegree ≤ d` and `α * d ≤ H.edgeIsoperimetric`
(`d > 0`, `α > 0`), and any family `W : Fin q → Finset V` with `(W i).card ≥ w ≥ 1`, there exists
a nonempty connected subset `T ⊆ V` of size `T.card ≤ t + 1` meeting at least
`q * (1 - exp (-α ^ 3 * w * t / (8 * N)))` of the sets `W i`. -/
theorem exists_connected_meet_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 2 ≤ Fintype.card V)
    {d : ℝ} (hd : 0 < d) (hΔ : (H.maxDegree : ℝ) ≤ d)
    {α : ℝ} (hα : 0 < α) (hiso : α * d ≤ H.edgeIsoperimetric)
    {q : ℕ} (W : Fin q → Finset V) {w : ℝ} (hw : 1 ≤ w) (hW : ∀ i, w ≤ ((W i).card : ℝ))
    (t : ℕ) :
    ∃ T : Finset V, T.Nonempty ∧ (H.induce (T : Set V)).Connected ∧ T.card ≤ t + 1 ∧
      (q : ℝ) * (1 - Real.exp (-(α ^ 3 * w * (t : ℝ)) / (8 * (Fintype.card V : ℝ)))) ≤
        (((Finset.univ : Finset (Fin q)).filter fun i ↦ ¬ Disjoint T (W i)).card : ℝ) := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨{v₀}, Finset.singleton_nonempty v₀, ?_, by simp, ?_⟩
    · have : Nonempty ↑(({v₀} : Finset V) : Set V) := ⟨⟨v₀, by simp⟩⟩
      exact ⟨fun a b ↦ by
        obtain rfl : a = b := Subtype.ext (by
          have ha := Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)
          have hb := Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)
          exact ha.trans hb.symm)
        exact Reachable.refl a⟩
    · simp
  · have hiso_pos : 0 < H.edgeIsoperimetric := lt_of_lt_of_le (mul_pos hα hd) hiso
    have hΔ_pos : 1 ≤ H.maxDegree := by
      have h1 : (0 : ℝ) < H.maxDegree :=
        hiso_pos.trans_le ((H.edgeIsoperimetric_le_degree hcard v₀).trans
          (Nat.cast_le.mpr (H.degree_le_maxDegree v₀)))
      exact Nat.cast_pos.mp h1
    have hΔ_real_pos : (0 : ℝ) < H.maxDegree := Nat.cast_pos.mpr hΔ_pos
    have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
    have hα_le : α ≤ H.edgeIsoperimetric / (H.maxDegree : ℝ) := by
      rw [le_div_iff₀ hΔ_real_pos]
      exact (mul_le_mul_of_nonneg_left hΔ hα.le).trans hiso
    set p : ℝ := Real.exp (-(α ^ 3 * w * (t : ℝ)) / (8 * (Fintype.card V : ℝ)))
    have hi_bound : ∀ i : Fin q, lazyWalkAvoidProb H (W i) t ≤ p := by
      intro i
      refine (lazyWalkAvoidProb_le H hcard hΔ_pos (W i) t ht).trans (Real.exp_le_exp.mpr ?_)
      have hα3 : α ^ 3 ≤ (H.edgeIsoperimetric / (H.maxDegree : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hα.le hα_le 3
      have hnum : α ^ 3 * w * (t : ℝ) ≤
          (H.edgeIsoperimetric / (H.maxDegree : ℝ)) ^ 3 * ((W i).card : ℝ) * (t : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hα3 (hW i) (by positivity) (by positivity)) (Nat.cast_nonneg t)
      have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 8 * Fintype.card V)
      have hrew :
          (H.edgeIsoperimetric / (H.maxDegree : ℝ)) ^ 3 * ((W i).card : ℝ) * (t : ℝ) /
              (8 * (Fintype.card V : ℝ)) =
            H.edgeIsoperimetric ^ 3 * ((W i).card : ℝ) * (t : ℝ) /
              (8 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ)) := by
        field_simp [hΔ_real_pos.ne', hN_pos.ne']
      rw [neg_div, neg_div, ← hrew]
      exact neg_le_neg hdiv
    let avoid : Fin q → (Fin (t + 1) → V) → ℝ := fun i x ↦
      if (∀ j : Fin (t + 1), x j ∉ W i) then 1 else 0
    have havoid_sum : ∀ i : Fin q,
        lazyWalkAvoidProb H (W i) t =
          ∑ x : Fin (t + 1) → V, lazyWalkPathProb H t x * avoid i x := fun i ↦ by
      rw [lazyWalkAvoidProb_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [avoid]
      split_ifs <;> simp
    have htotal :
        (∑ x : Fin (t + 1) → V, lazyWalkPathProb H t x * (∑ i : Fin q, avoid i x)) ≤
          (q : ℝ) * p := by
      have hswap :
          (∑ x : Fin (t + 1) → V, lazyWalkPathProb H t x * (∑ i : Fin q, avoid i x)) =
            ∑ i : Fin q, lazyWalkAvoidProb H (W i) t := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (havoid_sum i).symm
      rw [hswap]
      exact (Finset.sum_le_sum fun i _ ↦ hi_bound i).trans_eq (by simp)
    have hex : ∃ x : Fin (t + 1) → V,
        0 < lazyWalkPathProb H t x ∧ (∑ i : Fin q, avoid i x) ≤ (q : ℝ) * p := by
      by_contra hnot
      push Not at hnot
      have hpath_sum := sum_lazyWalkPathProb_eq_one_of_maxDegree_pos H hΔ_pos t
      obtain ⟨x₀, _, hx₀⟩ := Finset.sum_pos_iff_of_nonneg
        (fun x _ ↦ lazyWalkPathProb_nonneg H t x) |>.mp (by rw [hpath_sum]; exact zero_lt_one)
      have hlt_sum :
          (∑ x : Fin (t + 1) → V, lazyWalkPathProb H t x * ((q : ℝ) * p)) <
            ∑ x : Fin (t + 1) → V, lazyWalkPathProb H t x * (∑ i : Fin q, avoid i x) := by
        refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
        · rcases eq_or_lt_of_le (lazyWalkPathProb_nonneg H t x) with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hnot x hpos).le hpos.le
        · exact mul_lt_mul_of_pos_left (hnot x₀ hx₀) hx₀
      rw [← Finset.sum_mul, hpath_sum, one_mul] at hlt_sum
      linarith
    obtain ⟨x, hx_pos, hx_avoid⟩ := hex
    let T : Finset V := Finset.univ.image x
    refine ⟨T, ⟨x 0, Finset.mem_image_of_mem x (Finset.mem_univ 0)⟩,
      connected_image_of_lazyWalkPathProb_pos H hx_pos, ?_, ?_⟩
    · exact Finset.card_image_le.trans_eq (Finset.card_fin (t + 1))
    · have hpart :
          (((Finset.univ : Finset (Fin q)).filter fun i ↦ ¬ Disjoint T (W i)).card : ℝ) +
            (∑ i : Fin q, avoid i x) = (q : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
        have hpt : ∀ i : Fin q,
            (if ¬ Disjoint T (W i) then (1 : ℝ) else 0) + avoid i x = 1 := fun i ↦ by
          have hiff : ¬ Disjoint T (W i) ↔ ¬ (∀ j : Fin (t + 1), x j ∉ W i) := by
            rw [Finset.not_disjoint_iff]
            simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_forall, not_not]
            exact ⟨fun ⟨_, ⟨j, hj⟩, hv⟩ ↦ ⟨j, hj ▸ hv⟩, fun ⟨j, hj⟩ ↦ ⟨x j, ⟨j, rfl⟩, hj⟩⟩
          dsimp only [avoid]
          by_cases h1 : Disjoint T (W i)
          · have h2 : ∀ j : Fin (t + 1), x j ∉ W i := by
              by_contra hnot
              exact absurd h1 (hiff.mpr hnot)
            have ha : (if ¬ Disjoint T (W i) then (1 : ℝ) else 0) = 0 :=
              ite_eq_right_iff.mpr fun hn ↦ absurd h1 hn
            have hb : (if (∀ j : Fin (t + 1), x j ∉ W i) then (1 : ℝ) else 0) = 1 :=
              ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn
            rw [ha, hb, zero_add]
          · have h2 : ¬ (∀ j : Fin (t + 1), x j ∉ W i) := hiff.mp h1
            have ha : (if ¬ Disjoint T (W i) then (1 : ℝ) else 0) = 1 :=
              ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn
            have hb : (if (∀ j : Fin (t + 1), x j ∉ W i) then (1 : ℝ) else 0) = 0 :=
              ite_eq_right_iff.mpr fun hn ↦ absurd hn h2
            rw [ha, hb, add_zero]
        simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one]
      linarith

/-- Natural-number target-size specialization of
`PaperLib.SimpleGraph.exists_connected_meet_card_le` for `w : ℕ` (`1 ≤ w`). -/
theorem exists_connected_meet_card_le_nat {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 2 ≤ Fintype.card V)
    {d : ℝ} (hd : 0 < d) (hΔ : (H.maxDegree : ℝ) ≤ d)
    {α : ℝ} (hα : 0 < α) (hiso : α * d ≤ H.edgeIsoperimetric)
    {q : ℕ} (W : Fin q → Finset V) {w : ℕ} (hw : 1 ≤ w) (hW : ∀ i, w ≤ (W i).card)
    (t : ℕ) :
    ∃ T : Finset V, T.Nonempty ∧ (H.induce (T : Set V)).Connected ∧ T.card ≤ t + 1 ∧
      (q : ℝ) * (1 - Real.exp (-(α ^ 3 * (w : ℝ) * (t : ℝ)) / (8 * (Fintype.card V : ℝ)))) ≤
        (((Finset.univ : Finset (Fin q)).filter fun i ↦ ¬ Disjoint T (W i)).card : ℝ) :=
  exists_connected_meet_card_le H hcard hd hΔ hα hiso W (w := (w : ℝ)) (Nat.one_le_cast.mpr hw)
    (fun i ↦ Nat.cast_le.mpr (hW i)) t

/-- Full natural-number parameter specialization of
`PaperLib.SimpleGraph.exists_connected_meet_card_le` for `d : ℕ` (`1 ≤ d`) and `w : ℕ`
(`1 ≤ w`). -/
theorem exists_connected_meet_card_le_of_nat {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 2 ≤ Fintype.card V)
    {d : ℕ} (hd : 1 ≤ d) (hΔ : H.maxDegree ≤ d)
    {α : ℝ} (hα : 0 < α) (hiso : α * (d : ℝ) ≤ H.edgeIsoperimetric)
    {q : ℕ} (W : Fin q → Finset V) {w : ℕ} (hw : 1 ≤ w) (hW : ∀ i, w ≤ (W i).card)
    (t : ℕ) :
    ∃ T : Finset V, T.Nonempty ∧ (H.induce (T : Set V)).Connected ∧ T.card ≤ t + 1 ∧
      (q : ℝ) * (1 - Real.exp (-(α ^ 3 * (w : ℝ) * (t : ℝ)) / (8 * (Fintype.card V : ℝ)))) ≤
        (((Finset.univ : Finset (Fin q)).filter fun i ↦ ¬ Disjoint T (W i)).card : ℝ) :=
  exists_connected_meet_card_le_nat H hcard (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr hΔ) hα hiso W
    hw hW t

end AvoidanceAndHitting

end PaperLib.SimpleGraph
