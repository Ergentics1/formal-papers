module

public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Hypergraph Containers via the Weighted BMS Scythe Algorithm (under standard Lean axioms)

This module proves the Balogh–Morris–Samotij hypergraph container theorem in Lean with standard
axioms (without
relying on `hypergraph_container` or any megatheorem axiom) by inducting on uniformity `r` over
weighted `r`-uniform hypergraphs via the greedy max-degree scythe algorithm, followed by finite
edge-shrinking iteration and disjoint-increment fingerprint encoding.

## Main declarations

- `TauCeti.UniformHypergraph.exists_disjoint_container_tuple`: proved under standard Lean axioms,
  disjoint-increment
  container-tuple theorem for `(K, τ)`-codegree bounded `r`-uniform hypergraphs (`2 ≤ r`), ready for
  sparse random transference and the probabilistic KŁR theorem.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Section 1: Weighted `r`-Uniform Hypergraphs -/

section WeightedHypergraph

variable {V : Type*}

private def wEdges [Fintype V] (r : ℕ) (w : Finset V → ℕ) : ℕ :=
  ∑ e ∈ (univ : Finset V).powersetCard r, w e

private def wCodeg [Fintype V] [DecidableEq V] (r : ℕ) (w : Finset V → ℕ) (L : Finset V) : ℕ :=
  ∑ e ∈ ((univ : Finset V).powersetCard r).filter (L ⊆ ·), w e

private def wDeg [Fintype V] [DecidableEq V] (r : ℕ) (w : Finset V → ℕ) (v : V) : ℕ :=
  wCodeg r w {v}

private def wIndep [Fintype V] (r : ℕ) (w : Finset V → ℕ) (I : Finset V) : Prop :=
  ∀ e ∈ (univ : Finset V).powersetCard r, e ⊆ I → w e = 0

private def wInduce [DecidableEq V] (w : Finset V → ℕ) (W : Finset V) : Finset V → ℕ :=
  fun e ↦ if e ⊆ W then w e else 0

private def wCodegBounded [Fintype V] [DecidableEq V] (r : ℕ) (w : Finset V → ℕ)
    (K τ : ℝ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ L : Finset V, #L = ℓ →
    (wCodeg r w L : ℝ) * (Fintype.card V : ℝ) ≤ K * τ ^ (ℓ - 1) * (wEdges r w : ℝ)

private lemma wEdges_mono [Fintype V] {r : ℕ} {w₁ w₂ : Finset V → ℕ} (h : ∀ e, w₁ e ≤ w₂ e) :
    wEdges r w₁ ≤ wEdges r w₂ :=
  sum_le_sum fun e _ ↦ h e

private lemma wCodeg_mono [Fintype V] [DecidableEq V] {r : ℕ} {w₁ w₂ : Finset V → ℕ}
    (h : ∀ e, w₁ e ≤ w₂ e) (L : Finset V) : wCodeg r w₁ L ≤ wCodeg r w₂ L :=
  sum_le_sum fun e _ ↦ h e

private lemma wDeg_mono [Fintype V] [DecidableEq V] {r : ℕ} {w₁ w₂ : Finset V → ℕ}
    (h : ∀ e, w₁ e ≤ w₂ e) (v : V) : wDeg r w₁ v ≤ wDeg r w₂ v :=
  wCodeg_mono h {v}

private lemma wEdges_zero [Fintype V] (r : ℕ) : wEdges (V := V) r (fun _ ↦ 0) = 0 := by
  simp [wEdges]

private lemma wCodeg_zero [Fintype V] [DecidableEq V] (r : ℕ) (L : Finset V) :
    wCodeg (V := V) r (fun _ ↦ 0) L = 0 := by
  simp [wCodeg]

private lemma sum_wCodeg_powersetCard [Fintype V] [DecidableEq V] (r ℓ : ℕ)
    (w : Finset V → ℕ) :
    ∑ L ∈ (univ : Finset V).powersetCard ℓ, wCodeg r w L = r.choose ℓ * wEdges r w := by
  simp_rw [wCodeg, sum_filter]
  rw [sum_comm]
  calc ∑ e ∈ (univ : Finset V).powersetCard r,
        ∑ L ∈ (univ : Finset V).powersetCard ℓ, (if L ⊆ e then w e else 0)
      = ∑ e ∈ (univ : Finset V).powersetCard r, r.choose ℓ * w e := by
        refine sum_congr rfl fun e he ↦ ?_
        rw [← sum_filter, sum_const, smul_eq_mul]
        have hfilt : ((univ : Finset V).powersetCard ℓ).filter (· ⊆ e) = e.powersetCard ℓ := by
          ext L; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; exact and_comm
        rw [hfilt, card_powersetCard, (mem_powersetCard.mp he).2]
    _ = r.choose ℓ * wEdges r w := by rw [← mul_sum, wEdges]

private lemma sum_wDeg_eq_mul_wEdges [Fintype V] [DecidableEq V] (r : ℕ) (w : Finset V → ℕ) :
    ∑ v : V, wDeg r w v = r * wEdges r w := by
  have h1 := sum_wCodeg_powersetCard r 1 w
  rw [Nat.choose_one_right] at h1
  rw [← h1]
  refine sum_bij (fun v _ ↦ ({v} : Finset V))
    (fun v _ ↦ mem_powersetCard.mpr ⟨subset_univ _, card_singleton v⟩)
    (fun _ _ _ _ h ↦ singleton_injective h)
    (fun L hL ↦ let ⟨v, hv⟩ := card_eq_one.mp (mem_powersetCard.mp hL).2
      ⟨v, mem_univ v, hv.symm⟩)
    (fun _ _ ↦ rfl)

private lemma card_pos_of_wEdges_pos [Fintype V] {r : ℕ} {w : Finset V → ℕ}
    (hr : 1 ≤ r) (hw : 0 < wEdges r w) : 0 < Fintype.card V := by
  obtain ⟨e, he, _⟩ := exists_ne_zero_of_sum_ne_zero (by omega : wEdges r w ≠ 0)
  have hcard : #e = r := (mem_powersetCard.mp he).2
  obtain ⟨v, _⟩ := card_pos.mp (by omega : 0 < #e)
  exact Fintype.card_pos_iff.mpr ⟨v⟩

private lemma wEdges_induce_le [Fintype V] [DecidableEq V] (r : ℕ) (w : Finset V → ℕ)
    (W : Finset V) : wEdges r (wInduce w W) ≤ wEdges r w :=
  wEdges_mono fun e ↦ by dsimp only [wInduce]; split_ifs <;> omega

private lemma wEdges_le_induce_add_sum_wDeg [Fintype V] [DecidableEq V] (r : ℕ)
    (w : Finset V → ℕ) (W : Finset V) :
    wEdges r w ≤ wEdges r (wInduce w W) + ∑ v ∈ (univ : Finset V) \ W, wDeg r w v := by
  have hsum : ∑ v ∈ (univ : Finset V) \ W, wDeg r w v =
      ∑ e ∈ (univ : Finset V).powersetCard r,
        ∑ v ∈ (univ : Finset V) \ W, if ({v} : Finset V) ⊆ e then w e else 0 := by
    simp_rw [wDeg, wCodeg, sum_filter]; rw [sum_comm]
  rw [wEdges, wEdges, hsum, ← sum_add_distrib]
  refine sum_le_sum fun e _ ↦ ?_
  dsimp only [wInduce]
  by_cases heW : e ⊆ W
  · simp [heW]
  · simp only [heW, ↓reduceIte, zero_add]
    obtain ⟨v, hve, hvW⟩ := not_subset.mp heW
    calc w e = (if ({v} : Finset V) ⊆ e then w e else 0) := by
            simp [singleton_subset_iff.mpr hve]
      _ ≤ ∑ u ∈ (univ : Finset V) \ W, if ({u} : Finset V) ⊆ e then w e else 0 :=
            single_le_sum (f := fun u ↦ if ({u} : Finset V) ⊆ e then w e else 0)
              (fun _ _ ↦ Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ v, hvW⟩)

private lemma card_le_of_wEdges_induce_le [Fintype V] [DecidableEq V] {r : ℕ}
    {w : Finset V → ℕ} {W : Finset V} {K τ δ : ℝ}
    (hr : 1 ≤ r) (hK : 0 < K) (hw : 0 < wEdges r w) (hcb : wCodegBounded r w K τ)
    (hind : (wEdges r (wInduce w W) : ℝ) ≤ (1 - δ) * (wEdges r w : ℝ)) :
    (#W : ℝ) ≤ (1 - δ / K) * (Fintype.card V : ℝ) := by
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_wEdges_pos hr hw)
  have hEpos : (0 : ℝ) < (wEdges r w : ℝ) := Nat.cast_pos.mpr hw
  have hdeg : ∀ v : V, (wDeg r w v : ℝ) * (Fintype.card V : ℝ) ≤ K * (wEdges r w : ℝ) := by
    intro v
    have h := hcb 1 le_rfl hr {v} (card_singleton v)
    simpa [wDeg] using h
  have hsum_le : (∑ v ∈ (univ : Finset V) \ W, (wDeg r w v : ℝ)) * (Fintype.card V : ℝ) ≤
      (#((univ : Finset V) \ W) : ℝ) * (K * (wEdges r w : ℝ)) := by
    rw [sum_mul]
    exact (sum_le_sum fun v _ ↦ hdeg v).trans_eq (by rw [sum_const, nsmul_eq_mul])
  have hdiff : δ * (wEdges r w : ℝ) ≤ ∑ v ∈ (univ : Finset V) \ W, (wDeg r w v : ℝ) := by
    have hnat : (wEdges r w : ℝ) ≤
        (wEdges r (wInduce w W) : ℝ) + ∑ v ∈ (univ : Finset V) \ W, (wDeg r w v : ℝ) := by
      exact_mod_cast wEdges_le_induce_add_sum_wDeg r w W
    linarith
  have hmul : δ * (wEdges r w : ℝ) * (Fintype.card V : ℝ) ≤
      (#((univ : Finset V) \ W) : ℝ) * K * (wEdges r w : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hdiff hVpos.le, hsum_le]
  have hsdiff : (δ / K) * (Fintype.card V : ℝ) ≤ (#((univ : Finset V) \ W) : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    exact le_of_mul_le_mul_right (by linarith :
      δ * (Fintype.card V : ℝ) * (wEdges r w : ℝ) ≤
        (#((univ : Finset V) \ W) : ℝ) * K * (wEdges r w : ℝ)) hEpos
  have hcomp : (#((univ : Finset V) \ W) : ℝ) + (#W : ℝ) = (Fintype.card V : ℝ) := by
    simpa [card_univ] using (mod_cast card_sdiff_add_card_eq_card (subset_univ W) :
      (#((univ : Finset V) \ W) : ℝ) + (#W : ℝ) = (#(univ : Finset V) : ℝ))
  linarith

private lemma card_gt_of_wEdges_induce_gt [Fintype V] [DecidableEq V] {r : ℕ}
    {w : Finset V → ℕ} {C : Finset V} {K τ ε : ℝ}
    (hr : 1 ≤ r) (hK : 0 < K) (hw : 0 < wEdges r w) (hcb : wCodegBounded r w K τ)
    (hgt : ε * (wEdges r w : ℝ) < (wEdges r (wInduce w C) : ℝ)) :
    ((r : ℝ) * ε / K) * (Fintype.card V : ℝ) < (#C : ℝ) := by
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_wEdges_pos hr hw)
  have hEpos : (0 : ℝ) < (wEdges r w : ℝ) := Nat.cast_pos.mpr hw
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeg_zero : ∀ v : V, v ∉ C → wDeg r (wInduce w C) v = 0 := fun v hvC ↦ by
    rw [wDeg, wCodeg]
    refine sum_eq_zero fun e he ↦ ?_
    have hve : v ∈ e := singleton_subset_iff.mp (mem_filter.mp he).2
    have hnot : ¬ e ⊆ C := fun hsub ↦ hvC (hsub hve)
    simp [wInduce, hnot]
  have hhand : r * wEdges r (wInduce w C) = ∑ v ∈ C, wDeg r (wInduce w C) v := by
    rw [← sum_wDeg_eq_mul_wEdges]
    symm
    exact sum_subset (subset_univ C) fun v _ hvC ↦ hdeg_zero v hvC
  have hsum_le : ((r : ℝ) * (wEdges r (wInduce w C) : ℝ)) * (Fintype.card V : ℝ) ≤
      (#C : ℝ) * (K * (wEdges r w : ℝ)) := by
    have hhandR : (r : ℝ) * (wEdges r (wInduce w C) : ℝ) =
        ∑ v ∈ C, (wDeg r (wInduce w C) v : ℝ) := by exact_mod_cast hhand
    rw [hhandR, sum_mul]
    refine (sum_le_sum fun v _ ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
    have hle : (wDeg r (wInduce w C) v : ℝ) ≤ (wDeg r w v : ℝ) := by
      exact_mod_cast wDeg_mono (fun e ↦ by dsimp only [wInduce]; split_ifs <;> omega) v
    have h1 := hcb 1 le_rfl hr {v} (card_singleton v)
    simp only [Nat.sub_self, pow_zero, mul_one] at h1
    change (wDeg r w v : ℝ) * (Fintype.card V : ℝ) ≤ K * (wEdges r w : ℝ) at h1
    exact (mul_le_mul_of_nonneg_right hle hVpos.le).trans h1
  have hlt : ((r : ℝ) * ε * (Fintype.card V : ℝ)) * (wEdges r w : ℝ) <
      (#C : ℝ) * K * (wEdges r w : ℝ) := by
    have h1 : (r : ℝ) * (ε * (wEdges r w : ℝ)) * (Fintype.card V : ℝ) <
        ((r : ℝ) * (wEdges r (wInduce w C) : ℝ)) * (Fintype.card V : ℝ) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgt hrpos) hVpos
    linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hK]
  exact lt_of_mul_lt_mul_right (by linarith) hEpos.le

private lemma wEdges_add_link [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (a h : Finset V → ℕ) (v : V) :
    wEdges (r - 1) (fun f ↦ a f + if v ∉ f then h (insert v f) else 0) =
      wEdges (r - 1) a + wDeg r h v := by
  rw [wEdges, sum_add_distrib, ← wEdges]; congr 1
  rw [wDeg, wCodeg, ← sum_filter]
  refine sum_bij (fun f _ ↦ insert v f) ?_ ?_ ?_ ?_
  · intro f hf
    rcases mem_filter.mp hf with ⟨hfP, hvf⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_insert_of_notMem hvf, (mem_powersetCard.mp hfP).2]; omega⟩,
      singleton_subset_iff.mpr (mem_insert_self v f)⟩
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hv₁ := (mem_filter.mp hf₁).2; have hv₂ := (mem_filter.mp hf₂).2
    rw [← erase_insert hv₁, ← erase_insert hv₂, hEq]
  · intro e he
    rcases mem_filter.mp he with ⟨heP, hve⟩
    have hvm : v ∈ e := singleton_subset_iff.mp hve
    refine ⟨e.erase v, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_erase_of_mem hvm, (mem_powersetCard.mp heP).2]⟩, notMem_erase v e⟩,
      insert_erase hvm⟩
  · intro _ _; rfl

private lemma wCodeg_add_link_of_mem [Fintype V] [DecidableEq V] {r : ℕ}
    (a h : Finset V → ℕ) {v : V} {L : Finset V} (hvL : v ∈ L) :
    wCodeg (r - 1) (fun f ↦ a f + if v ∉ f then h (insert v f) else 0) L =
      wCodeg (r - 1) a L := by
  rw [wCodeg, wCodeg]
  refine sum_congr rfl fun f hf ↦ ?_
  have hvf : v ∈ f := (mem_filter.mp hf).2 hvL
  simp [hvf]

private lemma wCodeg_add_link_of_notMem [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (a h : Finset V → ℕ) {v : V} {L : Finset V} (hvL : v ∉ L) :
    wCodeg (r - 1) (fun f ↦ a f + if v ∉ f then h (insert v f) else 0) L =
      wCodeg (r - 1) a L + wCodeg r h (insert v L) := by
  rw [wCodeg, sum_add_distrib, ← wCodeg]; congr 1
  rw [wCodeg, ← sum_filter]
  refine sum_bij (fun f _ ↦ insert v f) ?_ ?_ ?_ ?_
  · intro f hf
    rcases mem_filter.mp hf with ⟨hf1, hvf⟩
    rcases mem_filter.mp hf1 with ⟨hfP, hLf⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_insert_of_notMem hvf, (mem_powersetCard.mp hfP).2]; omega⟩,
      insert_subset_insert v hLf⟩
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hv₁ := (mem_filter.mp hf₁).2; have hv₂ := (mem_filter.mp hf₂).2
    rw [← erase_insert hv₁, ← erase_insert hv₂, hEq]
  · intro e he
    rcases mem_filter.mp he with ⟨heP, hvLe⟩
    have hvm : v ∈ e := hvLe (mem_insert_self v L)
    refine ⟨e.erase v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_erase_of_mem hvm, (mem_powersetCard.mp heP).2]⟩,
      subset_erase.mpr ⟨(subset_insert v L).trans hvLe, hvL⟩⟩, notMem_erase v e⟩,
      insert_erase hvm⟩
  · intro _ _; rfl

end WeightedHypergraph

/-! ### Section 2: The Greedy Max-Degree Scythe Algorithm -/

section ScytheAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

private structure ScytheState (V : Type*) where
  h : Finset V → ℕ
  a : Finset V → ℕ
  T : Finset V
  D : Finset V

private lemma exists_max_wDeg (r : ℕ) (h : Finset V → ℕ) [Nonempty V] :
    ∃ v : V, ∀ u : V, wDeg r h u ≤ wDeg r h v := by
  obtain ⟨v, _, hv⟩ := exists_max_image (univ : Finset V) (wDeg r h) univ_nonempty
  exact ⟨v, fun u ↦ hv u (mem_univ u)⟩

private noncomputable def maxDegVertex (r : ℕ) (h : Finset V → ℕ) (hne : Nonempty V) : V :=
  (exists_max_wDeg r h).choose

private lemma maxDegVertex_spec (r : ℕ) (h : Finset V → ℕ) (hne : Nonempty V) (u : V) :
    wDeg r h u ≤ wDeg r h (maxDegVertex r h hne) :=
  (exists_max_wDeg r h).choose_spec u

private lemma mul_wDeg_maxDegVertex_ge {r : ℕ} (h : Finset V → ℕ) (hne : Nonempty V) :
    r * wEdges r h ≤ Fintype.card V * wDeg r h (maxDegVertex r h hne) := by
  rw [← sum_wDeg_eq_mul_wEdges]
  calc ∑ u : V, wDeg r h u
      ≤ ∑ _u : V, wDeg r h (maxDegVertex r h hne) :=
        sum_le_sum fun u _ ↦ maxDegVertex_spec r h hne u
    _ = Fintype.card V * wDeg r h (maxDegVertex r h hne) := by
        rw [sum_const, card_univ, smul_eq_mul]

private noncomputable def scytheStep (r : ℕ) (w : Finset V → ℕ) (θ : ℕ → ℝ) (Q : Finset V)
    (st : ScytheState V) : ScytheState V := by
  classical
  exact if hgo : wEdges r w < 2 * wEdges r st.h ∧ 1 ≤ r then
    have hne : Nonempty V := Fintype.card_pos_iff.mp
      (card_pos_of_wEdges_pos hgo.2 (by omega : 0 < wEdges r st.h))
    let v := maxDegVertex r st.h hne
    if v ∈ Q then
      let a' : Finset V → ℕ := fun f ↦ st.a f + if v ∉ f then st.h (insert v f) else 0
      let h' : Finset V → ℕ := fun e ↦
        if v ∈ e ∨ ∃ L ∈ e.powerset, 1 ≤ #L ∧ #L ≤ r - 1 ∧ θ #L ≤ (wCodeg (r - 1) a' L : ℝ)
        then 0 else st.h e
      ⟨h', a', insert v st.T, st.D⟩
    else
      ⟨fun e ↦ if v ∈ e then 0 else st.h e, st.a, st.T, insert v st.D⟩
  else st

private noncomputable def scytheRun (r : ℕ) (w : Finset V → ℕ) (θ : ℕ → ℝ) (Q : Finset V)
    (t : ℕ) : ScytheState V :=
  (scytheStep r w θ Q)^[t] ⟨w, fun _ ↦ 0, ∅, ∅⟩

private lemma scytheRun_zero (r : ℕ) (w : Finset V → ℕ) (θ : ℕ → ℝ) (Q : Finset V) :
    scytheRun r w θ Q 0 = ⟨w, fun _ ↦ 0, ∅, ∅⟩ := rfl

private lemma scytheRun_succ (r : ℕ) (w : Finset V → ℕ) (θ : ℕ → ℝ) (Q : Finset V) (t : ℕ) :
    scytheRun r w θ Q (t + 1) = scytheStep r w θ Q (scytheRun r w θ Q t) :=
  Function.iterate_succ_apply' _ t _

private lemma scytheStep_mono_T (r : ℕ) (w : Finset V → ℕ) (θ : ℕ → ℝ) (Q : Finset V)
    (st : ScytheState V) : st.T ⊆ (scytheStep r w θ Q st).T := by
  classical
  dsimp only [scytheStep]
  split_ifs
  · exact subset_insert _ _
  · exact Subset.rfl
  · exact Subset.rfl

private lemma scytheRun_mono_T (r : ℕ) (w : Finset V → ℕ) (θ : ℕ → ℝ) (Q : Finset V) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → (scytheRun r w θ Q t₁).T ⊆ (scytheRun r w θ Q t₂).T := by
  intro t₁ t₂ hle
  induction t₂ with
  | zero => rw [Nat.le_zero.mp hle]
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact Subset.rfl
    · rw [scytheRun_succ]
      exact (ih (Nat.lt_succ_iff.mp hlt)).trans (scytheStep_mono_T _ _ _ _ _)

private lemma scytheRun_T_subset (r : ℕ) (w : Finset V → ℕ) (θ : ℕ → ℝ) (Q : Finset V) :
    ∀ t : ℕ, (scytheRun r w θ Q t).T ⊆ Q := by
  intro t
  induction t with
  | zero => simp [scytheRun_zero]
  | succ t ih =>
    classical
    rw [scytheRun_succ]; dsimp only [scytheStep]
    split_ifs with hgo hvQ
    · exact insert_subset hvQ ih
    · exact ih
    · exact ih

private lemma scytheRun_reconstruct (r : ℕ) (w : Finset V → ℕ) (θ : ℕ → ℝ) (I : Finset V)
    (N : ℕ) :
    ∀ t ≤ N, scytheRun r w θ (scytheRun r w θ I N).T t = scytheRun r w θ I t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    classical
    rw [scytheRun_succ, scytheRun_succ, ih (Nat.le_of_succ_le ht)]
    set st := scytheRun r w θ I t
    dsimp only [scytheStep]
    split_ifs with hgo hvT hvI hvI
    · rfl
    · exact absurd (scytheRun_T_subset r w θ I N hvT) hvI
    · exfalso
      apply hvT
      have hne : Nonempty V := Fintype.card_pos_iff.mp
        (card_pos_of_wEdges_pos hgo.2 (by omega : 0 < wEdges r st.h))
      have hmem : maxDegVertex r st.h hne ∈ (scytheRun r w θ I (t + 1)).T := by
        rw [scytheRun_succ]; dsimp only [scytheStep]
        split_ifs
        · exact mem_insert_self _ _
        · contradiction
      exact scytheRun_mono_T r w θ I ht hmem
    · rfl
    · rfl

private structure ScytheInv (r : ℕ) (w : Finset V → ℕ) (K τ : ℝ) (I : Finset V)
    (st : ScytheState V) : Prop where
  h_le : ∀ e, st.h e ≤ w e
  T_sub : st.T ⊆ I
  D_disj : Disjoint st.D I
  deg_zero : ∀ u ∈ st.T ∪ st.D, wDeg r st.h u = 0
  indep_a : wIndep (r - 1) st.a I
  codeg_a : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r - 1 → ∀ L : Finset V, #L = ℓ →
    (wCodeg (r - 1) st.a L : ℝ) * (Fintype.card V : ℝ) ≤
      2 * K * τ ^ ℓ * (wEdges r w : ℝ)
  sat_zero : ∀ L : Finset V, 1 ≤ #L → #L ≤ r - 1 →
    K * τ ^ #L * (wEdges r w : ℝ) / (Fintype.card V : ℝ) ≤ (wCodeg (r - 1) st.a L : ℝ) →
    ∀ e ∈ (univ : Finset V).powersetCard r, L ⊆ e → st.h e = 0
  T_card_bound : (#st.T : ℝ) * ((r : ℝ) / 2 * (wEdges r w : ℝ)) ≤
    (Fintype.card V : ℝ) * (wEdges (r - 1) st.a : ℝ)
  deleted_cov : ∀ e ∈ (univ : Finset V).powersetCard r, st.h e < w e →
    (∃ v ∈ st.D, v ∈ e) ∨ (∃ v ∈ st.T, v ∈ e) ∨
      ∃ L ∈ e.powerset, 1 ≤ #L ∧ #L ≤ r - 1 ∧
        K * τ ^ #L * (wEdges r w : ℝ) / (Fintype.card V : ℝ) ≤ (wCodeg (r - 1) st.a L : ℝ)

private lemma scytheRun_inv {r : ℕ} (hr : 2 ≤ r) {w : Finset V → ℕ} {K τ : ℝ}
    (hK : 0 < K) (hτ0 : 0 < τ) (hw : 0 < wEdges r w) (hcb : wCodegBounded r w K τ)
    {I : Finset V} (hI : wIndep r w I) :
    ∀ t : ℕ,
      ScytheInv r w K τ I
        (scytheRun r w (fun ℓ ↦ K * τ ^ ℓ * (wEdges r w : ℝ) / (Fintype.card V : ℝ)) I t) := by
  let θ : ℕ → ℝ := fun ℓ ↦ K * τ ^ ℓ * (wEdges r w : ℝ) / (Fintype.card V : ℝ)
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_wEdges_pos (by omega) hw)
  have hEpos : (0 : ℝ) < (wEdges r w : ℝ) := Nat.cast_pos.mpr hw
  intro t
  induction t with
  | zero =>
    rw [scytheRun_zero]
    refine ⟨fun _ ↦ le_rfl, empty_subset I, disjoint_empty_left I, by simp,
      fun _ _ _ ↦ rfl, fun ℓ _ _ L _ ↦ by rw [wCodeg_zero, Nat.cast_zero, zero_mul]; positivity,
      fun L _ _ hsat _ _ _ ↦ ?_, by simp [wEdges_zero], fun _ _ hlt ↦ (lt_irrefl _ hlt).elim⟩
    rw [wCodeg_zero, Nat.cast_zero] at hsat
    have hθpos : 0 < θ #L := by dsimp only [θ]; positivity
    linarith
  | succ t ih =>
    classical
    rw [scytheRun_succ]
    set st := scytheRun r w θ I t
    dsimp only [scytheStep]
    split_ifs with hgo hvI
    · have hne : Nonempty V := Fintype.card_pos_iff.mp
        (card_pos_of_wEdges_pos (by omega) (by omega : 0 < wEdges r st.h))
      set v := maxDegVertex r st.h hne
      set a' : Finset V → ℕ := fun f ↦ st.a f + if v ∉ f then st.h (insert v f) else 0
      set h' : Finset V → ℕ := fun e ↦
        if v ∈ e ∨ ∃ L ∈ e.powerset, 1 ≤ #L ∧ #L ≤ r - 1 ∧ θ #L ≤ (wCodeg (r - 1) a' L : ℝ)
        then 0 else st.h e
      have ha_mono : ∀ f, st.a f ≤ a' f := fun f ↦ Nat.le_add_right _ _
      have hh'_le_h : ∀ e, h' e ≤ st.h e := fun e ↦ by
        dsimp only [h']; split_ifs <;> [exact Nat.zero_le _; exact le_rfl]
      have hv_deg_pos : 0 < wDeg r st.h v := by
        have hmul := mul_wDeg_maxDegVertex_ge (r := r) st.h hne
        have hpos : 0 < r * wEdges r st.h := mul_pos (by omega) (by omega)
        by_contra! h0; rw [Nat.le_zero.mp h0, mul_zero] at hmul; omega
      have hv_notMem_T : v ∉ st.T := fun hvT ↦ by
        have := ih.deg_zero v (mem_union_left _ hvT); omega
      refine ⟨fun e ↦ (hh'_le_h e).trans (ih.h_le e), insert_subset hvI ih.T_sub, ih.D_disj,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases mem_union.mp hu with huT | huD
        · rcases mem_insert.mp huT with rfl | huT'
          · rw [wDeg, wCodeg]
            exact sum_eq_zero fun e he ↦ by
              dsimp only [h']; split_ifs with hc
              · rfl
              · exact absurd (Or.inl (singleton_subset_iff.mp (mem_filter.mp he).2)) hc
          · exact Nat.eq_zero_of_le_zero ((wDeg_mono hh'_le_h u).trans
              (ih.deg_zero u (mem_union_left _ huT')).le)
        · exact Nat.eq_zero_of_le_zero ((wDeg_mono hh'_le_h u).trans
            (ih.deg_zero u (mem_union_right _ huD)).le)
      · intro f hfP hfI
        dsimp only [a']
        rw [ih.indep_a f hfP hfI, zero_add]
        by_cases hvf : v ∈ f
        · simp [hvf]
        · simp only [hvf, not_false_eq_true, ↓reduceIte]
          have heP : insert v f ∈ (univ : Finset V).powersetCard r :=
            mem_powersetCard.mpr ⟨subset_univ _, by
              rw [card_insert_of_notMem hvf, (mem_powersetCard.mp hfP).2]; omega⟩
          exact Nat.eq_zero_of_le_zero ((ih.h_le _).trans
            (hI _ heP (insert_subset hvI hfI)).le)
      · intro ℓ hℓ1 hℓr L hL
        by_cases hvL : v ∈ L
        · rw [wCodeg_add_link_of_mem st.a st.h hvL]
          exact ih.codeg_a ℓ hℓ1 hℓr L hL
        · rw [wCodeg_add_link_of_notMem hr st.a st.h hvL]
          by_cases hsat : θ ℓ ≤ (wCodeg (r - 1) st.a L : ℝ)
          · have hzero : wCodeg r st.h (insert v L) = 0 := by
              rw [wCodeg]
              refine sum_eq_zero fun e he ↦ ?_
              rcases mem_filter.mp he with ⟨heP, hvLe⟩
              exact ih.sat_zero L (by omega) (by omega) (by rwa [hL]) e heP
                ((subset_insert v L).trans hvLe)
            rw [hzero, add_zero]
            exact ih.codeg_a ℓ hℓ1 hℓr L hL
          · push Not at hsat
            have hlt : (wCodeg (r - 1) st.a L : ℝ) * (Fintype.card V : ℝ) ≤
                K * τ ^ ℓ * (wEdges r w : ℝ) := ((lt_div_iff₀ hVpos).mp hsat).le
            have hstep_le : (wCodeg r st.h (insert v L) : ℝ) * (Fintype.card V : ℝ) ≤
                K * τ ^ ℓ * (wEdges r w : ℝ) := by
              have hmono : (wCodeg r st.h (insert v L) : ℝ) ≤ (wCodeg r w (insert v L) : ℝ) := by
                exact_mod_cast wCodeg_mono ih.h_le (insert v L)
              have hcb' := hcb (ℓ + 1) (by omega) (by omega) (insert v L)
                (by rw [card_insert_of_notMem hvL, hL])
              simpa only [Nat.add_sub_cancel] using
                (mul_le_mul_of_nonneg_right hmono hVpos.le).trans hcb'
            push_cast; linarith
      · intro L hL1 hLr hsat e heP hLe
        dsimp only [h']; split_ifs with hc
        · rfl
        · exact absurd (Or.inr ⟨L, mem_powerset.mpr hLe, hL1, hLr, hsat⟩) hc
      · rw [card_insert_of_notMem hv_notMem_T, Nat.cast_add, Nat.cast_one,
          wEdges_add_link hr st.a st.h v, Nat.cast_add, mul_add]
        have hstep_deg : (r : ℝ) / 2 * (wEdges r w : ℝ) ≤
            (Fintype.card V : ℝ) * (wDeg r st.h v : ℝ) := by
          have h1 : (r : ℝ) * (wEdges r st.h : ℝ) ≤
              (Fintype.card V : ℝ) * (wDeg r st.h v : ℝ) := by
            exact_mod_cast mul_wDeg_maxDegVertex_ge (r := r) st.h hne
          have h2 : (wEdges r w : ℝ) < 2 * (wEdges r st.h : ℝ) := by exact_mod_cast hgo.1
          have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          nlinarith
        linarith [ih.T_card_bound]
      · intro e heP hlt
        by_cases hprev : st.h e < w e
        · rcases ih.deleted_cov e heP hprev with
              ⟨u, huD, hue⟩ | ⟨u, huT, hue⟩ | ⟨L, hLe, hL1, hLr, hsat⟩
          · exact Or.inl ⟨u, huD, hue⟩
          · exact Or.inr (Or.inl ⟨u, mem_insert_of_mem huT, hue⟩)
          · exact Or.inr (Or.inr ⟨L, hLe, hL1, hLr, hsat.trans
              (by exact_mod_cast wCodeg_mono ha_mono L)⟩)
        · have hcond : v ∈ e ∨ ∃ L ∈ e.powerset, 1 ≤ #L ∧ #L ≤ r - 1 ∧
              θ #L ≤ (wCodeg (r - 1) a' L : ℝ) := by
            by_contra hc; simp only [h', hc, ↓reduceIte] at hlt; omega
          rcases hcond with hve | ⟨L, hLe, hL1, hLr, hsat⟩
          · exact Or.inr (Or.inl ⟨v, mem_insert_self v st.T, hve⟩)
          · exact Or.inr (Or.inr ⟨L, hLe, hL1, hLr, hsat⟩)
    · have hne : Nonempty V := Fintype.card_pos_iff.mp
        (card_pos_of_wEdges_pos (by omega) (by omega : 0 < wEdges r st.h))
      set v := maxDegVertex r st.h hne
      set h' : Finset V → ℕ := fun e ↦ if v ∈ e then 0 else st.h e
      have hh'_le_h : ∀ e, h' e ≤ st.h e := fun e ↦ by
        dsimp only [h']; split_ifs <;> [exact Nat.zero_le _; exact le_rfl]
      refine ⟨fun e ↦ (hh'_le_h e).trans (ih.h_le e), ih.T_sub,
        disjoint_insert_left.mpr ⟨hvI, ih.D_disj⟩, ?_, ih.indep_a, ih.codeg_a,
        fun L hL1 hLr hsat e heP hLe ↦ Nat.eq_zero_of_le_zero ((hh'_le_h e).trans
          (ih.sat_zero L hL1 hLr hsat e heP hLe).le), ih.T_card_bound, ?_⟩
      · intro u hu
        rcases mem_union.mp hu with huT | huD
        · exact Nat.eq_zero_of_le_zero ((wDeg_mono hh'_le_h u).trans
            (ih.deg_zero u (mem_union_left _ huT)).le)
        · rcases mem_insert.mp huD with rfl | huD'
          · rw [wDeg, wCodeg]
            exact sum_eq_zero fun e he ↦ by
              dsimp only [h']; split_ifs with hc
              · rfl
              · exact absurd (singleton_subset_iff.mp (mem_filter.mp he).2) hc
          · exact Nat.eq_zero_of_le_zero ((wDeg_mono hh'_le_h u).trans
              (ih.deg_zero u (mem_union_right _ huD')).le)
      · intro e heP hlt
        by_cases hprev : st.h e < w e
        · rcases ih.deleted_cov e heP hprev with ⟨u, huD, hue⟩ | hrest
          · exact Or.inl ⟨u, mem_insert_of_mem huD, hue⟩
          · exact Or.inr hrest
        · have hve : v ∈ e := by
            by_contra hnv; simp only [h', hnv, ↓reduceIte] at hlt; omega
          exact Or.inl ⟨v, mem_insert_self v st.D, hve⟩
    · exact ih

private lemma scytheRun_stops {r : ℕ} (hr : 2 ≤ r) {w : Finset V → ℕ} {K τ : ℝ}
    (hK : 0 < K) (hτ0 : 0 < τ) (hw : 0 < wEdges r w) (hcb : wCodegBounded r w K τ)
    {I : Finset V} (hI : wIndep r w I) :
    let θ : ℕ → ℝ := fun ℓ ↦ K * τ ^ ℓ * (wEdges r w : ℝ) / (Fintype.card V : ℝ)
    2 * wEdges r (scytheRun r w θ I (Fintype.card V)).h ≤ wEdges r w := by
  intro θ
  have hinv := scytheRun_inv hr hK hτ0 hw hcb hI
  have hcard_step : ∀ t : ℕ,
      2 * wEdges r (scytheRun r w θ I t).h ≤ wEdges r w ∨
        t ≤ #((scytheRun r w θ I t).T ∪ (scytheRun r w θ I t).D) := by
    intro t
    induction t with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ t ih =>
      rcases ih with hstop | hcard
      · left
        rw [scytheRun_succ]; dsimp only [scytheStep]
        have hngo : ¬ (wEdges r w < 2 * wEdges r (scytheRun r w θ I t).h ∧ 1 ≤ r) := by omega
        simp only [hngo, ↓reduceDIte]; exact hstop
      · by_cases hstop : 2 * wEdges r (scytheRun r w θ I t).h ≤ wEdges r w
        · left
          rw [scytheRun_succ]; dsimp only [scytheStep]
          have hngo : ¬ (wEdges r w < 2 * wEdges r (scytheRun r w θ I t).h ∧ 1 ≤ r) := by omega
          simp only [hngo, ↓reduceDIte]; exact hstop
        · right
          classical
          have hgo : wEdges r w < 2 * wEdges r (scytheRun r w θ I t).h ∧ 1 ≤ r := by omega
          have hne : Nonempty V := Fintype.card_pos_iff.mp
            (card_pos_of_wEdges_pos (by omega) (by omega : 0 < wEdges r (scytheRun r w θ I t).h))
          set v := maxDegVertex r (scytheRun r w θ I t).h hne
          have hv_pos : 0 < wDeg r (scytheRun r w θ I t).h v := by
            have hmul := mul_wDeg_maxDegVertex_ge (r := r) (scytheRun r w θ I t).h hne
            have : 0 < r * wEdges r (scytheRun r w θ I t).h := mul_pos (by omega) (by omega)
            by_contra! h0; rw [Nat.le_zero.mp h0, mul_zero] at hmul; omega
          have hv_notMem : v ∉ (scytheRun r w θ I t).T ∪ (scytheRun r w θ I t).D := fun hm ↦ by
            have h0 : wDeg r (scytheRun r w θ I t).h v = 0 := (hinv t).deg_zero v hm
            omega
          rw [scytheRun_succ]; dsimp only [scytheStep]
          split_ifs
          · rw [insert_union, card_insert_of_notMem hv_notMem]; omega
          · rw [union_insert, card_insert_of_notMem hv_notMem]; omega
  rcases hcard_step (Fintype.card V) with hstop | hfull
  · exact hstop
  · have huniv : (scytheRun r w θ I (Fintype.card V)).T ∪
        (scytheRun r w θ I (Fintype.card V)).D = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) hfull)
    have hzero : wEdges r (scytheRun r w θ I (Fintype.card V)).h = 0 := by
      have hsum := sum_wDeg_eq_mul_wEdges r (scytheRun r w θ I (Fintype.card V)).h
      have h0 : ∑ u : V, wDeg r (scytheRun r w θ I (Fintype.card V)).h u = 0 :=
        sum_eq_zero fun u _ ↦ (hinv (Fintype.card V)).deg_zero u (huniv ▸ mem_univ u)
      rw [h0] at hsum; nlinarith
    rw [hzero]; omega

private lemma scythe_step_bounds {r : ℕ} (hr : 2 ≤ r) {w : Finset V → ℕ} {K τ : ℝ}
    (hK : 1 ≤ K) (hτ0 : 0 < τ) (hτ_small : τ ≤ 1 / (16 * K ^ 2))
    (hw : 0 < wEdges r w) (hcb : wCodegBounded r w K τ)
    {I : Finset V} (hI : wIndep r w I) :
    let θ : ℕ → ℝ := fun ℓ ↦ K * τ ^ ℓ * (wEdges r w : ℝ) / (Fintype.card V : ℝ)
    let st := scytheRun r w θ I (Fintype.card V)
    let W := (univ : Finset V) \ st.D
    st.T ⊆ I ∧ (#st.T : ℝ) ≤ 2 * K * τ * (Fintype.card V : ℝ) ∧
    I ⊆ W ∧ wIndep (r - 1) st.a I ∧
    ((#W : ℝ) ≤ (1 - 1 / (4 * K)) * (Fintype.card V : ℝ) ∨
      (0 < wEdges (r - 1) st.a ∧ wCodegBounded (r - 1) st.a (K * (2 : ℝ) ^ (r + 3)) τ)) := by
  classical
  intro θ st W
  have hKpos : 0 < K := by linarith
  have hinv := scytheRun_inv hr hKpos hτ0 hw hcb hI (Fintype.card V)
  have hstop := scytheRun_stops hr hKpos hτ0 hw hcb hI
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_wEdges_pos (by omega) hw)
  have hEpos : (0 : ℝ) < (wEdges r w : ℝ) := Nat.cast_pos.mpr hw
  have hIW : I ⊆ W := fun x hxI ↦
    mem_sdiff.mpr ⟨mem_univ x, fun hxD ↦ Finset.disjoint_left.mp hinv.D_disj hxD hxI⟩
  have hea_le : ((r - 1 : ℕ) : ℝ) * (wEdges (r - 1) st.a : ℝ) ≤
      2 * K * τ * (wEdges r w : ℝ) := by
    have hhand : ((r - 1 : ℕ) : ℝ) * (wEdges (r - 1) st.a : ℝ) =
        ∑ u : V, (wDeg (r - 1) st.a u : ℝ) := by
      exact_mod_cast (sum_wDeg_eq_mul_wEdges (r - 1) st.a).symm
    rw [hhand]
    have hmul : (∑ u : V, (wDeg (r - 1) st.a u : ℝ)) * (Fintype.card V : ℝ) ≤
        (2 * K * τ * (wEdges r w : ℝ)) * (Fintype.card V : ℝ) := by
      rw [sum_mul]
      calc ∑ u : V, (wDeg (r - 1) st.a u : ℝ) * (Fintype.card V : ℝ)
          ≤ ∑ _u : V, (2 * K * τ * (wEdges r w : ℝ)) := by
            refine sum_le_sum fun u _ ↦ ?_
            have h1 := hinv.codeg_a 1 le_rfl (by omega) {u} (card_singleton u)
            rw [pow_one] at h1
            exact h1
        _ = (2 * K * τ * (wEdges r w : ℝ)) * (Fintype.card V : ℝ) := by
            rw [sum_const, card_univ, nsmul_eq_mul]; ring
    exact le_of_mul_le_mul_right hmul hVpos
  have hT_card : (#st.T : ℝ) ≤ 2 * K * τ * (Fintype.card V : ℝ) := by
    have hr1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hea_le' : (wEdges (r - 1) st.a : ℝ) ≤ 2 * K * τ * (wEdges r w : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (wEdges (r - 1) st.a)]
    have hT1 : (#st.T : ℝ) * (wEdges r w : ℝ) ≤
        (#st.T : ℝ) * ((r : ℝ) / 2 * (wEdges r w : ℝ)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
    have hT2 : (#st.T : ℝ) * (wEdges r w : ℝ) ≤
        (2 * K * τ * (Fintype.card V : ℝ)) * (wEdges r w : ℝ) := by
      nlinarith [hinv.T_card_bound, mul_le_mul_of_nonneg_left hea_le' hVpos.le]
    exact le_of_mul_le_mul_right hT2 hEpos
  refine ⟨hinv.T_sub, hT_card, hIW, hinv.indep_a, ?_⟩
  by_cases hcase : (wEdges r (wInduce w W) : ℝ) ≤ (3 / 4 : ℝ) * (wEdges r w : ℝ)
  · left
    have hshrink := card_le_of_wEdges_induce_le (W := W) (δ := 1 / 4) (by omega) hKpos hw hcb
      (by linarith)
    simpa only [show (1 / 4 : ℝ) / K = 1 / (4 * K) by ring] using hshrink
  · right
    push Not at hcase
    let sat (ℓ : ℕ) : Finset (Finset V) :=
      ((univ : Finset V).powersetCard ℓ).filter fun L ↦ θ ℓ ≤ (wCodeg (r - 1) st.a L : ℝ)
    have hcov_sum : wEdges r (wInduce w W) ≤
        wEdges r st.h + ∑ v ∈ st.T, wDeg r w v +
          ∑ ℓ ∈ Icc 1 (r - 1), ∑ L ∈ sat ℓ, wCodeg r w L := by
      have hT_sum : ∑ v ∈ st.T, wDeg r w v =
          ∑ e ∈ (univ : Finset V).powersetCard r,
            ∑ v ∈ st.T, if ({v} : Finset V) ⊆ e then w e else 0 := by
        simp_rw [wDeg, wCodeg, sum_filter]; rw [sum_comm]
      have hsat_sum : ∑ ℓ ∈ Icc 1 (r - 1), ∑ L ∈ sat ℓ, wCodeg r w L =
          ∑ e ∈ (univ : Finset V).powersetCard r,
            ∑ ℓ ∈ Icc 1 (r - 1), ∑ L ∈ sat ℓ, if L ⊆ e then w e else 0 := by
        simp_rw [wCodeg, sum_filter]
        rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
      rw [wEdges, wEdges, hT_sum, hsat_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun e heP ↦ ?_
      dsimp only [wInduce]
      by_cases heW : e ⊆ W
      · simp only [heW, ↓reduceIte]
        by_cases hlt : st.h e < w e
        · rcases hinv.deleted_cov e heP hlt with
              ⟨u, huD, hue⟩ | ⟨u, huT, hue⟩ | ⟨L, hLe, hL1, hLr, hsatL⟩
          · exfalso; exact (mem_sdiff.mp (heW hue)).2 huD
          · have h1 : w e ≤ ∑ v ∈ st.T, if ({v} : Finset V) ⊆ e then w e else 0 :=
              (by simp [singleton_subset_iff.mpr hue] :
                  w e = if ({u} : Finset V) ⊆ e then w e else 0).trans_le
                (single_le_sum (f := fun v ↦ if ({v} : Finset V) ⊆ e then w e else 0)
                  (fun _ _ ↦ Nat.zero_le _) huT)
            omega
          · have hLmem : L ∈ sat #L := mem_filter.mpr
              ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, hsatL⟩
            have h1 : w e ≤ ∑ L' ∈ sat #L, if L' ⊆ e then w e else 0 :=
              (by simp [mem_powerset.mp hLe] :
                  w e = if L ⊆ e then w e else 0).trans_le
                (single_le_sum (f := fun L' ↦ if L' ⊆ e then w e else 0)
                  (fun _ _ ↦ Nat.zero_le _) hLmem)
            have h2 : (∑ L' ∈ sat #L, if L' ⊆ e then w e else 0) ≤
                ∑ ℓ ∈ Icc 1 (r - 1), ∑ L' ∈ sat ℓ, if L' ⊆ e then w e else 0 :=
              single_le_sum (f := fun ℓ ↦ ∑ L' ∈ sat ℓ, if L' ⊆ e then w e else 0)
                (fun _ _ ↦ Nat.zero_le _) (mem_Icc.mpr ⟨hL1, hLr⟩)
            omega
        · omega
      · simp only [heW, ↓reduceIte]; exact Nat.zero_le _
    have hterm1 : (wEdges r st.h : ℝ) ≤ (1 / 2 : ℝ) * (wEdges r w : ℝ) := by
      have : (2 : ℝ) * (wEdges r st.h : ℝ) ≤ (wEdges r w : ℝ) := by exact_mod_cast hstop
      linarith
    have hterm2 : (∑ v ∈ st.T, (wDeg r w v : ℝ)) ≤ (1 / 8 : ℝ) * (wEdges r w : ℝ) := by
      have hmul : (∑ v ∈ st.T, (wDeg r w v : ℝ)) * (Fintype.card V : ℝ) ≤
          (#st.T : ℝ) * (K * (wEdges r w : ℝ)) := by
        rw [sum_mul]
        calc ∑ v ∈ st.T, (wDeg r w v : ℝ) * (Fintype.card V : ℝ)
            ≤ ∑ _v ∈ st.T, (K * (wEdges r w : ℝ)) := by
              refine sum_le_sum fun v _ ↦ ?_
              have h1 := hcb 1 le_rfl (by omega) {v} (card_singleton v)
              simp only [Nat.sub_self, pow_zero, mul_one] at h1
              exact h1
          _ = (#st.T : ℝ) * (K * (wEdges r w : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      have h1 : (∑ v ∈ st.T, (wDeg r w v : ℝ)) * (Fintype.card V : ℝ) ≤
          (2 * K ^ 2 * τ * (wEdges r w : ℝ)) * (Fintype.card V : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right hT_card (by positivity : 0 ≤ K * (wEdges r w : ℝ))]
      have h2 : (∑ v ∈ st.T, (wDeg r w v : ℝ)) ≤ 2 * K ^ 2 * τ * (wEdges r w : ℝ) :=
        le_of_mul_le_mul_right h1 hVpos
      have h3 : 2 * K ^ 2 * τ ≤ 1 / 8 := by
        have hK2 : 0 < 16 * K ^ 2 := by positivity
        have := (le_div_iff₀ hK2).mp hτ_small; linarith
      nlinarith
    have hterm3 : ∑ ℓ ∈ Icc 1 (r - 1), ∑ L ∈ sat ℓ, (wCodeg r w L : ℝ) ≤
        ((2 : ℝ) ^ (r - 1) / τ) * (wEdges (r - 1) st.a : ℝ) := by
      have hper : ∀ ℓ ∈ Icc 1 (r - 1),
          ∑ L ∈ sat ℓ, (wCodeg r w L : ℝ) ≤
            (((r - 1).choose ℓ : ℕ) : ℝ) / τ * (wEdges (r - 1) st.a : ℝ) := fun ℓ hℓ ↦ by
        rcases mem_Icc.mp hℓ with ⟨hℓ1, hℓr⟩
        have hsat_card : (#(sat ℓ) : ℝ) * θ ℓ ≤
            (((r - 1).choose ℓ : ℕ) : ℝ) * (wEdges (r - 1) st.a : ℝ) := by
          have h1 : (#(sat ℓ) : ℝ) * θ ℓ ≤ ∑ L ∈ sat ℓ, (wCodeg (r - 1) st.a L : ℝ) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_le_sum fun L hL ↦ (mem_filter.mp hL).2
          have h2 : ∑ L ∈ sat ℓ, (wCodeg (r - 1) st.a L : ℝ) ≤
              ∑ L ∈ (univ : Finset V).powersetCard ℓ, (wCodeg (r - 1) st.a L : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
          have h3 : ∑ L ∈ (univ : Finset V).powersetCard ℓ, (wCodeg (r - 1) st.a L : ℝ) =
              (((r - 1).choose ℓ : ℕ) : ℝ) * (wEdges (r - 1) st.a : ℝ) := by
            exact_mod_cast sum_wCodeg_powersetCard (r - 1) ℓ st.a
          linarith
        have hsum_w : ∑ L ∈ sat ℓ, (wCodeg r w L : ℝ) ≤
            (#(sat ℓ) : ℝ) * (K * τ ^ (ℓ - 1) * (wEdges r w : ℝ) / (Fintype.card V : ℝ)) := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_le_sum fun L hL ↦ ?_
          rw [le_div_iff₀ hVpos]
          exact hcb ℓ hℓ1 (by omega) L (mem_powersetCard.mp (mem_filter.mp hL).1).2
        have hθ_eq : θ ℓ = τ * (K * τ ^ (ℓ - 1) * (wEdges r w : ℝ) / (Fintype.card V : ℝ)) := by
          dsimp only [θ]
          rw [show τ ^ ℓ = τ * τ ^ (ℓ - 1) by rw [← pow_succ', Nat.sub_add_cancel hℓ1]]; ring
        rw [hθ_eq] at hsat_card
        have hmul_τ : τ * (∑ L ∈ sat ℓ, (wCodeg r w L : ℝ)) ≤
            (((r - 1).choose ℓ : ℕ) : ℝ) * (wEdges (r - 1) st.a : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hsum_w hτ0.le]
        rw [div_mul_eq_mul_div, le_div_iff₀ hτ0]; linarith
      calc ∑ ℓ ∈ Icc 1 (r - 1), ∑ L ∈ sat ℓ, (wCodeg r w L : ℝ)
          ≤ ∑ ℓ ∈ Icc 1 (r - 1), (((r - 1).choose ℓ : ℕ) : ℝ) / τ * (wEdges (r - 1) st.a : ℝ) :=
            sum_le_sum hper
        _ = (∑ ℓ ∈ Icc 1 (r - 1), (((r - 1).choose ℓ : ℕ) : ℝ)) / τ *
              (wEdges (r - 1) st.a : ℝ) := by
            simp_rw [div_eq_mul_inv]; rw [← sum_mul, ← sum_mul]
        _ ≤ ((2 : ℝ) ^ (r - 1) / τ) * (wEdges (r - 1) st.a : ℝ) := by
            have hbinom : ∑ ℓ ∈ Icc 1 (r - 1), (r - 1).choose ℓ ≤ 2 ^ (r - 1) := by
              rw [← Nat.sum_range_choose (r - 1)]
              exact sum_le_sum_of_subset fun ℓ hℓ ↦
                mem_range.mpr (by have := (mem_Icc.mp hℓ).2; omega)
            have hbinomR : ∑ ℓ ∈ Icc 1 (r - 1), (((r - 1).choose ℓ : ℕ) : ℝ) ≤
                (2 : ℝ) ^ (r - 1) := by exact_mod_cast hbinom
            gcongr
    have hcovR : (wEdges r (wInduce w W) : ℝ) ≤
        (wEdges r st.h : ℝ) + (∑ v ∈ st.T, (wDeg r w v : ℝ)) +
          ∑ ℓ ∈ Icc 1 (r - 1), ∑ L ∈ sat ℓ, (wCodeg r w L : ℝ) := by
      exact_mod_cast hcov_sum
    have hea_low : τ * (wEdges r w : ℝ) < (2 : ℝ) ^ (r + 2) * (wEdges (r - 1) st.a : ℝ) := by
      have h1 : (1 / 8 : ℝ) * (wEdges r w : ℝ) <
          ((2 : ℝ) ^ (r - 1) / τ) * (wEdges (r - 1) st.a : ℝ) := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hτ0
      have hpow : 8 * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (r + 2) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add,
          show 3 + (r - 1) = r + 2 by omega]
      have hmul : τ * ((2 : ℝ) ^ (r - 1) / τ * (wEdges (r - 1) st.a : ℝ)) =
          (2 : ℝ) ^ (r - 1) * (wEdges (r - 1) st.a : ℝ) := by field_simp [hτ0.ne']
      rw [hmul] at h2
      nlinarith
    have hea_pos : 0 < wEdges (r - 1) st.a := by
      by_contra! h0; rw [Nat.le_zero.mp h0, Nat.cast_zero, mul_zero] at hea_low
      have : 0 < τ * (wEdges r w : ℝ) := mul_pos hτ0 hEpos; linarith
    refine ⟨hea_pos, fun ℓ hℓ1 hℓr L hL ↦ ?_⟩
    have h1 := hinv.codeg_a ℓ hℓ1 hℓr L hL
    have hτ_pow : τ ^ ℓ = τ ^ (ℓ - 1) * τ := by
      rw [← pow_succ, Nat.sub_add_cancel hℓ1]
    have hpow2 : 2 * K * (2 : ℝ) ^ (r + 2) = K * (2 : ℝ) ^ (r + 3) := by
      rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]; ring
    calc (wCodeg (r - 1) st.a L : ℝ) * (Fintype.card V : ℝ)
        ≤ 2 * K * τ ^ (ℓ - 1) * (τ * (wEdges r w : ℝ)) := by rw [hτ_pow] at h1; linarith
      _ ≤ 2 * K * τ ^ (ℓ - 1) * ((2 : ℝ) ^ (r + 2) * (wEdges (r - 1) st.a : ℝ)) :=
          mul_le_mul_of_nonneg_left hea_low.le (by positivity)
      _ = K * (2 : ℝ) ^ (r + 3) * τ ^ (ℓ - 1) * (wEdges (r - 1) st.a : ℝ) := by
          rw [← hpow2]; ring

end ScytheAlgorithm

/-! ### Section 3: Induction on Uniformity and Iterated Disjoint Containers -/

section ContainerInduction

private theorem exists_vertexShrink_container_weighted.{u} (r : ℕ) (hr : 1 ≤ r) :
    ∀ {K : ℝ}, 1 ≤ K →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧ δ < 1 ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (w : Finset V → ℕ) {τ : ℝ},
          0 < τ → τ ≤ 1 → 0 < wEdges r w → wCodegBounded r w K τ →
          ∃ (F : Finset V → Fin (r - 1) → Finset V)
            (G : (Fin (r - 1) → Finset V) → Finset V),
            ∀ I : Finset V, wIndep r w I →
              (∀ j, F I j ⊆ I ∧ (#(F I j) : ℝ) ≤ C * τ * (Fintype.card V : ℝ)) ∧
              I ⊆ G (F I) ∧ (#(G (F I)) : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ) := by
  induction r with
  | zero => omega
  | succ r ih =>
    intro K hK
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · refine ⟨1, 1 / (2 * K), zero_lt_one, by positivity,
        (div_lt_one (by positivity)).mpr (by linarith),
        fun {V} _ _ w {τ} _ _ hw hcb ↦ ?_⟩
      let W : Finset V := (univ : Finset V).filter fun v ↦ w {v} = 0
      refine ⟨fun _ j ↦ Fin.elim0 j, fun _ ↦ W, fun I hI ↦ ⟨fun j ↦ Fin.elim0 j, ?_, ?_⟩⟩
      · intro v hvI
        exact mem_filter.mpr ⟨mem_univ v,
          hI {v} (mem_powersetCard.mpr ⟨subset_univ _, card_singleton v⟩)
            (singleton_subset_iff.mpr hvI)⟩
      · have hzero : wEdges 1 (wInduce w W) = 0 := by
          rw [wEdges]
          refine sum_eq_zero fun e he ↦ ?_
          rcases card_eq_one.mp (mem_powersetCard.mp he).2 with ⟨v, rfl⟩
          dsimp only [wInduce]
          split_ifs with hsub
          · exact (mem_filter.mp (hsub (mem_singleton_self v))).2
          · rfl
        have hsh := card_le_of_wEdges_induce_le (δ := 1) le_rfl (by linarith) hw hcb
          (by rw [hzero, Nat.cast_zero]; linarith)
        have h12 : 1 / (2 * K) ≤ 1 / K := by
          gcongr; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    · have hr2 : 2 ≤ r + 1 := by omega
      have hK' : 1 ≤ K * (2 : ℝ) ^ (r + 1 + 3) := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1 + 3) := one_le_pow₀ (by norm_num)
        nlinarith
      obtain ⟨C', δ', hC', hδ'0, hδ'1, hIH⟩ := ih hrpos hK'
      let C : ℝ := max (16 * K ^ 2) C'
      let δ : ℝ := min (1 / (4 * K)) δ'
      have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have hδ0 : 0 < δ := lt_min (by positivity) hδ'0
      have hδ1 : δ < 1 := (min_le_right _ _).trans_lt hδ'1
      refine ⟨C, δ, hCpos, hδ0, hδ1, fun {V} _ _ w {τ} hτ0 hτ1 hw hcb ↦ ?_⟩
      classical
      by_cases hτ_big : 1 / (16 * K ^ 2) ≤ τ
      · let F : Finset V → Fin r → Finset V := fun I j ↦
          if j.1 = 0 then I else ∅
        let G : (Fin r → Finset V) → Finset V := fun S ↦ S ⟨0, hrpos⟩
        refine ⟨F, G, fun I hI ↦ ⟨fun j ↦ ?_, ?_, ?_⟩⟩
        · dsimp only [F]; split_ifs
          · refine ⟨Subset.rfl, ?_⟩
            have h1 : (1 : ℝ) ≤ 16 * K ^ 2 * τ := by
              have := (div_le_iff₀ (by positivity : 0 < 16 * K ^ 2)).mp hτ_big; linarith
            have h2 : (#I : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ I
            have h3 : 16 * K ^ 2 ≤ C := le_max_left _ _
            have hCτ : (1 : ℝ) ≤ C * τ := h1.trans (mul_le_mul_of_nonneg_right h3 hτ0.le)
            nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
          · exact ⟨empty_subset I, by simp only [card_empty, CharP.cast_eq_zero]; positivity⟩
        · dsimp only [F, G]; simp
        · dsimp only [F, G]; simp only [↓reduceIte]
          have hzero : wEdges (r + 1) (wInduce w I) = 0 := by
            rw [wEdges]
            refine sum_eq_zero fun e he ↦ ?_
            dsimp only [wInduce]; split_ifs with hsub
            · exact hI e he hsub
            · rfl
          have hsh := card_le_of_wEdges_induce_le (δ := 1) (by omega) (by linarith) hw hcb
            (by rw [hzero, Nat.cast_zero]; linarith)
          have hδK : δ ≤ 1 / K := (min_le_left _ _).trans (by gcongr; linarith)
          nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
      · push Not at hτ_big
        let θ : ℕ → ℝ := fun ℓ ↦ K * τ ^ ℓ * (wEdges (r + 1) w : ℝ) / (Fintype.card V : ℝ)
        let stOf : Finset V → ScytheState V := fun Q ↦ scytheRun (r + 1) w θ Q (Fintype.card V)
        let WOf : Finset V → Finset V := fun Q ↦ (univ : Finset V) \ (stOf Q).D
        have hsub_ex : ∀ a : Finset V → ℕ,
            ∃ (Fa : Finset V → Fin (r - 1) → Finset V)
              (Ga : (Fin (r - 1) → Finset V) → Finset V),
              (0 < wEdges r a ∧ wCodegBounded r a (K * (2 : ℝ) ^ (r + 1 + 3)) τ) →
                ∀ I : Finset V, wIndep r a I →
                  (∀ j, Fa I j ⊆ I ∧ (#(Fa I j) : ℝ) ≤ C' * τ * (Fintype.card V : ℝ)) ∧
                  I ⊆ Ga (Fa I) ∧ (#(Ga (Fa I)) : ℝ) ≤ (1 - δ') * (Fintype.card V : ℝ) := by
          intro a
          by_cases ha : 0 < wEdges r a ∧ wCodegBounded r a (K * (2 : ℝ) ^ (r + 1 + 3)) τ
          · obtain ⟨Fa, Ga, hFG⟩ := hIH a hτ0 hτ1 ha.1 ha.2
            exact ⟨Fa, Ga, fun _ ↦ hFG⟩
          · exact ⟨fun _ _ ↦ ∅, fun _ ↦ ∅, fun h ↦ absurd h ha⟩
        let FaOf : (Finset V → ℕ) → Finset V → Fin (r - 1) → Finset V :=
          fun a ↦ (hsub_ex a).choose
        let GaOf : (Finset V → ℕ) → (Fin (r - 1) → Finset V) → Finset V :=
          fun a ↦ (hsub_ex a).choose_spec.choose
        let F : Finset V → Fin r → Finset V := fun I j ↦
          if h0 : j.1 = 0 then (stOf I).T
          else if (#(WOf I) : ℝ) ≤ (1 - 1 / (4 * K)) * (Fintype.card V : ℝ) then ∅
          else FaOf (stOf I).a I ⟨j.1 - 1, by omega⟩
        let G : (Fin r → Finset V) → Finset V := fun S ↦
          let T0 := S ⟨0, hrpos⟩
          if (#(WOf T0) : ℝ) ≤ (1 - 1 / (4 * K)) * (Fintype.card V : ℝ) then WOf T0
          else GaOf (stOf T0).a (fun j : Fin (r - 1) ↦ S ⟨j.1 + 1, by omega⟩)
        refine ⟨F, G, fun I hI ↦ ?_⟩
        have hst := scythe_step_bounds hr2 hK hτ0 hτ_big.le hw hcb hI
        have hrec : stOf (stOf I).T = stOf I :=
          scytheRun_reconstruct (r + 1) w θ I (Fintype.card V) (Fintype.card V) le_rfl
        have hWrec : WOf (stOf I).T = WOf I := by dsimp only [WOf]; rw [hrec]
        have hF0 : F I ⟨0, hrpos⟩ = (stOf I).T := by dsimp only [F]; simp
        rcases hst with ⟨hTsub, hTcard, hIW, hIa, hcase⟩
        have hC_ge_2K : 2 * K ≤ C :=
          (by nlinarith : 2 * K ≤ 16 * K ^ 2).trans (le_max_left _ _)
        by_cases hWsmall : (#(WOf I) : ℝ) ≤ (1 - 1 / (4 * K)) * (Fintype.card V : ℝ)
        · refine ⟨fun j ↦ ?_, ?_, ?_⟩
          · dsimp only [F]; split_ifs with h0
            · exact ⟨hTsub, hTcard.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC_ge_2K hτ0.le) (Nat.cast_nonneg _))⟩
            · exact ⟨empty_subset I, by simp only [card_empty, CharP.cast_eq_zero]; positivity⟩
          · dsimp only [G]; simp only [hF0, hWrec, hWsmall, ↓reduceIte]; exact hIW
          · dsimp only [G]; simp only [hF0, hWrec, hWsmall, ↓reduceIte]
            have hδle : δ ≤ 1 / (4 * K) := min_le_left _ _
            nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
        · have ha_ok : 0 < wEdges r (stOf I).a ∧
              wCodegBounded r (stOf I).a (K * (2 : ℝ) ^ (r + 1 + 3)) τ :=
            hcase.resolve_left hWsmall
          have hsub := (hsub_ex (stOf I).a).choose_spec.choose_spec ha_ok I hIa
          have htail : (fun j : Fin (r - 1) ↦ F I ⟨j.1 + 1, by omega⟩) = FaOf (stOf I).a I := by
            funext j; dsimp only [F]
            simp only [show ¬ (j.1 + 1 = 0) by omega, ↓reduceDIte, hWsmall, ↓reduceIte,
              Nat.add_sub_cancel]
          refine ⟨fun j ↦ ?_, ?_, ?_⟩
          · dsimp only [F]; split_ifs with h0
            · exact ⟨hTsub, hTcard.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC_ge_2K hτ0.le) (Nat.cast_nonneg _))⟩
            · have hj := hsub.1 ⟨j.1 - 1, by omega⟩
              exact ⟨hj.1, hj.2.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ0.le) (Nat.cast_nonneg _))⟩
          · dsimp only [G]; simp only [hF0, hWrec, hWsmall, ↓reduceIte, hrec, htail]; exact hsub.2.1
          · dsimp only [G]; simp only [hF0, hWrec, hWsmall, ↓reduceIte, hrec, htail]
            have hδle : δ ≤ δ' := min_le_right _ _
            nlinarith [hsub.2.2, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

private lemma wCodegBounded_restrict {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℕ} {C : Finset V} {K τ ε : ℝ}
    (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hε0 : 0 < ε)
    (hcb : wCodegBounded r w K τ)
    (hgt : ε * (wEdges r w : ℝ) < (wEdges r (wInduce w C) : ℝ)) :
    let wC : Finset C → ℕ := fun e ↦ w (e.map (Function.Embedding.subtype _))
    wEdges r wC = wEdges r (wInduce w C) ∧
      wCodegBounded r wC (K / ε) τ := by
  intro wC
  have hEdges : wEdges r wC = wEdges r (wInduce w C) := by
    have hfilt : wEdges r (wInduce w C) =
        ∑ e ∈ ((univ : Finset V).powersetCard r).filter (· ⊆ C), w e := by
      rw [wEdges, sum_filter]; exact sum_congr rfl fun _ _ ↦ rfl
    rw [hfilt, wEdges]
    refine sum_bij (fun e _ ↦ e.map (Function.Embedding.subtype _)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e he
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_map, (mem_powersetCard.mp he).2]⟩,
        fun v hv ↦ by rcases mem_map.mp hv with ⟨⟨_, hx⟩, _, rfl⟩; exact hx⟩
    · intro e₁ _ e₂ _ hEq; exact Finset.map_injective _ hEq
    · intro e he
      rcases mem_filter.mp he with ⟨heP, heC⟩
      refine ⟨C.attach.filter (fun x ↦ x.1 ∈ e), mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · have hbij : #(C.attach.filter (fun x ↦ x.1 ∈ e)) = #e :=
          card_bij (fun x _ ↦ x.1) (fun x hx ↦ (mem_filter.mp hx).2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun v hv ↦ ⟨⟨v, heC hv⟩, mem_filter.mpr ⟨mem_attach _ _, hv⟩, rfl⟩)
        rw [hbij, (mem_powersetCard.mp heP).2]
      · ext v; simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists,
          exists_and_right, exists_eq_right, mem_filter, mem_attach, true_and]
        exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨heC hv, hv⟩⟩
  refine ⟨hEdges, fun ℓ hℓ1 hℓr L hL ↦ ?_⟩
  let L' : Finset V := L.map (Function.Embedding.subtype _)
  have hcodeg_le : wCodeg r wC L ≤ wCodeg r w L' := by
    have hbij : wCodeg r wC L =
        ∑ e ∈ (((univ : Finset V).powersetCard r).filter (L' ⊆ ·)).filter (· ⊆ C), w e := by
      rw [wCodeg]
      refine sum_bij (fun e _ ↦ e.map (Function.Embedding.subtype _)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro e he
        rcases mem_filter.mp he with ⟨heP, hLe⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_map, (mem_powersetCard.mp heP).2]⟩, map_subset_map.mpr hLe⟩,
          fun v hv ↦ by rcases mem_map.mp hv with ⟨⟨_, hx⟩, _, rfl⟩; exact hx⟩
      · intro e₁ _ e₂ _ hEq; exact Finset.map_injective _ hEq
      · intro e he
        rcases mem_filter.mp he with ⟨he1, heC⟩
        rcases mem_filter.mp he1 with ⟨heP, hLe⟩
        refine ⟨C.attach.filter (fun x ↦ x.1 ∈ e), mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, fun x hxL ↦
            mem_filter.mpr ⟨mem_attach _ _, hLe (mem_map.mpr ⟨x, hxL, rfl⟩)⟩⟩, ?_⟩
        · have hbij' : #(C.attach.filter (fun x ↦ x.1 ∈ e)) = #e :=
            card_bij (fun x _ ↦ x.1) (fun x hx ↦ (mem_filter.mp hx).2)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun v hv ↦ ⟨⟨v, heC hv⟩, mem_filter.mpr ⟨mem_attach _ _, hv⟩, rfl⟩)
          rw [hbij', (mem_powersetCard.mp heP).2]
        · ext v; simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists,
            exists_and_right, exists_eq_right, mem_filter, mem_attach, true_and]
          exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨heC hv, hv⟩⟩
    rw [hbij, wCodeg]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hC_le_V : (Fintype.card C : ℝ) ≤ (Fintype.card V : ℝ) := by
    rw [Fintype.card_coe]; exact_mod_cast card_le_univ C
  have hL'_card : #L' = ℓ := by rw [card_map, hL]
  have h1 := hcb ℓ hℓ1 hℓr L' hL'_card
  have h2 : (wCodeg r wC L : ℝ) * (Fintype.card C : ℝ) ≤
      (wCodeg r w L' : ℝ) * (Fintype.card V : ℝ) :=
    mul_le_mul (by exact_mod_cast hcodeg_le) hC_le_V (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3 : (wEdges r w : ℝ) ≤ (wEdges r wC : ℝ) / ε := by
    rw [le_div_iff₀ hε0, hEdges]; linarith
  calc (wCodeg r wC L : ℝ) * (Fintype.card C : ℝ)
      ≤ K * τ ^ (ℓ - 1) * (wEdges r w : ℝ) := h2.trans h1
    _ ≤ K * τ ^ (ℓ - 1) * ((wEdges r wC : ℝ) / ε) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hK (pow_nonneg hτ _))
    _ = K / ε * τ ^ (ℓ - 1) * (wEdges r wC : ℝ) := by ring

private lemma biUnion_disjointify {V : Type*} [DecidableEq V] {L : ℕ}
    (S : Fin L → Finset V) (i : Fin L) :
    (univ.filter (· < i)).biUnion (fun j : Fin L ↦ S j \ (univ.filter (· < j)).biUnion S) =
      (univ.filter (· < i)).biUnion S := by
  have hnat : ∀ k : ℕ, k ≤ L →
      (univ.filter (fun j : Fin L ↦ j.1 < k)).biUnion
        (fun j : Fin L ↦ S j \ (univ.filter (· < j)).biUnion S) =
      (univ.filter (fun j : Fin L ↦ j.1 < k)).biUnion S := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < L := Nat.lt_of_succ_le hk
      let j₀ : Fin L := ⟨k, hk'⟩
      have hsplit : univ.filter (fun j : Fin L ↦ j.1 < k + 1) =
          insert j₀ (univ.filter (fun j : Fin L ↦ j.1 < k)) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j₀]
        omega
      have hlt_eq : univ.filter (· < j₀) = univ.filter (fun j : Fin L ↦ j.1 < k) := by
        ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, j₀]
      rw [hsplit, biUnion_insert, biUnion_insert, ih (Nat.le_of_succ_le hk), hlt_eq,
        sdiff_union_self_eq_union, union_comm]
  have heq : univ.filter (· < i) = univ.filter (fun j : Fin L ↦ j.1 < i.1) := by
    ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
  rw [heq]; exact hnat i.1 i.2.le

private def iterTraj {V : Type*} {s : ℕ} [Fintype V]
    (stepG : Finset V → (Fin s → Finset V) → Finset V)
    (S : ℕ → Fin s → Finset V) : ℕ → Finset V
  | 0 => univ
  | k + 1 => stepG (iterTraj stepG S k) (S k)

private def iterState {V : Type*} {s : ℕ} [Fintype V]
    (stepF : Finset V → Finset V → Fin s → Finset V)
    (stepG : Finset V → (Fin s → Finset V) → Finset V)
    (I : Finset V) : ℕ → Finset V
  | 0 => univ
  | k + 1 => let U := iterState stepF stepG I k; stepG U (stepF U I)

private lemma iterState_eq_iterTraj {V : Type*} {s : ℕ} [Fintype V]
    (stepF : Finset V → Finset V → Fin s → Finset V)
    (stepG : Finset V → (Fin s → Finset V) → Finset V)
    (I : Finset V) :
    ∀ k : ℕ, iterState stepF stepG I k =
      iterTraj stepG (fun t ↦ stepF (iterState stepF stepG I t) I) k
  | 0 => rfl
  | k + 1 => by
    dsimp only [iterState, iterTraj]
    rw [iterState_eq_iterTraj stepF stepG I k]

private lemma iterTraj_congr {V : Type*} {s : ℕ} [Fintype V]
    (stepG : Finset V → (Fin s → Finset V) → Finset V)
    {S₁ S₂ : ℕ → Fin s → Finset V} :
    ∀ {k : ℕ}, (∀ t < k, S₁ t = S₂ t) → iterTraj stepG S₁ k = iterTraj stepG S₂ k
  | 0, _ => rfl
  | k + 1, h => by
    dsimp only [iterTraj]
    rw [h k (Nat.lt_succ_self k), iterTraj_congr stepG (fun t ht ↦ h t (Nat.lt_succ_of_lt ht))]

/-- **standard Lean axioms Disjoint-Increment Hypergraph Container Theorem**: for every
uniformity `2 ≤ r`,
co-degree bound `1 ≤ K`, and target induced-edge fraction `ε ∈ (0, 1)`, there exist a tuple length
`L ≥ 1` and fingerprint constant `C₀ > 0` such that every `(K, τ)`-codegree bounded `r`-uniform
hypergraph `H` on a finite vertex type `V` (`0 < τ ≤ 1`) admits a disjoint-increment fingerprint
map `Φ : Finset V → Fin L → Finset V`, a secondary choice family `M`, and containers `cont`
covering every weak independent set of `H` with `#(H.induce (cont R μ)).edges ≤ ε * #H.edges`. -/
theorem exists_disjoint_container_tuple.{u} {r : ℕ} (hr : 2 ≤ r)
    {K ε : ℝ} (hK : 1 ≤ K) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (L : ℕ) (C₀ : ℝ), 1 ≤ L ∧ 0 < C₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → τ ≤ 1 → H.IsCodegreeBounded K τ →
        let rStar := ⌊C₀ * τ * (Fintype.card V : ℝ)⌋₊
        ∃ (Φ : Finset V → Fin L → Finset V)
          (M : (Fin L → Finset V) → Finset (Fin L → Finset V))
          (cont : (Fin L → Finset V) → (Fin L → Finset V) → Finset V),
          (∀ R, IsDisjointIncrementTuple L rStar R →
            #(M R) ≤ 2 ^ (L * ∑ i, #(R i)) ∧
            ∀ μ ∈ M R, (#(H.induce (cont R μ)).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
          (∀ I : Finset V, H.IsWeakIndep I →
            IsDisjointIncrementTuple L rStar (Φ I) ∧
            ∃ μ ∈ M (Φ I), univ.biUnion (Φ I) ⊆ I ∧ I ⊆ cont (Φ I) μ) := by
  have hK' : 1 ≤ K / ε := (one_le_div hε0).mpr (by linarith)
  obtain ⟨C₀, δ, hC₀, hδ0, hδ1, hshrink⟩ :=
    exists_vertexShrink_container_weighted.{u} r (by omega) hK'
  let M_steps : ℕ := ⌈Real.log (K / ((r : ℝ) * ε)) / δ⌉₊ + 1
  have hM_pos : 1 ≤ M_steps := Nat.succ_le_succ (Nat.zero_le _)
  let s : ℕ := r - 1
  have hs_pos : 1 ≤ s := by omega
  let L : ℕ := M_steps * s
  have hL_pos : 1 ≤ L := Nat.mul_pos hM_pos hs_pos
  have hpow_le : (1 - δ) ^ M_steps ≤ (r : ℝ) * ε / K := by
    have hrε_pos : (0 : ℝ) < (r : ℝ) * ε := mul_pos (Nat.cast_pos.mpr (by omega)) hε0
    have hKpos : (0 : ℝ) < K := by linarith
    by_cases hratio : K / ((r : ℝ) * ε) ≤ 1
    · have hge1 : (1 : ℝ) ≤ (r : ℝ) * ε / K :=
        (one_le_div hKpos).mpr ((div_le_one hrε_pos).mp hratio)
      exact (pow_le_one₀ (by linarith) (by linarith)).trans hge1
    · push Not at hratio
      have hceil : Real.log (K / ((r : ℝ) * ε)) / δ ≤ (M_steps : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have h1 : (1 - δ) ^ M_steps ≤ Real.exp (-((M_steps : ℝ) * δ)) := by
        have hbase : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
        calc (1 - δ) ^ M_steps
            ≤ (Real.exp (-δ)) ^ M_steps := pow_le_pow_left₀ (by linarith) hbase M_steps
          _ = Real.exp ((M_steps : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) M_steps).symm
          _ = Real.exp (-((M_steps : ℝ) * δ)) := by ring_nf
      have h2 : Real.log (K / ((r : ℝ) * ε)) ≤ (M_steps : ℝ) * δ :=
        (div_le_iff₀ hδ0).mp hceil
      have h3 : Real.exp (-((M_steps : ℝ) * δ)) ≤ (r : ℝ) * ε / K :=
        calc Real.exp (-((M_steps : ℝ) * δ))
            ≤ Real.exp (-Real.log (K / ((r : ℝ) * ε))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (K / ((r : ℝ) * ε))))⁻¹ := Real.exp_neg _
          _ = (r : ℝ) * ε / K := by rw [Real.exp_log (div_pos hKpos hrε_pos), inv_div]
      exact h1.trans h3
  refine ⟨L, C₀, hL_pos, hC₀, fun {V} _ _ H {τ} hτ0 hτ1 hcbH ↦ ?_⟩
  classical
  let rStar : ℕ := ⌊C₀ * τ * (Fintype.card V : ℝ)⌋₊
  by_cases hH0 : #H.edges = 0
  · refine ⟨fun _ _ ↦ ∅, fun _ ↦ {fun _ ↦ ∅}, fun _ _ ↦ univ, fun R _ ↦ ⟨?_, ?_⟩, fun I _ ↦ ?_⟩
    · rw [card_singleton]; exact Nat.one_le_two_pow
    · intro μ _
      rw [induce_univ, hH0, Nat.cast_zero, mul_zero]
    · refine ⟨isDisjointIncrementTuple_iff.mpr
          ⟨fun _ _ _ ↦ disjoint_empty_left _, fun _ ↦ Nat.zero_le _⟩,
        fun _ ↦ ∅, mem_singleton_self _, by simp, subset_univ I⟩
  · have hHpos : 0 < #H.edges := Nat.pos_of_ne_zero hH0
    let w : Finset V → ℕ := fun e ↦ if e ∈ H.edges then 1 else 0
    have hwEdges : wEdges r w = #H.edges := by
      rw [wEdges, show ∑ e ∈ (univ : Finset V).powersetCard r, w e =
          #(((univ : Finset V).powersetCard r).filter (· ∈ H.edges)) by
        rw [card_eq_sum_ones, sum_filter]]
      congr 1; ext e
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_iff_right_iff_imp]
      exact H.edge_card e
    have hwCodeg : ∀ T : Finset V, wCodeg r w T = H.codegree T := fun T ↦ by
      rw [wCodeg, H.codegree_def]
      have h1 : ∑ e ∈ ((univ : Finset V).powersetCard r).filter (T ⊆ ·), w e =
          #((((univ : Finset V).powersetCard r).filter (T ⊆ ·)).filter (· ∈ H.edges)) := by
        conv_rhs => rw [card_eq_sum_ones, sum_filter]
      rw [h1]; congr 1; ext e
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun ⟨⟨_, hTe⟩, heH⟩ ↦ ⟨heH, hTe⟩,
        fun ⟨heH, hTe⟩ ↦ ⟨⟨H.edge_card e heH, hTe⟩, heH⟩⟩
    have hwInduce : ∀ C : Finset V, wEdges r (wInduce w C) = #(H.induce C).edges := fun C ↦ by
      rw [wEdges]
      have h1 : ∑ e ∈ (univ : Finset V).powersetCard r, wInduce w C e =
          #(((univ : Finset V).powersetCard r).filter (fun e ↦ e ⊆ C ∧ e ∈ H.edges)) := by
        rw [card_eq_sum_ones, sum_filter]
        refine sum_congr rfl fun e _ ↦ ?_
        dsimp only [wInduce, w]; split_ifs <;> simp_all
      rw [h1]; congr 1; ext e
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_induce_edges_iff]
      exact ⟨fun ⟨_, heC, heH⟩ ↦ ⟨heH, heC⟩,
        fun ⟨heH, heC⟩ ↦ ⟨H.edge_card e heH, heC, heH⟩⟩
    have hwIndep : ∀ I : Finset V, H.IsWeakIndep I → wIndep r w I := fun I hI e _ heI ↦ by
      dsimp only [w]
      simp only [show e ∉ H.edges from fun heH ↦ isWeakIndep_iff.mp hI e heH heI, ↓reduceIte]
    have hwcb : wCodegBounded r w K τ := fun ℓ hℓ1 hℓr T hT ↦ by
      rw [hwCodeg, hwEdges]; exact isCodegreeBounded_iff.mp hcbH ℓ hℓ1 hℓr T hT
    have hwpos : 0 < wEdges r w := hwEdges ▸ hHpos
    let toSub (U : Finset V) (S : Finset V) : Finset U := U.attach.filter fun x ↦ x.1 ∈ S
    let ofSub (U : Finset V) (T : Finset U) : Finset V := T.map (Function.Embedding.subtype _)
    have hofSub_toSub : ∀ (U S : Finset V), S ⊆ U → ofSub U (toSub U S) = S := fun U S hSU ↦ by
      ext v; simp only [ofSub, toSub, mem_map, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right, mem_filter, mem_attach, true_and]
      exact ⟨fun ⟨_, hvS⟩ ↦ hvS, fun hvS ↦ ⟨hSU hvS, hvS⟩⟩
    have htoSub_ofSub : ∀ (U : Finset V) (T : Finset U), toSub U (ofSub U T) = T := fun U T ↦ by
      ext ⟨x, hx⟩; simp only [toSub, ofSub, mem_filter, mem_attach, true_and, mem_map,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right,
        Subtype.coe_eta]
      exact ⟨fun ⟨_, hxT⟩ ↦ hxT, fun hxT ↦ ⟨hx, hxT⟩⟩
    have hstep_ex : ∀ U : Finset V,
        ∃ (fU : Finset V → Fin s → Finset V) (gU : (Fin s → Finset V) → Finset V),
          (∀ I : Finset V, wIndep r w I → I ⊆ U →
            (∀ j, fU I j ⊆ I ∧ #(fU I j) ≤ rStar) ∧ I ⊆ gU (fU I) ∧ gU (fU I) ⊆ U ∧
            ((wEdges r (wInduce w U) : ℝ) ≤ ε * (wEdges r w : ℝ) ∨
              (#(gU (fU I)) : ℝ) ≤ (1 - δ) * (#U : ℝ))) ∧
          (∀ S, gU S ⊆ U) := by
      intro U
      by_cases hgt : ε * (wEdges r w : ℝ) < (wEdges r (wInduce w U) : ℝ)
      · let wU : Finset U → ℕ := fun e ↦ w (e.map (Function.Embedding.subtype _))
        obtain ⟨hEdgesU, hcbU⟩ := wCodegBounded_restrict (by linarith) hτ0.le hε0 hwcb hgt
        have hwUpos : 0 < wEdges r wU := by
          rw [hEdgesU]
          have : (0 : ℝ) < (wEdges r (wInduce w U) : ℝ) :=
            lt_trans (mul_pos hε0 (Nat.cast_pos.mpr hwpos)) hgt
          exact_mod_cast this
        obtain ⟨f', g', hfg'⟩ := hshrink wU hτ0 hτ1 hwUpos hcbU
        refine ⟨fun I j ↦ ofSub U (f' (toSub U I) j),
          fun S ↦ ofSub U (g' (fun j ↦ toSub U (S j))), fun I hI hIU ↦ ?_,
          fun S v hv ↦ by rcases mem_map.mp hv with ⟨⟨_, hxU⟩, _, rfl⟩; exact hxU⟩
        have hIU_ind : wIndep r wU (toSub U I) := fun e heP heI ↦ by
          dsimp only [wU]
          refine hI (e.map (Function.Embedding.subtype _)) (mem_powersetCard.mpr ⟨subset_univ _, by
            rw [card_map, (mem_powersetCard.mp heP).2]⟩) fun v hv ↦ ?_
          rcases mem_map.mp hv with ⟨x, hxe, rfl⟩
          exact (mem_filter.mp (heI hxe)).2
        obtain ⟨hf', hIg', hg'card⟩ := hfg' (toSub U I) hIU_ind
        have hcomp : (fun j ↦ toSub U (ofSub U (f' (toSub U I) j))) = f' (toSub U I) :=
          funext fun j ↦ htoSub_ofSub U _
        refine ⟨fun j ↦ ⟨?_, ?_⟩, ?_,
          fun v hv ↦ by rcases mem_map.mp hv with ⟨⟨_, hxU⟩, _, rfl⟩; exact hxU,
          Or.inr ?_⟩
        · conv_rhs => rw [← hofSub_toSub U I hIU]
          exact map_subset_map.mpr (hf' j).1
        · refine Nat.le_floor ?_
          have hc1 : (#(ofSub U (f' (toSub U I) j)) : ℝ) ≤ C₀ * τ * (#U : ℝ) := by
            have := (hf' j).2
            rwa [Fintype.card_coe, ← card_map (f := Function.Embedding.subtype _)] at this
          exact hc1.trans
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ U)) (by positivity))
        · dsimp only; rw [hcomp]; conv_lhs => rw [← hofSub_toSub U I hIU]
          exact map_subset_map.mpr hIg'
        · dsimp only; rw [hcomp]
          have := hg'card
          rwa [Fintype.card_coe, ← card_map (f := Function.Embedding.subtype _)] at this
      · refine ⟨fun _ _ ↦ ∅, fun _ ↦ U, fun I _ hIU ↦
          ⟨fun _ ↦ ⟨empty_subset I, Nat.zero_le _⟩, hIU, Subset.rfl, Or.inl (not_lt.mp hgt)⟩,
          fun _ ↦ Subset.rfl⟩
    let stepF : Finset V → Finset V → Fin s → Finset V := fun U ↦ (hstep_ex U).choose
    let stepG : Finset V → (Fin s → Finset V) → Finset V :=
      fun U ↦ (hstep_ex U).choose_spec.choose
    let st : Finset V → ℕ → Finset V := iterState stepF stepG
    let eIdx : Fin M_steps × Fin s ≃ Fin L := finProdFinEquiv
    let rawS : Finset V → Fin L → Finset V := fun I i ↦
      stepF (st I (eIdx.symm i).1.1) I (eIdx.symm i).2
    let Φ : Finset V → Fin L → Finset V := fun I i ↦
      rawS I i \ (univ.filter (· < i)).biUnion (rawS I)
    let cont : (Fin L → Finset V) → (Fin L → Finset V) → Finset V := fun R μ ↦
      iterTraj stepG (fun k j ↦
        if hk : k < M_steps then R (eIdx (⟨k, hk⟩, j)) ∪ μ (eIdx (⟨k, hk⟩, j)) else ∅) M_steps
    let Mf : (Fin L → Finset V) → Finset (Fin L → Finset V) := fun R ↦
      (Fintype.piFinset fun i : Fin L ↦ ((univ.filter (· < i)).biUnion R).powerset).filter
        fun μ ↦ (#(H.induce (cont R μ)).edges : ℝ) ≤ ε * (#H.edges : ℝ)
    refine ⟨Φ, Mf, cont, fun R _ ↦ ⟨(card_filter_le _ _).trans <|
        (Fintype.card_piFinset _).trans_le (by
          simpa only [card_powerset, Finset.prod_pow_eq_pow_sum] using
            Nat.pow_le_pow_right (by omega)
              ((sum_le_sum fun i _ ↦ (card_le_card <| biUnion_subset_biUnion_of_subset_left R <|
                filter_subset _ _).trans card_biUnion_le).trans_eq (by simp [smul_eq_mul, L]))),
        fun _ h ↦ (mem_filter.mp h).2⟩, fun I hI ↦ ?_⟩
    have hIw : wIndep r w I := hwIndep I hI
    have hst_inv : ∀ k : ℕ, I ⊆ st I k ∧
        ((wEdges r (wInduce w (st I k)) : ℝ) ≤ ε * (wEdges r w : ℝ) ∨
          (#(st I k) : ℝ) ≤ (1 - δ) ^ k * (Fintype.card V : ℝ)) := by
      intro k
      induction k with
      | zero => exact ⟨subset_univ I, Or.inr (by simp [st, iterState])⟩
      | succ k ih =>
        obtain ⟨hIsub, hcard_or⟩ := ih
        have hsp := (hstep_ex (st I k)).choose_spec.choose_spec.1 I hIw hIsub
        refine ⟨hsp.2.1, ?_⟩
        rcases hcard_or with hsmall | hshrunk
        · left
          have hmono : wEdges r (wInduce w (st I (k + 1))) ≤ wEdges r (wInduce w (st I k)) :=
            wEdges_mono fun e ↦ by
              dsimp only [wInduce]
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (h1.trans hsp.2.2.1) h2
              · exact Nat.zero_le _
              · exact le_rfl
          exact (Nat.cast_le.mpr hmono).trans hsmall
        · rcases hsp.2.2.2 with hsmall | hstep_sh
          · left
            have hmono : wEdges r (wInduce w (st I (k + 1))) ≤ wEdges r (wInduce w (st I k)) :=
              wEdges_mono fun e ↦ by
                dsimp only [wInduce]
                split_ifs with h1 h2
                · exact le_rfl
                · exact absurd (h1.trans hsp.2.2.1) h2
                · exact Nat.zero_le _
                · exact le_rfl
            exact (Nat.cast_le.mpr hmono).trans hsmall
          · right
            calc (#(st I (k + 1)) : ℝ)
                ≤ (1 - δ) * (#(st I k) : ℝ) := hstep_sh
              _ ≤ (1 - δ) * ((1 - δ) ^ k * (Fintype.card V : ℝ)) :=
                  mul_le_mul_of_nonneg_left hshrunk (by linarith)
              _ = (1 - δ) ^ (k + 1) * (Fintype.card V : ℝ) := by rw [pow_succ', mul_assoc]
    have hraw_prop : ∀ i : Fin L, rawS I i ⊆ I ∧ #(rawS I i) ≤ rStar := fun i ↦ by
      have hsp := (hstep_ex (st I (eIdx.symm i).1.1)).choose_spec.choose_spec.1
        I hIw (hst_inv _).1
      exact hsp.1 (eIdx.symm i).2
    have hstM_edges : (#(H.induce (st I M_steps)).edges : ℝ) ≤ ε * (#H.edges : ℝ) := by
      rw [← hwInduce, ← hwEdges]
      rcases (hst_inv M_steps).2 with hsmall | hshrunk
      · exact hsmall
      · by_contra hgt; push Not at hgt
        have hcard_gt := card_gt_of_wEdges_induce_gt (by omega) (by linarith) hwpos hwcb hgt
        have hcard_le : (#(st I M_steps) : ℝ) ≤ ((r : ℝ) * ε / K) * (Fintype.card V : ℝ) :=
          hshrunk.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
        linarith
    let μI : Fin L → Finset V := fun i ↦ rawS I i ∩ (univ.filter (· < i)).biUnion (Φ I)
    have hunion_eq : ∀ i : Fin L, Φ I i ∪ μI i = rawS I i := fun i ↦ by
      dsimp only [μI, Φ]; rw [biUnion_disjointify (rawS I) i]; exact sdiff_union_inter _ _
    have hcont_eq : cont (Φ I) μI = st I M_steps := by
      dsimp only [cont, st]
      rw [iterState_eq_iterTraj]
      refine iterTraj_congr stepG fun k hk ↦ ?_
      funext j
      simp only [hk, ↓reduceDIte]
      rw [hunion_eq (eIdx (⟨k, hk⟩, j))]
      dsimp only [rawS]
      rw [eIdx.symm_apply_apply]
    have hlt : ∀ {i j : Fin L}, i < j → Disjoint (Φ I i) (Φ I j) := fun {i j} hij ↦
      Finset.disjoint_left.mpr fun x hxi hxj ↦
        (mem_sdiff.mp hxj).2 (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hij⟩,
          (mem_sdiff.mp hxi).1⟩)
    refine ⟨isDisjointIncrementTuple_iff.mpr
        ⟨fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim hlt fun h ↦ (hlt h).symm,
          fun i ↦ (card_le_card sdiff_subset).trans (hraw_prop i).2⟩,
      μI, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ mem_powerset.mpr inter_subset_right,
        hcont_eq ▸ hstM_edges⟩,
      biUnion_subset.mpr fun i _ ↦ sdiff_subset.trans (hraw_prop i).1,
      hcont_eq ▸ (hst_inv M_steps).1⟩

end ContainerInduction

end TauCeti.UniformHypergraph

