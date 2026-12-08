module

public import PaperLib.Combinatorics.Hypergraph.Uniform

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balogh–Morris–Samotij Hypergraph Containers via Multi-Hypergraph Scythe

This module proves the Balogh–Morris–Samotij (2015) hypergraph container theorem
(`TauCeti.UniformHypergraph.bms_hypergraph_container`) directly by induction on uniformity `r ≥ 1`
using the greedy max-degree scythe algorithm on `ℕ`-weighted `r`-uniform multi-hypergraphs and
query-trace sandwich determinism.

## Main declarations

- `TauCeti.UniformHypergraph.bms_hypergraph_container`: fingerprint-form hypergraph container
  theorem for arbitrary uniformity `r ≥ 1`, codegree constant `K > 0`, and edge reduction factor
  `ε > 0`.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Multi-hypergraph weights, codegrees, and handshaking -/

section MultiHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private def multiEdges (r : ℕ) (w : Finset V → ℕ) : ℕ :=
  ∑ e ∈ (univ : Finset V).powersetCard r, w e

private def multiCodegree (r : ℕ) (w : Finset V → ℕ) (T : Finset V) : ℕ :=
  ∑ e ∈ ((univ : Finset V).powersetCard r).filter (T ⊆ ·), w e

private def multiDeg (r : ℕ) (w : Finset V → ℕ) (v : V) : ℕ :=
  multiCodegree r w {v}

private def MultiWeakIndep (r : ℕ) (w : Finset V → ℕ) (I : Finset V) : Prop :=
  ∀ e ∈ (univ : Finset V).powersetCard r, e ⊆ I → w e = 0

private def MultiCodegreeBounded (r : ℕ) (w : Finset V → ℕ) (K τ : ℝ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
    (multiCodegree r w T : ℝ) * (Fintype.card V : ℝ) ≤
      K * τ ^ (ℓ - 1) * (multiEdges r w : ℝ)

private lemma multiCodegree_mono {r : ℕ} {w₁ w₂ : Finset V → ℕ}
    (h : ∀ e, w₁ e ≤ w₂ e) (T : Finset V) :
    multiCodegree r w₁ T ≤ multiCodegree r w₂ T :=
  sum_le_sum fun e _ ↦ h e

omit [DecidableEq V] in
private lemma multiEdges_mono {r : ℕ} {w₁ w₂ : Finset V → ℕ}
    (h : ∀ e, w₁ e ≤ w₂ e) :
    multiEdges r w₁ ≤ multiEdges r w₂ :=
  sum_le_sum fun e _ ↦ h e

omit [DecidableEq V] in
private lemma multiEdges_pos_imp_nonempty {r : ℕ} {w : Finset V → ℕ}
    (hr : 1 ≤ r) (hw : 0 < multiEdges r w) : (univ : Finset V).Nonempty := by
  obtain ⟨e, he, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw.ne'
  obtain ⟨v, _⟩ := card_pos.mp (by rw [(mem_powersetCard.mp he).2]; omega : 0 < #e)
  exact ⟨v, mem_univ v⟩

private lemma sum_multiCodegree_powersetCard (r ℓ : ℕ) (w : Finset V → ℕ) :
    ∑ T ∈ (univ : Finset V).powersetCard ℓ, multiCodegree r w T =
      r.choose ℓ * multiEdges r w := by
  simp only [multiCodegree, sum_filter]
  rw [sum_comm]
  have hterm : ∀ e ∈ (univ : Finset V).powersetCard r,
      (∑ T ∈ (univ : Finset V).powersetCard ℓ, if T ⊆ e then w e else 0) =
        r.choose ℓ * w e := fun e he ↦ by
    rw [← sum_filter, sum_const, smul_eq_mul]
    have hfilt : ((univ : Finset V).powersetCard ℓ).filter (· ⊆ e) = e.powersetCard ℓ := by
      ext T; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun ⟨hcard, hsub⟩ ↦ ⟨hsub, hcard⟩, fun ⟨hsub, hcard⟩ ↦ ⟨hcard, hsub⟩⟩
    rw [hfilt, card_powersetCard, (mem_powersetCard.mp he).2]
  rw [sum_congr rfl hterm, ← mul_sum, multiEdges]

private lemma sum_multiDeg (r : ℕ) (w : Finset V → ℕ) :
    ∑ v : V, multiDeg r w v = r * multiEdges r w := by
  have h1 := sum_multiCodegree_powersetCard r 1 w
  rw [Nat.choose_one_right] at h1
  rw [← h1]
  refine sum_bij (fun v _ ↦ ({v} : Finset V))
    (fun v _ ↦ mem_powersetCard.mpr ⟨subset_univ _, card_singleton v⟩)
    (fun _ _ _ _ hEq ↦ singleton_injective hEq)
    (fun T hT ↦ by
      rcases card_eq_one.mp (mem_powersetCard.mp hT).2 with ⟨v, rfl⟩
      exact ⟨v, mem_univ v, rfl⟩)
    (fun _ _ ↦ rfl)

private noncomputable def pickMaxDegVertex (r : ℕ) (w : Finset V → ℕ)
    (hV : (univ : Finset V).Nonempty) : V :=
  (Finset.exists_max_image univ (multiDeg r w) hV).choose

private lemma multiDeg_le_pickMaxDegVertex (r : ℕ) (w : Finset V → ℕ)
    (hV : (univ : Finset V).Nonempty) (u : V) :
    multiDeg r w u ≤ multiDeg r w (pickMaxDegVertex r w hV) :=
  (Finset.exists_max_image univ (multiDeg r w) hV).choose_spec.2 u (mem_univ u)

private lemma mul_multiEdges_le_card_mul_pickMaxDeg (r : ℕ) (w : Finset V → ℕ)
    (hV : (univ : Finset V).Nonempty) :
    r * multiEdges r w ≤ Fintype.card V * multiDeg r w (pickMaxDegVertex r w hV) := by
  rw [← sum_multiDeg]
  calc ∑ u : V, multiDeg r w u
      ≤ ∑ _u : V, multiDeg r w (pickMaxDegVertex r w hV) :=
        sum_le_sum fun u _ ↦ multiDeg_le_pickMaxDegVertex r w hV u
    _ = Fintype.card V * multiDeg r w (pickMaxDegVertex r w hV) := by
        rw [sum_const, card_univ, smul_eq_mul]

end MultiHypergraph

/-! ### 2. Query-trace sandwich determinism -/

section Sandwich

private def IsSandwich {V : Type*} {α : Type*} (P : Finset V → Finset V × α) : Prop :=
  ∀ I X : Finset V, (P I).1 ⊆ X → X ⊆ I → P X = P I

private lemma isSandwich_const {V α : Type*} (a : α) :
    IsSandwich (fun _ : Finset V ↦ ((∅ : Finset V), a)) :=
  fun _ _ _ _ ↦ rfl

private lemma isSandwich_comp {V α β : Type*} [DecidableEq V]
    {P₁ : Finset V → Finset V × α} {P₂ : α → Finset V → Finset V × β}
    (h₁ : IsSandwich P₁) (h₂ : ∀ a, IsSandwich (P₂ a)) :
    IsSandwich (fun X ↦
      let p₁ := P₁ X
      let p₂ := P₂ p₁.2 X
      (p₁.1 ∪ p₂.1, p₂.2)) := by
  intro I X hsub hXI
  dsimp only at hsub ⊢
  have hp₁ : P₁ X = P₁ I := h₁ I X (subset_union_left.trans hsub) hXI
  have hp₂ : P₂ (P₁ I).2 X = P₂ (P₁ I).2 I := h₂ (P₁ I).2 I X (subset_union_right.trans hsub) hXI
  rw [hp₁, hp₂]

end Sandwich

/-! ### 3. Multi-hypergraph greedy max-degree scythe algorithm (`r ≥ 2`) -/

section Scythe

variable {V : Type*} [Fintype V] [DecidableEq V]

private structure ScytheAcc (V : Type*) where
  curW : Finset V → ℕ
  auxA : Finset V → ℕ
  disc : Finset V
  delS : Finset (Finset V)

private noncomputable def satThresh (r : ℕ) (w : Finset V → ℕ) (K τ : ℝ) (ℓ : ℕ) : ℝ :=
  K * τ ^ ℓ * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)

private def isSaturatedEdge (r : ℕ) (w a : Finset V → ℕ) (K τ : ℝ) (e : Finset V) : Prop :=
  ∃ T ⊆ e, 1 ≤ #T ∧ #T ≤ r - 1 ∧
    satThresh r w K τ #T ≤ (multiCodegree (r - 1) a T : ℝ)

private lemma isSaturatedEdge_mono {r : ℕ} {w a₁ a₂ : Finset V → ℕ} {K τ : ℝ} {e : Finset V}
    (ha : ∀ f, a₁ f ≤ a₂ f) (hsat : isSaturatedEdge r w a₁ K τ e) :
    isSaturatedEdge r w a₂ K τ e := by
  rcases hsat with ⟨T, hTe, h1, h2, hle⟩
  exact ⟨T, hTe, h1, h2, hle.trans (Nat.cast_le.mpr (multiCodegree_mono ha T))⟩

private noncomputable def scytheStep (r : ℕ) (w : Finset V → ℕ) (K τ : ℝ)
    (hV : (univ : Finset V).Nonempty) (st : ScytheAcc V) (X : Finset V) :
    Finset V × ScytheAcc V := by
  classical
  exact if (multiEdges r st.curW : ℝ) ≤ (1 / 2 : ℝ) * (multiEdges r w : ℝ) then
    (∅, st)
  else
    let v := pickMaxDegVertex r st.curW hV
    if v ∈ X then
      let newA : Finset V → ℕ := fun f ↦
        st.auxA f + if v ∉ f then st.curW (insert v f) else 0
      let newW : Finset V → ℕ := fun e ↦
        if v ∈ e ∨ isSaturatedEdge r w newA K τ e then 0 else st.curW e
      let newDelS := st.delS ∪ ((univ : Finset V).powersetCard r).filter
        (fun e ↦ v ∈ e ∧ 0 < st.curW e)
      ({v}, ⟨newW, newA, st.disc, newDelS⟩)
    else
      let newW : Finset V → ℕ := fun e ↦ if v ∈ e then 0 else st.curW e
      (∅, ⟨newW, st.auxA, insert v st.disc, st.delS⟩)

private lemma isSandwich_scytheStep (r : ℕ) (w : Finset V → ℕ) (K τ : ℝ)
    (hV : (univ : Finset V).Nonempty) (st : ScytheAcc V) :
    IsSandwich (scytheStep r w K τ hV st) := by
  classical
  intro I X hsub hXI
  unfold scytheStep at hsub ⊢
  by_cases hstop : (multiEdges r st.curW : ℝ) ≤ (1 / 2 : ℝ) * (multiEdges r w : ℝ)
  · simp only [hstop, ↓reduceIte]
  · simp only [hstop, ↓reduceIte] at hsub ⊢
    by_cases hv : pickMaxDegVertex r st.curW hV ∈ I
    · simp only [hv, ↓reduceIte] at hsub ⊢
      have hvX : pickMaxDegVertex r st.curW hV ∈ X := hsub (mem_singleton_self _)
      simp only [hvX, ↓reduceIte]
    · simp only [hv, ↓reduceIte]
      have hvX : pickMaxDegVertex r st.curW hV ∉ X := fun h ↦ hv (hXI h)
      simp only [hvX, ↓reduceIte]

private noncomputable def scytheRun (r : ℕ) (w : Finset V → ℕ) (K τ : ℝ)
    (hV : (univ : Finset V).Nonempty) : ℕ → Finset V → Finset V × ScytheAcc V
  | 0, _ => (∅, ⟨w, fun _ ↦ 0, ∅, ∅⟩)
  | t + 1, X =>
    let p₁ := scytheRun r w K τ hV t X
    let p₂ := scytheStep r w K τ hV p₁.2 X
    (p₁.1 ∪ p₂.1, p₂.2)

private lemma isSandwich_scytheRun (r : ℕ) (w : Finset V → ℕ) (K τ : ℝ)
    (hV : (univ : Finset V).Nonempty) (t : ℕ) :
    IsSandwich (scytheRun r w K τ hV t) := by
  induction t with
  | zero => exact isSandwich_const _
  | succ t ih => exact isSandwich_comp ih fun st ↦ isSandwich_scytheStep r w K τ hV st

private lemma sum_insert_link_eq_multiDeg {r : ℕ} (hr : 1 ≤ r) (w : Finset V → ℕ) (v : V) :
    ∑ f ∈ ((univ : Finset V).powersetCard (r - 1)).filter (v ∉ ·), w (insert v f) =
      multiDeg r w v := by
  rw [multiDeg, multiCodegree]
  refine sum_bij (fun f _ ↦ insert v f) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro f hf
    rcases mem_filter.mp hf with ⟨hfc, hvf⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      singleton_subset_iff.mpr (mem_insert_self v f)⟩
    rw [card_insert_of_notMem hvf, (mem_powersetCard.mp hfc).2, Nat.sub_add_cancel hr]
  · intro f₁ hf₁ f₂ hf₂ hEq
    have h1 := (mem_filter.mp hf₁).2
    have h2 := (mem_filter.mp hf₂).2
    have := congrArg (fun s ↦ s.erase v) hEq
    rwa [erase_insert h1, erase_insert h2] at this
  · intro e he
    rcases mem_filter.mp he with ⟨hec, hve⟩
    have hvm : v ∈ e := singleton_subset_iff.mp hve
    refine ⟨e.erase v, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      notMem_erase v e⟩, insert_erase hvm⟩
    rw [card_erase_of_mem hvm, (mem_powersetCard.mp hec).2]

private lemma sum_insert_link_codegree_le {r : ℕ} (hr : 1 ≤ r) (w : Finset V → ℕ) (v : V)
    (T : Finset V) :
    ∑ f ∈ ((univ : Finset V).powersetCard (r - 1)).filter (fun f ↦ T ⊆ f ∧ v ∉ f),
        w (insert v f) ≤
      multiCodegree r w (insert v T) := by
  rw [multiCodegree]
  have hbij : ∑ f ∈ ((univ : Finset V).powersetCard (r - 1)).filter (fun f ↦ T ⊆ f ∧ v ∉ f),
        w (insert v f) =
      ∑ e ∈ (((univ : Finset V).powersetCard (r - 1)).filter
        (fun f ↦ T ⊆ f ∧ v ∉ f)).image (insert v), w e := by
    symm
    refine sum_image fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_
    have h1 := (mem_filter.mp hf₁).2.2
    have h2 := (mem_filter.mp hf₂).2.2
    have := congrArg (fun s ↦ s.erase v) hEq
    rwa [erase_insert h1, erase_insert h2] at this
  rw [hbij]
  refine sum_le_sum_of_subset ?_
  intro e he
  rcases mem_image.mp he with ⟨f, hf, rfl⟩
  rcases mem_filter.mp hf with ⟨hfc, hTf, hvf⟩
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
    insert_subset_insert v hTf⟩
  rw [card_insert_of_notMem hvf, (mem_powersetCard.mp hfc).2, Nat.sub_add_cancel hr]

private structure ScytheInv
    (r : ℕ) (w : Finset V → ℕ) (K τ : ℝ) (I : Finset V) (t : ℕ)
    (S : Finset V) (st : ScytheAcc V) : Prop where
  curW_dich : ∀ e, st.curW e = 0 ∨ st.curW e = w e
  delS_sub : st.delS ⊆ (univ : Finset V).powersetCard r
  delS_zero : ∀ e ∈ st.delS, st.curW e = 0
  delS_weight : ∑ e ∈ st.delS, w e = multiEdges (r - 1) st.auxA
  S_zeroDeg : ∀ v ∈ S, multiDeg r st.curW v = 0
  S_card_le : (#S : ℝ) * ((r : ℝ) / 2 * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) ≤
      (multiEdges (r - 1) st.auxA : ℝ)
  sat_zero : ∀ T : Finset V, 1 ≤ #T → #T ≤ r - 1 →
      satThresh r w K τ #T ≤ (multiCodegree (r - 1) st.auxA T : ℝ) →
      ∀ e ∈ (univ : Finset V).powersetCard r, T ⊆ e → st.curW e = 0
  codeg_le : ∀ T : Finset V, 1 ≤ #T → #T ≤ r - 1 →
      (multiCodegree (r - 1) st.auxA T : ℝ) ≤ 2 * satThresh r w K τ #T
  del_account : ∀ e ∈ (univ : Finset V).powersetCard r, st.curW e = 0 → 0 < w e →
      e ∈ st.delS ∨ (∃ v ∈ st.disc, v ∈ e) ∨ isSaturatedEdge r w st.auxA K τ e
  S_sub_I : S ⊆ I
  disc_disj : Disjoint st.disc I
  auxA_indep : MultiWeakIndep (r - 1) st.auxA I
  progress : (multiEdges r st.curW : ℝ) ≤ (1 / 2 : ℝ) * (multiEdges r w : ℝ) ∨
      t ≤ #(univ.filter fun v : V ↦ multiDeg r st.curW v = 0)

private lemma scytheRun_inv {r : ℕ} (hr : 2 ≤ r) {w : Finset V → ℕ} {K τ : ℝ}
    (hK : 0 < K) (hτ0 : 0 < τ) (hw : 0 < multiEdges r w)
    (hbdd : MultiCodegreeBounded r w K τ)
    (hV : (univ : Finset V).Nonempty) {I : Finset V} (hI : MultiWeakIndep r w I) (t : ℕ) :
    ScytheInv r w K τ I t (scytheRun r w K τ hV t I).1 (scytheRun r w K τ hV t I).2 := by
  classical
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr hV)
  have hwpos : (0 : ℝ) < (multiEdges r w : ℝ) := Nat.cast_pos.mpr hw
  have hsat_pos : ∀ ℓ : ℕ, 0 < satThresh r w K τ ℓ := fun ℓ ↦ by
    unfold satThresh; positivity
  induction t with
  | zero =>
    simp only [scytheRun]
    refine ⟨fun _ ↦ Or.inr rfl, empty_subset _, fun _ h ↦ absurd h (notMem_empty _),
      by simp [multiEdges], fun _ h ↦ absurd h (notMem_empty _), by simp [multiEdges],
      fun T _ _ hle _ _ _ ↦ by
        exfalso
        have h0 : (multiCodegree (r - 1) (fun _ ↦ 0) T : ℝ) = 0 := by
          simp [multiCodegree]
        linarith [hsat_pos #T],
      fun T _ _ ↦ by
        have h0 : (multiCodegree (r - 1) (fun _ ↦ 0) T : ℝ) = 0 := by
          simp [multiCodegree]
        rw [h0]; linarith [hsat_pos #T],
      fun e _ h0 hpos ↦ absurd h0 hpos.ne',
      empty_subset _, disjoint_empty_left _, fun _ _ _ ↦ rfl, Or.inr (Nat.zero_le _)⟩
  | succ t ih =>
    set p₁ := scytheRun r w K τ hV t I
    set S := p₁.1
    set st := p₁.2
    have hcurW_le : ∀ e, st.curW e ≤ w e := fun e ↦
      (ih.curW_dich e).elim (fun h ↦ h ▸ Nat.zero_le _) fun h ↦ h.le
    change ScytheInv r w K τ I (t + 1)
      (S ∪ (scytheStep r w K τ hV st I).1) (scytheStep r w K τ hV st I).2
    unfold scytheStep
    split_ifs with hstop
    · simpa only [union_empty] using ScytheInv.mk ih.curW_dich ih.delS_sub ih.delS_zero
        ih.delS_weight ih.S_zeroDeg ih.S_card_le ih.sat_zero ih.codeg_le ih.del_account
        ih.S_sub_I ih.disc_disj ih.auxA_indep (Or.inl hstop)
    · push Not at hstop
      set v := pickMaxDegVertex r st.curW hV
      have hdeg_pos : 0 < multiDeg r st.curW v := by
        have h1 := mul_multiEdges_le_card_mul_pickMaxDeg r st.curW hV
        have hcur_pos : 0 < multiEdges r st.curW := by
          by_contra h0
          have heq : multiEdges r st.curW = 0 := Nat.eq_zero_of_not_pos h0
          rw [heq, Nat.cast_zero] at hstop
          linarith
        have hprod : 0 < Fintype.card V * multiDeg r st.curW v :=
          lt_of_lt_of_le (Nat.mul_pos (by omega) hcur_pos) h1
        exact Nat.pos_of_mul_pos_left hprod
      have hdeg_ge : (r : ℝ) / 2 * (multiEdges r w : ℝ) / (Fintype.card V : ℝ) ≤
          (multiDeg r st.curW v : ℝ) := by
        rw [div_le_iff₀ hVpos]
        have h1 : (r : ℝ) * (multiEdges r st.curW : ℝ) ≤
            (Fintype.card V : ℝ) * (multiDeg r st.curW v : ℝ) := by
          exact_mod_cast mul_multiEdges_le_card_mul_pickMaxDeg r st.curW hV
        have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith
      by_cases hvI : v ∈ I
      · simp only [hvI, ↓reduceIte]
        set newA : Finset V → ℕ := fun f ↦ st.auxA f + if v ∉ f then st.curW (insert v f) else 0
        set newW : Finset V → ℕ := fun e ↦
          if v ∈ e ∨ isSaturatedEdge r w newA K τ e then 0 else st.curW e
        set Ev := ((univ : Finset V).powersetCard r).filter (fun e ↦ v ∈ e ∧ 0 < st.curW e)
        set newDelS := st.delS ∪ Ev
        have hnewW_le : ∀ e, newW e ≤ st.curW e := fun e ↦ by
          dsimp only [newW]; split_ifs <;> [exact Nat.zero_le _; exact le_rfl]
        have hnewA_ge : ∀ f, st.auxA f ≤ newA f := fun f ↦ Nat.le_add_right _ _
        have hnewA_edges : multiEdges (r - 1) newA =
            multiEdges (r - 1) st.auxA + multiDeg r st.curW v := by
          unfold multiEdges
          simp only [newA, sum_add_distrib]
          congr 1
          rw [← sum_filter, sum_insert_link_eq_multiDeg (by omega)]
        have hv_notS : v ∉ S := fun hvS ↦ hdeg_pos.ne' (ih.S_zeroDeg v hvS)
        have hnewDeg_v : multiDeg r newW v = 0 := by
          rw [multiDeg, multiCodegree]
          refine sum_eq_zero fun e he ↦ ?_
          have hve : v ∈ e := singleton_subset_iff.mp (mem_filter.mp he).2
          simp [newW, hve]
        have hdisj_del : Disjoint st.delS Ev := disjoint_left.mpr fun e he1 he2 ↦
          (mem_filter.mp he2).2.2.ne' (ih.delS_zero e he1)
        have hEv_sum : ∑ e ∈ Ev, w e = multiDeg r st.curW v := by
          have hcongr : ∑ e ∈ Ev, w e = ∑ e ∈ Ev, st.curW e :=
            sum_congr rfl fun e he ↦
              ((ih.curW_dich e).resolve_left (mem_filter.mp he).2.2.ne').symm
          rw [hcongr, multiDeg, multiCodegree]
          refine sum_subset (fun e he ↦ by
              rcases mem_filter.mp he with ⟨hec, hve, _⟩
              exact mem_filter.mpr ⟨hec, singleton_subset_iff.mpr hve⟩) fun e he hnot ↦ ?_
          rcases mem_filter.mp he with ⟨hec, hve⟩
          by_contra hnz
          exact hnot (mem_filter.mpr ⟨hec, singleton_subset_iff.mp hve, Nat.pos_of_ne_zero hnz⟩)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e
          dsimp only [newW]
          split_ifs
          · exact Or.inl rfl
          · exact ih.curW_dich e
        · exact union_subset ih.delS_sub (filter_subset _ _)
        · intro e he
          rcases mem_union.mp he with he1 | he2
          · exact Nat.eq_zero_of_le_zero ((hnewW_le e).trans_eq (ih.delS_zero e he1))
          · simp [newW, (mem_filter.mp he2).2.1]
        · rw [sum_union hdisj_del, ih.delS_weight, hEv_sum, hnewA_edges]
        · intro u hu
          rcases mem_union.mp hu with huS | huv
          · exact Nat.eq_zero_of_le_zero
              ((multiCodegree_mono hnewW_le {u}).trans_eq (ih.S_zeroDeg u huS))
          · rw [mem_singleton.mp huv]; exact hnewDeg_v
        · rw [show S ∪ {v} = insert v S by rw [union_comm, singleton_union],
            card_insert_of_notMem hv_notS, hnewA_edges]
          push_cast
          linarith [ih.S_card_le, hdeg_ge]
        · intro T hT1 hT2 hsat e he hTe
          have hse : isSaturatedEdge r w newA K τ e := ⟨T, hTe, hT1, hT2, hsat⟩
          simp [newW, hse]
        · intro T hT1 hT2
          have hcod_split : multiCodegree (r - 1) newA T =
              multiCodegree (r - 1) st.auxA T +
                ∑ f ∈ ((univ : Finset V).powersetCard (r - 1)).filter (fun f ↦ T ⊆ f ∧ v ∉ f),
                  st.curW (insert v f) := by
            unfold multiCodegree
            simp only [newA, sum_add_distrib]
            congr 1
            rw [← sum_filter, filter_filter]
          by_cases hpre : satThresh r w K τ #T ≤ (multiCodegree (r - 1) st.auxA T : ℝ)
          · have hzero : ∑ f ∈ ((univ : Finset V).powersetCard (r - 1)).filter
                (fun f ↦ T ⊆ f ∧ v ∉ f), st.curW (insert v f) = 0 := by
              refine sum_eq_zero fun f hf ↦ ?_
              rcases mem_filter.mp hf with ⟨hfc, hTf, hvf⟩
              refine ih.sat_zero T hT1 hT2 hpre (insert v f) ?_ (hTf.trans (subset_insert v f))
              refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
              rw [card_insert_of_notMem hvf, (mem_powersetCard.mp hfc).2,
                Nat.sub_add_cancel (by omega)]
            rw [hcod_split, hzero, add_zero]
            exact ih.codeg_le T hT1 hT2
          · push Not at hpre
            by_cases hvT : v ∈ T
            · have hzero : ∑ f ∈ ((univ : Finset V).powersetCard (r - 1)).filter
                  (fun f ↦ T ⊆ f ∧ v ∉ f), st.curW (insert v f) = 0 :=
                sum_eq_zero fun f hf ↦ absurd ((mem_filter.mp hf).2.1 hvT) (mem_filter.mp hf).2.2
              rw [hcod_split, hzero, add_zero]
              linarith [hsat_pos #T]
            · have hinc_nat : ∑ f ∈ ((univ : Finset V).powersetCard (r - 1)).filter
                  (fun f ↦ T ⊆ f ∧ v ∉ f), st.curW (insert v f) ≤
                  multiCodegree r w (insert v T) :=
                (sum_le_sum fun f _ ↦ hcurW_le (insert v f)).trans
                  (sum_insert_link_codegree_le (by omega) w v T)
              have hcard_ins : #(insert v T) = #T + 1 := card_insert_of_notMem hvT
              have hbdd_ins := hbdd (#T + 1) (by omega) (by omega) (insert v T) hcard_ins
              rw [Nat.add_sub_cancel] at hbdd_ins
              have hinc_real : (multiCodegree r w (insert v T) : ℝ) ≤ satThresh r w K τ #T := by
                unfold satThresh
                exact (le_div_iff₀ hVpos).mpr hbdd_ins
              rw [hcod_split]; push_cast
              have hinc_cast : (∑ f ∈ ((univ : Finset V).powersetCard (r - 1)).filter
                  (fun f ↦ T ⊆ f ∧ v ∉ f), (st.curW (insert v f) : ℝ)) ≤
                  (multiCodegree r w (insert v T) : ℝ) := by exact_mod_cast hinc_nat
              linarith
        · intro e he hnew0 hw0
          by_cases hst0 : st.curW e = 0
          · rcases ih.del_account e he hst0 hw0 with h1 | h2 | h3
            · exact Or.inl (mem_union_left _ h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (isSaturatedEdge_mono hnewA_ge h3))
          · have hst_pos : 0 < st.curW e := Nat.pos_of_ne_zero hst0
            dsimp only [newW] at hnew0
            split_ifs at hnew0 with hcond
            · rcases hcond with hve | hsat
              · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨he, hve, hst_pos⟩))
              · exact Or.inr (Or.inr hsat)
            · exact absurd hnew0 hst0
        · exact union_subset ih.S_sub_I (singleton_subset_iff.mpr hvI)
        · exact ih.disc_disj
        · intro f hf hfI
          dsimp only [newA]
          have h1 : st.auxA f = 0 := ih.auxA_indep f hf hfI
          rw [h1, zero_add]
          by_cases hvf : v ∈ f
          · simp [hvf]
          · simp only [hvf, not_false_eq_true, ↓reduceIte]
            have hins : insert v f ∈ (univ : Finset V).powersetCard r :=
              mem_powersetCard.mpr ⟨subset_univ _, by
                rw [card_insert_of_notMem hvf, (mem_powersetCard.mp hf).2,
                  Nat.sub_add_cancel (by omega)]⟩
            exact Nat.eq_zero_of_le_zero ((hcurW_le _).trans_eq
              (hI _ hins (insert_subset hvI hfI)))
        · refine Or.inr ?_
          have hprev_t : t ≤ #(univ.filter fun u : V ↦ multiDeg r st.curW u = 0) :=
            ih.progress.resolve_left (not_le.mpr hstop)
          have hsubZ : insert v (univ.filter fun u : V ↦ multiDeg r st.curW u = 0) ⊆
              univ.filter fun u : V ↦ multiDeg r newW u = 0 := fun u hu ↦ by
            rcases mem_insert.mp hu with rfl | hu'
            · exact mem_filter.mpr ⟨mem_univ v, hnewDeg_v⟩
            · exact mem_filter.mpr ⟨mem_univ u, Nat.eq_zero_of_le_zero
                ((multiCodegree_mono hnewW_le {u}).trans_eq (mem_filter.mp hu').2)⟩
          have hv_notZ : v ∉ univ.filter fun u : V ↦ multiDeg r st.curW u = 0 := fun h ↦
            hdeg_pos.ne' (mem_filter.mp h).2
          calc t + 1 ≤ #(univ.filter fun u : V ↦ multiDeg r st.curW u = 0) + 1 :=
                Nat.add_le_add_right hprev_t 1
            _ = #(insert v (univ.filter fun u : V ↦ multiDeg r st.curW u = 0)) :=
                (card_insert_of_notMem hv_notZ).symm
            _ ≤ #(univ.filter fun u : V ↦ multiDeg r newW u = 0) := card_le_card hsubZ
      · simp only [hvI, ↓reduceIte, union_empty]
        set newW : Finset V → ℕ := fun e ↦ if v ∈ e then 0 else st.curW e
        have hnewW_le : ∀ e, newW e ≤ st.curW e := fun e ↦ by
          dsimp only [newW]; split_ifs <;> [exact Nat.zero_le _; exact le_rfl]
        have hnewDeg_v : multiDeg r newW v = 0 := by
          rw [multiDeg, multiCodegree]
          refine sum_eq_zero fun e he ↦ ?_
          simp [newW, singleton_subset_iff.mp (mem_filter.mp he).2]
        refine ⟨?_, ih.delS_sub, ?_, ih.delS_weight, ?_, ih.S_card_le, ?_, ih.codeg_le,
          ?_, ih.S_sub_I, ?_, ih.auxA_indep, ?_⟩
        · intro e; dsimp only [newW]; split_ifs <;> [exact Or.inl rfl; exact ih.curW_dich e]
        · intro e he
          exact Nat.eq_zero_of_le_zero ((hnewW_le e).trans_eq (ih.delS_zero e he))
        · intro u hu
          exact Nat.eq_zero_of_le_zero
            ((multiCodegree_mono hnewW_le {u}).trans_eq (ih.S_zeroDeg u hu))
        · intro T hT1 hT2 hsat e he hTe
          exact Nat.eq_zero_of_le_zero ((hnewW_le e).trans_eq (ih.sat_zero T hT1 hT2 hsat e he hTe))
        · intro e he hnew0 hw0
          by_cases hst0 : st.curW e = 0
          · rcases ih.del_account e he hst0 hw0 with h1 | ⟨u, hu, hue⟩ | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨u, mem_insert_of_mem hu, hue⟩)
            · exact Or.inr (Or.inr h3)
          · dsimp only [newW] at hnew0
            split_ifs at hnew0 with hve
            · exact Or.inr (Or.inl ⟨v, mem_insert_self v _, hve⟩)
            · exact absurd hnew0 hst0
        · exact disjoint_insert_left.mpr ⟨hvI, ih.disc_disj⟩
        · refine Or.inr ?_
          have hprev_t : t ≤ #(univ.filter fun u : V ↦ multiDeg r st.curW u = 0) :=
            ih.progress.resolve_left (not_le.mpr hstop)
          have hsubZ : insert v (univ.filter fun u : V ↦ multiDeg r st.curW u = 0) ⊆
              univ.filter fun u : V ↦ multiDeg r newW u = 0 := fun u hu ↦ by
            rcases mem_insert.mp hu with rfl | hu'
            · exact mem_filter.mpr ⟨mem_univ v, hnewDeg_v⟩
            · exact mem_filter.mpr ⟨mem_univ u, Nat.eq_zero_of_le_zero
                ((multiCodegree_mono hnewW_le {u}).trans_eq (mem_filter.mp hu').2)⟩
          have hv_notZ : v ∉ univ.filter fun u : V ↦ multiDeg r st.curW u = 0 := fun h ↦
            hdeg_pos.ne' (mem_filter.mp h).2
          calc t + 1 ≤ #(univ.filter fun u : V ↦ multiDeg r st.curW u = 0) + 1 :=
                Nat.add_le_add_right hprev_t 1
            _ = #(insert v (univ.filter fun u : V ↦ multiDeg r st.curW u = 0)) :=
                (card_insert_of_notMem hv_notZ).symm
            _ ≤ #(univ.filter fun u : V ↦ multiDeg r newW u = 0) := card_le_card hsubZ

private lemma scytheRun_terminated {r : ℕ} (hr : 2 ≤ r) {w : Finset V → ℕ} {K τ : ℝ}
    (hK : 0 < K) (hτ0 : 0 < τ) (hw : 0 < multiEdges r w)
    (hbdd : MultiCodegreeBounded r w K τ)
    (hV : (univ : Finset V).Nonempty) {I : Finset V} (hI : MultiWeakIndep r w I) :
    (multiEdges r (scytheRun r w K τ hV (Fintype.card V) I).2.curW : ℝ) ≤
      (1 / 2 : ℝ) * (multiEdges r w : ℝ) := by
  have hinv := scytheRun_inv hr hK hτ0 hw hbdd hV hI (Fintype.card V)
  rcases hinv.progress with hle | hcard
  · exact hle
  · have hZ_univ : (univ.filter fun v : V ↦
        multiDeg r (scytheRun r w K τ hV (Fintype.card V) I).2.curW v = 0) = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) hcard)
    have hsum0 : ∑ v : V, multiDeg r (scytheRun r w K τ hV (Fintype.card V) I).2.curW v = 0 :=
      sum_eq_zero fun v _ ↦ by
        have hv : v ∈ univ.filter fun u : V ↦
            multiDeg r (scytheRun r w K τ hV (Fintype.card V) I).2.curW u = 0 := by
          rw [hZ_univ]; exact mem_univ v
        exact (mem_filter.mp hv).2
    rw [sum_multiDeg] at hsum0
    have he0 : multiEdges r (scytheRun r w K τ hV (Fintype.card V) I).2.curW = 0 :=
      (Nat.mul_eq_zero.mp hsum0).resolve_left (by omega)
    rw [he0, Nat.cast_zero]; positivity

private lemma scythe_deleted_weight_bound {r : ℕ} (hr : 2 ≤ r) {w : Finset V → ℕ} {K τ : ℝ}
    (hK : 0 < K) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hw : 0 < multiEdges r w)
    (hbdd : MultiCodegreeBounded r w K τ)
    (hV : (univ : Finset V).Nonempty) {I : Finset V} (hI : MultiWeakIndep r w I) :
    let st := (scytheRun r w K τ hV (Fintype.card V) I).2
    (1 / 2 : ℝ) * (multiEdges r w : ℝ) ≤
      (#st.disc : ℝ) * (K * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) +
        ((2 : ℝ) ^ r / τ) * (multiEdges (r - 1) st.auxA : ℝ) := by
  classical
  intro st
  have hinv := scytheRun_inv hr hK hτ0 hw hbdd hV hI (Fintype.card V)
  have hterm := scytheRun_terminated hr hK hτ0 hw hbdd hV hI
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hV)
  have hwpos : (0 : ℝ) < (multiEdges r w : ℝ) := Nat.cast_pos.mpr hw
  let Z := ((univ : Finset V).powersetCard r).filter fun e ↦ st.curW e = 0 ∧ 0 < w e
  have hdiff : multiEdges r w - multiEdges r st.curW = ∑ e ∈ Z, w e := by
    have hsplit : multiEdges r w =
        (∑ e ∈ ((univ : Finset V).powersetCard r).filter (fun e ↦ st.curW e = 0), w e) +
        (∑ e ∈ ((univ : Finset V).powersetCard r).filter (fun e ↦ st.curW e ≠ 0), w e) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have hcur_eq : multiEdges r st.curW =
        ∑ e ∈ ((univ : Finset V).powersetCard r).filter (fun e ↦ st.curW e ≠ 0), w e := by
      rw [multiEdges, ← sum_filter_add_sum_filter_not _ (fun e ↦ st.curW e = 0)]
      have h0 : ∑ e ∈ ((univ : Finset V).powersetCard r).filter (fun e ↦ st.curW e = 0),
          st.curW e = 0 := sum_eq_zero fun e he ↦ (mem_filter.mp he).2
      rw [h0, zero_add]
      exact sum_congr rfl fun e he ↦ (hinv.curW_dich e).resolve_left (mem_filter.mp he).2
    have hZ_eq : ∑ e ∈ ((univ : Finset V).powersetCard r).filter (fun e ↦ st.curW e = 0), w e =
        ∑ e ∈ Z, w e := by
      symm
      refine sum_subset (fun e he ↦ mem_filter.mpr
        ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1⟩) fun e he hnot ↦ ?_
      by_contra hnz
      exact hnot (mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2,
        Nat.pos_of_ne_zero hnz⟩)
    omega
  let Sat (ℓ : ℕ) : Finset (Finset V) :=
    ((univ : Finset V).powersetCard ℓ).filter fun T ↦
      satThresh r w K τ ℓ ≤ (multiCodegree (r - 1) st.auxA T : ℝ)
  have hZ_le_nat : ∑ e ∈ Z, w e ≤
      (∑ e ∈ st.delS, w e) +
      (∑ v ∈ st.disc, multiDeg r w v) +
      ∑ ℓ ∈ Icc 1 (r - 1), ∑ T ∈ Sat ℓ, multiCodegree r w T := by
    have hpoint : ∀ e ∈ Z, w e ≤
        (if e ∈ st.delS then w e else 0) +
        (∑ v ∈ st.disc, if {v} ⊆ e then w e else 0) +
        ∑ ℓ ∈ Icc 1 (r - 1), ∑ T ∈ Sat ℓ, if T ⊆ e then w e else 0 := fun e he ↦ by
      rcases mem_filter.mp he with ⟨hec, h0, hw0⟩
      rcases hinv.del_account e hec h0 hw0 with h1 | ⟨v, hv, hve⟩ | ⟨T, hTe, hT1, hT2, hsat⟩
      · have h1' : e ∈ st.delS := h1
        simp only [h1', ↓reduceIte]; omega
      · have hle : w e ≤ ∑ u ∈ st.disc, if {u} ⊆ e then w e else 0 :=
          calc w e = if {v} ⊆ e then w e else 0 := by simp [hve]
            _ ≤ ∑ u ∈ st.disc, if {u} ⊆ e then w e else 0 :=
                single_le_sum (f := fun u ↦ if {u} ⊆ e then w e else 0)
                  (fun _ _ ↦ Nat.zero_le _) hv
        omega
      · have hTmem : T ∈ Sat #T :=
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, hsat⟩
        have hle1 : w e ≤ ∑ T' ∈ Sat #T, if T' ⊆ e then w e else 0 :=
          calc w e = if T ⊆ e then w e else 0 := by simp [hTe]
            _ ≤ ∑ T' ∈ Sat #T, if T' ⊆ e then w e else 0 :=
                single_le_sum (f := fun T' ↦ if T' ⊆ e then w e else 0)
                  (fun _ _ ↦ Nat.zero_le _) hTmem
        have hle2 : (∑ T' ∈ Sat #T, if T' ⊆ e then w e else 0) ≤
            ∑ ℓ ∈ Icc 1 (r - 1), ∑ T' ∈ Sat ℓ, if T' ⊆ e then w e else 0 :=
          single_le_sum (f := fun ℓ ↦ ∑ T' ∈ Sat ℓ, if T' ⊆ e then w e else 0)
            (fun _ _ ↦ Nat.zero_le _) (mem_Icc.mpr ⟨hT1, hT2⟩)
        omega
    calc ∑ e ∈ Z, w e
        ≤ ∑ e ∈ Z, ((if e ∈ st.delS then w e else 0) +
            (∑ v ∈ st.disc, if {v} ⊆ e then w e else 0) +
            ∑ ℓ ∈ Icc 1 (r - 1), ∑ T ∈ Sat ℓ, if T ⊆ e then w e else 0) :=
          sum_le_sum hpoint
      _ ≤ ∑ e ∈ (univ : Finset V).powersetCard r, ((if e ∈ st.delS then w e else 0) +
            (∑ v ∈ st.disc, if {v} ⊆ e then w e else 0) +
            ∑ ℓ ∈ Icc 1 (r - 1), ∑ T ∈ Sat ℓ, if T ⊆ e then w e else 0) :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = (∑ e ∈ (univ : Finset V).powersetCard r, if e ∈ st.delS then w e else 0) +
          (∑ e ∈ (univ : Finset V).powersetCard r, ∑ v ∈ st.disc, if {v} ⊆ e then w e else 0) +
          (∑ e ∈ (univ : Finset V).powersetCard r,
            ∑ ℓ ∈ Icc 1 (r - 1), ∑ T ∈ Sat ℓ, if T ⊆ e then w e else 0) := by
          simp only [sum_add_distrib]
      _ = (∑ e ∈ st.delS, w e) +
          (∑ v ∈ st.disc, multiDeg r w v) +
          ∑ ℓ ∈ Icc 1 (r - 1), ∑ T ∈ Sat ℓ, multiCodegree r w T := by
          congr 1
          · congr 1
            · rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hinv.delS_sub]
            · rw [sum_comm]
              refine sum_congr rfl fun v _ ↦ ?_
              rw [← sum_filter, multiDeg, multiCodegree]
          · rw [sum_comm]
            refine sum_congr rfl fun ℓ _ ↦ ?_
            rw [sum_comm]
            refine sum_congr rfl fun T _ ↦ ?_
            rw [← sum_filter, multiCodegree]
  have hdisc_bd : (∑ v ∈ st.disc, (multiDeg r w v : ℝ)) ≤
      (#st.disc : ℝ) * (K * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) := by
    calc ∑ v ∈ st.disc, (multiDeg r w v : ℝ)
        ≤ ∑ _v ∈ st.disc, (K * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) :=
          sum_le_sum fun v _ ↦ by
            have h1 := hbdd 1 le_rfl (by omega) {v} (card_singleton v)
            rw [Nat.sub_self, pow_zero, mul_one] at h1
            exact (le_div_iff₀ hVpos).mpr h1
      _ = (#st.disc : ℝ) * (K * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
  have hsat_bd : ∀ ℓ ∈ Icc 1 (r - 1),
      (∑ T ∈ Sat ℓ, (multiCodegree r w T : ℝ)) ≤
        (((r - 1).choose ℓ : ℝ) / τ) * (multiEdges (r - 1) st.auxA : ℝ) := fun ℓ hℓ ↦ by
    rcases mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
    have hM_pos : 0 < satThresh r w K τ ℓ := by unfold satThresh; positivity
    have hcard_Sat : (#(Sat ℓ) : ℝ) * satThresh r w K τ ℓ ≤
        ((r - 1).choose ℓ : ℝ) * (multiEdges (r - 1) st.auxA : ℝ) := by
      calc (#(Sat ℓ) : ℝ) * satThresh r w K τ ℓ
          = ∑ _T ∈ Sat ℓ, satThresh r w K τ ℓ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ Sat ℓ, (multiCodegree (r - 1) st.auxA T : ℝ) :=
            sum_le_sum fun T hT ↦ (mem_filter.mp hT).2
        _ ≤ ∑ T ∈ (univ : Finset V).powersetCard ℓ, (multiCodegree (r - 1) st.auxA T : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
        _ = ((r - 1).choose ℓ : ℝ) * (multiEdges (r - 1) st.auxA : ℝ) := by
            exact_mod_cast sum_multiCodegree_powersetCard (r - 1) ℓ st.auxA
    have hstep : ∑ T ∈ Sat ℓ, (multiCodegree r w T : ℝ) ≤
        (#(Sat ℓ) : ℝ) * (K * τ ^ (ℓ - 1) * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) := by
      calc ∑ T ∈ Sat ℓ, (multiCodegree r w T : ℝ)
          ≤ ∑ _T ∈ Sat ℓ, (K * τ ^ (ℓ - 1) * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) :=
            sum_le_sum fun T hT ↦ (le_div_iff₀ hVpos).mpr
              (hbdd ℓ hℓ1 (by omega) T (mem_powersetCard.mp (mem_filter.mp hT).1).2)
        _ = (#(Sat ℓ) : ℝ) * (K * τ ^ (ℓ - 1) * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
    have htau_eq : K * τ ^ (ℓ - 1) * (multiEdges r w : ℝ) / (Fintype.card V : ℝ) =
        satThresh r w K τ ℓ / τ := by
      unfold satThresh
      have hpow : τ ^ ℓ = τ ^ (ℓ - 1) * τ := by rw [← pow_succ, Nat.sub_add_cancel hℓ1]
      rw [hpow]; field_simp [hVpos.ne', hτ0.ne']
    rw [htau_eq] at hstep
    exact hstep.trans <| by
      rw [mul_div_assoc', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hcard_Sat hτ0.le
  have hchoose_sum : ∑ ℓ ∈ Icc 1 (r - 1), ((r - 1).choose ℓ : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
    have hsub : Icc 1 (r - 1) ⊆ range (r - 1 + 1) := fun ℓ hℓ ↦
      mem_range.mpr (by have := (mem_Icc.mp hℓ).2; omega)
    have hnat : ∑ ℓ ∈ Icc 1 (r - 1), (r - 1).choose ℓ ≤ 2 ^ (r - 1) :=
      (sum_le_sum_of_subset hsub).trans_eq (Nat.sum_range_choose (r - 1))
    exact_mod_cast hnat
  have hsat_total : (∑ ℓ ∈ Icc 1 (r - 1), ∑ T ∈ Sat ℓ, (multiCodegree r w T : ℝ)) ≤
      ((2 : ℝ) ^ (r - 1) / τ) * (multiEdges (r - 1) st.auxA : ℝ) := by
    calc ∑ ℓ ∈ Icc 1 (r - 1), ∑ T ∈ Sat ℓ, (multiCodegree r w T : ℝ)
        ≤ ∑ ℓ ∈ Icc 1 (r - 1), (((r - 1).choose ℓ : ℝ) / τ) * (multiEdges (r - 1) st.auxA : ℝ) :=
          sum_le_sum hsat_bd
      _ = ((∑ ℓ ∈ Icc 1 (r - 1), ((r - 1).choose ℓ : ℝ)) / τ) *
            (multiEdges (r - 1) st.auxA : ℝ) := by
          simp only [div_eq_mul_inv, ← sum_mul]
      _ ≤ ((2 : ℝ) ^ (r - 1) / τ) * (multiEdges (r - 1) st.auxA : ℝ) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hchoose_sum hτ0.le) (Nat.cast_nonneg _)
  have hdiff_R : (1 / 2 : ℝ) * (multiEdges r w : ℝ) ≤ (∑ e ∈ Z, (w e : ℝ)) := by
    have hle_cur : multiEdges r st.curW ≤ multiEdges r w := multiEdges_mono fun e ↦
      (hinv.curW_dich e).elim (fun h ↦ h ▸ Nat.zero_le _) fun h ↦ h.le
    have hcast : ((multiEdges r w - multiEdges r st.curW : ℕ) : ℝ) =
        (multiEdges r w : ℝ) - (multiEdges r st.curW : ℝ) := Nat.cast_sub hle_cur
    have hsumZ : ((∑ e ∈ Z, w e : ℕ) : ℝ) = ∑ e ∈ Z, (w e : ℝ) := Nat.cast_sum Z _
    rw [← hsumZ, ← hdiff, hcast]; linarith
  have hZ_R : (∑ e ∈ Z, (w e : ℝ)) ≤
      (multiEdges (r - 1) st.auxA : ℝ) +
      (#st.disc : ℝ) * (K * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) +
      ((2 : ℝ) ^ (r - 1) / τ) * (multiEdges (r - 1) st.auxA : ℝ) := by
    have hcast : (∑ e ∈ Z, (w e : ℝ)) ≤
        (∑ e ∈ st.delS, (w e : ℝ)) +
        (∑ v ∈ st.disc, (multiDeg r w v : ℝ)) +
        ∑ ℓ ∈ Icc 1 (r - 1), ∑ T ∈ Sat ℓ, (multiCodegree r w T : ℝ) := by
      exact_mod_cast hZ_le_nat
    have hdelS_R : (∑ e ∈ st.delS, (w e : ℝ)) = (multiEdges (r - 1) st.auxA : ℝ) := by
      exact_mod_cast hinv.delS_weight
    linarith
  have hpow2 : (1 : ℝ) + (2 : ℝ) ^ (r - 1) / τ ≤ (2 : ℝ) ^ r / τ := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) / τ := by
      rw [le_div_iff₀ hτ0]
      calc (1 : ℝ) * τ = τ := one_mul τ
        _ ≤ 1 := hτ1
        _ ≤ (2 : ℝ) ^ (r - 1) := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h2, mul_div_assoc]; linarith
  have hA_nonneg : (0 : ℝ) ≤ (multiEdges (r - 1) st.auxA : ℝ) := Nat.cast_nonneg _
  nlinarith

end Scythe

/-! ### 4. Vertex-shrinking induction and edge-shrinking BMS container theorem -/

section BMSContainer

private theorem bms_vertex_shrink.{u} (r : ℕ) (hr : 1 ≤ r) :
    ∀ {K : ℝ}, 0 < K →
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (w : Finset V → ℕ) {τ : ℝ},
        0 < τ → τ ≤ 1 → 0 < multiEdges r w → MultiCodegreeBounded r w K τ →
        ∃ P : Finset V → Finset V × Finset V,
          IsSandwich P ∧
          ∀ I : Finset V, MultiWeakIndep r w I →
            (P I).1 ⊆ I ∧
            (#(P I).1 : ℝ) ≤ C * τ * (Fintype.card V : ℝ) ∧
            I ⊆ (P I).2 ∧
            (#(P I).2 : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ) := by
  induction r with
  | zero => omega
  | succ m ih =>
    intro K hK
    rcases m with _ | m
    · refine ⟨1 / (K + 1), 1, by positivity, (div_lt_one (by linarith)).mpr (by linarith),
        zero_lt_one, fun {V} _ _ w {τ} hτ0 _ hw hbdd ↦ ?_⟩
      let C_out : Finset V := univ.filter fun v ↦ w {v} = 0
      refine ⟨fun _ ↦ (∅, C_out), isSandwich_const C_out, fun I hI ↦ ?_⟩
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
        Nat.cast_pos.mpr (card_pos.mpr (multiEdges_pos_imp_nonempty le_rfl hw))
      have hwpos : (0 : ℝ) < (multiEdges 1 w : ℝ) := Nat.cast_pos.mpr hw
      have hIsub : I ⊆ C_out := fun v hv ↦ mem_filter.mpr ⟨mem_univ v,
        hI {v} (mem_powersetCard.mpr ⟨subset_univ _, card_singleton v⟩)
          (singleton_subset_iff.mpr hv)⟩
      have h1sum : (multiEdges 1 w : ℝ) ≤
          (#((univ : Finset V) \ C_out) : ℝ) *
            (K * (multiEdges 1 w : ℝ) / (Fintype.card V : ℝ)) := by
        have heq : multiEdges 1 w = ∑ v ∈ (univ : Finset V) \ C_out, w {v} := by
          rw [← one_mul (multiEdges 1 w), ← sum_multiDeg 1 w]
          have hdeg1 : ∀ v : V, multiDeg 1 w v = w {v} := fun v ↦ by
            rw [multiDeg, multiCodegree]
            have hfilt : ((univ : Finset V).powersetCard 1).filter ({v} ⊆ ·) = {{v}} := by
              ext e; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton]
              exact ⟨fun ⟨hc, hsub⟩ ↦
                  (eq_of_subset_of_card_le hsub (by rw [hc, card_singleton])).symm,
                fun h ↦ by subst h; exact ⟨card_singleton v, Subset.rfl⟩⟩
            rw [hfilt, sum_singleton]
          simp_rw [hdeg1]
          symm
          refine sum_subset (subset_univ _) fun v _ hvnot ↦ ?_
          by_contra hnz
          exact hvnot (mem_sdiff.mpr ⟨mem_univ v, fun hmem ↦ hnz (mem_filter.mp hmem).2⟩)
        calc (multiEdges 1 w : ℝ)
            = ∑ v ∈ (univ : Finset V) \ C_out, (w {v} : ℝ) := by exact_mod_cast heq
          _ ≤ ∑ _v ∈ (univ : Finset V) \ C_out,
                (K * (multiEdges 1 w : ℝ) / (Fintype.card V : ℝ)) :=
              sum_le_sum fun v _ ↦ by
                have h1 := hbdd 1 le_rfl le_rfl {v} (card_singleton v)
                rw [Nat.sub_self, pow_zero, mul_one] at h1
                have hd : multiCodegree 1 w {v} = w {v} := by
                  rw [multiCodegree]
                  have hfilt : ((univ : Finset V).powersetCard 1).filter ({v} ⊆ ·) = {{v}} := by
                    ext e
                    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton]
                    exact ⟨fun ⟨hc, hsub⟩ ↦
                        (eq_of_subset_of_card_le hsub (by rw [hc, card_singleton])).symm,
                      fun h ↦ by subst h; exact ⟨card_singleton v, Subset.rfl⟩⟩
                  rw [hfilt, sum_singleton]
                rw [hd] at h1
                exact (le_div_iff₀ hVpos).mpr h1
          _ = (#((univ : Finset V) \ C_out) : ℝ) *
                (K * (multiEdges 1 w : ℝ) / (Fintype.card V : ℝ)) := by
              rw [sum_const, nsmul_eq_mul]
      have hsdiff_ge : (Fintype.card V : ℝ) / K ≤ (#((univ : Finset V) \ C_out) : ℝ) := by
        rw [div_le_iff₀ hK]
        have hmul := mul_le_mul_of_nonneg_right h1sum hVpos.le
        have hsimp : (#((univ : Finset V) \ C_out) : ℝ) *
            (K * (multiEdges 1 w : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
            ((#((univ : Finset V) \ C_out) : ℝ) * K) * (multiEdges 1 w : ℝ) := by
          field_simp [hVpos.ne']
        rw [hsimp] at hmul
        exact le_of_mul_le_mul_right (by linarith) hwpos
      have hcomp : (#((univ : Finset V) \ C_out) : ℝ) + (#C_out : ℝ) = (Fintype.card V : ℝ) := by
        simpa [card_univ] using (mod_cast card_sdiff_add_card_eq_card (subset_univ C_out) :
          (#((univ : Finset V) \ C_out) : ℝ) + (#C_out : ℝ) = (#(univ : Finset V) : ℝ))
      have hdiv_le : (Fintype.card V : ℝ) / (K + 1) ≤ (Fintype.card V : ℝ) / K :=
        div_le_div_of_nonneg_left hVpos.le hK (by linarith)
      refine ⟨empty_subset _, by simp only [card_empty, Nat.cast_zero]; positivity, hIsub, ?_⟩
      have heq1 : (1 - 1 / (K + 1)) * (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (K + 1) := by ring
      linarith
    · let r := m + 2
      have hr2 : 2 ≤ r := by omega
      let K' : ℝ := 8 * (2 : ℝ) ^ r * K
      have hK' : 0 < K' := by positivity
      obtain ⟨δ', C', hδ'0, hδ'1, hC'0, hrec⟩ := ih (by omega : 1 ≤ m + 1) hK'
      let δ : ℝ := min (1 / (4 * K + 1)) δ'
      let C : ℝ := 2 * K + C'
      have hδ0 : 0 < δ := lt_min (by positivity) hδ'0
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) hδ'1
      have hC0 : 0 < C := by positivity
      refine ⟨δ, C, hδ0, hδ1, hC0, fun {V} _ _ w {τ} hτ0 hτ1 hw hbdd ↦ ?_⟩
      classical
      have hV : (univ : Finset V).Nonempty := multiEdges_pos_imp_nonempty (by omega) hw
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hV)
      have hwpos : (0 : ℝ) < (multiEdges r w : ℝ) := Nat.cast_pos.mpr hw
      let P₁ := scytheRun r w K τ hV (Fintype.card V)
      let P₂ : ScytheAcc V → Finset V → Finset V × Finset V := fun st ↦
        if hcond : 0 < multiEdges (m + 1) st.auxA ∧ MultiCodegreeBounded (m + 1) st.auxA K' τ then
          (hrec st.auxA hτ0 hτ1 hcond.1 hcond.2).choose
        else
          fun _ ↦ (∅, univ \ st.disc)
      have hP₂_sand : ∀ st, IsSandwich (P₂ st) := fun st ↦ by
        dsimp only [P₂]
        split_ifs with hcond
        · exact (hrec st.auxA hτ0 hτ1 hcond.1 hcond.2).choose_spec.1
        · exact isSandwich_const _
      let P : Finset V → Finset V × Finset V := fun X ↦
        let p₁ := P₁ X
        let p₂ := P₂ p₁.2 X
        (p₁.1 ∪ p₂.1, p₂.2)
      refine ⟨P, isSandwich_comp (isSandwich_scytheRun r w K τ hV _) hP₂_sand, fun I hI ↦ ?_⟩
      have hinv := scytheRun_inv hr2 hK hτ0 hw hbdd hV hI (Fintype.card V)
      have hdel := scythe_deleted_weight_bound hr2 hK hτ0 hτ1 hw hbdd hV hI
      set p₁ := P₁ I
      set S₁ := p₁.1
      set st := p₁.2
      have hS₁_card : (#S₁ : ℝ) ≤ 2 * K * τ * (Fintype.card V : ℝ) := by
        have hA_sum : ((m + 1 : ℕ) : ℝ) * (multiEdges (m + 1) st.auxA : ℝ) ≤
            2 * K * τ * (multiEdges r w : ℝ) := by
          have hdeg_sum : (∑ v : V, (multiDeg (m + 1) st.auxA v : ℝ)) =
              ((m + 1 : ℕ) : ℝ) * (multiEdges (m + 1) st.auxA : ℝ) := by
            exact_mod_cast sum_multiDeg (m + 1) st.auxA
          rw [← hdeg_sum]
          calc ∑ v : V, (multiDeg (m + 1) st.auxA v : ℝ)
              ≤ ∑ _v : V, (2 * satThresh r w K τ 1) :=
                sum_le_sum fun v _ ↦ by
                  have hc := hinv.codeg_le {v} (by simp) (by simp; omega)
                  rw [card_singleton] at hc
                  exact hc
            _ = (Fintype.card V : ℝ) * (2 * satThresh r w K τ 1) := by
                rw [sum_const, card_univ, nsmul_eq_mul]
            _ = 2 * K * τ * (multiEdges r w : ℝ) := by
                unfold satThresh; rw [pow_one]; field_simp [hVpos.ne']
        have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
        have hS1_eq : (#S₁ : ℝ) * ((r : ℝ) / 2 * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) ≤
            (multiEdges (m + 1) st.auxA : ℝ) := by
          simpa [r] using hinv.S_card_le
        have hcomb : (#S₁ : ℝ) * (multiEdges r w : ℝ) / (Fintype.card V : ℝ) ≤
            2 * K * τ * (multiEdges r w : ℝ) := by
          have hstep1 : (#S₁ : ℝ) * (multiEdges r w : ℝ) / (Fintype.card V : ℝ) ≤
              (#S₁ : ℝ) * ((r : ℝ) / 2 * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) := by
            have : (1 : ℝ) ≤ (r : ℝ) / 2 := by linarith
            have hnn : 0 ≤ (#S₁ : ℝ) * (multiEdges r w : ℝ) / (Fintype.card V : ℝ) := by positivity
            calc (#S₁ : ℝ) * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)
                = 1 * ((#S₁ : ℝ) * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) := (one_mul _).symm
              _ ≤ ((r : ℝ) / 2) * ((#S₁ : ℝ) * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) :=
                  mul_le_mul_of_nonneg_right this hnn
              _ = (#S₁ : ℝ) * ((r : ℝ) / 2 * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) := by ring
          have hstep2 : (multiEdges (m + 1) st.auxA : ℝ) ≤
              ((m + 1 : ℕ) : ℝ) * (multiEdges (m + 1) st.auxA : ℝ) :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) hm1_ge1
          linarith
        have hmulV := mul_le_mul_of_nonneg_right hcomb hVpos.le
        rw [div_mul_cancel₀ _ hVpos.ne'] at hmulV
        exact le_of_mul_le_mul_right (by linarith) hwpos
      by_cases hcond : 0 < multiEdges (m + 1) st.auxA ∧
          MultiCodegreeBounded (m + 1) st.auxA K' τ
      · have hP_eq : P I = (S₁ ∪ ((hrec st.auxA hτ0 hτ1 hcond.1 hcond.2).choose I).1,
            ((hrec st.auxA hτ0 hτ1 hcond.1 hcond.2).choose I).2) := by
          change (S₁ ∪ (P₂ st I).1, (P₂ st I).2) = _
          dsimp only [P₂]; rw [dite_eq_left_of_eq_true (eq_true hcond)]
        rw [hP_eq]
        have hspec := (hrec st.auxA hτ0 hτ1 hcond.1 hcond.2).choose_spec.2 I hinv.auxA_indep
        refine ⟨union_subset hinv.S_sub_I hspec.1, ?_, hspec.2.2.1, ?_⟩
        · calc (#(S₁ ∪ ((hrec st.auxA hτ0 hτ1 hcond.1 hcond.2).choose I).1) : ℝ)
              ≤ (#S₁ : ℝ) + (#(((hrec st.auxA hτ0 hτ1 hcond.1 hcond.2).choose I).1) : ℝ) := by
                exact_mod_cast card_union_le _ _
            _ ≤ 2 * K * τ * (Fintype.card V : ℝ) + C' * τ * (Fintype.card V : ℝ) :=
                add_le_add hS₁_card hspec.2.1
            _ = C * τ * (Fintype.card V : ℝ) := by dsimp only [C]; ring
        · exact hspec.2.2.2.trans (mul_le_mul_of_nonneg_right
            (sub_le_sub_left (min_le_right _ _) 1) (Nat.cast_nonneg _))
      · have hA_small : (multiEdges (m + 1) st.auxA : ℝ) <
            (τ / (4 * (2 : ℝ) ^ r)) * (multiEdges r w : ℝ) := by
          by_contra hge
          push Not at hge
          have hA_pos : 0 < multiEdges (m + 1) st.auxA := by
            have hposR : (0 : ℝ) < (multiEdges (m + 1) st.auxA : ℝ) :=
              lt_of_lt_of_le (by positivity) hge
            exact_mod_cast hposR
          have hA_bdd : MultiCodegreeBounded (m + 1) st.auxA K' τ := by
            intro ℓ hℓ1 hℓ2 T hT
            have hc := hinv.codeg_le T (hT ▸ hℓ1) (hT ▸ hℓ2)
            rw [hT] at hc
            have hmulV := mul_le_mul_of_nonneg_right hc hVpos.le
            have hsatV : 2 * satThresh r w K τ ℓ * (Fintype.card V : ℝ) =
                2 * K * τ ^ ℓ * (multiEdges r w : ℝ) := by
              unfold satThresh; field_simp [hVpos.ne']
            rw [hsatV] at hmulV
            have hpow : τ ^ ℓ = τ ^ (ℓ - 1) * τ := by rw [← pow_succ, Nat.sub_add_cancel hℓ1]
            have hK'eq : 2 * K * τ ^ ℓ * (multiEdges r w : ℝ) =
                K' * τ ^ (ℓ - 1) * ((τ / (4 * (2 : ℝ) ^ r)) * (multiEdges r w : ℝ)) := by
              rw [hpow]; dsimp only [K']; field_simp; ring
            rw [hK'eq] at hmulV
            exact hmulV.trans (mul_le_mul_of_nonneg_left hge (by positivity))
          exact hcond ⟨hA_pos, hA_bdd⟩
        have hP_eq : P I = (S₁, univ \ st.disc) := by
          change (S₁ ∪ (P₂ st I).1, (P₂ st I).2) = _
          dsimp only [P₂]; rw [dite_eq_right_of_eq_false (eq_false hcond), union_empty]
        rw [hP_eq]
        have hterm2 : ((2 : ℝ) ^ r / τ) * (multiEdges (m + 1) st.auxA : ℝ) <
            (1 / 4 : ℝ) * (multiEdges r w : ℝ) := by
          have hmul := mul_lt_mul_of_pos_left hA_small (by positivity : 0 < (2 : ℝ) ^ r / τ)
          have hsimp : (2 : ℝ) ^ r / τ * (τ / (4 * (2 : ℝ) ^ r) * (multiEdges r w : ℝ)) =
              (1 / 4 : ℝ) * (multiEdges r w : ℝ) := by
            field_simp [hτ0.ne']
          rwa [hsimp] at hmul
        have hdisc_ge : (Fintype.card V : ℝ) / (4 * K) ≤ (#st.disc : ℝ) := by
          have h1 : (1 / 4 : ℝ) * (multiEdges r w : ℝ) ≤
              (#st.disc : ℝ) * (K * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) := by
            have hdel' : (1 / 2 : ℝ) * (multiEdges r w : ℝ) ≤
                (#st.disc : ℝ) * (K * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) +
                  ((2 : ℝ) ^ r / τ) * (multiEdges (m + 1) st.auxA : ℝ) := by
              simpa [r] using hdel
            linarith
          rw [div_le_iff₀ (by positivity)]
          have h2 := mul_le_mul_of_nonneg_right h1 hVpos.le
          have hsimp : (#st.disc : ℝ) * (K * (multiEdges r w : ℝ) / (Fintype.card V : ℝ)) *
              (Fintype.card V : ℝ) = ((#st.disc : ℝ) * K) * (multiEdges r w : ℝ) := by
            field_simp [hVpos.ne']
          rw [hsimp] at h2
          exact le_of_mul_le_mul_right (by linarith) hwpos
        have hcomp : (#st.disc : ℝ) + (#(univ \ st.disc) : ℝ) = (Fintype.card V : ℝ) := by
          have := card_sdiff_add_card_eq_card (subset_univ st.disc)
          rw [card_univ] at this
          have hR : (#(univ \ st.disc) : ℝ) + (#st.disc : ℝ) = (Fintype.card V : ℝ) := by
            exact_mod_cast this
          linarith
        have hδ_le : δ ≤ 1 / (4 * K) := (min_le_left _ _).trans
          (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
        refine ⟨hinv.S_sub_I, hS₁_card.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hτ0.le)
            (Nat.cast_nonneg _)),
          subset_sdiff.mpr ⟨subset_univ I, hinv.disc_disj.symm⟩, ?_⟩
        have hsub : (#(univ \ st.disc) : ℝ) ≤ (1 - 1 / (4 * K)) * (Fintype.card V : ℝ) := by
          have : (1 - 1 / (4 * K)) * (Fintype.card V : ℝ) =
              (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (4 * K) := by ring
          linarith
        exact hsub.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hδ_le 1) (Nat.cast_nonneg _))

private def inducedWeight {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) (e : Finset ↥U) : ℕ :=
  if e.map (Function.Embedding.subtype _) ∈ H.edges then 1 else 0

private lemma multiEdges_inducedWeight {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) :
    multiEdges r (inducedWeight H U) = #(H.induce U).edges := by
  unfold multiEdges inducedWeight
  rw [sum_boole, Nat.cast_id]
  refine card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨_, heH⟩
    refine mem_induce_edges_iff.mpr ⟨heH, fun v hv ↦ ?_⟩
    rcases mem_map.mp hv with ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  · intro _ _ _ _ hEq
    exact Finset.map_injective (Function.Embedding.subtype _) hEq
  · intro e he
    rcases mem_induce_edges_iff.mp he with ⟨heH, heU⟩
    let e' : Finset ↥U := U.attach.filter fun x ↦ x.1 ∈ e
    have hmap : e'.map (Function.Embedding.subtype _) = e := by
      ext v; simp only [e', mem_map, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right, mem_filter, mem_attach, true_and]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨heU hv, hv⟩⟩
    refine ⟨e', mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, hmap ▸ heH⟩, hmap⟩
    rw [← card_map (Function.Embedding.subtype _), hmap, H.edge_card e heH]

private lemma multiCodegree_inducedWeight_le {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) (T : Finset ↥U) :
    multiCodegree r (inducedWeight H U) T ≤ H.codegree (T.map (Function.Embedding.subtype _)) := by
  unfold multiCodegree inducedWeight
  rw [sum_boole, Nat.cast_id, codegree_def]
  refine card_le_card_of_injOn (fun e ↦ e.map (Function.Embedding.subtype _)) ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨he1, heH⟩
    rcases mem_filter.mp he1 with ⟨_, hTe⟩
    exact mem_filter.mpr ⟨heH, map_subset_map.mpr hTe⟩
  · intro _ _ _ _ hEq
    exact Finset.map_injective (Function.Embedding.subtype _) hEq

private lemma multiWeakIndep_inducedWeight {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {U I : Finset V} (hI : H.IsWeakIndep I) :
    MultiWeakIndep r (inducedWeight H U) (U.attach.filter fun x ↦ x.1 ∈ I) := by
  intro e _ heI
  unfold inducedWeight
  split_ifs with heH
  · exfalso
    refine isWeakIndep_iff.mp hI (e.map (Function.Embedding.subtype _)) heH fun v hv ↦ ?_
    rcases mem_map.mp hv with ⟨x, hxe, rfl⟩
    exact (mem_filter.mp (heI hxe)).2
  · rfl

private lemma isSandwich_lift {V : Type*} [DecidableEq V] (U : Finset V)
    {P : Finset ↥U → Finset ↥U × Finset ↥U} (hP : IsSandwich P) :
    IsSandwich (fun X : Finset V ↦
      let res := P (U.attach.filter fun x ↦ x.1 ∈ X)
      (res.1.map (Function.Embedding.subtype _), res.2.map (Function.Embedding.subtype _))) := by
  intro I X hsub hXI
  dsimp only at hsub ⊢
  have h1 : (P (U.attach.filter fun x ↦ x.1 ∈ I)).1 ⊆ U.attach.filter fun x ↦ x.1 ∈ X := by
    intro x hx
    exact mem_filter.mpr ⟨mem_attach _ _, hsub (mem_map.mpr ⟨x, hx, rfl⟩)⟩
  have h2 : (U.attach.filter fun x ↦ x.1 ∈ X) ⊆ U.attach.filter fun x ↦ x.1 ∈ I :=
    fun x hx ↦ mem_filter.mpr ⟨mem_attach _ _, hXI (mem_filter.mp hx).2⟩
  rw [hP _ _ h1 h2]

private noncomputable def iterShrink {V : Type*} [Fintype V] [DecidableEq V]
    (step : Finset V → Finset V → Finset V × Finset V) :
    ℕ → Finset V → Finset V × Finset V
  | 0, _ => (∅, univ)
  | t + 1, X =>
    let p₁ := iterShrink step t X
    let p₂ := step p₁.2 X
    (p₁.1 ∪ p₂.1, p₂.2)

private lemma isSandwich_iterShrink {V : Type*} [Fintype V] [DecidableEq V]
    (step : Finset V → Finset V → Finset V × Finset V)
    (hstep : ∀ U, IsSandwich (step U)) (t : ℕ) :
    IsSandwich (iterShrink step t) := by
  induction t with
  | zero => exact isSandwich_const _
  | succ t ih => exact isSandwich_comp ih hstep

/-- **Balogh–Morris–Samotij Hypergraph Container Theorem (under standard Lean axioms)**: for every
uniformity
`r ≥ 1` and constants `K > 0`, `ε > 0`, there exists `C > 0` such that every `(K, τ)`-codegree
bounded `r`-uniform hypergraph `H` on a finite vertex type `V` (`0 < τ ≤ 1`) admits a fingerprint
map `f : Finset V → Finset V` and a container map `g : Finset V → Finset V` such that every
weak independent set `I` of `H` satisfies `f I ⊆ I`, `#(f I) ≤ C * τ * |V|`, `I ⊆ g (f I)`, and
`#(H.induce (g (f I))).edges ≤ ε * #H.edges`. -/
theorem bms_hypergraph_container.{u} {r : ℕ} (hr : 1 ≤ r)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → τ ≤ 1 →
        (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
          (H.codegree T : ℝ) * (Fintype.card V : ℝ) ≤ K * τ ^ (ℓ - 1) * (#H.edges : ℝ)) →
        ∃ (f g : Finset V → Finset V),
          ∀ I : Finset V, H.IsWeakIndep I →
            f I ⊆ I ∧
            (#(f I) : ℝ) ≤ C * τ * (Fintype.card V : ℝ) ∧
            I ⊆ g (f I) ∧
            (#(H.induce (g (f I))).edges : ℝ) ≤ ε * (#H.edges : ℝ) := by
  have hKε : 0 < K / ε := div_pos hK hε
  obtain ⟨δ, C₀, hδ0, hδ1, hC₀0, hshrink⟩ := bms_vertex_shrink.{u} r hr hKε
  have hratio_pos : 0 < ε * (r : ℝ) / K := by
    have hrp : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one hratio_pos (show 1 - δ < 1 by linarith)
  let C : ℝ := (T : ℝ) * C₀ + 1
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun {V} _ _ H {τ} hτ0 hτ1 hbdd ↦ ?_⟩
  by_cases hH0 : #H.edges = 0
  · refine ⟨fun _ ↦ ∅, fun _ ↦ univ, fun I _ ↦
      ⟨empty_subset _, by simp only [card_empty, Nat.cast_zero]; positivity,
      subset_univ _, ?_⟩⟩
    rw [induce_univ, hH0, Nat.cast_zero, mul_zero]
  · have hHpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH0)
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero hH0)
      obtain ⟨v, _⟩ := card_pos.mp (by rw [H.edge_card e he]; omega : 0 < #e)
      exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)
    classical
    have hposU : ∀ U : Finset V, ε * (#H.edges : ℝ) < (#(H.induce U).edges : ℝ) →
        0 < multiEdges r (inducedWeight H U) := fun U hU ↦ by
      rw [multiEdges_inducedWeight]
      have : (0 : ℝ) < (#(H.induce U).edges : ℝ) := lt_trans (by positivity) hU
      exact_mod_cast this
    have hbddU : ∀ U : Finset V, ε * (#H.edges : ℝ) < (#(H.induce U).edges : ℝ) →
        MultiCodegreeBounded r (inducedWeight H U) (K / ε) τ := fun U hU ↦ by
      intro ℓ hℓ1 hℓ2 T' hT'
      rw [Fintype.card_coe, multiEdges_inducedWeight]
      have h1 : (multiCodegree r (inducedWeight H U) T' : ℝ) * (#U : ℝ) ≤
          (H.codegree (T'.map (Function.Embedding.subtype _)) : ℝ) * (Fintype.card V : ℝ) :=
        mul_le_mul (Nat.cast_le.mpr (multiCodegree_inducedWeight_le H U T'))
          (Nat.cast_le.mpr (card_le_univ U)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h2 := hbdd ℓ hℓ1 hℓ2 (T'.map (Function.Embedding.subtype _)) (by simpa using hT')
      have h3 : (#H.edges : ℝ) ≤ (#(H.induce U).edges : ℝ) / ε :=
        (le_div_iff₀ hε).mpr (by linarith)
      exact (h1.trans h2).trans <| (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq
        (by ring)
    let step : Finset V → Finset V → Finset V × Finset V := fun U ↦
      if hU : ε * (#H.edges : ℝ) < (#(H.induce U).edges : ℝ) then
        let P_U := (hshrink (inducedWeight H U) hτ0 hτ1 (hposU U hU) (hbddU U hU)).choose
        fun X ↦
          let res := P_U (U.attach.filter fun x ↦ x.1 ∈ X)
          (res.1.map (Function.Embedding.subtype _), res.2.map (Function.Embedding.subtype _))
      else
        fun _ ↦ (∅, U)
    have hstep_sand : ∀ U, IsSandwich (step U) := fun U ↦ by
      dsimp only [step]
      split_ifs with hU
      · exact isSandwich_lift U
          (hshrink (inducedWeight H U) hτ0 hτ1 (hposU U hU) (hbddU U hU)).choose_spec.1
      · exact isSandwich_const U
    let P := iterShrink step T
    have hP_sand : IsSandwich P := isSandwich_iterShrink step hstep_sand T
    have hinv : ∀ I : Finset V, H.IsWeakIndep I → ∀ t : ℕ,
        let res := iterShrink step t I
        res.1 ⊆ I ∧
        (#res.1 : ℝ) ≤ (t : ℝ) * C₀ * τ * (Fintype.card V : ℝ) ∧
        I ⊆ res.2 ∧
        ((#(H.induce res.2).edges : ℝ) ≤ ε * (#H.edges : ℝ) ∨
          (#res.2 : ℝ) ≤ (1 - δ) ^ t * (Fintype.card V : ℝ)) := by
      intro I hI t
      induction t with
      | zero =>
        simp only [iterShrink, card_empty, Nat.cast_zero, zero_mul, pow_zero, one_mul, card_univ,
          empty_subset, subset_univ, le_refl, or_true, and_self]
      | succ t iht =>
        dsimp only [iterShrink] at iht ⊢
        set res := iterShrink step t I
        rcases iht with ⟨hSsub, hScard, hIU, hsz⟩
        dsimp only [step]
        split_ifs with hU
        · dsimp only
          rcases (hshrink (inducedWeight H res.2) hτ0 hτ1 (hposU res.2 hU)
            (hbddU res.2 hU)).choose_spec.2
            (res.2.attach.filter fun x ↦ x.1 ∈ I) (multiWeakIndep_inducedWeight hI) with
            ⟨hsp1, hsp2, hsp3, hsp4⟩
          have hsp2' := hsp2.trans_eq (by rw [Fintype.card_coe])
          have hsp4' := hsp4.trans_eq (by rw [Fintype.card_coe])
          have hsub1 : ((hshrink (inducedWeight H res.2) hτ0 hτ1 (hposU res.2 hU)
              (hbddU res.2 hU)).choose
              (res.2.attach.filter fun x ↦ x.1 ∈ I)).1.map (Function.Embedding.subtype _) ⊆ I := by
            intro v hv
            rcases mem_map.mp hv with ⟨x, hx, rfl⟩
            exact (mem_filter.mp (hsp1 hx)).2
          have hI_in2 : I ⊆ ((hshrink (inducedWeight H res.2) hτ0 hτ1 (hposU res.2 hU)
              (hbddU res.2 hU)).choose
              (res.2.attach.filter fun x ↦ x.1 ∈ I)).2.map (Function.Embedding.subtype _) := by
            intro v hv
            exact mem_map.mpr ⟨⟨v, hIU hv⟩,
              hsp3 (mem_filter.mpr ⟨mem_attach _ _, hv⟩), rfl⟩
          have hU_le : (#res.2 : ℝ) ≤ (1 - δ) ^ t * (Fintype.card V : ℝ) :=
            hsz.resolve_left (not_le.mpr hU)
          refine ⟨union_subset hSsub hsub1, ?_, hI_in2, Or.inr ?_⟩
          · calc (#(res.1 ∪ ((hshrink (inducedWeight H res.2) hτ0 hτ1 (hposU res.2 hU)
                    (hbddU res.2 hU)).choose
                    (res.2.attach.filter fun x ↦ x.1 ∈ I)).1.map
                    (Function.Embedding.subtype _)) : ℝ)
                ≤ (#res.1 : ℝ) + (#(((hshrink (inducedWeight H res.2) hτ0 hτ1 (hposU res.2 hU)
                    (hbddU res.2 hU)).choose
                    (res.2.attach.filter fun x ↦ x.1 ∈ I)).1.map
                    (Function.Embedding.subtype _)) : ℝ) := by
                  exact_mod_cast card_union_le _ _
              _ ≤ (t : ℝ) * C₀ * τ * (Fintype.card V : ℝ) +
                    C₀ * τ * (#res.2 : ℝ) := by
                  rw [card_map]; exact add_le_add hScard hsp2'
              _ ≤ (t : ℝ) * C₀ * τ * (Fintype.card V : ℝ) +
                    C₀ * τ * (Fintype.card V : ℝ) :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left
                    (Nat.cast_le.mpr (card_le_univ res.2)) (by positivity))
              _ = ((t + 1 : ℕ) : ℝ) * C₀ * τ * (Fintype.card V : ℝ) := by push_cast; ring
          · rw [card_map]
            calc (#((hshrink (inducedWeight H res.2) hτ0 hτ1 (hposU res.2 hU)
                    (hbddU res.2 hU)).choose
                    (res.2.attach.filter fun x ↦ x.1 ∈ I)).2 : ℝ)
                ≤ (1 - δ) * (#res.2 : ℝ) := hsp4'
              _ ≤ (1 - δ) * ((1 - δ) ^ t * (Fintype.card V : ℝ)) :=
                  mul_le_mul_of_nonneg_left hU_le (by linarith)
              _ = (1 - δ) ^ (t + 1) * (Fintype.card V : ℝ) := by rw [pow_succ', mul_assoc]
        · push Not at hU
          simp only [union_empty]
          refine ⟨hSsub, hScard.trans ?_, hIU, Or.inl hU⟩
          have hstep_nn : 0 ≤ C₀ * τ * (Fintype.card V : ℝ) := by positivity
          have : ((t + 1 : ℕ) : ℝ) * C₀ * τ * (Fintype.card V : ℝ) =
              (t : ℝ) * C₀ * τ * (Fintype.card V : ℝ) + C₀ * τ * (Fintype.card V : ℝ) := by
            push_cast; ring
          linarith
    refine ⟨fun I ↦ (P I).1, fun S ↦ (P S).2, fun I hI ↦ ?_⟩
    rcases hinv I hI T with ⟨hSsub, hScard, hIC, hdone⟩
    have hg_eq : (P (P I).1).2 = (P I).2 := congrArg Prod.snd (hP_sand I (P I).1 Subset.rfl hSsub)
    dsimp only
    rw [hg_eq]
    refine ⟨hSsub, hScard.trans ?_, hIC, ?_⟩
    · have hnn : 0 ≤ τ * (Fintype.card V : ℝ) := by positivity
      dsimp only [C]; nlinarith
    · rcases hdone with hle | hcard
      · exact hle
      · have hhand : (r : ℝ) * (#(H.induce (P I).2).edges : ℝ) ≤
            (#(P I).2 : ℝ) * (K * (#H.edges : ℝ) / (Fintype.card V : ℝ)) := by
          have hsum_nat : r * #(H.induce (P I).2).edges =
              ∑ v ∈ (P I).2, (H.induce (P I).2).degree v := by
            rw [← (H.induce (P I).2).sum_degree_eq_mul_card_edges]
            symm
            refine sum_subset (subset_univ _) fun v _ hvnot ↦ ?_
            rw [degree_def, incEdges_def, card_eq_zero, eq_empty_iff_forall_notMem]
            intro e he
            exact hvnot ((mem_induce_edges_iff.mp (mem_filter.mp he).1).2 (mem_filter.mp he).2)
          have hsum_R : (r : ℝ) * (#(H.induce (P I).2).edges : ℝ) =
              ∑ v ∈ (P I).2, ((H.induce (P I).2).degree v : ℝ) := by
            exact_mod_cast hsum_nat
          rw [hsum_R]
          calc ∑ v ∈ (P I).2, ((H.induce (P I).2).degree v : ℝ)
              ≤ ∑ _v ∈ (P I).2, (K * (#H.edges : ℝ) / (Fintype.card V : ℝ)) :=
                sum_le_sum fun v _ ↦ by
                  have hd_le : (H.induce (P I).2).degree v ≤ H.codegree {v} := by
                    rw [degree_def, incEdges_def, codegree_def]
                    exact card_le_card fun e he ↦ mem_filter.mpr
                      ⟨(mem_induce_edges_iff.mp (mem_filter.mp he).1).1,
                        singleton_subset_iff.mpr (mem_filter.mp he).2⟩
                  have h1 := hbdd 1 le_rfl hr {v} (card_singleton v)
                  rw [Nat.sub_self, pow_zero, mul_one] at h1
                  exact (Nat.cast_le.mpr hd_le).trans ((le_div_iff₀ hVpos).mpr h1)
            _ = (#(P I).2 : ℝ) * (K * (#H.edges : ℝ) / (Fintype.card V : ℝ)) := by
                rw [sum_const, nsmul_eq_mul]
        have hrp : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep1 : (r : ℝ) * (#(H.induce (P I).2).edges : ℝ) ≤
            (1 - δ) ^ T * K * (#H.edges : ℝ) := by
          refine hhand.trans <|
            (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
          field_simp [hVpos.ne']
        have hstep2 : (1 - δ) ^ T * K ≤ ε * (r : ℝ) :=
          ((lt_div_iff₀ hK).mp hT).le
        have hstep3 : (r : ℝ) * (#(H.induce (P I).2).edges : ℝ) ≤
            (r : ℝ) * (ε * (#H.edges : ℝ)) := by
          calc (r : ℝ) * (#(H.induce (P I).2).edges : ℝ)
              ≤ (1 - δ) ^ T * K * (#H.edges : ℝ) := hstep1
            _ ≤ (ε * (r : ℝ)) * (#H.edges : ℝ) :=
                mul_le_mul_of_nonneg_right hstep2 hHpos.le
            _ = (r : ℝ) * (ε * (#H.edges : ℝ)) := by ring
        exact le_of_mul_le_mul_left hstep3 hrp

end BMSContainer

end TauCeti.UniformHypergraph
