module

public import PaperLib.Combinatorics.Hypergraph.SemiAlgebraicRamsey

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher-Uniformity Stepping-Up for Semi-Algebraic Hypergraphs

This module develops the Erdős–Hajnal higher-uniformity stepping-up construction (`r ≥ 3`) for
uniform hypergraphs on `TauCeti.UniformHypergraph` together with its algebraic preservation
theorem and sharpness witnesses:

1. **Higher-uniformity stepping-up (`stepUpHighEdgePred`, `stepUpHigh`)**: given an `r`-uniform
   hypergraph `H` on a finite linear order `I`, `stepUpHigh H` is the `(r + 1)`-uniform
   hypergraph on `Lex (I → Fin 2)` whose edges on sorted `(r + 1)`-tuples `α_0 < ... < α_r`
   agree with `H` when the consecutive first-differences `δ_i = δ(α_i, α_{i+1})` are monotone
   and depend on `δ_0 < δ_1` when `δ` is non-monotone.
2. **Combinatorial stepping-up bounds (`cliqueNum_stepUpHigh_le`, `indepNum_stepUpHigh_le`)**:
   `(stepUpHigh H).cliqueNum ≤ 2 * H.cliqueNum + (r - 3)` and
   `(stepUpHigh H).indepNum ≤ 2 * H.indepNum + (r - 3)` for every `3 ≤ r`.
3. **Algebraic preservation (`IsSemiAlgOrder.stepUpHigh`, `IsSemiAlg.stepUpHigh`)**: if `H` on
   `Fin N` satisfies `IsSemiAlgOrder d D m`, then `stepUpHigh H` satisfies
   `IsSemiAlgOrder (d + 1) (max (2 * r * D) 1) (4 * m + (r - 1))` on `Lex (Fin N → Fin 2)`.
4. **Sharpness witnesses (`exists_nontrivial_stepUpHigh_witnesses`)** on `Fin 3` at `r = 3`.

## Main declarations

- `TauCeti.UniformHypergraph.stepUpHighEdgePred`, `TauCeti.UniformHypergraph.stepUpHigh`,
  `TauCeti.UniformHypergraph.mem_stepUpHigh_edges_of_card`,
  `TauCeti.UniformHypergraph.image_mem_stepUpHigh_edges_of_strictMono`
- `TauCeti.UniformHypergraph.cliqueNum_stepUpHigh_le`,
  `TauCeti.UniformHypergraph.indepNum_stepUpHigh_le`
- `TauCeti.UniformHypergraph.IsSemiAlgOrder.stepUpHigh`,
  `TauCeti.UniformHypergraph.IsSemiAlg.stepUpHigh`
- `TauCeti.UniformHypergraph.exists_nontrivial_stepUpHigh_witnesses`
-/

@[expose] public section

open Finset MvPolynomial SignType

namespace TauCeti.UniformHypergraph

section StepUpHigh

variable {r d D m N : ℕ} {I : Type*}

/-- Edge predicate for `stepUpHigh H` on an `(r + 1)`-element subset `e ⊆ Lex (I → Fin 2)`. -/
def stepUpHighEdgePred [Fintype I] [LinearOrder I] (H : UniformHypergraph r I)
    (e : Finset (Lex (I → Fin 2))) (he : #e = r + 1) : Prop :=
  let emb := e.orderEmbOfFin he
  let δ : Fin r → I := fun i ↦ Pi.firstDiff (emb.strictMono i.castSucc_lt_succ).ne
  ((StrictMono δ ∨ StrictAnti δ) ∧ (univ.image δ) ∈ H.edges) ∨
    (¬ (StrictMono δ ∨ StrictAnti δ) ∧ ∃ h : 1 < r, δ ⟨0, by omega⟩ < δ ⟨1, h⟩)

/-- The **Erdős–Hajnal higher-uniformity stepping-up operator** `stepUpHigh H`. -/
noncomputable def stepUpHigh [Fintype I] [LinearOrder I] (H : UniformHypergraph r I) :
    UniformHypergraph (r + 1) (Lex (I → Fin 2)) :=
  { edges := (@Finset.filter
        {e : Finset (Lex (I → Fin 2)) // e ∈ (univ : Finset _).powersetCard (r + 1)}
        (fun e ↦ H.stepUpHighEdgePred e.1 (mem_powersetCard.mp e.2).2)
        (Classical.decPred _) (univ.powersetCard (r + 1)).attach).map
          (Function.Embedding.subtype _)
    edge_card := fun _ he ↦ by
      rcases mem_map.mp he with ⟨⟨_, hf⟩, -, rfl⟩; exact (mem_powersetCard.mp hf).2 }

lemma stepUpHigh_def [Fintype I] [LinearOrder I] (H : UniformHypergraph r I) :
    H.stepUpHigh = ⟨(@Finset.filter
        {e : Finset (Lex (I → Fin 2)) // e ∈ (univ : Finset _).powersetCard (r + 1)}
        (fun e ↦ H.stepUpHighEdgePred e.1 (mem_powersetCard.mp e.2).2)
        (Classical.decPred _) (univ.powersetCard (r + 1)).attach).map
          (Function.Embedding.subtype _),
      fun _ he ↦ by
        rcases mem_map.mp he with ⟨⟨_, hf⟩, -, rfl⟩; exact (mem_powersetCard.mp hf).2⟩ := rfl

lemma mem_stepUpHigh_edges_of_card [Fintype I] [LinearOrder I] {H : UniformHypergraph r I}
    {e : Finset (Lex (I → Fin 2))} (he : #e = r + 1) :
    e ∈ H.stepUpHigh.edges ↔ H.stepUpHighEdgePred e he := by
  simp only [stepUpHigh, mem_map, mem_filter, mem_attach, true_and,
    Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hp, h⟩ ↦ h ▸ hp,
    fun hp ↦ ⟨e, mem_powersetCard.mpr ⟨subset_univ e, he⟩, hp, rfl⟩⟩

@[simp, grind =] theorem image_mem_stepUpHigh_edges_of_strictMono [Fintype I] [LinearOrder I]
    {H : UniformHypergraph r I} {v : Fin (r + 1) → Lex (I → Fin 2)} (hv : StrictMono v) :
    univ.image v ∈ H.stepUpHigh.edges ↔
      let δ : Fin r → I := fun i ↦ Pi.firstDiff (hv i.castSucc_lt_succ).ne
      ((StrictMono δ ∨ StrictAnti δ) ∧ (univ.image δ) ∈ H.edges) ∨
        (¬ (StrictMono δ ∨ StrictAnti δ) ∧ ∃ h : 1 < r, δ ⟨0, by omega⟩ < δ ⟨1, h⟩) := by
  have hcard : #(univ.image v) = r + 1 := by
    rw [card_image_of_injective univ hv.injective, card_fin]
  rw [mem_stepUpHigh_edges_of_card hcard]
  have hemb : ((univ.image v).orderEmbOfFin hcard : Fin (r + 1) → Lex (I → Fin 2)) = v :=
    (orderEmbOfFin_unique hcard (fun i ↦ mem_image_of_mem v (mem_univ i)) hv).symm
  dsimp only [stepUpHighEdgePred]
  have hδ : (fun i : Fin r ↦
      Pi.firstDiff (((univ.image v).orderEmbOfFin hcard).strictMono i.castSucc_lt_succ).ne) =
      (fun i : Fin r ↦ Pi.firstDiff (hv i.castSucc_lt_succ).ne) := funext fun i ↦ by
    rw [Pi.firstDiff_eq_iff, congrFun hemb i.castSucc, congrFun hemb i.succ]
    exact ⟨fun j hj ↦ Pi.ofLex_eq_of_lt_firstDiff _ hj, Pi.ofLex_ne_firstDiff _⟩
  exact iff_of_eq (congrArg (fun d : Fin r → I ↦
    ((StrictMono d ∨ StrictAnti d) ∧ (univ.image d) ∈ H.edges) ∨
      (¬ (StrictMono d ∨ StrictAnti d) ∧ ∃ h : 1 < r, d ⟨0, by omega⟩ < d ⟨1, h⟩)) hδ)

private lemma strictMono_fin_iff_adj {k : ℕ} {α : Type*} [LinearOrder α] {f : Fin k → α} :
    (∀ a : Fin (k - 1), f ⟨a.1, by omega⟩ < f ⟨a.1 + 1, by omega⟩) ↔ StrictMono f := by
  refine ⟨fun h a b hab ↦ ?_, fun h a ↦ h (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.1))⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show a.1 < b.1 from hab)
  suffices h' : ∀ d' a', (ha' : a' + (d' + 1) < k) → f ⟨a', by omega⟩ < f ⟨a' + (d' + 1), ha'⟩ by
    have h0 := h' d a.1 (by omega)
    rwa [show (⟨a.1, by omega⟩ : Fin k) = a from Fin.ext rfl,
      show (⟨a.1 + (d + 1), by omega⟩ : Fin k) = b from Fin.ext hd.symm] at h0
  intro d'; induction d' with
  | zero => intro a' ha'; exact h ⟨a', by omega⟩
  | succ d' ih => intro a' ha'; exact (ih a' (by omega)).trans (h ⟨a' + (d' + 1), by omega⟩)

private lemma unimodal_of_no_local_min [LinearOrder I] {k : ℕ} (hk : 1 ≤ k) {δ : Fin k → I}
    (hadj : ∀ i : ℕ, (hi : i + 1 < k) → δ ⟨i, by omega⟩ ≠ δ ⟨i + 1, hi⟩)
    (hnomin : ∀ i : ℕ, (hi : i + 2 < k) →
      ¬ (δ ⟨i + 1, by omega⟩ < δ ⟨i, by omega⟩ ∧ δ ⟨i + 1, by omega⟩ < δ ⟨i + 2, hi⟩)) :
    ∃ p : Fin k, (∀ {a b : Fin k}, a < b → b ≤ p → δ a < δ b) ∧
      (∀ {a b : Fin k}, p ≤ a → a < b → δ b < δ a) := by
  classical
  let S : Finset (Fin k) := univ.filter fun j ↦ ∀ hj : j.1 + 1 < k, δ ⟨j.1 + 1, hj⟩ < δ j
  have hS_ne : S.Nonempty :=
    ⟨⟨k - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, fun h ↦ by dsimp at h; omega⟩⟩
  let p := S.min' hS_ne
  have hL : StrictMono (fun i : Fin (p.1 + 1) ↦ δ ⟨i.1, by omega⟩) :=
    strictMono_fin_iff_adj.mp fun i ↦ by
      have hnot : (⟨i.1, by omega⟩ : Fin k) ∉ S :=
        fun hm ↦ not_le_of_gt (by omega : i.1 < p.1) (S.min'_le _ hm)
      simp only [S, mem_filter, mem_univ, true_and, not_forall, not_lt] at hnot
      obtain ⟨hi1, hle⟩ := hnot; exact lt_of_le_of_ne hle (hadj i.1 hi1)
  have hdec : ∀ d : ℕ, (hi : p.1 + d + 1 < k) →
      δ ⟨p.1 + d + 1, hi⟩ < δ ⟨p.1 + d, by omega⟩ := fun d ↦ by
    induction d with
    | zero => intro hi; exact (mem_filter.mp (S.min'_mem hS_ne)).2 hi
    | succ d ih =>
      intro hi; rcases lt_or_gt_of_ne (hadj (p.1 + d + 1) hi) with hlt | hgt
      · exact absurd ⟨ih (by omega), hlt⟩ (hnomin (p.1 + d) hi)
      · exact hgt
  have hR : StrictMono (fun i : Fin (k - p.1) ↦ OrderDual.toDual (δ ⟨p.1 + i.1, by omega⟩)) :=
    strictMono_fin_iff_adj.mp fun i ↦ by
      have hs := hdec i.1 (by omega)
      rwa [show (⟨p.1 + i.1 + 1, by omega⟩ : Fin k) = ⟨p.1 + (i.1 + 1), by omega⟩ from
        Fin.ext (by dsimp only; omega)] at hs
  refine ⟨p, fun {a b} hab hbp ↦ ?_, fun {a b} hpa hab ↦ ?_⟩
  · simpa using hL (show (⟨a.1, by have : b.1 ≤ p.1 := hbp; omega⟩ : Fin (p.1 + 1)) <
      ⟨b.1, by have : b.1 ≤ p.1 := hbp; omega⟩ from hab)
  · have h := hR (show (⟨a.1 - p.1, by omega⟩ : Fin (k - p.1)) < ⟨b.1 - p.1, by omega⟩ by
      change a.1 - p.1 < b.1 - p.1; have : p.1 ≤ a.1 := hpa; have : a.1 < b.1 := hab; omega)
    change δ ⟨p.1 + (b.1 - p.1), by omega⟩ < δ ⟨p.1 + (a.1 - p.1), by omega⟩ at h
    rwa [show (⟨p.1 + (a.1 - p.1), by omega⟩ : Fin k) = a from
      Fin.ext (by have : p.1 ≤ a.1 := hpa; dsimp only; omega),
      show (⟨p.1 + (b.1 - p.1), by omega⟩ : Fin k) = b from
      Fin.ext (by have : p.1 ≤ a.1 := hpa; have : a.1 < b.1 := hab; dsimp only; omega)] at h

private lemma firstDiff_subseq_eq [Fintype I] [LinearOrder I] {t : ℕ}
    {α : Fin (t + 1) → Lex (I → Fin 2)} (hα : StrictMono α)
    {δ : Fin t → I} (hδ : ∀ i : Fin t, δ i = Pi.firstDiff (hα i.castSucc_lt_succ).ne)
    {a b : ℕ} (hab : a < b) (hbt : b ≤ t) {p : Fin t} (hpa : a ≤ p.1) (hpb : p.1 < b)
    (hmin : ∀ s : Fin t, a ≤ s.1 → s.1 < b → δ p ≤ δ s) :
    Pi.firstDiff (hα (Fin.mk_lt_mk.mpr hab : (⟨a, by omega⟩ : Fin (t + 1)) < ⟨b, by omega⟩)).ne =
      δ p := by
  rw [Pi.firstDiff_strictMono_eq_inf' hα hab hbt]
  exact le_antisymm (by rw [hδ p]; exact inf'_le _ (mem_attach _ ⟨p.1, mem_Ico.mpr ⟨hpa, hpb⟩⟩))
    (le_inf' _ _ fun ⟨s, hs⟩ _ ↦ by
      have hst : s < t := lt_of_lt_of_le (mem_Ico.mp hs).2 hbt
      rw [← hδ ⟨s, hst⟩]; exact hmin ⟨s, hst⟩ (mem_Ico.mp hs).1 (mem_Ico.mp hs).2)

private lemma firstDiff_congr_eq [Fintype I] [LinearOrder I]
    {a b a' b' : Lex (I → Fin 2)} (h : a ≠ b) (h' : a' ≠ b') (ha : a = a') (hb : b = b') :
    Pi.firstDiff h = Pi.firstDiff h' := by subst ha; subst hb; rfl

private lemma stepUpHigh_of_mono_segment [Fintype I] [LinearOrder I] (hr : 1 ≤ r)
    {H : UniformHypergraph r I} {t : ℕ} {α : Fin (t + 1) → Lex (I → Fin 2)} (hα : StrictMono α)
    {δ : Fin t → I} (hδ : ∀ i : Fin t, δ i = Pi.firstDiff (hα i.castSucc_lt_succ).ne)
    {J : Finset (Fin t)} (inc : Bool)
    (hJ : ∀ ⦃a b : Fin t⦄, a ∈ J → b ∈ J → a < b → if inc then δ a < δ b else δ b < δ a)
    (hJconv : ∀ ⦃a b s : Fin t⦄, a ∈ J → b ∈ J →
      (if inc then a ≤ s ∧ s < b → δ a ≤ δ s else a < s ∧ s ≤ b → δ b ≤ δ s))
    {e : Finset I} (he : #e = r) (heJ : e ⊆ J.image δ) :
    ∃ f : Finset (Lex (I → Fin 2)),
      f ⊆ univ.image α ∧ #f = r + 1 ∧ (f ∈ H.stepUpHigh.edges ↔ e ∈ H.edges) := by
  classical
  have hδ_inj : Set.InjOn δ J := fun a ha b hb hab ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have := hJ ha hb hlt; cases inc <;> simp_all
    · rfl
    · have := hJ hb ha hgt; cases inc <;> simp_all
  let J' : Finset (Fin t) := J.filter fun i ↦ δ i ∈ e
  have hJ'_img : J'.image δ = e := by
    ext y; simp only [J', mem_image, mem_filter]
    refine ⟨fun ⟨i, ⟨_, hy⟩, hiy⟩ ↦ hiy ▸ hy, fun hy ↦ ?_⟩
    obtain ⟨i, hiJ, rfl⟩ := mem_image.mp (heJ hy); exact ⟨i, ⟨hiJ, hy⟩, rfl⟩
  have hJ'_card : #J' = r := by
    rw [← card_image_of_injOn (hδ_inj.mono (filter_subset _ J)), hJ'_img, he]
  let idx := J'.orderEmbOfFin hJ'_card
  have hidx_mem : ∀ a : Fin r, idx a ∈ J := fun a ↦ (mem_filter.mp (orderEmbOfFin_mem J' _ a)).1
  let β : Fin (r + 1) → Lex (I → Fin 2) := fun i ↦
    if inc then
      if hi : i.1 < r then α (idx ⟨i.1, hi⟩).castSucc else α (idx ⟨r - 1, by omega⟩).succ
    else
      if hi : i.1 = 0 then α (idx ⟨0, by omega⟩).castSucc else α (idx ⟨i.1 - 1, by omega⟩).succ
  have hβ_mono : StrictMono β := fun a b hab ↦ by
    cases inc <;> dsimp only [β] <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      split_ifs with ha hb hb
    · omega
    · have hle : (idx ⟨0, by omega⟩).1 ≤ (idx ⟨b.1 - 1, by omega⟩).1 :=
        idx.monotone (show (⟨0, by omega⟩ : Fin r) ≤ ⟨b.1 - 1, by omega⟩ from Nat.zero_le _)
      exact hα (Fin.mk_lt_mk.mpr (by change (idx _).1 < (idx _).1 + 1; omega))
    · omega
    · have hlt := idx.strictMono (show (⟨a.1 - 1, by omega⟩ : Fin r) < ⟨b.1 - 1, by omega⟩ by
        change a.1 - 1 < b.1 - 1; omega)
      exact hα (Fin.mk_lt_mk.mpr (by change (idx _).1 + 1 < (idx _).1 + 1; omega))
    · exact hα (Fin.mk_lt_mk.mpr (idx.strictMono hab))
    · have hle : (idx ⟨a.1, ha⟩).1 ≤ (idx ⟨r - 1, by omega⟩).1 :=
        idx.monotone (show (⟨a.1, ha⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ by change a.1 ≤ r - 1; omega)
      exact hα (Fin.mk_lt_mk.mpr (by change (idx _).1 < (idx _).1 + 1; omega))
    · omega
    · omega
  have hβ_δ : ∀ a : Fin r, Pi.firstDiff (hβ_mono a.castSucc_lt_succ).ne = δ (idx a) := fun a ↦ by
    cases inc
    · by_cases ha0 : a.1 = 0
      · have h0 : a = ⟨0, by omega⟩ := Fin.ext ha0
        have hβ1 : β a.succ = α (idx a).succ := by
          simp only [β, Bool.false_eq_true, ↓reduceIte, Fin.val_succ, show a.1 + 1 ≠ 0 by omega,
            ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
        exact (firstDiff_congr_eq _ (hα (idx a).castSucc_lt_succ).ne (by simp [β, h0]) hβ1).trans
          (hδ (idx a)).symm
      · have hβ0 : β a.castSucc = α (idx ⟨a.1 - 1, by omega⟩).succ := by
          simp only [β, Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc, ha0, ↓reduceDIte]
        have hβ1 : β a.succ = α (idx a).succ := by
          simp only [β, Bool.false_eq_true, ↓reduceIte, Fin.val_succ, show a.1 + 1 ≠ 0 by omega,
            ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
        have hlt : idx ⟨a.1 - 1, by omega⟩ < idx a :=
          idx.strictMono (show (⟨a.1 - 1, by omega⟩ : Fin r) < a by change a.1 - 1 < a.1; omega)
        exact (firstDiff_congr_eq _ _ hβ0 hβ1).trans (firstDiff_subseq_eq hα hδ
          (a := (idx ⟨a.1 - 1, by omega⟩).1 + 1) (b := (idx a).1 + 1) (by omega) (by omega)
          (p := idx a) (by omega) (by omega)
          (fun s hs1 hs2 ↦ hJconv (hidx_mem ⟨a.1 - 1, by omega⟩) (hidx_mem a) ⟨by omega, by omega⟩))
    · by_cases hlast : a.1 + 1 < r
      · have hβ0 : β a.castSucc = α (idx a).castSucc := by
          simp only [β, ↓reduceIte, Fin.val_castSucc, a.2, ↓reduceDIte, Fin.eta]
        have hβ1 : β a.succ = α (idx ⟨a.1 + 1, hlast⟩).castSucc := by
          simp only [β, ↓reduceIte, Fin.val_succ, hlast, ↓reduceDIte]
        have hlt : idx a < idx ⟨a.1 + 1, hlast⟩ :=
          idx.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.1))
        exact (firstDiff_congr_eq _ _ hβ0 hβ1).trans
          (firstDiff_subseq_eq hα hδ (a := (idx a).1) (b := (idx ⟨a.1 + 1, hlast⟩).1) hlt
            (by omega) (p := idx a) le_rfl hlt
            (fun s hs1 hs2 ↦ hJconv (hidx_mem a) (hidx_mem ⟨a.1 + 1, hlast⟩) ⟨hs1, hs2⟩))
      · have har_val : a.1 = r - 1 := by have := a.2; omega
        have har : a = ⟨r - 1, by omega⟩ := Fin.ext har_val
        have hβ0 : β a.castSucc = α (idx a).castSucc := by
          simp only [β, ↓reduceIte, Fin.val_castSucc, a.2, ↓reduceDIte, Fin.eta]
        have hβ1 : β a.succ = α (idx a).succ := by
          have hnot : ¬ (a.succ.1 < r) := by simp; omega
          change (if true = true then if hi : a.succ.1 < r then α (idx ⟨a.succ.1, hi⟩).castSucc
            else α (idx ⟨r - 1, by omega⟩).succ else _) = α (idx a).succ
          rw [ite_eq_left rfl, dite_eq_right hnot]; exact congrArg (fun x ↦ α (idx x).succ) har.symm
        exact (firstDiff_congr_eq _ (hα (idx a).castSucc_lt_succ).ne hβ0 hβ1).trans
          (hδ (idx a)).symm
  refine ⟨univ.image β, fun x hx ↦ ?_,
    by rw [card_image_of_injective univ hβ_mono.injective, card_fin], ?_⟩
  · rcases mem_image.mp hx with ⟨i, -, rfl⟩
    cases inc <;> dsimp only [β] <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      split_ifs <;> exact mem_image_of_mem α (mem_univ _)
  · rw [image_mem_stepUpHigh_edges_of_strictMono hβ_mono]
    have hδ_eq : (fun a : Fin r ↦ Pi.firstDiff (hβ_mono a.castSucc_lt_succ).ne) =
        fun a : Fin r ↦ δ (idx a) := funext hβ_δ
    have himg_eq : univ.image (fun a : Fin r ↦ δ (idx a)) = e := by
      rw [← hJ'_img]; ext y; simp only [mem_image, mem_univ, true_and]
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨idx a, orderEmbOfFin_mem J' hJ'_card a, ha⟩, fun ⟨j, hj, hy⟩ ↦ ?_⟩
      have hj' : j ∈ Set.range idx := by rw [range_orderEmbOfFin J' hJ'_card]; exact hj
      obtain ⟨a, rfl⟩ := hj'; exact ⟨a, hy⟩
    cases inc
    · have hsa : StrictAnti (fun a : Fin r ↦ δ (idx a)) := fun a b hab ↦
        by simpa using hJ (hidx_mem a) (hidx_mem b) (idx.strictMono hab)
      simp [hδ_eq, hsa, himg_eq]
    · have hsm : StrictMono (fun a : Fin r ↦ δ (idx a)) := fun a b hab ↦
        by simpa using hJ (hidx_mem a) (hidx_mem b) (idx.strictMono hab)
      simp [hδ_eq, hsm, himg_eq]

private lemma card_image_ico_fin [DecidableEq I] {t a b : ℕ} {δ : Fin t → I} (hbt : b ≤ t)
    (hinj : Set.InjOn δ (univ.filter fun j : Fin t ↦ a ≤ j.1 ∧ j.1 < b)) :
    #((univ.filter fun j : Fin t ↦ a ≤ j.1 ∧ j.1 < b).image δ) = b - a := by
  rw [card_image_of_injOn hinj]
  have hbij : (univ.filter fun j : Fin t ↦ a ≤ j.1 ∧ j.1 < b) =
      (Ico a b).attach.image fun x ↦ (⟨x.1, lt_of_lt_of_le (mem_Ico.mp x.2).2 hbt⟩ : Fin t) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, mem_Ico, Subtype.exists]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j.1, ⟨h1, h2⟩, Fin.ext rfl⟩,
      fun ⟨_, ⟨h1, h2⟩, heq⟩ ↦ by have := congrArg Fin.val heq; dsimp at this; omega⟩
  rw [hbij, card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
    card_attach, Nat.card_Ico]

private lemma injOn_of_dir [LinearOrder I] {t : ℕ} {J : Finset (Fin t)} {δ : Fin t → I} {inc : Bool}
    (hJ : ∀ ⦃a b : Fin t⦄, a ∈ J → b ∈ J → a < b → if inc then δ a < δ b else δ b < δ a) :
    Set.InjOn δ J := fun a ha b hb h ↦ by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hord := hJ ha hb hlt; cases inc
    · exact absurd h.symm (by simpa using hord : δ b < δ a).ne
    · exact absurd h (by simpa using hord : δ a < δ b).ne
  · rfl
  · have hord := hJ hb ha hgt; cases inc
    · exact absurd h (by simpa using hord : δ a < δ b).ne
    · exact absurd h.symm (by simpa using hord : δ b < δ a).ne

private lemma stepUpHigh_homog_bound [Fintype I] [LinearOrder I] [Nonempty I] (hr : 3 ≤ r)
    {H : UniformHypergraph r I} {S : Finset (Lex (I → Fin 2))} (isClique : Bool)
    (hS : ∀ f : Finset (Lex (I → Fin 2)), #f = r + 1 → f ⊆ S →
      if isClique then f ∈ H.stepUpHigh.edges else f ∉ H.stepUpHigh.edges) :
    #S ≤ 2 * (if isClique then H.cliqueNum else H.indepNum) + (r - 3) := by
  classical
  by_cases hle : #S ≤ r
  · have hn : min (Fintype.card I) (r - 1) ≤ if isClique then H.cliqueNum else H.indepNum := by
      cases isClique
      · exact H.min_card_sub_one_le_indepNum (by omega)
      · exact H.min_card_sub_one_le_cliqueNum (by omega)
    rcases Nat.eq_or_lt_of_le (Fintype.card_pos (α := I)) with h1 | h2
    · have hS2 : #S ≤ 2 := (card_le_univ S).trans_eq (by
        change Fintype.card (I → Fin 2) = 2
        rw [Fintype.card_fun, Fintype.card_fin, ← h1]; norm_num)
      omega
    · omega
  · push Not at hle
    obtain ⟨t, ht⟩ : ∃ t, #S = t + 1 := ⟨#S - 1, by omega⟩
    let α := S.orderEmbOfFin ht
    have hα_sub : univ.image α ⊆ S := fun x hx ↦ by
      rcases mem_image.mp hx with ⟨i, -, rfl⟩; exact orderEmbOfFin_mem S ht i
    let δ : Fin t → I := fun i ↦ Pi.firstDiff (α.strictMono i.castSucc_lt_succ).ne
    let k := t - (r - 3)
    have hkt : k ≤ t := by omega
    let δ' : Fin k → I := fun i ↦ δ ⟨i.1, lt_of_lt_of_le i.2 hkt⟩
    have hadj : ∀ i : ℕ, (hi : i + 1 < k) → δ' ⟨i, by omega⟩ ≠ δ' ⟨i + 1, hi⟩ := fun i hi ↦
      Pi.firstDiff_ne_of_lt_of_lt (α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
        (α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1))))
    have hsplit : ∃ p : Fin k,
        (∀ {a b : Fin k}, a < b → b ≤ p → if isClique then δ' a < δ' b else δ' b < δ' a) ∧
        (∀ {a b : Fin k}, p ≤ a → a < b → if isClique then δ' b < δ' a else δ' a < δ' b) := by
      cases isClique
      · refine unimodal_of_no_local_min (I := OrderDual I) (by omega : 1 ≤ k) hadj ?_
        rintro i hi ⟨h1, h2⟩
        have h1' : δ' ⟨i, by omega⟩ < δ' ⟨i + 1, by omega⟩ := h1
        have h2' : δ' ⟨i + 2, hi⟩ < δ' ⟨i + 1, by omega⟩ := h2
        let β : Fin (r + 1) → Lex (I → Fin 2) := fun j ↦ α ⟨i + j.1, by omega⟩
        have hβ_mono : StrictMono β := fun a b hab ↦ α.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hβ_sub : univ.image β ⊆ S := fun x hx ↦ by
          rcases mem_image.mp hx with ⟨j, -, rfl⟩; exact orderEmbOfFin_mem S ht _
        let γ : Fin r → I := fun j ↦ Pi.firstDiff (hβ_mono j.castSucc_lt_succ).ne
        have hγ : ∀ j : Fin r, γ j = δ ⟨i + j.1, by omega⟩ := fun _ ↦ firstDiff_congr_eq _ _ rfl rfl
        have hedge : univ.image β ∈ H.stepUpHigh.edges := by
          rw [image_mem_stepUpHigh_edges_of_strictMono hβ_mono]
          refine Or.inr ⟨?_, by omega, by
            change γ ⟨0, by omega⟩ < γ ⟨1, by omega⟩; rw [hγ, hγ]; exact h1'⟩
          rintro (hsm | hsa)
          · have h12 : γ ⟨1, by omega⟩ < γ ⟨2, by omega⟩ := hsm (Fin.mk_lt_mk.mpr (by decide))
            rw [hγ, hγ] at h12; exact absurd (h12.trans h2') (lt_irrefl _)
          · have h01 : γ ⟨1, by omega⟩ < γ ⟨0, by omega⟩ := hsa (Fin.mk_lt_mk.mpr (by decide))
            rw [hγ, hγ] at h01; exact absurd (h1'.trans h01) (lt_irrefl _)
        exact (hS _ (by rw [card_image_of_injective univ hβ_mono.injective, card_fin]) hβ_sub) hedge
      · refine unimodal_of_no_local_min (by omega : 1 ≤ k) hadj ?_
        rintro i hi ⟨h1, h2⟩
        let β : Fin (r + 1) → Lex (I → Fin 2) := fun j ↦ α ⟨i + j.1, by omega⟩
        have hβ_mono : StrictMono β := fun a b hab ↦ α.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hβ_sub : univ.image β ⊆ S := fun x hx ↦ by
          rcases mem_image.mp hx with ⟨j, -, rfl⟩; exact orderEmbOfFin_mem S ht _
        let γ : Fin r → I := fun j ↦ Pi.firstDiff (hβ_mono j.castSucc_lt_succ).ne
        have hγ : ∀ j : Fin r, γ j = δ ⟨i + j.1, by omega⟩ := fun _ ↦ firstDiff_congr_eq _ _ rfl rfl
        have hedge := (image_mem_stepUpHigh_edges_of_strictMono hβ_mono).mp
          (hS _ (by rw [card_image_of_injective univ hβ_mono.injective, card_fin]) hβ_sub)
        dsimp only at hedge
        rcases hedge with ⟨hsm | hsa, _⟩ | ⟨_, _, hlt01⟩
        · have h01 : γ ⟨0, by omega⟩ < γ ⟨1, by omega⟩ := hsm (Fin.mk_lt_mk.mpr (by decide))
          rw [hγ, hγ] at h01; exact absurd (h1.trans h01) (lt_irrefl _)
        · have h12 : γ ⟨2, by omega⟩ < γ ⟨1, by omega⟩ := hsa (Fin.mk_lt_mk.mpr (by decide))
          rw [hγ, hγ] at h12; exact absurd (h2.trans h12) (lt_irrefl _)
        · change γ ⟨0, by omega⟩ < γ ⟨1, by omega⟩ at hlt01
          rw [hγ, hγ] at hlt01; exact absurd (h1.trans hlt01) (lt_irrefl _)
    obtain ⟨p, hL_ord, hR_ord⟩ := hsplit
    let JL : Finset (Fin t) := univ.filter fun j ↦ 0 ≤ j.1 ∧ j.1 < p.1 + 1
    let JR : Finset (Fin t) := univ.filter fun j ↦ p.1 ≤ j.1 ∧ j.1 < k
    have hJL : ∀ ⦃a b : Fin t⦄, a ∈ JL → b ∈ JL → a < b →
        if isClique then δ a < δ b else δ b < δ a := fun a b ha hb hab ↦
      hL_ord (a := ⟨a.1, by have := (mem_filter.mp ha).2; omega⟩)
        (b := ⟨b.1, by have := (mem_filter.mp hb).2; omega⟩) hab
        (by change b.1 ≤ p.1; have := (mem_filter.mp hb).2; omega)
    have hJR : ∀ ⦃a b : Fin t⦄, a ∈ JR → b ∈ JR → a < b →
        if !isClique then δ a < δ b else δ b < δ a := fun a b ha hb hab ↦ by
      have := hR_ord (a := ⟨a.1, (mem_filter.mp ha).2.2⟩) (b := ⟨b.1, (mem_filter.mp hb).2.2⟩)
        (mem_filter.mp ha).2.1 hab
      cases isClique <;> simpa using this
    have hseg : ∀ (J : Finset (Fin t)) (inc : Bool)
        (hJ : ∀ ⦃a b : Fin t⦄, a ∈ J → b ∈ J → a < b → if inc then δ a < δ b else δ b < δ a)
        (hJmem : ∀ ⦃a b s : Fin t⦄, a ∈ J → b ∈ J → a ≤ s → s ≤ b → s ∈ J),
        #(J.image δ) ≤ if isClique then H.cliqueNum else H.indepNum := fun J inc hJ hJmem ↦ by
      have hconv : ∀ ⦃a b s : Fin t⦄, a ∈ J → b ∈ J →
          (if inc then a ≤ s ∧ s < b → δ a ≤ δ s else a < s ∧ s ≤ b → δ b ≤ δ s) := by
        intro a b s ha hb; cases inc <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          rintro ⟨has, hsb⟩
        · rcases eq_or_lt_of_le hsb with rfl | hlt
          · exact le_rfl
          · exact (by simpa using hJ (hJmem ha hb has.le hsb) hb hlt : δ b < δ s).le
        · rcases eq_or_lt_of_le has with rfl | hlt
          · exact le_rfl
          · exact (by simpa using hJ ha (hJmem ha hb has hsb.le) hlt : δ a < δ s).le
      cases isClique
      · refine (isWeakIndep_iff.mpr fun e he heJ ↦ ?_).card_le_indepNum
        obtain ⟨f, hfS, hfc, hiff⟩ := stepUpHigh_of_mono_segment (by omega) α.strictMono
          (fun _ ↦ rfl) inc hJ hconv (H.edge_card e he) heJ
        exact hS f hfc (hfS.trans hα_sub) (hiff.mpr he)
      · refine (isClique_iff.mpr fun e he heJ ↦ ?_).card_le_cliqueNum
        obtain ⟨f, hfS, hfc, hiff⟩ := stepUpHigh_of_mono_segment (by omega) α.strictMono
          (fun _ ↦ rfl) inc hJ hconv he heJ
        exact hiff.mp (hS f hfc (hfS.trans hα_sub))
    have h1 := hseg JL isClique hJL (fun _ _ _ _ hb _ hsb ↦
      mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, lt_of_le_of_lt hsb (mem_filter.mp hb).2.2⟩)
    have h2 := hseg JR (!isClique) hJR (fun _ _ _ ha hb has hsb ↦
      mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp ha).2.1 has,
        lt_of_le_of_lt hsb (mem_filter.mp hb).2.2⟩)
    have hJL_c : #(JL.image δ) = p.1 + 1 - 0 := card_image_ico_fin (by omega) (injOn_of_dir hJL)
    have hJR_c : #(JR.image δ) = k - p.1 := card_image_ico_fin hkt (injOn_of_dir hJR)
    omega

/-- **Higher-uniformity stepping-up clique bound**:
`(stepUpHigh H).cliqueNum ≤ 2 * H.cliqueNum + (r - 3)`. -/
theorem cliqueNum_stepUpHigh_le [Fintype I] [LinearOrder I] [Nonempty I] (hr : 3 ≤ r)
    (H : UniformHypergraph r I) : H.stepUpHigh.cliqueNum ≤ 2 * H.cliqueNum + (r - 3) :=
  cliqueNum_le_iff.mpr fun _ hcl ↦ stepUpHigh_homog_bound hr true fun _ hf hsub ↦ hcl hf hsub

/-- **Higher-uniformity stepping-up independence bound**:
`(stepUpHigh H).indepNum ≤ 2 * H.indepNum + (r - 3)`. -/
theorem indepNum_stepUpHigh_le [Fintype I] [LinearOrder I] [Nonempty I] (hr : 3 ≤ r)
    (H : UniformHypergraph r I) : H.stepUpHigh.indepNum ≤ 2 * H.indepNum + (r - 3) :=
  indepNum_le_iff.mpr fun _ hS ↦ stepUpHigh_homog_bound hr false fun f _ hsub hf ↦
    isWeakIndep_iff.mp hS f hf hsub

private noncomputable def clearDenom {r d : ℕ} (D : ℕ) (σ : Fin r ≃ Fin r)
    (f : MvPolynomial (Fin r × Fin d) ℝ) : MvPolynomial (Fin (r + 1) × Fin (d + 1)) ℝ :=
  ∑ e ∈ f.support, MvPolynomial.C (f.coeff e) * ∏ a : Fin r,
    (MvPolynomial.X ((σ a).castSucc, (0 : Fin (d + 1))) -
      MvPolynomial.X ((σ a).succ, (0 : Fin (d + 1)))) ^ (2 * D - ∑ c : Fin d, e (a, c)) *
    ∏ c : Fin d,
      (MvPolynomial.X ((σ a).castSucc, c.succ) - MvPolynomial.X ((σ a).succ, c.succ)) ^ (e (a, c))

private lemma totalDegree_X_sub_X_le {σ : Type*} (u v : σ) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub_le _ _).trans (by simp [MvPolynomial.totalDegree_X])

private lemma totalDegree_clearDenom_le {r d D : ℕ} (σ : Fin r ≃ Fin r)
    {f : MvPolynomial (Fin r × Fin d) ℝ} (hf : f.totalDegree ≤ D) :
    (clearDenom D σ f).totalDegree ≤ 2 * r * D := by
  refine MvPolynomial.totalDegree_finsetSum_le fun e he ↦ ?_
  have he_sum : ∑ p : Fin r × Fin d, e p ≤ D := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1; omega
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ a : Fin r,
        ((MvPolynomial.X ((σ a).castSucc, (0 : Fin (d + 1))) -
          MvPolynomial.X ((σ a).succ, (0 : Fin (d + 1))) :
          MvPolynomial (Fin (r + 1) × Fin (d + 1)) ℝ) ^ (2 * D - ∑ c : Fin d, e (a, c)) *
        ∏ c : Fin d, (MvPolynomial.X ((σ a).castSucc, c.succ) -
          MvPolynomial.X ((σ a).succ, c.succ)) ^ (e (a, c))).totalDegree
      ≤ ∑ _a : Fin r, (2 * D) := Finset.sum_le_sum fun a _ ↦ ?_
    _ = 2 * r * D := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have ha_le : ∑ c : Fin d, e (a, c) ≤ D :=
    (Finset.single_le_sum (f := fun a' : Fin r ↦ ∑ c : Fin d, e (a', c))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ a)).trans
      ((Fintype.sum_prod_type _).symm.trans_le he_sum)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := (MvPolynomial.totalDegree_pow
    (MvPolynomial.X ((σ a).castSucc, (0 : Fin (d + 1))) -
      MvPolynomial.X ((σ a).succ, (0 : Fin (d + 1))) :
      MvPolynomial (Fin (r + 1) × Fin (d + 1)) ℝ) (2 * D - ∑ c : Fin d, e (a, c))).trans
    (by simpa using Nat.mul_le_mul_left _ (totalDegree_X_sub_X_le _ _))
  have h2 : (∏ c : Fin d, (MvPolynomial.X ((σ a).castSucc, c.succ) -
      MvPolynomial.X ((σ a).succ, c.succ) :
      MvPolynomial (Fin (r + 1) × Fin (d + 1)) ℝ) ^ (e (a, c))).totalDegree ≤
      ∑ c : Fin d, e (a, c) :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun c _ ↦
      (MvPolynomial.totalDegree_pow _ _).trans
        (by simpa using Nat.mul_le_mul_left _ (totalDegree_X_sub_X_le _ _)))
  omega

private lemma eval_clearDenom {r d D : ℕ} (σ : Fin r ≃ Fin r)
    {f : MvPolynomial (Fin r × Fin d) ℝ} (hf : f.totalDegree ≤ D)
    {x : Fin (r + 1) → Fin (d + 1) → ℝ}
    (hx : ∀ a : Fin r, x a.castSucc 0 - x a.succ 0 ≠ 0) :
    MvPolynomial.eval (fun p : Fin (r + 1) × Fin (d + 1) ↦ x p.1 p.2) (clearDenom D σ f) =
      (∏ a : Fin r, (x (σ a).castSucc 0 - x (σ a).succ 0) ^ (2 * D)) *
      MvPolynomial.eval (fun p : Fin r × Fin d ↦
        (x (σ p.1).castSucc p.2.succ - x (σ p.1).succ p.2.succ) /
          (x (σ p.1).castSucc 0 - x (σ p.1).succ 0)) f := by
  let Δ : Fin r → ℝ := fun a ↦ x (σ a).castSucc 0 - x (σ a).succ 0
  let y : Fin r × Fin d → ℝ := fun p ↦
    (x (σ p.1).castSucc p.2.succ - x (σ p.1).succ p.2.succ) / Δ p.1
  rw [clearDenom, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he_sum : ∑ p : Fin r × Fin d, e p ≤ D := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1; omega
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sub, MvPolynomial.eval_X]
  have hprod : ∏ a : Fin r, (Δ a ^ (2 * D - ∑ c : Fin d, e (a, c)) *
      ∏ c : Fin d, (x (σ a).castSucc c.succ - x (σ a).succ c.succ) ^ e (a, c)) =
      (∏ a : Fin r, Δ a ^ (2 * D)) * (∏ a : Fin r, ∏ c : Fin d, (y (a, c)) ^ e (a, c)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun a _ ↦ ?_
    have ha_le : ∑ c : Fin d, e (a, c) ≤ 2 * D := by
      have h1 := Finset.single_le_sum (f := fun a' : Fin r ↦ ∑ c : Fin d, e (a', c))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
      rw [← Fintype.sum_prod_type] at h1; omega
    have hsplit : ∏ c : Fin d, (x (σ a).castSucc c.succ - x (σ a).succ c.succ) ^ e (a, c) =
        Δ a ^ (∑ c : Fin d, e (a, c)) * ∏ c : Fin d, (y (a, c)) ^ e (a, c) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun c _ ↦ by rw [← mul_pow, mul_div_cancel₀ _ (hx (σ a))]
    rw [hsplit, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha_le]
  change f.coeff e * (∏ a : Fin r, (Δ a ^ (2 * D - ∑ c : Fin d, e (a, c)) *
    ∏ c : Fin d, (x (σ a).castSucc c.succ - x (σ a).succ c.succ) ^ e (a, c))) =
    (∏ a : Fin r, Δ a ^ (2 * D)) * (f.coeff e * ∏ p : Fin r × Fin d, y p ^ e p)
  rw [hprod, Fintype.prod_prod_type]; ring

private def stepUpHighPoint {N d : ℕ} (P : Fin N → Fin d → ℝ) (ε : ℝ)
    (α : Lex (Fin N → Fin 2)) : Fin (d + 1) → ℝ :=
  Fin.cases (∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1))
    (fun c ↦ ∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1) * P i c)

private lemma stepUpHighPoint_diff_gen {N : ℕ} (w : Fin N → ℝ) (ε : ℝ)
    {α β : Lex (Fin N → Fin 2)} (hab : α < β) :
    let i₀ := Pi.firstDiff hab.ne
    (∑ i : Fin N, ((ofLex β i).1 : ℝ) * ε ^ (i.1 + 1) * w i) -
      (∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1) * w i) =
      ε ^ (i₀.1 + 1) * (w i₀ + ∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i),
        (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * w i * ε ^ (i.1 - i₀.1)) := by
  intro i₀
  have hlt : (ofLex α i₀).1 < (ofLex β i₀).1 := Pi.ofLex_lt_firstDiff_of_lt hab
  have hα0 : (ofLex α i₀).1 = 0 := by have := (ofLex β i₀).2; omega
  have hβ1 : (ofLex β i₀).1 = 1 := by have := (ofLex β i₀).2; omega
  rw [← Finset.sum_sub_distrib, mul_add, Finset.mul_sum, ← Finset.add_sum_erase _ _ (mem_univ i₀)]
  have hmain : ((ofLex β i₀).1 : ℝ) * ε ^ (i₀.1 + 1) * w i₀ -
      ((ofLex α i₀).1 : ℝ) * ε ^ (i₀.1 + 1) * w i₀ = ε ^ (i₀.1 + 1) * w i₀ := by
    rw [hα0, hβ1]; push_cast; ring
  rw [hmain]; congr 1
  rw [← Finset.sum_subset (s₁ := univ.filter (fun i : Fin N ↦ i₀ < i)) (s₂ := univ.erase i₀)
    (fun i hi ↦ mem_erase.mpr ⟨(mem_filter.mp hi).2.ne', mem_univ i⟩)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hgt : i₀.1 < i.1 := (mem_filter.mp hi).2
    have hpow : ε ^ (i₀.1 + 1) * ε ^ (i.1 - i₀.1) = ε ^ (i.1 + 1) := by
      rw [← pow_add, show i₀.1 + 1 + (i.1 - i₀.1) = i.1 + 1 by omega]
    calc ((ofLex β i).1 : ℝ) * ε ^ (i.1 + 1) * w i - ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1) * w i
        = (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * w i * (ε ^ (i₀.1 + 1) * ε ^ (i.1 - i₀.1)) :=
          by rw [hpow]; ring
      _ = ε ^ (i₀.1 + 1) * ((((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * w i * ε ^ (i.1 - i₀.1)) :=
          by ring
  · intro i hi hnot
    have hlt' : i < i₀ := lt_of_le_of_ne
      (not_lt.mp fun h ↦ hnot (mem_filter.mpr ⟨mem_univ i, h⟩)) (mem_erase.mp hi).1
    rw [Pi.ofLex_eq_of_lt_firstDiff hab.ne hlt', sub_self]

private lemma abs_tail_sum_le {N : ℕ} {i₀ : Fin N} {α β : Lex (Fin N → Fin 2)} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    |∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i),
      (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * ε ^ (i.1 - i₀.1)| ≤ 1 / 3 := by
  have h1 : ∀ i : Fin N, |(((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ))| ≤ 1 := fun i ↦ by
    rw [abs_le]
    have ha0 : (0 : ℝ) ≤ (ofLex α i).1 := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ (ofLex β i).1 := Nat.cast_nonneg _
    have ha1 : ((ofLex α i).1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : (ofLex α i).1 ≤ 1)
    have hb1 : ((ofLex β i).1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : (ofLex β i).1 ≤ 1)
    constructor <;> linarith
  have hsum_le : |∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i),
      (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * ε ^ (i.1 - i₀.1)| ≤
      ∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i), ε ^ (i.1 - i₀.1) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_pos (pow_pos hε0 _)]
      exact mul_le_of_le_one_left (pow_pos hε0 _).le (h1 i))
  have hinj : Set.InjOn (fun i : Fin N ↦ i.1 - i₀.1 - 1) (univ.filter (fun i : Fin N ↦ i₀ < i)) :=
    fun a ha b hb hab ↦ Fin.ext (by
      have ha' : i₀.1 < a.1 := (mem_filter.mp ha).2
      have hb' : i₀.1 < b.1 := (mem_filter.mp hb).2; dsimp only at hab; omega)
  have hmap : (univ.filter (fun i : Fin N ↦ i₀ < i)).image (fun i : Fin N ↦ i.1 - i₀.1 - 1) ⊆
      Finset.range N := fun t ht ↦ by
    rcases mem_image.mp ht with ⟨i, _, rfl⟩; exact mem_range.mpr (by omega)
  have hgeom : ∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i), ε ^ (i.1 - i₀.1) ≤
      ∑ t ∈ Finset.range N, ε ^ (t + 1) :=
    (Finset.sum_congr rfl fun i hi ↦ by
      have hlt : i₀.1 < i.1 := (mem_filter.mp hi).2; congr 1; omega).trans_le
      ((Finset.sum_image (f := fun t ↦ ε ^ (t + 1)) hinj).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ ↦ (pow_pos hε0 _).le)))
  have hmul : (1 - ε) * ∑ t ∈ Finset.range N, ε ^ (t + 1) = ε * (1 - ε ^ N) := by
    have hg := geom_sum_mul_neg ε N
    have hpull : ∑ t ∈ Finset.range N, ε ^ (t + 1) = ε * ∑ t ∈ Finset.range N, ε ^ t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]; calc (1 - ε) * (ε * ∑ t ∈ Finset.range N, ε ^ t)
        = ε * ((∑ t ∈ Finset.range N, ε ^ t) * (1 - ε)) := by ring
      _ = ε * (1 - ε ^ N) := by rw [hg]
  have hgeom_val : ∑ t ∈ Finset.range N, ε ^ (t + 1) ≤ 1 / 3 := by nlinarith [pow_nonneg hε0.le N]
  exact hsum_le.trans (hgeom.trans hgeom_val)

private lemma stepUpHighPoint_zero_diff_bounds {N d : ℕ} (P : Fin N → Fin d → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {α β : Lex (Fin N → Fin 2)} (hab : α < β) :
    (2 / 3 : ℝ) * ε ^ ((Pi.firstDiff hab.ne).1 + 1) ≤
      stepUpHighPoint P ε β 0 - stepUpHighPoint P ε α 0 ∧
    stepUpHighPoint P ε β 0 - stepUpHighPoint P ε α 0 ≤
      (4 / 3 : ℝ) * ε ^ ((Pi.firstDiff hab.ne).1 + 1) := by
  have hz := stepUpHighPoint_diff_gen (fun _ : Fin N ↦ (1 : ℝ)) ε hab; simp only [mul_one] at hz
  have h0 : stepUpHighPoint P ε β 0 - stepUpHighPoint P ε α 0 =
      (∑ i : Fin N, ((ofLex β i).1 : ℝ) * ε ^ (i.1 + 1)) -
      (∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1)) := rfl
  rw [h0, hz]
  have htail := abs_le.mp (abs_tail_sum_le (i₀ := Pi.firstDiff hab.ne) (α := α) (β := β) hε0 hε1)
  have hp : 0 < ε ^ ((Pi.firstDiff hab.ne).1 + 1) := pow_pos hε0 _
  constructor <;> nlinarith

private lemma stepUpHighPoint_linear_sign {N d : ℕ} (P : Fin N → Fin d → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {α β γ : Lex (Fin N → Fin 2)}
    (hab : α < β) (hbc : β < γ) :
    (Pi.firstDiff hab.ne < Pi.firstDiff hbc.ne →
      0 < 2 * stepUpHighPoint P ε β 0 - stepUpHighPoint P ε α 0 - stepUpHighPoint P ε γ 0) ∧
    (Pi.firstDiff hbc.ne < Pi.firstDiff hab.ne →
      2 * stepUpHighPoint P ε β 0 - stepUpHighPoint P ε α 0 - stepUpHighPoint P ε γ 0 < 0) := by
  have ⟨h1l, h1u⟩ := stepUpHighPoint_zero_diff_bounds P hε0 hε1 hab
  have ⟨h2l, h2u⟩ := stepUpHighPoint_zero_diff_bounds P hε0 hε1 hbc
  constructor <;> intro hlt
  · have hle : (Pi.firstDiff hab.ne).1 + 2 ≤ (Pi.firstDiff hbc.ne).1 + 1 := by
      change (Pi.firstDiff hab.ne).1 < (Pi.firstDiff hbc.ne).1 at hlt; omega
    have hpow : ε ^ ((Pi.firstDiff hbc.ne).1 + 1) ≤ ε * ε ^ ((Pi.firstDiff hab.ne).1 + 1) :=
      (pow_le_pow_of_le_one hε0.le (by linarith) hle).trans_eq (by ring)
    nlinarith [pow_pos hε0 ((Pi.firstDiff hab.ne).1 + 1)]
  · have hle : (Pi.firstDiff hbc.ne).1 + 2 ≤ (Pi.firstDiff hab.ne).1 + 1 := by
      change (Pi.firstDiff hbc.ne).1 < (Pi.firstDiff hab.ne).1 at hlt; omega
    have hpow : ε ^ ((Pi.firstDiff hab.ne).1 + 1) ≤ ε * ε ^ ((Pi.firstDiff hbc.ne).1 + 1) :=
      (pow_le_pow_of_le_one hε0.le (by linarith) hle).trans_eq (by ring)
    nlinarith [pow_pos hε0 ((Pi.firstDiff hbc.ne).1 + 1)]

private lemma tendsto_stepUpHigh_ratio {N d : ℕ} (P : Fin N → Fin d → ℝ)
    {α β : Lex (Fin N → Fin 2)} (hab : α < β) (c : Fin d) :
    Filter.Tendsto
      (fun ε : ℝ ↦ (stepUpHighPoint P ε α c.succ - stepUpHighPoint P ε β c.succ) /
        (stepUpHighPoint P ε α 0 - stepUpHighPoint P ε β 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P (Pi.firstDiff hab.ne) c)) := by
  let i₀ := Pi.firstDiff hab.ne
  let tail : (Fin N → ℝ) → ℝ → ℝ := fun w ε ↦ ∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i),
    (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * w i * ε ^ (i.1 - i₀.1)
  have htail0 : ∀ w : Fin N → ℝ,
      Filter.Tendsto (tail w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun w ↦ by
    rw [show (0 : ℝ) = ∑ _i ∈ univ.filter (fun i : Fin N ↦ i₀ < i), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    have hpos : 0 < i.1 - i₀.1 := Nat.sub_pos_of_lt (mem_filter.mp hi).2
    have hc : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (i.1 - i₀.1)) (nhds (0 : ℝ))
        (nhds ((0 : ℝ) ^ (i.1 - i₀.1))) := (continuous_pow (i.1 - i₀.1)).continuousAt.tendsto
    rw [zero_pow hpos.ne'] at hc
    simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul
      ((((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * w i)
  have hnum : Filter.Tendsto (fun ε ↦ P i₀ c + tail (fun i ↦ P i c) ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P i₀ c)) := by
    simpa using (htail0 (fun i ↦ P i c)).const_add (P i₀ c)
  have hden : Filter.Tendsto (fun ε ↦ (1 : ℝ) + tail (fun _ ↦ 1) ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (htail0 (fun _ ↦ 1)).const_add (1 : ℝ)
  have hdiv : Filter.Tendsto (fun ε ↦ (P i₀ c + tail (fun i ↦ P i c) ε) /
      (1 + tail (fun _ ↦ 1) ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (P i₀ c)) := by
    have hd := Filter.Tendsto.div hnum hden one_ne_zero; rw [div_one] at hd; exact hd
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hs := stepUpHighPoint_diff_gen (fun i ↦ P i c) ε hab
  have hz := stepUpHighPoint_diff_gen (fun _ ↦ (1 : ℝ)) ε hab
  have h1 : stepUpHighPoint P ε α c.succ - stepUpHighPoint P ε β c.succ =
      -(ε ^ (i₀.1 + 1) * (P i₀ c + tail (fun i ↦ P i c) ε)) := by
    change (∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1) * P i c) -
      (∑ i : Fin N, ((ofLex β i).1 : ℝ) * ε ^ (i.1 + 1) * P i c) = _; linarith
  have h2 : stepUpHighPoint P ε α 0 - stepUpHighPoint P ε β 0 =
      -(ε ^ (i₀.1 + 1) * (1 + tail (fun _ ↦ 1) ε)) := by
    change (∑ i : Fin N, ((ofLex α i).1 : ℝ) * ε ^ (i.1 + 1)) -
      (∑ i : Fin N, ((ofLex β i).1 : ℝ) * ε ^ (i.1 + 1)) = _
    have hmul1 : ∀ x : ℝ, x * (1 : ℝ) = x := mul_one; simp only [hmul1] at hz
    have ht : tail (fun _ ↦ 1) ε = ∑ i ∈ univ.filter (fun i : Fin N ↦ i₀ < i),
        (((ofLex β i).1 : ℝ) - ((ofLex α i).1 : ℝ)) * ε ^ (i.1 - i₀.1) := by simp [tail]
    rw [ht]; linarith
  rw [h1, h2, neg_div_neg_eq, mul_div_mul_left _ _ (pow_pos hε _).ne']

private lemma exists_eps_stepUpHigh {r d D m' N : ℕ} {P : Fin N → Fin d → ℝ}
    {f : Fin m' → MvPolynomial (Fin r × Fin d) ℝ}
    (hdeg : ∀ j, (f j).totalDegree ≤ D) (hrob : IsRobustSemiAlgWitnessAt P f) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      ∀ (j : Fin m') (rev : Bool) (v : Fin (r + 1) → Lex (Fin N → Fin 2)) (hv : StrictMono v),
        let σ : Fin r ≃ Fin r := if rev then Fin.revPerm else Equiv.refl (Fin r)
        let δ : Fin r → Fin N := fun a ↦ Pi.firstDiff (hv a.castSucc_lt_succ).ne
        SignType.sign (semiAlgEval (stepUpHighPoint P ε) (clearDenom D σ (f j)) v) =
          SignType.sign (semiAlgEval P (f j) (δ ∘ σ)) := by
  classical
  have hlt4 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 / 4 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  have hlim_sign : ∀ (j : Fin m') (rev : Bool)
      (v : {v : Fin (r + 1) → Lex (Fin N → Fin 2) // StrictMono v}),
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        let σ : Fin r ≃ Fin r := if rev then Fin.revPerm else Equiv.refl (Fin r)
        let δ : Fin r → Fin N := fun a ↦ Pi.firstDiff (v.2 a.castSucc_lt_succ).ne
        SignType.sign (semiAlgEval (stepUpHighPoint P ε) (clearDenom D σ (f j)) v.1) =
          SignType.sign (semiAlgEval P (f j) (δ ∘ σ)) := fun j rev v ↦ by
    let σ : Fin r ≃ Fin r := if rev then Fin.revPerm else Equiv.refl (Fin r)
    let δ : Fin r → Fin N := fun a ↦ Pi.firstDiff (v.2 a.castSucc_lt_succ).ne
    let y : ℝ → Fin r × Fin d → ℝ := fun ε p ↦
      (stepUpHighPoint P ε (v.1 (σ p.1).castSucc) p.2.succ -
        stepUpHighPoint P ε (v.1 (σ p.1).succ) p.2.succ) /
      (stepUpHighPoint P ε (v.1 (σ p.1).castSucc) 0 - stepUpHighPoint P ε (v.1 (σ p.1).succ) 0)
    have htend : Filter.Tendsto (fun ε ↦ MvPolynomial.eval (y ε) (f j))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (semiAlgEval P (f j) (δ ∘ σ))) := by
      rw [semiAlgEval_def]; simp_rw [MvPolynomial.eval_eq]
      exact tendsto_finsetSum _ fun e _ ↦ (tendsto_finsetProd _ fun p _ ↦
        (tendsto_stepUpHigh_ratio P (v.2 (σ p.1).castSucc_lt_succ) p.2).pow (e p)).const_mul _
    have hsgn_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        SignType.sign (MvPolynomial.eval (y ε) (f j)) =
          SignType.sign (semiAlgEval P (f j) (δ ∘ σ)) := by
      rcases lt_or_gt_of_ne (hrob j (δ ∘ σ)) with hlt | hgt
      · filter_upwards [htend.eventually (gt_mem_nhds hlt)] with ε hε
        rw [_root_.sign_neg hε, _root_.sign_neg hlt]
      · filter_upwards [htend.eventually (lt_mem_nhds hgt)] with ε hε
        rw [_root_.sign_pos hε, _root_.sign_pos hgt]
    filter_upwards [self_mem_nhdsWithin, hlt4, hsgn_ev] with ε (hε0 : 0 < ε) hε4 hsgn
    have hx_ne : ∀ a : Fin r,
        stepUpHighPoint P ε (v.1 a.castSucc) 0 - stepUpHighPoint P ε (v.1 a.succ) 0 ≠ 0 := by
      intro a
      have hpos := (stepUpHighPoint_zero_diff_bounds P hε0 hε4.le (v.2 a.castSucc_lt_succ)).1
      linarith [pow_pos hε0 ((Pi.firstDiff (v.2 a.castSucc_lt_succ).ne).1 + 1)]
    have heval := eval_clearDenom σ (hdeg j) (x := fun a ↦ stepUpHighPoint P ε (v.1 a)) hx_ne
    have hfac_pos : 0 < ∏ a : Fin r,
        (stepUpHighPoint P ε (v.1 (σ a).castSucc) 0 -
          stepUpHighPoint P ε (v.1 (σ a).succ) 0) ^ (2 * D) :=
      Finset.prod_pos fun a _ ↦ by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (hx_ne (σ a))) D
    dsimp only [semiAlgEval_def]
    rw [heval, _root_.sign_mul, _root_.sign_pos hfac_pos, one_mul]; exact hsgn
  have hall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧ ε < 1 / 4 ∧
      ∀ (j : Fin m') (rev : Bool) (v : {v : Fin (r + 1) → Lex (Fin N → Fin 2) // StrictMono v}),
        let σ : Fin r ≃ Fin r := if rev then Fin.revPerm else Equiv.refl (Fin r)
        let δ : Fin r → Fin N := fun a ↦ Pi.firstDiff (v.2 a.castSucc_lt_succ).ne
        SignType.sign (semiAlgEval (stepUpHighPoint P ε) (clearDenom D σ (f j)) v.1) =
          SignType.sign (semiAlgEval P (f j) (δ ∘ σ)) := by
    have hfin := Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun rev ↦
      Filter.eventually_all.mpr fun v ↦ hlim_sign j rev v
    filter_upwards [self_mem_nhdsWithin, hlt4, hfin] with ε hε0 hε4 hf using ⟨hε0, hε4, hf⟩
  obtain ⟨ε, hε0, hε4, hf⟩ := hall.exists
  exact ⟨ε, hε0, hε4, fun j rev v hv ↦ hf j rev ⟨v, hv⟩⟩

/-- **Algebraic higher-uniformity stepping-up**: for `3 ≤ r`, `H.IsSemiAlgOrder d D m` implies
`H.stepUpHigh.IsSemiAlgOrder (d + 1) (max (2 * r * D) 1) (4 * m + (r - 1))`. -/
theorem IsSemiAlgOrder.stepUpHigh (hr : 3 ≤ r) {H : UniformHypergraph r (Fin N)}
    (h : H.IsSemiAlgOrder d D m) :
    H.stepUpHigh.IsSemiAlgOrder (d + 1) (max (2 * r * D) 1) (4 * m + (r - 1)) := by
  classical
  rcases h.isRobustSemiAlgOrderAt with ⟨P, f, Φ, hdeg, hrob, hEq⟩
  let m' := 2 * m
  obtain ⟨ε, hε0, hε4, hε_sign⟩ := exists_eps_stepUpHigh hdeg hrob
  let g : Fin (4 * m + (r - 1)) → MvPolynomial (Fin (r + 1) × Fin (d + 1)) ℝ := fun ℓ ↦
    if h1 : ℓ.1 < m' then clearDenom D (Equiv.refl (Fin r)) (f ⟨ℓ.1, h1⟩)
    else if h2 : ℓ.1 < 4 * m then clearDenom D Fin.revPerm (f ⟨ℓ.1 - m', by omega⟩)
    else
      let a : ℕ := ℓ.1 - 4 * m
      MvPolynomial.C (2 : ℝ) * MvPolynomial.X (⟨a + 1, by omega⟩, 0) -
        MvPolynomial.X (⟨a, by omega⟩, 0) - MvPolynomial.X (⟨a + 2, by omega⟩, 0)
  let Φ' : (Fin (4 * m + (r - 1)) → SignType) → Bool := fun s ↦
    if ∀ a : Fin (r - 1), s ⟨4 * m + a.1, by omega⟩ = 1 then Φ (fun j ↦ s ⟨j.1, by omega⟩)
    else if ∀ a : Fin (r - 1), s ⟨4 * m + a.1, by omega⟩ = -1 then
      Φ (fun j ↦ s ⟨m' + j.1, by omega⟩)
    else decide (s ⟨4 * m, by omega⟩ = 1)
  refine ⟨stepUpHighPoint P ε, g, Φ', fun ℓ ↦ ?_, ?_⟩
  · dsimp only [g]; split_ifs with h1 h2
    · exact (totalDegree_clearDenom_le _ (hdeg _)).trans (le_max_left _ 1)
    · exact (totalDegree_clearDenom_le _ (hdeg _)).trans (le_max_left _ 1)
    · refine ((totalDegree_sub_le _ _).trans (max_le ((totalDegree_sub_le _ _).trans (max_le
        ((MvPolynomial.totalDegree_mul _ _).trans
          (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))
        (by simp [MvPolynomial.totalDegree_X]))) (by simp [MvPolynomial.totalDegree_X]))).trans
        (le_max_right _ 1)
  · ext e; by_cases he : #e = r + 1
    · rw [mem_stepUpHigh_edges_of_card he, mem_semiAlgHypergraph_edges_of_card he]
      let emb := e.orderEmbOfFin he
      let δ : Fin r → Fin N := fun a ↦ Pi.firstDiff (emb.strictMono a.castSucc_lt_succ).ne
      have hlin : ∀ a : Fin (r - 1),
          (semiAlgSignVec (stepUpHighPoint P ε) g emb ⟨4 * m + a.1, by omega⟩ = 1 ↔
            δ ⟨a.1, by omega⟩ < δ ⟨a.1 + 1, by omega⟩) ∧
          (semiAlgSignVec (stepUpHighPoint P ε) g emb ⟨4 * m + a.1, by omega⟩ = -1 ↔
            δ ⟨a.1 + 1, by omega⟩ < δ ⟨a.1, by omega⟩) := fun a ↦ by
        have hg_eq : g ⟨4 * m + a.1, by omega⟩ =
            MvPolynomial.C (2 : ℝ) * MvPolynomial.X (⟨a.1 + 1, by omega⟩, 0) -
              MvPolynomial.X (⟨a.1, by omega⟩, 0) - MvPolynomial.X (⟨a.1 + 2, by omega⟩, 0) := by
          simp only [g, show ¬ (4 * m + a.1 < m') by omega, show ¬ (4 * m + a.1 < 4 * m) by omega,
            ↓reduceDIte, show 4 * m + a.1 - 4 * m = a.1 by omega]
        have hab := emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.1) :
          (⟨a.1, by omega⟩ : Fin (r + 1)) < ⟨a.1 + 1, by omega⟩)
        have hbc := emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (a.1 + 1)) :
          (⟨a.1 + 1, by omega⟩ : Fin (r + 1)) < ⟨a.1 + 2, by omega⟩)
        have ⟨hp, hn⟩ := stepUpHighPoint_linear_sign P hε0 hε4.le hab hbc
        rw [semiAlgSignVec_apply, hg_eq, semiAlgEval_sub, semiAlgEval_sub, semiAlgEval_def,
          map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, semiAlgEval_X, semiAlgEval_X]
        rcases lt_or_gt_of_ne (Pi.firstDiff_ne_of_lt_of_lt hab hbc) with hlt | hgt
        · rw [_root_.sign_pos (hp hlt)]
          have hlt' : δ ⟨a.1, by omega⟩ < δ ⟨a.1 + 1, by omega⟩ := hlt
          exact ⟨⟨fun _ ↦ hlt', fun _ ↦ rfl⟩,
            ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (hlt'.trans h) (lt_irrefl _)⟩⟩
        · rw [_root_.sign_neg (hn hgt)]
          have hgt' : δ ⟨a.1 + 1, by omega⟩ < δ ⟨a.1, by omega⟩ := hgt
          exact ⟨⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (hgt'.trans h) (lt_irrefl _)⟩,
            ⟨fun _ ↦ hgt', fun _ ↦ rfl⟩⟩
      have hinc_iff : (∀ a : Fin (r - 1),
          semiAlgSignVec (stepUpHighPoint P ε) g emb ⟨4 * m + a.1, by omega⟩ = 1) ↔
          StrictMono δ := by simp_rw [(hlin _).1]; exact strictMono_fin_iff_adj
      have hdec_iff : (∀ a : Fin (r - 1),
          semiAlgSignVec (stepUpHighPoint P ε) g emb ⟨4 * m + a.1, by omega⟩ = -1) ↔
          StrictAnti δ := by
        simp_rw [(hlin _).2]
        exact strictMono_fin_iff_adj (α := OrderDual (Fin N)) (f := OrderDual.toDual ∘ δ)
      have hfwd_vec : (fun j : Fin m' ↦
          semiAlgSignVec (stepUpHighPoint P ε) g emb ⟨j.1, by omega⟩) =
          semiAlgSignVec P f δ := funext fun j ↦ by
        rw [semiAlgSignVec_apply, semiAlgSignVec_apply,
          show g ⟨j.1, by omega⟩ = clearDenom D (Equiv.refl (Fin r)) (f j) by simp [g, j.2]]
        exact hε_sign j false emb emb.strictMono
      have hrev_vec : (fun j : Fin m' ↦
          semiAlgSignVec (stepUpHighPoint P ε) g emb ⟨m' + j.1, by omega⟩) =
          semiAlgSignVec P f (δ ∘ Fin.rev) := funext fun j ↦ by
        have hgj : g ⟨m' + j.1, by omega⟩ = clearDenom D Fin.revPerm (f j) := by
          simp only [g, show ¬ (m' + j.1 < m') by omega,
            show m' + j.1 < 4 * m by omega, ↓reduceDIte]
          exact congrArg (fun idx ↦ clearDenom D Fin.revPerm (f idx))
            (Fin.ext (Nat.add_sub_cancel_left m' j.1))
        rw [semiAlgSignVec_apply, semiAlgSignVec_apply, hgj]
        exact hε_sign j true emb emb.strictMono
      change (((StrictMono δ ∨ StrictAnti δ) ∧ (univ.image δ) ∈ H.edges) ∨
        (¬ (StrictMono δ ∨ StrictAnti δ) ∧ ∃ h : 1 < r, δ ⟨0, by omega⟩ < δ ⟨1, h⟩)) ↔
        Φ' (semiAlgSignVec (stepUpHighPoint P ε) g emb) = true
      dsimp only [Φ']
      by_cases hsm : StrictMono δ
      · rw [ite_eq_left (hinc_iff.mpr hsm), hfwd_vec, hEq]
        simp only [hsm, true_or, true_and, not_true_eq_false, false_and, or_false]
        exact image_mem_semiAlgHypergraph_edges_of_strictMono hsm
      · by_cases hsa : StrictAnti δ
        · have hsm_rev : StrictMono (δ ∘ Fin.rev) := fun _ _ hab ↦ hsa (Fin.rev_lt_rev.mpr hab)
          have himg_rev : univ.image (δ ∘ Fin.rev) = univ.image δ := by
            ext x; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
            exact ⟨fun ⟨a, ha⟩ ↦ ⟨Fin.rev a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨Fin.rev a, by simpa using ha⟩⟩
          rw [ite_eq_right (mt hinc_iff.mp hsm), ite_eq_left (hdec_iff.mpr hsa), hrev_vec, hEq,
            ← himg_rev]
          simp only [hsm, hsa, or_true, true_and, not_true_eq_false, false_and, or_false]
          exact image_mem_semiAlgHypergraph_edges_of_strictMono hsm_rev
        · rw [ite_eq_right (mt hinc_iff.mp hsm), ite_eq_right (mt hdec_iff.mp hsa)]
          simp only [hsm, hsa, or_self, false_and, not_false_eq_true, true_and, false_or,
            decide_eq_true_eq]
          have h0 := (hlin ⟨0, by omega⟩).1
          exact ⟨fun ⟨_, h⟩ ↦ by simpa using h0.mpr h, fun h ↦ ⟨by omega, h0.mp (by simpa using h)⟩⟩
    · exact ⟨fun hm ↦ absurd (H.stepUpHigh.edge_card e hm) he,
        fun hm ↦ absurd (mem_semiAlgHypergraph_edges_iff.mp hm).1 he⟩

/-- Corollary of `IsSemiAlgOrder.stepUpHigh` yielding `IsSemiAlg` on `Lex (Fin N → Fin 2)`. -/
theorem IsSemiAlg.stepUpHigh (hr : 3 ≤ r) {H : UniformHypergraph r (Fin N)}
    (h : H.IsSemiAlgOrder d D m) :
    H.stepUpHigh.IsSemiAlg (d + 1) (max (2 * r * D) 1) (4 * m + (r - 1)) :=
  (h.stepUpHigh hr).isSemiAlg

end StepUpHigh

section Witnesses

private lemma w_lt_fd {a b : Fin 3 → Fin 2} {i : Fin 3}
    (hpre : ∀ j < i, a j = b j) (hlt : a i < b i) :
    ∃ h : toLex a < toLex b, Pi.firstDiff h.ne = i :=
  ⟨⟨i, hpre, hlt⟩, (Pi.firstDiff_eq_iff _).mpr ⟨hpre, hlt.ne⟩⟩

/-- `[Nontrivial]` non-vacuity and sharpness witnesses for `stepUpHigh` at `r = 3` on `Fin 3`. -/
theorem exists_nontrivial_stepUpHigh_witnesses :
    ∃ (H₁ H₂ : UniformHypergraph 3 (Fin 3)),
      H₁.stepUpHigh.edges.Nonempty ∧
      H₁.stepUpHigh.indepNum = 2 * H₁.indepNum + (3 - 3) ∧ H₁.stepUpHigh.indepNum = 4 ∧
      H₂.stepUpHigh.cliqueNum = 2 * H₂.cliqueNum + (3 - 3) ∧ H₂.stepUpHigh.cliqueNum = 4 := by
  let H₁ := complete 3 (Fin 3); let H₂ := empty 3 (Fin 3)
  have h1_ind : H₁.indepNum = 2 := by rw [indepNum_complete (by decide), Fintype.card_fin]; decide
  have h2_cl : H₂.cliqueNum = 2 := by rw [cliqueNum_empty (by decide), Fintype.card_fin]; decide
  obtain ⟨h1, d1⟩ := w_lt_fd (a := ![0, 0, 0]) (b := ![1, 0, 0]) (i := 0) (by decide) (by decide)
  obtain ⟨h2, d2⟩ := w_lt_fd (a := ![1, 0, 0]) (b := ![1, 1, 0]) (i := 1) (by decide) (by decide)
  obtain ⟨h3, d3⟩ := w_lt_fd (a := ![1, 1, 0]) (b := ![1, 1, 1]) (i := 2) (by decide) (by decide)
  obtain ⟨h4, d4⟩ := w_lt_fd (a := ![0, 0, 0]) (b := ![0, 0, 1]) (i := 2) (by decide) (by decide)
  obtain ⟨h5, d5⟩ := w_lt_fd (a := ![0, 0, 1]) (b := ![0, 1, 0]) (i := 1) (by decide) (by decide)
  obtain ⟨h6, d6⟩ := w_lt_fd (a := ![0, 1, 0]) (b := ![0, 1, 1]) (i := 2) (by decide) (by decide)
  obtain ⟨h7, d7⟩ := w_lt_fd (a := ![0, 0, 0]) (b := ![0, 1, 0]) (i := 1) (by decide) (by decide)
  obtain ⟨h8, d8⟩ := w_lt_fd (a := ![0, 1, 1]) (b := ![1, 0, 0]) (i := 0) (by decide) (by decide)
  let vEdge : Fin 4 → Lex (Fin 3 → Fin 2) :=
    ![toLex ![0, 0, 0], toLex ![1, 0, 0], toLex ![1, 1, 0], toLex ![1, 1, 1]]
  have hvEdge : StrictMono vEdge := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; exacts [h1, h2, h3]
  have h1_edge : univ.image vEdge ∈ H₁.stepUpHigh.edges := by
    rw [image_mem_stepUpHigh_edges_of_strictMono hvEdge]
    have hδ : (fun i : Fin 3 ↦ Pi.firstDiff (hvEdge i.castSucc_lt_succ).ne) = id :=
      funext fun i ↦ by fin_cases i; exacts [d1, d2, d3]
    exact Or.inl ⟨Or.inl (by rw [hδ]; exact strictMono_id),
      by rw [hδ]; exact mem_edges_complete.mpr (by simp)⟩
  let vInd : Fin 4 → Lex (Fin 3 → Fin 2) :=
    ![toLex ![0, 0, 0], toLex ![0, 0, 1], toLex ![0, 1, 0], toLex ![0, 1, 1]]
  have hvInd : StrictMono vInd := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; exacts [h4, h5, h6]
  have h1_notEdge : univ.image vInd ∉ H₁.stepUpHigh.edges := by
    rw [image_mem_stepUpHigh_edges_of_strictMono hvInd]
    have hδ : (fun i : Fin 3 ↦ Pi.firstDiff (hvInd i.castSucc_lt_succ).ne) = ![2, 1, 2] :=
      funext fun i ↦ by fin_cases i; exacts [d4, d5, d6]
    rw [hδ]; rintro (⟨hsm | hsa, _⟩ | ⟨_, _, hlt⟩)
    · have := hsm (by decide : (0 : Fin 3) < 1); simp at this
    · have := hsa (by decide : (1 : Fin 3) < 2); simp at this
    · simp at hlt
  have h1_ind_eq : H₁.stepUpHigh.indepNum = 4 := le_antisymm
    (by simpa [h1_ind] using indepNum_stepUpHigh_le (by decide) H₁) (by
      have hcard : #(univ.image vInd) = 4 := by
        rw [card_image_of_injective univ hvInd.injective, card_fin]
      exact hcard ▸ (isWeakIndep_iff.mpr fun e he heS ↦ h1_notEdge
        (eq_of_subset_of_card_le heS (by rw [hcard, H₁.stepUpHigh.edge_card e he]) ▸
          he)).card_le_indepNum)
  let vCl : Fin 4 → Lex (Fin 3 → Fin 2) :=
    ![toLex ![0, 0, 0], toLex ![0, 1, 0], toLex ![0, 1, 1], toLex ![1, 0, 0]]
  have hvCl : StrictMono vCl := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; exacts [h7, h6, h8]
  have h2_edge : univ.image vCl ∈ H₂.stepUpHigh.edges := by
    rw [image_mem_stepUpHigh_edges_of_strictMono hvCl]
    have hδ : (fun i : Fin 3 ↦ Pi.firstDiff (hvCl i.castSucc_lt_succ).ne) = ![1, 2, 0] :=
      funext fun i ↦ by fin_cases i; exacts [d7, d6, d8]
    rw [hδ]; refine Or.inr ⟨?_, by decide, by decide⟩
    rintro (hsm | hsa)
    · have := hsm (by decide : (1 : Fin 3) < 2); simp at this
    · have := hsa (by decide : (0 : Fin 3) < 1); simp at this
  have h2_cl_eq : H₂.stepUpHigh.cliqueNum = 4 := le_antisymm
    (by simpa [h2_cl] using cliqueNum_stepUpHigh_le (by decide) H₂) (by
      have hcard : #(univ.image vCl) = 4 := by
        rw [card_image_of_injective univ hvCl.injective, card_fin]
      exact hcard ▸ (isClique_iff.mpr fun e he heS ↦
        eq_of_subset_of_card_le heS (by rw [hcard, he]) ▸ h2_edge).card_le_cliqueNum)
  exact ⟨H₁, H₂, ⟨_, h1_edge⟩, by omega, h1_ind_eq, by omega, h2_cl_eq⟩

end Witnesses

end TauCeti.UniformHypergraph
