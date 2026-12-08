module

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.HypergraphRegularity.RandomRamseyRado
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import PaperLib.Combinatorics.HypergraphRegularity.KlrContainers
import PaperLib.Combinatorics.HypergraphRegularity.KlrCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Proof of the Probabilistic KŁR Theorem (under standard Lean axioms)

This module proves `SimpleGraph.probabilistic_klr_aux`, the unfolded form of the deletion-resilient
probabilistic KŁR theorem `SimpleGraph.probabilistic_klr`, under standard Lean axioms:

1. **Forest case**: delegated to `SimpleGraph.probabilistic_klr_forest` (`KlrCounting.lean`).
2. **2-core case**: combines the `1 < m_2(F)` lower bound and one-sided dense counting
   contrapositive (`KlrCounting.lean`) with the canonical copy-hypergraph codegree bound, the (under
   standard Lean axioms) disjoint-increment container theorem (`KlrContainers.lean`), a
   fingerprint-conditioned
   Chernoff upper-tail bound, and a union bound over all `≤ m ^ (m * n)` equitable partitions.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Partition Coordinates, Copy-Hypergraph, and Codegree Boundedness -/

section CopyHypergraph

private lemma edgeSampleGraph_edgeFinset_subset {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) : (edgeSampleGraph E).edgeFinset ⊆ E := by
  intro e he
  induction e using Sym2.ind with
  | _ x y => exact (edgeSampleGraph_adj.mp (mem_edgeFinset.mp he)).1

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (g : ι → Finset α) {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s.biUnion g, w x ≤ ∑ i ∈ s, ∑ x ∈ g i, w x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    linarith [sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := w),
      sum_nonneg fun x (_ : x ∈ g a ∩ s.biUnion g) ↦ hw x]

private lemma mul_le_p_mul_sq_of_one_lt_m2 {m2 C p : ℝ} {n : ℕ}
    (hm2 : 1 < m2) (hC : 0 < C) (hn : 1 ≤ n)
    (hpC : C * (n : ℝ) ^ (-(1 / m2)) ≤ p) :
    C * (n : ℝ) ≤ p * (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp : (-1 : ℝ) ≤ -(1 / m2) := by
    have : 1 / m2 ≤ 1 := (div_le_one (by linarith)).mpr hm2.le
    linarith
  have hrpow : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(1 / m2)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp
  have hCn : C / (n : ℝ) ≤ p := by
    calc C / (n : ℝ) = C * (n : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ C * (n : ℝ) ^ (-(1 / m2)) := mul_le_mul_of_nonneg_left hrpow hC.le
      _ ≤ p := hpC
  have hCpn : C ≤ p * (n : ℝ) := (div_le_iff₀ hn0).mp hCn
  nlinarith

private noncomputable def validPartitions (m n : ℕ) :
    Finset (Fin m → Finset (Fin (m * n))) := by
  classical
  exact (Fintype.piFinset fun _ : Fin m ↦ (univ : Finset (Fin (m * n))).powerset).filter
    fun V ↦ Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ ∀ i, #(V i) = n

private lemma mem_validPartitions {m n : ℕ} {V : Fin m → Finset (Fin (m * n))} :
    V ∈ validPartitions m n ↔
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ ∀ i, #(V i) = n := by
  classical
  simp only [validPartitions, mem_filter, Fintype.mem_piFinset, mem_powerset, subset_univ,
    implies_true, true_and]

private lemma biUnion_validPartition_eq_univ {m n : ℕ} {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n) :
    univ.biUnion V = univ := by
  refine eq_of_subset_of_card_le (subset_univ _) ?_
  rw [card_biUnion fun i _ j _ hij ↦ hdisj hij,
    sum_congr rfl fun i _ ↦ hcard i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    card_univ, Fintype.card_fin]

private noncomputable def partBlock {m n : ℕ} (hm : 3 ≤ m)
    (V : Fin m → Finset (Fin (m * n))) (x : Fin (m * n)) : Fin m := by
  classical exact if h : ∃ i : Fin m, x ∈ V i then h.choose else ⟨0, by omega⟩

private lemma partBlock_eq_iff {m n : ℕ} (hm : 3 ≤ m) {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n)
    (x : Fin (m * n)) (i : Fin m) :
    partBlock hm V x = i ↔ x ∈ V i := by
  have hex : ∃ j : Fin m, x ∈ V j := by
    have hmem : x ∈ univ.biUnion V := by
      rw [biUnion_validPartition_eq_univ hdisj hcard]; exact mem_univ x
    rcases mem_biUnion.mp hmem with ⟨j, _, hxj⟩
    exact ⟨j, hxj⟩
  have hblk : partBlock hm V x = hex.choose := by
    dsimp only [partBlock]; simp only [hex, ↓reduceDIte]
  rw [hblk]
  constructor
  · intro hEq; exact hEq ▸ hex.choose_spec
  · intro hxi
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec hxi

private lemma card_validPartitions_le {m n : ℕ} (hm : 3 ≤ m) :
    #(validPartitions m n) ≤ m ^ (m * n) := by
  calc #(validPartitions m n)
      ≤ #(univ : Finset (Fin (m * n) → Fin m)) := by
        refine card_le_card_of_injOn (partBlock hm) (fun _ _ ↦ mem_univ _) ?_
        intro V₁ hV₁ V₂ hV₂ hEq
        rcases mem_validPartitions.mp hV₁ with ⟨hd₁, hc₁⟩
        rcases mem_validPartitions.mp hV₂ with ⟨hd₂, hc₂⟩
        funext i; ext x
        rw [← partBlock_eq_iff hm hd₁ hc₁ x i, ← partBlock_eq_iff hm hd₂ hc₂ x i, hEq]
    _ = m ^ (m * n) := by rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private noncomputable def partEdgeGround {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (V : Fin m → Finset (Fin (m * n))) : Finset (Sym2 (Fin (m * n))) :=
  (⊤ : SimpleGraph (Fin (m * n))).edgeFinset.filter fun e ↦
    e.map (partBlock hm V) ∈ F.edgeFinset

private lemma mem_partEdgeGround_of_pairEdges {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n)
    {i j : Fin m} (hij : F.Adj i j) :
    pairEdges (V i) (V j) ⊆ partEdgeGround hm F V := by
  intro e he
  rcases mem_pairEdges.mp he with ⟨x, hx, y, hy, rfl⟩
  have hne : i ≠ j := F.ne_of_adj hij
  refine mem_filter.mpr ⟨pairEdges_subset_top_edgeFinset (hdisj hne) he, ?_⟩
  rw [Sym2.map_mk, (partBlock_eq_iff hm hdisj hcard x i).mpr hx,
    (partBlock_eq_iff hm hdisj hcard y j).mpr hy]
  exact mem_edgeFinset.mpr hij

private lemma card_partEdgeGround {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n) :
    #(partEdgeGround hm F V) = #F.edgeFinset * n ^ 2 := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun e : Sym2 (Fin (m * n)) ↦ e.map (partBlock hm V))
    (s := partEdgeGround hm F V) (t := F.edgeFinset) fun e he ↦ (mem_filter.mp he).2]
  have hfib : ∀ e₀ ∈ F.edgeFinset,
      #((partEdgeGround hm F V).filter fun e ↦ e.map (partBlock hm V) = e₀) = n ^ 2 := by
    intro e₀ he₀
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hij : F.Adj i j := mem_edgeFinset.mp he₀
      have hne : i ≠ j := F.ne_of_adj hij
      have hset : (partEdgeGround hm F V).filter (fun e ↦ e.map (partBlock hm V) = s(i, j)) =
          pairEdges (V i) (V j) := by
        ext e
        simp only [mem_filter, mem_pairEdges]
        constructor
        · rintro ⟨_, hmap⟩
          induction e using Sym2.ind with
          | _ x y =>
            rw [Sym2.map_mk] at hmap
            rcases Sym2.eq_iff.mp hmap with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact ⟨x, (partBlock_eq_iff hm hdisj hcard x i).mp hx,
                y, (partBlock_eq_iff hm hdisj hcard y j).mp hy, rfl⟩
            · exact ⟨y, (partBlock_eq_iff hm hdisj hcard y i).mp hy,
                x, (partBlock_eq_iff hm hdisj hcard x j).mp hx, Sym2.eq_swap⟩
        · rintro ⟨x, hx, y, hy, rfl⟩
          refine ⟨mem_partEdgeGround_of_pairEdges hm F hdisj hcard hij
            (mem_pairEdges.mpr ⟨x, hx, y, hy, rfl⟩), ?_⟩
          rw [Sym2.map_mk, (partBlock_eq_iff hm hdisj hcard x i).mpr hx,
            (partBlock_eq_iff hm hdisj hcard y j).mpr hy]
      rw [hset, card_pairEdges_of_disjoint (hdisj hne), hcard i, hcard j, sq]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]

private def activeVerts {m : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] :
    Finset (Fin m) :=
  univ.filter fun i ↦ ∃ j : Fin m, F.Adj i j

private def copyEdgeSet {m n : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (f : ↥(activeVerts F) → Fin (m * n)) : Finset (Sym2 (Fin (m * n))) :=
  (((activeVerts F).attach ×ˢ (activeVerts F).attach).filter
    fun p ↦ F.Adj p.1.1 p.2.1).image fun p ↦ s(f p.1, f p.2)

private lemma mem_copyEdgeSet {m n : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (f : ↥(activeVerts F) → Fin (m * n)) {e : Sym2 (Fin (m * n))} :
    e ∈ copyEdgeSet F f ↔
      ∃ i j : ↥(activeVerts F), F.Adj i.1 j.1 ∧ s(f i, f j) = e := by
  simp only [copyEdgeSet, mem_image, mem_filter, mem_product, mem_attach, true_and, Prod.exists]

private lemma copyEdgeSet_subset_partEdgeGround {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n)
    {f : ↥(activeVerts F) → Fin (m * n)} (hf : ∀ i, f i ∈ V i.1) :
    copyEdgeSet F f ⊆ partEdgeGround hm F V := by
  intro e he
  rcases (mem_copyEdgeSet F f).mp he with ⟨i, j, hij, rfl⟩
  exact mem_partEdgeGround_of_pairEdges hm F hdisj hcard hij
    (mem_pairEdges.mpr ⟨f i, hf i, f j, hf j, rfl⟩)

private lemma map_partBlock_injOn_copyEdgeSet {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n)
    {f : ↥(activeVerts F) → Fin (m * n)} (hf : ∀ i, f i ∈ V i.1) :
    Set.InjOn (fun e : Sym2 (Fin (m * n)) ↦ e.map (partBlock hm V)) (copyEdgeSet F f : Set _) := by
  intro e₁ he₁ e₂ he₂ hEq
  rcases (mem_copyEdgeSet F f).mp he₁ with ⟨i₁, j₁, _, rfl⟩
  rcases (mem_copyEdgeSet F f).mp he₂ with ⟨i₂, j₂, _, rfl⟩
  dsimp only at hEq
  rw [Sym2.map_mk, Sym2.map_mk,
    (partBlock_eq_iff hm hdisj hcard _ _).mpr (hf i₁),
    (partBlock_eq_iff hm hdisj hcard _ _).mpr (hf j₁),
    (partBlock_eq_iff hm hdisj hcard _ _).mpr (hf i₂),
    (partBlock_eq_iff hm hdisj hcard _ _).mpr (hf j₂)] at hEq
  rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hi : i₁ = i₂ := Subtype.ext h1
    have hj : j₁ = j₂ := Subtype.ext h2
    rw [hi, hj]
  · have hi : i₁ = j₂ := Subtype.ext h1
    have hj : j₁ = i₂ := Subtype.ext h2
    rw [hi, hj, Sym2.eq_swap]

private lemma card_copyEdgeSet {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n)
    {f : ↥(activeVerts F) → Fin (m * n)} (hf : ∀ i, f i ∈ V i.1) :
    #(copyEdgeSet F f) = #F.edgeFinset := by
  refine card_bij (fun e _ ↦ e.map (partBlock hm V)) ?_ ?_ ?_
  · intro e he
    exact (mem_filter.mp (copyEdgeSet_subset_partEdgeGround hm F hdisj hcard hf he)).2
  · exact map_partBlock_injOn_copyEdgeSet hm F hdisj hcard hf
  · intro e₀ he₀
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hij : F.Adj i j := mem_edgeFinset.mp he₀
      have hi : i ∈ activeVerts F := mem_filter.mpr ⟨mem_univ i, j, hij⟩
      have hj : j ∈ activeVerts F := mem_filter.mpr ⟨mem_univ j, i, hij.symm⟩
      refine ⟨s(f ⟨i, hi⟩, f ⟨j, hj⟩),
        (mem_copyEdgeSet F f).mpr ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, rfl⟩, ?_⟩
      rw [Sym2.map_mk, (partBlock_eq_iff hm hdisj hcard _ _).mpr (hf _),
        (partBlock_eq_iff hm hdisj hcard _ _).mpr (hf _)]

private noncomputable def copyEdgeSub {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (V : Fin m → Finset (Fin (m * n))) (f : ↥(activeVerts F) → Fin (m * n)) :
    Finset ↥(partEdgeGround hm F V) :=
  (partEdgeGround hm F V).attach.filter fun e ↦ e.1 ∈ copyEdgeSet F f

private lemma card_copyEdgeSub {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n)
    {f : ↥(activeVerts F) → Fin (m * n)} (hf : ∀ i, f i ∈ V i.1) :
    #(copyEdgeSub hm F V f) = #F.edgeFinset := by
  rw [← card_copyEdgeSet hm F hdisj hcard hf]
  refine card_bij (fun e _ ↦ e.1) (fun _ he ↦ (mem_filter.mp he).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
  exact ⟨⟨e, copyEdgeSet_subset_partEdgeGround hm F hdisj hcard hf he⟩,
    mem_filter.mpr ⟨mem_attach _ _, he⟩, rfl⟩

private lemma copyEdgeSub_injOn {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n) :
    Set.InjOn (copyEdgeSub hm F V)
      ((Fintype.piFinset fun i : ↥(activeVerts F) ↦ V i.1) : Set _) := by
  intro f₁ hf₁ f₂ hf₂ hEq
  have hf₁' : ∀ i, f₁ i ∈ V i.1 := Fintype.mem_piFinset.mp hf₁
  have hf₂' : ∀ i, f₂ i ∈ V i.1 := Fintype.mem_piFinset.mp hf₂
  funext i
  obtain ⟨j, hij⟩ := (mem_filter.mp i.2).2
  have hj : j ∈ activeVerts F := mem_filter.mpr ⟨mem_univ j, i.1, hij.symm⟩
  have he₁ : s(f₁ i, f₁ ⟨j, hj⟩) ∈ copyEdgeSet F f₁ :=
    (mem_copyEdgeSet F f₁).mpr ⟨i, ⟨j, hj⟩, hij, rfl⟩
  let eSub : ↥(partEdgeGround hm F V) :=
    ⟨s(f₁ i, f₁ ⟨j, hj⟩), copyEdgeSet_subset_partEdgeGround hm F hdisj hcard hf₁' he₁⟩
  have hmem₁ : eSub ∈ copyEdgeSub hm F V f₁ := mem_filter.mpr ⟨mem_attach _ _, he₁⟩
  have hmem₂ : eSub ∈ copyEdgeSub hm F V f₂ := hEq ▸ hmem₁
  have he₂ : s(f₁ i, f₁ ⟨j, hj⟩) ∈ copyEdgeSet F f₂ := (mem_filter.mp hmem₂).2
  rcases (mem_copyEdgeSet F f₂).mp he₂ with ⟨a, c, _, hpair⟩
  rcases Sym2.eq_iff.mp hpair with ⟨ha, _⟩ | ⟨_, hc⟩
  · have hai : a = i := Subtype.ext <| by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (hf₂' a) (ha ▸ hf₁' i)
    exact (hai ▸ ha).symm
  · have hci : c = i := Subtype.ext <| by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (hf₂' c) (hc ▸ hf₁' i)
    exact (hci ▸ hc).symm

private noncomputable def copyHypergraph {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n) :
    TauCeti.UniformHypergraph #F.edgeFinset ↥(partEdgeGround hm F V) where
  edges := (Fintype.piFinset fun i : ↥(activeVerts F) ↦ V i.1).image (copyEdgeSub hm F V)
  edge_card := fun e he ↦ by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    exact card_copyEdgeSub hm F hdisj hcard (Fintype.mem_piFinset.mp hf)

private lemma card_edges_copyHypergraph {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n) :
    #(copyHypergraph hm F hdisj hcard).edges = n ^ #(activeVerts F) := by
  dsimp only [copyHypergraph]
  rw [card_image_of_injOn (copyEdgeSub_injOn hm F hdisj hcard), Fintype.card_piFinset,
    prod_congr rfl fun i _ ↦ hcard i.1, prod_const, card_univ, Fintype.card_coe]

private lemma card_induce_copyHypergraph {m n : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n)
    (C' : Finset ↥(partEdgeGround hm F V)) :
    #((copyHypergraph hm F hdisj hcard).induce C').edges =
      #(copiesOn F (activeVerts F) V (C'.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  refine (card_bij (fun f _ ↦ copyEdgeSub hm F V f) ?_ ?_ ?_).symm
  · intro f hf
    rcases mem_copiesOn.mp hf with ⟨hfV, hfC⟩
    rw [TauCeti.UniformHypergraph.mem_induce_edges_iff]
    refine ⟨mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hfV, rfl⟩, fun e he ↦ ?_⟩
    rcases (mem_copyEdgeSet F f).mp (mem_filter.mp he).2 with ⟨i, j, hij, hfe⟩
    have hmem : e.1 ∈ C'.map ⟨Subtype.val, Subtype.val_injective⟩ := hfe ▸ hfC i j hij
    rcases mem_map.mp hmem with ⟨e', he'C, hval⟩
    exact Subtype.ext hval ▸ he'C
  · intro f₁ hf₁ f₂ hf₂ hEq
    exact copyEdgeSub_injOn hm F hdisj hcard
      (Fintype.mem_piFinset.mpr (mem_copiesOn.mp hf₁).1)
      (Fintype.mem_piFinset.mpr (mem_copiesOn.mp hf₂).1) hEq
  · intro e he
    rw [TauCeti.UniformHypergraph.mem_induce_edges_iff] at he
    rcases mem_image.mp he.1 with ⟨f, hfpi, rfl⟩
    refine ⟨f, mem_copiesOn.mpr ⟨Fintype.mem_piFinset.mp hfpi, fun i j hij ↦ ?_⟩, rfl⟩
    have hmem : s(f i, f j) ∈ copyEdgeSet F f := (mem_copyEdgeSet F f).mpr ⟨i, j, hij, rfl⟩
    have hsub : (⟨s(f i, f j), copyEdgeSet_subset_partEdgeGround hm F hdisj hcard
        (Fintype.mem_piFinset.mp hfpi) hmem⟩ : ↥(partEdgeGround hm F V)) ∈ C' :=
      he.2 (mem_filter.mpr ⟨mem_attach _ _, hmem⟩)
    exact mem_map.mpr ⟨_, hsub, rfl⟩

private lemma isWeakIndep_copyHypergraph_of_no_copy {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n)
    (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj]
    (hfree : ¬ ∃ f : Fin m → Fin (m * n),
      (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)) :
    (copyHypergraph hm F hdisj hcard).IsWeakIndep
      ((partEdgeGround hm F V).attach.filter fun e ↦ e.1 ∈ H'.edgeFinset) := by
  rw [TauCeti.UniformHypergraph.isWeakIndep_iff]
  intro e he hsub
  rcases mem_image.mp he with ⟨f, hfpi, rfl⟩
  have hfV : ∀ i, f i ∈ V i.1 := Fintype.mem_piFinset.mp hfpi
  have hne : ∀ i : Fin m, (V i).Nonempty := fun i ↦ card_pos.mp (by rw [hcard i]; omega)
  refine hfree ⟨fun i ↦ if hi : i ∈ activeVerts F then f ⟨i, hi⟩ else (hne i).choose, ?_, ?_⟩
  · intro i; dsimp only; split_ifs with hi
    · exact hfV ⟨i, hi⟩
    · exact (hne i).choose_spec
  · intro i j hij
    have hi : i ∈ activeVerts F := mem_filter.mpr ⟨mem_univ i, j, hij⟩
    have hj : j ∈ activeVerts F := mem_filter.mpr ⟨mem_univ j, i, hij.symm⟩
    simp only [hi, hj, ↓reduceDIte]
    have hmem : s(f ⟨i, hi⟩, f ⟨j, hj⟩) ∈ copyEdgeSet F f :=
      (mem_copyEdgeSet F f).mpr ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, rfl⟩
    let eSub : ↥(partEdgeGround hm F V) :=
      ⟨s(f ⟨i, hi⟩, f ⟨j, hj⟩), copyEdgeSet_subset_partEdgeGround hm F hdisj hcard hfV hmem⟩
    have hI := hsub (show eSub ∈ copyEdgeSub hm F V f from mem_filter.mpr ⟨mem_attach _ _, hmem⟩)
    exact mem_edgeFinset.mp (mem_filter.mp hI).2

private lemma isCodegreeBounded_copyHypergraph {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hcard : ∀ i, #(V i) = n)
    (hm2_pos : 0 < F.toUniformHypergraph.maxDensity) :
    (copyHypergraph hm F hdisj hcard).IsCodegreeBounded (#F.edgeFinset : ℝ)
      ((n : ℝ) ^ (-(1 / F.toUniformHypergraph.maxDensity))) := by
  let r := #F.edgeFinset
  let m2 := F.toUniformHypergraph.maxDensity
  let τ : ℝ := (n : ℝ) ^ (-(1 / m2))
  let ℋ := copyHypergraph hm F hdisj hcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hn_pos _
  rw [TauCeti.UniformHypergraph.isCodegreeBounded_iff]
  intro ℓ hℓ1 hℓr T' hT'
  by_cases hcz : ℋ.codegree T' = 0
  · rw [hcz, Nat.cast_zero, zero_mul]; positivity
  · have hcp : 0 < ℋ.codegree T' := Nat.pos_of_ne_zero hcz
    rw [TauCeti.UniformHypergraph.codegree_def] at hcp
    obtain ⟨e₀, he₀⟩ := card_pos.mp hcp
    rcases mem_filter.mp he₀ with ⟨he₀ℋ, hT'e₀⟩
    rcases mem_image.mp he₀ℋ with ⟨f₀, hf₀pi, rfl⟩
    have hf₀ : ∀ i, f₀ i ∈ V i.1 := Fintype.mem_piFinset.mp hf₀pi
    let T : Finset (Sym2 (Fin (m * n))) := T'.image Subtype.val
    have hTsub0 : T ⊆ copyEdgeSet F f₀ := fun e he ↦ by
      rcases mem_image.mp he with ⟨e', he'T', rfl⟩
      exact (mem_filter.mp (hT'e₀ he'T')).2
    have hTcard : #T = ℓ := by
      rw [card_image_of_injective T' Subtype.val_injective, hT']
    let ET : Finset (Finset (Fin m)) := T.image fun e ↦ (e.map (partBlock hm V)).toFinset
    have hETsub : ET ⊆ F.toUniformHypergraph.edges := fun eF heF ↦ by
      rcases mem_image.mp heF with ⟨e, heT, rfl⟩
      have hground := copyEdgeSet_subset_partEdgeGround hm F hdisj hcard hf₀ (hTsub0 heT)
      have hemap : e.map (partBlock hm V) ∈ F.edgeFinset := (mem_filter.mp hground).2
      generalize e.map (partBlock hm V) = e₀' at hemap ⊢
      induction e₀' using Sym2.ind with
      | _ a c =>
        rw [Sym2.toFinset_mk_eq]
        exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (mem_edgeFinset.mp hemap)
    have hETcard : #ET = ℓ := by
      rw [← hTcard]
      refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
      have hmap_eq : e₁.map (partBlock hm V) = e₂.map (partBlock hm V) := by
        have h1 : e₁.map (partBlock hm V) ∈ F.edgeFinset :=
          (mem_filter.mp (copyEdgeSet_subset_partEdgeGround hm F hdisj hcard hf₀
            (hTsub0 he₁))).2
        have h2 : e₂.map (partBlock hm V) ∈ F.edgeFinset :=
          (mem_filter.mp (copyEdgeSet_subset_partEdgeGround hm F hdisj hcard hf₀
            (hTsub0 he₂))).2
        generalize e₁.map (partBlock hm V) = z₁ at h1 hEq ⊢
        generalize e₂.map (partBlock hm V) = z₂ at h2 hEq ⊢
        induction z₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction z₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have hne₁ : a₁ ≠ b₁ := F.ne_of_adj (mem_edgeFinset.mp h1)
            rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
            have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin m)) := hEq ▸ mem_insert_self a₁ {b₁}
            have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin m)) :=
              hEq ▸ mem_insert_of_mem (mem_singleton_self b₁)
            rcases mem_insert.mp ha₁ with rfl | ha₁'
            · rcases mem_insert.mp hb₁ with hba | hb₁'
              · exact absurd hba.symm hne₁
              · rw [mem_singleton.mp hb₁']
            · have ha₁'' : a₁ = b₂ := mem_singleton.mp ha₁'
              rcases mem_insert.mp hb₁ with rfl | hb₁'
              · rw [ha₁'', Sym2.eq_swap]
              · exact absurd (ha₁''.trans (mem_singleton.mp hb₁').symm) hne₁
      exact map_partBlock_injOn_copyEdgeSet hm F hdisj hcard hf₀
        (hTsub0 he₁) (hTsub0 he₂) hmap_eq
    let WT : Finset (Fin m) := ET.biUnion id
    have hWTsub : WT ⊆ activeVerts F := fun i hi ↦ by
      rcases mem_biUnion.mp hi with ⟨eF, heF, hiF⟩
      rcases card_eq_two.mp (F.toUniformHypergraph.edge_card eF (hETsub heF)) with
        ⟨a, c, _, rfl⟩
      have hac : F.Adj a c := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp (hETsub heF)
      rcases mem_insert.mp hiF with rfl | hmem
      · exact mem_filter.mpr ⟨mem_univ i, c, hac⟩
      · rw [mem_singleton.mp hmem]; exact mem_filter.mpr ⟨mem_univ c, a, hac.symm⟩
    have hWT2 : 2 ≤ #WT := by
      have hne : ET.Nonempty := card_pos.mp (by omega)
      obtain ⟨eF, heF⟩ := hne
      calc 2 = #eF := (F.toUniformHypergraph.edge_card eF (hETsub heF)).symm
        _ ≤ #WT := card_le_card fun x hx ↦ mem_biUnion.mpr ⟨eF, heF, hx⟩
    have hWT_agree : ∀ f ∈ Fintype.piFinset (fun i : ↥(activeVerts F) ↦ V i.1),
        T' ⊆ copyEdgeSub hm F V f → ∀ i : ↥(activeVerts F), i.1 ∈ WT → f i = f₀ i := by
      intro f hfpi hTf i hiWT
      have hfV : ∀ a, f a ∈ V a.1 := Fintype.mem_piFinset.mp hfpi
      rcases mem_biUnion.mp hiWT with ⟨eF, heF, hiF⟩
      rcases mem_image.mp heF with ⟨e, heT, rfl⟩
      rcases mem_image.mp heT with ⟨e', he'T', rfl⟩
      have he_f₀ : e'.1 ∈ copyEdgeSet F f₀ := (mem_filter.mp (hT'e₀ he'T')).2
      have he_f : e'.1 ∈ copyEdgeSet F f := (mem_filter.mp (hTf he'T')).2
      rcases (mem_copyEdgeSet F f₀).mp he_f₀ with ⟨a₀, c₀, _, heq₀⟩
      rcases (mem_copyEdgeSet F f).mp he_f with ⟨a, c, _, heq⟩
      have hmap₀ : e'.1.map (partBlock hm V) = s(a₀.1, c₀.1) := by
        rw [← heq₀, Sym2.map_mk, (partBlock_eq_iff hm hdisj hcard _ _).mpr (hf₀ a₀),
          (partBlock_eq_iff hm hdisj hcard _ _).mpr (hf₀ c₀)]
      have hi_mem : i.1 ∈ s(a₀.1, c₀.1) := by
        rw [← hmap₀]; exact Sym2.mem_toFinset.mp hiF
      have hpair : s(f a, f c) = s(f₀ a₀, f₀ c₀) := heq.trans heq₀.symm
      have hfi_mem : f₀ i ∈ s(f₀ a₀, f₀ c₀) := by
        rcases Sym2.mem_iff.mp hi_mem with h1 | h1
        · rw [Subtype.ext h1]; exact Sym2.mem_mk_left _ _
        · rw [Subtype.ext h1]; exact Sym2.mem_mk_right _ _
      have hfi_mem2 : f₀ i ∈ s(f a, f c) := hpair ▸ hfi_mem
      rcases Sym2.mem_iff.mp hfi_mem2 with h1 | h1
      · have hai : a = i := Subtype.ext <| by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) (hfV a) (h1 ▸ hf₀ i)
        exact (hai ▸ h1).symm
      · have hci : c = i := Subtype.ext <| by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) (hfV c) (h1 ▸ hf₀ i)
        exact (hci ▸ h1).symm
    have hcodeg_le : ℋ.codegree T' ≤ n ^ (#(activeVerts F) - #WT) := by
      rw [TauCeti.UniformHypergraph.codegree_def]
      have hsub_img : ℋ.edges.filter (T' ⊆ ·) ⊆
          ((Fintype.piFinset fun i : ↥(activeVerts F) ↦ V i.1).filter
            (fun f ↦ T' ⊆ copyEdgeSub hm F V f)).image (copyEdgeSub hm F V) := by
        intro e he
        rcases mem_filter.mp he with ⟨heℋ, hTe⟩
        rcases mem_image.mp heℋ with ⟨f, hfpi, rfl⟩
        exact mem_image.mpr ⟨f, mem_filter.mpr ⟨hfpi, hTe⟩, rfl⟩
      have h1 : #(ℋ.edges.filter (T' ⊆ ·)) ≤
          #((Fintype.piFinset fun i : ↥(activeVerts F) ↦ V i.1).filter
            (fun f ↦ T' ⊆ copyEdgeSub hm F V f)) :=
        (card_le_card hsub_img).trans card_image_le
      have h2 : #((Fintype.piFinset fun i : ↥(activeVerts F) ↦ V i.1).filter
            (fun f ↦ T' ⊆ copyEdgeSub hm F V f)) ≤
          #(Fintype.piFinset fun i : ↥(activeVerts F \ WT) ↦ V i.1) := by
        refine card_le_card_of_injOn
          (fun f (i : ↥(activeVerts F \ WT)) ↦ f ⟨i.1, (mem_sdiff.mp i.2).1⟩) ?_ ?_
        · intro f hf
          exact Fintype.mem_piFinset.mpr fun i ↦
            Fintype.mem_piFinset.mp (mem_filter.mp hf).1 ⟨i.1, (mem_sdiff.mp i.2).1⟩
        · intro f₁ hf₁ f₂ hf₂ hEq
          rcases mem_filter.mp hf₁ with ⟨hpi₁, hT₁⟩
          rcases mem_filter.mp hf₂ with ⟨hpi₂, hT₂⟩
          funext i
          by_cases hiWT : i.1 ∈ WT
          · rw [hWT_agree f₁ hpi₁ hT₁ i hiWT, hWT_agree f₂ hpi₂ hT₂ i hiWT]
          · exact congrFun hEq ⟨i.1, mem_sdiff.mpr ⟨i.2, hiWT⟩⟩
      have h3 : #(Fintype.piFinset fun i : ↥(activeVerts F \ WT) ↦ V i.1) =
          n ^ (#(activeVerts F) - #WT) := by
        rw [Fintype.card_piFinset, prod_congr rfl fun i _ ↦ hcard i.1, prod_const, card_univ,
          Fintype.card_coe, card_sdiff_of_subset hWTsub]
      exact (h1.trans h2).trans_eq h3
    have hexp_le : (((ℓ - 1 : ℕ) : ℝ)) / m2 ≤ (#WT : ℝ) - 2 := by
      rcases eq_or_lt_of_le hℓ1 with rfl | hℓ2
      · simp only [Nat.sub_self, Nat.cast_zero, zero_div]
        have : (2 : ℝ) ≤ (#WT : ℝ) := by exact_mod_cast hWT2
        linarith
      · have hET2 : 2 ≤ #ET := by omega
        have hWT3 : 3 ≤ #WT := by
          obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp (by omega : 1 < #ET)
          have hc₁ : #e₁ = 2 := F.toUniformHypergraph.edge_card e₁ (hETsub he₁)
          have hc₂ : #e₂ = 2 := F.toUniformHypergraph.edge_card e₂ (hETsub he₂)
          have hnot_sub : ¬ e₂ ⊆ e₁ := fun hsub ↦
            hne (eq_of_subset_of_card_le hsub (by omega)).symm
          obtain ⟨v, hv₂, hv₁⟩ := not_subset.mp hnot_sub
          have hins : insert v e₁ ⊆ WT := insert_subset
            (mem_biUnion.mpr ⟨e₂, he₂, hv₂⟩) (fun x hx ↦ mem_biUnion.mpr ⟨e₁, he₁, hx⟩)
          calc 3 = #(insert v e₁) := by rw [card_insert_of_notMem hv₁, hc₁]
            _ ≤ #WT := card_le_card hins
        have hden : (0 : ℝ) < (#WT : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (#WT : ℝ) := by exact_mod_cast hWT3
          linarith
        have hm2_ge := TauCeti.UniformHypergraph.le_maxDensity_of_subset
          (F := F.toUniformHypergraph) hETsub hET2
        have hsub_cast : ((ℓ - 1 : ℕ) : ℝ) = (#ET : ℝ) - 1 := by
          rw [hETcard, Nat.cast_sub hℓ1, Nat.cast_one]
        rw [hsub_cast]
        have hmul : (#ET : ℝ) - 1 ≤ m2 * ((#WT : ℝ) - 2) := (div_le_iff₀ hden).mp hm2_ge
        exact (div_le_iff₀ hm2_pos).mpr (by linarith)
    have hUV : (Fintype.card ↥(partEdgeGround hm F V) : ℝ) = (r : ℝ) * (n : ℝ) ^ 2 := by
      rw [Fintype.card_coe, card_partEdgeGround hm F hdisj hcard]; push_cast; rfl
    have hHcard : (#ℋ.edges : ℝ) = (n : ℝ) ^ #(activeVerts F) := by
      rw [card_edges_copyHypergraph hm F hdisj hcard]; push_cast; rfl
    rw [hUV, hHcard]
    have hWTleV0 : #WT ≤ #(activeVerts F) := card_le_card hWTsub
    have hcast_lhs : ((n : ℝ) ^ (#(activeVerts F) - #WT)) * (n : ℝ) ^ 2 =
        (n : ℝ) ^ ((#(activeVerts F) : ℝ) - ((#WT : ℝ) - 2)) := by
      rw [← pow_add, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_add, Nat.cast_sub hWTleV0, Nat.cast_ofNat]
      ring
    have hcast_rhs : τ ^ (ℓ - 1) * (n : ℝ) ^ #(activeVerts F) =
        (n : ℝ) ^ ((#(activeVerts F) : ℝ) - ((ℓ - 1 : ℕ) : ℝ) / m2) := by
      dsimp only [τ]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / m2))) (ℓ - 1),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) #(activeVerts F),
        ← Real.rpow_add hn_pos]
      congr 1; ring
    calc (ℋ.codegree T' : ℝ) * ((r : ℝ) * (n : ℝ) ^ 2)
        ≤ ((n : ℝ) ^ (#(activeVerts F) - #WT)) * ((r : ℝ) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcodeg_le) (by positivity)
      _ = (r : ℝ) * (((n : ℝ) ^ (#(activeVerts F) - #WT)) * (n : ℝ) ^ 2) := by ring
      _ = (r : ℝ) * (n : ℝ) ^ ((#(activeVerts F) : ℝ) - ((#WT : ℝ) - 2)) := by rw [hcast_lhs]
      _ ≤ (r : ℝ) * (n : ℝ) ^ ((#(activeVerts F) : ℝ) - ((ℓ - 1 : ℕ) : ℝ) / m2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (Nat.cast_nonneg r)
      _ = (r : ℝ) * (τ ^ (ℓ - 1) * (n : ℝ) ^ #(activeVerts F)) := by rw [hcast_rhs]
      _ = (r : ℝ) * τ ^ (ℓ - 1) * (n : ℝ) ^ #(activeVerts F) := by ring

end CopyHypergraph

/-! ### Section 2: Chernoff Tail, Container Union Bound, and `probabilistic_klr_aux` -/

section ChernoffAndMain

private lemma bernoulliWeight_upperTail_five_fourths {α : Type*} [DecidableEq α]
    {ground S T : Finset α} (hSg : S ⊆ ground) (hTg : T ⊆ ground \ S)
    {p μ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hTμ : p * (#T : ℝ) ≤ μ) :
    ∑ E ∈ ground.powerset.filter (fun E ↦ S ⊆ E ∧ (5 / 4 : ℝ) * μ ≤ (#(T ∩ E) : ℝ)),
        Finset.bernoulliWeight p ground E ≤
      p ^ #S * Real.exp (-(1 / 120 : ℝ) * μ) := by
  have hlog : (1 / 6 : ℝ) ≤ Real.log (6 / 5 : ℝ) := by
    have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 6) h1
      rw [← Real.exp_neg, neg_neg] at hinv
      linarith
    have h3 := Real.log_le_log (Real.exp_pos (1 / 6 : ℝ)) h2
    rwa [Real.log_exp] at h3
  have hmarkov : Real.exp ((5 / 24 : ℝ) * μ) *
      ∑ E ∈ ground.powerset.filter (fun E ↦ S ⊆ E ∧ (5 / 4 : ℝ) * μ ≤ (#(T ∩ E) : ℝ)),
        Finset.bernoulliWeight p ground E ≤
      ∑ E ∈ ground.powerset,
        Finset.bernoulliWeight p ground E * (if S ⊆ E then (6 / 5 : ℝ) ^ #(T ∩ E) else 0) := by
    rw [mul_sum]
    refine (sum_le_sum fun E hE ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E _ _ ↦ by
        have hw := Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E
        split_ifs <;> positivity)
    rcases mem_filter.mp hE with ⟨_, hSE, hcard⟩
    simp only [hSE, ↓reduceIte]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E)
    have hexp_le : (5 / 24 : ℝ) * μ ≤ (#(T ∩ E) : ℝ) * Real.log (6 / 5 : ℝ) := by
      calc (5 / 24 : ℝ) * μ
          = ((5 / 4 : ℝ) * μ) * (1 / 6 : ℝ) := by ring
        _ ≤ (#(T ∩ E) : ℝ) * Real.log (6 / 5 : ℝ) :=
            mul_le_mul hcard hlog (by norm_num) (Nat.cast_nonneg _)
    calc Real.exp ((5 / 24 : ℝ) * μ)
        ≤ Real.exp ((#(T ∩ E) : ℝ) * Real.log (6 / 5 : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.exp (Real.log (6 / 5 : ℝ))) ^ #(T ∩ E) := Real.exp_nat_mul _ _
      _ = (6 / 5 : ℝ) ^ #(T ∩ E) := by rw [Real.exp_log (by norm_num)]
  rw [TauCeti.UniformHypergraph.sum_bernoulliWeight_disjoint_mgf hSg hTg p (6 / 5 : ℝ)] at hmarkov
  have hmgf_le : (1 - p + p * (6 / 5 : ℝ)) ^ #T ≤ Real.exp (μ / 5) := by
    have hbase : 1 - p + p * (6 / 5 : ℝ) ≤ Real.exp (p / 5) := by
      linarith [Real.add_one_le_exp (p / 5)]
    calc (1 - p + p * (6 / 5 : ℝ)) ^ #T
        ≤ (Real.exp (p / 5)) ^ #T :=
          pow_le_pow_left₀ (by linarith) hbase #T
      _ = Real.exp ((#T : ℝ) * (p / 5)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (μ / 5) := Real.exp_le_exp.mpr (by linarith)
  have hbound : Real.exp ((5 / 24 : ℝ) * μ) *
      ∑ E ∈ ground.powerset.filter (fun E ↦ S ⊆ E ∧ (5 / 4 : ℝ) * μ ≤ (#(T ∩ E) : ℝ)),
        Finset.bernoulliWeight p ground E ≤
      p ^ #S * Real.exp (μ / 5) :=
    hmarkov.trans (mul_le_mul_of_nonneg_left hmgf_le (pow_nonneg hp₀.le _))
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-((5 / 24 : ℝ) * μ))).le
  have hcancel : Real.exp (-((5 / 24 : ℝ) * μ)) * Real.exp ((5 / 24 : ℝ) * μ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrhs : Real.exp (-((5 / 24 : ℝ) * μ)) * (p ^ #S * Real.exp (μ / 5)) =
      p ^ #S * Real.exp (-(1 / 120 : ℝ) * μ) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [← mul_assoc, hcancel, one_mul, hrhs] at hmul
  exact hmul

private lemma log_le_two_mul_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [Real.log_sqrt ht.le] at h1
  linarith

private lemma mul_log_div_le_two_sqrt {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    x * Real.log (A / x) ≤ 2 * Real.sqrt (A * x) := by
  have h1 := mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt (div_pos hA hx)) hx.le
  have h2 : x * (2 * Real.sqrt (A / x)) = 2 * Real.sqrt (A * x) := by
    have hsq : Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx.le
    calc x * (2 * Real.sqrt (A / x))
        = 2 * (Real.sqrt (x ^ 2) * Real.sqrt (A / x)) := by rw [hsq]; ring
      _ = 2 * Real.sqrt (x ^ 2 * (A / x)) := by rw [Real.sqrt_mul (sq_nonneg x)]
      _ = 2 * Real.sqrt (A * x) := by
          congr 2; field_simp [hx.ne']
  linarith

private lemma exp_container_ctrl {L r n : ℕ} {C₀ C C₃ τ p γ cardUV : ℝ}
    (hL_pos : (0 : ℝ) < (L : ℝ)) (hr_pos : (0 : ℝ) < (r : ℝ))
    (hC₀ : 0 < C₀) (hC_pos : 0 < C) (hC₃_le : C₃ ≤ C)
    (hτ_pos : 0 < τ) (hp₀ : 0 < p) (hγ_pos : 0 < γ)
    (hpC : C * τ ≤ p) (hUVcard : cardUV = (r : ℝ) * (n : ℝ) ^ 2)
    (hC₃_eq : C₃ = 4 * (L : ℝ) ^ 2 * (r : ℝ) ^ 2 *
      (Real.exp 1 * (2 : ℝ) ^ L) * C₀ / (γ / 2) ^ 2) :
    (L : ℝ) * (C₀ * τ) *
      Real.log (Real.exp 1 * ((2 : ℝ) ^ L * p) / (C₀ * τ)) * cardUV ≤
      (γ / 2) * p * (n : ℝ) ^ 2 := by
  let A_const : ℝ := Real.exp 1 * (2 : ℝ) ^ L
  have hA_pos : 0 < A_const := by positivity
  have hsτ_pos : 0 < C₀ * τ := mul_pos hC₀ hτ_pos
  let x : ℝ := C₀ * τ / p
  have hx_pos : 0 < x := div_pos hsτ_pos hp₀
  have hx_le : x ≤ C₀ / C := by
    dsimp only [x]
    rw [div_le_div_iff₀ hp₀ hC_pos]
    have hrew : C₀ * τ * C = C₀ * (C * τ) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hpC hC₀.le
  have harg : Real.exp 1 * ((2 : ℝ) ^ L * p) / (C₀ * τ) = A_const / x := by
    dsimp only [A_const, x]; field_simp [hp₀.ne', hsτ_pos.ne']
  have hlog_bd : x * Real.log (A_const / x) ≤ 2 * Real.sqrt (A_const * x) :=
    mul_log_div_le_two_sqrt hA_pos hx_pos
  have hC₃_pos : 0 < C₃ := by rw [hC₃_eq]; positivity
  have hsq_bd : (2 * (L : ℝ) * (r : ℝ) * Real.sqrt (A_const * x)) ^ 2 ≤ (γ / 2) ^ 2 := by
    have h1 : (2 * (L : ℝ) * (r : ℝ) * Real.sqrt (A_const * x)) ^ 2 =
        4 * (L : ℝ) ^ 2 * (r : ℝ) ^ 2 * (A_const * x) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hA_pos.le hx_pos.le)]; ring
    rw [h1]
    have hxC3 : x ≤ C₀ / C₃ := hx_le.trans (div_le_div_of_nonneg_left hC₀.le hC₃_pos hC₃_le)
    have hcoef_nn : (0 : ℝ) ≤ 4 * (L : ℝ) ^ 2 * (r : ℝ) ^ 2 := by positivity
    have h2 : 4 * (L : ℝ) ^ 2 * (r : ℝ) ^ 2 * (A_const * x) ≤
        4 * (L : ℝ) ^ 2 * (r : ℝ) ^ 2 * (A_const * (C₀ / C₃)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxC3 hA_pos.le) hcoef_nn
    have h3 : 4 * (L : ℝ) ^ 2 * (r : ℝ) ^ 2 * (A_const * (C₀ / C₃)) = (γ / 2) ^ 2 := by
      rw [hC₃_eq]; dsimp only [A_const]
      have hA_ne : Real.exp 1 * (2 : ℝ) ^ L ≠ 0 := hA_pos.ne'
      field_simp [hL_pos.ne', hr_pos.ne', hA_ne, hC₀.ne', hγ_pos.ne']
    linarith only [h2, h3]
  have hsqrt_le : 2 * (L : ℝ) * (r : ℝ) * Real.sqrt (A_const * x) ≤ γ / 2 :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq hsq_bd (by linarith only [hγ_pos]))
  have hrew : (L : ℝ) * (C₀ * τ) *
      Real.log (Real.exp 1 * ((2 : ℝ) ^ L * p) / (C₀ * τ)) * cardUV =
      ((L : ℝ) * (r : ℝ) * (x * Real.log (A_const / x))) * (p * (n : ℝ) ^ 2) := by
    rw [hUVcard, harg]; dsimp only [x]; field_simp [hp₀.ne']
  rw [hrew]
  have hcoef : (L : ℝ) * (r : ℝ) * (x * Real.log (A_const / x)) ≤ γ / 2 := by
    calc (L : ℝ) * (r : ℝ) * (x * Real.log (A_const / x))
        ≤ (L : ℝ) * (r : ℝ) * (2 * Real.sqrt (A_const * x)) :=
          mul_le_mul_of_nonneg_left hlog_bd (mul_nonneg hL_pos.le hr_pos.le)
      _ = 2 * (L : ℝ) * (r : ℝ) * Real.sqrt (A_const * x) := by ring
      _ ≤ γ / 2 := hsqrt_le
  have hmul := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hp₀.le (sq_nonneg (n : ℝ)))
  linarith only [hmul]

private lemma badFor_partition_bound {m n L : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) (hL1 : 1 ≤ L)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] (hF : 2 ≤ #F.edgeFinset)
    {V : Fin m → Finset (Fin (m * n))}
    (hdisj : Pairwise (fun i j ↦ Disjoint (V i) (V j))) (hcard : ∀ i, #(V i) = n)
    {d ε β γ C₀ C C₁ C₃ τ p : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1)
    (hε_pos : 0 < ε) (hC₀ : 0 < C₀) (hC_pos : 0 < C)
    (hτ_pos : 0 < τ) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hpC : C * τ ≤ p)
    (hε_le_η : ε ≤ (d / 4) ^ m / (2 * (m : ℝ))) (hε_le_d8 : ε ≤ d / 8)
    (hβ_eq : β = (d / 8) * ((d / 4) ^ m / (2 * (m : ℝ))) ^ 2)
    (hγ_eq : γ = d * ((d / 4) ^ m / (2 * (m : ℝ))) ^ 2 / 240)
    (hC₁_eq : C₁ = 8 * (L : ℝ) * C₀ * (#F.edgeFinset : ℝ) /
      (d * ((d / 4) ^ m / (2 * (m : ℝ))) ^ 2))
    (hC₃_eq : C₃ = 4 * (L : ℝ) ^ 2 * (#F.edgeFinset : ℝ) ^ 2 *
      (Real.exp 1 * (2 : ℝ) ^ L) * C₀ / (γ / 2) ^ 2)
    (hC₀_le : C₀ ≤ C) (hC₁_le : C₁ ≤ C) (hC₃_le : C₃ ≤ C)
    (Φ : Finset ↥(partEdgeGround hm F V) → Fin L → Finset ↥(partEdgeGround hm F V))
    (Mf : (Fin L → Finset ↥(partEdgeGround hm F V)) →
      Finset (Fin L → Finset ↥(partEdgeGround hm F V)))
    (cont : (Fin L → Finset ↥(partEdgeGround hm F V)) →
      (Fin L → Finset ↥(partEdgeGround hm F V)) → Finset ↥(partEdgeGround hm F V))
    (hcont_prop : ∀ R,
      TauCeti.UniformHypergraph.IsDisjointIncrementTuple L
        ⌊C₀ * τ * (Fintype.card ↥(partEdgeGround hm F V) : ℝ)⌋₊ R →
      #(Mf R) ≤ 2 ^ (L * ∑ i, #(R i)) ∧
      ∀ μ ∈ Mf R,
        (#((copyHypergraph hm F hdisj hcard).induce (cont R μ)).edges : ℝ) ≤
          (((d / 4) ^ m / 2) ^ m / 2) * (#(copyHypergraph hm F hdisj hcard).edges : ℝ))
    (hcont_cov : ∀ I : Finset ↥(partEdgeGround hm F V),
      (copyHypergraph hm F hdisj hcard).IsWeakIndep I →
      TauCeti.UniformHypergraph.IsDisjointIncrementTuple L
        ⌊C₀ * τ * (Fintype.card ↥(partEdgeGround hm F V) : ℝ)⌋₊ (Φ I) ∧
      ∃ μ ∈ Mf (Φ I), univ.biUnion (Φ I) ⊆ I ∧ I ⊆ cont (Φ I) μ)
    (Bad : Finset (Finset (Sym2 (Fin (m * n)))))
    (hBad : ∀ E ∈ Bad, E ∈ (⊤ : SimpleGraph (Fin (m * n))).edgeFinset.powerset ∧
      ∃ (H : SimpleGraph (Fin (m * n))) (_ : DecidableRel H.Adj), H ≤ edgeSampleGraph E ∧
        (∀ i j : Fin m, F.Adj i j →
          (∀ X' ⊆ V i, ∀ Y' ⊆ V j,
            ε * (#(V i) : ℝ) ≤ (#X' : ℝ) → ε * (#(V j) : ℝ) ≤ (#Y' : ℝ) →
            |(H.edgeDensity X' Y' : ℝ) / p - (H.edgeDensity (V i) (V j) : ℝ) / p| ≤ ε) ∧
          d ≤ (H.edgeDensity (V i) (V j) : ℝ) / p) ∧
        ∃ (H' : SimpleGraph (Fin (m * n))) (_ : DecidableRel H'.Adj), H' ≤ H ∧
          (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 ∧
          ¬ ∃ f : Fin m → Fin (m * n),
            (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)) :
    ∑ E ∈ Bad, Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (m * n))).edgeFinset E ≤
      Real.exp (-(γ / 2) * p * (n : ℝ) ^ 2) := by
  classical
  let ground : Finset (Sym2 (Fin (m * n))) := (⊤ : SimpleGraph (Fin (m * n))).edgeFinset
  let w : Finset (Sym2 (Fin (m * n))) → ℝ := Finset.bernoulliWeight p ground
  have hw_nn : ∀ E, 0 ≤ w E := fun E ↦ Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E
  let r : ℕ := #F.edgeFinset
  let η : ℝ := (d / 4) ^ m / (2 * (m : ℝ))
  let δ₀ : ℝ := ((d / 4) ^ m / 2) ^ m
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := by positivity
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  let UV := ↥(partEdgeGround hm F V)
  let ℋ := copyHypergraph hm F hdisj hcard
  have hUVcard : (Fintype.card UV : ℝ) = (r : ℝ) * (n : ℝ) ^ 2 := by
    rw [Fintype.card_coe, card_partEdgeGround hm F hdisj hcard]; push_cast; rfl
  let rStar : ℕ := ⌊C₀ * τ * (Fintype.card UV : ℝ)⌋₊
  let D : Finset (Fin L → Finset UV) :=
    (Fintype.piFinset fun _ : Fin L ↦
      TauCeti.UniformHypergraph.powersetLe (univ : Finset UV) rStar).filter
        (TauCeti.UniformHypergraph.IsDisjointIncrementTuple L rStar)
  let Sedge : (Fin L → Finset UV) → Finset (Sym2 (Fin (m * n))) := fun R ↦
    (univ.biUnion R).map ⟨Subtype.val, Subtype.val_injective⟩
  let Cedge : (Fin L → Finset UV) → (Fin L → Finset UV) → Finset (Sym2 (Fin (m * n))) :=
    fun R μ ↦ (cont R μ).map ⟨Subtype.val, Subtype.val_injective⟩
  let witProp : Finset (Sym2 (Fin (m * n))) →
      Fin m × Fin m × Finset (Fin (m * n)) × Finset (Fin (m * n)) → Prop := fun Ce q ↦
    F.Adj q.1 q.2.1 ∧ q.2.2.1 ⊆ V q.1 ∧ q.2.2.2 ⊆ V q.2.1 ∧
      η * (n : ℝ) ≤ (#q.2.2.1 : ℝ) ∧ η * (n : ℝ) ≤ (#q.2.2.2 : ℝ) ∧
      (#(Ce ∩ pairEdges q.2.2.1 q.2.2.2) : ℝ) < (d / 2) * (#q.2.2.1 : ℝ) * (#q.2.2.2 : ℝ)
  let Pcell : (Fin L → Finset UV) → (Fin L → Finset UV) → Finset (Sym2 (Fin (m * n))) :=
    fun R μ ↦ if h : ∃ q, witProp (Cedge R μ) q then
      pairEdges h.choose.2.2.1 h.choose.2.2.2 else ∅
  let Tcell : (Fin L → Finset UV) → (Fin L → Finset UV) → Finset (Sym2 (Fin (m * n))) :=
    fun R μ ↦ (Cedge R μ ∩ Pcell R μ) \ Sedge R
  let cellSet : (Fin L → Finset UV) → (Fin L → Finset UV) →
      Finset (Finset (Sym2 (Fin (m * n)))) := fun R μ ↦
    ground.powerset.filter fun E ↦
      Sedge R ⊆ E ∧
        (5 / 4 : ℝ) * ((d / 2) * p * (#(Pcell R μ) : ℝ)) ≤ (#(Tcell R μ ∩ E) : ℝ)
  have hex_wit : ∀ R, TauCeti.UniformHypergraph.IsDisjointIncrementTuple L rStar R →
      ∀ μ ∈ Mf R, ∃ q, witProp (Cedge R μ) q := fun R hRD μ hμ ↦ by
    have h1 : (#(ℋ.induce (cont R μ)).edges : ℝ) ≤ (δ₀ / 2) * (#ℋ.edges : ℝ) :=
      (hcont_prop R hRD).2 μ hμ
    rw [card_induce_copyHypergraph hm F hdisj hcard,
      card_edges_copyHypergraph hm F hdisj hcard] at h1
    have hlt : (#(copiesOn F (activeVerts F) V (Cedge R μ)) : ℝ) <
        δ₀ * (n : ℝ) ^ #(activeVerts F) := by
      have hpos : (0 : ℝ) < δ₀ * (n : ℝ) ^ #(activeVerts F) := by positivity
      push_cast at h1; linarith only [h1, hpos]
    obtain ⟨i, j, hij, X, hXV, Y, hYV, hcX, hcY, hsp⟩ :=
      exists_sparse_pair_of_few_copies hm hn F hd₀ hd₁ V hdisj hcard (Cedge R μ)
        (activeVerts F) hlt
    exact ⟨(i, j, X, Y), hij, hXV, hYV, hcX, hcY, hsp⟩
  have hSedge_le : ∀ R, TauCeti.UniformHypergraph.IsDisjointIncrementTuple L rStar R →
      (#(Sedge R) : ℝ) ≤ (d / 8) * η ^ 2 * p * (n : ℝ) ^ 2 := fun R hRD ↦ by
    have hRD' := TauCeti.UniformHypergraph.isDisjointIncrementTuple_iff.mp hRD
    have hcardS : #(Sedge R) ≤ L * rStar := by
      rw [card_map, card_biUnion fun _ _ _ _ hij ↦ hRD'.1 hij]
      calc ∑ i : Fin L, #(R i)
          ≤ ∑ _i : Fin L, rStar := sum_le_sum fun i _ ↦ hRD'.2 i
        _ = L * rStar := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hrS : (rStar : ℝ) ≤ C₀ * τ * ((r : ℝ) * (n : ℝ) ^ 2) := by
      rw [← hUVcard]; exact Nat.floor_le (by positivity)
    have hC₁_pos : 0 < C₁ := by rw [hC₁_eq]; positivity
    have hτ_le : τ ≤ p / C₁ := by
      have h1 : C₁ * τ ≤ p := (mul_le_mul_of_nonneg_right hC₁_le hτ_pos.le).trans hpC
      exact (le_div_iff₀' hC₁_pos).mpr h1
    calc (#(Sedge R) : ℝ)
        ≤ (L : ℝ) * (rStar : ℝ) := by exact_mod_cast hcardS
      _ ≤ (L : ℝ) * (C₀ * τ * ((r : ℝ) * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hrS hL_pos.le
      _ ≤ (L : ℝ) * (C₀ * (p / C₁) * ((r : ℝ) * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτ_le hC₀.le) (by positivity)) hL_pos.le
      _ = (d / 8) * η ^ 2 * p * (n : ℝ) ^ 2 := by
          rw [hC₁_eq]
          change (L : ℝ) * (C₀ * (p / (8 * (L : ℝ) * C₀ * (r : ℝ) / (d * η ^ 2))) *
            ((r : ℝ) * (n : ℝ) ^ 2)) = (d / 8) * η ^ 2 * p * (n : ℝ) ^ 2
          field_simp [hL_pos.ne', hC₀.ne', hr_pos.ne', hd₀.ne', hη_pos.ne']
  have hBad_sub : Bad ⊆ D.biUnion fun R ↦ (Mf R).biUnion fun μ ↦ cellSet R μ := by
    intro E hE
    rcases hBad E hE with ⟨hEpow, H, hHdec, hHG, hreg, H', hH'dec, hH'H, hdel, hfree⟩
    let I : Finset UV := (partEdgeGround hm F V).attach.filter fun e ↦ e.1 ∈ H'.edgeFinset
    have hI : ℋ.IsWeakIndep I :=
      isWeakIndep_copyHypergraph_of_no_copy hm hn F hdisj hcard H' hfree
    obtain ⟨hRD, μ, hμ, hRI, hIcont⟩ := hcont_cov I hI
    have hRD' := TauCeti.UniformHypergraph.isDisjointIncrementTuple_iff.mp hRD
    have hRmem : Φ I ∈ D := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        TauCeti.UniformHypergraph.mem_powersetLe.mpr ⟨subset_univ _, hRD'.2 i⟩, hRD⟩
    refine mem_biUnion.mpr ⟨Φ I, hRmem, mem_biUnion.mpr ⟨μ, hμ, mem_filter.mpr ⟨hEpow, ?_, ?_⟩⟩⟩
    · intro e he
      rcases mem_map.mp he with ⟨e', he'R, rfl⟩
      have he'I : e' ∈ I := hRI he'R
      have heH' : e'.1 ∈ H'.edgeFinset := (mem_filter.mp he'I).2
      have heH : e'.1 ∈ H.edgeFinset := edgeFinset_mono hH'H heH'
      have heG : e'.1 ∈ (edgeSampleGraph E).edgeFinset := edgeFinset_mono hHG heH
      exact edgeSampleGraph_edgeFinset_subset E heG
    · have hwit := hex_wit (Φ I) hRD μ hμ
      have hPeq : Pcell (Φ I) μ = pairEdges hwit.choose.2.2.1 hwit.choose.2.2.2 := by
        dsimp only [Pcell]; simp only [hwit, ↓reduceDIte]
      rcases hwit.choose_spec with ⟨hij, hXV, hYV, hcX, hcY, _⟩
      set iC := hwit.choose.1
      set jC := hwit.choose.2.1
      set XC := hwit.choose.2.2.1
      set YC := hwit.choose.2.2.2
      have hneij : iC ≠ jC := F.ne_of_adj hij
      have hdisjXY : Disjoint XC YC := (hdisj hneij).mono hXV hYV
      have hPcard : #(Pcell (Φ I) μ) = #XC * #YC := by
        rw [hPeq, card_pairEdges_of_disjoint hdisjXY]
      have hPge : η ^ 2 * (n : ℝ) ^ 2 ≤ (#(Pcell (Φ I) μ) : ℝ) := by
        rw [hPcard, Nat.cast_mul]
        calc η ^ 2 * (n : ℝ) ^ 2 = (η * (n : ℝ)) * (η * (n : ℝ)) := by ring
          _ ≤ (#XC : ℝ) * (#YC : ℝ) := mul_le_mul hcX hcY (by positivity) (Nat.cast_nonneg _)
      have hreg_low : (d - ε) * p * (#(Pcell (Φ I) μ) : ℝ) ≤
          (#(H.edgeFinset ∩ Pcell (Φ I) μ) : ℝ) := by
        rw [hPeq, card_edgeFinset_inter_pairEdges H hdisjXY, card_pairEdges_of_disjoint hdisjXY,
          Nat.cast_mul, ← mul_assoc]
        exact interedges_lower_of_sparseRegular H hε_pos hp₀ (hreg iC jC hij).1
          (hreg iC jC hij).2 hXV hYV (by rw [hcard iC]; omega) (by rw [hcard jC]; omega)
          (by rw [hcard iC]; exact (mul_le_mul_of_nonneg_right hε_le_η hn_pos.le).trans hcX)
          (by rw [hcard jC]; exact (mul_le_mul_of_nonneg_right hε_le_η hn_pos.le).trans hcY)
      have hH'sub : H'.edgeFinset ∩ Pcell (Φ I) μ ⊆ (Tcell (Φ I) μ ∩ E) ∪ Sedge (Φ I) := by
        intro e he
        rcases mem_inter.mp he with ⟨heH', heP⟩
        by_cases heS : e ∈ Sedge (Φ I)
        · exact mem_union_right _ heS
        · refine mem_union_left _
            (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨?_, heP⟩, heS⟩, ?_⟩)
          · have heGnd : e ∈ partEdgeGround hm F V :=
              mem_partEdgeGround_of_pairEdges hm F hdisj hcard hij
                (pairEdges_mono hXV hYV (hPeq ▸ heP))
            have heI : (⟨e, heGnd⟩ : UV) ∈ I := mem_filter.mpr ⟨mem_attach _ _, heH'⟩
            exact mem_map.mpr ⟨⟨e, heGnd⟩, hIcont heI, rfl⟩
          · exact edgeSampleGraph_edgeFinset_subset E
              (edgeFinset_mono (hH'H.trans hHG) heH')
      have hHsub : H.edgeFinset ∩ Pcell (Φ I) μ ⊆
          (H'.edgeFinset ∩ Pcell (Φ I) μ) ∪ (H.edgeFinset \ H'.edgeFinset) := by
        intro e he
        rcases mem_inter.mp he with ⟨heH, heP⟩
        by_cases heH' : e ∈ H'.edgeFinset
        · exact mem_union_left _ (mem_inter.mpr ⟨heH', heP⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨heH, heH'⟩)
      have hchain : #(H.edgeFinset ∩ Pcell (Φ I) μ) ≤
          #(Tcell (Φ I) μ ∩ E) + #(Sedge (Φ I)) + #(H.edgeFinset \ H'.edgeFinset) := by
        calc #(H.edgeFinset ∩ Pcell (Φ I) μ)
            ≤ #(H'.edgeFinset ∩ Pcell (Φ I) μ) + #(H.edgeFinset \ H'.edgeFinset) :=
              (card_le_card hHsub).trans (card_union_le _ _)
          _ ≤ (#(Tcell (Φ I) μ ∩ E) + #(Sedge (Φ I))) + #(H.edgeFinset \ H'.edgeFinset) :=
              Nat.add_le_add_right ((card_le_card hH'sub).trans (card_union_le _ _)) _
      have hchainR : (#(H.edgeFinset ∩ Pcell (Φ I) μ) : ℝ) ≤
          (#(Tcell (Φ I) μ ∩ E) : ℝ) + (#(Sedge (Φ I)) : ℝ) +
            (#(H.edgeFinset \ H'.edgeFinset) : ℝ) := by exact_mod_cast hchain
      have hSbound : (#(Sedge (Φ I)) : ℝ) ≤ (d / 8) * p * (#(Pcell (Φ I) μ) : ℝ) := by
        calc (#(Sedge (Φ I)) : ℝ)
            ≤ (d / 8) * η ^ 2 * p * (n : ℝ) ^ 2 := hSedge_le (Φ I) hRD
          _ = (d / 8) * p * (η ^ 2 * (n : ℝ) ^ 2) := by ring
          _ ≤ (d / 8) * p * (#(Pcell (Φ I) μ) : ℝ) :=
              mul_le_mul_of_nonneg_left hPge (by positivity)
      have hdelbound : (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤
          (d / 8) * p * (#(Pcell (Φ I) μ) : ℝ) := by
        calc (#(H.edgeFinset \ H'.edgeFinset) : ℝ)
            ≤ β * p * (n : ℝ) ^ 2 := hdel
          _ = (d / 8) * p * (η ^ 2 * (n : ℝ) ^ 2) := by rw [hβ_eq]; dsimp only [η]; ring
          _ ≤ (d / 8) * p * (#(Pcell (Φ I) μ) : ℝ) :=
              mul_le_mul_of_nonneg_left hPge (by positivity)
      have hPnn : (0 : ℝ) ≤ p * (#(Pcell (Φ I) μ) : ℝ) := by positivity
      have h78 : (7 / 8 : ℝ) * d * (p * (#(Pcell (Φ I) μ) : ℝ)) ≤
          (d - ε) * (p * (#(Pcell (Φ I) μ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε_le_d8]) hPnn
      linarith only [hreg_low, hchainR, hSbound, hdelbound, h78]
  have hcell_bound : ∀ R, TauCeti.UniformHypergraph.IsDisjointIncrementTuple L rStar R →
      ∀ μ ∈ Mf R,
        ∑ E ∈ cellSet R μ, w E ≤
          p ^ #(univ.biUnion R) * Real.exp (-γ * p * (n : ℝ) ^ 2) := fun R hRD μ hμ ↦ by
    have hwit := hex_wit R hRD μ hμ
    have hPeq : Pcell R μ = pairEdges hwit.choose.2.2.1 hwit.choose.2.2.2 := by
      dsimp only [Pcell]; simp only [hwit, ↓reduceDIte]
    rcases hwit.choose_spec with ⟨hij, hXV, hYV, hcX, hcY, hsp⟩
    have hneij : hwit.choose.1 ≠ hwit.choose.2.1 := F.ne_of_adj hij
    have hdisjXY : Disjoint hwit.choose.2.2.1 hwit.choose.2.2.2 := (hdisj hneij).mono hXV hYV
    have hSg : Sedge R ⊆ ground := fun e he ↦ by
      rcases mem_map.mp he with ⟨e', _, rfl⟩
      exact (mem_filter.mp e'.2).1
    have hTg : Tcell R μ ⊆ ground \ Sedge R := fun e he ↦ by
      rcases mem_sdiff.mp he with ⟨heI, heS⟩
      have heP : e ∈ pairEdges hwit.choose.2.2.1 hwit.choose.2.2.2 :=
        hPeq ▸ (mem_inter.mp heI).2
      exact mem_sdiff.mpr ⟨pairEdges_subset_top_edgeFinset hdisjXY heP, heS⟩
    let μcell : ℝ := (d / 2) * p * (#(Pcell R μ) : ℝ)
    have hTμ : p * (#(Tcell R μ) : ℝ) ≤ μcell := by
      have h1 : #(Tcell R μ) ≤ #(Cedge R μ ∩ Pcell R μ) := card_le_card sdiff_subset
      have h2 : (#(Cedge R μ ∩ Pcell R μ) : ℝ) < (d / 2) * (#(Pcell R μ) : ℝ) := by
        rw [hPeq, card_pairEdges_of_disjoint hdisjXY, Nat.cast_mul, ← mul_assoc]
        exact hsp
      calc p * (#(Tcell R μ) : ℝ)
          ≤ p * (#(Cedge R μ ∩ Pcell R μ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h1) hp₀.le
        _ ≤ p * ((d / 2) * (#(Pcell R μ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2.le hp₀.le
        _ = μcell := by ring
    have hch := bernoulliWeight_upperTail_five_fourths hSg hTg hp₀ hp₁ hTμ
    have hScard : #(Sedge R) = #(univ.biUnion R) := card_map _
    rw [hScard] at hch
    have hPge : η ^ 2 * (n : ℝ) ^ 2 ≤ (#(Pcell R μ) : ℝ) := by
      rw [hPeq, card_pairEdges_of_disjoint hdisjXY, Nat.cast_mul]
      calc η ^ 2 * (n : ℝ) ^ 2 = (η * (n : ℝ)) * (η * (n : ℝ)) := by ring
        _ ≤ (#hwit.choose.2.2.1 : ℝ) * (#hwit.choose.2.2.2 : ℝ) :=
            mul_le_mul hcX hcY (by positivity) (Nat.cast_nonneg _)
    have hexp_le : -(1 / 120 : ℝ) * μcell ≤ -γ * p * (n : ℝ) ^ 2 := by
      have h1 : γ * p * (n : ℝ) ^ 2 =
          (1 / 120 : ℝ) * ((d / 2) * p * (η ^ 2 * (n : ℝ) ^ 2)) := by
        rw [hγ_eq]; dsimp only [η]; ring
      have h2 : (1 / 120 : ℝ) * ((d / 2) * p * (η ^ 2 * (n : ℝ) ^ 2)) ≤
          (1 / 120 : ℝ) * μcell :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hPge (by positivity)) (by norm_num)
      linarith only [h1, h2]
    exact hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
      (pow_nonneg hp₀.le _))
  have hsum1 : ∑ E ∈ Bad, w E ≤ ∑ R ∈ D, ∑ μ ∈ Mf R, ∑ E ∈ cellSet R μ, w E := by
    calc ∑ E ∈ Bad, w E
        ≤ ∑ E ∈ D.biUnion (fun R ↦ (Mf R).biUnion fun μ ↦ cellSet R μ), w E :=
          sum_le_sum_of_subset_of_nonneg hBad_sub fun E _ _ ↦ hw_nn E
      _ ≤ ∑ R ∈ D, ∑ E ∈ (Mf R).biUnion (fun μ ↦ cellSet R μ), w E :=
          sum_biUnion_le_of_nonneg D _ hw_nn
      _ ≤ ∑ R ∈ D, ∑ μ ∈ Mf R, ∑ E ∈ cellSet R μ, w E :=
          sum_le_sum fun R _ ↦ sum_biUnion_le_of_nonneg (Mf R) _ hw_nn
  have hsτ_pos : 0 < C₀ * τ := mul_pos hC₀ hτ_pos
  have hθu : C₀ * τ ≤ (2 : ℝ) ^ L * p := by
    have h1 : C₀ * τ ≤ p := (mul_le_mul_of_nonneg_right hC₀_le hτ_pos.le).trans hpC
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
    exact h1.trans (le_mul_of_one_le_left hp₀.le h2)
  have hsum2 := TauCeti.UniformHypergraph.sum_disjointIncrement_mul_le
    (V := UV) (L := L) (sτ := C₀ * τ) (u := p) (B := Real.exp (-γ * p * (n : ℝ) ^ 2))
    (D := D) (fun R hR ↦ (mem_filter.mp hR).2) hsτ_pos hp₀.le hθu (Real.exp_pos _).le
    (fun R hRD ↦ (hcont_prop R hRD).1) hcell_bound
  have hexp_ctrl := exp_container_ctrl hL_pos hr_pos hC₀ hC_pos hC₃_le hτ_pos hp₀ hγ_pos
    hpC hUVcard hC₃_eq
  calc ∑ E ∈ Bad, w E
      ≤ Real.exp ((L : ℝ) * (C₀ * τ) *
          Real.log (Real.exp 1 * ((2 : ℝ) ^ L * p) / (C₀ * τ)) * (Fintype.card UV : ℝ)) *
          Real.exp (-γ * p * (n : ℝ) ^ 2) := hsum1.trans hsum2
    _ ≤ Real.exp ((γ / 2) * p * (n : ℝ) ^ 2) * Real.exp (-γ * p * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_ctrl) (Real.exp_pos _).le
    _ = Real.exp (-(γ / 2) * p * (n : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma probabilistic_klr_two_core {m : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] (hF : 2 ≤ #F.edgeFinset)
    (hcore : ∃ S : Finset (Fin m), S.Nonempty ∧ ∀ u ∈ S, 2 ≤ #(S.filter (F.Adj u)))
    {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ β > 0, ∃ ε > 0, ∃ C > 0, ∃ c₁ > 0,
      ∀ (n : ℕ), 1 ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        C * (n : ℝ) ^ (-(1 / F.toUniformHypergraph.maxDensity)) ≤ p →
        1 - Real.exp (-c₁ * p * (n : ℝ) ^ 2) ≤
          ∑ E ∈ (⊤ : SimpleGraph (Fin (m * n))).edgeFinset.powerset,
            Set.indicator
              {E | ∀ (V : Fin m → Finset (Fin (m * n))),
                Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
                ∀ (H : SimpleGraph (Fin (m * n))) [DecidableRel H.Adj], H ≤ edgeSampleGraph E →
                  (∀ i j : Fin m, F.Adj i j →
                    (∀ X' ⊆ V i, ∀ Y' ⊆ V j,
                      ε * (#(V i) : ℝ) ≤ (#X' : ℝ) → ε * (#(V j) : ℝ) ≤ (#Y' : ℝ) →
                      |(H.edgeDensity X' Y' : ℝ) / p -
                        (H.edgeDensity (V i) (V j) : ℝ) / p| ≤ ε) ∧
                    d ≤ (H.edgeDensity (V i) (V j) : ℝ) / p) →
                  ∀ (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj], H' ≤ H →
                    (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 →
                    ∃ f : Fin m → Fin (m * n),
                      (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)}
              (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (m * n))).edgeFinset) E := by
  classical
  rcases hcore with ⟨Sc, hSc_ne, hSc_deg⟩
  let m2 : ℝ := F.toUniformHypergraph.maxDensity
  have hm2 : 1 < m2 := one_lt_maxDensity_of_two_core F hSc_ne hSc_deg
  have hm2_pos : 0 < m2 := by linarith
  let r : ℕ := #F.edgeFinset
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := d / 4
  let η : ℝ := α ^ m / (2 * (m : ℝ))
  let δ₀ : ℝ := (α ^ m / 2) ^ m
  have hα_pos : 0 < α := by positivity
  have hη_pos : 0 < η := by positivity
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt1 : δ₀ < 1 := by
    have h1 : α ^ m / 2 < 1 := by
      have : α ^ m ≤ 1 := pow_le_one₀ hα_pos.le (by dsimp only [α]; linarith)
      linarith
    exact pow_lt_one₀ (by positivity) h1 (by omega)
  obtain ⟨L, C₀, hL1, hC₀, hcont⟩ :=
    TauCeti.UniformHypergraph.exists_disjoint_container_tuple hF hr1
      (by positivity : 0 < δ₀ / 2) (by linarith : δ₀ / 2 < 1)
  let ε : ℝ := min η (d / 8)
  let β : ℝ := (d / 8) * η ^ 2
  let γ : ℝ := d * η ^ 2 / 240
  let A_const : ℝ := Real.exp 1 * (2 : ℝ) ^ L
  have hε_pos : 0 < ε := lt_min hη_pos (by positivity)
  have hβ_pos : 0 < β := by positivity
  have hγ_pos : 0 < γ := by positivity
  let C₁ : ℝ := 8 * (L : ℝ) * C₀ * (r : ℝ) / (d * η ^ 2)
  let C₃ : ℝ := 4 * (L : ℝ) ^ 2 * (r : ℝ) ^ 2 * A_const * C₀ / (γ / 2) ^ 2
  let C₄ : ℝ := (m : ℝ) * Real.log (m : ℝ) / (γ / 4)
  let C : ℝ := max (max (max C₁ C₀) C₃) C₄ + 1
  have hC₁_le : C₁ ≤ C := by
    have h1 := le_max_left C₁ C₀
    have h2 := le_max_left (max C₁ C₀) C₃
    have h3 := le_max_left (max (max C₁ C₀) C₃) C₄
    dsimp only [C]; linarith only [h1, h2, h3]
  have hC₀_le : C₀ ≤ C := by
    have h1 := le_max_right C₁ C₀
    have h2 := le_max_left (max C₁ C₀) C₃
    have h3 := le_max_left (max (max C₁ C₀) C₃) C₄
    dsimp only [C]; linarith only [h1, h2, h3]
  have hC₃_le : C₃ ≤ C := by
    have h2 := le_max_right (max C₁ C₀) C₃
    have h3 := le_max_left (max (max C₁ C₀) C₃) C₄
    dsimp only [C]; linarith only [h2, h3]
  have hC₄_le : C₄ ≤ C := by
    have h3 := le_max_right (max (max C₁ C₀) C₃) C₄
    dsimp only [C]; linarith only [h3]
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ hC₀_le
  let c₁ : ℝ := γ / 4
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨β, hβ_pos, ε, hε_pos, C, hC_pos, c₁, hc₁_pos, fun n hn p hp₀ hp₁ hpC ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let τ : ℝ := (n : ℝ) ^ (-(1 / m2))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hn_pos _
  have hτ_le1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by
    have : 0 < 1 / m2 := by positivity
    linarith)
  have hCn_le : C * (n : ℝ) ≤ p * (n : ℝ) ^ 2 :=
    mul_le_p_mul_sq_of_one_lt_m2 hm2 hC_pos hn hpC
  let ground : Finset (Sym2 (Fin (m * n))) := (⊤ : SimpleGraph (Fin (m * n))).edgeFinset
  let w : Finset (Sym2 (Fin (m * n))) → ℝ := Finset.bernoulliWeight p ground
  have hw_nn : ∀ E, 0 ≤ w E := fun E ↦ Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E
  let GoodPred : Finset (Sym2 (Fin (m * n))) → Prop := fun E ↦
    ∀ (V : Fin m → Finset (Fin (m * n))),
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
      ∀ (H : SimpleGraph (Fin (m * n))) [DecidableRel H.Adj], H ≤ edgeSampleGraph E →
        (∀ i j : Fin m, F.Adj i j →
          (∀ X' ⊆ V i, ∀ Y' ⊆ V j,
            ε * (#(V i) : ℝ) ≤ (#X' : ℝ) → ε * (#(V j) : ℝ) ≤ (#Y' : ℝ) →
            |(H.edgeDensity X' Y' : ℝ) / p - (H.edgeDensity (V i) (V j) : ℝ) / p| ≤ ε) ∧
          d ≤ (H.edgeDensity (V i) (V j) : ℝ) / p) →
        ∀ (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj], H' ≤ H →
          (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 →
          ∃ f : Fin m → Fin (m * n),
            (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)
  let BadFor : (Fin m → Finset (Fin (m * n))) → Finset (Finset (Sym2 (Fin (m * n)))) := fun V ↦
    ground.powerset.filter fun E ↦
      ∃ (H : SimpleGraph (Fin (m * n))) (_ : DecidableRel H.Adj), H ≤ edgeSampleGraph E ∧
        (∀ i j : Fin m, F.Adj i j →
          (∀ X' ⊆ V i, ∀ Y' ⊆ V j,
            ε * (#(V i) : ℝ) ≤ (#X' : ℝ) → ε * (#(V j) : ℝ) ≤ (#Y' : ℝ) →
            |(H.edgeDensity X' Y' : ℝ) / p - (H.edgeDensity (V i) (V j) : ℝ) / p| ≤ ε) ∧
          d ≤ (H.edgeDensity (V i) (V j) : ℝ) / p) ∧
        ∃ (H' : SimpleGraph (Fin (m * n))) (_ : DecidableRel H'.Adj), H' ≤ H ∧
          (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 ∧
          ¬ ∃ f : Fin m → Fin (m * n),
            (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)
  have hpart_bound : ∀ V ∈ validPartitions m n,
      ∑ E ∈ BadFor V, w E ≤ Real.exp (-(γ / 2) * p * (n : ℝ) ^ 2) := fun V hV ↦ by
    rcases mem_validPartitions.mp hV with ⟨hdisj, hcard⟩
    have hcb : (copyHypergraph hm F hdisj hcard).IsCodegreeBounded (r : ℝ) τ :=
      isCodegreeBounded_copyHypergraph hm hn F hdisj hcard hm2_pos
    obtain ⟨Φ, Mf, cont, hcont_prop, hcont_cov⟩ :=
      hcont (copyHypergraph hm F hdisj hcard) hτ_pos hτ_le1 hcb
    exact badFor_partition_bound hm hn hL1 F hF hdisj hcard hd₀ hd₁ hε_pos hC₀ hC_pos
      hτ_pos hp₀ hp₁ hpC (min_le_left _ _) (min_le_right _ _) rfl rfl rfl rfl
      hC₀_le hC₁_le hC₃_le Φ Mf cont hcont_prop hcont_cov (BadFor V)
      (fun E hE ↦ mem_filter.mp hE)
  have hbad_total : ∑ E ∈ ground.powerset.filter (fun E ↦ ¬ GoodPred E), w E ≤
      Real.exp (-c₁ * p * (n : ℝ) ^ 2) := by
    have hsub : ground.powerset.filter (fun E ↦ ¬ GoodPred E) ⊆
        (validPartitions m n).biUnion BadFor := by
      intro E hE
      rcases mem_filter.mp hE with ⟨hEpow, hnot⟩
      dsimp only [GoodPred] at hnot
      push Not at hnot
      rcases hnot with ⟨V, hdisj, hcard, H, hHdec, hHG, hreg, H', hH'dec, hH'H, hdel, hfree⟩
      refine mem_biUnion.mpr ⟨V, mem_validPartitions.mpr ⟨hdisj, hcard⟩,
        mem_filter.mpr ⟨hEpow, H, hHdec, hHG, hreg, H', hH'dec, hH'H, hdel, fun ⟨f, hfV, hfAdj⟩ ↦
          let ⟨i, j, hij, hnotAdj⟩ := hfree f hfV
          hnotAdj (hfAdj i j hij)⟩⟩
    have h1 : ∑ E ∈ ground.powerset.filter (fun E ↦ ¬ GoodPred E), w E ≤
        (#(validPartitions m n) : ℝ) * Real.exp (-(γ / 2) * p * (n : ℝ) ^ 2) := by
      calc ∑ E ∈ ground.powerset.filter (fun E ↦ ¬ GoodPred E), w E
          ≤ ∑ E ∈ (validPartitions m n).biUnion BadFor, w E :=
            sum_le_sum_of_subset_of_nonneg hsub fun E _ _ ↦ hw_nn E
        _ ≤ ∑ V ∈ validPartitions m n, ∑ E ∈ BadFor V, w E :=
            sum_biUnion_le_of_nonneg (validPartitions m n) BadFor hw_nn
        _ ≤ ∑ _V ∈ validPartitions m n, Real.exp (-(γ / 2) * p * (n : ℝ) ^ 2) :=
            sum_le_sum hpart_bound
        _ = (#(validPartitions m n) : ℝ) * Real.exp (-(γ / 2) * p * (n : ℝ) ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
    have hcard_exp :
        (#(validPartitions m n) : ℝ) ≤ Real.exp ((γ / 4) * p * (n : ℝ) ^ 2) := by
      have hpow : (#(validPartitions m n) : ℝ) ≤ (m : ℝ) ^ (m * n) := by
        exact_mod_cast card_validPartitions_le hm
      have hpow_exp :
          (m : ℝ) ^ (m * n) = Real.exp ((m : ℝ) * (n : ℝ) * Real.log (m : ℝ)) := by
        calc (m : ℝ) ^ (m * n)
            = (Real.exp (Real.log (m : ℝ))) ^ (m * n) := by rw [Real.exp_log hm_pos]
          _ = Real.exp ((m * n : ℕ) * Real.log (m : ℝ)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp ((m : ℝ) * (n : ℝ) * Real.log (m : ℝ)) := by push_cast; rfl
      have hmn_le :
          (m : ℝ) * (n : ℝ) * Real.log (m : ℝ) ≤ (γ / 4) * p * (n : ℝ) ^ 2 := by
        have hC4eq : (m : ℝ) * Real.log (m : ℝ) = (γ / 4) * C₄ := by
          dsimp only [C₄]; field_simp [hγ_pos.ne']
        calc (m : ℝ) * (n : ℝ) * Real.log (m : ℝ)
            = ((m : ℝ) * Real.log (m : ℝ)) * (n : ℝ) := by ring
          _ = ((γ / 4) * C₄) * (n : ℝ) := by rw [hC4eq]
          _ = (γ / 4) * (C₄ * (n : ℝ)) := by ring
          _ ≤ (γ / 4) * (C * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hC₄_le hn_pos.le) (by positivity)
          _ ≤ (γ / 4) * (p * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hCn_le (by positivity)
          _ = (γ / 4) * p * (n : ℝ) ^ 2 := by ring
      exact hpow.trans (hpow_exp ▸ Real.exp_le_exp.mpr hmn_le)
    calc ∑ E ∈ ground.powerset.filter (fun E ↦ ¬ GoodPred E), w E
        ≤ Real.exp ((γ / 4) * p * (n : ℝ) ^ 2) * Real.exp (-(γ / 2) * p * (n : ℝ) ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le)
      _ = Real.exp (-c₁ * p * (n : ℝ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; dsimp only [c₁]; ring
  have hsplit : (∑ E ∈ ground.powerset, Set.indicator {E | GoodPred E} w E) +
      (∑ E ∈ ground.powerset.filter (fun E ↦ ¬ GoodPred E), w E) = 1 := by
    have hgood_eq : ∑ E ∈ ground.powerset, Set.indicator {E | GoodPred E} w E =
        ∑ E ∈ ground.powerset.filter GoodPred, w E := by
      rw [sum_filter]
      refine sum_congr rfl fun E _ ↦ ?_
      by_cases hG : GoodPred E
      · rw [Set.indicator_of_mem (show E ∈ {E | GoodPred E} from hG)]
        split_ifs with h
        · rfl
        · exact absurd hG h
      · rw [Set.indicator_of_notMem (show E ∉ {E | GoodPred E} from hG)]
        split_ifs with h
        · exact absurd h hG
        · rfl
    rw [hgood_eq, sum_filter_add_sum_filter_not, Finset.sum_bernoulliWeight_powerset]
  linarith only [hbad_total, hsplit]

/-- Unfolded (under standard Lean axioms) form of the probabilistic KŁR theorem
`SimpleGraph.probabilistic_klr`. -/
theorem probabilistic_klr_aux {m : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] (hF : 2 ≤ #F.edgeFinset)
    {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ β > 0, ∃ ε > 0, ∃ C > 0, ∃ c₁ > 0,
      ∀ (n : ℕ), 1 ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        C * (n : ℝ) ^ (-(1 / F.toUniformHypergraph.maxDensity)) ≤ p →
        1 - Real.exp (-c₁ * p * (n : ℝ) ^ 2) ≤
          ∑ E ∈ (⊤ : SimpleGraph (Fin (m * n))).edgeFinset.powerset,
            Set.indicator
              {E | ∀ (V : Fin m → Finset (Fin (m * n))),
                Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
                ∀ (H : SimpleGraph (Fin (m * n))) [DecidableRel H.Adj], H ≤ edgeSampleGraph E →
                  (∀ i j : Fin m, F.Adj i j →
                    (∀ X' ⊆ V i, ∀ Y' ⊆ V j,
                      ε * (#(V i) : ℝ) ≤ (#X' : ℝ) → ε * (#(V j) : ℝ) ≤ (#Y' : ℝ) →
                      |(H.edgeDensity X' Y' : ℝ) / p -
                        (H.edgeDensity (V i) (V j) : ℝ) / p| ≤ ε) ∧
                    d ≤ (H.edgeDensity (V i) (V j) : ℝ) / p) →
                  ∀ (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj], H' ≤ H →
                    (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 →
                    ∃ f : Fin m → Fin (m * n),
                      (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)}
              (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (m * n))).edgeFinset) E := by
  by_cases hforest : ∀ S : Finset (Fin m), S.Nonempty → ∃ u ∈ S, #(S.filter (F.Adj u)) ≤ 1
  · exact probabilistic_klr_forest hm F hforest hd₀
  · push Not at hforest
    obtain ⟨S, hSne, hdeg⟩ := hforest
    exact probabilistic_klr_two_core hm F hF
      ⟨S, hSne, fun u hu ↦ by have := hdeg u hu; omega⟩ hd₀ hd₁

end ChernoffAndMain

end SimpleGraph
