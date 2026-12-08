/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.TreeIndependence
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.GraphMinor.NiceTreeDecomp
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Tree-Chromatic Number, Tree-Treewidth, and Tree-Independence Bridges

This module develops two canonical tree-decomposition graph invariants on `SimpleGraph` together
with `IndepSetFree` / `indepNum` / induced-subgraph bridge lemmas for the canonical
tree-independence number (`SimpleGraph.HasTreeIndepNumLe`, `SimpleGraph.treeIndepNum`) imported
from `PaperLib.Combinatorics.GraphMinor.TreeIndependence`:

1. **Tree-independence bridges** ($\mathrm{tree}\text{-}\alpha(G)$, Yolov 2018;
   Dallard--Milanič--Štorgel 2024): equivalence of `SimpleGraph.HasTreeIndepNumLe` with bag-wise
   `IndepSetFree (k + 1)` and finite bag-wise `(G.induce (X t)).indepNum ≤ k`, finite-index
   constructor `SimpleGraph.HasTreeIndepNumLe.of_finite_indepSetFree`, and induced-subgraph
   monotonicity `SimpleGraph.HasTreeIndepNumLe.induce` / `SimpleGraph.treeIndepNum_induce_le`.
2. **Tree-chromatic number** ($\mathrm{tree}\text{-}\chi(G)$, Seymour 2016):
   `SimpleGraph.HasTreeChromaticNumLe` and `SimpleGraph.treeChromaticNum`, with spanning-subgraph
   and induced-subgraph monotonicity, isomorphism invariance, `cliqueNum ≤ treeChromaticNum`,
   `treeChromaticNum ≤ chromaticNumber.toNat`, `treeChromaticNum ≤ treewidth + 1`, exact
   formula `treeChromaticNum = cliqueNum` on finite chordal graphs, and edgeless/complete bounds.
3. **Tree-treewidth** ($\mathrm{tree}\text{-}\mathrm{tw}(G)$, Liu--Norin--Wood 2024):
   `SimpleGraph.HasTreeTreewidthLe` and `SimpleGraph.treeTreewidth`, with spanning-subgraph and
   induced-subgraph monotonicity, isomorphism invariance, `treeTreewidth ≤ treewidth`, and
   `cliqueNum - 1 ≤ treeTreewidth`.

## Main declarations

* `SimpleGraph.hasTreeIndepNumLe_iff_indepSetFree`,
  `SimpleGraph.hasTreeIndepNumLe_iff_indepNum`,
  `SimpleGraph.HasTreeIndepNumLe.of_finite_indepSetFree`,
  `SimpleGraph.HasTreeIndepNumLe.induce`, `SimpleGraph.treeIndepNum_induce_le`.
* `SimpleGraph.HasTreeChromaticNumLe`, `SimpleGraph.hasTreeChromaticNumLe_def`,
  `SimpleGraph.hasTreeChromaticNumLe_iff`, `SimpleGraph.HasTreeChromaticNumLe.of_finite`,
  `SimpleGraph.HasTreeChromaticNumLe.mono`, `SimpleGraph.HasTreeChromaticNumLe.anti`,
  `SimpleGraph.HasTreeChromaticNumLe.induce`, `SimpleGraph.Iso.hasTreeChromaticNumLe_iff`,
  `SimpleGraph.treeChromaticNum`, `SimpleGraph.treeChromaticNum_def`,
  `SimpleGraph.hasTreeChromaticNumLe_treeChromaticNum`, `SimpleGraph.treeChromaticNum_le_iff`,
  `SimpleGraph.treeChromaticNum_mono`, `SimpleGraph.treeChromaticNum_induce_le`,
  `SimpleGraph.Iso.treeChromaticNum_eq`, `SimpleGraph.cliqueNum_le_treeChromaticNum`,
  `SimpleGraph.treeChromaticNum_le_chromaticNumber_toNat`,
  `SimpleGraph.treeChromaticNum_le_treewidth_add_one`,
  `SimpleGraph.IsChordal.treeChromaticNum_eq_cliqueNum`,
  `SimpleGraph.one_le_treeChromaticNum`, `SimpleGraph.two_le_treeChromaticNum_of_adj`,
  `SimpleGraph.treeChromaticNum_bot`, `SimpleGraph.treeChromaticNum_top`.
* `SimpleGraph.HasTreeTreewidthLe`, `SimpleGraph.hasTreeTreewidthLe_def`,
  `SimpleGraph.hasTreeTreewidthLe_iff`, `SimpleGraph.HasTreeTreewidthLe.of_finite`,
  `SimpleGraph.HasTreeTreewidthLe.mono`, `SimpleGraph.HasTreeTreewidthLe.anti`,
  `SimpleGraph.HasTreeTreewidthLe.induce`, `SimpleGraph.Iso.hasTreeTreewidthLe_iff`,
  `SimpleGraph.treeTreewidth`, `SimpleGraph.treeTreewidth_def`,
  `SimpleGraph.hasTreeTreewidthLe_treeTreewidth`, `SimpleGraph.treeTreewidth_le_iff`,
  `SimpleGraph.treeTreewidth_mono`, `SimpleGraph.treeTreewidth_induce_le`,
  `SimpleGraph.Iso.treeTreewidth_eq`, `SimpleGraph.treeTreewidth_le_treewidth`,
  `SimpleGraph.cliqueNum_sub_one_le_treeTreewidth`,
  `SimpleGraph.treeTreewidth_bot`, `SimpleGraph.treeTreewidth_top`.
* Witnesses: `SimpleGraph.treeChromaticNum_cycleGraph_four`,
  `SimpleGraph.treeIndepNum_completeGraph_fin_four`,
  `SimpleGraph.treeChromaticNum_completeGraph_fin_four`,
  `SimpleGraph.treeTreewidth_completeGraph_fin_four`,
  `SimpleGraph.exists_nontrivial_treeParameters_witness`.
-/

public section

namespace SimpleGraph

section Helpers

private def iso_induce_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) : G.induce S ≃g H.induce (e '' S) where
  toFun := fun ⟨v, hv⟩ ↦ ⟨e v, ⟨v, hv, rfl⟩⟩
  invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
    rcases hw with ⟨v, hv, rfl⟩; simpa using hv⟩
  left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
  right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
  map_rel_iff' := fun {a b} ↦ e.map_adj_iff

private def iso_induce_sub_induce {V : Type*} (G : SimpleGraph V) (s S : Set V) :
    (G.induce s).induce {x : s | x.1 ∈ S} ≃g G.induce (s ∩ S) where
  toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
  invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := Iff.rfl

private lemma isTreeDecomposition_map_iso {V W I : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {T : SimpleGraph I} {X : I → Set V} (h : G.IsTreeDecomposition T X) (e : G ≃g H) :
    H.IsTreeDecomposition T (fun t ↦ e '' X t) := by
  refine ⟨h.isTree, ?_, ?_, ?_⟩
  · ext w
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := h.exists_mem_of_vertex (e.symm w)
    exact ⟨t, e.symm w, ht, e.apply_symm_apply w⟩
  · intro u v hadj
    obtain ⟨t, hu, hv⟩ := h.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
    exact ⟨t, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  · intro w
    have hset : {t : I | w ∈ e '' X t} = {t : I | e.symm w ∈ X t} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨x, hx, hfx⟩ ↦ by rw [← hfx]; simpa using hx,
        fun hx ↦ ⟨e.symm w, hx, e.apply_symm_apply w⟩⟩
    change (T.induce {t : I | w ∈ e '' X t}).Preconnected
    rw [hset]
    exact h.preconnected_fiber (e.symm w)

private lemma isTreeDecomposition_fin_reindex {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (h : G.IsTreeDecomposition T X) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (X' : Fin n → Set V) (σ : Fin n ≃ I),
      G.IsTreeDecomposition T' X' ∧ ∀ t, X' t = X (σ t) := by
  let _ : Fintype I := Fintype.ofFinite I
  let σ : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let e : T.comap σ ≃g T := { toEquiv := σ, map_rel_iff' := Iff.rfl }
  exact ⟨Fintype.card I, T.comap σ, X ∘ σ, σ, h.comap_treeIso e, fun _ ↦ rfl⟩

private lemma hasTreewidthLe_of_iso {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : G.HasTreewidthLe k) : H.HasTreewidthLe k :=
  (e.hasTreewidthLe_iff).mp h

end Helpers

/-! ### 1. Tree-Independence Number Bridges -/

section TreeIndepNumBridges

variable {V I : Type*}

/-- Characterization of `SimpleGraph.HasTreeIndepNumLe` via bag-wise `IndepSetFree (k + 1)`. -/
theorem hasTreeIndepNumLe_iff_indepSetFree {G : SimpleGraph V} {k : ℕ} :
    G.HasTreeIndepNumLe k ↔ ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecomposition T X ∧ ∀ t : Fin n, (G.induce (X t)).IndepSetFree (k + 1) := by
  classical
  simp only [hasTreeIndepNumLe_iff, isTreeDecompositionOfIndepLe_iff]
  refine ⟨fun ⟨n, T, X, hTD, hbags⟩ ↦ ⟨n, T, X, hTD, fun t s hs ↦ ?_⟩,
    fun ⟨n, T, X, hTD, hfree⟩ ↦ ⟨n, T, X, hTD, fun t S hsub hind ↦ ?_⟩⟩
  · let S : Finset V := s.map (Function.Embedding.subtype _)
    have hsub : (S : Set V) ⊆ X t := fun _ hv ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hv
      exact x.2
    have hind : G.IsIndepSet (S : Set V) := fun _ hu _ hv hne hadj ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hs.isIndepSet hx hy (Subtype.coe_ne_coe.mp hne) hadj
    have hle := hbags t S hsub hind
    rw [Finset.card_map, hs.card_eq] at hle
    omega
  · by_contra! hgt
    obtain ⟨U, hUS, hUcard⟩ := Finset.exists_subset_card_eq hgt
    let U₀ : Finset (X t) := U.subtype (· ∈ X t)
    have hcard : U₀.card = k + 1 := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem fun v hv ↦ hsub (hUS hv), hUcard]
    have hind₀ : (G.induce (X t)).IsIndepSet (U₀ : Set (X t)) := fun x hx y hy hne hadj ↦
      hind (hUS (Finset.mem_subtype.mp hx)) (hUS (Finset.mem_subtype.mp hy))
        (Subtype.coe_ne_coe.mpr hne) hadj
    exact hfree t U₀ ⟨hind₀, hcard⟩

/-- Characterization of `HasTreeIndepNumLe` on a finite vertex type via bag independence
numbers. -/
theorem hasTreeIndepNumLe_iff_indepNum [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.HasTreeIndepNumLe k ↔ ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecomposition T X ∧ ∀ t : Fin n, (G.induce (X t)).indepNum ≤ k := by
  simp only [hasTreeIndepNumLe_iff, isTreeDecompositionOfIndepLe_iff_indepNum]

/-- Any tree decomposition on `[Finite I]` whose bags have no `(k + 1)`-independent set witnesses
`G.HasTreeIndepNumLe k`. -/
theorem HasTreeIndepNumLe.of_finite_indepSetFree [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {k : ℕ} (hTD : G.IsTreeDecomposition T X)
    (hfree : ∀ t : I, (G.induce (X t)).IndepSetFree (k + 1)) : G.HasTreeIndepNumLe k := by
  obtain ⟨n, T', X', σ, hTD', hX'⟩ := isTreeDecomposition_fin_reindex hTD
  refine hasTreeIndepNumLe_iff_indepSetFree.mpr ⟨n, T', X', hTD', fun t ↦ ?_⟩
  rw [hX' t]
  exact hfree (σ t)

/-- Induced subgraphs inherit `SimpleGraph.HasTreeIndepNumLe`. -/
theorem HasTreeIndepNumLe.induce {G : SimpleGraph V} {k : ℕ} (h : G.HasTreeIndepNumLe k)
    (s : Set V) : (G.induce s).HasTreeIndepNumLe k :=
  (Embedding.induce s).hasTreeIndepNumLe h

/-- Induced-subgraph monotonicity of `SimpleGraph.treeIndepNum`. -/
theorem treeIndepNum_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).treeIndepNum ≤ G.treeIndepNum :=
  (Embedding.induce s).treeIndepNum_le

end TreeIndepNumBridges

/-! ### 2. Tree-Chromatic Number -/

section TreeChromaticNum

variable {V W I : Type*}

/-- `G` has tree-chromatic number at most `k` if it admits a finite-tree decomposition whose every
bag induces a `k`-colorable subgraph. -/
def HasTreeChromaticNumLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
    G.IsTreeDecomposition T X ∧ ∀ t : Fin n, (G.induce (X t)).Colorable k

/-- Definitional expansion of `SimpleGraph.HasTreeChromaticNumLe`. -/
lemma hasTreeChromaticNumLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasTreeChromaticNumLe k = (∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecomposition T X ∧ ∀ t : Fin n, (G.induce (X t)).Colorable k) := by
  unfold HasTreeChromaticNumLe; rfl

/-- Characterization of `SimpleGraph.HasTreeChromaticNumLe`. -/
@[simp, grind =]
lemma hasTreeChromaticNumLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasTreeChromaticNumLe k ↔ ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecomposition T X ∧ ∀ t : Fin n, (G.induce (X t)).Colorable k := by
  rw [hasTreeChromaticNumLe_def]

/-- Any tree decomposition on `[Finite I]` whose bags are `k`-colorable witnesses
`G.HasTreeChromaticNumLe k`. -/
theorem HasTreeChromaticNumLe.of_finite [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} (hTD : G.IsTreeDecomposition T X)
    (hcol : ∀ t : I, (G.induce (X t)).Colorable k) : G.HasTreeChromaticNumLe k := by
  obtain ⟨n, T', X', σ, hTD', hX'⟩ := isTreeDecomposition_fin_reindex hTD
  refine ⟨n, T', X', hTD', fun t ↦ ?_⟩
  rw [hX' t]
  exact hcol (σ t)

/-- Monotonicity of `SimpleGraph.HasTreeChromaticNumLe` in `k`. -/
theorem HasTreeChromaticNumLe.mono {G : SimpleGraph V} {k m : ℕ} (h : G.HasTreeChromaticNumLe k)
    (hkm : k ≤ m) : G.HasTreeChromaticNumLe m :=
  let ⟨n, T, X, hTD, hcol⟩ := h
  ⟨n, T, X, hTD, fun t ↦ (hcol t).mono hkm⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasTreeChromaticNumLe`. -/
theorem HasTreeChromaticNumLe.anti {G₁ G₂ : SimpleGraph V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.HasTreeChromaticNumLe k) : G₁.HasTreeChromaticNumLe k :=
  let ⟨n, T, X, hTD, hcol⟩ := h
  ⟨n, T, X, hTD.anti hle, fun t ↦ (hcol t).of_hom ⟨id, fun hadj ↦ hle hadj⟩⟩

/-- Induced subgraphs inherit `HasTreeChromaticNumLe`. -/
theorem HasTreeChromaticNumLe.induce {G : SimpleGraph V} {k : ℕ} (h : G.HasTreeChromaticNumLe k)
    (s : Set V) : (G.induce s).HasTreeChromaticNumLe k := by
  obtain ⟨n, T, X, hTD, hcol⟩ := h
  refine ⟨n, T, fun t ↦ {x : s | x.1 ∈ X t}, hTD.induce s, fun t ↦ ?_⟩
  let ι : (G.induce s).induce {x : s | x.1 ∈ X t} →g G.induce (X t) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_rel' := id }
  exact (hcol t).of_hom ι

private lemma Iso.hasTreeChromaticNumLe_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasTreeChromaticNumLe k → H.HasTreeChromaticNumLe k := by
  rintro ⟨n, T, X, hTD, hcol⟩
  exact ⟨n, T, fun t ↦ e '' X t, isTreeDecomposition_map_iso hTD e,
    fun t ↦ (colorable_congr (iso_induce_image e (X t))).mp (hcol t)⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasTreeChromaticNumLe`. -/
theorem Iso.hasTreeChromaticNumLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasTreeChromaticNumLe k ↔ H.HasTreeChromaticNumLe k :=
  ⟨e.hasTreeChromaticNumLe_imp, e.symm.hasTreeChromaticNumLe_imp⟩

/-- The *tree-chromatic number* $\mathrm{tree}\text{-}\chi(G)$ of a finite graph `G`. -/
@[nolint unusedArguments]
noncomputable def treeChromaticNum [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasTreeChromaticNumLe k}

/-- Definitional expansion of `SimpleGraph.treeChromaticNum`. -/
lemma treeChromaticNum_def [Finite V] (G : SimpleGraph V) :
    G.treeChromaticNum = sInf {k : ℕ | G.HasTreeChromaticNumLe k} := by
  unfold treeChromaticNum; rfl

private lemma hasTreeChromaticNumLe_chromaticNumber_toNat [Finite V] (G : SimpleGraph V) :
    G.HasTreeChromaticNumLe G.chromaticNumber.toNat := by
  have hcol : G.Colorable G.chromaticNumber.toNat := by
    let _ := Fintype.ofFinite V
    exact G.colorable_chromaticNumber_of_fintype
  refine ⟨1, ⊥, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial, fun _ ↦ ?_⟩
  exact hcol.of_hom (Embedding.induce Set.univ).toHom

/-- Every finite simple graph achieves a tree decomposition whose bags are
`G.treeChromaticNum`-colorable. -/
theorem hasTreeChromaticNumLe_treeChromaticNum [Finite V] (G : SimpleGraph V) :
    G.HasTreeChromaticNumLe G.treeChromaticNum :=
  Nat.sInf_mem (s := {k : ℕ | G.HasTreeChromaticNumLe k})
    ⟨G.chromaticNumber.toNat, G.hasTreeChromaticNumLe_chromaticNumber_toNat⟩

/-- On a finite vertex type, `G.treeChromaticNum ≤ k` iff `G.HasTreeChromaticNumLe k`. -/
@[simp, grind =]
theorem treeChromaticNum_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.treeChromaticNum ≤ k ↔ G.HasTreeChromaticNumLe k :=
  ⟨G.hasTreeChromaticNumLe_treeChromaticNum.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- On a finite vertex type, `G.treeChromaticNum ≤ G.chromaticNumber.toNat`. -/
theorem treeChromaticNum_le_chromaticNumber_toNat [Finite V] (G : SimpleGraph V) :
    G.treeChromaticNum ≤ G.chromaticNumber.toNat :=
  treeChromaticNum_le_iff.mpr G.hasTreeChromaticNumLe_chromaticNumber_toNat

/-- Spanning-subgraph monotonicity of `SimpleGraph.treeChromaticNum`. -/
theorem treeChromaticNum_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.treeChromaticNum ≤ G₂.treeChromaticNum :=
  treeChromaticNum_le_iff.mpr (G₂.hasTreeChromaticNumLe_treeChromaticNum.anti hle)

/-- Induced-subgraph monotonicity of `SimpleGraph.treeChromaticNum`. -/
theorem treeChromaticNum_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).treeChromaticNum ≤ G.treeChromaticNum :=
  treeChromaticNum_le_iff.mpr (G.hasTreeChromaticNumLe_treeChromaticNum.induce s)

/-- Graph isomorphism invariance of `SimpleGraph.treeChromaticNum`. -/
theorem Iso.treeChromaticNum_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.treeChromaticNum = H.treeChromaticNum :=
  le_antisymm
    (treeChromaticNum_le_iff.mpr
      ((e.hasTreeChromaticNumLe_iff).mpr H.hasTreeChromaticNumLe_treeChromaticNum))
    (treeChromaticNum_le_iff.mpr
      ((e.hasTreeChromaticNumLe_iff).mp G.hasTreeChromaticNumLe_treeChromaticNum))

/-- For every finite simple graph `G`, `G.cliqueNum ≤ G.treeChromaticNum`. -/
theorem cliqueNum_le_treeChromaticNum [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ G.treeChromaticNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨n, T, X, hTD, hcol⟩ := G.hasTreeChromaticNumLe_treeChromaticNum
  obtain ⟨t, hsub⟩ := hTD.exists_subset_bag_of_isClique s.finite_toSet hs.isClique
  let s' : Finset (X t) := s.subtype (· ∈ X t)
  have hmap : s'.map ⟨Subtype.val, Subtype.val_injective⟩ = s := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, s']
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
  have hcl' : (G.induce (X t)).IsClique (s' : Set (X t)) := by
    intro a ha b hb hab
    have ha' : a.1 ∈ (s : Set V) := by simpa [s'] using ha
    have hb' : b.1 ∈ (s : Set V) := by simpa [s'] using hb
    exact hs.isClique ha' hb' (Subtype.coe_ne_coe.mpr hab)
  have hle := hcl'.card_le_of_colorable (hcol t)
  have hcard_eq : s'.card = s.card := by
    simpa [Finset.card_map] using congrArg Finset.card hmap
  rw [← hs.card_eq, ← hcard_eq]
  exact hle

/-- For every finite simple graph `G`, `G.treeChromaticNum ≤ G.treewidth + 1`. -/
theorem treeChromaticNum_le_treewidth_add_one [Finite V] (G : SimpleGraph V) :
    G.treeChromaticNum ≤ G.treewidth + 1 := by
  refine G.treeChromaticNum_le_chromaticNumber_toNat.trans ?_
  have hfin : G.chromaticNumber ≠ ⊤ := by
    let _ := Fintype.ofFinite V
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  have hle := G.chromaticNumber_le_treewidth_add_one
  rw [← ENat.natCast_toNat hfin, ← Nat.cast_add_one, Nat.cast_le] at hle
  exact hle

/-- Every finite chordal graph satisfies `G.treeChromaticNum = G.cliqueNum`. -/
theorem IsChordal.treeChromaticNum_eq_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) : G.treeChromaticNum = G.cliqueNum := by
  refine le_antisymm ?_ G.cliqueNum_le_treeChromaticNum
  refine G.treeChromaticNum_le_chromaticNumber_toNat.trans ?_
  rw [hG.chromaticNumber_eq_cliqueNum, ENat.toNat_natCast]

/-- Every nonempty finite simple graph satisfies `1 ≤ G.treeChromaticNum`. -/
theorem one_le_treeChromaticNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.treeChromaticNum := by
  have hcl : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  exact hcl.trans G.cliqueNum_le_treeChromaticNum

/-- Every finite simple graph with an edge satisfies `2 ≤ G.treeChromaticNum`. -/
theorem two_le_treeChromaticNum_of_adj [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : 2 ≤ G.treeChromaticNum := by
  classical
  have hcl : ({u, v} : Finset V).card ≤ G.cliqueNum :=
    (show G.IsClique ({u, v} : Finset V) from by
      rw [Finset.coe_pair, isClique_pair]
      exact fun _ ↦ hadj).card_le_cliqueNum
  rw [Finset.card_pair hadj.ne] at hcl
  exact hcl.trans G.cliqueNum_le_treeChromaticNum

/-- The edgeless graph `(⊥ : SimpleGraph V)` on a nonempty finite vertex type has
`treeChromaticNum = 1`. -/
theorem treeChromaticNum_bot [Finite V] [Nonempty V] : (⊥ : SimpleGraph V).treeChromaticNum = 1 :=
  le_antisymm
    ((⊥ : SimpleGraph V).treeChromaticNum_le_treewidth_add_one.trans_eq (by simp [treewidth_bot]))
    (⊥ : SimpleGraph V).one_le_treeChromaticNum

/-- The complete graph `(⊤ : SimpleGraph V)` on a finite vertex type has
`treeChromaticNum = Nat.card V`. -/
theorem treeChromaticNum_top [Finite V] : (⊤ : SimpleGraph V).treeChromaticNum = Nat.card V := by
  refine le_antisymm ?_ ?_
  · have hle := (⊤ : SimpleGraph V).treeChromaticNum_le_chromaticNumber_toNat
    let _ := Fintype.ofFinite V
    rw [chromaticNumber_top, ENat.toNat_natCast, ← Nat.card_eq_fintype_card] at hle
    exact hle
  · simpa [cliqueNum_top] using (⊤ : SimpleGraph V).cliqueNum_le_treeChromaticNum

end TreeChromaticNum

/-! ### 3. Tree-Treewidth -/

section TreeTreewidth

variable {V W I : Type*}

/-- `G` has tree-treewidth at most `k` if it admits a finite-tree decomposition whose every bag
induces a subgraph of treewidth at most `k`. -/
def HasTreeTreewidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
    G.IsTreeDecomposition T X ∧ ∀ t : Fin n, (G.induce (X t)).HasTreewidthLe k

/-- Definitional expansion of `SimpleGraph.HasTreeTreewidthLe`. -/
lemma hasTreeTreewidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasTreeTreewidthLe k = (∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecomposition T X ∧ ∀ t : Fin n, (G.induce (X t)).HasTreewidthLe k) := by
  unfold HasTreeTreewidthLe; rfl

/-- Characterization of `SimpleGraph.HasTreeTreewidthLe`. -/
@[simp, grind =]
lemma hasTreeTreewidthLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasTreeTreewidthLe k ↔ ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecomposition T X ∧ ∀ t : Fin n, (G.induce (X t)).HasTreewidthLe k := by
  rw [hasTreeTreewidthLe_def]

/-- Any tree decomposition on `[Finite I]` whose bags have treewidth at most `k` witnesses
`G.HasTreeTreewidthLe k`. -/
theorem HasTreeTreewidthLe.of_finite [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} (hTD : G.IsTreeDecomposition T X)
    (htw : ∀ t : I, (G.induce (X t)).HasTreewidthLe k) : G.HasTreeTreewidthLe k := by
  obtain ⟨n, T', X', σ, hTD', hX'⟩ := isTreeDecomposition_fin_reindex hTD
  refine ⟨n, T', X', hTD', fun t ↦ ?_⟩
  rw [hX' t]
  exact htw (σ t)

/-- Monotonicity of `SimpleGraph.HasTreeTreewidthLe` in `k`. -/
theorem HasTreeTreewidthLe.mono {G : SimpleGraph V} {k m : ℕ} (h : G.HasTreeTreewidthLe k)
    (hkm : k ≤ m) : G.HasTreeTreewidthLe m :=
  let ⟨n, T, X, hTD, htw⟩ := h
  ⟨n, T, X, hTD, fun t ↦ (htw t).mono hkm⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasTreeTreewidthLe`. -/
theorem HasTreeTreewidthLe.anti {G₁ G₂ : SimpleGraph V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.HasTreeTreewidthLe k) : G₁.HasTreeTreewidthLe k :=
  let ⟨n, T, X, hTD, htw⟩ := h
  ⟨n, T, X, hTD.anti hle, fun t ↦ (htw t).anti fun _ _ hadj ↦ hle hadj⟩

/-- Induced subgraphs inherit `HasTreeTreewidthLe`. -/
theorem HasTreeTreewidthLe.induce {G : SimpleGraph V} {k : ℕ} (h : G.HasTreeTreewidthLe k)
    (s : Set V) : (G.induce s).HasTreeTreewidthLe k := by
  obtain ⟨n, T, X, hTD, htw⟩ := h
  refine ⟨n, T, fun t ↦ {x : s | x.1 ∈ X t}, hTD.induce s, fun t ↦ ?_⟩
  have hsub : (G.induce (s ∩ X t)).HasTreewidthLe k := by
    have heq : G.induce (s ∩ X t) ≃g (G.induce (X t)).induce {x : X t | x.1 ∈ s} :=
      { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact hasTreewidthLe_of_iso heq.symm ((htw t).induce _)
  exact hasTreewidthLe_of_iso (iso_induce_sub_induce G s (X t)).symm hsub

private lemma Iso.hasTreeTreewidthLe_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasTreeTreewidthLe k → H.HasTreeTreewidthLe k := by
  rintro ⟨n, T, X, hTD, htw⟩
  exact ⟨n, T, fun t ↦ e '' X t, isTreeDecomposition_map_iso hTD e,
    fun t ↦ hasTreewidthLe_of_iso (iso_induce_image e (X t)) (htw t)⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasTreeTreewidthLe`. -/
theorem Iso.hasTreeTreewidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasTreeTreewidthLe k ↔ H.HasTreeTreewidthLe k :=
  ⟨e.hasTreeTreewidthLe_imp, e.symm.hasTreeTreewidthLe_imp⟩

/-- The *tree-treewidth* $\mathrm{tree}\text{-}\mathrm{tw}(G)$ of a finite graph `G`. -/
@[nolint unusedArguments]
noncomputable def treeTreewidth [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasTreeTreewidthLe k}

/-- Definitional expansion of `SimpleGraph.treeTreewidth`. -/
lemma treeTreewidth_def [Finite V] (G : SimpleGraph V) :
    G.treeTreewidth = sInf {k : ℕ | G.HasTreeTreewidthLe k} := by
  unfold treeTreewidth; rfl

private lemma hasTreeTreewidthLe_treewidth [Finite V] (G : SimpleGraph V) :
    G.HasTreeTreewidthLe G.treewidth := by
  refine ⟨1, ⊥, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial, fun _ ↦ ?_⟩
  exact hasTreewidthLe_of_iso (induceUnivIso G).symm G.hasTreewidthLe_treewidth

/-- Every finite simple graph achieves a tree decomposition whose bags have treewidth at most
`G.treeTreewidth`. -/
theorem hasTreeTreewidthLe_treeTreewidth [Finite V] (G : SimpleGraph V) :
    G.HasTreeTreewidthLe G.treeTreewidth :=
  Nat.sInf_mem (s := {k : ℕ | G.HasTreeTreewidthLe k}) ⟨G.treewidth, G.hasTreeTreewidthLe_treewidth⟩

/-- On a finite vertex type, `G.treeTreewidth ≤ k` iff `G.HasTreeTreewidthLe k`. -/
@[simp, grind =]
theorem treeTreewidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.treeTreewidth ≤ k ↔ G.HasTreeTreewidthLe k :=
  ⟨G.hasTreeTreewidthLe_treeTreewidth.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- On a finite vertex type, `G.treeTreewidth ≤ G.treewidth`. -/
theorem treeTreewidth_le_treewidth [Finite V] (G : SimpleGraph V) :
    G.treeTreewidth ≤ G.treewidth :=
  treeTreewidth_le_iff.mpr G.hasTreeTreewidthLe_treewidth

/-- Spanning-subgraph monotonicity of `SimpleGraph.treeTreewidth`. -/
theorem treeTreewidth_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.treeTreewidth ≤ G₂.treeTreewidth :=
  treeTreewidth_le_iff.mpr (G₂.hasTreeTreewidthLe_treeTreewidth.anti hle)

/-- Induced-subgraph monotonicity of `SimpleGraph.treeTreewidth`. -/
theorem treeTreewidth_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).treeTreewidth ≤ G.treeTreewidth :=
  treeTreewidth_le_iff.mpr (G.hasTreeTreewidthLe_treeTreewidth.induce s)

/-- Graph isomorphism invariance of `SimpleGraph.treeTreewidth`. -/
theorem Iso.treeTreewidth_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.treeTreewidth = H.treeTreewidth :=
  le_antisymm
    (treeTreewidth_le_iff.mpr ((e.hasTreeTreewidthLe_iff).mpr H.hasTreeTreewidthLe_treeTreewidth))
    (treeTreewidth_le_iff.mpr ((e.hasTreeTreewidthLe_iff).mp G.hasTreeTreewidthLe_treeTreewidth))

/-- For every finite simple graph `G`, `G.cliqueNum - 1 ≤ G.treeTreewidth`. -/
theorem cliqueNum_sub_one_le_treeTreewidth [Finite V] (G : SimpleGraph V) :
    G.cliqueNum - 1 ≤ G.treeTreewidth := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨n, T, X, hTD, htw⟩ := G.hasTreeTreewidthLe_treeTreewidth
  obtain ⟨t, hsub⟩ := hTD.exists_subset_bag_of_isClique s.finite_toSet hs.isClique
  let s' : Finset (X t) := s.subtype (· ∈ X t)
  have hmap : s'.map ⟨Subtype.val, Subtype.val_injective⟩ = s := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, s']
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
  have hcl' : (G.induce (X t)).IsClique (s' : Set (X t)) := by
    intro a ha b hb hab
    have ha' : a.1 ∈ (s : Set V) := by simpa [s'] using ha
    have hb' : b.1 ∈ (s : Set V) := by simpa [s'] using hb
    exact hs.isClique ha' hb' (Subtype.coe_ne_coe.mpr hab)
  have hle := (htw t).card_le_of_isClique hcl'
  have hcard_eq : s'.card = s.card := by
    simpa [Finset.card_map] using congrArg Finset.card hmap
  rw [← hs.card_eq, ← hcard_eq]
  omega

/-- The edgeless graph `(⊥ : SimpleGraph V)` on a finite vertex type has `treeTreewidth = 0`. -/
theorem treeTreewidth_bot [Finite V] : (⊥ : SimpleGraph V).treeTreewidth = 0 :=
  Nat.le_zero.mp ((⊥ : SimpleGraph V).treeTreewidth_le_treewidth.trans_eq treewidth_bot)

/-- The complete graph `(⊤ : SimpleGraph V)` on a finite vertex type has
`treeTreewidth = Nat.card V - 1`. -/
theorem treeTreewidth_top [Finite V] : (⊤ : SimpleGraph V).treeTreewidth = Nat.card V - 1 := by
  refine le_antisymm
    ((⊤ : SimpleGraph V).treeTreewidth_le_treewidth.trans_eq treewidth_top_eq_natCard_sub_one) ?_
  have hcl := (⊤ : SimpleGraph V).cliqueNum_sub_one_le_treeTreewidth
  rwa [cliqueNum_top] at hcl

end TreeTreewidth

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- The `4`-cycle `cycleGraph 4` has tree-chromatic number `2`. -/
theorem treeChromaticNum_cycleGraph_four : (cycleGraph 4).treeChromaticNum = 2 := by
  refine le_antisymm ?_ ?_
  · refine (cycleGraph 4).treeChromaticNum_le_chromaticNumber_toNat.trans ?_
    have hadj : ∀ u v : Fin 4, (cycleGraph 4).Adj u v → u.val % 2 ≠ v.val % 2 := by decide
    have hcol : (cycleGraph 4).Colorable 2 := by
      refine ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
      intro u v huv
      exact fun heq ↦ hadj u v huv (congrArg Fin.val heq)
    have hfin : (cycleGraph 4).chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcol.chromaticNumber_le
    have hle := hcol.chromaticNumber_le
    rw [← ENat.natCast_toNat hfin, Nat.cast_le] at hle
    exact hle
  · exact two_le_treeChromaticNum_of_adj (by decide : (cycleGraph 4).Adj 0 1)

/-- `completeGraph (Fin 4)` has tree-independence number `1`. -/
theorem treeIndepNum_completeGraph_fin_four : (completeGraph (Fin 4)).treeIndepNum = 1 :=
  treeIndepNum_top (V := Fin 4)

/-- `completeGraph (Fin 4)` has tree-chromatic number `4`. -/
theorem treeChromaticNum_completeGraph_fin_four : (completeGraph (Fin 4)).treeChromaticNum = 4 := by
  simpa using treeChromaticNum_top (V := Fin 4)

/-- `completeGraph (Fin 4)` has tree-treewidth `3`. -/
theorem treeTreewidth_completeGraph_fin_four : (completeGraph (Fin 4)).treeTreewidth = 3 := by
  simpa using treeTreewidth_top (V := Fin 4)

/-- Non-vacuity and separation witness for `HasTreeIndepNumLe`, `HasTreeChromaticNumLe`, and
`HasTreeTreewidthLe` on `cycleGraph 4` and `completeGraph (Fin 4)`. -/
theorem exists_nontrivial_treeParameters_witness :
    (cycleGraph 4).HasTreeChromaticNumLe 2 ∧ ¬ (cycleGraph 4).HasTreeChromaticNumLe 1 ∧
      (completeGraph (Fin 4)).HasTreeIndepNumLe 1 ∧
        ¬ (completeGraph (Fin 4)).HasTreeIndepNumLe 0 ∧
      (completeGraph (Fin 4)).HasTreeTreewidthLe 3 ∧
        ¬ (completeGraph (Fin 4)).HasTreeTreewidthLe 2 := by
  simp only [← treeChromaticNum_le_iff, ← treeIndepNum_le_iff, ← treeTreewidth_le_iff,
    treeChromaticNum_cycleGraph_four, treeIndepNum_completeGraph_fin_four,
    treeTreewidth_completeGraph_fin_four]
  omega

end Witnesses

end SimpleGraph
