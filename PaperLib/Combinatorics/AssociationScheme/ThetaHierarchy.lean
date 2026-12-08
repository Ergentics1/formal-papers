module

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Combinatorics.Graph.Matching.VertexCover

/-!
# The Schrijver–Lovász–Szegedy $\vartheta$-Hierarchy, Laplacian Bounds, and Bipartite Inertia

This module extends `PaperLib.Combinatorics.AssociationScheme.LovaszTheta` with:

1. **Schrijver's $\vartheta'(G)$**: Entrywise-nonnegative spectraplex `G.schrijverThetaSet` and
   supremum `G.schrijverTheta`, with `(G.indepNum : ℝ) ≤ G.schrijverTheta ≤ lovaszTheta G`.
2. **Szegedy's $\vartheta^+(G)$**: Edge-nonpositive spectraplex `G.szegedyThetaSet` and supremum
   `G.szegedyTheta`, with `lovaszTheta G ≤ G.szegedyTheta ≤ (Gᶜ.chromaticNumber.toNat : ℝ)`.
3. **Cleared-denominator Hoffman & Laplacian bounds**: Least adjacency eigenvalue `μ ≤ 0`, largest
   Laplacian eigenvalue `0 ≤ μ₁` with `0 < μ₁ ↔ G ≠ ⊥`, the van Dam–Haemers /
   Bachoc–Gundert–Passuello bound `μ₁ * G.szegedyTheta ≤ |V| * (μ₁ - G.minDegree)`, its regular
   reduction to Hoffman's ratio bound, and the cleared-denominator Hoffman bound for any `Δ : ℕ`.
4. **Bipartite König-matching weighted inertia equality**: Every finite bipartite graph `G` admits
   a real symmetric `H` with `W = H ⊙ A_G` symmetric and
   `min (#{i | 0 ≤ λ_i(W)}) (#{i | λ_i(W) ≤ 0}) = G.indepNum`.

## Main declarations

* `SimpleGraph.schrijverThetaSet`, `SimpleGraph.schrijverTheta`,
  `SimpleGraph.isCompact_schrijverThetaSet`,
  `SimpleGraph.exists_mem_schrijverThetaSet_eq_schrijverTheta`,
  `SimpleGraph.indepNum_le_schrijverTheta`, `SimpleGraph.schrijverTheta_le_lovaszTheta`,
  `SimpleGraph.schrijverTheta_anti`, `SimpleGraph.schrijverTheta_congr`.
* `SimpleGraph.szegedyThetaSet`, `SimpleGraph.szegedyTheta`,
  `SimpleGraph.isCompact_szegedyThetaSet`,
  `SimpleGraph.exists_mem_szegedyThetaSet_eq_szegedyTheta`,
  `SimpleGraph.lovaszTheta_le_szegedyTheta`, `SimpleGraph.szegedyTheta_le_of_compl_colorable`,
  `SimpleGraph.szegedyTheta_le_chromaticNumber_compl`, `SimpleGraph.szegedyTheta_anti`,
  `SimpleGraph.szegedyTheta_congr`.
* `SimpleGraph.eigenvalues₀_last_adjMatrix_nonpos`, `SimpleGraph.mul_lovaszTheta_le_hoffman`,
  `SimpleGraph.add_abs_mul_lovaszTheta_le_hoffman`, `SimpleGraph.lapEigenvalues₀_zero_nonneg`,
  `SimpleGraph.lapEigenvalues₀_zero_pos_iff_ne_bot`,
  `SimpleGraph.lapEigenvalues₀_zero_mul_szegedyTheta_le`,
  `SimpleGraph.lapEigenvalues₀_zero_mul_lovaszTheta_le`,
  `SimpleGraph.szegedyTheta_le_laplacian_bound`, `SimpleGraph.lovaszTheta_le_laplacian_bound`,
  `SimpleGraph.lapEigenvalues₀_zero_eq_of_isRegularOfDegree`,
  `SimpleGraph.laplacian_bound_eq_hoffman_ratio`.
* `SimpleGraph.IsBipartite.exists_symm_weight_inertia_eq_indepNum`.
-/

@[expose] public section

open scoped Finset Matrix Graph

namespace SimpleGraph

open PaperLib.SimpleGraph (lovaszTheta)

/-! ### Common spectraplex helpers -/

private lemma continuous_entrySum {V : Type*} [Fintype V] :
    Continuous (fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) :=
  continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦
    continuous_id.matrix_elem u v

private lemma exists_mem_eq_sSup_entrySum {V : Type*} [Fintype V] {S : Set (Matrix V V ℝ)}
    (hK : IsCompact S) (hne : S.Nonempty) :
    ∃ B ∈ S, (∑ u : V, ∑ v : V, B u v) =
      sSup ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' S) := by
  obtain ⟨B, hB, hmax⟩ := hK.exists_isMaxOn hne continuous_entrySum.continuousOn
  exact ⟨B, hB, le_antisymm
    (le_csSup (hK.bddAbove_image continuous_entrySum.continuousOn) ⟨B, hB, rfl⟩)
    (csSup_le (hne.image _) (by rintro _ ⟨B', hB', rfl⟩; exact hmax hB'))⟩

private lemma sSup_entrySum_le_iff {V : Type*} [Fintype V] {S : Set (Matrix V V ℝ)}
    (hBdd : BddAbove ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' S))
    (hne : S.Nonempty) {c : ℝ} :
    sSup ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' S) ≤ c ↔
      ∀ B ∈ S, (∑ u : V, ∑ v : V, B u v) ≤ c :=
  ⟨fun h _ hB ↦ (le_csSup hBdd ⟨_, hB, rfl⟩).trans h,
    fun h ↦ csSup_le (hne.image _) (by rintro _ ⟨B, hB, rfl⟩; exact h B hB)⟩

private lemma sSup_entrySum_congr_of_submatrix {V W : Type*} [Fintype V] [Fintype W]
    {S : Set (Matrix V V ℝ)} {T : Set (Matrix W W ℝ)} (e : V ≃ W)
    (hST : ∀ B ∈ S, B.submatrix e.symm e.symm ∈ T)
    (hTS : ∀ B ∈ T, B.submatrix e e ∈ S) :
    sSup ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' S) =
      sSup ((fun B : Matrix W W ℝ ↦ ∑ u : W, ∑ v : W, B u v) '' T) := by
  congr 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨B.submatrix e.symm e.symm, hST B hB,
      (Finset.sum_congr rfl fun u _ ↦ Equiv.sum_comp e.symm fun v ↦ B (e.symm u) v).trans
        (Equiv.sum_comp e.symm fun u ↦ ∑ v, B u v)⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨B.submatrix e e, hTS B hB,
      (Finset.sum_congr rfl fun u _ ↦ Equiv.sum_comp e fun v ↦ B (e u) v).trans
        (Equiv.sum_comp e fun u ↦ ∑ v, B u v)⟩

private lemma sSup_entrySum_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    {S : Set (Matrix V V ℝ)} (htr : ∀ B ∈ S, B.trace = 1) :
    sSup ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' S) = 0 := by
  have hS : S = ∅ := Set.eq_empty_of_forall_notMem fun B hB ↦ by
    have := htr B hB; simp [Matrix.trace] at this
  simp [hS]

/-! ### Schrijver's $\vartheta'(G)$ -/

section SchrijverThetaDefs

variable {V : Type*} [Fintype V]

/-- The feasible spectraplex of Schrijver's $\vartheta'(G)$: entrywise-nonnegative matrices in
`G.lovaszThetaSet`. -/
def schrijverThetaSet (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {B ∈ G.lovaszThetaSet | ∀ u v, 0 ≤ B u v}

/-- Definitional unfolding of `SimpleGraph.schrijverThetaSet`. -/
theorem schrijverThetaSet_def (G : SimpleGraph V) :
    G.schrijverThetaSet = {B ∈ G.lovaszThetaSet | ∀ u v, 0 ≤ B u v} := rfl

/-- Membership characterization of `SimpleGraph.schrijverThetaSet`. -/
@[simp, grind =]
theorem mem_schrijverThetaSet_iff {G : SimpleGraph V} {B : Matrix V V ℝ} :
    B ∈ G.schrijverThetaSet ↔
      B.PosSemidef ∧ B.trace = 1 ∧ (∀ u v, G.Adj u v → B u v = 0) ∧ ∀ u v, 0 ≤ B u v := by
  simp [schrijverThetaSet_def, mem_lovaszThetaSet_iff, and_assoc]

/-- Schrijver's feasible spectraplex is contained in Lovász's feasible spectraplex. -/
theorem schrijverThetaSet_subset_lovaszThetaSet (G : SimpleGraph V) :
    G.schrijverThetaSet ⊆ G.lovaszThetaSet := fun _ hB ↦ hB.1

/-- Adding edges shrinks `schrijverThetaSet`. -/
@[gcongr]
theorem schrijverThetaSet_anti {G H : SimpleGraph V} (h : G ≤ H) :
    H.schrijverThetaSet ⊆ G.schrijverThetaSet := fun _ hB ↦ ⟨lovaszThetaSet_anti h hB.1, hB.2⟩

/-- **Schrijver's $\vartheta'$-number** of `G`, the supremum of `∑ u, ∑ v, B u v` over
`B ∈ G.schrijverThetaSet`. -/
noncomputable def schrijverTheta (G : SimpleGraph V) : ℝ :=
  sSup ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.schrijverThetaSet)

/-- Definitional unfolding of `SimpleGraph.schrijverTheta`. -/
theorem schrijverTheta_def (G : SimpleGraph V) :
    G.schrijverTheta =
      sSup ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.schrijverThetaSet) := rfl

/-- `G.schrijverThetaSet` is closed in `Matrix V V ℝ`. -/
theorem isClosed_schrijverThetaSet (G : SimpleGraph V) : IsClosed G.schrijverThetaSet := by
  have hnn : IsClosed {B : Matrix V V ℝ | ∀ u v, 0 ≤ B u v} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
      isClosed_le continuous_const (continuous_id.matrix_elem u v)
  exact G.isClosed_lovaszThetaSet.inter hnn

/-- `G.schrijverThetaSet` is compact in `Matrix V V ℝ`. -/
theorem isCompact_schrijverThetaSet (G : SimpleGraph V) : IsCompact G.schrijverThetaSet :=
  G.isCompact_lovaszThetaSet.of_isClosed_subset G.isClosed_schrijverThetaSet
    G.schrijverThetaSet_subset_lovaszThetaSet

/-- The objective image of `G.schrijverThetaSet` is bounded above. -/
theorem bddAbove_image_schrijverThetaSet (G : SimpleGraph V) :
    BddAbove ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.schrijverThetaSet) :=
  G.isCompact_schrijverThetaSet.bddAbove_image continuous_entrySum.continuousOn

/-- Every `B ∈ G.schrijverThetaSet` has entry sum at most `G.schrijverTheta`. -/
theorem sum_le_schrijverTheta {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hB : B ∈ G.schrijverThetaSet) : (∑ u : V, ∑ v : V, B u v) ≤ G.schrijverTheta :=
  le_csSup G.bddAbove_image_schrijverThetaSet ⟨B, hB, rfl⟩

/-- **Graph-isomorphism invariance** of Schrijver's $\vartheta'$. -/
theorem schrijverTheta_congr {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.schrijverTheta = H.schrijverTheta :=
  sSup_entrySum_congr_of_submatrix e.toEquiv
    (fun B hB ↦ by
      rcases mem_schrijverThetaSet_iff.mp hB with ⟨hpsd, htr, hadj, hnn⟩
      exact mem_schrijverThetaSet_iff.mpr ⟨hpsd.submatrix e.symm.toEquiv,
        (Equiv.sum_comp e.symm.toEquiv fun u ↦ B.diag u).trans htr,
        fun u v huv ↦ hadj _ _ (e.symm.map_rel_iff.mpr huv), fun _ _ ↦ hnn _ _⟩)
    (fun B hB ↦ by
      rcases mem_schrijverThetaSet_iff.mp hB with ⟨hpsd, htr, hadj, hnn⟩
      exact mem_schrijverThetaSet_iff.mpr ⟨hpsd.submatrix e.toEquiv,
        (Equiv.sum_comp e.toEquiv fun u ↦ B.diag u).trans htr,
        fun u v huv ↦ hadj _ _ (e.map_rel_iff.mpr huv), fun _ _ ↦ hnn _ _⟩)

end SchrijverThetaDefs

section SchrijverThetaAttainment

variable {V : Type*} [Fintype V] [Nonempty V]

/-- On a nonempty finite vertex set, `|V|⁻¹ • 1 ∈ G.schrijverThetaSet`. -/
theorem card_inv_smul_one_mem_schrijverThetaSet [DecidableEq V] (G : SimpleGraph V) :
    (Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ) ∈ G.schrijverThetaSet :=
  ⟨G.card_inv_smul_one_mem_lovaszThetaSet, fun u v ↦ by by_cases huv : u = v <;> simp [huv]⟩

/-- On a nonempty finite vertex set, `G.schrijverThetaSet` is nonempty. -/
theorem schrijverThetaSet_nonempty (G : SimpleGraph V) : G.schrijverThetaSet.Nonempty := by
  classical exact ⟨_, G.card_inv_smul_one_mem_schrijverThetaSet⟩

/-- **Attainment of Schrijver's $\vartheta'$**: some `B ∈ G.schrijverThetaSet` achieves
`∑ u, ∑ v, B u v = G.schrijverTheta`. -/
theorem exists_mem_schrijverThetaSet_eq_schrijverTheta (G : SimpleGraph V) :
    ∃ B ∈ G.schrijverThetaSet, (∑ u : V, ∑ v : V, B u v) = G.schrijverTheta :=
  exists_mem_eq_sSup_entrySum G.isCompact_schrijverThetaSet G.schrijverThetaSet_nonempty

/-- Upper bound criterion for `G.schrijverTheta`. -/
theorem schrijverTheta_le_iff {G : SimpleGraph V} {c : ℝ} :
    G.schrijverTheta ≤ c ↔ ∀ B ∈ G.schrijverThetaSet, (∑ u : V, ∑ v : V, B u v) ≤ c :=
  sSup_entrySum_le_iff G.bddAbove_image_schrijverThetaSet G.schrijverThetaSet_nonempty

/-- On any nonempty finite simple graph, `1 ≤ G.schrijverTheta`. -/
theorem one_le_schrijverTheta (G : SimpleGraph V) : 1 ≤ G.schrijverTheta := by
  classical
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ u : V, ∑ v : V, ((Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ)) u v) = 1 := by
    simp [Matrix.one_apply, hcard]
  exact hsum ▸ sum_le_schrijverTheta G.card_inv_smul_one_mem_schrijverThetaSet

/-- **Schrijver lower bound**: `(G.indepNum : ℝ) ≤ G.schrijverTheta`. -/
theorem indepNum_le_schrijverTheta (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ G.schrijverTheta := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hs_card : (s.card : ℝ) = (G.indepNum : ℝ) := by exact_mod_cast hs.card_eq
  have hm_ne : (s.card : ℝ) ≠ 0 := by
    rw [hs_card]; exact_mod_cast (G.cliqueNum_compl ▸ Gᶜ.cliqueNum_ne_zero_of_finite)
  let x : V → ℝ := fun u ↦ if u ∈ s then 1 else 0
  let B : Matrix V V ℝ := (s.card : ℝ)⁻¹ • Matrix.of (fun u v ↦ star (x u) * x v)
  have hB_mem : B ∈ G.schrijverThetaSet := mem_schrijverThetaSet_iff.mpr
    ⟨(TauCeti.posSemidef_rankOne x).smul (inv_nonneg.mpr (Nat.cast_nonneg _)), by
      simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply,
        star_trivial, smul_eq_mul, ← Finset.mul_sum]
      rw [show (∑ u : V, x u * x u) = (s.card : ℝ) by simp [x], inv_mul_cancel₀ hm_ne],
    fun u v huv ↦ by
      simp only [B, Matrix.smul_apply, Matrix.of_apply, star_trivial, smul_eq_mul, x]
      by_cases hu : u ∈ s
      · simp [hu, show v ∉ s from fun hv ↦ hs.isIndepSet hu hv (G.ne_of_adj huv) huv]
      · simp [hu],
    fun u v ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (by by_cases hu : u ∈ s <;> simp [x, hu])
        (by by_cases hv : v ∈ s <;> simp [x, hv]))⟩
  have hB_sum : (∑ u : V, ∑ v : V, B u v) = (G.indepNum : ℝ) := by
    simp only [B, Matrix.smul_apply, Matrix.of_apply, star_trivial, smul_eq_mul, ← Finset.mul_sum]
    rw [show (∑ u : V, x u * ∑ v : V, x v) = (s.card : ℝ) * (s.card : ℝ) by
      rw [← Finset.sum_mul]; simp [x], inv_mul_cancel_left₀ hm_ne, hs_card]
  exact hB_sum ▸ sum_le_schrijverTheta hB_mem

/-- **Schrijver–Lovász inequality**: `G.schrijverTheta ≤ lovaszTheta G`. -/
theorem schrijverTheta_le_lovaszTheta (G : SimpleGraph V) : G.schrijverTheta ≤ lovaszTheta G :=
  csSup_le_csSup G.bddAbove_image_lovaszThetaSet (G.schrijverThetaSet_nonempty.image _)
    (Set.image_mono G.schrijverThetaSet_subset_lovaszThetaSet)

/-- **Subgraph antitonicity** of Schrijver's $\vartheta'$. -/
@[gcongr]
theorem schrijverTheta_anti {G H : SimpleGraph V} (h : G ≤ H) :
    H.schrijverTheta ≤ G.schrijverTheta :=
  csSup_le_csSup G.bddAbove_image_schrijverThetaSet (H.schrijverThetaSet_nonempty.image _)
    (Set.image_mono (schrijverThetaSet_anti h))

/-- On any nonempty finite vertex set `V`, `(⊤ : SimpleGraph V).schrijverTheta = 1`. -/
@[simp]
theorem schrijverTheta_top : (⊤ : SimpleGraph V).schrijverTheta = 1 :=
  le_antisymm ((⊤ : SimpleGraph V).schrijverTheta_le_lovaszTheta.trans_eq lovaszTheta_top)
    (one_le_schrijverTheta ⊤)

/-- On any nonempty finite vertex set `V`, `(⊥ : SimpleGraph V).schrijverTheta = Fintype.card V`. -/
@[simp]
theorem schrijverTheta_bot : (⊥ : SimpleGraph V).schrijverTheta = Fintype.card V := by
  refine le_antisymm ((⊥ : SimpleGraph V).schrijverTheta_le_lovaszTheta.trans_eq lovaszTheta_bot) ?_
  have hind : (⊥ : SimpleGraph V).indepNum = Fintype.card V := by
    rw [← cliqueNum_compl, compl_bot, cliqueNum_top, Nat.card_eq_fintype_card]
  simpa [hind] using (⊥ : SimpleGraph V).indepNum_le_schrijverTheta

end SchrijverThetaAttainment

/-- For every finite simple graph `G` (including on an empty vertex type),
`0 ≤ G.schrijverTheta`. -/
theorem schrijverTheta_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.schrijverTheta := by
  by_cases hV : Nonempty V
  · exact zero_le_one.trans (one_le_schrijverTheta G)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [schrijverTheta_def,
      sSup_entrySum_eq_zero_of_isEmpty (S := G.schrijverThetaSet) fun _ hB ↦ hB.1.2.1]

/-! ### Szegedy's $\vartheta^+(G)$ -/

section SzegedyThetaDefs

variable {V : Type*} [Fintype V]

/-- The feasible spectraplex of Szegedy's $\vartheta^+(G)$: real positive-semidefinite matrices of
trace `1` that are nonpositive on all edges of `G`. -/
def szegedyThetaSet (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {B : Matrix V V ℝ | B.PosSemidef ∧ B.trace = 1 ∧ ∀ u v, G.Adj u v → B u v ≤ 0}

/-- Definitional unfolding of `SimpleGraph.szegedyThetaSet`. -/
theorem szegedyThetaSet_def (G : SimpleGraph V) :
    G.szegedyThetaSet =
      {B : Matrix V V ℝ | B.PosSemidef ∧ B.trace = 1 ∧ ∀ u v, G.Adj u v → B u v ≤ 0} := rfl

/-- Membership characterization of `SimpleGraph.szegedyThetaSet`. -/
@[simp, grind =]
theorem mem_szegedyThetaSet_iff {G : SimpleGraph V} {B : Matrix V V ℝ} :
    B ∈ G.szegedyThetaSet ↔ B.PosSemidef ∧ B.trace = 1 ∧ ∀ u v, G.Adj u v → B u v ≤ 0 := Iff.rfl

/-- Lovász's feasible spectraplex is contained in Szegedy's feasible spectraplex. -/
theorem lovaszThetaSet_subset_szegedyThetaSet (G : SimpleGraph V) :
    G.lovaszThetaSet ⊆ G.szegedyThetaSet :=
  fun _ ⟨hpsd, htr, hadj⟩ ↦ ⟨hpsd, htr, fun u v huv ↦ (hadj u v huv).le⟩

/-- Adding edges shrinks `szegedyThetaSet`. -/
@[gcongr]
theorem szegedyThetaSet_anti {G H : SimpleGraph V} (h : G ≤ H) :
    H.szegedyThetaSet ⊆ G.szegedyThetaSet :=
  fun _ ⟨hpsd, htr, hadj⟩ ↦ ⟨hpsd, htr, fun u v huv ↦ hadj u v (h huv)⟩

/-- **Szegedy's $\vartheta^+$-number** of `G`, the supremum of `∑ u, ∑ v, B u v` over
`B ∈ G.szegedyThetaSet`. -/
noncomputable def szegedyTheta (G : SimpleGraph V) : ℝ :=
  sSup ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.szegedyThetaSet)

/-- Definitional unfolding of `SimpleGraph.szegedyTheta`. -/
theorem szegedyTheta_def (G : SimpleGraph V) :
    G.szegedyTheta =
      sSup ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.szegedyThetaSet) := rfl

/-- `G.szegedyThetaSet` is closed in `Matrix V V ℝ`. -/
theorem isClosed_szegedyThetaSet (G : SimpleGraph V) : IsClosed G.szegedyThetaSet := by
  have hadj : IsClosed {B : Matrix V V ℝ | ∀ u v, G.Adj u v → B u v ≤ 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_id.matrix_elem u v) continuous_const
  exact isClosed_setOfPred_posSemidef.inter
    ((isClosed_eq continuous_id.matrix_trace continuous_const).inter hadj)

/-- Every entry of `B ∈ G.szegedyThetaSet` lies in `[-1, 1]`. -/
theorem abs_apply_le_one_of_mem_szegedyThetaSet {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hB : B ∈ G.szegedyThetaSet) (u v : V) : |B u v| ≤ 1 := by
  rcases hB with ⟨hpsd, htr, _⟩
  have hnorm_diag : ∀ i : V, ‖B i i‖ ≤ 1 := fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hpsd.diag_nonneg]
    simpa [Matrix.trace] using
      (Finset.single_le_sum (fun j _ ↦ hpsd.diag_nonneg (i := j)) (Finset.mem_univ i)).trans_eq htr
  simpa [Real.norm_eq_abs] using hpsd.norm_le_of_norm_apply_self_le hnorm_diag u v

/-- `G.szegedyThetaSet` is compact in `Matrix V V ℝ`. -/
theorem isCompact_szegedyThetaSet (G : SimpleGraph V) : IsCompact G.szegedyThetaSet :=
  (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset
    G.isClosed_szegedyThetaSet fun _ hB ↦
      Set.mem_matrix.mpr fun u v ↦ abs_le.mp (abs_apply_le_one_of_mem_szegedyThetaSet hB u v)

/-- The objective image of `G.szegedyThetaSet` is bounded above. -/
theorem bddAbove_image_szegedyThetaSet (G : SimpleGraph V) :
    BddAbove ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.szegedyThetaSet) :=
  G.isCompact_szegedyThetaSet.bddAbove_image continuous_entrySum.continuousOn

/-- Every `B ∈ G.szegedyThetaSet` has entry sum at most `G.szegedyTheta`. -/
theorem sum_le_szegedyTheta {G : SimpleGraph V} {B : Matrix V V ℝ} (hB : B ∈ G.szegedyThetaSet) :
    (∑ u : V, ∑ v : V, B u v) ≤ G.szegedyTheta :=
  le_csSup G.bddAbove_image_szegedyThetaSet ⟨B, hB, rfl⟩

/-- **Graph-isomorphism invariance** of Szegedy's $\vartheta^+$. -/
theorem szegedyTheta_congr {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.szegedyTheta = H.szegedyTheta :=
  sSup_entrySum_congr_of_submatrix e.toEquiv
    (fun B ⟨hpsd, htr, hadj⟩ ↦ ⟨hpsd.submatrix e.symm.toEquiv,
      (Equiv.sum_comp e.symm.toEquiv fun u ↦ B.diag u).trans htr,
      fun _ _ huv ↦ hadj _ _ (e.symm.map_rel_iff.mpr huv)⟩)
    (fun B ⟨hpsd, htr, hadj⟩ ↦ ⟨hpsd.submatrix e.toEquiv,
      (Equiv.sum_comp e.toEquiv fun u ↦ B.diag u).trans htr,
      fun _ _ huv ↦ hadj _ _ (e.map_rel_iff.mpr huv)⟩)

end SzegedyThetaDefs

section SzegedyThetaAttainment

variable {V : Type*} [Fintype V] [Nonempty V]

/-- On a nonempty finite vertex set, `G.szegedyThetaSet` is nonempty. -/
theorem szegedyThetaSet_nonempty (G : SimpleGraph V) : G.szegedyThetaSet.Nonempty :=
  G.lovaszThetaSet_nonempty.mono G.lovaszThetaSet_subset_szegedyThetaSet

/-- **Attainment of Szegedy's $\vartheta^+$**: some `B ∈ G.szegedyThetaSet` achieves
`∑ u, ∑ v, B u v = G.szegedyTheta`. -/
theorem exists_mem_szegedyThetaSet_eq_szegedyTheta (G : SimpleGraph V) :
    ∃ B ∈ G.szegedyThetaSet, (∑ u : V, ∑ v : V, B u v) = G.szegedyTheta :=
  exists_mem_eq_sSup_entrySum G.isCompact_szegedyThetaSet G.szegedyThetaSet_nonempty

/-- Upper bound criterion for `G.szegedyTheta`. -/
theorem szegedyTheta_le_iff {G : SimpleGraph V} {c : ℝ} :
    G.szegedyTheta ≤ c ↔ ∀ B ∈ G.szegedyThetaSet, (∑ u : V, ∑ v : V, B u v) ≤ c :=
  sSup_entrySum_le_iff G.bddAbove_image_szegedyThetaSet G.szegedyThetaSet_nonempty

/-- **Lovász–Szegedy inequality**: `lovaszTheta G ≤ G.szegedyTheta`. -/
theorem lovaszTheta_le_szegedyTheta (G : SimpleGraph V) : lovaszTheta G ≤ G.szegedyTheta :=
  csSup_le_csSup G.bddAbove_image_szegedyThetaSet (G.lovaszThetaSet_nonempty.image _)
    (Set.image_mono G.lovaszThetaSet_subset_szegedyThetaSet)

/-- **Subgraph antitonicity** of Szegedy's $\vartheta^+$. -/
@[gcongr]
theorem szegedyTheta_anti {G H : SimpleGraph V} (h : G ≤ H) :
    H.szegedyTheta ≤ G.szegedyTheta :=
  csSup_le_csSup G.bddAbove_image_szegedyThetaSet (H.szegedyThetaSet_nonempty.image _)
    (Set.image_mono (szegedyThetaSet_anti h))

omit [Nonempty V] in
private lemma dotProduct_mulVec_sum_le {B : Matrix V V ℝ} (hpsd : B.PosSemidef)
    {r : ℕ} (f : Fin r → V → ℝ) :
    dotProduct (∑ c : Fin r, f c) (B *ᵥ (∑ c : Fin r, f c)) ≤
      (r : ℝ) * ∑ c : Fin r, dotProduct (f c) (B *ᵥ f c) := by
  have hnn : 0 ≤ ∑ c₁ : Fin r, ∑ c₂ : Fin r, dotProduct (f c₁ - f c₂) (B *ᵥ (f c₁ - f c₂)) :=
    Finset.sum_nonneg fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦ by
      simpa using hpsd.dotProduct_mulVec_nonneg (f c₁ - f c₂)
  have hexp : ∀ c₁ c₂ : Fin r, dotProduct (f c₁ - f c₂) (B *ᵥ (f c₁ - f c₂)) =
      dotProduct (f c₁) (B *ᵥ f c₁) - dotProduct (f c₁) (B *ᵥ f c₂) -
      dotProduct (f c₂) (B *ᵥ f c₁) + dotProduct (f c₂) (B *ᵥ f c₂) := fun _ _ ↦ by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring
  have hbilin : dotProduct (∑ c₁ : Fin r, f c₁) (B *ᵥ (∑ c₂ : Fin r, f c₂)) =
      ∑ c₁ : Fin r, ∑ c₂ : Fin r, dotProduct (f c₁) (B *ᵥ f c₂) := by
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mulVec_sum, dotProduct_sum]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hnn
  have hcomm : (∑ c₁ : Fin r, ∑ c₂ : Fin r, dotProduct (f c₂) (B *ᵥ f c₁)) =
      ∑ c₁ : Fin r, ∑ c₂ : Fin r, dotProduct (f c₁) (B *ᵥ f c₂) := Finset.sum_comm
  rw [hcomm, ← hbilin] at hnn; linarith

/-- **Szegedy coloring upper bound**: if `Gᶜ` is `r`-colorable, then `G.szegedyTheta ≤ r`. -/
theorem szegedyTheta_le_of_compl_colorable {G : SimpleGraph V} {r : ℕ} (hc : Gᶜ.Colorable r) :
    G.szegedyTheta ≤ r := by
  classical
  obtain ⟨C⟩ := hc
  rw [szegedyTheta_le_iff]
  rintro B ⟨hpsd, htr, hadj⟩
  let f : Fin r → V → ℝ := fun c u ↦ if C u = c then 1 else 0
  have hsum_quad_le : (∑ c : Fin r, dotProduct (f c) (B *ᵥ f c)) ≤ 1 := by
    calc ∑ c : Fin r, dotProduct (f c) (B *ᵥ f c)
      _ ≤ ∑ c : Fin r, ∑ u : V, if C u = c then B.diag u else 0 := Finset.sum_le_sum fun c _ ↦ by
        simp only [dotProduct, Matrix.mulVec, f, Matrix.diag_apply]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        by_cases huc : C u = c
        · simp only [huc, ↓reduceIte, one_mul]
          calc ∑ w : V, B u w * (if C w = c then (1 : ℝ) else 0)
            _ ≤ ∑ w : V, if w = u then B u u else 0 := Finset.sum_le_sum fun w _ ↦ by
              by_cases hwu : w = u
              · subst hwu; simp [huc]
              · simp only [hwu, ↓reduceIte]
                by_cases hwc : C w = c
                · have hnc : ¬ Gᶜ.Adj u w := fun hca ↦ C.valid hca (huc.trans hwc.symm)
                  rw [compl_adj, not_and, not_not] at hnc
                  simpa [hwc] using hadj u w (hnc (Ne.symm hwu))
                · simp [hwc]
            _ = B u u := by simp
        · simp [huc]
      _ = ∑ u : V, ∑ c : Fin r, if C u = c then B.diag u else 0 := Finset.sum_comm
      _ = 1 := by simpa [Matrix.trace] using htr
  have hcs := dotProduct_mulVec_sum_le hpsd f
  rw [show (∑ c : Fin r, f c) = 1 by ext u; simp [f],
    show dotProduct (1 : V → ℝ) (B *ᵥ 1) = ∑ u : V, ∑ w : V, B u w by
      simp [dotProduct, Matrix.mulVec]] at hcs
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  nlinarith

/-- **Szegedy chromatic upper bound**: `G.szegedyTheta ≤ (Gᶜ.chromaticNumber.toNat : ℝ)`. -/
theorem szegedyTheta_le_chromaticNumber_compl (G : SimpleGraph V) :
    G.szegedyTheta ≤ (Gᶜ.chromaticNumber.toNat : ℝ) :=
  szegedyTheta_le_of_compl_colorable Gᶜ.colorable_chromaticNumber_of_fintype

/-- On any nonempty finite vertex set `V`, `(⊤ : SimpleGraph V).szegedyTheta = 1`. -/
@[simp]
theorem szegedyTheta_top : (⊤ : SimpleGraph V).szegedyTheta = 1 := by
  refine le_antisymm ?_
    ((lovaszTheta_top (V := V)) ▸ (⊤ : SimpleGraph V).lovaszTheta_le_szegedyTheta)
  have hc : (⊤ : SimpleGraph V)ᶜ.Colorable 1 := by rw [compl_top]; simp
  simpa using szegedyTheta_le_of_compl_colorable hc

/-- On any nonempty finite vertex set `V`, `(⊥ : SimpleGraph V).szegedyTheta = Fintype.card V`. -/
@[simp]
theorem szegedyTheta_bot : (⊥ : SimpleGraph V).szegedyTheta = Fintype.card V :=
  le_antisymm (szegedyTheta_le_of_compl_colorable (⊥ : SimpleGraph V)ᶜ.colorable_of_fintype)
    ((lovaszTheta_bot (V := V)) ▸ (⊥ : SimpleGraph V).lovaszTheta_le_szegedyTheta)

end SzegedyThetaAttainment

/-- For every finite simple graph `G` (including on an empty vertex type),
`0 ≤ G.szegedyTheta`. -/
theorem szegedyTheta_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) : 0 ≤ G.szegedyTheta := by
  by_cases hV : Nonempty V
  · exact (zero_le_one.trans (one_le_lovaszTheta G)).trans G.lovaszTheta_le_szegedyTheta
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [szegedyTheta_def,
      sSup_entrySum_eq_zero_of_isEmpty (S := G.szegedyThetaSet) fun _ hB ↦ hB.2.1]

/-! ### Cleared-denominator Hoffman bound and Laplacian spectral bound -/

section LaplacianBounds

private lemma posSemidef_trace_mul_nonneg {V : Type*} [Fintype V]
    {M B : Matrix V V ℝ} (hM : M.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (M * B).trace := by
  classical
  let U : Matrix V V ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  have hB_eq : B = U * Matrix.diagonal hB.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hB.isHermitian.spectral_theorem
  rw [hB_eq, ← Matrix.mul_assoc M, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hU_psd : (Uᴴ * M * U).PosSemidef := hM.conjTranspose_mul_mul_same U
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hU_psd.diag_nonneg (hB.eigenvalues_nonneg i)

private lemma dotProduct_mulVec_eq_sum_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) =
      ∑ i : V, hA.eigenvalues i *
        (((hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i *
          ((hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i) ∧
    x ⬝ᵥ x =
      ∑ i : V, ((hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i *
        ((hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  let y : V → ℝ := Uᵀ *ᵥ x
  have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hA.spectral_theorem
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  refine ⟨?_, ?_⟩
  · calc x ⬝ᵥ (A *ᵥ x)
      _ = x ⬝ᵥ ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ x) := by conv_lhs => rw [hA_eq]
      _ = y ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      _ = ∑ i : V, hA.eigenvalues i * (y i * y i) := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · calc x ⬝ᵥ x
      _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [hUU, Matrix.one_mulVec]
      _ = ∑ i : V, y i * y i := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl

private lemma dotProduct_mulVec_le_eigenvalues₀_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
  obtain ⟨h1, h2⟩ := dotProduct_mulVec_eq_sum_eigenvalues hA x
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Nat.zero_le _)) (mul_self_nonneg _)

private lemma eigenvalues₀_last_mul_le_dotProduct_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (A *ᵥ x) := by
  obtain ⟨h1, h2⟩ := dotProduct_mulVec_eq_sum_eigenvalues hA x
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
    (hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _))) (mul_self_nonneg _)

private lemma exists_unit_vec_dotProduct_mulVec_eq_eigenvalues₀ {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : Fin (Fintype.card V)) :
    ∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ (A *ᵥ x) = hA.eigenvalues₀ i := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let x : V → ℝ := U *ᵥ Pi.single (e i) 1
  have hU_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hy : (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x = Pi.single (e i) 1 := by
    change Uᵀ *ᵥ (U *ᵥ Pi.single (e i) 1) = Pi.single (e i) 1
    rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
  obtain ⟨h1, h2⟩ := dotProduct_mulVec_eq_sum_eigenvalues hA x
  exact ⟨x, by rw [h2]; simp only [hy]; simp [Pi.single_apply],
    by rw [h1]; simp only [hy]; simp [Pi.single_apply, Matrix.IsHermitian.eigenvalues, e]⟩

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- On any nonempty finite simple graph `G`, the least adjacency eigenvalue is nonpositive. -/
theorem eigenvalues₀_last_adjMatrix_nonpos :
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤ 0 := by
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have htr : (∑ i : V, hA.eigenvalues i) = 0 := by
    simpa [SimpleGraph.trace_adjMatrix] using hA.trace_eq_sum_eigenvalues.symm
  have hmin : ∀ i : V, hA.eigenvalues₀ last ≤ hA.eigenvalues i := fun _ ↦
    hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _))
  by_contra! hpos
  have := Finset.sum_pos (fun i _ ↦ hpos.trans_le (hmin i)) Finset.univ_nonempty
  linarith

/-- On any nonempty finite simple graph `G`, the largest Laplacian eigenvalue is nonnegative. -/
theorem lapEigenvalues₀_zero_nonneg :
    0 ≤ (G.posSemidef_lapMatrix (R := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  simpa [Matrix.IsHermitian.eigenvalues, e] using
    (G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg (e ⟨0, Fintype.card_pos⟩)

/-- On any nonempty finite simple graph `G`, the largest Laplacian eigenvalue is strictly positive
if and only if `G ≠ ⊥`. -/
theorem lapEigenvalues₀_zero_pos_iff_ne_bot :
    0 < (G.posSemidef_lapMatrix (R := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ↔
      G ≠ ⊥ := by
  let hpsd := G.posSemidef_lapMatrix (R := ℝ)
  let hL := hpsd.isHermitian
  constructor
  · intro hpos hbot
    have hL0 : G.lapMatrix ℝ = 0 := by
      ext u v
      have hnot : ¬ G.Adj u v := by rw [hbot]; exact id
      by_cases huv : u = v
      · subst huv
        have hdeg0 : G.degree u = 0 := by rw [degree_eq_zero]; intro w hw; rw [hbot] at hw; exact hw
        simp [lapMatrix, degMatrix, hdeg0, adjMatrix_apply]
      · simp [lapMatrix, degMatrix, huv, adjMatrix_apply, hnot]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have h0 := congr_fun (hL.eigenvalues_eq_zero_iff.mpr hL0) (e ⟨0, Fintype.card_pos⟩)
    simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply, Pi.zero_apply] at h0
    linarith
  · intro hne
    refine lt_of_le_of_ne G.lapEigenvalues₀_zero_nonneg fun hzero ↦ hne ?_
    have hL0 : G.lapMatrix ℝ = 0 := hL.eigenvalues_eq_zero_iff.mp <| by
      ext i; simp only [Pi.zero_apply]
      have hle : hL.eigenvalues i ≤ hL.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
        hL.eigenvalues₀_antitone (Nat.zero_le _)
      linarith [hpsd.eigenvalues_nonneg i]
    ext u v; simp only [bot_adj, iff_false]; intro huv
    have hentry := congr_fun (congr_fun hL0 u) v
    simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, G.ne_of_adj huv,
      ↓reduceIte, adjMatrix_apply, huv, zero_sub, Matrix.zero_apply] at hentry
    linarith

private lemma posSemidef_laplacian_theta_matrix :
    let hL := (G.posSemidef_lapMatrix (R := ℝ)).isHermitian
    let μ₁ := hL.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    (μ₁ • (1 : Matrix V V ℝ) -
      (μ₁ / (Fintype.card V : ℝ)) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) -
      G.lapMatrix ℝ).PosSemidef := by
  intro hL μ₁
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let n : ℝ := Fintype.card V
  have hn_ne : n ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hM_herm : (μ₁ • (1 : Matrix V V ℝ) - (μ₁ / n) • J - G.lapMatrix ℝ).IsHermitian :=
    ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
      ((Matrix.IsSymm.ext fun _ _ ↦ rfl).isHermitian.smul (IsSelfAdjoint.all _))).sub hL
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
  let s : ℝ := ∑ u : V, x u
  let c : ℝ := s / n
  let y : V → ℝ := fun u ↦ x u - c
  have hy_sum : (∑ u : V, y u) = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c, s, n]; field_simp [hn_ne]; ring
  have hLc : G.lapMatrix ℝ *ᵥ Function.const V c = 0 := by
    rw [show Function.const V c = c • (1 : V → ℝ) by ext v; simp, Matrix.mulVec_smul,
      G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]
  have hLy_sum : Function.const V c ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = 0 := by
    have hsymm := hL.star_dotProduct_mulVec_comm (Function.const V c) y
    simp only [star_trivial] at hsymm; rw [hsymm, hLc, dotProduct_zero]
  have hJ_quad : x ⬝ᵥ (J *ᵥ x) = s * s := by
    simp [J, dotProduct, Matrix.mulVec, ← Finset.sum_mul, s]
  have h1_quad : x ⬝ᵥ ((1 : Matrix V V ℝ) *ᵥ x) = y ⬝ᵥ y + c * c * n := by
    simp only [Matrix.one_mulVec]
    rw [show x ⬝ᵥ x = ∑ u : V, (y u * y u + 2 * c * y u + c * c) from
      Finset.sum_congr rfl fun u _ ↦ by simp only [y]; ring,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hy_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [dotProduct, n]; ring
  have hL_quad : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
    rw [show x = y + Function.const V c from funext fun u ↦ by simp [y],
      Matrix.mulVec_add, hLc, add_zero, add_dotProduct, hLy_sum, add_zero]
  have hM_quad : star x ⬝ᵥ ((μ₁ • (1 : Matrix V V ℝ) - (μ₁ / n) • J - G.lapMatrix ℝ) *ᵥ x) =
      μ₁ * (y ⬝ᵥ y) - y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, h1_quad, hJ_quad, hL_quad]
    rw [show s * s = (c * n) * (c * n) by rw [div_mul_cancel₀ s hn_ne]]
    field_simp [hn_ne]; ring
  rw [hM_quad]; linarith [dotProduct_mulVec_le_eigenvalues₀_zero hL y]

/-- **Cleared-denominator Laplacian bound for Szegedy's $\vartheta^+$**
(van Dam–Haemers / Bachoc–Gundert–Passuello): `μ₁ * G.szegedyTheta ≤ |V| * (μ₁ - G.minDegree)`. -/
theorem lapEigenvalues₀_zero_mul_szegedyTheta_le :
    let hL := (G.posSemidef_lapMatrix (R := ℝ)).isHermitian
    let μ₁ := hL.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    μ₁ * G.szegedyTheta ≤ (Fintype.card V : ℝ) * (μ₁ - (G.minDegree : ℝ)) := by
  intro hL μ₁
  obtain ⟨B, ⟨hpsd, htr, hadj⟩, hB_sum⟩ := G.exists_mem_szegedyThetaSet_eq_szegedyTheta
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have htr_nn : 0 ≤ ((μ₁ • (1 : Matrix V V ℝ) - (μ₁ / n) • J - G.lapMatrix ℝ) * B).trace :=
    posSemidef_trace_mul_nonneg G.posSemidef_laplacian_theta_matrix hpsd
  have hJB_tr : (J * B).trace = ∑ u : V, ∑ v : V, B u v := by
    simp only [J, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, one_mul]
    exact Finset.sum_comm
  have hDB_ge : (G.minDegree : ℝ) ≤ (G.degMatrix ℝ * B).trace := by
    rw [show (G.degMatrix ℝ * B).trace = ∑ u : V, (G.degree u : ℝ) * B u u by
      simp [Matrix.trace, Matrix.diag_apply, degMatrix, Matrix.diagonal_mul]]
    calc (G.minDegree : ℝ)
      _ = ∑ u : V, (G.minDegree : ℝ) * B u u := by
        rw [← Finset.mul_sum, show (∑ u : V, B u u) = 1 from htr, mul_one]
      _ ≤ ∑ u : V, (G.degree u : ℝ) * B u u := Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.minDegree_le_degree u)) hpsd.diag_nonneg
  have hAB_le : (G.adjMatrix ℝ * B).trace ≤ 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, SimpleGraph.adjMatrix_mul_apply]
    exact Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun v hv ↦
      hadj v u (((G.mem_neighborFinset u v).mp hv).symm)
  have hLB_ge : (G.minDegree : ℝ) ≤ (G.lapMatrix ℝ * B).trace := by
    have : (G.lapMatrix ℝ * B).trace = (G.degMatrix ℝ * B).trace - (G.adjMatrix ℝ * B).trace := by
      simp [lapMatrix, Matrix.sub_mul, Matrix.trace_sub]
    linarith
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, htr, hJB_tr, mul_one] at htr_nn
  have hmul : 0 ≤ (μ₁ - μ₁ / n * G.szegedyTheta - (G.minDegree : ℝ)) * n :=
    mul_nonneg (by rw [← hB_sum]; linarith) hn_pos.le
  have hcalc : (μ₁ - μ₁ / n * G.szegedyTheta - (G.minDegree : ℝ)) * n =
      n * (μ₁ - (G.minDegree : ℝ)) - μ₁ * G.szegedyTheta := by field_simp [hn_pos.ne']; ring
  linarith

/-- **Cleared-denominator Laplacian bound for Lovász's $\vartheta$**:
`μ₁ * lovaszTheta G ≤ |V| * (μ₁ - G.minDegree)`. -/
theorem lapEigenvalues₀_zero_mul_lovaszTheta_le :
    let hL := (G.posSemidef_lapMatrix (R := ℝ)).isHermitian
    let μ₁ := hL.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    μ₁ * lovaszTheta G ≤ (Fintype.card V : ℝ) * (μ₁ - (G.minDegree : ℝ)) :=
  (mul_le_mul_of_nonneg_left G.lovaszTheta_le_szegedyTheta
    G.lapEigenvalues₀_zero_nonneg).trans G.lapEigenvalues₀_zero_mul_szegedyTheta_le

/-- **Laplacian upper bound for Szegedy's $\vartheta^+$** on `G ≠ ⊥`. -/
theorem szegedyTheta_le_laplacian_bound (hne : G ≠ ⊥) :
    let hL := (G.posSemidef_lapMatrix (R := ℝ)).isHermitian
    let μ₁ := hL.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    G.szegedyTheta ≤ (Fintype.card V : ℝ) * (μ₁ - (G.minDegree : ℝ)) / μ₁ := by
  intro hL μ₁
  rw [le_div_iff₀ (G.lapEigenvalues₀_zero_pos_iff_ne_bot.mpr hne), mul_comm]
  exact G.lapEigenvalues₀_zero_mul_szegedyTheta_le

/-- **Laplacian upper bound for Lovász's $\vartheta$** on `G ≠ ⊥`. -/
theorem lovaszTheta_le_laplacian_bound (hne : G ≠ ⊥) :
    lovaszTheta G ≤
      (Fintype.card V : ℝ) *
        ((G.posSemidef_lapMatrix (R := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
          (G.minDegree : ℝ)) /
        (G.posSemidef_lapMatrix (R := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  G.lovaszTheta_le_szegedyTheta.trans (G.szegedyTheta_le_laplacian_bound hne)

/-- On a nonempty finite `Δ`-regular simple graph `G`, `μ₁(L_G) = Δ - λ_min(A_G)`. -/
theorem lapEigenvalues₀_zero_eq_of_isRegularOfDegree {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) :
    (G.posSemidef_lapMatrix (R := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (Δ : ℝ) -
        (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  let hL := (G.posSemidef_lapMatrix (R := ℝ)).isHermitian
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  have hquad : ∀ x : V → ℝ,
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = (Δ : ℝ) * (x ⬝ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := fun x ↦ by
    have hL_eq : G.lapMatrix ℝ = (Δ : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
      rw [lapMatrix, hreg.degMatrix_eq ℝ]
      ext u v; by_cases huv : u = v <;> simp [huv, Matrix.natCast_apply]
    rw [hL_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx1, hxL⟩ :=
      exists_unit_vec_dotProduct_mulVec_eq_eigenvalues₀ hL ⟨0, Fintype.card_pos⟩
    have hlow := eigenvalues₀_last_mul_le_dotProduct_mulVec hA x
    have hqx := hquad x; rw [hx1, mul_one] at hlow hqx; linarith
  · obtain ⟨y, hy1, hyA⟩ := exists_unit_vec_dotProduct_mulVec_eq_eigenvalues₀ hA
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    have hup := dotProduct_mulVec_le_eigenvalues₀_zero hL y
    have hqy := hquad y; rw [hy1, mul_one] at hup hqy; linarith

/-- On any nonempty finite `Δ`-regular graph `G`, the Laplacian upper bound expression coincides
with Hoffman's ratio bound `-|V| * μ / (Δ - μ)`. -/
theorem laplacian_bound_eq_hoffman_ratio {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) :
    let hL := (G.posSemidef_lapMatrix (R := ℝ)).isHermitian
    let μ₁ := hL.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (Fintype.card V : ℝ) * (μ₁ - (G.minDegree : ℝ)) / μ₁ =
      -(Fintype.card V : ℝ) * μ / ((Δ : ℝ) - μ) := by
  intro hL μ₁ hA μ; dsimp only [μ₁, μ]
  rw [G.lapEigenvalues₀_zero_eq_of_isRegularOfDegree hreg, hreg.minDegree_eq]; ring

/-- **Cleared-denominator Hoffman bound**: for any nonempty finite `Δ`-regular graph `G`
(including `Δ = 0`), `((Δ : ℝ) - μ) * lovaszTheta G ≤ -(Fintype.card V : ℝ) * μ`. -/
theorem mul_lovaszTheta_le_hoffman {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    ((Δ : ℝ) - μ) * lovaszTheta G ≤ -(Fintype.card V : ℝ) * μ := by
  intro hA μ
  have hlap := G.lapEigenvalues₀_zero_mul_lovaszTheta_le
  dsimp only at hlap
  rw [G.lapEigenvalues₀_zero_eq_of_isRegularOfDegree hreg, hreg.minDegree_eq] at hlap
  linarith

/-- **Cleared-denominator Hoffman bound (absolute-value form)**: for any nonempty finite
`Δ`-regular graph `G` (including `Δ = 0`),
`((Δ : ℝ) + |μ|) * lovaszTheta G ≤ (Fintype.card V : ℝ) * |μ|`. -/
theorem add_abs_mul_lovaszTheta_le_hoffman {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    ((Δ : ℝ) + |μ|) * lovaszTheta G ≤ (Fintype.card V : ℝ) * |μ| := by
  intro hA μ
  rw [abs_of_nonpos G.eigenvalues₀_last_adjMatrix_nonpos]
  linarith [G.mul_lovaszTheta_le_hoffman hreg]

end LaplacianBounds

/-! ### Bipartite König-matching weighted inertia equality -/

section BipartiteInertia

private lemma vertexCoverNum_add_indepNum_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum + (G.indepNum : ℕ∞) = (Fintype.card V : ℕ∞) := by
  classical
  obtain ⟨C, hC_card, hC_vc⟩ := G.vertexCoverNum_exists
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hC_fin : C.Finite := Set.toFinite C
  have h1 : Fintype.card V ≤ hC_fin.toFinset.card + G.indepNum := by
    have hind : G.IsIndepSet (hC_fin.toFinsetᶜ : Finset V) := by
      rw [show ((hC_fin.toFinsetᶜ : Finset V) : Set V) = Cᶜ by ext v; simp]
      exact isIndepSet_compl_iff_isVertexCover.mpr hC_vc
    have := hind.card_le_indepNum; have := Finset.card_add_card_compl hC_fin.toFinset; omega
  have h2 : G.vertexCoverNum ≤ ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) := by
    have hvc : G.IsVertexCover ((s : Set V)ᶜ) := isVertexCover_compl.mpr hs.isIndepSet
    have hc : ((s : Set V)ᶜ).encard = ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) := by
      rw [show ((s : Set V)ᶜ) = ((sᶜ : Finset V) : Set V) by ext v; simp,
        Set.encard_coe_eq_coe_finsetCard, Finset.card_compl, hs.card_eq]
    exact hc ▸ hvc.vertexCoverNum_le
  have hle : G.indepNum ≤ Fintype.card V := hs.card_eq ▸ Finset.card_le_univ s
  refine le_antisymm ?_ (by rw [← hC_card, hC_fin.encard_eq_coe_toFinset_card]; exact_mod_cast h1)
  calc G.vertexCoverNum + (G.indepNum : ℕ∞)
    _ ≤ ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) + (G.indepNum : ℕ∞) := add_le_add h2 le_rfl
    _ = (Fintype.card V : ℕ∞) := by norm_cast; exact Nat.sub_add_cancel hle

private lemma card_eigenvalues_nonneg_and_nonpos_of_cube_eq {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (m : ℕ) (htr : W.trace = 0) (hcube : W * W * W = W)
    (htr2 : (W * W).trace = (2 * m : ℝ)) :
    #{i : V | 0 ≤ hW.isHermitian.eigenvalues i} = Fintype.card V - m ∧
      #{i : V | hW.isHermitian.eigenvalues i ≤ 0} = Fintype.card V - m := by
  let hH := hW.isHermitian
  let lam : V → ℝ := hH.eigenvalues
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hW_eq : W = U * Matrix.diagonal lam * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hmul_diag : ∀ a b : V → ℝ, (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ) =
      U * Matrix.diagonal (fun i ↦ a i * b i) * Uᴴ := fun a b ↦ by
    calc (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ)
      _ = U * Matrix.diagonal a * (Uᴴ * U) * Matrix.diagonal b * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal a * Matrix.diagonal b) * Uᴴ := by
        rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ a i * b i) * Uᴴ := by rw [Matrix.diagonal_mul_diagonal]
  have hW2_eq : W * W = U * Matrix.diagonal (fun i ↦ lam i * lam i) * Uᴴ := by rw [hW_eq, hmul_diag]
  have hlam_cases : ∀ i : V, lam i = 0 ∨ lam i = 1 ∨ lam i = -1 := by
    have hdiag_eq : Matrix.diagonal (fun i ↦ lam i * lam i * lam i) = Matrix.diagonal lam := by
      have hW3 : W * W * W = U * Matrix.diagonal (fun i ↦ lam i * lam i * lam i) * Uᴴ := by
        rw [hW2_eq, hW_eq, hmul_diag]
      have hconj := congrArg (fun M ↦ Uᴴ * M * U) (hW3.symm.trans (hcube.trans hW_eq))
      have hcancel : ∀ d : V → ℝ, Uᴴ * (U * Matrix.diagonal d * Uᴴ) * U = Matrix.diagonal d :=
        fun d ↦ by simp only [Matrix.mul_assoc]; rw [hU_mul, Matrix.mul_one, ← Matrix.mul_assoc,
          hU_mul, Matrix.one_mul]
      rw [hcancel, hcancel] at hconj; exact hconj
    intro i
    have hi : lam i * lam i * lam i = lam i := by simpa using congr_fun (congr_fun hdiag_eq i) i
    rcases mul_eq_zero.mp (show lam i * (lam i - 1) * (lam i + 1) = 0 by linarith) with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  have hsum1 : (∑ i : V, lam i) = 0 := by simpa [lam, htr] using hH.trace_eq_sum_eigenvalues.symm
  have hsum2 : (∑ i : V, lam i * lam i) = (2 * m : ℝ) := by
    rw [hW2_eq, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal] at htr2
    exact htr2
  have hsum1_eq : (∑ i : V, lam i) = (#{i : V | lam i = 1} : ℝ) - (#{i : V | lam i = -1} : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ (by rcases hlam_cases i with h | h | h <;> simp [h] <;>
      norm_num : lam i = (if lam i = 1 then (1 : ℝ) else 0) - (if lam i = -1 then (1 : ℝ) else 0)),
      Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hsum2_eq : (∑ i : V, lam i * lam i) =
      (#{i : V | lam i = 1} : ℝ) + (#{i : V | lam i = -1} : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ (by rcases hlam_cases i with h | h | h <;> simp [h] <;>
      norm_num : lam i * lam i =
        (if lam i = 1 then (1 : ℝ) else 0) + (if lam i = -1 then (1 : ℝ) else 0)),
      Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have hnPos : #{i : V | lam i = 1} = m := by
    exact_mod_cast (show (#{i : V | lam i = 1} : ℝ) = m by linarith)
  have hnNeg : #{i : V | lam i = -1} = m := by
    exact_mod_cast (show (#{i : V | lam i = -1} : ℝ) = m by linarith)
  have hpart : ∀ (P Q : V → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ i, P i → ¬ Q i) → (∀ i, P i ∨ Q i) → #{i : V | P i} + #{i : V | Q i} = Fintype.card V :=
    fun P Q _ _ hdisj hcov ↦ by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun i _ hp hq ↦ hdisj i hp hq), ← Finset.card_univ]
      congr 1; ext i; simp [hcov i]
  have hnn := hpart (fun i ↦ 0 ≤ lam i) (fun i ↦ lam i = -1) (fun _ h1 h2 ↦ by linarith) fun i ↦ by
    rcases hlam_cases i with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr h
  have hnp := hpart (fun i ↦ lam i ≤ 0) (fun i ↦ lam i = 1) (fun _ h1 h2 ↦ by linarith) fun i ↦ by
    rcases hlam_cases i with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr h
    · exact Or.inl (by linarith)
  dsimp only [lam, hH] at hnPos hnNeg hnn hnp
  exact ⟨by omega, by omega⟩

/-- **Bipartite König-matching weighted inertia equality**: for any finite bipartite simple graph
`G`, there exists a real symmetric matrix `H : Matrix V V ℝ` such that
`W := Matrix.hadamard H (G.adjMatrix ℝ)` is symmetric and satisfies
`min (#{i | 0 ≤ λ_i(W)}) (#{i | λ_i(W) ≤ 0}) = G.indepNum`. -/
theorem IsBipartite.exists_symm_weight_inertia_eq_indepNum
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    ∃ (H : Matrix V V ℝ) (hW : (Matrix.hadamard H (G.adjMatrix ℝ)).IsSymm),
      H.IsSymm ∧
        min (#{i : V | 0 ≤ hW.isHermitian.eigenvalues i})
            (#{i : V | hW.isHermitian.eigenvalues i ≤ 0}) = G.indepNum := by
  classical
  obtain ⟨C⟩ := hG
  let MG := Graph.ofSimpleGraph G
  let L : Finset V(MG) := Finset.univ.filter fun v ↦ C v.1 = 0
  let R : Finset V(MG) := Finset.univ.filter fun v ↦ C v.1 = 1
  have hLR : MG.IsBipartition L R := by
    refine ⟨Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp [h0] at h1, fun v ↦ ?_,
      fun {e x y} he ↦ ?_⟩
    · match hCv : C v.1 with
      | 0 => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCv⟩)
      | 1 => exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCv⟩)
    · have hne : C x.1 ≠ C y.1 := C.valid ((Graph.ofSimpleGraph_adj_iff x.1 y.1).mp ⟨e, he⟩)
      match hCx : C x.1, hCy : C y.1 with
      | 0, 0 | 1, 1 => exact absurd (hCx.trans hCy.symm) hne
      | 0, 1 => exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCy⟩⟩
      | 1, 0 => exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCy⟩⟩
  have : Fintype E(MG) := Fintype.ofFinite E(MG)
  have : MG.Loopless := hLR.loopless
  obtain ⟨x, hx, hx_sum⟩ := hLR.exists_isCapacitatedMatching_sum_eq_vertexCoverNum
  let m : ℕ := ∑ e : E(MG), x e
  have hm_add : m + G.indepNum = Fintype.card V := by
    have hm_vc : (m : ℕ∞) = G.vertexCoverNum :=
      hx_sum.trans (vertexCoverNum_congr (Graph.toSimpleGraphOfSimpleGraphIso G))
    have h := G.vertexCoverNum_add_indepNum_eq_card; rw [← hm_vc] at h; exact_mod_cast h
  have hmatch : MG.IsMatching {e : E(MG) | x e = 1} := hx.isMatching_setOf_eq_one
  let matched : V → V → Prop := fun u v ↦ ∃ e : E(MG), x e = 1 ∧ MG.IsLink e.1 u v
  have hmatched_symm : ∀ u v, matched u v ↔ matched v u := fun _ _ ↦
    ⟨fun ⟨e, he, hl⟩ ↦ ⟨e, he, hl.symm⟩, fun ⟨e, he, hl⟩ ↦ ⟨e, he, hl.symm⟩⟩
  have hmatched_adj : ∀ u v, matched u v → G.Adj u v := fun u v ⟨e, _, hl⟩ ↦
    (Graph.ofSimpleGraph_adj_iff u v).mp ⟨e.1, hl⟩
  have hmatched_uniq : ∀ u v w, matched u v → matched u w → v = w :=
    fun _ _ _ ⟨e₁, he₁, hl₁⟩ ⟨e₂, he₂, hl₂⟩ ↦ by
      have heq : e₁ = e₂ := hmatch.eq_of_inc he₁ he₂ hl₁.inc_left hl₂.inc_left
      subst heq; exact hl₁.right_unique hl₂
  let H : Matrix V V ℝ := Matrix.of fun u v ↦ if matched u v then 1 else 0
  have hH_symm : H.IsSymm := by ext u v; simp [H, hmatched_symm u v]
  let W : Matrix V V ℝ := Matrix.hadamard H (G.adjMatrix ℝ)
  have hW_eq_H : W = H := by
    ext u v; simp only [W, Matrix.hadamard_apply, H, Matrix.of_apply, adjMatrix_apply]
    by_cases hm : matched u v <;> simp [hm, hmatched_adj u v]
  have hW_symm : W.IsSymm := hW_eq_H ▸ hH_symm
  have hW_tr : W.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, hW_eq_H, H, Matrix.of_apply]
    exact Finset.sum_eq_zero fun u _ ↦ by
      simp [show ¬ matched u u from fun h ↦ G.irrefl (hmatched_adj u u h)]
  have hW2_apply : ∀ u w : V,
      (W * W) u w = if u = w ∧ ∃ v : V, matched u v then 1 else 0 := fun u w ↦ by
    rw [Matrix.mul_apply, hW_eq_H]
    by_cases huw : u = w
    · subst huw
      by_cases hex : ∃ v : V, matched u v
      · simp only [true_and, hex, ↓reduceIte]
        obtain ⟨v₀, hv₀⟩ := hex
        rw [Finset.sum_eq_single v₀]
        · simp [H, hv₀, (hmatched_symm u v₀).mp hv₀]
        · intro v _ hvne
          simp [H, show ¬ matched u v from fun hv ↦ hvne (hmatched_uniq u v v₀ hv hv₀)]
        · simp
      · simp only [true_and, hex, ↓reduceIte]
        exact Finset.sum_eq_zero fun v _ ↦ by simp [H, show ¬ matched u v from fun hv ↦ hex ⟨v, hv⟩]
    · simp only [huw, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases huv : matched u v
      · simp [H, show ¬ matched v w from fun hvw ↦
          huw (hmatched_uniq v u w ((hmatched_symm u v).mp huv) hvw)]
      · simp [H, huv]
  have hW_cube : W * W * W = W := by
    ext u w; rw [Matrix.mul_apply]; simp_rw [hW2_apply]
    rw [Finset.sum_eq_single u]
    · rw [hW_eq_H]
      by_cases hmw : matched u w
      · simp [H, hmw, show ∃ v, matched u v from ⟨w, hmw⟩]
      · simp [H, hmw]
    · intro z _ hzu; simp [Ne.symm hzu]
    · simp
  have hW2_tr : (W * W).trace = (2 * m : ℝ) := by
    have hsplit : (W * W).trace =
        (∑ u ∈ L, if ∃ v : V, matched u.1 v then (1 : ℝ) else 0) +
          (∑ u ∈ R, if ∃ v : V, matched u.1 v then (1 : ℝ) else 0) := by
      let eV : V(MG) ≃ V :=
        ⟨Subtype.val, fun v ↦ ⟨v, Set.mem_univ v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      simp only [Matrix.trace, Matrix.diag_apply, hW2_apply, true_and]
      rw [(Equiv.sum_comp eV fun u : V ↦ if ∃ v : V, matched u v then (1 : ℝ) else 0).symm,
        ← Finset.sum_union hLR.disjoint]
      congr 1; ext u; simp [hLR.mem_or_mem u]
    have hmatch_eq : ∀ u : V(MG), (if ∃ v : V, matched u.1 v then (1 : ℝ) else 0) =
        ((∑ e ∈ MG.incidentEdges {u}, x e : ℕ) : ℝ) := fun u ↦ by
      have hle1 : ∑ e ∈ MG.incidentEdges {u}, x e ≤ 1 := Graph.isCapacitatedMatching_def.mp hx u
      by_cases hex : ∃ v : V, matched u.1 v
      · simp only [hex, ↓reduceIte]
        obtain ⟨_, e, he1, hlink⟩ := hex
        have hge1 : 1 ≤ ∑ e' ∈ MG.incidentEdges {u}, x e' := he1 ▸ Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _)
          ((Graph.mem_incidentEdges MG).mpr ⟨u, Finset.mem_singleton_self u, hlink.inc_left⟩)
        rw [le_antisymm hle1 hge1, Nat.cast_one]
      · have hzero : ∑ e' ∈ MG.incidentEdges {u}, x e' = 0 := Finset.sum_eq_zero fun e' he' ↦ by
          obtain ⟨w, hw, ⟨v, hlink⟩⟩ := (Graph.mem_incidentEdges MG).mp he'
          rw [Finset.mem_singleton] at hw; subst hw
          have := hx.apply_le_one e'; have : x e' ≠ 1 := fun h1 ↦ hex ⟨v, e', h1, hlink⟩; omega
        simp [hex, hzero]
    rw [hsplit]; simp_rw [hmatch_eq]
    have hL_sum : (∑ u ∈ L, ((∑ e ∈ MG.incidentEdges {u}, x e : ℕ) : ℝ)) = (m : ℝ) := by
      norm_cast; exact hLR.sum_sum_incidentEdges_left x
    have hR_sum : (∑ u ∈ R, ((∑ e ∈ MG.incidentEdges {u}, x e : ℕ) : ℝ)) = (m : ℝ) := by
      norm_cast; exact hLR.sum_sum_incidentEdges_right x
    rw [hL_sum, hR_sum]; ring
  obtain ⟨hnn, hnp⟩ := card_eigenvalues_nonneg_and_nonpos_of_cube_eq hW_symm m hW_tr hW_cube hW2_tr
  exact ⟨H, hW_symm, hH_symm, by rw [hnn, hnp, min_self]; omega⟩

end BipartiteInertia

/-! ### Non-vacuity and concrete separation witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- Positive witness on `Fin 2`: `(2 : ℝ)⁻¹ • 1 ∈ G.schrijverThetaSet` for every graph on
`Fin 2`. -/
theorem exists_mem_schrijverThetaSet_fin_two (G : SimpleGraph (Fin 2)) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B ∈ G.schrijverThetaSet :=
  ⟨(2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ), by
    simpa [Fintype.card_fin] using G.card_inv_smul_one_mem_schrijverThetaSet⟩

/-- Negative witness on `Fin 2`: `0` belongs to neither `schrijverThetaSet` nor
`szegedyThetaSet`. -/
theorem zero_not_mem_thetaSets_fin_two (G : SimpleGraph (Fin 2)) :
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ G.schrijverThetaSet ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ G.szegedyThetaSet :=
  ⟨by simp [mem_schrijverThetaSet_iff], by simp [mem_szegedyThetaSet_iff]⟩

/-- Strict separation witness on `Fin 2`: `B = (2 : ℝ)⁻¹ • ![1, -1]ᵀ ![1, -1]` separates
`schrijverThetaSet ⊂ lovaszThetaSet` on `⊥` and `lovaszThetaSet ⊂ szegedyThetaSet` on `⊤`. -/
theorem rankOne_alt_separates_thetaSets_fin_two :
    let x : Fin 2 → ℝ := ![1, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • Matrix.of (fun u v ↦ star (x u) * x v)
    (B ∈ (⊥ : SimpleGraph (Fin 2)).lovaszThetaSet ∧
      B ∉ (⊥ : SimpleGraph (Fin 2)).schrijverThetaSet) ∧
    (B ∈ (⊤ : SimpleGraph (Fin 2)).szegedyThetaSet ∧
      B ∉ (⊤ : SimpleGraph (Fin 2)).lovaszThetaSet) := by
  intro x B
  have hpsd : B.PosSemidef := (TauCeti.posSemidef_rankOne x).smul (by norm_num)
  have htr : B.trace = 1 := by simp [B, x, Matrix.trace, Fin.sum_univ_two]; norm_num
  have h01 : B 0 1 = -(2 : ℝ)⁻¹ := by simp [B, x]
  refine ⟨⟨mem_lovaszThetaSet_bot_iff.mpr ⟨hpsd, htr⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_schrijverThetaSet_iff]; rintro ⟨_, _, _, hnn⟩
    have := hnn 0 1; rw [h01] at this; norm_num at this
  · rw [mem_szegedyThetaSet_iff]
    refine ⟨hpsd, htr, fun u v huv ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact absurd huv (by decide)
    · simp [B, x]
    · simp [B, x]
    · exact absurd huv (by decide)
  · rw [mem_lovaszThetaSet_iff]; rintro ⟨_, _, hadj⟩
    have := hadj 0 1 (by decide); rw [h01] at this; norm_num at this

/-- Exact evaluation on `Fin 2`: `(⊤ : SimpleGraph (Fin 2)).schrijverTheta = 1`. -/
theorem schrijverTheta_top_fin_two : (⊤ : SimpleGraph (Fin 2)).schrijverTheta = 1 :=
  schrijverTheta_top

/-- Exact evaluation on `Fin 2`: `(⊥ : SimpleGraph (Fin 2)).schrijverTheta = 2`. -/
theorem schrijverTheta_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).schrijverTheta = 2 := by simp

/-- Exact evaluation on `Fin 2`: `(⊤ : SimpleGraph (Fin 2)).szegedyTheta = 1`. -/
theorem szegedyTheta_top_fin_two : (⊤ : SimpleGraph (Fin 2)).szegedyTheta = 1 :=
  szegedyTheta_top

/-- Exact evaluation on `Fin 2`: `(⊥ : SimpleGraph (Fin 2)).szegedyTheta = 2`. -/
theorem szegedyTheta_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).szegedyTheta = 2 := by simp

/-- Concrete bipartite weighted inertia witness on `⊤ : SimpleGraph (Fin 2)`: `K₂` attains
minimum weighted inertia `1 = (⊤ : SimpleGraph (Fin 2)).indepNum`. -/
theorem exists_symm_weight_inertia_eq_one_top_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ)
      (hW : (Matrix.hadamard H ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ)).IsSymm),
      H.IsSymm ∧
        min (#{i : Fin 2 | 0 ≤ hW.isHermitian.eigenvalues i})
            (#{i : Fin 2 | hW.isHermitian.eigenvalues i ≤ 0}) = 1 := by
  have hbip : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk id fun huv ↦ huv⟩
  obtain ⟨H, hW, hH, heq⟩ := IsBipartite.exists_symm_weight_inertia_eq_indepNum hbip
  have hind : (⊤ : SimpleGraph (Fin 2)).indepNum = 1 := by
    rw [← cliqueNum_compl, compl_top, cliqueNum_bot]
  exact ⟨H, hW, hH, heq.trans hind⟩

end FinTwoWitnesses

end SimpleGraph
