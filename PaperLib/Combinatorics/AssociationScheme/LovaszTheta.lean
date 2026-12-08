module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Spectral Inertia, the Lovász $\vartheta$-Function, and Sandwich Bounds

This module develops spectral inertia bounds, the Lovász semidefinite $\vartheta$-function,
the Lovász Sandwich Theorem, and Lovász's strengthened Hoffman ratio bound for finite simple
graphs:

1. **Cvetković's weighted inertia bound**: For any finite simple graph `G` and real symmetric
   matrix `W` with zero diagonal vanishing on non-edges of `G`, `G.indepNum` is at most
   `min (n₀(W) + n₊(W)) (n₀(W) + n₋(W))`.
2. **Lovász's semidefinite $\vartheta$-function**: The feasible spectraplex `G.lovaszThetaSet`
   of positive-semidefinite trace-`1` matrices vanishing on edges of `G`, and `lovaszTheta G` as
   the supremum of `∑ u, ∑ v, B u v` (equivalently `(J * B).trace` or `1 ⬝ᵥ B *ᵥ 1`), with
   compactness, attainment, subgraph antitonicity, and graph-isomorphism invariance.
3. **The Lovász Sandwich Theorem**: `(G.indepNum : ℝ) ≤ lovaszTheta G ≤
   (Gᶜ.chromaticNumber.toNat : ℝ)` and `(G.cliqueNum : ℝ) ≤ lovaszTheta Gᶜ ≤
   (G.chromaticNumber.toNat : ℝ)` on nonempty finite graphs.
4. **Strengthened Hoffman ratio bound**: On any nonempty `k`-regular simple graph (`1 ≤ k`), the
   least adjacency eigenvalue `μ` satisfies `μ < 0` and
   `(G.indepNum : ℝ) ≤ lovaszTheta G ≤ -|V| * μ / (k - μ)`.

## Main declarations

* `Matrix.IsSymm.isHermitian`: converts `Matrix.IsSymm` to `Matrix.IsHermitian` (`[TrivialStar α]`).
* `SimpleGraph.indepNum_le_card_eigenvalues_nonneg`,
  `SimpleGraph.indepNum_le_card_eigenvalues_nonpos`, `SimpleGraph.indepNum_le_min_inertia`:
  Cvetković's weighted inertia bounds and dual clique bounds.
* `SimpleGraph.lovaszThetaSet`, `PaperLib.SimpleGraph.lovaszTheta`,
  `SimpleGraph.isCompact_lovaszThetaSet`, `SimpleGraph.exists_mem_lovaszThetaSet_eq_lovaszTheta`,
  `SimpleGraph.lovaszTheta_anti`, `SimpleGraph.lovaszTheta_congr`: Lovász spectraplex, attainment,
  antitonicity, and invariance.
* `PaperLib.SimpleGraph.indepNum_le_lovaszTheta`, `SimpleGraph.lovaszTheta_le_of_compl_colorable`,
  `PaperLib.SimpleGraph.lovaszTheta_le_chromaticNumber_compl`,
  `SimpleGraph.cliqueNum_le_lovaszTheta_compl`, `SimpleGraph.lovaszTheta_compl_le_chromaticNumber`:
  the Lovász Sandwich Theorem.
* `SimpleGraph.eigenvalues₀_last_adjMatrix_lt_zero`, `SimpleGraph.lovaszTheta_le_hoffman_ratio`,
  `SimpleGraph.indepNum_le_hoffman_ratio`: Lovász's strengthened Hoffman ratio bound.
-/

@[expose] public section

open scoped Finset Matrix

/-- Over a type with trivial `star` (such as `ℝ`), every symmetric matrix is Hermitian. -/
theorem Matrix.IsSymm.isHermitian {α n : Type*} [Star α] [TrivialStar α] {A : Matrix n n α}
    (hA : A.IsSymm) : A.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hA

namespace SimpleGraph

/-! ### Cvetković weighted inertia bound -/

section CvetkovicInertia

/-- If `W` is a real symmetric matrix with zero diagonal whose off-diagonal entries vanish on
non-adjacent pairs of `s`, then the principal submatrix of `W` on `s` is zero and all its sorted
eigenvalues vanish. -/
private lemma submatrix_eigenvalues₀_eq_zero_of_isIndepSet {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsIndepSet s) {W : Matrix V V ℝ} (hW : W.IsSymm) (hdiag : ∀ u, W u u = 0)
    (hoff : ∀ u v, u ≠ v → ¬ G.Adj u v → W u v = 0) (i : Fin (Fintype.card s)) :
    (hW.isHermitian.submatrix (Function.Embedding.subtype fun u ↦ u ∈ s)).eigenvalues₀ i = 0 := by
  let emb : s ↪ V := Function.Embedding.subtype fun u ↦ u ∈ s
  have hsub : W.submatrix emb emb = 0 := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Matrix.submatrix_apply, Matrix.zero_apply, emb, Function.Embedding.subtype_apply]
    by_cases huv : u = v
    · exact huv ▸ hdiag u
    · exact hoff u v huv (hs hu hv huv)
  have h0 : (hW.isHermitian.submatrix emb).eigenvalues = 0 :=
    (hW.isHermitian.submatrix emb).eigenvalues_eq_zero_iff.mpr hsub
  let heqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card s))
  have h1 := congr_fun h0 (heqv i)
  simp only [Matrix.IsHermitian.eigenvalues, Pi.zero_apply] at h1
  simpa only [heqv, Equiv.symm_apply_apply] using h1

/-- Decomposition of the subtype count of nonnegative values into zero and strictly positive
fibers. -/
private lemma card_subtype_nonneg_eq_add {V : Type*} [Fintype V] (f : V → ℝ) :
    Fintype.card {i : V // 0 ≤ f i} = #{i : V | f i = 0} + #{i : V | 0 < f i} := by
  classical
  rw [Fintype.card_subtype, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ h.eq_or_lt.imp Eq.symm id, fun h ↦ h.elim (fun h0 ↦ h0.symm.le) le_of_lt⟩
  · rw [Finset.disjoint_filter]
    intro _ _ h0 hlt
    exact hlt.ne' h0

/-- Decomposition of the subtype count of nonpositive values into zero and strictly negative
fibers. -/
private lemma card_subtype_nonpos_eq_add {V : Type*} [Fintype V] (f : V → ℝ) :
    Fintype.card {i : V // f i ≤ 0} = #{i : V | f i = 0} + #{i : V | f i < 0} := by
  classical
  rw [Fintype.card_subtype, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ h.lt_or_eq.symm, fun h ↦ h.elim le_of_eq le_of_lt⟩
  · rw [Finset.disjoint_filter]
    intro _ _ h0 hlt
    exact hlt.ne h0

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Cvetković weighted inertia bound (nonnegative eigenvalues)**: for any finite simple graph `G`
and any real symmetric matrix `W` with zero diagonal whose off-diagonal entries vanish on non-edges
of `G`, the independence number `G.indepNum` is at most the number of nonnegative eigenvalues of
`W` counted with multiplicity. -/
theorem indepNum_le_card_eigenvalues_nonneg (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : W.IsSymm) (hdiag : ∀ u, W u u = 0) (hoff : ∀ u v, u ≠ v → ¬ G.Adj u v → W u v = 0) :
    G.indepNum ≤ Fintype.card {i : V // 0 ≤ hW.isHermitian.eigenvalues i} := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  let emb : s ↪ V := Function.Embedding.subtype fun u ↦ u ∈ s
  let eV : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let f : Fin (Fintype.card s) ↪ {i : V // 0 ≤ hW.isHermitian.eigenvalues i} :=
    { toFun := fun i ↦ ⟨eV (Fin.castLE (Fintype.card_le_of_embedding emb) i), by
        have hle := hW.isHermitian.eigenvalues₀_submatrix_le emb i
        rw [submatrix_eigenvalues₀_eq_zero_of_isIndepSet hs.isIndepSet hW hdiag hoff i] at hle
        simpa [Matrix.IsHermitian.eigenvalues, eV] using hle⟩
      inj' := fun i j hij ↦
        Fin.castLE_injective (Fintype.card_le_of_embedding emb)
          (eV.injective (Subtype.ext_iff.mp hij)) }
  simpa [hs.card_eq, Fintype.card_coe] using Fintype.card_le_of_embedding f

/-- **Cvetković weighted inertia bound (nonpositive eigenvalues)**: for any finite simple graph `G`
and any real symmetric matrix `W` with zero diagonal whose off-diagonal entries vanish on non-edges
of `G`, the independence number `G.indepNum` is at most the number of nonpositive eigenvalues of
`W` counted with multiplicity. -/
theorem indepNum_le_card_eigenvalues_nonpos (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : W.IsSymm) (hdiag : ∀ u, W u u = 0) (hoff : ∀ u v, u ≠ v → ¬ G.Adj u v → W u v = 0) :
    G.indepNum ≤ Fintype.card {i : V // hW.isHermitian.eigenvalues i ≤ 0} := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  let emb : s ↪ V := Function.Embedding.subtype fun u ↦ u ∈ s
  let idx : Fin (Fintype.card s) → Fin (Fintype.card V) := fun i ↦
    Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding emb))
      (i.addNat (Fintype.card V - Fintype.card s))
  let eV : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let f : Fin (Fintype.card s) ↪ {i : V // hW.isHermitian.eigenvalues i ≤ 0} :=
    { toFun := fun i ↦ ⟨eV (idx i), by
        have hle := hW.isHermitian.eigenvalues₀_le_eigenvalues₀_submatrix emb i
        rw [submatrix_eigenvalues₀_eq_zero_of_isIndepSet hs.isIndepSet hW hdiag hoff i] at hle
        simpa [Matrix.IsHermitian.eigenvalues, eV] using hle⟩
      inj' := fun i j hij ↦ by
        have hval : (idx i : ℕ) = (idx j : ℕ) :=
          congrArg Fin.val (eV.injective (Subtype.ext_iff.mp hij))
        simp only [idx, Fin.val_cast, Fin.val_addNat] at hval
        exact Fin.ext (Nat.add_right_cancel hval) }
  simpa [hs.card_eq, Fintype.card_coe] using Fintype.card_le_of_embedding f

/-- **Cvetković weighted inertia bound**: for any finite simple graph `G` and any real symmetric
matrix `W` with zero diagonal whose off-diagonal entries vanish on non-edges of `G`, the
independence number `G.indepNum` is bounded above by `min (n₀ + n₊) (n₀ + n₋)`, where `n₀`, `n₊`,
and `n₋` count zero, positive, and negative eigenvalues of `W` with multiplicity. -/
theorem indepNum_le_min_inertia (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : W.IsSymm) (hdiag : ∀ u, W u u = 0) (hoff : ∀ u v, u ≠ v → ¬ G.Adj u v → W u v = 0) :
    G.indepNum ≤
      min (#{i : V | hW.isHermitian.eigenvalues i = 0} +
            #{i : V | 0 < hW.isHermitian.eigenvalues i})
          (#{i : V | hW.isHermitian.eigenvalues i = 0} +
            #{i : V | hW.isHermitian.eigenvalues i < 0}) := by
  refine le_min ?_ ?_
  · rw [← card_subtype_nonneg_eq_add]
    exact G.indepNum_le_card_eigenvalues_nonneg W hW hdiag hoff
  · rw [← card_subtype_nonpos_eq_add]
    exact G.indepNum_le_card_eigenvalues_nonpos W hW hdiag hoff

/-- Dual Cvetković inertia bound for cliques: if `W` is symmetric with zero diagonal and vanishes
on edges of `G`, then `G.cliqueNum` is at most the number of nonnegative eigenvalues of `W`. -/
theorem cliqueNum_le_card_eigenvalues_nonneg (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : W.IsSymm) (hdiag : ∀ u, W u u = 0) (hadj : ∀ u v, G.Adj u v → W u v = 0) :
    G.cliqueNum ≤ Fintype.card {i : V // 0 ≤ hW.isHermitian.eigenvalues i} := by
  rw [← G.indepNum_compl]
  refine Gᶜ.indepNum_le_card_eigenvalues_nonneg W hW hdiag fun u v huv hnot_compl ↦ hadj u v ?_
  rw [compl_adj, not_and, not_not] at hnot_compl
  exact hnot_compl huv

/-- Dual Cvetković inertia bound for cliques: if `W` is symmetric with zero diagonal and vanishes
on edges of `G`, then `G.cliqueNum` is at most the number of nonpositive eigenvalues of `W`. -/
theorem cliqueNum_le_card_eigenvalues_nonpos (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : W.IsSymm) (hdiag : ∀ u, W u u = 0) (hadj : ∀ u v, G.Adj u v → W u v = 0) :
    G.cliqueNum ≤ Fintype.card {i : V // hW.isHermitian.eigenvalues i ≤ 0} := by
  rw [← G.indepNum_compl]
  refine Gᶜ.indepNum_le_card_eigenvalues_nonpos W hW hdiag fun u v huv hnot_compl ↦ hadj u v ?_
  rw [compl_adj, not_and, not_not] at hnot_compl
  exact hnot_compl huv

end CvetkovicInertia

/-! ### Lovász semidefinite $\vartheta$-function and spectraplex compactness -/

section LovaszThetaDefs

variable {V : Type*} [Fintype V]

/-- The feasible spectraplex `𝒢(G)` of Lovász's semidefinite program for a finite simple graph `G`:
real positive-semidefinite matrices `B` of trace `1` vanishing on all edges of `G`. -/
def lovaszThetaSet (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {B : Matrix V V ℝ | B.PosSemidef ∧ B.trace = 1 ∧ ∀ u v, G.Adj u v → B u v = 0}

/-- Definitional unfolding of `SimpleGraph.lovaszThetaSet`. -/
theorem lovaszThetaSet_def (G : SimpleGraph V) :
    G.lovaszThetaSet =
      {B : Matrix V V ℝ | B.PosSemidef ∧ B.trace = 1 ∧ ∀ u v, G.Adj u v → B u v = 0} :=
  rfl

/-- Membership characterization of the Lovász feasible spectraplex
`SimpleGraph.lovaszThetaSet`. -/
@[simp, grind =]
theorem mem_lovaszThetaSet_iff {G : SimpleGraph V} {B : Matrix V V ℝ} :
    B ∈ G.lovaszThetaSet ↔ B.PosSemidef ∧ B.trace = 1 ∧ ∀ u v, G.Adj u v → B u v = 0 :=
  Iff.rfl

/-- Adding edges shrinks the feasible spectraplex `lovaszThetaSet`. -/
@[gcongr]
theorem lovaszThetaSet_anti {G H : SimpleGraph V} (h : G ≤ H) :
    H.lovaszThetaSet ⊆ G.lovaszThetaSet :=
  fun _ ⟨hpsd, htr, hadj⟩ ↦ ⟨hpsd, htr, fun u v huv ↦ hadj u v (h huv)⟩

/-- On the empty graph `⊥`, the edge-vanishing condition in `lovaszThetaSet` is vacuous. -/
theorem mem_lovaszThetaSet_bot_iff {B : Matrix V V ℝ} :
    B ∈ (⊥ : SimpleGraph V).lovaszThetaSet ↔ B.PosSemidef ∧ B.trace = 1 := by
  simp [mem_lovaszThetaSet_iff]

/-- The **Lovász $\vartheta$-number** of a finite simple graph `G`, defined as the supremum of the
sum of all entries `∑ u, ∑ v, B u v` over `B ∈ G.lovaszThetaSet`. -/
noncomputable def _root_.PaperLib.SimpleGraph.lovaszTheta (G : SimpleGraph V) : ℝ :=
  sSup ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.lovaszThetaSet)

end LovaszThetaDefs

open PaperLib.SimpleGraph (lovaszTheta)

section LovaszThetaProps

variable {V : Type*} [Fintype V]

/-- Definitional unfolding of `PaperLib.SimpleGraph.lovaszTheta`. -/
theorem lovaszTheta_def (G : SimpleGraph V) :
    lovaszTheta G =
      sSup ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.lovaszThetaSet) :=
  rfl

/-- Equivalence of `lovaszTheta G` with the trace-objective formulation
`sSup {tr(J * B) | B ∈ G.lovaszThetaSet}` where `J` is the all-ones matrix. -/
theorem lovaszTheta_eq_sSup_trace_allOnes_mul (G : SimpleGraph V) :
    lovaszTheta G =
      sSup ((fun B : Matrix V V ℝ ↦ (Matrix.of (fun _ _ : V ↦ (1 : ℝ)) * B).trace) ''
        G.lovaszThetaSet) := by
  rw [lovaszTheta_def]
  congr 1
  refine Set.image_congr fun B _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, one_mul]
  exact Finset.sum_comm

/-- Equivalence of `lovaszTheta G` with the bilinear all-ones form formulation
`sSup {1 ⬝ᵥ B *ᵥ 1 | B ∈ G.lovaszThetaSet}`. -/
theorem lovaszTheta_eq_sSup_dotProduct_ones (G : SimpleGraph V) :
    lovaszTheta G =
      sSup ((fun B : Matrix V V ℝ ↦ dotProduct (1 : V → ℝ) (B *ᵥ 1)) '' G.lovaszThetaSet) := by
  rw [lovaszTheta_def]
  congr 1
  refine Set.image_congr fun B _ ↦ ?_
  simp [dotProduct, Matrix.mulVec]

/-- The feasible spectraplex `G.lovaszThetaSet` is closed in `Matrix V V ℝ`. -/
theorem isClosed_lovaszThetaSet (G : SimpleGraph V) : IsClosed G.lovaszThetaSet := by
  have h1 : IsClosed {B : Matrix V V ℝ | B.PosSemidef} := isClosed_setOfPred_posSemidef
  have h2 : IsClosed {B : Matrix V V ℝ | B.trace = 1} :=
    isClosed_eq continuous_id.matrix_trace continuous_const
  have h3 : IsClosed {B : Matrix V V ℝ | ∀ u v, G.Adj u v → B u v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_id.matrix_elem u v) continuous_const
  exact h1.inter (h2.inter h3)

/-- Every entry of a feasible matrix `B ∈ G.lovaszThetaSet` lies in `[-1, 1]`. -/
theorem abs_apply_le_one_of_mem_lovaszThetaSet {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hB : B ∈ G.lovaszThetaSet) (u v : V) : |B u v| ≤ 1 := by
  rcases hB with ⟨hpsd, htr, _⟩
  have hdiag_nonneg : ∀ i : V, 0 ≤ B i i := fun i ↦ hpsd.diag_nonneg
  have hdiag_le : ∀ i : V, B i i ≤ 1 := fun i ↦ by
    have hsum : B i i ≤ ∑ j : V, B j j :=
      Finset.single_le_sum (fun j _ ↦ hdiag_nonneg j) (Finset.mem_univ i)
    simpa [Matrix.trace] using hsum.trans_eq htr
  have hnorm_diag : ∀ i : V, ‖B i i‖ ≤ 1 := fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hdiag_nonneg i)]
    exact hdiag_le i
  simpa [Real.norm_eq_abs] using hpsd.norm_le_of_norm_apply_self_le hnorm_diag u v

/-- The feasible spectraplex `G.lovaszThetaSet` is compact in `Matrix V V ℝ`. -/
theorem isCompact_lovaszThetaSet (G : SimpleGraph V) : IsCompact G.lovaszThetaSet := by
  refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset
    G.isClosed_lovaszThetaSet fun B hB ↦ Set.mem_matrix.mpr fun u v ↦ ?_
  exact abs_le.mp (abs_apply_le_one_of_mem_lovaszThetaSet hB u v)

/-- The image of `G.lovaszThetaSet` under the entry-sum objective `B ↦ ∑ u, ∑ v, B u v` is bounded
above. -/
theorem bddAbove_image_lovaszThetaSet (G : SimpleGraph V) :
    BddAbove ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.lovaszThetaSet) :=
  G.isCompact_lovaszThetaSet.bddAbove_image
    (continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦
      continuous_id.matrix_elem u v).continuousOn

/-- Any feasible matrix `B ∈ G.lovaszThetaSet` has entry sum at most `lovaszTheta G`. -/
theorem sum_le_lovaszTheta {G : SimpleGraph V} {B : Matrix V V ℝ} (hB : B ∈ G.lovaszThetaSet) :
    (∑ u : V, ∑ v : V, B u v) ≤ lovaszTheta G :=
  le_csSup G.bddAbove_image_lovaszThetaSet ⟨B, hB, rfl⟩

/-- Image inclusion of the Lovász objective sets along a graph isomorphism. -/
private lemma image_lovaszThetaSet_subset_of_iso {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.lovaszThetaSet) ⊆
      ((fun B : Matrix W W ℝ ↦ ∑ u : W, ∑ v : W, B u v) '' H.lovaszThetaSet) := by
  rintro _ ⟨B, ⟨hpsd, htr, hadj⟩, rfl⟩
  refine ⟨B.submatrix e.symm.toEquiv e.symm.toEquiv, ⟨hpsd.submatrix e.symm.toEquiv, ?_, ?_⟩, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm.toEquiv fun u ↦ B.diag u).trans htr
  · intro u v huv
    exact hadj (e.symm u) (e.symm v) (e.symm.map_rel_iff.mpr huv)
  · dsimp only
    calc ∑ u : W, ∑ v : W, B.submatrix e.symm.toEquiv e.symm.toEquiv u v
      _ = ∑ u : W, ∑ v : W, B (e.symm.toEquiv u) (e.symm.toEquiv v) := rfl
      _ = ∑ u : W, ∑ v : V, B (e.symm.toEquiv u) v :=
        Finset.sum_congr rfl fun u _ ↦ Equiv.sum_comp e.symm.toEquiv fun v ↦ B (e.symm.toEquiv u) v
      _ = ∑ u : V, ∑ v : V, B u v :=
        Equiv.sum_comp e.symm.toEquiv fun u ↦ ∑ v : V, B u v

/-- **Graph-isomorphism invariance**: isomorphic finite simple graphs have equal Lovász
$\vartheta$-numbers. -/
theorem lovaszTheta_congr {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : lovaszTheta G = lovaszTheta H := by
  have himg := Set.Subset.antisymm (image_lovaszThetaSet_subset_of_iso e)
    (image_lovaszThetaSet_subset_of_iso e.symm)
  simp only [lovaszTheta_def, himg]

end LovaszThetaProps

section LovaszThetaAttainment

variable {V : Type*} [Fintype V] [Nonempty V]

/-- On a nonempty finite vertex set, the normalized identity matrix `|V|⁻¹ • 1` belongs to
`G.lovaszThetaSet`. -/
theorem card_inv_smul_one_mem_lovaszThetaSet [DecidableEq V] (G : SimpleGraph V) :
    (Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ) ∈ G.lovaszThetaSet := by
  refine ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _)), ?_, ?_⟩
  · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Matrix.trace, hcard]
  · intro u v huv
    simp [G.ne_of_adj huv]

/-- On a nonempty finite vertex set, `G.lovaszThetaSet` is nonempty. -/
theorem lovaszThetaSet_nonempty (G : SimpleGraph V) : G.lovaszThetaSet.Nonempty := by
  classical
  exact ⟨_, G.card_inv_smul_one_mem_lovaszThetaSet⟩

/-- **Attainment of the Lovász $\vartheta$-number**: on any nonempty finite simple graph `G`, there
exists a feasible matrix `B ∈ G.lovaszThetaSet` achieving `∑ u, ∑ v, B u v = lovaszTheta G`. -/
theorem exists_mem_lovaszThetaSet_eq_lovaszTheta (G : SimpleGraph V) :
    ∃ B ∈ G.lovaszThetaSet, (∑ u : V, ∑ v : V, B u v) = lovaszTheta G := by
  have hcont : Continuous (fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) :=
    continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦
      continuous_id.matrix_elem u v
  obtain ⟨B, hB, hmax⟩ :=
    G.isCompact_lovaszThetaSet.exists_isMaxOn G.lovaszThetaSet_nonempty hcont.continuousOn
  refine ⟨B, hB, le_antisymm (sum_le_lovaszTheta hB) ?_⟩
  exact csSup_le (G.lovaszThetaSet_nonempty.image _) (by rintro _ ⟨B', hB', rfl⟩; exact hmax hB')

/-- Upper bound criterion for `lovaszTheta G`: if every `B ∈ G.lovaszThetaSet` has entry sum at
most `c`, then `lovaszTheta G ≤ c`. -/
theorem lovaszTheta_le_iff {G : SimpleGraph V} {c : ℝ} :
    lovaszTheta G ≤ c ↔ ∀ B ∈ G.lovaszThetaSet, (∑ u : V, ∑ v : V, B u v) ≤ c :=
  ⟨fun h _ hB ↦ (sum_le_lovaszTheta hB).trans h,
    fun h ↦ csSup_le (G.lovaszThetaSet_nonempty.image _) (by rintro _ ⟨B, hB, rfl⟩; exact h B hB)⟩

/-- On any nonempty finite simple graph, `1 ≤ lovaszTheta G`. -/
theorem one_le_lovaszTheta (G : SimpleGraph V) : 1 ≤ lovaszTheta G := by
  classical
  have hmem := G.card_inv_smul_one_mem_lovaszThetaSet
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum :
      (∑ u : V, ∑ v : V, ((Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ)) u v) = 1 := by
    simp [Matrix.one_apply, hcard]
  exact hsum ▸ sum_le_lovaszTheta hmem

/-- **Subgraph antitonicity**: if `G ≤ H` on a nonempty finite vertex set, then
`lovaszTheta H ≤ lovaszTheta G`. -/
@[gcongr]
theorem lovaszTheta_anti {G H : SimpleGraph V} (h : G ≤ H) :
    lovaszTheta H ≤ lovaszTheta G :=
  csSup_le_csSup G.bddAbove_image_lovaszThetaSet (H.lovaszThetaSet_nonempty.image _)
    (Set.image_mono (lovaszThetaSet_anti h))

/-! ### Lovász Sandwich Theorem -/

/-- **Lovász Sandwich Theorem (lower bound)**: for any nonempty finite simple graph `G`, the
independence number satisfies `(G.indepNum : ℝ) ≤ lovaszTheta G`. -/
theorem _root_.PaperLib.SimpleGraph.indepNum_le_lovaszTheta (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ lovaszTheta G := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hm_pos : 0 < G.indepNum := by
    have hne : G.indepNum ≠ 0 := G.cliqueNum_compl ▸ Gᶜ.cliqueNum_ne_zero_of_finite
    exact Nat.pos_of_ne_zero hne
  have hs_card : (s.card : ℝ) = (G.indepNum : ℝ) := by exact_mod_cast hs.card_eq
  have hm_ne : (s.card : ℝ) ≠ 0 := by rw [hs_card]; exact_mod_cast hm_pos.ne'
  let x : V → ℝ := fun u ↦ if u ∈ s then 1 else 0
  let B : Matrix V V ℝ := (s.card : ℝ)⁻¹ • Matrix.of (fun u v ↦ star (x u) * x v)
  have hB_mem : B ∈ G.lovaszThetaSet := by
    refine ⟨(TauCeti.posSemidef_rankOne x).smul (inv_nonneg.mpr (Nat.cast_nonneg _)), ?_, ?_⟩
    · simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply,
        star_trivial, smul_eq_mul, ← Finset.mul_sum]
      have hsum : (∑ u : V, x u * x u) = (s.card : ℝ) := by simp [x]
      rw [hsum, inv_mul_cancel₀ hm_ne]
    · intro u v huv
      simp only [B, Matrix.smul_apply, Matrix.of_apply, star_trivial, smul_eq_mul, x]
      by_cases hu : u ∈ s
      · have hv : v ∉ s := fun hv ↦ hs.isIndepSet hu hv (G.ne_of_adj huv) huv
        simp [hu, hv]
      · simp [hu]
  have hB_sum : (∑ u : V, ∑ v : V, B u v) = (G.indepNum : ℝ) := by
    simp only [B, Matrix.smul_apply, Matrix.of_apply, star_trivial, smul_eq_mul, ← Finset.mul_sum]
    have hsum2 : (∑ u : V, x u * ∑ v : V, x v) = (s.card : ℝ) * (s.card : ℝ) := by
      rw [← Finset.sum_mul]
      simp [x]
    rw [hsum2, inv_mul_cancel_left₀ hm_ne, hs_card]
  exact hB_sum ▸ sum_le_lovaszTheta hB_mem

/-- **Lovász Sandwich Theorem (coloring upper bound)**: if the complement `Gᶜ` is `r`-colorable,
then `lovaszTheta G ≤ r`. -/
theorem lovaszTheta_le_of_compl_colorable {G : SimpleGraph V} {r : ℕ} (hc : Gᶜ.Colorable r) :
    lovaszTheta G ≤ r := by
  obtain ⟨C⟩ := hc
  rw [lovaszTheta_le_iff]
  rintro B ⟨hpsd, htr, hadj⟩
  let f : Fin r → V → ℝ := fun c u ↦ if C u = c then 1 else 0
  have hf_sum : (∑ c : Fin r, f c) = 1 := by
    ext u
    simp [f]
  have hquad_c : ∀ c : Fin r,
      dotProduct (f c) (B *ᵥ f c) = ∑ u : V, if C u = c then B.diag u else 0 := by
    intro c
    simp only [dotProduct, Matrix.mulVec, f, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huc : C u = c
    · simp only [huc, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single u]
      · simp [huc]
      · intro w _ hwu
        by_cases hwc : C w = c
        · have hnot_compl : ¬ Gᶜ.Adj u w := fun hc_adj ↦ C.valid hc_adj (huc.trans hwc.symm)
          have hG_adj : G.Adj u w := by
            rw [compl_adj, not_and, not_not] at hnot_compl
            exact hnot_compl hwu.symm
          simp [hwc, hadj u w hG_adj]
        · simp [hwc]
      · simp
    · simp [huc]
  have hsum_quad : (∑ c : Fin r, dotProduct (f c) (B *ᵥ f c)) = 1 := by
    simp_rw [hquad_c]
    rw [Finset.sum_comm]
    have hinner : ∀ u : V, (∑ c : Fin r, if C u = c then B.diag u else 0) = B.diag u := by
      intro u
      simp
    simp_rw [hinner]
    exact htr
  have hsum_ones : dotProduct (1 : V → ℝ) (B *ᵥ 1) = ∑ u : V, ∑ w : V, B u w := by
    simp [dotProduct, Matrix.mulVec]
  have hid : (2 : ℝ) * (r : ℝ) * (∑ c : Fin r, dotProduct (f c) (B *ᵥ f c)) -
      2 * dotProduct (∑ c : Fin r, f c) (B *ᵥ (∑ c : Fin r, f c)) =
      ∑ c₁ : Fin r, ∑ c₂ : Fin r, dotProduct (f c₁ - f c₂) (B *ᵥ (f c₁ - f c₂)) := by
    have hexp : ∀ c₁ c₂ : Fin r, dotProduct (f c₁ - f c₂) (B *ᵥ (f c₁ - f c₂)) =
        dotProduct (f c₁) (B *ᵥ f c₁) - dotProduct (f c₁) (B *ᵥ f c₂) -
        dotProduct (f c₂) (B *ᵥ f c₁) + dotProduct (f c₂) (B *ᵥ f c₂) := by
      intro c₁ c₂
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hbilin : dotProduct (∑ c₁ : Fin r, f c₁) (B *ᵥ (∑ c₂ : Fin r, f c₂)) =
        ∑ c₁ : Fin r, ∑ c₂ : Fin r, dotProduct (f c₁) (B *ᵥ f c₂) := by
      rw [sum_dotProduct]
      exact Finset.sum_congr rfl fun c₁ _ ↦ by rw [Matrix.mulVec_sum, dotProduct_sum]
    have hcomm_sum : (∑ c₁ : Fin r, ∑ c₂ : Fin r, dotProduct (f c₂) (B *ᵥ f c₁)) =
        ∑ c₁ : Fin r, ∑ c₂ : Fin r, dotProduct (f c₁) (B *ᵥ f c₂) := by
      rw [Finset.sum_comm]
    rw [hbilin, hcomm_sum]
    ring
  have hnonneg : 0 ≤ ∑ c₁ : Fin r, ∑ c₂ : Fin r, dotProduct (f c₁ - f c₂) (B *ᵥ (f c₁ - f c₂)) :=
    Finset.sum_nonneg fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦ by
      simpa using hpsd.dotProduct_mulVec_nonneg (f c₁ - f c₂)
  rw [hf_sum, hsum_ones, hsum_quad] at hid
  linarith

/-- **Lovász Sandwich Theorem (chromatic upper bound)**: for any nonempty finite simple graph `G`,
`lovaszTheta G ≤ (Gᶜ.chromaticNumber.toNat : ℝ)`. -/
theorem _root_.PaperLib.SimpleGraph.lovaszTheta_le_chromaticNumber_compl (G : SimpleGraph V) :
    lovaszTheta G ≤ (Gᶜ.chromaticNumber.toNat : ℝ) :=
  lovaszTheta_le_of_compl_colorable Gᶜ.colorable_chromaticNumber_of_fintype

/-- **Dual Lovász Sandwich Theorem (clique lower bound)**: for any nonempty finite simple graph
`G`, `(G.cliqueNum : ℝ) ≤ lovaszTheta Gᶜ`. -/
theorem cliqueNum_le_lovaszTheta_compl (G : SimpleGraph V) :
    (G.cliqueNum : ℝ) ≤ lovaszTheta Gᶜ := by
  simpa only [indepNum_compl] using PaperLib.SimpleGraph.indepNum_le_lovaszTheta Gᶜ

/-- **Dual Lovász Sandwich Theorem (chromatic upper bound)**: for any nonempty finite simple graph
`G`, `lovaszTheta Gᶜ ≤ (G.chromaticNumber.toNat : ℝ)`. -/
theorem lovaszTheta_compl_le_chromaticNumber (G : SimpleGraph V) :
    lovaszTheta Gᶜ ≤ (G.chromaticNumber.toNat : ℝ) := by
  simpa only [compl_compl] using PaperLib.SimpleGraph.lovaszTheta_le_chromaticNumber_compl Gᶜ

/-- On any nonempty finite vertex set `V`, the complete graph `⊤` has Lovász $\vartheta$-number
`1`. -/
@[simp]
theorem lovaszTheta_top : lovaszTheta (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_lovaszTheta ⊤)
  have hc : (⊤ : SimpleGraph V)ᶜ.Colorable 1 := by
    rw [compl_top]
    simp
  simpa using lovaszTheta_le_of_compl_colorable hc

/-- On any nonempty finite vertex set `V`, the empty graph `⊥` has Lovász $\vartheta$-number
`Fintype.card V`. -/
@[simp]
theorem lovaszTheta_bot : lovaszTheta (⊥ : SimpleGraph V) = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · have hc : (⊥ : SimpleGraph V)ᶜ.Colorable (Fintype.card V) :=
      (⊥ : SimpleGraph V)ᶜ.colorable_of_fintype
    exact lovaszTheta_le_of_compl_colorable hc
  · have hind : (⊥ : SimpleGraph V).indepNum = Fintype.card V := by
      rw [← cliqueNum_compl, compl_bot, cliqueNum_top, Nat.card_eq_fintype_card]
    simpa [hind] using PaperLib.SimpleGraph.indepNum_le_lovaszTheta (⊥ : SimpleGraph V)

end LovaszThetaAttainment

/-! ### Strengthened Hoffman ratio bound -/

section HoffmanRatioBound

/-- The trace of the product of two real positive-semidefinite matrices is nonnegative. -/
private lemma posSemidef_trace_mul_nonneg {V : Type*} [Fintype V]
    {M B : Matrix V V ℝ} (hM : M.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (M * B).trace := by
  classical
  have hspec := hB.isHermitian.spectral_theorem
  let U : Matrix V V ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  have hB_eq : B = U * Matrix.diagonal hB.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hspec
  rw [hB_eq, ← Matrix.mul_assoc M, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hU_psd : (Uᴴ * M * U).PosSemidef := hM.conjTranspose_mul_mul_same U
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hU_psd.diag_nonneg (hB.eigenvalues_nonneg i)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- On a nonempty finite `k`-regular simple graph with `1 ≤ k`, the least eigenvalue of its real
symmetric adjacency matrix is strictly negative. -/
theorem eigenvalues₀_last_adjMatrix_lt_zero {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < 0 := by
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have htr : (∑ i : V, hA.eigenvalues i) = 0 := by
    have ht := hA.trace_eq_sum_eigenvalues
    simpa [SimpleGraph.trace_adjMatrix] using ht.symm
  have hmin : ∀ i : V, hA.eigenvalues₀ last ≤ hA.eigenvalues i := by
    intro i
    simp only [Matrix.IsHermitian.eigenvalues]
    exact hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _))
  by_contra! hnonneg
  have hall_zero : ∀ i : V, hA.eigenvalues i = 0 := fun i ↦
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnonneg.trans (hmin j)) |>.mp htr i
      (Finset.mem_univ i)
  have hA_zero : G.adjMatrix ℝ = 0 := hA.eigenvalues_eq_zero_iff.mp (funext hall_zero)
  obtain ⟨v⟩ := ‹Nonempty V›
  have hdeg : (G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ)) v = (k : ℝ) * 1 :=
    G.adjMatrix_mulVec_const_apply_of_regular hreg
  rw [hA_zero, Matrix.zero_mulVec, Pi.zero_apply, mul_one] at hdeg
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  linarith

/-- Positive semidefiniteness of the shifted Hoffman matrix
`A_G - λ_min • 1 - ((k - λ_min) / |V|) • J` for any `k`-regular graph `G`. -/
private lemma posSemidef_hoffman_matrix {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (G.adjMatrix ℝ - μ • (1 : Matrix V V ℝ) -
      (((k : ℝ) - μ) / (Fintype.card V : ℝ)) •
        Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef := by
  intro hA μ
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let M : Matrix V V ℝ := G.adjMatrix ℝ - μ • (1 : Matrix V V ℝ) - (((k : ℝ) - μ) / n) • J
  have hJ_symm : J.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  have hM_herm : M.IsHermitian :=
    (hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))).sub
      (hJ_symm.isHermitian.smul (IsSelfAdjoint.all _))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
  let s : ℝ := ∑ u : V, x u
  let c : ℝ := s / n
  let y : V → ℝ := fun u ↦ x u - c
  have hy_sum : (∑ u : V, y u) = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c, s, n]
    field_simp [hn_ne]
    ring
  have hRayleigh : μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
    let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hS.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
    let yL := WithLp.toLp 2 y
    have hspec := hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) yL
    have hinner : RCLike.re (inner ℝ (Matrix.toEuclideanLin (G.adjMatrix ℝ) yL) yL) =
        y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by simp [yL, PiLp.inner_apply, dotProduct]
    have hnorm : (∑ i : Fin (Fintype.card V), ‖b.repr yL i‖ ^ 2) = y ⬝ᵥ y := by
      have hb := b.sum_sq_norm_inner_right yL
      simp only [← b.repr_apply_apply] at hb
      rw [hb, PiLp.norm_sq_eq_of_L2]
      simp [yL, dotProduct, Real.norm_eq_abs, sq]
    rw [← hnorm, Finset.mul_sum, ← hinner, hspec]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.is_lt))
        (sq_nonneg _)
  have hAy_sum : (∑ v : V, (G.adjMatrix ℝ *ᵥ y) v) = 0 := by
    have hones : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = (G.adjMatrix ℝ *ᵥ 1) ⬝ᵥ y := by
      have := hA.star_dotProduct_mulVec_comm (1 : V → ℝ) y
      simpa [dotProduct_comm] using this
    have hA1 : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = Function.const V (k : ℝ) := by
      ext v
      simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
    have h1 : (∑ v : V, (G.adjMatrix ℝ *ᵥ y) v) = (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
      simp [dotProduct]
    rw [h1, hones, hA1]
    simp [dotProduct, ← Finset.mul_sum, hy_sum]
  have hx_eq : ∀ u : V, x u = y u + c := fun u ↦ by simp [y]
  have hJ_quad : x ⬝ᵥ (J *ᵥ x) = s * s := by
    simp [J, dotProduct, Matrix.mulVec, ← Finset.sum_mul, s]
  have h1_quad : x ⬝ᵥ ((1 : Matrix V V ℝ) *ᵥ x) = y ⬝ᵥ y + c * c * n := by
    simp only [Matrix.one_mulVec]
    have hxx : x ⬝ᵥ x = ∑ u : V, (y u + c) * (y u + c) := by
      simp [dotProduct, hx_eq]
    rw [hxx]
    have hexp : ∀ u : V, (y u + c) * (y u + c) = y u * y u + 2 * c * y u + c * c :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hy_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [dotProduct, n]
    ring
  have hA_quad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) + (k : ℝ) * c * c * n := by
    have hx_vec : x = y + Function.const V c := funext hx_eq
    have hAc : G.adjMatrix ℝ *ᵥ Function.const V c = Function.const V ((k : ℝ) * c) := by
      ext v
      exact G.adjMatrix_mulVec_const_apply_of_regular hreg
    rw [hx_vec, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hAc]
    have hcy : Function.const V c ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 0 := by
      rw [dotProduct]
      simp only [Function.const_apply, ← Finset.mul_sum, hAy_sum, mul_zero]
    have hyc : y ⬝ᵥ Function.const V ((k : ℝ) * c) = 0 := by
      rw [dotProduct]
      simp only [Function.const_apply, ← Finset.sum_mul, hy_sum, zero_mul]
    have hcc : Function.const V c ⬝ᵥ Function.const V ((k : ℝ) * c) = (k : ℝ) * c * c * n := by
      simp [dotProduct, Function.const_apply, n]
      ring
    rw [hcy, hyc, hcc]
    ring
  have hM_quad : star x ⬝ᵥ (M *ᵥ x) = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) - μ * (y ⬝ᵥ y) := by
    simp only [M, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hA_quad, h1_quad, hJ_quad]
    have hcs : c * n = s := div_mul_cancel₀ s hn_ne
    have hss : s * s = (c * n) * (c * n) := by rw [hcs]
    rw [hss]
    field_simp [hn_ne]
    ring
  rw [hM_quad]
  linarith

/-- **Lovász's strengthened Hoffman ratio bound**: if `G` is a nonempty finite `k`-regular simple
graph with `1 ≤ k` and `μ` is the least eigenvalue of its real symmetric adjacency matrix, then
`lovaszTheta G ≤ -|V| * μ / (k - μ)`. -/
theorem lovaszTheta_le_hoffman_ratio {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    lovaszTheta G ≤ -(Fintype.card V : ℝ) * μ / ((k : ℝ) - μ) := by
  intro hA μ
  have hμ_lt : μ < 0 := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdenom_pos : 0 < (k : ℝ) - μ := by linarith
  rw [lovaszTheta_le_iff]
  rintro B ⟨hpsd, htr, hadj⟩
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hM_psd := G.posSemidef_hoffman_matrix hreg
  have htr_nonneg :
      0 ≤ ((G.adjMatrix ℝ - μ • (1 : Matrix V V ℝ) - (((k : ℝ) - μ) / n) • J) * B).trace :=
    posSemidef_trace_mul_nonneg hM_psd hpsd
  have hAB_tr : (G.adjMatrix ℝ * B).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, SimpleGraph.adjMatrix_mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    exact hadj v u (((G.mem_neighborFinset u v).mp hv).symm)
  have hJB_tr : (J * B).trace = ∑ u : V, ∑ v : V, B u v := by
    simp only [J, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, one_mul]
    exact Finset.sum_comm
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hAB_tr, htr, hJB_tr, mul_one, zero_sub] at htr_nonneg
  rw [le_div_iff₀ hdenom_pos]
  have hmul : 0 ≤ (-μ - ((k : ℝ) - μ) / n * ∑ u : V, ∑ v : V, B u v) * n :=
    mul_nonneg htr_nonneg hn_pos.le
  have hcalc : (-μ - ((k : ℝ) - μ) / n * ∑ u : V, ∑ v : V, B u v) * n =
      -n * μ - ((k : ℝ) - μ) * ∑ u : V, ∑ v : V, B u v := by
    have hn_ne : n ≠ 0 := hn_pos.ne'
    field_simp [hn_ne]
  linarith

/-- **Hoffman's ratio bound for the independence number**: if `G` is a nonempty finite `k`-regular
simple graph with `1 ≤ k` and `μ` is the least eigenvalue of its real symmetric adjacency
matrix, then `(G.indepNum : ℝ) ≤ -|V| * μ / (k - μ)`. -/
theorem indepNum_le_hoffman_ratio {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (G.indepNum : ℝ) ≤ -(Fintype.card V : ℝ) * μ / ((k : ℝ) - μ) :=
  (PaperLib.SimpleGraph.indepNum_le_lovaszTheta G).trans (G.lovaszTheta_le_hoffman_ratio hreg hk)

end HoffmanRatioBound

/-! ### Non-vacuity and concrete evaluations on `Fin 2` -/

section FinTwoWitnesses

/-- Positive witness on `Fin 2`: every simple graph on `Fin 2` admits a feasible matrix in
`lovaszThetaSet`, namely `(2 : ℝ)⁻¹ • 1`. -/
theorem exists_mem_lovaszThetaSet_fin_two (G : SimpleGraph (Fin 2)) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B ∈ G.lovaszThetaSet :=
  ⟨(2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ), by
    simpa [Fintype.card_fin] using G.card_inv_smul_one_mem_lovaszThetaSet⟩

/-- Negative witness on `Fin 2`: the zero matrix does not belong to `lovaszThetaSet`. -/
theorem exists_not_mem_lovaszThetaSet_fin_two (G : SimpleGraph (Fin 2)) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B ∉ G.lovaszThetaSet :=
  ⟨0, by simp [mem_lovaszThetaSet_iff]⟩

/-- Strict separation witness on `⊤ : SimpleGraph (Fin 2)`: `(2 : ℝ)⁻¹ • J` is positive
semidefinite of trace `1`, hence belongs to `(⊥ : SimpleGraph (Fin 2)).lovaszThetaSet`, but does
not belong to `(⊤ : SimpleGraph (Fin 2)).lovaszThetaSet`. -/
theorem half_allOnes_mem_bot_and_not_mem_top_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ))
    B ∈ (⊥ : SimpleGraph (Fin 2)).lovaszThetaSet ∧
      B ∉ (⊤ : SimpleGraph (Fin 2)).lovaszThetaSet := by
  intro B
  refine ⟨?_, ?_⟩
  · rw [mem_lovaszThetaSet_bot_iff]
    refine ⟨(TauCeti.posSemidef_const_one (R := ℝ) (α := Fin 2)).smul (by norm_num), ?_⟩
    simp [B, Matrix.trace]
  · rw [mem_lovaszThetaSet_iff]
    rintro ⟨_, _, hadj⟩
    have h01 : B 0 1 = 0 := hadj 0 1 (by decide)
    simp [B] at h01

/-- Exact evaluation on `Fin 2`: `lovaszTheta (⊤ : SimpleGraph (Fin 2)) = 1`. -/
theorem lovaszTheta_top_fin_two : lovaszTheta (⊤ : SimpleGraph (Fin 2)) = 1 :=
  lovaszTheta_top

/-- Exact evaluation on `Fin 2`: `lovaszTheta (⊥ : SimpleGraph (Fin 2)) = 2`. -/
theorem lovaszTheta_bot_fin_two : lovaszTheta (⊥ : SimpleGraph (Fin 2)) = 2 := by
  simp

end FinTwoWitnesses

end SimpleGraph
