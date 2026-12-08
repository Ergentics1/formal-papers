module

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.SimpleGraph.Energy

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Spectral Semidefinite Characterizations: Weighted Hoffman Ratio, Orthogonal Rank, and Half-Energy

This module develops spectral and semidefinite characterizations of finite simple graph invariants
on top of `PaperLib.Combinatorics.AssociationScheme.LovaszTheta` and
`PaperLib.Combinatorics.SimpleGraph.Energy`:

1. **Weighted adjacency space $\mathcal{W}(G)$** and extreme-eigenvalue Rayleigh quotient bounds.
2. **Block-rescaling certificate** for `Gᶜ.lovaszThetaSet`.
3. **Weighted Hoffman ratio characterization** of `lovaszTheta Gᶜ` for `G ≠ ⊥`.
4. **Complex orthogonal rank $\xi(G)$** (`HasOrthogonalRep`, `orthogonalRank`) and Lovász's bound
   `lovaszTheta Gᶜ ≤ (G.orthogonalRank : ℝ)`.
5. **Half-energy SDP characterization** of `G.energy / 2` over `0 ⪯ X ⪯ 1`.

## Main declarations

* `SimpleGraph.weightedAdjSet`, `SimpleGraph.weightedAdjSet_def`,
  `SimpleGraph.mem_weightedAdjSet_iff`, `SimpleGraph.zero_mem_weightedAdjSet`,
  `SimpleGraph.adjMatrix_mem_weightedAdjSet`, `SimpleGraph.weightedAdjSet_eq_singleton_zero_iff`,
  `SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero`,
  `SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec`,
  `SimpleGraph.eigenvalues₀_last_lt_zero_of_trace_eq_zero`,
  `SimpleGraph.eigenvalues₀_zero_pos_of_trace_eq_zero`.
* `SimpleGraph.exists_posSemidef_diag_one_quadForm_eq_of_mem_lovaszThetaSet_compl`,
  `SimpleGraph.one_add_maxEig_div_neg_minEig_le_lovaszTheta_compl`,
  `SimpleGraph.exists_weightedAdjSet_hoffman_ratio_eq_lovaszTheta_compl`,
  `SimpleGraph.lovaszTheta_compl_eq_sSup_hoffman_ratio`.
* `SimpleGraph.HasOrthogonalRep`, `SimpleGraph.hasOrthogonalRep_def`,
  `SimpleGraph.HasOrthogonalRep.mono`, `SimpleGraph.HasOrthogonalRep.anti`,
  `SimpleGraph.HasOrthogonalRep.congr`, `SimpleGraph.hasOrthogonalRep_zero_iff`,
  `SimpleGraph.HasOrthogonalRep.of_coloring`, `SimpleGraph.HasOrthogonalRep.of_colorable`,
  `SimpleGraph.exists_hasOrthogonalRep_card`, `SimpleGraph.orthogonalRank`,
  `SimpleGraph.orthogonalRank_def`, `SimpleGraph.hasOrthogonalRep_orthogonalRank`,
  `SimpleGraph.orthogonalRank_le_of_hasOrthogonalRep`, `SimpleGraph.orthogonalRank_le_iff`,
  `SimpleGraph.orthogonalRank_pos`, `SimpleGraph.orthogonalRank_le_card`,
  `SimpleGraph.orthogonalRank_mono`, `SimpleGraph.Iso.orthogonalRank_eq`,
  `SimpleGraph.orthogonalRank_le_chromaticNumber`,
  `SimpleGraph.lovaszTheta_compl_le_orthogonalRank`, `SimpleGraph.orthogonalRank_bot`,
  `SimpleGraph.orthogonalRank_top`.
* `SimpleGraph.trace_adjMatrix_mul_le_energy_div_two`,
  `SimpleGraph.exists_posSemidef_le_one_trace_adjMatrix_mul_eq_energy_div_two`,
  `SimpleGraph.energy_div_two_eq_sSup_trace_mul`.
* `SimpleGraph.orthogonalRank_top_fin_two`, `SimpleGraph.orthogonalRank_bot_fin_two`,
  `SimpleGraph.exists_ne_zero_mem_weightedAdjSet_top_fin_two`,
  `SimpleGraph.one_not_mem_weightedAdjSet_top_fin_two`,
  `SimpleGraph.adjMatrix_mem_weightedAdjSet_top_and_not_bot_fin_two`,
  `SimpleGraph.hasOrthogonalRep_two_and_not_one_top_fin_two`.
-/

@[expose] public section

open scoped Finset Matrix

namespace SimpleGraph

open PaperLib.SimpleGraph (lovaszTheta)

/-! ### 1. Weighted Adjacency Matrix Space and Extreme Eigenvalue Bounds -/

section WeightedAdjSet

variable {V : Type*}

/-- The space $\mathcal{W}(G)$ of real weighted adjacency matrices of a simple graph `G`:
symmetric real matrices with zero diagonal vanishing on non-edges of `G`. -/
def weightedAdjSet (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {W : Matrix V V ℝ | W.IsSymm ∧ (∀ u, W u u = 0) ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → W u v = 0}

/-- Definitional expansion of `SimpleGraph.weightedAdjSet`. -/
theorem weightedAdjSet_def (G : SimpleGraph V) :
    G.weightedAdjSet =
      {W : Matrix V V ℝ | W.IsSymm ∧ (∀ u, W u u = 0) ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → W u v = 0} :=
  rfl

/-- Membership characterization for `SimpleGraph.weightedAdjSet`. -/
@[simp, grind =]
theorem mem_weightedAdjSet_iff {G : SimpleGraph V} {W : Matrix V V ℝ} :
    W ∈ G.weightedAdjSet ↔
      W.IsSymm ∧ (∀ u, W u u = 0) ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → W u v = 0 :=
  Iff.rfl

/-- The zero matrix belongs to `G.weightedAdjSet` for every simple graph `G`. -/
theorem zero_mem_weightedAdjSet (G : SimpleGraph V) : (0 : Matrix V V ℝ) ∈ G.weightedAdjSet :=
  ⟨Matrix.isSymm_zero, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- The real adjacency matrix `G.adjMatrix ℝ` belongs to `G.weightedAdjSet`. -/
theorem adjMatrix_mem_weightedAdjSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℝ ∈ G.weightedAdjSet :=
  ⟨G.isSymm_adjMatrix, fun u ↦ by simp [adjMatrix_apply],
    fun u v _ hna ↦ by simp [adjMatrix_apply, hna]⟩

/-- A simple graph `G` is edgeless (`G = ⊥`) if and only if `G.weightedAdjSet = {0}`. -/
theorem weightedAdjSet_eq_singleton_zero_iff (G : SimpleGraph V) :
    G = ⊥ ↔ G.weightedAdjSet = {0} := by
  classical
  refine ⟨fun h ↦ h ▸ Set.ext fun W ↦ ?_, fun h ↦ ?_⟩
  · simp only [mem_weightedAdjSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hdiag, hoff⟩ ↦ Matrix.ext fun u v ↦ ?_,
      fun h0 ↦ h0 ▸ (⊥ : SimpleGraph V).zero_mem_weightedAdjSet⟩
    by_cases huv : u = v
    · exact huv ▸ hdiag u
    · exact hoff u v huv (by simp)
  · have hA : G.adjMatrix ℝ = 0 := by
      have hmem := G.adjMatrix_mem_weightedAdjSet; rwa [h, Set.mem_singleton_iff] at hmem
    ext u v; simp only [bot_adj, iff_false]; intro huv
    have h0 := congr_fun (congr_fun hA u) v; simp [adjMatrix_apply, huv] at h0

end WeightedAdjSet

section ExtremeEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dotProduct_mulVec_eq_sum_eigenvalues₀ {W : Matrix V V ℝ} (hW : W.IsSymm)
    (x : V → ℝ) :
    let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
    let b := hS.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
    x ⬝ᵥ (W *ᵥ x) = ∑ i : Fin (Fintype.card V),
        hW.isHermitian.eigenvalues₀ i * ‖b.repr (WithLp.toLp 2 x) i‖ ^ 2 ∧
      ∑ i : Fin (Fintype.card V), ‖b.repr (WithLp.toLp 2 x) i‖ ^ 2 = x ⬝ᵥ x := by
  intro hS b
  let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hinner : RCLike.re (inner ℝ (Matrix.toEuclideanLin W xL) xL) = x ⬝ᵥ (W *ᵥ x) := by
    simp [xL, PiLp.inner_apply, dotProduct]
  have hnorm : (∑ i : Fin (Fintype.card V), ‖b.repr xL i‖ ^ 2) = x ⬝ᵥ x := by
    have hb := b.sum_sq_norm_inner_right xL
    simp only [← b.repr_apply_apply] at hb
    rw [hb, PiLp.norm_sq_eq_of_L2]; simp [xL, dotProduct, Real.norm_eq_abs, sq]
  exact ⟨hinner.symm.trans (hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) xL), hnorm⟩

private lemma exists_unit_eigenvector_eigenvalues₀ {W : Matrix V V ℝ} (hW : W.IsSymm)
    (k : Fin (Fintype.card V)) :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ W *ᵥ u = hW.isHermitian.eigenvalues₀ k • u := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨(hW.isHermitian.eigenvectorBasis (e k)).ofLp, ?_, ?_⟩
  · have hsq := congrArg (· ^ 2) (hW.isHermitian.eigenvectorBasis.norm_eq_one (e k))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq; simpa only [dotProduct, sq] using hsq
  · have h := hW.isHermitian.mulVec_eigenvectorBasis (e k)
    rwa [hW.isHermitian.eigenvalues_apply_equivOfCardEq] at h

variable [Nonempty V]

/-- **Rayleigh quotient upper bound**: `x ⬝ᵥ (W *ᵥ x) ≤ λ₁(W) * (x ⬝ᵥ x)`. -/
theorem dotProduct_mulVec_le_eigenvalues₀_zero {W : Matrix V V ℝ} (hW : W.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ (W *ᵥ x) ≤ hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
  obtain ⟨hspec, hnorm⟩ := dotProduct_mulVec_eq_sum_eigenvalues₀ hW x
  rw [hspec, ← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hW.isHermitian.eigenvalues₀_antitone (Fin.zero_le i)) (sq_nonneg _)

/-- **Rayleigh quotient lower bound**: `λₙ(W) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W *ᵥ x)`. -/
theorem eigenvalues₀_last_le_dotProduct_mulVec {W : Matrix V V ℝ} (hW : W.IsSymm) (x : V → ℝ) :
    hW.isHermitian.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (x ⬝ᵥ x) ≤
      x ⬝ᵥ (W *ᵥ x) := by
  obtain ⟨hspec, hnorm⟩ := dotProduct_mulVec_eq_sum_eigenvalues₀ hW x
  rw [hspec, ← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right
      (hW.isHermitian.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.is_lt)) (sq_nonneg _)

/-- Any nonzero trace-zero real symmetric matrix on a nonempty finite type has `λₙ(W) < 0`. -/
theorem eigenvalues₀_last_lt_zero_of_trace_eq_zero {W : Matrix V V ℝ} (hW : W.IsSymm)
    (htr : W.trace = 0) (hWne : W ≠ 0) :
    hW.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  have hsum : (∑ i : V, hW.isHermitian.eigenvalues i) = 0 := by
    simpa [htr] using hW.isHermitian.trace_eq_sum_eigenvalues.symm
  by_contra! hnn
  exact hWne (hW.isHermitian.eigenvalues_eq_zero_iff.mp (funext fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hnn.trans
      (hW.isHermitian.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _)))).mp hsum i
      (Finset.mem_univ i)))

/-- Any nonzero trace-zero real symmetric matrix on a nonempty finite type has `0 < λ₁(W)`. -/
theorem eigenvalues₀_zero_pos_of_trace_eq_zero {W : Matrix V V ℝ} (hW : W.IsSymm)
    (htr : W.trace = 0) (hWne : W ≠ 0) :
    0 < hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hsum : (∑ i : V, -hW.isHermitian.eigenvalues i) = 0 := by
    rw [Finset.sum_neg_distrib, neg_eq_zero]
    simpa [htr] using hW.isHermitian.trace_eq_sum_eigenvalues.symm
  by_contra! hnp
  exact hWne (hW.isHermitian.eigenvalues_eq_zero_iff.mp (funext fun i ↦
    neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ neg_nonneg.mpr
      ((hW.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)).trans hnp)).mp hsum i
      (Finset.mem_univ i))))

end ExtremeEigenvalues

/-! ### 2. Block-Rescaling Certificate for `lovaszThetaSet` -/

section BlockRescaling

variable {V : Type*} [Fintype V]

/-- **Block-rescaling certificate**: for any `Y ∈ Gᶜ.lovaszThetaSet`, there exists a
positive-semidefinite matrix `C` with unit diagonal vanishing on non-edges of `G` such that
`∑ u, ∑ v, √(Y.diag u) * C u v * √(Y.diag v) = ∑ u, ∑ v, Y u v`. -/
theorem exists_posSemidef_diag_one_quadForm_eq_of_mem_lovaszThetaSet_compl
    {G : SimpleGraph V} {Y : Matrix V V ℝ} (hY : Y ∈ Gᶜ.lovaszThetaSet) :
    ∃ C : Matrix V V ℝ,
      C.PosSemidef ∧ (∀ u : V, C u u = 1) ∧ (∀ u v : V, u ≠ v → ¬ G.Adj u v → C u v = 0) ∧
      ∑ u : V, ∑ v : V, Real.sqrt (Y.diag u) * C u v * Real.sqrt (Y.diag v) =
        ∑ u : V, ∑ v : V, Y u v := by
  classical
  rcases hY with ⟨hY_psd, _, hY_adj⟩
  have hnn : ∀ u : V, 0 ≤ Y u u := fun _ ↦ hY_psd.diag_nonneg
  let d : V → ℝ := fun u ↦ if 0 < Y u u then (Real.sqrt (Y u u))⁻¹ else 0
  let e : V → ℝ := fun u ↦ if Y u u = 0 then 1 else 0
  let C : Matrix V V ℝ := Matrix.diagonal d * Y * Matrix.diagonal d + Matrix.diagonal e
  have hC_psd : C.PosSemidef := by
    have hD : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by rw [Matrix.diagonal_conjTranspose]; rfl
    have h1 : (Matrix.diagonal d * Y * Matrix.diagonal d).PosSemidef := by
      simpa only [hD] using hY_psd.conjTranspose_mul_mul_same (Matrix.diagonal d)
    exact h1.add (Matrix.PosSemidef.diagonal fun u ↦ by dsimp [e]; split_ifs <;> norm_num)
  have hC : ∀ u v : V, C u v = d u * Y u v * d v + (if u = v then e u else 0) := fun u v ↦ by
    simp [C, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
  refine ⟨C, hC_psd, fun u ↦ ?_, fun u v huv hna ↦ ?_,
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_⟩
  · rw [hC u u, ite_eq_left rfl]
    rcases (hnn u).eq_or_lt with h0 | hpos
    · simp [d, e, ← h0]
    · simp only [d, e, hpos, ↓reduceIte, hpos.ne', add_zero]
      rw [mul_assoc, mul_comm (Y u u), ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le,
        inv_mul_cancel₀ hpos.ne']
  · rw [hC u v, ite_eq_right huv, add_zero, hY_adj u v ⟨huv, hna⟩, mul_zero, zero_mul]
  · simp only [Matrix.diag_apply]
    rcases (hnn u).eq_or_lt with hu0 | hupos
    · simp [← hu0, hY_psd.eq_zero_of_apply_self_eq_zero_left hu0.symm]
    · rcases (hnn v).eq_or_lt with hv0 | hvpos
      · simp [← hv0, hY_psd.eq_zero_of_apply_self_eq_zero_right hv0.symm]
      · rw [hC u v]
        have heu : e u = 0 := by simp [e, hupos.ne']
        simp only [d, hupos, hvpos, ↓reduceIte, heu, ite_self, add_zero]
        field_simp [(Real.sqrt_pos.mpr hupos).ne', (Real.sqrt_pos.mpr hvpos).ne']

end BlockRescaling

/-! ### 3. Weighted Hoffman Ratio Characterization of $\vartheta(\overline{G})$ -/

section WeightedHoffman

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Weighted Hoffman ratio lower bound for $\vartheta(\overline{G})$**: for every nonzero
`W ∈ G.weightedAdjSet`, `1 + λ₁(W) / (-λₙ(W)) ≤ lovaszTheta Gᶜ`. -/
theorem one_add_maxEig_div_neg_minEig_le_lovaszTheta_compl {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) (hWne : W ≠ 0) :
    1 + hW.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
        (-hW.1.isHermitian.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤
      lovaszTheta Gᶜ := by
  rcases hW with ⟨hW_symm, hW_diag, hW_off⟩
  let lamMax : ℝ := hW_symm.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let lamMin : ℝ := hW_symm.isHermitian.eigenvalues₀
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmin_lt : lamMin < 0 := eigenvalues₀_last_lt_zero_of_trace_eq_zero hW_symm
    (Finset.sum_eq_zero fun u _ ↦ hW_diag u) hWne
  obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_eigenvector_eigenvalues₀ hW_symm ⟨0, Fintype.card_pos⟩
  let Y : Matrix V V ℝ := (1 : Matrix V V ℝ) + (-lamMin)⁻¹ • W
  have hY_psd : Y.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.add (hW_symm.isHermitian.smul (IsSelfAdjoint.all _))) fun x ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left
      (eigenvalues₀_last_le_dotProduct_mulVec hW_symm x) (inv_nonneg.mpr (neg_pos.mpr hmin_lt).le)
    have hcancel : (-lamMin)⁻¹ * (lamMin * (x ⬝ᵥ x)) = -(x ⬝ᵥ x) := by
      rw [← mul_assoc, inv_neg, neg_mul, inv_mul_cancel₀ hmin_lt.ne, neg_one_mul]
    simp only [Y, star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
  let X : Matrix V V ℝ := Matrix.diagonal u * Y * Matrix.diagonal u
  have hX_mem : X ∈ Gᶜ.lovaszThetaSet := by
    refine ⟨?_, ?_, fun i j ⟨hne, hna⟩ ↦ by
      simp [X, Y, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.one_apply_ne hne,
        hW_off i j hne hna]⟩
    · have hD : (Matrix.diagonal u)ᴴ = Matrix.diagonal u := by
        rw [Matrix.diagonal_conjTranspose]; rfl
      simpa only [X, hD] using hY_psd.conjTranspose_mul_mul_same (Matrix.diagonal u)
    · simpa only [X, Y, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, hW_diag, smul_zero, add_zero,
        mul_one, dotProduct] using hu_norm
  have hX_sum : (∑ i : V, ∑ j : V, X i j) = 1 + lamMax / (-lamMin) := by
    have hquad : (∑ i : V, ∑ j : V, X i j) = u ⬝ᵥ (Y *ᵥ u) := by
      simp only [X, Matrix.diagonal_mul, Matrix.mul_diagonal, dotProduct, Matrix.mulVec,
        Finset.mul_sum, mul_assoc]
    rw [hquad]
    simp only [Y, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hu_eig, hu_norm, mul_one, div_eq_inv_mul, lamMax]
  exact hX_sum ▸ sum_le_lovaszTheta hX_mem

/-- **Attainment in the weighted Hoffman characterization**: whenever `G ≠ ⊥`, there exists a
nonzero `W ∈ G.weightedAdjSet` attaining `1 + λ₁(W) / (-λₙ(W)) = lovaszTheta Gᶜ`. -/
theorem exists_weightedAdjSet_hoffman_ratio_eq_lovaszTheta_compl {G : SimpleGraph V}
    (hG : G ≠ ⊥) :
    ∃ (W : Matrix V V ℝ) (hW : W ∈ G.weightedAdjSet), W ≠ 0 ∧
      1 + hW.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
          (-hW.1.isHermitian.eigenvalues₀
            ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) =
        lovaszTheta Gᶜ := by
  have htheta_ge_two : (2 : ℝ) ≤ lovaszTheta Gᶜ := by
    obtain ⟨a, b, hab⟩ : ∃ a b : V, G.Adj a b := by
      by_contra hno; push Not at hno; exact hG (by ext a b; simp [hno a b])
    have hclq : G.IsClique ({a, b} : Finset V) := fun x hx y hy hxy ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hab
      · exact hab.symm
      · exact (hxy rfl).elim
    have h2 : 2 ≤ G.cliqueNum := (Finset.card_pair (G.ne_of_adj hab)) ▸ hclq.card_le_cliqueNum
    exact (Nat.cast_le.mpr h2).trans G.cliqueNum_le_lovaszTheta_compl
  obtain ⟨Y, hY_mem, hY_sum⟩ := Gᶜ.exists_mem_lovaszThetaSet_eq_lovaszTheta
  obtain ⟨C, hC_psd, hC_diag, hC_zero, hC_quad⟩ :=
    exists_posSemidef_diag_one_quadForm_eq_of_mem_lovaszThetaSet_compl hY_mem
  let W : Matrix V V ℝ := C - (1 : Matrix V V ℝ)
  have hW_mem : W ∈ G.weightedAdjSet :=
    ⟨(Matrix.isHermitian_iff_isSymm.mp hC_psd.isHermitian).sub Matrix.isSymm_one,
      fun u ↦ by simp [W, hC_diag u],
      fun u v huv hna ↦ by simp [W, hC_zero u v huv hna, Matrix.one_apply_ne huv]⟩
  let x : V → ℝ := fun u ↦ Real.sqrt (Y.diag u)
  have hx_norm : x ⬝ᵥ x = 1 :=
    (Finset.sum_congr rfl fun _ _ ↦ Real.mul_self_sqrt hY_mem.1.diag_nonneg).trans hY_mem.2.1
  have hx_W : x ⬝ᵥ (W *ᵥ x) = lovaszTheta Gᶜ - 1 := by
    have hx_C : x ⬝ᵥ (C *ᵥ x) = lovaszTheta Gᶜ := by
      rw [← hY_sum, ← hC_quad]; simp only [x, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    simp only [W, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hx_C, hx_norm]
  have hWne : W ≠ 0 := fun h0 ↦ by rw [h0, Matrix.zero_mulVec, dotProduct_zero] at hx_W; linarith
  let lamMax : ℝ := hW_mem.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let lamMin : ℝ := hW_mem.1.isHermitian.eigenvalues₀
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlamMax_ge : lovaszTheta Gᶜ - 1 ≤ lamMax := by
    have hray := dotProduct_mulVec_le_eigenvalues₀_zero hW_mem.1 x
    rwa [hx_W, hx_norm, mul_one] at hray
  have hlamMin_ge : -1 ≤ lamMin := by
    obtain ⟨z, hz_norm, hz_eig⟩ := exists_unit_eigenvector_eigenvalues₀ hW_mem.1
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hC_nn : 0 ≤ z ⬝ᵥ (C *ᵥ z) := by simpa using hC_psd.dotProduct_mulVec_nonneg z
    rw [show C = W + (1 : Matrix V V ℝ) by simp [W], Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_add, hz_eig, dotProduct_smul, smul_eq_mul, hz_norm, mul_one] at hC_nn; linarith
  have hneg_pos : 0 < -lamMin := neg_pos.mpr (eigenvalues₀_last_lt_zero_of_trace_eq_zero hW_mem.1
    (Finset.sum_eq_zero fun u _ ↦ hW_mem.2.1 u) hWne)
  have hge : lovaszTheta Gᶜ ≤ 1 + lamMax / (-lamMin) := by
    have hdiv : lovaszTheta Gᶜ - 1 ≤ lamMax / (-lamMin) := by
      rw [le_div_iff₀ hneg_pos]
      have := mul_le_mul_of_nonneg_left (show -lamMin ≤ 1 by linarith)
        (show 0 ≤ lovaszTheta Gᶜ - 1 by linarith)
      linarith
    linarith
  exact ⟨W, hW_mem, hWne, le_antisymm
    (one_add_maxEig_div_neg_minEig_le_lovaszTheta_compl hW_mem hWne) hge⟩

/-- **Weighted Hoffman ratio characterization of $\vartheta(\overline{G})$**: whenever `G ≠ ⊥`,
`lovaszTheta Gᶜ` equals the supremum of `1 + λ₁(W) / (-λₙ(W))` over nonzero
`W ∈ G.weightedAdjSet`. -/
theorem lovaszTheta_compl_eq_sSup_hoffman_ratio {G : SimpleGraph V} (hG : G ≠ ⊥) :
    lovaszTheta Gᶜ =
      sSup {r : ℝ | ∃ (W : Matrix V V ℝ) (hW : W ∈ G.weightedAdjSet), W ≠ 0 ∧
        r = 1 + hW.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
          (-hW.1.isHermitian.eigenvalues₀
            ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)} := by
  obtain ⟨W₀, hW₀, hW₀_ne, hW₀_eq⟩ := exists_weightedAdjSet_hoffman_ratio_eq_lovaszTheta_compl hG
  refine le_antisymm
    (le_csSup ⟨lovaszTheta Gᶜ, fun _ ⟨_, hW, hWne, hr⟩ ↦
      hr ▸ one_add_maxEig_div_neg_minEig_le_lovaszTheta_compl hW hWne⟩
      ⟨W₀, hW₀, hW₀_ne, hW₀_eq.symm⟩)
    (csSup_le ⟨_, ⟨W₀, hW₀, hW₀_ne, rfl⟩⟩ fun _ ⟨_, hW, hWne, hr⟩ ↦
      hr ▸ one_add_maxEig_div_neg_minEig_le_lovaszTheta_compl hW hWne)

end WeightedHoffman

/-! ### 4. Complex Orthogonal Rank and Lovász's Orthogonal Rank Bound -/

section OrthogonalRank

variable {V : Type*}

/-- A simple graph `G` has a **`d`-dimensional complex orthogonal representation** if each vertex
maps to a nonzero vector in `ℂ^d` with adjacent vertices orthogonal. -/
def HasOrthogonalRep (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ f : V → Fin d → ℂ, (∀ u, f u ≠ 0) ∧ ∀ u v, G.Adj u v → ∑ k : Fin d, star (f u k) * f v k = 0

/-- Definitional expansion of `SimpleGraph.HasOrthogonalRep`. -/
theorem hasOrthogonalRep_def (G : SimpleGraph V) (d : ℕ) :
    G.HasOrthogonalRep d ↔ ∃ f : V → Fin d → ℂ,
      (∀ u, f u ≠ 0) ∧ ∀ u v, G.Adj u v → ∑ k : Fin d, star (f u k) * f v k = 0 :=
  Iff.rfl

/-- Orthogonal representability is monotone in the ambient dimension `d`. -/
theorem HasOrthogonalRep.mono {G : SimpleGraph V} {d d' : ℕ} (h : G.HasOrthogonalRep d)
    (hle : d ≤ d') : G.HasOrthogonalRep d' := by
  obtain ⟨f, hne, horth⟩ := h
  let g : V → Fin d' → ℂ := fun u k ↦ if hk : k.val < d then f u ⟨k.val, hk⟩ else 0
  refine ⟨g, fun u hg ↦ hne u (funext fun k ↦ by
    simpa [g, k.isLt] using congr_fun hg (Fin.castLE hle k)), fun u v huv ↦ ?_⟩
  have hfilt : (∑ k : Fin d', star (g u k) * g v k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin d' ↦ k.val < d), star (g u k) * g v k := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.val < d <;> simp [g, hk]
  rw [hfilt, ← horth u v huv]
  exact (Finset.sum_bij (fun (k : Fin d) _ ↦ Fin.castLE hle k) (fun k _ ↦ by simp [k.isLt])
    (fun _ _ _ _ h ↦ Fin.castLE_injective hle h)
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ ↦ by simp [g, k.isLt])).symm

/-- Adding edges shrinks the set of available orthogonal representations. -/
theorem HasOrthogonalRep.anti {G H : SimpleGraph V} {d : ℕ} (h : H.HasOrthogonalRep d)
    (hle : G ≤ H) : G.HasOrthogonalRep d :=
  let ⟨f, hne, horth⟩ := h; ⟨f, hne, fun u v huv ↦ horth u v (hle huv)⟩

/-- Graph isomorphisms preserve `d`-dimensional complex orthogonal representability. -/
theorem HasOrthogonalRep.congr {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (e : G ≃g H) : G.HasOrthogonalRep d ↔ H.HasOrthogonalRep d :=
  ⟨fun ⟨f, hne, horth⟩ ↦ ⟨fun w ↦ f (e.symm w), fun w ↦ hne (e.symm w),
      fun _ _ huv ↦ horth _ _ (e.symm.map_rel_iff.mpr huv)⟩,
   fun ⟨f, hne, horth⟩ ↦ ⟨fun v ↦ f (e v), fun v ↦ hne (e v),
      fun _ _ huv ↦ horth _ _ (e.map_rel_iff.mpr huv)⟩⟩

/-- A simple graph admits a `0`-dimensional orthogonal representation iff `IsEmpty V`. -/
@[simp]
theorem hasOrthogonalRep_zero_iff (G : SimpleGraph V) : G.HasOrthogonalRep 0 ↔ IsEmpty V :=
  ⟨fun ⟨_, hne, _⟩ ↦ ⟨fun u ↦ hne u (funext fun k ↦ Fin.elim0 k)⟩,
   fun _ ↦ ⟨fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩⟩

/-- Every proper `d`-coloring yields a `d`-dimensional complex orthogonal representation. -/
theorem HasOrthogonalRep.of_coloring {G : SimpleGraph V} {d : ℕ} (C : G.Coloring (Fin d)) :
    G.HasOrthogonalRep d := by
  refine ⟨fun u ↦ Pi.single (C u) (1 : ℂ), fun u h0 ↦ by simpa using congr_fun h0 (C u),
    fun u v huv ↦ Finset.sum_eq_zero fun k _ ↦ ?_⟩
  by_cases hku : k = C u
  · subst hku; simp [(C.valid huv).symm]
  · simp [Pi.single_apply, hku]

/-- Every `d`-colorable simple graph admits a `d`-dimensional complex orthogonal representation. -/
theorem HasOrthogonalRep.of_colorable {G : SimpleGraph V} {d : ℕ} (hc : G.Colorable d) :
    G.HasOrthogonalRep d :=
  let ⟨C⟩ := hc; HasOrthogonalRep.of_coloring C

/-- Every finite simple graph `G` satisfies `G.HasOrthogonalRep (Fintype.card V)`. -/
theorem exists_hasOrthogonalRep_card [Fintype V] (G : SimpleGraph V) :
    G.HasOrthogonalRep (Fintype.card V) :=
  HasOrthogonalRep.of_colorable G.colorable_of_fintype

/-- The **complex orthogonal rank** $\xi(G)$ of a finite simple graph `G`: the smallest dimension
`d : ℕ` with `G.HasOrthogonalRep d`. -/
noncomputable def orthogonalRank [Fintype V] (G : SimpleGraph V) : ℕ :=
  @Nat.find _ (Classical.decPred _) ⟨Fintype.card V, G.exists_hasOrthogonalRep_card⟩

/-- Definitional expansion of `SimpleGraph.orthogonalRank`. -/
theorem orthogonalRank_def [Fintype V] (G : SimpleGraph V) :
    G.orthogonalRank =
      @Nat.find _ (Classical.decPred _) ⟨Fintype.card V, G.exists_hasOrthogonalRep_card⟩ :=
  rfl

/-- Every finite simple graph `G` admits an orthogonal representation in dimension
`G.orthogonalRank`. -/
theorem hasOrthogonalRep_orthogonalRank [Fintype V] (G : SimpleGraph V) :
    G.HasOrthogonalRep G.orthogonalRank :=
  @Nat.find_spec _ (Classical.decPred _) ⟨Fintype.card V, G.exists_hasOrthogonalRep_card⟩

/-- If `G.HasOrthogonalRep d`, then `G.orthogonalRank ≤ d`. -/
theorem orthogonalRank_le_of_hasOrthogonalRep [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : G.HasOrthogonalRep d) : G.orthogonalRank ≤ d :=
  @Nat.find_min' _ (Classical.decPred _) ⟨Fintype.card V, G.exists_hasOrthogonalRep_card⟩ d h

/-- Upper bound equivalence for `G.orthogonalRank`. -/
theorem orthogonalRank_le_iff [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    G.orthogonalRank ≤ d ↔ G.HasOrthogonalRep d :=
  ⟨fun hle ↦ G.hasOrthogonalRep_orthogonalRank.mono hle, orthogonalRank_le_of_hasOrthogonalRep⟩

/-- Every finite simple graph on a nonempty vertex set has strictly positive orthogonal rank. -/
theorem orthogonalRank_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) : 0 < G.orthogonalRank := by
  by_contra h0
  exact not_isEmpty_of_nonempty V ((hasOrthogonalRep_zero_iff G).mp
    ((Nat.eq_zero_of_not_pos h0) ▸ G.hasOrthogonalRep_orthogonalRank))

/-- The complex orthogonal rank of any finite simple graph is at most `Fintype.card V`. -/
theorem orthogonalRank_le_card [Fintype V] (G : SimpleGraph V) :
    G.orthogonalRank ≤ Fintype.card V :=
  orthogonalRank_le_of_hasOrthogonalRep G.exists_hasOrthogonalRep_card

/-- Complex orthogonal rank is monotone under subgraph inclusion. -/
@[gcongr]
theorem orthogonalRank_mono [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.orthogonalRank ≤ H.orthogonalRank :=
  orthogonalRank_le_of_hasOrthogonalRep (H.hasOrthogonalRep_orthogonalRank.anti h)

/-- Isomorphic finite simple graphs have equal complex orthogonal rank. -/
theorem Iso.orthogonalRank_eq [Fintype V] {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.orthogonalRank = H.orthogonalRank :=
  le_antisymm
    (orthogonalRank_le_of_hasOrthogonalRep
      ((HasOrthogonalRep.congr e).mpr H.hasOrthogonalRep_orthogonalRank))
    (orthogonalRank_le_of_hasOrthogonalRep
      ((HasOrthogonalRep.congr e).mp G.hasOrthogonalRep_orthogonalRank))

/-- The complex orthogonal rank is bounded above by the chromatic number. -/
theorem orthogonalRank_le_chromaticNumber [Fintype V] (G : SimpleGraph V) :
    G.orthogonalRank ≤ G.chromaticNumber.toNat :=
  orthogonalRank_le_of_hasOrthogonalRep
    (HasOrthogonalRep.of_colorable G.colorable_chromaticNumber_of_fintype)

private lemma trace_mul_nonneg_of_posSemidef [Fintype V] {M B : Matrix V V ℝ}
    (hM : M.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (M * B).trace := by
  classical
  let U : Matrix V V ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  have hB_eq : B = U * Matrix.diagonal hB.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hB.isHermitian.spectral_theorem
  rw [hB_eq, ← Matrix.mul_assoc M, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hM.conjTranspose_mul_mul_same U).diag_nonneg (hB.eigenvalues_nonneg i)

private lemma zero_le_dim_mul_gramSq_sub_sq [Fintype V] {d : ℕ} (hd : 0 < d)
    (v : V → Fin d → ℂ) (hv : ∀ u : V, ∑ k : Fin d, starRingEnd ℂ (v u k) * v u k = 1)
    (z : V → ℝ) :
    0 ≤ (d : ℝ) * (∑ u : V, ∑ w : V,
        z u * z w * Complex.normSq (∑ k : Fin d, starRingEnd ℂ (v u k) * v w k)) -
      (∑ u : V, z u) ^ 2 := by
  let P : V → Matrix (Fin d) (Fin d) ℂ := fun u ↦ Matrix.of fun i j ↦ v u i * starRingEnd ℂ (v u j)
  let s : ℝ := ∑ u : V, z u
  let S : Matrix (Fin d) (Fin d) ℂ := ∑ u : V, (z u : ℂ) • P u
  let A : Matrix (Fin d) (Fin d) ℂ := (d : ℂ) • S - (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hP_tr : ∀ u : V, (P u).trace = 1 := fun u ↦ by
    simpa only [P, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, mul_comm] using hv u
  have hP_mul : ∀ u w : V,
      (P u * P w).trace = (Complex.normSq (∑ k : Fin d, starRingEnd ℂ (v u k) * v w k) : ℂ) := by
    intro u w
    have hfac : (P u * P w).trace = (∑ i : Fin d, starRingEnd ℂ (v w i) * v u i) *
        (∑ j : Fin d, starRingEnd ℂ (v u j) * v w j) := by
      simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hconj : (∑ i : Fin d, starRingEnd ℂ (v w i) * v u i) =
        starRingEnd ℂ (∑ i : Fin d, starRingEnd ℂ (v u i) * v w i) := by simp [map_sum, mul_comm]
    rw [hfac, hconj, mul_comm, Complex.mul_conj]
  have hS_tr : S.trace = (s : ℂ) := by
    simp only [S, Matrix.trace_sum, Matrix.trace_smul, hP_tr, smul_eq_mul, mul_one, s,
      Complex.ofReal_sum]
  have hS_sq : (S * S).trace = ∑ u : V, ∑ w : V, (z u : ℂ) * (z w : ℂ) *
      (Complex.normSq (∑ k : Fin d, starRingEnd ℂ (v u k) * v w k) : ℂ) := by
    simp only [S, Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, hP_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hA_herm : A.IsHermitian := by
    have hS_herm : S.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      congr 1; ext i j; simp [P, mul_comm]
    exact (hS_herm.smul (by simp [IsSelfAdjoint])).sub
      (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hAA_lhs : (A * A).trace = ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (A i j) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = starRingEnd ℂ (A i j) := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using
        (congr_fun (congr_fun hA_herm.eq j) i).symm
    rw [hij, Complex.mul_conj]
  have hAA_rhs : (A * A).trace = (((d : ℝ) * ((d : ℝ) * (∑ u : V, ∑ w : V,
      z u * z w * Complex.normSq (∑ k : Fin d, starRingEnd ℂ (v u k) * v w k)) - s ^ 2) : ℝ) :
      ℂ) := by
    have hmul : A * A = ((d : ℂ) ^ 2) • (S * S) - ((d : ℂ) * (s : ℂ)) • S -
        ((d : ℂ) * (s : ℂ)) • S + ((s : ℂ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, sq]; module
    rw [hmul]; simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, hS_sq, hS_tr, smul_eq_mul]; push_cast; ring
  have hre := congrArg Complex.re (hAA_lhs.symm.trans hAA_rhs)
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  exact nonneg_of_mul_nonneg_right
    (hre ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    (Nat.cast_pos.mpr hd)

/-- **Lovász orthogonal rank bound**: for every finite simple graph `G`,
`lovaszTheta Gᶜ ≤ (G.orthogonalRank : ℝ)`. -/
theorem lovaszTheta_compl_le_orthogonalRank [Fintype V] (G : SimpleGraph V) :
    lovaszTheta Gᶜ ≤ (G.orthogonalRank : ℝ) := by
  classical
  by_cases hV : IsEmpty V
  · have hemp : Gᶜ.lovaszThetaSet = ∅ := Set.ext fun B ↦ by
      simp only [mem_lovaszThetaSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ htr; have h0 : B.trace = 0 := by simp [Matrix.trace]
      linarith
    rw [lovaszTheta_def, hemp, Set.image_empty, Real.sSup_empty]; exact Nat.cast_nonneg _
  · have : Nonempty V := not_isEmpty_iff.mp hV
    set d : ℕ := G.orthogonalRank
    obtain ⟨f, hf_ne, hf_orth⟩ := G.hasOrthogonalRep_orthogonalRank
    let nrm : V → ℝ := fun u ↦ Real.sqrt (∑ k : Fin d, Complex.normSq (f u k))
    have hnrm_pos : ∀ u : V, 0 < nrm u := fun u ↦ Real.sqrt_pos.mpr (by
      obtain ⟨k₀, hk₀⟩ : ∃ k : Fin d, f u k ≠ 0 := by
        by_contra hall; push Not at hall; exact hf_ne u (funext hall)
      exact lt_of_lt_of_le (Complex.normSq_pos.mpr hk₀)
        (Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ k₀)))
    let v : V → Fin d → ℂ := fun u k ↦ (nrm u : ℂ)⁻¹ * f u k
    have hv_unit : ∀ u : V, ∑ k : Fin d, starRingEnd ℂ (v u k) * v u k = 1 := fun u ↦ by
      have hsum : (∑ k : Fin d, starRingEnd ℂ (v u k) * v u k) =
          (((nrm u)⁻¹ ^ 2 * ∑ k : Fin d, Complex.normSq (f u k) : ℝ) : ℂ) := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hns : (Complex.normSq (f u k) : ℂ) = starRingEnd ℂ (f u k) * f u k := by
          rw [mul_comm, Complex.mul_conj]
        simp only [v, map_mul, map_inv₀, Complex.conj_ofReal, hns, sq]; ring
      rw [hsum, ← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg (f u _)),
        show (nrm u)⁻¹ ^ 2 * nrm u ^ 2 = 1 by field_simp [(hnrm_pos u).ne'], Complex.ofReal_one]
    have hv_orth : ∀ u w : V, G.Adj u w → ∑ k : Fin d, starRingEnd ℂ (v u k) * v w k = 0 := by
      intro u w huw
      have hfac : (∑ k : Fin d, starRingEnd ℂ (v u k) * v w k) =
          (nrm u : ℂ)⁻¹ * (nrm w : ℂ)⁻¹ * ∑ k : Fin d, star (f u k) * f w k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [v, map_mul, map_inv₀, Complex.conj_ofReal, Complex.star_def]; ring
      rw [hfac, hf_orth u w huw, mul_zero]
    let K : Matrix V V ℝ := Matrix.of fun u w ↦
      Complex.normSq (∑ k : Fin d, starRingEnd ℂ (v u k) * v w k)
    let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    have hM_psd : ((d : ℝ) • K - J).PosSemidef := by
      have hK_symm : K.IsSymm := Matrix.IsSymm.ext fun u w ↦ by
        simp only [K, Matrix.of_apply]
        have hconj : (∑ k : Fin d, starRingEnd ℂ (v w k) * v u k) =
            starRingEnd ℂ (∑ k : Fin d, starRingEnd ℂ (v u k) * v w k) := by
          simp [map_sum, mul_comm]
        rw [hconj, Complex.normSq_conj]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((hK_symm.isHermitian.smul (IsSelfAdjoint.all _)).sub
          (Matrix.IsSymm.ext fun _ _ ↦ rfl : J.IsSymm).isHermitian) fun z ↦ ?_
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      have hK_q : z ⬝ᵥ (K *ᵥ z) = ∑ u : V, ∑ w : V, z u * z w * K u w := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hJ_q : z ⬝ᵥ (J *ᵥ z) = (∑ u : V, z u) ^ 2 := by
        simp only [J, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
      rw [hK_q, hJ_q]; exact zero_le_dim_mul_gramSq_sub_sq G.orthogonalRank_pos v hv_unit z
    rw [lovaszTheta_le_iff]
    rintro X ⟨hX_psd, hX_tr, hX_adj⟩
    have htr_nn : 0 ≤ (((d : ℝ) • K - J) * X).trace :=
      trace_mul_nonneg_of_posSemidef hM_psd hX_psd
    have hKX : (K * X).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have hrow : ∀ u : V, (∑ w : V, K u w * X w u) = X u u := fun u ↦ by
        rw [Finset.sum_eq_single u]
        · simp [K, hv_unit u]
        · intro w _ hwu
          by_cases hadj : G.Adj u w
          · simp [K, hv_orth u w hadj]
          · rw [hX_adj w u ⟨hwu, fun h ↦ hadj h.symm⟩, mul_zero]
        · intro hu; exact (hu (Finset.mem_univ u)).elim
      simpa [Matrix.trace, Matrix.diag_apply, hrow] using hX_tr
    have hJX : (J * X).trace = ∑ u : V, ∑ w : V, X u w := by
      simp only [J, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, one_mul]
      exact Finset.sum_comm
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, hKX, hJX, mul_one] at htr_nn; linarith

/-- On any nonempty finite vertex set, the edgeless graph `⊥` has orthogonal rank `1`. -/
@[simp]
theorem orthogonalRank_bot [Fintype V] [Nonempty V] : (⊥ : SimpleGraph V).orthogonalRank = 1 :=
  le_antisymm (orthogonalRank_le_of_hasOrthogonalRep
    ⟨fun _ _ ↦ 1, fun _ h0 ↦ by simpa using congr_fun h0 0, fun _ _ h ↦ by simp at h⟩)
    (⊥ : SimpleGraph V).orthogonalRank_pos

/-- On any finite vertex set `V`, the complete graph `⊤` has orthogonal rank `Fintype.card V`. -/
@[simp]
theorem orthogonalRank_top [Fintype V] :
    (⊤ : SimpleGraph V).orthogonalRank = Fintype.card V := by
  by_cases hV : IsEmpty V
  · have hle := (⊤ : SimpleGraph V).orthogonalRank_le_card
    simp only [Fintype.card_eq_zero] at hle ⊢; exact Nat.le_zero.mp hle
  · have : Nonempty V := not_isEmpty_iff.mp hV
    refine le_antisymm (⊤ : SimpleGraph V).orthogonalRank_le_card ?_
    have hlov := (⊤ : SimpleGraph V).lovaszTheta_compl_le_orthogonalRank
    rw [compl_top, lovaszTheta_bot] at hlov; exact_mod_cast hlov

end OrthogonalRank

/-! ### 5. Half-Energy Semidefinite Characterization -/

section HalfEnergySDP

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma energy_div_two_eq_sum_max_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy / 2 = ∑ v : V, max (G.isHermitian_adjMatrix_real.eigenvalues v) 0 := by
  let hA := G.isHermitian_adjMatrix_real
  have hE : G.energy = ∑ v : V, |hA.eigenvalues v| := by
    rw [energy_def]
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ by rw [adjEigenvalues_def, hA.eigenvalues_apply_equivOfCardEq]
  have htr : ∑ v : V, hA.eigenvalues v = 0 := by
    simpa [G.trace_adjMatrix ℝ] using hA.trace_eq_sum_eigenvalues.symm
  have hmax : ∀ x : ℝ, max x 0 = (|x| + x) / 2 := fun x ↦ by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, abs_of_nonpos hx]; ring
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  simp_rw [hmax, ← Finset.sum_div, Finset.sum_add_distrib, ← hE, htr, add_zero]

private lemma adjMatrix_spectral_decomposition (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℝ = (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal G.isHermitian_adjMatrix_real.eigenvalues *
        (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ)ᴴ ∧
      (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ) *
        (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ)ᴴ = 1 ∧
      (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ)ᴴ *
        (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ) = 1 :=
  ⟨by simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using G.isHermitian_adjMatrix_real.spectral_theorem,
   by simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp G.isHermitian_adjMatrix_real.eigenvectorUnitary.2,
   by simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp G.isHermitian_adjMatrix_real.eigenvectorUnitary.2⟩

/-- **Half-energy SDP upper bound**: for every matrix `X` satisfying `0 ⪯ X ⪯ 1`,
`(G.adjMatrix ℝ * X).trace ≤ G.energy / 2`. -/
theorem trace_adjMatrix_mul_le_energy_div_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {X : Matrix V V ℝ} (hX₀ : X.PosSemidef) (hX₁ : (1 - X).PosSemidef) :
    (G.adjMatrix ℝ * X).trace ≤ G.energy / 2 := by
  let U : Matrix V V ℝ := (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ)
  obtain ⟨hA_eq, _, hU_mul⟩ := G.adjMatrix_spectral_decomposition
  let Y : Matrix V V ℝ := Uᴴ * X * U
  have hY₀ : Y.PosSemidef := hX₀.conjTranspose_mul_mul_same U
  have hY₁ : (1 - Y).PosSemidef := by
    rw [show 1 - Y = Uᴴ * (1 - X) * U by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul]]
    exact hX₁.conjTranspose_mul_mul_same U
  have htr_eq : (G.adjMatrix ℝ * X).trace =
      ∑ v : V, G.isHermitian_adjMatrix_real.eigenvalues v * Y v v := by
    conv_lhs => rw [hA_eq]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
    simp only [Y, U, Matrix.mul_assoc, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [htr_eq, energy_div_two_eq_sum_max_zero]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have h1 : Y v v ≤ 1 := by
    have hnn : 0 ≤ (1 - Y) v v := hY₁.diag_nonneg
    simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hnn; linarith
  rcases le_total (G.isHermitian_adjMatrix_real.eigenvalues v) 0 with hv | hv
  · exact (mul_nonpos_of_nonpos_of_nonneg hv hY₀.diag_nonneg).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_right hv h1).trans (le_max_left _ _)

/-- **Half-energy SDP attainment**: there exists `X` with `0 ⪯ X ⪯ 1` attaining
`(G.adjMatrix ℝ * X).trace = G.energy / 2`. -/
theorem exists_posSemidef_le_one_trace_adjMatrix_mul_eq_energy_div_two (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ X : Matrix V V ℝ,
      X.PosSemidef ∧ (1 - X).PosSemidef ∧ (G.adjMatrix ℝ * X).trace = G.energy / 2 := by
  classical
  let U : Matrix V V ℝ := (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ)
  obtain ⟨hA_eq, hU_mul, hU_mul'⟩ := G.adjMatrix_spectral_decomposition
  let d : V → ℝ := fun v ↦ if 0 ≤ G.isHermitian_adjMatrix_real.eigenvalues v then 1 else 0
  let X : Matrix V V ℝ := U * Matrix.diagonal d * Uᴴ
  have hX₀ : X.PosSemidef := by
    simpa [X] using (Matrix.PosSemidef.diagonal fun v ↦ by
      dsimp [d]; split_ifs <;> norm_num).conjTranspose_mul_mul_same Uᴴ
  have hX₁ : (1 - X).PosSemidef := by
    have hdiag : (Matrix.diagonal fun v ↦ 1 - d v) = (1 : Matrix V V ℝ) - Matrix.diagonal d := by
      ext u v; by_cases huv : u = v <;> simp [huv]
    rw [show 1 - X = U * Matrix.diagonal (fun v ↦ 1 - d v) * Uᴴ by
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul]]
    simpa using (Matrix.PosSemidef.diagonal fun v ↦ by
      dsimp [d]; split_ifs <;> norm_num).conjTranspose_mul_mul_same Uᴴ
  refine ⟨X, hX₀, hX₁, ?_⟩
  have hAX : G.adjMatrix ℝ * X =
      U * (Matrix.diagonal G.isHermitian_adjMatrix_real.eigenvalues * Matrix.diagonal d) * Uᴴ := by
    conv_lhs => rw [hA_eq]
    calc U * Matrix.diagonal G.isHermitian_adjMatrix_real.eigenvalues * Uᴴ * X
        = U * Matrix.diagonal G.isHermitian_adjMatrix_real.eigenvalues * (Uᴴ * U) *
            Matrix.diagonal d * Uᴴ := by simp only [X, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal G.isHermitian_adjMatrix_real.eigenvalues *
            Matrix.diagonal d) * Uᴴ := by rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hAX, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, energy_div_two_eq_sum_max_zero]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp [d]; split_ifs with hv
  · rw [mul_one, max_eq_left hv]
  · rw [mul_zero, max_eq_right (le_of_not_ge hv)]

/-- **Half-energy semidefinite characterization**: `G.energy / 2` equals the supremum of
`(G.adjMatrix ℝ * X).trace` over all real matrices `X` with `0 ⪯ X ⪯ 1`. -/
theorem energy_div_two_eq_sSup_trace_mul (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy / 2 =
      sSup ((fun X : Matrix V V ℝ ↦ (G.adjMatrix ℝ * X).trace) ''
        {X : Matrix V V ℝ | X.PosSemidef ∧ (1 - X).PosSemidef}) := by
  obtain ⟨X₀, hX₀, hX₁, hX_eq⟩ :=
    G.exists_posSemidef_le_one_trace_adjMatrix_mul_eq_energy_div_two
  refine le_antisymm
    (le_csSup ⟨G.energy / 2, fun _ ⟨_, ⟨h0, h1⟩, hr⟩ ↦
      hr ▸ G.trace_adjMatrix_mul_le_energy_div_two h0 h1⟩ ⟨X₀, ⟨hX₀, hX₁⟩, hX_eq⟩)
    (csSup_le ⟨_, ⟨X₀, ⟨hX₀, hX₁⟩, rfl⟩⟩ fun _ ⟨_, ⟨h0, h1⟩, hr⟩ ↦
      hr ▸ G.trace_adjMatrix_mul_le_energy_div_two h0 h1)

end HalfEnergySDP

/-! ### 6. Non-Vacuity and Concrete Witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- Concrete witness on `Fin 2`: `(⊤ : SimpleGraph (Fin 2)).orthogonalRank = 2`. -/
theorem orthogonalRank_top_fin_two : (⊤ : SimpleGraph (Fin 2)).orthogonalRank = 2 := by simp

/-- Concrete witness on `Fin 2`: `(⊥ : SimpleGraph (Fin 2)).orthogonalRank = 1`. -/
theorem orthogonalRank_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).orthogonalRank = 1 :=
  orthogonalRank_bot

/-- Positive non-vacuity witness for `weightedAdjSet` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem exists_ne_zero_mem_weightedAdjSet_top_fin_two :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ, W ≠ 0 ∧ W ∈ (⊤ : SimpleGraph (Fin 2)).weightedAdjSet :=
  ⟨(⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ,
    fun h0 ↦ by have h01 := congr_fun (congr_fun h0 0) 1; simp [adjMatrix_apply] at h01,
    (⊤ : SimpleGraph (Fin 2)).adjMatrix_mem_weightedAdjSet⟩

/-- Negative witness for `weightedAdjSet` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem one_not_mem_weightedAdjSet_top_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ (⊤ : SimpleGraph (Fin 2)).weightedAdjSet := fun ⟨_, hd, _⟩ ↦
  by have h00 := hd 0; simp at h00

/-- Separation witness for `weightedAdjSet` on `Fin 2`. -/
theorem adjMatrix_mem_weightedAdjSet_top_and_not_bot_fin_two :
    (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ ∈ (⊤ : SimpleGraph (Fin 2)).weightedAdjSet ∧
      (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ ∉ (⊥ : SimpleGraph (Fin 2)).weightedAdjSet :=
  ⟨(⊤ : SimpleGraph (Fin 2)).adjMatrix_mem_weightedAdjSet, fun ⟨_, _, hoff⟩ ↦ by
    have h01 := hoff 0 1 (by decide) (by simp); simp [adjMatrix_apply] at h01⟩

/-- Separation witness for `HasOrthogonalRep` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem hasOrthogonalRep_two_and_not_one_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).HasOrthogonalRep 2 ∧
      ¬ (⊤ : SimpleGraph (Fin 2)).HasOrthogonalRep 1 :=
  ⟨by simpa using (⊤ : SimpleGraph (Fin 2)).exists_hasOrthogonalRep_card, fun h1 ↦ by
    have hle := orthogonalRank_le_of_hasOrthogonalRep h1
    rw [orthogonalRank_top_fin_two] at hle; omega⟩

end FinTwoWitnesses

end SimpleGraph
