/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
public import PaperLib.Combinatorics.SimpleGraph.Lollipop
public import PaperLib.Combinatorics.SpectralGraph.EdgeDerivative
public import Mathlib.Analysis.Asymptotics.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral Formula, Directional Edge Derivative, and Extremal Conjectures for Kemeny's Constant

Normalized-Laplacian eigenvalue sum representation of Kemeny's constant, its directional edge
derivative along a finite set of vertex pairs, Moore–Penrose pseudoinverse trace formula,
isomorphism invariance, exact evaluations on `K₂` and `P₃`, finite-order extremal edge-derivative
values, and the canonical open lollipop-maximum and path-to-cycle-minimum conjectures.

Follows Levene and Loizou (2002), *Kemeny's Constant and the Random Surfer*, Amer. Math. Monthly
109(8), 741–745; Breen and Kirkland (2019), *A Structured Condition Number for Kemeny's Constant*,
SIAM J. Matrix Anal. Appl. 40(4), 1555–1578; and Albright, Hadaway, Holcombe Pomerance, Jeffries,
Lorenzen, and Nix (2022), *On the Edge Derivative of the Normalized Laplacian with Applications to
Kemeny's Constant*. All theorems hold unconditionally under standard Lean axioms, with open
extremal conjectures formulated as `Prop` definitions.

## Main declarations

- **Levene–Loizou spectral formula**:
  `SimpleGraph.card_filter_eigenvalues₀_normLapMatrix_eq_finrank_eigenspace`,
  `SimpleGraph.finrank_eigenspace_normLapMatrix_zero_of_connected`,
  `SimpleGraph.card_filter_eigenvalues₀_normLapMatrix_eq_zero_of_connected`,
  `SimpleGraph.kemenyConstant_eq_sum_univ_inv_eigenvalues₀`,
  `SimpleGraph.kemenyConstant_eq_sum_inv_eigenvalues₀`.
- **Directional edge derivative of Kemeny's constant**:
  `SimpleGraph.kemenyEdgeDeriv`, `SimpleGraph.kemenyEdgeDeriv_def`,
  `SimpleGraph.kemenyEdgeDeriv_eq_sum_univ`, `SimpleGraph.kemenyEdgeDeriv_congr_decidable`,
  `SimpleGraph.kemenyEdgeDeriv_empty`, `SimpleGraph.kemenyEdgeDeriv_singleton_diag`,
  `SimpleGraph.kemenyEdgeDeriv_eq_neg_trace_sq_hermitianPseudoInverse_mul`,
  `SimpleGraph.kemenyEdgeDeriv_eq_sum_singleton`, `SimpleGraph.Iso.kemenyEdgeDeriv_singleton`,
  `SimpleGraph.Iso.kemenyEdgeDeriv_singleton_map`, `SimpleGraph.kemenyEdgeDeriv_top_fin_two`,
  `SimpleGraph.kemenyEdgeDeriv_pathGraph_three`.
- **Extremal edge derivatives and canonical open conjectures**:
  `SimpleGraph.kemenyEdgeDerivSet`, `SimpleGraph.kemenyEdgeDerivSet_finite`,
  `SimpleGraph.kemenyEdgeDerivSet_nonempty`, `SimpleGraph.maxKemenyEdgeDeriv`,
  `SimpleGraph.minKemenyEdgeDeriv`, `SimpleGraph.le_maxKemenyEdgeDeriv`,
  `SimpleGraph.minKemenyEdgeDeriv_le`, `SimpleGraph.maxKemenyEdgeDeriv_two`,
  `SimpleGraph.minKemenyEdgeDeriv_two`, `SimpleGraph.kemenyEdgeDeriv_lollipopGraphFin_farEdge`,
  `SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture`,
  `SimpleGraph.maxKemenyEdgeDerivLollipopConjecture_iff`,
  `SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture.exists_lollipopGraphFin_ge`,
  `SimpleGraph.pathEndPair`, `SimpleGraph.not_adj_pathEndPair`,
  `SimpleGraph.MinKemenyEdgeDerivPathConjecture`,
  `SimpleGraph.minKemenyEdgeDerivPathConjecture_iff`,
  `SimpleGraph.MinKemenyEdgeDerivPathConjecture.pathGraph_kemenyEdgeDeriv_le`.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace SimpleGraph

/-! ### 1. Levene–Loizou Spectral Formula for Kemeny's Constant -/

section SpectralFormula

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma toEuclideanLin_eigenvectorBasis_apply {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (j : V) : A.toEuclideanLin (hA.eigenvectorBasis j) =
      hA.eigenvalues j • hA.eigenvectorBasis j := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hA.mulVec_eigenvectorBasis j]; rfl

private noncomputable def eigenspaceOrthonormalBasis {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (μ : ℝ) [DecidablePred fun j : V ↦ hA.eigenvalues j = μ] :
    OrthonormalBasis {j : V // hA.eigenvalues j = μ} ℝ
      (Module.End.eigenspace A.toEuclideanLin μ) := by
  let E_μ := Module.End.eigenspace A.toEuclideanLin μ
  let b := hA.eigenvectorBasis
  let f : {j : V // hA.eigenvalues j = μ} → E_μ := fun j ↦
    ⟨b j.1, Module.End.mem_eigenspace_iff.mpr
      (by rw [toEuclideanLin_eigenvectorBasis_apply hA j.1, j.2])⟩
  have hf_orth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [f, Subtype.ext_iff] using orthonormal_iff_ite.mp b.orthonormal i.1 j.1
  have hf_span : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rintro ⟨v, hv⟩ _
    rw [Module.End.mem_eigenspace_iff] at hv
    have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    have hrepr_zero : ∀ j : V, hA.eigenvalues j ≠ μ → b.repr v j = 0 := fun j hj ↦ by
      have h1 : ⟪b j, A.toEuclideanLin v⟫_ℝ = μ * ⟪b j, v⟫_ℝ := by rw [hv, inner_smul_right]
      have h2 : ⟪b j, A.toEuclideanLin v⟫_ℝ = hA.eigenvalues j * ⟪b j, v⟫_ℝ := by
        rw [← hsymm (b j) v, toEuclideanLin_eigenvectorBasis_apply hA j, inner_smul_left,
          starRingEnd_apply, star_trivial]
      have h0i : (hA.eigenvalues j - μ) * ⟪b j, v⟫_ℝ = 0 := by linarith
      rcases mul_eq_zero.mp h0i with h0 | hi
      · exact absurd (sub_eq_zero.mp h0) hj
      · rw [b.repr_apply_apply, hi]
    let u : E_μ := ∑ j : {j : V // hA.eigenvalues j = μ}, (b.repr v j.1) • f j
    have hu_mem : u ∈ Submodule.span ℝ (Set.range f) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hu_eq : u = ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩ := by
      apply Subtype.ext
      simp only [u, Submodule.coe_sum, SetLike.val_smul, f]
      rw [← Finset.sum_subtype (Finset.univ.filter fun j : V ↦ hA.eigenvalues j = μ)
        (p := fun j : V ↦ hA.eigenvalues j = μ) (fun _ ↦ by simp)
        (fun j ↦ (b.repr v j) • b j), Finset.sum_filter]
      have hsum : (∑ j : V, if hA.eigenvalues j = μ then (b.repr v j) • b j else 0) =
          ∑ j : V, (b.repr v j) • b j := Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with hj
        · rfl
        · rw [hrepr_zero j hj, zero_smul]
      rw [hsum, b.sum_repr]
    exact hu_eq ▸ hu_mem
  exact OrthonormalBasis.mk hf_orth hf_span

/-- Multiplicity of `μ` among `G.isHermitian_normLapMatrix.eigenvalues₀` equals the dimension of
the `μ`-eigenspace of `G.normLapMatrix.toEuclideanLin`. -/
theorem card_filter_eigenvalues₀_normLapMatrix_eq_finrank_eigenspace
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = μ).card =
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) := by
  classical
  let hH := G.isHermitian_normLapMatrix
  rw [Module.finrank_eq_card_basis (eigenspaceOrthonormalBasis hH μ).toBasis,
    Fintype.card_subtype]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi; rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, (hH.eigenvalues_apply_equivOfCardEq i).trans hi.2⟩
  · intro j hj; rw [Finset.mem_filter] at hj
    refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
    have heq := hH.eigenvalues_apply_equivOfCardEq (e.symm j)
    rw [e.apply_symm_apply] at heq; exact heq.symm.trans hj.2

/-- On a connected finite simple graph `G`, the kernel (`0`-eigenspace) of
`G.normLapMatrix.toEuclideanLin` has dimension `1`. -/
theorem finrank_eigenspace_normLapMatrix_zero_of_connected
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 0) = 1 := by
  have hne : Nonempty V := hconn.nonempty
  by_cases hnt : Nontrivial V
  · obtain ⟨v₀⟩ := hne
    have hdeg_pos : ∀ v : V, 0 < G.degree v := fun v ↦ by
      obtain ⟨u, huv⟩ := exists_ne v
      obtain ⟨w⟩ := hconn.preconnected v u
      cases w with
      | nil => exact absurd rfl huv
      | @cons _ w' _ hadj _ =>
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w', (G.mem_neighborFinset v w').mpr hadj⟩
    let d : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ Real.sqrt (G.degree v)
    have hd_mem : d ∈ Module.End.eigenspace G.normLapMatrix.toEuclideanLin 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      apply WithLp.ofLp_injective 2
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]; exact G.normLapMatrix_mulVec_sqrtDeg_eq_zero
    let d₀ : Module.End.eigenspace G.normLapMatrix.toEuclideanLin 0 := ⟨d, hd_mem⟩
    have hd₀_ne : d₀ ≠ 0 := fun h ↦
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg_pos v₀))).ne'
        (congrFun (congrArg (fun x ↦ x.1.ofLp) h) v₀)
    have hspan : Submodule.span ℝ ({d₀} : Set _) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨y, hy⟩ _
      rw [Module.End.mem_eigenspace_iff, zero_smul] at hy
      have hadj_eq := (G.normLapMatrix_mulVec_eq_zero_iff y.ofLp).mp
        (by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hy)
      have hreach_eq : ∀ v : V, G.Reachable v₀ v →
          y v / Real.sqrt (G.degree v) = y v₀ / Real.sqrt (G.degree v₀) := by
        intro v ⟨w⟩
        induction w with
        | nil => rfl
        | @cons a b _ hab _ ih => exact ih.trans (hadj_eq a b hab).symm
      rw [Submodule.mem_span_singleton]
      refine ⟨y v₀ / Real.sqrt (G.degree v₀), Subtype.ext ?_⟩
      ext v
      have hsqrt_ne : (Real.sqrt (G.degree v) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg_pos v))).ne'
      change (y v₀ / Real.sqrt (G.degree v₀)) * Real.sqrt (G.degree v) = y v
      rw [← hreach_eq v (hconn.preconnected v₀ v), div_mul_cancel₀ _ hsqrt_ne]
    rw [← finrank_top ℝ, ← hspan, finrank_span_singleton hd₀_ne]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hbot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]; exact fun h ↦ h.ne (Subsingleton.elim u v)
    subst hbot
    have htop : Module.End.eigenspace (⊥ : SimpleGraph V).normLapMatrix.toEuclideanLin 0 = ⊤ := by
      rw [eq_top_iff]; intro v _
      rw [Module.End.mem_eigenspace_iff, normLapMatrix_bot, zero_smul]
      apply WithLp.ofLp_injective 2; simp
    have hcard : Fintype.card V = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hnt) Fintype.card_pos
    rw [htop, finrank_top, finrank_euclideanSpace, hcard]

/-- On a connected finite simple graph `G`, `0` occurs with multiplicity `1` among
`G.isHermitian_normLapMatrix.eigenvalues₀`. -/
theorem card_filter_eigenvalues₀_normLapMatrix_eq_zero_of_connected
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = 0).card = 1 := by
  rw [G.card_filter_eigenvalues₀_normLapMatrix_eq_finrank_eigenspace 0,
    finrank_eigenspace_normLapMatrix_zero_of_connected hconn]

/-- **Levene–Loizou spectral formula (unfiltered form)** (Levene and Loizou, 2002): on a connected
finite simple graph `G`, `G.kemenyConstant = ∑ i, (eigenvalues₀ i)⁻¹` (with `0⁻¹ = 0`). -/
theorem kemenyConstant_eq_sum_univ_inv_eigenvalues₀
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.kemenyConstant =
      ∑ i : Fin (Fintype.card V), (G.isHermitian_normLapMatrix.eigenvalues₀ i)⁻¹ := by
  let hH := G.isHermitian_normLapMatrix
  rw [G.kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix hconn,
    Matrix.hermitianPseudoInverse_def, hH.trace_cfc]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  exact Fintype.sum_equiv e.symm (fun j ↦ (hH.eigenvalues j)⁻¹)
    (fun i ↦ (hH.eigenvalues₀ i)⁻¹) fun j ↦ by
      have heq := hH.eigenvalues_apply_equivOfCardEq (e.symm j)
      rw [e.apply_symm_apply] at heq; rw [heq]

/-- **Levene–Loizou spectral formula** (Levene and Loizou, 2002): on a connected finite simple
graph `G`, `G.kemenyConstant` equals the sum of reciprocals of the nonzero eigenvalues of
`G.normLapMatrix`. -/
theorem kemenyConstant_eq_sum_inv_eigenvalues₀
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.kemenyConstant =
      ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card V) ↦ G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0),
        (G.isHermitian_normLapMatrix.eigenvalues₀ i)⁻¹ := by
  rw [kemenyConstant_eq_sum_univ_inv_eigenvalues₀ hconn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · push Not at hi; rw [hi, _root_.inv_zero]

end SpectralFormula

/-! ### 2. Directional Edge Derivative of Kemeny's Constant -/

section KemenyEdgeDeriv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directional edge derivative of Kemeny's constant along `E_C : Finset (Sym2 V)` (Breen and
Kirkland, 2019; Albright, Hadaway, Holcombe Pomerance, Jeffries, Lorenzen, and Nix, 2022). -/
noncomputable def kemenyEdgeDeriv (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) : ℝ :=
  ∑ i ∈ Finset.univ.filter
      (fun i : Fin (Fintype.card V) ↦ G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0),
    -(1 / (G.isHermitian_normLapMatrix.eigenvalues₀ i) ^ 2) *
      G.normLapEdgeDeriv E_C (G.isHermitian_normLapMatrix.eigenvalues₀ i)

/-- Definitional unfolding of `SimpleGraph.kemenyEdgeDeriv`. -/
theorem kemenyEdgeDeriv_def (G : SimpleGraph V) [DecidableRel G.Adj] (E_C : Finset (Sym2 V)) :
    G.kemenyEdgeDeriv E_C =
      ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card V) ↦ G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0),
        -(1 / (G.isHermitian_normLapMatrix.eigenvalues₀ i) ^ 2) *
          G.normLapEdgeDeriv E_C (G.isHermitian_normLapMatrix.eigenvalues₀ i) := by rfl

/-- Unfiltered representation of `SimpleGraph.kemenyEdgeDeriv` over `Fin (Fintype.card V)` using
`1 / 0 ^ 2 = 0`. -/
theorem kemenyEdgeDeriv_eq_sum_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) :
    G.kemenyEdgeDeriv E_C =
      ∑ i : Fin (Fintype.card V),
        -(1 / (G.isHermitian_normLapMatrix.eigenvalues₀ i) ^ 2) *
          G.normLapEdgeDeriv E_C (G.isHermitian_normLapMatrix.eigenvalues₀ i) := by
  rw [kemenyEdgeDeriv_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · push Not at hi; simp [hi]

omit [DecidableEq V] in
private lemma degree_eq_ncard_neighborSet (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degree u = (G.neighborSet u).ncard := by
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]

/-- `SimpleGraph.kemenyEdgeDeriv` is independent of the `DecidableRel G.Adj` instance. -/
theorem kemenyEdgeDeriv_congr_decidable (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) (E_C : Finset (Sym2 V)) :
    @kemenyEdgeDeriv V _ _ G inst₁ E_C = @kemenyEdgeDeriv V _ _ G inst₂ E_C := by
  let F : (A : Matrix V V ℝ) → A.IsHermitian → Matrix V V ℝ → ℝ := fun A hA D ↦
    ∑ i : Fin (Fintype.card V), -(1 / (hA.eigenvalues₀ i) ^ 2) *
      (let E_μ := Module.End.eigenspace A.toEuclideanLin (hA.eigenvalues₀ i)
      (Module.finrank ℝ E_μ : ℝ)⁻¹ * LinearMap.trace ℝ E_μ
        ((LinearMap.adjoint E_μ.subtype).comp (D.toEuclideanLin.comp E_μ.subtype)))
  have hF : ∀ inst : DecidableRel G.Adj, @kemenyEdgeDeriv V _ _ G inst E_C =
      F (@normLapMatrix V _ G inst _) (@isHermitian_normLapMatrix V _ G inst _)
        (@normLapDeriv V _ _ G inst E_C) := fun inst ↦ by
    rw [@kemenyEdgeDeriv_eq_sum_univ V _ _ G inst]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [@normLapEdgeDeriv_def V _ _ G inst]
  have hL : @normLapMatrix V _ G inst₁ _ = @normLapMatrix V _ G inst₂ _ := by
    ext u v
    rw [@normLapMatrix_apply V _ G inst₁ _, @normLapMatrix_apply V _ G inst₂ _]
    simp only [@degree_eq_ncard_neighborSet V _ G inst₁,
      @degree_eq_ncard_neighborSet V _ G inst₂]
  have hD : @normLapDeriv V _ _ G inst₁ E_C = @normLapDeriv V _ _ G inst₂ E_C := by
    ext u v
    rw [@normLapDeriv_apply V _ _ G inst₁, @normLapDeriv_apply V _ _ G inst₂,
      @degree_eq_ncard_neighborSet V _ G inst₁ u, @degree_eq_ncard_neighborSet V _ G inst₁ v,
      @degree_eq_ncard_neighborSet V _ G inst₂ u, @degree_eq_ncard_neighborSet V _ G inst₂ v]
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      congr 2
      congr 1
      exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hcong : ∀ (A₁ A₂ : Matrix V V ℝ) (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
      (D₁ D₂ : Matrix V V ℝ), A₁ = A₂ → D₁ = D₂ → F A₁ hA₁ D₁ = F A₂ hA₂ D₂ := by
    rintro A _ hA₁ hA₂ D _ rfl rfl; congr
  rw [hF inst₁, hF inst₂]; exact hcong _ _ _ _ _ _ hL hD

/-- Along the empty set of vertex pairs, `G.kemenyEdgeDeriv ∅ = 0`. -/
@[simp, grind =]
theorem kemenyEdgeDeriv_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.kemenyEdgeDeriv ∅ = 0 := by
  rw [kemenyEdgeDeriv_def]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [G.normLapEdgeDeriv_eq_sum_singleton ∅ (by simp), Finset.sum_empty, mul_zero]

/-- At a diagonal singleton `{s(x, x)}`, `G.kemenyEdgeDeriv {s(x, x)} = 0`. -/
@[simp, grind =]
theorem kemenyEdgeDeriv_singleton_diag (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.kemenyEdgeDeriv {s(x, x)} = 0 := by simp [kemenyEdgeDeriv_def]

private lemma sum_inner_orthonormalBasis_toEuclideanLin
    (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (M : Matrix V V ℝ) :
    (∑ j : V, ⟪b j, M.toEuclideanLin (b j)⟫_ℝ) = M.trace := by
  obtain ⟨U, hU, hdiag⟩ := M.exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner b
  calc (∑ j : V, ⟪b j, M.toEuclideanLin (b j)⟫_ℝ)
      = (U * M * star U).trace := by
        rw [Matrix.trace]; exact Finset.sum_congr rfl fun j _ ↦ (hdiag j).symm
    _ = (star U * U * M).trace := by rw [Matrix.trace_mul_cycle]
    _ = M.trace := by rw [Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]

private lemma sum_mul_normLapEdgeDeriv_eq_trace_cfc_mul
    (G : SimpleGraph V) [DecidableRel G.Adj] (E_C : Finset (Sym2 V)) (w : ℝ → ℝ) :
    ∑ i : Fin (Fintype.card V),
        w (G.isHermitian_normLapMatrix.eigenvalues₀ i) *
          G.normLapEdgeDeriv E_C (G.isHermitian_normLapMatrix.eigenvalues₀ i) =
      (cfc w G.normLapMatrix * G.normLapDeriv E_C).trace := by
  classical
  let hH := G.isHermitian_normLapMatrix
  let b := hH.eigenvectorBasis
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let S : Finset ℝ := Finset.univ.image hH.eigenvalues₀
  have hLHS : ∑ i : Fin (Fintype.card V), w (hH.eigenvalues₀ i) *
        G.normLapEdgeDeriv E_C (hH.eigenvalues₀ i) =
      ∑ μ ∈ S, w μ * ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j = μ),
        ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hH.eigenvalues₀) (t := S)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (w μ), mul_assoc]
    congr 1
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hμ
    set μ₀ := hH.eigenvalues₀ i₀
    let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ₀
    let b_μ := eigenspaceOrthonormalBasis hH μ₀
    have hcard_eq : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        hH.eigenvalues₀ i = μ₀).card = Module.finrank ℝ E_μ :=
      G.card_filter_eigenvalues₀_normLapMatrix_eq_finrank_eigenspace μ₀
    have hmem₀ : i₀ ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
        hH.eigenvalues₀ i = μ₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
    have hfin_ne : (Module.finrank ℝ E_μ : ℝ) ≠ 0 := by
      rw [← hcard_eq]
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i₀, hmem₀⟩).ne'
    let T : E_μ →ₗ[ℝ] E_μ := (LinearMap.adjoint E_μ.subtype).comp
      ((G.normLapDeriv E_C).toEuclideanLin.comp E_μ.subtype)
    have htr : LinearMap.trace ℝ E_μ T =
        ∑ j : {j : V // hH.eigenvalues j = μ₀},
          ⟪b j.1, (G.normLapDeriv E_C).toEuclideanLin (b j.1)⟫_ℝ := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b_μ.toBasis, Matrix.trace]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b_μ.coe_toBasis,
        b_μ.coe_toBasis_repr_apply, b_μ.repr_apply_apply]
      change ⟪b_μ j, T (b_μ j)⟫_ℝ = _
      dsimp only [T]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      simp only [b_μ, eigenspaceOrthonormalBasis, OrthonormalBasis.coe_mk]; rfl
    rw [G.normLapEdgeDeriv_def, hcard_eq]
    change (Module.finrank ℝ E_μ : ℝ) *
      ((Module.finrank ℝ E_μ : ℝ)⁻¹ * LinearMap.trace ℝ E_μ T) = _
    rw [← mul_assoc, mul_inv_cancel₀ hfin_ne, one_mul, htr,
      ← (Finset.sum_subtype (Finset.univ.filter fun j : V ↦ hH.eigenvalues j = μ₀)
        (p := fun j : V ↦ hH.eigenvalues j = μ₀) (fun _ ↦ by simp)
        (fun j ↦ ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ))]
  have hmapsV : ∀ j ∈ (Finset.univ : Finset V), hH.eigenvalues j ∈ S := fun j _ ↦ by
    refine Finset.mem_image.mpr ⟨e.symm j, Finset.mem_univ _, ?_⟩
    have heq := hH.eigenvalues_apply_equivOfCardEq (e.symm j)
    rw [e.apply_symm_apply] at heq; exact heq.symm
  have hRHS : ∑ μ ∈ S, w μ * ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j = μ),
        ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ =
      ∑ j : V, ⟪b j, (cfc w G.normLapMatrix * G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun μ _ ↦ Finset.sum_congr rfl fun j hj ↦ by
        rw [(Finset.mem_filter.mp hj).2] :
        ∀ μ ∈ S, ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j = μ),
            w μ * ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ =
          ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j = μ),
            w (hH.eigenvalues j) * ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ),
      Finset.sum_fiberwise_of_maps_to (g := hH.eigenvalues) (t := S) hmapsV]
    have hsymm_cfc : (cfc w G.normLapMatrix).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcfc_bj : (cfc w G.normLapMatrix).toEuclideanLin (b j) = w (hH.eigenvalues j) • b j :=
      hH.toEuclideanLin_cfc_apply_of_apply_eq_smul w (toEuclideanLin_eigenvectorBasis_apply hH j)
    have hmul : (cfc w G.normLapMatrix * G.normLapDeriv E_C).toEuclideanLin (b j) =
        (cfc w G.normLapMatrix).toEuclideanLin ((G.normLapDeriv E_C).toEuclideanLin (b j)) := by
      apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul, ← hsymm_cfc (b j) _, hcfc_bj, inner_smul_left, starRingEnd_apply, star_trivial]
  rw [hLHS, hRHS, sum_inner_orthonormalBasis_toEuclideanLin b]

/-- **Moore–Penrose pseudoinverse trace formula for the Kemeny edge derivative** (Breen and
Kirkland, 2019):
`G.kemenyEdgeDeriv E_C = -tr((G.normLapMatrix.hermitianPseudoInverse)^2 * L')`. -/
theorem kemenyEdgeDeriv_eq_neg_trace_sq_hermitianPseudoInverse_mul
    (G : SimpleGraph V) [DecidableRel G.Adj] (E_C : Finset (Sym2 V)) :
    G.kemenyEdgeDeriv E_C =
      -((G.normLapMatrix.hermitianPseudoInverse ^ 2 * G.normLapDeriv E_C).trace) := by
  let w : ℝ → ℝ := fun x ↦ -(1 / x ^ 2)
  rw [G.kemenyEdgeDeriv_eq_sum_univ E_C, G.sum_mul_normLapEdgeDeriv_eq_trace_cfc_mul E_C w]
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ G.normLapMatrix) :=
    G.normLapMatrix.finite_real_spectrum.continuousOn _
  have hcfc_sq : cfc w G.normLapMatrix = -(G.normLapMatrix.hermitianPseudoInverse ^ 2) := by
    rw [sq, Matrix.hermitianPseudoInverse_def,
      ← cfc_mul (fun x : ℝ ↦ x⁻¹) (fun x : ℝ ↦ x⁻¹) G.normLapMatrix hcont hcont,
      ← cfc_neg (fun x : ℝ ↦ x⁻¹ * x⁻¹) G.normLapMatrix]
    exact cfc_congr fun x _ ↦ by dsimp only [w]; ring
  rw [hcfc_sq, Matrix.neg_mul, Matrix.trace_neg]

/-- **Additivity over non-diagonal vertex pairs**: for any finite set `E_C` of non-diagonal vertex
pairs, `G.kemenyEdgeDeriv E_C = ∑ e ∈ E_C, G.kemenyEdgeDeriv {e}`. -/
theorem kemenyEdgeDeriv_eq_sum_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) :
    G.kemenyEdgeDeriv E_C = ∑ e ∈ E_C, G.kemenyEdgeDeriv {e} := by
  rw [kemenyEdgeDeriv_def]
  simp_rw [G.normLapEdgeDeriv_eq_sum_singleton E_C hEC, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (G.kemenyEdgeDeriv_def _).symm

/-- Graph isomorphisms preserve the singleton directional edge derivative of Kemeny's constant. -/
theorem Iso.kemenyEdgeDeriv_singleton {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (x y : V) :
    H.kemenyEdgeDeriv {s(e x, e y)} = G.kemenyEdgeDeriv {s(x, y)} := by
  rw [H.kemenyEdgeDeriv_eq_sum_univ, G.kemenyEdgeDeriv_eq_sum_univ]
  let σ : Fin (Fintype.card W) ≃ Fin (Fintype.card V) :=
    finCongr (Fintype.card_congr e.toEquiv).symm
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  rw [congrFun e.eigenvalues₀_normLapMatrix_eq i, e.normLapEdgeDeriv_singleton x y]; rfl

/-- Graph isomorphisms preserve `SimpleGraph.kemenyEdgeDeriv` along any singleton `Sym2` pair. -/
theorem Iso.kemenyEdgeDeriv_singleton_map {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (p : Sym2 V) :
    H.kemenyEdgeDeriv {Sym2.map e p} = G.kemenyEdgeDeriv {p} := by
  induction p using Sym2.ind with | _ x y => exact e.kemenyEdgeDeriv_singleton x y

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))`, the directional edge derivative of Kemeny's constant at
`{s(0, 1)}` vanishes. -/
theorem kemenyEdgeDeriv_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).kemenyEdgeDeriv {s(0, 1)} = 0 := by
  have hd0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
  have hd1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
  have hp0 : pairDeg ({s(0, 1)} : Finset (Sym2 (Fin 2))) 0 = 1 := by
    rw [pairDeg_singleton_of_ne (by decide)]; simp
  have hp1 : pairDeg ({s(0, 1)} : Finset (Sym2 (Fin 2))) 1 = 1 := by
    rw [pairDeg_singleton_of_ne (by decide)]; simp
  have hM : (⊤ : SimpleGraph (Fin 2)).normLapDeriv {s(0, 1)} = 0 := by
    ext u v; rw [(⊤ : SimpleGraph (Fin 2)).normLapDeriv_apply]
    fin_cases u <;> fin_cases v
    · simp
    · have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
      simp [hd0, hd1, hp0, hp1, hadj]; norm_num
    · have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
      simp [hd0, hd1, hp0, hp1, hadj, Sym2.eq_swap]; norm_num
    · simp
  rw [kemenyEdgeDeriv_eq_neg_trace_sq_hermitianPseudoInverse_mul, hM, Matrix.mul_zero,
    Matrix.trace_zero, neg_zero]

private lemma connected_pathGraph_of_pos {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hreach0 : ∀ k : ℕ, (hk : k < n) → (pathGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact Reachable.refl _
    | succ m ih =>
      intro hm
      have hm_lt : m < n := Nat.lt_of_succ_lt hm
      have hadj : (pathGraph n).Adj ⟨m, hm_lt⟩ ⟨m + 1, hm⟩ := by rw [pathGraph_adj]; dsimp; omega
      exact (ih hm_lt).trans hadj.reachable
  exact ⟨fun u v ↦ (hreach0 u.1 u.2).symm.trans (hreach0 v.1 v.2)⟩

private lemma normLapEdgeDeriv_zero_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) :
    G.normLapEdgeDeriv E_C 0 = 0 := by
  classical
  let E_0 := Module.End.eigenspace G.normLapMatrix.toEuclideanLin 0
  have hdim : Module.finrank ℝ E_0 = 1 := finrank_eigenspace_normLapMatrix_zero_of_connected hconn
  let b : OrthonormalBasis (Fin 1) ℝ E_0 :=
    (stdOrthonormalBasis ℝ E_0).reindex (finCongr hdim)
  have hv : G.normLapMatrix.toEuclideanLin (b 0) = (0 : ℝ) • (b 0 : EuclideanSpace ℝ V) :=
    Module.End.mem_eigenspace_iff.mp (b 0).2
  rw [G.normLapEdgeDeriv_eq_simple E_C hEC hv (b.orthonormal.1 0) hdim]
  by_cases hnt : Nontrivial V
  · have hadj_eq := (G.normLapMatrix_mulVec_eq_zero_iff (b 0 : EuclideanSpace ℝ V).ofLp).mp
      (by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hv)
    have hreach_eq : ∀ u w : V, G.Reachable u w →
        (b 0 : EuclideanSpace ℝ V) u / Real.sqrt (G.degree u) =
          (b 0 : EuclideanSpace ℝ V) w / Real.sqrt (G.degree w) := by
      intro u w ⟨p⟩; induction p with
      | nil => rfl
      | @cons x y _ hxy _ ih => exact (hadj_eq x y hxy).trans ih
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    rw [G.normLapEdgeDerivTerm_sq_diff, hreach_eq x y (hconn.preconnected x y)]; ring
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    exact absurd (Subsingleton.elim x y) (by simpa [Sym2.mk_isDiag_iff] using hEC s(x, y) he)

private lemma eigenvalues₀_normLapMatrix_pathGraph_three :
    let hH := (pathGraph 3).isHermitian_normLapMatrix
    let c : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
    hH.eigenvalues₀ (c 0) = 2 ∧ hH.eigenvalues₀ (c 1) = 1 ∧ hH.eigenvalues₀ (c 2) = 0 := by
  intro hH c
  have hconn : (pathGraph 3).Connected := connected_pathGraph_of_pos (by omega)
  have hanti01 : hH.eigenvalues₀ (c 1) ≤ hH.eigenvalues₀ (c 0) :=
    hH.eigenvalues₀_antitone (by simp [c])
  have hanti12 : hH.eigenvalues₀ (c 2) ≤ hH.eigenvalues₀ (c 1) :=
    hH.eigenvalues₀_antitone (by simp [c])
  have hnn2 : 0 ≤ hH.eigenvalues₀ (c 2) := (pathGraph 3).eigenvalues₀_normLapMatrix_nonneg (c 2)
  have hle0 : hH.eigenvalues₀ (c 0) ≤ 2 := (pathGraph 3).eigenvalues₀_normLapMatrix_le_two (c 0)
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp
    (card_filter_eigenvalues₀_normLapMatrix_eq_zero_of_connected hconn)
  have hi0_mem : i0 ∈ Finset.univ.filter fun i ↦ hH.eigenvalues₀ i = 0 :=
    hi0.symm ▸ Finset.mem_singleton_self i0
  have hev2 : hH.eigenvalues₀ (c 2) = 0 := by
    have hi0_eq : hH.eigenvalues₀ i0 = 0 := (Finset.mem_filter.mp hi0_mem).2
    have hle : i0 ≤ c 2 := by
      obtain ⟨j0, rfl⟩ := c.surjective i0; fin_cases j0 <;> simp [c]
    linarith [hH.eigenvalues₀_antitone hle]
  have hc1 : (Finset.univ.filter fun i ↦ hH.eigenvalues₀ i = 1).card = 1 := by
    rw [(pathGraph 3).card_filter_eigenvalues₀_normLapMatrix_eq_finrank_eigenspace 1,
      finrank_eigenspace_normLapMatrix_pathGraph_three_one]
  obtain ⟨i1, hi1⟩ := Finset.card_eq_one.mp hc1
  have hi1_mem : i1 ∈ Finset.univ.filter fun i ↦ hH.eigenvalues₀ i = 1 :=
    hi1.symm ▸ Finset.mem_singleton_self i1
  have hi1_eq : hH.eigenvalues₀ i1 = 1 := (Finset.mem_filter.mp hi1_mem).2
  have htr : hH.eigenvalues₀ (c 0) + hH.eigenvalues₀ (c 1) + hH.eigenvalues₀ (c 2) = 3 := by
    let e : Fin 3 ≃ Fin 3 :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))).symm.trans c.symm
    have hsum := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsum
    have htr3 : (pathGraph 3).normLapMatrix.trace = 3 := by
      rw [(pathGraph 3).trace_normLapMatrix, Fin.sum_univ_three]
      have hd0 : (pathGraph 3).degree 0 = 1 := by decide
      have hd1 : (pathGraph 3).degree 1 = 2 := by decide
      have hd2 : (pathGraph 3).degree 2 = 1 := by decide
      simp [hd0, hd1, hd2]; norm_num
    rw [htr3, Fintype.sum_equiv e (fun x ↦ hH.eigenvalues x) (fun i ↦ hH.eigenvalues₀ (c i))
      (fun x ↦ by simp [Matrix.IsHermitian.eigenvalues, e]), Fin.sum_univ_three] at hsum
    linarith
  obtain ⟨j1, rfl⟩ := c.surjective i1
  fin_cases j1
  · change hH.eigenvalues₀ (c 0) = 1 at hi1_eq; linarith
  · change hH.eigenvalues₀ (c 1) = 1 at hi1_eq; exact ⟨by linarith, hi1_eq, hev2⟩
  · change hH.eigenvalues₀ (c 2) = 1 at hi1_eq; linarith

/-- On `pathGraph 3`, adding the leaf-joining non-edge `{0, 2}` gives Kemeny edge derivative
`-3 / 4`. -/
theorem kemenyEdgeDeriv_pathGraph_three :
    (pathGraph 3).kemenyEdgeDeriv {s(0, 2)} = -3 / 4 := by
  let hH := (pathGraph 3).isHermitian_normLapMatrix
  let c : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
  obtain ⟨he0, he1, he2⟩ := eigenvalues₀_normLapMatrix_pathGraph_three
  have hEC : ∀ e ∈ ({s(0, 2)} : Finset (Sym2 (Fin 3))), ¬ e.IsDiag := by
    intro e he; rw [Finset.mem_singleton] at he; subst he; decide
  have hsum_ed : ∑ j : Fin 3,
      (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ (c j)) = 0 := by
    have h1 := (pathGraph 3).sum_mul_normLapEdgeDeriv_eq_trace_cfc_mul {s(0, 2)} (fun _ ↦ 1)
    simp only [one_mul, cfc_const_one ℝ (pathGraph 3).normLapMatrix hH.isSelfAdjoint,
      (pathGraph 3).trace_normLapDeriv] at h1
    exact (Fintype.sum_equiv c
      (fun j ↦ (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ (c j)))
      (fun i ↦ (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ i))
      (fun _ ↦ rfl)).trans h1
  rw [Fin.sum_univ_three] at hsum_ed
  change (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ (c 0)) +
      (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ (c 1)) +
      (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ (c 2)) = 0 at hsum_ed
  rw [he0, he1, he2] at hsum_ed
  have hed0 : (pathGraph 3).normLapEdgeDeriv {s(0, 2)} 0 = 0 :=
    normLapEdgeDeriv_zero_of_connected (connected_pathGraph_of_pos (by omega)) {s(0, 2)} hEC
  have hed1 : (pathGraph 3).normLapEdgeDeriv {s(0, 2)} 1 = 1 :=
    normLapEdgeDeriv_pathGraph_three_one
  have hed2 : (pathGraph 3).normLapEdgeDeriv {s(0, 2)} 2 = -1 := by linarith
  have hsum_k : (pathGraph 3).kemenyEdgeDeriv {s(0, 2)} =
      ∑ j : Fin 3, -(1 / (hH.eigenvalues₀ (c j)) ^ 2) *
        (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ (c j)) := by
    rw [(pathGraph 3).kemenyEdgeDeriv_eq_sum_univ]
    exact (Fintype.sum_equiv c
      (fun j ↦ -(1 / (hH.eigenvalues₀ (c j)) ^ 2) *
        (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ (c j)))
      (fun i ↦ -(1 / (hH.eigenvalues₀ i) ^ 2) *
        (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ i))
      (fun _ ↦ rfl)).symm
  rw [hsum_k, Fin.sum_univ_three]
  change -(1 / hH.eigenvalues₀ (c 0) ^ 2) *
        (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ (c 0)) +
      -(1 / hH.eigenvalues₀ (c 1) ^ 2) *
        (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ (c 1)) +
      -(1 / hH.eigenvalues₀ (c 2) ^ 2) *
        (pathGraph 3).normLapEdgeDeriv {s(0, 2)} (hH.eigenvalues₀ (c 2)) = -3 / 4
  rw [he0, he1, he2, hed0, hed1, hed2]; norm_num

end KemenyEdgeDeriv

/-! ### 3. Extremal Edge-Derivative Sets, Extrema, and Open Conjectures -/

section ExtremalAndConjectures

/-- Set of singleton Kemeny edge derivatives `G.kemenyEdgeDeriv {s(x, y)}` over all connected
simple graphs `G` on `Fin n` and distinct vertices `x ≠ y`. -/
def kemenyEdgeDerivSet (n : ℕ) : Set ℝ :=
  {v : ℝ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj) (x y : Fin n),
    G.Connected ∧ x ≠ y ∧ @kemenyEdgeDeriv _ _ _ G inst {s(x, y)} = v}

/-- Definitional unfolding of `SimpleGraph.kemenyEdgeDerivSet`. -/
theorem kemenyEdgeDerivSet_def (n : ℕ) :
    kemenyEdgeDerivSet n =
      {v : ℝ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj) (x y : Fin n),
        G.Connected ∧ x ≠ y ∧ @kemenyEdgeDeriv _ _ _ G inst {s(x, y)} = v} := by rfl

@[simp, grind =]
theorem mem_kemenyEdgeDerivSet {n : ℕ} {v : ℝ} :
    v ∈ kemenyEdgeDerivSet n ↔
      ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj) (x y : Fin n),
        G.Connected ∧ x ≠ y ∧ @kemenyEdgeDeriv _ _ _ G inst {s(x, y)} = v := by rfl

/-- For every `n : ℕ`, `SimpleGraph.kemenyEdgeDerivSet n` is finite. -/
theorem kemenyEdgeDerivSet_finite (n : ℕ) : (kemenyEdgeDerivSet n).Finite := by
  classical
  let f : SimpleGraph (Fin n) × Fin n × Fin n → ℝ := fun p ↦
    @kemenyEdgeDeriv _ _ _ p.1 (Classical.decRel p.1.Adj) {s(p.2.1, p.2.2)}
  refine (Set.finite_range f).subset ?_
  rintro v ⟨G, inst, x, y, _, _, rfl⟩
  exact ⟨⟨G, x, y⟩, kemenyEdgeDeriv_congr_decidable G (Classical.decRel G.Adj) inst _⟩

/-- Whenever `2 ≤ n`, `SimpleGraph.kemenyEdgeDerivSet n` is nonempty. -/
theorem kemenyEdgeDerivSet_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (kemenyEdgeDerivSet n).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨(⊤ : SimpleGraph (Fin n)).kemenyEdgeDeriv {s(⟨0, by omega⟩, ⟨1, by omega⟩)},
    ⊤, inferInstance, ⟨0, by omega⟩, ⟨1, by omega⟩, connected_top, ?_, rfl⟩
  rw [ne_eq, Fin.ext_iff]; dsimp; omega

/-- Isomorphism-invariant membership in `SimpleGraph.kemenyEdgeDerivSet`. -/
theorem kemenyEdgeDeriv_mem_kemenyEdgeDerivSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {x y : V} (hxy : x ≠ y) :
    G.kemenyEdgeDeriv {s(x, y)} ∈ kemenyEdgeDerivSet (Fintype.card V) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g H := { toEquiv := e, map_rel_iff' := by simp [H] }
  exact ⟨H, inferInstance, iso x, iso y, iso.connected_iff.mp hconn,
    fun h ↦ hxy (iso.injective h), iso.kemenyEdgeDeriv_singleton x y⟩

/-- Maximum directional edge derivative of Kemeny's constant on connected `n`-vertex graphs. -/
noncomputable def maxKemenyEdgeDeriv (n : ℕ) : ℝ := sSup (kemenyEdgeDerivSet n)

/-- Definitional unfolding of `SimpleGraph.maxKemenyEdgeDeriv`. -/
theorem maxKemenyEdgeDeriv_def (n : ℕ) : maxKemenyEdgeDeriv n = sSup (kemenyEdgeDerivSet n) := by
  rfl

/-- Minimum directional edge derivative of Kemeny's constant on connected `n`-vertex graphs. -/
noncomputable def minKemenyEdgeDeriv (n : ℕ) : ℝ := sInf (kemenyEdgeDerivSet n)

/-- Definitional unfolding of `SimpleGraph.minKemenyEdgeDeriv`. -/
theorem minKemenyEdgeDeriv_def (n : ℕ) : minKemenyEdgeDeriv n = sInf (kemenyEdgeDerivSet n) := by
  rfl

/-- Upper comparison bound against `SimpleGraph.maxKemenyEdgeDeriv`. -/
theorem le_maxKemenyEdgeDeriv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {x y : V} (hxy : x ≠ y) :
    G.kemenyEdgeDeriv {s(x, y)} ≤ maxKemenyEdgeDeriv (Fintype.card V) :=
  le_csSup (kemenyEdgeDerivSet_finite _).bddAbove
    (kemenyEdgeDeriv_mem_kemenyEdgeDerivSet hconn hxy)

/-- Lower comparison bound against `SimpleGraph.minKemenyEdgeDeriv`. -/
theorem minKemenyEdgeDeriv_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {x y : V} (hxy : x ≠ y) :
    minKemenyEdgeDeriv (Fintype.card V) ≤ G.kemenyEdgeDeriv {s(x, y)} :=
  csInf_le (kemenyEdgeDerivSet_finite _).bddBelow
    (kemenyEdgeDeriv_mem_kemenyEdgeDerivSet hconn hxy)

/-- For `2 ≤ n`, `minKemenyEdgeDeriv n ≤ maxKemenyEdgeDeriv n`. -/
theorem minKemenyEdgeDeriv_le_maxKemenyEdgeDeriv {n : ℕ} (hn : 2 ≤ n) :
    minKemenyEdgeDeriv n ≤ maxKemenyEdgeDeriv n := by
  obtain ⟨v, hv⟩ := kemenyEdgeDerivSet_nonempty hn
  exact (csInf_le (kemenyEdgeDerivSet_finite n).bddBelow hv).trans
    (le_csSup (kemenyEdgeDerivSet_finite n).bddAbove hv)

private lemma kemenyEdgeDerivSet_two : kemenyEdgeDerivSet 2 = {0} := by
  let instTop : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj := inferInstance
  ext v; simp only [mem_kemenyEdgeDerivSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨G, inst, x, y, hconn, hxy, rfl⟩
    have hadj01 : G.Adj 0 1 := by
      obtain ⟨w⟩ := hconn.preconnected 0 1
      cases w with
      | @cons _ b _ hab _ =>
        fin_cases b
        · exact absurd rfl hab.ne
        · exact hab
    have hGtop : G = ⊤ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [hadj01, hadj01.symm]
    subst hGtop
    have hpair : s(x, y) = s((0 : Fin 2), 1) := by
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy
    rw [hpair, kemenyEdgeDeriv_congr_decidable ⊤ inst instTop]
    exact kemenyEdgeDeriv_top_fin_two
  · rintro rfl
    exact ⟨⊤, instTop, 0, 1, connected_top, by decide, kemenyEdgeDeriv_top_fin_two⟩

/-- On `2` vertices, `maxKemenyEdgeDeriv 2 = 0`. -/
@[simp, grind =]
theorem maxKemenyEdgeDeriv_two : maxKemenyEdgeDeriv 2 = 0 := by
  rw [maxKemenyEdgeDeriv_def, kemenyEdgeDerivSet_two, csSup_singleton]

/-- On `2` vertices, `minKemenyEdgeDeriv 2 = 0`. -/
@[simp, grind =]
theorem minKemenyEdgeDeriv_two : minKemenyEdgeDeriv 2 = 0 := by
  rw [minKemenyEdgeDeriv_def, kemenyEdgeDerivSet_two, csInf_singleton]

/-- `lollipopGraphIsoFin` identifies the Kemeny edge derivative of `lollipopGraphFin r s` at
`lollipopFarEdgeFin` with that of `lollipopGraph r s` at `lollipopFarEdge`. -/
@[simp, grind =]
theorem kemenyEdgeDeriv_lollipopGraphFin_farEdge {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hn : 2 ≤ r + s) :
    (lollipopGraphFin r s).kemenyEdgeDeriv {lollipopFarEdgeFin (r + s) hn} =
      (lollipopGraph r s).kemenyEdgeDeriv {lollipopFarEdge hr hs hn} := by
  rw [← map_lollipopGraphIsoFin_lollipopFarEdge hr hs hn,
    (lollipopGraphIsoFin r s).kemenyEdgeDeriv_singleton_map]

/-- **Maximum Kemeny Edge Derivative Lollipop Conjecture** (Albright, Hadaway, Holcombe Pomerance,
Jeffries, Lorenzen, and Nix, 2022): for every `n ≥ 2`, `maxKemenyEdgeDeriv n` is attained on a
lollipop graph `lollipopGraphFin r s` (`1 ≤ r`, `1 ≤ s`, `r + s = n`) at `lollipopFarEdgeFin`, and
`maxKemenyEdgeDeriv n = O(n)` as `n → ∞`. -/
def MaxKemenyEdgeDerivLollipopConjecture : Prop :=
  (∀ n : ℕ, 2 ≤ n →
    ∃ (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s),
      r + s = n ∧
      (lollipopGraphFin r s).kemenyEdgeDeriv
        {lollipopFarEdgeFin (r + s) (Nat.add_le_add hr hs)} = maxKemenyEdgeDeriv n) ∧
  Asymptotics.IsBigO Filter.atTop maxKemenyEdgeDeriv (fun n : ℕ ↦ (n : ℝ))

/-- Definitional unfolding of `SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture`. -/
theorem maxKemenyEdgeDerivLollipopConjecture_def :
    MaxKemenyEdgeDerivLollipopConjecture =
      ((∀ n : ℕ, 2 ≤ n →
        ∃ (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s),
          r + s = n ∧
          (lollipopGraphFin r s).kemenyEdgeDeriv
            {lollipopFarEdgeFin (r + s) (Nat.add_le_add hr hs)} = maxKemenyEdgeDeriv n) ∧
      Asymptotics.IsBigO Filter.atTop maxKemenyEdgeDeriv (fun n : ℕ ↦ (n : ℝ))) := by rfl

/-- Equivalence of `SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture` with the formulation on
`SimpleGraph.lollipopGraph` at `SimpleGraph.lollipopFarEdge`. -/
theorem maxKemenyEdgeDerivLollipopConjecture_iff :
    MaxKemenyEdgeDerivLollipopConjecture ↔
      (∀ n : ℕ, 2 ≤ n →
        ∃ (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s),
          r + s = n ∧
          (lollipopGraph r s).kemenyEdgeDeriv
            {lollipopFarEdge hr hs (Nat.add_le_add hr hs)} = maxKemenyEdgeDeriv n) ∧
      Asymptotics.IsBigO Filter.atTop maxKemenyEdgeDeriv (fun n : ℕ ↦ (n : ℝ)) := by
  rw [maxKemenyEdgeDerivLollipopConjecture_def]
  refine and_congr_left fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun hr ↦ exists_congr fun hs ↦
      and_congr_right fun _ ↦ by rw [kemenyEdgeDeriv_lollipopGraphFin_farEdge hr hs]

/-- Universe-polymorphic instantiation of `SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture`. -/
theorem MaxKemenyEdgeDerivLollipopConjecture.exists_lollipopGraphFin_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconj : MaxKemenyEdgeDerivLollipopConjecture) (hconn : G.Connected) {x y : V} (hxy : x ≠ y) :
    ∃ (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s),
      r + s = Fintype.card V ∧
      G.kemenyEdgeDeriv {s(x, y)} ≤
        (lollipopGraphFin r s).kemenyEdgeDeriv
          {lollipopFarEdgeFin (r + s) (Nat.add_le_add hr hs)} := by
  obtain ⟨r, s, hr, hs, hsum, hmax⟩ :=
    hconj.1 (Fintype.card V) (Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩)
  exact ⟨r, s, hr, hs, hsum, hmax.symm ▸ le_maxKemenyEdgeDeriv hconn hxy⟩

/-- The unordered pair `s(0, n - 1)` of opposite leaf endpoints of `pathGraph n` (`3 ≤ n`). -/
def pathEndPair (n : ℕ) (hn : 3 ≤ n) : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)

/-- Definitional unfolding of `SimpleGraph.pathEndPair`. -/
theorem pathEndPair_def (n : ℕ) (hn : 3 ≤ n) :
    pathEndPair n hn = s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by rfl

/-- `SimpleGraph.pathEndPair n hn` is non-diagonal. -/
theorem pathEndPair_not_isDiag (n : ℕ) (hn : 3 ≤ n) : ¬ (pathEndPair n hn).IsDiag := by
  rw [pathEndPair_def, Sym2.mk_isDiag_iff, Fin.ext_iff]; dsimp; omega

/-- For `3 ≤ n`, the endpoints `0` and `n - 1` are non-adjacent in `pathGraph n`. -/
theorem not_adj_pathEndPair (n : ℕ) (hn : 3 ≤ n) :
    ¬ (pathGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [pathGraph_adj]; dsimp; omega

/-- `SimpleGraph.pathEndPair n hn` is a non-edge of `pathGraph n` for `3 ≤ n`. -/
theorem pathEndPair_not_mem_edgeSet (n : ℕ) (hn : 3 ≤ n) :
    pathEndPair n hn ∉ (pathGraph n).edgeSet := by
  rw [pathEndPair_def, mem_edgeSet]; exact not_adj_pathEndPair n hn

/-- **Minimum Kemeny Edge Derivative Path Conjecture** (Albright, Hadaway, Holcombe Pomerance,
Jeffries, Lorenzen, and Nix, 2022): for every `n ≥ 3`, `minKemenyEdgeDeriv n` is attained on
`pathGraph n` at `pathEndPair n hn`, and this extremal value is `O(n^3)` as `n → ∞`. -/
def MinKemenyEdgeDerivPathConjecture : Prop :=
  (∀ (n : ℕ) (hn : 3 ≤ n),
    (pathGraph n).kemenyEdgeDeriv {pathEndPair n hn} = minKemenyEdgeDeriv n) ∧
  Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ ↦ if hn : 3 ≤ n then (pathGraph n).kemenyEdgeDeriv {pathEndPair n hn} else 0)
    (fun n : ℕ ↦ (n : ℝ) ^ 3)

/-- Definitional unfolding of `SimpleGraph.MinKemenyEdgeDerivPathConjecture`. -/
theorem minKemenyEdgeDerivPathConjecture_def :
    MinKemenyEdgeDerivPathConjecture =
      ((∀ (n : ℕ) (hn : 3 ≤ n),
        (pathGraph n).kemenyEdgeDeriv {pathEndPair n hn} = minKemenyEdgeDeriv n) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ if hn : 3 ≤ n then (pathGraph n).kemenyEdgeDeriv {pathEndPair n hn} else 0)
        (fun n : ℕ ↦ (n : ℝ) ^ 3)) := by rfl

/-- Equivalent formulation of `SimpleGraph.MinKemenyEdgeDerivPathConjecture` expressing the cubic
asymptotic bound directly on `SimpleGraph.minKemenyEdgeDeriv`. -/
theorem minKemenyEdgeDerivPathConjecture_iff :
    MinKemenyEdgeDerivPathConjecture ↔
      (∀ (n : ℕ) (hn : 3 ≤ n),
        (pathGraph n).kemenyEdgeDeriv {pathEndPair n hn} = minKemenyEdgeDeriv n) ∧
      Asymptotics.IsBigO Filter.atTop minKemenyEdgeDeriv (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  rw [minKemenyEdgeDerivPathConjecture_def]
  refine and_congr_right fun hmin ↦ Asymptotics.isBigO_congr ?_ Filter.EventuallyEq.rfl
  exact (Filter.eventually_ge_atTop 3).mono fun n hn ↦ by simp [hn, hmin n hn]

/-- Universe-polymorphic instantiation of `SimpleGraph.MinKemenyEdgeDerivPathConjecture`. -/
theorem MinKemenyEdgeDerivPathConjecture.pathGraph_kemenyEdgeDeriv_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconj : MinKemenyEdgeDerivPathConjecture) (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {x y : V} (hxy : x ≠ y) :
    (pathGraph (Fintype.card V)).kemenyEdgeDeriv {pathEndPair (Fintype.card V) hcard} ≤
      G.kemenyEdgeDeriv {s(x, y)} := by
  rw [hconj.1 (Fintype.card V) hcard]
  exact minKemenyEdgeDeriv_le hconn hxy

end ExtremalAndConjectures

end SimpleGraph
