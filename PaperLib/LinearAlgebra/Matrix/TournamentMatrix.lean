module

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Digraph.TournamentConnectivity
public import PaperLib.Combinatorics.Digraph.TournamentRegularity
public import PaperLib.Combinatorics.Digraph.TournamentSemidegree
public import PaperLib.Combinatorics.Digraph.TriangleSupersaturation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tournament Matrices, Moon's 3-Cycle Bounds, and Shader's Determinant Inequality

This module develops tournament matrices (`Matrix.IsTournamentMatrix`), their correspondence with
`Digraph.IsTournament` via `Matrix.toDigraph` and `PaperLib.Digraph.adjMatrix`, Moon's sharp upper
bounds and equality characterizations for `Digraph.cyclicTriangleCount`, and Shader's determinant
inequality together with singularity and nonsingularity criteria for transitive, regular, and
almost regular tournaments. All results are proved under standard Lean axioms.
-/

public section
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

/-! ### 1. Tournament Matrices and Equivalence with `Digraph.IsTournament` -/

namespace Matrix

/-- A `(0, 1)`-matrix `M : Matrix V V R` satisfying `M + Mᵀ = J - I`. -/
def IsTournamentMatrix {V R : Type*} [DecidableEq V] [Ring R] (M : Matrix V V R) : Prop :=
  (∀ i j, M i j = 0 ∨ M i j = 1) ∧ M + Mᵀ = Matrix.of (fun _ _ ↦ (1 : R)) - 1

/-- Definitional unfolding of `Matrix.IsTournamentMatrix`. -/
theorem isTournamentMatrix_def {V R : Type*} [DecidableEq V] [Ring R] (M : Matrix V V R) :
    M.IsTournamentMatrix =
      ((∀ i j, M i j = 0 ∨ M i j = 1) ∧ M + Mᵀ = Matrix.of (fun _ _ ↦ (1 : R)) - 1) := by rfl

/-- Characterization of `Matrix.IsTournamentMatrix`. -/
@[simp, grind =]
theorem isTournamentMatrix_iff {V R : Type*} [DecidableEq V] [Ring R] {M : Matrix V V R} :
    M.IsTournamentMatrix ↔
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧ M + Mᵀ = Matrix.of (fun _ _ ↦ (1 : R)) - 1 := by
  exact Iff.rfl

/-- The digraph associated to `M : Matrix V V R`, with an arc `u → v` iff `M u v = 1`. -/
def toDigraph {V R : Type*} [One R] (M : Matrix V V R) : Digraph V := ⟨fun u v ↦ M u v = 1⟩

/-- Definitional unfolding of `Matrix.toDigraph`. -/
theorem toDigraph_def {V R : Type*} [One R] (M : Matrix V V R) :
    M.toDigraph = ⟨fun u v ↦ M u v = 1⟩ := by rfl

/-- Adjacency characterization of `Matrix.toDigraph`. -/
@[simp, grind =]
theorem toDigraph_adj {V R : Type*} [One R] (M : Matrix V V R) (u v : V) :
    M.toDigraph.Adj u v ↔ M u v = 1 := by exact Iff.rfl

/-- Every entry of a tournament matrix is `0` or `1`. -/
theorem IsTournamentMatrix.entry_eq_zero_or_one {V R : Type*} [DecidableEq V] [Ring R]
    {M : Matrix V V R} (hM : M.IsTournamentMatrix) (i j : V) : M i j = 0 ∨ M i j = 1 := hM.1 i j

/-- When `2 ≠ 0` in `R`, every diagonal entry of a tournament matrix is `0`. -/
theorem IsTournamentMatrix.diag_eq_zero {V R : Type*} [DecidableEq V] [Ring R]
    (h2 : (2 : R) ≠ 0) {M : Matrix V V R} (hM : M.IsTournamentMatrix) (i : V) : M i i = 0 := by
  have hdiag := congrArg (fun A : Matrix V V R ↦ A i i) hM.2
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply_eq, sub_self] at hdiag
  exact (hM.1 i i).resolve_right fun h1 ↦ h2 (by rwa [h1, one_add_one_eq_two] at hdiag)

/-- Off-diagonal entries `M i j` and `M j i` of a tournament matrix sum to `1`. -/
theorem IsTournamentMatrix.add_symm_eq_one {V R : Type*} [DecidableEq V] [Ring R]
    {M : Matrix V V R} (hM : M.IsTournamentMatrix) {i j : V} (hij : i ≠ j) : M i j + M j i = 1 := by
  simpa [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply_ne hij] using congrArg (fun A : Matrix V V R ↦ A i j) hM.2

/-- The digraph `M.toDigraph` of a tournament matrix `M` (`2 ≠ 0`) is a tournament. -/
theorem IsTournamentMatrix.isTournament_toDigraph {V R : Type*} [DecidableEq V] [Ring R]
    (h2 : (2 : R) ≠ 0) {M : Matrix V V R} (hM : M.IsTournamentMatrix) :
    M.toDigraph.IsTournament := by
  have h10 : (1 : R) ≠ 0 := fun h ↦ h2 (by rw [← one_add_one_eq_two, h, add_zero])
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v hvv ↦ h10 (hvv.symm.trans (hM.diag_eq_zero h2 v)), fun u v huv ↦ ?_⟩
  have hsum := hM.add_symm_eq_one huv; simp only [toDigraph_adj]
  refine ⟨fun h1 h2' ↦ h10 (add_left_cancel (a := (1 : R)) (by
    rw [add_zero]; rwa [h1, h2'] at hsum)),
    fun hne ↦ (hM.1 u v).resolve_left fun h0 ↦ hne (by rwa [h0, zero_add] at hsum)⟩

/-- The adjacency matrix of `M.toDigraph` equals `M`. -/
theorem IsTournamentMatrix.adjMatrix_toDigraph {V R : Type*} [DecidableEq V] [Ring R]
    {M : Matrix V V R} (hM : M.IsTournamentMatrix) : adjMatrix M.toDigraph R = M := by
  classical ext i j; rw [PaperLib.Digraph.adjMatrix_apply]
  split_ifs with hij <;> [exact hij.symm; exact (hM.1 i j).resolve_right hij |>.symm]

/-- Taking `toDigraph` of `D.adjMatrix R` over a nontrivial ring recovers `D`. -/
@[simp]
theorem toDigraph_adjMatrix {V R : Type*} [Ring R] [Nontrivial R] (D : Digraph V) :
    (adjMatrix D R).toDigraph = D := by
  classical ext u v; simp only [toDigraph_adj, PaperLib.Digraph.adjMatrix_apply]
  split_ifs with h <;> simp [h]

end Matrix

namespace Digraph

/-- The adjacency matrix of any tournament is a tournament matrix. -/
theorem IsTournament.isTournamentMatrix_adjMatrix {V R : Type*} [DecidableEq V] [Ring R]
    {D : Digraph V} (hD : D.IsTournament) : (adjMatrix D R).IsTournamentMatrix := by
  classical
  refine ⟨fun i j ↦ by rw [adjMatrix_apply]; split_ifs <;> simp, funext fun i ↦ funext fun j ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, adjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp [hD.isLoopless.not_adj_self i]
  · by_cases hadj : D.Adj i j <;>
      simp [hij, hadj, hD.isOriented.not_adj_symm, (hD.adj_or_adj hij).resolve_left]

/-- Over any characteristic-`0` commutative ring `R`, `D.adjMatrix R` is singular iff
`adjMatrix D ℤ` is singular. -/
theorem det_adjMatrix_map_eq_zero_iff {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [CharZero R] (D : Digraph V) :
    (adjMatrix D R).det = 0 ↔ (adjMatrix D ℤ).det = 0 := by
  have hmap : adjMatrix D R = (adjMatrix D ℤ).map (Int.castRingHom R) := by
    ext i j; classical simp only [adjMatrix_apply, Matrix.map_apply]; split_ifs <;> simp
  rw [hmap, ← (Int.castRingHom R).mapMatrix_apply, ← RingHom.map_det]; simp

end Digraph

namespace Matrix

/-- Equivalence between tournament matrices (`2 ≠ 0`) and adjacency matrices of tournaments. -/
theorem isTournamentMatrix_iff_exists_isTournament {V R : Type*} [DecidableEq V] [Ring R]
    (h2 : (2 : R) ≠ 0) {M : Matrix V V R} :
    M.IsTournamentMatrix ↔ ∃ D : Digraph V, D.IsTournament ∧ M = adjMatrix D R :=
  ⟨fun hM ↦ ⟨M.toDigraph, hM.isTournament_toDigraph h2, hM.adjMatrix_toDigraph.symm⟩,
   by rintro ⟨D, hD, rfl⟩; exact hD.isTournamentMatrix_adjMatrix⟩

/-- Ring homomorphisms preserve `Matrix.IsTournamentMatrix`. -/
theorem IsTournamentMatrix.map_ringHom {V R S : Type*} [DecidableEq V] [Ring R] [Ring S]
    {M : Matrix V V R} (hM : M.IsTournamentMatrix) (φ : R →+* S) :
    (M.map φ).IsTournamentMatrix := by
  refine ⟨fun i j ↦ (hM.1 i j).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h]), funext fun i ↦
    funext fun j ↦ ?_⟩
  have hφ := congrArg φ (congrArg (fun A : Matrix V V R ↦ A i j) hM.2)
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, map_add, map_sub, map_one, Matrix.map_apply] at hφ ⊢
  split_ifs at hφ ⊢ <;> simp_all

/-- Equivalence reindexing preserves `Matrix.IsTournamentMatrix`. -/
theorem IsTournamentMatrix.submatrix_equiv {V W R : Type*} [DecidableEq V] [DecidableEq W]
    [Ring R] {M : Matrix V V R} (hM : M.IsTournamentMatrix) (e : W ≃ V) :
    (M.submatrix e e).IsTournamentMatrix :=
  ⟨fun i j ↦ hM.1 (e i) (e j), funext fun i ↦ funext fun j ↦ by
    simpa [Matrix.submatrix_apply, Matrix.one_apply, e.apply_eq_iff_eq] using
      congrArg (fun A : Matrix V V R ↦ A (e i) (e j)) hM.2⟩

/-- Principal submatrices along an injection preserve `Matrix.IsTournamentMatrix` when `2 ≠ 0`. -/
theorem IsTournamentMatrix.submatrix_inj {V W R : Type*} [DecidableEq V] [DecidableEq W]
    [Ring R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R} (hM : M.IsTournamentMatrix) {f : W → V}
    (hf : Function.Injective f) : (M.submatrix f f).IsTournamentMatrix := by
  refine ⟨fun i j ↦ hM.1 (f i) (f j), funext fun i ↦ funext fun j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp [hM.diag_eq_zero h2 (f i)]
  · simpa [Matrix.submatrix_apply, Matrix.one_apply, hij] using
      hM.add_symm_eq_one (fun h ↦ hij (hf h))

/-- Row sums of a tournament matrix agree with outdegrees of `M.toDigraph`. -/
theorem IsTournamentMatrix.outDegree_toDigraph_eq {V R : Type*} [Fintype V] [DecidableEq V]
    [Ring R] {M : Matrix V V R} (hM : M.IsTournamentMatrix) (i : V) :
    (M.toDigraph.outDegree i : R) = ∑ j : V, M i j := by
  have h := (Digraph.sum_adjMatrix_row M.toDigraph R i).symm; rwa [hM.adjMatrix_toDigraph] at h

/-- Score vector formula for cyclic triangles on a tournament matrix `M` over `[Field K]`. -/
theorem IsTournamentMatrix.cyclicTriangleCount_eq_mulVec_one {V K : Type*} [Fintype V]
    [DecidableEq V] [Field K] [CharZero K] {M : Matrix V V K} (hM : M.IsTournamentMatrix) :
    (M.toDigraph.cyclicTriangleCount : K) =
      ((Fintype.card V).choose 3 : K) -
        ∑ i : V, (M *ᵥ fun _ ↦ (1 : K)) i * ((M *ᵥ fun _ ↦ (1 : K)) i - 1) / 2 := by
  have hcast : (M.toDigraph.cyclicTriangleCount : K) +
      ∑ v : V, ((M.toDigraph.outDegree v).choose 2 : K) = ((Fintype.card V).choose 3 : K) := by
    exact_mod_cast (hM.isTournament_toDigraph (by
      norm_num : (2 : K) ≠ 0)).cyclicTriangleCount_add_sum_outDegree_choose_two
  have hsum : ∀ i : V, ((M.toDigraph.outDegree i).choose 2 : K) =
      (M *ᵥ fun _ ↦ (1 : K)) i * ((M *ᵥ fun _ ↦ (1 : K)) i - 1) / 2 := fun i ↦ by
    have hrow : (M *ᵥ fun _ ↦ (1 : K)) i = (M.toDigraph.outDegree i : K) := by
      simp [mulVec, dotProduct, hM.outDegree_toDigraph_eq i]
    rw [hrow, Nat.choose_two_right,
      Nat.cast_div (Nat.even_mul_pred_self (M.toDigraph.outDegree i)).two_dvd (by norm_num)]
    cases M.toDigraph.outDegree i with | zero => simp | succ d => push_cast; ring
  simp_rw [hsum] at hcast; exact eq_sub_of_add_eq hcast

end Matrix

/-! ### 2. Moon's Maximum 3-Cycle Bound, Regular and Almost Regular Tournaments -/

namespace Digraph

private lemma two_mul_choose_two (n : ℕ) :
    (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    have hz : (2 : ℤ) * ((k + 1).choose 2 : ℤ) = ((k + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ) := by
      exact_mod_cast (by rw [Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd, Nat.add_sub_cancel] :
        2 * (k + 1).choose 2 = (k + 1) * k)
    push_cast at hz ⊢; linarith

private lemma six_mul_choose_three (n : ℕ) :
    (6 : ℤ) * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  rcases n with _ | _ | k
  · simp
  · simp [Nat.choose_eq_zero_of_lt]
  · have hd := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 3
    rw [show Nat.factorial 3 = 6 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one, show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at hd
    have hz : (6 : ℤ) * ((k + 2).choose 3 : ℤ) =
        ((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ) := by
      exact_mod_cast (by linarith : 6 * (k + 2).choose 3 = (k + 2) * (k + 1) * k)
    push_cast at hz ⊢; linarith

private lemma card_subtype_ne_eq {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  change Fintype.card {w : V // ¬ w = v} = Fintype.card V - 1
  rw [Fintype.card_subtype_compl (fun w : V ↦ w = v),
    (Fintype.card_unique : Fintype.card {w : V // w = v} = 1)]

private lemma outDegree_induce_ne_eq {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (v : V) (u : {w : V | w ≠ v}) :
    (D.induce {w : V | w ≠ v}).outDegree u =
      by classical exact if D.Adj u.1 v then D.outDegree u.1 - 1 else D.outDegree u.1 := by
  classical
  let R := D.induce {w : V | w ≠ v}
  have himg : (Subtype.val '' R.outNeighborSet u).ncard = R.outDegree u := by
    rw [outDegree_eq_ncard, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hsub : Subtype.val '' R.outNeighborSet u = {w : V | w ≠ v ∧ D.Adj u.1 w} := by
    ext w; simp only [Set.mem_image, mem_outNeighborSet_iff, Set.mem_ofPred_eq, Subtype.exists,
      R, induce_adj]
    exact ⟨fun ⟨a, ha, hau, haeq⟩ ↦ haeq ▸ ⟨ha, hau⟩, fun ⟨hw, huw⟩ ↦ ⟨w, hw, huw, rfl⟩⟩
  split_ifs with huv
  · have hvnot : v ∉ Subtype.val '' R.outNeighborSet u := fun h ↦ by rw [hsub] at h; exact h.1 rfl
    have hins : insert v (Subtype.val '' R.outNeighborSet u) = D.outNeighborSet u.1 := by
      rw [hsub]; ext w; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, mem_outNeighborSet_iff]
      exact ⟨fun h ↦ h.elim (· ▸ huv) And.right,
        fun huw ↦ by by_cases hwv : w = v <;> [exact .inl hwv; exact .inr ⟨hwv, huw⟩]⟩
    have hnc : D.outDegree u.1 = R.outDegree u + 1 := by
      rw [outDegree_eq_ncard, ← hins, Set.ncard_insert_of_notMem hvnot (Set.toFinite _), himg]
    change R.outDegree u = D.outDegree u.1 - 1; omega
  · have heq : Subtype.val '' R.outNeighborSet u = D.outNeighborSet u.1 := by
      rw [hsub]; ext w; simp only [Set.mem_ofPred_eq, mem_outNeighborSet_iff]
      exact ⟨And.right, fun huw ↦ ⟨fun hwv ↦ huv (hwv ▸ huw), huw⟩⟩
    rw [← himg, heq, outDegree_eq_ncard]

/-- Every rotational tournament `rotationalTournament m` on `Fin (2 * m + 1)` is regular. -/
theorem isRegularTournament_rotationalTournament (m : ℕ) :
    (rotationalTournament m).IsRegularTournament :=
  ⟨isTournament_rotationalTournament m, fun v ↦ by
    rw [outDegree_rotationalTournament, inDegree_rotationalTournament]⟩

/-- Every odd order `2 * m + 1` admits a regular tournament. -/
theorem exists_isRegularTournament_odd (m : ℕ) :
    ∃ D : Digraph (Fin (2 * m + 1)), D.IsRegularTournament :=
  ⟨rotationalTournament m, isRegularTournament_rotationalTournament m⟩

/-- Every odd order `n` admits a regular tournament. -/
theorem exists_isRegularTournament_of_odd {n : ℕ} (hn : Odd n) :
    ∃ D : Digraph (Fin n), D.IsRegularTournament := by
  obtain ⟨m, rfl⟩ := hn; exact exists_isRegularTournament_odd m

/-- Deleting any vertex from a regular tournament of order `n ≥ 3` is almost regular. -/
theorem IsRegularTournament.induce_ne_isAlmostRegularTournament {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hD : D.IsRegularTournament) (hn : 3 ≤ Fintype.card V)
    (v : V) : (D.induce {w : V | w ≠ v}).IsAlmostRegularTournament := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m, hm, hdeg⟩ := hD.exists_card_eq_two_mul_add_one
  let R := D.induce {w : V | w ≠ v}
  have hRT : R.IsTournament := hD.isTournament.induce _
  have hRcard : Fintype.card {w : V | w ≠ v} = 2 * m := by rw [card_subtype_ne_eq v, hm]; omega
  have hneR : Nonempty {w : V | w ≠ v} := Fintype.card_pos_iff.mp (by omega)
  have habs1 : ∀ u : {w : V | w ≠ v}, Int.natAbs ((R.outDegree u : ℤ) - R.inDegree u) = 1 :=
    fun u ↦ by
      have hsum := hRT.outDegree_add_inDegree u
      have hout := @outDegree_induce_ne_eq _ _ _ D v u
      change R.outDegree u = _ at hout; rw [(hdeg u.1).2] at hout; rw [hRcard] at hsum
      split_ifs at hout <;> omega
  obtain ⟨u₀, hu₀⟩ := R.exists_irregularity_eq_natAbs
  exact ⟨hRT, hu₀.symm.trans (habs1 u₀)⟩

/-- Every positive even order `2 * m` (`1 ≤ m`) admits an almost regular tournament. -/
theorem exists_isAlmostRegularTournament_even {m : ℕ} (hm : 1 ≤ m) :
    ∃ D : Digraph (Fin (2 * m)), D.IsAlmostRegularTournament := by
  let R := rotationalTournament m
  have hR := (isRegularTournament_rotationalTournament m).induce_ne_isAlmostRegularTournament
    (by rw [Fintype.card_fin]; omega) 0
  let e : {w : Fin (2 * m + 1) | w ≠ 0} ≃ Fin (2 * m) :=
    Fintype.equivFinOfCardEq (by rw [card_subtype_ne_eq 0, Fintype.card_fin]; omega)
  exact ⟨(R.induce _).mapEquiv e, ((R.induce _).isoMapEquiv e).isAlmostRegularTournament_iff.mpr hR⟩

/-- Every even order `n ≥ 2` admits an almost regular tournament. -/
theorem exists_isAlmostRegularTournament_of_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    ∃ D : Digraph (Fin n), D.IsAlmostRegularTournament := by
  obtain ⟨m, rfl⟩ := hn
  rw [show m + m = 2 * m by omega]; exact exists_isAlmostRegularTournament_even (by omega)

private lemma sum_outDegree_int {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsTournament) :
    (2 : ℤ) * ∑ v : V, (D.outDegree v : ℤ) =
      (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) := by
  rw [show ∑ v : V, (D.outDegree v : ℤ) = ((Fintype.card V).choose 2 : ℤ) from by
    exact_mod_cast D.sum_outDegree_eq_arcCount.trans hD.arcCount_eq_choose_two, two_mul_choose_two]

private lemma four_mul_cyclicTriangleCount_add_sq_odd {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {m : ℕ} (hm : Fintype.card V = 2 * m + 1) :
    4 * (D.cyclicTriangleCount : ℤ) + 2 * ∑ v : V, ((D.outDegree v : ℤ) - m) ^ 2 =
      ((2 * m + 2).choose 3 : ℤ) := by
  have hadd : (D.cyclicTriangleCount : ℤ) + ∑ v : V, ((D.outDegree v).choose 2 : ℤ) =
      ((2 * m + 1).choose 3 : ℤ) := by
    have := hD.cyclicTriangleCount_add_sum_outDegree_choose_two
    rw [hm] at this; exact_mod_cast this
  have hdeg_sum : ∑ v : V, (D.outDegree v : ℤ) = (m : ℤ) * (2 * m + 1) := by
    have h := sum_outDegree_int hD; rw [hm] at h; push_cast at h; linarith
  have hchoose_sum : (2 : ℤ) * ∑ v : V, ((D.outDegree v).choose 2 : ℤ) =
      ∑ v : V, ((D.outDegree v : ℤ) - m) ^ 2 + (m : ℤ) * ((m : ℤ) - 1) * (2 * m + 1) := by
    rw [Finset.mul_sum]
    simp_rw [show ∀ v : V, (2 : ℤ) * ((D.outDegree v).choose 2 : ℤ) =
      ((D.outDegree v : ℤ) - m) ^ 2 + (2 * (m : ℤ) - 1) * (D.outDegree v : ℤ) - (m : ℤ) ^ 2
      from fun v ↦ by rw [two_mul_choose_two]; ring, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hdeg_sum, Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]
    push_cast; ring
  have h6_a := six_mul_choose_three (2 * m + 1); have h6_b := six_mul_choose_three (2 * m + 2)
  push_cast at h6_a h6_b; linarith

private lemma two_mul_cyclicTriangleCount_add_mul_even {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {m : ℕ} (hm : Fintype.card V = 2 * m) :
    2 * (D.cyclicTriangleCount : ℤ) +
      ∑ v : V, ((D.outDegree v : ℤ) - m) * ((D.outDegree v : ℤ) - (m - 1)) =
      4 * ((m + 1).choose 3 : ℤ) := by
  have hadd : (D.cyclicTriangleCount : ℤ) + ∑ v : V, ((D.outDegree v).choose 2 : ℤ) =
      ((2 * m).choose 3 : ℤ) := by
    have := hD.cyclicTriangleCount_add_sum_outDegree_choose_two
    rw [hm] at this; exact_mod_cast this
  have hdeg_sum : ∑ v : V, (D.outDegree v : ℤ) = (m : ℤ) * (2 * m - 1) := by
    have h := sum_outDegree_int hD; rw [hm] at h; push_cast at h; linarith
  have hchoose_sum : (2 : ℤ) * ∑ v : V, ((D.outDegree v).choose 2 : ℤ) =
      ∑ v : V, ((D.outDegree v : ℤ) - m) * ((D.outDegree v : ℤ) - (m - 1)) +
        2 * (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by
    rw [Finset.mul_sum]
    simp_rw [show ∀ v : V, (2 : ℤ) * ((D.outDegree v).choose 2 : ℤ) =
      ((D.outDegree v : ℤ) - m) * ((D.outDegree v : ℤ) - (m - 1)) +
        (2 * (m : ℤ) - 2) * (D.outDegree v : ℤ) - (m : ℤ) * ((m : ℤ) - 1)
      from fun v ↦ by rw [two_mul_choose_two]; ring, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hdeg_sum, Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]
    push_cast; ring
  have h6_a := six_mul_choose_three (2 * m); have h6_b := six_mul_choose_three (m + 1)
  push_cast at h6_a h6_b; linarith

private lemma int_sub_mul_sub_one_nonneg (x m : ℤ) : 0 ≤ (x - m) * (x - (m - 1)) := by
  rcases le_or_gt m x with h | h <;>
    [exact mul_nonneg (by omega) (by omega); exact mul_nonneg_of_nonpos_of_nonpos (by omega)
      (by omega)]

/-- **Moon's upper bound (odd order, integer form)**: `4 * C₃(D) ≤ (n + 1).choose 3`. -/
theorem IsTournament.four_mul_cyclicTriangleCount_le_of_odd {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hodd : Odd (Fintype.card V)) :
    4 * D.cyclicTriangleCount ≤ (Fintype.card V + 1).choose 3 := by
  obtain ⟨m, hm⟩ := hodd; have hid := four_mul_cyclicTriangleCount_add_sq_odd hD hm
  have hsq : 0 ≤ ∑ v : V, ((D.outDegree v : ℤ) - m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnat : 4 * D.cyclicTriangleCount ≤ (2 * m + 2).choose 3 := by
    exact_mod_cast
      (by linarith : (4 : ℤ) * (D.cyclicTriangleCount : ℤ) ≤ ((2 * m + 2).choose 3 : ℤ))
  simpa [hm, add_assoc] using hnat

/-- **Moon's upper bound (odd order, rational form)**: `C₃(D) ≤ (1 / 4) * (n + 1).choose 3`. -/
theorem IsTournament.cyclicTriangleCount_le_rat_of_odd {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hodd : Odd (Fintype.card V)) :
    (D.cyclicTriangleCount : ℚ) ≤ ((Fintype.card V + 1).choose 3 : ℚ) / 4 := by
  have h : (4 : ℚ) * (D.cyclicTriangleCount : ℚ) ≤ ((Fintype.card V + 1).choose 3 : ℚ) := by
    exact_mod_cast hD.four_mul_cyclicTriangleCount_le_of_odd hodd
  linarith

/-- **Moon's equality characterization (odd order, integer form)**: `4 * C₃(D) = (n + 1).choose 3`
if and only if `D` is regular. -/
theorem IsTournament.four_mul_cyclicTriangleCount_eq_iff_isRegularTournament {V : Type*}
    [Fintype V] {D : Digraph V} (hD : D.IsTournament) (hodd : Odd (Fintype.card V)) :
    4 * D.cyclicTriangleCount = (Fintype.card V + 1).choose 3 ↔ D.IsRegularTournament := by
  obtain ⟨m, hm⟩ := hodd; have hid := four_mul_cyclicTriangleCount_add_sq_odd hD hm
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
  · have hzeq : (4 : ℤ) * (D.cyclicTriangleCount : ℤ) = ((2 * m + 2).choose 3 : ℤ) := by
      exact_mod_cast
        (by simpa [hm, add_assoc] using heq : 4 * D.cyclicTriangleCount = (2 * m + 2).choose 3)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (by linarith : ∑ v : V, ((D.outDegree v : ℤ) - m) ^ 2 = 0)
    refine ⟨hD, fun v ↦ ?_⟩
    have hv := sq_eq_zero_iff.mp (hall v (Finset.mem_univ v))
    have hsum := hD.outDegree_add_inDegree v; rw [hm] at hsum; omega
  · obtain ⟨n, hn, hdeg⟩ := hreg.exists_card_eq_two_mul_add_one
    have hsum0 : ∑ v : V, ((D.outDegree v : ℤ) - m) ^ 2 = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by simp [(by omega : n = m) ▸ (hdeg v).2]
    have hnat : 4 * D.cyclicTriangleCount = (2 * m + 2).choose 3 := by
      exact_mod_cast
        (by linarith : (4 : ℤ) * (D.cyclicTriangleCount : ℤ) = ((2 * m + 2).choose 3 : ℤ))
    simpa [hm, add_assoc] using hnat

/-- **Moon's equality characterization (odd order, rational form)**:
`C₃(D) = (1 / 4) * (n + 1).choose 3` if and only if `D` is regular. -/
theorem IsTournament.cyclicTriangleCount_eq_rat_iff_isRegularTournament {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hodd : Odd (Fintype.card V)) :
    (D.cyclicTriangleCount : ℚ) = ((Fintype.card V + 1).choose 3 : ℚ) / 4 ↔
      D.IsRegularTournament := by
  rw [← hD.four_mul_cyclicTriangleCount_eq_iff_isRegularTournament hodd]
  refine ⟨fun h ↦ Nat.cast_injective (by
      push_cast; linarith : ((4 * D.cyclicTriangleCount : ℕ) : ℚ) =
        (((Fintype.card V + 1).choose 3 : ℕ) : ℚ)), fun h ↦ ?_⟩
  have hq : (4 : ℚ) * (D.cyclicTriangleCount : ℚ) = ((Fintype.card V + 1).choose 3 : ℚ) := by
    exact_mod_cast h
  linarith

/-- **Moon's upper bound (even order)**: `C₃(D) ≤ 2 * (n / 2 + 1).choose 3`. -/
theorem IsTournament.cyclicTriangleCount_le_of_even {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (heven : Even (Fintype.card V)) :
    D.cyclicTriangleCount ≤ 2 * (Fintype.card V / 2 + 1).choose 3 := by
  obtain ⟨m, hm⟩ := heven; have hm' : Fintype.card V = 2 * m := by omega
  have hid := two_mul_cyclicTriangleCount_add_mul_even hD hm'
  have hnonneg : 0 ≤ ∑ v : V, ((D.outDegree v : ℤ) - m) * ((D.outDegree v : ℤ) - (m - 1)) :=
    Finset.sum_nonneg fun v _ ↦ int_sub_mul_sub_one_nonneg _ _
  have hnat : D.cyclicTriangleCount ≤ 2 * (m + 1).choose 3 := by
    exact_mod_cast (by linarith : (D.cyclicTriangleCount : ℤ) ≤ 2 * ((m + 1).choose 3 : ℤ))
  simpa [hm', Nat.mul_div_right _ (by decide : 0 < 2)] using hnat

/-- **Moon's equality characterization (even order)**: a nonempty tournament `D` of even order `n`
achieves `C₃(D) = 2 * (n / 2 + 1).choose 3` if and only if `D` is almost regular. -/
theorem IsTournament.cyclicTriangleCount_eq_iff_isAlmostRegularTournament {V : Type*}
    [Fintype V] [Nonempty V] {D : Digraph V} (hD : D.IsTournament)
    (heven : Even (Fintype.card V)) :
    D.cyclicTriangleCount = 2 * (Fintype.card V / 2 + 1).choose 3 ↔
      D.IsAlmostRegularTournament := by
  obtain ⟨m, hm⟩ := heven; have hm' : Fintype.card V = 2 * m := by omega
  have hm1 : 1 ≤ m := by have := Fintype.card_pos (α := V); omega
  have hid := two_mul_cyclicTriangleCount_add_mul_even hD hm'
  rw [show Fintype.card V / 2 = m by omega]
  refine ⟨fun heq ↦ ?_, fun halm ↦ ?_⟩
  · have hzeq : (2 : ℤ) * (D.cyclicTriangleCount : ℤ) = 4 * ((m + 1).choose 3 : ℤ) := by
      exact_mod_cast (by omega : 2 * D.cyclicTriangleCount = 4 * (m + 1).choose 3)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ ↦ int_sub_mul_sub_one_nonneg (D.outDegree w : ℤ) m)).mp (by linarith)
    have habs1 : ∀ v : V, Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) = 1 := fun v ↦ by
      have hsum := hD.outDegree_add_inDegree v; rw [hm'] at hsum
      rcases mul_eq_zero.mp (hall v (Finset.mem_univ v)) with h1 | h2 <;> omega
    obtain ⟨v₀, hv₀⟩ := D.exists_irregularity_eq_natAbs
    exact ⟨hD, hv₀.symm.trans (habs1 v₀)⟩
  · obtain ⟨n, _, hn, hdeg, _⟩ := halm.exists_card_eq_two_mul_and_degree_count
    have hsum0 : ∑ v : V, ((D.outDegree v : ℤ) - m) * ((D.outDegree v : ℤ) - (m - 1)) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        rcases hdeg v with ⟨_, hout⟩ | ⟨_, hout⟩
        · rw [show (D.outDegree v : ℤ) = (m : ℤ) - 1 by omega, sub_self, mul_zero]
        · rw [show (D.outDegree v : ℤ) = (m : ℤ) by omega, sub_self, zero_mul]
    exact_mod_cast (by linarith : (D.cyclicTriangleCount : ℤ) = 2 * ((m + 1).choose 3 : ℤ))

/-- Universal Moon bound for every finite tournament `D` of order `n`:
`4 * C₃(D) ≤ (n + 1).choose 3`. -/
theorem IsTournament.four_mul_cyclicTriangleCount_le_choose_add_one {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) :
    4 * D.cyclicTriangleCount ≤ (Fintype.card V + 1).choose 3 := by
  rcases Nat.even_or_odd (Fintype.card V) with hev | hodd
  · obtain ⟨m, hm⟩ := hev; have hm' : Fintype.card V = 2 * m := by omega
    have hle := hD.cyclicTriangleCount_le_of_even ⟨m, hm⟩
    rw [hm', Nat.mul_div_right _ (by decide : 0 < 2)] at hle
    have h1 := six_mul_choose_three (m + 1); have h2 := six_mul_choose_three (2 * m + 1)
    push_cast at h1 h2
    have hcmp : 8 * (m + 1).choose 3 ≤ (2 * m + 1).choose 3 := by
      exact_mod_cast (by nlinarith : (8 * ((m + 1).choose 3 : ℤ)) ≤ ((2 * m + 1).choose 3 : ℤ))
    rw [hm']; omega
  · exact hD.four_mul_cyclicTriangleCount_le_of_odd hodd

end Digraph

namespace Matrix

/-- **Moon's upper bound for tournament matrices (odd order, integer form)** over `2 ≠ 0`. -/
theorem IsTournamentMatrix.four_mul_cyclicTriangleCount_le_of_odd {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R}
    (hM : M.IsTournamentMatrix) (hodd : Odd (Fintype.card V)) :
    4 * M.toDigraph.cyclicTriangleCount ≤ (Fintype.card V + 1).choose 3 :=
  (hM.isTournament_toDigraph h2).four_mul_cyclicTriangleCount_le_of_odd hodd

/-- **Moon's upper bound and equality for tournament matrices (odd order, rational form)**. -/
theorem IsTournamentMatrix.cyclicTriangleCount_le_rat_of_odd {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R}
    (hM : M.IsTournamentMatrix) (hodd : Odd (Fintype.card V)) :
    (M.toDigraph.cyclicTriangleCount : ℚ) ≤ ((Fintype.card V + 1).choose 3 : ℚ) / 4 ∧
      ((M.toDigraph.cyclicTriangleCount : ℚ) = ((Fintype.card V + 1).choose 3 : ℚ) / 4 ↔
        M.toDigraph.IsRegularTournament) :=
  ⟨(hM.isTournament_toDigraph h2).cyclicTriangleCount_le_rat_of_odd hodd,
    (hM.isTournament_toDigraph h2).cyclicTriangleCount_eq_rat_iff_isRegularTournament hodd⟩

/-- **Moon's upper bound and equality for tournament matrices (even order)**. -/
theorem IsTournamentMatrix.cyclicTriangleCount_le_of_even {V R : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [CommRing R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R}
    (hM : M.IsTournamentMatrix) (heven : Even (Fintype.card V)) :
    M.toDigraph.cyclicTriangleCount ≤ 2 * (Fintype.card V / 2 + 1).choose 3 ∧
      (M.toDigraph.cyclicTriangleCount = 2 * (Fintype.card V / 2 + 1).choose 3 ↔
        M.toDigraph.IsAlmostRegularTournament) :=
  ⟨(hM.isTournament_toDigraph h2).cyclicTriangleCount_le_of_even heven,
    (hM.isTournament_toDigraph h2).cyclicTriangleCount_eq_iff_isAlmostRegularTournament heven⟩

end Matrix

/-! ### 3. Shader's Inequality and Tournament Determinant Criteria -/

namespace Digraph

private lemma det_adjMatrix_eq_zero_of_outDegree_eq_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {D : Digraph V} {v : V} (hv : D.outDegree v = 0) : (adjMatrix D R).det = 0 := by
  classical
  exact Matrix.det_eq_zero_of_row_eq_zero v fun j ↦ by
    rw [adjMatrix_apply]; simp [outDegree_eq_zero_iff.mp hv j]

/-- **Shader's Inequality (integer form)**: any singular tournament satisfies
`4 * C₃(D) ≤ n.choose 3`. -/
theorem IsTournament.four_mul_cyclicTriangleCount_le_of_det_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hD : D.IsTournament) (hsing : (adjMatrix D ℤ).det = 0) :
    4 * D.cyclicTriangleCount ≤ (Fintype.card V).choose 3 := by
  set n : ℕ := Fintype.card V
  by_cases hn : n ≤ 1
  · have := hD.cyclicTriangleCount_eq; rw [Nat.choose_eq_zero_of_lt (by omega)] at this; omega
  have hcard_q : (Fintype.card V : ℚ) = n := rfl
  have hnq_pos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (1 : ℚ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  let M : Matrix V V ℚ := adjMatrix D ℚ
  have hM := hD.isTournamentMatrix_adjMatrix (R := ℚ)
  obtain ⟨v, hv0, hMv⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr ((det_adjMatrix_map_eq_zero_iff D).mpr hsing)
  let α : ℚ := ∑ i, v i; let β : ℚ := ∑ i, v i ^ 2
  have hMrow : ∀ i, ∑ j, M i j * v j = 0 := fun i ↦ by
    simpa [M, Matrix.mulVec, dotProduct] using congrFun hMv i
  have hsum_ij : ∑ i, ∑ j, M i j * (v i * v j) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [show ∑ j, M i j * (v i * v j) = v i * ∑ j, M i j * v j from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring, hMrow i, mul_zero]
  have hsum_ji : ∑ i, ∑ j, M j i * (v i * v j) = 0 := by
    rw [Finset.sum_comm]; simpa [mul_comm (v _) (v _)] using hsum_ij
  have hMsum : ∀ i j, M i j + M j i = if i = j then 0 else 1 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [M, hM.diag_eq_zero (by norm_num) i]
    · simpa [hij] using hM.add_symm_eq_one hij
  have hαβ : α ^ 2 = β := by
    have h0 : ∑ i, ∑ j, (M i j + M j i) * (v i * v j) = 0 := by
      simp_rw [add_mul, Finset.sum_add_distrib, hsum_ij, hsum_ji, add_zero]
    have h1 : ∑ i, ∑ j, v i * v j = α ^ 2 := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have h2 : (∑ i : V, ∑ j : V, if i = j then v i ^ 2 else 0) = β :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite_eq]
    have hsub : ∑ i, ∑ j, (M i j + M j i) * (v i * v j) = α ^ 2 - β := by
      rw [← h1, ← h2, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hMsum i j]; split_ifs with hij <;> [subst hij; skip] <;> ring
    linarith
  have hβ_pos : 0 < β := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hα_ne : α ≠ 0 := fun h ↦ by rw [h, sq, mul_zero] at hαβ; linarith
  let s : V → ℚ := fun i ↦ D.outDegree i
  let d : V → ℚ := fun i ↦ 2 * s i - (n - 1); let w : V → ℚ := fun i ↦ n * v i - α
  have hs_sum : 2 * ∑ i, s i = n * (n - 1) := by
    have hq := congrArg (Int.cast (R := ℚ)) (sum_outDegree_int hD)
    push_cast at hq; simpa [s, n] using hq
  have hd_sum : ∑ i, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard_q]; linarith [hs_sum]
  have hd_eq : ∀ i, d i = ∑ j, (M i j - M j i) := fun i ↦ by
    have hq : s i + D.inDegree i = n - 1 := by
      have h := congrArg (Nat.cast (R := ℚ)) (hD.outDegree_add_inDegree i)
      rw [Nat.cast_add, Nat.cast_sub (by omega)] at h; exact h
    rw [Finset.sum_sub_distrib, D.sum_adjMatrix_row ℚ i, D.sum_adjMatrix_col ℚ i]
    dsimp [d]; linarith
  have hdv : ∑ i, d i * v i = (n - 1) * α := by
    have hterm : ∀ j, ∑ i, M i j * v i = α - v j := fun j ↦ by
      have haddj : ∑ i, (M i j + M j i) * v i = α - v j := by
        rw [show α - v j = ∑ i, (v i - if i = j then v i else 0) from by
          rw [Finset.sum_sub_distrib]; simp [α]]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hMsum i j]; split_ifs with hij <;> [subst hij; skip] <;> ring
      simpa [add_mul, Finset.sum_add_distrib, hMrow j] using haddj
    rw [show ∑ i, d i * v i = (∑ j, ∑ i, M i j * v i) - ∑ j, ∑ i, M j i * v i from by
      simp_rw [hd_eq, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.sum_comm (f := fun i j ↦ M i j * v i),
        Finset.sum_comm (f := fun i j ↦ M j i * v i)]]
    simp_rw [hterm, hMrow, Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_q]; ring
  have hdw : ∑ i, d i * w i = n * (n - 1) * α := by
    rw [show ∑ i, d i * w i = n * ∑ i, d i * v i - α * ∑ i, d i from by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [w]; ring, hdv, hd_sum]; ring
  have hw2 : ∑ i, w i ^ 2 = n * (n - 1) * α ^ 2 := by
    have hsq : ∑ i, w i ^ 2 = ∑ i, (n ^ 2 * v i ^ 2 - 2 * n * α * v i + α ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; ring
    rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_q]
    change n ^ 2 * β - 2 * n * α * α + n * α ^ 2 = _; rw [← hαβ]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d w; rw [hdw, hw2] at hcs
  have hd_lb : (n : ℚ) * (n - 1) ≤ ∑ i, d i ^ 2 :=
    le_of_mul_le_mul_right (by linarith [hcs, show ((n : ℚ) * (n - 1) * α) ^ 2 =
      (n * (n - 1)) * (n * (n - 1) * α ^ 2) by ring])
      (mul_pos (mul_pos hnq_pos hnm1_pos) (sq_pos_of_ne_zero hα_ne))
  have hd2_eq : ∑ i, d i ^ 2 = 4 * ∑ i, s i ^ 2 - n * (n - 1) ^ 2 := by
    have hsq : ∑ i, d i ^ 2 = ∑ i, (4 * s i ^ 2 - 4 * (n - 1) * s i + (n - 1) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; ring
    rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_q]; nlinarith [hs_sum]
  have hs2_lb : (n : ℚ) ^ 2 * (n - 1) ≤ 4 * ∑ i, s i ^ 2 := by nlinarith
  have hadd_q : (D.cyclicTriangleCount : ℚ) + ∑ i, ((D.outDegree i).choose 2 : ℚ) = n.choose 3 :=
    by exact_mod_cast hD.cyclicTriangleCount_add_sum_outDegree_choose_two
  have hch_eq : (8 : ℚ) * ∑ i, ((D.outDegree i).choose 2 : ℚ) =
      4 * ∑ i, s i ^ 2 - 2 * n * (n - 1) := by
    have hpt : ∀ i, (8 : ℚ) * ((D.outDegree i).choose 2 : ℚ) = 4 * s i ^ 2 - 4 * s i := fun i ↦ by
      have hq := congrArg (Int.cast (R := ℚ)) (two_mul_choose_two (D.outDegree i))
      push_cast at hq; change (2 : ℚ) * ((D.outDegree i).choose 2 : ℚ) = s i * (s i - 1) at hq
      linarith
    rw [Finset.mul_sum]; simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith [hs_sum]
  have h6n3 : (6 : ℚ) * n.choose 3 = n * (n - 1) * (n - 2) := by
    exact_mod_cast six_mul_choose_three n
  exact_mod_cast (by nlinarith : (4 : ℚ) * D.cyclicTriangleCount ≤ n.choose 3)

/-- **Shader's Inequality (rational form)**: `C₃(D) ≤ (1 / 4) * n.choose 3`. -/
theorem IsTournament.cyclicTriangleCount_le_rat_of_det_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hD : D.IsTournament) (hsing : (adjMatrix D ℤ).det = 0) :
    (D.cyclicTriangleCount : ℚ) ≤ ((Fintype.card V).choose 3 : ℚ) / 4 := by
  have h : (4 : ℚ) * D.cyclicTriangleCount ≤ (Fintype.card V).choose 3 := by
    exact_mod_cast hD.four_mul_cyclicTriangleCount_le_of_det_eq_zero hsing
  linarith

/-- Contrapositive of Shader's inequality: `n.choose 3 < 4 * C₃(D)` forces nonsingularity. -/
theorem IsTournament.det_adjMatrix_ne_zero_of_cyclicTriangleCount_gt {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {D : Digraph V} (hD : D.IsTournament)
    (hgt : (Fintype.card V).choose 3 < 4 * D.cyclicTriangleCount) :
    (adjMatrix D R).det ≠ 0 := fun hsing ↦ by
  have :=
    hD.four_mul_cyclicTriangleCount_le_of_det_eq_zero ((det_adjMatrix_map_eq_zero_iff D).mp hsing)
  omega

/-- Any transitive tournament of order `n ≥ 1` has singular adjacency matrix over `R`. -/
theorem IsTournament.det_adjMatrix_eq_zero_of_isTrans {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {D : Digraph V} (hD : D.IsTournament) (htrans : IsTrans V D.Adj)
    (hn : 1 ≤ Fintype.card V) : (adjMatrix D R).det = 0 := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨v, hv⟩ := (hD.isTrans_iff_isAcyclic.mp htrans).exists_isSink
  exact det_adjMatrix_eq_zero_of_outDegree_eq_zero (isSink_iff_outDegree_eq_zero.mp hv)

/-- Regular tournaments of order `n ≥ 3` have nonsingular adjacency matrix over `[CharZero R]`. -/
theorem IsRegularTournament.det_adjMatrix_ne_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [CharZero R] {D : Digraph V} (hreg : D.IsRegularTournament)
    (hn : 3 ≤ Fintype.card V) : (adjMatrix D R).det ≠ 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hT := hreg.isTournament
  have heq := (hT.four_mul_cyclicTriangleCount_eq_iff_isRegularTournament hreg.odd_card).mpr hreg
  have h1 := six_mul_choose_three (Fintype.card V + 1)
  have h2 := six_mul_choose_three (Fintype.card V)
  have hn_z : (3 : ℤ) ≤ Fintype.card V := by exact_mod_cast hn
  push_cast at h1 h2
  exact hT.det_adjMatrix_ne_zero_of_cyclicTriangleCount_gt (by nlinarith)

/-- Almost regular tournaments of order `n ≥ 3` are nonsingular over `[CharZero R]`. -/
theorem IsAlmostRegularTournament.det_adjMatrix_ne_zero {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {D : Digraph V}
    (halm : D.IsAlmostRegularTournament) (hn : 3 ≤ Fintype.card V) :
    (adjMatrix D R).det ≠ 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m, _, hm', _⟩ := halm.exists_card_eq_two_mul_and_degree_count
  have hm_z : (2 : ℤ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hT := halm.isTournament
  have heq := (hT.cyclicTriangleCount_eq_iff_isAlmostRegularTournament halm.even_card).mpr halm
  rw [hm', Nat.mul_div_right _ (by decide : 0 < 2)] at heq
  have h1 := six_mul_choose_three (m + 1); have h2 := six_mul_choose_three (2 * m)
  push_cast at h1 h2
  have hpos : (0 : ℤ) < 12 * m * (m - 1) := mul_pos (mul_pos (by norm_num) (by omega)) (by omega)
  have hlt_z : ((2 * m).choose 3 : ℤ) < 4 * (2 * ((m + 1).choose 3 : ℤ)) := by nlinarith
  exact hT.det_adjMatrix_ne_zero_of_cyclicTriangleCount_gt
    (by rw [heq, hm']; exact_mod_cast hlt_z)

end Digraph

namespace Matrix

/-- **Shader's Inequality for singular tournament matrices (integer form)**. -/
theorem IsTournamentMatrix.four_mul_cyclicTriangleCount_le_of_det_eq_zero {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {M : Matrix V V R} (hM : M.IsTournamentMatrix)
    (hsing : M.det = 0) :
    4 * M.toDigraph.cyclicTriangleCount ≤ (Fintype.card V).choose 3 := by
  have hdet : (adjMatrix M.toDigraph ℤ).det = 0 := by
    rwa [← Digraph.det_adjMatrix_map_eq_zero_iff M.toDigraph (R := R), hM.adjMatrix_toDigraph]
  exact (hM.isTournament_toDigraph (by
    norm_num : (2 : R) ≠ 0)).four_mul_cyclicTriangleCount_le_of_det_eq_zero hdet

/-- **Shader's Inequality for singular tournament matrices (rational form)**. -/
theorem IsTournamentMatrix.cyclicTriangleCount_le_rat_of_det_eq_zero {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {M : Matrix V V R} (hM : M.IsTournamentMatrix)
    (hsing : M.det = 0) :
    (M.toDigraph.cyclicTriangleCount : ℚ) ≤ ((Fintype.card V).choose 3 : ℚ) / 4 := by
  have h : (4 : ℚ) * M.toDigraph.cyclicTriangleCount ≤ (Fintype.card V).choose 3 := by
    exact_mod_cast hM.four_mul_cyclicTriangleCount_le_of_det_eq_zero hsing
  linarith

/-- Contrapositive of Shader's inequality for tournament matrices. -/
theorem IsTournamentMatrix.det_ne_zero_of_cyclicTriangleCount_gt {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {M : Matrix V V R} (hM : M.IsTournamentMatrix)
    (hgt : (Fintype.card V).choose 3 < 4 * M.toDigraph.cyclicTriangleCount) : M.det ≠ 0 :=
  fun hsing ↦ by have := hM.four_mul_cyclicTriangleCount_le_of_det_eq_zero hsing; omega

/-- Any transitive tournament matrix of order `n ≥ 1` is singular when `2 ≠ 0`. -/
theorem IsTournamentMatrix.det_eq_zero_of_isTrans {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R} (hM : M.IsTournamentMatrix)
    (htrans : IsTrans V M.toDigraph.Adj) (hn : 1 ≤ Fintype.card V) : M.det = 0 := by
  rw [← hM.adjMatrix_toDigraph]
  exact (hM.isTournament_toDigraph h2).det_adjMatrix_eq_zero_of_isTrans htrans hn

/-- Every regular tournament matrix of order `n ≥ 3` is nonsingular over `[CharZero R]`. -/
theorem IsTournamentMatrix.det_ne_zero_of_isRegularTournament {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {M : Matrix V V R} (hM : M.IsTournamentMatrix)
    (hreg : M.toDigraph.IsRegularTournament) (hn : 3 ≤ Fintype.card V) : M.det ≠ 0 := by
  rw [← hM.adjMatrix_toDigraph]; exact hreg.det_adjMatrix_ne_zero hn

/-- Every almost regular tournament matrix of order `n ≥ 3` is nonsingular over `[CharZero R]`. -/
theorem IsTournamentMatrix.det_ne_zero_of_isAlmostRegularTournament {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [CharZero R] {M : Matrix V V R} (hM : M.IsTournamentMatrix)
    (halm : M.toDigraph.IsAlmostRegularTournament) (hn : 3 ≤ Fintype.card V) : M.det ≠ 0 := by
  rw [← hM.adjMatrix_toDigraph]; exact halm.det_adjMatrix_ne_zero hn

end Matrix

namespace Digraph

/-- Concrete nonsingular (regular on `Fin 3` and almost regular on `Fin 4`) and singular
(transitive on `Fin 3` and source-extended cyclic on `Fin 4`) tournament matrix witnesses. -/
theorem exists_fin_three_four_isTournamentMatrix_nonsingular_and_singular_witness :
    (∃ M₁ M₂ : Matrix (Fin 3) (Fin 3) ℤ,
      M₁.IsTournamentMatrix ∧ M₁.toDigraph.IsRegularTournament ∧ M₁.det ≠ 0 ∧
      M₂.IsTournamentMatrix ∧ IsTrans (Fin 3) M₂.toDigraph.Adj ∧ M₂.det = 0) ∧
    (∃ N₁ N₂ : Matrix (Fin 4) (Fin 4) ℤ,
      N₁.IsTournamentMatrix ∧ N₁.toDigraph.IsAlmostRegularTournament ∧ N₁.det ≠ 0 ∧
      N₂.IsTournamentMatrix ∧ N₂.det = 0 ∧ N₂.toDigraph.cyclicTriangleCount = 1) := by
  let T₃ := ofLinearOrder (inferInstance : LinearOrder (Fin 3))
  have hT₃ : T₃.IsTournament := isTournament_ofLinearOrder _
  have htr₃ : IsTrans (Fin 3) T₃.Adj := isTrans_ofLinearOrder _
  refine ⟨⟨adjMatrix cycTournamentFinThree ℤ, adjMatrix T₃ ℤ,
    isTournament_cycTournamentFinThree.isTournamentMatrix_adjMatrix,
    by simpa using isRegularTournament_cycTournamentFinThree,
    isRegularTournament_cycTournamentFinThree.det_adjMatrix_ne_zero (by simp),
    hT₃.isTournamentMatrix_adjMatrix, by simpa using htr₃,
    hT₃.det_adjMatrix_eq_zero_of_isTrans htr₃ (by simp)⟩,
    ⟨adjMatrix almostRegularFinFour ℤ, adjMatrix finFourSourceOverCycThree ℤ,
    isAlmostRegularTournament_almostRegularFinFour.isTournament.isTournamentMatrix_adjMatrix,
    by simpa using isAlmostRegularTournament_almostRegularFinFour,
    isAlmostRegularTournament_almostRegularFinFour.det_adjMatrix_ne_zero (by simp),
    isTournament_finFourSourceOverCycThree.isTournamentMatrix_adjMatrix, ?_, ?_⟩⟩
  · refine Matrix.det_eq_zero_of_column_eq_zero 3 fun i ↦ ?_
    classical rw [adjMatrix_apply]; fin_cases i <;> simp
  · rw [Matrix.toDigraph_adjMatrix, cyclicTriangleCount_def]
    have htri : ∀ u v w : Fin 4, u ≠ v → v ≠ w → u ≠ w →
        finFourSourceOverCycThree.Adj u v → finFourSourceOverCycThree.Adj v w →
        finFourSourceOverCycThree.Adj w u → ({u, v, w} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have hset :
        finFourSourceOverCycThree.cyclicTriangleFinset = {({0, 1, 2} : Finset (Fin 4))} := by
      ext C; simp only [mem_cyclicTriangleFinset_iff, isCyclicTriangle_iff, Finset.mem_singleton]
      exact ⟨fun ⟨u, v, w, huv, hvw, huw, hCeq, h1, h2, h3⟩ ↦
        (Finset.coe_injective (by simpa using hCeq)).trans (htri u v w huv hvw huw h1 h2 h3),
        by rintro rfl; exact ⟨0, 1, 2, by decide, by decide, by decide,
          by ext x; fin_cases x <;> simp, by decide, by decide, by decide⟩⟩
    rw [hset, Finset.card_singleton]

end Digraph
