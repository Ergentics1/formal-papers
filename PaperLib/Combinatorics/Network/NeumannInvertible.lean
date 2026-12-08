module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import PaperLib.Combinatorics.Network.GesselViennot
public import PaperLib.Combinatorics.SimpleGraph.EdmondsMatrix
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.MvPolynomial.Funext

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases

/-!
# Acyclic Digraph Neumann Series, Transfer Matrices, and Symbolic LGV Nonvanishing

This module develops the finite Neumann series, transfer-matrix path expansion, and symbolic
Lindström–Gessel–Viennot (LGV) nonvanishing and generic rank theory on finite directed acyclic
graphs (`Digraph V` with `Digraph.IsAcyclic`):

1. **Matrix support and weighted adjacency matrices (`Digraph.IsSupportedOn`,
   `Digraph.weightedAdjMatrix`)**:
   support closure under matrix operations, transposition (`D.reverse`), monotonicity, and maps;
   exact length-`k` walk-weight expansion of `J ^ k` over semirings
   (`Digraph.pow_apply_eq_sum_finsetWalkLength`) and its reversed-arc transpose counterpart.
2. **Acyclic nilpotency and finite Neumann series (`Digraph.IsAcyclic`)**:
   vanishing of `J ^ k` for `k ≥ Fintype.card V` (`pow_card_eq_zero_of_isSupportedOn`),
   nilpotency, finite Neumann series `(1 - J) * ∑ k ∈ Finset.range (Fintype.card V), J ^ k = 1`,
   unit determinant `(1 - J).det = 1`, explicit matrix inverse `(1 - J)⁻¹`, and entrywise equality
   with `TauCeti.totalPathWeight` in forward and reversed-arc conventions.
3. **Symbolic transfer matrices and symbolic LGV nonvanishing**:
   symbolic arc-weight matrix `Digraph.symbolicAdj D R` over `MvPolynomial (V × V) R`, transfer
   inverse `Digraph.symbolicTransfer D R := (1 - D.symbolicAdj R)⁻¹`, monomial uniqueness
   (`Digraph.eq_of_pathTupleMonomial_eq`), coefficient extraction, symbolic LGV nonvanishing
   (`det_submatrix_symbolicTransfer_ne_zero_iff`), maximal generic rank over
   `FractionRing (MvPolynomial (V × V) K)`, valuation nonvanishing
   (`MvPolynomial.exists_eval_ne_zero` and positive real realizations), and specialization to
   `Matrix.edmondsMatrix`.
4. **Non-vacuity and sharpness witnesses**:
   `Fin 4` diamond witness, `Fin 4` bottleneck obstruction, and `Fin 3` cyclic sharpness witness.

## Main declarations

- `Digraph.IsSupportedOn`, `Digraph.weightedAdjMatrix`, `Digraph.pow_apply_eq_sum_finsetWalkLength`,
  `Digraph.pow_apply_eq_sum_finsetWalkLength_of_reverse`
- `Digraph.IsAcyclic.pow_card_eq_zero_of_isSupportedOn`,
  `Digraph.IsAcyclic.isNilpotent_of_isSupportedOn`, `Digraph.IsAcyclic.det_one_sub_eq_one`,
  `Digraph.IsAcyclic.inv_one_sub_eq_sum_pow`,
  `Digraph.IsAcyclic.inv_one_sub_apply_eq_totalPathWeight`,
  `Digraph.IsAcyclic.inv_one_sub_apply_eq_totalPathWeight_of_reverse`
- `Digraph.symbolicAdj`, `Digraph.symbolicTransfer`, `Digraph.arrowWalkMonomial`,
  `Digraph.pathTupleMonomial`, `Digraph.eq_of_pathTupleMonomial_eq`,
  `Digraph.IsAcyclic.coeff_det_submatrix_symbolicTransfer_of_isNonIntersecting`,
  `Digraph.IsAcyclic.det_submatrix_symbolicTransfer_ne_zero_iff`,
  `Digraph.IsAcyclic.det_submatrix_inv_one_sub_transpose_symbolicAdj_ne_zero_iff`
- `MvPolynomial.exists_eval_ne_zero`, `MvPolynomial.exists_eval_ne_zero_mem_pi`,
  `Matrix.rank_eq_card_rows_of_submatrix_det_ne_zero`,
  `Matrix.exists_submatrix_col_det_ne_zero_of_rank_eq_card_rows`,
  `Digraph.IsAcyclic.rank_submatrix_symbolicTransfer_eq_iff`,
  `Digraph.IsAcyclic.exists_pos_weightedAdjMatrix_det_submatrix_ne_zero_real`,
  `Digraph.bipartiteDigraph`,
  `Digraph.submatrix_bipartiteDigraph_symbolicTransfer_map_eq_edmondsMatrix`
-/

@[expose] public section

open Finset
open scoped Matrix
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

/-! ### 1. Non-Intersecting Endpoint Injectivity and Matrix Support -/

namespace Digraph

section PathTupleInjective

variable {V : Type*} {Q : V → V → Type*} {r : ℕ} {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}

/-- A non-intersecting path tuple forces the source map `A` to be injective. -/
theorem injective_left_of_isNonIntersecting {P : TauCeti.PathTuple Q A B σ}
    (hP : TauCeti.IsNonIntersecting P) : Function.Injective A := by
  intro i j hij
  by_contra hne
  have hi : A i ∈ (P i).vertices := @Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ (P i)
  have hj : A i ∈ (P j).vertices := by
    rw [hij]; exact @Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ (P j)
  exact TauCeti.areVertexDisjoint_iff.mp (TauCeti.isNonIntersecting_iff.mp hP hne) (A i) hi hj

/-- A non-intersecting path tuple forces the target map `B` to be injective. -/
theorem injective_right_of_isNonIntersecting {P : TauCeti.PathTuple Q A B σ}
    (hP : TauCeti.IsNonIntersecting P) : Function.Injective B := by
  intro i j hij
  by_contra hne
  have hdisj := TauCeti.isNonIntersecting_iff.mp hP (σ.symm.injective.ne hne)
  have hi : B i ∈ (P (σ.symm i)).vertices := by
    simpa only [Equiv.apply_symm_apply] using
      (@Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ (P (σ.symm i)))
  have hj : B i ∈ (P (σ.symm j)).vertices := by
    simpa only [Equiv.apply_symm_apply, ← hij] using
      (@Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ (P (σ.symm j)))
  exact TauCeti.areVertexDisjoint_iff.mp hdisj (B i) hi hj

end PathTupleInjective

section SupportedMatrices

variable {V R S : Type*}

/-- A square matrix `J : Matrix V V R` is supported on `D` if `J u v = 0` whenever `¬ D.Adj u v`.
-/
def IsSupportedOn [Zero R] (D : Digraph V) (J : Matrix V V R) : Prop :=
  ∀ u v : V, ¬ D.Adj u v → J u v = 0

lemma isSupportedOn_def [Zero R] (D : Digraph V) (J : Matrix V V R) :
    D.IsSupportedOn J = ∀ u v : V, ¬ D.Adj u v → J u v = 0 := rfl

@[grind =] theorem isSupportedOn_iff [Zero R] {D : Digraph V} {J : Matrix V V R} :
    D.IsSupportedOn J ↔ ∀ u v : V, ¬ D.Adj u v → J u v = 0 := .rfl

theorem isSupportedOn_reverse_iff [Zero R] {D : Digraph V} {J : Matrix V V R} :
    D.reverse.IsSupportedOn J ↔ D.IsSupportedOn Jᵀ :=
  ⟨fun h u v huv ↦ h v u huv, fun h u v hvu ↦ h v u hvu⟩

theorem isSupportedOn_transpose_iff [Zero R] {D : Digraph V} {J : Matrix V V R} :
    D.IsSupportedOn Jᵀ ↔ D.reverse.IsSupportedOn J := isSupportedOn_reverse_iff.symm

theorem IsSupportedOn.transpose [Zero R] {D : Digraph V} {J : Matrix V V R}
    (h : D.IsSupportedOn J) : D.reverse.IsSupportedOn Jᵀ :=
  isSupportedOn_reverse_iff.mpr (by simpa only [Matrix.transpose_transpose] using h)

@[simp] theorem isSupportedOn_zero [Zero R] (D : Digraph V) :
    D.IsSupportedOn (0 : Matrix V V R) := fun _ _ _ ↦ rfl

theorem IsSupportedOn.add [AddZeroClass R] {D : Digraph V} {J₁ J₂ : Matrix V V R}
    (h₁ : D.IsSupportedOn J₁) (h₂ : D.IsSupportedOn J₂) : D.IsSupportedOn (J₁ + J₂) :=
  fun u v huv ↦ by simp [h₁ u v huv, h₂ u v huv]

theorem IsSupportedOn.neg [SubtractionMonoid R] {D : Digraph V} {J : Matrix V V R}
    (h : D.IsSupportedOn J) : D.IsSupportedOn (-J) := fun u v huv ↦ by simp [h u v huv]

theorem IsSupportedOn.sub [SubtractionMonoid R] {D : Digraph V} {J₁ J₂ : Matrix V V R}
    (h₁ : D.IsSupportedOn J₁) (h₂ : D.IsSupportedOn J₂) : D.IsSupportedOn (J₁ - J₂) :=
  fun u v huv ↦ by simp [h₁ u v huv, h₂ u v huv]

theorem IsSupportedOn.smul [Zero R] [SMulZeroClass S R] {D : Digraph V} (c : S)
    {J : Matrix V V R} (h : D.IsSupportedOn J) : D.IsSupportedOn (c • J) :=
  fun u v huv ↦ by simp [h u v huv]

theorem IsSupportedOn.mono [Zero R] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {J : Matrix V V R}
    (h : D₁.IsSupportedOn J) : D₂.IsSupportedOn J := fun u v hn ↦ h u v fun ha ↦ hn (hle ha)

theorem IsSupportedOn.map [Zero R] [Zero S] {D : Digraph V} {J : Matrix V V R}
    (h : D.IsSupportedOn J) {f : R → S} (hf : f 0 = 0) : D.IsSupportedOn (J.map f) :=
  fun u v huv ↦ by simp [h u v huv, hf]

@[simp] theorem isSupportedOn_adjMatrix [Zero R] [One R] (D : Digraph V) :
    D.IsSupportedOn (adjMatrix D R) := fun _ _ h ↦ adjMatrix_apply_of_not_adj h

/-- The weighted adjacency matrix of `D` with arc weights `w : V → V → R`, having `(u, v)` entry
`w u v` when `D.Adj u v` and `0` otherwise. -/
noncomputable def weightedAdjMatrix [Zero R] (D : Digraph V) (w : V → V → R) : Matrix V V R := by
  classical exact Matrix.of fun u v ↦ if D.Adj u v then w u v else 0

lemma weightedAdjMatrix_def [Zero R] (D : Digraph V) [DecidableRel D.Adj] (w : V → V → R) :
    D.weightedAdjMatrix w = Matrix.of fun u v ↦ if D.Adj u v then w u v else 0 := by
  classical ext u v; simp only [weightedAdjMatrix, Matrix.of_apply]; split_ifs <;> rfl

@[simp, grind =] theorem weightedAdjMatrix_apply [Zero R] (D : Digraph V) [DecidableRel D.Adj]
    (w : V → V → R) (u v : V) : D.weightedAdjMatrix w u v = if D.Adj u v then w u v else 0 := by
  rw [weightedAdjMatrix_def, Matrix.of_apply]

theorem weightedAdjMatrix_apply_of_adj [Zero R] {D : Digraph V} {w : V → V → R} {u v : V}
    (h : D.Adj u v) : D.weightedAdjMatrix w u v = w u v := by classical simp [h]

theorem weightedAdjMatrix_apply_of_not_adj [Zero R] {D : Digraph V} {w : V → V → R} {u v : V}
    (h : ¬ D.Adj u v) : D.weightedAdjMatrix w u v = 0 := by classical simp [h]

@[simp] theorem isSupportedOn_weightedAdjMatrix [Zero R] (D : Digraph V) (w : V → V → R) :
    D.IsSupportedOn (D.weightedAdjMatrix w) := fun _ _ h ↦ weightedAdjMatrix_apply_of_not_adj h

theorem weightedAdjMatrix_eq_of_isSupportedOn [Zero R] {D : Digraph V} {J : Matrix V V R}
    (h : D.IsSupportedOn J) : D.weightedAdjMatrix (fun u v ↦ J u v) = J := by
  classical ext u v; rw [weightedAdjMatrix_apply]; split_ifs with hadj
  · rfl
  · exact (h u v hadj).symm

@[simp] theorem weightedAdjMatrix_transpose [Zero R] (D : Digraph V) (w : V → V → R) :
    (D.weightedAdjMatrix w)ᵀ = D.reverse.weightedAdjMatrix fun u v ↦ w v u := by
  classical ext u v; simp [Matrix.transpose_apply, weightedAdjMatrix_apply, reverse_adj]

theorem map_weightedAdjMatrix [Zero R] [Zero S] (D : Digraph V) (w : V → V → R)
    {f : R → S} (hf : f 0 = 0) :
    (D.weightedAdjMatrix w).map f = D.weightedAdjMatrix fun u v ↦ f (w u v) := by
  classical ext u v; simp only [Matrix.map_apply, weightedAdjMatrix_apply]; split_ifs <;> simp [hf]

@[simp] theorem weightedAdjMatrix_one_eq_adjMatrix [Zero R] [One R] (D : Digraph V) :
    D.weightedAdjMatrix (fun _ _ ↦ (1 : R)) = adjMatrix D R := by
  classical ext u v; simp [weightedAdjMatrix_apply, adjMatrix_apply]

end SupportedMatrices

/-! ### 2. Matrix Powers, Acyclic Nilpotency, and Finite Neumann Series -/

section WalkPowAndNeumann

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma sum_finsetWalkLength_succ {R : Type*} [AddCommMonoid R] (D : Digraph V)
    [DecidableRel D.Adj] (k : ℕ) (u v : V) (f : TauCeti.ArrowWalk D.AdjHom u v → R) :
    ∑ p ∈ D.finsetWalkLength (k + 1) u v, f p =
      ∑ w : V, if hw : D.Adj w v then
        ∑ q ∈ D.finsetWalkLength k u w, f (q.cons ⟨hw⟩) else 0 := by
  classical
  rw [finsetWalkLength_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : D.Adj w v
    · simp only [hw, ↓reduceDIte, Finset.sum_map]; rfl
    · simp [hw]
  · intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    split_ifs at hp₁ with hw₁
    · split_ifs at hp₂ with hw₂
      · simp only [Finset.mem_map] at hp₁ hp₂
        rcases hp₁ with ⟨q₁, _, hq₁⟩; rcases hp₂ with ⟨q₂, _, hq₂⟩
        have htl := congrArg (@Quiver.Path.toList V ⟨D.AdjHom⟩ u v) (hq₁.trans hq₂.symm)
        change w₁ :: @Quiver.Path.toList V ⟨D.AdjHom⟩ u w₁ q₁ =
          w₂ :: @Quiver.Path.toList V ⟨D.AdjHom⟩ u w₂ q₂ at htl
        exact hne (List.cons_eq_cons.mp htl).1
      · exact (Finset.notMem_empty p hp₂).elim
    · exact (Finset.notMem_empty p hp₁).elim

/-- Over any semiring `R`, if `J : Matrix V V R` is supported on `D`, then entry `(u, v)` of
`J ^ k` equals the sum of `TauCeti.pathWeight` over all length-`k` walks from `u` to `v` in `D`.
-/
theorem pow_apply_eq_sum_finsetWalkLength {R : Type*} [Semiring R] {D : Digraph V}
    {J : Matrix V V R} (hsupp : D.IsSupportedOn J) (k : ℕ) (u v : V) :
    (J ^ k) u v =
      ∑ p ∈ D.finsetWalkLength k u v, TauCeti.pathWeight (fun x y _ ↦ J x y) p := by
  induction k generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, finsetWalkLength_zero_of_ne D huv]
  | succ k ih =>
    classical
    rw [pow_succ, Matrix.mul_apply, sum_finsetWalkLength_succ]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : D.Adj w v
    · simp only [hw, ↓reduceDIte, TauCeti.pathWeight_cons, ← Finset.sum_mul, ih u w]
    · simp [hw, hsupp w v hw]

/-- Reversed-arc transpose form over any commutative semiring `R`: if `D.reverse.IsSupportedOn J`,
then `(J ^ k) v u` equals the sum of path weights from `u` to `v` using weights `J y x`. -/
theorem pow_apply_eq_sum_finsetWalkLength_of_reverse {R : Type*} [CommSemiring R] {D : Digraph V}
    {J : Matrix V V R} (hsupp : D.reverse.IsSupportedOn J) (k : ℕ) (u v : V) :
    (J ^ k) v u =
      ∑ p ∈ D.finsetWalkLength k u v, TauCeti.pathWeight (fun x y _ ↦ J y x) p := by
  have hT : (J ^ k) v u = (Jᵀ ^ k) u v := by rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  rw [hT, pow_apply_eq_sum_finsetWalkLength (isSupportedOn_reverse_iff.mp hsupp) k u v]; rfl

namespace IsAcyclic

omit [DecidableEq V] in
/-- In a finite acyclic digraph `D`, there are no directed walks of length `k ≥ Fintype.card V`. -/
theorem finsetWalkLength_eq_empty_of_card_le {D : Digraph V} (hD : D.IsAcyclic) {k : ℕ}
    (hk : Fintype.card V ≤ k) (u v : V) : D.finsetWalkLength k u v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hlen : p.length = k := mem_finsetWalkLength_iff.mp hp
  have hlt := TauCeti.arrowWalk_length_lt_card (D.isAcyclic_iff_quiverIsAcyclic.mp hD) p
  omega

/-- **Acyclic matrix nilpotency**: any matrix supported on a finite acyclic digraph `D` vanishes at
all powers `k ≥ Fintype.card V`. -/
theorem pow_eq_zero_of_isSupportedOn_of_card_le {R : Type*} [Semiring R] {D : Digraph V}
    (hD : D.IsAcyclic) {J : Matrix V V R} (hsupp : D.IsSupportedOn J) {k : ℕ}
    (hk : Fintype.card V ≤ k) : J ^ k = 0 := by
  ext u v
  rw [pow_apply_eq_sum_finsetWalkLength hsupp k u v,
    hD.finsetWalkLength_eq_empty_of_card_le hk u v, Finset.sum_empty, Matrix.zero_apply]

/-- A matrix supported on a finite acyclic digraph `D` satisfies `J ^ Fintype.card V = 0`. -/
theorem pow_card_eq_zero_of_isSupportedOn {R : Type*} [Semiring R] {D : Digraph V}
    (hD : D.IsAcyclic) {J : Matrix V V R} (hsupp : D.IsSupportedOn J) :
    J ^ Fintype.card V = 0 := hD.pow_eq_zero_of_isSupportedOn_of_card_le hsupp le_rfl

/-- Every matrix supported on a finite acyclic digraph `D` is nilpotent. -/
theorem isNilpotent_of_isSupportedOn {R : Type*} [Semiring R] {D : Digraph V}
    (hD : D.IsAcyclic) {J : Matrix V V R} (hsupp : D.IsSupportedOn J) : IsNilpotent J :=
  ⟨Fintype.card V, hD.pow_card_eq_zero_of_isSupportedOn hsupp⟩

/-- Reversed-arc nilpotency: any matrix supported on `D.reverse` for acyclic `D` satisfies
`J ^ Fintype.card V = 0`. -/
theorem pow_card_eq_zero_of_reverse_isSupportedOn {R : Type*} [Semiring R] {D : Digraph V}
    (hD : D.IsAcyclic) {J : Matrix V V R} (hsupp : D.reverse.IsSupportedOn J) :
    J ^ Fintype.card V = 0 := hD.reverse.pow_card_eq_zero_of_isSupportedOn hsupp

/-- Finite Neumann left-cancellation `(1 - J) * ∑ k ∈ range (card V), J ^ k = 1` over any ring. -/
theorem one_sub_mul_sum_pow_eq_one {R : Type*} [Ring R] {D : Digraph V} (hD : D.IsAcyclic)
    {J : Matrix V V R} (hsupp : D.IsSupportedOn J) :
    (1 - J) * ∑ k ∈ Finset.range (Fintype.card V), J ^ k = 1 := by
  rw [mul_neg_geom_sum J (Fintype.card V), hD.pow_card_eq_zero_of_isSupportedOn hsupp, sub_zero]

/-- Finite Neumann right-cancellation `(∑ k ∈ range (card V), J ^ k) * (1 - J) = 1` over any ring.
-/
theorem sum_pow_mul_one_sub_eq_one {R : Type*} [Ring R] {D : Digraph V} (hD : D.IsAcyclic)
    {J : Matrix V V R} (hsupp : D.IsSupportedOn J) :
    (∑ k ∈ Finset.range (Fintype.card V), J ^ k) * (1 - J) = 1 := by
  rw [geom_sum_mul_neg J (Fintype.card V), hD.pow_card_eq_zero_of_isSupportedOn hsupp, sub_zero]

/-- For any matrix `J` supported on a finite acyclic digraph `D` over a ring `R`, `1 - J` is a
unit in `Matrix V V R`. -/
theorem isUnit_one_sub_of_isSupportedOn {R : Type*} [Ring R] {D : Digraph V} (hD : D.IsAcyclic)
    {J : Matrix V V R} (hsupp : D.IsSupportedOn J) : IsUnit (1 - J) :=
  ⟨⟨1 - J, ∑ k ∈ Finset.range (Fintype.card V), J ^ k,
      hD.one_sub_mul_sum_pow_eq_one hsupp, hD.sum_pow_mul_one_sub_eq_one hsupp⟩, rfl⟩

/-- Topological triangularity gives `(1 - J).det = 1` for every matrix `J` supported on a finite
acyclic digraph `D` over a commutative ring `R`. -/
theorem det_one_sub_eq_one {R : Type*} [CommRing R] {D : Digraph V} (hD : D.IsAcyclic)
    {J : Matrix V V R} (hsupp : D.IsSupportedOn J) : (1 - J).det = 1 := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  let M : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) R := (1 - J).reindex σ σ
  have htri : M.IsUpperTriangular := by
    intro i j hij
    have hne : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij.ne'
    have hnadj : ¬ D.Adj (σ.symm i) (σ.symm j) := fun hadj ↦ by
      have hlt := hσ hadj; simp only [Equiv.apply_symm_apply] at hlt; exact lt_asymm hij hlt
    simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, hne, hsupp _ _ hnadj]
  have hdiag : ∀ i, M.diag i = 1 := fun i ↦ by
    simp [M, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      hsupp _ _ (hD.isLoopless.not_adj_self _)]
  rw [← Matrix.det_reindex_self σ (1 - J), Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ hdiag i

/-- Over any commutative ring `R`, `IsUnit (1 - J).det` holds for `J` supported on acyclic `D`. -/
theorem isUnit_one_sub_det {R : Type*} [CommRing R] {D : Digraph V} (hD : D.IsAcyclic)
    {J : Matrix V V R} (hsupp : D.IsSupportedOn J) : IsUnit (1 - J).det := by
  rw [hD.det_one_sub_eq_one hsupp]; exact isUnit_one

/-- **Finite Neumann series formula**: over any commutative ring `R`, `(1 - J)⁻¹` equals
`∑ k ∈ Finset.range (Fintype.card V), J ^ k` whenever `J` is supported on finite acyclic `D`. -/
theorem inv_one_sub_eq_sum_pow {R : Type*} [CommRing R] {D : Digraph V} (hD : D.IsAcyclic)
    {J : Matrix V V R} (hsupp : D.IsSupportedOn J) :
    (1 - J)⁻¹ = ∑ k ∈ Finset.range (Fintype.card V), J ^ k :=
  Matrix.inv_eq_right_inv (hD.one_sub_mul_sum_pow_eq_one hsupp)

/-- Determinant of the Neumann inverse `((1 - J)⁻¹).det = 1`. -/
theorem det_inv_one_sub_eq_one {R : Type*} [CommRing R] {D : Digraph V} (hD : D.IsAcyclic)
    {J : Matrix V V R} (hsupp : D.IsSupportedOn J) : ((1 - J)⁻¹).det = 1 := by
  have h := Matrix.det_nonsing_inv_mul_det (1 - J) (hD.isUnit_one_sub_det hsupp)
  rwa [hD.det_one_sub_eq_one hsupp, mul_one] at h

/-- **Neumann inverse path-weight identity (forward convention)**: `((1 - J)⁻¹) u v` equals the
total multiplicative path weight `TauCeti.totalPathWeight` from `u` to `v`. -/
theorem inv_one_sub_apply_eq_totalPathWeight {R : Type*} [CommRing R] {D : Digraph V}
    (hD : D.IsAcyclic) {J : Matrix V V R} (hsupp : D.IsSupportedOn J) (u v : V) :
    ((1 - J)⁻¹) u v =
      TauCeti.totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD)
        (fun x y _ ↦ J x y) u v := by
  classical
  let hacyc := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  rw [hD.inv_one_sub_eq_sum_pow hsupp, Matrix.sum_apply]
  have hsum : (∑ k ∈ Finset.range (Fintype.card V), (J ^ k) u v) =
      ∑ k ∈ Finset.range (Fintype.card V),
        ∑ p ∈ D.finsetWalkLength k u v, TauCeti.pathWeight (fun x y _ ↦ J x y) p :=
    Finset.sum_congr rfl fun k _ ↦ pow_apply_eq_sum_finsetWalkLength hsupp k u v
  rw [hsum, ← Finset.sum_biUnion, TauCeti.totalPathWeight_def]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_finsetWalkLength_iff,
      TauCeti.mem_arrowWalkFinset, iff_true]
    exact ⟨p.length, TauCeti.arrowWalk_length_lt_card hacyc p, rfl⟩
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((mem_finsetWalkLength_iff.mp hp₁).symm.trans (mem_finsetWalkLength_iff.mp hp₂))

/-- **Neumann inverse path-weight identity (reversed-arc transpose convention)**: when
`D.reverse.IsSupportedOn J`, `((1 - J)⁻¹) v u` equals `TauCeti.totalPathWeight` from `u` to `v`
with edge weights `J y x`. -/
theorem inv_one_sub_apply_eq_totalPathWeight_of_reverse {R : Type*} [CommRing R] {D : Digraph V}
    (hD : D.IsAcyclic) {J : Matrix V V R} (hsupp : D.reverse.IsSupportedOn J) (u v : V) :
    ((1 - J)⁻¹) v u =
      TauCeti.totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD)
        (fun x y _ ↦ J y x) u v := by
  have hinvT : ((1 - J)⁻¹) v u = ((1 - Jᵀ)⁻¹) u v := by
    rw [← Matrix.transpose_apply (1 - J)⁻¹, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
      Matrix.transpose_one]
  rw [hinvT, hD.inv_one_sub_apply_eq_totalPathWeight (isSupportedOn_reverse_iff.mp hsupp) u v]; rfl

/-- Weighted adjacency matrix specialization of `inv_one_sub_apply_eq_totalPathWeight`. -/
theorem inv_one_sub_weightedAdjMatrix_apply_eq_totalPathWeight {R : Type*} [CommRing R]
    {D : Digraph V} (hD : D.IsAcyclic) (w : V → V → R) (u v : V) :
    ((1 - D.weightedAdjMatrix w)⁻¹) u v =
      TauCeti.totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD)
        (fun x y _ ↦ w x y) u v := by
  rw [hD.inv_one_sub_apply_eq_totalPathWeight (D.isSupportedOn_weightedAdjMatrix w) u v,
    TauCeti.totalPathWeight_def, TauCeti.totalPathWeight_def]
  have hpw : ∀ {a b : V} (p : TauCeti.ArrowWalk D.AdjHom a b),
      TauCeti.pathWeight (fun x y _ ↦ D.weightedAdjMatrix w x y) p =
        TauCeti.pathWeight (fun x y _ ↦ w x y) p := by
    intro a b p
    induction p with | nil => simp | cons p e ih => simp [ih, weightedAdjMatrix_apply_of_adj e.down]
  exact Finset.sum_congr rfl fun p _ ↦ hpw p

/-- Reversed-arc weighted adjacency matrix specialization of `inv_one_sub_apply_eq_totalPathWeight`.
-/
theorem inv_one_sub_transpose_weightedAdjMatrix_apply_eq_totalPathWeight {R : Type*} [CommRing R]
    {D : Digraph V} (hD : D.IsAcyclic) (w : V → V → R) (u v : V) :
    ((1 - (D.weightedAdjMatrix w)ᵀ)⁻¹) v u =
      TauCeti.totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD)
        (fun x y _ ↦ w x y) u v := by
  rw [hD.inv_one_sub_apply_eq_totalPathWeight_of_reverse
    (D.isSupportedOn_weightedAdjMatrix w).transpose u v,
    TauCeti.totalPathWeight_def, TauCeti.totalPathWeight_def]
  have hpw : ∀ {a b : V} (p : TauCeti.ArrowWalk D.AdjHom a b),
      TauCeti.pathWeight (fun x y _ ↦ (D.weightedAdjMatrix w)ᵀ y x) p =
        TauCeti.pathWeight (fun x y _ ↦ w x y) p := by
    intro a b p
    induction p with
    | nil => simp
    | cons p e ih =>
      rw [TauCeti.pathWeight_cons, TauCeti.pathWeight_cons, ih, Matrix.transpose_apply,
        weightedAdjMatrix_apply_of_adj e.down]
  exact Finset.sum_congr rfl fun p _ ↦ hpw p

/-- For the `(0, 1)`-adjacency matrix `adjMatrix D R`, `((1 - adjMatrix D R)⁻¹) u v` counts
directed walks from `u` to `v` in `D`. -/
theorem inv_one_sub_adjMatrix_apply_eq_card_arrowWalk {R : Type*} [CommRing R] {D : Digraph V}
    (hD : D.IsAcyclic) (u v : V) :
    ((1 - adjMatrix D R)⁻¹) u v =
      (#(TauCeti.arrowWalkFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) u v) : R) := by
  rw [← weightedAdjMatrix_one_eq_adjMatrix,
    hD.inv_one_sub_weightedAdjMatrix_apply_eq_totalPathWeight, TauCeti.totalPathWeight_def]
  have h1 : ∀ {a b : V} (p : TauCeti.ArrowWalk D.AdjHom a b),
      TauCeti.pathWeight (fun _ _ _ ↦ (1 : R)) p = 1 := by
    intro a b p; induction p with | nil => simp | cons p e ih => simp [ih]
  simp [h1]

end IsAcyclic

end WalkPowAndNeumann

/-! ### 3. Symbolic Adjacency, Transfer Matrix, and Path-Tuple Monomials -/

section SymbolicTransfer

variable {V R : Type*}

/-- The symbolic arc-weight matrix of `D` over `MvPolynomial (V × V) R`, placing `X (u, v)` at
entry `(u, v)` whenever `D.Adj u v` and `0` otherwise. -/
noncomputable def symbolicAdj (D : Digraph V) (R : Type*) [CommSemiring R] :
    Matrix V V (MvPolynomial (V × V) R) :=
  D.weightedAdjMatrix fun u v ↦ MvPolynomial.X (u, v)

/-- Definitional expansion of `Digraph.symbolicAdj`. -/
lemma symbolicAdj_def (D : Digraph V) (R : Type*) [CommSemiring R] [DecidableRel D.Adj] :
    D.symbolicAdj R = Matrix.of fun u v ↦ if D.Adj u v then MvPolynomial.X (u, v) else 0 :=
  D.weightedAdjMatrix_def _

/-- Entry formula for `Digraph.symbolicAdj`. -/
@[simp, grind =]
theorem symbolicAdj_apply (D : Digraph V) (R : Type*) [CommSemiring R] [DecidableRel D.Adj]
    (u v : V) : D.symbolicAdj R u v = if D.Adj u v then MvPolynomial.X (u, v) else 0 :=
  D.weightedAdjMatrix_apply _ u v

/-- Evaluation of `D.symbolicAdj R` on an arc of `D`. -/
theorem symbolicAdj_apply_of_adj (D : Digraph V) (R : Type*) [CommSemiring R] {u v : V}
    (h : D.Adj u v) : D.symbolicAdj R u v = MvPolynomial.X (u, v) :=
  D.weightedAdjMatrix_apply_of_adj h

/-- Evaluation of `D.symbolicAdj R` on a non-arc of `D`. -/
theorem symbolicAdj_apply_of_not_adj (D : Digraph V) (R : Type*) [CommSemiring R] {u v : V}
    (h : ¬ D.Adj u v) : D.symbolicAdj R u v = 0 :=
  D.weightedAdjMatrix_apply_of_not_adj h

/-- `D.symbolicAdj R` is supported on `D`. -/
@[simp]
theorem isSupportedOn_symbolicAdj (D : Digraph V) (R : Type*) [CommSemiring R] :
    D.IsSupportedOn (D.symbolicAdj R) := D.isSupportedOn_weightedAdjMatrix _

/-- Evaluating indeterminates at `w : V × V → R` sends `D.symbolicAdj R` to
`D.weightedAdjMatrix fun u v ↦ w (u, v)`. -/
@[simp]
theorem map_eval_symbolicAdj (D : Digraph V) [CommSemiring R] (w : V × V → R) :
    (D.symbolicAdj R).map (MvPolynomial.eval w) = D.weightedAdjMatrix fun u v ↦ w (u, v) := by
  rw [symbolicAdj, map_weightedAdjMatrix _ _ (map_zero _)]; simp only [MvPolynomial.eval_X]

/-- The symbolic Neumann transfer matrix `D.symbolicTransfer R := (1 - D.symbolicAdj R)⁻¹`. -/
noncomputable def symbolicTransfer [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*)
    [CommRing R] : Matrix V V (MvPolynomial (V × V) R) :=
  (1 - D.symbolicAdj R)⁻¹

/-- Definitional expansion of `Digraph.symbolicTransfer`. -/
lemma symbolicTransfer_def [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*) [CommRing R] :
    D.symbolicTransfer R = (1 - D.symbolicAdj R)⁻¹ := rfl

/-- The Neumann inverse of `1 - (D.symbolicAdj R)ᵀ` equals `(D.symbolicTransfer R)ᵀ`. -/
theorem inv_one_sub_transpose_symbolicAdj [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [CommRing R] : (1 - (D.symbolicAdj R)ᵀ)⁻¹ = (D.symbolicTransfer R)ᵀ := by
  rw [symbolicTransfer_def, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
    Matrix.transpose_one]

namespace IsAcyclic

variable [Fintype V] [DecidableEq V]

/-- Finite Neumann power expansion of `D.symbolicTransfer R` for an acyclic digraph `D`. -/
theorem symbolicTransfer_eq_sum_pow {D : Digraph V} (hD : D.IsAcyclic) (R : Type*) [CommRing R] :
    D.symbolicTransfer R = ∑ k ∈ Finset.range (Fintype.card V), (D.symbolicAdj R) ^ k :=
  hD.inv_one_sub_eq_sum_pow (D.isSupportedOn_symbolicAdj R)

/-- Entry `(u, v)` of `D.symbolicTransfer R` equals the total symbolic path weight
`TauCeti.totalPathWeight` from `u` to `v`. -/
theorem symbolicTransfer_apply {D : Digraph V} (hD : D.IsAcyclic) (R : Type*) [CommRing R]
    (u v : V) :
    D.symbolicTransfer R u v =
      TauCeti.totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD)
        (fun x y _ ↦ (MvPolynomial.X (x, y) : MvPolynomial (V × V) R)) u v :=
  hD.inv_one_sub_weightedAdjMatrix_apply_eq_totalPathWeight _ u v

/-- The symbolic transfer matrix has determinant `1` when `D` is acyclic. -/
theorem det_symbolicTransfer_eq_one {D : Digraph V} (hD : D.IsAcyclic) (R : Type*) [CommRing R] :
    (D.symbolicTransfer R).det = 1 := hD.det_inv_one_sub_eq_one (D.isSupportedOn_symbolicAdj R)

/-- Evaluating indeterminates at `w : V × V → R` maps `D.symbolicTransfer R` to
`(1 - D.weightedAdjMatrix fun u v ↦ w (u, v))⁻¹`. -/
theorem map_eval_symbolicTransfer {D : Digraph V} (hD : D.IsAcyclic) [CommRing R]
    (w : V × V → R) :
    (D.symbolicTransfer R).map (MvPolynomial.eval w) =
      (1 - D.weightedAdjMatrix fun u v ↦ w (u, v))⁻¹ := by
  rw [hD.symbolicTransfer_eq_sum_pow R,
    hD.inv_one_sub_eq_sum_pow (D.isSupportedOn_weightedAdjMatrix _)]
  ext u v
  simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : ((D.symbolicAdj R) ^ k).map (MvPolynomial.eval w) =
      (D.weightedAdjMatrix fun u v ↦ w (u, v)) ^ k := by
    change (MvPolynomial.eval w).mapMatrix ((D.symbolicAdj R) ^ k) = _
    rw [map_pow, RingHom.mapMatrix_apply, map_eval_symbolicAdj]
  exact congrFun (congrFun hpow u) v

/-- Evaluating indeterminates at `w : V × V → R` maps `(D.symbolicTransfer R)ᵀ` to
`(1 - (D.weightedAdjMatrix fun u v ↦ w (u, v))ᵀ)⁻¹`. -/
theorem map_eval_symbolicTransfer_transpose {D : Digraph V} (hD : D.IsAcyclic) [CommRing R]
    (w : V × V → R) :
    (D.symbolicTransfer R)ᵀ.map (MvPolynomial.eval w) =
      (1 - (D.weightedAdjMatrix fun u v ↦ w (u, v))ᵀ)⁻¹ := by
  rw [Matrix.transpose_map, hD.map_eval_symbolicTransfer w, Matrix.transpose_nonsing_inv,
    Matrix.transpose_sub, Matrix.transpose_one]

end IsAcyclic

end SymbolicTransfer

section PathTupleMonomials

variable {V : Type*} {D : Digraph V}

/-- Arc-exponent vector in `(V × V) →₀ ℕ` recording the directed arcs traversed by a walk `p`. -/
noncomputable def arrowWalkMonomial {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (V × V) →₀ ℕ :=
  (p.arrows.map fun a ↦ Finsupp.single (a.1, a.2.1) 1).sum

/-- Definitional unfolding of `Digraph.arrowWalkMonomial`. -/
lemma arrowWalkMonomial_def {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    arrowWalkMonomial p = (p.arrows.map fun a ↦ Finsupp.single (a.1, a.2.1) 1).sum := rfl

@[simp]
theorem arrowWalkMonomial_nil (s : V) :
    arrowWalkMonomial (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk D.AdjHom s s) = 0 := by
  simp [arrowWalkMonomial_def]

@[simp]
theorem arrowWalkMonomial_cons {s t x : V} (p : TauCeti.ArrowWalk D.AdjHom s t)
    (e : D.AdjHom t x) :
    arrowWalkMonomial (p.cons e) = arrowWalkMonomial p + Finsupp.single (t, x) 1 := by
  simp [arrowWalkMonomial_def]

@[simp]
theorem arrowWalkMonomial_comp {s t x : V} (p : TauCeti.ArrowWalk D.AdjHom s t)
    (q : TauCeti.ArrowWalk D.AdjHom t x) :
    arrowWalkMonomial (p.comp q) = arrowWalkMonomial p + arrowWalkMonomial q := by
  simp [arrowWalkMonomial_def]

/-- Symbolic `TauCeti.pathWeight` of `p` equals `MvPolynomial.monomial (arrowWalkMonomial p) 1`. -/
theorem pathWeight_symbolic_eq_monomial (R : Type*) [CommSemiring R] {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    TauCeti.pathWeight (fun x y _ ↦ (MvPolynomial.X (x, y) : MvPolynomial (V × V) R)) p =
      MvPolynomial.monomial (arrowWalkMonomial p) 1 := by
  induction p with
  | nil => rw [TauCeti.pathWeight_nil, arrowWalkMonomial_nil, MvPolynomial.one_def]
  | cons p e ih =>
    rw [TauCeti.pathWeight_cons, ih, arrowWalkMonomial_cons, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

/-- Arc-exponent vector in `(V × V) →₀ ℕ` of an `r`-tuple of directed walks `P`. -/
noncomputable def pathTupleMonomial {r : ℕ} {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    (P : TauCeti.PathTuple D.AdjHom A B σ) : (V × V) →₀ ℕ :=
  ∑ i : Fin r, arrowWalkMonomial (P i)

/-- Definitional unfolding of `Digraph.pathTupleMonomial`. -/
lemma pathTupleMonomial_def {r : ℕ} {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    (P : TauCeti.PathTuple D.AdjHom A B σ) :
    pathTupleMonomial P = ∑ i : Fin r, arrowWalkMonomial (P i) := rfl

/-- Symbolic `TauCeti.pathTupleWeight` of `P` equals `monomial (pathTupleMonomial P) 1`. -/
theorem pathTupleWeight_symbolic_eq_monomial (R : Type*) [CommSemiring R] {r : ℕ}
    {A B : Fin r → V} {σ : Equiv.Perm (Fin r)} (P : TauCeti.PathTuple D.AdjHom A B σ) :
    TauCeti.pathTupleWeight (fun x y _ ↦ (MvPolynomial.X (x, y) : MvPolynomial (V × V) R)) P =
      MvPolynomial.monomial (pathTupleMonomial P) (1 : R) := by
  classical
  rw [TauCeti.pathTupleWeight_def, pathTupleMonomial_def]
  have haux : ∀ s : Finset (Fin r),
      (∏ i ∈ s, TauCeti.pathWeight
        (fun x y _ ↦ (MvPolynomial.X (x, y) : MvPolynomial (V × V) R)) (P i)) =
        MvPolynomial.monomial (∑ i ∈ s, arrowWalkMonomial (P i)) (1 : R) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.one_def]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pathWeight_symbolic_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
  exact haux Finset.univ

private lemma arrow_mem_of_arrowWalkMonomial_pos {s t x y : V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (hpos : 0 < arrowWalkMonomial p (x, y)) :
    ∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ p.arrows := by
  classical
  rw [arrowWalkMonomial_def] at hpos
  induction p with
  | nil => simp at hpos
  | @cons u v q e' ih =>
    simp only [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, Finsupp.coe_add, Pi.add_apply] at hpos
    by_cases hxy : (u, v) = (x, y)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; exact ⟨e', by simp⟩
    · have hsingle : (Finsupp.single (u, v) 1) (x, y) = 0 := by
        rw [Finsupp.single_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hxy
      rw [hsingle, add_zero] at hpos
      obtain ⟨e, he⟩ := ih (by simpa [arrowWalkMonomial_def] using hpos)
      exact ⟨e, by simp [he]⟩

private lemma arrowWalkMonomial_pos_of_mem_arrows {s t x y : V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} {e : D.AdjHom x y}
    (he : ⟨x, y, e⟩ ∈ p.arrows) : 0 < arrowWalkMonomial p (x, y) := by
  rw [arrowWalkMonomial_def]
  induction p with
  | nil => simp at he
  | @cons u v q e' ih =>
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he
    simp only [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, Finsupp.coe_add, Pi.add_apply]
    rcases he with he | he
    · exact Nat.add_pos_left (ih he) _
    · obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.mp he
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq he')
      simp

private lemma arrow_mem_of_pathTupleMonomial_eq {r : ℕ} {A B : Fin r → V}
    {σ σ₀ : Equiv.Perm (Fin r)} {P : TauCeti.PathTuple D.AdjHom A B σ}
    {P₀ : TauCeti.PathTuple D.AdjHom A B σ₀}
    (hm : pathTupleMonomial P = pathTupleMonomial P₀)
    {k : Fin r} {x y : V} {e : D.AdjHom x y} (he : ⟨x, y, e⟩ ∈ (P k).arrows) :
    ∃ k' : Fin r, ⟨x, y, e⟩ ∈ (P₀ k').arrows := by
  have hpos : 0 < pathTupleMonomial P (x, y) := by
    rw [pathTupleMonomial_def, Finset.sum_apply']
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨k, Finset.mem_univ k, arrowWalkMonomial_pos_of_mem_arrows he⟩
  rw [hm, pathTupleMonomial_def, Finset.sum_apply'] at hpos
  obtain ⟨k', -, hk'⟩ := Finset.sum_pos_iff.mp hpos
  obtain ⟨e', he'⟩ := arrow_mem_of_arrowWalkMonomial_pos hk'
  exact ⟨k', by simpa only [Subsingleton.elim e e'] using he'⟩

private lemma arrows_subset_of_pathTupleMonomial_eq {r : ℕ} {A B : Fin r → V}
    {σ σ₀ : Equiv.Perm (Fin r)} {P : TauCeti.PathTuple D.AdjHom A B σ}
    {P₀ : TauCeti.PathTuple D.AdjHom A B σ₀} (hP₀ : TauCeti.IsNonIntersecting P₀)
    (hm : pathTupleMonomial P = pathTupleMonomial P₀) (k : Fin r) :
    ∀ a ∈ (P k).arrows, a ∈ (P₀ k).arrows := by
  have haux : ∀ {t : V} (q : TauCeti.ArrowWalk D.AdjHom (A k) t),
      (∀ a ∈ q.arrows, ∃ k' : Fin r, a ∈ (P₀ k').arrows) →
      (∀ v ∈ q.vertices, v ∈ (P₀ k).vertices) ∧ ∀ a ∈ q.arrows, a ∈ (P₀ k).arrows := by
    intro t q hq
    induction q with
    | nil =>
      refine ⟨fun v hv ↦ ?_, fun _ ha ↦ by simp at ha⟩
      simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv
      subst hv; exact @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ (P₀ k)
    | @cons u v q e ih =>
      obtain ⟨ihv, iha⟩ := ih fun a ha ↦ hq a (by simp [ha])
      have hu_in_P0 := ihv u (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ q)
      obtain ⟨k', hk'⟩ := hq ⟨u, v, e⟩ (by simp)
      have hkk' : k = k' := by
        by_contra hne
        exact TauCeti.areVertexDisjoint_iff.mp (TauCeti.isNonIntersecting_iff.mp hP₀ hne) u
          hu_in_P0 (TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows (P₀ k') hk')
      subst hkk'
      have hv_in_P0 : v ∈ (P₀ k).vertices := by
        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
        exact List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := fun a : Σ x y, D.AdjHom x y ↦ a.2.1) hk')
      refine ⟨fun w hw ↦ ?_, fun a ha ↦ ?_⟩
      · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hw
        exact hw.elim (ihv w) fun hwv ↦ hwv ▸ hv_in_P0
      · rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
        exact ha.elim (fun h ↦ iha a h) fun hae ↦ hae ▸ hk'
  exact (haux (P k) fun ⟨x, y, e⟩ he ↦ arrow_mem_of_pathTupleMonomial_eq hm he).2

private lemma exists_eq_nil_cons_comp {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) (hlen : 0 < p.length) :
    ∃ (x : V) (e : Q s x) (p' : TauCeti.ArrowWalk Q x t),
      p = ((TauCeti.ArrowWalk.nil s).cons e).comp p' := by
  induction p with
  | nil => exact absurd hlen (Nat.lt_irrefl 0)
  | @cons u v q e ih =>
    cases q with
    | nil => exact ⟨v, e, .nil v, rfl⟩
    | @cons w _ q' e₀ =>
      obtain ⟨x, e₁, p', hp'⟩ := ih (Nat.succ_pos _)
      exact ⟨x, e₁, p'.cons e, by rw [hp']; rfl⟩

private lemma arrowWalk_vertices_eq_of_isPath_of_arrows_iff {Q : V → V → Type*}
    (n : ℕ) : ∀ {s t₁ t₂ : V} (p : TauCeti.ArrowWalk Q s t₁) (q : TauCeti.ArrowWalk Q s t₂),
    p.length = n → p.IsPath → q.IsPath → (∀ a, a ∈ p.arrows ↔ a ∈ q.arrows) →
    p.vertices = q.vertices := by
  induction n with
  | zero =>
    intro s t₁ t₂ p q hp_len _ _ harr
    cases p with
    | nil => cases q with
      | nil => rfl
      | @cons u _ q' e =>
        exfalso; have hm := (harr ⟨u, t₂, e⟩).mpr (by simp); simp at hm
    | cons => simp at hp_len
  | succ n ih =>
    intro s t₁ t₂ p q hp_len hp_path hq_path harr
    obtain ⟨x₁, e₁, p', rfl⟩ := exists_eq_nil_cons_comp p (by omega)
    have hq_pos : 0 < q.length := by
      cases q with
      | nil => exfalso; have hm := (harr ⟨s, x₁, e₁⟩).mp (by simp); simp at hm
      | cons => exact Nat.succ_pos _
    obtain ⟨x₂, e₂, q', rfl⟩ := exists_eq_nil_cons_comp q hq_pos
    have hmem_q : (⟨s, x₁, e₁⟩ : Σ x y, Q x y) ∈
        (((TauCeti.ArrowWalk.nil s).cons e₂).comp q').arrows := (harr ⟨s, x₁, e₁⟩).mp (by simp)
    simp only [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.singleton_append, List.mem_cons] at hmem_q
    have hnot_q' : (⟨s, x₁, e₁⟩ : Σ x y, Q x y) ∉ q'.arrows := fun hs ↦ by
      have hsrc := TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows q' hs
      rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_nil_cons_comp,
        List.nodup_cons] at hq_path
      exact hq_path.1 hsrc
    obtain ⟨_, heq'⟩ := Sigma.mk.inj_iff.mp (hmem_q.elim id fun h ↦ (hnot_q' h).elim)
    obtain ⟨rfl, heq''⟩ := Sigma.mk.inj_iff.mp (eq_of_heq heq')
    obtain rfl : e₁ = e₂ := eq_of_heq heq''
    have hnot_p' : (⟨s, x₁, e₁⟩ : Σ x y, Q x y) ∉ p'.arrows := fun hs ↦ by
      have hsrc := TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p' hs
      rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_nil_cons_comp,
        List.nodup_cons] at hp_path
      exact hp_path.1 hsrc
    have harr' : ∀ a, a ∈ p'.arrows ↔ a ∈ q'.arrows := fun a ↦ by
      have ha := harr a
      simp only [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
        TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.singleton_append, List.mem_cons] at ha
      exact ⟨fun hp_a ↦ (ha.mp (Or.inr hp_a)).elim (fun h ↦ (hnot_p' (h ▸ hp_a)).elim) id,
        fun hq_a ↦ (ha.mpr (Or.inr hq_a)).elim (fun h ↦ (hnot_q' (h ▸ hq_a)).elim) id⟩
    have htot : (((TauCeti.ArrowWalk.nil s).cons e₁).comp p').length = 1 + p'.length := by
      rw [← TauCeti.ArrowWalk.length_arrows, TauCeti.ArrowWalk.arrows_comp]; simp [add_comm]
    have hverts' := ih p' q' (by omega) hp_path.of_comp_right hq_path.of_comp_right harr'
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, TauCeti.ArrowWalk.vertices_nil_cons_comp, hverts']

/-- **Monomial uniqueness for non-intersecting path tuples**: in an acyclic digraph `D`, two
non-intersecting path tuples `P` and `P₀` with `pathTupleMonomial P = pathTupleMonomial P₀` have
`σ = σ₀` and are identical as `SignedPathTuple`s. -/
theorem eq_of_pathTupleMonomial_eq (hD : D.IsAcyclic) {r : ℕ} {A B : Fin r → V}
    {σ σ₀ : Equiv.Perm (Fin r)} {P : TauCeti.PathTuple D.AdjHom A B σ}
    {P₀ : TauCeti.PathTuple D.AdjHom A B σ₀} (hP : TauCeti.IsNonIntersecting P)
    (hP₀ : TauCeti.IsNonIntersecting P₀) (hm : pathTupleMonomial P = pathTupleMonomial P₀) :
    (⟨σ, P⟩ : TauCeti.SignedPathTuple D.AdjHom A B) = ⟨σ₀, P₀⟩ := by
  have hverts : ∀ k : Fin r, (P k).vertices = (P₀ k).vertices := fun k ↦
    arrowWalk_vertices_eq_of_isPath_of_arrows_iff (P k).length (P k) (P₀ k) rfl
      (hD.isPath_arrowWalk (P k)) (hD.isPath_arrowWalk (P₀ k))
      fun a ↦ ⟨arrows_subset_of_pathTupleMonomial_eq hP₀ hm k a,
        arrows_subset_of_pathTupleMonomial_eq hP hm.symm k a⟩
  have hσ : σ = σ₀ := Equiv.ext fun k ↦ injective_right_of_isNonIntersecting hP₀ (by
    simpa only [TauCeti.ArrowWalk.vertices_getLast?, Option.some.injEq] using
      congrArg List.getLast? (hverts k))
  subst hσ
  refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ TauCeti.ArrowWalk.vertices_injective (hverts k)))

end PathTupleMonomials

/-! ### 4. Symbolic LGV Nonvanishing and Maximal Generic Rank -/

section SymbolicLGV

namespace IsAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Coefficient extraction for minors of `D.symbolicTransfer R`**: for any non-intersecting path
tuple `P₀ : TauCeti.PathTuple D.AdjHom A B σ₀`, the coefficient of `pathTupleMonomial P₀` in
`((D.symbolicTransfer R).submatrix A B).det` equals `((Equiv.Perm.sign σ₀ : ℤ) : R)`. -/
theorem coeff_det_submatrix_symbolicTransfer_of_isNonIntersecting {D : Digraph V}
    (hD : D.IsAcyclic) (R : Type*) [CommRing R] {r : ℕ} {A B : Fin r → V}
    {σ₀ : Equiv.Perm (Fin r)} {P₀ : TauCeti.PathTuple D.AdjHom A B σ₀}
    (hP₀ : TauCeti.IsNonIntersecting P₀) :
    ((D.symbolicTransfer R).submatrix A B).det.coeff (pathTupleMonomial P₀) =
      ((Equiv.Perm.sign σ₀ : ℤ) : R) := by
  classical
  let hacyc := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let w : ∀ x y, D.AdjHom x y → MvPolynomial (V × V) R := fun x y _ ↦ MvPolynomial.X (x, y)
  have hsub : (D.symbolicTransfer R).submatrix A B =
      Matrix.of fun i j : Fin r ↦ TauCeti.totalPathWeight hacyc w (A i) (B j) :=
    Matrix.ext fun i j ↦ hD.symbolicTransfer_apply R (A i) (B j)
  rw [hsub, hD.det_totalPathWeight_eq_sum_nonIntersecting w A B, MvPolynomial.coeff_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ • ∑ P ∈ TauCeti.nonIntersectingFinset hacyc A B σ,
        TauCeti.pathTupleWeight w P).coeff (pathTupleMonomial P₀) =
      if σ = σ₀ then ((Equiv.Perm.sign σ₀ : ℤ) : R) else 0 := by
    intro σ
    have hsmul : ∀ (u : ℤˣ) (p : MvPolynomial (V × V) R),
        (u • p).coeff (pathTupleMonomial P₀) = (u : ℤ) • (p.coeff (pathTupleMonomial P₀)) :=
      fun u p ↦ by rw [Units.smul_def, MvPolynomial.coeff_smul]
    rw [hsmul, MvPolynomial.coeff_sum]
    by_cases hσ : σ = σ₀
    · subst hσ
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finset.sum_eq_single P₀]
      · dsimp only [w]
        rw [pathTupleWeight_symbolic_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; simp
      · intro P hP hne
        rw [pathTupleWeight_symbolic_eq_monomial, MvPolynomial.coeff_monomial]
        split_ifs with hm
        · have hEq := eq_of_pathTupleMonomial_eq hD
            ((TauCeti.mem_nonIntersectingFinset hacyc).mp hP) hP₀ hm
          exact (hne (eq_of_heq (Sigma.ext_iff.mp hEq).2)).elim
        · rfl
      · exact fun hnot ↦ absurd ((TauCeti.mem_nonIntersectingFinset hacyc).mpr hP₀) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hσ h).elim)]
      have hzero : (∑ P ∈ TauCeti.nonIntersectingFinset hacyc A B σ,
          (TauCeti.pathTupleWeight w P).coeff (pathTupleMonomial P₀)) = 0 := by
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        rw [pathTupleWeight_symbolic_eq_monomial, MvPolynomial.coeff_monomial]
        split_ifs with hm
        · have hEq := eq_of_pathTupleMonomial_eq hD
            ((TauCeti.mem_nonIntersectingFinset hacyc).mp hP) hP₀ hm
          exact (hσ (Sigma.ext_iff.mp hEq).1).elim
        · rfl
      rw [hzero, smul_zero]
  simp_rw [hterm]
  simp

/-- **Symbolic LGV nonvanishing equivalence**: over any nontrivial commutative ring `R`, an
`r × r` minor `((D.symbolicTransfer R).submatrix A B).det` is nonzero iff there exists a
non-intersecting `r`-tuple of directed paths in `D` from `A` to `B ∘ σ`. -/
theorem det_submatrix_symbolicTransfer_ne_zero_iff {D : Digraph V} (hD : D.IsAcyclic) (R : Type*)
    [CommRing R] [Nontrivial R] {r : ℕ} (A B : Fin r → V) :
    ((D.symbolicTransfer R).submatrix A B).det ≠ 0 ↔
      ∃ (σ : Equiv.Perm (Fin r)) (P : TauCeti.PathTuple D.AdjHom A B σ),
        TauCeti.IsNonIntersecting P := by
  let hacyc := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let w : ∀ x y, D.AdjHom x y → MvPolynomial (V × V) R := fun x y _ ↦ MvPolynomial.X (x, y)
  constructor
  · intro hdet
    by_contra hno
    push Not at hno
    apply hdet
    have hsub : (D.symbolicTransfer R).submatrix A B =
        Matrix.of fun i j : Fin r ↦ TauCeti.totalPathWeight hacyc w (A i) (B j) :=
      Matrix.ext fun i j ↦ hD.symbolicTransfer_apply R (A i) (B j)
    rw [hsub, hD.det_totalPathWeight_eq_sum_nonIntersecting w A B]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hempty : TauCeti.nonIntersectingFinset hacyc A B σ = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦
        hno σ P ((TauCeti.mem_nonIntersectingFinset hacyc).mp hP)
    simp [hempty]
  · rintro ⟨σ₀, P₀, hP₀⟩ hdet
    have hcoeff := hD.coeff_det_submatrix_symbolicTransfer_of_isNonIntersecting R hP₀
    rw [hdet, AddMonoidAlgebra.coeff_zero] at hcoeff
    have hsign : ((Equiv.Perm.sign σ₀ : ℤ) : R) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h1 | h1 <;> simp [h1]
    exact hsign hcoeff.symm

theorem det_submatrix_symbolicTransfer_ne_zero_of_pairwise_disjoint {D : Digraph V}
    (hD : D.IsAcyclic) (R : Type*) [CommRing R] [Nontrivial R] {r : ℕ} {A B : Fin r → V}
    (P : ∀ k : Fin r, TauCeti.ArrowWalk D.AdjHom (A k) (B k))
    (hP : Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j)) :
    ((D.symbolicTransfer R).submatrix A B).det ≠ 0 :=
  (hD.det_submatrix_symbolicTransfer_ne_zero_iff R A B).mpr ⟨1, P, hP⟩

theorem det_submatrix_symbolicTransfer_transpose_ne_zero_iff {D : Digraph V} (hD : D.IsAcyclic)
    (R : Type*) [CommRing R] [Nontrivial R] {r : ℕ} (A B : Fin r → V) :
    (((D.symbolicTransfer R)ᵀ).submatrix B A).det ≠ 0 ↔
      ∃ (σ : Equiv.Perm (Fin r)) (P : TauCeti.PathTuple D.AdjHom A B σ),
        TauCeti.IsNonIntersecting P := by
  have hT : ((D.symbolicTransfer R)ᵀ).submatrix B A = ((D.symbolicTransfer R).submatrix A B)ᵀ :=
    rfl
  rw [hT, Matrix.det_transpose]
  exact hD.det_submatrix_symbolicTransfer_ne_zero_iff R A B

theorem det_submatrix_inv_one_sub_transpose_symbolicAdj_ne_zero_iff {D : Digraph V}
    (hD : D.IsAcyclic) (R : Type*) [CommRing R] [Nontrivial R] {r : ℕ} (A B : Fin r → V) :
    (((1 - (D.symbolicAdj R)ᵀ)⁻¹).submatrix B A).det ≠ 0 ↔
      ∃ (σ : Equiv.Perm (Fin r)) (P : TauCeti.PathTuple D.AdjHom A B σ),
        TauCeti.IsNonIntersecting P := by
  rw [D.inv_one_sub_transpose_symbolicAdj R]
  exact hD.det_submatrix_symbolicTransfer_transpose_ne_zero_iff R A B

theorem det_submatrix_inv_one_sub_transpose_symbolicAdj_ne_zero_of_pairwise_disjoint
    {D : Digraph V} (hD : D.IsAcyclic) (R : Type*) [CommRing R] [Nontrivial R] {r : ℕ}
    {A B : Fin r → V} (P : ∀ k : Fin r, TauCeti.ArrowWalk D.AdjHom (A k) (B k))
    (hP : Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j)) :
    (((1 - (D.symbolicAdj R)ᵀ)⁻¹).submatrix B A).det ≠ 0 :=
  (hD.det_submatrix_inv_one_sub_transpose_symbolicAdj_ne_zero_iff R A B).mpr ⟨1, P, hP⟩

theorem det_submatrix_reverse_symbolicTransfer_ne_zero_iff {D : Digraph V} (hD : D.IsAcyclic)
    (R : Type*) [CommRing R] [Nontrivial R] {r : ℕ} (A B : Fin r → V) :
    ((D.reverse.symbolicTransfer R).submatrix B A).det ≠ 0 ↔
      ∃ (σ : Equiv.Perm (Fin r)) (P : TauCeti.PathTuple D.reverse.AdjHom B A σ),
        TauCeti.IsNonIntersecting P :=
  hD.reverse.det_submatrix_symbolicTransfer_ne_zero_iff R B A

end IsAcyclic

end SymbolicLGV

end Digraph

/-! ### 5. Generic Valuation Nonvanishing and Rectangular Matrix Rank -/

section GenericRankAndEval

namespace MvPolynomial

/-- Over any integral domain `R`, a nonzero polynomial attains a nonzero value inside any box
`Set.pi .univ s` of infinite sets `s i`. -/
theorem exists_eval_ne_zero_mem_pi {σ R : Type*} [CommRing R] [IsDomain R]
    (s : σ → Set R) (hs : ∀ i, (s i).Infinite) {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ x ∈ Set.pi .univ s, MvPolynomial.eval x p ≠ 0 := by
  by_contra h; push Not at h
  exact hp (MvPolynomial.funext_set s hs fun x hx ↦ by simpa using h x hx)

end MvPolynomial

namespace Matrix

/-- Full row rank `M.rank = Fintype.card m` from a nonsingular square column submatrix. -/
theorem rank_eq_card_rows_of_submatrix_det_ne_zero {K m n : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Fintype n] {M : Matrix m n K}
    {c : m → n} (hdet : (M.submatrix id c).det ≠ 0) : M.rank = Fintype.card m := by
  apply le_antisymm (Matrix.rank_le_card_height M)
  rw [← Matrix.rank_of_det_ne_zero hdet]; exact Matrix.rank_submatrix_le M id c

/-- Full column rank `M.rank = Fintype.card n` from a nonsingular square row submatrix. -/
theorem rank_eq_card_cols_of_submatrix_det_ne_zero {K m n : Type*} [Field K]
    [Finite m] [Fintype n] [DecidableEq n] {M : Matrix m n K}
    {r : n → m} (hdet : (M.submatrix r id).det ≠ 0) : M.rank = Fintype.card n := by
  cases nonempty_fintype m; rw [← Matrix.rank_transpose]
  refine rank_eq_card_rows_of_submatrix_det_ne_zero (M := Mᵀ) (c := r) ?_
  have hT : (Mᵀ).submatrix id r = (M.submatrix r id)ᵀ := rfl
  rwa [hT, Matrix.det_transpose]

/-- If an `m × n` matrix `M` over a field `K` has full row rank `M.rank = Fintype.card m`, then
there exists an injective column selection `c : m → n` with `(M.submatrix id c).det ≠ 0`. -/
theorem exists_submatrix_col_det_ne_zero_of_rank_eq_card_rows {K m n : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Fintype n] {M : Matrix m n K}
    (hrank : M.rank = Fintype.card m) :
    ∃ c : m → n, Function.Injective c ∧ (M.submatrix id c).det ≠ 0 := by
  classical
  have hspan_top : Submodule.span K (Set.range (Mᵀ).row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_transpose, hrank, Module.finrank_pi K]
  obtain ⟨κ, r, hr_inj, hr_span, hr_li⟩ := exists_linearIndependent' K (Mᵀ).row
  rw [hspan_top] at hr_span
  have : Finite κ := Finite.of_injective r hr_inj
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card m := by
    have h1 := finrank_span_eq_card hr_li
    rw [hr_span, finrank_top, Module.finrank_pi K] at h1; exact h1.symm
  let e : m ≃ κ := (Fintype.equivOfCardEq hcard).symm
  let c : m → n := r ∘ e
  let B : Matrix m m K := M.submatrix id c
  have hB_T_li : LinearIndependent K (Bᵀ).row := by
    have hrow : (Bᵀ).row = ((Mᵀ).row ∘ r) ∘ e := rfl
    rw [hrow]; exact hr_li.comp e e.injective
  have hB_det : B.det ≠ 0 := by
    rw [← Matrix.det_transpose]; intro hdet0
    obtain ⟨v, hv_ne, hvB⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    exact hv_ne ((Matrix.vecMul_injective_iff.mpr hB_T_li)
      (hvB.trans (Matrix.zero_vecMul Bᵀ).symm))
  exact ⟨c, hr_inj.comp e.injective, hB_det⟩

end Matrix

namespace Digraph.IsAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Maximal generic rank theorem (forward convention)**: over the rational function field
`F := FractionRing (MvPolynomial (V × V) K)` for any field `K`, the rectangular minor
`((D.symbolicTransfer K).map (algebraMap _ F)).submatrix A B` has full row rank `m` iff there
exist `f : Fin m → Fin n` and `m` pairwise vertex-disjoint walks from `A i` to `B (f i)`. -/
theorem rank_submatrix_symbolicTransfer_eq_iff {D : Digraph V} (hD : D.IsAcyclic) (K : Type*)
    [Field K] {m n : ℕ} (A : Fin m → V) (B : Fin n → V) :
    let F := FractionRing (MvPolynomial (V × V) K)
    (((D.symbolicTransfer K).map (algebraMap (MvPolynomial (V × V) K) F)).submatrix A B).rank =
        m ↔
      ∃ (f : Fin m → Fin n) (P : ∀ i : Fin m, TauCeti.ArrowWalk D.AdjHom (A i) (B (f i))),
        Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j) := by
  intro F
  let φ : MvPolynomial (V × V) K →+* F := algebraMap (MvPolynomial (V × V) K) F
  let M : Matrix (Fin m) (Fin n) F := ((D.symbolicTransfer K).map φ).submatrix A B
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (MvPolynomial (V × V) K) F
  constructor
  · intro hrank
    have hrank' : M.rank = Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using hrank
    obtain ⟨f, _, hdet⟩ := Matrix.exists_submatrix_col_det_ne_zero_of_rank_eq_card_rows hrank'
    have hsub : M.submatrix id f = ((D.symbolicTransfer K).submatrix A (B ∘ f)).map φ := rfl
    have hdet_poly : ((D.symbolicTransfer K).submatrix A (B ∘ f)).det ≠ 0 := by
      intro h0; apply hdet
      rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    obtain ⟨σ, P, hP⟩ := (hD.det_submatrix_symbolicTransfer_ne_zero_iff K A (B ∘ f)).mp hdet_poly
    exact ⟨f ∘ σ, P, hP⟩
  · rintro ⟨f, P, hP⟩
    have hdet_poly := hD.det_submatrix_symbolicTransfer_ne_zero_of_pairwise_disjoint K P hP
    have hsub : M.submatrix id f = ((D.symbolicTransfer K).submatrix A (B ∘ f)).map φ := rfl
    have hdet : (M.submatrix id f).det ≠ 0 := by
      rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff φ hφ_inj).mpr hdet_poly
    simpa only [Fintype.card_fin] using
      Matrix.rank_eq_card_rows_of_submatrix_det_ne_zero (M := M) (c := f) hdet

/-- Surjectivity of `mulVec` over `FractionRing (MvPolynomial (V × V) K)` under `m` pairwise
vertex-disjoint paths from `A` into `B ∘ f`. -/
theorem mulVec_surjective_submatrix_symbolicTransfer_of_pairwise_disjoint {D : Digraph V}
    (hD : D.IsAcyclic) (K : Type*) [Field K] {m n : ℕ} {A : Fin m → V} {B : Fin n → V}
    (f : Fin m → Fin n) (P : ∀ i : Fin m, TauCeti.ArrowWalk D.AdjHom (A i) (B (f i)))
    (hP : Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j)) :
    let F := FractionRing (MvPolynomial (V × V) K)
    ((((D.symbolicTransfer K).map
        (algebraMap (MvPolynomial (V × V) K) F)).submatrix A B).mulVec).Surjective := by
  intro F
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  exact (hD.rank_submatrix_symbolicTransfer_eq_iff K A B).mpr ⟨f, P, hP⟩

/-- **Maximal generic rank theorem (reversed-arc convention)**: over
`F := FractionRing (MvPolynomial (V × V) K)`, the `m × n` minor
`(((1 - (D.symbolicAdj K)ᵀ)⁻¹).map (algebraMap _ F)).submatrix A B` has full row rank `m` iff
there exist `f : Fin m → Fin n` and `m` pairwise vertex-disjoint walks from `B (f i)` to `A i`. -/
theorem rank_submatrix_inv_one_sub_transpose_symbolicAdj_eq_iff {D : Digraph V} (hD : D.IsAcyclic)
    (K : Type*) [Field K] {m n : ℕ} (A : Fin m → V) (B : Fin n → V) :
    let F := FractionRing (MvPolynomial (V × V) K)
    ((((1 - (D.symbolicAdj K)ᵀ)⁻¹).map
        (algebraMap (MvPolynomial (V × V) K) F)).submatrix A B).rank = m ↔
      ∃ (f : Fin m → Fin n) (P : ∀ i : Fin m, TauCeti.ArrowWalk D.AdjHom (B (f i)) (A i)),
        Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j) := by
  intro F
  let φ : MvPolynomial (V × V) K →+* F := algebraMap (MvPolynomial (V × V) K) F
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (MvPolynomial (V × V) K) F
  constructor
  · intro hrank
    let M : Matrix (Fin m) (Fin n) F := (((1 - (D.symbolicAdj K)ᵀ)⁻¹).map φ).submatrix A B
    have hrank' : M.rank = Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using hrank
    obtain ⟨f, _, hdet⟩ := Matrix.exists_submatrix_col_det_ne_zero_of_rank_eq_card_rows hrank'
    have hsub : M.submatrix id f = (((1 - (D.symbolicAdj K)ᵀ)⁻¹).submatrix A (B ∘ f)).map φ := rfl
    have hdet_poly : ((D.symbolicTransfer K).submatrix (B ∘ f) A).det ≠ 0 := by
      intro h0; apply hdet
      have hT : ((1 - (D.symbolicAdj K)ᵀ)⁻¹).submatrix A (B ∘ f) =
          ((D.symbolicTransfer K).submatrix (B ∘ f) A)ᵀ := by
        ext i j; simp [D.inv_one_sub_transpose_symbolicAdj K]
      rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hT, Matrix.det_transpose, h0,
        map_zero]
    obtain ⟨σ, P, hP⟩ := (hD.det_submatrix_symbolicTransfer_ne_zero_iff K (B ∘ f) A).mp hdet_poly
    refine ⟨f ∘ σ.symm, fun i ↦ (P (σ.symm i)).castTarget (by simp), fun i j hij ↦ ?_⟩
    dsimp only; rw [TauCeti.areVertexDisjoint_iff, TauCeti.ArrowWalk.vertices_castTarget,
      TauCeti.ArrowWalk.vertices_castTarget]
    exact TauCeti.areVertexDisjoint_iff.mp (hP (σ.symm.injective.ne hij))
  · rintro ⟨f, P, hP⟩
    have hT_eq : (((1 - (D.symbolicAdj K)ᵀ)⁻¹).map φ).submatrix A B =
        (((D.symbolicTransfer K).map φ).submatrix B A)ᵀ := by
      ext i j; simp [D.inv_one_sub_transpose_symbolicAdj K]
    rw [hT_eq, Matrix.rank_transpose]
    have hdet_poly := hD.det_submatrix_symbolicTransfer_ne_zero_of_pairwise_disjoint K P hP
    have hsub : ((((D.symbolicTransfer K).map φ).submatrix B A).submatrix f id) =
        ((D.symbolicTransfer K).submatrix (B ∘ f) A).map φ := rfl
    have hdet : (((((D.symbolicTransfer K).map φ).submatrix B A)).submatrix f id).det ≠ 0 := by
      rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff φ hφ_inj).mpr hdet_poly
    simpa only [Fintype.card_fin] using Matrix.rank_eq_card_cols_of_submatrix_det_ne_zero
      (M := ((D.symbolicTransfer K).map φ).submatrix B A) (r := f) hdet

/-- Surjectivity of `mulVec` for the reversed-arc matrix `(1 - (D.symbolicAdj K)ᵀ)⁻¹` over
`FractionRing (MvPolynomial (V × V) K)`. -/
theorem mulVec_surjective_submatrix_inv_one_sub_transpose_symbolicAdj {D : Digraph V}
    (hD : D.IsAcyclic) (K : Type*) [Field K] {m n : ℕ} {A : Fin m → V} {B : Fin n → V}
    (f : Fin m → Fin n) (P : ∀ i : Fin m, TauCeti.ArrowWalk D.AdjHom (B (f i)) (A i))
    (hP : Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j)) :
    let F := FractionRing (MvPolynomial (V × V) K)
    (((((1 - (D.symbolicAdj K)ᵀ)⁻¹).map
        (algebraMap (MvPolynomial (V × V) K) F)).submatrix A B).mulVec).Surjective := by
  intro F
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  exact (hD.rank_submatrix_inv_one_sub_transpose_symbolicAdj_eq_iff K A B).mpr ⟨f, P, hP⟩

/-- Over any integral domain `R`, a non-intersecting path tuple admits a valuation `w` inside any
box of infinite sets `s : V × V → Set R` making the numerical Neumann minor nonsingular. -/
theorem exists_weightedAdjMatrix_det_submatrix_ne_zero_mem_pi {D : Digraph V} (hD : D.IsAcyclic)
    (R : Type*) [CommRing R] [IsDomain R] (s : V × V → Set R) (hs : ∀ e, (s e).Infinite)
    {r : ℕ} {A B : Fin r → V} {σ : Equiv.Perm (Fin r)} (P : TauCeti.PathTuple D.AdjHom A B σ)
    (hP : TauCeti.IsNonIntersecting P) :
    ∃ w ∈ Set.pi .univ s,
      (((1 - D.weightedAdjMatrix fun u v ↦ w (u, v))⁻¹).submatrix A B).det ≠ 0 := by
  obtain ⟨w, hws, hw⟩ := MvPolynomial.exists_eval_ne_zero_mem_pi s hs
    ((hD.det_submatrix_symbolicTransfer_ne_zero_iff R A B).mpr ⟨σ, P, hP⟩)
  refine ⟨w, hws, ?_⟩
  have hmap : (((1 - D.weightedAdjMatrix fun u v ↦ w (u, v))⁻¹).submatrix A B) =
      ((D.symbolicTransfer R).submatrix A B).map (MvPolynomial.eval w) := by
    rw [← hD.map_eval_symbolicTransfer w]; rfl
  rwa [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- Over any infinite integral domain `R`, if `r` non-intersecting paths connect `A` to `B ∘ σ`,
there exists `w : V × V → R` making `(((1 - D.weightedAdjMatrix ...)⁻¹).submatrix A B).det ≠ 0`.
-/
theorem exists_weightedAdjMatrix_det_submatrix_ne_zero {D : Digraph V} (hD : D.IsAcyclic)
    (R : Type*) [CommRing R] [IsDomain R] [Infinite R] {r : ℕ} {A B : Fin r → V}
    {σ : Equiv.Perm (Fin r)} (P : TauCeti.PathTuple D.AdjHom A B σ)
    (hP : TauCeti.IsNonIntersecting P) :
    ∃ w : V × V → R,
      (((1 - D.weightedAdjMatrix fun u v ↦ w (u, v))⁻¹).submatrix A B).det ≠ 0 :=
  let ⟨w, _, hw⟩ := hD.exists_weightedAdjMatrix_det_submatrix_ne_zero_mem_pi R (fun _ ↦ Set.univ)
    (fun _ ↦ Set.infinite_univ) P hP
  ⟨w, hw⟩

/-- Over `ℝ`, a non-intersecting path tuple yields strictly positive weights `w : V × V → ℝ`
(`0 < w e`) making the Neumann minor nonsingular. -/
theorem exists_pos_weightedAdjMatrix_det_submatrix_ne_zero_real {D : Digraph V} (hD : D.IsAcyclic)
    {r : ℕ} {A B : Fin r → V} {σ : Equiv.Perm (Fin r)} (P : TauCeti.PathTuple D.AdjHom A B σ)
    (hP : TauCeti.IsNonIntersecting P) :
    ∃ w : V × V → ℝ, (∀ e, 0 < w e) ∧
      (((1 - D.weightedAdjMatrix fun u v ↦ w (u, v))⁻¹).submatrix A B).det ≠ 0 := by
  obtain ⟨w, hm, hd⟩ := hD.exists_weightedAdjMatrix_det_submatrix_ne_zero_mem_pi ℝ
    (fun _ ↦ Set.Ioi (0 : ℝ)) (fun _ ↦ Set.Ioi_infinite 0) P hP
  exact ⟨w, fun e ↦ hm e (Set.mem_univ e), hd⟩

/-- Over any infinite field `K`, `m` pairwise vertex-disjoint walks from `A` into `B ∘ f` yield a
valuation `w : V × V → K` making the rectangular minor have full row rank `m`. -/
theorem exists_weightedAdjMatrix_rank_submatrix_eq {D : Digraph V} (hD : D.IsAcyclic)
    (K : Type*) [Field K] [Infinite K] {m n : ℕ} {A : Fin m → V} {B : Fin n → V}
    (f : Fin m → Fin n) (P : ∀ i : Fin m, TauCeti.ArrowWalk D.AdjHom (A i) (B (f i)))
    (hP : Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j)) :
    ∃ w : V × V → K,
      (((1 - D.weightedAdjMatrix fun u v ↦ w (u, v))⁻¹).submatrix A B).rank = m := by
  obtain ⟨w, hdet⟩ := hD.exists_weightedAdjMatrix_det_submatrix_ne_zero K (A := A) (B := B ∘ f)
    (σ := 1) P hP
  exact ⟨w, by simpa only [Fintype.card_fin] using
    Matrix.rank_eq_card_rows_of_submatrix_det_ne_zero (c := f) hdet⟩

/-- Positive real-weight specialization in the reversed-arc convention
`(1 - (D.weightedAdjMatrix ...)ᵀ)⁻¹`. -/
theorem exists_pos_weightedAdjMatrix_rank_submatrix_transpose_eq_real {D : Digraph V}
    (hD : D.IsAcyclic) {m n : ℕ} {A : Fin m → V} {B : Fin n → V} (f : Fin m → Fin n)
    (P : ∀ i : Fin m, TauCeti.ArrowWalk D.AdjHom (B (f i)) (A i))
    (hP : Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j)) :
    ∃ w : V × V → ℝ, (∀ e, 0 < w e) ∧
      (((1 - (D.weightedAdjMatrix fun u v ↦ w (u, v))ᵀ)⁻¹).submatrix A B).rank = m := by
  obtain ⟨w, hw, hdet⟩ := hD.exists_pos_weightedAdjMatrix_det_submatrix_ne_zero_real
    (A := B ∘ f) (B := A) (σ := 1) P hP
  refine ⟨w, hw, ?_⟩
  let M : Matrix (Fin m) (Fin n) ℝ :=
    ((1 - (D.weightedAdjMatrix fun u v ↦ w (u, v))ᵀ)⁻¹).submatrix A B
  have hsub : M.submatrix id f =
      (((1 - D.weightedAdjMatrix fun u v ↦ w (u, v))⁻¹).submatrix (B ∘ f) A)ᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    dsimp only [M, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, Function.comp_apply]
    rw [← Matrix.transpose_apply (1 - (D.weightedAdjMatrix fun u v ↦ w (u, v))ᵀ)⁻¹
        (B (f j)) (A i),
      Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose]
  simpa only [Fintype.card_fin] using Matrix.rank_eq_card_rows_of_submatrix_det_ne_zero
    (M := M) (c := f) (by rwa [hsub, Matrix.det_transpose])

end Digraph.IsAcyclic

end GenericRankAndEval

/-! ### 6. Bridge to Edmonds Matrices via Bipartite Digraphs -/

section EdmondsBridge

namespace Digraph

/-- The 2-layer bipartite digraph on `ι ⊕ ι` with directed arcs `Sum.inl i → Sum.inr j` for
`adj i j`. -/
def bipartiteDigraph {ι : Type*} (adj : ι → ι → Prop) : Digraph (ι ⊕ ι) where
  Adj
    | Sum.inl i, Sum.inr j => adj i j
    | _, _ => False

/-- Definitional unfolding of `Digraph.bipartiteDigraph`. -/
lemma bipartiteDigraph_def {ι : Type*} (adj : ι → ι → Prop) :
    bipartiteDigraph adj =
      ⟨fun x y ↦ match x, y with | Sum.inl i, Sum.inr j => adj i j | _, _ => False⟩ := rfl

/-- Adjacency characterization for `Digraph.bipartiteDigraph`. -/
@[simp, grind =]
theorem bipartiteDigraph_adj {ι : Type*} (adj : ι → ι → Prop) (x y : ι ⊕ ι) :
    (bipartiteDigraph adj).Adj x y ↔ ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ adj i j := by
  cases x <;> cases y <;> simp [bipartiteDigraph]

/-- Every bipartite 2-layer digraph `bipartiteDigraph adj` is acyclic. -/
theorem isAcyclic_bipartiteDigraph {ι : Type*} (adj : ι → ι → Prop) :
    (bipartiteDigraph adj).IsAcyclic := by
  intro v hv
  obtain ⟨w, hvw, hwv⟩ := Relation.TransGen.head'_iff.mp hv
  obtain ⟨i, j, rfl, rfl, -⟩ := (bipartiteDigraph_adj adj _ _).mp hvw
  rcases Relation.ReflTransGen.cases_head hwv with heq | ⟨z, h₁, _⟩
  · exact Sum.inr_ne_inl heq
  · obtain ⟨_, _, h2, _, _⟩ := (bipartiteDigraph_adj adj _ _).mp h₁
    cases h2

/-- The symbolic adjacency matrix of `bipartiteDigraph adj` squares to zero. -/
theorem bipartiteDigraph_symbolicAdj_sq_eq_zero {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (adj : ι → ι → Prop) : ((bipartiteDigraph adj).symbolicAdj R) ^ 2 = 0 := by
  ext x y
  rw [pow_apply_eq_sum_finsetWalkLength (isSupportedOn_symbolicAdj _ _) 2 x y]
  have hempty : (bipartiteDigraph adj).finsetWalkLength 2 x y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hlen : p.length = 2 := mem_finsetWalkLength_iff.mp hp
    cases p with
    | nil => simp at hlen
    | @cons w _ q e =>
      cases q with
      | nil => simp at hlen
      | @cons z _ q' e' =>
        obtain ⟨_, _, _, hw, _⟩ := (bipartiteDigraph_adj adj _ _).mp e'.down
        obtain ⟨_, _, hw', _, _⟩ := (bipartiteDigraph_adj adj _ _).mp e.down
        exact Sum.inl_ne_inr (hw'.symm.trans hw)
  simp [hempty]

/-- Evaluating the `(Sum.inl, Sum.inr)` block of `(bipartiteDigraph adj).symbolicTransfer R` under
`Sum.inl i × Sum.inr j ↦ X (i, j)` recovers `Matrix.edmondsMatrix R adj`. -/
theorem submatrix_bipartiteDigraph_symbolicTransfer_map_eq_edmondsMatrix {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (adj : ι → ι → Prop) [DecidableRel adj] :
    let g : (ι ⊕ ι) × (ι ⊕ ι) → MvPolynomial (ι × ι) R := fun
      | (Sum.inl i, Sum.inr j) => MvPolynomial.X (i, j)
      | _ => 0
    (((bipartiteDigraph adj).symbolicTransfer R).submatrix Sum.inl Sum.inr).map
        (MvPolynomial.eval₂Hom MvPolynomial.C g) =
      Matrix.edmondsMatrix R adj := by
  intro g
  have hsq : ((bipartiteDigraph adj).symbolicAdj R) ^ 2 = 0 :=
    bipartiteDigraph_symbolicAdj_sq_eq_zero adj
  have hmul :
      (1 - (bipartiteDigraph adj).symbolicAdj R) * (1 + (bipartiteDigraph adj).symbolicAdj R) =
        1 := by
    calc
      (1 - (bipartiteDigraph adj).symbolicAdj R) * (1 + (bipartiteDigraph adj).symbolicAdj R)
          = 1 - ((bipartiteDigraph adj).symbolicAdj R) ^ 2 := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]
  have hinv : (bipartiteDigraph adj).symbolicTransfer R =
      1 + (bipartiteDigraph adj).symbolicAdj R := by
    rw [symbolicTransfer_def, Matrix.inv_eq_right_inv hmul]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply, Matrix.submatrix_apply, hinv, Matrix.add_apply, Matrix.one_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h Sum.inl_ne_inr), zero_add, Matrix.edmondsMatrix_apply]
  by_cases hij : adj i j
  · have hadj : (bipartiteDigraph adj).Adj (Sum.inl i) (Sum.inr j) :=
      (bipartiteDigraph_adj adj _ _).mpr ⟨i, j, rfl, rfl, hij⟩
    rw [symbolicAdj_apply_of_adj _ R hadj, ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    simp [g]
  · have hnadj : ¬ (bipartiteDigraph adj).Adj (Sum.inl i) (Sum.inr j) := by
      rw [bipartiteDigraph_adj]
      rintro ⟨i', j', h1, h2, h⟩
      obtain rfl := Sum.inl.inj h1; obtain rfl := Sum.inr.inj h2; exact hij h
    rw [symbolicAdj_apply_of_not_adj _ R hnadj, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      map_zero]

end Digraph

end EdmondsBridge

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

namespace Digraph

/-- Acyclic `Fin 4` diamond digraph with arcs `(0, 1)`, `(0, 2)`, `(1, 2)`, `(1, 3)`, and `(2, 3)`.
-/
def finFourDiamond : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

theorem isAcyclic_finFourDiamond : finFourDiamond.IsAcyclic := by
  rw [isAcyclic_iff_exists_equiv_fin]
  refine ⟨finCongr (Fintype.card_fin 4).symm, ?_⟩
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Positive witness on `finFourDiamond`: `2` vertex-disjoint paths join `![0, 1]` to `![2, 3]`,
yielding nonzero symbolic determinant over `ℤ`, generic rank `2` over
`FractionRing (MvPolynomial (Fin 4 × Fin 4) ℝ)`, and a positive real realization. -/
theorem finFourDiamond_symbolicTransfer_det_ne_zero_witness :
    let A : Fin 2 → Fin 4 := ![0, 1]
    let B : Fin 2 → Fin 4 := ![2, 3]
    let F := FractionRing (MvPolynomial (Fin 4 × Fin 4) ℝ)
    ((finFourDiamond.symbolicTransfer ℤ).submatrix A B).det ≠ 0 ∧
      (((finFourDiamond.symbolicTransfer ℝ).map
          (algebraMap (MvPolynomial (Fin 4 × Fin 4) ℝ) F)).submatrix A B).rank = 2 ∧
      ∃ w : Fin 4 × Fin 4 → ℝ, (∀ e, 0 < w e) ∧
        (((1 - finFourDiamond.weightedAdjMatrix fun u v ↦ w (u, v))⁻¹).submatrix A B).det ≠ 0 := by
  let A : Fin 2 → Fin 4 := ![0, 1]
  let B : Fin 2 → Fin 4 := ![2, 3]
  have h02 : finFourDiamond.Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h13 : finFourDiamond.Adj 1 3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  let P : ∀ k : Fin 2, TauCeti.ArrowWalk finFourDiamond.AdjHom (A k) (B k) := fun
    | ⟨0, _⟩ => (TauCeti.ArrowWalk.nil (0 : Fin 4)).cons ⟨h02⟩
    | ⟨1, _⟩ => (TauCeti.ArrowWalk.nil (1 : Fin 4)).cons ⟨h13⟩
  have hP : Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j) := by
    intro i j hij
    rw [TauCeti.areVertexDisjoint_iff]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · intro v hv₀ hv₁
      change v ∈ [0, 2] at hv₀; change v ∈ [1, 3] at hv₁; fin_cases v <;> simp_all
    · intro v hv₁ hv₀
      change v ∈ [1, 3] at hv₁; change v ∈ [0, 2] at hv₀; fin_cases v <;> simp_all
    · exact absurd rfl hij
  exact ⟨isAcyclic_finFourDiamond.det_submatrix_symbolicTransfer_ne_zero_of_pairwise_disjoint
      ℤ P hP,
    (isAcyclic_finFourDiamond.rank_submatrix_symbolicTransfer_eq_iff ℝ A B).mpr ⟨id, P, hP⟩,
    isAcyclic_finFourDiamond.exists_pos_weightedAdjMatrix_det_submatrix_ne_zero_real
      (A := A) (B := B) (σ := 1) P hP⟩

/-- Acyclic `Fin 4` bottleneck digraph with arcs `(0, 1)`, `(1, 2)`, and `(1, 3)`. -/
def finFourBottleneck : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)

theorem isAcyclic_finFourBottleneck : finFourBottleneck.IsAcyclic := by
  rw [isAcyclic_iff_exists_equiv_fin]
  refine ⟨finCongr (Fintype.card_fin 4).symm, ?_⟩
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Negative/sharpness witness on `finFourBottleneck`: individual walks `0 ⇝ 2` and `1 ⇝ 3` exist,
yet vertex `1` separates `0` from `{2, 3}`, forcing the symbolic `2 × 2` determinant to vanish and
the generic rank to be strictly less than `2`. -/
theorem finFourBottleneck_symbolicTransfer_det_eq_zero_witness :
    let A : Fin 2 → Fin 4 := ![0, 1]
    let B : Fin 2 → Fin 4 := ![2, 3]
    let F := FractionRing (MvPolynomial (Fin 4 × Fin 4) ℝ)
    Nonempty (TauCeti.ArrowWalk finFourBottleneck.AdjHom 0 2) ∧
      Nonempty (TauCeti.ArrowWalk finFourBottleneck.AdjHom 1 3) ∧
      ((finFourBottleneck.symbolicTransfer ℤ).submatrix A B).det = 0 ∧
      (((finFourBottleneck.symbolicTransfer ℝ).map
          (algebraMap (MvPolynomial (Fin 4 × Fin 4) ℝ) F)).submatrix A B).rank < 2 := by
  let A : Fin 2 → Fin 4 := ![0, 1]
  let B : Fin 2 → Fin 4 := ![2, 3]
  let F := FractionRing (MvPolynomial (Fin 4 × Fin 4) ℝ)
  have h01 : finFourBottleneck.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : finFourBottleneck.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h13 : finFourBottleneck.Adj 1 3 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hmem_one : ∀ {u : Fin 4} (q : TauCeti.ArrowWalk finFourBottleneck.AdjHom 0 u),
      u ≠ 0 → (1 : Fin 4) ∈ q.vertices := by
    intro u q hu
    induction q with
    | nil => exact (hu rfl).elim
    | @cons a _ q' e ih =>
      rcases eq_or_ne a 0 with rfl | ha0
      · rcases e.down with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rw [TauCeti.ArrowWalk.vertices_cons]; simp
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · change (1 : Fin 4) ∈ (TauCeti.ArrowWalk.cons q' e).vertices
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_left _ (ih ha0)
  have hno_disj : ∀ {g : Fin 2 → Fin 4} {σ : Equiv.Perm (Fin 2)}
      (P : TauCeti.PathTuple finFourBottleneck.AdjHom A g σ),
      (∀ k : Fin 2, g k ∈ ({2, 3} : Finset (Fin 4))) → ¬ TauCeti.IsNonIntersecting P := by
    intro g σ P hg hnon
    have hdisj := TauCeti.isNonIntersecting_iff.mp hnon (by decide : (0 : Fin 2) ≠ 1)
    have hne0 : g (σ 0) ≠ 0 := by
      have hm := hg (σ 0)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> rw [h] <;> decide
    exact TauCeti.areVertexDisjoint_iff.mp hdisj 1 (hmem_one (P 0) hne0)
      (@Quiver.Path.start_mem_vertices (Fin 4) ⟨finFourBottleneck.AdjHom⟩ _ _ (P 1))
  refine ⟨⟨((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons ⟨h01⟩).cons ⟨h12⟩⟩,
    ⟨(TauCeti.ArrowWalk.nil (1 : Fin 4)).cons ⟨h13⟩⟩, ?_, ?_⟩
  · by_contra hne
    obtain ⟨σ, P, hP⟩ :=
      (isAcyclic_finFourBottleneck.det_submatrix_symbolicTransfer_ne_zero_iff ℤ A B).mp hne
    exact hno_disj P (fun k ↦ by fin_cases k <;> decide) hP
  · have hle : (((finFourBottleneck.symbolicTransfer ℝ).map
        (algebraMap (MvPolynomial (Fin 4 × Fin 4) ℝ) F)).submatrix A B).rank ≤
        Fintype.card (Fin 2) := Matrix.rank_le_card_height _
    rw [Fintype.card_fin] at hle
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨f, P, hP⟩ :=
      (isAcyclic_finFourBottleneck.rank_submatrix_symbolicTransfer_eq_iff ℝ A B).mp heq
    exact hno_disj (g := B ∘ f) (σ := 1) P (fun k ↦ by
      by_cases hfk : f k = 0
      · simp [B, hfk]
      · have h1 : f k = 1 := Fin.ext (by have := (f k).isLt; omega)
        simp [B, h1]) hP

/-- Sharpness witness on `finThreeCycle`: dropping `D.IsAcyclic` falsifies both matrix nilpotency
and unit determinant of `1 - J`, since `(adjMatrix finThreeCycle ℤ) ^ 3 ≠ 0` and
`(1 - adjMatrix finThreeCycle ℤ).det = 0`. -/
theorem finThreeCycle_not_isAcyclic_det_one_sub_eq_zero_witness :
    ¬ finThreeCycle.IsAcyclic ∧
      (adjMatrix finThreeCycle ℤ) ^ 3 ≠ 0 ∧
      (1 - adjMatrix finThreeCycle ℤ).det = 0 := by
  have h01 : finThreeCycle.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : finThreeCycle.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h20 : finThreeCycle.Adj 2 0 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hnot : ¬ finThreeCycle.IsAcyclic :=
    fun h ↦ h 0 (((Relation.TransGen.single h01).tail h12).tail h20)
  have hpow : (adjMatrix finThreeCycle ℤ) ^ 3 ≠ 0 := by
    intro h0
    have h00 : ((adjMatrix finThreeCycle ℤ) ^ 3) 0 0 = 0 := by rw [h0]; rfl
    have hne : ((adjMatrix finThreeCycle ℤ) ^ 3) 0 0 ≠ 0 := by
      rw [finThreeCycle.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk]
      exact ⟨(((TauCeti.ArrowWalk.nil (0 : Fin 3)).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h20⟩, rfl⟩
    exact hne h00
  have hdet : (1 - adjMatrix finThreeCycle ℤ).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ ↦ 1, fun h1 ↦ one_ne_zero (congrFun h1 0), ?_⟩
    have hn : ∀ a b : Fin 3, (a, b) ≠ (0, 1) → (a, b) ≠ (1, 2) → (a, b) ≠ (2, 0) →
        ¬ finThreeCycle.Adj a b := fun a b h1 h2 h3 ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [finThreeCycle_adj_iff]
    ext u
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, mul_one,
      Pi.zero_apply, Fin.sum_univ_three]
    fin_cases u
    · simp [adjMatrix_apply_of_adj h01, adjMatrix_apply_of_not_adj (hn 0 0 (by decide) (by decide)
        (by decide)), adjMatrix_apply_of_not_adj (hn 0 2 (by decide) (by decide) (by decide))]
    · simp [adjMatrix_apply_of_adj h12, adjMatrix_apply_of_not_adj (hn 1 0 (by decide) (by decide)
        (by decide)), adjMatrix_apply_of_not_adj (hn 1 1 (by decide) (by decide) (by decide))]
    · simp [adjMatrix_apply_of_adj h20, adjMatrix_apply_of_not_adj (hn 2 1 (by decide) (by decide)
        (by decide)), adjMatrix_apply_of_not_adj (hn 2 2 (by decide) (by decide) (by decide))]
  exact ⟨hnot, hpow, hdet⟩

end Digraph

end ConcreteWitnesses
