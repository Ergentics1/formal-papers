/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SquareSumConjecture
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Spectral Characterizations of Regular, Complete, Bipartite, Complete Bipartite, and Star Graphs

Closed-form $L_\alpha$-spectra and spectral characterizations for fundamental graph classes:
- **Regular & complete graphs**: affine image of adjacency spectrum, order-reversing
  ($\alpha \le 1$) and order-preserving ($\alpha \ge 1$) sorted eigenvalues, and $L_\alpha(K_V)$.
- **Bipartite graphs**: diagonal $\pm 1$ similarity between $L_\alpha(G)$ and $A_\alpha(G)$ over
  every commutative ring, and $G$ is bipartite $\iff \mathrm{Spec}(L_\alpha(G)) =
  \mathrm{Spec}(A_\alpha(G))$ for every $\alpha \ne 1$ (and for all $\alpha \in [0, 1]$).
- **Complete bipartite & star graphs**: $L_\alpha(K_{U, W})$ characteristic polynomial over any
  commutative ring, real spectrum multiset, all four sorted branches for $1 \le |W| \le |U|$ and
  $\alpha \ge 0$, star graphs (`starGraph` and $K_{1, n-1}$), and sharpness witnesses.

## Main declarations

- **Regular & complete**: `IsRegularOfDegree.convexLapMatrix_eq`,
  `IsRegularOfDegree.convexLapSpectrum_eq`, `IsRegularOfDegree.sortedConvexLapEigenvalue_of_le_one`,
  `IsRegularOfDegree.sortedConvexLapEigenvalue_of_one_le`, `convexLapCharpoly_top`,
  `convexLapSpectrum_top`, `sortedConvexLapEigenvalue_top_{of_lt_of_le_one,last_of_le_one}`.
- **Bipartite**: `IsBipartite.convexLapCharpoly_eq_convexAdjCharpoly`,
  `IsBipartite.convexLapSpectrum_eq_convexAdjSpectrum`,
  `isBipartite_iff_convexLapSpectrum_eq_convexAdjSpectrum{_of_ne_one,}`,
  `isBipartite_iff_forall_Icc_convexLapSpectrum_eq`.
- **Complete bipartite, stars & witnesses**: `completeBipartiteLapRootPlus`,
  `completeBipartiteLapRootMinus`, `convexLapCharpoly_completeBipartiteGraph`,
  `convexLapSpectrum_completeBipartiteGraph`,
  `sortedConvexLapEigenvalue_completeBipartiteGraph_{zero,last,of_lt_card_right,of_card_right_le}`,
  `convexLapSpectrum_starGraph`, `sortedConvexLapEigenvalue_starGraph_{zero,last,mid}`,
  `convexLapSpectrum_completeBipartiteGraph_fin_one`,
  `sortedConvexLapEigenvalue_completeBipartiteGraph_fin_one_{zero,last,mid}`,
  `exists_not_isBipartite_convexLapSpectrum_one_eq`,
  `exists_regular_sortedConvexLapEigenvalue_ne_unreversed`,
  `exists_completeBipartiteGraph_last_ne_alpha_mul_right`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Helpers and Regular Graphs -/

private lemma sortedConvexLapEigenvalue_eq_of_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ}
    {f : Fin (Fintype.card V) → ℝ} (hf : Antitone f)
    (hspec : G.convexLapSpectrum α = Multiset.map f Finset.univ.val) :
    G.sortedConvexLapEigenvalue α = f := by
  have hsort := (G.isHermitian_convexLapMatrix α).sort_roots_charpoly_eq_eigenvalues₀
  rw [← convexLapCharpoly_def, ← convexLapSpectrum_def, hspec, Fin.univ_val_map, Multiset.map_coe,
    List.map_ofFn, show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hf.sortedGE_ofFn)] at hsort
  rw [sortedConvexLapEigenvalue_def]; exact List.ofFn_injective hsort.symm

private lemma lift_convexLapCharpoly_of_real {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q0 : (ℤ[X])[X]) (α : R)
    (hreal : ∀ a : ℝ, G.convexLapCharpoly a = Q0.map (Polynomial.aeval a).toRingHom) :
    G.convexLapCharpoly α = Q0.map (Polynomial.aeval α).toRingHom := by
  have hZX : G.convexLapCharpoly (Polynomial.X : ℤ[X]) = Q0 := by
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
    have hk : ∀ a : ℝ, ((G.convexLapCharpoly (Polynomial.X : ℤ[X])).coeff k).eval₂
        (Int.castRingHom ℝ) a = (Q0.coeff k).eval₂ (Int.castRingHom ℝ) a := fun a ↦ by
      have ha : (G.convexLapCharpoly (Polynomial.X : ℤ[X])).map (Polynomial.aeval a).toRingHom =
          Q0.map (Polynomial.aeval a).toRingHom := by
        rw [G.map_convexLapCharpoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
        exact hreal a
      simpa [Polynomial.coeff_map, Polynomial.aeval_def] using
        congrArg (fun p : ℝ[X] ↦ p.coeff k) ha
    exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
      (Polynomial.funext fun a ↦ by simpa [Polynomial.eval_map] using hk a)
  have hmap := congrArg (Polynomial.map (Polynomial.aeval α).toRingHom) hZX
  rwa [G.map_convexLapCharpoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.aeval_X] at hmap

section RegularGraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a `k`-regular finite simple graph `G`, $L_\alpha(G) = (\alpha k) I + (\alpha - 1) A(G)$. -/
theorem IsRegularOfDegree.convexLapMatrix_eq {R : Type*} [Ring R] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (α : R) :
    G.convexLapMatrix α = (α * (k : R)) • (1 : Matrix V V R) + (α - 1) • G.adjMatrix R := by
  rw [convexLapMatrix_def, hreg.degMatrix_eq R]
  congr 1; ext u v; by_cases h : u = v <;> simp [h, Matrix.natCast_apply]

private lemma charpoly_affine_of_isHermitian {A : Matrix V V ℝ} (hA : A.IsHermitian) (a b : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • A).charpoly =
      ∏ i : V, (Polynomial.X - Polynomial.C (a + b * hA.eigenvalues i)) := by
  let U := hA.eigenvectorUnitary
  have hdiag : a • (1 : Matrix V V ℝ) + b • A =
      Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ a + b * hA.eigenvalues i) := by
    have h1 : (1 : Matrix V V ℝ) = Unitary.conjStarAlgAut ℝ _ U (1 : Matrix V V ℝ) := by simp
    conv_lhs => rw [hA.spectral_theorem, h1]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
  simp [Matrix.charpoly_diagonal]

/-- Unordered $L_\alpha$-spectrum multiset of a `k`-regular finite simple graph `G`. -/
theorem IsRegularOfDegree.convexLapSpectrum_eq {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (α : ℝ) :
    G.convexLapSpectrum α =
      ((G.adjMatrix ℝ).charpoly.roots).map (fun μ ↦ α * (k : ℝ) + (α - 1) * μ) := by
  have hA := G.isHermitian_adjMatrix_real
  have hcp : G.convexLapCharpoly α =
      ∏ i : V, (Polynomial.X - Polynomial.C (α * (k : ℝ) + (α - 1) * hA.eigenvalues i)) := by
    rw [convexLapCharpoly_def, hreg.convexLapMatrix_eq α]
    exact charpoly_affine_of_isHermitian hA (α * (k : ℝ)) (α - 1)
  have hroots : ((G.adjMatrix ℝ).charpoly).roots = Multiset.map hA.eigenvalues Finset.univ.val := by
    simpa [RCLike.ofReal_real_eq_id] using hA.roots_charpoly_eq_eigenvalues
  rw [convexLapSpectrum_def, hcp, hroots, Multiset.map_map,
    show (∏ i : V, (Polynomial.X - Polynomial.C (α * (k : ℝ) + (α - 1) * hA.eigenvalues i))) =
      ((Finset.univ.val.map fun i : V ↦ α * (k : ℝ) + (α - 1) * hA.eigenvalues i).map fun r ↦
        Polynomial.X - Polynomial.C r).prod by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]
  rfl

/-- For `k`-regular `G` and `α ≤ 1`, `α - 1 ≤ 0` reverses the sorted adjacency eigenvalues. -/
theorem IsRegularOfDegree.sortedConvexLapEigenvalue_of_le_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) {α : ℝ} (hα : α ≤ 1)
    (i : Fin (Fintype.card V)) :
    G.sortedConvexLapEigenvalue α i = α * (k : ℝ) + (α - 1) * G.adjEigenvalues i.rev := by
  let f : Fin (Fintype.card V) → ℝ := fun j ↦ α * (k : ℝ) + (α - 1) * G.adjEigenvalues j.rev
  have hf : Antitone f := fun a b hab ↦ by
    have := G.adjEigenvalues_antitone (Fin.rev_le_rev.mpr hab); dsimp only [f]; nlinarith
  have hspec : G.convexLapSpectrum α = Multiset.map f Finset.univ.val := by
    rw [hreg.convexLapSpectrum_eq α, G.roots_charpoly_adjMatrix_real, Multiset.map_map]
    have hbi := Finset.map_univ_equiv (Fin.revPerm (n := Fintype.card V))
    conv_lhs => rw [(congrArg Finset.val hbi).symm, Finset.map_val, Multiset.map_map]
    rfl
  exact congrFun (sortedConvexLapEigenvalue_eq_of_antitone hf hspec) i

/-- For `k`-regular `G` and `1 ≤ α`, `α - 1 ≥ 0` preserves the sorted adjacency eigenvalues. -/
theorem IsRegularOfDegree.sortedConvexLapEigenvalue_of_one_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) {α : ℝ} (hα : 1 ≤ α)
    (i : Fin (Fintype.card V)) :
    G.sortedConvexLapEigenvalue α i = α * (k : ℝ) + (α - 1) * G.adjEigenvalues i := by
  let f : Fin (Fintype.card V) → ℝ := fun j ↦ α * (k : ℝ) + (α - 1) * G.adjEigenvalues j
  have hf : Antitone f := fun a b hab ↦ by
    have := G.adjEigenvalues_antitone hab; dsimp only [f]; nlinarith
  have hspec : G.convexLapSpectrum α = Multiset.map f Finset.univ.val := by
    rw [hreg.convexLapSpectrum_eq α, G.roots_charpoly_adjMatrix_real, Multiset.map_map]; rfl
  exact congrFun (sortedConvexLapEigenvalue_eq_of_antitone hf hspec) i

end RegularGraphs

/-! ### 2. Complete Graphs $K_V$ -/

section CompleteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma charpoly_top_real_aux [Nonempty V] (α : ℝ) :
    (⊤ : SimpleGraph V).convexLapCharpoly α =
      (Polynomial.X - Polynomial.C (2 * α * (Fintype.card V : ℝ) - 2 * α - (Fintype.card V : ℝ) +
          1)) *
        (Polynomial.X - Polynomial.C (α * (Fintype.card V : ℝ) - 2 * α + 1)) ^
          (Fintype.card V - 1) := by
  let n := Fintype.card V; have hn : 1 ≤ n := Fintype.card_pos; let e := Fintype.equivFin V
  have hmat : ((⊤ : SimpleGraph V).convexLapMatrix α).reindex e e =
      (α * ((n - 1 : ℕ) : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (α - 1) • Matrix.onesSubOne (Fin n) ℝ := by
    ext i j; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [IsRegularOfDegree.top.degree_eq (e.symm i), n]
    · simp [e.symm.injective.ne hij, hij]
  have hlin : ((α * ((n - 1 : ℕ) : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (α - 1) • Matrix.onesSubOne (Fin n) ℝ).mulVecLin =
      ((α - 1) • Matrix.onesSubOne (Fin n) ℝ).mulVecLin +
        (α * ((n - 1 : ℕ) : ℝ)) • (1 : Module.End ℝ (Fin n → ℝ)) := by ext x v; simp [add_comm]
  rw [convexLapCharpoly_def, ← Matrix.charpoly_reindex e _, hmat, ← Matrix.charpoly_mulVecLin,
    hlin, LinearMap.charpoly_add_smul, Matrix.charpoly_mulVecLin,
    Matrix.charpoly_smul_onesSubOne hn (α - 1), Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.C_comp]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  congr 1
  · rw [show Polynomial.X - Polynomial.C (α * ((n - 1 : ℕ) : ℝ)) -
        Polynomial.C (((n - 1 : ℕ) : ℝ) * (α - 1)) =
        Polynomial.X - Polynomial.C (α * ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (α - 1)) by
      rw [map_add]; ring]
    congr 2; rw [hcast]; ring
  · congr 1
    have hC := map_sub (Polynomial.C (R := ℝ)) (α * ((n - 1 : ℕ) : ℝ)) (α - 1)
    rw [show Polynomial.X - Polynomial.C (α * ((n - 1 : ℕ) : ℝ)) + Polynomial.C (α - 1) =
        Polynomial.X - Polynomial.C (α * ((n - 1 : ℕ) : ℝ) - (α - 1)) by rw [hC]; ring]
    congr 2; rw [hcast]; ring

/-- Characteristic polynomial of $L_\alpha(K_V)$ over any commutative ring `R`. -/
theorem convexLapCharpoly_top {R : Type*} [CommRing R] [Nonempty V] (α : R) :
    (⊤ : SimpleGraph V).convexLapCharpoly α =
      (Polynomial.X - Polynomial.C (2 * α * (Fintype.card V : R) - 2 * α - (Fintype.card V : R) +
          1)) *
        (Polynomial.X - Polynomial.C (α * (Fintype.card V : R) - 2 * α + 1)) ^
          (Fintype.card V - 1) := by
  let Q0 : (ℤ[X])[X] :=
    (Polynomial.X - Polynomial.C (2 * Polynomial.X * (Fintype.card V : ℤ[X]) -
        2 * Polynomial.X - (Fintype.card V : ℤ[X]) + 1)) *
      (Polynomial.X - Polynomial.C (Polynomial.X * (Fintype.card V : ℤ[X]) -
        2 * Polynomial.X + 1)) ^ (Fintype.card V - 1)
  rw [lift_convexLapCharpoly_of_real (⊤ : SimpleGraph V) Q0 α fun a ↦ by
    rw [charpoly_top_real_aux a]
    simp only [Q0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_sub, map_mul, map_ofNat,
      map_natCast, map_one, Polynomial.aeval_X]]
  simp only [Q0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_sub, map_mul, map_ofNat,
    map_natCast, map_one, Polynomial.aeval_X]

/-- Real $L_\alpha$-spectrum multiset of the complete graph $K_V$. -/
theorem convexLapSpectrum_top [Nonempty V] (α : ℝ) :
    (⊤ : SimpleGraph V).convexLapSpectrum α =
      {2 * α * (Fintype.card V : ℝ) - 2 * α - (Fintype.card V : ℝ) + 1} +
        Multiset.replicate (Fintype.card V - 1) (α * (Fintype.card V : ℝ) - 2 * α + 1) := by
  have h1 := Polynomial.X_sub_C_ne_zero
    (2 * α * (Fintype.card V : ℝ) - 2 * α - (Fintype.card V : ℝ) + 1)
  have h2 : (Polynomial.X - Polynomial.C (α * (Fintype.card V : ℝ) - 2 * α + 1)) ^
      (Fintype.card V - 1) ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [convexLapSpectrum_def, convexLapCharpoly_top α, Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton]

private lemma sortedConvexLapEigenvalue_top_eq_of_le_one [Nonempty V] {α : ℝ} (hα : α ≤ 1) :
    (⊤ : SimpleGraph V).sortedConvexLapEigenvalue α =
      fun i : Fin (Fintype.card V) ↦
        if i.1 + 1 < Fintype.card V then α * (Fintype.card V : ℝ) - 2 * α + 1
        else 2 * α * (Fintype.card V : ℝ) - 2 * α - (Fintype.card V : ℝ) + 1 := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hba : 2 * α * (Fintype.card V : ℝ) - 2 * α - (Fintype.card V : ℝ) + 1 ≤
      α * (Fintype.card V : ℝ) - 2 * α + 1 := by
    have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    nlinarith
  refine sortedConvexLapEigenvalue_eq_of_antitone
    (fun i j hij ↦ by split_ifs <;> first | exact le_rfl | exact hba | omega) ?_
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hn one_pos⟩
  have hval : (Finset.univ : Finset (Fin (Fintype.card V))).val =
      last ::ₘ (Finset.univ.erase last).val := by
    have h1 := congrArg Finset.val (Finset.insert_erase (Finset.mem_univ last)).symm
    rwa [Finset.insert_val_of_notMem (Finset.notMem_erase last Finset.univ)] at h1
  rw [convexLapSpectrum_top α, hval, Multiset.map_cons,
    show (if last.1 + 1 < Fintype.card V then α * (Fintype.card V : ℝ) - 2 * α + 1
      else 2 * α * (Fintype.card V : ℝ) - 2 * α - (Fintype.card V : ℝ) + 1) =
      2 * α * (Fintype.card V : ℝ) - 2 * α - (Fintype.card V : ℝ) + 1 by
      simp [last, show ¬ (Fintype.card V - 1 + 1 < Fintype.card V) by omega],
    Multiset.map_congr rfl (g := fun _ ↦ α * (Fintype.card V : ℝ) - 2 * α + 1) fun x hx ↦ by
      have : x.1 ≠ Fintype.card V - 1 :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_def.mpr hx)).1 (Fin.ext h)
      simp [show x.1 + 1 < Fintype.card V by have := x.isLt; omega],
    Multiset.map_const', Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ last),
    Finset.card_univ, Fintype.card_fin, Multiset.singleton_add]

/-- For `α ≤ 1` and `i.1 + 1 < Fintype.card V`, the `i`-th sorted eigenvalue of $L_\alpha(K_V)$
equals `α * Fintype.card V - 2 * α + 1`. -/
theorem sortedConvexLapEigenvalue_top_of_lt_of_le_one {α : ℝ} (hα : α ≤ 1)
    {i : Fin (Fintype.card V)} (hi : i.1 + 1 < Fintype.card V) :
    (⊤ : SimpleGraph V).sortedConvexLapEigenvalue α i = α * (Fintype.card V : ℝ) - 2 * α + 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [sortedConvexLapEigenvalue_top_eq_of_le_one hα]; simp [hi]

/-- For `α ≤ 1`, the smallest sorted eigenvalue of $L_\alpha(K_V)$ equals
`2 * α * Fintype.card V - 2 * α - Fintype.card V + 1`. -/
theorem sortedConvexLapEigenvalue_top_last_of_le_one [Nonempty V] {α : ℝ} (hα : α ≤ 1) :
    (⊤ : SimpleGraph V).sortedConvexLapEigenvalue α
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      2 * α * (Fintype.card V : ℝ) - 2 * α - (Fintype.card V : ℝ) + 1 := by
  rw [sortedConvexLapEigenvalue_top_eq_of_le_one hα]
  have := Fintype.card_pos (α := V)
  simp [show ¬ (Fintype.card V - 1 + 1 < Fintype.card V) by omega]

end CompleteGraph

/-! ### 3. Bipartite Graphs and Cospectrality of $L_\alpha(G)$ and $A_\alpha(G)$ -/

private lemma finRotate_val_eq_mod {k : ℕ} (hk : k ≠ 0) (t : Fin k) :
    (finRotate k t).1 = (t.1 + 1) % k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [coe_finRotate]; split_ifs with h
  · simp [h]
  · have : t.1 ≠ m := fun heq ↦ h (Fin.ext heq)
    exact (Nat.mod_eq_of_lt (by have := t.isLt; omega)).symm

private lemma exists_cyclic_adj_of_closed_walk {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.length ≠ 0) :
    ∃ w : Fin p.length → V, ∀ t : Fin p.length, G.Adj (w t) (w (finRotate p.length t)) := by
  refine ⟨fun t ↦ p.getVert t.1, fun t ↦ ?_⟩
  by_cases hlast : t.1 + 1 < p.length
  · dsimp only; rw [finRotate_val_eq_mod hp, Nat.mod_eq_of_lt hlast]
    exact p.adj_getVert_succ t.isLt
  · have ht : t.1 + 1 = p.length := by have := t.isLt; omega
    dsimp only; rw [finRotate_val_eq_mod hp, ht, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
    have hsucc := p.adj_getVert_succ t.isLt
    rwa [ht, SimpleGraph.Walk.getVert_length] at hsucc

private lemma exists_closed_walk_of_stuttering {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≠ 0) (w : Fin k → V)
    (hvalid : ∀ t : Fin k, w t = w (finRotate k t) ∨ G.Adj (w t) (w (finRotate k t))) :
    ∃ (u : V) (p : G.Walk u u),
      p.length = (Finset.univ.filter fun t : Fin k ↦ G.Adj (w t) (w (finRotate k t))).card := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hbuild : ∀ (j : ℕ) (hj : j ≤ k),
      ∃ p : G.Walk (w ⟨0, hkpos⟩) (w ⟨j % k, Nat.mod_lt j hkpos⟩),
        p.length = ((Finset.range j).filter fun m ↦
          ∃ h : m < k, G.Adj (w ⟨m, h⟩) (w (finRotate k ⟨m, h⟩))).card := by
    intro j; induction j with
    | zero => intro _; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ j ih =>
      intro hj; obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hj)
      let tj : Fin k := ⟨j, hj⟩
      have hrot : finRotate k tj = ⟨(j + 1) % k, Nat.mod_lt _ hkpos⟩ :=
        Fin.ext (finRotate_val_eq_mod hk tj)
      rcases hvalid tj with heq | hadj
      · have hna : ¬ ∃ h : j < k, G.Adj (w ⟨j, h⟩) (w (finRotate k ⟨j, h⟩)) :=
          fun ⟨_, ha⟩ ↦ G.loopless.irrefl _ (heq ▸ ha)
        refine ⟨p.copy rfl (by rw [← hrot]; simpa only [tj, Nat.mod_eq_of_lt hj] using heq), ?_⟩
        rw [SimpleGraph.Walk.length_copy, hp, Finset.range_add_one, Finset.filter_insert,
          ite_eq_right_iff.mpr fun h ↦ absurd h hna]
      · refine ⟨p.concat (by rw [← hrot]; simpa only [tj, Nat.mod_eq_of_lt hj] using hadj), ?_⟩
        rw [SimpleGraph.Walk.length_concat, hp, Finset.range_add_one, Finset.filter_insert,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj, hadj⟩ h, Finset.card_insert_of_notMem (by simp)]
  obtain ⟨p, hp⟩ := hbuild k le_rfl
  refine ⟨w ⟨0, hkpos⟩, p.copy rfl (by congr 1; exact Fin.ext (Nat.mod_self k)), ?_⟩
  rw [SimpleGraph.Walk.length_copy, hp]
  exact Finset.card_bij (fun m hm ↦ ⟨m, Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩)
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.2⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun t ht ↦ ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t.isLt, t.isLt,
      (Finset.mem_filter.mp ht).2⟩, rfl⟩)

section BipartiteCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For bipartite `G`, $L_\alpha(G)$ and $A_\alpha(G)$ are diagonally similar via a $\pm 1$
signature matrix and have the same characteristic polynomial over every commutative ring `R`. -/
theorem IsBipartite.convexLapCharpoly_eq_convexAdjCharpoly {R : Type*} [CommRing R]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (α : R) :
    G.convexLapCharpoly α = G.convexAdjCharpoly α := by
  obtain ⟨c⟩ := hbip
  let s : V → R := fun v ↦ if c v = 0 then 1 else -1
  let S : Matrix V V R := Matrix.diagonal s
  have hs_sq : ∀ v : V, s v * s v = 1 := fun v ↦ by dsimp only [s]; split_ifs <;> ring
  have hS_sq : S * S = 1 := by
    ext u v; rw [Matrix.diagonal_mul_diagonal]
    by_cases h : u = v
    · subst h; simp [hs_sq u]
    · simp [h]
  have hs_adj : ∀ {u v : V}, G.Adj u v → s u * s v = -1 := fun {u v} hadj ↦ by
    have hne : c u ≠ c v := c.valid hadj
    have := (c u).isLt; have := (c v).isLt; dsimp only [s]
    split_ifs with hu hv hv
    · exact absurd (hu.trans hv.symm) hne
    · ring
    · ring
    · have hu1 : (c u).1 ≠ 0 := fun h ↦ hu (Fin.ext h)
      have hv1 : (c v).1 ≠ 0 := fun h ↦ hv (Fin.ext h)
      exact absurd (Fin.ext (by omega)) hne
  have hconj : S * G.convexLapMatrix α * S = G.convexAdjMatrix α := by
    ext u v; simp only [S, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases huv : u = v
    · subst huv
      rw [convexLapMatrix_apply_self, convexAdjMatrix_apply_self, mul_right_comm, hs_sq u, one_mul]
    · rw [convexLapMatrix_apply_ne G α huv, convexAdjMatrix_apply_ne G α huv]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte]; rw [mul_right_comm, hs_adj hadj]; ring
      · simp [hadj]
  rw [convexAdjCharpoly_def, ← hconj, Matrix.charpoly_mul_comm, ← mul_assoc, hS_sq, Matrix.one_mul,
    convexLapCharpoly_def]

/-- For bipartite `G`, $L_\alpha(G)$ and $A_\alpha(G)$ have the same real spectrum for all `α`. -/
theorem IsBipartite.convexLapSpectrum_eq_convexAdjSpectrum {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (α : ℝ) :
    G.convexLapSpectrum α = G.convexAdjSpectrum α := by
  rw [convexLapSpectrum_def, convexAdjSpectrum_def, hbip.convexLapCharpoly_eq_convexAdjCharpoly α]

private lemma trace_pow_eq_of_spectrum_eq {A B : Matrix V V ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hroots : A.charpoly.roots = B.charpoly.roots) (k : ℕ) :
    (A ^ k).trace = (B ^ k).trace := by
  rw [hA.trace_pow_eq_sum_eigenvalues_pow k, hB.trace_pow_eq_sum_eigenvalues_pow k]
  have heig : Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hB.eigenvalues Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues
    rw [hroots] at h1
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      h1.symm.trans hB.roots_charpoly_eq_eigenvalues
  simpa only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum,
    RCLike.ofReal_real_eq_id, id_eq] using congrArg (fun m : Multiset ℝ ↦ (m.map (· ^ k)).sum) heig

private lemma eq_or_adj_prod_term_eq {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ}
    {k : ℕ} (hk_odd : Odd k)
    (hmin : ∀ m < k, Odd m → ∀ u : V, ∀ p : G.Walk u u, p.length ≠ m) (w : Fin k → V) :
    (∏ t : Fin k, G.convexAdjMatrix α (w t) (w (finRotate k t))) -
        (∏ t : Fin k, G.convexLapMatrix α (w t) (w (finRotate k t))) =
      if ∀ t : Fin k, G.Adj (w t) (w (finRotate k t)) then 2 * (1 - α) ^ k else 0 := by
  have hk_ne : k ≠ 0 := by obtain ⟨r, rfl⟩ := hk_odd; omega
  by_cases hall : ∀ t : Fin k, G.Adj (w t) (w (finRotate k t))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h,
      Finset.prod_congr rfl fun t _ ↦ convexAdjMatrix_apply_of_adj α (hall t),
      Finset.prod_congr rfl fun t _ ↦ show G.convexLapMatrix α (w t) (w (finRotate k t)) =
        -(1 - α) by rw [convexLapMatrix_apply_of_adj α (hall t)]; ring,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hk_odd.neg_pow]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    by_cases hvalid : ∀ t : Fin k, w t = w (finRotate k t) ∨ G.Adj (w t) (w (finRotate k t))
    · let S := Finset.univ.filter fun t : Fin k ↦ G.Adj (w t) (w (finRotate k t))
      have hS_lt : S.card < k := by
        obtain ⟨t₀, ht₀⟩ := not_forall.mp hall
        have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦ by
          have hmem : t₀ ∈ S := h ▸ Finset.mem_univ t₀
          exact ht₀ (Finset.mem_filter.mp hmem).2
        simpa [Fintype.card_fin] using Finset.card_lt_card hss
      have hS_even : Even S.card := by
        by_contra hnot
        obtain ⟨u, p, hp⟩ := exists_closed_walk_of_stuttering hk_ne w hvalid
        exact hmin S.card hS_lt (Nat.not_even_iff_odd.mp hnot) u p hp
      have hfactor : ∀ t : Fin k, G.convexLapMatrix α (w t) (w (finRotate k t)) =
          (if G.Adj (w t) (w (finRotate k t)) then (-1 : ℝ) else 1) *
            G.convexAdjMatrix α (w t) (w (finRotate k t)) := fun t ↦ by
        rcases hvalid t with heq | hadj
        · simp [heq]
        · simp only [hadj, ↓reduceIte]
          rw [convexLapMatrix_apply_of_adj α hadj, convexAdjMatrix_apply_of_adj α hadj]; ring
      have hprod : ∏ t : Fin k, G.convexLapMatrix α (w t) (w (finRotate k t)) =
          ((-1 : ℝ) ^ S.card) * ∏ t : Fin k, G.convexAdjMatrix α (w t) (w (finRotate k t)) := by
        rw [Finset.prod_congr rfl fun t _ ↦ hfactor t, Finset.prod_mul_distrib]
        congr 1; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [hprod, hS_even.neg_one_pow, one_mul, sub_self]
    · obtain ⟨t₀, ht₀⟩ := not_forall.mp hvalid; push Not at ht₀
      rw [Finset.prod_eq_zero (Finset.mem_univ t₀)
          (convexAdjMatrix_apply_of_ne_not_adj (G := G) α ht₀.1 ht₀.2),
        Finset.prod_eq_zero (Finset.mem_univ t₀)
          (convexLapMatrix_apply_of_ne_not_adj (G := G) α ht₀.1 ht₀.2), sub_self]

/-- **Spectral bipartiteness characterization** (sharp form for any `α ≠ 1`): a finite simple graph
`G` is bipartite if and only if $L_\alpha(G)$ and $A_\alpha(G)$ have the same real spectrum. -/
theorem isBipartite_iff_convexLapSpectrum_eq_convexAdjSpectrum_of_ne_one (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα : α ≠ 1) :
    G.IsBipartite ↔ G.convexLapSpectrum α = G.convexAdjSpectrum α := by
  refine ⟨fun hbip ↦ hbip.convexLapSpectrum_eq_convexAdjSpectrum α, fun hspec ↦ ?_⟩
  by_contra hnb
  have hex_odd : ∃ k : ℕ, Odd k ∧ ∃ u : V, ∃ p : G.Walk u u, p.length = k := by
    rw [isBipartite_iff_forall_walk_even_length] at hnb
    push Not at hnb; obtain ⟨u, p, hp⟩ := hnb
    exact ⟨p.length, hp, u, p, rfl⟩
  classical
  let k₀ := Nat.find hex_odd
  have hk₀_spec := Nat.find_spec hex_odd
  have hk₀_min : ∀ m < k₀, Odd m → ∀ u : V, ∀ p : G.Walk u u, p.length ≠ m :=
    fun m hm hm_odd u p hp ↦ Nat.find_min hex_odd hm ⟨hm_odd, u, p, hp⟩
  have hk₀_ne : k₀ ≠ 0 := by obtain ⟨r, hr⟩ := hk₀_spec.1; omega
  have hdiff : ((G.convexAdjMatrix α) ^ k₀).trace - ((G.convexLapMatrix α) ^ k₀).trace = 0 :=
    sub_eq_zero.mpr (trace_pow_eq_of_spectrum_eq (G.isHermitian_convexAdjMatrix α)
      (G.isHermitian_convexLapMatrix α) hspec.symm k₀)
  rw [Matrix.trace_pow_eq_sum_prod _ hk₀_ne, Matrix.trace_pow_eq_sum_prod _ hk₀_ne,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun w _ ↦
      eq_or_adj_prod_term_eq (G := G) (α := α) hk₀_spec.1 hk₀_min w,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hdiff
  obtain ⟨u₀, p₀, hp₀⟩ := hk₀_spec.2
  obtain ⟨w₀, hw₀⟩ := exists_cyclic_adj_of_closed_walk p₀ (hp₀.symm ▸ hk₀_ne)
  have hcard_pos : 0 < (Finset.univ.filter fun w : Fin k₀ → V ↦
      ∀ t : Fin k₀, G.Adj (w t) (w (finRotate k₀ t))).card :=
    Finset.card_pos.mpr ⟨w₀ ∘ finCongr hp₀.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun t ↦ by
        have hrot : finCongr hp₀.symm (finRotate k₀ t) =
            finRotate p₀.length (finCongr hp₀.symm t) := Fin.ext (by
          rw [finCongr_apply, Fin.val_cast, finRotate_val_eq_mod hk₀_ne,
            finRotate_val_eq_mod (hp₀.symm ▸ hk₀_ne), finCongr_apply, Fin.val_cast, hp₀])
        simpa only [Function.comp_apply, hrot] using hw₀ (finCongr hp₀.symm t)⟩⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hcard_pos.ne')
    (mul_ne_zero two_ne_zero (pow_ne_zero k₀ (sub_ne_zero.mpr hα.symm))) hdiff

/-- Fixed-`α` bipartiteness characterization for `α < 1`. -/
theorem isBipartite_iff_convexLapSpectrum_eq_convexAdjSpectrum (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα₁ : α < 1) :
    G.IsBipartite ↔ G.convexLapSpectrum α = G.convexAdjSpectrum α :=
  G.isBipartite_iff_convexLapSpectrum_eq_convexAdjSpectrum_of_ne_one (ne_of_lt hα₁)

/-- Interval bipartiteness characterization: `G` is bipartite iff $L_\alpha(G)$ and $A_\alpha(G)$
are cospectral for all $\alpha \in [0, 1]$. -/
theorem isBipartite_iff_forall_Icc_convexLapSpectrum_eq (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsBipartite ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, G.convexLapSpectrum α = G.convexAdjSpectrum α :=
  ⟨fun hbip α _ ↦ hbip.convexLapSpectrum_eq_convexAdjSpectrum α, fun hall ↦
    (G.isBipartite_iff_convexLapSpectrum_eq_convexAdjSpectrum_of_ne_one zero_ne_one).mpr
      (hall 0 ⟨le_rfl, zero_le_one⟩)⟩

end BipartiteCharacterization

/-! ### 4. Complete Bipartite Graphs $K_{U, W}$ -/

section CompleteBipartiteGraph

/-- Larger quadratic root $\frac{1}{2}[\alpha(p+q) + \sqrt{\alpha^2(p+q)^2 + 4pq(1-2\alpha)}]$
in the $L_\alpha$-spectrum of $K_{p, q}$. -/
noncomputable def completeBipartiteLapRootPlus (p q : ℕ) (α : ℝ) : ℝ :=
  (α * ((p : ℝ) + (q : ℝ)) +
    Real.sqrt (α ^ 2 * ((p : ℝ) + (q : ℝ)) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * (1 - 2 * α))) / 2

/-- Definitional expansion of `SimpleGraph.completeBipartiteLapRootPlus`. -/
theorem completeBipartiteLapRootPlus_def (p q : ℕ) (α : ℝ) :
    completeBipartiteLapRootPlus p q α =
      (α * ((p : ℝ) + (q : ℝ)) +
        Real.sqrt (α ^ 2 * ((p : ℝ) + (q : ℝ)) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * (1 - 2 * α))) / 2 :=
  rfl

/-- Evaluation formula for `SimpleGraph.completeBipartiteLapRootPlus`. -/
@[simp, grind =]
theorem completeBipartiteLapRootPlus_apply (p q : ℕ) (α : ℝ) :
    completeBipartiteLapRootPlus p q α =
      (α * ((p : ℝ) + (q : ℝ)) +
        Real.sqrt (α ^ 2 * ((p : ℝ) + (q : ℝ)) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * (1 - 2 * α))) / 2 :=
  rfl

/-- Smaller quadratic root $\frac{1}{2}[\alpha(p+q) - \sqrt{\alpha^2(p+q)^2 + 4pq(1-2\alpha)}]$
in the $L_\alpha$-spectrum of $K_{p, q}$. -/
noncomputable def completeBipartiteLapRootMinus (p q : ℕ) (α : ℝ) : ℝ :=
  (α * ((p : ℝ) + (q : ℝ)) -
    Real.sqrt (α ^ 2 * ((p : ℝ) + (q : ℝ)) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * (1 - 2 * α))) / 2

/-- Definitional expansion of `SimpleGraph.completeBipartiteLapRootMinus`. -/
theorem completeBipartiteLapRootMinus_def (p q : ℕ) (α : ℝ) :
    completeBipartiteLapRootMinus p q α =
      (α * ((p : ℝ) + (q : ℝ)) -
        Real.sqrt (α ^ 2 * ((p : ℝ) + (q : ℝ)) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * (1 - 2 * α))) / 2 :=
  rfl

/-- Evaluation formula for `SimpleGraph.completeBipartiteLapRootMinus`. -/
@[simp, grind =]
theorem completeBipartiteLapRootMinus_apply (p q : ℕ) (α : ℝ) :
    completeBipartiteLapRootMinus p q α =
      (α * ((p : ℝ) + (q : ℝ)) -
        Real.sqrt (α ^ 2 * ((p : ℝ) + (q : ℝ)) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * (1 - 2 * α))) / 2 :=
  rfl

private lemma disc_completeBipartite_nonneg (p q : ℕ) (α : ℝ) :
    0 ≤ α ^ 2 * ((p : ℝ) + (q : ℝ)) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * (1 - 2 * α) := by
  have hid : α ^ 2 * ((p : ℝ) + (q : ℝ)) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * (1 - 2 * α) =
      α ^ 2 * ((p : ℝ) - (q : ℝ)) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * (α - 1) ^ 2 := by ring
  rw [hid]; positivity

private lemma degree_completeBipartiteGraph_inl {U W : Type*} [Fintype U] [Fintype W]
    [DecidableRel (completeBipartiteGraph U W).Adj] (u : U) :
    (completeBipartiteGraph U W).degree (Sum.inl u) = Fintype.card W := by
  rw [← card_neighborFinset_eq_degree,
    show (completeBipartiteGraph U W).neighborFinset (Sum.inl u) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ by ext x; cases x <;> simp [mem_neighborFinset],
    Finset.card_map, Finset.card_univ]

private lemma degree_completeBipartiteGraph_inr {U W : Type*} [Fintype U] [Fintype W]
    [DecidableRel (completeBipartiteGraph U W).Adj] (w : W) :
    (completeBipartiteGraph U W).degree (Sum.inr w) = Fintype.card U := by
  rw [← card_neighborFinset_eq_degree,
    show (completeBipartiteGraph U W).neighborFinset (Sum.inr w) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ by ext x; cases x <;> simp [mem_neighborFinset],
    Finset.card_map, Finset.card_univ]

private lemma det_smul_one_sub_smul_ones {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (a c : ℝ) :
    (a • (1 : Matrix W W ℝ) - c • Matrix.of fun (_ _ : W) ↦ (1 : ℝ)).det =
      (a - (Fintype.card W : ℝ) * c) * a ^ (Fintype.card W - 1) := by
  let q := Fintype.card W; have hq : 1 ≤ q := Fintype.card_pos; let e := Fintype.equivFin W
  have hre : (a • (1 : Matrix W W ℝ) - c • Matrix.of fun (_ _ : W) ↦ (1 : ℝ)).reindex e e =
      Matrix.scalar (Fin q) (a - c) - c • Matrix.onesSubOne (Fin q) ℝ := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
  have hev := Matrix.eval_charpoly (c • Matrix.onesSubOne (Fin q) ℝ) (a - c)
  rw [Matrix.charpoly_smul_onesSubOne hq c] at hev
  rw [← Matrix.det_reindex_self e, hre, ← hev]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [show ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 by rw [Nat.cast_sub hq, Nat.cast_one]]; ring

private lemma convexLapCharpoly_completeBipartiteGraph_real {U W : Type*} [Fintype U]
    [DecidableEq U] [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj] (α : ℝ) :
    (completeBipartiteGraph U W).convexLapCharpoly α =
      (Polynomial.X ^ 2 - Polynomial.C (α * ((Fintype.card U : ℝ) + (Fintype.card W : ℝ))) *
          Polynomial.X +
        Polynomial.C ((2 * α - 1) * (Fintype.card U : ℝ) * (Fintype.card W : ℝ))) *
        (Polynomial.X - Polynomial.C (α * (Fintype.card W : ℝ))) ^ (Fintype.card U - 1) *
        (Polynomial.X - Polynomial.C (α * (Fintype.card U : ℝ))) ^ (Fintype.card W - 1) := by
  let p := Fintype.card U; let q := Fintype.card W; have hp : 1 ≤ p := Fintype.card_pos
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_univ.sdiff (Set.finite_singleton (α * (q : ℝ)))).mono ?_)
  intro t ht; have htne : t - α * (q : ℝ) ≠ 0 := sub_ne_zero.mpr (by simpa using ht.2)
  change ((completeBipartiteGraph U W).convexLapCharpoly α).eval t = _
  rw [convexLapCharpoly_def, Matrix.eval_charpoly]
  let A : Matrix U U ℝ := (t - α * (q : ℝ)) • (1 : Matrix U U ℝ)
  let B : Matrix U W ℝ := Matrix.of fun _ _ ↦ 1 - α
  let C : Matrix W U ℝ := Matrix.of fun _ _ ↦ 1 - α
  let D : Matrix W W ℝ := (t - α * (p : ℝ)) • (1 : Matrix W W ℝ)
  have hblk : Matrix.scalar (U ⊕ W) t - (completeBipartiteGraph U W).convexLapMatrix α =
      Matrix.fromBlocks A B C D := by
    ext x y; rcases x with u | w <;> rcases y with u' | w'
    · by_cases h : u = u' <;> simp [A, h, degree_completeBipartiteGraph_inl, q]
    · simp [B]
    · simp [C]
    · by_cases h : w = w' <;> simp [D, h, degree_completeBipartiteGraph_inr, p]
  let invA : Invertible A :=
    { invOf := (t - α * (q : ℝ))⁻¹ • (1 : Matrix U U ℝ)
      invOf_mul_self := by
        simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ htne, one_smul]
      mul_invOf_self := by
        simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          inv_mul_cancel₀ htne, one_smul] }
  have hschur : D - C * invA.invOf * B =
      (t - α * (p : ℝ)) • (1 : Matrix W W ℝ) -
        ((p : ℝ) * (1 - α) ^ 2 / (t - α * (q : ℝ))) • Matrix.of fun (_ _ : W) ↦ (1 : ℝ) := by
    ext w w'; rw [show invA.invOf = (t - α * (q : ℝ))⁻¹ • (1 : Matrix U U ℝ) from rfl,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    simp only [D, C, B, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
      smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hblk, @Matrix.det_fromBlocks₁₁ _ _ _ _ _ _ _ _ A B C D invA,
    show ⅟A = invA.invOf from rfl, hschur, det_smul_one_sub_smul_ones,
    show A.det = (t - α * (q : ℝ)) ^ (p - 1) * (t - α * (q : ℝ)) by
      rw [show A.det = (t - α * (q : ℝ)) ^ p by simp [A, p], ← pow_succ, Nat.sub_add_cancel hp]]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, p, q]
  have hcancel : (t - α * (Fintype.card W : ℝ)) *
      (t - α * (Fintype.card U : ℝ) -
        (Fintype.card W : ℝ) * ((Fintype.card U : ℝ) * (1 - α) ^ 2 /
          (t - α * (Fintype.card W : ℝ)))) =
      t ^ 2 - α * ((Fintype.card U : ℝ) + (Fintype.card W : ℝ)) * t +
        (2 * α - 1) * (Fintype.card U : ℝ) * (Fintype.card W : ℝ) := by
    rw [mul_sub, ← mul_assoc, mul_comm (t - α * (Fintype.card W : ℝ)) (Fintype.card W : ℝ),
      mul_assoc, mul_div_cancel₀ _ htne]; ring
  rw [← hcancel]; ring

/-- Characteristic polynomial of $L_\alpha(K_{U, W})$ over any commutative ring `R`. -/
theorem convexLapCharpoly_completeBipartiteGraph {U W R : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W] [CommRing R]
    [DecidableRel (completeBipartiteGraph U W).Adj] (α : R) :
    (completeBipartiteGraph U W).convexLapCharpoly α =
      (Polynomial.X ^ 2 - Polynomial.C (α * ((Fintype.card U : R) + (Fintype.card W : R))) *
          Polynomial.X +
        Polynomial.C ((2 * α - 1) * (Fintype.card U : R) * (Fintype.card W : R))) *
        (Polynomial.X - Polynomial.C (α * (Fintype.card W : R))) ^ (Fintype.card U - 1) *
        (Polynomial.X - Polynomial.C (α * (Fintype.card U : R))) ^ (Fintype.card W - 1) := by
  let Q0 : (ℤ[X])[X] :=
    (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X * ((Fintype.card U : ℤ[X]) +
        (Fintype.card W : ℤ[X]))) * Polynomial.X +
      Polynomial.C ((2 * Polynomial.X - 1) * (Fintype.card U : ℤ[X]) *
        (Fintype.card W : ℤ[X]))) *
      (Polynomial.X - Polynomial.C (Polynomial.X * (Fintype.card W : ℤ[X]))) ^
        (Fintype.card U - 1) *
      (Polynomial.X - Polynomial.C (Polynomial.X * (Fintype.card U : ℤ[X]))) ^
        (Fintype.card W - 1)
  rw [lift_convexLapCharpoly_of_real (completeBipartiteGraph U W) Q0 α fun a ↦ by
    rw [convexLapCharpoly_completeBipartiteGraph_real a]
    simp only [Q0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_sub, map_mul, map_ofNat,
      map_natCast, map_one, Polynomial.aeval_X]]
  simp only [Q0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_sub, map_mul, map_ofNat,
    map_natCast, map_one, Polynomial.aeval_X]

/-- Unordered real $L_\alpha$-spectrum multiset of $K_{U, W}$. -/
theorem convexLapSpectrum_completeBipartiteGraph {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj] (α : ℝ) :
    (completeBipartiteGraph U W).convexLapSpectrum α =
      {completeBipartiteLapRootPlus (Fintype.card U) (Fintype.card W) α,
        completeBipartiteLapRootMinus (Fintype.card U) (Fintype.card W) α} +
        Multiset.replicate (Fintype.card W - 1) (α * (Fintype.card U : ℝ)) +
        Multiset.replicate (Fintype.card U - 1) (α * (Fintype.card W : ℝ)) := by
  let p := Fintype.card U; let q := Fintype.card W
  let rP := completeBipartiteLapRootPlus p q α; let rM := completeBipartiteLapRootMinus p q α
  have hquad : Polynomial.X ^ 2 - Polynomial.C (α * ((p : ℝ) + (q : ℝ))) * Polynomial.X +
        Polynomial.C ((2 * α - 1) * (p : ℝ) * (q : ℝ)) =
      (Polynomial.X - Polynomial.C rP) * (Polynomial.X - Polynomial.C rM) := by
    have hsum : rP + rM = α * ((p : ℝ) + (q : ℝ)) := by
      dsimp only [rP, rM, completeBipartiteLapRootPlus, completeBipartiteLapRootMinus]; ring
    have hprod : rP * rM = (2 * α - 1) * (p : ℝ) * (q : ℝ) := by
      dsimp only [rP, rM, completeBipartiteLapRootPlus, completeBipartiteLapRootMinus]
      have := Real.sq_sqrt (disc_completeBipartite_nonneg p q α); nlinarith
    rw [← hsum, ← hprod, map_add, map_mul]; ring
  rw [convexLapSpectrum_def, convexLapCharpoly_completeBipartiteGraph α, hquad]
  have hne1 := Polynomial.X_sub_C_ne_zero rP; have hne2 := Polynomial.X_sub_C_ne_zero rM
  have hne3 : (Polynomial.X - Polynomial.C (α * (q : ℝ))) ^ (p - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hne4 : (Polynomial.X - Polynomial.C (α * (p : ℝ))) ^ (q - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
    Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton]
  simp only [Multiset.insert_eq_cons]; rw [add_right_comm]; congr 1

private lemma completeBipartiteLapRoot_order {p q : ℕ} (hqp : q ≤ p) {α : ℝ} (hα : 0 ≤ α) :
    completeBipartiteLapRootMinus p q α ≤ α * (q : ℝ) ∧
      α * (q : ℝ) ≤ α * (p : ℝ) ∧
      α * (p : ℝ) ≤ completeBipartiteLapRootPlus p q α := by
  have hqpR : (q : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hqp
  let Δ := α ^ 2 * ((p : ℝ) + (q : ℝ)) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * (1 - 2 * α)
  have hΔ_ge : (α * ((p : ℝ) - (q : ℝ))) ^ 2 ≤ Δ := by
    have h1 : Δ - (α * ((p : ℝ) - (q : ℝ))) ^ 2 = 4 * (p : ℝ) * (q : ℝ) * (α - 1) ^ 2 := by
      dsimp only [Δ]; ring
    have h2 : 0 ≤ 4 * (p : ℝ) * (q : ℝ) * (α - 1) ^ 2 := by positivity
    linarith
  have hsqrt : α * ((p : ℝ) - (q : ℝ)) ≤ Real.sqrt Δ := by
    rw [← Real.sqrt_sq (mul_nonneg hα (sub_nonneg.mpr hqpR))]; exact Real.sqrt_le_sqrt hΔ_ge
  refine ⟨?_, mul_le_mul_of_nonneg_left hqpR hα, ?_⟩
  · dsimp only [completeBipartiteLapRootMinus]; linarith
  · dsimp only [completeBipartiteLapRootPlus]; linarith

private lemma map_piecewise_four_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (a b c d : ℝ) :
    Multiset.map
      (fun k : Fin (p + q) ↦
        if k.1 = 0 then a else if k.1 < q then b else if k.1 < p + q - 1 then c else d)
      Finset.univ.val =
      {a, d} + Multiset.replicate (q - 1) b + Multiset.replicate (p - 1) c := by
  let g : ℕ → ℝ := fun m ↦ if m = 0 then a else if m < q then b else if m < p + q - 1 then c else d
  have hval_add : ∀ {s t : Finset ℕ}, Disjoint s t → (s ∪ t).val = s.val + t.val := fun h ↦ by
    rw [← Finset.disjUnion_eq_union _ _ h, Finset.disjUnion_val]
  have hrange : Multiset.map (g ∘ Fin.val) (Finset.univ : Finset (Fin (p + q))).val =
      Multiset.map g (Finset.Ico 0 (p + q)).val := by
    rw [← Multiset.map_map]; congr 1
    exact congrArg Finset.val (show (Finset.univ : Finset (Fin (p + q))).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico 0 (p + q) by
      ext m; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Finset.mem_Ico, Nat.zero_le, true_and]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hm ↦ ⟨⟨m, hm⟩, rfl⟩⟩)
  have h0q := Finset.Ico_union_Ico_eq_Ico zero_le_one hq
  have h0pq1 : Finset.Ico 0 q ∪ Finset.Ico q (p + q - 1) = Finset.Ico 0 (p + q - 1) :=
    Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)
  have h0pq : Finset.Ico 0 (p + q - 1) ∪ Finset.Ico (p + q - 1) (p + q) = Finset.Ico 0 (p + q) :=
    Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)
  change Multiset.map (g ∘ Fin.val) Finset.univ.val = _
  rw [hrange, ← h0pq, hval_add (Finset.Ico_disjoint_Ico_consecutive 0 (p + q - 1) (p + q)),
    Multiset.map_add, ← h0pq1, hval_add (Finset.Ico_disjoint_Ico_consecutive 0 q (p + q - 1)),
    Multiset.map_add, ← h0q, hval_add (Finset.Ico_disjoint_Ico_consecutive 0 1 q),
    Multiset.map_add, show Finset.Ico 0 1 = {0} by ext m; simp,
    show Finset.Ico (p + q - 1) (p + q) = {p + q - 1} by ext m; simp; omega,
    Multiset.map_congr rfl (s := (Finset.Ico 1 q).val) (g := fun _ ↦ b) fun m hm ↦ by
      have := Finset.mem_Ico.mp (Finset.mem_def.mpr hm); simp [g, show m ≠ 0 by omega, this.2],
    Multiset.map_congr rfl (s := (Finset.Ico q (p + q - 1)).val) (g := fun _ ↦ c) fun m hm ↦ by
      have := Finset.mem_Ico.mp (Finset.mem_def.mpr hm)
      simp [g, show m ≠ 0 by omega, show ¬ (m < q) by omega, this.2],
    Multiset.map_const', Multiset.map_const', Finset.card_val, Finset.card_val, Nat.card_Ico,
    Nat.card_Ico, show p + q - 1 - q = p - 1 by omega]
  simp only [Finset.singleton_val, Multiset.map_singleton, g, ↓reduceIte,
    show p + q - 1 ≠ 0 by omega, show ¬ (p + q - 1 < q) by omega, lt_irrefl,
    Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

private lemma sortedConvexLapEigenvalue_completeBipartiteGraph_eq {U W : Type*} [Fintype U]
    [DecidableEq U] [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj]
    (hqp : Fintype.card W ≤ Fintype.card U) {α : ℝ} (hα : 0 ≤ α) :
    (completeBipartiteGraph U W).sortedConvexLapEigenvalue α =
      fun k : Fin (Fintype.card (U ⊕ W)) ↦
        if k.1 = 0 then completeBipartiteLapRootPlus (Fintype.card U) (Fintype.card W) α
        else if k.1 < Fintype.card W then α * (Fintype.card U : ℝ)
        else if k.1 < Fintype.card U + Fintype.card W - 1 then α * (Fintype.card W : ℝ)
        else completeBipartiteLapRootMinus (Fintype.card U) (Fintype.card W) α := by
  let p := Fintype.card U; let q := Fintype.card W
  have hord := completeBipartiteLapRoot_order hqp hα
  let f : Fin (Fintype.card (U ⊕ W)) → ℝ := fun k ↦
    if k.1 = 0 then completeBipartiteLapRootPlus p q α
    else if k.1 < q then α * (p : ℝ)
    else if k.1 < p + q - 1 then α * (q : ℝ)
    else completeBipartiteLapRootMinus p q α
  have hf : Antitone f := fun i j hij ↦ by
    dsimp only [f]; have : i.1 ≤ j.1 := hij; split_ifs <;> first | exact le_rfl | linarith | omega
  have hspec : (completeBipartiteGraph U W).convexLapSpectrum α =
      Multiset.map f Finset.univ.val := by
    rw [convexLapSpectrum_completeBipartiteGraph α,
      ← map_piecewise_four_eq (Fintype.card_pos (α := U)) (Fintype.card_pos (α := W))]
    have hbi := Finset.map_univ_equiv (finCongr (Fintype.card_sum (α := U) (β := W)))
    rw [(congrArg Finset.val hbi).symm, Finset.map_val, Multiset.map_map]; rfl
  exact sortedConvexLapEigenvalue_eq_of_antitone hf hspec

/-- Branch (1) for $L_\alpha(K_{U, W})$ ($1 \le |W| \le |U|$, $\alpha \ge 0$):
largest eigenvalue. -/
theorem sortedConvexLapEigenvalue_completeBipartiteGraph_zero {U W : Type*} [Fintype U]
    [DecidableEq U] [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj]
    (hqp : Fintype.card W ≤ Fintype.card U) {α : ℝ} (hα : 0 ≤ α) :
    (completeBipartiteGraph U W).sortedConvexLapEigenvalue α ⟨0, Fintype.card_pos⟩ =
      completeBipartiteLapRootPlus (Fintype.card U) (Fintype.card W) α := by
  rw [sortedConvexLapEigenvalue_completeBipartiteGraph_eq hqp hα]; simp

/-- Branch (2) for $L_\alpha(K_{U, W})$ ($1 \le |W| \le |U|$, $\alpha \ge 0$):
smallest eigenvalue. -/
theorem sortedConvexLapEigenvalue_completeBipartiteGraph_last {U W : Type*} [Fintype U]
    [DecidableEq U] [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj]
    (hqp : Fintype.card W ≤ Fintype.card U) {α : ℝ} (hα : 0 ≤ α) :
    (completeBipartiteGraph U W).sortedConvexLapEigenvalue α
        ⟨Fintype.card (U ⊕ W) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      completeBipartiteLapRootMinus (Fintype.card U) (Fintype.card W) α := by
  rw [sortedConvexLapEigenvalue_completeBipartiteGraph_eq hqp hα]
  have hp : 1 ≤ Fintype.card U := Fintype.card_pos
  have hq : 1 ≤ Fintype.card W := Fintype.card_pos
  have hsum : Fintype.card (U ⊕ W) = Fintype.card U + Fintype.card W := Fintype.card_sum
  simp only [hsum, show Fintype.card U + Fintype.card W - 1 ≠ 0 by omega,
    show ¬ (Fintype.card U + Fintype.card W - 1 < Fintype.card W) by omega,
    show ¬ (Fintype.card U + Fintype.card W - 1 < Fintype.card U + Fintype.card W - 1) by omega,
    ↓reduceIte]

/-- Branch (3) for $L_\alpha(K_{U, W})$ ($1 \le |W| \le |U|$, $\alpha \ge 0$): for `1 ≤ k.1 < |W|`,
$\lambda_k(L_\alpha(K_{U, W})) = \alpha |U|$. -/
theorem sortedConvexLapEigenvalue_completeBipartiteGraph_of_lt_card_right {U W : Type*} [Fintype U]
    [DecidableEq U] [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj]
    (hqp : Fintype.card W ≤ Fintype.card U) {α : ℝ} (hα : 0 ≤ α)
    {k : Fin (Fintype.card (U ⊕ W))} (hk₁ : 1 ≤ k.1) (hk₂ : k.1 < Fintype.card W) :
    (completeBipartiteGraph U W).sortedConvexLapEigenvalue α k = α * (Fintype.card U : ℝ) := by
  rw [sortedConvexLapEigenvalue_completeBipartiteGraph_eq hqp hα]
  simp only [show k.1 ≠ 0 by omega, ↓reduceIte, hk₂]

/-- Branch (4) for $L_\alpha(K_{U, W})$ ($1 \le |W| \le |U|$, $\alpha \ge 0$): for
`|W| ≤ k.1 < |U| + |W| - 1`, $\lambda_k(L_\alpha(K_{U, W})) = \alpha |W|$. -/
theorem sortedConvexLapEigenvalue_completeBipartiteGraph_of_card_right_le {U W : Type*} [Fintype U]
    [DecidableEq U] [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj]
    (hqp : Fintype.card W ≤ Fintype.card U) {α : ℝ} (hα : 0 ≤ α)
    {k : Fin (Fintype.card (U ⊕ W))} (hk₁ : Fintype.card W ≤ k.1)
    (hk₂ : k.1 < Fintype.card U + Fintype.card W - 1) :
    (completeBipartiteGraph U W).sortedConvexLapEigenvalue α k = α * (Fintype.card W : ℝ) := by
  rw [sortedConvexLapEigenvalue_completeBipartiteGraph_eq hqp hα]
  have hq : 1 ≤ Fintype.card W := Fintype.card_pos
  simp only [show k.1 ≠ 0 by omega, show ¬ (k.1 < Fintype.card W) by omega, hk₂, ↓reduceIte]

end CompleteBipartiteGraph

/-! ### 5. Star Graphs (`starGraph` and `completeBipartiteGraph (Fin 1) (Fin (n - 1))`) -/

section StarGraphs

private def starGraphIsoCompleteBipartite {V : Type*} [DecidableEq V] (r : V) :
    starGraph r ≃g completeBipartiteGraph {v : V // v ≠ r} Unit where
  toFun v := if h : v = r then Sum.inr () else Sum.inl ⟨v, h⟩
  invFun := Sum.elim Subtype.val (fun _ ↦ r)
  left_inv v := by by_cases h : v = r <;> simp [h]
  right_inv x := by
    rcases x with ⟨v, hv⟩ | ⟨⟩
    · simp [hv]
    · simp
  map_rel_iff' {u v} := by
    by_cases hu : u = r <;> by_cases hv : v = r <;> simp [hu, hv, Ne.symm, starGraph_adj]

private lemma star_root_simplify {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    completeBipartiteLapRootPlus (n - 1) 1 α =
      (α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2 ∧
    completeBipartiteLapRootMinus (n - 1) 1 α =
      (α * (n : ℝ) - Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2 := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  constructor <;>
    · simp only [completeBipartiteLapRootPlus_apply, completeBipartiteLapRootMinus_apply, hcast,
        Nat.cast_one]; congr 1; congr 1
      · ring
      · congr 1; ring

private lemma convexLapSpectrum_of_iso_star {V U W : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : G ≃g completeBipartiteGraph U W) {n : ℕ} (hn : 2 ≤ n)
    (hU : Fintype.card U = n - 1) (hW : Fintype.card W = 1) (α : ℝ) :
    G.convexLapSpectrum α =
      {(α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2,
        (α * (n : ℝ) - Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2} +
        Multiset.replicate (n - 2) α := by
  classical
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  rw [e.convexLapSpectrum_eq α, convexLapSpectrum_completeBipartiteGraph α, hU, hW,
    (star_root_simplify hn α).1, (star_root_simplify hn α).2]
  simp [show n - 1 - 1 = n - 2 by omega]

private lemma sortedConvexLapEigenvalue_of_iso_star {V U W : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : G ≃g completeBipartiteGraph U W) {n : ℕ} (hn : 2 ≤ n)
    (hU : Fintype.card U = n - 1) (hW : Fintype.card W = 1) {α : ℝ} (hα : 0 ≤ α) :
    (G.sortedConvexLapEigenvalue α ⟨0, by
      have := Fintype.card_congr e.toEquiv; rw [Fintype.card_sum, hU, hW] at this; omega⟩ =
      (α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2) ∧
    (G.sortedConvexLapEigenvalue α ⟨Fintype.card V - 1, by
      have := Fintype.card_congr e.toEquiv; rw [Fintype.card_sum, hU, hW] at this; omega⟩ =
      (α * (n : ℝ) - Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2) ∧
    (∀ k : Fin (Fintype.card V),
      1 ≤ k.1 → k.1 < n - 1 → G.sortedConvexLapEigenvalue α k = α) := by
  classical
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hqp : Fintype.card W ≤ Fintype.card U := by omega
  have hcard : Fintype.card V = n := by
    have := Fintype.card_congr e.toEquiv; rw [Fintype.card_sum, hU, hW] at this; omega
  refine ⟨?_, ?_, fun k hk₁ hk₂ ↦ ?_⟩
  · rw [congrFun (e.sortedConvexLapEigenvalue_eq α) _]
    simpa only [Function.comp_apply, finCongr_apply, Fin.cast_mk, hU, hW,
      (star_root_simplify hn α).1] using
        sortedConvexLapEigenvalue_completeBipartiteGraph_zero hqp hα
  · rw [congrFun (e.sortedConvexLapEigenvalue_eq α) _, Function.comp_apply,
      show finCongr (Fintype.card_congr e.toEquiv) ⟨Fintype.card V - 1, by omega⟩ =
        ⟨Fintype.card (U ⊕ W) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from
        Fin.ext (by simp [Fintype.card_sum, hU, hW, hcard]),
      sortedConvexLapEigenvalue_completeBipartiteGraph_last hqp hα, hU, hW,
      (star_root_simplify hn α).2]
  · rw [congrFun (e.sortedConvexLapEigenvalue_eq α) k, Function.comp_apply,
      sortedConvexLapEigenvalue_completeBipartiteGraph_of_card_right_le hqp hα
        (by simp [hW, hk₁]) (by simp [hU, hW]; omega), hW]
    simp

/-- Real $L_\alpha$-spectrum multiset of `SimpleGraph.starGraph r` for `2 ≤ Fintype.card V`. -/
theorem convexLapSpectrum_starGraph {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (r : V) (α : ℝ) :
    (starGraph r).convexLapSpectrum α =
      {(α * (Fintype.card V : ℝ) +
          Real.sqrt (α ^ 2 * (Fintype.card V : ℝ) ^ 2 +
            4 * ((Fintype.card V : ℝ) - 1) * (1 - 2 * α))) / 2,
        (α * (Fintype.card V : ℝ) -
          Real.sqrt (α ^ 2 * (Fintype.card V : ℝ) ^ 2 +
            4 * ((Fintype.card V : ℝ) - 1) * (1 - 2 * α))) / 2} +
        Multiset.replicate (Fintype.card V - 2) α :=
  convexLapSpectrum_of_iso_star (starGraphIsoCompleteBipartite r) hV
    (Fintype.card_subtype_compl _) Fintype.card_unit α

/-- Largest sorted $L_\alpha$-eigenvalue of `SimpleGraph.starGraph r` for `2 ≤ |V|`, `0 ≤ α`. -/
theorem sortedConvexLapEigenvalue_starGraph_zero {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (r : V) {α : ℝ} (hα : 0 ≤ α) :
    (starGraph r).sortedConvexLapEigenvalue α ⟨0, by omega⟩ =
      (α * (Fintype.card V : ℝ) +
        Real.sqrt (α ^ 2 * (Fintype.card V : ℝ) ^ 2 +
          4 * ((Fintype.card V : ℝ) - 1) * (1 - 2 * α))) / 2 :=
  (sortedConvexLapEigenvalue_of_iso_star (starGraphIsoCompleteBipartite r) hV
    (Fintype.card_subtype_compl _) Fintype.card_unit hα).1

/-- Smallest sorted $L_\alpha$-eigenvalue of `SimpleGraph.starGraph r` for `2 ≤ |V|`, `0 ≤ α`. -/
theorem sortedConvexLapEigenvalue_starGraph_last {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (r : V) {α : ℝ} (hα : 0 ≤ α) :
    (starGraph r).sortedConvexLapEigenvalue α ⟨Fintype.card V - 1, by omega⟩ =
      (α * (Fintype.card V : ℝ) -
        Real.sqrt (α ^ 2 * (Fintype.card V : ℝ) ^ 2 +
          4 * ((Fintype.card V : ℝ) - 1) * (1 - 2 * α))) / 2 :=
  (sortedConvexLapEigenvalue_of_iso_star (starGraphIsoCompleteBipartite r) hV
    (Fintype.card_subtype_compl _) Fintype.card_unit hα).2.1

/-- Intermediate sorted $L_\alpha$-eigenvalues of `SimpleGraph.starGraph r` equal `α`. -/
theorem sortedConvexLapEigenvalue_starGraph_mid {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) {α : ℝ} (hα : 0 ≤ α) {k : Fin (Fintype.card V)}
    (hk₁ : 1 ≤ k.1) (hk₂ : k.1 < Fintype.card V - 1) :
    (starGraph r).sortedConvexLapEigenvalue α k = α :=
  (sortedConvexLapEigenvalue_of_iso_star (starGraphIsoCompleteBipartite r) (by omega)
    (Fintype.card_subtype_compl _) Fintype.card_unit hα).2.2 k hk₁ hk₂

private def completeBipartiteFinOneSwap (n : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin (n - 1)) ≃g
      completeBipartiteGraph (Fin (n - 1)) (Fin 1) where
  toEquiv := Equiv.sumComm (Fin 1) (Fin (n - 1))
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp

/-- Real $L_\alpha$-spectrum multiset of `completeBipartiteGraph (Fin 1) (Fin (n - 1))`. -/
theorem convexLapSpectrum_completeBipartiteGraph_fin_one {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj] (α : ℝ) :
    (completeBipartiteGraph (Fin 1) (Fin (n - 1))).convexLapSpectrum α =
      {(α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2,
        (α * (n : ℝ) - Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2} +
        Multiset.replicate (n - 2) α :=
  convexLapSpectrum_of_iso_star (completeBipartiteFinOneSwap n) hn
    (Fintype.card_fin _) (Fintype.card_fin _) α

/-- Largest sorted $L_\alpha$-eigenvalue of `completeBipartiteGraph (Fin 1) (Fin (n - 1))`. -/
theorem sortedConvexLapEigenvalue_completeBipartiteGraph_fin_one_zero {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj] {α : ℝ} (hα : 0 ≤ α) :
    (completeBipartiteGraph (Fin 1) (Fin (n - 1))).sortedConvexLapEigenvalue α
        ⟨0, Fintype.card_pos⟩ =
      (α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2 :=
  (sortedConvexLapEigenvalue_of_iso_star (completeBipartiteFinOneSwap n) hn
    (Fintype.card_fin _) (Fintype.card_fin _) hα).1

/-- Smallest sorted $L_\alpha$-eigenvalue of `completeBipartiteGraph (Fin 1) (Fin (n - 1))`. -/
theorem sortedConvexLapEigenvalue_completeBipartiteGraph_fin_one_last {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj] {α : ℝ} (hα : 0 ≤ α) :
    (completeBipartiteGraph (Fin 1) (Fin (n - 1))).sortedConvexLapEigenvalue α
        ⟨Fintype.card (Fin 1 ⊕ Fin (n - 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (α * (n : ℝ) - Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2 :=
  (sortedConvexLapEigenvalue_of_iso_star (completeBipartiteFinOneSwap n) hn
    (Fintype.card_fin _) (Fintype.card_fin _) hα).2.1

/-- Intermediate sorted $L_\alpha$-eigenvalues of `completeBipartiteGraph (Fin 1) (Fin (n - 1))`
equal `α` for `1 ≤ k.1 < n - 1` and `0 ≤ α`. -/
theorem sortedConvexLapEigenvalue_completeBipartiteGraph_fin_one_mid {n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj] {α : ℝ} (hα : 0 ≤ α)
    {k : Fin (Fintype.card (Fin 1 ⊕ Fin (n - 1)))} (hk₁ : 1 ≤ k.1) (hk₂ : k.1 < n - 1) :
    (completeBipartiteGraph (Fin 1) (Fin (n - 1))).sortedConvexLapEigenvalue α k = α :=
  (sortedConvexLapEigenvalue_of_iso_star (completeBipartiteFinOneSwap n) (by omega)
    (Fintype.card_fin _) (Fintype.card_fin _) hα).2.2 k hk₁ hk₂

end StarGraphs

/-! ### 6. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section SharpnessWitnesses

/-- Endpoint sharpness witness for
`isBipartite_iff_convexLapSpectrum_eq_convexAdjSpectrum_of_ne_one`: on `K₃` (`Fin 3`), `G` is not
bipartite yet `G.convexLapSpectrum 1 = G.convexAdjSpectrum 1`. -/
theorem exists_not_isBipartite_convexLapSpectrum_one_eq :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      ¬ G.IsBipartite ∧ G.convexLapSpectrum 1 = G.convexAdjSpectrum 1 := by
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, ⊤, inferInstance, ?_,
    (⊤ : SimpleGraph (Fin 3)).convexLapSpectrum_one_eq_convexAdjSpectrum_one⟩
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; omega

/-- Sharpness witness for order-reversal in `IsRegularOfDegree.sortedConvexLapEigenvalue_of_le_one`:
on `K₂` (`1`-regular) at `α = 0`, `λ₀(L₀(K₂)) = 1 ≠ -1 = 0 · 1 + (0 - 1) · λ₀(A(K₂))`. -/
theorem exists_regular_sortedConvexLapEigenvalue_ne_unreversed :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (k : ℕ) (_ : G.IsRegularOfDegree k)
      (α : ℝ) (_ : α ∈ Set.Icc (0 : ℝ) 1) (i : Fin (Fintype.card V)),
      G.sortedConvexLapEigenvalue α i ≠ α * (k : ℝ) + (α - 1) * G.adjEigenvalues i := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance, 1,
    IsRegularOfDegree.top, 0, ⟨le_rfl, zero_le_one⟩, ⟨0, by decide⟩, ?_⟩
  rw [sortedConvexLapEigenvalue_top_of_lt_of_le_one zero_le_one (by decide),
    adjEigenvalues_top_zero]
  norm_num

/-- Sharpness witness for the strict upper bound `k < p + q - 1` in branch (4) of
`sortedConvexLapEigenvalue_completeBipartiteGraph_of_card_right_le`: on `K_{1, 1}` at `α = 0`,
`λ₁(L₀(K_{1, 1})) = -1 ≠ 0 = 0 · 1`. -/
theorem exists_completeBipartiteGraph_last_ne_alpha_mul_right :
    ∃ (p q : ℕ) (_ : 1 ≤ q) (_ : q ≤ p) (α : ℝ) (_ : α ∈ Set.Icc (0 : ℝ) 1)
      (_ : DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj)
      (k : Fin (Fintype.card (Fin p ⊕ Fin q))) (_ : q ≤ k.1) (_ : k.1 < p + q),
      (completeBipartiteGraph (Fin p) (Fin q)).sortedConvexLapEigenvalue α k ≠ α * (q : ℝ) := by
  classical
  refine ⟨1, 1, le_rfl, le_rfl, 0, ⟨le_rfl, zero_le_one⟩, inferInstance, ⟨1, by decide⟩, le_rfl,
    by decide, ?_⟩
  have hk : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 1 ⊕ Fin 1))) =
      ⟨Fintype.card (Fin 1 ⊕ Fin 1) - 1, by decide⟩ := rfl
  rw [hk, sortedConvexLapEigenvalue_completeBipartiteGraph_last (by decide) le_rfl,
    completeBipartiteLapRootMinus_apply]
  norm_num

end SharpnessWitnesses

end SimpleGraph
