module

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Analysis.Matrix.Normal
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Duval's Spectral Theory, Tournament Dichotomy, Prime-Order and Abelian-Cayley Obstructions

Spectral theory and arithmetic obstructions for directed strongly regular graphs (DSRGs),
following Duval (1988) and Brouwer–Gyürki, built on
`PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic`,
`PaperLib.Combinatorics.Digraph.Tournament`, `PaperLib.Combinatorics.Digraph.Cayley`,
`TauCeti.LinearAlgebra.Charpoly.Quotient`, and `TauCeti.Analysis.Matrix.Normal` under standard
Lean axioms:

1. **Annihilating polynomial and spectral decomposition on `𝟏⊥`**: the Duval quadratic
   `PaperLib.Digraph.dsrgQuadPoly t l μ = X^2 - (l - μ) X - (t - μ)` satisfies `p(k) = v * μ`,
   `aeval A p = μ • J`, and `(A - k I) p(A) = 0`; the zero-sum hyperplane `PaperLib.Digraph.onePerp`
   (equal to `range (I - v⁻¹ J)` in characteristic zero) is `A`-invariant, annihilated by `p(A)`,
   and yields `A.charpoly = (X - k) * (A|_{onePerp}).charpoly` together with
   `ker (A - k I) = span {𝟏}` when `0 < μ`.
2. **Tournament characterization (`t = 0`) and unconditional proper complementation**: any
   `t = 0`, `k > 0` DSRG is a doubly regular tournament (`2k = v - 1`, `μ = l + 1`, `k = l + μ`,
   `Odd k`). Consequently, the loopless complement of every nonempty proper DSRG is unconditionally
   proper (`PaperLib.Digraph.IsProperDSRGWith.looplessCompl`), giving the wlog `2k < v` reduction.
3. **Duval's eigenvalue integrality and prime-order nonexistence**: every nonempty proper DSRG has
   strictly ordered integer non-principal eigenvalues `σ < ρ < k` with `|ρ|, |σ| ≤ k`, positive
   multiplicities `mρ + mσ = v - 1`, integral characteristic polynomial
   `(X - k) (X - ρ)^mρ (X - σ)^mσ`, and `(k - ρ)(k - σ) = v * μ`. Hence no proper DSRG has prime
   order `v`.
4. **Normal-matrix and abelian-Cayley obstruction**: the complex adjacency matrix of a nonempty
   proper DSRG is never normal (`¬ IsStarNormal`), whereas every Cayley digraph of a finite
   commutative group has a normal adjacency matrix; hence no finite abelian group admits a proper
   Cayley DSRG.
5. **Small-order nonexistence and boundary witnesses**: `6 ≤ v`, `v ≠ 7`, `v ≠ 9` for nonempty
   proper DSRGs, together with positive (`directedCycleThree`) and sharpness (`⊥` on `Fin 2`)
   witnesses for the `t = 0` tournament theorem.

## Main definitions

- `PaperLib.Digraph.dsrgQuadPoly`: the Duval quadratic polynomial `X^2 - (l - μ) X - (t - μ)`.
- `PaperLib.Digraph.sumLinearForm`, `PaperLib.Digraph.onePerp`: the coordinate-sum functional and
  zero-sum hyperplane `𝟏⊥`.

## Main results

- `PaperLib.Digraph.IsDSRGWith.eval_dsrgQuadPoly_k`,
  `PaperLib.Digraph.IsDSRGWith.aeval_adjMatrix_dsrgQuadPoly`,
  `PaperLib.Digraph.IsDSRGWith.aeval_adjMatrix_annihilating`,
  `PaperLib.Digraph.onePerp_eq_range_one_sub_inv_card_smul_allOnes`,
  `PaperLib.Digraph.IsDSRGWith.aeval_restrict_onePerp_dsrgQuadPoly`,
  `PaperLib.Digraph.IsDSRGWith.charpoly_eq_X_sub_k_mul_restrict_onePerp`,
  `PaperLib.Digraph.IsDSRGWith.ker_adjMatrix_sub_k_eq_span_ones`,
  `PaperLib.Digraph.IsRegularOfDegree.norm_le_of_isRoot_charpoly`: annihilating polynomial,
  characteristic splitting on `𝟏⊥`, and spectral radius bound.
- `PaperLib.Digraph.IsDSRGWith.params_of_t_eq_zero`,
  `PaperLib.Digraph.IsDSRGWith.isTournament_of_t_eq_zero`,
  `PaperLib.Digraph.IsProperDSRGWith.looplessCompl`,
  `PaperLib.Digraph.isProperDSRG_looplessCompl_iff`,
  `PaperLib.Digraph.IsProperDSRGWith.exists_two_mul_k_lt`: `t = 0` tournament dichotomy and
  unconditional proper complementation.
- `PaperLib.Digraph.IsProperDSRGWith.exists_int_eigenvalues`,
  `PaperLib.Digraph.IsProperDSRGWith.not_prime_v`,
  `PaperLib.Digraph.IsProperDSRG.not_prime_card`: Duval's eigenvalue integrality and prime-order
  nonexistence.
- `PaperLib.Digraph.IsProperDSRGWith.not_isStarNormal_adjMatrix`,
  `PaperLib.Digraph.IsProperDSRGWith.adjMatrix_mul_conjTranspose_ne`,
  `PaperLib.Digraph.isStarNormal_adjMatrix_cayley_of_isMulCommutative`,
  `PaperLib.Digraph.isStarNormal_adjMatrix_cayley_of_commGroup`,
  `PaperLib.Digraph.not_isProperDSRG_cayley_of_isMulCommutative`,
  `PaperLib.Digraph.not_isProperDSRG_cayley_of_commGroup`: normal-matrix and abelian-Cayley
  obstructions.
- `PaperLib.Digraph.IsProperDSRGWith.six_le_v`, `PaperLib.Digraph.IsProperDSRG.six_le_card`,
  `PaperLib.Digraph.IsProperDSRGWith.v_ne_seven`, `PaperLib.Digraph.IsProperDSRGWith.v_ne_nine`,
  `PaperLib.Digraph.IsProperDSRG.card_ne_nine`, `PaperLib.Digraph.isTournament_directedCycleThree`,
  `PaperLib.Digraph.isDSRGWith_bot_finTwo_not_isTournament`: small-order nonexistence and
  tournament boundary witnesses.

## References

- A. M. Duval, *A directed graph version of strongly regular graphs*, J. Combin. Theory Ser. A
  **47** (1988), 71–100, doi:10.1016/0097-3165(88)90043-x.
- F. Fiedler, M. Klin, and M. H. Muzychuk, *Small vertex-transitive directed strongly regular
  graphs*, Discrete Math. **255** (2002), 87–115, doi:10.1016/s0012-365x(01)00391-0.
- L. K. Jørgensen, *Non-existence of directed strongly regular graphs*, Discrete Math. **264**
  (2003), 111–126, doi:10.1016/s0012-365x(02)00555-1.
- M. Klin, A. Munemasa, M. Muzychuk, and P.-H. Zieschang, *Directed strongly regular graphs
  obtained from coherent algebras*, Linear Algebra Appl. **377** (2004), 83–109,
  doi:10.1016/j.laa.2003.06.020.
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, New York, 2001,
  doi:10.1007/978-1-4613-0163-9.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411.
-/

public section

open AssociationScheme Finset Matrix Polynomial
open scoped Matrix

namespace PaperLib.Digraph

open _root_.Digraph

private lemma algebraMap_int_matrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] (a : ℤ) :
    algebraMap ℤ (Matrix ι ι R) a = (a : R) • (1 : Matrix ι ι R) := by
  rw [eq_intCast, ← zsmul_one, ← Int.cast_smul_eq_zsmul R a (1 : Matrix ι ι R)]

private lemma mulVec_eq_smul_of_scalar_sub_mulVec_eq_zero {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] {M : Matrix ι ι K} {θ : K} {x : ι → K}
    (hx : (Matrix.scalar ι θ - M) *ᵥ x = 0) : M *ᵥ x = θ • x := by
  rw [Matrix.sub_mulVec, sub_eq_zero] at hx
  have h1 : Matrix.scalar ι θ *ᵥ x = θ • x := by ext i; simp [Matrix.mulVec_diagonal]
  exact hx.symm.trans h1

/-! ### 1. Annihilating Polynomial and Spectral Decomposition on `𝟏⊥` -/

section AnnihilatingAndSpectrum

/-- The Duval quadratic polynomial `X^2 - (l - μ) X - (t - μ)` over `ℤ`. -/
@[expose] noncomputable def dsrgQuadPoly (t l μ : ℕ) : ℤ[X] :=
  X ^ 2 - C ((l : ℤ) - μ) * X - C ((t : ℤ) - μ)

lemma dsrgQuadPoly_def (t l μ : ℕ) :
    dsrgQuadPoly t l μ = X ^ 2 - C ((l : ℤ) - μ) * X - C ((t : ℤ) - μ) := rfl

private lemma dsrgQuadPoly_degree_aux (l μ : ℕ) :
    (C ((l : ℤ) - μ) * X).degree < (X ^ 2 : ℤ[X]).degree :=
  calc (C ((l : ℤ) - μ) * X).degree ≤ (C ((l : ℤ) - μ)).degree + X.degree := degree_mul_le _ _
    _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
    _ < (X ^ 2 : ℤ[X]).degree := by simp

/-- `dsrgQuadPoly t l μ` is monic. -/
@[simp] theorem dsrgQuadPoly_monic (t l μ : ℕ) : (dsrgQuadPoly t l μ).Monic := by
  have h1 := dsrgQuadPoly_degree_aux l μ
  have h2 : (C ((t : ℤ) - μ)).degree < (X ^ 2 - C ((l : ℤ) - μ) * X : ℤ[X]).degree := by
    rw [degree_sub_eq_left_of_degree_lt h1]; exact lt_of_le_of_lt degree_C_le (by simp)
  exact ((monic_X_pow 2).sub_of_left h1).sub_of_left h2

/-- The natural degree of `dsrgQuadPoly t l μ` is `2`. -/
@[simp] theorem dsrgQuadPoly_natDegree (t l μ : ℕ) : (dsrgQuadPoly t l μ).natDegree = 2 := by
  have h1 := dsrgQuadPoly_degree_aux l μ
  have hdeg : (dsrgQuadPoly t l μ).degree = 2 := by
    rw [dsrgQuadPoly_def, degree_sub_eq_left_of_degree_lt, degree_sub_eq_left_of_degree_lt h1]
    · simp
    · rw [degree_sub_eq_left_of_degree_lt h1]; exact lt_of_le_of_lt degree_C_le (by simp)
  exact natDegree_eq_of_degree_eq_some hdeg

/-- Evaluation of `dsrgQuadPoly t l μ` at an integer `x`. -/
@[simp] theorem dsrgQuadPoly_eval (t l μ : ℕ) (x : ℤ) :
    (dsrgQuadPoly t l μ).eval x = x ^ 2 - ((l : ℤ) - μ) * x - ((t : ℤ) - μ) := by
  simp [dsrgQuadPoly_def]

/-- Evaluating `dsrgQuadPoly t l μ` at `k` gives `v * μ` for any nonempty `(v, k, t, l, μ)`-DSRG.
-/
theorem IsDSRGWith.eval_dsrgQuadPoly_k {V : Type*} [Fintype V] [Nonempty V] {D : _root_.Digraph V}
    {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ) :
    (dsrgQuadPoly t l μ).eval (k : ℤ) = (v : ℤ) * μ := by
  have hkv : k + 1 ≤ v := h.k_lt_v
  have hsq : ((k ^ 2 : ℕ) : ℤ) = ((t + k * l + (v - 1 - k) * μ : ℕ) : ℤ) :=
    congrArg Nat.cast h.k_sq_eq
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul] at hsq
  have hsub : ((v - 1 - k : ℕ) : ℤ) = (v : ℤ) - 1 - k := by omega
  rw [hsub] at hsq; rw [dsrgQuadPoly_eval]; linarith

/-- For any `(v, k, t, l, μ)`-DSRG and commutative ring `R`, `p(A) = μ • J`. -/
theorem IsDSRGWith.aeval_adjMatrix_dsrgQuadPoly {V : Type*} [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ) (R : Type*) [CommRing R] :
    aeval (adjMatrix D R) (dsrgQuadPoly t l μ) = (μ : R) • allOnes V R := by
  rw [dsrgQuadPoly_def, map_sub, map_sub, map_pow, map_mul, aeval_X, aeval_C, aeval_C,
    algebraMap_int_matrix, algebraMap_int_matrix, smul_mul_assoc, Matrix.one_mul, sq,
    h.adjMatrix_sq_eq_add_allOnes R]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    allOnes_apply, smul_eq_mul, Int.cast_sub, Int.cast_natCast]
  ring

/-- For any `(v, k, t, l, μ)`-DSRG and commutative ring `R`, `(A - k I) p(A) = 0`. -/
theorem IsDSRGWith.aeval_adjMatrix_annihilating {V : Type*} [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ) (R : Type*) [CommRing R] :
    aeval (adjMatrix D R) ((X - C (k : ℤ)) * dsrgQuadPoly t l μ) = 0 := by
  rw [map_mul, h.aeval_adjMatrix_dsrgQuadPoly R, map_sub, aeval_X, aeval_C, algebraMap_int_matrix,
    sub_mul, Matrix.mul_smul, h.adjMatrix_mul_allOnes R, smul_mul_assoc, Matrix.one_mul,
    smul_smul, smul_smul, Int.cast_natCast, mul_comm (k : R), sub_self]

/-- The coordinate-sum linear functional `x ↦ ∑ i, x i` on `V → K`. -/
@[expose] def sumLinearForm (V K : Type*) [Fintype V] [CommRing K] : (V → K) →ₗ[K] K where
  toFun x := ∑ i : V, x i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

@[simp] theorem sumLinearForm_apply (V K : Type*) [Fintype V] [CommRing K] (x : V → K) :
    sumLinearForm V K x = ∑ i : V, x i := rfl

/-- The zero-sum hyperplane `𝟏⊥ = {x : V → K | ∑ i, x i = 0}`. -/
@[expose] def onePerp (V K : Type*) [Fintype V] [CommRing K] : Submodule K (V → K) :=
  LinearMap.ker (sumLinearForm V K)

lemma onePerp_def (V K : Type*) [Fintype V] [CommRing K] :
    onePerp V K = LinearMap.ker (sumLinearForm V K) := rfl

@[simp, grind =] theorem mem_onePerp_iff {V K : Type*} [Fintype V] [CommRing K] (x : V → K) :
    x ∈ onePerp V K ↔ ∑ i : V, x i = 0 := Iff.rfl

/-- Over a characteristic-zero field, `onePerp V K` is the range of `I - |V|⁻¹ J`. -/
theorem onePerp_eq_range_one_sub_inv_card_smul_allOnes (V K : Type*) [Fintype V] [Nonempty V]
    [DecidableEq V] [Field K] [CharZero K] :
    onePerp V K = LinearMap.range ((1 - (Fintype.card V : K)⁻¹ • allOnes V K).mulVecLin) := by
  have hcard : (Fintype.card V : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x; simp only [mem_onePerp_iff, LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun hx ↦ ⟨x, ?_⟩, ?_⟩
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i; simp [Matrix.mulVec, dotProduct, hx]
  · rintro ⟨y, rfl⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, allOnes_apply, one_mul,
      smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]; ring

/-- For any `k`-regular digraph `D`, `∑ i, (A *ᵥ x) i = k * ∑ i, x i`. -/
theorem IsRegularOfDegree.sum_mulVec_adjMatrix {V K : Type*} [Fintype V] [CommRing K]
    {D : _root_.Digraph V} {k : ℕ} (h : D.IsRegularOfDegree k) (x : V → K) :
    ∑ i : V, (adjMatrix D K *ᵥ x) i = (k : K) * ∑ j : V, x j := by
  calc ∑ i : V, (adjMatrix D K *ᵥ x) i
      = ∑ j : V, (∑ i : V, adjMatrix D K i j) * x j := by
        simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : V, (k : K) * x j := Finset.sum_congr rfl fun j _ ↦ by rw [h.sum_adjMatrix_col K j]
    _ = (k : K) * ∑ j : V, x j := (Finset.mul_sum _ _ _).symm

/-- For any `k`-regular digraph `D`, `onePerp V K` is `A`-invariant. -/
theorem IsRegularOfDegree.onePerp_invariant {V : Type*} [Fintype V] {D : _root_.Digraph V} {k : ℕ}
    (h : D.IsRegularOfDegree k) (K : Type*) [CommRing K] :
    ∀ x ∈ onePerp V K, (adjMatrix D K).mulVecLin x ∈ onePerp V K := fun x hx ↦ by
  rw [mem_onePerp_iff, Matrix.mulVecLin_apply, IsRegularOfDegree.sum_mulVec_adjMatrix h,
    (mem_onePerp_iff x).mp hx, mul_zero]

/-- For any DSRG, `onePerp V K` is `A`-invariant. -/
theorem IsDSRGWith.onePerp_invariant {V : Type*} [Fintype V] {D : _root_.Digraph V}
    {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ) (K : Type*) [CommRing K] :
    ∀ x ∈ onePerp V K, (adjMatrix D K).mulVecLin x ∈ onePerp V K :=
  IsRegularOfDegree.onePerp_invariant h.isRegularOfDegree K

/-- On `onePerp V K`, the restriction of `A` is annihilated by `dsrgQuadPoly t l μ`. -/
theorem IsDSRGWith.aeval_restrict_onePerp_dsrgQuadPoly {V : Type*} [Fintype V]
    {D : _root_.Digraph V} {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ) (K : Type*) [CommRing K] :
    aeval ((adjMatrix D K).mulVecLin.restrict (h.onePerp_invariant K))
      (dsrgQuadPoly t l μ) = 0 := by
  classical
  have hlin : (aeval (adjMatrix D K) (dsrgQuadPoly t l μ)).mulVecLin =
      aeval (adjMatrix D K).mulVecLin (dsrgQuadPoly t l μ) := by
    let φ : Matrix V V K →ₐ[ℤ] Module.End K (V → K) :=
      (Matrix.toLinAlgEquiv' (R := K) (n := V)).toAlgHom.restrictScalars ℤ
    exact (aeval_algHom_apply φ (adjMatrix D K) (dsrgQuadPoly t l μ)).symm
  ext ⟨x, hx⟩ i
  have hres : ∀ p : ℤ[X],
      (aeval ((adjMatrix D K).mulVecLin.restrict (h.onePerp_invariant K)) p ⟨x, hx⟩ : V → K) =
        aeval (adjMatrix D K).mulVecLin p x := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      have hpow : ∀ m : ℕ, (((adjMatrix D K).mulVecLin.restrict (h.onePerp_invariant K) ^ m)
          ⟨x, hx⟩ : V → K) = ((adjMatrix D K).mulVecLin ^ m) x := by
        intro m; induction m with
        | zero => rfl
        | succ m hm => simp [pow_succ', hm]
      simp [aeval_monomial, hpow n]
  change (aeval ((adjMatrix D K).mulVecLin.restrict (h.onePerp_invariant K))
    (dsrgQuadPoly t l μ) ⟨x, hx⟩ : V → K) i = 0
  rw [hres, ← hlin, h.aeval_adjMatrix_dsrgQuadPoly K]
  simp [Matrix.mulVec, dotProduct, (mem_onePerp_iff x).mp hx]

/-- **Characteristic polynomial splitting on `𝟏⊥`**: for any nonempty `k`-regular digraph `D` and
field `K`, `(adjMatrix D K).charpoly = (X - C k) * (A|_{onePerp}).charpoly`. -/
theorem IsRegularOfDegree.charpoly_eq_X_sub_k_mul_restrict_onePerp {V : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] {D : _root_.Digraph V} {k : ℕ} (h : D.IsRegularOfDegree k)
    (K : Type*) [Field K] :
    (adjMatrix D K).charpoly =
      (X - C (k : K)) *
        ((adjMatrix D K).mulVecLin.restrict
          (IsRegularOfDegree.onePerp_invariant h K)).charpoly := by
  let W := onePerp V K; let f := (adjMatrix D K).mulVecLin
  have hinv : W ≤ W.comap f := IsRegularOfDegree.onePerp_invariant h K
  rw [← Matrix.charpoly_mulVecLin,
    LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hinv, mul_comm]
  congr 1
  have hsurj : Function.Surjective (sumLinearForm V K) := fun c ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty V›; exact ⟨Pi.single x₀ c, by simp⟩
  let e : ((V → K) ⧸ W) ≃ₗ[K] K := (sumLinearForm V K).quotKerEquivOfSurjective hsurj
  have hmapQ : W.mapQ W f hinv = (k : K) • LinearMap.id := by
    apply Submodule.linearMap_qext W; apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, Submodule.mapQ_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.mkQ_apply]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_onePerp_iff]
    simp [f, IsRegularOfDegree.sum_mulVec_adjMatrix h, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hmapQ]
  let b : Module.Basis Unit K ((V → K) ⧸ W) := (Module.Basis.singleton Unit K).map e.symm
  rw [← LinearMap.charpoly_toMatrix _ b]
  have hmat : LinearMap.toMatrix b b ((k : K) • LinearMap.id) =
      Matrix.diagonal (fun _ : Unit ↦ (k : K)) := by ext ⟨⟩ ⟨⟩; simp [LinearMap.toMatrix_apply]
  rw [hmat, Matrix.charpoly_diagonal]; simp

/-- Characteristic polynomial factorization of a nonempty DSRG over any field `K`. -/
theorem IsDSRGWith.charpoly_eq_X_sub_k_mul_restrict_onePerp {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {D : _root_.Digraph V} {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ)
    (K : Type*) [Field K] :
    (adjMatrix D K).charpoly =
      (X - C (k : K)) * ((adjMatrix D K).mulVecLin.restrict (h.onePerp_invariant K)).charpoly :=
  IsRegularOfDegree.charpoly_eq_X_sub_k_mul_restrict_onePerp h.isRegularOfDegree K

private lemma aeval_mulVec_of_mulVec_eq_smul {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (M : Matrix ι ι K) {θ : K} {x : ι → K} (hx : M *ᵥ x = θ • x) (p : ℤ[X]) :
    aeval M p *ᵥ x = ((p.map (Int.castRingHom K)).eval θ) • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.map_add, Polynomial.eval_add, add_smul]
  | monomial n a =>
    have hpow : ∀ m : ℕ, (M ^ m) *ᵥ x = (θ ^ m) • x := by
      intro m; induction m with
      | zero => simp
      | succ m hm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, hm, Matrix.mulVec_smul, hx, smul_smul,
          mul_comm (θ ^ m), pow_succ']
    rw [aeval_monomial, algebraMap_int_matrix, smul_mul_assoc, Matrix.one_mul, Matrix.smul_mulVec,
      hpow n, smul_smul, Polynomial.map_monomial, Polynomial.eval_monomial, Int.coe_castRingHom]

/-- When `0 < μ`, the `k`-eigenspace of a nonempty DSRG over a characteristic-zero field is
precisely the `1`-dimensional span of the all-ones vector. -/
theorem IsDSRGWith.ker_adjMatrix_sub_k_eq_span_ones {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {D : _root_.Digraph V} {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ)
    (hμ : 0 < μ) (K : Type*) [Field K] [CharZero K] :
    LinearMap.ker ((adjMatrix D K - (k : K) • 1).mulVecLin) =
      Submodule.span K {fun _ : V ↦ (1 : K)} := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ by
    ext i; simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, sum_adjMatrix_row, h.outDegree_eq i]⟩
  have hpoly := congrArg (fun M : Matrix V V K ↦ M *ᵥ x) (h.aeval_adjMatrix_dsrgQuadPoly K)
  rw [aeval_mulVec_of_mulVec_eq_smul _ hx, Matrix.smul_mulVec] at hpoly
  have hev : ((dsrgQuadPoly t l μ).map (Int.castRingHom K)).eval (k : K) = (v : K) * μ := by
    have h1 := congrArg (Int.cast (R := K)) h.eval_dsrgQuadPoly_k
    simpa [dsrgQuadPoly_def] using h1
  rw [hev] at hpoly
  have hv_ne : (v : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.v_pos)
  have hμ_ne : (μ : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hμ)
  refine ⟨(v : K)⁻¹ * ∑ j : V, x j, ?_⟩
  ext i
  have hi := congr_fun hpoly i
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, allOnes_apply, one_mul,
    smul_eq_mul, mul_one] at hi ⊢
  have h1 : (v : K) * x i = ∑ j : V, x j := mul_left_cancel₀ hμ_ne (by linear_combination hi)
  rw [← h1]; field_simp [hv_ne]

/-- Every complex eigenvalue `θ` of a finite `k`-regular digraph satisfies `‖θ‖ ≤ k`. -/
theorem IsRegularOfDegree.norm_le_of_isRoot_charpoly {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {D : _root_.Digraph V} {k : ℕ} (hreg : D.IsRegularOfDegree k) {θ : ℂ}
    (hθ : (adjMatrix D ℂ).charpoly.IsRoot θ) : ‖θ‖ ≤ k := by
  have hdet : (Matrix.scalar V θ - adjMatrix D ℂ).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hθ
  obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAx : adjMatrix D ℂ *ᵥ x = θ • x := mulVec_eq_smul_of_scalar_sub_mulVec_eq_zero hx0
  obtain ⟨u, _, hmax⟩ := Finset.exists_max_image (univ : Finset V) (fun w ↦ ‖x w‖) univ_nonempty
  have hxu_pos : 0 < ‖x u‖ := by
    by_contra hle
    have h0 : ‖x u‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    exact hx_ne (funext fun w ↦ norm_eq_zero.mp (le_antisymm ((hmax w (mem_univ w)).trans h0.le)
      (norm_nonneg _)))
  have hstep : ‖θ‖ * ‖x u‖ ≤ (k : ℝ) * ‖x u‖ := by
    calc ‖θ‖ * ‖x u‖ = ‖(adjMatrix D ℂ *ᵥ x) u‖ := by rw [← norm_mul, hAx]; rfl
      _ = ‖∑ w : V, adjMatrix D ℂ u w * x w‖ := rfl
      _ ≤ ∑ w : V, ‖adjMatrix D ℂ u w‖ * ‖x w‖ := by
          simpa only [norm_mul] using norm_sum_le univ fun w ↦ adjMatrix D ℂ u w * x w
      _ ≤ ∑ w : V, ‖adjMatrix D ℂ u w‖ * ‖x u‖ :=
          Finset.sum_le_sum fun w _ ↦
            mul_le_mul_of_nonneg_left (hmax w (mem_univ w)) (norm_nonneg _)
      _ = (∑ w : V, ‖adjMatrix D ℂ u w‖) * ‖x u‖ := (Finset.sum_mul _ _ _).symm
      _ = (k : ℝ) * ‖x u‖ := by
          congr 1; classical
          have hnorm : ∀ w : V, ‖adjMatrix D ℂ u w‖ = if D.Adj u w then (1 : ℝ) else 0 := fun w ↦ by
            by_cases hadj : D.Adj u w <;> simp [adjMatrix_apply, hadj]
          simp_rw [hnorm]; rw [Finset.sum_boole, ← outDegree_eq_card_filter, hreg.outDegree_eq u]
  exact le_of_mul_le_mul_right hstep hxu_pos

private lemma exists_complex_spectrum_of_isDSRGWith {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {D : _root_.Digraph V} {v k t l μ : ℕ} (h : IsDSRGWith D v k t l μ) :
    ∃ (α₁ α₂ : ℂ) (m₁ m₂ : ℕ),
      α₁ + α₂ = (l : ℂ) - μ ∧ α₁ * α₂ = (μ : ℂ) - t ∧ m₁ + m₂ = v - 1 ∧
      (adjMatrix D ℂ).charpoly = (X - C (k : ℂ)) * (X - C α₁) ^ m₁ * (X - C α₂) ^ m₂ ∧
      (k : ℂ) + (m₁ : ℂ) * α₁ + (m₂ : ℂ) * α₂ = 0 := by
  let pC : ℂ[X] := (dsrgQuadPoly t l μ).map (Int.castRingHom ℂ)
  have hpC_monic : pC.Monic := (dsrgQuadPoly_monic t l μ).map _
  have hpC_deg : pC.natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, dsrgQuadPoly_natDegree]
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  obtain ⟨α₁, α₂, hroots_pC⟩ := Multiset.card_eq_two.mp
    (by rw [hpC_splits.natDegree_eq_card_roots.symm, hpC_deg] : pC.roots.card = 2)
  have hpC_fac : pC = (X - C α₁) * (X - C α₂) := by
    have h1 := hpC_splits.eq_prod_roots_of_monic hpC_monic
    rw [hroots_pC] at h1; simpa [Multiset.prod_cons, Multiset.prod_singleton] using h1
  have hpC_exp : X ^ 2 - C ((l : ℂ) - μ) * X - C ((t : ℂ) - μ) =
      X ^ 2 - C (α₁ + α₂) * X + C (α₁ * α₂) := by
    have h1 : pC = X ^ 2 - C ((l : ℂ) - μ) * X - C ((t : ℂ) - μ) := by simp [pC, dsrgQuadPoly_def]
    rw [← h1, hpC_fac, map_add, map_mul]; ring
  have hsum : α₁ + α₂ = (l : ℂ) - μ := by
    have hc1 := congrArg (fun q : ℂ[X] ↦ q.coeff 1) hpC_exp
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc1
    norm_num at hc1; linear_combination hc1
  have hprod : α₁ * α₂ = (μ : ℂ) - t := by
    have hc0 := congrArg (fun q : ℂ[X] ↦ q.coeff 0) hpC_exp
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc0
    norm_num at hc0; linear_combination -hc0
  let fR := (adjMatrix D ℂ).mulVecLin.restrict (h.onePerp_invariant ℂ)
  let q := fR.charpoly
  have hchar : (adjMatrix D ℂ).charpoly = (X - C (k : ℂ)) * q :=
    h.charpoly_eq_X_sub_k_mul_restrict_onePerp ℂ
  have hq_monic : q.Monic := LinearMap.charpoly_monic fR
  have hq_deg : q.natDegree = v - 1 := by
    have hdegA : (adjMatrix D ℂ).charpoly.natDegree = v := by
      rw [Matrix.charpoly_natDegree_eq_dim, h.card_eq]
    have hmul := Polynomial.natDegree_mul (X_sub_C_ne_zero (k : ℂ)) hq_monic.ne_zero
    rw [← hchar, hdegA, Polynomial.natDegree_X_sub_C] at hmul; omega
  have hroot_mem : ∀ r ∈ q.roots, r = α₁ ∨ r = α₂ := fun r hr ↦ by
    have hr_isRoot : q.IsRoot r := (Polynomial.mem_roots hq_monic.ne_zero).mp hr
    let b := Module.Free.chooseBasis ℂ (onePerp V ℂ)
    let M := LinearMap.toMatrix b b fR
    have hdet : (Matrix.scalar _ r - M).det = 0 := by
      rw [← Matrix.eval_charpoly, LinearMap.charpoly_toMatrix fR b]; exact hr_isRoot
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hMw : M *ᵥ w = r • w := mulVec_eq_smul_of_scalar_sub_mulVec_eq_zero hw0
    have haevalM : aeval M (dsrgQuadPoly t l μ) = 0 := by
      let ψ : Module.End ℂ (onePerp V ℂ) →ₐ[ℤ] Matrix _ _ ℂ :=
        (LinearMap.toMatrixAlgEquiv b).toAlgHom.restrictScalars ℤ
      have h1 := aeval_algHom_apply ψ fR (dsrgQuadPoly t l μ)
      rw [h.aeval_restrict_onePerp_dsrgQuadPoly ℂ, map_zero] at h1; exact h1
    have h0 : pC.eval r • w = 0 := by
      rw [← aeval_mulVec_of_mulVec_eq_smul M hMw (dsrgQuadPoly t l μ), haevalM, Matrix.zero_mulVec]
    have heval0 : pC.eval r = 0 := (smul_eq_zero.mp h0).resolve_right hw_ne
    rw [hpC_fac, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C,
      mul_eq_zero, sub_eq_zero, sub_eq_zero] at heval0
    exact heval0
  have hq_splits : q.Splits := IsAlgClosed.splits q
  have hq_roots_card : q.roots.card = v - 1 := by
    rw [hq_splits.natDegree_eq_card_roots.symm, hq_deg]
  have htr0 : (adjMatrix D ℂ).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, adjMatrix_apply_of_not_adj (h.isLoopless.not_adj_self _)]
  by_cases hα : α₁ = α₂
  · have hq_roots_eq : q.roots = Multiset.replicate (v - 1) α₁ := by
      rw [Multiset.eq_replicate]
      exact ⟨hq_roots_card, fun r hr ↦ (hroot_mem r hr).elim id (fun h2 ↦ h2.trans hα.symm)⟩
    refine ⟨α₁, α₂, v - 1, 0, hsum, hprod, by omega, ?_, ?_⟩
    · have hq_eq : q = (X - C α₁) ^ (v - 1) := by
        rw [hq_splits.eq_prod_roots_of_monic hq_monic, hq_roots_eq, Multiset.map_replicate,
          Multiset.prod_replicate]
      rw [hchar, hq_eq, pow_zero, mul_one]
    · have hsum_tr := Matrix.trace_eq_sum_roots_charpoly (adjMatrix D ℂ)
      rw [htr0, hchar, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hq_monic.ne_zero),
        Polynomial.roots_X_sub_C, hq_roots_eq] at hsum_tr
      simpa [Multiset.sum_replicate] using hsum_tr.symm
  · set m₁ := q.roots.count α₁; set m₂ := q.roots.count α₂
    have hq_roots_eq : q.roots = Multiset.replicate m₁ α₁ + Multiset.replicate m₂ α₂ := by
      ext r; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases hr1 : r = α₁
      · subst hr1; simp [m₁, Ne.symm hα]
      · by_cases hr2 : r = α₂
        · subst hr2; simp [m₂, hα]
        · simp [Multiset.count_eq_zero.mpr (fun hr ↦ (hroot_mem r hr).elim hr1 hr2),
            Ne.symm hr1, Ne.symm hr2]
    have hm_sum : m₁ + m₂ = v - 1 := by
      have hc := congrArg Multiset.card hq_roots_eq
      rw [hq_roots_card, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hc
      exact hc.symm
    refine ⟨α₁, α₂, m₁, m₂, hsum, hprod, hm_sum, ?_, ?_⟩
    · have hq_eq : q = (X - C α₁) ^ m₁ * (X - C α₂) ^ m₂ := by
        rw [hq_splits.eq_prod_roots_of_monic hq_monic, hq_roots_eq, Multiset.map_add,
          Multiset.prod_add, Multiset.map_replicate, Multiset.map_replicate,
          Multiset.prod_replicate, Multiset.prod_replicate]
      rw [hchar, hq_eq, mul_assoc]
    · have hsum_tr := Matrix.trace_eq_sum_roots_charpoly (adjMatrix D ℂ)
      rw [htr0, hchar, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hq_monic.ne_zero),
        Polynomial.roots_X_sub_C, hq_roots_eq] at hsum_tr
      simp only [Multiset.singleton_add, Multiset.sum_cons, Multiset.sum_add,
        Multiset.sum_replicate, nsmul_eq_mul] at hsum_tr
      linear_combination -hsum_tr

private lemma int_roots_of_mult_ne {v k t l μ m₁ m₂ : ℕ} {α₁ α₂ : ℂ}
    (hsum : α₁ + α₂ = (l : ℂ) - μ) (hprod : α₁ * α₂ = (μ : ℂ) - t) (hm : m₁ + m₂ = v - 1)
    (htr : (k : ℂ) + (m₁ : ℂ) * α₁ + (m₂ : ℂ) * α₂ = 0) (hne : m₁ ≠ m₂) :
    ∃ ρ σ : ℤ, α₁ = ρ ∧ α₂ = σ := by
  have hmC : (m₁ : ℂ) + m₂ = ((v - 1 : ℕ) : ℂ) := by exact_mod_cast hm
  have hdiff_eq : ((m₁ : ℂ) - m₂) * (α₁ - α₂) =
      -((2 * (k : ℤ) + ((v - 1 : ℕ) : ℤ) * ((l : ℤ) - μ) : ℤ) : ℂ) := by
    have h1 : ((m₁ : ℂ) - m₂) * (α₁ - α₂) =
        2 * ((k : ℂ) + m₁ * α₁ + m₂ * α₂) - ((m₁ : ℂ) + m₂) * (α₁ + α₂) - 2 * k := by ring
    rw [h1, htr, hsum, hmC]; push_cast; ring
  have hdenQ : ((m₁ : ℚ) - m₂) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  let d : ℚ := -((2 * (k : ℤ) + ((v - 1 : ℕ) : ℤ) * ((l : ℤ) - μ) : ℤ) : ℚ) / ((m₁ : ℚ) - m₂)
  have hd : α₁ - α₂ = (d : ℂ) := by
    have hdenC : ((m₁ : ℂ) - m₂) ≠ 0 := by exact_mod_cast hdenQ
    apply mul_left_cancel₀ hdenC
    rw [hdiff_eq]; simp only [d]; push_cast; rw [mul_div_cancel₀ _ hdenC]
  let r₁ : ℚ := (((l : ℤ) - μ : ℤ) + d) / 2
  let r₂ : ℚ := (((l : ℤ) - μ : ℤ) - d) / 2
  have hα₁ : α₁ = (r₁ : ℂ) := by simp only [r₁]; push_cast; linear_combination (hsum + hd) / 2
  have hα₂ : α₂ = (r₂ : ℂ) := by simp only [r₂]; push_cast; linear_combination (hsum - hd) / 2
  have hr₁ : aeval r₁ (dsrgQuadPoly t l μ) = 0 := by
    apply Rat.cast_injective (α := ℂ)
    have h1 : α₁ ^ 2 - ((l : ℂ) - μ) * α₁ - ((t : ℂ) - μ) = 0 := by
      linear_combination α₁ * hsum - hprod
    rw [hα₁] at h1; simpa [dsrgQuadPoly_def] using h1
  have hr₂ : aeval r₂ (dsrgQuadPoly t l μ) = 0 := by
    apply Rat.cast_injective (α := ℂ)
    have h2 : α₂ ^ 2 - ((l : ℂ) - μ) * α₂ - ((t : ℂ) - μ) = 0 := by
      linear_combination α₂ * hsum - hprod
    rw [hα₂] at h2; simpa [dsrgQuadPoly_def] using h2
  obtain ⟨ρ, hρ, _⟩ := exists_integer_of_is_root_of_monic (dsrgQuadPoly_monic t l μ) hr₁
  obtain ⟨σ, hσ, _⟩ := exists_integer_of_is_root_of_monic (dsrgQuadPoly_monic t l μ) hr₂
  exact ⟨ρ, σ, by rw [hα₁, hρ]; norm_cast, by rw [hα₂, hσ]; norm_cast⟩

end AnnihilatingAndSpectrum

/-! ### 2. Tournament Characterization (`t = 0`) and Unconditional Proper Complementation -/

section TournamentAndProperCompl

/-- **Parameters of a `t = 0, k > 0` DSRG**: any nonempty `(v, k, 0, l, μ)`-DSRG with `0 < k`
satisfies `2 * k = v - 1`, `μ = l + 1`, `k = l + μ`, and `Odd k`. -/
theorem IsDSRGWith.params_of_t_eq_zero {V : Type*} [Fintype V] [Nonempty V] {D : _root_.Digraph V}
    {v k l μ : ℕ} (h : IsDSRGWith D v k 0 l μ) (hk : 0 < k) :
    2 * k = v - 1 ∧ μ = l + 1 ∧ k = l + μ ∧ Odd k := by
  classical
  have hμ : 0 < μ := h.mu_pos_of_t_lt_k hk
  have h2k : 2 * k ≤ v - 1 := by simpa using h.two_mul_k_sub_t_le
  obtain ⟨α₁, α₂, m₁, m₂, hsum, hprod, hm, _, htr⟩ := exists_complex_spectrum_of_isDSRGWith h
  by_cases hmeq : m₁ = m₂
  · subst hmeq
    have htrZ : 2 * (k : ℤ) + (2 * (m₁ : ℤ)) * ((l : ℤ) - μ) = 0 := by
      have hC : (2 * (k : ℂ) + (2 * (m₁ : ℂ)) * ((l : ℂ) - μ)) = 0 := by
        linear_combination 2 * htr - (2 * (m₁ : ℂ)) * hsum
      exact_mod_cast hC
    have hk_eq : (k : ℤ) = (m₁ : ℤ) * ((μ : ℤ) - l) := by linarith
    have _hm1_ge : k ≤ m₁ := by omega
    have hdiff_pos : 0 < (μ : ℤ) - l := by nlinarith
    have hdiff_le : (μ : ℤ) - l ≤ 1 := by nlinarith
    have hμl : μ = l + 1 := by omega
    have hkm : k = m₁ := by nlinarith
    have h2kv : 2 * k = v - 1 := by omega
    have hksq := h.k_sq_eq
    rw [show v - 1 - k = k by omega, zero_add] at hksq
    have hklμ : k = l + μ := Nat.eq_of_mul_eq_mul_left hk (by nlinarith)
    exact ⟨h2kv, hμl, hklμ, ⟨l, by omega⟩⟩
  · exfalso
    obtain ⟨ρ, σ, rfl, rfl⟩ := int_roots_of_mult_ne hsum hprod hm htr hmeq
    have hprodZ : ρ * σ = (μ : ℤ) := by exact_mod_cast (by simpa using hprod : (ρ : ℂ) * σ = μ)
    have htrZ : (k : ℤ) + (m₁ : ℤ) * ρ + (m₂ : ℤ) * σ = 0 := by exact_mod_cast htr
    have hρ_neg : ρ ≤ -1 := by
      by_contra hge
      have hρ_pos : 1 ≤ ρ := by
        have : ρ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprodZ; omega
        omega
      have : 1 ≤ σ := by nlinarith
      nlinarith
    have hσ_neg : σ ≤ -1 := by nlinarith
    have hk_ge : (v - 1 : ℕ) ≤ k := by
      have : ((v - 1 : ℕ) : ℤ) ≤ k := by rw [← hm]; push_cast; nlinarith
      exact_mod_cast this
    omega

/-- **Tournament characterization (`t = 0`)**: every `(v, k, 0, l, μ)`-DSRG with `0 < k` is a
tournament. -/
theorem IsDSRGWith.isTournament_of_t_eq_zero {V : Type*} [Fintype V] {D : _root_.Digraph V}
    {v k l μ : ℕ} (h : IsDSRGWith D v k 0 l μ) (hk : 0 < k) : D.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨h.isLoopless, fun u w huw ↦ ?_⟩
  have : Nonempty V := ⟨u⟩; have ⟨h2k, _, _, _⟩ := h.params_of_t_eq_zero hk
  have hor : D.IsOriented := h.isOriented_of_t_eq_zero rfl
  refine ⟨hor.not_adj_symm, fun hna ↦ ?_⟩
  have hdisj : Disjoint (D.outNeighborSet u) (D.inNeighborSet u) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hor h1 h2
  have hsub : D.outNeighborSet u ∪ D.inNeighborSet u ⊆ ({u} : Set V)ᶜ := fun z hz hzu ↦ by
    rw [Set.mem_singleton_iff.mp hzu] at hz
    exact hz.elim (h.isLoopless.not_adj_self u) (h.isLoopless.not_adj_self u)
  have hcard_union : (D.outNeighborSet u ∪ D.inNeighborSet u).ncard = v - 1 := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      h.ncard_outNeighborSet_eq u, h.ncard_inNeighborSet_eq u]; omega
  have hcard_compl : ({u} : Set V)ᶜ.ncard = v - 1 := by
    have hu := Set.ncard_union_eq (disjoint_compl_left : Disjoint ({u} : Set V)ᶜ {u})
      (Set.toFinite _) (Set.toFinite _)
    rw [Set.compl_union_self, Set.ncard_univ, Nat.card_eq_fintype_card, h.card_eq,
      Set.ncard_singleton] at hu; omega
  have heq : D.outNeighborSet u ∪ D.inNeighborSet u = ({u} : Set V)ᶜ :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have hw_mem : w ∈ D.outNeighborSet u ∪ D.inNeighborSet u := by rw [heq]; simpa using huw.symm
  exact hw_mem.resolve_right hna

/-- **Unconditional proper complementation**: the loopless complement of any nonempty proper DSRG
is unconditionally a proper DSRG. -/
theorem IsProperDSRGWith.looplessCompl {V : Type*} [Fintype V] [Nonempty V] {D : _root_.Digraph V}
    {v k t l μ : ℕ} (h : IsProperDSRGWith D v k t l μ) :
    IsProperDSRGWith (PaperLib.Digraph.looplessCompl D) v (v - k - 1) (v + t - 2 * k - 1)
      (v + μ - 2 * k - 2) (v + l - 2 * k) := by
  have hcompl := h.isDSRGWith.looplessCompl; have hkv := h.lt_pred_card
  have hsub := h.isDSRGWith.two_mul_k_sub_t_le; have htk := h.t_lt_k
  have ht_pos : 0 < v + t - 2 * k - 1 := by
    by_contra h0
    have ht0 : v + t - 2 * k - 1 = 0 := Nat.eq_zero_of_not_pos h0
    rw [ht0] at hcompl; have ⟨h2k', _, _, _⟩ := hcompl.params_of_t_eq_zero (by omega)
    have := h.t_pos; omega
  exact ⟨hcompl, ht_pos, by omega⟩

/-- On a nonempty finite vertex set, a loopless digraph is a proper DSRG if and only if its
loopless complement is a proper DSRG. -/
theorem isProperDSRG_looplessCompl_iff {V : Type*} [Fintype V] [Nonempty V] {D : _root_.Digraph V}
    (hloop : D.IsLoopless) : IsProperDSRG (looplessCompl D) ↔ IsProperDSRG D :=
  ⟨fun ⟨_, _, _, _, _, h⟩ ↦ looplessCompl_looplessCompl hloop ▸ h.looplessCompl.isProperDSRG,
    fun ⟨_, _, _, _, _, h⟩ ↦ h.looplessCompl.isProperDSRG⟩

/-- **WLOG `2 * k < v` reduction**: for any nonempty proper DSRG `D`, either `D` itself or its
loopless complement `looplessCompl D` is a proper DSRG on `V` with `2 * k' < v`. -/
theorem IsProperDSRGWith.exists_two_mul_k_lt {V : Type*} [Fintype V] [Nonempty V]
    {D : _root_.Digraph V} {v k t l μ : ℕ} (h : IsProperDSRGWith D v k t l μ) :
    ∃ (D' : _root_.Digraph V) (k' t' l' μ' : ℕ),
      IsProperDSRGWith D' v k' t' l' μ' ∧ 2 * k' < v ∧
        (D' = D ∨ D' = PaperLib.Digraph.looplessCompl D) := by
  rcases h.isDSRGWith.two_mul_k_lt_or_compl with hlt | hlt
  · exact ⟨D, k, t, l, μ, h, hlt, .inl rfl⟩
  · exact ⟨PaperLib.Digraph.looplessCompl D, v - k - 1, v + t - 2 * k - 1, v + μ - 2 * k - 2,
      v + l - 2 * k, h.looplessCompl, hlt, .inr rfl⟩
end TournamentAndProperCompl

/-! ### 3. Duval's Eigenvalue Integrality and Prime-Order Nonexistence -/

section DuvalSpectrumAndPrime

/-- **Duval's Eigenvalue Integrality and Multiplicity Theorem (Duval 1988)**: every nonempty proper
`(v, k, t, l, μ)`-DSRG has strictly ordered integer non-principal eigenvalues `σ < ρ < k` with
`|ρ|, |σ| ≤ k`, positive multiplicities `mρ + mσ = v - 1`, integral characteristic polynomial
`(X - k) (X - ρ)^mρ (X - σ)^mσ`, `(k - ρ)(k - σ) = v * μ`, and square discriminant
`((l - μ)^2 + 4(t - μ)) = (ρ - σ)^2`. -/
theorem IsProperDSRGWith.exists_int_eigenvalues {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {D : _root_.Digraph V} {v k t l μ : ℕ} (h : IsProperDSRGWith D v k t l μ) :
    ∃ (ρ σ : ℤ) (mρ mσ : ℕ),
      σ < ρ ∧ ρ + σ = (l : ℤ) - μ ∧ ρ * σ = (μ : ℤ) - t ∧
      mρ + mσ = v - 1 ∧ 0 < mρ ∧ 0 < mσ ∧
      (k : ℤ) + (mρ : ℤ) * ρ + (mσ : ℤ) * σ = 0 ∧
      ((k : ℤ) - ρ) * ((k : ℤ) - σ) = (v : ℤ) * μ ∧
      |ρ| ≤ k ∧ |σ| ≤ k ∧ ρ < k ∧ σ < k ∧
      ((l : ℤ) - μ) ^ 2 + 4 * ((t : ℤ) - μ) = (ρ - σ) ^ 2 ∧
      (adjMatrix D ℤ).charpoly = (X - C (k : ℤ)) * (X - C ρ) ^ mρ * (X - C σ) ^ mσ := by
  have hD := h.isDSRGWith; have hk_pos := h.k_pos; have hkv := h.lt_pred_card
  have hμ_pos := h.mu_pos
  obtain ⟨α₁, α₂, m₁, m₂, hsum, hprod, hm, hcharC, htr⟩ :=
    exists_complex_spectrum_of_isDSRGWith hD
  have hmeq : m₁ ≠ m₂ := by
    rintro rfl
    have htrZ : 2 * (k : ℤ) + (2 * (m₁ : ℤ)) * ((l : ℤ) - μ) = 0 := by
      have hC : (2 * (k : ℂ) + (2 * (m₁ : ℂ)) * ((l : ℂ) - μ)) = 0 := by
        linear_combination 2 * htr - (2 * (m₁ : ℂ)) * hsum
      exact_mod_cast hC
    have hk_eq : (k : ℤ) = (m₁ : ℤ) * ((μ : ℤ) - l) := by linarith
    have hm1_pos : 0 < m₁ := by omega
    have hdiff_pos : 0 < (μ : ℤ) - l := by nlinarith
    have hdiff_lt : (μ : ℤ) - l < 2 := by nlinarith
    have hkm : k = m₁ := by nlinarith
    have hksq := hD.k_sq_eq; rw [show v - 1 - k = k by omega] at hksq
    have hkdvd : k ∣ t := ⟨k - l - μ, by
      have h2 : l + μ ≤ k := Nat.le_of_mul_le_mul_left (by nlinarith) hk_pos
      have h3 : k * (k - l - μ) + k * l + k * μ = k ^ 2 := by
        calc k * (k - l - μ) + k * l + k * μ = k * ((k - l - μ) + l + μ) := by ring
          _ = k * k := by congr 1; omega
          _ = k ^ 2 := (sq k).symm
      omega⟩
    exact absurd h.t_lt_k (not_lt.mpr (Nat.le_of_dvd h.t_pos hkdvd))
  obtain ⟨ρ₀, σ₀, rfl, rfl⟩ := int_roots_of_mult_ne hsum hprod hm htr hmeq
  have hsumZ : ρ₀ + σ₀ = (l : ℤ) - μ := by exact_mod_cast hsum
  have hprodZ : ρ₀ * σ₀ = (μ : ℤ) - t := by exact_mod_cast hprod
  have htrZ : (k : ℤ) + (m₁ : ℤ) * ρ₀ + (m₂ : ℤ) * σ₀ = 0 := by exact_mod_cast htr
  have hne : ρ₀ ≠ σ₀ := by
    rintro rfl
    have h1 : (k : ℤ) + ((v - 1 : ℕ) : ℤ) * ρ₀ = 0 := by rw [← hm]; push_cast; linarith
    exact absurd hkv (not_lt.mpr (Nat.le_of_dvd hk_pos
      (Int.natCast_dvd_natCast.mp ⟨-ρ₀, by linarith⟩)))
  have hordered : ∃ (ρ σ : ℤ) (mρ mσ : ℕ),
      σ < ρ ∧ ρ + σ = (l : ℤ) - μ ∧ ρ * σ = (μ : ℤ) - t ∧ mρ + mσ = v - 1 ∧
      (k : ℤ) + (mρ : ℤ) * ρ + (mσ : ℤ) * σ = 0 ∧
      (adjMatrix D ℂ).charpoly =
        (X - C (k : ℂ)) * (X - C (ρ : ℂ)) ^ mρ * (X - C (σ : ℂ)) ^ mσ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨σ₀, ρ₀, m₂, m₁, hlt, by linarith, by linarith, by omega, by linarith,
        by rw [hcharC, mul_assoc, mul_comm ((X - C (ρ₀ : ℂ)) ^ m₁), ← mul_assoc]⟩
    · exact ⟨ρ₀, σ₀, m₁, m₂, hgt, hsumZ, hprodZ, hm, htrZ, hcharC⟩
  obtain ⟨ρ, σ, mρ, mσ, hσρ, hsum', hprod', hm', htr', hcharC'⟩ := hordered
  have hmρ_pos : 0 < mρ := by
    by_contra h0
    have hm0 : mρ = 0 := Nat.eq_zero_of_not_pos h0; have hmσ_eq : mσ = v - 1 := by omega
    rw [hm0, hmσ_eq] at htr'
    exact absurd hkv (not_lt.mpr (Nat.le_of_dvd hk_pos
      (Int.natCast_dvd_natCast.mp ⟨-σ, by push_cast at htr' ⊢; linarith⟩)))
  have hmσ_pos : 0 < mσ := by
    by_contra h0
    have hm0 : mσ = 0 := Nat.eq_zero_of_not_pos h0; have hmρ_eq : mρ = v - 1 := by omega
    rw [hm0, hmρ_eq] at htr'
    exact absurd hkv (not_lt.mpr (Nat.le_of_dvd hk_pos
      (Int.natCast_dvd_natCast.mp ⟨-ρ, by push_cast at htr' ⊢; linarith⟩)))
  have hprod_k : ((k : ℤ) - ρ) * ((k : ℤ) - σ) = (v : ℤ) * μ := by
    have hev := hD.eval_dsrgQuadPoly_k; rw [dsrgQuadPoly_eval] at hev
    linear_combination hev - (k : ℤ) * hsum' + hprod'
  have hrootρ : (adjMatrix D ℂ).charpoly.IsRoot (ρ : ℂ) := by
    simp [Polynomial.IsRoot, hcharC', zero_pow (Nat.ne_of_gt hmρ_pos)]
  have hrootσ : (adjMatrix D ℂ).charpoly.IsRoot (σ : ℂ) := by
    simp [Polynomial.IsRoot, hcharC', zero_pow (Nat.ne_of_gt hmσ_pos)]
  have hρ_abs : |ρ| ≤ (k : ℤ) := by
    have hR : |(ρ : ℝ)| ≤ (k : ℝ) := by
      simpa [Complex.norm_intCast] using
        IsRegularOfDegree.norm_le_of_isRoot_charpoly hD.isRegularOfDegree hrootρ
    exact_mod_cast hR
  have hσ_abs : |σ| ≤ (k : ℤ) := by
    have hR : |(σ : ℝ)| ≤ (k : ℝ) := by
      simpa [Complex.norm_intCast] using
        IsRegularOfDegree.norm_le_of_isRoot_charpoly hD.isRegularOfDegree hrootσ
    exact_mod_cast hR
  have hvμ_pos : (0 : ℤ) < (v : ℤ) * μ := by exact_mod_cast Nat.mul_pos hD.v_pos hμ_pos
  have hρ_lt : ρ < k := lt_of_le_of_ne ((le_abs_self ρ).trans hρ_abs) fun heq ↦ by
    rw [heq, sub_self, zero_mul] at hprod_k; omega
  have hσ_lt : σ < k := lt_of_le_of_ne ((le_abs_self σ).trans hσ_abs) fun heq ↦ by
    rw [heq, sub_self, mul_zero] at hprod_k; omega
  have hdisc : ((l : ℤ) - μ) ^ 2 + 4 * ((t : ℤ) - μ) = (ρ - σ) ^ 2 := by
    rw [← hsum']; linear_combination 4 * hprod'
  have hcharZ : (adjMatrix D ℤ).charpoly = (X - C (k : ℤ)) * (X - C ρ) ^ mρ * (X - C σ) ^ mσ := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    have hmapA : (adjMatrix D ℤ).charpoly.map (Int.castRingHom ℂ) = (adjMatrix D ℂ).charpoly := by
      rw [← Matrix.charpoly_map]; congr 1; ext x y
      by_cases hadj : D.Adj x y
      · simp [Matrix.map_apply, adjMatrix_apply_of_adj hadj]
      · simp [Matrix.map_apply, adjMatrix_apply_of_not_adj hadj]
    rw [hmapA, hcharC']; simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
  exact ⟨ρ, σ, mρ, mσ, hσρ, hsum', hprod', hm', hmρ_pos, hmσ_pos, htr', hprod_k, hρ_abs, hσ_abs,
    hρ_lt, hσ_lt, hdisc, hcharZ⟩

/-- **Duval's Prime-Order Nonexistence Theorem**: no proper DSRG has prime order `v`. -/
theorem IsProperDSRGWith.not_prime_v {V : Type*} [Fintype V] {D : _root_.Digraph V}
    {v k t l μ : ℕ} (h : IsProperDSRGWith D v k t l μ) : ¬ Nat.Prime v := by
  classical
  intro hv; have : Nonempty V := h.isDSRGWith.nonempty_of_pos hv.pos
  obtain ⟨D', k', t', l', μ', h', h2k', _⟩ := h.exists_two_mul_k_lt
  obtain ⟨ρ, σ, _, _, _, _, _, _, _, _, _, hprod, hρ_abs, hσ_abs, hρ_lt, hσ_lt, _, _⟩ :=
    h'.exists_int_eigenvalues
  set a : ℕ := ((k' : ℤ) - ρ).toNat; set b : ℕ := ((k' : ℤ) - σ).toNat
  have ha_eq : (a : ℤ) = (k' : ℤ) - ρ := Int.toNat_of_nonneg (by omega)
  have hb_eq : (b : ℤ) = (k' : ℤ) - σ := Int.toNat_of_nonneg (by omega)
  have ha_lt : a < v := by have := neg_le_of_abs_le hρ_abs; omega
  have hb_lt : b < v := by have := neg_le_of_abs_le hσ_abs; omega
  have hab : a * b = v * μ' := by
    have : ((a * b : ℕ) : ℤ) = ((v * μ' : ℕ) : ℤ) := by push_cast; rw [ha_eq, hb_eq, hprod]
    exact_mod_cast this
  rcases hv.dvd_mul.mp ⟨μ', hab⟩ with hda | hdb
  · exact absurd ha_lt (not_lt.mpr (Nat.le_of_dvd (by omega) hda))
  · exact absurd hb_lt (not_lt.mpr (Nat.le_of_dvd (by omega) hdb))

/-- No proper DSRG exists on a finite vertex set of prime cardinality. -/
theorem IsProperDSRG.not_prime_card {V : Type*} [Fintype V] {D : _root_.Digraph V}
    (h : IsProperDSRG D) : ¬ Nat.Prime (Fintype.card V) := by
  obtain ⟨_, _, _, _, _, h'⟩ := h; rw [h'.isDSRGWith.card_eq]; exact h'.not_prime_v
end DuvalSpectrumAndPrime

/-! ### 4. Normal-Matrix and Abelian-Cayley Obstruction -/

section NormalAndAbelianCayley

/-- **No normal proper DSRG**: the complex adjacency matrix of any nonempty proper DSRG is never
normal (`¬ IsStarNormal (adjMatrix D ℂ)`). -/
theorem IsProperDSRGWith.not_isStarNormal_adjMatrix {V : Type*} [Fintype V] [Nonempty V]
    {D : _root_.Digraph V} {v k t l μ : ℕ} (h : IsProperDSRGWith D v k t l μ) :
    ¬ IsStarNormal (adjMatrix D ℂ) := by
  classical
  intro hnorm
  obtain ⟨U, hU, d, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (adjMatrix D ℂ)
  obtain ⟨ρ, σ, _, _, _, hsum, hprod, _, _, _, _, _, _, _, _, _, _, _⟩ := h.exists_int_eigenvalues
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hstar_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hA_eq : adjMatrix D ℂ = U * Matrix.diagonal d * star U := by
    calc adjMatrix D ℂ = (U * star U) * adjMatrix D ℂ * (U * star U) := by
          rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * adjMatrix D ℂ * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * star U := by rw [hdiag]
  have hquad_fac : dsrgQuadPoly t l μ = (X - C ρ) * (X - C σ) := by
    rw [dsrgQuadPoly_def, ← hsum, show (t : ℤ) - μ = -(ρ * σ) by omega, map_add, map_neg,
      map_mul]; ring
  let P : ℤ[X] := (X - C (k : ℤ)) * (X - C ρ) * (X - C σ)
  have hann : aeval (adjMatrix D ℂ) P = 0 := by
    change aeval (adjMatrix D ℂ) ((X - C (k : ℤ)) * (X - C ρ) * (X - C σ)) = 0
    rw [mul_assoc, ← hquad_fac]; exact h.isDSRGWith.aeval_adjMatrix_annihilating ℂ
  have hconj : ∀ p : ℤ[X],
      aeval (Matrix.diagonal d) p = star U * aeval (adjMatrix D ℂ) p * U := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
    | monomial n a =>
      have hpow : ∀ m : ℕ, Matrix.diagonal d ^ m = star U * (adjMatrix D ℂ ^ m) * U := by
        intro m; induction m with
        | zero => simp [hstar_mul]
        | succ m hm =>
          rw [pow_succ, pow_succ, hm, ← hdiag]
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U (star U), hU_mul, Matrix.one_mul]
      rw [aeval_monomial, aeval_monomial, algebraMap_int_matrix, smul_mul_assoc, Matrix.one_mul,
        smul_mul_assoc, Matrix.one_mul, hpow n, Matrix.mul_smul, Matrix.smul_mul]
  have hann_d : aeval (Matrix.diagonal d) P = 0 := by
    rw [hconj, hann, Matrix.mul_zero, Matrix.zero_mul]
  have hd_real : ∀ x : V, star (d x) = d x := fun x ↦ by
    have heig : Matrix.diagonal d *ᵥ Pi.single x (1 : ℂ) = d x • Pi.single x (1 : ℂ) := by
      ext y; by_cases hy : y = x <;> simp [Matrix.mulVec_diagonal, hy]
    have h0 : ((P.map (Int.castRingHom ℂ)).eval (d x)) • Pi.single x (1 : ℂ) = 0 := by
      rw [← aeval_mulVec_of_mulVec_eq_smul _ heig P, hann_d, Matrix.zero_mulVec]
    have hprod0 : (d x - (k : ℂ)) * (d x - (ρ : ℂ)) * (d x - (σ : ℂ)) = 0 := by
      have hx := congr_fun h0 x; simpa [P] using hx
    rcases mul_eq_zero.mp hprod0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rw [sub_eq_zero.mp h1]; simp
      · rw [sub_eq_zero.mp h2]; simp
    · rw [sub_eq_zero.mp h3]; simp
  have hstar_diag : star (Matrix.diagonal d) = Matrix.diagonal d := by
    ext x y; by_cases hxy : x = y
    · subst hxy; simp [hd_real]
    · simp [Matrix.star_apply, Matrix.diagonal_apply_ne _ hxy,
        Matrix.diagonal_apply_ne _ (Ne.symm hxy)]
  have hstarA : star (adjMatrix D ℂ) = adjMatrix D ℂ := by
    conv_lhs => rw [hA_eq]
    rw [star_mul, star_mul, star_star, hstar_diag, ← Matrix.mul_assoc, ← hA_eq]
  have hsymm : D.IsSymmetric := fun x y hxy ↦ by
    have h1 := congr_fun (congr_fun hstarA y) x
    change star (adjMatrix D ℂ x y) = adjMatrix D ℂ y x at h1
    rw [adjMatrix_apply_of_adj hxy, star_one] at h1
    by_contra hna; rw [adjMatrix_apply_of_not_adj hna] at h1; exact one_ne_zero h1
  exact absurd (h.isDSRGWith.t_eq_k_iff_isSymmetric.mpr hsymm) (Nat.ne_of_lt h.t_lt_k)

/-- Explicit matrix form of `IsProperDSRGWith.not_isStarNormal_adjMatrix`: `A * Aᴴ ≠ Aᴴ * A`. -/
theorem IsProperDSRGWith.adjMatrix_mul_conjTranspose_ne {V : Type*} [Fintype V] [Nonempty V]
    {D : _root_.Digraph V} {v k t l μ : ℕ} (h : IsProperDSRGWith D v k t l μ) :
    adjMatrix D ℂ * (adjMatrix D ℂ)ᴴ ≠ (adjMatrix D ℂ)ᴴ * adjMatrix D ℂ := fun heq ↦
  h.not_isStarNormal_adjMatrix ⟨heq.symm⟩

/-- The complex adjacency matrix of any Cayley digraph on a finite commutative group is normal. -/
theorem isStarNormal_adjMatrix_cayley_of_isMulCommutative {G : Type*} [Fintype G] [Group G]
    [IsMulCommutative G] (S : Set G) : IsStarNormal (adjMatrix (cayley G S) ℂ) := by
  classical
  refine ⟨?_⟩
  change (adjMatrix (cayley G S) ℂ)ᴴ * adjMatrix (cayley G S) ℂ =
    adjMatrix (cayley G S) ℂ * (adjMatrix (cayley G S) ℂ)ᴴ
  ext x y; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hreal : ∀ u w : G, star (adjMatrix (cayley G S) ℂ u w) = adjMatrix (cayley G S) ℂ u w :=
    fun u w ↦ by by_cases _hadj : (cayley G S).Adj u w <;> simp [adjMatrix_apply]
  simp_rw [hreal]
  let φ : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft (x * y))
  refine Fintype.sum_equiv φ _ _ fun z ↦ ?_
  have h1 : x⁻¹ * φ z = z⁻¹ * y := by
    change x⁻¹ * (x * y * z⁻¹) = z⁻¹ * y; rw [← mul_assoc, inv_mul_cancel_left, mul_comm' y z⁻¹]
  have h2 : y⁻¹ * φ z = z⁻¹ * x := by
    change y⁻¹ * (x * y * z⁻¹) = z⁻¹ * x
    rw [mul_comm' x y, ← mul_assoc, inv_mul_cancel_left, mul_comm' x z⁻¹]
  have ha1 : adjMatrix (cayley G S) ℂ x (φ z) = adjMatrix (cayley G S) ℂ z y := by
    simp only [adjMatrix_apply, cayley_adj, h1]
  have ha2 : adjMatrix (cayley G S) ℂ y (φ z) = adjMatrix (cayley G S) ℂ z x := by
    simp only [adjMatrix_apply, cayley_adj, h2]
  rw [ha1, ha2, mul_comm]

/-- The complex adjacency matrix of any Cayley digraph on a finite `CommGroup` is normal. -/
theorem isStarNormal_adjMatrix_cayley_of_commGroup {G : Type*} [Fintype G] [CommGroup G]
    (S : Set G) : IsStarNormal (adjMatrix (cayley G S) ℂ) := by
  let _ : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  exact isStarNormal_adjMatrix_cayley_of_isMulCommutative S

/-- **No abelian-Cayley proper DSRG** (`IsMulCommutative` form): no Cayley digraph on a finite
commutative group is a proper DSRG. -/
theorem not_isProperDSRG_cayley_of_isMulCommutative {G : Type*} [Fintype G] [Group G]
    [IsMulCommutative G] (S : Set G) : ¬ IsProperDSRG (cayley G S) := fun ⟨_, _, _, _, _, h⟩ ↦
  h.not_isStarNormal_adjMatrix (isStarNormal_adjMatrix_cayley_of_isMulCommutative S)

/-- **No abelian-Cayley proper DSRG** (`CommGroup` form): no Cayley digraph on a finite abelian
group is a proper DSRG. -/
theorem not_isProperDSRG_cayley_of_commGroup {G : Type*} [Fintype G] [CommGroup G] (S : Set G) :
    ¬ IsProperDSRG (cayley G S) := by
  let _ : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  exact not_isProperDSRG_cayley_of_isMulCommutative S
end NormalAndAbelianCayley

/-! ### 5. Small-Order Nonexistence and Boundary Witnesses -/

section SmallOrderAndWitnesses

/-- Every nonempty proper DSRG has at least `6` vertices (sharp: `PaperLib.Digraph.dsrgSix` has
`v = 6`). -/
theorem IsProperDSRGWith.six_le_v {V : Type*} [Fintype V] [Nonempty V] {D : _root_.Digraph V}
    {v k t l μ : ℕ} (h : IsProperDSRGWith D v k t l μ) : 6 ≤ v := by
  have hk2 : 2 ≤ k := by have := h.t_pos; have := h.t_lt_k; omega
  have hcompl := h.looplessCompl
  have hk'2 : 2 ≤ v - k - 1 := by have := hcompl.t_pos; have := hcompl.t_lt_k; omega
  have hv_ne5 : v ≠ 5 := fun h5 ↦ h.not_prime_v (h5 ▸ by decide)
  omega

/-- Every proper DSRG on a nonempty finite vertex set has cardinality at least `6`. -/
theorem IsProperDSRG.six_le_card {V : Type*} [Fintype V] [Nonempty V] {D : _root_.Digraph V}
    (h : IsProperDSRG D) : 6 ≤ Fintype.card V := by
  obtain ⟨_, _, _, _, _, h'⟩ := h; rw [h'.isDSRGWith.card_eq]; exact h'.six_le_v

/-- No proper DSRG has `v = 7` vertices. -/
theorem IsProperDSRGWith.v_ne_seven {V : Type*} [Fintype V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsProperDSRGWith D v k t l μ) : v ≠ 7 := fun h7 ↦ h.not_prime_v (h7 ▸ by decide)

/-- No proper DSRG has `v = 9` vertices (purely from Duval's integrality conditions). -/
theorem IsProperDSRGWith.v_ne_nine {V : Type*} [Fintype V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsProperDSRGWith D v k t l μ) : v ≠ 9 := by
  classical
  rintro rfl; have : Nonempty V := h.isDSRGWith.nonempty_of_pos (by decide)
  obtain ⟨D', k', t', l', μ', h', h2k', _⟩ := h.exists_two_mul_k_lt
  obtain ⟨ρ, σ, _, _, hσρ, hsum, hprod, _, _, _, _, hprod_k, _, hσ_abs, hρ_lt, _, _, _⟩ :=
    h'.exists_int_eigenvalues
  set a : ℕ := ((k' : ℤ) - ρ).toNat; set b : ℕ := ((k' : ℤ) - σ).toNat
  have ha_eq : (a : ℤ) = (k' : ℤ) - ρ := Int.toNat_of_nonneg (by omega)
  have hb_eq : (b : ℤ) = (k' : ℤ) - σ := Int.toNat_of_nonneg (by omega)
  have ha_lt_b : a < b := by omega
  have ha_pos : 0 < a := by omega
  have hb_le : b ≤ 2 * k' := by have := neg_le_of_abs_le hσ_abs; omega
  have hab : a * b = 9 * μ' := by
    have : ((a * b : ℕ) : ℤ) = ((9 * μ' : ℕ) : ℤ) := by
      push_cast; rw [ha_eq, hb_eq, hprod_k]; norm_num
    exact_mod_cast this
  have h3a : 3 ∣ a := by
    by_contra hna
    have hcop : Nat.Coprime 9 a :=
      (show Nat.Coprime 3 a from Nat.prime_three.coprime_iff_not_dvd.mpr hna).pow_left 2
    have := Nat.le_of_dvd (by omega : 0 < b) (hcop.dvd_of_dvd_mul_left ⟨μ', hab⟩); omega
  have h3b : 3 ∣ b := by
    by_contra hnb
    have hcop : Nat.Coprime 9 b :=
      (show Nat.Coprime 3 b from Nat.prime_three.coprime_iff_not_dvd.mpr hnb).pow_left 2
    have := Nat.le_of_dvd ha_pos (hcop.dvd_of_dvd_mul_right ⟨μ', hab⟩); omega
  have ha_val : a = 3 := by omega
  have hb_val : b = 6 := by omega
  have hμ_val : μ' = 2 := by rw [ha_val, hb_val] at hab; omega
  have hρ_val : ρ = (k' : ℤ) - 3 := by omega
  have hσ_val : σ = (k' : ℤ) - 6 := by omega
  have ht_lt := h'.t_lt_k; have ht_pos := h'.t_pos
  have hk_ge3 : 3 ≤ k' := by omega
  have hk_le4 : k' ≤ 4 := by omega
  interval_cases k'
  · omega
  · rw [hρ_val, hσ_val, hμ_val] at hprod; norm_num at hprod; omega

/-- No proper DSRG exists on a finite vertex set of cardinality `9`. -/
theorem IsProperDSRG.card_ne_nine {V : Type*} [Fintype V] {D : _root_.Digraph V}
    (h : IsProperDSRG D) : Fintype.card V ≠ 9 := by
  obtain ⟨_, _, _, _, _, h'⟩ := h; rw [h'.isDSRGWith.card_eq]; exact h'.v_ne_nine

/-- Positive witness for `IsDSRGWith.isTournament_of_t_eq_zero`: `directedCycleThree` is a
tournament. -/
theorem isTournament_directedCycleThree : directedCycleThree.IsTournament :=
  isDSRGWith_directedCycleThree.isTournament_of_t_eq_zero (by decide)

/-- Sharpness witness for the `0 < k` hypothesis of `IsDSRGWith.isTournament_of_t_eq_zero`: the
empty digraph on `Fin 2` is a `(2, 0, 0, 0, 0)`-DSRG that is not a tournament. -/
theorem isDSRGWith_bot_finTwo_not_isTournament :
    IsDSRGWith (⊥ : _root_.Digraph (Fin 2)) 2 0 0 0 0 ∧
      ¬ (⊥ : _root_.Digraph (Fin 2)).IsTournament :=
  ⟨isDSRGWith_bot 0, fun h ↦ by
    rcases h.adj_or_adj (u := (0 : Fin 2)) (v := 1) (by decide) with h01 | h10
    · exact h01
    · exact h10⟩
end SmallOrderAndWitnesses
end PaperLib.Digraph
