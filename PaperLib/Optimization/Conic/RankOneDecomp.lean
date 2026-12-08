module

public import PaperLib.Optimization.Conic.CuttingPlane
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Matrix.PosDef

/-!
# Sturm–Zhang Rank-One Decomposition of Positive Semidefinite Matrices

For real finite-dimensional positive semidefinite matrices `X : Matrix m m ℝ` (`[Fintype m]`), this
module establishes the spectral rank-`r` outer-product factorization, the Sturm–Zhang orthogonal
two-vector rotation preserving sums of rank-one outer products, and the Sturm–Zhang (2003)
rank-one decomposition theorem characterizing zero trace inner products `(G * X).trace = 0` and
`(Gᵀ * X).trace = 0`:

1. **Spectral rank-`r` outer-product factorization**:
   `Matrix.PosSemidef.exists_sum_vecMulVec_eq` factors every `X.PosSemidef` of rank `r = X.rank`
   as `X = ∑ i : Fin X.rank, Matrix.vecMulVec (p i) (p i)`.
2. **Sturm–Zhang orthogonal 2-vector rotation**:
   `Matrix.sturmZhangRotateLeft` and `Matrix.sturmZhangRotateRight`, with `_def` and `@[simp]`
   evaluation APIs, the outer-product sum preservation law
   `Matrix.sturmZhangRotate_vecMulVec_add`, the rotated quadratic form expansion
   `Matrix.sturmZhangRotateLeft_dotProduct_mulVec`, and root existence
   `Matrix.exists_sturmZhangRotateLeft_dotProduct_mulVec_eq_zero` whenever `u ⬝ᵥ G *ᵥ u > 0`
   and `v ⬝ᵥ G *ᵥ v < 0`.
3. **Sturm–Zhang rank-one decomposition theorem**:
   `Matrix.PosSemidef.trace_transpose_mul_eq_zero_iff_exists_vecMulVec` and
   `Matrix.PosSemidef.trace_mul_eq_zero_iff_exists_vecMulVec`, showing for any (not necessarily
   symmetric) `G : Matrix m m ℝ` and `X.PosSemidef` that `(Gᵀ * X).trace = 0` (equivalently
   `(G * X).trace = 0`) if and only if `X` decomposes as a sum of `X.rank` rank-one outer products
   `Matrix.vecMulVec (p i) (p i)` each satisfying `p i ⬝ᵥ G *ᵥ p i = 0`.
4. **Nontrivial `Fin 2` witnesses**:
   a non-diagonal rank-`2` PSD matrix `X` with symmetric indefinite `G` and explicit rank-one
   decomposition (`Matrix.exists_rankOneDecomp_fin_two`), a non-symmetric indefinite `G` witness
   (`Matrix.exists_rankOneDecomp_nonSymm_fin_two`), and a sharpness counterexample showing failure
   when `X` is indefinite (`Matrix.exists_rankOneDecomp_indefinite_counterexample_fin_two`).

## Main declarations

- `Matrix.PosSemidef.exists_sum_vecMulVec_eq`.
- `Matrix.sturmZhangRotateLeft`, `Matrix.sturmZhangRotateLeft_def`,
  `Matrix.sturmZhangRotateLeft_apply`, `Matrix.sturmZhangRotateLeft_zero`,
  `Matrix.sturmZhangRotateLeft_zero_zero`, `Matrix.sturmZhangRotateRight`,
  `Matrix.sturmZhangRotateRight_def`, `Matrix.sturmZhangRotateRight_apply`,
  `Matrix.sturmZhangRotateRight_zero`, `Matrix.sturmZhangRotateRight_zero_zero`,
  `Matrix.sturmZhangRotate_vecMulVec_add`, `Matrix.sturmZhangRotateLeft_dotProduct_mulVec`,
  `Matrix.exists_sturmZhangRotateLeft_dotProduct_mulVec_eq_zero`.
- `Matrix.PosSemidef.trace_transpose_mul_eq_zero_iff_exists_vecMulVec`,
  `Matrix.PosSemidef.trace_mul_eq_zero_iff_exists_vecMulVec`.
- `Matrix.exists_rankOneDecomp_fin_two`, `Matrix.exists_rankOneDecomp_nonSymm_fin_two`,
  `Matrix.exists_rankOneDecomp_indefinite_counterexample_fin_two`.
-/

@[expose] public section

namespace Matrix

/-! ### Spectral rank-`r` outer-product factorization -/

section SpectralFactorization

/-- Every real positive semidefinite matrix `X` of rank `r = X.rank` admits a factorization into a
sum of `X.rank` rank-one symmetric outer products `∑ i : Fin X.rank, Matrix.vecMulVec (p i) (p i)`.
-/
theorem PosSemidef.exists_sum_vecMulVec_eq {m : Type*} [Fintype m] {X : Matrix m m ℝ}
    (hX : X.PosSemidef) :
    ∃ p : Fin X.rank → (m → ℝ), X = ∑ i, Matrix.vecMulVec (p i) (p i) := by
  classical
  let hH : X.IsHermitian := hX.isHermitian
  let e : Fin X.rank ≃ {k : m // hH.eigenvalues k ≠ 0} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hH.rank_eq_card_non_zero_eigs])
  refine ⟨fun i ↦ Real.sqrt (hH.eigenvalues (e i).1) • (hH.eigenvectorBasis (e i).1).ofLp, ?_⟩
  have hspec : X = (hH.eigenvectorUnitary : Matrix m m ℝ) *
      Matrix.diagonal hH.eigenvalues * (hH.eigenvectorUnitary : Matrix m m ℝ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  ext a b
  rw [Matrix.sum_apply]
  conv_lhs => rw [hspec]
  rw [Matrix.mul_apply]
  have hdiag : (∑ k : m,
        ((hH.eigenvectorUnitary : Matrix m m ℝ) * Matrix.diagonal hH.eigenvalues) a k *
          (hH.eigenvectorUnitary : Matrix m m ℝ)ᴴ k b) =
      ∑ k : m,
        (hH.eigenvectorBasis k).ofLp a * hH.eigenvalues k * (hH.eigenvectorBasis k).ofLp b := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [hdiag]
  have hterm : ∀ k : m,
      (hH.eigenvectorBasis k).ofLp a * hH.eigenvalues k * (hH.eigenvectorBasis k).ofLp b =
        if hH.eigenvalues k ≠ 0 then
          (hH.eigenvectorBasis k).ofLp a * hH.eigenvalues k * (hH.eigenvectorBasis k).ofLp b
        else 0 := fun k ↦ by
    by_cases hk : hH.eigenvalues k = 0 <;> simp [hk]
  have hsum : (∑ k : m,
        (hH.eigenvectorBasis k).ofLp a * hH.eigenvalues k * (hH.eigenvectorBasis k).ofLp b) =
      ∑ k : {k : m // hH.eigenvalues k ≠ 0},
        (hH.eigenvectorBasis k.1).ofLp a * hH.eigenvalues k.1 *
          (hH.eigenvectorBasis k.1).ofLp b := by
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.filter (fun k : m ↦ hH.eigenvalues k ≠ 0) Finset.univ)
      (p := fun k : m ↦ hH.eigenvalues k ≠ 0) (fun _ ↦ by simp)
      (fun k ↦ (hH.eigenvectorBasis k).ofLp a * hH.eigenvalues k *
        (hH.eigenvectorBasis k).ofLp b))
  rw [hsum]
  symm
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hsq : Real.sqrt (hH.eigenvalues (e i).1) * Real.sqrt (hH.eigenvalues (e i).1) =
      hH.eigenvalues (e i).1 :=
    Real.mul_self_sqrt (hX.eigenvalues_nonneg (e i).1)
  calc Real.sqrt (hH.eigenvalues (e i).1) * (hH.eigenvectorBasis (e i).1).ofLp a *
        (Real.sqrt (hH.eigenvalues (e i).1) * (hH.eigenvectorBasis (e i).1).ofLp b)
      = (hH.eigenvectorBasis (e i).1).ofLp a *
          (Real.sqrt (hH.eigenvalues (e i).1) * Real.sqrt (hH.eigenvalues (e i).1)) *
          (hH.eigenvectorBasis (e i).1).ofLp b := by ring
    _ = (hH.eigenvectorBasis (e i).1).ofLp a * hH.eigenvalues (e i).1 *
          (hH.eigenvectorBasis (e i).1).ofLp b := by rw [hsq]

end SpectralFactorization

/-! ### Sturm–Zhang orthogonal 2-vector rotation -/

section SturmZhangRotation

variable {m : Type*}

/-- Left component `(t^2 + 1)^(-1/2) • (t • u + v)` of the Sturm–Zhang orthogonal 2-vector
rotation of `(u, v)` at parameter `t : ℝ`. -/
noncomputable def sturmZhangRotateLeft (u v : m → ℝ) (t : ℝ) : m → ℝ :=
  (Real.sqrt (t ^ 2 + 1))⁻¹ • (t • u + v)

/-- Right component `(t^2 + 1)^(-1/2) • (u - t • v)` of the Sturm–Zhang orthogonal 2-vector
rotation of `(u, v)` at parameter `t : ℝ`. -/
noncomputable def sturmZhangRotateRight (u v : m → ℝ) (t : ℝ) : m → ℝ :=
  (Real.sqrt (t ^ 2 + 1))⁻¹ • (u - t • v)

/-- Definitional formula for `Matrix.sturmZhangRotateLeft`. -/
lemma sturmZhangRotateLeft_def (u v : m → ℝ) (t : ℝ) :
    sturmZhangRotateLeft u v t = (Real.sqrt (t ^ 2 + 1))⁻¹ • (t • u + v) := rfl

/-- Definitional formula for `Matrix.sturmZhangRotateRight`. -/
lemma sturmZhangRotateRight_def (u v : m → ℝ) (t : ℝ) :
    sturmZhangRotateRight u v t = (Real.sqrt (t ^ 2 + 1))⁻¹ • (u - t • v) := rfl

/-- Coordinatewise formula for `Matrix.sturmZhangRotateLeft`. -/
@[simp, grind =] lemma sturmZhangRotateLeft_apply (u v : m → ℝ) (t : ℝ) (i : m) :
    sturmZhangRotateLeft u v t i = (Real.sqrt (t ^ 2 + 1))⁻¹ * (t * u i + v i) := rfl

/-- Coordinatewise formula for `Matrix.sturmZhangRotateRight`. -/
@[simp, grind =] lemma sturmZhangRotateRight_apply (u v : m → ℝ) (t : ℝ) (i : m) :
    sturmZhangRotateRight u v t i = (Real.sqrt (t ^ 2 + 1))⁻¹ * (u i - t * v i) := rfl

/-- Evaluating `Matrix.sturmZhangRotateLeft u v` at `t = 0` yields `v`. -/
@[simp] lemma sturmZhangRotateLeft_zero (u v : m → ℝ) :
    sturmZhangRotateLeft u v 0 = v := by
  ext i
  simp [sturmZhangRotateLeft_apply]

/-- Evaluating `Matrix.sturmZhangRotateRight u v` at `t = 0` yields `u`. -/
@[simp] lemma sturmZhangRotateRight_zero (u v : m → ℝ) :
    sturmZhangRotateRight u v 0 = u := by
  ext i
  simp [sturmZhangRotateRight_apply]

/-- `Matrix.sturmZhangRotateLeft` on zero vectors equals `0`. -/
@[simp] lemma sturmZhangRotateLeft_zero_zero (t : ℝ) :
    sturmZhangRotateLeft (0 : m → ℝ) 0 t = 0 := by
  ext i
  simp [sturmZhangRotateLeft_apply]

/-- `Matrix.sturmZhangRotateRight` on zero vectors equals `0`. -/
@[simp] lemma sturmZhangRotateRight_zero_zero (t : ℝ) :
    sturmZhangRotateRight (0 : m → ℝ) 0 t = 0 := by
  ext i
  simp [sturmZhangRotateRight_apply]

/-- The Sturm–Zhang rotation preserves the sum of the two rank-one outer products:
`vecMulVec (sturmZhangRotateLeft u v t) (sturmZhangRotateLeft u v t) +`
`vecMulVec (sturmZhangRotateRight u v t) (sturmZhangRotateRight u v t) =`
`vecMulVec u u + vecMulVec v v`. -/
theorem sturmZhangRotate_vecMulVec_add (u v : m → ℝ) (t : ℝ) :
    Matrix.vecMulVec (sturmZhangRotateLeft u v t) (sturmZhangRotateLeft u v t) +
        Matrix.vecMulVec (sturmZhangRotateRight u v t) (sturmZhangRotateRight u v t) =
      Matrix.vecMulVec u u + Matrix.vecMulVec v v := by
  have hpos : 0 < t ^ 2 + 1 := by positivity
  have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt hpos.le
  ext i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, sturmZhangRotateLeft_apply,
    sturmZhangRotateRight_apply]
  have halg :
      (Real.sqrt (t ^ 2 + 1))⁻¹ * (t * u i + v i) *
          ((Real.sqrt (t ^ 2 + 1))⁻¹ * (t * u j + v j)) +
        (Real.sqrt (t ^ 2 + 1))⁻¹ * (u i - t * v i) *
          ((Real.sqrt (t ^ 2 + 1))⁻¹ * (u j - t * v j)) =
      ((Real.sqrt (t ^ 2 + 1)) ^ 2)⁻¹ * ((t ^ 2 + 1) * (u i * u j + v i * v j)) := by
    ring
  rw [halg, hsq, inv_mul_cancel_left₀ hpos.ne']

/-- Quadratic form of `G` evaluated at `Matrix.sturmZhangRotateLeft u v t`. -/
theorem sturmZhangRotateLeft_dotProduct_mulVec [Fintype m] (G : Matrix m m ℝ) (u v : m → ℝ)
    (t : ℝ) :
    sturmZhangRotateLeft u v t ⬝ᵥ G *ᵥ sturmZhangRotateLeft u v t =
      (t ^ 2 + 1)⁻¹ *
        (t ^ 2 * (u ⬝ᵥ G *ᵥ u) + t * (u ⬝ᵥ G *ᵥ v + v ⬝ᵥ G *ᵥ u) + v ⬝ᵥ G *ᵥ v) := by
  have hpos : 0 < t ^ 2 + 1 := by positivity
  have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt hpos.le
  rw [sturmZhangRotateLeft_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    add_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hinv : (Real.sqrt (t ^ 2 + 1))⁻¹ * (Real.sqrt (t ^ 2 + 1))⁻¹ = (t ^ 2 + 1)⁻¹ := by
    rw [← mul_inv, ← sq, hsq]
  have hmid :
      (Real.sqrt (t ^ 2 + 1))⁻¹ *
          ((Real.sqrt (t ^ 2 + 1))⁻¹ *
            (t * (t * (u ⬝ᵥ G *ᵥ u)) + t * (v ⬝ᵥ G *ᵥ u) +
              (t * (u ⬝ᵥ G *ᵥ v) + v ⬝ᵥ G *ᵥ v))) =
        ((Real.sqrt (t ^ 2 + 1))⁻¹ * (Real.sqrt (t ^ 2 + 1))⁻¹) *
          (t ^ 2 * (u ⬝ᵥ G *ᵥ u) + t * (u ⬝ᵥ G *ᵥ v + v ⬝ᵥ G *ᵥ u) + v ⬝ᵥ G *ᵥ v) := by
    ring
  rw [hmid, hinv]

/-- Whenever `0 < u ⬝ᵥ G *ᵥ u` and `v ⬝ᵥ G *ᵥ v < 0`, there exists a real rotation parameter `t`
such that `sturmZhangRotateLeft u v t ⬝ᵥ G *ᵥ sturmZhangRotateLeft u v t = 0`. -/
theorem exists_sturmZhangRotateLeft_dotProduct_mulVec_eq_zero [Fintype m] {G : Matrix m m ℝ}
    {u v : m → ℝ} (hu : 0 < u ⬝ᵥ G *ᵥ u) (hv : v ⬝ᵥ G *ᵥ v < 0) :
    ∃ t : ℝ, sturmZhangRotateLeft u v t ⬝ᵥ G *ᵥ sturmZhangRotateLeft u v t = 0 := by
  let a : ℝ := u ⬝ᵥ G *ᵥ u
  let b : ℝ := u ⬝ᵥ G *ᵥ v + v ⬝ᵥ G *ᵥ u
  let c : ℝ := v ⬝ᵥ G *ᵥ v
  have ha : 0 < a := hu
  have hc : c < 0 := hv
  have hdisc : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg b]
  let t : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
  refine ⟨t, ?_⟩
  rw [sturmZhangRotateLeft_dotProduct_mulVec]
  have hsqrt : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc
  have hnum :
      (-b + Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 +
        2 * b * (-b + Real.sqrt (b ^ 2 - 4 * a * c)) + 4 * a * c = 0 := by
    have hid :
        (-b + Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 +
          2 * b * (-b + Real.sqrt (b ^ 2 - 4 * a * c)) + 4 * a * c =
        Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 - (b ^ 2 - 4 * a * c) := by
      ring
    linarith [hid, hsqrt]
  have hquad : t ^ 2 * a + t * b + c = 0 := by
    have hmul :
        t ^ 2 * a + t * b + c =
          ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 +
            2 * b * (-b + Real.sqrt (b ^ 2 - 4 * a * c)) + 4 * a * c) / (4 * a) := by
      dsimp [t]
      field_simp [ha.ne']
      ring
    rw [hmul, hnum, zero_div]
  change (t ^ 2 + 1)⁻¹ * (t ^ 2 * a + t * b + c) = 0
  rw [hquad, mul_zero]

end SturmZhangRotation

/-! ### Sturm–Zhang (2003, Proposition 4) Rank-1 Decomposition theorem -/

section RankOneDecomposition

variable {m : Type*} [Fintype m]

private lemma trace_transpose_mul_eq_of_isSymm {X : Matrix m m ℝ} (hX : X.IsSymm)
    (G : Matrix m m ℝ) :
    (Gᵀ * X).trace = (G * X).trace := by
  calc (Gᵀ * X).trace
      = ((Gᵀ * X)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (X * G).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hX.eq]
    _ = (G * X).trace := Matrix.trace_mul_comm X G

private lemma sturmZhang_elim_nonzero_quad {r : ℕ} (G X : Matrix m m ℝ)
    (htr : (G * X).trace = 0) (k : ℕ) (p : Fin r → (m → ℝ))
    (hp : X = ∑ i, Matrix.vecMulVec (p i) (p i))
    (hk : (Finset.univ.filter (fun i : Fin r ↦ p i ⬝ᵥ G *ᵥ p i ≠ 0)).card ≤ k) :
    ∃ q : Fin r → (m → ℝ),
      X = ∑ i, Matrix.vecMulVec (q i) (q i) ∧ ∀ i, q i ⬝ᵥ G *ᵥ q i = 0 := by
  classical
  induction k generalizing p with
  | zero =>
    refine ⟨p, hp, fun i ↦ ?_⟩
    have hcard : (Finset.univ.filter (fun j : Fin r ↦ p j ⬝ᵥ G *ᵥ p j ≠ 0)).card = 0 :=
      Nat.le_zero.mp hk
    have hempty := Finset.card_eq_zero.mp hcard
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j : Fin r ↦ p j ⬝ᵥ G *ᵥ p j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  | succ k ih =>
    let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ p i ⬝ᵥ G *ᵥ p i ≠ 0)
    by_cases hle : S.card ≤ k
    · exact ih p hp hle
    · have hne : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hle
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le k
      have hsum_quad : ∑ i : Fin r, p i ⬝ᵥ G *ᵥ p i = 0 := by
        calc ∑ i : Fin r, p i ⬝ᵥ G *ᵥ p i
            = ∑ i : Fin r, (G * Matrix.vecMulVec (p i) (p i)).trace := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                exact (trace_mul_vecMulVec G (p i) (p i)).symm
          _ = (G * ∑ i : Fin r, Matrix.vecMulVec (p i) (p i)).trace := by
                rw [← Matrix.trace_sum, ← Matrix.mul_sum]
          _ = (G * X).trace := by rw [← hp]
          _ = 0 := htr
      obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_ne : p i₀ ⬝ᵥ G *ᵥ p i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      have hex_pair : ∃ iPos iNeg : Fin r,
          0 < p iPos ⬝ᵥ G *ᵥ p iPos ∧ p iNeg ⬝ᵥ G *ᵥ p iNeg < 0 := by
        rcases lt_or_gt_of_ne hi₀_ne with hneg₀ | hpos₀
        · have hex_pos : ∃ iPos : Fin r, 0 < p iPos ⬝ᵥ G *ᵥ p iPos := by
            by_contra! hall_nonpos
            have hneg_sum : ∑ i : Fin r, -(p i ⬝ᵥ G *ᵥ p i) = 0 := by
              rw [Finset.sum_neg_distrib, hsum_quad, neg_zero]
            have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
              neg_nonneg.mpr (hall_nonpos i)).mp hneg_sum i₀ (Finset.mem_univ i₀)
            linarith
          obtain ⟨iPos, hiPos⟩ := hex_pos
          exact ⟨iPos, i₀, hiPos, hneg₀⟩
        · have hex_neg : ∃ iNeg : Fin r, p iNeg ⬝ᵥ G *ᵥ p iNeg < 0 := by
            by_contra! hall_nonneg
            have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
              hall_nonneg i).mp hsum_quad i₀ (Finset.mem_univ i₀)
            linarith
          obtain ⟨iNeg, hiNeg⟩ := hex_neg
          exact ⟨i₀, iNeg, hpos₀, hiNeg⟩
      obtain ⟨iPos, iNeg, hiPos, hiNeg⟩ := hex_pair
      have hij : iPos ≠ iNeg := fun heq ↦ by rw [heq] at hiPos; linarith
      obtain ⟨t, ht⟩ := exists_sturmZhangRotateLeft_dotProduct_mulVec_eq_zero hiPos hiNeg
      let p' : Fin r → (m → ℝ) := fun i ↦
        if i = iPos then sturmZhangRotateLeft (p iPos) (p iNeg) t
        else if i = iNeg then sturmZhangRotateRight (p iPos) (p iNeg) t
        else p i
      have hp' : X = ∑ i : Fin r, Matrix.vecMulVec (p' i) (p' i) := by
        rw [hp]
        have hsplit (f : Fin r → Matrix m m ℝ) :
            ∑ i : Fin r, f i =
              (f iPos + f iNeg) + ∑ i ∈ (Finset.univ.erase iPos).erase iNeg, f i := by
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ iPos),
            ← Finset.add_sum_erase (Finset.univ.erase iPos) f
              (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ iNeg⟩)]
          abel
        rw [hsplit (fun i ↦ Matrix.vecMulVec (p i) (p i)),
          hsplit (fun i ↦ Matrix.vecMulVec (p' i) (p' i))]
        congr 1
        · have hp'Pos : p' iPos = sturmZhangRotateLeft (p iPos) (p iNeg) t := by simp [p']
          have hp'Neg : p' iNeg = sturmZhangRotateRight (p iPos) (p iNeg) t := by
            simp [p', hij.symm]
          rw [hp'Pos, hp'Neg, sturmZhangRotate_vecMulVec_add]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne_neg : i ≠ iNeg := (Finset.mem_erase.mp hi).1
          have hne_pos : i ≠ iPos := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [p', hne_pos, hne_neg]
      let S' : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ p' i ⬝ᵥ G *ᵥ p' i ≠ 0)
      have hsub : S' ⊆ S.erase iPos := by
        intro i hi
        have hi_ne : p' i ⬝ᵥ G *ᵥ p' i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hne_pos : i ≠ iPos := by
          intro heq
          subst heq
          apply hi_ne
          simpa [p'] using ht
        refine Finset.mem_erase.mpr ⟨hne_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
        by_cases hneg : i = iNeg
        · subst hneg; exact hiNeg.ne
        · simpa [p', hne_pos, hneg] using hi_ne
      have hiPos_mem : iPos ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ iPos, hiPos.ne'⟩
      have hk' : S'.card ≤ k := by
        have hS_le : S.card ≤ k + 1 := hk
        have hcard_le : S'.card ≤ (S.erase iPos).card := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hiPos_mem] at hcard_le
        omega
      exact ih p' hp' hk'

/-- **Sturm–Zhang (2003, Proposition 4) rank-one decomposition (direct product form)**: for a real
positive semidefinite matrix `X` of rank `r = X.rank` and an arbitrary (not necessarily symmetric)
matrix `G`, `(G * X).trace = 0` holds if and only if `X` decomposes into `X.rank` rank-one outer
products `Matrix.vecMulVec (p i) (p i)` each satisfying `p i ⬝ᵥ G *ᵥ p i = 0`. -/
theorem PosSemidef.trace_mul_eq_zero_iff_exists_vecMulVec {X : Matrix m m ℝ} (hX : X.PosSemidef)
    (G : Matrix m m ℝ) :
    (G * X).trace = 0 ↔
      ∃ p : Fin X.rank → (m → ℝ),
        X = ∑ i, Matrix.vecMulVec (p i) (p i) ∧ ∀ i, p i ⬝ᵥ G *ᵥ p i = 0 := by
  classical
  refine ⟨fun htr ↦ ?_, fun ⟨p, hp, hq⟩ ↦ ?_⟩
  · obtain ⟨p₀, hp₀⟩ := hX.exists_sum_vecMulVec_eq
    exact sturmZhang_elim_nonzero_quad G X htr
      (Finset.univ.filter (fun i : Fin X.rank ↦ p₀ i ⬝ᵥ G *ᵥ p₀ i ≠ 0)).card p₀ hp₀ le_rfl
  · rw [hp, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [trace_mul_vecMulVec, hq i]

/-- **Sturm–Zhang (2003, Proposition 4) rank-one decomposition (Frobenius/transpose form)**: for a
real positive semidefinite matrix `X` of rank `r = X.rank` and an arbitrary (not necessarily
symmetric) matrix `G`, `(Gᵀ * X).trace = 0` holds if and only if `X` decomposes into `X.rank`
rank-one outer products `Matrix.vecMulVec (p i) (p i)` each satisfying `p i ⬝ᵥ G *ᵥ p i = 0`. -/
theorem PosSemidef.trace_transpose_mul_eq_zero_iff_exists_vecMulVec {X : Matrix m m ℝ}
    (hX : X.PosSemidef) (G : Matrix m m ℝ) :
    (Gᵀ * X).trace = 0 ↔
      ∃ p : Fin X.rank → (m → ℝ),
        X = ∑ i, Matrix.vecMulVec (p i) (p i) ∧ ∀ i, p i ⬝ᵥ G *ᵥ p i = 0 := by
  rw [trace_transpose_mul_eq_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hX.isHermitian) G]
  exact hX.trace_mul_eq_zero_iff_exists_vecMulVec G

end RankOneDecomposition

/-! ### Nontrivial `Fin 2` witnesses and sharpness counterexample -/

section Witnesses

private lemma rankOneWitnessX_spec :
    let p₀ : Fin 2 → (Fin 2 → ℝ) := ![ ![1, 0], ![1, 1] ]
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
    X = ∑ i : Fin 2, Matrix.vecMulVec (p₀ i) (p₀ i) ∧ X.PosSemidef ∧ X.rank = 2 := by
  intro p₀ X
  have hX_sum : X = ∑ i : Fin 2, Matrix.vecMulVec (p₀ i) (p₀ i) := by
    ext i j
    rw [Matrix.sum_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [X, p₀, Matrix.vecMulVec_apply]
  have hX_psd : X.PosSemidef := by
    rw [hX_sum, Fin.sum_univ_two]
    exact (posSemidef_vecMulVec_self (p₀ 0)).add (posSemidef_vecMulVec_self (p₀ 1))
  have hrk : X.rank = 2 := by
    have hdet : X.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [X]
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  exact ⟨hX_sum, hX_psd, hrk⟩

/-- **Positive `Fin 2` witness (symmetric indefinite `G`)**: for the non-diagonal rank-`2` PSD
matrix `X = [[2, 1], [1, 1]]` and symmetric indefinite matrix `G = [[0, 1], [1, -2]]`, both
`(G * X).trace = 0` and `(Gᵀ * X).trace = 0`, and `X` admits the explicit rank-`2` decomposition
`p 0 = ![1, 0]`, `p 1 = ![1, 1]` with `p i ⬝ᵥ G *ᵥ p i = 0`. -/
theorem exists_rankOneDecomp_fin_two :
    ∃ (X G : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin X.rank → (Fin 2 → ℝ)),
      X.PosSemidef ∧ X.rank = 2 ∧
      ¬ G.PosSemidef ∧ ¬ (-G).PosSemidef ∧
      (∃ u : Fin 2 → ℝ, 0 < u ⬝ᵥ G *ᵥ u) ∧ (∃ v : Fin 2 → ℝ, v ⬝ᵥ G *ᵥ v < 0) ∧
      (G * X).trace = 0 ∧ (Gᵀ * X).trace = 0 ∧
      X = ∑ i, Matrix.vecMulVec (p i) (p i) ∧ ∀ i, p i ⬝ᵥ G *ᵥ p i = 0 := by
  let p₀ : Fin 2 → (Fin 2 → ℝ) := ![ ![1, 0], ![1, 1] ]
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, -2]]
  obtain ⟨hX_sum, hX_psd, hrk⟩ := rankOneWitnessX_spec
  have hu : (0 : ℝ) < ![2, 1] ⬝ᵥ G *ᵥ ![2, 1] := by
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G]
  have hv : ![0, 1] ⬝ᵥ G *ᵥ ![0, 1] < (0 : ℝ) := by
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G]
  have hG_not : ¬ G.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    rw [star_trivial] at hnn
    linarith
  have hGneg_not : ¬ (-G).PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg ![2, 1]
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hnn
    linarith
  let p : Fin X.rank → (Fin 2 → ℝ) := fun i ↦ p₀ (finCongr hrk i)
  have hX_decomp : X = ∑ i : Fin X.rank, Matrix.vecMulVec (p i) (p i) := by
    calc X = ∑ j : Fin 2, Matrix.vecMulVec (p₀ j) (p₀ j) := hX_sum
      _ = ∑ i : Fin X.rank, Matrix.vecMulVec (p i) (p i) :=
        (Fintype.sum_equiv (finCongr hrk) _ _ fun _ ↦ rfl).symm
  have hp₀_quad : ∀ j : Fin 2, p₀ j ⬝ᵥ G *ᵥ p₀ j = 0 := fun j ↦ by
    fin_cases j <;> norm_num [p₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, G]
  have hp_quad : ∀ i : Fin X.rank, p i ⬝ᵥ G *ᵥ p i = 0 := fun i ↦ hp₀_quad (finCongr hrk i)
  have htr : (G * X).trace = 0 :=
    (hX_psd.trace_mul_eq_zero_iff_exists_vecMulVec G).mpr ⟨p, hX_decomp, hp_quad⟩
  have htrT : (Gᵀ * X).trace = 0 :=
    (hX_psd.trace_transpose_mul_eq_zero_iff_exists_vecMulVec G).mpr ⟨p, hX_decomp, hp_quad⟩
  exact ⟨X, G, p, hX_psd, hrk, hG_not, hGneg_not, ⟨![2, 1], hu⟩, ⟨![0, 1], hv⟩, htr, htrT,
    hX_decomp, hp_quad⟩

/-- **Positive `Fin 2` witness (non-symmetric indefinite `G`)**: for `X = [[2, 1], [1, 1]]` and the
non-symmetric matrix `G = [[0, 1], [-2, 1]]`, `(G * X).trace = 0` and `(Gᵀ * X).trace = 0` hold
simultaneously and are certified by the rank-`2` decomposition `p 0 = ![1, 0]`, `p 1 = ![1, 1]`. -/
theorem exists_rankOneDecomp_nonSymm_fin_two :
    ∃ (X G : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin X.rank → (Fin 2 → ℝ)),
      X.PosSemidef ∧ X.rank = 2 ∧ ¬ G.IsSymm ∧
      (∃ u : Fin 2 → ℝ, 0 < u ⬝ᵥ G *ᵥ u) ∧ (∃ v : Fin 2 → ℝ, v ⬝ᵥ G *ᵥ v < 0) ∧
      (G * X).trace = 0 ∧ (Gᵀ * X).trace = 0 ∧
      X = ∑ i, Matrix.vecMulVec (p i) (p i) ∧ ∀ i, p i ⬝ᵥ G *ᵥ p i = 0 := by
  let p₀ : Fin 2 → (Fin 2 → ℝ) := ![ ![1, 0], ![1, 1] ]
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-2, 1]]
  obtain ⟨hX_sum, hX_psd, hrk⟩ := rankOneWitnessX_spec
  have hG_ns : ¬ G.IsSymm := fun hsym ↦ by
    have h01 := hsym.apply 0 1
    norm_num [G] at h01
  have hu : (0 : ℝ) < ![0, 1] ⬝ᵥ G *ᵥ ![0, 1] := by
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G]
  have hv : ![2, 1] ⬝ᵥ G *ᵥ ![2, 1] < (0 : ℝ) := by
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G]
  let p : Fin X.rank → (Fin 2 → ℝ) := fun i ↦ p₀ (finCongr hrk i)
  have hX_decomp : X = ∑ i : Fin X.rank, Matrix.vecMulVec (p i) (p i) := by
    calc X = ∑ j : Fin 2, Matrix.vecMulVec (p₀ j) (p₀ j) := hX_sum
      _ = ∑ i : Fin X.rank, Matrix.vecMulVec (p i) (p i) :=
        (Fintype.sum_equiv (finCongr hrk) _ _ fun _ ↦ rfl).symm
  have hp₀_quad : ∀ j : Fin 2, p₀ j ⬝ᵥ G *ᵥ p₀ j = 0 := fun j ↦ by
    fin_cases j <;> norm_num [p₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, G]
  have hp_quad : ∀ i : Fin X.rank, p i ⬝ᵥ G *ᵥ p i = 0 := fun i ↦ hp₀_quad (finCongr hrk i)
  have htr : (G * X).trace = 0 :=
    (hX_psd.trace_mul_eq_zero_iff_exists_vecMulVec G).mpr ⟨p, hX_decomp, hp_quad⟩
  have htrT : (Gᵀ * X).trace = 0 :=
    (hX_psd.trace_transpose_mul_eq_zero_iff_exists_vecMulVec G).mpr ⟨p, hX_decomp, hp_quad⟩
  exact ⟨X, G, p, hX_psd, hrk, hG_ns, ⟨![0, 1], hu⟩, ⟨![2, 1], hv⟩, htr, htrT,
    hX_decomp, hp_quad⟩

/-- **Sharpness counterexample on `Fin 2` (indefinite `X`)**: for the symmetric indefinite rank-`2`
matrix `X = diag(1, -1)` and `G = I₂` (which is positive definite), `(G * X).trace = 0` and
`(Gᵀ * X).trace = 0`, yet `X` admits no rank-one outer-product decomposition (with or without the
orthogonality condition `p i ⬝ᵥ G *ᵥ p i = 0`). -/
theorem exists_rankOneDecomp_indefinite_counterexample_fin_two :
    ∃ (X G : Matrix (Fin 2) (Fin 2) ℝ),
      X.IsSymm ∧ X.rank = 2 ∧ ¬ X.PosSemidef ∧ ¬ (-X).PosSemidef ∧
      G.PosDef ∧ (G * X).trace = 0 ∧ (Gᵀ * X).trace = 0 ∧
      (¬ ∃ p : Fin X.rank → (Fin 2 → ℝ), X = ∑ i, Matrix.vecMulVec (p i) (p i)) ∧
      ¬ ∃ p : Fin X.rank → (Fin 2 → ℝ),
        X = ∑ i, Matrix.vecMulVec (p i) (p i) ∧ ∀ i, p i ⬝ᵥ G *ᵥ p i = 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hX_symm : X.IsSymm := Matrix.isSymm_diagonal ![1, -1]
  have hdet : X.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hrk : X.rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hX_not : ¬ X.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    norm_num [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, X] at hnn
  have hXneg_not : ¬ (-X).PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    norm_num [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, X] at hnn
  have hG_pd : G.PosDef := Matrix.PosDef.one
  have htr : (G * X).trace = 0 := by
    simp [G, X, Matrix.trace_diagonal, Fin.sum_univ_two]
  have htrT : (Gᵀ * X).trace = 0 := by
    simp [G, X, Matrix.transpose_one, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hno_sum : ¬ ∃ p : Fin X.rank → (Fin 2 → ℝ), X = ∑ i, Matrix.vecMulVec (p i) (p i) := by
    rintro ⟨p, hp⟩
    have hpsd : X.PosSemidef := by
      rw [hp]
      exact Matrix.posSemidef_sum Finset.univ fun i _ ↦ posSemidef_vecMulVec_self (p i)
    exact hX_not hpsd
  exact ⟨X, G, hX_symm, hrk, hX_not, hXneg_not, hG_pd, htr, htrT, hno_sum,
    fun ⟨p, hp, _⟩ ↦ hno_sum ⟨p, hp⟩⟩

end Witnesses

end Matrix
