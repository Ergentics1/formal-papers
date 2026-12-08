module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
import PaperLib.InformationTheory.QuantumEntropy.Bipartite
import PaperLib.InformationTheory.QuantumEntropy.Multipartite
import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
import PaperLib.LinearAlgebra.TraceNorm.DaySo
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Quantum Pinsker's Inequality and 1-Strong Convexity of Negative von Neumann Entropy

For finite-dimensional matrix algebras `Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
proves **quantum Pinsker's inequality** relating the Schatten-1 distance `‖ρ - σ‖₁` (and trace
distance `T(ρ, σ) = ‖ρ - σ‖₁ / 2`) to the Umegaki quantum relative entropy `D(ρ ‖ σ)`:
$$\frac{1}{2} \lVert \rho - \sigma \rVert_1^2 = 2 T(\rho, \sigma)^2 \le D(\rho \parallel \sigma).$$

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Proof outline

1. **Unitary conjugation invariance and diagonal pinching**: Using joint convexity of relative
   entropy (`Matrix.jointConvex_re_relativeEntropy_posDef`) and diagonal sign reflections
   `D_k = diag(1, …, -1, …, 1)`, iterative dephasing shows that for positive definite `ρ` and `σ`,
   the classical Kullback–Leibler divergence of their diagonals is at most the real relative
   entropy `Re Tr(ρ (log ρ - log σ))` (`Matrix.PosDef.re_relativeEntropy_diagonal_le`).
2. **Positive definite quantum Pinsker**: Choosing a unitary `V` that diagonalizes the Hermitian
   difference `ρ - σ` reduces `(1/2) ‖ρ - σ‖₁^2` to the classical finite discrete Pinsker bound on
   the diagonal probabilities of `V ρ Vᴴ` and `V σ Vᴴ`
   (`Matrix.IsDensityMatrix.half_sq_schattenNorm_one_le_re_relativeEntropy_of_posDef`).
3. **General density matrices and singular states**: For positive definite `σ` and arbitrary
   density matrix `ρ`, perturbing `ρ_ε = (1 - ε) ρ + ε σ` and using concavity of von Neumann
   entropy (`Matrix.concaveOn_vonNeumannEntropy`) establishes the real-valued inequality
   (`Matrix.IsDensityMatrix.half_sq_schattenNorm_one_le_re_relativeEntropy`). For arbitrary density
   matrices `ρ` and `σ` (allowing singular `σ`), when `ker σ ≤ ker ρ`, compressing onto the
   support subspace of `σ` via `Matrix.supportIsometry` reduces to the positive definite case and
   gives `Matrix.IsDensityMatrix.half_sq_schattenNorm_one_le_relativeEntropy` and
   `Matrix.IsDensityMatrix.two_mul_sq_traceDist_le_relativeEntropy`.
4. **1-strong convexity of `-S`** and **concrete `Fin 2` witnesses**: Rearranging the real
   inequality yields the Bregman divergence bound
   `Matrix.IsDensityMatrix.neg_vonNeumannEntropy_bregman_ge_half_sq_schattenNorm_one`, and concrete
   `Fin 2` qubit witnesses demonstrate both diagonal and non-commuting strict separation as well
   as equality saturation.

## Main declarations

- `Matrix.relativeEntropy_conj_unitary`, `Matrix.re_relativeEntropy_conj_unitary`
- `Matrix.PosDef.re_relativeEntropy_diagonal_le`
- `Matrix.IsHermitian.schattenNorm_one_eq_sum_abs_eigenvalues`
- `Matrix.IsDensityMatrix.half_sq_schattenNorm_one_le_re_relativeEntropy_of_posDef`,
  `Matrix.IsDensityMatrix.two_mul_sq_traceDist_le_re_relativeEntropy_of_posDef`
- `Matrix.IsDensityMatrix.half_sq_schattenNorm_one_le_re_relativeEntropy`,
  `Matrix.IsDensityMatrix.half_sq_schattenNorm_one_le_neg_vonNeumannEntropy_sub`,
  `Matrix.IsDensityMatrix.two_mul_sq_traceDist_le_re_relativeEntropy`
- `Matrix.IsDensityMatrix.half_sq_schattenNorm_one_le_relativeEntropy`,
  `Matrix.IsDensityMatrix.two_mul_sq_traceDist_le_relativeEntropy`
- `Matrix.IsDensityMatrix.neg_vonNeumannEntropy_bregman_ge_half_sq_schattenNorm_one`
- `Matrix.exists_strict_quantumPinsker_diagonal_fin_two`,
  `Matrix.exists_strict_quantumPinsker_noncomm_fin_two`,
  `Matrix.exists_eq_quantumPinsker_fin_two`
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder

namespace Matrix

/-! ### Section 1: Unitary Invariance and Diagonal Pinching Monotonicity -/

section UnitaryAndPinching

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Umegaki relative entropy is invariant under simultaneous unitary conjugation
`(U * ρ * Uᴴ, U * σ * Uᴴ)` for `U : unitaryGroup n 𝕜`. -/
theorem relativeEntropy_conj_unitary (U : unitaryGroup n 𝕜) (ρ σ : Matrix n n 𝕜) :
    relativeEntropy ((U : Matrix n n 𝕜) * ρ * (U : Matrix n n 𝕜)ᴴ)
      ((U : Matrix n n 𝕜) * σ * (U : Matrix n n 𝕜)ᴴ) = relativeEntropy ρ σ :=
  relativeEntropy_conj_of_unitary U.2 ρ σ

/-- The real trace expression `re Tr(ρ (log ρ - log σ))` is invariant under simultaneous unitary
conjugation `(U * ρ * Uᴴ, U * σ * Uᴴ)`. -/
theorem re_relativeEntropy_conj_unitary (U : unitaryGroup n 𝕜) (ρ σ : Matrix n n 𝕜) :
    RCLike.re (((U : Matrix n n 𝕜) * ρ * (U : Matrix n n 𝕜)ᴴ) *
      (cfc Real.log ((U : Matrix n n 𝕜) * ρ * (U : Matrix n n 𝕜)ᴴ) -
        cfc Real.log ((U : Matrix n n 𝕜) * σ * (U : Matrix n n 𝕜)ᴴ))).trace =
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  let W : Matrix n n 𝕜 := (U : Matrix n n 𝕜)
  have hW : Wᴴ * W = 1 := by
    simpa only [W, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2
  rw [cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ,
    cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ]
  have hsub : W * cfc Real.log ρ * Wᴴ - W * cfc Real.log σ * Wᴴ =
      W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hmul : (W * ρ * Wᴴ) * (W * cfc Real.log ρ * Wᴴ - W * cfc Real.log σ * Wᴴ) =
      W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
    rw [hsub]
    calc (W * ρ * Wᴴ) * (W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ)
        = W * (ρ * (Wᴴ * W) * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by rw [hW, Matrix.mul_one]
  rw [hmul, trace_conj_of_conjTranspose_mul_self hW]

private lemma posDef_conj_unitary {A : Matrix n n 𝕜} (hA : A.PosDef) (U : unitaryGroup n 𝕜) :
    ((U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ).PosDef := by
  let W : Matrix n n 𝕜 := (U : Matrix n n 𝕜)
  have hWWt : W * Wᴴ = 1 := by
    simpa only [W, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  have hWinj : Function.Injective W.vecMul := by
    intro v₁ v₂ h
    have h' := congrArg (fun w ↦ w ᵥ* Wᴴ) h
    simpa only [vecMul_vecMul, hWWt, vecMul_one] using h'
  exact hA.mul_mul_conjTranspose_same hWinj

private def diagReflection (k : n) : unitaryGroup n 𝕜 :=
  ⟨diagonal fun j ↦ if j = k then (-1 : 𝕜) else 1, by
    rw [mem_unitaryGroup_iff]
    have hconj : star (diagonal fun j : n ↦ if j = k then (-1 : 𝕜) else 1) =
        diagonal fun j : n ↦ if j = k then (-1 : 𝕜) else 1 := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose]
      congr 1; funext j
      by_cases h : j = k <;> simp [h]
    rw [hconj, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hik : i = k <;> simp [hik]
    · simp [hij]⟩

private def pinchStep (k : n) (X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (1 / 2 : ℝ) • X +
    (1 / 2 : ℝ) • ((diagReflection (𝕜 := 𝕜) k : Matrix n n 𝕜) * X *
      (diagReflection (𝕜 := 𝕜) k : Matrix n n 𝕜)ᴴ)

private def pinchSet (s : Finset n) (X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ if i = j ∨ (i ∉ s ∧ j ∉ s) then X i j else 0

omit [Fintype n] in
private lemma pinchSet_empty (X : Matrix n n 𝕜) : pinchSet ∅ X = X := by
  ext i j; simp [pinchSet]

private lemma pinchSet_univ (X : Matrix n n 𝕜) : pinchSet Finset.univ X = diagonal X.diag := by
  ext i j
  by_cases hij : i = j <;> simp [pinchSet, hij]

private lemma pinchSet_insert (k : n) (s : Finset n) (X : Matrix n n 𝕜) :
    pinchSet (insert k s) X = pinchStep k (pinchSet s X) := by
  let D : Matrix n n 𝕜 := diagonal fun j ↦ if j = k then (-1 : 𝕜) else 1
  have hD : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    congr 1; funext m
    by_cases h : m = k <;> simp [h]
  have hD_coe : (diagReflection (𝕜 := 𝕜) k : Matrix n n 𝕜) = D := rfl
  ext i j
  rw [pinchStep, hD_coe, hD]
  simp only [Matrix.add_apply, Matrix.smul_apply, D, diagonal_mul, mul_diagonal,
    RCLike.real_smul_eq_coe_mul, pinchSet, of_apply]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hik hjk
    simp only [Finset.mem_insert, true_or, not_true_eq_false, and_self, or_false, ↓reduceIte,
      one_div, map_inv₀, neg_mul, one_mul, mul_neg, mul_one, neg_neg]
    push_cast; ring
  · subst hik
    have hij : i ≠ j := Ne.symm hjk
    simp only [hjk, Finset.mem_insert, true_or, not_true_eq_false, false_and, or_false, hij,
      ↓reduceIte, neg_mul, one_mul, mul_one]
    split_ifs <;> ring
  · subst hjk
    simp only [hik, Finset.mem_insert, true_or, not_true_eq_false, and_false, or_false,
      ↓reduceIte, one_mul, mul_neg, mul_one]
    split_ifs <;> ring
  · have hiff : (i = j ∨ (i ∉ insert k s ∧ j ∉ insert k s)) ↔ (i = j ∨ (i ∉ s ∧ j ∉ s)) := by
      simp [Finset.mem_insert, hik, hjk]
    simp only [hik, hjk, ↓reduceIte, one_mul, mul_one, hiff]
    split_ifs <;> (push_cast; ring)

private lemma cfc_diagonal_ofReal (a : n → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal fun i ↦ RCLike.ofReal (a i) (K := 𝕜)) =
      diagonal fun i ↦ RCLike.ofReal (f (a i)) := by
  let D : Matrix n n 𝕜 := diagonal fun i ↦ RCLike.ofReal (a i)
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij, eq_comm]
  apply toEuclideanLin.injective
  refine (EuclideanSpace.basisFun n 𝕜).toBasis.ext fun i ↦ ?_
  have heig : toEuclideanLin D (EuclideanSpace.basisFun n 𝕜 i) =
      (RCLike.ofReal (a i) (K := 𝕜)) • (EuclideanSpace.basisFun n 𝕜 i) := by
    ext j
    simp only [D, toLpLin_apply, mulVec_diagonal, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
  rw [OrthonormalBasis.coe_toBasis]
  simp only [EuclideanSpace.basisFun_apply] at hcfc ⊢
  rw [hcfc]
  ext j
  simp only [toLpLin_apply, mulVec_diagonal, PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij; simp
  · simp

/-- **Diagonal pinching monotonicity of relative entropy (data processing under dephasing)**: for
positive definite matrices `ρ` and `σ`, the classical Kullback–Leibler divergence of their diagonal
entries is at most the quantum relative entropy `re Tr(ρ (log ρ - log σ))`. -/
theorem PosDef.re_relativeEntropy_diagonal_le {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    ∑ i : n, RCLike.re (ρ i i) * Real.log (RCLike.re (ρ i i) / RCLike.re (σ i i)) ≤
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  have hstep : ∀ s : Finset n,
      (pinchSet s ρ).PosDef ∧ (pinchSet s σ).PosDef ∧
        RCLike.re ((pinchSet s ρ) *
          (cfc Real.log (pinchSet s ρ) - cfc Real.log (pinchSet s σ))).trace ≤
          RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa only [pinchSet_empty] using ⟨hρ, hσ, le_rfl⟩
    | @insert k s _ ih =>
      rcases ih with ⟨hρs, hσs, hle⟩
      have hUρ : ((diagReflection (𝕜 := 𝕜) k : Matrix n n 𝕜) * pinchSet s ρ *
          (diagReflection (𝕜 := 𝕜) k : Matrix n n 𝕜)ᴴ).PosDef :=
        posDef_conj_unitary hρs (diagReflection k)
      have hUσ : ((diagReflection (𝕜 := 𝕜) k : Matrix n n 𝕜) * pinchSet s σ *
          (diagReflection (𝕜 := 𝕜) k : Matrix n n 𝕜)ᴴ).PosDef :=
        posDef_conj_unitary hσs (diagReflection k)
      have hρ_ins : (pinchSet (insert k s) ρ).PosDef := by
        rw [pinchSet_insert]
        exact (hρs.smul (by norm_num : (0 : ℝ) < 1 / 2)).add_posSemidef
          ((hUρ.smul (by norm_num : (0 : ℝ) < 1 / 2)).posSemidef)
      have hσ_ins : (pinchSet (insert k s) σ).PosDef := by
        rw [pinchSet_insert]
        exact (hσs.smul (by norm_num : (0 : ℝ) < 1 / 2)).add_posSemidef
          ((hUσ.smul (by norm_num : (0 : ℝ) < 1 / 2)).posSemidef)
      refine ⟨hρ_ins, hσ_ins, ?_⟩
      rw [pinchSet_insert, pinchSet_insert]
      have hjc := jointConvex_re_relativeEntropy_posDef hρs hUρ hσs hUσ
        (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      rw [re_relativeEntropy_conj_unitary (diagReflection k) (pinchSet s ρ) (pinchSet s σ)] at hjc
      exact hjc.trans (by linarith)
  have huniv := (hstep Finset.univ).2.2
  rw [pinchSet_univ, pinchSet_univ] at huniv
  have hρ_diag : diagonal ρ.diag = diagonal fun i ↦ (RCLike.ofReal (RCLike.re (ρ i i)) : 𝕜) := by
    congr 1; funext i
    have hherm : star (ρ i i) = ρ i i := by
      have := congr_fun₂ hρ.isHermitian.eq i i
      simpa [conjTranspose_apply] using this
    exact (RCLike.conj_eq_iff_re.mp hherm).symm
  have hσ_diag : diagonal σ.diag = diagonal fun i ↦ (RCLike.ofReal (RCLike.re (σ i i)) : 𝕜) := by
    congr 1; funext i
    have hherm : star (σ i i) = σ i i := by
      have := congr_fun₂ hσ.isHermitian.eq i i
      simpa [conjTranspose_apply] using this
    exact (RCLike.conj_eq_iff_re.mp hherm).symm
  rw [hρ_diag, hσ_diag, cfc_diagonal_ofReal, cfc_diagonal_ofReal, diagonal_sub,
    diagonal_mul_diagonal, trace_diagonal, map_sum] at huniv
  refine le_trans ?_ huniv
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hp : 0 < RCLike.re (ρ i i) := (RCLike.pos_iff.mp hρ.diag_pos).1
  have hq : 0 < RCLike.re (σ i i) := (RCLike.pos_iff.mp hσ.diag_pos).1
  rw [← RCLike.ofReal_sub, ← RCLike.ofReal_mul, RCLike.ofReal_re, Real.log_div hp.ne' hq.ne']

end UnitaryAndPinching

/-! ### Section 2: Classical Discrete Pinsker and Quantum Pinsker for Positive Definite States -/

section ClassicalAndPosDefPinsker

private lemma log_sum_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  by_cases hs : s.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  set A : ℝ := ∑ i ∈ s, a i
  set B : ℝ := ∑ i ∈ s, b i
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hB : 0 < B := Finset.sum_pos hb hs
  have hterm (i : ι) (hi : i ∈ s) :
      a i - b i * (A / B) ≤ a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
    rcases (ha i hi).eq_or_lt with hai0 | hai_pos
    · rw [← hai0]
      simp only [zero_div, Real.log_zero, mul_zero, zero_mul, sub_zero, zero_sub, neg_nonpos]
      exact mul_nonneg (hb i hi).le (div_nonneg hA hB.le)
    · have hA_pos : 0 < A := lt_of_lt_of_le hai_pos
        (Finset.single_le_sum (fun j hj ↦ ha j hj) hi)
      have hklein := Real.sub_le_mul_log_sub_mul_log (div_pos hai_pos (hb i hi)).le
        (div_pos hA_pos hB).le (fun h ↦ absurd h (div_pos hA_pos hB).ne')
      have hmul := mul_le_mul_of_nonneg_left hklein (hb i hi).le
      have hbi : b i ≠ 0 := (hb i hi).ne'
      have h1 : b i * (a i / b i - A / B) = a i - b i * (A / B) := by field_simp [hbi]
      have h2 : b i * (a i / b i * Real.log (a i / b i) - a i / b i * Real.log (A / B)) =
          a i * Real.log (a i / b i) - a i * Real.log (A / B) := by field_simp [hbi]
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  have hAB : A - B * (A / B) = 0 := by field_simp [hB.ne']; ring
  linarith

private lemma classical_discrete_pinsker {n : Type*} [Fintype n] {p q : n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    (1 / 2 : ℝ) * (∑ i, |p i - q i|) ^ 2 ≤ ∑ i, p i * Real.log (p i / q i) := by
  classical
  let S : Finset n := Finset.univ.filter fun i ↦ q i ≤ p i
  set P : ℝ := ∑ i ∈ S, p i
  set Q : ℝ := ∑ i ∈ S, q i
  have hPc : ∑ i ∈ Sᶜ, p i = 1 - P := by
    have := Finset.sum_add_sum_compl S p
    linarith
  have hQc : ∑ i ∈ Sᶜ, q i = 1 - Q := by
    have := Finset.sum_add_sum_compl S q
    linarith
  have hL1 : ∑ i, |p i - q i| = 2 * (P - Q) := by
    rw [← Finset.sum_add_sum_compl S (fun i ↦ |p i - q i|)]
    have hS : ∑ i ∈ S, |p i - q i| = P - Q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      exact abs_of_nonneg (sub_nonneg.mpr hi.2)
    have hSc : ∑ i ∈ Sᶜ, |p i - q i| = (1 - Q) - (1 - P) := by
      rw [← hQc, ← hPc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_compl, Finset.mem_filter, not_and, not_le] at hi
      exact (abs_of_neg (sub_neg.mpr (hi (Finset.mem_univ i)))).trans (neg_sub _ _)
    rw [hS, hSc]
    ring
  by_cases hSc_ne : Sᶜ.Nonempty
  swap
  · have hSc_empty : Sᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSc_ne
    have hS_univ : S = Finset.univ := by rw [← compl_compl S, hSc_empty, Finset.compl_empty]
    have hPQ_eq : P = 1 ∧ Q = 1 := by simp [P, Q, hS_univ, hp1, hq1]
    rw [hL1, hPQ_eq.1, hPQ_eq.2]
    norm_num
    have hls := log_sum_le Finset.univ (fun i _ ↦ hp i) (fun i _ ↦ hq i)
    simpa [hp1, hq1] using hls
  have hS_ne : S.Nonempty := by
    by_contra hSe
    have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSe
    have hlt : ∀ i, p i < q i := fun i ↦ by
      have hi : i ∉ S := by simp [hS_empty]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      exact hi
    have : ∑ i, p i < ∑ i, q i := Finset.sum_lt_sum (fun i _ ↦ (hlt i).le)
      (let ⟨i, _⟩ := hSc_ne; ⟨i, Finset.mem_univ i, hlt i⟩)
    linarith
  have hP_mem : P ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun i _ ↦ hp i, ?_⟩
    rw [← hp1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ hp i
  have hQ_mem : Q ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨Finset.sum_pos (fun i _ ↦ hq i) hS_ne, ?_⟩
    have hpos : 0 < 1 - Q := by
      rw [← hQc]
      exact Finset.sum_pos (fun i _ ↦ hq i) hSc_ne
    linarith
  have hbin := (InformationTheory.two_mul_sq_sub_le_massartKLBound hP_mem
    ⟨hQ_mem.1.le, hQ_mem.2.le⟩).trans
      (InformationTheory.massartKLBound_le_binaryKLDiv hP_mem hQ_mem)
  rw [InformationTheory.binaryKLDiv_def] at hbin
  have hls1 := log_sum_le S (fun i _ ↦ hp i) (fun i _ ↦ hq i)
  have hls2 := log_sum_le Sᶜ (fun i _ ↦ hp i) (fun i _ ↦ hq i)
  change P * Real.log (P / Q) ≤ ∑ i ∈ S, p i * Real.log (p i / q i) at hls1
  rw [hPc, hQc] at hls2
  rw [hL1, ← Finset.sum_add_sum_compl S (fun i ↦ p i * Real.log (p i / q i))]
  linarith

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a Hermitian matrix `A`, its Schatten-1 norm equals `∑ i, |hA.eigenvalues i|`. -/
theorem IsHermitian.schattenNorm_one_eq_sum_abs_eigenvalues {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : schattenNorm 1 A = ∑ i : n, |hA.eigenvalues i| := by
  rw [schattenNorm_one, ← traceNorm_eq_sum_singularValues, hA.kyFanTraceNorm_eq_sum_abs_eigenvalues]

/-- **Quantum Pinsker's inequality (positive definite case)**: for positive definite density
matrices `ρ` and `σ`, `(1 / 2) * ‖ρ - σ‖₁^2 ≤ Re Tr(ρ (log ρ - log σ))`. -/
theorem IsDensityMatrix.half_sq_schattenNorm_one_le_re_relativeEntropy_of_posDef
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hρ_pd : ρ.PosDef) (hσ_pd : σ.PosDef) :
    (1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2 ≤
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  let H : Matrix n n 𝕜 := ρ - σ
  have hH : H.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  let V : unitaryGroup n 𝕜 := star hH.eigenvectorUnitary
  let Vm : Matrix n n 𝕜 := (V : Matrix n n 𝕜)
  have hV_diag : Vm * H * Vmᴴ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have hconj := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hconj
    simpa [Vm, V, star_eq_conjTranspose, conjTranspose_conjTranspose] using hconj
  let ρ' : Matrix n n 𝕜 := Vm * ρ * Vmᴴ
  let σ' : Matrix n n 𝕜 := Vm * σ * Vmᴴ
  have hρ'_pd : ρ'.PosDef := posDef_conj_unitary hρ_pd V
  have hσ'_pd : σ'.PosDef := posDef_conj_unitary hσ_pd V
  have hV_iso : Vmᴴ * Vm = 1 := by
    simpa only [Vm, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.2
  have hρ' : ρ'.IsDensityMatrix := hρ.conj_of_conjTranspose_mul_self hV_iso
  have hσ' : σ'.IsDensityMatrix := hσ.conj_of_conjTranspose_mul_self hV_iso
  let p : n → ℝ := fun i ↦ RCLike.re (ρ' i i)
  let q : n → ℝ := fun i ↦ RCLike.re (σ' i i)
  have hp_pos : ∀ i, 0 ≤ p i := fun i ↦ (RCLike.pos_iff.mp hρ'_pd.diag_pos).1.le
  have hq_pos : ∀ i, 0 < q i := fun i ↦ (RCLike.pos_iff.mp hσ'_pd.diag_pos).1
  have hp_sum : ∑ i, p i = 1 := by
    simpa [p, Matrix.trace, map_sum] using hρ'.re_trace
  have hq_sum : ∑ i, q i = 1 := by
    simpa [q, Matrix.trace, map_sum] using hσ'.re_trace
  have hpq_diff (i : n) : p i - q i = hH.eigenvalues i := by
    have hsub : ρ' - σ' = Vm * H * Vmᴴ := by
      simp only [ρ', σ', H, Matrix.mul_sub, Matrix.sub_mul]
    have hij := congrArg RCLike.re (congr_fun₂ (hsub.trans hV_diag) i i)
    simpa [p, q] using hij
  have hnorm : schattenNorm 1 (ρ - σ) = ∑ i, |p i - q i| := by
    change schattenNorm 1 H = ∑ i, |p i - q i|
    rw [hH.schattenNorm_one_eq_sum_abs_eigenvalues]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hpq_diff i]
  rw [hnorm, ← re_relativeEntropy_conj_unitary V ρ σ]
  exact (classical_discrete_pinsker hp_pos hq_pos hp_sum hq_sum).trans
    (hρ'_pd.re_relativeEntropy_diagonal_le hσ'_pd)

/-- **Quantum Pinsker's inequality in trace distance (positive definite case)**:
`2 * T(ρ, σ)^2 ≤ Re Tr(ρ (log ρ - log σ))`. -/
theorem IsDensityMatrix.two_mul_sq_traceDist_le_re_relativeEntropy_of_posDef
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hρ_pd : ρ.PosDef) (hσ_pd : σ.PosDef) :
    2 * traceDist ρ σ ^ 2 ≤ RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  have h := hρ.half_sq_schattenNorm_one_le_re_relativeEntropy_of_posDef hσ hρ_pd hσ_pd
  rw [traceDist_def]
  linarith

end ClassicalAndPosDefPinsker

/-! ### Section 3: General Quantum Pinsker Inequality and 1-Strong Convexity -/

section GeneralPinsker

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Quantum Pinsker's inequality (real-valued, positive definite reference)**: for any density
matrix `ρ` and any positive definite density matrix `σ`,
`(1 / 2) * ‖ρ - σ‖₁^2 ≤ Re Tr(ρ (log ρ - log σ))`. -/
theorem IsDensityMatrix.half_sq_schattenNorm_one_le_re_relativeEntropy
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pd : σ.PosDef) :
    (1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2 ≤
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  have hstep : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (1 - ε) * ((1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2) ≤
        RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
    intro ε hε
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
    let ρε : Matrix n n 𝕜 := (1 - ε) • ρ + ε • σ
    have hρε : ρε.IsDensityMatrix :=
      convex_setOf_isDensityMatrix hρ hσ h1ε_pos.le hε.1.le (by ring)
    have hρε_pd : ρε.PosDef := by
      have hadd : (ε • σ + (1 - ε) • ρ).PosDef :=
        (hσ_pd.smul hε.1).add_posSemidef (hρ.posSemidef.smul h1ε_pos.le)
      simpa only [ρε, add_comm] using hadd
    have hpinsk := hρε.half_sq_schattenNorm_one_le_re_relativeEntropy_of_posDef hσ hρε_pd hσ_pd
    have hdiff : ρε - σ = ((1 - ε : ℝ) : 𝕜) • (ρ - σ) := by
      ext i j
      simp only [ρε, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        RCLike.real_smul_eq_coe_mul, smul_eq_mul]
      push_cast; ring
    have hnorm : schattenNorm 1 (ρε - σ) = (1 - ε) * schattenNorm 1 (ρ - σ) := by
      rw [hdiff, schattenNorm_smul zero_lt_one, RCLike.norm_ofReal, abs_of_pos h1ε_pos]
    have hrhs_eq : RCLike.re (ρε * (cfc Real.log ρε - cfc Real.log σ)).trace =
        -ρε.vonNeumannEntropy - RCLike.re (ρε * cfc Real.log σ).trace := by
      rw [mul_sub, trace_sub, map_sub,
        hρε.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
    have hconc : (1 - ε) * ρ.vonNeumannEntropy + ε * σ.vonNeumannEntropy ≤
        ρε.vonNeumannEntropy :=
      concaveOn_vonNeumannEntropy.2 hρ.posSemidef hσ.posSemidef h1ε_pos.le hε.1.le (by ring)
    have hσ_ent : ε * σ.vonNeumannEntropy + ε * RCLike.re (σ * cfc Real.log σ).trace = 0 := by
      rw [hσ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]; ring
    have hlin : RCLike.re (ρε * cfc Real.log σ).trace =
        (1 - ε) * RCLike.re (ρ * cfc Real.log σ).trace +
          ε * RCLike.re (σ * cfc Real.log σ).trace := by
      simp only [ρε, add_mul, smul_mul_assoc, trace_add, trace_smul, map_add, RCLike.smul_re]
    have hrhs_le : RCLike.re (ρε * (cfc Real.log ρε - cfc Real.log σ)).trace ≤
        (1 - ε) * RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
      have hρ_eq : RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
          -ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log σ).trace := by
        rw [mul_sub, trace_sub, map_sub,
          hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
      rw [hrhs_eq, hlin, hρ_eq, mul_sub]
      linarith
    have hcomb : (1 - ε) * ((1 - ε) * ((1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2)) ≤
        (1 - ε) * RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
      calc (1 - ε) * ((1 - ε) * ((1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2))
          = (1 / 2 : ℝ) * schattenNorm 1 (ρε - σ) ^ 2 := by rw [hnorm]; ring
        _ ≤ RCLike.re (ρε * (cfc Real.log ρε - cfc Real.log σ)).trace := hpinsk
        _ ≤ (1 - ε) * RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := hrhs_le
    exact (mul_le_mul_iff_of_pos_left h1ε_pos).mp hcomb
  have hlim : Tendsto (fun ε : ℝ ↦ (1 - ε) * ((1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2)) := by
    have hcont : Continuous fun ε : ℝ ↦ (1 - ε) * ((1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 - ε) * ((1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2) ≤
        RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace :=
    eventually_nhdsWithin_iff.mpr <|
      (eventually_lt_nhds zero_lt_one).mono fun ε hε1 hε0 ↦ hstep ε ⟨hε0, hε1⟩
  exact le_of_tendsto hlim hev

/-- Entropy-form of **quantum Pinsker's inequality** for positive definite reference `σ`:
`(1 / 2) * ‖ρ - σ‖₁^2 ≤ -S(ρ) - Re Tr(ρ log σ)`. -/
theorem IsDensityMatrix.half_sq_schattenNorm_one_le_neg_vonNeumannEntropy_sub
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pd : σ.PosDef) :
    (1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2 ≤
      -ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log σ).trace := by
  have h := hρ.half_sq_schattenNorm_one_le_re_relativeEntropy hσ hσ_pd
  rw [mul_sub, trace_sub, map_sub] at h
  rwa [hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]

/-- **Quantum Pinsker's inequality in trace distance** (real-valued, positive definite reference):
`2 * T(ρ, σ)^2 ≤ Re Tr(ρ (log ρ - log σ))`. -/
theorem IsDensityMatrix.two_mul_sq_traceDist_le_re_relativeEntropy
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pd : σ.PosDef) :
    2 * traceDist ρ σ ^ 2 ≤ RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  have h := hρ.half_sq_schattenNorm_one_le_re_relativeEntropy hσ hσ_pd
  rw [traceDist_def]
  linarith

/-- **Quantum Pinsker's inequality (general `EReal` form)**: for any two density matrices `ρ` and
`σ` (with no positive definiteness assumption on `ρ` or `σ`),
`(1 / 2) * ‖ρ - σ‖₁^2 ≤ relativeEntropy ρ σ`. -/
theorem IsDensityMatrix.half_sq_schattenNorm_one_le_relativeEntropy
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ((1 / 2 * schattenNorm 1 (ρ - σ) ^ 2 : ℝ) : EReal) ≤ relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le hker]
    exact le_top
  let W : Matrix n (SupportIdx hσ.posSemidef) 𝕜 := supportIsometry hσ.posSemidef
  have hW : Wᴴ * W = 1 := conjTranspose_mul_supportIsometry hσ.posSemidef
  let ρ' : Matrix (SupportIdx hσ.posSemidef) (SupportIdx hσ.posSemidef) 𝕜 := Wᴴ * ρ * W
  let σ' : Matrix (SupportIdx hσ.posSemidef) (SupportIdx hσ.posSemidef) 𝕜 :=
    supportState hσ.posSemidef
  have hσ'_pd : σ'.PosDef := posDef_supportState hσ.posSemidef
  have hσ'_dm : σ'.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hσ'_pd.posSemidef, (trace_supportState hσ.posSemidef).trans hσ.trace⟩
  have hσ_eq : W * σ' * Wᴴ = σ := supportIsometry_conj_supportState hσ.posSemidef
  have hρ_proj_right : ρ * (1 - W * Wᴴ) = 0 := by
    have hσ_zero : (1 - W * Wᴴ) * σ = 0 :=
      one_sub_supportIsometry_mul_conjTranspose_mul hσ.posSemidef
    have hσ_col (j : n) : σ *ᵥ ((1 - W * Wᴴ) *ᵥ Pi.single j 1) = 0 := by
      have hσ_right : σ * (1 - W * Wᴴ) = 0 := by
        have hherm1 : (1 - W * Wᴴ)ᴴ = 1 - W * Wᴴ := by
          simp [conjTranspose_sub, conjTranspose_mul]
        have h := congrArg conjTranspose hσ_zero
        simpa [conjTranspose_mul, hσ.isHermitian.eq, hherm1] using h
      rw [mulVec_mulVec, hσ_right, zero_mulVec]
    have hρ_col (j : n) : ρ *ᵥ ((1 - W * Wᴴ) *ᵥ Pi.single j 1) = 0 :=
      hker (hσ_col j)
    ext i j
    have hij := congrFun (hρ_col j) i
    rw [mulVec_mulVec, mulVec_single] at hij
    simpa using hij
  have hρ_eq : W * ρ' * Wᴴ = ρ := by
    have h1 : ρ * (W * Wᴴ) = ρ := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hρ_proj_right
      exact hρ_proj_right.symm
    have h2 : (W * Wᴴ) * ρ = ρ := by
      have hP : (W * Wᴴ)ᴴ = W * Wᴴ := by simp [conjTranspose_mul]
      have h := congrArg conjTranspose h1
      simpa [conjTranspose_mul, hρ.isHermitian.eq, hP] using h
    calc W * ρ' * Wᴴ
        = (W * Wᴴ) * ρ * (W * Wᴴ) := by simp only [ρ', Matrix.mul_assoc]
      _ = ρ * (W * Wᴴ) := by rw [h2]
      _ = ρ := h1
  have hρ'_dm : ρ'.IsDensityMatrix :=
    (isDensityMatrix_conj_iff_of_conjTranspose_mul_self hW).mp (hρ_eq.symm ▸ hρ)
  have hnorm : schattenNorm 1 (ρ - σ) = schattenNorm 1 (ρ' - σ') := by
    have hsub : ρ - σ = W * (ρ' - σ') * Wᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hρ_eq, hσ_eq]
    rw [hsub, schattenNorm_one_conj_of_conjTranspose_mul_self hW]
  have hrel : relativeEntropy ρ σ = relativeEntropy ρ' σ' := by
    have h1 := relativeEntropy_conj_of_conjTranspose_mul_self hW ρ' σ'
    rwa [hρ_eq, hσ_eq] at h1
  rw [hnorm, hrel, relativeEntropy_of_posDef hσ'_pd, EReal.coe_le_coe_iff]
  exact hρ'_dm.half_sq_schattenNorm_one_le_re_relativeEntropy hσ'_dm hσ'_pd

/-- **Quantum Pinsker's inequality in trace distance (general `EReal` form)**: for any two density
matrices `ρ` and `σ`, `2 * T(ρ, σ)^2 ≤ relativeEntropy ρ σ`. -/
theorem IsDensityMatrix.two_mul_sq_traceDist_le_relativeEntropy
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ((2 * traceDist ρ σ ^ 2 : ℝ) : EReal) ≤ relativeEntropy ρ σ := by
  have h := hρ.half_sq_schattenNorm_one_le_relativeEntropy hσ
  have heq : 2 * traceDist ρ σ ^ 2 = 1 / 2 * schattenNorm 1 (ρ - σ) ^ 2 := by
    rw [traceDist_def]; ring
  rwa [heq]

/-- **1-Strong convexity of negative von Neumann entropy** with respect to the Schatten-1 norm: for
density matrices `ρ` and `σ` with `σ.PosDef`,
`-S(σ) + Re Tr((ρ - σ)(1 + log σ)) + (1/2) ‖ρ - σ‖₁^2 ≤ -S(ρ)`. -/
theorem IsDensityMatrix.neg_vonNeumannEntropy_bregman_ge_half_sq_schattenNorm_one
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pd : σ.PosDef) :
    -σ.vonNeumannEntropy + RCLike.re ((ρ - σ) * (1 + cfc Real.log σ)).trace +
        (1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ^ 2 ≤
      -ρ.vonNeumannEntropy := by
  have hpinsk := hρ.half_sq_schattenNorm_one_le_neg_vonNeumannEntropy_sub hσ hσ_pd
  have htr : RCLike.re ((ρ - σ) * (1 + cfc Real.log σ)).trace =
      RCLike.re (ρ * cfc Real.log σ).trace + σ.vonNeumannEntropy := by
    have hmul : (ρ - σ) * (1 + cfc Real.log σ) =
        (ρ - σ) + ρ * cfc Real.log σ - σ * cfc Real.log σ := by
      rw [mul_add, mul_one, sub_mul, add_sub_assoc]
    rw [hmul, trace_sub, trace_add, map_sub, map_add, trace_sub, map_sub, hρ.re_trace, hσ.re_trace,
      hσ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    ring
  linarith

end GeneralPinsker

/-! ### Section 4: Concrete `Fin 2` Qubit Witnesses -/

section Witnesses

private lemma fin_two_half_sq_schattenNorm_one_of_sq_eq_smul_one
    {H : Matrix (Fin 2) (Fin 2) ℂ} {c : ℝ} (hc : 0 ≤ c) (hsq : Hᴴ * H = c • (1 : Matrix _ _ ℂ)) :
    (1 / 2 : ℝ) * schattenNorm 1 H ^ 2 = 2 * c := by
  have hsqrt_nn : (0 : Matrix (Fin 2) (Fin 2) ℂ) ≤ Real.sqrt c • (1 : Matrix _ _ ℂ) := by
    rw [nonneg_iff_posSemidef]
    exact PosSemidef.one.smul (Real.sqrt_nonneg c)
  have hsqrt_eq : CFC.sqrt (Hᴴ * H) = Real.sqrt c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hsq]
    refine CFC.sqrt_unique ?_ hsqrt_nn
    rw [Algebra.smul_mul_assoc, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Real.mul_self_sqrt hc]
  rw [schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, hsqrt_eq, trace_smul, trace_one]
  simp only [RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, Fintype.card_fin, Nat.cast_ofNat,
    RCLike.ofNat_re]
  rw [mul_pow, Real.sq_sqrt hc]
  ring

/-- Concrete diagonal `Fin 2` qubit witness exhibiting strict quantum Pinsker separation
`1 / 2 = 2 * T(ρ, σ)^2 < D(ρ ‖ σ) = log 2` for singular pure `ρ = diag(1, 0)` and maximally
mixed `σ = (1/2) I₂`. -/
theorem exists_strict_quantumPinsker_diagonal_fin_two :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ ¬ρ.PosDef ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧ ρ * σ = σ * ρ ∧
        2 * traceDist ρ σ ^ 2 = 1 / 2 ∧ relativeEntropy ρ σ = (Real.log 2 : EReal) ∧
        ((2 * traceDist ρ σ ^ 2 : ℝ) : EReal) < relativeEntropy ρ σ := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ if i = 0 then 1 else 0
  let σ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρ_dm : ρ.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [ρ, trace_diagonal]
  have hρ_not_pd : ¬ρ.PosDef := fun h ↦ by
    have h1 := (posDef_diagonal_iff.mp h) 1
    simp at h1
  have hσ_pd : σ.PosDef := posDef_inv_card_smul_one (m := Fin 2)
  have hσ_dm : σ.IsDensityMatrix := isDensityMatrix_inv_card_smul_one (m := Fin 2)
  have hcomm : ρ * σ = σ * ρ := by simp [σ]
  have hH_sq : (ρ - σ)ᴴ * (ρ - σ) = ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ, σ, Matrix.mul_apply, Fin.sum_univ_two, RCLike.real_smul_eq_coe_mul] <;> norm_num
  have htd : 2 * traceDist ρ σ ^ 2 = 1 / 2 := by
    have hsn := fin_two_half_sq_schattenNorm_one_of_sq_eq_smul_one (by norm_num) hH_sq
    rw [traceDist_def]
    linarith
  have hρ_idem : ρ * ρ = ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ]
  have hρ_ent : ρ.vonNeumannEntropy = 0 :=
    hρ_dm.isHermitian.vonNeumannEntropy_eq_zero_of_mul_self hρ_idem
  have hrel : relativeEntropy ρ σ = (Real.log 2 : EReal) := by
    have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]; exact bot_le
    rw [hρ_dm.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hρ_ent, neg_zero,
      zero_sub]
    have hcfc : cfc Real.log σ = (-Real.log 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [σ, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap]
      rw [Real.log_inv]
    rw [hcfc, Matrix.mul_smul, Matrix.mul_one, trace_smul, hρ_dm.trace, RCLike.smul_re,
      RCLike.one_re, mul_one, neg_neg]
  have hlt : ((2 * traceDist ρ σ ^ 2 : ℝ) : EReal) < relativeEntropy ρ σ := by
    rw [htd, hrel, EReal.coe_lt_coe_iff]
    linarith [Real.log_two_gt_d9]
  exact ⟨ρ, σ, hρ_dm, hρ_not_pd, hσ_dm, hσ_pd, hcomm, htd, hrel, hlt⟩

/-- Concrete non-commuting `Fin 2` qubit witness exhibiting strict quantum Pinsker separation
`5 / 8 = 2 * T(ρ, σ)^2 < D(ρ ‖ σ) = 2 log 2 - (1 / 2) log 3` between the `|+⟩⟨+|` state and
`diag(3 / 4, 1 / 4)`. -/
theorem exists_strict_quantumPinsker_noncomm_fin_two :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ ¬ρ.PosDef ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧ ρ * σ ≠ σ * ρ ∧
        2 * traceDist ρ σ ^ 2 = 5 / 8 ∧
        relativeEntropy ρ σ = ((2 * Real.log 2 - 1 / 2 * Real.log 3 : ℝ) : EReal) ∧
        ((2 * traceDist ρ σ ^ 2 : ℝ) : EReal) < relativeEntropy ρ σ := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (2⁻¹ : ℂ)
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ if i = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)
  have hρ_psd : ρ.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [ρ], fun x ↦ ?_⟩
    have hid : star x ⬝ᵥ ρ *ᵥ x = ((2⁻¹ : ℝ) : ℂ) * ((x 0 + x 1) * star (x 0 + x 1)) := by
      simp only [dotProduct, mulVec, ρ, of_apply, Fin.sum_univ_two, Pi.star_apply, star_add]
      norm_num; ring
    rw [hid, RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_mul]
    exact_mod_cast mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (Complex.normSq_nonneg _)
  have hρ_dm : ρ.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨hρ_psd, ?_⟩
    simp only [ρ, Matrix.trace, Matrix.diag_apply, of_apply, Fin.sum_univ_two]
    norm_num
  have hρ_not_pd : ¬ρ.PosDef := fun h ↦ by
    have hpos := h.re_dotProduct_pos (x := ![1, -1]) (by
      intro h0
      have := congrFun h0 0
      simp at this)
    simp [dotProduct, mulVec, ρ, Fin.sum_univ_two] at hpos
  have hσ_pd : σ.PosDef := by
    rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hσ_dm : σ.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨hσ_pd.posSemidef, ?_⟩
    simp only [σ, trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hnoncomm : ρ * σ ≠ σ * ρ := by
    intro h
    have h01 := congr_fun₂ h 0 1
    simp [ρ, σ, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hH_sq : (ρ - σ)ᴴ * (ρ - σ) = ((5 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ, σ, Matrix.mul_apply, Fin.sum_univ_two, RCLike.real_smul_eq_coe_mul] <;> norm_num
  have htd : 2 * traceDist ρ σ ^ 2 = 5 / 8 := by
    have hsn := fin_two_half_sq_schattenNorm_one_of_sq_eq_smul_one (by norm_num) hH_sq
    rw [traceDist_def]
    linarith
  have hρ_idem : ρ * ρ = ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ, Matrix.mul_apply]
  have hρ_ent : ρ.vonNeumannEntropy = 0 :=
    hρ_dm.isHermitian.vonNeumannEntropy_eq_zero_of_mul_self hρ_idem
  have hrel : relativeEntropy ρ σ = ((2 * Real.log 2 - 1 / 2 * Real.log 3 : ℝ) : EReal) := by
    have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]; exact bot_le
    rw [hρ_dm.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hρ_ent, neg_zero,
      zero_sub, EReal.coe_eq_coe_iff]
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 4 else 1 / 4
    have hσ_eq : σ = diagonal fun i ↦ RCLike.ofReal (d i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σ, d]
    rw [hσ_eq, cfc_diagonal_ofReal d Real.log]
    have htr : RCLike.re (ρ * diagonal fun i ↦ RCLike.ofReal (Real.log (d i)) (K := ℂ)).trace =
        (1 / 2 : ℝ) * Real.log (3 / 4) + (1 / 2 : ℝ) * Real.log (1 / 4) := by
      simp only [ρ, d, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Fin.sum_univ_two,
        of_apply, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, map_add]
      norm_num [Complex.mul_re]
    rw [htr, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlt : ((2 * traceDist ρ σ ^ 2 : ℝ) : EReal) < relativeEntropy ρ σ := by
    rw [htd, hrel, EReal.coe_lt_coe_iff]
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
      simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have hlog3 : Real.log 3 = Real.log (3 / 2 : ℝ) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith [Real.log_two_gt_d9]
  exact ⟨ρ, σ, hρ_dm, hρ_not_pd, hσ_dm, hσ_pd, hnoncomm, htd, hrel, hlt⟩

/-- Saturation witness on `Fin 2`: at the maximally mixed state `ρ = (1/2) I₂`, both sides of
quantum Pinsker's inequality vanish (`2 * T(ρ, ρ)^2 = 0 = D(ρ ‖ ρ)`). -/
theorem exists_eq_quantumPinsker_fin_two :
    ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ ρ.PosDef ∧
        2 * traceDist ρ ρ ^ 2 = 0 ∧ relativeEntropy ρ ρ = 0 ∧
        ((2 * traceDist ρ ρ ^ 2 : ℝ) : EReal) = relativeEntropy ρ ρ := by
  refine ⟨(2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
    isDensityMatrix_inv_card_smul_one (m := Fin 2),
    posDef_inv_card_smul_one (m := Fin 2), ?_, relativeEntropy_self _, ?_⟩ <;>
    simp

end Witnesses

end Matrix
