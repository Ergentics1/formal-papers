module

public import PaperLib.Analysis.Matrix.LiebConcavity
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Data Processing Inequality, Strong Subadditivity, and Weak Monotonicity of Quantum Entropy

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
establishes:
1. Strict positivity preservation (`PosDef`) under left and right partial traces.
2. Isometric and unitary invariance of Umegaki relative entropy together with an explicit finite
   random-unitary twirling identity representing `M.partialTraceRight ⊗ₖ (card n)⁻¹ • 1` as a
   uniform unitary average.
3. The quantum data processing inequality for partial traces on positive definite states via joint
   convexity of relative entropy.
4. Strong subadditivity of von Neumann entropy (Lieb–Ruskai, 1973) on tripartite systems `α × β × γ`
   for positive definite matrices, general positive semidefinite matrices (via positive-definite
   convex interpolation and entropy concavity/subadditivity squeezing), and density matrices.
5. Matrix-transpose and Gram-partner invariance of von Neumann entropy, Schmidt purification of any
   positive semidefinite matrix, and weak monotonicity (and its subsystem-swapped form).
6. Orthogonal projector (`Pᴴ = P`, `P * P = P`) positivity, rank-trace identity, zero entropy, and
   maximal subspace entropy `log (re Tr P)`.
7. Concrete qubit witnesses: strict strong subadditivity for the three-qubit GHZ state and
   violation of strong subadditivity for a unit-trace Hermitian indefinite matrix.

## Main declarations

- `Matrix.PosDef.partialTraceRight`, `Matrix.PosDef.partialTraceLeft`.
- `Matrix.relativeEntropy_conj_of_conjTranspose_mul_self`,
  `Matrix.relativeEntropy_conj_of_unitary`, `Matrix.partialTraceRight_eq_avg_unitary_conj`.
- `Matrix.PosDef.re_relativeEntropy_partialTraceRight_le`,
  `PaperLib.InformationTheory.QuantumEntropy.PosDef.relativeEntropy_partialTraceRight_le`,
  `Matrix.PosDef.re_relativeEntropy_partialTraceLeft_le`,
  `Matrix.PosDef.relativeEntropy_partialTraceLeft_le`.
- `Matrix.PosDef.strongSubadditivity`, `Matrix.PosSemidef.strongSubadditivity`,
  `Matrix.IsDensityMatrix.strongSubadditivity`.
- `Matrix.vonNeumannEntropy_transpose`, `Matrix.vonNeumannEntropy_conjTranspose_mul_self`,
  `Matrix.vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_pure`,
  `Matrix.PosSemidef.exists_purification`, `Matrix.PosSemidef.weakMonotonicity`,
  `Matrix.IsDensityMatrix.weakMonotonicity`, `Matrix.PosSemidef.weakMonotonicity_swap`,
  `Matrix.IsDensityMatrix.weakMonotonicity_swap`.
- `Matrix.IsHermitian.posSemidef_of_isIdempotentElem`,
  `Matrix.IsHermitian.rank_eq_re_trace_of_isIdempotentElem`,
  `Matrix.IsHermitian.vonNeumannEntropy_of_isIdempotentElem`,
  `Matrix.IsHermitian.vonNeumannEntropy_inv_re_trace_smul_of_isIdempotentElem`.
- `Matrix.exists_ghz_strict_strongSubadditivity`,
  `Matrix.exists_not_posSemidef_violating_strongSubadditivity`.

## References

- E. H. Lieb and M. B. Ruskai, *Proof of the strong subadditivity of quantum-mechanical entropy*,
  J. Math. Phys. 14 (1973), 1938–1941.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  edition, Cambridge University Press (2010), Chapter 11.
- M. B. Ruskai, *Inequalities for quantum entropy: a review with conditions for equality*,
  J. Math. Phys. 43 (2002), 4358–4375.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Kronecker Matrix

namespace Matrix

/-! ### Section 1: Isometric Invariance and Random-Unitary Twirling -/

section TwirlingAndInvariance

private lemma ker_mulVecLin_le_conj_iff {𝕜 m n : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) (ρ σ : Matrix m m 𝕜) :
    LinearMap.ker (W * σ * Wᴴ).mulVecLin ≤ LinearMap.ker (W * ρ * Wᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  refine ⟨fun h v hv ↦ ?_, fun h y hy ↦ ?_⟩
  · simp only [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    have hWσ : (W * σ * Wᴴ) *ᵥ (W *ᵥ v) = 0 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec v Wᴴ W, hW, one_mulVec, hv, mulVec_zero]
    have hWρ : (W * ρ * Wᴴ) *ᵥ (W *ᵥ v) = 0 := h hWσ
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec v Wᴴ W, hW, one_mulVec] at hWρ
    calc
      ρ *ᵥ v = (Wᴴ * W) *ᵥ (ρ *ᵥ v) := by rw [hW, one_mulVec]
      _ = Wᴴ *ᵥ (W *ᵥ (ρ *ᵥ v)) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hWρ, mulVec_zero]
  · simp only [LinearMap.mem_ker, mulVecLin_apply] at hy ⊢
    have hσ : σ *ᵥ (Wᴴ *ᵥ y) = 0 := by
      have h1 := congrArg (Wᴴ *ᵥ ·) hy
      rw [mulVec_zero, mulVec_mulVec, ← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Wᴴ, hW,
        Matrix.one_mul, ← mulVec_mulVec] at h1
      exact h1
    have hρ : ρ *ᵥ (Wᴴ *ᵥ y) = 0 := h hσ
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hρ, mulVec_zero]

private lemma trace_mul_cfc_log_sub_conj {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) (ρ σ : Matrix m m 𝕜) :
    ((W * ρ * Wᴴ) * (cfc Real.log (W * ρ * Wᴴ) - cfc Real.log (W * σ * Wᴴ))).trace =
      (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  rw [cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ,
    cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ]
  have hsub : W * cfc Real.log ρ * Wᴴ - W * cfc Real.log σ * Wᴴ =
      W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hmul : (W * ρ * Wᴴ) * (W * cfc Real.log ρ * Wᴴ - W * cfc Real.log σ * Wᴴ) =
      W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
    rw [hsub]
    calc
      (W * ρ * Wᴴ) * (W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ)
          = W * (ρ * (Wᴴ * W) * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
            simp only [Matrix.mul_assoc]
      _ = W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by rw [hW, Matrix.mul_one]
  rw [hmul, trace_conj_of_conjTranspose_mul_self hW]

/-- Umegaki relative entropy is invariant under isometric conjugation `ρ ↦ W * ρ * Wᴴ`
(`Wᴴ * W = 1`). -/
theorem relativeEntropy_conj_of_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) (ρ σ : Matrix m m 𝕜) :
    relativeEntropy (W * ρ * Wᴴ) (W * σ * Wᴴ) = relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hker' : LinearMap.ker (W * σ * Wᴴ).mulVecLin ≤
        LinearMap.ker (W * ρ * Wᴴ).mulVecLin :=
      (ker_mulVecLin_le_conj_iff hW ρ σ).mpr hker
    rw [relativeEntropy_of_ker_le hker, relativeEntropy_of_ker_le hker',
      trace_mul_cfc_log_sub_conj hW ρ σ]
  · have hker' : ¬ LinearMap.ker (W * σ * Wᴴ).mulVecLin ≤
        LinearMap.ker (W * ρ * Wᴴ).mulVecLin :=
      mt (ker_mulVecLin_le_conj_iff hW ρ σ).mp hker
    rw [relativeEntropy_of_not_ker_le hker, relativeEntropy_of_not_ker_le hker']

/-- Umegaki relative entropy is invariant under simultaneous unitary conjugation. -/
theorem relativeEntropy_conj_of_unitary {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {U : Matrix m m 𝕜} (hU : U ∈ Matrix.unitaryGroup m 𝕜) (ρ σ : Matrix m m 𝕜) :
    relativeEntropy (U * ρ * Uᴴ) (U * σ * Uᴴ) = relativeEntropy ρ σ :=
  relativeEntropy_conj_of_conjTranspose_mul_self
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU) ρ σ

private def twirlSign (𝕜 : Type*) [Ring 𝕜] {n : Type*} (s : n → Bool) (y : n) : 𝕜 :=
  if s y then 1 else -1

private lemma twirlSign_mul_star {𝕜 : Type*} [RCLike 𝕜] {n : Type*} (s : n → Bool) (y : n) :
    twirlSign 𝕜 s y * star (twirlSign 𝕜 s y) = 1 := by
  by_cases h : s y <;> simp [twirlSign, h]

private lemma star_twirlSign_mul {𝕜 : Type*} [RCLike 𝕜] {n : Type*} (s : n → Bool) (y : n) :
    star (twirlSign 𝕜 s y) * twirlSign 𝕜 s y = 1 := by
  by_cases h : s y <;> simp [twirlSign, h]

private lemma sum_twirlSign_mul_star {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (u v : n) :
    ∑ s : n → Bool, twirlSign 𝕜 s u * star (twirlSign 𝕜 s v) =
      if u = v then (Fintype.card (n → Bool) : 𝕜) else 0 := by
  split_ifs with huv
  · subst huv
    simp_rw [twirlSign_mul_star, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · let f : (n → Bool) → (n → Bool) := fun s ↦ Function.update s u (!s u)
    have hinv : Function.Involutive f := fun s ↦ by
      ext w
      by_cases hw : w = u <;> simp [f, hw]
    let e : (n → Bool) ≃ (n → Bool) := hinv.toPerm f
    have hflip : ∀ s : n → Bool,
        twirlSign 𝕜 (e s) u * star (twirlSign 𝕜 (e s) v) =
          -(twirlSign 𝕜 s u * star (twirlSign 𝕜 s v)) := fun s ↦ by
      have hsu : twirlSign 𝕜 (e s) u = -twirlSign 𝕜 s u := by
        dsimp only [e, Function.Involutive.coe_toPerm, f]
        cases hs : s u <;> simp [twirlSign, hs]
      have hsv : twirlSign 𝕜 (e s) v = twirlSign 𝕜 s v := by
        dsimp only [e, Function.Involutive.coe_toPerm, f]
        simp [twirlSign, Function.update_of_ne (Ne.symm huv)]
      rw [hsu, hsv, neg_mul]
    set S : 𝕜 := ∑ s : n → Bool, twirlSign 𝕜 s u * star (twirlSign 𝕜 s v)
    have hS : S = -S := by
      dsimp only [S]
      conv_lhs => rw [← Equiv.sum_comp e]
      simp_rw [hflip, Finset.sum_neg_distrib]
    have hadd : S + S = 0 := add_eq_zero_iff_eq_neg.mpr hS
    rw [← two_mul] at hadd
    exact (mul_eq_zero.mp hadd).resolve_left two_ne_zero

private def twirlShift {𝕜 n : Type*} [Ring 𝕜] [Fintype n]
    (e : n ≃ Fin (Fintype.card n)) (s : n → Bool) (a : Fin (Fintype.card n)) :
    Matrix n n 𝕜 :=
  Matrix.of fun x y ↦ if e x = e y + a then twirlSign 𝕜 s y else 0

private lemma conjTranspose_mul_twirlShift {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (e : n ≃ Fin (Fintype.card n)) (s : n → Bool)
    (a : Fin (Fintype.card n)) :
    (twirlShift e s a)ᴴ * twirlShift (𝕜 := 𝕜) e s a = 1 := by
  ext y y'
  simp only [Matrix.mul_apply, conjTranspose_apply, twirlShift, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm (e y + a))]
  · simp only [e.apply_symm_apply, ↓reduceIte]
    by_cases hy : y = y'
    · subst hy; simpa using star_twirlSign_mul (𝕜 := 𝕜) s y
    · have hne : e y + a ≠ e y' + a := fun h ↦ hy (e.injective (add_right_cancel h))
      simp [hy, hne]
  · intro x _ hx
    have hne : e x ≠ e y + a := fun h ↦ hx (e.injective (by simpa using h))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma twirlShift_mul_conjTranspose {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [NeZero (Fintype.card n)] (e : n ≃ Fin (Fintype.card n)) (s : n → Bool)
    (a : Fin (Fintype.card n)) :
    twirlShift (𝕜 := 𝕜) e s a * (twirlShift e s a)ᴴ = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, conjTranspose_apply, twirlShift, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm (e x - a))]
  · simp only [e.apply_symm_apply, sub_add_cancel, ↓reduceIte]
    by_cases hx : x = x'
    · subst hx; simpa using twirlSign_mul_star (𝕜 := 𝕜) s (e.symm (e x - a))
    · have hne : e x' ≠ e x := fun h ↦ hx (e.injective h.symm)
      simp [hx, hne]
  · intro y _ hy
    have hne : e x ≠ e y + a := fun h ↦
      hy (e.injective (by simpa using eq_sub_of_add_eq h.symm))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Random-unitary twirling identity**: for nonempty `n`, there is a finite family of unitaries
`U : Fin k → Matrix n n 𝕜` (`0 < k`) whose uniform conjugation average over the second subsystem
sends every bipartite matrix `M : Matrix (m × n) (m × n) 𝕜` to
`M.partialTraceRight ⊗ₖ ((Fintype.card n : ℝ)⁻¹ • 1)`. -/
theorem partialTraceRight_eq_avg_unitary_conj {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n] :
    ∃ (k : ℕ) (U : Fin k → Matrix n n 𝕜), 0 < k ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      ∀ M : Matrix (m × n) (m × n) 𝕜,
        (k : ℝ)⁻¹ • ∑ i : Fin k,
          ((1 : Matrix m m 𝕜) ⊗ₖ U i) * M * ((1 : Matrix m m 𝕜) ⊗ₖ U i)ᴴ =
            M.partialTraceRight ⊗ₖ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)) := by
  have : NeZero (Fintype.card n) := ⟨Fintype.card_ne_zero⟩
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let G := (n → Bool) × Fin (Fintype.card n)
  let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let V : G → Matrix n n 𝕜 := fun g ↦ twirlShift e g.1 g.2
  refine ⟨Fintype.card G, fun i ↦ V (eG.symm i), Fintype.card_pos, fun i ↦
    ⟨conjTranspose_mul_twirlShift e _ _, twirlShift_mul_conjTranspose e _ _⟩, fun M ↦ ?_⟩
  have hsum_eq :
      ∑ i : Fin (Fintype.card G),
        ((1 : Matrix m m 𝕜) ⊗ₖ V (eG.symm i)) * M * ((1 : Matrix m m 𝕜) ⊗ₖ V (eG.symm i))ᴴ =
      ∑ g : G, ((1 : Matrix m m 𝕜) ⊗ₖ V g) * M * ((1 : Matrix m m 𝕜) ⊗ₖ V g)ᴴ :=
    Equiv.sum_comp eG.symm
      (fun g : G ↦ ((1 : Matrix m m 𝕜) ⊗ₖ V g) * M * ((1 : Matrix m m 𝕜) ⊗ₖ V g)ᴴ)
  rw [hsum_eq]
  ext ⟨i, x⟩ ⟨j, x'⟩
  have hterm (s : n → Bool) (a : Fin (Fintype.card n)) :
      ((((1 : Matrix m m 𝕜) ⊗ₖ twirlShift e s a) * M *
          ((1 : Matrix m m 𝕜) ⊗ₖ twirlShift e s a)ᴴ : Matrix (m × n) (m × n) 𝕜))
        (i, x) (j, x') =
        M (i, e.symm (e x - a)) (j, e.symm (e x' - a)) *
          (twirlSign 𝕜 s (e.symm (e x - a)) * star (twirlSign 𝕜 s (e.symm (e x' - a)))) := by
    let y : n := e.symm (e x - a)
    let y' : n := e.symm (e x' - a)
    have hL : ((((1 : Matrix m m 𝕜) ⊗ₖ twirlShift e s a) * M : Matrix (m × n) (m × n) 𝕜))
        (i, x) (j, y') = twirlSign 𝕜 s y * M (i, y) (j, y') := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single y]
        · simp [kroneckerMap_apply, twirlShift, y]
        · intro k _ hk
          have hne : e x ≠ e k + a := fun h ↦
            hk (e.injective (by simpa [y] using eq_sub_of_add_eq h.symm))
          simp [kroneckerMap_apply, twirlShift, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [kroneckerMap_apply, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single y']
      · rw [hL]
        simp only [conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply_eq,
          twirlShift, Matrix.of_apply, e.apply_symm_apply, sub_add_cancel, ↓reduceIte,
          one_mul, y', y]
        change twirlSign 𝕜 s (e.symm (e x - a)) * M (i, e.symm (e x - a)) (j, e.symm (e x' - a)) *
            star (twirlSign 𝕜 s (e.symm (e x' - a))) = _
        ring
      · intro k _ hk
        have hne : e x' ≠ e k + a := fun h ↦
          hk (e.injective (by simpa [y'] using eq_sub_of_add_eq h.symm))
        simp [conjTranspose_apply, kroneckerMap_apply, twirlShift, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [conjTranspose_apply, kroneckerMap_apply, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.smul_apply, Matrix.sum_apply, RCLike.real_smul_eq_coe_mul, Fintype.sum_prod_type]
  simp only [V, hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_twirlSign_mul_star]
  have hbool_ne : (Fintype.card (n → Bool) : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardG : (Fintype.card G : ℝ) =
      (Fintype.card (n → Bool) : ℝ) * (Fintype.card n : ℝ) := by
    simp [G, Fintype.card_prod, Fintype.card_fin]
  by_cases hx : x = x'
  · subst hx
    simp only [↓reduceIte, mul_comm _ (Fintype.card (n → Bool) : 𝕜), ← Finset.mul_sum]
    have hpt : ∑ a : Fin (Fintype.card n),
        M (i, e.symm (e x - a)) (j, e.symm (e x - a)) = M.partialTraceRight i j := by
      rw [partialTraceRight_apply]
      exact Equiv.sum_comp ((Equiv.subLeft (e x)).trans e.symm)
        (fun k ↦ M (i, k) (j, k))
    have hRHS : (M.partialTraceRight ⊗ₖ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)))
        (i, x) (j, x) = M.partialTraceRight i j * ((Fintype.card n : 𝕜)⁻¹) := by
      simp [kroneckerMap_apply, RCLike.real_smul_eq_coe_mul]
    rw [hpt, hRHS, hcardG]
    push_cast
    field_simp [hbool_ne]
  · have hne (a : Fin (Fintype.card n)) :
        e.symm (e x - a) ≠ e.symm (e x' - a) := fun h ↦
      hx (e.injective (sub_left_injective (e.symm.injective h)))
    simp [hne, hx, kroneckerMap_apply]

end TwirlingAndInvariance

/-! ### Section 3: Data Processing Inequality for Partial Trace -/

section DataProcessing

private lemma posDef_conj_of_unitary {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {U ρ : Matrix m m 𝕜} (hU2 : U * Uᴴ = 1) (hρ : ρ.PosDef) : (U * ρ * Uᴴ).PosDef := by
  have hHerm : (U * ρ * Uᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hρ.isHermitian.eq, Matrix.mul_assoc]
  have hvec (x : m → 𝕜) : star x ᵥ* U = star (Uᴴ *ᵥ x) := by
    ext p
    simp only [vecMul, dotProduct, Pi.star_apply, mulVec, conjTranspose_apply, star_sum,
      star_mul, star_star]
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hx' : Uᴴ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    have h1 := congrArg (U *ᵥ ·) h0
    rw [mulVec_mulVec, hU2, one_mulVec, mulVec_zero] at h1
    exact h1
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvec]
  exact hρ.dotProduct_mulVec_pos hx'

private lemma partialTraceRight_submatrix_prodComm {R m n : Type*} [AddCommMonoid R]
    [Fintype m] (M : Matrix (m × n) (m × n) R) :
    (M.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)).partialTraceRight =
      M.partialTraceLeft := by
  ext i j
  simp [partialTraceRight_apply, partialTraceLeft_apply]

private lemma re_relativeEntropy_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : n ≃ m) (ρ σ : Matrix m m 𝕜) :
    RCLike.re ((ρ.submatrix e e) *
        (cfc Real.log (ρ.submatrix e e) - cfc Real.log (σ.submatrix e e))).trace =
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id
  have hW : Wᴴ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply, W]
    rw [Fintype.sum_eq_single (e.symm i)]
    · simp
    · intro k hk
      have hki : e k ≠ i := fun h ↦ hk (e.injective (by simpa using h))
      simp [hki]
  have hconj (X : Matrix m m 𝕜) : X.submatrix e e = W * X * Wᴴ := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply, W]
  rw [hconj ρ, hconj σ, trace_mul_cfc_log_sub_conj hW ρ σ]

/-- **Data processing inequality for right partial trace** (real-valued trace form on positive
definite matrices): `D(Tr₂ ρ ‖ Tr₂ σ) ≤ D(ρ ‖ σ)`. -/
theorem PosDef.re_relativeEntropy_partialTraceRight_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    RCLike.re (ρ.partialTraceRight *
        (cfc Real.log ρ.partialTraceRight - cfc Real.log σ.partialTraceRight)).trace ≤
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  obtain ⟨k, U, hk, hU, havg⟩ := partialTraceRight_eq_avg_unitary_conj (𝕜 := 𝕜) (m := m) (n := n)
  let τ : Matrix n n 𝕜 := (Fintype.card n : ℝ)⁻¹ • 1
  have hτ : τ.PosDef := posDef_inv_card_smul_one
  have hτ_tr : τ.trace = 1 := isDensityMatrix_inv_card_smul_one.trace
  have hρA : ρ.partialTraceRight.PosDef := hρ.partialTraceRight
  have hσA : σ.partialTraceRight.PosDef := hσ.partialTraceRight
  have hsub_kron : (cfc Real.log ρ.partialTraceRight - cfc Real.log σ.partialTraceRight) ⊗ₖ
      (1 : Matrix n n 𝕜) =
      cfc Real.log ρ.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) -
        cfc Real.log σ.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [sub_mul]
  have hkron_ent : RCLike.re ((ρ.partialTraceRight ⊗ₖ τ) *
      (cfc Real.log (ρ.partialTraceRight ⊗ₖ τ) -
        cfc Real.log (σ.partialTraceRight ⊗ₖ τ))).trace =
      RCLike.re (ρ.partialTraceRight *
        (cfc Real.log ρ.partialTraceRight - cfc Real.log σ.partialTraceRight)).trace := by
    rw [hρA.cfc_log_kronecker hτ, hσA.cfc_log_kronecker hτ,
      add_sub_add_right_eq_sub, ← hsub_kron, ← mul_kronecker_mul, Matrix.mul_one,
      trace_kronecker, hτ_tr, mul_one]
  let W : Fin k → Matrix (m × n) (m × n) 𝕜 := fun i ↦ (1 : Matrix m m 𝕜) ⊗ₖ U i
  have hW1 (i : Fin k) : (W i)ᴴ * W i = 1 := by
    rw [show (W i)ᴴ = (1 : Matrix m m 𝕜) ⊗ₖ (U i)ᴴ by
      rw [conjTranspose_kronecker, conjTranspose_one], ← mul_kronecker_mul, Matrix.mul_one,
      (hU i).1, one_kronecker_one]
  have hW2 (i : Fin k) : W i * (W i)ᴴ = 1 := by
    rw [show (W i)ᴴ = (1 : Matrix m m 𝕜) ⊗ₖ (U i)ᴴ by
      rw [conjTranspose_kronecker, conjTranspose_one], ← mul_kronecker_mul, Matrix.mul_one,
      (hU i).2, one_kronecker_one]
  let p : Fin k → Matrix (m × n) (m × n) 𝕜 × Matrix (m × n) (m × n) 𝕜 :=
    fun i ↦ (W i * ρ * (W i)ᴴ, W i * σ * (W i)ᴴ)
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      p i ∈ ({A : Matrix (m × n) (m × n) 𝕜 | A.PosDef} ×ˢ
        {B : Matrix (m × n) (m × n) 𝕜 | B.PosDef}) := fun i _ ↦
    ⟨posDef_conj_of_unitary (hW2 i) hρ, posDef_conj_of_unitary (hW2 i) hσ⟩
  have hw1 : ∑ _i : Fin k, (k : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk.ne']
  have hconv := (convexOn_re_relativeEntropy_posDef (𝕜 := 𝕜) (n := m × n)).map_sum_le
    (fun _ _ ↦ by positivity) hw1 hmem
  have hsum1 : (∑ i : Fin k, (k : ℝ)⁻¹ • p i).1 = ρ.partialTraceRight ⊗ₖ τ := by
    rw [Prod.fst_sum]
    simp only [p, Prod.smul_fst, ← Finset.smul_sum]
    exact havg ρ
  have hsum2 : (∑ i : Fin k, (k : ℝ)⁻¹ • p i).2 = σ.partialTraceRight ⊗ₖ τ := by
    rw [Prod.snd_sum]
    simp only [p, Prod.smul_snd, ← Finset.smul_sum]
    exact havg σ
  rw [show ∑ i : Fin k, (k : ℝ)⁻¹ • p i = (ρ.partialTraceRight ⊗ₖ τ, σ.partialTraceRight ⊗ₖ τ)
    from Prod.ext hsum1 hsum2] at hconv
  have hrhs : ∑ i : Fin k, (k : ℝ)⁻¹ •
      RCLike.re ((p i).1 * (cfc Real.log (p i).1 - cfc Real.log (p i).2)).trace =
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
    simp only [p, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [trace_mul_cfc_log_sub_conj (hW1 i) ρ σ]]
    rw [← Finset.sum_mul, hw1, one_mul]
  linarith [hkron_ent, hconv, hrhs]

/-- **Data processing inequality for left partial trace** (real-valued trace form on positive
definite matrices): `D(Tr₁ ρ ‖ Tr₁ σ) ≤ D(ρ ‖ σ)`. -/
theorem PosDef.re_relativeEntropy_partialTraceLeft_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty m]
    {ρ σ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    RCLike.re (ρ.partialTraceLeft *
        (cfc Real.log ρ.partialTraceLeft - cfc Real.log σ.partialTraceLeft)).trace ≤
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  let e : (n × m) ≃ (m × n) := Equiv.prodComm n m
  have hle := (hρ.submatrix e.injective).re_relativeEntropy_partialTraceRight_le
    (hσ.submatrix e.injective)
  rw [partialTraceRight_submatrix_prodComm, partialTraceRight_submatrix_prodComm,
    re_relativeEntropy_submatrix_equiv e ρ σ] at hle
  exact hle

/-- **Data processing inequality for left partial trace** (`EReal`-valued `relativeEntropy` form
on positive definite matrices): `D(Tr₁ ρ ‖ Tr₁ σ) ≤ D(ρ ‖ σ)`. -/
theorem PosDef.relativeEntropy_partialTraceLeft_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty m]
    {ρ σ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    relativeEntropy ρ.partialTraceLeft σ.partialTraceLeft ≤ relativeEntropy ρ σ := by
  rw [relativeEntropy_of_posDef hσ.partialTraceLeft, relativeEntropy_of_posDef hσ,
    EReal.coe_le_coe_iff]
  exact hρ.re_relativeEntropy_partialTraceLeft_le hσ

end DataProcessing

end Matrix

namespace PaperLib.InformationTheory.QuantumEntropy

open _root_.Matrix

/-- **Data processing inequality for right partial trace** (`EReal`-valued `relativeEntropy`
form on positive definite matrices over any `[RCLike 𝕜]`): `D(Tr₂ ρ ‖ Tr₂ σ) ≤ D(ρ ‖ σ)`. -/
theorem PosDef.relativeEntropy_partialTraceRight_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    relativeEntropy ρ.partialTraceRight σ.partialTraceRight ≤ relativeEntropy ρ σ := by
  rw [relativeEntropy_of_posDef hσ.partialTraceRight, relativeEntropy_of_posDef hσ,
    EReal.coe_le_coe_iff]
  exact hρ.re_relativeEntropy_partialTraceRight_le hσ

end PaperLib.InformationTheory.QuantumEntropy

namespace Matrix

/-! ### Section 4: Strong Subadditivity (Lieb–Ruskai) -/

section StrongSubadditivity

private lemma strongSubadditivity_of_isEmpty {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (h : IsEmpty α ∨ IsEmpty β ∨ IsEmpty γ) (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) :
    ρ.vonNeumannEntropy + ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ρ.partialTraceLeft.vonNeumannEntropy := by
  rcases h with hα | hβ | hγ
  · have hρ0 : ρ = 0 := Subsingleton.elim _ _
    subst hρ0
    simp
  · have hρ0 : ρ = 0 := Subsingleton.elim _ _
    subst hρ0
    simp
  · have hρ0 : ρ = 0 := Subsingleton.elim _ _
    subst hρ0
    simp

/-- **Strong subadditivity of von Neumann entropy (Lieb–Ruskai)** for positive definite tripartite
matrices `ρ : Matrix (α × β × γ) (α × β × γ) 𝕜`:
`S(ρ_{ABC}) + S(ρ_B) ≤ S(ρ_{AB}) + S(ρ_{BC})`. -/
theorem PosDef.strongSubadditivity {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜} (hρ : ρ.PosDef) :
    ρ.vonNeumannEntropy + ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ρ.partialTraceLeft.vonNeumannEntropy := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact strongSubadditivity_of_isEmpty (Or.inl hα) ρ
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact strongSubadditivity_of_isEmpty (Or.inr (Or.inl hβ)) ρ
  rcases isEmpty_or_nonempty γ with hγ | hγ
  · exact strongSubadditivity_of_isEmpty (Or.inr (Or.inr hγ)) ρ
  let e : (α × β) × γ ≃ α × β × γ := Equiv.prodAssoc α β γ
  let ρt : Matrix ((α × β) × γ) ((α × β) × γ) 𝕜 := ρ.submatrix e e
  have hρt : ρt.PosDef := hρ.submatrix e.injective
  let ρAB : Matrix (α × β) (α × β) 𝕜 := ρt.partialTraceRight
  have hρAB : ρAB.PosDef := hρt.partialTraceRight
  let σt : Matrix ((α × β) × γ) ((α × β) × γ) 𝕜 := ρAB ⊗ₖ (1 : Matrix γ γ 𝕜)
  have hσt : σt.PosDef := hρAB.kronecker PosDef.one
  let σ : Matrix (α × β × γ) (α × β × γ) 𝕜 := σt.submatrix e.symm e.symm
  have hσ : σ.PosDef := hσt.submatrix e.symm.injective
  have hlog1 : cfc Real.log (1 : Matrix γ γ 𝕜) = 0 := by
    rw [cfc_apply_one (R := ℝ), Algebra.algebraMap_eq_smul_one, Real.log_one, zero_smul]
  have hlog_σt : cfc Real.log σt = cfc Real.log ρAB ⊗ₖ (1 : Matrix γ γ 𝕜) := by
    rw [hρAB.cfc_log_kronecker PosDef.one, hlog1, kronecker_zero, add_zero]
  have hρB : ρ.partialTraceLeft.partialTraceRight.PosDef := hρ.partialTraceLeft.partialTraceRight
  have hσL : σ.partialTraceLeft =
      ρ.partialTraceLeft.partialTraceRight ⊗ₖ (1 : Matrix γ γ 𝕜) := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [partialTraceLeft_apply, partialTraceRight_apply, σ, submatrix_apply, σt,
      kronecker_apply, Matrix.one_apply, ρAB, ρt, e, Equiv.prodAssoc_symm_apply]
    rw [← Finset.sum_mul, Finset.sum_comm]
    rfl
  have hlog_σL : cfc Real.log σ.partialTraceLeft =
      cfc Real.log ρ.partialTraceLeft.partialTraceRight ⊗ₖ (1 : Matrix γ γ 𝕜) := by
    rw [hσL, hρB.cfc_log_kronecker PosDef.one, hlog1, kronecker_zero, add_zero]
  have hrhs_eq : RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
      -ρ.vonNeumannEntropy + ρAB.vonNeumannEntropy := by
    have he_sub : σ.submatrix e e = σt := by
      ext p q; simp [σ]
    rw [← re_relativeEntropy_submatrix_equiv e ρ σ, he_sub, hlog_σt, mul_sub, trace_sub,
      map_sub]
    change RCLike.re (ρt * cfc Real.log ρt).trace -
        RCLike.re (ρt * (cfc Real.log ρAB ⊗ₖ 1)).trace =
      -ρ.vonNeumannEntropy + ρAB.vonNeumannEntropy
    rw [← trace_partialTraceRight (ρt * (cfc Real.log ρAB ⊗ₖ 1)),
      partialTraceRight_mul_kronecker_one]
    change RCLike.re (ρt * cfc Real.log ρt).trace -
        RCLike.re (ρAB * cfc Real.log ρAB).trace =
      -ρ.vonNeumannEntropy + ρAB.vonNeumannEntropy
    rw [show ρ.vonNeumannEntropy = ρt.vonNeumannEntropy from
      (vonNeumannEntropy_submatrix_equiv e ρ).symm,
      hρt.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hρAB.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    ring
  have hlhs_eq : RCLike.re (ρ.partialTraceLeft *
      (cfc Real.log ρ.partialTraceLeft - cfc Real.log σ.partialTraceLeft)).trace =
      -ρ.partialTraceLeft.vonNeumannEntropy +
        ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy := by
    rw [hlog_σL, mul_sub, trace_sub, map_sub,
      ← trace_partialTraceRight (ρ.partialTraceLeft *
        (cfc Real.log ρ.partialTraceLeft.partialTraceRight ⊗ₖ 1)),
      partialTraceRight_mul_kronecker_one,
      hρ.partialTraceLeft.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hρB.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    ring
  have hdpi := hρ.re_relativeEntropy_partialTraceLeft_le hσ
  rw [hlhs_eq, hrhs_eq] at hdpi
  linarith

private lemma tendsto_vonNeumannEntropy_one_sub_smul_add_smul {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Tendsto (fun t : ℝ ↦ ((1 - t) • A + t • B).vonNeumannEntropy) (𝓝[>] 0)
      (𝓝 A.vonNeumannEntropy) := by
  let lo : ℝ → ℝ := fun t ↦ (1 - t) * A.vonNeumannEntropy + t * B.vonNeumannEntropy
  let hi : ℝ → ℝ := fun t ↦
    (1 - t) * A.vonNeumannEntropy + Real.negMulLog (1 - t) * RCLike.re A.trace +
      (t * B.vonNeumannEntropy + Real.negMulLog t * RCLike.re B.trace)
  have hlo : Tendsto lo (𝓝[>] 0) (𝓝 A.vonNeumannEntropy) := by
    have hcont : Continuous lo := by dsimp only [lo]; fun_prop
    simpa [lo] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hhi : Tendsto hi (𝓝[>] 0) (𝓝 A.vonNeumannEntropy) := by
    have hcont : Continuous hi := by
      dsimp only [hi]
      exact (((continuous_const.sub continuous_id).mul continuous_const).add
        ((Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).mul
          continuous_const)).add
        ((continuous_id.mul continuous_const).add
          (Real.continuous_negMulLog.mul continuous_const))
    simpa [hi, Real.negMulLog_one, Real.negMulLog_zero] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconc := concaveOn_vonNeumannEntropy.2 hA hB (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simpa only [lo, smul_eq_mul] using hconc
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hadd := (hA.smul (sub_nonneg.mpr ht.2.le)).vonNeumannEntropy_add_le (hB.smul ht.1.le)
    rw [hA.1.vonNeumannEntropy_smul (1 - t), hB.1.vonNeumannEntropy_smul t] at hadd
    exact hadd

/-- **Strong subadditivity of von Neumann entropy (Lieb–Ruskai)** for general positive
semidefinite tripartite matrices `ρ : Matrix (α × β × γ) (α × β × γ) 𝕜`:
`S(ρ_{ABC}) + S(ρ_B) ≤ S(ρ_{AB}) + S(ρ_{BC})`. -/
theorem PosSemidef.strongSubadditivity {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜} (hρ : ρ.PosSemidef) :
    ρ.vonNeumannEntropy + ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ρ.partialTraceLeft.vonNeumannEntropy := by
  rcases isEmpty_or_nonempty α with hα | _
  · exact strongSubadditivity_of_isEmpty (Or.inl hα) ρ
  rcases isEmpty_or_nonempty β with hβ | _
  · exact strongSubadditivity_of_isEmpty (Or.inr (Or.inl hβ)) ρ
  rcases isEmpty_or_nonempty γ with hγ | _
  · exact strongSubadditivity_of_isEmpty (Or.inr (Or.inr hγ)) ρ
  let e := Equiv.prodAssoc α β γ
  let I : Matrix (α × β × γ) (α × β × γ) 𝕜 := 1
  let ρt (t : ℝ) : Matrix (α × β × γ) (α × β × γ) 𝕜 := (1 - t) • ρ + t • I
  have h1 : I.PosSemidef := PosSemidef.one
  have hlim1 : Tendsto (fun t ↦ (ρt t).vonNeumannEntropy) (𝓝[>] 0) (𝓝 ρ.vonNeumannEntropy) :=
    tendsto_vonNeumannEntropy_one_sub_smul_add_smul hρ h1
  have hlim2 : Tendsto (fun t ↦ (ρt t).partialTraceLeft.partialTraceRight.vonNeumannEntropy)
      (𝓝[>] 0) (𝓝 ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy) := by
    have hlim := tendsto_vonNeumannEntropy_one_sub_smul_add_smul
      hρ.partialTraceLeft.partialTraceRight h1.partialTraceLeft.partialTraceRight
    refine hlim.congr fun t ↦ ?_
    simp [ρt, partialTraceLeft_add, partialTraceLeft_smul, partialTraceRight_add,
      partialTraceRight_smul]
  have hlim3 : Tendsto
      (fun t ↦ (((ρt t).submatrix e e).partialTraceRight).vonNeumannEntropy)
      (𝓝[>] 0) (𝓝 ((ρ.submatrix e e).partialTraceRight).vonNeumannEntropy) := by
    have hlim := tendsto_vonNeumannEntropy_one_sub_smul_add_smul
      (hρ.submatrix e).partialTraceRight (h1.submatrix e).partialTraceRight
    refine hlim.congr fun t ↦ ?_
    simp [ρt, submatrix_add, submatrix_smul, partialTraceRight_add, partialTraceRight_smul]
  have hlim4 : Tendsto (fun t ↦ (ρt t).partialTraceLeft.vonNeumannEntropy) (𝓝[>] 0)
      (𝓝 ρ.partialTraceLeft.vonNeumannEntropy) := by
    have hlim := tendsto_vonNeumannEntropy_one_sub_smul_add_smul
      hρ.partialTraceLeft h1.partialTraceLeft
    refine hlim.congr fun t ↦ ?_
    simp [ρt, partialTraceLeft_add, partialTraceLeft_smul]
  refine le_of_tendsto_of_tendsto (hlim1.add hlim2) (hlim3.add hlim4) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hpd : (ρt t).PosDef := by
    rw [show ρt t = t • I + (1 - t) • ρ by dsimp only [ρt]; abel]
    exact (PosDef.one.smul ht.1).add_posSemidef (hρ.smul (sub_nonneg.mpr ht.2.le))
  exact hpd.strongSubadditivity

/-- **Strong subadditivity of von Neumann entropy (Lieb–Ruskai)** for tripartite density
matrices `ρ : Matrix (α × β × γ) (α × β × γ) 𝕜`. -/
theorem IsDensityMatrix.strongSubadditivity {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy + ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ρ.partialTraceLeft.vonNeumannEntropy :=
  hρ.posSemidef.strongSubadditivity

end StrongSubadditivity

/-! ### Section 5: Purification and Weak Monotonicity -/

section PurificationAndWeakMonotonicity

/-- Transposition preserves von Neumann entropy for every square matrix. -/
theorem vonNeumannEntropy_transpose {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (A : Matrix m m 𝕜) : Aᵀ.vonNeumannEntropy = A.vonNeumannEntropy := by
  by_cases hA : A.IsHermitian
  · have hAT : Aᵀ.IsHermitian := by
      rw [IsHermitian]; ext i j; simpa using congr_fun₂ hA.eq j i
    rw [hAT.vonNeumannEntropy_eq_sum_negMulLog, hA.vonNeumannEntropy_eq_sum_negMulLog]
    have heig : hAT.eigenvalues = hA.eigenvalues :=
      (hAT.eigenvalues_eq_eigenvalues_iff hA).mpr (Matrix.charpoly_transpose A)
    rw [heig]
  · have hAT : ¬Aᵀ.IsHermitian := fun h ↦ hA <| by
      rw [IsHermitian]; ext i j; simpa using congr_fun₂ h.eq j i
    rw [vonNeumannEntropy_def, vonNeumannEntropy_def,
      cfc_apply_of_not_predicate (R := ℝ) _ (mt isHermitian_iff_isSelfAdjoint.mpr hAT),
      cfc_apply_of_not_predicate (R := ℝ) _ (mt isHermitian_iff_isSelfAdjoint.mpr hA),
      trace_zero, map_zero]

/-- The Gram matrices `Aᴴ * A` and `A * Aᴴ` of any rectangular matrix have equal von Neumann
entropy. -/
theorem vonNeumannEntropy_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    (Aᴴ * A).vonNeumannEntropy = (A * Aᴴ).vonNeumannEntropy := by
  have h1 : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have h2 : (A * Aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self A
  rw [h1.vonNeumannEntropy_eq_sum_negMulLog, h2.vonNeumannEntropy_eq_sum_negMulLog]
  rcases le_total (Fintype.card m) (Fintype.card n) with hle | hle
  · rw [h1.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul h2
      (charpoly_mul_comm_of_le Aᴴ A hle) Real.negMulLog]
    simp
  · rw [h2.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul h1
      (charpoly_mul_comm_of_le A Aᴴ hle) Real.negMulLog]
    simp

/-- **Complementary marginal entropy equality for pure bipartite states**: for any vector
`V : Matrix (m × n) Unit 𝕜`, the reduced matrices `(V * Vᴴ).partialTraceRight` and
`(V * Vᴴ).partialTraceLeft` have equal von Neumann entropy. -/
theorem vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_pure {𝕜 m n : Type*}
    [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (V : Matrix (m × n) Unit 𝕜) :
    (V * Vᴴ).partialTraceRight.vonNeumannEntropy =
      (V * Vᴴ).partialTraceLeft.vonNeumannEntropy := by
  let M : Matrix m n 𝕜 := Matrix.of fun i j ↦ V (i, j) ()
  have hR : (V * Vᴴ).partialTraceRight = M * Mᴴ := by
    ext i₁ i₂
    simp [partialTraceRight_apply, Matrix.mul_apply, M]
  have hL : (V * Vᴴ).partialTraceLeft = (Mᴴ * M)ᵀ := by
    ext j₁ j₂
    simp [partialTraceLeft_apply, Matrix.mul_apply, M, mul_comm]
  rw [hR, hL, vonNeumannEntropy_transpose, vonNeumannEntropy_conjTranspose_mul_self]

/-- **Purification**: every positive semidefinite matrix `ρ : Matrix m m 𝕜` arises as the right
partial trace `(V * Vᴴ).partialTraceRight = ρ` of a pure state `V * Vᴴ` on `m × m` with equal
trace. -/
theorem PosSemidef.exists_purification {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    ∃ V : Matrix (m × m) Unit 𝕜, (V * Vᴴ).partialTraceRight = ρ ∧ (V * Vᴴ).trace = ρ.trace := by
  classical
  let M : Matrix m m 𝕜 := cfc Real.sqrt ρ
  have hMh : M.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt ρ)
  have hMM : M * M = ρ := by
    have hfin := ρ.finite_real_spectrum
    rw [← cfc_mul _ _ ρ (hfin.continuousOn _) (hfin.continuousOn _)]
    refine (cfc_congr fun x hx ↦ ?_).trans (cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint)
    rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)
  let V : Matrix (m × m) Unit 𝕜 := Matrix.of fun p _ ↦ M p.1 p.2
  have hR : (V * Vᴴ).partialTraceRight = M * Mᴴ := by
    ext i j; simp [partialTraceRight_apply, Matrix.mul_apply, V]
  refine ⟨V, ?_, ?_⟩
  · rw [hR, hMh.eq, hMM]
  · rw [← trace_partialTraceRight, hR, hMh.eq, hMM]

/-- **Weak monotonicity of von Neumann entropy** for positive semidefinite tripartite matrices
`ρ : Matrix (α × β × γ) (α × β × γ) 𝕜`: `S(ρ_A) + S(ρ_C) ≤ S(ρ_{AB}) + S(ρ_{BC})`. -/
theorem PosSemidef.weakMonotonicity {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜} (hρ : ρ.PosSemidef) :
    ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.partialTraceLeft.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ρ.partialTraceLeft.vonNeumannEntropy := by
  obtain ⟨V, hVR, -⟩ := hρ.exists_purification
  let δ := α × β × γ
  let e₁ : α × (β × γ × δ) ≃ (α × β × γ) × δ :=
    ((Equiv.refl α).prodCongr (Equiv.prodAssoc β γ δ).symm).trans
      (Equiv.prodAssoc α (β × γ) δ).symm
  let W₁ : Matrix (α × (β × γ × δ)) Unit 𝕜 := V.submatrix e₁ id
  have hW₁_eq : W₁ * W₁ᴴ = (V * Vᴴ).submatrix e₁ e₁ := by
    ext p q; simp [Matrix.mul_apply, W₁]
  let ρBCD : Matrix (β × γ × δ) (β × γ × δ) 𝕜 := (W₁ * W₁ᴴ).partialTraceLeft
  have hρBCD : ρBCD.PosSemidef := (posSemidef_self_mul_conjTranspose W₁).partialTraceLeft
  have hA_eq : (W₁ * W₁ᴴ).partialTraceRight = ρ.partialTraceRight := by
    ext a₁ a₂
    simp only [hW₁_eq, partialTraceRight_apply, submatrix_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simpa [partialTraceRight_apply, e₁] using congr_fun₂ hVR (a₁, (b, c)) (a₂, (b, c))
  have hS_A : ρ.partialTraceRight.vonNeumannEntropy = ρBCD.vonNeumannEntropy := by
    rw [← hA_eq, vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_pure W₁]
  have hC_eq : ρBCD.partialTraceLeft.partialTraceRight = ρ.partialTraceLeft.partialTraceLeft := by
    ext c₁ c₂
    simp only [ρBCD, hW₁_eq, partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simpa [partialTraceRight_apply, e₁] using congr_fun₂ hVR (a, (b, c₁)) (a, (b, c₂))
  have hBC_eq : (ρBCD.submatrix (Equiv.prodAssoc β γ δ)
      (Equiv.prodAssoc β γ δ)).partialTraceRight = ρ.partialTraceLeft := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [ρBCD, hW₁_eq, partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simpa [partialTraceRight_apply, e₁] using congr_fun₂ hVR (a, (b₁, c₁)) (a, (b₂, c₂))
  let e₂ : (α × β) × (γ × δ) ≃ (α × β × γ) × δ :=
    (Equiv.prodAssoc (α × β) γ δ).symm.trans ((Equiv.prodAssoc α β γ).prodCongr (Equiv.refl δ))
  let W₂ : Matrix ((α × β) × (γ × δ)) Unit 𝕜 := V.submatrix e₂ id
  have hW₂_eq : W₂ * W₂ᴴ = (V * Vᴴ).submatrix e₂ e₂ := by
    ext p q; simp [Matrix.mul_apply, W₂]
  have hAB_eq : (W₂ * W₂ᴴ).partialTraceRight =
      (ρ.submatrix (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ)).partialTraceRight := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [hW₂_eq, partialTraceRight_apply, submatrix_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simpa [partialTraceRight_apply, e₂] using congr_fun₂ hVR (a₁, (b₁, c)) (a₂, (b₂, c))
  have hCD_eq : (W₂ * W₂ᴴ).partialTraceLeft = ρBCD.partialTraceLeft := by
    ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
    simp only [ρBCD, hW₁_eq, hW₂_eq, partialTraceLeft_apply, submatrix_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rfl
  have hS_AB : ρBCD.partialTraceLeft.vonNeumannEntropy =
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy := by
    rw [← hCD_eq, ← hAB_eq, vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_pure W₂]
  have hssa := hρBCD.strongSubadditivity
  rw [← hS_A, hC_eq, hBC_eq, hS_AB] at hssa
  linarith

/-- **Weak monotonicity of von Neumann entropy** for tripartite density matrices
`ρ : Matrix (α × β × γ) (α × β × γ) 𝕜`: `S(ρ_A) + S(ρ_C) ≤ S(ρ_{AB}) + S(ρ_{BC})`. -/
theorem IsDensityMatrix.weakMonotonicity {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.partialTraceLeft.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ρ.partialTraceLeft.vonNeumannEntropy :=
  hρ.posSemidef.weakMonotonicity

/-- **Swapped weak monotonicity of von Neumann entropy** for positive semidefinite tripartite
matrices `ρ : Matrix (α × β × γ) (α × β × γ) 𝕜`: `S(ρ_B) + S(ρ_C) ≤ S(ρ_{AB}) + S(ρ_{AC})`. -/
theorem PosSemidef.weakMonotonicity_swap {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜} (hρ : ρ.PosSemidef) :
    ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy +
        ρ.partialTraceLeft.partialTraceLeft.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ((ρ.submatrix
          ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
          ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
          ).partialTraceRight).vonNeumannEntropy := by
  let e : β × α × γ ≃ α × β × γ :=
    (Equiv.prodAssoc β α γ).symm.trans
      (((Equiv.prodComm β α).prodCongr (Equiv.refl γ)).trans (Equiv.prodAssoc α β γ))
  have hwm := (hρ.submatrix e).weakMonotonicity
  have hB : (ρ.submatrix e e).partialTraceRight = ρ.partialTraceLeft.partialTraceRight := by
    ext b₁ b₂
    simp only [partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rfl
  have hC : (ρ.submatrix e e).partialTraceLeft.partialTraceLeft =
      ρ.partialTraceLeft.partialTraceLeft := by
    ext c₁ c₂
    simp only [partialTraceLeft_apply, submatrix_apply]
    rw [Finset.sum_comm]
    rfl
  have hAB : ((ρ.submatrix e e).submatrix (Equiv.prodAssoc β α γ)
        (Equiv.prodAssoc β α γ)).partialTraceRight =
      ((ρ.submatrix (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ)).partialTraceRight).submatrix
        (Equiv.prodComm β α) (Equiv.prodComm β α) := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    simp [partialTraceRight_apply, e]
  have hAC : (ρ.submatrix e e).partialTraceLeft =
      (ρ.submatrix
        ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
        ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
        ).partialTraceRight := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp [partialTraceLeft_apply, partialTraceRight_apply, e]
  rw [hB, hC, hAB, hAC, vonNeumannEntropy_submatrix_equiv (Equiv.prodComm β α)] at hwm
  exact hwm

/-- **Swapped weak monotonicity of von Neumann entropy** for tripartite density matrices
`ρ : Matrix (α × β × γ) (α × β × γ) 𝕜`: `S(ρ_B) + S(ρ_C) ≤ S(ρ_{AB}) + S(ρ_{AC})`. -/
theorem IsDensityMatrix.weakMonotonicity_swap {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy +
        ρ.partialTraceLeft.partialTraceLeft.vonNeumannEntropy ≤
      ((ρ.submatrix (Equiv.prodAssoc α β γ)
        (Equiv.prodAssoc α β γ)).partialTraceRight).vonNeumannEntropy +
        ((ρ.submatrix
          ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
          ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
          ).partialTraceRight).vonNeumannEntropy :=
  hρ.posSemidef.weakMonotonicity_swap

end PurificationAndWeakMonotonicity

/-! ### Section 6: Orthogonal Projector Subspace Entropy and Rank API -/

section ProjectorEntropy

/-- Every Hermitian idempotent matrix (`Pᴴ = P`, `P * P = P`) is positive semidefinite. -/
theorem IsHermitian.posSemidef_of_isIdempotentElem {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {P : Matrix m m 𝕜} (hP : P.IsHermitian) (hidem : P * P = P) : P.PosSemidef := by
  have heq : P = Pᴴ * P := by rw [hP.eq, hidem]
  rw [heq]
  exact posSemidef_conjTranspose_mul_self P

private lemma IsHermitian.eigenvalues_eq_zero_or_one_of_isIdempotentElem {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {P : Matrix m m 𝕜} (hP : P.IsHermitian) (hidem : P * P = P)
    (i : m) : hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
  let v : m → 𝕜 := ⇑(hP.eigenvectorBasis i)
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hP.eigenvectorBasis.orthonormal.ne_zero i)
  have hv : P *ᵥ v = (hP.eigenvalues i : 𝕜) • v := by
    simpa [RCLike.real_smul_eq_coe_smul] using hP.mulVec_eigenvectorBasis i
  have hsq : ((hP.eigenvalues i ^ 2 - hP.eigenvalues i : ℝ) : 𝕜) • v = 0 := by
    rw [RCLike.ofReal_sub, sub_smul, sub_eq_zero, RCLike.ofReal_pow, sq, mul_smul, ← hv,
      ← mulVec_smul, ← hv, mulVec_mulVec, hidem]
  have hzero : hP.eigenvalues i ^ 2 - hP.eigenvalues i = 0 := by
    rcases smul_eq_zero.mp hsq with hc | hv0
    · exact RCLike.ofReal_eq_zero.mp hc
    · exact absurd hv0 hv_ne
  have hfac : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The rank of a Hermitian idempotent matrix equals the real part of its trace. -/
theorem IsHermitian.rank_eq_re_trace_of_isIdempotentElem {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {P : Matrix m m 𝕜} (hP : P.IsHermitian) (hidem : P * P = P) :
    (P.rank : ℝ) = RCLike.re P.trace := by
  classical
  rw [hP.rank_eq_card_non_zero_eigs, hP.trace_eq_sum_eigenvalues, map_sum]
  simp only [RCLike.ofReal_re]
  rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hP.eigenvalues_eq_zero_or_one_of_isIdempotentElem hidem i with h | h <;> simp [h]

/-- Every Hermitian idempotent matrix has zero von Neumann entropy. -/
theorem IsHermitian.vonNeumannEntropy_of_isIdempotentElem {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {P : Matrix m m 𝕜} (hP : P.IsHermitian) (hidem : P * P = P) :
    P.vonNeumannEntropy = 0 := by
  rw [hP.vonNeumannEntropy_eq_sum_negMulLog]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rcases hP.eigenvalues_eq_zero_or_one_of_isIdempotentElem hidem i with h | h <;> simp [h]

/-- A normalized nonzero orthogonal projector `(re Tr P)⁻¹ • P` has von Neumann entropy equal
to `log (re Tr P)`. -/
theorem IsHermitian.vonNeumannEntropy_inv_re_trace_smul_of_isIdempotentElem {𝕜 m : Type*}
    [RCLike 𝕜] [Fintype m] [DecidableEq m] {P : Matrix m m 𝕜} (hP : P.IsHermitian)
    (hidem : P * P = P) (htr : 0 < RCLike.re P.trace) :
    ((RCLike.re P.trace)⁻¹ • P).vonNeumannEntropy = Real.log (RCLike.re P.trace) := by
  rw [hP.vonNeumannEntropy_smul (RCLike.re P.trace)⁻¹,
    hP.vonNeumannEntropy_of_isIdempotentElem hidem, mul_zero, zero_add,
    Real.negMulLog, Real.log_inv]
  field_simp [htr.ne']

end ProjectorEntropy

/-! ### Section 7: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **GHZ strict strong subadditivity witness**: the three-qubit pure GHZ state on
`Fin 2 × Fin 2 × Fin 2` over `ℂ` is a density matrix with `S(ρ_{ABC}) = 0` and
`S(ρ_B) = S(ρ_{AB}) = S(ρ_{BC}) = log 2`, achieving strict inequality
`S(ρ_{ABC}) + S(ρ_B) < S(ρ_{AB}) + S(ρ_{BC})`. -/
theorem exists_ghz_strict_strongSubadditivity :
    ∃ ρ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ,
      ρ.IsDensityMatrix ∧
      ρ.vonNeumannEntropy = 0 ∧
      ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy = Real.log 2 ∧
      ((ρ.submatrix (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))
        (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))).partialTraceRight).vonNeumannEntropy =
        Real.log 2 ∧
      ρ.partialTraceLeft.vonNeumannEntropy = Real.log 2 ∧
      ρ.vonNeumannEntropy + ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy <
        ((ρ.submatrix (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))
          (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))).partialTraceRight).vonNeumannEntropy +
          ρ.partialTraceLeft.vonNeumannEntropy := by
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hc : c * starRingEnd ℂ c = 2⁻¹ := by
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
    have hc0 : c * starRingEnd ℂ c = ((2⁻¹ : ℝ) : ℂ) := by
      simpa [c, Complex.conj_ofReal] using congrArg (RCLike.ofReal (K := ℂ)) hsq
    simpa using hc0
  have hc' : starRingEnd ℂ c * c = 2⁻¹ := by rw [mul_comm]; exact hc
  let V : Matrix (Fin 2 × Fin 2 × Fin 2) Unit ℂ :=
    Matrix.of fun p _ ↦ if p = (0, 0, 0) ∨ p = (1, 1, 1) then c else 0
  let ρ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ := V * Vᴴ
  have hVV : Vᴴ * V = 1 := by
    ext u₁ u₂
    simp only [Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
    simp [hc']
    norm_num
  have hρ_dm : ρ.IsDensityMatrix := by
    rw [isDensityMatrix_iff]
    refine ⟨posSemidef_self_mul_conjTranspose V, ?_⟩
    rw [trace_mul_comm, hVV, trace_one, Fintype.card_unit, Nat.cast_one]
  have hρ_ent : ρ.vonNeumannEntropy = 0 := by
    rw [← vonNeumannEntropy_conjTranspose_mul_self V, hVV, vonNeumannEntropy_one]
  have hρB : ρ.partialTraceLeft.partialTraceRight =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext b₁ b₂
    fin_cases b₁ <;> fin_cases b₂ <;>
      simp [ρ, partialTraceLeft_apply, partialTraceRight_apply, Matrix.mul_apply,
        Fin.sum_univ_two, V, hc, RCLike.real_smul_eq_coe_mul]
  have hρB_ent : ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy = Real.log 2 := by
    rw [hρB]
    simpa using (vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := diagonal fun p ↦ if p.1 = p.2 then 1 else 0
  have hP : P.IsHermitian := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [P, ha, hb, eq_comm]
  have hP_idem : P * P = P := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [P, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hP_tr : RCLike.re P.trace = 2 := by
    dsimp only [P]
    rw [trace_diagonal, Fintype.sum_prod_type]
    simp
  have hρBC : ρ.partialTraceLeft = (RCLike.re P.trace)⁻¹ • P := by
    rw [hP_tr]
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;>
      simp [ρ, partialTraceLeft_apply, Matrix.mul_apply, V, hc, P,
        RCLike.real_smul_eq_coe_mul]
  have hρAB : (ρ.submatrix (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))
      (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))).partialTraceRight =
      (RCLike.re P.trace)⁻¹ • P := by
    rw [hP_tr]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [ρ, partialTraceRight_apply, Matrix.mul_apply, V, hc, P,
        RCLike.real_smul_eq_coe_mul]
  have hP_ent : ((RCLike.re P.trace)⁻¹ • P).vonNeumannEntropy = Real.log 2 := by
    rw [hP.vonNeumannEntropy_inv_re_trace_smul_of_isIdempotentElem hP_idem (by linarith), hP_tr]
  refine ⟨ρ, hρ_dm, hρ_ent, hρB_ent, ?_, ?_, ?_⟩
  · rw [hρAB, hP_ent]
  · rw [hρBC, hP_ent]
  · rw [hρ_ent, hρB_ent, hρAB, hρBC, hP_ent]
    linarith [Real.log_pos one_lt_two]

private lemma vonNeumannEntropy_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) : (diagonal d).vonNeumannEntropy = ∑ i, Real.negMulLog (d i) := by
  have hD : (diagonal d).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hD.vonNeumannEntropy_eq_sum_negMulLog]
  have hroots : Multiset.map hD.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have h1 := hD.roots_charpoly_eq_eigenvalues
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)] at h1
    simpa [Function.comp_def, RCLike.ofReal_real_eq_id] using h1.symm
  have hsum := congrArg (fun s : Multiset ℝ ↦ (s.map Real.negMulLog).sum) hroots
  simpa only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using hsum

/-- **Sharpness counterexample for `PosSemidef` in strong subadditivity**: on
`Fin 2 × Unit × Fin 2` over `ℝ`, the diagonal matrix `diag(2, 2, -3, 0)` is Hermitian with
`trace = 1`, fails to be positive semidefinite, and strictly violates strong subadditivity
(`3 log 3 - 10 log 2 < 3 log 3 - 4 log 2`). -/
theorem exists_not_posSemidef_violating_strongSubadditivity :
    ∃ ρ : Matrix (Fin 2 × Unit × Fin 2) (Fin 2 × Unit × Fin 2) ℝ,
      ρ.IsHermitian ∧ ρ.trace = 1 ∧ ¬ρ.PosSemidef ∧
      ((ρ.submatrix (Equiv.prodAssoc (Fin 2) Unit (Fin 2))
        (Equiv.prodAssoc (Fin 2) Unit (Fin 2))).partialTraceRight).vonNeumannEntropy +
        ρ.partialTraceLeft.vonNeumannEntropy <
        ρ.vonNeumannEntropy + ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy := by
  let d : Fin 2 × Unit × Fin 2 → ℝ := fun p ↦
    if p = (0, (), 0) then 2 else if p = (0, (), 1) then 2 else if p = (1, (), 0) then -3 else 0
  let ρ : Matrix (Fin 2 × Unit × Fin 2) (Fin 2 × Unit × Fin 2) ℝ := diagonal d
  have hρ_herm : ρ.IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [ρ, hij, eq_comm]
  have hρ_tr : ρ.trace = 1 := by
    simp [ρ, trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two, d]
    norm_num
  have hρ_not_psd : ¬ρ.PosSemidef := fun hpsd ↦ by
    have hdiag : (0 : ℝ) ≤ -3 := by simpa [ρ, d] using hpsd.diag_nonneg (i := (1, (), 0))
    linarith
  have hneg3 : Real.negMulLog (-3) = 3 * Real.log 3 := by
    rw [Real.negMulLog, Real.log_neg_eq_log]; ring
  have h4 : Real.negMulLog 4 = -8 * Real.log 2 := by
    rw [Real.negMulLog, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring
  have hS_ABC : ρ.vonNeumannEntropy = 3 * Real.log 3 - 4 * Real.log 2 := by
    rw [vonNeumannEntropy_diagonal_real]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_unique, d]
    simp [Real.negMulLog, Real.log_neg_eq_log]
    ring
  have hρB : ρ.partialTraceLeft.partialTraceRight = (1 : Matrix Unit Unit ℝ) := by
    ext ⟨⟩ ⟨⟩
    simp [ρ, partialTraceLeft_apply, partialTraceRight_apply, d, Fin.sum_univ_two]
    norm_num
  have hS_B : ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy = 0 := by
    rw [hρB, vonNeumannEntropy_one]
  have hρAB : (ρ.submatrix (Equiv.prodAssoc (Fin 2) Unit (Fin 2))
      (Equiv.prodAssoc (Fin 2) Unit (Fin 2))).partialTraceRight =
      diagonal (fun p : Fin 2 × Unit ↦ if p.1 = 0 then (4 : ℝ) else -3) := by
    ext ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩
    fin_cases a₁ <;> fin_cases a₂ <;>
      norm_num [ρ, partialTraceRight_apply, d, Fin.sum_univ_two]
  have hS_AB : ((ρ.submatrix (Equiv.prodAssoc (Fin 2) Unit (Fin 2))
      (Equiv.prodAssoc (Fin 2) Unit (Fin 2))).partialTraceRight).vonNeumannEntropy =
      3 * Real.log 3 - 8 * Real.log 2 := by
    rw [hρAB, vonNeumannEntropy_diagonal_real]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, h4, hneg3]
    ring
  have hρBC : ρ.partialTraceLeft =
      diagonal (fun p : Unit × Fin 2 ↦ if p.2 = 0 then (-1 : ℝ) else 2) := by
    ext ⟨⟨⟩, c₁⟩ ⟨⟨⟩, c₂⟩
    fin_cases c₁ <;> fin_cases c₂ <;>
      norm_num [ρ, partialTraceLeft_apply, d, Fin.sum_univ_two]
  have hS_BC : ρ.partialTraceLeft.vonNeumannEntropy = -2 * Real.log 2 := by
    rw [hρBC, vonNeumannEntropy_diagonal_real]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Real.negMulLog]
  refine ⟨ρ, hρ_herm, hρ_tr, hρ_not_psd, ?_⟩
  rw [hS_AB, hS_BC, hS_ABC, hS_B]
  linarith [Real.log_pos one_lt_two]

end Witnesses

end Matrix
