module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Data.ZMod.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Quantum Relative Entropy Data Processing Inequality

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
proves isometric invariance, positive homogeneity, ancilla tensor invariance, joint convexity on
positive semidefinite pairs, partial-trace monotonicity, the Choi–Kraus characterization of
completely positive and trace-preserving maps, and the full Quantum Data Processing Inequality
(Lindblad–Uhlmann monotonicity of Umegaki relative entropy) under completely positive
trace-preserving maps and quantum channels, together with entropy monotonicity under unital CPTP
maps and `Fin 2` strict-contraction and hypothesis-sharpness witnesses.

## Main declarations

- `Matrix.relativeEntropy_conj_of_conjTranspose_mul_self`,
  `Matrix.relativeEntropy_submatrix_equiv`, `Matrix.relativeEntropy_smul_of_pos`,
  `Matrix.relativeEntropy_kronecker_one`, `Matrix.relativeEntropy_kronecker_inv_card_smul_one`.
- `Matrix.jointConvex_relativeEntropy`, `Matrix.relativeEntropy_sum_smul_le`.
- `Matrix.relativeEntropy_partialTraceRight_le`, `Matrix.relativeEntropy_partialTraceLeft_le`.
- `Matrix.isCompletelyPositiveMap_krausChannel`,
  `Matrix.exists_kraus_of_isCompletelyPositiveMap`,
  `Matrix.exists_kraus_of_isCompletelyPositiveMap_of_isTracePreservingMap`.
- `Matrix.relativeEntropy_krausChannel_le`, `Matrix.IsCompletelyPositiveMap.relativeEntropy_le`,
  `Matrix.IsQuantumChannel.relativeEntropy_le`,
  `Matrix.relativeEntropy_kronecker_of_isDensityMatrix`,
  `Matrix.IsCompletelyPositiveMap.vonNeumannEntropy_le_of_map_one`,
  `Matrix.IsQuantumChannel.vonNeumannEntropy_le_of_map_one`.
- `Matrix.exists_strict_relativeEntropy_contraction_fin_two`,
  `Matrix.exists_cp_not_tracePreserving_relativeEntropy_gt_fin_two`,
  `Matrix.exists_tracePreserving_not_cp_relativeEntropy_top_fin_two`.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace Matrix

/-! ### Section 1: Internal `EReal` Helpers -/

section InternalHelpers

private lemma relativeEntropy_ne_bot {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (ρ σ : Matrix m m 𝕜) : relativeEntropy ρ σ ≠ ⊥ := by
  by_cases h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [relativeEntropy_of_ker_le h]
    exact EReal.coe_ne_bot _
  · rw [relativeEntropy_of_not_ker_le h]
    exact top_ne_bot

private lemma ereal_coe_nonneg_mul_ne_bot {c : ℝ} (hc : 0 ≤ c) {x : EReal} (hx : x ≠ ⊥) :
    (c : EReal) * x ≠ ⊥ := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | coe r =>
    rw [← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  | top =>
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp
    · rw [EReal.coe_mul_top_of_pos hc_pos]
      exact top_ne_bot

private lemma ereal_add_top_of_ne_bot {x : EReal} (hx : x ≠ ⊥) : x + ⊤ = ⊤ := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | coe r => exact EReal.coe_add_top r
  | top => rfl

private lemma ereal_top_add_of_ne_bot {x : EReal} (hx : x ≠ ⊥) : (⊤ : EReal) + x = ⊤ := by
  rw [add_comm]
  exact ereal_add_top_of_ne_bot hx

private lemma ereal_coe_nonneg_mul_mono {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (h : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y :=
  mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc)

private lemma ereal_coe_pos_mul_add {c : ℝ} (hc : 0 < c) {x y : EReal}
    (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    (c : EReal) * (x + y) = (c : EReal) * x + (c : EReal) * y := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | coe r =>
    induction y using EReal.rec with
    | bot => exact absurd rfl hy
    | coe s => simp only [← EReal.coe_add, ← EReal.coe_mul, left_distrib]
    | top =>
      rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul, EReal.coe_add_top]
  | top =>
    rw [ereal_top_add_of_ne_bot hy, EReal.coe_mul_top_of_pos hc,
      ereal_top_add_of_ne_bot (ereal_coe_nonneg_mul_ne_bot hc.le hy)]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h1 : f i ≠ ⊥ := hf i (Finset.mem_insert_self i s)
    have h2 : ∑ j ∈ s, f j ≠ ⊥ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    induction hfi : f i using EReal.rec with
    | bot => exact absurd hfi h1
    | coe r =>
      induction hfs : (∑ j ∈ s, f j) using EReal.rec with
      | bot => exact absurd hfs h2
      | coe t => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
      | top => rw [EReal.coe_add_top]; exact top_ne_bot
    | top => rw [ereal_top_add_of_ne_bot h2]; exact top_ne_bot

private lemma ereal_coe_pos_mul_sum {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    {f : ι → EReal} (hf : ∀ i ∈ s, f i ≠ ⊥) :
    (c : EReal) * ∑ i ∈ s, f i = ∑ i ∈ s, (c : EReal) * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ereal_coe_pos_mul_add hc (hf i (Finset.mem_insert_self i s))
        (ereal_sum_ne_bot s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma ereal_sum_coe_mul_const {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) {x : EReal} (hx : x ≠ ⊥) :
    ∑ i ∈ s, (w i : EReal) * x = x := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | coe r =>
    have hcoe (t : Finset ι) :
        ∑ i ∈ t, (w i : EReal) * (r : EReal) = ((∑ i ∈ t, w i * r : ℝ) : EReal) := by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, ← EReal.coe_mul, ← EReal.coe_add]
    rw [hcoe s, ← Finset.sum_mul, hw1, one_mul]
  | top =>
    apply le_antisymm le_top
    obtain ⟨i₀, hi₀, hwpos⟩ : ∃ i₀ ∈ s, 0 < w i₀ := by
      by_contra hall
      push Not at hall
      have hle : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos hall
      linarith
    calc (⊤ : EReal) = (w i₀ : EReal) * ⊤ := (EReal.coe_mul_top_of_pos hwpos).symm
      _ ≤ ∑ i ∈ s, (w i : EReal) * ⊤ :=
          Finset.single_le_sum
            (fun i hi ↦ mul_nonneg (EReal.coe_nonneg.mpr (hw i hi)) (by simp)) hi₀

end InternalHelpers

/-! ### Section 2: Isometric Invariance, Positive Homogeneity, and Kronecker Identities -/

section IsometryAndKronecker

private lemma ker_conj_le_iff_of_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    (ρ σ : Matrix m m 𝕜) :
    LinearMap.ker (W * σ * Wᴴ).mulVecLin ≤ LinearMap.ker (W * ρ * Wᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  refine ⟨fun h v hv ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    let y : n → 𝕜 := W *ᵥ v
    have hWy : Wᴴ *ᵥ y = v := by
      dsimp only [y]
      rw [mulVec_mulVec, hW, one_mulVec]
    have hyσ : y ∈ LinearMap.ker (W * σ * Wᴴ).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.mul_assoc, ← mulVec_mulVec,
        ← mulVec_mulVec, hWy, hv, mulVec_zero]
    have hyρ : (W * ρ * Wᴴ) *ᵥ y = 0 := by
      simpa only [LinearMap.mem_ker, mulVecLin_apply] using h hyσ
    have hback := congrArg (Wᴴ *ᵥ ·) hyρ
    rw [mulVec_zero, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec,
      hW, one_mulVec, hWy] at hback
    exact hback
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hy ⊢
    have hWσ : σ *ᵥ (Wᴴ *ᵥ y) = 0 := by
      have hback := congrArg (Wᴴ *ᵥ ·) hy
      rw [mulVec_zero, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec,
        hW, one_mulVec] at hback
      exact hback
    have hWρ : ρ *ᵥ (Wᴴ *ᵥ y) = 0 := by
      simpa only [LinearMap.mem_ker, mulVecLin_apply] using
        h (by simpa only [LinearMap.mem_ker, mulVecLin_apply] using hWσ)
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hWρ, mulVec_zero]

private lemma ker_kronecker_one_le_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n] (ρ σ : Matrix m m 𝕜) :
    LinearMap.ker (σ ⊗ₖ (1 : Matrix n n 𝕜)).mulVecLin ≤
      LinearMap.ker (ρ ⊗ₖ (1 : Matrix n n 𝕜)).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  have hmulVec (A : Matrix m m 𝕜) (w : m × n → 𝕜) (i : m) (k : n) :
      ((A ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ w) (i, k) = (A *ᵥ fun j ↦ w (j, k)) i := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk.symm]
    · simp
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    obtain ⟨k₀⟩ := ‹Nonempty n›
    let w : m × n → 𝕜 := fun p ↦ v p.1
    have hwσ : w ∈ LinearMap.ker (σ ⊗ₖ (1 : Matrix n n 𝕜)).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext ⟨i, k⟩
      rw [hmulVec]
      exact congrFun hv i
    have hwρ := h hwσ
    rw [LinearMap.mem_ker, mulVecLin_apply] at hwρ
    ext i
    have hi := congrFun hwρ (i, k₀)
    rwa [hmulVec] at hi
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢
    ext ⟨i, k⟩
    have hvk : (fun j ↦ w (j, k)) ∈ LinearMap.ker σ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext j
      have hj := congrFun hw (j, k)
      rwa [hmulVec] at hj
    have hρk := h hvk
    rw [LinearMap.mem_ker, mulVecLin_apply] at hρk
    rw [hmulVec]
    exact congrFun hρk i

private lemma posSemidef_kronecker_one {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    [DecidableEq n] {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    (A ⊗ₖ (1 : Matrix n n 𝕜)).PosSemidef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_kronecker, hA.1.eq, conjTranspose_one]
  · have hquad : star w ⬝ᵥ (A ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ w =
        ∑ k : n, star (fun i ↦ w (i, k)) ⬝ᵥ A *ᵥ (fun i ↦ w (i, k)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        Pi.star_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Finset.sum_comm, Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk.symm]
      · simp
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ hA.dotProduct_mulVec_nonneg _

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Isometric invariance of quantum relative entropy**: for any isometry `W : Matrix n m 𝕜`
satisfying `Wᴴ * W = 1` and arbitrary matrices `ρ σ : Matrix m m 𝕜`,
`relativeEntropy (W * ρ * Wᴴ) (W * σ * Wᴴ) = relativeEntropy ρ σ`. -/
private theorem relativeEntropy_conj_of_conjTranspose_mul_self {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    (ρ σ : Matrix m m 𝕜) :
    relativeEntropy (W * ρ * Wᴴ) (W * σ * Wᴴ) = relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hkerW := (ker_conj_le_iff_of_conjTranspose_mul_self hW ρ σ).mpr hker
    rw [relativeEntropy_of_ker_le hkerW, relativeEntropy_of_ker_le hker,
      cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ,
      cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ]
    set D : Matrix m m 𝕜 := cfc Real.log ρ - cfc Real.log σ
    have hsub : W * cfc Real.log ρ * Wᴴ - W * cfc Real.log σ * Wᴴ = W * D * Wᴴ := by
      dsimp only [D]
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hprod : W * ρ * Wᴴ * (W * D * Wᴴ) = W * (ρ * D) * Wᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
    rw [hsub, hprod, trace_conj_of_conjTranspose_mul_self hW]
  · have hkerW := mt (ker_conj_le_iff_of_conjTranspose_mul_self hW ρ σ).mp hker
    rw [relativeEntropy_of_not_ker_le hkerW, relativeEntropy_of_not_ker_le hker]

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves `Matrix.relativeEntropy`.
-/
theorem relativeEntropy_submatrix_equiv (e : n ≃ m) (ρ σ : Matrix m m 𝕜) :
    relativeEntropy (ρ.submatrix e e) (σ.submatrix e e) = relativeEntropy ρ σ := by
  let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id
  have hW : Wᴴ * W = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_eq_single (e.symm i)]
    · simp
    · intro k hk
      have hki : e k ≠ i := fun h ↦ hk (e.injective (by simpa using h))
      simp [hki]
  have hconj (A : Matrix m m 𝕜) : A.submatrix e e = W * A * Wᴴ := by
    ext i j
    simp [W, Matrix.mul_apply, Matrix.one_apply]
  rw [hconj ρ, hconj σ, relativeEntropy_conj_of_conjTranspose_mul_self hW]

private lemma cfc_smul_eq_cfc_mul {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    cfc f (c • A) = cfc (fun x ↦ f (c * x)) A := by
  have hfin := A.finite_real_spectrum
  have hcA : c • A = cfc (fun x : ℝ ↦ c * x) A := by
    rw [cfc_const_mul c (fun x : ℝ ↦ x) A (hfin.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
  rw [hcA, ← cfc_comp' f (fun x : ℝ ↦ c * x) A ((hfin.image _).continuousOn _)
    (hfin.continuousOn _) hA.isSelfAdjoint]

/-- **Positive simultaneous scaling of quantum relative entropy**: for `0 < c` and positive
semidefinite matrices `ρ σ : Matrix m m 𝕜`,
`relativeEntropy (c • ρ) (c • σ) = (c : EReal) * relativeEntropy ρ σ`. -/
theorem relativeEntropy_smul_of_pos {c : ℝ} (hc : 0 < c) {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (c • ρ) (c • σ) = (c : EReal) * relativeEntropy ρ σ := by
  have hker_eq (A : Matrix m m 𝕜) :
      LinearMap.ker (c • A).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext v
    simp [LinearMap.mem_ker, hc.ne']
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hkerc : LinearMap.ker (c • σ).mulVecLin ≤ LinearMap.ker (c • ρ).mulVecLin := by
      rwa [hker_eq, hker_eq]
    rw [relativeEntropy_of_ker_le hkerc, relativeEntropy_of_ker_le hker, ← EReal.coe_mul,
      EReal.coe_eq_coe_iff, cfc_smul_eq_cfc_mul hρ.1 c Real.log,
      cfc_smul_eq_cfc_mul hσ.1 c Real.log]
    have hcρ : c • ρ = cfc (fun x : ℝ ↦ c * x) ρ := by
      rw [cfc_const_mul c (fun x : ℝ ↦ x) ρ (ρ.finite_real_spectrum.continuousOn _),
        cfc_id' ℝ ρ hρ.1.isSelfAdjoint]
    have hlhs : (c • ρ) * (cfc (fun x ↦ Real.log (c * x)) ρ - cfc (fun x ↦ Real.log (c * x)) σ) =
        cfc (fun x ↦ c * x * Real.log (c * x)) ρ * cfc (fun _ : ℝ ↦ (1 : ℝ)) σ -
          cfc (fun x : ℝ ↦ c * x) ρ * cfc (fun x ↦ Real.log (c * x)) σ := by
      rw [mul_sub, hcρ, ← _root_.cfc_mul _ _ ρ (ρ.finite_real_spectrum.continuousOn _)
        (ρ.finite_real_spectrum.continuousOn _), cfc_const_one ℝ σ hσ.1.isSelfAdjoint, mul_one]
    have hrhs : ρ * (cfc Real.log ρ - cfc Real.log σ) =
        cfc (fun x ↦ x * Real.log x) ρ * cfc (fun _ : ℝ ↦ (1 : ℝ)) σ -
          cfc (fun x : ℝ ↦ x) ρ * cfc Real.log σ := by
      rw [mul_sub, hρ.1.mul_cfc, cfc_const_one ℝ σ hσ.1.isSelfAdjoint, mul_one,
        cfc_id' ℝ ρ hρ.1.isSelfAdjoint]
    rw [hlhs, hrhs, trace_sub, trace_sub, map_sub, map_sub,
      IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1, IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1,
      IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1, IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : ⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜 = 0
    · simp [hij]
    · by_cases hbj : hσ.1.eigenvalues j = 0
      · have hai := hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hker hij hbj
        simp [hbj, hai]
      · by_cases hai : hρ.1.eigenvalues i = 0
        · simp [hai]
        · rw [Real.log_mul hc.ne' hai, Real.log_mul hc.ne' hbj]
          ring
  · have hkerc : ¬LinearMap.ker (c • σ).mulVecLin ≤ LinearMap.ker (c • ρ).mulVecLin := by
      rwa [hker_eq, hker_eq]
    rw [relativeEntropy_of_not_ker_le hkerc, relativeEntropy_of_not_ker_le hker,
      EReal.coe_mul_top_of_pos hc]

/-- Tensoring with `(1 : Matrix n n 𝕜)` (`[Nonempty n]`) multiplies `Matrix.relativeEntropy` by
`Fintype.card n`. -/
theorem relativeEntropy_kronecker_one [Nonempty n] (ρ σ : Matrix m m 𝕜) :
    relativeEntropy (ρ ⊗ₖ (1 : Matrix n n 𝕜)) (σ ⊗ₖ (1 : Matrix n n 𝕜)) =
      (Fintype.card n : EReal) * relativeEntropy ρ σ := by
  have hcard : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α := n))
  have hcoe : (Fintype.card n : EReal) = ((Fintype.card n : ℝ) : EReal) := by simp
  rw [hcoe]
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hkerK := (ker_kronecker_one_le_iff (n := n) ρ σ).mpr hker
    have hsub : cfc Real.log ρ ⊗ₖ (1 : Matrix n n 𝕜) - cfc Real.log σ ⊗ₖ (1 : Matrix n n 𝕜) =
        (cfc Real.log ρ - cfc Real.log σ) ⊗ₖ (1 : Matrix n n 𝕜) := by
      ext; simp [sub_mul]
    rw [relativeEntropy_of_ker_le hkerK, relativeEntropy_of_ker_le hker,
      cfc_kronecker_one, cfc_kronecker_one, hsub, ← mul_kronecker_mul, mul_one,
      trace_kronecker, trace_one, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    rw [← RCLike.ofReal_natCast, mul_comm _ ((Fintype.card n : ℝ) : 𝕜), RCLike.re_ofReal_mul]
  · have hkerK := mt (ker_kronecker_one_le_iff (n := n) ρ σ).mp hker
    rw [relativeEntropy_of_not_ker_le hkerK, relativeEntropy_of_not_ker_le hker,
      EReal.coe_mul_top_of_pos hcard]

/-- Tensoring positive semidefinite matrices `ρ, σ` with the maximally mixed state
`(Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)` (`[Nonempty n]`) preserves `Matrix.relativeEntropy`.
-/
theorem relativeEntropy_kronecker_inv_card_smul_one [Nonempty n] {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (ρ ⊗ₖ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)))
        (σ ⊗ₖ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜))) =
      relativeEntropy ρ σ := by
  have hcard : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α := n))
  rw [kronecker_smul, kronecker_smul,
    relativeEntropy_smul_of_pos (inv_pos.mpr hcard) (posSemidef_kronecker_one hρ)
      (posSemidef_kronecker_one hσ),
    relativeEntropy_kronecker_one]
  have hcoe : (Fintype.card n : EReal) = ((Fintype.card n : ℝ) : EReal) := by simp
  rw [hcoe]
  induction hD : relativeEntropy ρ σ using EReal.rec with
  | bot => exact absurd hD (relativeEntropy_ne_bot ρ σ)
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
  | top =>
    rw [EReal.coe_mul_top_of_pos hcard, EReal.coe_mul_top_of_pos (inv_pos.mpr hcard)]

end IsometryAndKronecker

/-! ### Section 3: Joint Convexity of Quantum Relative Entropy on `PosSemidef` -/

section JointConvexity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma cfc_add_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) (ε : ℝ) :
    A + ε • (1 : Matrix n n 𝕜) = cfc (fun x : ℝ ↦ x + ε) A := by
  have hfin := A.finite_real_spectrum
  rw [cfc_add A (fun x : ℝ ↦ x) (fun _ : ℝ ↦ ε) (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_id' ℝ A hA.isSelfAdjoint, cfc_const ε A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

private lemma tendsto_re_trace_add_smul_one_mul_cfc_log {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun ε : ℝ ↦ RCLike.re ((ρ + ε • 1) * cfc Real.log (σ + ε • 1)).trace)
      (𝓝 0) (𝓝 (RCLike.re (ρ * cfc Real.log σ).trace)) := by
  have hexp (ε : ℝ) : RCLike.re ((ρ + ε • 1) * cfc Real.log (σ + ε • 1)).trace =
      ∑ i, ∑ j, (hρ.1.eigenvalues i + ε) * Real.log (hσ.1.eigenvalues j + ε) *
        ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    have hlog : cfc Real.log (σ + ε • (1 : Matrix n n 𝕜)) =
        cfc (fun y : ℝ ↦ Real.log (y + ε)) σ := by
      rw [cfc_add_smul_one hσ.1 ε,
        ← cfc_comp' Real.log (fun y : ℝ ↦ y + ε) σ
          ((σ.finite_real_spectrum.image _).continuousOn _)
          (σ.finite_real_spectrum.continuousOn _) hσ.1.isSelfAdjoint]
    rw [cfc_add_smul_one hρ.1 ε, hlog, IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1]
  have hexp0 : RCLike.re (ρ * cfc Real.log σ).trace =
      ∑ i, ∑ j, hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j) *
        ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    simpa only [zero_smul, add_zero] using hexp 0
  simp_rw [hexp, hexp0]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hij : ⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  · refine Tendsto.mul_const _ ?_
    by_cases hbj : hσ.1.eigenvalues j = 0
    · have hai := hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hker hij hbj
      simp only [hbj, hai, zero_add, zero_mul]
      have hfn : (fun ε : ℝ ↦ ε * Real.log ε) = fun ε ↦ -Real.negMulLog ε := by
        ext ε; simp [Real.negMulLog]
      rw [hfn]
      simpa using (Real.continuous_negMulLog.tendsto 0).neg
    · have hcont : ContinuousAt (fun ε : ℝ ↦
          (hρ.1.eigenvalues i + ε) * Real.log (hσ.1.eigenvalues j + ε)) 0 :=
        (continuousAt_const.add continuousAt_id).mul
          ((continuousAt_const.add continuousAt_id).log (by simpa using hbj))
      simpa using hcont.tendsto

private lemma tendsto_re_relativeEntropy_reg {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun ε : ℝ ↦
        RCLike.re ((ρ + ε • 1) * (cfc Real.log (ρ + ε • 1) - cfc Real.log (σ + ε • 1))).trace)
      (𝓝 0) (𝓝 (RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace)) := by
  have h1 := tendsto_re_trace_add_smul_one_mul_cfc_log hρ hρ le_rfl
  have h2 := tendsto_re_trace_add_smul_one_mul_cfc_log hρ hσ hker
  simpa only [mul_sub, trace_sub, map_sub] using h1.sub h2

/-- **Joint convexity of quantum relative entropy** (`Matrix.relativeEntropy`) on arbitrary
positive semidefinite pairs over `[RCLike 𝕜]`. -/
theorem jointConvex_relativeEntropy {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    relativeEntropy (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) ≤
      (a : EReal) * relativeEntropy ρ₁ σ₁ + (b : EReal) * relativeEntropy ρ₂ σ₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  by_cases hker₁ : LinearMap.ker σ₁.mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le hker₁, EReal.coe_mul_top_of_pos ha_pos,
      ereal_top_add_of_ne_bot (ereal_coe_nonneg_mul_ne_bot hb (relativeEntropy_ne_bot ρ₂ σ₂))]
    exact le_top
  by_cases hker₂ : LinearMap.ker σ₂.mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le hker₂, EReal.coe_mul_top_of_pos hb_pos,
      ereal_add_top_of_ne_bot (ereal_coe_nonneg_mul_ne_bot ha (relativeEntropy_ne_bot ρ₁ σ₁))]
    exact le_top
  have hker : LinearMap.ker (a • σ₁ + b • σ₂).mulVecLin ≤
      LinearMap.ker (a • ρ₁ + b • ρ₂).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    have hv₁ : (a • σ₁) *ᵥ v = 0 :=
      (hσ₁.smul ha).mulVec_eq_zero_of_posSemidef_sub (by simpa using hσ₂.smul hb) hv
    have hv₂ : (b • σ₂) *ᵥ v = 0 :=
      (hσ₂.smul hb).mulVec_eq_zero_of_posSemidef_sub (by simpa using hσ₁.smul ha) hv
    rw [smul_mulVec, smul_eq_zero] at hv₁ hv₂
    have hσ₁v : σ₁ *ᵥ v = 0 := hv₁.resolve_left ha_pos.ne'
    have hσ₂v : σ₂ *ᵥ v = 0 := hv₂.resolve_left hb_pos.ne'
    have hρ₁v : ρ₁ *ᵥ v = 0 := by
      simpa only [LinearMap.mem_ker, mulVecLin_apply] using
        hker₁ (by simpa only [LinearMap.mem_ker, mulVecLin_apply] using hσ₁v)
    have hρ₂v : ρ₂ *ᵥ v = 0 := by
      simpa only [LinearMap.mem_ker, mulVecLin_apply] using
        hker₂ (by simpa only [LinearMap.mem_ker, mulVecLin_apply] using hσ₂v)
    rw [add_mulVec, smul_mulVec, smul_mulVec, hρ₁v, hρ₂v, smul_zero, smul_zero, add_zero]
  rw [relativeEntropy_of_ker_le hker, relativeEntropy_of_ker_le hker₁,
    relativeEntropy_of_ker_le hker₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hρ : (a • ρ₁ + b • ρ₂).PosSemidef := (hρ₁.smul ha).add (hρ₂.smul hb)
  have hσ : (a • σ₁ + b • σ₂).PosSemidef := (hσ₁.smul ha).add (hσ₂.smul hb)
  have hlimL := (tendsto_re_relativeEntropy_reg hρ hσ hker).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hlimR := (((tendsto_re_relativeEntropy_reg hρ₁ hσ₁ hker₁).const_mul a).add
    ((tendsto_re_relativeEntropy_reg hρ₂ hσ₂ hker₂).const_mul b)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine le_of_tendsto_of_tendsto hlimL hlimR ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpd {A : Matrix n n 𝕜} (hA : A.PosSemidef) : (A + ε • (1 : Matrix n n 𝕜)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul hε).add_posSemidef hA
  have hcomb (A₁ A₂ : Matrix n n 𝕜) :
      a • A₁ + b • A₂ + ε • (1 : Matrix n n 𝕜) =
        a • (A₁ + ε • (1 : Matrix n n 𝕜)) + b • (A₂ + ε • (1 : Matrix n n 𝕜)) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  rw [hcomb ρ₁ ρ₂, hcomb σ₁ σ₂]
  exact jointConvex_re_relativeEntropy_posDef (hpd hρ₁) (hpd hρ₂) (hpd hσ₁) (hpd hσ₂) ha hb hab

/-- **Finite-sum joint convexity (Jensen inequality) for `Matrix.relativeEntropy`** on positive
semidefinite families weighted by a probability distribution `w`. -/
theorem relativeEntropy_sum_smul_le {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    {ρ σ : ι → Matrix n n 𝕜} (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hρ : ∀ i ∈ s, (ρ i).PosSemidef) (hσ : ∀ i ∈ s, (σ i).PosSemidef) :
    relativeEntropy (∑ i ∈ s, w i • ρ i) (∑ i ∈ s, w i • σ i) ≤
      ∑ i ∈ s, (w i : EReal) * relativeEntropy (ρ i) (σ i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw1
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    set a : ℝ := w i
    set b : ℝ := ∑ j ∈ t, w j
    have ha : 0 ≤ a := hw i (Finset.mem_insert_self i t)
    have hb : 0 ≤ b := Finset.sum_nonneg fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)
    have hab : a + b = 1 := by simpa [a, b, Finset.sum_insert hi] using hw1
    rcases hb.eq_or_lt with hb0 | hb_pos
    · have hw0 (j : ι) (hj : j ∈ t) : w j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
          hw k (Finset.mem_insert_of_mem hk)).mp hb0.symm j hj
      have ha1 : a = 1 := by linarith
      have hsumρ : ∑ j ∈ t, w j • ρ j = 0 := Finset.sum_eq_zero fun j hj ↦ by simp [hw0 j hj]
      have hsumσ : ∑ j ∈ t, w j • σ j = 0 := Finset.sum_eq_zero fun j hj ↦ by simp [hw0 j hj]
      have hsumD : ∑ j ∈ t, (w j : EReal) * relativeEntropy (ρ j) (σ j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hw0 j hj]
      change relativeEntropy (a • ρ i + ∑ j ∈ t, w j • ρ j) (a • σ i + ∑ j ∈ t, w j • σ j) ≤
        (a : EReal) * relativeEntropy (ρ i) (σ i) +
          ∑ j ∈ t, (w j : EReal) * relativeEntropy (ρ j) (σ j)
      rw [hsumρ, hsumσ, hsumD, ha1]
      simp
    · let w' : ι → ℝ := fun j ↦ w j / b
      have hw' (j : ι) (hj : j ∈ t) : 0 ≤ w' j :=
        div_nonneg (hw j (Finset.mem_insert_of_mem hj)) hb_pos.le
      have hw'1 : ∑ j ∈ t, w' j = 1 := by
        simp only [w', ← Finset.sum_div]
        exact div_self hb_pos.ne'
      have hrew (A : ι → Matrix n n 𝕜) :
          ∑ j ∈ t, w j • A j = b • ∑ j ∈ t, w' j • A j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hb_pos.ne']
      have hρt : (∑ j ∈ t, w' j • ρ j).PosSemidef :=
        posSemidef_sum t fun j hj ↦ (hρ j (Finset.mem_insert_of_mem hj)).smul (hw' j hj)
      have hσt : (∑ j ∈ t, w' j • σ j).PosSemidef :=
        posSemidef_sum t fun j hj ↦ (hσ j (Finset.mem_insert_of_mem hj)).smul (hw' j hj)
      have hjc := jointConvex_relativeEntropy
        (hρ i (Finset.mem_insert_self i t)) hρt
        (hσ i (Finset.mem_insert_self i t)) hσt ha hb_pos.le hab
      have hih := ih hw' hw'1
        (fun j hj ↦ hρ j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hσ j (Finset.mem_insert_of_mem hj))
      change relativeEntropy (a • ρ i + ∑ j ∈ t, w j • ρ j) (a • σ i + ∑ j ∈ t, w j • σ j) ≤
        (a : EReal) * relativeEntropy (ρ i) (σ i) +
          ∑ j ∈ t, (w j : EReal) * relativeEntropy (ρ j) (σ j)
      rw [hrew ρ, hrew σ]
      refine hjc.trans (add_le_add le_rfl ?_)
      calc (b : EReal) * relativeEntropy (∑ j ∈ t, w' j • ρ j) (∑ j ∈ t, w' j • σ j)
          ≤ (b : EReal) * ∑ j ∈ t, (w' j : EReal) * relativeEntropy (ρ j) (σ j) :=
            ereal_coe_nonneg_mul_mono hb_pos.le hih
        _ = ∑ j ∈ t, (b : EReal) * ((w' j : EReal) * relativeEntropy (ρ j) (σ j)) :=
            ereal_coe_pos_mul_sum t hb_pos fun j hj ↦
              ereal_coe_nonneg_mul_ne_bot (hw' j hj) (relativeEntropy_ne_bot (ρ j) (σ j))
        _ = ∑ j ∈ t, (w j : EReal) * relativeEntropy (ρ j) (σ j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_assoc, ← EReal.coe_mul, mul_div_cancel₀ _ hb_pos.ne']

end JointConvexity

/-! ### Section 4: Monotonicity of Quantum Relative Entropy under Partial Trace -/

section PartialTraceMonotonicity

private def signReal {n : Type*} (ε : n → Bool) (l : n) : ℝ :=
  if ε l then -1 else 1

private def signDiag (m : Type*) {n : Type*} [DecidableEq m] [DecidableEq n] (𝕜 : Type*)
    [RCLike 𝕜] (ε : n → Bool) : Matrix (m × n) (m × n) 𝕜 :=
  diagonal fun p ↦ (signReal ε p.2 : 𝕜)

private lemma signDiag_conjTranspose {𝕜 m n : Type*} [RCLike 𝕜] [DecidableEq m] [DecidableEq n]
    (ε : n → Bool) : (signDiag m 𝕜 ε)ᴴ = signDiag m 𝕜 ε := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp [signDiag, signReal]
  · simp [signDiag, hpq, Ne.symm hpq]

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma signDiag_conjTranspose_mul_self (ε : n → Bool) :
    (signDiag m 𝕜 ε)ᴴ * signDiag m 𝕜 ε = 1 := by
  rw [signDiag_conjTranspose, signDiag, diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [diagonal_apply_eq, Matrix.one_apply_eq, ← RCLike.ofReal_mul, signReal]
    cases ε p.2 <;> norm_num
  · simp [hpq]

private lemma sum_signReal_mul (l₁ l₂ : n) :
    ∑ ε : n → Bool, signReal ε l₁ * signReal ε l₂ =
      if l₁ = l₂ then (Fintype.card (n → Bool) : ℝ) else 0 := by
  by_cases hl : l₁ = l₂
  · subst hl
    have h1 (ε : n → Bool) : signReal ε l₁ * signReal ε l₁ = 1 := by
      dsimp only [signReal]; cases ε l₁ <;> norm_num
    simp [h1]
  · let flip : (n → Bool) ≃ (n → Bool) :=
      { toFun := fun ε ↦ Function.update ε l₁ (!ε l₁)
        invFun := fun ε ↦ Function.update ε l₁ (!ε l₁)
        left_inv := fun ε ↦ by ext l; by_cases h : l = l₁ <;> simp [h]
        right_inv := fun ε ↦ by ext l; by_cases h : l = l₁ <;> simp [h] }
    have hneg : ∑ ε : n → Bool, signReal ε l₁ * signReal ε l₂ =
        -(∑ ε : n → Bool, signReal ε l₁ * signReal ε l₂) := by
      conv_lhs => rw [← Equiv.sum_comp flip]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      simp only [flip, Equiv.coe_fn_mk, signReal, Function.update_self,
        Function.update_of_ne (Ne.symm hl)]
      cases ε l₁ <;> cases ε l₂ <;> norm_num
    simp only [hl, ↓reduceIte]
    linarith

private def dephaseRight (Y : Matrix (m × n) (m × n) 𝕜) : Matrix (m × n) (m × n) 𝕜 :=
  (Fintype.card (n → Bool) : ℝ)⁻¹ • ∑ ε : n → Bool, signDiag m 𝕜 ε * Y * (signDiag m 𝕜 ε)ᴴ

private lemma dephaseRight_apply (Y : Matrix (m × n) (m × n) 𝕜) (p q : m × n) :
    dephaseRight Y p q = if p.2 = q.2 then Y p q else 0 := by
  have hcard : (Fintype.card (n → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := n → Bool))
  have hterm (ε : n → Bool) :
      (signDiag m 𝕜 ε * Y * (signDiag m 𝕜 ε)ᴴ) p q =
        ((signReal ε p.2 * signReal ε q.2 : ℝ) : 𝕜) * Y p q := by
    rw [signDiag_conjTranspose, signDiag, mul_diagonal, diagonal_mul, RCLike.ofReal_mul]
    ring
  simp only [dephaseRight, Matrix.smul_apply, Matrix.sum_apply, hterm, ← Finset.sum_mul,
    ← RCLike.ofReal_sum, sum_signReal_mul]
  by_cases hpq : p.2 = q.2
  · simp only [hpq, ↓reduceIte, RCLike.real_smul_eq_coe_mul, ← mul_assoc, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ hcard, RCLike.ofReal_one, one_mul]
  · simp [hpq]

private lemma relativeEntropy_dephaseRight_le {ρ σ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (dephaseRight ρ) (dephaseRight σ) ≤ relativeEntropy ρ σ := by
  set c : ℝ := (Fintype.card (n → Bool) : ℝ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hsum1 : ∑ _ : n → Bool, c = 1 := by simp [c]
  have hrew (Y : Matrix (m × n) (m × n) 𝕜) :
      dephaseRight Y = ∑ ε : n → Bool, c • (signDiag m 𝕜 ε * Y * (signDiag m 𝕜 ε)ᴴ) := by
    rw [← Finset.smul_sum]; rfl
  rw [hrew ρ, hrew σ]
  calc relativeEntropy
        (∑ ε : n → Bool, c • (signDiag m 𝕜 ε * ρ * (signDiag m 𝕜 ε)ᴴ))
        (∑ ε : n → Bool, c • (signDiag m 𝕜 ε * σ * (signDiag m 𝕜 ε)ᴴ))
      ≤ ∑ ε : n → Bool,
          (c : EReal) * relativeEntropy
            (signDiag m 𝕜 ε * ρ * (signDiag m 𝕜 ε)ᴴ)
            (signDiag m 𝕜 ε * σ * (signDiag m 𝕜 ε)ᴴ) :=
        relativeEntropy_sum_smul_le Finset.univ (fun _ _ ↦ hc) hsum1
          (fun ε _ ↦ hρ.mul_mul_conjTranspose_same _)
          (fun ε _ ↦ hσ.mul_mul_conjTranspose_same _)
    _ = ∑ _ : n → Bool, (c : EReal) * relativeEntropy ρ σ := by
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [relativeEntropy_conj_of_conjTranspose_mul_self (signDiag_conjTranspose_mul_self ε)]
    _ = relativeEntropy ρ σ :=
        ereal_sum_coe_mul_const Finset.univ (fun _ _ ↦ hc) hsum1 (relativeEntropy_ne_bot ρ σ)

/-- **Monotonicity of quantum relative entropy under right partial trace**: for positive
semidefinite bipartite matrices `ρ σ : Matrix (m × n) (m × n) 𝕜` over any `[RCLike 𝕜]`,
`relativeEntropy ρ.partialTraceRight σ.partialTraceRight ≤ relativeEntropy ρ σ`. -/
theorem relativeEntropy_partialTraceRight_le {ρ σ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy ρ.partialTraceRight σ.partialTraceRight ≤ relativeEntropy ρ σ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have hzero (Y : Matrix (m × n) (m × n) 𝕜) : Y.partialTraceRight = 0 := by
      ext i j; simp [partialTraceRight_apply]
    have hzero' (Y : Matrix (m × n) (m × n) 𝕜) : Y = 0 := Subsingleton.elim _ _
    rw [hzero ρ, hzero σ, hzero' ρ, relativeEntropy_self, relativeEntropy_zero_left]
  · set N : ℕ := Fintype.card n
    have hN : NeZero N := ⟨Fintype.card_ne_zero⟩
    let e : n ≃ ZMod N := Fintype.equivOfCardEq (ZMod.card N).symm
    let shift (t : ZMod N) : m × n ≃ m × n :=
      (Equiv.refl m).prodCongr (e.trans ((Equiv.addRight t).trans e.symm))
    have hshift (t : ZMod N) (i : m) (l : n) : shift t (i, l) = (i, e.symm (e l + t)) := rfl
    set w : ℝ := (N : ℝ)⁻¹
    have hw : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := n))
    have hw1 : ∑ _ : ZMod N, w = 1 := by
      simp [w, ZMod.card N, mul_inv_cancel₀ hN_ne]
    have htwirl (Y : Matrix (m × n) (m × n) 𝕜) :
        ∑ t : ZMod N, w • (dephaseRight Y).submatrix (shift t) (shift t) =
          Y.partialTraceRight ⊗ₖ (w • (1 : Matrix n n 𝕜)) := by
      ext ⟨i₁, l₁⟩ ⟨i₂, l₂⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, submatrix_apply, hshift, dephaseRight_apply,
        kroneckerMap_apply, Matrix.one_apply]
      by_cases hl : l₁ = l₂
      · subst hl
        simp only [↓reduceIte, ← Finset.smul_sum]
        have hsum_eq : ∑ t : ZMod N, Y (i₁, e.symm (e l₁ + t)) (i₂, e.symm (e l₁ + t)) =
            Y.partialTraceRight i₁ i₂ := by
          rw [partialTraceRight_apply,
            ← Equiv.sum_comp ((Equiv.addLeft (e l₁)).trans e.symm)
              (fun k : n ↦ Y (i₁, k) (i₂, k))]
          rfl
        rw [hsum_eq, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one,
          mul_comm (Y.partialTraceRight i₁ i₂)]
      · have hne (t : ZMod N) : e.symm (e l₁ + t) ≠ e.symm (e l₂ + t) := fun heq ↦
          hl (e.injective (add_right_cancel (e.symm.injective heq)))
        simp [hl, hne]
    have hdephase_psd {Y : Matrix (m × n) (m × n) 𝕜} (hY : Y.PosSemidef) :
        (dephaseRight Y).PosSemidef :=
      (posSemidef_sum Finset.univ fun ε _ ↦ hY.mul_mul_conjTranspose_same _).smul
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc relativeEntropy ρ.partialTraceRight σ.partialTraceRight
        = relativeEntropy (ρ.partialTraceRight ⊗ₖ (w • (1 : Matrix n n 𝕜)))
            (σ.partialTraceRight ⊗ₖ (w • (1 : Matrix n n 𝕜))) :=
          (relativeEntropy_kronecker_inv_card_smul_one hρ.partialTraceRight
            hσ.partialTraceRight).symm
      _ = relativeEntropy
            (∑ t : ZMod N, w • (dephaseRight ρ).submatrix (shift t) (shift t))
            (∑ t : ZMod N, w • (dephaseRight σ).submatrix (shift t) (shift t)) := by
          rw [htwirl ρ, htwirl σ]
      _ ≤ ∑ t : ZMod N, (w : EReal) * relativeEntropy
            ((dephaseRight ρ).submatrix (shift t) (shift t))
            ((dephaseRight σ).submatrix (shift t) (shift t)) :=
          relativeEntropy_sum_smul_le Finset.univ (fun _ _ ↦ hw) hw1
            (fun t _ ↦ (hdephase_psd hρ).submatrix (shift t))
            (fun t _ ↦ (hdephase_psd hσ).submatrix (shift t))
      _ = ∑ _ : ZMod N, (w : EReal) * relativeEntropy (dephaseRight ρ) (dephaseRight σ) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [relativeEntropy_submatrix_equiv (shift t)]
      _ = relativeEntropy (dephaseRight ρ) (dephaseRight σ) :=
          ereal_sum_coe_mul_const Finset.univ (fun _ _ ↦ hw) hw1
            (relativeEntropy_ne_bot (dephaseRight ρ) (dephaseRight σ))
      _ ≤ relativeEntropy ρ σ := relativeEntropy_dephaseRight_le hρ hσ

/-- **Monotonicity of quantum relative entropy under left partial trace**: for positive
semidefinite bipartite matrices `ρ σ : Matrix (m × n) (m × n) 𝕜` over any `[RCLike 𝕜]`,
`relativeEntropy ρ.partialTraceLeft σ.partialTraceLeft ≤ relativeEntropy ρ σ`. -/
theorem relativeEntropy_partialTraceLeft_le {ρ σ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy ρ.partialTraceLeft σ.partialTraceLeft ≤ relativeEntropy ρ σ := by
  let e : n × m ≃ m × n := Equiv.prodComm n m
  have hswap (Y : Matrix (m × n) (m × n) 𝕜) :
      Y.partialTraceLeft = (Y.submatrix e e).partialTraceRight := by
    ext i j; simp [partialTraceLeft_apply, partialTraceRight_apply, e]
  rw [hswap ρ, hswap σ]
  exact (relativeEntropy_partialTraceRight_le (hρ.submatrix e) (hσ.submatrix e)).trans_eq
    (relativeEntropy_submatrix_equiv e ρ σ)

end PartialTraceMonotonicity

/-! ### Section 5: Choi–Kraus Characterization and Data Processing Inequality over `[RCLike 𝕜]` -/

section ChoiKraus

private lemma sqrt_mul_star_sqrt_mul {𝕜 : Type*} [RCLike 𝕜] {t : ℝ} (ht : 0 ≤ t) (u v : 𝕜) :
    ((√t : 𝕜) * u) * star ((√t : 𝕜) * v) = (t : 𝕜) * u * star v := by
  have hst : star (√t : 𝕜) = (√t : 𝕜) := by simp
  have hsq : (√t : 𝕜) * (√t : 𝕜) = (t : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt ht]
  rw [star_mul, hst]
  calc (√t : 𝕜) * u * (star v * (√t : 𝕜)) = ((√t : 𝕜) * (√t : 𝕜)) * u * star v := by ring
    _ = (t : 𝕜) * u * star v := by rw [hsq]

/-- Every Kraus operator-sum map `Matrix.krausChannel K` over `[RCLike 𝕜]` is completely positive.
-/
theorem isCompletelyPositiveMap_krausChannel {𝕜 m n ι : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype ι] (K : ι → Matrix n m 𝕜) : IsCompletelyPositiveMap (krausChannel K) := by
  intro k X hX
  have hsum : idTensorMap (Fin k) (krausChannel K) X =
      ∑ r, ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ K r) * X *
        ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ K r)ᴴ := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [idTensorMap_apply, krausChannel_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hleft (d : Fin k) (q : m) :
        (((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ K r) * X) (a, x) (d, q) =
          ∑ p : m, K r x p * X (a, p) (d, q) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca.symm]
      · simp
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hleft, conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply, submatrix_apply]
    rw [Finset.sum_eq_single b]
    · simp [Finset.sum_mul, mul_assoc]
    · intro d _ hdb; simp [hdb.symm]
    · simp
  rw [hsum]
  exact posSemidef_sum _ fun r _ ↦
    hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ K r)

/-- A Kraus operator-sum map `Matrix.krausChannel K` is trace-preserving if and only if
`∑ r, (K r)ᴴ * K r = 1`. -/
private theorem isTracePreservingMap_krausChannel_iff {𝕜 m n ι : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [Fintype ι] {K : ι → Matrix n m 𝕜} :
    IsTracePreservingMap (krausChannel K) ↔ ∑ r, (K r)ᴴ * K r = 1 := by
  refine ⟨fun htr ↦ ?_, fun hK A ↦ ?_⟩
  · set M : Matrix m m 𝕜 := ∑ r, (K r)ᴴ * K r
    ext a b
    have hcyc : (krausChannel K (Matrix.single b a (1 : 𝕜))).trace =
        (M * Matrix.single b a (1 : 𝕜)).trace := by
      simp only [krausChannel_apply, trace_sum, M, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦
        trace_mul_cycle (K r) (Matrix.single b a (1 : 𝕜)) (K r)ᴴ
    have hMab : (M * Matrix.single b a (1 : 𝕜)).trace = M a b := by
      simp only [trace, diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · simp only [and_true]
        rw [Finset.sum_eq_single b]
        · simp
        · intro d _ hdb; simp [hdb.symm]
        · simp
      · intro c _ hca; simp [hca.symm]
      · simp
    have h1ab : (Matrix.single b a (1 : 𝕜)).trace = (1 : Matrix m m 𝕜) a b := by
      simp only [trace, diag_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp only [ite_eq_right_iff, and_imp]
        rintro rfl rfl
        exact absurd rfl hab
    rw [← hMab, ← hcyc, htr (Matrix.single b a (1 : 𝕜)), h1ab]
  · simp only [krausChannel_apply, trace_sum]
    have hcyc (r : ι) : (K r * A * (K r)ᴴ).trace = ((K r)ᴴ * K r * A).trace := by
      rw [trace_mul_cycle]
    simp_rw [hcyc, ← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- **Choi–Kraus theorem over `[RCLike 𝕜]`**: every completely positive linear map
`Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜` admits a Kraus representation `Φ = krausChannel K` indexed
by `m × n`. -/
theorem exists_kraus_of_isCompletelyPositiveMap {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hΦ : IsCompletelyPositiveMap Φ) :
    ∃ K : m × n → Matrix n m 𝕜, Φ = krausChannel K := by
  classical
  let v : m × m → 𝕜 := fun p ↦ if p.1 = p.2 then 1 else 0
  let Ω : Matrix (m × m) (m × m) 𝕜 := Matrix.vecMulVec v (star v)
  have hΩ_block (a b : m) : Ω.submatrix (a, ·) (b, ·) = Matrix.single a b (1 : 𝕜) := by
    ext i j
    simp only [Ω, submatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply, v, Matrix.single_apply]
    by_cases hai : a = i <;> by_cases hbj : b = j <;> simp [hai, hbj]
  let J : Matrix (m × n) (m × n) 𝕜 := idTensorMap m Φ Ω
  have hJ : J.PosSemidef := hΦ.isPositiveMap_idTensorMap m (posSemidef_vecMulVec_self_star v)
  have hJ_apply (a b : m) (x y : n) : J (a, x) (b, y) = Φ (Matrix.single a b (1 : 𝕜)) x y := by
    simp [J, idTensorMap_apply, hΩ_block]
  let U : Matrix (m × n) (m × n) 𝕜 := (hJ.1.eigenvectorUnitary : Matrix (m × n) (m × n) 𝕜)
  let K : m × n → Matrix n m 𝕜 := fun r ↦
    Matrix.of fun x a ↦ (√(hJ.1.eigenvalues r) : 𝕜) * U (a, x) r
  refine ⟨K, ?_⟩
  have hsingle (a b : m) :
      Φ (Matrix.single a b (1 : 𝕜)) = krausChannel K (Matrix.single a b (1 : 𝕜)) := by
    ext x y
    rw [← hJ_apply, hJ.1.apply_eq_sum_eigenvalues (a, x) (b, y), krausChannel_apply,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmul : (K r * Matrix.single a b (1 : 𝕜) * (K r)ᴴ) x y = K r x a * star (K r y b) := by
      simp only [Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hca; simp [hca.symm]
        · simp
      · intro d _ hdb
        have hzero : ∑ c : m, K r x c * (if a = c ∧ b = d then (1 : 𝕜) else 0) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by simp [hdb.symm]
        rw [hzero, zero_mul]
      · simp
    rw [hmul]
    exact (sqrt_mul_star_sqrt_mul (hJ.eigenvalues_nonneg r) (U (a, x) r) (U (b, y) r)).symm
  ext1 A
  have hA : A = ∑ a, ∑ b, A a b • Matrix.single a b (1 : 𝕜) := by
    conv_lhs => rw [matrix_eq_sum_single A]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hA]
  conv_rhs => rw [hA]
  simp only [map_sum, map_smul, hsingle]

/-- Complete positivity equivalence with Kraus representability over `[RCLike 𝕜]`. -/
private theorem isCompletelyPositiveMap_iff_exists_kraus {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} :
    IsCompletelyPositiveMap Φ ↔ ∃ K : m × n → Matrix n m 𝕜, Φ = krausChannel K :=
  ⟨exists_kraus_of_isCompletelyPositiveMap,
    fun ⟨K, hK⟩ ↦ hK ▸ isCompletelyPositiveMap_krausChannel K⟩

/-- Every completely positive trace-preserving (CPTP) map over `[RCLike 𝕜]` admits a normalized
Kraus representation `Φ = krausChannel K` with `∑ r, (K r)ᴴ * K r = 1`. -/
theorem exists_kraus_of_isCompletelyPositiveMap_of_isTracePreservingMap
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΦ : IsCompletelyPositiveMap Φ) (htr : IsTracePreservingMap Φ) :
    ∃ K : m × n → Matrix n m 𝕜, Φ = krausChannel K ∧ ∑ r, (K r)ᴴ * K r = 1 := by
  obtain ⟨K, rfl⟩ := exists_kraus_of_isCompletelyPositiveMap hΦ
  exact ⟨K, rfl, isTracePreservingMap_krausChannel_iff.mp htr⟩

/-- Characterization of quantum channels (`Matrix.IsQuantumChannel`) over `ℂ` by normalized Kraus
operators indexed by `m × n`. -/
private theorem isQuantumChannel_iff_exists_kraus {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsQuantumChannel Φ ↔
      ∃ K : m × n → Matrix n m ℂ, Φ = krausChannel K ∧ ∑ r, (K r)ᴴ * K r = 1 := by
  rw [isQuantumChannel_iff, isCompletelyPositiveMap_iff_exists_kraus]
  refine ⟨fun ⟨⟨K, hK⟩, htr⟩ ↦ ⟨K, hK, isTracePreservingMap_krausChannel_iff.mp (hK ▸ htr)⟩,
    fun ⟨K, hK, hsum⟩ ↦ ⟨⟨K, hK⟩, hK ▸ isTracePreservingMap_krausChannel_iff.mpr hsum⟩⟩

end ChoiKraus

section DPI

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Data Processing Inequality for normalized Kraus channels** over `[RCLike 𝕜]`: if
`∑ r, (K r)ᴴ * K r = 1` and `ρ, σ` are positive semidefinite, then
`relativeEntropy (krausChannel K ρ) (krausChannel K σ) ≤ relativeEntropy ρ σ`. -/
theorem relativeEntropy_krausChannel_le {ι : Type*} [Fintype ι] {K : ι → Matrix n m 𝕜}
    (hK : ∑ r, (K r)ᴴ * K r = 1) {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (krausChannel K ρ) (krausChannel K σ) ≤ relativeEntropy ρ σ := by
  classical
  let W : Matrix (n × ι) m 𝕜 := Matrix.of fun p j ↦ K p.2 p.1 j
  have hW : Wᴴ * W = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hsum_eq : ∑ r : ι, ∑ x : n, star (K r x i) * K r x j =
        (∑ r : ι, (K r)ᴴ * K r) i j := by
      simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [hsum_eq, hK]
  have hpt (X : Matrix m m 𝕜) : (W * X * Wᴴ).partialTraceRight = krausChannel K X := by
    ext x y
    simp only [partialTraceRight_apply, krausChannel_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [W, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, mul_assoc]
  rw [← hpt ρ, ← hpt σ]
  exact (relativeEntropy_partialTraceRight_le (hρ.mul_mul_conjTranspose_same W)
    (hσ.mul_mul_conjTranspose_same W)).trans_eq
    (relativeEntropy_conj_of_conjTranspose_mul_self hW ρ σ)

/-- **Quantum Data Processing Inequality (Lindblad–Uhlmann)** over `[RCLike 𝕜]`: every completely
positive trace-preserving linear map `Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜` contracts Umegaki
relative entropy on positive semidefinite matrices `ρ, σ`:
`relativeEntropy (Φ ρ) (Φ σ) ≤ relativeEntropy ρ σ`. -/
theorem IsCompletelyPositiveMap.relativeEntropy_le {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΦ : IsCompletelyPositiveMap Φ) (htr : IsTracePreservingMap Φ)
    {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (Φ ρ) (Φ σ) ≤ relativeEntropy ρ σ := by
  obtain ⟨K, rfl, hK⟩ := exists_kraus_of_isCompletelyPositiveMap_of_isTracePreservingMap hΦ htr
  exact relativeEntropy_krausChannel_le hK hρ hσ

/-- **Quantum Data Processing Inequality for `Matrix.IsQuantumChannel`**: every quantum channel
`Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` contracts `Matrix.relativeEntropy` on positive semidefinite
matrices `ρ, σ`. -/
theorem IsQuantumChannel.relativeEntropy_le {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsQuantumChannel Φ) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (Φ ρ) (Φ σ) ≤ relativeEntropy ρ σ :=
  hΦ.isCompletelyPositiveMap.relativeEntropy_le hΦ.isTracePreservingMap hρ hσ

/-- **Ancilla invariance of quantum relative entropy**: tensoring positive semidefinite matrices
`ρ, σ` with any density matrix `τ` preserves `Matrix.relativeEntropy`:
`relativeEntropy (ρ ⊗ₖ τ) (σ ⊗ₖ τ) = relativeEntropy ρ σ`. -/
theorem relativeEntropy_kronecker_of_isDensityMatrix {ρ σ : Matrix m m 𝕜} {τ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hτ : τ.IsDensityMatrix) :
    relativeEntropy (ρ ⊗ₖ τ) (σ ⊗ₖ τ) = relativeEntropy ρ σ := by
  have hτ_psd : τ.PosSemidef := hτ.posSemidef
  have hτ_herm : τ.IsHermitian := hτ.isHermitian
  let U : Matrix n n 𝕜 := (hτ_herm.eigenvectorUnitary : Matrix n n 𝕜)
  let K : n → Matrix (m × n) m 𝕜 := fun r ↦
    Matrix.of fun p j ↦ if p.1 = j then (√(hτ_herm.eigenvalues r) : 𝕜) * U p.2 r else 0
  have hK_apply (X : Matrix m m 𝕜) : krausChannel K X = X ⊗ₖ τ := by
    ext ⟨i₁, l₁⟩ ⟨i₂, l₂⟩
    rw [krausChannel_apply, Matrix.sum_apply, kroneckerMap_apply]
    have hterm (r : n) : (K r * X * (K r)ᴴ) (i₁, l₁) (i₂, l₂) =
        X i₁ i₂ * ((hτ_herm.eigenvalues r : 𝕜) * U l₁ r * star (U l₂ r)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₂]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
        · simp only [K, conjTranspose_apply, Matrix.of_apply, ↓reduceIte]
          calc (√(hτ_herm.eigenvalues r) : 𝕜) * U l₁ r * X i₁ i₂ *
                star ((√(hτ_herm.eigenvalues r) : 𝕜) * U l₂ r)
              = X i₁ i₂ * (((√(hτ_herm.eigenvalues r) : 𝕜) * U l₁ r) *
                  star ((√(hτ_herm.eigenvalues r) : 𝕜) * U l₂ r)) := by ring
            _ = X i₁ i₂ * ((hτ_herm.eigenvalues r : 𝕜) * U l₁ r * star (U l₂ r)) := by
              rw [sqrt_mul_star_sqrt_mul (hτ_psd.eigenvalues_nonneg r)]
        · intro j _ hji₁
          simp [K, hji₁.symm]
        · simp
      · intro j _ hji₂
        have hK0 : (K r)ᴴ j (i₂, l₂) = 0 := by simp [K, hji₂.symm]
        rw [hK0, mul_zero]
      · simp
    have hsum : ∑ r, (K r * X * (K r)ᴴ) (i₁, l₁) (i₂, l₂) =
        ∑ r, X i₁ i₂ * ((hτ_herm.eigenvalues r : 𝕜) * U l₁ r * star (U l₂ r)) :=
      Finset.sum_congr rfl fun r _ ↦ hterm r
    rw [hsum, ← Finset.mul_sum, ← hτ_herm.apply_eq_sum_eigenvalues l₁ l₂]
  have hK_tp : IsTracePreservingMap (krausChannel K) := fun A ↦ by
    rw [hK_apply, trace_kronecker, hτ.trace, mul_one]
  apply le_antisymm
  · rw [← hK_apply ρ, ← hK_apply σ]
    exact relativeEntropy_krausChannel_le (isTracePreservingMap_krausChannel_iff.mp hK_tp) hρ hσ
  · have hpt (X : Matrix m m 𝕜) : (X ⊗ₖ τ).partialTraceRight = X := by
      rw [partialTraceRight_kronecker, hτ.trace, one_smul]
    have hpsd {X : Matrix m m 𝕜} (hX : X.PosSemidef) : (X ⊗ₖ τ).PosSemidef := by
      rw [← hK_apply X]
      exact (isCompletelyPositiveMap_krausChannel K).isPositiveMap hX
    calc relativeEntropy ρ σ
        = relativeEntropy (ρ ⊗ₖ τ).partialTraceRight (σ ⊗ₖ τ).partialTraceRight := by
          rw [hpt ρ, hpt σ]
      _ ≤ relativeEntropy (ρ ⊗ₖ τ) (σ ⊗ₖ τ) :=
          relativeEntropy_partialTraceRight_le (hpsd hρ) (hpsd hσ)

/-- **Uhlmann monotonicity of von Neumann entropy under unital CPTP maps**: if
`Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜` is completely positive, trace-preserving, and unital
(`Φ 1 = 1`), then `ρ.vonNeumannEntropy ≤ (Φ ρ).vonNeumannEntropy` for every positive semidefinite
`ρ`. -/
theorem IsCompletelyPositiveMap.vonNeumannEntropy_le_of_map_one
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜}
    (hΦ : IsCompletelyPositiveMap Φ) (htr : IsTracePreservingMap Φ) (h1 : Φ 1 = 1)
    {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    ρ.vonNeumannEntropy ≤ (Φ ρ).vonNeumannEntropy := by
  rcases isEmpty_or_nonempty m with hm | hm
  · rw [Subsingleton.elim ρ 0, Subsingleton.elim (Φ 0) 0]
  · have hΦ1 : Φ ((1 : ℝ) • (1 : Matrix m m 𝕜)) = (1 : ℝ) • (1 : Matrix m m 𝕜) := by
      simpa using h1
    have hdpi := hΦ.relativeEntropy_le htr hρ
      ((PosDef.one (n := m) (R := 𝕜)).posSemidef.smul (zero_le_one' ℝ))
    rw [hΦ1, (hΦ.isPositiveMap hρ).1.relativeEntropy_smul_one one_ne_zero,
      hρ.1.relativeEntropy_smul_one one_ne_zero, EReal.coe_le_coe_iff, Real.log_one] at hdpi
    linarith

/-- Unital quantum channels (`Φ 1 = 1`) do not decrease von Neumann entropy on positive
semidefinite states. -/
theorem IsQuantumChannel.vonNeumannEntropy_le_of_map_one
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsQuantumChannel Φ) (h1 : Φ 1 = 1)
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    ρ.vonNeumannEntropy ≤ (Φ ρ).vonNeumannEntropy :=
  hΦ.isCompletelyPositiveMap.vonNeumannEntropy_le_of_map_one hΦ.isTracePreservingMap h1 hρ

end DPI

/-! ### Section 6: `Fin 2` Strict Contraction and Hypothesis-Sharpness Witnesses -/

section FinTwoWitnesses

/-- **Strict contraction witness on qubits (`Fin 2`)**: there exist non-commuting density matrices
`ρ, σ : Matrix (Fin 2) (Fin 2) ℂ` and a quantum channel `Φ` (complete dephasing) such that
`0 < relativeEntropy (Φ ρ) (Φ σ) < relativeEntropy ρ σ < ⊤`. -/
theorem exists_strict_relativeEntropy_contraction_fin_two :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ)
      (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ * σ ≠ σ * ρ ∧ IsQuantumChannel Φ ∧
      0 < relativeEntropy (Φ ρ) (Φ σ) ∧
      relativeEntropy (Φ ρ) (Φ σ) < relativeEntropy ρ σ ∧
      relativeEntropy ρ σ < ⊤ := by
  let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((√2)⁻¹ : ℝ)
  have hW : Wᴴ * W = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [W, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.one_apply_eq]
    norm_cast
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    calc (√2)⁻¹ * (√2)⁻¹ + (√2)⁻¹ * (√2)⁻¹ = 2 * ((√2 * √2)⁻¹) := by ring
      _ = 1 := by rw [h2]; norm_num
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := W * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Wᴴ
  have hρ_entry (i j : Fin 2) : ρ i j = (2⁻¹ : ℂ) := by
    simp only [ρ, W, Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, mul_one,
      conjTranspose_apply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have hval : (√2)⁻¹ * (√2)⁻¹ = (2⁻¹ : ℝ) := by
      calc (√2)⁻¹ * (√2)⁻¹ = (√2 * √2)⁻¹ := by ring
        _ = 2⁻¹ := by rw [h2]
    rw [← Complex.ofReal_mul, hval, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hρ : ρ.IsDensityMatrix := by
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).IsDensityMatrix :=
      isDensityMatrix_iff.mpr ⟨PosDef.one.posSemidef, by simp⟩
    exact h1.conj_of_conjTranspose_mul_self hW
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 4 else 1 / 4
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (d i : ℂ)
  have hσ_pd : σ.PosDef := by
    rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> simp [d]
  have hσ : σ.IsDensityMatrix := isDensityMatrix_iff.mpr <| by
    refine ⟨hσ_pd.posSemidef, ?_⟩
    simp only [σ, d, trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hnc : ρ * σ ≠ σ * ρ := fun heq ↦ by
    have h01 := congr_fun₂ heq 0 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hρ_entry, σ, d, diagonal_apply] at h01
    norm_num at h01
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun r ↦ Matrix.single r r (1 : ℂ)
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := krausChannel K
  have hK : ∑ r : Fin 2, (K r)ᴴ * K r = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single]
  have hΦ : IsQuantumChannel Φ := isQuantumChannel_krausChannel hK
  have hΦρ : Φ ρ = (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ, krausChannel_apply, K, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single, hρ_entry]
  have hΦσ : Φ σ = σ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ, krausChannel_apply, K, σ, d, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single]
  have hΦρ_ne_σ : Φ ρ ≠ σ := fun heq ↦ by
    have h00 := congr_fun₂ heq 0 0
    rw [hΦρ] at h00
    simp [σ, d] at h00
    norm_num at h00
  have hpos : 0 < relativeEntropy (Φ ρ) (Φ σ) := by
    rw [hΦσ]
    exact lt_of_le_of_ne ((hΦ.isDensityMatrix hρ).relativeEntropy_nonneg hσ)
      (Ne.symm (mt ((hΦ.isDensityMatrix hρ).relativeEntropy_eq_zero_iff hσ).mp hΦρ_ne_σ))
  have hcomm_log (r : Fin 2) : cfc Real.log σ * K r = K r * cfc Real.log σ := by
    refine hσ.isHermitian.cfc_mul_eq_mul_cfc hσ.isHermitian ?_ Real.log
    ext i j
    fin_cases r <;> fin_cases i <;> fin_cases j <;>
      simp [σ, d, K, Matrix.mul_apply, Matrix.single]
  have htr_log : (Φ ρ * cfc Real.log σ).trace = (ρ * cfc Real.log σ).trace := by
    simp only [Φ, krausChannel_apply, Finset.sum_mul, trace_sum]
    have hcyc (r : Fin 2) : (K r * ρ * (K r)ᴴ * cfc Real.log σ).trace =
        ((K r)ᴴ * K r * (ρ * cfc Real.log σ)).trace := by
      calc (K r * ρ * (K r)ᴴ * cfc Real.log σ).trace
          = (K r * ρ * ((K r)ᴴ * cfc Real.log σ)).trace := by simp only [Matrix.mul_assoc]
        _ = (K r * ρ * (cfc Real.log σ * (K r)ᴴ)).trace := by
              have hKr : (K r)ᴴ = K r := by simp [K]
              rw [hKr, (hcomm_log r).symm]
        _ = ((K r * ρ * cfc Real.log σ) * (K r)ᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = ((K r)ᴴ * K r * (ρ * cfc Real.log σ)).trace := by
              rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    simp_rw [hcyc, ← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]
  have hSρ : ρ.vonNeumannEntropy = 0 := by
    rw [vonNeumannEntropy_conj_of_conjTranspose_mul_self hW, vonNeumannEntropy_one]
  have hSΦρ : (Φ ρ).vonNeumannEntropy = Real.log 2 := by
    rw [hΦρ, vonNeumannEntropy_inv_card_smul_one]; simp
  have hDρ : relativeEntropy ρ σ = ((-RCLike.re (ρ * cfc Real.log σ).trace : ℝ) : EReal) := by
    have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]; exact bot_le
    rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hSρ, neg_zero, zero_sub]
  have hDΦρ : relativeEntropy (Φ ρ) (Φ σ) =
      ((-(Real.log 2) - RCLike.re (ρ * cfc Real.log σ).trace : ℝ) : EReal) := by
    rw [hΦσ]
    have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (Φ ρ).mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]; exact bot_le
    rw [(hΦ.isDensityMatrix hρ).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
      hSΦρ, htr_log]
  refine ⟨ρ, σ, Φ, hρ, hσ, hnc, hΦ, hpos, ?_, ?_⟩
  · rw [hDΦρ, hDρ, EReal.coe_lt_coe_iff]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · rw [hDρ]
    exact EReal.coe_lt_top _

/-- **Sharpness of trace-preservation**: on `Fin 2` over any `[RCLike 𝕜]`, there exist a completely
positive map `Φ` (not trace-preserving) and density matrices `ρ, σ` with
`relativeEntropy ρ σ < relativeEntropy (Φ ρ) (Φ σ)`. -/
theorem exists_cp_not_tracePreserving_relativeEntropy_gt_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) 𝕜)
      (Φ : Matrix (Fin 2) (Fin 2) 𝕜 →ₗ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜),
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      IsCompletelyPositiveMap Φ ∧ ¬IsTracePreservingMap Φ ∧
      relativeEntropy ρ σ < relativeEntropy (Φ ρ) (Φ σ) := by
  let W : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hW : Wᴴ * W = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [W, Matrix.mul_apply]
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 := W * (1 : Matrix (Fin 1) (Fin 1) 𝕜) * Wᴴ
  have hρ : ρ.IsDensityMatrix :=
    (isDensityMatrix_iff.mpr ⟨PosDef.one.posSemidef, by simp⟩ :
        (1 : Matrix (Fin 1) (Fin 1) 𝕜).IsDensityMatrix).conj_of_conjTranspose_mul_self hW
  let σ : Matrix (Fin 2) (Fin 2) 𝕜 :=
    (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  have hσ : σ.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
  let K : Unit → Matrix (Fin 2) (Fin 2) 𝕜 := fun _ ↦ (√2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  let Φ : Matrix (Fin 2) (Fin 2) 𝕜 →ₗ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜 := krausChannel K
  have hΦ_cp : IsCompletelyPositiveMap Φ := isCompletelyPositiveMap_krausChannel K
  have hΦ_apply (X : Matrix (Fin 2) (Fin 2) 𝕜) : Φ X = (2 : ℝ) • X := by
    simp only [Φ, krausChannel_apply, Fintype.univ_punit, Finset.sum_singleton, K,
      conjTranspose_smul, star_trivial, conjTranspose_one, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hnot_tp : ¬IsTracePreservingMap Φ := fun htp ↦ by
    have h1 := htp ρ
    rw [hΦ_apply, trace_smul, hρ.trace, RCLike.real_smul_eq_coe_mul, mul_one] at h1
    have hre := congrArg RCLike.re h1
    simp at hre
  have hDρ : relativeEntropy ρ σ = ((Real.log 2 : ℝ) : EReal) := by
    have hSρ : ρ.vonNeumannEntropy = 0 := by
      rw [vonNeumannEntropy_conj_of_conjTranspose_mul_self hW, vonNeumannEntropy_one]
    rw [hρ.isHermitian.relativeEntropy_smul_one (by norm_num), hSρ, hρ.re_trace]
    simp [Real.log_inv]
  refine ⟨ρ, σ, Φ, hρ, hσ, hΦ_cp, hnot_tp, ?_⟩
  rw [hΦ_apply, hΦ_apply, relativeEntropy_smul_of_pos (by norm_num) hρ.posSemidef hσ.posSemidef,
    hDρ, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- **Sharpness of complete positivity**: on `Fin 2` over any `[RCLike 𝕜]`, there exist a
trace-preserving, star-preserving linear map `Φ` (not positive, hence not completely positive) and
density matrices `ρ, σ` whose images `Φ ρ, Φ σ` are also density matrices, yet
`relativeEntropy ρ σ < ⊤` while `relativeEntropy (Φ ρ) (Φ σ) = ⊤`. -/
theorem exists_tracePreserving_not_cp_relativeEntropy_top_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) 𝕜)
      (Φ : Matrix (Fin 2) (Fin 2) 𝕜 →ₗ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜),
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      (Φ ρ).IsDensityMatrix ∧ (Φ σ).IsDensityMatrix ∧
      IsTracePreservingMap Φ ∧ IsStarPreservingMap Φ ∧ ¬IsCompletelyPositiveMap Φ ∧
      relativeEntropy ρ σ < ⊤ ∧ relativeEntropy (Φ ρ) (Φ σ) = ⊤ := by
  let Φ : Matrix (Fin 2) (Fin 2) 𝕜 →ₗ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜 :=
    { toFun := fun A ↦ diagonal fun i ↦ if i = 0 then 2 * A 0 0 else A 1 1 - A 0 0
      map_add' := fun A B ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := fun c A ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring }
  have htp : IsTracePreservingMap Φ := fun A ↦ by
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, trace_diagonal, trace_fin_two, Fin.sum_univ_two]
    simp; ring
  have hsp : IsStarPreservingMap Φ := fun A ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ]
  have hnot_cp : ¬IsCompletelyPositiveMap Φ := fun hcp ↦ by
    let P : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ if i = 0 then 1 else 0
    have hP : P.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
    have hΦP := hcp.isPositiveMap hP
    let v : Fin 2 → 𝕜 := fun i ↦ if i = 0 then 0 else 1
    have hq := hΦP.re_dotProduct_nonneg v
    have hval : star v ⬝ᵥ (Φ P) *ᵥ v = (-1 : 𝕜) := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, Φ, P, v]
    rw [hval] at hq
    simp at hq
    norm_num at hq
  let dρ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
  let dΦρ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 3
  let dΦσ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (dρ i : 𝕜)
  let σ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun _ ↦ ((1 / 2 : ℝ) : 𝕜)
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr <| by
    refine ⟨PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr ?_, ?_⟩
    · fin_cases i <;> norm_num [dρ]
    · simp only [ρ, dρ, trace_diagonal, Fin.sum_univ_two]
      norm_cast; norm_num
  have hσ_pd : σ.PosDef := by
    rw [posDef_diagonal_iff]; intro i
    exact RCLike.ofReal_pos.mpr (by norm_num)
  have hσ : σ.IsDensityMatrix := isDensityMatrix_iff.mpr <| by
    refine ⟨hσ_pd.posSemidef, ?_⟩
    simp only [σ, trace_diagonal, Fin.sum_univ_two]
    norm_cast; norm_num
  have hΦρ_eq : Φ ρ = diagonal fun i ↦ (dΦρ i : 𝕜) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Φ, ρ, dρ, dΦρ] <;> norm_cast
    norm_num
  have hΦσ_eq : Φ σ = diagonal fun i ↦ (dΦσ i : 𝕜) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Φ, σ, dΦσ]
    norm_cast; norm_num
  have hΦρ : (Φ ρ).IsDensityMatrix := isDensityMatrix_iff.mpr <| by
    refine ⟨?_, (htp ρ).trans hρ.trace⟩
    rw [hΦρ_eq]
    exact PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> norm_num [dΦρ])
  have hΦσ : (Φ σ).IsDensityMatrix := isDensityMatrix_iff.mpr <| by
    refine ⟨?_, (htp σ).trans hσ.trace⟩
    rw [hΦσ_eq]
    exact PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> simp [dΦσ])
  have htop : relativeEntropy (Φ ρ) (Φ σ) = ⊤ := by
    rw [relativeEntropy_eq_top_iff]
    intro hle
    let e₁ : Fin 2 → 𝕜 := fun i ↦ if i = 0 then 0 else 1
    have he₁ : e₁ ∈ LinearMap.ker (Φ σ).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, hΦσ_eq]
      ext i
      fin_cases i <;> simp [dΦσ, e₁, mulVec, dotProduct, Fin.sum_univ_two]
    have hρe₁ := hle he₁
    rw [LinearMap.mem_ker, mulVecLin_apply, hΦρ_eq] at hρe₁
    have h1 := congrFun hρe₁ 1
    simp [dΦρ, e₁, mulVec, dotProduct, Fin.sum_univ_two] at h1
  refine ⟨ρ, σ, Φ, hρ, hσ, hΦρ, hΦσ, htp, hsp, hnot_cp, ?_, htop⟩
  rw [relativeEntropy_of_posDef hσ_pd]
  exact EReal.coe_lt_top _

end FinTwoWitnesses

end Matrix
