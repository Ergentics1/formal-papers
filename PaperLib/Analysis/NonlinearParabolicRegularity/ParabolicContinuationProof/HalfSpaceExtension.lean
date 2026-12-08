module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceConstant
public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceCorrection
public import PaperLib.Analysis.NonlinearParabolicRegularity.QSeeleyExtension
public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward

import PaperLib.Analysis.NonlinearParabolicRegularity.OddReflection
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift
import TauCeti.Analysis.PDE.Parabolic.Holder.CompSpatial
import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation
import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction

/-!
# Half-Space Shear Diagonalization, Degree-2 Seeley Extension, and Odd Reflection

Provides the geometric and extension primitives used to reduce constant-coefficient half-space
parabolic boundary problems on `{y | 0 ≤ y_{n-1}}` to global Cauchy problems on `ℝⁿ`:

1. **Shear block-diagonalization and reflection helpers** (`hsShearEquiv`,
   `exists_hsShear_block_diag`, `hsReflLast`): given a symmetric `(λ, Λ)`-uniformly parabolic
   matrix `A`, builds a boundary-preserving linear shear `hsShearEquiv` that block-diagonalizes
   `A` with respect to the last coordinate while controlling ellipticity constants
   `(λ / K_S², Λ * K_S²)`, together with the isometric reflection `hsReflLast` across
   `{y_{n-1} = 0}`.
2. **Slab Hölder constructors and degree-2 Seeley extension** (`mkSlabHolderOn`, `seeley2Factor`,
   `seeley2_correction_to_slab`): builds `HolderSpace` elements on parabolic slabs from sup and
   Hölder bounds, and extends a half-space boundary correction `(W, DW, D2W, dtW)` on
   `{y | 0 ≤ y_{n-1}} × [-1, 0]` across `{y_{n-1} = 0}` to a global `ParabolicC2HolderSpace`
   element on `ℝⁿ × [-1, 0]` via the degree-2 Vandermonde Seeley reflection with uniform norm
   inflation `seeley2Factor α`.
3. **Odd reflection on unit slabs** (`exists_oddReflect_holderSpace_unit`): reflects a scalar
   `HolderSpace` function on `ℝⁿ × [0, 1]` vanishing on `{y_{n-1} = 0} × [0, 1]` oddly across
   `{y_{n-1} = 0}`, with norm at most `3 * ‖h‖`.

## Main declarations

* `TauCeti.PDE.hsShearEquiv`
* `TauCeti.PDE.exists_hsShear_block_diag`
* `TauCeti.PDE.hsReflLast`
* `TauCeti.PDE.mkSlabHolderOn`
* `TauCeti.PDE.seeley2_correction_to_slab`
* `TauCeti.PDE.exists_oddReflect_holderSpace_unit`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Metric Function Filter Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal BoundedContinuousFunction

variable {n : ℕ}

private local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

/-! ### Section 1: Shear block-diagonalization and reflection helpers -/

section ShearAndReflection

/-- Linear shear equivalence on `ℝⁿ` preserving `{y_{n-1} = 0}`. -/
@[expose] def hsShearLinear (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun i ↦ y i + c i * y (lastIdx hn)
  map_add' _ _ := by ext i; dsimp; ring
  map_smul' _ _ := by ext i; dsimp; ring
  invFun x := WithLp.toLp 2 fun i ↦ x i - c i * x (lastIdx hn)
  left_inv y := by ext i; dsimp; rw [hc_last]; ring
  right_inv x := by ext i; dsimp; rw [hc_last]; ring

/-- Boundary-preserving linear shear equivalence on `ℝⁿ`. -/
@[expose] def hsShearEquiv (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (hsShearLinear hn c hc_last).toContinuousLinearEquiv

/-- The shear `hsShearEquiv` preserves the last coordinate. -/
lemma hsShearEquiv_last (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    hsShearEquiv hn c hc_last y (lastIdx hn) = y (lastIdx hn) := by
  change y (lastIdx hn) + c (lastIdx hn) * y (lastIdx hn) = _; rw [hc_last, zero_mul, add_zero]

/-- The inverse shear preserves the last coordinate. -/
lemma hsShearEquiv_symm_last (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (hsShearEquiv hn c hc_last).symm x (lastIdx hn) = x (lastIdx hn) := by
  change x (lastIdx hn) - c (lastIdx hn) * x (lastIdx hn) = _; rw [hc_last, zero_mul, sub_zero]

private lemma hsShearEquiv_single (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (p : Fin n) :
    hsShearEquiv hn c hc_last (EuclideanSpace.single p 1) =
      if p = lastIdx hn
      then EuclideanSpace.single (lastIdx hn) 1 + ∑ i : Fin n, c i • EuclideanSpace.single i 1
      else EuclideanSpace.single p 1 := by
  ext j; by_cases hp : p = lastIdx hn
  · subst hp
    change (EuclideanSpace.single (lastIdx hn) (1 : ℝ) j +
        c j * EuclideanSpace.single (lastIdx hn) (1 : ℝ) (lastIdx hn)) = _
    simp only [PiLp.single_apply, mul_one, ↓reduceIte, PiLp.add_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, add_right_inj]
    rw [Finset.sum_eq_single j] <;> simp +contextual [Ne.symm]
  · change (EuclideanSpace.single p (1 : ℝ) j +
        c j * EuclideanSpace.single p (1 : ℝ) (lastIdx hn)) = _
    simp [hp, Ne.symm hp, PiLp.single_apply]

/-- Operator norm bound for `hsShearEquiv` and its inverse. -/
lemma hsShearEquiv_norm_le (hn : 0 < n) {c : Fin n → ℝ} (hc_last : c (lastIdx hn) = 0)
    {M : ℝ} (hc : ∀ i, |c i| ≤ M) (y : EuclideanSpace ℝ (Fin n)) :
    ‖hsShearEquiv hn c hc_last y‖ ≤ (1 + (n : ℝ) * M) * ‖y‖ ∧
    ‖(hsShearEquiv hn c hc_last).symm y‖ ≤ (1 + (n : ℝ) * M) * ‖y‖ := by
  let vc : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  have hvc_le : ‖vc‖ ≤ (n : ℝ) * M := by
    rw [show vc = ∑ i : Fin n, c i • EuclideanSpace.single i 1 from by
      ext j; simp [vc, Pi.single_apply]]
    calc ‖∑ i : Fin n, c i • EuclideanSpace.single i (1 : ℝ)‖
        ≤ ∑ i : Fin n, ‖c i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]; exact hc i
      _ = (n : ℝ) * M := by simp
  have hyl : |y (lastIdx hn)| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (lastIdx hn)
  have hbound : ∀ s : ℝ, |s| = 1 →
      ‖y + (s * y (lastIdx hn)) • vc‖ ≤ (1 + (n : ℝ) * M) * ‖y‖ := fun s hs ↦ by
    calc ‖y + (s * y (lastIdx hn)) • vc‖ ≤ ‖y‖ + ‖(s * y (lastIdx hn)) • vc‖ := norm_add_le _ _
      _ = ‖y‖ + |y (lastIdx hn)| * ‖vc‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul]
      _ ≤ ‖y‖ + ‖y‖ * ((n : ℝ) * M) :=
            add_le_add_right (mul_le_mul hyl hvc_le (norm_nonneg _) (norm_nonneg _)) _
      _ = (1 + (n : ℝ) * M) * ‖y‖ := by ring
  refine ⟨?_, ?_⟩
  · rw [show hsShearEquiv hn c hc_last y = y + ((1 : ℝ) * y (lastIdx hn)) • vc from by
      ext i; change y i + c i * y (lastIdx hn) = _; simp [vc]; ring]
    exact hbound 1 (by norm_num)
  · rw [show (hsShearEquiv hn c hc_last).symm y = y + ((-1 : ℝ) * y (lastIdx hn)) • vc from by
      ext i; change y i - c i * y (lastIdx hn) = _; simp [vc]; ring]
    exact hbound (-1) (by norm_num)

private lemma abs_symm_entry_le_of_quad {A : Matrix (Fin n) (Fin n) ℝ} {Lam : ℝ}
    (hAsymm : ∀ i j, A i j = A j i)
    (hA0 : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ A.toQuadraticForm' ξ)
    (hALam : ∀ ξ : EuclideanSpace ℝ (Fin n), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (i j : Fin n) : |A i j| ≤ Lam := by
  have hLam_nn : 0 ≤ Lam := by
    simpa using (hA0 (EuclideanSpace.single i 1)).trans (hALam (EuclideanSpace.single i 1))
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hpair : ∀ a b : Fin n,
      ∑ p : Fin n, ∑ q : Fin n, A p q * EuclideanSpace.single a (1 : ℝ) p *
        EuclideanSpace.single b (1 : ℝ) q = A a b := fun a b ↦ by
    rw [Finset.sum_eq_single a (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hp])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    rw [Finset.sum_eq_single b] <;> simp +contextual
  have hq : ∀ s : ℝ, A.toQuadraticForm' (ei + s • ej : EuclideanSpace ℝ (Fin n)) =
      A i i + 2 * s * A i j + s ^ 2 * A j j := fun s ↦ by
    rw [toQuadraticForm'_eq_doubleSum]
    have hterm : ∀ p q : Fin n, A p q * (ei + s • ej) p * (ei + s • ej) q =
        A p q * ei p * ei q + s * (A p q * ei p * ej q) + s * (A p q * ej p * ei q) +
        s ^ 2 * (A p q * ej p * ej q) := fun p q ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hpair i i, hpair i j, hpair j i, hpair j j, hAsymm j i]; ring
  have hbd : ∀ s : ℝ, |s| = 1 →
      0 ≤ A.toQuadraticForm' (ei + s • ej : EuclideanSpace ℝ (Fin n)) ∧
      A.toQuadraticForm' (ei + s • ej : EuclideanSpace ℝ (Fin n)) ≤ Lam * 4 := fun s hs ↦ by
    have h1 : ‖ei + s • ej‖ ≤ 2 := (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs, hs]; simp [ei, ej]; norm_num)
    have h2 : ‖ei + s • ej‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (ei + s • ej)]
    exact ⟨hA0 (ei + s • ej), (hALam (ei + s • ej)).trans (mul_le_mul_of_nonneg_left h2 hLam_nn)⟩
  obtain ⟨hp_lo, hp_hi⟩ := hbd 1 (by norm_num)
  obtain ⟨hm_lo, hm_hi⟩ := hbd (-1) (by norm_num)
  rw [hq 1] at hp_lo hp_hi; rw [hq (-1)] at hm_lo hm_hi
  rw [abs_le]; constructor <;> linarith

/-- Block-diagonalizes a symmetric uniformly parabolic matrix `A` via a boundary-preserving linear
shear `hsShearEquiv hn c hc_last`, with uniform ellipticity constants `(lam / K_S², Lam * K_S²)`. -/
lemma exists_hsShear_block_diag (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUniformlyParabolicMatrix lam Lam A) :
    let K_S : ℝ := 1 + (n : ℝ) * (Lam / lam)
    let lam_B : ℝ := lam / K_S ^ 2
    let Lam_B : ℝ := Lam * K_S ^ 2
    ∃ (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0) (B : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, |c i| ≤ Lam / lam) ∧
      (∀ p, p ≠ lastIdx hn → B p (lastIdx hn) = 0) ∧
      (∀ q, q ≠ lastIdx hn → B (lastIdx hn) q = 0) ∧
      lam ≤ B (lastIdx hn) (lastIdx hn) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        lam_B * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ ∧ B.toQuadraticForm' ξ ≤ Lam_B * ‖ξ‖ ^ 2) ∧
      (∀ p q, |B p q| ≤ Lam_B) ∧
      ∀ (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        (∀ v₁ v₂, H v₁ v₂ = H v₂ v₁) →
        ∑ p, ∑ q, B p q *
          H (hsShearEquiv hn c hc_last (EuclideanSpace.single p 1))
            (hsShearEquiv hn c hc_last (EuclideanSpace.single q 1)) =
        ∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  intro K_S lam_B Lam_B
  obtain ⟨-, -, hA_symm_m, hA_quad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  have hAsymm : ∀ i j, A i j = A j i := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA_symm_m.eq j) i
  have hA_qf : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧ A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := fun ξ ↦ by
    rw [toQuadraticForm'_eq_doubleSum]; exact hA_quad ξ
  have hLam_pos : 0 < Lam := hlam.trans_le hLam
  have hKS_ge1 : 1 ≤ K_S := by
    dsimp only [K_S]; linarith [show (0 : ℝ) ≤ (n : ℝ) * (Lam / lam) by positivity]
  have hKS_pos : 0 < K_S := by linarith
  have hlamB_pos : 0 < lam_B := by positivity
  have hA_entry : ∀ i j, |A i j| ≤ Lam := fun i j ↦
    abs_symm_entry_le_of_quad hAsymm
      (fun ξ ↦ (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hA_qf ξ).1) (fun ξ ↦ (hA_qf ξ).2) i j
  have hA_ll : lam ≤ A (lastIdx hn) (lastIdx hn) := by
    have h1 := (hA_qf (EuclideanSpace.single (lastIdx hn) 1)).1
    rw [PiLp.norm_single, norm_one, one_pow, mul_one, toQuadraticForm'_eq_doubleSum,
      Finset.sum_eq_single (lastIdx hn) (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hp])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h1
    rw [Finset.sum_eq_single (lastIdx hn)] at h1 <;> simp_all
  have hA_ll_pos : 0 < A (lastIdx hn) (lastIdx hn) := hlam.trans_le hA_ll
  let c : Fin n → ℝ := fun i ↦
    if i = lastIdx hn then 0 else A i (lastIdx hn) / A (lastIdx hn) (lastIdx hn)
  have hc_last : c (lastIdx hn) = 0 := by simp [c]
  have hc_bd : ∀ i, |c i| ≤ Lam / lam := fun i ↦ by
    dsimp only [c]; split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_div, abs_of_pos hA_ll_pos]
      exact div_le_div₀ hLam_pos.le (hA_entry i (lastIdx hn)) hlam hA_ll
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q ↦
    A p q - c p * A (lastIdx hn) q - c q * A p (lastIdx hn) +
      c p * c q * A (lastIdx hn) (lastIdx hn)
  have hB_off_r : ∀ p, p ≠ lastIdx hn → B p (lastIdx hn) = 0 := fun p hp ↦ by
    simp only [B, Matrix.of_apply, zero_mul, sub_zero, c, hp, ↓reduceIte]
    field_simp [hA_ll_pos.ne']; ring
  have hB_off_l : ∀ q, q ≠ lastIdx hn → B (lastIdx hn) q = 0 := fun q hq ↦ by
    simp only [B, Matrix.of_apply, zero_mul, sub_zero, add_zero, c, hq, ↓reduceIte,
      hAsymm (lastIdx hn) q]
    field_simp [hA_ll_pos.ne']; ring
  have hB_ll : B (lastIdx hn) (lastIdx hn) = A (lastIdx hn) (lastIdx hn) := by simp [B, hc_last]
  have hB_ellip : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam_B * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ ∧ B.toQuadraticForm' ξ ≤ Lam_B * ‖ξ‖ ^ 2 := by
    intro ξ
    let s : ℝ := ∑ p : Fin n, c p * ξ p
    let η : EuclideanSpace ℝ (Fin n) := ξ - s • EuclideanSpace.single (lastIdx hn) 1
    have hB_eq : B.toQuadraticForm' ξ = A.toQuadraticForm' η := by
      rw [toQuadraticForm'_eq_doubleSum, toQuadraticForm'_eq_doubleSum]
      have hLHS : ∑ p : Fin n, ∑ q : Fin n, B p q * ξ p * ξ q =
          (∑ p, ∑ q, A p q * ξ p * ξ q) - s * (∑ q, A (lastIdx hn) q * ξ q) -
          s * (∑ p, A p (lastIdx hn) * ξ p) + A (lastIdx hn) (lastIdx hn) * s * s := by
        simp only [B, Matrix.of_apply]
        have hterm : ∀ p q : Fin n,
            (A p q - c p * A (lastIdx hn) q - c q * A p (lastIdx hn) +
              c p * c q * A (lastIdx hn) (lastIdx hn)) * ξ p * ξ q =
            A p q * ξ p * ξ q - (c p * ξ p) * (A (lastIdx hn) q * ξ q) -
            (A p (lastIdx hn) * ξ p) * (c q * ξ q) +
            A (lastIdx hn) (lastIdx hn) * ((c p * ξ p) * (c q * ξ q)) := fun _ _ ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : ∑ p, ∑ q, c p * ξ p * (A (lastIdx hn) q * ξ q) =
            s * ∑ q, A (lastIdx hn) q * ξ q := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
        have h2 : ∑ p, ∑ q, A p (lastIdx hn) * ξ p * (c q * ξ q) =
            s * ∑ p, A p (lastIdx hn) * ξ p := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [mul_comm]
        have h3 : ∑ p, ∑ q, A (lastIdx hn) (lastIdx hn) * ((c p * ξ p) * (c q * ξ q)) =
            A (lastIdx hn) (lastIdx hn) * s * s := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [← mul_assoc]
        rw [h1, h2, h3]
      have hRHS : ∑ i : Fin n, ∑ j : Fin n, A i j * η i * η j =
          (∑ i, ∑ j, A i j * ξ i * ξ j) - s * (∑ j, A (lastIdx hn) j * ξ j) -
          s * (∑ i, A i (lastIdx hn) * ξ i) + A (lastIdx hn) (lastIdx hn) * s * s := by
        have hterm : ∀ i j : Fin n, A i j * η i * η j = A i j * ξ i * ξ j -
            (if i = lastIdx hn then s * (A (lastIdx hn) j * ξ j) else 0) -
            (if j = lastIdx hn then s * (A i (lastIdx hn) * ξ i) else 0) +
            (if i = lastIdx hn ∧ j = lastIdx hn
              then A (lastIdx hn) (lastIdx hn) * s * s else 0) := fun i j ↦ by
          simp only [η, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
          by_cases hi : i = lastIdx hn <;> by_cases hj : j = lastIdx hn <;> simp [hi, hj] <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : ∑ i : Fin n, ∑ j : Fin n,
            (if i = lastIdx hn then s * (A (lastIdx hn) j * ξ j) else 0) =
            s * ∑ j : Fin n, A (lastIdx hn) j * ξ j := by
          rw [Finset.sum_eq_single (lastIdx hn)] <;> simp +contextual [Finset.mul_sum]
        have hs2 : ∑ i : Fin n, ∑ j : Fin n,
            (if j = lastIdx hn then s * (A i (lastIdx hn) * ξ i) else 0) =
            s * ∑ i : Fin n, A i (lastIdx hn) * ξ i := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        have hs3 : ∑ i : Fin n, ∑ j : Fin n,
            (if i = lastIdx hn ∧ j = lastIdx hn
              then A (lastIdx hn) (lastIdx hn) * s * s else 0) =
            A (lastIdx hn) (lastIdx hn) * s * s := by
          rw [Finset.sum_eq_single (lastIdx hn) (fun i _ hi ↦ by simp [hi])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_eq_single (lastIdx hn)] <;> simp +contextual
        rw [hs1, hs2, hs3]
      rw [hLHS, hRHS]
    have hsum_c : ∀ v : EuclideanSpace ℝ (Fin n),
        |∑ p : Fin n, c p * v p| ≤ (n : ℝ) * (Lam / lam) * ‖v‖ := fun v ↦ by
      calc |∑ p : Fin n, c p * v p|
          ≤ ∑ p : Fin n, |c p * v p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin n, (Lam / lam) * ‖v‖ := Finset.sum_le_sum fun p _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hc_bd p) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v p)
              (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * (Lam / lam) * ‖v‖ := by simp [mul_assoc]
    have hcs : ∑ p : Fin n, c p * η p = s := Finset.sum_congr rfl fun p _ ↦ by
      simp only [η, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hp : p = lastIdx hn
      · rw [hp, hc_last, zero_mul, zero_mul]
      · simp [hp]
    have hη_le : ‖η‖ ≤ K_S * ‖ξ‖ := by
      calc ‖ξ - s • EuclideanSpace.single (lastIdx hn) 1‖
          ≤ ‖ξ‖ + ‖s • EuclideanSpace.single (lastIdx hn) (1 : ℝ)‖ := norm_sub_le _ _
        _ = ‖ξ‖ + |s| := by rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        _ ≤ K_S * ‖ξ‖ := by dsimp only [K_S]; linarith [hsum_c ξ]
    have hξ_le : ‖ξ‖ ≤ K_S * ‖η‖ := by
      rw [show ξ = η + s • EuclideanSpace.single (lastIdx hn) 1 by simp [η]]
      calc ‖η + s • EuclideanSpace.single (lastIdx hn) 1‖
          ≤ ‖η‖ + ‖s • EuclideanSpace.single (lastIdx hn) (1 : ℝ)‖ := norm_add_le _ _
        _ = ‖η‖ + |∑ p : Fin n, c p * η p| := by
              rw [hcs, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        _ ≤ K_S * ‖η‖ := by dsimp only [K_S]; linarith [hsum_c η]
    rw [hB_eq]; refine ⟨?_, ?_⟩
    · have hsq := pow_le_pow_left₀ (norm_nonneg ξ) hξ_le 2; rw [mul_pow] at hsq
      dsimp only [lam_B]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < K_S ^ 2)]
      nlinarith only [hsq, (hA_qf η).1, hlam]
    · have hsq := pow_le_pow_left₀ (norm_nonneg η) hη_le 2; rw [mul_pow] at hsq
      exact (hA_qf η).2.trans (by dsimp only [Lam_B]; nlinarith only [hsq, hLam_pos])
  have hB_entry : ∀ p q, |B p q| ≤ Lam_B := fun p q ↦
    abs_symm_entry_le_of_quad
      (fun i j ↦ by simp only [B, Matrix.of_apply, hAsymm i j, hAsymm (lastIdx hn) j,
        hAsymm i (lastIdx hn)]; ring)
      (fun ξ ↦ (by positivity : 0 ≤ lam_B * ‖ξ‖ ^ 2).trans (hB_ellip ξ).1)
      (fun ξ ↦ (hB_ellip ξ).2) p q
  refine ⟨c, hc_last, B, hc_bd, hB_off_r, hB_off_l, by rwa [hB_ll], hB_ellip, hB_entry, ?_⟩
  intro H _; let S := hsShearEquiv hn c hc_last
  have hS_lin : ∀ p : Fin n, S (EuclideanSpace.single p 1) = EuclideanSpace.single p 1 +
      (if p = lastIdx hn then ∑ i : Fin n, c i • EuclideanSpace.single i 1 else 0) := fun p ↦ by
    simp only [S, hsShearEquiv_single]; split_ifs with h <;> simp [h]
  have hcol_r : ∀ q : Fin n, ∑ p : Fin n, B p q *
      H (S (EuclideanSpace.single p 1)) (S (EuclideanSpace.single q 1)) =
      ∑ i : Fin n, (A i q - c q * A i (lastIdx hn)) *
        H (EuclideanSpace.single i 1) (S (EuclideanSpace.single q 1)) := by
    intro q; by_cases hq : q = lastIdx hn
    · subst hq; set sq := S (EuclideanSpace.single (lastIdx hn) 1)
      rw [Finset.sum_eq_single (lastIdx hn) (fun p _ hp ↦ by simp [hB_off_r p hp])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), hB_ll]
      have hH_exp : H (S (EuclideanSpace.single (lastIdx hn) 1)) sq =
          H (EuclideanSpace.single (lastIdx hn) 1) sq +
            ∑ i : Fin n, c i * H (EuclideanSpace.single i 1) sq := by
        conv_lhs => arg 1; arg 2; rw [hS_lin (lastIdx hn)]
        simp only [↓reduceIte, map_add, _root_.add_apply, map_sum, map_smul, FunLike.coe_sum,
          Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hH_exp, mul_add, Finset.mul_sum]
      have heq1 : A (lastIdx hn) (lastIdx hn) * H (EuclideanSpace.single (lastIdx hn) 1) sq =
          ∑ i : Fin n, (if i = lastIdx hn then A i (lastIdx hn) else 0) *
            H (EuclideanSpace.single i 1) sq := by
        rw [Finset.sum_eq_single (lastIdx hn)] <;> simp +contextual
      have heq2 : ∑ i : Fin n,
          A (lastIdx hn) (lastIdx hn) * (c i * H (EuclideanSpace.single i 1) sq) =
          ∑ i : Fin n, (if i ≠ lastIdx hn then A i (lastIdx hn) else 0) *
            H (EuclideanSpace.single i 1) sq := Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i = lastIdx hn
        · simp [hi, hc_last]
        · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, c]
          rw [← mul_assoc, mul_div_cancel₀ _ hA_ll_pos.ne']
      rw [heq1, heq2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = lastIdx hn <;> simp [hi, hc_last]
    · have h1 : ∑ p : Fin n, B p q *
          H (S (EuclideanSpace.single p 1)) (S (EuclideanSpace.single q 1)) =
          ∑ p : Fin n, (if p = lastIdx hn then 0 else
            (A p q - c q * A p (lastIdx hn)) *
              H (EuclideanSpace.single p 1) (S (EuclideanSpace.single q 1))) :=
        Finset.sum_congr rfl fun p _ ↦ by
          by_cases hp : p = lastIdx hn
          · simp [hp, hB_off_l q hq]
          · have hSp : S (EuclideanSpace.single p 1) = EuclideanSpace.single p 1 := by
              simp [hS_lin p, hp]
            have hBpq : B p q = A p q - c q * A p (lastIdx hn) := by
              simp only [B, Matrix.of_apply, c, hp, hq, ↓reduceIte, hAsymm (lastIdx hn) q]
              field_simp [hA_ll_pos.ne']; ring
            simp only [hp, ↓reduceIte, hSp, hBpq]
      rw [h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = lastIdx hn
      · simp only [hi, c, hq, ↓reduceIte, hAsymm (lastIdx hn) q]
        field_simp [hA_ll_pos.ne']; ring
      · simp [hi]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun q _ ↦ hcol_r q]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let tail : ℝ := ∑ j : Fin n,
    (c j * A i (lastIdx hn)) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hS_row : ∀ q : Fin n, (A i q - c q * A i (lastIdx hn)) *
      H (EuclideanSpace.single i 1) (S (EuclideanSpace.single q 1)) =
      A i q * H (EuclideanSpace.single i 1) (EuclideanSpace.single q 1) +
      (if q = lastIdx hn then tail
       else -(c q * A i (lastIdx hn)) *
        H (EuclideanSpace.single i 1) (EuclideanSpace.single q 1)) := fun q ↦ by
    by_cases hq : q = lastIdx hn
    · subst hq
      simp only [hc_last, zero_mul, sub_zero, hS_lin (lastIdx hn), ↓reduceIte, map_add, map_sum,
        map_smul, smul_eq_mul, mul_add, Finset.mul_sum, tail]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [hq, ↓reduceIte, hS_lin q, add_zero]; ring
  simp_rw [hS_row, Finset.sum_add_distrib]
  have hcancel : ∑ q : Fin n, (if q = lastIdx hn then tail else
      -(c q * A i (lastIdx hn)) *
        H (EuclideanSpace.single i 1) (EuclideanSpace.single q 1)) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastIdx hn))]
    simp only [↓reduceIte]
    have hrest : ∑ q ∈ Finset.univ.erase (lastIdx hn), (if q = lastIdx hn then tail else
        -(c q * A i (lastIdx hn)) *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single q 1)) = -tail := by
      rw [← Finset.sum_neg_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastIdx hn))]
      simp only [hc_last, zero_mul, neg_zero, zero_add]
      exact Finset.sum_congr rfl fun q hq ↦ by simp [Finset.ne_of_mem_erase hq]
    linarith
  linarith

/-- Linear reflection equivalence on `ℝⁿ` negating the last coordinate. -/
@[expose] def hsReflLastLinear (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun i ↦ if i = lastIdx hn then -y i else y i
  map_add' _ _ := by ext i; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> ring
  invFun y := WithLp.toLp 2 fun i ↦ if i = lastIdx hn then -y i else y i
  left_inv y := by ext i; dsimp; split_ifs <;> simp
  right_inv y := by ext i; dsimp; split_ifs <;> simp

/-- Isometric reflection across `{y_{n-1} = 0}`. -/
@[expose] def hsReflLast (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { hsReflLastLinear hn with
    norm_map' := fun y ↦ by
      have hsq : ‖hsReflLastLinear hn y‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [hsReflLastLinear]; split_ifs <;> simp
      nlinarith [norm_nonneg (hsReflLastLinear hn y), norm_nonneg y] }

/-- Continuous linear map version of `hsReflLast`. -/
@[expose] def hsReflLastCLM (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (hsReflLast hn).toContinuousLinearMap

/-- Evaluation of `hsReflLastCLM`. -/
@[simp] lemma hsReflLastCLM_apply (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    hsReflLastCLM hn y = hsReflLast hn y := rfl

private lemma hsReflLast_apply (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hsReflLast hn y i = if i = lastIdx hn then -y i else y i := rfl

private lemma hsReflLast_invol (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    hsReflLast hn (hsReflLast hn y) = y := by
  ext i; simp only [hsReflLast_apply]; split_ifs <;> simp

/-- `hsReflLast` fixes `{y_{n-1} = 0}`. -/
lemma hsReflLast_of_last_zero (hn : 0 < n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y (lastIdx hn) = 0) : hsReflLast hn y = y := by
  ext i; simp only [hsReflLast_apply]; split_ifs with h
  · subst h; simp [hy]
  · rfl

/-- Action of `hsReflLast` on standard basis vectors. -/
lemma hsReflLast_single (hn : 0 < n) (i : Fin n) :
    hsReflLast hn (EuclideanSpace.single i 1) =
      if i = lastIdx hn then -EuclideanSpace.single i 1 else EuclideanSpace.single i 1 := by
  ext j; by_cases hi : i = lastIdx hn <;> simp [hi, hsReflLast_apply, PiLp.single_apply] <;>
    split_ifs <;> simp_all

end ShearAndReflection

/-! ### Section 2: Slab Hölder constructors, degree-2 Seeley extension, and odd reflection -/

section SlabAndSeeleyExtension

/-- Parabolic Hölder continuity witness on `slab a b`. -/
lemma mkSlabHolderWith {E : Type} [NormedAddCommGroup E] {α : ℝ≥0} {a b : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {H : ℝ} (hH : 0 ≤ H)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    HolderWith H.toNNReal α
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) a b ↦ g p.1.space p.1.time) := by
  intro p q
  rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal H hH,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α), ← ENNReal.ofReal_mul hH]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_slab_eq_parabolicDist]
  exact hhold p.1.space p.1.time (mem_slab.mp p.2) q.1.space q.1.time (mem_slab.mp q.2)

/-- Bounded continuous function on `slab a b` constructed from sup and parabolic Hölder bounds. -/
@[expose] def mkSlabBCFOn {E : Type} [NormedAddCommGroup E] {α : ℝ≥0} {a b : ℝ} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    slab (E := EuclideanSpace ℝ (Fin n)) a b →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ g p.1.space p.1.time) ((mkSlabHolderWith hH hhold).continuous hα) M
    (fun p ↦ hbd p.1.space p.1.time (mem_slab.mp p.2))

/-- Constructs a `HolderSpace` element on `slab a b` from sup and Hölder bounds. -/
@[expose] def mkSlabHolderOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0} {a b : ℝ}
    (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) E :=
  HolderSpace.ofBoundedContinuousFunction (mkSlabBCFOn hα hH hbd hhold)
    (by simpa only [mkSlabBCFOn, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
      (mkSlabHolderWith hH hhold).memHolder)

/-- Pointwise evaluation of `mkSlabHolderOn`. -/
@[simp] lemma mkSlabHolderOn_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    {a b : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    mkSlabHolderOn hα hH hbd hhold p = g p.1.space p.1.time := by
  rw [mkSlabHolderOn, HolderSpace.ofBoundedContinuousFunction_apply]; rfl

/-- Norm bound for `mkSlabHolderOn`. -/
lemma norm_mkSlabHolderOn_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    {a b : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hM : 0 ≤ M)
    (hH : 0 ≤ H) (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    ‖mkSlabHolderOn hα hH hbd hhold‖ ≤ M + H := by
  rw [HolderSpace.norm_def, mkSlabHolderOn,
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  have hsup : ‖mkSlabBCFOn hα hH hbd hhold‖ ≤ M :=
    (BoundedContinuousFunction.norm_le hM).2 fun p ↦ hbd p.1.space p.1.time (mem_slab.mp p.2)
  have hsemi : (nnHolderNorm α (mkSlabBCFOn hα hH hbd hhold : _ → _) : ℝ) ≤ H :=
    (NNReal.coe_le_coe.mpr (mkSlabHolderWith hH hhold).nnholderNorm_le).trans
      (by rw [Real.coe_toNNReal H hH])
  linarith

/-- Crossing-hyperplane `α`-Hölder bound for any function defined piecewise across `{y_{n-1} = 0}`
whose two branches agree along `{y_{n-1} = 0}` with controlled branch Hölder seminorms. -/
private lemma piecewise_halfSpace_holder {G : Type} [NormedAddCommGroup G]
    (hn : 0 < n) {α : ℝ≥0} {a b : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ → G} {H₁ H₂ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hf₁ : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ t₁ ∈ Icc a b,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ t₂ ∈ Icc a b,
        ‖f₁ y₁ t₁ - f₁ y₂ t₂‖ ≤ H₁ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    (hf₂ : ∀ y₁, y₁ (lastIdx hn) ≤ 0 → ∀ t₁ ∈ Icc a b,
      ∀ y₂, y₂ (lastIdx hn) ≤ 0 → ∀ t₂ ∈ Icc a b,
        ‖f₂ y₁ t₁ - f₂ y₂ t₂‖ ≤ H₂ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    (hmatch : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc a b, f₁ y t = f₂ y t) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ → G := fun y t ↦
      if 0 ≤ y (lastIdx hn) then f₁ y t else f₂ y t
    ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖F y₁ t₁ - F y₂ t₂‖ ≤
        max (H₁ + H₂) (max H₁ H₂) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
  intro F y₁ t₁ ht₁ y₂ t₂ ht₂
  let C : ℝ := max (H₁ + H₂) (max H₁ H₂)
  have hC1 : H₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : H₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC12 : H₁ + H₂ ≤ C := le_max_left _ _
  have hcross : ∀ x₁, 0 ≤ x₁ (lastIdx hn) → ∀ s₁ ∈ Icc a b,
      ∀ x₂, x₂ (lastIdx hn) < 0 → ∀ s₂ ∈ Icc a b,
      ‖f₁ x₁ s₁ - f₂ x₂ s₂‖ ≤ C * parabolicDist (x₁, s₁) (x₂, s₂) ^ (α : ℝ) := by
    intro x₁ hx₁ s₁ hs₁ x₂ hx₂ s₂ hs₂
    have hden : 0 < x₁ (lastIdx hn) - x₂ (lastIdx hn) := by linarith
    let θ : ℝ := x₁ (lastIdx hn) / (x₁ (lastIdx hn) - x₂ (lastIdx hn))
    have hθ0 : 0 ≤ θ := div_nonneg hx₁ hden.le
    have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
    let xm : EuclideanSpace ℝ (Fin n) := (1 - θ) • x₁ + θ • x₂
    have hxm0 : xm (lastIdx hn) = 0 := by
      simp only [xm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, θ]; field_simp [hden.ne']; ring
    have hd1 : parabolicDist (x₁, s₁) (xm, s₁) ≤ parabolicDist (x₁, s₁) (x₂, s₂) := by
      rw [parabolicDist_def, parabolicDist_def, sub_self, abs_zero, Real.sqrt_zero, add_zero,
        show x₁ - xm = θ • (x₁ - x₂) by ext i; simp [xm]; ring, norm_smul, Real.norm_of_nonneg hθ0]
      linarith [mul_le_of_le_one_left (norm_nonneg (x₁ - x₂)) hθ1, Real.sqrt_nonneg |s₁ - s₂|]
    have hd2 : parabolicDist (xm, s₁) (x₂, s₂) ≤ parabolicDist (x₁, s₁) (x₂, s₂) := by
      rw [parabolicDist_def, parabolicDist_def,
        show xm - x₂ = (1 - θ) • (x₁ - x₂) by ext i; simp [xm]; ring,
        norm_smul, Real.norm_of_nonneg (by linarith)]
      linarith [mul_le_of_le_one_left (norm_nonneg (x₁ - x₂)) (by linarith : 1 - θ ≤ 1)]
    have h1 := (hf₁ x₁ hx₁ s₁ hs₁ xm hxm0.ge s₁ hs₁).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd1 (NNReal.coe_nonneg α)) hH₁)
    have h2 := (hf₂ xm hxm0.le s₁ hs₁ x₂ hx₂.le s₂ hs₂).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd2 (NNReal.coe_nonneg α)) hH₂)
    rw [← hmatch xm hxm0 s₁ hs₁] at h2
    calc ‖f₁ x₁ s₁ - f₂ x₂ s₂‖ ≤ ‖f₁ x₁ s₁ - f₁ xm s₁‖ + ‖f₁ xm s₁ - f₂ x₂ s₂‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (H₁ + H₂) * parabolicDist (x₁, s₁) (x₂, s₂) ^ (α : ℝ) := by linarith
      _ ≤ C * parabolicDist (x₁, s₁) (x₂, s₂) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hC12 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  have hd_nn : 0 ≤ parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
    Real.rpow_nonneg (parabolicDist_nonneg _ _) _
  dsimp only [F]; by_cases h1 : 0 ≤ y₁ (lastIdx hn) <;> by_cases h2 : 0 ≤ y₂ (lastIdx hn)
  · simp only [h1, h2, ↓reduceIte]
    exact (hf₁ y₁ h1 t₁ ht₁ y₂ h2 t₂ ht₂).trans (mul_le_mul_of_nonneg_right hC1 hd_nn)
  · simp only [h1, ↓reduceIte, h2]; exact hcross y₁ h1 t₁ ht₁ y₂ (lt_of_not_ge h2) t₂ ht₂
  · simp only [h1, ↓reduceIte, h2]; rw [norm_sub_rev, parabolicDist_comm]
    exact hcross y₂ h2 t₂ ht₂ y₁ (lt_of_not_ge h1) t₁ ht₁
  · simp only [h1, ↓reduceIte, h2]
    exact (hf₂ y₁ (le_of_not_ge h1) t₁ ht₁ y₂ (le_of_not_ge h2) t₂ ht₂).trans
      (mul_le_mul_of_nonneg_right hC2 hd_nn)

/-- Degree-2 Seeley reflection extension across `{y_{n-1} = 0}` for a general Banach-valued field
with scaling operators `L : Fin 3 → (G →L[ℝ] G)`. -/
private def seeley2Ext {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hn : 0 < n) (L : Fin 3 → (G →L[ℝ] G)) (F : EuclideanSpace ℝ (Fin n) → ℝ → G)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : G :=
  if 0 ≤ y (lastIdx hn) then F y t
  else ∑ j : Fin 3, seeleyCoeffs 2 j • L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y) t)

private lemma seeleySpaceCLM_scale_nonneg (hn : 0 < n) (j : Fin 3)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y (lastIdx hn) ≤ 0) :
    0 ≤ seeleySpaceCLM (lastIdx hn) (seeleyScale j) y (lastIdx hn) := by
  simp only [seeleySpaceCLM_apply, ↓reduceIte]
  exact mul_nonneg_of_nonpos_of_nonpos (seeleyScale_neg j).le hy

private lemma seeleySpaceCLM_scale_norm_le (hn : 0 < n) (j : Fin 3)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖seeleySpaceCLM (lastIdx hn) (seeleyScale j) y‖ ≤ 3 * ‖y‖ := by
  refine (norm_seeleySpaceCLM_le (lastIdx hn) (seeleyScale j) y).trans
    (mul_le_mul_of_nonneg_right (max_le (by norm_num) ?_) (norm_nonneg y))
  exact (abs_seeleyScale_le j).trans (by norm_num)

private lemma seeley2Ext_bounds {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hn : 0 < n) {α : ℝ≥0} {L : Fin 3 → (G →L[ℝ] G)} {K_L : ℝ} (hKL : 0 ≤ K_L)
    (hL_norm : ∀ j : Fin 3, ‖L j‖ ≤ K_L)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → G} {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hbd : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0, ‖F y t‖ ≤ M)
    (hhold : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        ‖F y₁ t₁ - F y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    (hcompat : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (-1 : ℝ) 0,
      ∑ j : Fin 3, seeleyCoeffs 2 j • L j (F y t) = F y t) :
    let S_c : ℝ := ∑ j : Fin 3, |seeleyCoeffs 2 j|
    (∀ y, ∀ t ∈ Icc (-1 : ℝ) 0, ‖seeley2Ext hn L F y t‖ ≤ (1 + S_c * K_L) * M) ∧
    (∀ y₁, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
      ‖seeley2Ext hn L F y₁ t₁ - seeley2Ext hn L F y₂ t₂‖ ≤
        (1 + S_c * K_L * (3 : ℝ) ^ (α : ℝ)) * H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) := by
  intro S_c
  have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3α_pos : (0 : ℝ) < (3 : ℝ) ^ (α : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ → G := fun y t ↦
    ∑ j : Fin 3, seeleyCoeffs 2 j • L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y) t)
  have hf₂_hold : ∀ y₁, y₁ (lastIdx hn) ≤ 0 → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, y₂ (lastIdx hn) ≤ 0 → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        ‖f₂ y₁ t₁ - f₂ y₂ t₂‖ ≤
          (S_c * K_L * (3 : ℝ) ^ (α : ℝ) * H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂
    dsimp only [f₂]; rw [← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin 3, (seeleyCoeffs 2 j •
            L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₁) t₁) -
            seeleyCoeffs 2 j •
            L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₂) t₂))‖
        ≤ ∑ j : Fin 3, ‖seeleyCoeffs 2 j •
            L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₁) t₁ -
              F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₂) t₂)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [← smul_sub, ← map_sub])
      _ ≤ ∑ j : Fin 3, |seeleyCoeffs 2 j| *
            (K_L * (H * ((3 : ℝ) * parabolicDist (y₁, t₁) (y₂, t₂)) ^ (α : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hdist : parabolicDist (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₁, t₁)
                  (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₂, t₂) ≤
                  3 * parabolicDist (y₁, t₁) (y₂, t₂) := by
                rw [parabolicDist_def, parabolicDist_def, ← map_sub]
                linarith [seeleySpaceCLM_scale_norm_le hn j (y₁ - y₂),
                  le_mul_of_one_le_left (Real.sqrt_nonneg |t₁ - t₂|) (by norm_num : (1 : ℝ) ≤ 3)]
              exact ((L j).le_of_opNorm_le (hL_norm j) _).trans (mul_le_mul_of_nonneg_left
                ((hhold _ (seeleySpaceCLM_scale_nonneg hn j hy₁) t₁ ht₁ _
                  (seeleySpaceCLM_scale_nonneg hn j hy₂) t₂ ht₂).trans
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (parabolicDist_nonneg _ _)
                    hdist (NNReal.coe_nonneg α)) hH)) hKL)
      _ = (S_c * K_L * (3 : ℝ) ^ (α : ℝ) * H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
            rw [← Finset.sum_mul, Real.mul_rpow (by norm_num) (parabolicDist_nonneg _ _)]; ring
  have hmatch : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (-1 : ℝ) 0, F y t = f₂ y t := fun y hy t ht ↦ by
    have hfix : ∀ s : ℝ, seeleySpaceCLM (lastIdx hn) s y = y := fun s ↦ by
      ext k; simp only [seeleySpaceCLM_apply]; split_ifs with hk
      · subst hk; simp [hy]
      · rfl
    dsimp only [f₂]; simp_rw [hfix]; exact (hcompat y hy t ht).symm
  have hpw := piecewise_halfSpace_holder hn (α := α) hH (by positivity) hhold hf₂_hold hmatch
  refine ⟨fun y t ht ↦ ?_, fun y₁ t₁ ht₁ y₂ t₂ ht₂ ↦ ?_⟩
  · dsimp only [seeley2Ext]; split_ifs with hy
    · exact (hbd y hy t ht).trans (le_mul_of_one_le_left hM (by nlinarith))
    · calc ‖f₂ y t‖ ≤ ∑ j : Fin 3, ‖seeleyCoeffs 2 j •
              L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y) t)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, |seeleyCoeffs 2 _j| * (K_L * M) := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (((L j).le_of_opNorm_le (hL_norm j) _).trans
                (mul_le_mul_of_nonneg_left
                  (hbd _ (seeleySpaceCLM_scale_nonneg hn j (le_of_not_ge hy)) t ht) hKL))
                (abs_nonneg _)
        _ ≤ (1 + S_c * K_L) * M := by rw [← Finset.sum_mul]; nlinarith
  · refine (hpw y₁ t₁ ht₁ y₂ t₂ ht₂).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have hnn : 0 ≤ S_c * K_L * (3 : ℝ) ^ (α : ℝ) := by positivity
    exact max_le (by ring_nf; rfl) (max_le (by nlinarith) (by nlinarith))

private lemma seeleySpaceCLM_single (hn : 0 < n) (s : ℝ) (p : Fin n) :
    seeleySpaceCLM (lastIdx hn) s (EuclideanSpace.single p 1) =
      (if p = lastIdx hn then s else 1) • EuclideanSpace.single p 1 := by
  ext k; simp only [seeleySpaceCLM_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hp : p = lastIdx hn <;> by_cases hk : k = lastIdx hn <;> simp_all [Ne.symm]

private lemma seeley2_bilinear_compat (hn : 0 < n)
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    (∑ j : Fin 3, seeleyCoeffs 2 j •
      ((ContinuousLinearMap.postcomp (EuclideanSpace ℝ (Fin n))
          ((seeleySpaceCLM (lastIdx hn) (seeleyScale j)).precomp ℝ)).comp
        ((seeleySpaceCLM (lastIdx hn) (seeleyScale j)).precomp
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) M) = M := by
  have hbasis : ∀ p q : Fin n, ∑ j : Fin 3, seeleyCoeffs 2 j *
      M (seeleySpaceCLM (lastIdx hn) (seeleyScale j) (EuclideanSpace.single p 1))
        (seeleySpaceCLM (lastIdx hn) (seeleyScale j) (EuclideanSpace.single q 1)) =
      M (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := fun p q ↦ by
    have hpow : ∀ m ≤ 2, ∑ j : Fin 3, seeleyCoeffs 2 j * seeleyScale j ^ m = 1 :=
      fun _ hm ↦ seeleyCoeffs_sum_pow 2 hm
    simp_rw [seeleySpaceCLM_single, map_smul, _root_.smul_apply, smul_eq_mul]
    by_cases hp : p = lastIdx hn <;> by_cases hq : q = lastIdx hn <;>
      simp only [hp, hq, ↓reduceIte]
    · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (by rw [← Finset.sum_mul, hpow 2 le_rfl, one_mul]); ring
    · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (by rw [← Finset.sum_mul, hpow 1 (by omega), one_mul]); ring
    · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (by rw [← Finset.sum_mul, hpow 1 (by omega), one_mul]); ring
    · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (by rw [← Finset.sum_mul, hpow 0 (by omega), one_mul]); ring
  ext v₁ v₂
  have hv₁ : v₁ = ∑ p : Fin n, v₁ p • EuclideanSpace.single p 1 := by ext k; simp [Pi.single_apply]
  have hv₂ : v₂ = ∑ q : Fin n, v₂ q • EuclideanSpace.single q 1 := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [hv₁, hv₂]
  conv_rhs => rw [hv₁, hv₂]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
    ContinuousLinearMap.precomp_apply, map_sum, map_smul, smul_eq_mul]
  simp_rw [hbasis]

/-- Uniform norm inflation factor for the degree-2 Seeley slab extension. -/
@[expose] def seeley2Factor (α : ℝ≥0) : ℝ :=
  let S_c : ℝ := ∑ j : Fin 3, |seeleyCoeffs 2 j|
  6 + 24 * S_c * (3 : ℝ) ^ (α : ℝ) + 14 * S_c

/-- Positivity of `seeley2Factor`. -/
lemma seeley2Factor_pos (α : ℝ≥0) : 0 < seeley2Factor α := by
  dsimp only [seeley2Factor]
  have hSc : 0 ≤ ∑ j : Fin 3, |seeleyCoeffs 2 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

/-- Extends the half-space boundary correction `(W, DW, D2W, dtW)` on `H_cl × [-1, 0]` across
`{y_{n-1} = 0}` to a global `ParabolicC2HolderSpace` element on `ℝⁿ × [-1, 0]` via the degree-2
Seeley reflection. -/
lemma seeley2_correction_to_slab (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α)
    {W dtW : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {DW : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {D2W : EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {B : ℝ} (hB : 0 ≤ B)
    (hW_init : ∀ y, 0 ≤ y (lastIdx hn) → W y (-1) = 0)
    (hW_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (-1 : ℝ) 0,
      W y t = 0 ∧ DW y t = 0 ∧ dtW y t = 0)
    (hDW_fd : ∀ y, 0 < y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      HasFDerivAt (fun x ↦ W x t) (DW y t) y)
    (hD2W_fd : ∀ y, 0 < y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      HasFDerivAt (fun x ↦ DW x t) (D2W y t) y)
    (hdtW_fd : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      HasDerivAt (W y) (dtW y t) t)
    (hW_sup : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      |W y t| ≤ B ∧ ‖DW y t‖ ≤ B ∧ ‖D2W y t‖ ≤ B ∧ |dtW y t| ≤ B)
    (hW_h : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
        |W y₁ t₁ - W y₂ t₂| ≤ B * dα ∧ ‖DW y₁ t₁ - DW y₂ t₂‖ ≤ B * dα ∧
        ‖D2W y₁ t₁ - D2W y₂ t₂‖ ≤ B * dα ∧ |dtW y₁ t₁ - dtW y₂ t₂| ≤ B * dα) :
    ∃ W_neg : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0),
      (∀ y, W_neg (slabMk y ⟨-1, left_mem_Icc.mpr (by norm_num)⟩) = 0) ∧
      (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (-1 : ℝ) 0,
        W_neg (slabMk y t) = W y t.1 ∧
        spatialSecondFDerivL W_neg (slabMk y t) = D2W y t.1 ∧
        timeDerivL W_neg (slabMk y t) = dtW y t.1) ∧
      ‖W_neg‖ ≤ seeley2Factor α * B := by
  let S_c : ℝ := ∑ j : Fin 3, |seeleyCoeffs 2 j|
  let T : Fin 3 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ seeleySpaceCLM (lastIdx hn) (seeleyScale j)
  let L0 : Fin 3 → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let L1 : Fin 3 → ((EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
    fun j ↦ (T j).precomp ℝ
  let L2 : Fin 3 → ((EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
    fun j ↦ (ContinuousLinearMap.postcomp (EuclideanSpace ℝ (Fin n)) (L1 j)).comp
      ((T j).precomp (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  have hT_norm : ∀ j : Fin 3, ‖T j‖ ≤ 3 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (seeleySpaceCLM_scale_norm_le hn j)
  have hL0_norm : ∀ j : Fin 3, ‖L0 j‖ ≤ 1 := fun _ ↦ ContinuousLinearMap.norm_id_le
  have hL1_norm : ∀ j : Fin 3, ‖L1 j‖ ≤ 3 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦
      (ContinuousLinearMap.opNorm_comp_le f (T j)).trans
        ((mul_le_mul_of_nonneg_left (hT_norm j) (norm_nonneg f)).trans_eq (mul_comm _ _))
  have hL2_norm : ∀ j : Fin 3, ‖L2 j‖ ≤ 9 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun M ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
          simp only [L2, L1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
            ContinuousLinearMap.precomp_apply]
          calc ‖M (T j v) (T j w)‖ ≤ ‖M‖ * ‖T j v‖ * ‖T j w‖ := M.le_opNorm₂ _ _
            _ ≤ ‖M‖ * (3 * ‖v‖) * (3 * ‖w‖) := by
                  gcongr <;> exact seeleySpaceCLM_scale_norm_le hn j _
            _ = 9 * ‖M‖ * ‖v‖ * ‖w‖ := by ring
  obtain ⟨hWe_bd, hWe_h⟩ := seeley2Ext_bounds hn (α := α) zero_le_one hL0_norm hB hB
    (fun y hy t ht ↦ by simpa [Real.norm_eq_abs] using (hW_sup y hy t ht).1)
    (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ by
      simpa [Real.norm_eq_abs] using (hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).1)
    (fun y hy t ht ↦ by simp [L0, (hW_bdy y hy t ht).1])
  obtain ⟨hDWe_bd, hDWe_h⟩ := seeley2Ext_bounds hn (α := α) (by norm_num : (0 : ℝ) ≤ 3) hL1_norm
    hB hB (fun y hy t ht ↦ (hW_sup y hy t ht).2.1)
    (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ (hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).2.1)
    (fun y hy t ht ↦ by simp [(hW_bdy y hy t ht).2.1])
  obtain ⟨hD2We_bd, hD2We_h⟩ := seeley2Ext_bounds hn (α := α) (by norm_num : (0 : ℝ) ≤ 9) hL2_norm
    hB hB (fun y hy t ht ↦ (hW_sup y hy t ht).2.2.1)
    (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ (hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).2.2.1)
    (fun y _ t _ ↦ seeley2_bilinear_compat hn (D2W y t))
  obtain ⟨hdtWe_bd, hdtWe_h⟩ := seeley2Ext_bounds hn (α := α) zero_le_one hL0_norm hB hB
    (fun y hy t ht ↦ by simpa [Real.norm_eq_abs] using (hW_sup y hy t ht).2.2.2)
    (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ by
      simpa [Real.norm_eq_abs] using (hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).2.2.2)
    (fun y hy t ht ↦ by simp [L0, (hW_bdy y hy t ht).2.2])
  have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let u_bcf := mkSlabBCFOn hα (by positivity) hWe_bd hWe_h
  let ux_bcf := mkSlabBCFOn hα (by positivity) hDWe_bd hDWe_h
  let uxx_hs := mkSlabHolderOn hα (by positivity) hD2We_bd hD2We_h
  let ut_hs := mkSlabHolderOn hα (by positivity) hdtWe_bd hdtWe_h
  have hu_apply : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      u_bcf p = seeley2Ext hn L0 W p.1.space p.1.time := fun _ ↦ rfl
  have hux_apply : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      ux_bcf p = seeley2Ext hn L1 DW p.1.space p.1.time := fun _ ↦ rfl
  have hcont_slice : ∀ {E : Type} [NormedAddCommGroup E]
      (f : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 →ᵇ E) (t : Icc (-1 : ℝ) 0),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ f (slabMk x t)) :=
    fun f t ↦ f.continuous.comp (by fun_prop)
  have hHop : IsOpen {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastIdx hn)} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx hn)).continuous
  have hHneg : IsOpen {x : EuclideanSpace ℝ (Fin n) | x (lastIdx hn) < 0} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx hn)).continuous continuous_const
  have hil_eq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
    Fin.ext (lastIdx_val hn).symm
  have hx_fd : ∀ (t : Icc (-1 : ℝ) 0) (x : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun y ↦ u_bcf (slabMk y t)) (ux_bcf (slabMk x t)) x := fun t x ↦ by
    refine hasFDerivAt_of_ne_last_continuous hn (hcont_slice u_bcf t)
      ((hcont_slice ux_bcf t).continuousAt) fun y hy ↦ ?_
    rw [hil_eq] at hy
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have hev : (fun q ↦ u_bcf (slabMk q t)) =ᶠ[𝓝 y]
          fun q ↦ ∑ j : Fin 3, seeleyCoeffs 2 j • W (T j q) t.1 :=
        Filter.eventually_of_mem (hHneg.mem_nhds hneg) fun q (hq : q (lastIdx hn) < 0) ↦ by
          dsimp only; rw [hu_apply, space_slabMk, time_slabMk]
          simp only [seeley2Ext, not_le.mpr hq, ↓reduceIte, L0, ContinuousLinearMap.id_apply]; rfl
      have hfd1 : HasFDerivAt (fun q ↦ ∑ j : Fin 3, seeleyCoeffs 2 j • W (T j q) t.1)
          (∑ j : Fin 3, seeleyCoeffs 2 j • ((DW (T j y) t.1).comp (T j))) y :=
        HasFDerivAt.fun_sum fun j _ ↦ by
          have hposT : 0 < T j y (lastIdx hn) := by
            simp only [T, seeleySpaceCLM_apply, ↓reduceIte]
            exact mul_pos_of_neg_of_neg (seeleyScale_neg j) hneg
          exact ((hDW_fd (T j y) hposT t.1 t.2).comp y (T j).hasFDerivAt).const_smul
            (seeleyCoeffs 2 j)
      have hval : ux_bcf (slabMk y t) =
          ∑ j : Fin 3, seeleyCoeffs 2 j • ((DW (T j y) t.1).comp (T j)) := by
        rw [hux_apply, space_slabMk, time_slabMk]
        simp only [seeley2Ext, not_le.mpr hneg, ↓reduceIte]; rfl
      rw [hval]; exact hfd1.congr_of_eventuallyEq hev
    · have hev : (fun q ↦ u_bcf (slabMk q t)) =ᶠ[𝓝 y] fun q ↦ W q t.1 :=
        Filter.eventually_of_mem (hHop.mem_nhds hpos) fun q (hq : 0 < q (lastIdx hn)) ↦ by
          dsimp only; rw [hu_apply, space_slabMk, time_slabMk]
          simp only [seeley2Ext, le_of_lt hq, ↓reduceIte]
      have hval : ux_bcf (slabMk y t) = DW y t.1 := by
        rw [hux_apply, space_slabMk, time_slabMk]; simp only [seeley2Ext, hpos.le, ↓reduceIte]
      rw [hval]; exact (hDW_fd y hpos t.1 t.2).congr_of_eventuallyEq hev
  have hxx_fd : ∀ (t : Icc (-1 : ℝ) 0) (x : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun y ↦ ux_bcf (slabMk y t)) (uxx_hs (slabMk x t)) x := fun t x ↦ by
    rw [← HolderSpace.coe_toBoundedContinuousFunction uxx_hs]
    refine hasFDerivAt_of_ne_last_continuous hn (hcont_slice ux_bcf t)
      ((hcont_slice uxx_hs.toBoundedContinuousFunction t).continuousAt) fun y hy ↦ ?_
    rw [hil_eq] at hy; rw [HolderSpace.coe_toBoundedContinuousFunction]
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have hev : (fun q ↦ ux_bcf (slabMk q t)) =ᶠ[𝓝 y]
          fun q ↦ ∑ j : Fin 3, seeleyCoeffs 2 j • L1 j (DW (T j q) t.1) :=
        Filter.eventually_of_mem (hHneg.mem_nhds hneg) fun q (hq : q (lastIdx hn) < 0) ↦ by
          dsimp only; rw [hux_apply, space_slabMk, time_slabMk]
          simp only [seeley2Ext, not_le.mpr hq, ↓reduceIte]; rfl
      have hfd1 : HasFDerivAt (fun q ↦ ∑ j : Fin 3, seeleyCoeffs 2 j • L1 j (DW (T j q) t.1))
          (∑ j : Fin 3, seeleyCoeffs 2 j • L2 j (D2W (T j y) t.1)) y :=
        HasFDerivAt.fun_sum fun j _ ↦ by
          have hposT : 0 < T j y (lastIdx hn) := by
            simp only [T, seeleySpaceCLM_apply, ↓reduceIte]
            exact mul_pos_of_neg_of_neg (seeleyScale_neg j) hneg
          have hterm := ((L1 j).hasFDerivAt.comp y
            ((hD2W_fd (T j y) hposT t.1 t.2).comp y (T j).hasFDerivAt)).const_smul
            (seeleyCoeffs 2 j)
          rwa [show (L1 j).comp ((D2W (T j y) t.1).comp (T j)) = L2 j (D2W (T j y) t.1) by
            ext v w; rfl] at hterm
      have hval : uxx_hs (slabMk y t) =
          ∑ j : Fin 3, seeleyCoeffs 2 j • L2 j (D2W (T j y) t.1) := by
        rw [mkSlabHolderOn_apply, space_slabMk, time_slabMk]
        simp only [seeley2Ext, not_le.mpr hneg, ↓reduceIte]; rfl
      rw [hval]; exact hfd1.congr_of_eventuallyEq hev
    · have hev : (fun q ↦ ux_bcf (slabMk q t)) =ᶠ[𝓝 y] fun q ↦ DW q t.1 :=
        Filter.eventually_of_mem (hHop.mem_nhds hpos) fun q (hq : 0 < q (lastIdx hn)) ↦ by
          dsimp only; rw [hux_apply, space_slabMk, time_slabMk]
          simp only [seeley2Ext, le_of_lt hq, ↓reduceIte]
      have hval : uxx_hs (slabMk y t) = D2W y t.1 := by
        rw [mkSlabHolderOn_apply, space_slabMk, time_slabMk]
        simp only [seeley2Ext, hpos.le, ↓reduceIte]
      rw [hval]; exact (hD2W_fd y hpos t.1 t.2).congr_of_eventuallyEq hev
  have ht_fd : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : Icc (-1 : ℝ) 0),
      HasDerivWithinAt (timeExtension (by norm_num : (-1 : ℝ) ≤ 0) u_bcf x)
        (ut_hs (slabMk x t)) (Icc (-1) 0) t := fun x t ↦ by
    have hcongr : EqOn (timeExtension (by norm_num : (-1 : ℝ) ≤ 0) u_bcf x)
        (fun s ↦ seeley2Ext hn L0 W x s) (Icc (-1) 0) := fun s hs ↦ by
      rw [show s = (⟨s, hs⟩ : Icc (-1 : ℝ) 0).1 from rfl,
        timeExtension_of_mem (by norm_num) u_bcf x ⟨s, hs⟩, hu_apply, space_slabMk, time_slabMk]
    have hraw : HasDerivWithinAt (fun s ↦ seeley2Ext hn L0 W x s)
        (seeley2Ext hn L0 dtW x t.1) (Icc (-1) 0) t.1 := by
      by_cases hx : 0 ≤ x (lastIdx hn)
      · simpa only [seeley2Ext, hx, ↓reduceIte] using (hdtW_fd x hx t.1 t.2).hasDerivWithinAt
      · simp only [seeley2Ext, hx, ↓reduceIte, L0, ContinuousLinearMap.id_apply]
        exact HasDerivWithinAt.fun_sum fun j _ ↦ ((hdtW_fd (T j x)
          (seeleySpaceCLM_scale_nonneg hn j (le_of_not_ge hx)) t.1 t.2).hasDerivWithinAt).const_smul
          (seeleyCoeffs 2 j)
    rw [mkSlabHolderOn_apply, space_slabMk, time_slabMk]; exact hraw.congr hcongr (hcongr t.2)
  let W_neg : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0) :=
    ParabolicC2HolderSpace.mk u_bcf ux_bcf uxx_hs ut_hs hx_fd hxx_fd ht_fd
  have hWneg_apply : ∀ p, W_neg p = seeley2Ext hn L0 W p.1.space p.1.time := fun p ↦ by
    dsimp only [W_neg]; rw [← valueL_apply, valueL_mk, hu_apply]
  refine ⟨W_neg, fun y ↦ ?_, fun y hy t ↦ ?_, ?_⟩
  · rw [hWneg_apply, space_slabMk, time_slabMk]
    by_cases hy : 0 ≤ y (lastIdx hn)
    · simp [seeley2Ext, hy, hW_init y hy]
    · simp only [seeley2Ext, hy, ↓reduceIte, L0, ContinuousLinearMap.id_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hW_init _ (seeleySpaceCLM_scale_nonneg hn j (le_of_not_ge hy))]; simp
  · refine ⟨by rw [hWneg_apply, space_slabMk, time_slabMk]; simp [seeley2Ext, hy], ?_, ?_⟩
    · dsimp only [W_neg]
      rw [spatialSecondFDerivL_mk, mkSlabHolderOn_apply, space_slabMk, time_slabMk]
      simp [seeley2Ext, hy]
    · dsimp only [W_neg]; rw [timeDerivL_mk, mkSlabHolderOn_apply, space_slabMk, time_slabMk]
      simp [seeley2Ext, hy]
  · rw [ParabolicC2HolderSpace.norm_eq]
    dsimp only [W_neg]; rw [valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk, timeDerivL_mk]
    have h0 : ‖u_bcf‖ ≤ (1 + S_c * 1) * B :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ hWe_bd _ _ (mem_slab.mp p.2)
    have h1 : ‖ux_bcf‖ ≤ (1 + S_c * 3) * B :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ hDWe_bd _ _ (mem_slab.mp p.2)
    have h2 : ‖uxx_hs‖ ≤ (1 + S_c * 9) * B + (1 + S_c * 9 * (3 : ℝ) ^ (α : ℝ)) * B :=
      norm_mkSlabHolderOn_le hα (by positivity) (by positivity) hD2We_bd hD2We_h
    have h3 : ‖ut_hs‖ ≤ (1 + S_c * 1) * B + (1 + S_c * 1 * (3 : ℝ) ^ (α : ℝ)) * B :=
      norm_mkSlabHolderOn_le hα (by positivity) (by positivity) hdtWe_bd hdtWe_h
    have h3α_nn : (0 : ℝ) ≤ (3 : ℝ) ^ (α : ℝ) := Real.rpow_nonneg (by norm_num) _
    dsimp only [seeley2Factor]
    have h10 : 10 * (S_c * (3 : ℝ) ^ (α : ℝ) * B) ≤ 24 * (S_c * (3 : ℝ) ^ (α : ℝ) * B) := by
      gcongr; norm_num
    linarith

/-- Odd reflection of a scalar `HolderSpace` function on `ℝⁿ × [0, 1]` vanishing on
`{y_{n-1} = 0} × [0, 1]` across `{y_{n-1} = 0}`, with norm at most `3 * ‖h‖`. -/
lemma exists_oddReflect_holderSpace_unit (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α)
    (h : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ)
    (hbdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) 1, h (slabMk y t) = 0) :
    ∃ h_odd : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ,
      (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) 1, h_odd (slabMk y t) = h (slabMk y t)) ∧
      (∀ y, ∀ t : Icc (0 : ℝ) 1, h_odd (slabMk (hsReflLast hn y) t) = -h_odd (slabMk y t)) ∧
      ‖h_odd‖ ≤ 3 * ‖h‖ := by
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ h (slabMk y (projIcc 0 1 zero_le_one t))
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    -h (slabMk (hsReflLast hn y) (projIcc 0 1 zero_le_one t))
  have hh_hold : ∀ y₁, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ y₂, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ‖f₁ y₁ t₁ - f₁ y₂ t₂‖ ≤ ‖h‖ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ t₁ ht₁ y₂ t₂ ht₂
    have h1 := holderSpace_norm_sub_le h
      (slabMk y₁ (projIcc 0 1 zero_le_one t₁)) (slabMk y₂ (projIcc 0 1 zero_le_one t₂))
    rw [dist_slab_eq_parabolicDist, space_slabMk, space_slabMk, time_slabMk, time_slabMk] at h1
    simpa [f₁, projIcc_of_mem zero_le_one ht₁, projIcc_of_mem zero_le_one ht₂] using h1
  have hf₂_hold : ∀ y₁, y₁ (lastIdx hn) ≤ 0 → ∀ t₁ ∈ Icc (0 : ℝ) 1,
      ∀ y₂, y₂ (lastIdx hn) ≤ 0 → ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖f₂ y₁ t₁ - f₂ y₂ t₂‖ ≤ ‖h‖ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ _ t₁ ht₁ y₂ _ t₂ ht₂
    rw [show f₂ y₁ t₁ - f₂ y₂ t₂ = -(f₁ (hsReflLast hn y₁) t₁ - f₁ (hsReflLast hn y₂) t₂) by
      simp [f₂, f₁]; ring, norm_neg]
    have hR : parabolicDist (hsReflLast hn y₁, t₁) (hsReflLast hn y₂, t₂) =
        parabolicDist (y₁, t₁) (y₂, t₂) := by
      rw [parabolicDist_def, parabolicDist_def, ← map_sub, (hsReflLast hn).norm_map]
    simpa [hR] using hh_hold (hsReflLast hn y₁) t₁ ht₁ (hsReflLast hn y₂) t₂ ht₂
  have hmatch : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (0 : ℝ) 1, f₁ y t = f₂ y t := fun y hy t _ ↦ by
    dsimp only [f₁, f₂]; rw [hsReflLast_of_last_zero hn hy, hbdy y hy _, neg_zero]
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y t ↦ if 0 ≤ y (lastIdx hn) then f₁ y t else f₂ y t
  have hg_bd : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, ‖g y t‖ ≤ ‖h‖ := fun y t _ ↦ by
    dsimp only [g, f₁, f₂]; split_ifs
    · exact h.norm_apply_le _
    · rw [norm_neg]; exact h.norm_apply_le _
  have hg_hold : ∀ y₁, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ y₂, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ 2 * ‖h‖ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
    fun y₁ t₁ ht₁ y₂ t₂ ht₂ ↦
      (piecewise_halfSpace_holder hn (α := α) (norm_nonneg h) (norm_nonneg h)
        (fun x₁ _ s₁ hs₁ x₂ _ s₂ hs₂ ↦ hh_hold x₁ s₁ hs₁ x₂ s₂ hs₂) hf₂_hold hmatch
        y₁ t₁ ht₁ y₂ t₂ ht₂).trans (mul_le_mul_of_nonneg_right
          (max_le (by ring_nf; rfl) (max_le (by linarith [norm_nonneg h])
            (by linarith [norm_nonneg h])))
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  let h_odd := mkSlabHolderOn hα (by positivity) hg_bd hg_hold
  refine ⟨h_odd, fun y hy t ↦ ?_, fun y t ↦ ?_, ?_⟩
  · rw [mkSlabHolderOn_apply, space_slabMk, time_slabMk]
    simp [g, f₁, hy, projIcc_of_mem zero_le_one t.2]
  · rw [mkSlabHolderOn_apply, mkSlabHolderOn_apply, space_slabMk, space_slabMk,
      time_slabMk, time_slabMk]
    dsimp only [g, f₁, f₂]; rw [projIcc_of_mem zero_le_one t.2]
    rcases lt_trichotomy (y (lastIdx hn)) 0 with hlt | heq | hgt
    · have hR_pos : 0 ≤ hsReflLast hn y (lastIdx hn) := by
        simp only [hsReflLast_apply, ↓reduceIte]; linarith
      simp [not_le.mpr hlt, hR_pos]
    · rw [hsReflLast_of_last_zero hn heq]; simp [heq, hbdy y heq t]
    · have hR_neg : hsReflLast hn y (lastIdx hn) < 0 := by
        simp only [hsReflLast_apply, ↓reduceIte]; linarith
      simp [hgt.le, not_le.mpr hR_neg, hsReflLast_invol]
  · calc ‖h_odd‖ ≤ ‖h‖ + 2 * ‖h‖ :=
          norm_mkSlabHolderOn_le hα (norm_nonneg h) (by positivity) hg_bd hg_hold
      _ = 3 * ‖h‖ := by ring

end SlabAndSeeleyExtension


end TauCeti.PDE

end
