module

public import TauCeti.Analysis.Matrix.SymplecticGroup.Graph
public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov

/-!
# Graph Unitary Frames, Real Gram Factorization, and the Conley–Zehnder Index

This module introduces the polar unitary framing of complexified symplectic graphs, establishes the
real Hermitian Gram factorization via the real positive-definite square root `graphGramSqrt`,
constructs the diagonal-relative unitary frame `relativeGraphUnitaryFrame` and Souriau matrix
`relativeGraphSouriau` straightening the diagonal Lagrangian `Γ_1` onto `ℝ^{n ⊕ n}`, and defines
the Robbin–Salamon–Conley–Zehnder path index on `TauCeti.GLSymplectic n ℝ` via Souriau's spectral
Maslov index on `unitaryGroup (n ⊕ n) ℂ`.

## Main declarations

- `Matrix.conjTranspose_graphFrame_mul_self_of_mem_symplecticGroup`,
  `Matrix.conjTranspose_graphFrame_one_mul_self`, `Matrix.graphFrame_realify_conley_zehnder`,
  `Matrix.graphFrame_one`,
  `Matrix.graphFrame_symplecticSum_conley_zehnder`: Gram and block identities for
  complexified symplectic graph frames.
- `PaperLib.SymplecticFloer.ConleyZehnder.graphGL`,
  `PaperLib.SymplecticFloer.ConleyZehnder.continuous_graphGL`: invertible lift of
  `Matrix.graphFrame A` to `GL (n ⊕ n) ℂ`.
- `PaperLib.SymplecticFloer.ConleyZehnder.graphUnitaryFrame`,
  `PaperLib.SymplecticFloer.ConleyZehnder.continuous_graphUnitaryFrame`: polar unitary frame
  `𝓤_Γ(A) ∈ unitaryGroup (n ⊕ n) ℂ`.
- `PaperLib.SymplecticFloer.ConleyZehnder.graphSouriau`,
  `PaperLib.SymplecticFloer.ConleyZehnder.continuous_graphSouriau`: symmetric unitary Souriau graph
  matrix `𝓦_Γ(A) = 𝓤_Γ(A) 𝓤_Γ(A)ᵀ`.
- `PaperLib.SymplecticFloer.ConleyZehnder.relativeGraphUnitaryFrame`,
  `PaperLib.SymplecticFloer.ConleyZehnder.relativeGraphSouriau`: diagonal-relative unitary frame
  `𝓤_Δ(A) = 𝓤_Γ(1)⁻¹ 𝓤_Γ(A)` and diagonal-relative Souriau matrix `𝓦_Δ(A) = 𝓤_Δ(A) 𝓤_Δ(A)ᵀ`.
- `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_eq_angleChange_sub_spectralAngleSum`:
  the Robbin–Salamon–Conley–Zehnder path index relative to the diagonal and its spectral angle
  formula.
- `PaperLib.SymplecticFloer.ConleyZehnder.graphGramSqrt`,
  `PaperLib.SymplecticFloer.ConleyZehnder.graphFrame_eq_graphUnitaryFrame_mul`,
  `PaperLib.SymplecticFloer.ConleyZehnder.coe_graphUnitaryFrame_eq_mul_inv`,
  `PaperLib.SymplecticFloer.ConleyZehnder.realImage_graphUnitaryFrame`,
  `PaperLib.SymplecticFloer.ConleyZehnder.realImage_relativeGraphUnitaryFrame`,
  `PaperLib.SymplecticFloer.ConleyZehnder.coe_detCircle_graphUnitaryFrame`,
  `PaperLib.SymplecticFloer.ConleyZehnder.detCircle_graphSouriau`,
  `PaperLib.SymplecticFloer.ConleyZehnder.detCircle_relativeGraphSouriau`: right-real
  positive-definite polar factorization, Lagrangian graph identification, and circle-determinant
  formulas.
-/

public section

open Matrix Matrix.GeneralLinearGroup Matrix.UnitaryGroup Complex
open scoped MatrixOrder ComplexOrder unitInterval ComplexConjugate

namespace Matrix

section GraphHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For every real symplectic matrix `A`, the Hermitian Gram matrix `(graphFrame A)ᴴ * graphFrame A`
of its complexified graph frame has vanishing imaginary part and equals the complexification of
`1 + Aᵀ * A`. -/
theorem conjTranspose_graphFrame_mul_self_of_mem_symplecticGroup
    {A : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hA : A ∈ symplecticGroup n ℝ) :
    (graphFrame A)ᴴ * graphFrame A = 1 + (Aᵀ * A).map ((↑) : ℝ → ℂ) := by
  have hφ1 (u v : n ⊕ n → ℝ) :
      ∑ i : n, ((u (Sum.inl i) : ℂ) + u (Sum.inr i) * Complex.I) *
          conj ((v (Sum.inl i) : ℂ) + v (Sum.inr i) * Complex.I) =
        ((u ⬝ᵥ v : ℝ) : ℂ) + (((u ⬝ᵥ (J n ℝ *ᵥ v)) : ℝ) : ℂ) * Complex.I := by
    simp only [dotProduct, Fintype.sum_sum_type, J, fromBlocks_mulVec, zero_mulVec, neg_mulVec,
      one_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      Pi.neg_apply, ofReal_add, ofReal_sum, ofReal_mul, ofReal_neg, map_add, map_mul,
      conj_ofReal, conj_I]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination (-(u (Sum.inr i) : ℂ) * (v (Sum.inr i) : ℂ)) * Complex.I_sq
  have key (x y : n ⊕ n → ℝ) :
      star (graphFrame A *ᵥ fun k ↦ (x k : ℂ)) ⬝ᵥ (graphFrame A *ᵥ fun k ↦ (y k : ℂ)) =
        ((x ⬝ᵥ y + (A *ᵥ x) ⬝ᵥ (A *ᵥ y) : ℝ) : ℂ) := by
    have hsymp : (A *ᵥ x) ⬝ᵥ (J n ℝ *ᵥ (A *ᵥ y)) = x ⬝ᵥ (J n ℝ *ᵥ y) := by
      rw [dotProduct_mulVec, dotProduct_mulVec, vecMul_mulVec, vecMul_vecMul,
        SymplecticGroup.mem_iff'.1 hA, dotProduct_mulVec]
    have hφ2 :
        ∑ i : n, conj (((A *ᵥ x) (Sum.inl i) : ℂ) + (A *ᵥ x) (Sum.inr i) * Complex.I) *
            (((A *ᵥ y) (Sum.inl i) : ℂ) + (A *ᵥ y) (Sum.inr i) * Complex.I) =
          (((A *ᵥ x) ⬝ᵥ (A *ᵥ y) : ℝ) : ℂ) -
            ((((A *ᵥ x) ⬝ᵥ (J n ℝ *ᵥ (A *ᵥ y))) : ℝ) : ℂ) * Complex.I := by
      simpa only [map_sum, map_mul, map_add, map_neg, conj_ofReal, conj_I, mul_neg, neg_neg,
        sub_eq_add_neg] using congrArg conj (hφ1 (A *ᵥ x) (A *ᵥ y))
    rw [graphFrame_mulVec, graphFrame_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
      star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hφ1 x y, hφ2, hsymp]
    simp only [dotProduct, Fintype.sum_sum_type, ofReal_add, ofReal_sum]
    ring
  ext p q
  let ep : n ⊕ n → ℝ := Pi.single p 1
  let eqVec : n ⊕ n → ℝ := Pi.single q 1
  have hpq := key ep eqVec
  have hlhs : star (graphFrame A *ᵥ fun k ↦ (ep k : ℂ)) ⬝ᵥ
      (graphFrame A *ᵥ fun k ↦ (eqVec k : ℂ)) = ((graphFrame A)ᴴ * graphFrame A) p q := by
    have hsingle (r : n ⊕ n) :
        (fun k ↦ ((Pi.single r (1 : ℝ) : n ⊕ n → ℝ) k : ℂ)) = (Pi.single r 1 : n ⊕ n → ℂ) := by
      ext k; by_cases hk : k = r <;> simp [hk]
    have hstar : star (Pi.single p 1 : n ⊕ n → ℂ) = Pi.single p 1 := by
      ext k; by_cases hk : k = p <;> simp [hk]
    rw [show ep = Pi.single p 1 from rfl, show eqVec = Pi.single q 1 from rfl,
      hsingle, hsingle, dotProduct_mulVec, star_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
      hstar, single_vecMul, one_smul, dotProduct_single, mul_one, row_apply]
  rw [← hlhs, hpq]
  have hcol : ep ⬝ᵥ eqVec + (A *ᵥ ep) ⬝ᵥ (A *ᵥ eqVec) =
      (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) p q + (Aᵀ * A) p q := by
    simp only [ep, eqVec, single_dotProduct, mulVec_single_one]
    by_cases hpq' : p = q <;>
      simp [hpq', Matrix.one_apply, Matrix.mul_apply, dotProduct, col_apply, transpose_apply]
  rw [hcol]
  by_cases hpq' : p = q <;> simp [hpq', Matrix.one_apply]

/-- At the identity matrix on `n ⊕ n`, the Hermitian Gram matrix of the complexified graph frame is
`2 • 1`. -/
@[simp]
theorem conjTranspose_graphFrame_one_mul_self :
    (graphFrame (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᴴ * graphFrame (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (2 : ℂ) • 1 := by
  rw [conjTranspose_graphFrame_mul_self_of_mem_symplecticGroup (one_mem (symplecticGroup n ℝ)),
    transpose_one, Matrix.mul_one]
  ext p q
  by_cases hpq : p = q
  · simp [hpq]; norm_num
  · simp [hpq]

end GraphHelpers

section GraphFrameEntries

variable {n : Type*} [Finite n] [DecidableEq n]

/-- On the realification of a complex matrix `U`, the complexified graph frame takes the explicit
block form `fromBlocks 1 (-(I • 1)) U (I • U)`. -/
theorem graphFrame_realify_conley_zehnder (U : Matrix n n ℂ) :
    graphFrame U.realify = fromBlocks 1 (-(Complex.I • 1)) U (Complex.I • U) := by
  cases nonempty_fintype n
  have key (x : n ⊕ n → ℝ) :
      graphFrame U.realify *ᵥ (fun k ↦ (x k : ℂ)) =
        fromBlocks 1 (-(Complex.I • 1)) U (Complex.I • U) *ᵥ (fun k ↦ (x k : ℂ)) := by
    rw [graphFrame_mulVec, fromBlocks_mulVec]
    ext (i | i)
    · simp [one_mulVec, neg_mulVec, smul_mulVec, mul_comm]
    · simp only [Sum.elim_inr, Pi.add_apply]
      have hlhs : (((U.realify *ᵥ x) (Sum.inl i) : ℝ) : ℂ) +
            (((U.realify *ᵥ x) (Sum.inr i) : ℝ) : ℂ) * Complex.I =
          ∑ j : n, ((((U i j).re * x (Sum.inl j) - (U i j).im * x (Sum.inr j) : ℝ) : ℂ) +
            (((U i j).im * x (Sum.inl j) + (U i j).re * x (Sum.inr j) : ℝ) : ℂ) * Complex.I) := by
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, realify_apply_inl_inl,
          realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr,
          RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, ofReal_add, ofReal_sum, ofReal_mul,
          ofReal_neg, ofReal_sub]
        rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hrhs : (U *ᵥ ((fun k ↦ (x k : ℂ)) ∘ Sum.inl)) i +
            ((Complex.I • U) *ᵥ ((fun k ↦ (x k : ℂ)) ∘ Sum.inr)) i =
          ∑ j : n, (U i j * (x (Sum.inl j) : ℂ) + Complex.I * U i j * (x (Sum.inr j) : ℂ)) := by
        rw [smul_mulVec]
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
          Finset.mul_sum, ← Finset.sum_add_distrib, mul_assoc]
      rw [hlhs, hrhs]
      refine Finset.sum_congr rfl fun j _ ↦ Complex.ext ?_ (by simp)
      simp; ring
  ext p q
  have hsingle : (fun k ↦ ((Pi.single q (1 : ℝ) : n ⊕ n → ℝ) k : ℂ)) = Pi.single q 1 := by
    ext k; by_cases hk : k = q <;> simp [hk]
  simpa only [hsingle, mulVec_single_one, col_apply] using congrFun (key (Pi.single q 1)) p

/-- At the identity matrix, the complexified graph frame is `fromBlocks 1 (-(I • 1)) 1 (I • 1)`. -/
theorem graphFrame_one :
    graphFrame (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      fromBlocks 1 (-(Complex.I • 1)) 1 (Complex.I • 1) := by
  simpa only [Matrix.realify_one] using graphFrame_realify_conley_zehnder (1 : Matrix n n ℂ)

/-- Under the symplectic block direct sum `Matrix.symplecticSum`, the complexified graph frame is
the regrouped block-diagonal sum of the component graph frames. -/
theorem graphFrame_symplecticSum_conley_zehnder {m : Type*} [Finite m] [DecidableEq m]
    (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) (B : Matrix (m ⊕ m) (m ⊕ m) ℝ) :
    graphFrame (symplecticSum A B) =
      (fromBlocks (graphFrame A) 0 0 (graphFrame B)).submatrix
        (Equiv.sumSumSumComm n m n m) (Equiv.sumSumSumComm n m n m) := by
  cases nonempty_fintype n
  cases nonempty_fintype m
  let e := Equiv.sumSumSumComm n m n m
  have key (x : (n ⊕ m) ⊕ (n ⊕ m) → ℝ) :
      graphFrame (symplecticSum A B) *ᵥ (fun k ↦ (x k : ℂ)) =
        ((fromBlocks (graphFrame A) 0 0 (graphFrame B)).submatrix e e) *ᵥ (fun k ↦ (x k : ℂ)) := by
    let xA : n ⊕ n → ℝ := fun k ↦ x (e.symm (Sum.inl k))
    let xB : m ⊕ m → ℝ := fun k ↦ x (e.symm (Sum.inr k))
    have hmulVec : symplecticSum A B *ᵥ x = Sum.elim (A *ᵥ xA) (B *ᵥ xB) ∘ e := by
      rw [symplecticSum_def, submatrix_mulVec_equiv, fromBlocks_mulVec, zero_mulVec, zero_mulVec,
        add_zero, zero_add]
      rfl
    have hrhs : ((fromBlocks (graphFrame A) 0 0 (graphFrame B)).submatrix e e) *ᵥ
          (fun k ↦ (x k : ℂ)) =
        Sum.elim (graphFrame A *ᵥ fun k ↦ (xA k : ℂ))
          (graphFrame B *ᵥ fun k ↦ (xB k : ℂ)) ∘ e := by
      rw [submatrix_mulVec_equiv, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
      rfl
    rw [graphFrame_mulVec, hrhs, graphFrame_mulVec, graphFrame_mulVec]
    ext ((i | j) | (i | j)) <;> simp [e, Equiv.sumSumSumComm, xA, xB, hmulVec]
  ext p q
  have hsingle : (fun k ↦ ((Pi.single q (1 : ℝ) : (n ⊕ m) ⊕ (n ⊕ m) → ℝ) k : ℂ)) =
      Pi.single q 1 := by ext k; by_cases hk : k = q <;> simp [hk]
  simpa only [hsingle, mulVec_single_one, col_apply] using congrFun (key (Pi.single q 1)) p

end GraphFrameEntries

private theorem posSemidef_map_ofReal {n : Type*} [Finite n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) : (Q.map ((↑) : ℝ → ℂ)).PosSemidef := by
  cases nonempty_fintype n
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  have hstar : (star B).map ((↑) : ℝ → ℂ) = (B.map ((↑) : ℝ → ℂ))ᴴ := by ext i j; simp
  have hmul : (star B * B).map ((↑) : ℝ → ℂ) =
      (star B).map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) :=
    map_mul Complex.ofRealHom.mapMatrix (star B) B
  rw [hB, hmul, hstar]
  exact posSemidef_conjTranspose_mul_self _

end Matrix

namespace PaperLib.SymplecticFloer.ConleyZehnder

open TauCeti TauCeti.GLSymplectic

section Defs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complexified graph frame `Matrix.graphFrame A` of a real symplectic matrix `A`, lifted to an
invertible element of `GL (n ⊕ n) ℂ`. -/
noncomputable def graphGL (A : GLSymplectic n ℝ) : GL (n ⊕ n) ℂ :=
  Matrix.GeneralLinearGroup.mk''
    (Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))
    (isUnit_iff_ne_zero.2 (det_graphFrame_ne_zero A))

/-- Explicit definition of `PaperLib.SymplecticFloer.ConleyZehnder.graphGL`. -/
theorem graphGL_def (A : GLSymplectic n ℝ) :
    graphGL A = Matrix.GeneralLinearGroup.mk''
      (Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))
      (isUnit_iff_ne_zero.2 (det_graphFrame_ne_zero A)) := by rfl

/-- Underlying complex matrix of `graphGL A` equals `Matrix.graphFrame A`. -/
@[simp, grind =]
theorem coe_graphGL (A : GLSymplectic n ℝ) :
    (graphGL A : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  simp [graphGL]

/-- The invertible complexified graph frame depends continuously on the symplectic matrix. -/
theorem continuous_graphGL : Continuous (graphGL : GLSymplectic n ℝ → GL (n ⊕ n) ℂ) := by
  have hval : Continuous fun A : GLSymplectic n ℝ ↦ (graphGL A : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
    simpa only [Function.comp_def, coe_graphGL] using
      continuous_graphFrame.comp (Units.continuous_val.comp continuous_subtype_val)
  refine Units.continuous_iff.2 ⟨hval, ?_⟩
  have hinv : Continuous fun A : GLSymplectic n ℝ ↦
      ((graphGL A : Matrix (n ⊕ n) (n ⊕ n) ℂ).det)⁻¹ •
        (graphGL A : Matrix (n ⊕ n) (n ⊕ n) ℂ).adjugate :=
    (hval.matrix_det.inv₀ fun A ↦ by simpa using det_graphFrame_ne_zero A).smul
      hval.matrix_adjugate
  exact hinv.congr fun A ↦ by rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']

/-- The **graph unitary frame** `𝓤_Γ(A) ∈ U(n ⊕ n)` of a real symplectic matrix `A`: the polar
unitary factor `Units.polarUnitary (graphGL A)` of its complexified graph frame. -/
noncomputable def graphUnitaryFrame (A : GLSymplectic n ℝ) : unitaryGroup (n ⊕ n) ℂ :=
  Units.polarUnitary (graphGL A)

/-- Explicit definition of `PaperLib.SymplecticFloer.ConleyZehnder.graphUnitaryFrame`. -/
theorem graphUnitaryFrame_def (A : GLSymplectic n ℝ) :
    graphUnitaryFrame A = Units.polarUnitary (graphGL A) := by rfl

/-- The **graph Souriau matrix** `𝓦_Γ(A) = 𝓤_Γ(A) 𝓤_Γ(A)ᵀ ∈ U(n ⊕ n)` of a real symplectic matrix
`A`. -/
noncomputable def graphSouriau (A : GLSymplectic n ℝ) : unitaryGroup (n ⊕ n) ℂ :=
  Matrix.UnitaryGroup.souriau (graphUnitaryFrame A)

/-- Explicit definition of `PaperLib.SymplecticFloer.ConleyZehnder.graphSouriau`. -/
theorem graphSouriau_def (A : GLSymplectic n ℝ) :
    graphSouriau A = Matrix.UnitaryGroup.souriau (graphUnitaryFrame A) := by rfl

/-- Matrix coercion of `graphSouriau A` as `𝓤_Γ(A) * 𝓤_Γ(A)ᵀ`. -/
@[grind =]
theorem coe_graphSouriau (A : GLSymplectic n ℝ) :
    (graphSouriau A : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      (graphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ) *
        (graphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᵀ := by
  rw [graphSouriau_def, coe_souriau]

/-- The graph Souriau matrix is symmetric (`𝓦_Γ(A)ᵀ = 𝓦_Γ(A)`). -/
@[simp]
theorem transpose_coe_graphSouriau (A : GLSymplectic n ℝ) :
    (graphSouriau A : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᵀ =
      (graphSouriau A : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
  simp [coe_graphSouriau, transpose_mul]

/-- The polar unitary graph frame map `A ↦ 𝓤_Γ(A)` is continuous from `GLSymplectic n ℝ` to
`unitaryGroup (n ⊕ n) ℂ`. -/
theorem continuous_graphUnitaryFrame :
    Continuous (graphUnitaryFrame : GLSymplectic n ℝ → unitaryGroup (n ⊕ n) ℂ) := by
  have h := (Matrix.GeneralLinearGroup.polarHomotopy (n ⊕ n) ℂ).continuous.comp
    (continuous_const.prodMk continuous_graphGL :
      Continuous fun A : GLSymplectic n ℝ ↦ ((1 : I), graphGL A))
  simp only [Function.comp_def, polarHomotopy_apply, Set.Icc.coe_one, polarDeformation_one] at h
  exact (Units.continuous_val.comp h).subtype_mk _

/-- The graph Souriau map `A ↦ 𝓦_Γ(A)` is continuous from `GLSymplectic n ℝ` to
`unitaryGroup (n ⊕ n) ℂ`. -/
theorem continuous_graphSouriau :
    Continuous (graphSouriau : GLSymplectic n ℝ → unitaryGroup (n ⊕ n) ℂ) :=
  continuous_souriau.comp continuous_graphUnitaryFrame

/-- The **diagonal-relative graph unitary frame**
`𝓤_Δ(A) = (graphUnitaryFrame 1)⁻¹ * graphUnitaryFrame A ∈ U(n ⊕ n)` of a real symplectic matrix
`A`. Left multiplication by `(graphUnitaryFrame 1)⁻¹` maps the diagonal Lagrangian `Γ_1` onto
`ℝ^{n ⊕ n}`, so `𝓤_Δ(A)` frames the straightened graph `(graphUnitaryFrame 1)⁻¹ Γ_A`. -/
noncomputable def relativeGraphUnitaryFrame (A : GLSymplectic n ℝ) : unitaryGroup (n ⊕ n) ℂ :=
  (graphUnitaryFrame (1 : GLSymplectic n ℝ))⁻¹ * graphUnitaryFrame A

/-- Explicit definition of `PaperLib.SymplecticFloer.ConleyZehnder.relativeGraphUnitaryFrame`. -/
theorem relativeGraphUnitaryFrame_def (A : GLSymplectic n ℝ) :
    relativeGraphUnitaryFrame A =
      (graphUnitaryFrame (1 : GLSymplectic n ℝ))⁻¹ * graphUnitaryFrame A := by rfl

/-- At the identity `1 : GLSymplectic n ℝ`, the diagonal-relative graph unitary frame is `1`. -/
@[simp]
theorem relativeGraphUnitaryFrame_one :
    relativeGraphUnitaryFrame (1 : GLSymplectic n ℝ) = 1 := by
  simp [relativeGraphUnitaryFrame_def]

/-- The diagonal-relative graph unitary frame map `A ↦ 𝓤_Δ(A)` is continuous from
`GLSymplectic n ℝ` to `unitaryGroup (n ⊕ n) ℂ`. -/
theorem continuous_relativeGraphUnitaryFrame :
    Continuous (relativeGraphUnitaryFrame : GLSymplectic n ℝ → unitaryGroup (n ⊕ n) ℂ) :=
  continuous_const.mul continuous_graphUnitaryFrame

/-- The **diagonal-relative graph Souriau matrix**
`𝓦_Δ(A) = souriau (relativeGraphUnitaryFrame A) = 𝓤_Δ(A) 𝓤_Δ(A)ᵀ ∈ U(n ⊕ n)` of a real symplectic
matrix `A`, representing the Lagrangian graph `Γ_A` relative to the diagonal `Γ_1`. -/
noncomputable def relativeGraphSouriau (A : GLSymplectic n ℝ) : unitaryGroup (n ⊕ n) ℂ :=
  Matrix.UnitaryGroup.souriau (relativeGraphUnitaryFrame A)

/-- Explicit definition of `PaperLib.SymplecticFloer.ConleyZehnder.relativeGraphSouriau`. -/
theorem relativeGraphSouriau_def (A : GLSymplectic n ℝ) :
    relativeGraphSouriau A = Matrix.UnitaryGroup.souriau (relativeGraphUnitaryFrame A) := by rfl

/-- Matrix coercion of `relativeGraphSouriau A` as `𝓤_Δ(A) * 𝓤_Δ(A)ᵀ`. -/
@[grind =]
theorem coe_relativeGraphSouriau (A : GLSymplectic n ℝ) :
    (relativeGraphSouriau A : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      (relativeGraphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ) *
        (relativeGraphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᵀ := by
  rw [relativeGraphSouriau_def, coe_souriau]

/-- The diagonal-relative graph Souriau matrix is symmetric (`𝓦_Δ(A)ᵀ = 𝓦_Δ(A)`). -/
@[simp]
theorem transpose_coe_relativeGraphSouriau (A : GLSymplectic n ℝ) :
    (relativeGraphSouriau A : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᵀ =
      (relativeGraphSouriau A : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
  simp [coe_relativeGraphSouriau, transpose_mul]

/-- At the identity `1 : GLSymplectic n ℝ`, the diagonal-relative graph Souriau matrix is `1`. -/
@[simp]
theorem relativeGraphSouriau_one :
    relativeGraphSouriau (1 : GLSymplectic n ℝ) = 1 := by
  refine Subtype.ext ?_
  simp [coe_relativeGraphSouriau]

/-- The diagonal-relative graph Souriau map `A ↦ 𝓦_Δ(A)` is continuous from `GLSymplectic n ℝ` to
`unitaryGroup (n ⊕ n) ℂ`. -/
theorem continuous_relativeGraphSouriau :
    Continuous (relativeGraphSouriau : GLSymplectic n ℝ → unitaryGroup (n ⊕ n) ℂ) :=
  continuous_souriau.comp continuous_relativeGraphUnitaryFrame

/-- The **Robbin–Salamon–Conley–Zehnder index** `μ_CZ(Ψ) ∈ ℝ` of a continuous path `Ψ : Path A B`
in `GLSymplectic n ℝ`, defined as Souriau's spectral Maslov path index of the diagonal-relative
unitary frame path `t ↦ relativeGraphUnitaryFrame (Ψ t)` (measuring the Lagrangian graph path
`Γ_{Ψ(t)}` relative to the diagonal `Γ_1`). -/
noncomputable def conleyZehnderIndex {A B : GLSymplectic n ℝ} (Ψ : Path A B) : ℝ :=
  Matrix.UnitaryGroup.maslovIndex (Ψ.map continuous_relativeGraphUnitaryFrame)

/-- Explicit definition of `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex`. -/
theorem conleyZehnderIndex_def {A B : GLSymplectic n ℝ} (Ψ : Path A B) :
    conleyZehnderIndex Ψ =
      Matrix.UnitaryGroup.maslovIndex (Ψ.map continuous_relativeGraphUnitaryFrame) := by rfl

/-- Souriau's explicit spectral formula for the Conley–Zehnder path index in terms of the swept
angle of `t ↦ detCircle (relativeGraphSouriau (Ψ t))` and the endpoint spectral angle sums of
`relativeGraphSouriau`. -/
theorem conleyZehnderIndex_eq_angleChange_sub_spectralAngleSum
    {A B : GLSymplectic n ℝ} (Ψ : Path A B) :
    conleyZehnderIndex Ψ =
      Circle.angleChange (Ψ.map (continuous_detCircle.comp continuous_relativeGraphSouriau)) /
          (2 * Real.pi) -
        (spectralAngleSum (relativeGraphSouriau B : Matrix (n ⊕ n) (n ⊕ n) ℂ) -
          spectralAngleSum (relativeGraphSouriau A : Matrix (n ⊕ n) (n ⊕ n) ℂ)) := by
  rw [conleyZehnderIndex_def, Matrix.UnitaryGroup.maslovIndex_def]
  have hang : Circle.angleChange (detSouriauPath (Ψ.map continuous_relativeGraphUnitaryFrame)) =
      Circle.angleChange (Ψ.map (continuous_detCircle.comp continuous_relativeGraphSouriau)) :=
    Circle.angleChange_congr _ _ fun t ↦ by simp [detSouriauPath_apply, ← relativeGraphSouriau_def]
  rw [hang, ← relativeGraphSouriau_def, ← relativeGraphSouriau_def]

/-! ### Real Gram identity and right-real positive-definite framing -/

/-- For `A : GLSymplectic n ℝ`, the Hermitian Gram matrix `(graphFrame A)ᴴ * graphFrame A` equals
`1 + (Aᵀ * A).map Complex.ofReal`. -/
theorem conjTranspose_graphFrame_mul_self (A : GLSymplectic n ℝ) :
    (Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᴴ *
        Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      1 + (((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᵀ *
        ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).map ((↑) : ℝ → ℂ) :=
  conjTranspose_graphFrame_mul_self_of_mem_symplecticGroup (mem_iff_mem_symplecticGroup.1 A.2)

/-- The real symmetric positive-definite Gram matrix `I + Aᵀ * A` is positive definite for every
`A : GLSymplectic n ℝ`. -/
theorem posDef_one_add_transpose_mul_self (A : GLSymplectic n ℝ) :
    (1 + ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᵀ *
      ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).PosDef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)

/-- The real positive-definite Gram square root `Q_A = (I + Aᵀ A)^{1/2}` of a symplectic matrix
`A : GLSymplectic n ℝ`. -/
noncomputable def graphGramSqrt (A : GLSymplectic n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  CFC.sqrt (1 + ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᵀ *
    ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))

/-- Explicit definition of `PaperLib.SymplecticFloer.ConleyZehnder.graphGramSqrt`. -/
theorem graphGramSqrt_def (A : GLSymplectic n ℝ) :
    graphGramSqrt A = CFC.sqrt (1 + ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᵀ *
      ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) := by rfl

/-- The square of `graphGramSqrt A` recovers `1 + Aᵀ * A`. -/
@[simp]
theorem graphGramSqrt_mul_self (A : GLSymplectic n ℝ) :
    graphGramSqrt A * graphGramSqrt A =
      1 + ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᵀ *
        ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  CFC.sqrt_mul_sqrt_self _ (posDef_one_add_transpose_mul_self A).posSemidef.nonneg

/-- The real Gram square root `graphGramSqrt A` is positive definite. -/
theorem posDef_graphGramSqrt (A : GLSymplectic n ℝ) : (graphGramSqrt A).PosDef :=
  isStrictlyPositive_iff_posDef.1
    (isStrictlyPositive_iff_posDef.2 (posDef_one_add_transpose_mul_self A)).sqrt

/-- The real Gram square root `graphGramSqrt A` is symmetric
(`(graphGramSqrt A)ᵀ = graphGramSqrt A`). -/
@[simp]
theorem transpose_graphGramSqrt (A : GLSymplectic n ℝ) :
    (graphGramSqrt A)ᵀ = graphGramSqrt A := by
  simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    (posDef_graphGramSqrt A).isHermitian

/-- The real Gram square root `graphGramSqrt A` is an invertible real matrix. -/
theorem isUnit_graphGramSqrt (A : GLSymplectic n ℝ) : IsUnit (graphGramSqrt A) :=
  (posDef_graphGramSqrt A).isUnit

/-- The complexification `(graphGramSqrt A).map Complex.ofReal` equals the complex right polar
factor `CFC.sqrt (star (graphGL A) * graphGL A)`. -/
theorem sqrt_star_mul_graphGL_eq_map_graphGramSqrt (A : GLSymplectic n ℝ) :
    CFC.sqrt (star (graphGL A : Matrix (n ⊕ n) (n ⊕ n) ℂ) *
        (graphGL A : Matrix (n ⊕ n) (n ⊕ n) ℂ)) = (graphGramSqrt A).map ((↑) : ℝ → ℂ) := by
  refine CFC.sqrt_unique ?_
    (nonneg_iff_posSemidef.2 (Matrix.posSemidef_map_ofReal (posDef_graphGramSqrt A).posSemidef))
  have hmul : (graphGramSqrt A).map ((↑) : ℝ → ℂ) * (graphGramSqrt A).map ((↑) : ℝ → ℂ) =
      (graphGramSqrt A * graphGramSqrt A).map ((↑) : ℝ → ℂ) :=
    (map_mul Complex.ofRealHom.mapMatrix (graphGramSqrt A) (graphGramSqrt A)).symm
  rw [hmul, graphGramSqrt_mul_self, star_eq_conjTranspose, coe_graphGL,
    conjTranspose_graphFrame_mul_self]
  ext p q; by_cases hpq : p = q <;> simp [hpq]

/-- Right-real polar factorization of the complexified graph frame:
`graphFrame A = graphUnitaryFrame A * (graphGramSqrt A).map Complex.ofReal`. -/
theorem graphFrame_eq_graphUnitaryFrame_mul (A : GLSymplectic n ℝ) :
    Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (graphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ) * (graphGramSqrt A).map ((↑) : ℝ → ℂ) := by
  have h := Units.polarUnitary_mul_sqrt_star_mul (graphGL A)
  rwa [sqrt_star_mul_graphGL_eq_map_graphGramSqrt, ← graphUnitaryFrame_def, coe_graphGL,
    eq_comm] at h

/-- Explicit right-real inverse formula for the graph unitary frame:
`graphUnitaryFrame A = graphFrame A * ((graphGramSqrt A)⁻¹).map Complex.ofReal`. -/
theorem coe_graphUnitaryFrame_eq_mul_inv (A : GLSymplectic n ℝ) :
    (graphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        ((graphGramSqrt A)⁻¹).map ((↑) : ℝ → ℂ) := by
  have hdet : IsUnit (graphGramSqrt A).det := (isUnit_iff_isUnit_det _).1 (isUnit_graphGramSqrt A)
  have hinv : (graphGramSqrt A).map ((↑) : ℝ → ℂ) * ((graphGramSqrt A)⁻¹).map ((↑) : ℝ → ℂ) = 1 :=
    (map_mul Complex.ofRealHom.mapMatrix _ _).symm.trans
      ((congrArg _ (mul_nonsing_inv _ hdet)).trans (map_one Complex.ofRealHom.mapMatrix))
  rw [graphFrame_eq_graphUnitaryFrame_mul A, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Because `graphUnitaryFrame A` differs from `graphFrame A` on the right by an invertible real
matrix, it frames the exact same Lagrangian graph `Matrix.graphSubspace A`. -/
@[simp]
theorem realImage_graphUnitaryFrame (A : GLSymplectic n ℝ) :
    (graphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ).realImage =
      Matrix.graphSubspace ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  have h := congrArg Matrix.realImage (graphFrame_eq_graphUnitaryFrame_mul A)
  have heq : (Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).realImage =
      Matrix.graphSubspace ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
    rw [realImage_eq_map_toEuclideanCLE (det_graphFrame_ne_zero A), graphSubspace_eq_map A]
    congr 2; ext v; simp [toEuclideanCLE_apply, toLpLin_apply]
  rw [realImage_mul_map_ofReal _ (isUnit_graphGramSqrt A), heq] at h
  exact h.symm

/-- The diagonal-relative graph unitary frame `relativeGraphUnitaryFrame A` frames the straightened
Lagrangian graph `(graphUnitaryFrame 1)⁻¹ Γ_A`. -/
theorem realImage_relativeGraphUnitaryFrame (A : GLSymplectic n ℝ) :
    (relativeGraphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ).realImage =
      ((((graphUnitaryFrame (1 : GLSymplectic n ℝ))⁻¹ : unitaryGroup (n ⊕ n) ℂ) :
          Matrix (n ⊕ n) (n ⊕ n) ℂ) *
        Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).realImage := by
  rw [graphFrame_eq_graphUnitaryFrame_mul A, ← Matrix.mul_assoc,
    realImage_mul_map_ofReal _ (isUnit_graphGramSqrt A)]
  rfl

/-- The circle-valued determinant of `graphUnitaryFrame A` is
`det (graphFrame A) / ‖det (graphFrame A)‖`. -/
theorem coe_detCircle_graphUnitaryFrame (A : GLSymplectic n ℝ) :
    (detCircle (graphUnitaryFrame A) : ℂ) =
      (Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det /
        ‖(Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det‖ := by
  have h := Matrix.GeneralLinearGroup.det_polarUnitary (graphGL A)
  rwa [coe_graphGL, ← graphUnitaryFrame_def, ← coe_detCircle] at h

/-- The circle-valued determinant of the graph Souriau matrix `graphSouriau A` equals the symplectic
graph phase `graphPhase A`. -/
@[simp]
theorem detCircle_graphSouriau (A : GLSymplectic n ℝ) :
    detCircle (graphSouriau A) = graphPhase A := by
  refine Circle.ext ?_
  set d : ℂ := (Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det
  have hd : d ≠ 0 := det_graphFrame_ne_zero A
  have hconj : conj d ≠ 0 := (map_ne_zero _).2 hd
  have hnorm : ((‖d‖ : ℝ) : ℂ) ^ 2 = d * conj d := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
  rw [graphSouriau_def, detCircle_souriau, Circle.coe_pow, coe_detCircle_graphUnitaryFrame,
    coe_graphPhase, div_pow, hnorm, div_eq_div_iff (mul_ne_zero hd hconj) hconj]
  ring

/-- Coerced to `ℂ`, the circle determinant of `graphSouriau A` equals
`det (graphFrame A) / conj (det (graphFrame A))`. -/
theorem coe_detCircle_graphSouriau (A : GLSymplectic n ℝ) :
    (detCircle (graphSouriau A) : ℂ) =
      (Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det /
        conj (Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det := by
  rw [detCircle_graphSouriau, coe_graphPhase]

/-- The circle-valued determinant of the diagonal-relative Souriau matrix `relativeGraphSouriau A`
equals `(graphPhase 1)⁻¹ * graphPhase A`. -/
theorem detCircle_relativeGraphSouriau (A : GLSymplectic n ℝ) :
    detCircle (relativeGraphSouriau A) =
      (graphPhase (1 : GLSymplectic n ℝ))⁻¹ * graphPhase A := by
  rw [relativeGraphSouriau_def, relativeGraphUnitaryFrame_def, detCircle_souriau, map_mul,
    map_inv, mul_pow, inv_pow, ← detCircle_souriau, ← graphSouriau_def, ← detCircle_souriau,
    ← graphSouriau_def, detCircle_graphSouriau, detCircle_graphSouriau]

end Defs

end PaperLib.SymplecticFloer.ConleyZehnder
