module

public import PaperLib.Geometry.SymplecticFloer.ConleyZehnder.Defs

import Mathlib.Topology.Homotopy.Product
import all TauCeti.Analysis.Matrix.UnitaryGroup.Maslov
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Multiplicity

/-!
# Axioms, Recapping Loop Shift Laws, and Direct-Sum Additivity of the Conley–Zehnder Index

This module proves the structural axioms of the Robbin–Salamon–Conley–Zehnder path index
`PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex`: relative homotopy invariance,
constant-path vanishing, concatenation additivity, reversal antisymmetry, the zero axiom for paths
of constant `1`-eigenspace dimension (in particular paths avoiding eigenvalue `1`), the closed-loop
Maslov identity `conleyZehnderIndex Φ = 2 * (maslovIndex Φ : ℝ)`, scalar rotation normalization,
left and right recapping loop shift laws, and block-diagonal direct-sum additivity.

## Main declarations

- `Matrix.spectralAngleSum_submatrix_equiv`: invariance of the spectral angle sum under index
  reindexing.
- `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_eq_of_homotopic`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_congr`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_cast`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_refl`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_trans`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_symm`: homotopy invariance and path
  algebra laws.
- `PaperLib.SymplecticFloer.ConleyZehnder.rootMultiplicity_one_charpoly_relativeGraphSouriau`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_eq_zero_of_forall_det_one_sub_ne_zero`:
  eigenvalue-`1` multiplicity identification and the zero axiom.
- `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_loop_eq_two_mul_maslovIndex`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_scalarRotationLoop`: closed-loop
  Maslov relation and scalar rotation normalization.
- `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_loop_mul`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_mul_loop`: left and right recapping
  loop shift laws.
- `PaperLib.SymplecticFloer.ConleyZehnder.coe_graphUnitaryFrame_sum`,
  `PaperLib.SymplecticFloer.ConleyZehnder.coe_relativeGraphUnitaryFrame_sum`,
  `PaperLib.SymplecticFloer.ConleyZehnder.conleyZehnderIndex_sum`: direct-sum decomposition of
  the graph unitary frames and direct-sum additivity of the Conley–Zehnder index.
-/

public section

open Matrix Matrix.GeneralLinearGroup Matrix.UnitaryGroup Complex
open scoped MatrixOrder ComplexOrder unitInterval ComplexConjugate

namespace Matrix

section ReindexMaslov

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- Reindexing rows and columns simultaneously along an equivalence of finite index types preserves
the spectral angle sum. -/
@[simp]
theorem spectralAngleSum_submatrix_equiv (e : p ≃ q) (W : Matrix q q ℂ) :
    spectralAngleSum (W.submatrix e e) = spectralAngleSum W := by
  have hchar : (W.submatrix e e).charpoly = W.charpoly := by
    simpa [Matrix.reindex_apply] using Matrix.charpoly_reindex e.symm W
  exact congrArg (fun P : Polynomial ℂ ↦ (P.roots.map _).sum) hchar

namespace UnitaryGroup

private def reindexMulEquiv (e : p ≃ q) : unitaryGroup p ℂ ≃* unitaryGroup q ℂ where
  toFun U := ⟨(U : Matrix p p ℂ).submatrix e.symm e.symm, submatrix_equiv_mem_unitary.2 U.2⟩
  invFun V := ⟨(V : Matrix q q ℂ).submatrix e e, submatrix_equiv_mem_unitary.2 V.2⟩
  left_inv U := Subtype.ext (by simp)
  right_inv V := Subtype.ext (by simp)
  map_mul' U V := Subtype.ext (by simp [submatrix_mul_equiv])

private theorem coe_reindexMulEquiv (e : p ≃ q) (U : unitaryGroup p ℂ) :
    (reindexMulEquiv e U : Matrix q q ℂ) = (U : Matrix p p ℂ).submatrix e.symm e.symm := rfl

private theorem continuous_reindexMulEquiv (e : p ≃ q) :
    Continuous (reindexMulEquiv e : unitaryGroup p ℂ → unitaryGroup q ℂ) :=
  Continuous.subtype_mk (continuous_subtype_val.matrix_submatrix _ _) _

private theorem souriau_reindexMulEquiv (e : p ≃ q) (U : unitaryGroup p ℂ) :
    souriau (reindexMulEquiv e U) = reindexMulEquiv e (souriau U) :=
  Subtype.ext (by simp [coe_souriau, coe_reindexMulEquiv, transpose_submatrix, submatrix_mul_equiv])

private theorem detCircle_reindexMulEquiv (e : p ≃ q) (U : unitaryGroup p ℂ) :
    detCircle (reindexMulEquiv e U) = detCircle U :=
  Circle.ext (by simp [coe_detCircle, coe_reindexMulEquiv, det_submatrix_equiv_self])

private theorem maslovIndex_map_reindexMulEquiv (e : p ≃ q) {U V : unitaryGroup p ℂ}
    (γ : Path U V) :
    maslovIndex (γ.map (continuous_reindexMulEquiv e)) = maslovIndex γ := by
  have hpath : Circle.angleChange (detSouriauPath (γ.map (continuous_reindexMulEquiv e))) =
      Circle.angleChange (detSouriauPath γ) :=
    Circle.angleChange_congr _ _ fun t ↦ by
      simp [souriau_reindexMulEquiv, detCircle_reindexMulEquiv]
  rw [maslovIndex_def, maslovIndex_def, hpath]
  simp [souriau_reindexMulEquiv, coe_reindexMulEquiv]

end UnitaryGroup

end ReindexMaslov

end Matrix

namespace PaperLib.SymplecticFloer.ConleyZehnder

open TauCeti TauCeti.GLSymplectic

/-! ### Homotopy invariance, path operations, loop relation, and recapping shift -/

section Basic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Relative homotopy invariance.** Two symplectic paths with common endpoints that are homotopic
in `GLSymplectic n ℝ` relative to `{0, 1}` have the same Conley–Zehnder index. -/
theorem conleyZehnderIndex_eq_of_homotopic {A B : GLSymplectic n ℝ} {Ψ₀ Ψ₁ : Path A B}
    (h : Ψ₀.Homotopic Ψ₁) : conleyZehnderIndex Ψ₀ = conleyZehnderIndex Ψ₁ := by
  rw [conleyZehnderIndex_def, conleyZehnderIndex_def]
  exact Matrix.UnitaryGroup.maslovIndex_eq_of_homotopic
    (h.map ⟨relativeGraphUnitaryFrame, continuous_relativeGraphUnitaryFrame⟩)

/-- Pointwise equal symplectic paths have the same Conley–Zehnder index. -/
theorem conleyZehnderIndex_congr {A B : GLSymplectic n ℝ} (Ψ₀ Ψ₁ : Path A B)
    (h : ∀ t, Ψ₀ t = Ψ₁ t) : conleyZehnderIndex Ψ₀ = conleyZehnderIndex Ψ₁ := by
  rw [Path.ext (funext h)]

/-- Endpoint casting `Path.cast` preserves the Conley–Zehnder index. -/
@[simp]
theorem conleyZehnderIndex_cast {A B A' B' : GLSymplectic n ℝ} (Ψ : Path A B)
    (hA : A' = A) (hB : B' = B) : conleyZehnderIndex (Ψ.cast hA hB) = conleyZehnderIndex Ψ := by
  subst hA; subst hB; rfl

/-- The constant symplectic path has Conley–Zehnder index `0`. -/
@[simp]
theorem conleyZehnderIndex_refl (A : GLSymplectic n ℝ) :
    conleyZehnderIndex (Path.refl A) = 0 := by
  rw [conleyZehnderIndex_def,
    show (Path.refl A).map continuous_relativeGraphUnitaryFrame =
        Path.refl (relativeGraphUnitaryFrame A) from Path.ext rfl,
    Matrix.UnitaryGroup.maslovIndex_refl]

/-- **Concatenation additivity.** The Conley–Zehnder index of a concatenated symplectic path is the
sum of the Conley–Zehnder indices of its pieces. -/
@[simp]
theorem conleyZehnderIndex_trans {A B C : GLSymplectic n ℝ} (Ψ₁ : Path A B) (Ψ₂ : Path B C) :
    conleyZehnderIndex (Ψ₁.trans Ψ₂) = conleyZehnderIndex Ψ₁ + conleyZehnderIndex Ψ₂ := by
  rw [conleyZehnderIndex_def, Path.map_trans, Matrix.UnitaryGroup.maslovIndex_trans,
    ← conleyZehnderIndex_def, ← conleyZehnderIndex_def]

/-- **Reversal antisymmetry.** Reversing a symplectic path negates its Conley–Zehnder index. -/
@[simp]
theorem conleyZehnderIndex_symm {A B : GLSymplectic n ℝ} (Ψ : Path A B) :
    conleyZehnderIndex Ψ.symm = -conleyZehnderIndex Ψ := by
  rw [conleyZehnderIndex_def, ← Path.map_symm, Matrix.UnitaryGroup.maslovIndex_symm,
    ← conleyZehnderIndex_def]

/-- The multiplicity of `1` as an eigenvalue of `relativeGraphSouriau A` equals the dimension of
the real fixed-point eigenspace `ker (A - 1)`. -/
theorem rootMultiplicity_one_charpoly_relativeGraphSouriau (A : GLSymplectic n ℝ) :
    (relativeGraphSouriau A : Matrix (n ⊕ n) (n ⊕ n) ℂ).charpoly.rootMultiplicity 1 =
      Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) 1) := by
  rw [relativeGraphSouriau_def, Matrix.UnitaryGroup.rootMultiplicity_one_charpoly_souriau]
  let U₀ : unitaryGroup (n ⊕ n) ℂ := (graphUnitaryFrame (1 : GLSymplectic n ℝ))⁻¹
  let T : EuclideanSpace ℂ (n ⊕ n) →ₗ[ℝ] EuclideanSpace ℂ (n ⊕ n) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (U₀ : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
      EuclideanSpace ℂ (n ⊕ n) →ₗ[ℂ] EuclideanSpace ℂ (n ⊕ n)).restrictScalars ℝ
  have hT : Function.Injective T := fun x y h ↦
    (Matrix.UnitaryGroup.toLinearIsometryEquiv U₀).injective <| by
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      exact h
  have h1 : ((U₀ : Matrix (n ⊕ n) (n ⊕ n) ℂ) *
      Matrix.graphFrame (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).realImage =
      TauCeti.realSubspace (n ⊕ n) := by
    have h := realImage_relativeGraphUnitaryFrame (1 : GLSymplectic n ℝ)
    rw [relativeGraphUnitaryFrame_one] at h
    have hone : (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ).realImage = TauCeti.realSubspace (n ⊕ n) := by
      simpa [Matrix.map_one] using
        realImage_map_ofReal (isUnit_one (M := Matrix (n ⊕ n) (n ⊕ n) ℝ))
    simpa [U₀, hone] using h.symm
  rw [realImage_relativeGraphUnitaryFrame A, ← h1, realImage_mul, realImage_mul,
    ← Submodule.map_inf T hT, realImage_graphFrame_inf_realImage_graphFrame_one,
    ← Submodule.map_comp]
  exact (Submodule.equivMapOfInjective (T ∘ₗ Matrix.graphFrameLin _)
    (hT.comp (Matrix.graphFrameLin_injective _)) _).finrank_eq.symm

/-- **Zero axiom.** A continuous symplectic path along which the geometric multiplicity of the
eigenvalue `1` (`dim ker (Ψ t - 1)`) is constant has Conley–Zehnder index `0`. -/
theorem conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq {A B : GLSymplectic n ℝ}
    (Ψ : Path A B) {k : ℕ}
    (h : ∀ t, Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' ((Ψ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) 1) = k) :
    conleyZehnderIndex Ψ = 0 := by
  rw [conleyZehnderIndex_def]
  exact Matrix.UnitaryGroup.maslovIndex_eq_zero_of_rootMultiplicity_eq _ (k := k) fun t ↦ by
    rw [Path.map_coe, Function.comp_apply, ← relativeGraphSouriau_def,
      rootMultiplicity_one_charpoly_relativeGraphSouriau, h t]

/-- A continuous symplectic path avoiding the eigenvalue `1` (`det (1 - Ψ t) ≠ 0` for all `t`) has
Conley–Zehnder index `0`. -/
theorem conleyZehnderIndex_eq_zero_of_forall_det_one_sub_ne_zero {A B : GLSymplectic n ℝ}
    (Ψ : Path A B)
    (h : ∀ t, (1 - ((Ψ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det ≠ 0) :
    conleyZehnderIndex Ψ = 0 := by
  refine conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq Ψ (k := 0) fun t ↦ ?_
  have hbot : Module.End.eigenspace
      (Matrix.toLin' ((Ψ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) 1 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul] at hx
    have hsub : (1 - ((Ψ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) *ᵥ x = 0 := by
      rw [sub_mulVec, one_mulVec, hx, sub_self]
    exact Matrix.eq_zero_of_mulVec_eq_zero (h t) hsub
  rw [hbot, finrank_bot]

/-- **Symplectic loop identity.** For every closed symplectic loop `Φ : Path A A`, the
Conley–Zehnder index equals twice the integer-valued symplectic Maslov loop index
`maslovIndex Φ`. -/
theorem conleyZehnderIndex_loop_eq_two_mul_maslovIndex {A : GLSymplectic n ℝ} (Φ : Path A A) :
    conleyZehnderIndex Φ = 2 * (maslovIndex Φ : ℝ) := by
  rw [conleyZehnderIndex_def, Matrix.UnitaryGroup.maslovIndex_eq_degree _ rfl]
  have hdeg :
      Circle.degree ((detSouriauPath (Φ.map continuous_relativeGraphUnitaryFrame)).cast rfl rfl) =
        Circle.degree (Φ.map continuous_graphPhase) := by
    let c : Circle := (graphPhase (1 : GLSymplectic n ℝ))⁻¹
    have hmul :
        Circle.degree ((detSouriauPath (Φ.map continuous_relativeGraphUnitaryFrame)).cast rfl rfl) =
          Circle.degree ((Path.refl c).mul (Φ.map continuous_graphPhase)) :=
      Circle.degree_congr _ _ fun t ↦ by
        simp [detSouriauPath_apply, ← relativeGraphSouriau_def, detCircle_relativeGraphSouriau, c]
    rw [hmul, Circle.degree_mul, Circle.degree_refl, zero_add]
  have hL₀ := isMaximalTotallyReal_realSubspace (n := n ⊕ n)
  have hphase (t : I) : ((Φ.map continuous_graphPhase) t : ℂ) =
      hL₀.maslovPhase ((graphLoop Φ).isMaximalTotallyReal t) := by
    rw [Path.map_coe, Function.comp_apply, coe_graphPhase_eq_maslovPhase]
    exact IsMaximalTotallyReal.maslovPhase_congr hL₀ _ _ (graphLoop_apply Φ t).symm
  rw [hdeg, ← (graphLoop Φ).maslovIndex_eq_degree hL₀ _ hphase, maslovIndex_graphLoop]
  push_cast; ring

/-- On the scalar unitary rotation loop `t ↦ ofUnitary (e^{2π i t} I_n)` in `GLSymplectic n ℝ`, the
Conley–Zehnder index equals `2 * Fintype.card n`. -/
@[simp]
theorem conleyZehnderIndex_scalarRotationLoop :
    conleyZehnderIndex ((scalarRotationLoop n).map continuous_ofUnitary) =
      2 * (Fintype.card n : ℝ) := by
  rw [conleyZehnderIndex_loop_eq_two_mul_maslovIndex, maslovIndex_scalarRotationLoop]
  push_cast; rfl

private theorem conleyZehnderIndex_mul_eq_add {A₁ B₁ A₂ B₂ : GLSymplectic n ℝ}
    (Ψ₁ : Path A₁ B₁) (Ψ₂ : Path A₂ B₂) :
    conleyZehnderIndex (Ψ₁.mul Ψ₂) =
      conleyZehnderIndex (Ψ₁.mul (Path.refl A₂)) + conleyZehnderIndex ((Path.refl B₁).mul Ψ₂) := by
  have hprod : ((Ψ₁.prod (Path.refl A₂)).trans ((Path.refl B₁).prod Ψ₂)).Homotopic
      (Ψ₁.prod Ψ₂) := by
    rw [Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl Ψ₁) (Path.Homotopy.reflTrans Ψ₂)⟩
  have hmul : (((Ψ₁.prod (Path.refl A₂)).trans ((Path.refl B₁).prod Ψ₂)).map
      continuous_mul).Homotopic (Ψ₁.mul Ψ₂) :=
    hprod.map ⟨fun p : GLSymplectic n ℝ × GLSymplectic n ℝ ↦ p.1 * p.2, continuous_mul⟩
  rw [← conleyZehnderIndex_eq_of_homotopic hmul, Path.map_trans, conleyZehnderIndex_trans]
  rfl

/-- **Left recapping loop shift law.** For any closed symplectic loop `Φ : Path 1 1` based at the
identity and any continuous symplectic path `Ψ : Path 1 B`, the pointwise product path `Φ.mul Ψ` has
Conley–Zehnder index `conleyZehnderIndex Ψ + 2 * (maslovIndex Φ : ℝ)`. -/
theorem conleyZehnderIndex_loop_mul {B : GLSymplectic n ℝ}
    (Φ : Path (1 : GLSymplectic n ℝ) 1) (Ψ : Path (1 : GLSymplectic n ℝ) B) :
    conleyZehnderIndex (Φ.mul Ψ) = conleyZehnderIndex Ψ + 2 * (maslovIndex Φ : ℝ) := by
  rw [conleyZehnderIndex_mul_eq_add]
  have h1 : (Φ.mul (Path.refl 1)).cast (mul_one 1).symm (mul_one 1).symm = Φ :=
    Path.ext (funext fun t ↦ mul_one (Φ t))
  have h2 : ((Path.refl 1).mul Ψ).cast (one_mul 1).symm (one_mul B).symm = Ψ :=
    Path.ext (funext fun t ↦ one_mul (Ψ t))
  rw [← conleyZehnderIndex_cast _ (mul_one 1).symm (mul_one 1).symm, h1,
    ← conleyZehnderIndex_cast _ (one_mul 1).symm (one_mul B).symm, h2,
    conleyZehnderIndex_loop_eq_two_mul_maslovIndex, add_comm]

/-- **Right recapping loop shift law.** For any closed symplectic loop `Φ : Path 1 1` based at the
identity and any continuous symplectic path `Ψ : Path 1 B`, the pointwise product path `Ψ.mul Φ` has
Conley–Zehnder index `conleyZehnderIndex Ψ + 2 * (maslovIndex Φ : ℝ)`. -/
theorem conleyZehnderIndex_mul_loop {B : GLSymplectic n ℝ}
    (Φ : Path (1 : GLSymplectic n ℝ) 1) (Ψ : Path (1 : GLSymplectic n ℝ) B) :
    conleyZehnderIndex (Ψ.mul Φ) = conleyZehnderIndex Ψ + 2 * (maslovIndex Φ : ℝ) := by
  rw [conleyZehnderIndex_mul_eq_add]
  have h1 : (Ψ.mul (Path.refl 1)).cast (mul_one 1).symm (mul_one B).symm = Ψ :=
    Path.ext (funext fun t ↦ mul_one (Ψ t))
  let BΦ : Path (B * 1) (B * 1) := (Path.refl B).mul Φ
  have hfree : maslovIndex BΦ = maslovIndex Φ := by
    let H : C(I × I, GLSymplectic n ℝ) :=
      ⟨fun p ↦ Ψ.symm p.1 * Φ p.2,
        (Ψ.symm.continuous.comp continuous_fst).mul (Φ.continuous.comp continuous_snd)⟩
    exact maslovIndex_eq_of_homotopy BΦ Φ H (fun t ↦ by simp [H, BΦ]) (fun t ↦ by simp [H])
      (fun s ↦ by simp [H])
  rw [← conleyZehnderIndex_cast _ (mul_one 1).symm (mul_one B).symm, h1,
    conleyZehnderIndex_loop_eq_two_mul_maslovIndex BΦ, hfree]

end Basic

/-! ### Direct-sum additivity -/

section DirectSum

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Under `GLSymplectic.sum`, the polar unitary graph frame is the regrouped block-diagonal sum of
the component polar unitary graph frames along `(Equiv.sumSumSumComm n m n m).symm`. -/
theorem coe_graphUnitaryFrame_sum (A : GLSymplectic n ℝ) (B : GLSymplectic m ℝ) :
    (graphUnitaryFrame (sum (A, B)) :
        Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) ℂ) =
      (fromBlocks (graphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ) 0 0
          (graphUnitaryFrame B : Matrix (m ⊕ m) (m ⊕ m) ℂ)).submatrix
        (Equiv.sumSumSumComm n m n m) (Equiv.sumSumSumComm n m n m) := by
  let e := Equiv.sumSumSumComm n m n m
  let Usum : unitaryGroup ((n ⊕ m) ⊕ (n ⊕ m)) ℂ :=
    Matrix.UnitaryGroup.reindexMulEquiv e.symm
      (Matrix.UnitaryGroup.sum (graphUnitaryFrame A, graphUnitaryFrame B))
  let Qsum : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) ℂ :=
    (fromBlocks ((graphGramSqrt A).map ((↑) : ℝ → ℂ)) 0 0
      ((graphGramSqrt B).map ((↑) : ℝ → ℂ))).submatrix e e
  have hQnonneg : 0 ≤ Qsum := by
    refine nonneg_iff_posSemidef.2 ?_
    rw [posSemidef_submatrix_equiv]
    have hQA : ((graphGramSqrt A).map ((↑) : ℝ → ℂ)).PosSemidef :=
      nonneg_iff_posSemidef.1 (by
        rw [← sqrt_star_mul_graphGL_eq_map_graphGramSqrt A]
        exact CFC.sqrt_nonneg _)
    have hQB : ((graphGramSqrt B).map ((↑) : ℝ → ℂ)).PosSemidef :=
      nonneg_iff_posSemidef.1 (by
        rw [← sqrt_star_mul_graphGL_eq_map_graphGramSqrt B]
        exact CFC.sqrt_nonneg _)
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hQA.1.fromBlocks (by simp) hQB.1) fun x ↦ ?_
    rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, Function.star_sumElim,
      sumElim_dotProduct_sumElim]
    simpa using add_nonneg (hQA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (hQB.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  have hcoe : (Usum : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) ℂ) =
      (fromBlocks (graphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ) 0 0
        (graphUnitaryFrame B : Matrix (m ⊕ m) (m ⊕ m) ℂ)).submatrix e e := by
    simp [Usum, Matrix.UnitaryGroup.coe_reindexMulEquiv]
  have hmul : (Usum : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) ℂ) * Qsum =
      (graphGL (sum (A, B)) : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) ℂ) := by
    rw [coe_graphGL, GLSymplectic.coe_sum, graphFrame_symplecticSum_conley_zehnder,
      graphFrame_eq_graphUnitaryFrame_mul A, graphFrame_eq_graphUnitaryFrame_mul B, hcoe]
    have hprod :
        fromBlocks (graphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ) 0 0
            (graphUnitaryFrame B : Matrix (m ⊕ m) (m ⊕ m) ℂ) *
          fromBlocks ((graphGramSqrt A).map ((↑) : ℝ → ℂ)) 0 0
            ((graphGramSqrt B).map ((↑) : ℝ → ℂ)) =
          fromBlocks
            ((graphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ) *
              (graphGramSqrt A).map ((↑) : ℝ → ℂ)) 0 0
            ((graphUnitaryFrame B : Matrix (m ⊕ m) (m ⊕ m) ℂ) *
              (graphGramSqrt B).map ((↑) : ℝ → ℂ)) := by simp [fromBlocks_multiply]
    have hsub := submatrix_mul_equiv
      (fromBlocks (graphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ) 0 0
        (graphUnitaryFrame B : Matrix (m ⊕ m) (m ⊕ m) ℂ))
      (fromBlocks ((graphGramSqrt A).map ((↑) : ℝ → ℂ)) 0 0
        ((graphGramSqrt B).map ((↑) : ℝ → ℂ))) e e e
    rw [hprod] at hsub
    simpa only [Qsum, e] using hsub
  have heq := Units.polarUnitary_eq_of_mul_eq' (graphGL (sum (A, B))) hQnonneg hmul
  rw [graphUnitaryFrame_def, heq, hcoe]

/-- Under `GLSymplectic.sum`, the diagonal-relative unitary graph frame is the regrouped
block-diagonal sum of the component diagonal-relative unitary graph frames along
`(Equiv.sumSumSumComm n m n m).symm`. -/
theorem coe_relativeGraphUnitaryFrame_sum (A : GLSymplectic n ℝ) (B : GLSymplectic m ℝ) :
    (relativeGraphUnitaryFrame (sum (A, B)) :
        Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) ℂ) =
      (fromBlocks (relativeGraphUnitaryFrame A : Matrix (n ⊕ n) (n ⊕ n) ℂ) 0 0
          (relativeGraphUnitaryFrame B : Matrix (m ⊕ m) (m ⊕ m) ℂ)).submatrix
        (Equiv.sumSumSumComm n m n m) (Equiv.sumSumSumComm n m n m) := by
  let e := Equiv.sumSumSumComm n m n m
  have hAB : graphUnitaryFrame (sum (A, B)) =
      Matrix.UnitaryGroup.reindexMulEquiv e.symm
        (Matrix.UnitaryGroup.sum (graphUnitaryFrame A, graphUnitaryFrame B)) :=
    Subtype.ext (by
      simpa [Matrix.UnitaryGroup.coe_reindexMulEquiv, Matrix.UnitaryGroup.coe_sum, e]
        using coe_graphUnitaryFrame_sum A B)
  have h1 : graphUnitaryFrame (1 : GLSymplectic (n ⊕ m) ℝ) =
      Matrix.UnitaryGroup.reindexMulEquiv e.symm
        (Matrix.UnitaryGroup.sum (graphUnitaryFrame (1 : GLSymplectic n ℝ),
          graphUnitaryFrame (1 : GLSymplectic m ℝ))) := by
    rw [show (1 : GLSymplectic (n ⊕ m) ℝ) =
      GLSymplectic.sum ((1 : GLSymplectic n ℝ), (1 : GLSymplectic m ℝ)) from
        (map_one GLSymplectic.sum).symm]
    exact Subtype.ext (by
      simpa [Matrix.UnitaryGroup.coe_reindexMulEquiv, Matrix.UnitaryGroup.coe_sum, e]
        using coe_graphUnitaryFrame_sum (1 : GLSymplectic n ℝ) (1 : GLSymplectic m ℝ))
  have hrel : relativeGraphUnitaryFrame (sum (A, B)) =
      Matrix.UnitaryGroup.reindexMulEquiv e.symm
        (Matrix.UnitaryGroup.sum (relativeGraphUnitaryFrame A, relativeGraphUnitaryFrame B)) := by
    rw [relativeGraphUnitaryFrame_def, h1, hAB, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
    simp [relativeGraphUnitaryFrame_def]
  simpa [Matrix.UnitaryGroup.coe_reindexMulEquiv, Matrix.UnitaryGroup.coe_sum, e] using
    congrArg Subtype.val hrel

/-- **Direct-sum additivity.** For continuous paths `Ψ₁` in `GLSymplectic n ℝ` and `Ψ₂` in
`GLSymplectic m ℝ`, the symplectic direct-sum path `(Ψ₁.prod Ψ₂).map continuous_sum` has
Conley–Zehnder index equal to `conleyZehnderIndex Ψ₁ + conleyZehnderIndex Ψ₂`. -/
theorem conleyZehnderIndex_sum {A₁ B₁ : GLSymplectic n ℝ} {A₂ B₂ : GLSymplectic m ℝ}
    (Ψ₁ : Path A₁ B₁) (Ψ₂ : Path A₂ B₂) :
    conleyZehnderIndex ((Ψ₁.prod Ψ₂).map continuous_sum) =
      conleyZehnderIndex Ψ₁ + conleyZehnderIndex Ψ₂ := by
  let e := (Equiv.sumSumSumComm n m n m).symm
  let γ₁ := Ψ₁.map continuous_relativeGraphUnitaryFrame
  let γ₂ := Ψ₂.map continuous_relativeGraphUnitaryFrame
  let γsum := (γ₁.prod γ₂).map Matrix.UnitaryGroup.continuous_sum
  have hsouriau (t : I) :
      Matrix.UnitaryGroup.souriau
        ((((Ψ₁.prod Ψ₂).map continuous_sum).map continuous_relativeGraphUnitaryFrame) t) =
      Matrix.UnitaryGroup.souriau
        (γsum.map (Matrix.UnitaryGroup.continuous_reindexMulEquiv e) t) := by
    refine congrArg Matrix.UnitaryGroup.souriau (Subtype.ext ?_)
    simp only [Path.map_coe, Function.comp_apply, Path.prod_coe,
      Matrix.UnitaryGroup.coe_reindexMulEquiv, Matrix.UnitaryGroup.coe_sum, γsum, γ₁, γ₂, e,
      Equiv.symm_symm]
    exact coe_relativeGraphUnitaryFrame_sum (Ψ₁ t) (Ψ₂ t)
  rw [conleyZehnderIndex_def,
    Matrix.UnitaryGroup.maslovIndex_eq_of_souriau_eq _ _ hsouriau,
    Matrix.UnitaryGroup.maslovIndex_map_reindexMulEquiv,
    Matrix.UnitaryGroup.maslovIndex_sum, ← conleyZehnderIndex_def, ← conleyZehnderIndex_def]

end DirectSum

end PaperLib.SymplecticFloer.ConleyZehnder
