module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Commutator
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.NoncommutativeGeometry.FredholmModule.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure
import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure.Standard
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Unbounded Spectral Triples, Connes's Lip-Seminorm, and Real Structure

Connes's extended Lip-seminorm `L_{D, π}`, antiunitary conjugation of bounded operators, odd and
even unbounded spectral triples `(A, H, D)` and `(A, H, D, γ)`, permanence under unitary
conjugation and bounded self-adjoint perturbations, real structures `J` of KO-dimension signs
`(ε, ε')` with opposite representations and first-order derivations, a finite-dimensional positive
witness on `EuclideanSpace ℂ (Fin 2)`, and a non-compactness negative witness on `ℓ²(ℕ, ℂ)`.

## Main declarations

* `TauCeti.connesLipENorm`
* `TauCeti.SpectralTriple.antiunitaryConjCLM`
* `TauCeti.SpectralTriple`, `TauCeti.EvenSpectralTriple`, `TauCeti.SpectralTriple.IsCompact`
* `TauCeti.SpectralTriple.commutator`, `TauCeti.SpectralTriple.oneForms`,
  `TauCeti.SpectralTriple.conj`, `TauCeti.SpectralTriple.perturb`,
  `TauCeti.SpectralTriple.ofFiniteDimensional`
* `TauCeti.EvenSpectralTriple.conj`, `TauCeti.EvenSpectralTriple.perturb`,
  `TauCeti.EvenSpectralTriple.ofFiniteDimensional`
* `TauCeti.SpectralTriple.RealStructure`, `TauCeti.SpectralTriple.RealStructure.oppRep`,
  `TauCeti.SpectralTriple.RealStructure.oppNonUnitalStarAlgHom`,
  `TauCeti.SpectralTriple.RealStructure.commute_commutatorCLM_oppRep_rep`,
  `TauCeti.SpectralTriple.RealStructure.commute_oneForms_oppRep`
* `TauCeti.exists_evenSpectralTriple_realStructure_fin_two`,
  `TauCeti.exists_spectralTriple_not_isCompact_l2`
-/

public section
noncomputable section
open Complex
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule lp

namespace TauCeti
section ConnesLipENorm
variable {B H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- **Connes's extended Lip-seminorm** `L_{D, π}(b) ∈ [0, ∞]` associated with `π` and `D`. -/
def connesLipENorm [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (hd : Dense (D.domain : Set H)) (b : B) : ℝ≥0∞ := by
  classical exact if h : D.IsOperatorLipschitz (π b) then (‖D.commutatorCLM hd h‖₊ : ℝ≥0∞) else ⊤

/-- If `π b` is `D`-Lipschitz, `L_{D, π}(b)` equals the operator norm of `[D, π b]_ext`. -/
@[simp, grind =] theorem connesLipENorm_of_isOperatorLipschitz [NonUnitalNonAssocSemiring B]
    [Module ℂ B] [Star B] (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
    (hd : Dense (D.domain : Set H)) {b : B} (h : D.IsOperatorLipschitz (π b)) :
    connesLipENorm π D hd b = (‖D.commutatorCLM hd h‖₊ : ℝ≥0∞) := by
  classical dsimp [connesLipENorm]; split_ifs with h'
  · rfl
  · exact False.elim (h' h)

/-- If `π b` is not `D`-Lipschitz, `L_{D, π}(b) = ⊤`. -/
theorem connesLipENorm_of_not_isOperatorLipschitz [NonUnitalNonAssocSemiring B] [Module ℂ B]
    [Star B] (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (hd : Dense (D.domain : Set H)) {b : B}
    (h : ¬D.IsOperatorLipschitz (π b)) : connesLipENorm π D hd b = ⊤ := by
  classical dsimp [connesLipENorm]; split_ifs with h'
  · exact False.elim (h h')
  · rfl

/-- Definitional piecewise formula for Connes's extended Lip-seminorm `connesLipENorm`. -/
theorem connesLipENorm_def [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (hd : Dense (D.domain : Set H)) (b : B)
    [Decidable (D.IsOperatorLipschitz (π b))] : connesLipENorm π D hd b =
      if h : D.IsOperatorLipschitz (π b) then (‖D.commutatorCLM hd h‖₊ : ℝ≥0∞) else ⊤ := by
  split_ifs with h
  · exact connesLipENorm_of_isOperatorLipschitz π D hd h
  · exact connesLipENorm_of_not_isOperatorLipschitz π D hd h

/-- Connes's extended Lip-seminorm `L_{D, π}(b)` is finite iff `π b` is `D`-Lipschitz. -/
@[simp, grind =] theorem connesLipENorm_lt_top_iff [NonUnitalNonAssocSemiring B] [Module ℂ B]
    [Star B] (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (hd : Dense (D.domain : Set H)) (b : B) :
    connesLipENorm π D hd b < ⊤ ↔ D.IsOperatorLipschitz (π b) := by
  by_cases h : D.IsOperatorLipschitz (π b)
  · rw [connesLipENorm_of_isOperatorLipschitz π D hd h]
    exact ⟨fun _ ↦ h, fun _ ↦ ENNReal.coe_lt_top⟩
  · rw [connesLipENorm_of_not_isOperatorLipschitz π D hd h]
    exact ⟨fun hlt ↦ False.elim (lt_irrefl ⊤ hlt), fun h' ↦ False.elim (h h')⟩

/-- Connes's extended Lip-seminorm vanishes at `0`. -/
@[simp] theorem connesLipENorm_zero [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (hd : Dense (D.domain : Set H)) :
    connesLipENorm π D hd 0 = 0 := by
  have h0 : D.IsOperatorLipschitz (π 0) := map_zero π ▸ LinearPMap.IsOperatorLipschitz.zero D
  rw [connesLipENorm_of_isOperatorLipschitz π D hd h0, LinearPMap.commutatorCLM_congr hd h0
    (LinearPMap.IsOperatorLipschitz.zero D) (map_zero π), D.commutatorCLM_zero]; simp

/-- Subadditivity of Connes's extended Lip-seminorm. -/
theorem connesLipENorm_add_le [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (hd : Dense (D.domain : Set H)) (a b : B) :
    connesLipENorm π D hd (a + b) ≤ connesLipENorm π D hd a + connesLipENorm π D hd b := by
  by_cases ha : D.IsOperatorLipschitz (π a); swap
  · simp [connesLipENorm_of_not_isOperatorLipschitz π D hd ha]
  by_cases hb : D.IsOperatorLipschitz (π b); swap
  · simp [connesLipENorm_of_not_isOperatorLipschitz π D hd hb]
  have hab : D.IsOperatorLipschitz (π (a + b)) := map_add π a b ▸ ha.add hb
  rw [connesLipENorm_of_isOperatorLipschitz π D hd hab,
    connesLipENorm_of_isOperatorLipschitz π D hd ha,
    connesLipENorm_of_isOperatorLipschitz π D hd hb, ← ENNReal.coe_add, ENNReal.coe_le_coe,
    LinearPMap.commutatorCLM_congr hd hab (ha.add hb) (map_add π a b), D.commutatorCLM_add]
  exact nnNorm_add_le _ _

/-- Complex scalar homogeneity `L_{D, π}(c • b) = ‖c‖ₑ * L_{D, π}(b)` (with `0 * ⊤ = 0`). -/
theorem connesLipENorm_smul [NonUnitalNonAssocRing B] [Module ℂ B] [Star B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (hd : Dense (D.domain : Set H)) (c : ℂ) (b : B) :
    connesLipENorm π D hd (c • b) = ‖c‖ₑ * connesLipENorm π D hd b := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  by_cases hb : D.IsOperatorLipschitz (π b)
  · have hcb : D.IsOperatorLipschitz (π (c • b)) := map_smul π c b ▸ hb.smul c
    rw [connesLipENorm_of_isOperatorLipschitz π D hd hcb,
      connesLipENorm_of_isOperatorLipschitz π D hd hb, eNorm_eq_nnNorm, ← ENNReal.coe_mul,
      LinearPMap.commutatorCLM_congr hd hcb (hb.smul c) (map_smul π c b), D.commutatorCLM_smul,
      nnNorm_smul]
  · have hncb : ¬D.IsOperatorLipschitz (π (c • b)) := fun hcb ↦ hb <| by
      have hinv := hcb.smul c⁻¹; rwa [map_smul, inv_smul_smul₀ hc] at hinv
    rw [connesLipENorm_of_not_isOperatorLipschitz π D hd hncb,
      connesLipENorm_of_not_isOperatorLipschitz π D hd hb,
      ENNReal.mul_top (by simpa [eNorm_eq_zero] using hc)]

/-- For self-adjoint `D`, Connes's extended Lip-seminorm is invariant under `star`. -/
@[simp] theorem connesLipENorm_star [NonUnitalNonAssocSemiring B] [Module ℂ B] [StarRing B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (b : B) :
    connesLipENorm π D hD.dense_domain (star b) = connesLipENorm π D hD.dense_domain b := by
  by_cases hb : D.IsOperatorLipschitz (π b)
  · have hsb : D.IsOperatorLipschitz (π (star b)) := map_star π b ▸ hb.star hD
    rw [connesLipENorm_of_isOperatorLipschitz π D hD.dense_domain hsb,
      connesLipENorm_of_isOperatorLipschitz π D hD.dense_domain hb]
    congr 1; apply NNReal.eq; simp only [coe_nnNorm]
    rw [LinearPMap.commutatorCLM_congr hD.dense_domain hsb (hb.star hD) (map_star π b),
      D.norm_commutatorCLM_star hD hb (hb.star hD)]
  · have hnsb : ¬D.IsOperatorLipschitz (π (star b)) := fun hsb ↦ hb <| by
      have hss := hsb.star hD; rwa [map_star, star_star] at hss
    rw [connesLipENorm_of_not_isOperatorLipschitz π D hD.dense_domain hnsb,
      connesLipENorm_of_not_isOperatorLipschitz π D hD.dense_domain hb]

/-- **Leibniz inequality** `L_{D, π}(a * b) ≤ ‖a‖ₑ * L_{D, π}(b) + L_{D, π}(a) * ‖b‖ₑ`. -/
theorem connesLipENorm_mul_le [NonUnitalCStarAlgebra B] (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) (hd : Dense (D.domain : Set H)) (a b : B) :
    connesLipENorm π D hd (a * b) ≤
      ‖a‖ₑ * connesLipENorm π D hd b + connesLipENorm π D hd a * ‖b‖ₑ := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp
  rcases eq_or_ne b 0 with rfl | hb0; · simp
  by_cases ha : D.IsOperatorLipschitz (π a); swap
  · rw [connesLipENorm_of_not_isOperatorLipschitz π D hd ha,
      ENNReal.top_mul (by simpa [eNorm_eq_zero] using hb0), add_top]; exact le_top
  by_cases hb : D.IsOperatorLipschitz (π b); swap
  · rw [connesLipENorm_of_not_isOperatorLipschitz π D hd hb,
      ENNReal.mul_top (by simpa [eNorm_eq_zero] using ha0), top_add]; exact le_top
  have hab : D.IsOperatorLipschitz (π (a * b)) := map_mul π a b ▸ ha.mul hb
  rw [connesLipENorm_of_isOperatorLipschitz π D hd hab,
    connesLipENorm_of_isOperatorLipschitz π D hd ha,
    connesLipENorm_of_isOperatorLipschitz π D hd hb]
  simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
  rw [LinearPMap.commutatorCLM_congr hd hab (ha.mul hb) (map_mul π a b),
    D.commutatorCLM_mul hd ha hb (ha.mul hb), add_comm (‖a‖₊ * _)]
  exact (nnNorm_add_le _ _).trans (add_le_add
    ((nnNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.nnNorm_apply_le π b) zero_le))
    ((nnNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.nnNorm_apply_le π a) zero_le)))

/-- Whenever `π b` intertwines `D` with itself, `L_{D, π}(b) = 0`. -/
theorem connesLipENorm_eq_zero_of_commute [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (hd : Dense (D.domain : Set H)) {b : B}
    (hc : D.Intertwines D (π b)) : connesLipENorm π D hd b = 0 := by
  have hb : D.IsOperatorLipschitz (π b) := LinearPMap.isOperatorLipschitz_iff.mpr
    ⟨hc.mem_domain, 0, le_rfl, fun x ↦ by rw [← hc.apply_eq x, sub_self, norm_zero, zero_mul]⟩
  rw [connesLipENorm_of_isOperatorLipschitz π D hd hb,
    D.commutatorCLM_eq_zero_of_intertwines hd hb hc]; simp
end ConnesLipENorm

section AntiunitaryConj
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- The bounded `ℂ`-linear operator `J T J⁻¹ : H →L[ℂ] H` for `J : H ≃ₗᵢ⋆[ℂ] H`. -/
@[expose] def SpectralTriple.antiunitaryConjCLM (J : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  J.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp J.symm.toLinearIsometry.toContinuousLinearMap)

/-- Evaluation formula `(J T J⁻¹) x = J (T (J⁻¹ x))` for `antiunitaryConjCLM`. -/
@[simp, grind =] theorem SpectralTriple.antiunitaryConjCLM_apply (J : H ≃ₗᵢ⋆[ℂ] H)
    (T : H →L[ℂ] H) (x : H) : SpectralTriple.antiunitaryConjCLM J T x = J (T (J.symm x)) := rfl

/-- Antiunitary conjugation preserves the operator norm of a bounded operator. -/
@[simp] theorem SpectralTriple.norm_antiunitaryConjCLM (J : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    ‖SpectralTriple.antiunitaryConjCLM J T‖ = ‖T‖ :=
  (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp J _).trans
    (T.opNorm_comp_linearIsometryEquiv J.symm)

/-- Antiunitary conjugation is multiplicative on bounded operators. -/
@[simp] theorem SpectralTriple.antiunitaryConjCLM_mul (J : H ≃ₗᵢ⋆[ℂ] H) (S₁ S₂ : H →L[ℂ] H) :
    SpectralTriple.antiunitaryConjCLM J (S₁ * S₂) =
      SpectralTriple.antiunitaryConjCLM J S₁ * SpectralTriple.antiunitaryConjCLM J S₂ := by
  ext x; simp [mul_apply_eq_comp]

/-- Antiunitary conjugation commutes with the Hilbert-space adjoint `star`. -/
@[simp] theorem SpectralTriple.star_antiunitaryConjCLM [CompleteSpace H] (J : H ≃ₗᵢ⋆[ℂ] H)
    (T : H →L[ℂ] H) : star (SpectralTriple.antiunitaryConjCLM J T) =
      SpectralTriple.antiunitaryConjCLM J (star T) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    SpectralTriple.antiunitaryConjCLM_apply, SpectralTriple.antiunitaryConjCLM_apply]
  calc ⟪J (T (J.symm x)), y⟫_ℂ = (starRingEnd ℂ) ⟪T (J.symm x), J.symm y⟫_ℂ := by
        conv_lhs => rw [← J.apply_symm_apply y]; exact J.toLinearIsometry.inner_map_map_eq_conj _ _
    _ = ⟪(star T) (J.symm y), J.symm x⟫_ℂ := by
        rw [inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
    _ = (starRingEnd ℂ) ⟪J ((star T) (J.symm y)), J (J.symm x)⟫_ℂ := by
        rw [← RCLike.conj_conj ⟪(star T) (J.symm y), J.symm x⟫_ℂ]
        exact congrArg (starRingEnd ℂ) (J.toLinearIsometry.inner_map_map_eq_conj _ _).symm
    _ = ⟪x, J ((star T) (J.symm y))⟫_ℂ := by rw [J.apply_symm_apply, inner_conj_symm]
end AntiunitaryConj

section SpectralTriples
variable (A : Type*) [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- An (odd) **spectral triple** `(A, H, D)` over a complex `⋆`-algebra `A` on `H`. -/
@[ext] structure SpectralTriple where
  /-- The bounded `⋆`-representation `π : A → B(H)` (not necessarily unital). -/
  rep : A →⋆ₙₐ[ℂ] H →L[ℂ] H
  /-- The unbounded Dirac operator `D : dom(D) ⊆ H → H`. -/
  dirac : H →ₗ.[ℂ] H
  /-- Self-adjointness of `dirac`. -/
  isSelfAdjoint_dirac : IsSelfAdjoint dirac
  /-- Every represented algebra element is `dirac`-Lipschitz. -/
  isOperatorLipschitz_rep (a : A) : dirac.IsOperatorLipschitz (rep a)
  /-- Local compactness of the resolvent: `π(a) (z I - D)⁻¹` is compact for every nonreal `z`. -/
  isCompactOperator_rep_mul_resolvent (a : A) {z : ℂ} (hz : z.im ≠ 0) :
    IsCompactOperator ⇑(rep a * dirac.resolvent z)

/-- An **even spectral triple** over `A` on `H` equips `SpectralTriple A H` with a grading `γ`. -/
@[ext] structure EvenSpectralTriple extends SpectralTriple A H where
  /-- The `ℤ/2`-grading operator `γ : H →L[ℂ] H`. -/
  grading : H →L[ℂ] H
  /-- Self-adjointness of `grading`. -/
  isSelfAdjoint_grading : IsSelfAdjoint grading
  /-- Involution property `γ * γ = 1`. -/
  grading_mul_grading : grading * grading = 1
  /-- Evenness of the representation: `γ` commutes with `rep a`. -/
  commute_grading_rep (a : A) : Commute grading (rep a)
  /-- Domain invariance `γ(dom D) ⊆ dom D`. -/
  grading_mem_domain (x : dirac.domain) : grading x ∈ dirac.domain
  /-- Oddness of `dirac`: `D (γ x) = -γ (D x)` on `dom D`. -/
  dirac_grading (x : dirac.domain) : dirac ⟨grading x, grading_mem_domain x⟩ = -grading (dirac x)
variable {A H}

namespace SpectralTriple
variable (S : SpectralTriple A H)
/-- A spectral triple is **compact** when `S.dirac` has compact resolvent. -/
@[expose] def IsCompact : Prop := S.dirac.HasCompactResolvent

/-- Characterization of `S.IsCompact` as `S.dirac.HasCompactResolvent`. -/
@[simp, grind =] theorem isCompact_iff : S.IsCompact ↔ S.dirac.HasCompactResolvent := Iff.rfl

/-- Constructor for a compact spectral triple from `D.HasCompactResolvent`. -/
@[expose] def ofHasCompactResolvent (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
    (hD : IsSelfAdjoint D) (hlip : ∀ a : A, D.IsOperatorLipschitz (π a))
    (hc : D.HasCompactResolvent) : SpectralTriple A H where
  rep := π; dirac := D; isSelfAdjoint_dirac := hD; isOperatorLipschitz_rep := hlip
  isCompactOperator_rep_mul_resolvent a {_z} hz :=
    (hc.isCompactOperator_resolvent (hD.mem_resolventSet_of_im_ne_zero hz)).mul_left (π a)

/-- The representation of `ofHasCompactResolvent π D hD hlip hc` is `π`. -/
@[simp] theorem ofHasCompactResolvent_rep (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
    (hD hlip hc) : (ofHasCompactResolvent π D hD hlip hc).rep = π := rfl

/-- The Dirac operator of `ofHasCompactResolvent π D hD hlip hc` is `D`. -/
@[simp] theorem ofHasCompactResolvent_dirac (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
    (hD hlip hc) : (ofHasCompactResolvent π D hD hlip hc).dirac = D := rfl

/-- `ofHasCompactResolvent` produces a compact spectral triple. -/
theorem isCompact_ofHasCompactResolvent (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
    (hD : IsSelfAdjoint D) (hlip : ∀ a : A, D.IsOperatorLipschitz (π a))
    (hc : D.HasCompactResolvent) : (ofHasCompactResolvent π D hD hlip hc).IsCompact := hc

/-- The domain of `S.dirac` is dense in `H`. -/
theorem dense_domain : Dense (S.dirac.domain : Set H) := S.isSelfAdjoint_dirac.dense_domain

/-- Every represented element `S.rep a` preserves `S.dirac.domain`. -/
theorem rep_mem_domain (a : A) (x : S.dirac.domain) : S.rep a x ∈ S.dirac.domain :=
  (S.isOperatorLipschitz_rep a).map_mem_domain x

/-- Mirror compactness condition: `(z I - D)⁻¹ π(a)` is compact for every `a` and `z.im ≠ 0`. -/
theorem isCompactOperator_resolvent_mul_rep {A' : Type*} [NonUnitalNonAssocSemiring A']
    [Module ℂ A'] [InvolutiveStar A'] (S' : SpectralTriple A' H) (a : A') {z : ℂ} (hz : z.im ≠ 0) :
    IsCompactOperator ⇑(S'.dirac.resolvent z * S'.rep a) := by
  have hcz : (starRingEnd ℂ z).im ≠ 0 := by simpa using hz
  have hst := (S'.isCompactOperator_rep_mul_resolvent (star a) hcz).star
  rwa [star_mul, map_star, star_star, ContinuousLinearMap.star_eq_adjoint,
    S'.isSelfAdjoint_dirac.adjoint_resolvent
      (S'.isSelfAdjoint_dirac.mem_resolventSet_of_im_ne_zero (hcz : RCLike.im _ ≠ 0)),
    RCLike.conj_conj] at hst

/-- The bounded extended commutator `[D, π(a)]_ext : H →L[ℂ] H` of a spectral triple. -/
@[expose] def commutator (a : A) : H →L[ℂ] H :=
  S.dirac.commutatorCLM S.dense_domain (S.isOperatorLipschitz_rep a)

/-- Definitional unfolding of `S.commutator a` as `S.dirac.commutatorCLM`. -/
theorem commutator_def (a : A) :
    S.commutator a = S.dirac.commutatorCLM S.dense_domain (S.isOperatorLipschitz_rep a) := rfl

/-- On `x : S.dirac.domain`, `S.commutator a` acts by `D (π a x) - π a (D x)`. -/
@[simp, grind =] theorem apply_commutator_domain (a : A) (x : S.dirac.domain) :
    S.commutator a (x : H) = S.dirac ⟨S.rep a x, S.rep_mem_domain a x⟩ - S.rep a (S.dirac x) :=
  S.dirac.commutatorCLM_apply_coe S.dense_domain (S.isOperatorLipschitz_rep a) x

/-- The commutator `S.commutator 0` vanishes. -/
@[simp] theorem commutator_zero : S.commutator 0 = 0 := by
  rw [commutator_def, LinearPMap.commutatorCLM_congr S.dense_domain _
    (LinearPMap.IsOperatorLipschitz.zero S.dirac) (map_zero S.rep), S.dirac.commutatorCLM_zero]

/-- Additivity of `S.commutator`: `[D, π(a + b)]_ext = [D, π(a)]_ext + [D, π(b)]_ext`. -/
@[simp] theorem commutator_add (a b : A) :
    S.commutator (a + b) = S.commutator a + S.commutator b := by
  rw [commutator_def, LinearPMap.commutatorCLM_congr S.dense_domain _
    ((S.isOperatorLipschitz_rep a).add (S.isOperatorLipschitz_rep b)) (map_add S.rep a b),
    S.dirac.commutatorCLM_add]; rfl

/-- Complex scalar homogeneity of `S.commutator`: `[D, π(c • a)]_ext = c • [D, π(a)]_ext`. -/
@[simp] theorem commutator_smul {A' : Type*} [NonUnitalNonAssocRing A'] [Module ℂ A']
    [Star A'] (S' : SpectralTriple A' H) (c : ℂ) (a : A') :
    S'.commutator (c • a) = c • S'.commutator a := by
  rw [commutator_def, LinearPMap.commutatorCLM_congr S'.dense_domain _
    ((S'.isOperatorLipschitz_rep a).smul c) (map_smul S'.rep c a), S'.dirac.commutatorCLM_smul]; rfl

/-- Leibniz rule for `S.commutator`:
`[D, π(a * b)]_ext = [D, π(a)]_ext π(b) + π(a) [D, π(b)]_ext`. -/
@[simp] theorem commutator_mul (a b : A) :
    S.commutator (a * b) = S.commutator a * S.rep b + S.rep a * S.commutator b := by
  rw [commutator_def, LinearPMap.commutatorCLM_congr S.dense_domain _
    ((S.isOperatorLipschitz_rep a).mul (S.isOperatorLipschitz_rep b)) (map_mul S.rep a b),
    S.dirac.commutatorCLM_mul]; rfl

/-- Adjoint rule for `S.commutator`: `[D, π(star a)]_ext = -star [D, π(a)]_ext`. -/
@[simp] theorem commutator_star (a : A) : S.commutator (star a) = -star (S.commutator a) := by
  rw [commutator_def, LinearPMap.commutatorCLM_congr S.dense_domain _
    ((S.isOperatorLipschitz_rep a).star S.isSelfAdjoint_dirac) (map_star S.rep a),
    S.dirac.commutatorCLM_star S.isSelfAdjoint_dirac (S.isOperatorLipschitz_rep a)]; rfl

/-- Connes's submodule of differential one-forms `Ω¹_D(A) = span_ℂ {π(a) [D, π(b)]_ext}`. -/
@[expose] def oneForms {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A'] [Star A']
    (S' : SpectralTriple A' H) : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ {ω : H →L[ℂ] H | ∃ a b : A', ω = S'.rep a * S'.commutator b}

/-- Generators `π(a) [D, π(b)]_ext` belong to `S'.oneForms`. -/
theorem rep_mul_commutator_mem_oneForms {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A'] [Star A']
    (S' : SpectralTriple A' H) (a b : A') : S'.rep a * S'.commutator b ∈ S'.oneForms :=
  Submodule.subset_span ⟨a, b, rfl⟩

/-- Left `π(A)`-module closure of `Ω¹_D(A)`. -/
theorem mul_mem_oneForms_left {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A'] [Star A']
    (S' : SpectralTriple A' H) (x : A') {ω : H →L[ℂ] H}
    (hω : ω ∈ S'.oneForms) : S'.rep x * ω ∈ S'.oneForms := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S'.oneForms.add_mem hu hv)
    (fun c u _ hu ↦ by rw [mul_smul_comm]; exact S'.oneForms.smul_mem c hu) hω
  rintro _ ⟨a, b, rfl⟩; rw [← mul_assoc, ← map_mul]; exact S'.rep_mul_commutator_mem_oneForms _ b

/-- Right `π(A)`-module closure of `Ω¹_D(A)` via the Leibniz identity. -/
theorem mul_mem_oneForms_right {A' : Type*} [NonUnitalRing A'] [Module ℂ A'] [Star A']
    (S' : SpectralTriple A' H) (x : A') {ω : H →L[ℂ] H} (hω : ω ∈ S'.oneForms) :
    ω * S'.rep x ∈ S'.oneForms := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [add_mul]; exact S'.oneForms.add_mem hu hv)
    (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact S'.oneForms.smul_mem c hu) hω
  rintro _ ⟨a, b, rfl⟩; rw [show S'.rep a * S'.commutator b * S'.rep x =
      S'.rep a * S'.commutator (b * x) - S'.rep (a * b) * S'.commutator x by
    rw [S'.commutator_mul b x, map_mul, mul_add]; simp only [mul_assoc]; abel]
  exact S'.oneForms.sub_mem (S'.rep_mul_commutator_mem_oneForms _ _)
    (S'.rep_mul_commutator_mem_oneForms _ _)

section Conj
variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
/-- **Unitary conjugation** of a spectral triple along `U : H ≃ₗᵢ[ℂ] H'`. -/
@[expose] def conj (U : H ≃ₗᵢ[ℂ] H') : SpectralTriple A H' where
  rep := (NonUnitalStarAlgHom.ofClass U.conjStarAlgEquiv).comp S.rep
  dirac := LinearPMap.unitaryConj U S.dirac
  isSelfAdjoint_dirac := LinearPMap.isSelfAdjoint_unitaryConj S.isSelfAdjoint_dirac
  isOperatorLipschitz_rep a := (S.isOperatorLipschitz_rep a).unitaryConj U
  isCompactOperator_rep_mul_resolvent a {z} hz := by
    rw [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass,
      LinearPMap.resolvent_unitaryConj_eq_conjStarAlgEquiv U
        (S.isSelfAdjoint_dirac.mem_resolventSet_of_im_ne_zero (z := z) hz), ← map_mul]
    exact (S.isCompactOperator_rep_mul_resolvent a hz).conjStarAlgEquiv U

/-- The representation of `S.conj U` is `S.rep` conjugated by `U.conjStarAlgEquiv`. -/
@[simp] theorem conj_rep_apply (U : H ≃ₗᵢ[ℂ] H') (a : A) :
    (S.conj U).rep a = U.conjStarAlgEquiv (S.rep a) := rfl

/-- The Dirac operator of `S.conj U` is `LinearPMap.unitaryConj U S.dirac`. -/
@[simp] theorem conj_dirac (U : H ≃ₗᵢ[ℂ] H') :
    (S.conj U).dirac = LinearPMap.unitaryConj U S.dirac := rfl

/-- Unitary conjugation preserves compactness of a spectral triple. -/
theorem isCompact_conj_iff (U : H ≃ₗᵢ[ℂ] H') : (S.conj U).IsCompact ↔ S.IsCompact := by
  rw [isCompact_iff, isCompact_iff, conj_dirac,
    (LinearPMap.isSelfAdjoint_unitaryConj S.isSelfAdjoint_dirac)
      |>.hasCompactResolvent_iff_isCompactOperator_resolvent (z := I) (by simp),
    S.isSelfAdjoint_dirac.hasCompactResolvent_iff_isCompactOperator_resolvent (z := I) (by simp),
    LinearPMap.resolvent_unitaryConj_eq_conjStarAlgEquiv U
      S.isSelfAdjoint_dirac.I_mem_resolventSet]
  refine ⟨fun h ↦ ?_, fun h ↦ h.conjStarAlgEquiv U⟩; have h' := h.conjStarAlgEquiv U.symm
  rwa [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply] at h'
end Conj

/-- **Bounded self-adjoint perturbation** `(V : H →ₗ[ℂ] H) +ᵥ S.dirac` of a spectral triple. -/
@[expose] def perturb (V : H →L[ℂ] H) (hV : IsSelfAdjoint V) : SpectralTriple A H where
  rep := S.rep; dirac := (V : H →ₗ[ℂ] H) +ᵥ S.dirac
  isSelfAdjoint_dirac := LinearPMap.isSelfAdjoint_perturb_bounded S.isSelfAdjoint_dirac hV
  isOperatorLipschitz_rep a := (S.isOperatorLipschitz_rep a).vadd V
  isCompactOperator_rep_mul_resolvent a {z} hz := by
    have hD' := LinearPMap.isSelfAdjoint_perturb_bounded S.isSelfAdjoint_dirac hV
    rw [LinearPMap.resolvent_vadd_eq_resolvent_mul V
        (S.isSelfAdjoint_dirac.mem_resolventSet_of_im_ne_zero (z := z) hz)
        (hD'.mem_resolventSet_of_im_ne_zero (z := z) hz), ← mul_assoc]
    exact (S.isCompactOperator_rep_mul_resolvent a hz).mul_right _

/-- Bounded perturbation leaves the representation `S.rep` unchanged. -/
@[simp] theorem perturb_rep (V : H →L[ℂ] H) (hV) : (S.perturb V hV).rep = S.rep := rfl

/-- The Dirac operator of `S.perturb V hV` is `(V : H →ₗ[ℂ] H) +ᵥ S.dirac`. -/
@[simp] theorem perturb_dirac (V : H →L[ℂ] H) (hV) :
    (S.perturb V hV).dirac = (V : H →ₗ[ℂ] H) +ᵥ S.dirac := rfl

/-- The commutator of `S.perturb V hV` adds `V * S.rep a - S.rep a * V` to `S.commutator a`. -/
@[simp] theorem perturb_commutator (V : H →L[ℂ] H) (hV : IsSelfAdjoint V) (a : A) :
    (S.perturb V hV).commutator a = S.commutator a + (V * S.rep a - S.rep a * V) :=
  LinearPMap.commutatorCLM_vadd V S.dense_domain (S.isOperatorLipschitz_rep a) _

/-- Compactness of a spectral triple is preserved under bounded self-adjoint perturbations. -/
theorem IsCompact.perturb {S : SpectralTriple A H} (hS : S.IsCompact) (V : H →L[ℂ] H)
    (hV : IsSelfAdjoint V) : (S.perturb V hV).IsCompact := by
  have hD' := LinearPMap.isSelfAdjoint_perturb_bounded S.isSelfAdjoint_dirac hV
  rw [isCompact_iff, perturb_dirac,
    hD'.hasCompactResolvent_iff_isCompactOperator_resolvent (z := I) (by simp),
    LinearPMap.resolvent_vadd_eq_resolvent_mul V
      S.isSelfAdjoint_dirac.I_mem_resolventSet hD'.I_mem_resolventSet]
  exact (hS.isCompactOperator_resolvent S.isSelfAdjoint_dirac.I_mem_resolventSet).mul_right _

/-- Finite-dimensional constructor for a compact spectral triple on domain `⊤`. -/
@[expose] def ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (D₀ : H →L[ℂ] H) (hD₀ : IsSelfAdjoint D₀) : SpectralTriple A H :=
  ofHasCompactResolvent π ((D₀ : H →ₗ[ℂ] H).toPMap ⊤) (LinearPMap.isSelfAdjoint_toPMap_top hD₀)
    (fun a ↦ LinearPMap.IsOperatorLipschitz.toPMap_top D₀ (π a))
    (.of_isCompactOperator_resolvent (LinearPMap.isSelfAdjoint_toPMap_top hD₀).I_mem_resolventSet
      (isCompactOperator_of_locallyCompactSpace_dom _))

/-- The representation of `ofFiniteDimensional π D₀ hD₀` is `π`. -/
@[simp] theorem ofFiniteDimensional_rep [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (D₀ : H →L[ℂ] H) (hD₀) : (ofFiniteDimensional π D₀ hD₀).rep = π := rfl

/-- The Dirac operator of `ofFiniteDimensional π D₀ hD₀` is `(D₀ : H →ₗ[ℂ] H).toPMap ⊤`. -/
@[simp] theorem ofFiniteDimensional_dirac [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (D₀ : H →L[ℂ] H) (hD₀) : (ofFiniteDimensional π D₀ hD₀).dirac = (D₀ : H →ₗ[ℂ] H).toPMap ⊤ :=
  rfl

/-- `ofFiniteDimensional` produces a compact spectral triple. -/
theorem isCompact_ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (D₀ : H →L[ℂ] H) (hD₀ : IsSelfAdjoint D₀) : (ofFiniteDimensional π D₀ hD₀).IsCompact :=
  .of_isCompactOperator_resolvent (LinearPMap.isSelfAdjoint_toPMap_top hD₀).I_mem_resolventSet
    (isCompactOperator_of_locallyCompactSpace_dom _)
end SpectralTriple

namespace EvenSpectralTriple
variable (E : EvenSpectralTriple A H)
/-- The grading operator of an even spectral triple satisfies `star E.grading = E.grading`. -/
@[simp] theorem star_grading : star E.grading = E.grading := E.isSelfAdjoint_grading.star_eq

section Conj
variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
/-- **Unitary conjugation** of an even spectral triple along `U : H ≃ₗᵢ[ℂ] H'`. -/
@[expose] def conj (U : H ≃ₗᵢ[ℂ] H') : EvenSpectralTriple A H' where
  toSpectralTriple := E.toSpectralTriple.conj U; grading := U.conjStarAlgEquiv E.grading
  isSelfAdjoint_grading := E.isSelfAdjoint_grading.map U.conjStarAlgEquiv
  grading_mul_grading := by rw [← map_mul, E.grading_mul_grading, map_one]
  commute_grading_rep a := (E.commute_grading_rep a).map U.conjStarAlgEquiv
  grading_mem_domain x := by
    change U.conjStarAlgEquiv E.grading x ∈ (LinearPMap.unitaryConj U E.dirac).domain
    rw [LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]
    exact E.grading_mem_domain ⟨U.symm x, (LinearPMap.mem_unitaryConj_domain_iff).mp x.2⟩
  dirac_grading := fun ⟨x, hx⟩ ↦ by
    let y : E.dirac.domain := ⟨U.symm x, (LinearPMap.mem_unitaryConj_domain_iff).mp hx⟩
    have hxdom : U.conjStarAlgEquiv E.grading x ∈ (LinearPMap.unitaryConj U E.dirac).domain := by
      rw [LinearPMap.mem_unitaryConj_domain_iff,
        LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]
      exact E.grading_mem_domain y
    change LinearPMap.unitaryConj U E.dirac ⟨U.conjStarAlgEquiv E.grading x, hxdom⟩ =
      -(U.conjStarAlgEquiv E.grading) (LinearPMap.unitaryConj U E.dirac ⟨x, hx⟩)
    rw [LinearPMap.unitaryConj_apply,
      show (⟨U.symm (U.conjStarAlgEquiv E.grading x), _⟩ : E.dirac.domain) =
        ⟨E.grading y, E.grading_mem_domain y⟩ from Subtype.ext (by simp [y]),
      LinearPMap.unitaryConj_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      U.symm_apply_apply, E.dirac_grading y, map_neg]

/-- The underlying spectral triple of `E.conj U` is `E.toSpectralTriple.conj U`. -/
@[simp] theorem conj_toSpectralTriple (U : H ≃ₗᵢ[ℂ] H') :
    (E.conj U).toSpectralTriple = E.toSpectralTriple.conj U := rfl

/-- The grading operator of `E.conj U` is `U.conjStarAlgEquiv E.grading`. -/
@[simp] theorem conj_grading (U : H ≃ₗᵢ[ℂ] H') :
    (E.conj U).grading = U.conjStarAlgEquiv E.grading := rfl
end Conj

/-- **Bounded odd self-adjoint perturbation** of an even spectral triple. -/
@[expose] def perturb (V : H →L[ℂ] H) (hV : IsSelfAdjoint V)
    (hγV : E.grading * V = -(V * E.grading)) : EvenSpectralTriple A H where
  toSpectralTriple := E.toSpectralTriple.perturb V hV; grading := E.grading
  isSelfAdjoint_grading := E.isSelfAdjoint_grading
  grading_mul_grading := E.grading_mul_grading; commute_grading_rep := E.commute_grading_rep
  grading_mem_domain := fun ⟨x, hx⟩ ↦ E.grading_mem_domain ⟨x, hx⟩
  dirac_grading := fun ⟨x, hx⟩ ↦ by
    let y : E.dirac.domain := ⟨x, hx⟩
    change ((V : H →ₗ[ℂ] H) +ᵥ E.dirac) ⟨E.grading y, E.grading_mem_domain y⟩ =
      -E.grading (((V : H →ₗ[ℂ] H) +ᵥ E.dirac) y)
    rw [LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) E.dirac ⟨E.grading y, E.grading_mem_domain y⟩,
      LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) E.dirac y, E.dirac_grading y, E.grading.map_add,
      neg_add]; simp only [ContinuousLinearMap.coe_coe]
    have h := congrArg (fun L : H →L[ℂ] H ↦ L y) hγV
    simp only [_root_.neg_apply, mul_apply_eq_comp] at h; rw [neg_eq_iff_eq_neg.mp h.symm]

/-- The underlying spectral triple of `E.perturb V hV hγV` is `E.toSpectralTriple.perturb V hV`. -/
@[simp] theorem perturb_toSpectralTriple (V : H →L[ℂ] H) (hV hγV) :
    (E.perturb V hV hγV).toSpectralTriple = E.toSpectralTriple.perturb V hV := rfl

/-- Bounded odd perturbation leaves the grading operator `E.grading` unchanged. -/
@[simp] theorem perturb_grading (V : H →L[ℂ] H) (hV hγV) :
    (E.perturb V hV hγV).grading = E.grading := rfl

/-- Finite-dimensional constructor for an even spectral triple. -/
@[expose] def ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (D₀ : H →L[ℂ] H) (hD₀ : IsSelfAdjoint D₀) (γ : H →L[ℂ] H) (hγ : IsSelfAdjoint γ)
    (hγγ : γ * γ = 1) (hγπ : ∀ a, Commute γ (π a)) (hγD : γ * D₀ = -(D₀ * γ)) :
    EvenSpectralTriple A H where
  toSpectralTriple := SpectralTriple.ofFiniteDimensional π D₀ hD₀; grading := γ
  isSelfAdjoint_grading := hγ; grading_mul_grading := hγγ; commute_grading_rep := hγπ
  grading_mem_domain _ := Submodule.mem_top
  dirac_grading := fun ⟨x, _⟩ ↦ by
    have h := congrArg (fun L : H →L[ℂ] H ↦ L x) hγD
    simp only [_root_.neg_apply, mul_apply_eq_comp] at h; exact neg_eq_iff_eq_neg.mp h.symm

/-- The underlying spectral triple of `EvenSpectralTriple.ofFiniteDimensional` is
`SpectralTriple.ofFiniteDimensional π D₀ hD₀`. -/
@[simp] theorem ofFiniteDimensional_toSpectralTriple [FiniteDimensional ℂ H]
    (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H) (D₀ : H →L[ℂ] H) (hD₀) (γ : H →L[ℂ] H) (hγ hγγ hγπ hγD) :
    (ofFiniteDimensional π D₀ hD₀ γ hγ hγγ hγπ hγD).toSpectralTriple =
      SpectralTriple.ofFiniteDimensional π D₀ hD₀ := rfl

/-- The grading operator of `EvenSpectralTriple.ofFiniteDimensional` is `γ`. -/
@[simp] theorem ofFiniteDimensional_grading [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (D₀ : H →L[ℂ] H) (hD₀) (γ : H →L[ℂ] H) (hγ hγγ hγπ hγD) :
    (ofFiniteDimensional π D₀ hD₀ γ hγ hγγ hγπ hγD).grading = γ := rfl
end EvenSpectralTriple

namespace SpectralTriple
/-- A **real structure** of KO-dimension signs `(ε, ε') ∈ {-1, 1}²` on `S : SpectralTriple A H`. -/
structure RealStructure (S : SpectralTriple A H) (ε ε' : ℤ) where
  /-- The antiunitary charge-conjugation operator `J : H ≃ₗᵢ⋆[ℂ] H`. -/
  conj : H ≃ₗᵢ⋆[ℂ] H
  /-- Sign normalization `ε² = 1`. -/
  eps_sq : ε ^ 2 = 1
  /-- Sign normalization `ε'² = 1`. -/
  epsPrime_sq : ε' ^ 2 = 1
  /-- Involution-up-to-sign `J (J x) = ε • x`. -/
  conj_conj (x : H) : conj (conj x) = ε • x
  /-- Domain invariance `J(dom D) ⊆ dom D`. -/
  conj_mem_domain (x : S.dirac.domain) : conj x ∈ S.dirac.domain
  /-- Commutation / anticommutation `D (J x) = ε' • J (D x)` on `dom D`. -/
  dirac_conj (x : S.dirac.domain) : S.dirac ⟨conj x, conj_mem_domain x⟩ = ε' • conj (S.dirac x)
  /-- Zeroth-order condition: `π(a)` commutes with `π°(b) = J π(b^*) J⁻¹`. -/
  commute_rep_oppRep (a b : A) : Commute (S.rep a) (antiunitaryConjCLM conj (S.rep (star b)))
  /-- First-order condition: `[D, π(a)]_ext` commutes with `π°(b) = J π(b^*) J⁻¹`. -/
  commute_commutator_oppRep (a b : A) :
    Commute (S.commutator a) (antiunitaryConjCLM conj (S.rep (star b)))

namespace RealStructure
variable {S : SpectralTriple A H} {ε ε' : ℤ} (R : S.RealStructure ε ε')
/-- The opposite representation map `π°(b) := J π(b^*) J⁻¹ : H →L[ℂ] H`. -/
@[expose] def oppRep (b : A) : H →L[ℂ] H := antiunitaryConjCLM R.conj (S.rep (star b))

/-- Definitional unfolding of `R.oppRep b` as `antiunitaryConjCLM R.conj (S.rep (star b))`. -/
theorem oppRep_def (b : A) : R.oppRep b = antiunitaryConjCLM R.conj (S.rep (star b)) := rfl

/-- Evaluation formula `R.oppRep b x = R.conj (S.rep (star b) (R.conj.symm x))`. -/
@[simp, grind =] theorem oppRep_apply (b : A) (x : H) :
    R.oppRep b x = R.conj (S.rep (star b) (R.conj.symm x)) := rfl

/-- Explicit inverse formula `J⁻¹ x = ε • J x` from `J² = ε I` and `ε² = 1`. -/
theorem conj_symm_apply (x : H) : R.conj.symm x = ε • R.conj x :=
  R.conj.symm_apply_eq.mpr <| by rw [map_zsmul, R.conj_conj, smul_smul, ← sq, R.eps_sq, one_smul]

/-- `J⁻¹` preserves `S.dirac.domain`. -/
theorem conj_symm_mem_domain (x : S.dirac.domain) : R.conj.symm x ∈ S.dirac.domain := by
  rw [R.conj_symm_apply, ← Int.cast_smul_eq_zsmul ℂ]
  exact S.dirac.domain.smul_mem (ε : ℂ) (R.conj_mem_domain x)

/-- `D (J⁻¹ x) = ε' • J⁻¹ (D x)` on `S.dirac.domain`. -/
theorem dirac_conj_symm (x : S.dirac.domain) :
    S.dirac ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩ = ε' • R.conj.symm (S.dirac x) := by
  rw [show (⟨R.conj.symm x, R.conj_symm_mem_domain x⟩ : S.dirac.domain) =
      (ε : ℂ) • ⟨R.conj x, R.conj_mem_domain x⟩ from
      Subtype.ext (by simp [R.conj_symm_apply, Int.cast_smul_eq_zsmul ℂ]),
    S.dirac.map_smul, R.dirac_conj x, R.conj_symm_apply, ← Int.cast_smul_eq_zsmul ℂ ε',
    ← Int.cast_smul_eq_zsmul ℂ ε, ← Int.cast_smul_eq_zsmul ℂ ε', smul_comm]

/-- The opposite representation sends `0` to `0`. -/
@[simp] theorem oppRep_zero {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module ℂ A']
    [StarAddMonoid A'] {S' : SpectralTriple A' H} (R' : S'.RealStructure ε ε') :
    R'.oppRep 0 = 0 := by ext x; simp

/-- Additivity of the opposite representation `R'.oppRep`. -/
@[simp] theorem oppRep_add {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module ℂ A']
    [StarAddMonoid A'] {S' : SpectralTriple A' H} (R' : S'.RealStructure ε ε') (a b : A') :
    R'.oppRep (a + b) = R'.oppRep a + R'.oppRep b := by ext x; simp

/-- Anti-multiplicativity of the opposite representation: `π°(a * b) = π°(b) * π°(a)`. -/
@[simp] theorem oppRep_mul {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module ℂ A'] [StarRing A']
    {S' : SpectralTriple A' H} (R' : S'.RealStructure ε ε') (a b : A') :
    R'.oppRep (a * b) = R'.oppRep b * R'.oppRep a := by
  rw [oppRep_def, star_mul, map_mul, antiunitaryConjCLM_mul, ← oppRep_def, ← oppRep_def]

/-- The opposite representation commutes with `star`: `π°(star b) = star (π°(b))`. -/
@[simp] theorem oppRep_star {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module ℂ A']
    [InvolutiveStar A'] {S' : SpectralTriple A' H} (R' : S'.RealStructure ε ε') (b : A') :
    R'.oppRep (star b) = star (R'.oppRep b) := by
  rw [oppRep_def, oppRep_def, star_antiunitaryConjCLM, ← map_star, star_star]

/-- Bundled `⋆`-representation `Aᵐᵒᵖ →⋆ₙₐ[ℂ] H →L[ℂ] H` of the opposite `⋆`-algebra `Aᵐᵒᵖ`. -/
@[expose] def oppNonUnitalStarAlgHom {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A']
    [StarRing A'] [StarModule ℂ A'] {S' : SpectralTriple A' H} (R' : S'.RealStructure ε ε') :
    A'ᵐᵒᵖ →⋆ₙₐ[ℂ] H →L[ℂ] H where
  toFun b := R'.oppRep b.unop; map_zero' := R'.oppRep_zero
  map_add' a b := R'.oppRep_add a.unop b.unop; map_mul' a b := R'.oppRep_mul b.unop a.unop
  map_star' b := R'.oppRep_star b.unop
  map_smul' c b := by
    ext x; rw [oppRep_apply, MulOpposite.unop_smul, star_smul, map_smul, _root_.smul_apply,
      map_smulₛₗ, Complex.star_def, RCLike.conj_conj, MonoidHom.id_apply, _root_.smul_apply,
      oppRep_apply]

/-- Evaluating `R'.oppNonUnitalStarAlgHom` at `b : A'ᵐᵒᵖ` yields `R'.oppRep b.unop`. -/
@[simp] theorem oppNonUnitalStarAlgHom_apply {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A']
    [StarRing A'] [StarModule ℂ A'] {S' : SpectralTriple A' H} (R' : S'.RealStructure ε ε')
    (b : A'ᵐᵒᵖ) : R'.oppNonUnitalStarAlgHom b = R'.oppRep b.unop := rfl

private theorem dirac_oppRep_sub (b : A)
    (hdom : ∀ x : S.dirac.domain, R.oppRep b x ∈ S.dirac.domain) (x : S.dirac.domain) :
    S.dirac ⟨R.oppRep b x, hdom x⟩ - R.oppRep b (S.dirac x) =
      (ε' • antiunitaryConjCLM R.conj (S.commutator (star b))) x := by
  set y : S.dirac.domain := ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩
  have hds : R.conj.symm (S.dirac x) = ε' • S.dirac y := by
    have hm := congrArg (fun v : H ↦ ε' • v) (R.dirac_conj_symm x)
    rw [smul_smul, ← sq, R.epsPrime_sq, one_smul] at hm; exact hm.symm
  have h1 := R.dirac_conj ⟨S.rep (star b) y, S.rep_mem_domain (star b) y⟩
  change S.dirac ⟨R.oppRep b x, hdom x⟩ = _ at h1
  rw [h1, oppRep_apply, hds, map_zsmul, map_zsmul, ← smul_sub, ← map_sub,
    ← S.apply_commutator_domain (star b) y]; rfl

/-- Every opposite-algebra operator `R.oppRep b = J π(b^*) J⁻¹` is `S.dirac`-Lipschitz. -/
theorem isOperatorLipschitz_oppRep (b : A) : S.dirac.IsOperatorLipschitz (R.oppRep b) := by
  have hdom (x : S.dirac.domain) : R.oppRep b x ∈ S.dirac.domain :=
    R.conj_mem_domain ⟨S.rep (star b) (R.conj.symm x),
      S.rep_mem_domain (star b) ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩⟩
  set K : H →L[ℂ] H := ε' • antiunitaryConjCLM R.conj (S.commutator (star b))
  exact LinearPMap.isOperatorLipschitz_iff.mpr
    ⟨hdom, ‖K‖, norm_nonneg _, fun x ↦ R.dirac_oppRep_sub b hdom x ▸ K.le_opNorm x⟩

/-- Exact commutator formula `[D, π°(b)]_ext = ε' • J [D, π(b^*)]_ext J⁻¹`. -/
theorem commutatorCLM_oppRep (b : A) (h : S.dirac.IsOperatorLipschitz (R.oppRep b)) :
    S.dirac.commutatorCLM S.dense_domain h =
      ε' • antiunitaryConjCLM R.conj (S.commutator (star b)) :=
  S.dirac.commutatorCLM_unique S.dense_domain h fun x ↦
    (R.dirac_oppRep_sub b h.map_mem_domain x).symm

/-- The extended commutator with `R'.oppRep b` has the same operator norm as `S'.commutator b`. -/
@[simp] theorem norm_commutatorCLM_oppRep {A' : Type*} [NonUnitalNonAssocSemiring A'] [Module ℂ A']
    [InvolutiveStar A'] {S' : SpectralTriple A' H} (R' : S'.RealStructure ε ε') (b : A')
    (h : S'.dirac.IsOperatorLipschitz (R'.oppRep b)) :
    ‖S'.dirac.commutatorCLM S'.dense_domain h‖ = ‖S'.commutator b‖ := by
  have heps : ‖(ε' : ℂ)‖ = 1 := by
    have hsq : |(ε' : ℝ)| ^ 2 = 1 ^ 2 := by rw [sq_abs, one_pow]; exact_mod_cast R'.epsPrime_sq
    simpa [Complex.norm_intCast] using (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
  rw [R'.commutatorCLM_oppRep b h, ← Int.cast_smul_eq_zsmul ℂ, norm_smul, heps, one_mul,
    norm_antiunitaryConjCLM, S'.commutator_star, norm_neg, norm_star]

/-- **Symmetric first-order condition**: `[[D, π°(b)]_ext, π(a)] = 0` for all `a, b : A`. -/
theorem commute_commutatorCLM_oppRep_rep (a b : A)
    (hb : S.dirac.IsOperatorLipschitz (R.oppRep b)) :
    Commute (S.dirac.commutatorCLM S.dense_domain hb) (S.rep a) := by
  have ha := S.isOperatorLipschitz_rep a; have hdiff := (ha.mul hb).sub (hb.mul ha)
  have hcomm0 : S.dirac.commutatorCLM S.dense_domain hdiff = 0 := by
    rw [LinearPMap.commutatorCLM_congr S.dense_domain hdiff
      (LinearPMap.IsOperatorLipschitz.zero S.dirac)
      (sub_eq_zero.mpr (R.commute_rep_oppRep a b)), S.dirac.commutatorCLM_zero]
  rw [S.dirac.commutatorCLM_sub S.dense_domain (ha.mul hb) (hb.mul ha) hdiff,
    S.dirac.commutatorCLM_mul S.dense_domain ha hb (ha.mul hb),
    S.dirac.commutatorCLM_mul S.dense_domain hb ha (hb.mul ha)] at hcomm0
  have hfirst : S.dirac.commutatorCLM S.dense_domain ha * R.oppRep b =
      R.oppRep b * S.dirac.commutatorCLM S.dense_domain ha := R.commute_commutator_oppRep a b
  refine (sub_eq_zero.mp ?_).symm
  calc S.rep a * S.dirac.commutatorCLM S.dense_domain hb -
          S.dirac.commutatorCLM S.dense_domain hb * S.rep a
      = (S.dirac.commutatorCLM S.dense_domain ha * R.oppRep b +
          S.rep a * S.dirac.commutatorCLM S.dense_domain hb) -
        (S.dirac.commutatorCLM S.dense_domain hb * S.rep a +
          R.oppRep b * S.dirac.commutatorCLM S.dense_domain ha) := by rw [hfirst]; abel
    _ = 0 := hcomm0

/-- Every differential one-form `ω ∈ Ω¹_D(A)` commutes with every `R.oppRep c` (`c : A`). -/
theorem commute_oneForms_oppRep {A' : Type*} [NonUnitalSemiring A'] [Module ℂ A'] [Star A']
    {S' : SpectralTriple A' H} (R' : S'.RealStructure ε ε') {ω : H →L[ℂ] H}
    (hω : ω ∈ S'.oneForms) (c : A') : Commute ω (R'.oppRep c) := by
  refine Submodule.span_induction ?_ (Commute.zero_left _)
    (fun u v _ _ hu hv ↦ hu.add_left hv) (fun z u _ hu ↦ hu.smul_left z) hω
  rintro _ ⟨a, b, rfl⟩
  exact (R'.commute_rep_oppRep a c).mul_left (R'.commute_commutator_oppRep b c)
end RealStructure
end SpectralTriple
end SpectralTriples

section Witnesses
private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private def quatEquiv : E2 ≃ₗᵢ⋆[ℂ] E2 :=
  LinearIsometryEquiv.ofSurjective stdQuaternionicStructure fun z ↦
    ⟨-stdQuaternionicStructure z, by simp⟩

/-- **Positive witness**: `EuclideanSpace ℂ (Fin 2)` carries a compact even spectral triple over
`ℂ` with nontrivial grading `γ ≠ 1` and a real structure of signs `(-1, -1)`. -/
theorem exists_evenSpectralTriple_realStructure_fin_two :
    ∃ (E : EvenSpectralTriple ℂ (EuclideanSpace ℂ (Fin 2)))
      (_ : E.toSpectralTriple.RealStructure (-1) (-1)),
      E.toSpectralTriple.IsCompact ∧ E.grading ≠ 1 := by
  let π := (StarAlgHom.ofId ℂ (E2 →L[ℂ] E2)).toNonUnitalStarAlgHom
  let toCLM : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] E2 →L[ℂ] E2 := Matrix.toEuclideanCLM
  let σX : E2 →L[ℂ] E2 := toCLM (pauli ![1, 0, 0])
  let σZ : E2 →L[ℂ] E2 := toCLM (pauli ![0, 0, 1])
  have hX : IsSelfAdjoint σX := IsSelfAdjoint.map toCLM (isHermitian_pauli ![1, 0, 0])
  have hZ : IsSelfAdjoint σZ := IsSelfAdjoint.map toCLM (isHermitian_pauli ![0, 0, 1])
  let E := EvenSpectralTriple.ofFiniteDimensional π σX hX σZ hZ
    (by rw [← map_mul, pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three])
    (fun a ↦ (Algebra.commutes a σZ).symm)
    (by
      rw [← map_mul toCLM, ← map_mul toCLM, ← map_neg toCLM]; congr 1
      rw [pauli_mul_pauli, pauli_mul_pauli, ← cross_anticomm, map_neg]
      simp [dotProduct, Fin.sum_univ_three])
  have hopp (b : ℂ) : SpectralTriple.antiunitaryConjCLM quatEquiv (E.rep (star b)) = b • 1 := by
    ext x i
    change quatEquiv (algebraMap ℂ (E2 →L[ℂ] E2) (star b) (quatEquiv.symm x)) i = (b • x) i
    rw [Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self, map_smulₛₗ,
      Complex.star_def, RCLike.conj_conj, quatEquiv.apply_symm_apply]
  refine ⟨E, { conj := quatEquiv, eps_sq := by norm_num, epsPrime_sq := by norm_num
               conj_conj x := by
                 rw [neg_one_zsmul]; exact stdQuaternionicStructure_stdQuaternionicStructure x
               conj_mem_domain _ := Submodule.mem_top
               dirac_conj := fun ⟨x, _⟩ ↦ by
                 have hlin := stdQuaternionicStructure_toEuclideanLin (pauli ![1, 0, 0]) x
                 have hadj : star (pauli ![1, 0, 0]).adjugate = -pauli ![1, 0, 0] := by
                   ext i j
                   fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, pauli_apply]
                 rw [hadj, map_neg, LinearMap.neg_apply] at hlin
                 change σX (stdQuaternionicStructure x) =
                   (-1 : ℤ) • stdQuaternionicStructure (σX x)
                 rw [show σX (stdQuaternionicStructure x) =
                     (pauli ![1, 0, 0]).toEuclideanLin (stdQuaternionicStructure x) from rfl,
                   show σX x = (pauli ![1, 0, 0]).toEuclideanLin x from rfl, hlin, neg_one_zsmul,
                   neg_neg]
               commute_rep_oppRep a b := by rw [hopp]; exact (Commute.one_right _).smul_right b
               commute_commutator_oppRep a b := by
                 rw [hopp]; exact (Commute.one_right _).smul_right b },
    SpectralTriple.isCompact_ofFiniteDimensional π σX hX, fun h1 ↦ ?_⟩
  have heval : (-1 : ℂ) = 1 := by
    have h := congrArg (fun L ↦ toCLM.symm L 1 1) h1
    simpa [E, σZ, pauli_apply] using h
  norm_num at heval

/-- **Negative witness**: on the infinite-dimensional Hilbert space `ℓ²(ℕ, ℂ)`, there exists a
spectral triple over `ℂ` that fails `SpectralTriple.IsCompact`. -/
theorem exists_spectralTriple_not_isCompact_l2 :
    ∃ S : SpectralTriple ℂ ℓ^2(ℕ, ℂ), ¬ S.IsCompact := by
  let D₀ : ℓ^2(ℕ, ℂ) →ₗ.[ℂ] ℓ^2(ℕ, ℂ) :=
    ((0 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) : ℓ^2(ℕ, ℂ) →ₗ[ℂ] ℓ^2(ℕ, ℂ)).toPMap ⊤
  have hD₀ : IsSelfAdjoint D₀ := LinearPMap.isSelfAdjoint_toPMap_top (star_zero _)
  let S : SpectralTriple ℂ ℓ^2(ℕ, ℂ) :=
    { rep := 0
      dirac := D₀
      isSelfAdjoint_dirac := hD₀
      isOperatorLipschitz_rep := fun _ ↦ LinearPMap.IsOperatorLipschitz.toPMap_top 0 0
      isCompactOperator_rep_mul_resolvent := fun _ {_} _ ↦ by
        simpa using (isCompactOperator_zero : IsCompactOperator (0 : ℓ^2(ℕ, ℂ) → ℓ^2(ℕ, ℂ))) }
  refine ⟨S, fun hc ↦ ?_⟩
  have hres_eq : D₀.resolvent I = (-I) • (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) :=
    LinearPMap.resolvent_eq_of_isResolventAt
      ⟨fun _ ↦ Submodule.mem_top, fun y ↦ by simp [D₀, smul_smul],
        fun ⟨x, _⟩ ↦ by simp [D₀, smul_smul]⟩
  have hres_comp : IsCompactOperator ⇑(D₀.resolvent I) :=
    (hD₀.hasCompactResolvent_iff_isCompactOperator_resolvent (z := I) (by simp)).mp hc
  have hid_comp : IsCompactOperator (id : ℓ^2(ℕ, ℂ) → ℓ^2(ℕ, ℂ)) := by
    have hmul := hres_comp.mul_left (I • (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)))
    rw [hres_eq] at hmul
    convert hmul using 1
    ext x
    simp [smul_smul]
  have _ : FiniteDimensional ℂ ℓ^2(ℕ, ℂ) := FiniteDimensional.of_isCompactOperator_id hid_comp
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
    refine linearIndependent_iff'.2 fun s g hsum i hi ↦ ?_
    have h0 := congr_fun (congr_arg Subtype.val hsum) i
    rw [lp.coeFn_sum, Finset.sum_apply] at h0
    simpa [lp.coeFn_smul, lp.single_apply, Pi.single_apply, hi] using h0
  exact Module.Finite.not_linearIndependent_of_infinite _ hli
end Witnesses
end TauCeti
end
