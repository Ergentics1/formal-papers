module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import PaperLib.Geometry.MeanCurvatureBernstein.MinimizerVarifold
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Second Variation of Area Functional and Graphical Second Fundamental Form

This module develops the extrinsic/intrinsic calculus on `C²` minimal graphs needed for
Simons's stability inequality and De Giorgi's `n = 7` Bernstein jump, completely avoiding
Riemannian curvature tensors:

1. Second variation of `t ↦ ‖(1 + t • A).det • ((1 + t • A)⁻¹)† ν‖` and uniform `C²` remainder
   bounds on compact operator/normal sets.
2. Graphical second fundamental form squared `|A_u|² = Tr(S²)`, nonnegativity and zero
   characterization via an explicit symmetric square root of `invGraphMetricMatrix`, the
   Weingarten equation `Dν_u = -DX_u ∘ S_u`, and normal-variation trace identities.
-/

public section

open Filter Function InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open TauCeti.PDE
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace PaperLib.Geometry.MeanCurvatureBernstein

/-- Orthogonal projection onto `(ℝ ∙ ν)ᗮ` when `‖ν‖ = 1`. -/
noncomputable def tangentialProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ ν).smulRight ν

end PaperLib.Geometry.MeanCurvatureBernstein

open PaperLib.Geometry.MeanCurvatureBernstein (tangentialProj)

namespace TauCeti

section SecondVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma tangentialProj_apply (ν x : E) : tangentialProj ν x = x - ⟪ν, x⟫ • ν := by
  simp [tangentialProj]

lemma inner_tangentialProj_self {ν : E} (hν : ‖ν‖ = 1) (x : E) :
    ⟪ν, tangentialProj ν x⟫ = 0 := by
  rw [tangentialProj_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hν, one_pow, mul_one, sub_self]

lemma tangentialProj_self {ν : E} (hν : ‖ν‖ = 1) : tangentialProj ν ν = 0 := by
  rw [tangentialProj_apply, real_inner_self_eq_norm_sq, hν, one_pow, one_smul, sub_self]

lemma tangentialProj_idem {ν : E} (hν : ‖ν‖ = 1) (x : E) :
    tangentialProj ν (tangentialProj ν x) = tangentialProj ν x := by
  rw [tangentialProj_apply, inner_tangentialProj_self hν, zero_smul, sub_zero]

lemma tangentialProj_comp_self {ν : E} (hν : ‖ν‖ = 1) :
    (tangentialProj ν).comp (tangentialProj ν) = tangentialProj ν := by
  ext x; exact tangentialProj_idem hν x

lemma inner_tangentialProj_left (ν x y : E) :
    ⟪tangentialProj ν x, y⟫ = ⟪x, tangentialProj ν y⟫ := by
  simp only [tangentialProj_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm y ν, real_inner_comm x ν]
  ring

lemma norm_sq_eq_norm_sq_tangentialProj_add_inner_sq {ν : E} (hν : ‖ν‖ = 1) (x : E) :
    ‖x‖ ^ 2 = ‖tangentialProj ν x‖ ^ 2 + ⟪ν, x⟫ ^ 2 := by
  have hx : x = tangentialProj ν x + ⟪ν, x⟫ • ν := by
    rw [tangentialProj_apply]; abel
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm ν (tangentialProj ν x),
    inner_tangentialProj_self hν, mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hν,
    mul_one, sq_abs]

variable [FiniteDimensional ℝ E]

/-- Cofactor-norm density `‖det(L) • (L⁻¹)† ν‖` governing perimeter pushforward. -/
noncomputable def cofactorNorm (L : E →L[ℝ] E) (ν : E) : ℝ :=
  ‖L.det • (Ring.inverse L).adjoint ν‖

lemma cofactorNorm_apply (L : E →L[ℝ] E) (ν : E) :
    cofactorNorm L ν = ‖L.det • (Ring.inverse L).adjoint ν‖ := by rfl

@[simp]
lemma tangentialProj_adjoint (ν : E) : (tangentialProj ν).adjoint = tangentialProj ν := by
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_tangentialProj_left]

lemma trace_smulRight_innerSL (v w : E) :
    LinearMap.trace ℝ E ((innerSL ℝ v).smulRight w).toLinearMap = ⟪v, w⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm (i : Fin (finrank ℝ E)) :
      ⟪b i, ((innerSL ℝ v).smulRight w).toLinearMap (b i)⟫ = ⟪v, b i⟫ * ⟪w, b i⟫ := by
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_smul_right, real_inner_comm (b i) w]
  simp_rw [hterm]
  rw [← b.sum_inner_mul_inner v w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (b i) w, real_inner_comm (b i) v]

lemma trace_tangential_comp {ν : E} (hν : ‖ν‖ = 1) (A : E →L[ℝ] E) :
    LinearMap.trace ℝ E ((tangentialProj ν).comp (A.comp (tangentialProj ν))).toLinearMap =
      LinearMap.trace ℝ E A.toLinearMap - ⟪ν, A ν⟫ := by
  let P := tangentialProj ν
  have h1 : LinearMap.trace ℝ E (P.comp (A.comp P)).toLinearMap =
      LinearMap.trace ℝ E (P.comp A).toLinearMap := by
    change LinearMap.trace ℝ E (P.toLinearMap ∘ₗ (A.toLinearMap ∘ₗ P.toLinearMap)) = _
    rw [LinearMap.trace_comp_comm' (A.toLinearMap ∘ₗ P.toLinearMap) P.toLinearMap,
      LinearMap.comp_assoc, show P.toLinearMap ∘ₗ P.toLinearMap = P.toLinearMap from
        congrArg ContinuousLinearMap.toLinearMap (tangentialProj_comp_self hν)]
    exact LinearMap.trace_comp_comm' P.toLinearMap A.toLinearMap
  rw [h1]
  have hPA : (P.comp A).toLinearMap =
      A.toLinearMap - ((innerSL ℝ (A.adjoint ν)).smulRight ν).toLinearMap := by
    ext x
    simp [P, tangentialProj_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hPA, map_sub, trace_smulRight_innerSL, ContinuousLinearMap.adjoint_inner_left]

lemma trace_sq_tangential_comp {ν : E} (hν : ‖ν‖ = 1) (A : E →L[ℝ] E) :
    let B := (tangentialProj ν).comp (A.comp (tangentialProj ν))
    LinearMap.trace ℝ E (A.comp A).toLinearMap - LinearMap.trace ℝ E (B.comp B).toLinearMap =
      ⟪ν, A ν⟫ ^ 2 + 2 * ⟪A.adjoint ν, tangentialProj ν (A ν)⟫ := by
  intro B
  let P := tangentialProj ν
  let Q : E →L[ℝ] E := (innerSL ℝ ν).smulRight ν
  have hPQ : P + Q = ContinuousLinearMap.id ℝ E := by
    ext x; simp [P, Q, tangentialProj_apply]
  have hP2 : P.comp P = P := tangentialProj_comp_self hν
  have hB2 : LinearMap.trace ℝ E (B.comp B).toLinearMap =
      LinearMap.trace ℝ E (A.comp (P.comp (A.comp P))).toLinearMap := by
    have hrew : (B.comp B).toLinearMap =
        P.toLinearMap ∘ₗ
          (A.toLinearMap ∘ₗ P.toLinearMap ∘ₗ A.toLinearMap ∘ₗ P.toLinearMap) := by
      ext x; simp [B, P, tangentialProj_idem hν]
    rw [hrew, LinearMap.trace_comp_comm'
      (A.toLinearMap ∘ₗ P.toLinearMap ∘ₗ A.toLinearMap ∘ₗ P.toLinearMap) P.toLinearMap]
    congr 1; ext x
    simp [P, tangentialProj_idem hν]
  have hA2 : (A.comp A).toLinearMap =
      (A.comp (P.comp (A.comp P))).toLinearMap + (A.comp (P.comp (A.comp Q))).toLinearMap +
      (A.comp (Q.comp (A.comp P))).toLinearMap + (A.comp (Q.comp (A.comp Q))).toLinearMap := by
    ext x
    have hx : x = P x + Q x := by
      have := congrArg (fun L : E →L[ℝ] E ↦ L x) hPQ.symm; simpa using this
    have hAx : A x = P (A x) + Q (A x) := by
      have := congrArg (fun L : E →L[ℝ] E ↦ L (A x)) hPQ.symm; simpa using this
    change A (A x) = A (P (A (P x))) + A (P (A (Q x))) + A (Q (A (P x))) + A (Q (A (Q x)))
    calc A (A x) = A (P (A x) + Q (A x)) := by rw [← hAx]
      _ = A (P (A (P x + Q x))) + A (Q (A (P x + Q x))) := by
          rw [map_add]; conv_lhs => rw [hx]
      _ = _ := by simp [map_add]; abel
  have hAQ : ∀ L : E →L[ℝ] E,
      LinearMap.trace ℝ E (L.comp Q).toLinearMap = ⟪ν, L ν⟫ := by
    intro L
    have hLQ : (L.comp Q).toLinearMap = ((innerSL ℝ ν).smulRight (L ν)).toLinearMap := by
      ext x; simp [Q, map_smul]
    rw [hLQ, trace_smulRight_innerSL]
  have htr1 : LinearMap.trace ℝ E (A.comp (P.comp (A.comp Q))).toLinearMap =
      ⟪A.adjoint ν, P (A ν)⟫ := by
    rw [show A.comp (P.comp (A.comp Q)) = (A.comp (P.comp A)).comp Q by ext; simp, hAQ]
    simp [ContinuousLinearMap.adjoint_inner_left]
  have htr2 : LinearMap.trace ℝ E (A.comp (Q.comp (A.comp P))).toLinearMap =
      ⟪A.adjoint ν, P (A ν)⟫ := by
    have hrew : (A.comp (Q.comp (A.comp P))).toLinearMap =
        (A.toLinearMap ∘ₗ Q.toLinearMap) ∘ₗ (A.toLinearMap ∘ₗ P.toLinearMap) := by
      ext x; simp
    rw [hrew, LinearMap.trace_comp_comm'
      (A.toLinearMap ∘ₗ P.toLinearMap) (A.toLinearMap ∘ₗ Q.toLinearMap)]
    have hrew2 : (A.toLinearMap ∘ₗ P.toLinearMap) ∘ₗ (A.toLinearMap ∘ₗ Q.toLinearMap) =
        ((A.comp (P.comp A)).comp Q).toLinearMap := by ext x; simp
    rw [hrew2, hAQ]; simp [ContinuousLinearMap.adjoint_inner_left]
  have htr3 : LinearMap.trace ℝ E (A.comp (Q.comp (A.comp Q))).toLinearMap =
      ⟪ν, A ν⟫ ^ 2 := by
    rw [show A.comp (Q.comp (A.comp Q)) = (A.comp (Q.comp A)).comp Q by ext; simp, hAQ]
    simp [Q, map_smul, real_inner_smul_right, sq]
  have hsum : LinearMap.trace ℝ E (A.comp A).toLinearMap =
      LinearMap.trace ℝ E (A.comp (P.comp (A.comp P))).toLinearMap +
      LinearMap.trace ℝ E (A.comp (P.comp (A.comp Q))).toLinearMap +
      LinearMap.trace ℝ E (A.comp (Q.comp (A.comp P))).toLinearMap +
      LinearMap.trace ℝ E (A.comp (Q.comp (A.comp Q))).toLinearMap := by
    rw [hA2, map_add, map_add, map_add]
  rw [hsum, hB2, htr1, htr2, htr3]; ring

/-- `L ↦ L.det` is `C^∞` on `E →L[ℝ] E`. -/
private lemma contDiff_clm_det : ContDiff ℝ ∞ (fun L : E →L[ℝ] E ↦ L.det) := by
  let b := Module.finBasis ℝ E
  let entry (i j : Fin (finrank ℝ E)) : (E →L[ℝ] E) →L[ℝ] ℝ :=
    ((b.coord i).toContinuousLinearMap).comp (ContinuousLinearMap.apply ℝ E (b j))
  have hdet (L : E →L[ℝ] E) :
      L.det = ∑ σ : Equiv.Perm (Fin (finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (finrank ℝ E), entry (σ i) i L := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [entry, LinearMap.toMatrix_apply]
  have hfun : (fun L : E →L[ℝ] E ↦ L.det) =
      fun L ↦ ∑ σ : Equiv.Perm (Fin (finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (finrank ℝ E), entry (σ i) i L := funext hdet
  rw [hfun]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  have hprod : ∀ s : Finset (Fin (finrank ℝ E)),
      ContDiff ℝ ∞ (fun L : E →L[ℝ] E ↦ ∏ i ∈ s, entry (σ i) i L) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using (contDiff_const (c := (1 : ℝ)))
    · intro a s' ha ih
      simpa [Finset.prod_insert ha] using (entry (σ a) a).contDiff.mul ih
  exact hprod Finset.univ

/-- First and second derivatives of `t ↦ det(1 + t • M)` at `t = 0` for a finite matrix `M`. -/
private lemma hasDerivAt_det_one_add_smul_second_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (1 + s • M).det) t)
      ((Matrix.trace M) ^ 2 - Matrix.trace (M * M)) 0 := by
  let g (σ : Equiv.Perm ι) (i : ι) (t : ℝ) : ℝ :=
    (1 : Matrix ι ι ℝ) (σ i) i + t * M (σ i) i
  have hg (σ : Equiv.Perm ι) (i : ι) (t : ℝ) : HasDerivAt (g σ i) (M (σ i) i) t := by
    simpa [g] using ((hasDerivAt_id t).mul_const (M (σ i) i)).const_add
      ((1 : Matrix ι ι ℝ) (σ i) i)
  have hdet_eq (t : ℝ) : (1 + t • M).det =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, g σ i t := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul, g]
  have hd1 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (1 + s • M).det)
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ∑ i : ι, (∏ j ∈ Finset.univ.erase i, g σ j t) * M (σ i) i) t := by
    simp_rw [hdet_eq]
    refine HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.const_mul _ ?_
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i s ↦ g σ i s) (f' := fun i ↦ M (σ i) i) fun i _ ↦ hg σ i t
  have hderiv_eq : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (1 + s • M).det) t) =
      fun t : ℝ ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ∑ i : ι, (∏ j ∈ Finset.univ.erase i, g σ j t) * M (σ i) i :=
    funext fun t ↦ (hd1 t).deriv
  rw [hderiv_eq]
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ∑ i : ι, (∏ j ∈ Finset.univ.erase i, g σ j t) * M (σ i) i)
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ∑ i : ι, (∑ k ∈ Finset.univ.erase i,
          (∏ j ∈ (Finset.univ.erase i).erase k, g σ j 0) * M (σ k) k) * M (σ i) i) 0 := by
    refine HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.mul_const ?_ _
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ.erase i)
      (f := fun j s ↦ g σ j s) (f' := fun j ↦ M (σ j) j) fun j _ ↦ hg σ j 0
  suffices hval :
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ∑ i : ι, (∑ k ∈ Finset.univ.erase i,
          (∏ j ∈ (Finset.univ.erase i).erase k, g σ j 0) * M (σ k) k) * M (σ i) i) =
      (Matrix.trace M) ^ 2 - Matrix.trace (M * M) by
    rwa [hval] at hd2
  have hswap_sum :
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ∑ i : ι, (∑ k ∈ Finset.univ.erase i,
          (∏ j ∈ (Finset.univ.erase i).erase k, g σ j 0) * M (σ k) k) * M (σ i) i) =
      ∑ i : ι, ∑ k ∈ Finset.univ.erase i, ∑ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : ℝ) * (∏ j ∈ (Finset.univ.erase i).erase k, g σ j 0) *
          M (σ k) k * M (σ i) i := by
    have h1 : ∀ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : ℝ) *
          ∑ i : ι, (∑ k ∈ Finset.univ.erase i,
            (∏ j ∈ (Finset.univ.erase i).erase k, g σ j 0) * M (σ k) k) * M (σ i) i =
        ∑ i : ι, ∑ k ∈ Finset.univ.erase i,
          (Equiv.Perm.sign σ : ℝ) * (∏ j ∈ (Finset.univ.erase i).erase k, g σ j 0) *
            M (σ k) k * M (σ i) i := fun σ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hswap_sum]
  have hinner (i : ι) (k : ι) (hk : k ∈ Finset.univ.erase i) :
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        (∏ j ∈ (Finset.univ.erase i).erase k, g σ j 0) * M (σ k) k * M (σ i) i) =
      M i i * M k k - M i k * M k i := by
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hne_perm : (1 : Equiv.Perm ι) ≠ Equiv.swap i k := by
      intro h
      have := congrArg (fun p : Equiv.Perm ι ↦ p i) h
      simp [hki.symm] at this
    have hterm_zero (σ : Equiv.Perm ι) (hσ1 : σ ≠ 1) (hσ2 : σ ≠ Equiv.swap i k) :
        (∏ j ∈ (Finset.univ.erase i).erase k, g σ j 0) = 0 := by
      by_contra hne0
      have hfix : ∀ j, j ≠ i → j ≠ k → σ j = j := by
        intro j hji hjk
        have hjmem : j ∈ (Finset.univ.erase i).erase k := by simp [hji, hjk]
        have hjne : g σ j 0 ≠ 0 := fun hz ↦ hne0 (Finset.prod_eq_zero hjmem hz)
        simp only [g, zero_mul, add_zero, Matrix.one_apply] at hjne
        split_ifs at hjne with heq
        · exact heq
        · exact (hjne rfl).elim
      have himem : σ i = i ∨ σ i = k := by
        by_contra hnot; push Not at hnot
        have := hfix (σ i) hnot.1 hnot.2
        exact hnot.1 (σ.injective this)
      rcases himem with hi | hi
      · apply hσ1; ext j
        by_cases hji : j = i
        · simp [hji, hi]
        · by_cases hjk : j = k
          · subst hjk
            change σ j = j
            by_contra hkn
            have hki' : σ j ≠ i := fun h ↦ hki (σ.injective (h.trans hi.symm))
            exact hkn (σ.injective (hfix (σ j) hki' hkn))
          · simp [hfix j hji hjk]
      · apply hσ2; ext j
        by_cases hji : j = i
        · simp [hji, hi]
        · by_cases hjk : j = k
          · subst hjk
            have hsk : σ j = i := by
              by_contra hsi
              have hsk' : σ j ≠ j := fun h ↦ hki (σ.injective (hi.trans h.symm)).symm
              exact hsk' (σ.injective (hfix (σ j) hsi hsk'))
            simp [hsk]
          · simp [hfix j hji hjk, Equiv.swap_apply_of_ne_of_ne hji hjk]
    rw [Finset.sum_eq_add (1 : Equiv.Perm ι) (Equiv.swap i k) hne_perm
      (fun σ _ h1 ↦ by simp [hterm_zero σ h1.1 h1.2])
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hprod1 : (∏ j ∈ (Finset.univ.erase i).erase k, g 1 j 0) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [g, Matrix.one_apply]
    have hprod2 : (∏ j ∈ (Finset.univ.erase i).erase k, g (Equiv.swap i k) j 0) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        simp [g, Equiv.swap_apply_of_ne_of_ne hj.2 hj.1, Matrix.one_apply]
    rw [hprod1, hprod2, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hki.symm]
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ hinner i k hk]
  have hadd_diag (i : ι) :
      (∑ k ∈ Finset.univ.erase i, (M i i * M k k - M i k * M k i)) =
      ∑ k : ι, (M i i * M k k - M i k * M k i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  simp_rw [hadd_diag, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag, sq, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]

/-- Second derivative of `t ↦ (1 + t • A).det` at `0` is `(Tr A)² - Tr(A²)`. -/
theorem hasDerivAt_det_one_add_smul_second (A : E →L[ℝ] E) :
    HasDerivAt
      (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (ContinuousLinearMap.id ℝ E + s • A).det) t)
      ((LinearMap.trace ℝ E A.toLinearMap) ^ 2 -
        LinearMap.trace ℝ E (A.comp A).toLinearMap) 0 := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b A.toLinearMap
  have hdet (s : ℝ) : (ContinuousLinearMap.id ℝ E + s • A).det = (1 + s • M).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1; simp [M, map_add, map_smul]
  have htr1 : LinearMap.trace ℝ E A.toLinearMap = Matrix.trace M :=
    LinearMap.trace_eq_matrix_trace ℝ b A.toLinearMap
  have htr2 : LinearMap.trace ℝ E (A.comp A).toLinearMap = Matrix.trace (M * M) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    change Matrix.trace (LinearMap.toMatrix b b (A.toLinearMap ∘ₗ A.toLinearMap)) = _
    rw [LinearMap.toMatrix_comp b b b]
  simp_rw [hdet, htr1, htr2]
  exact hasDerivAt_det_one_add_smul_second_matrix M

/-- First and second derivatives of `t ↦ Ring.inverse (1 + t • A)` at `0` are `-A` and
`2 A²`. -/
theorem hasDerivAt_ringInverse_one_add_smul_second (A : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ ↦ Ring.inverse (ContinuousLinearMap.id ℝ E + t • A)) (-A) 0 ∧
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ Ring.inverse
        (ContinuousLinearMap.id ℝ E + s • A)) t) ((2 : ℝ) • A.comp A) 0 := by
  let L (t : ℝ) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + t • A
  have hL_d (t : ℝ) : HasDerivAt L A t := by
    simpa [L] using ((hasDerivAt_id t).smul_const A).const_add (ContinuousLinearMap.id ℝ E)
  have hL0 : L 0 = (1 : E →L[ℝ] E) := by simp [L, ContinuousLinearMap.one_def]
  have hopen : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), IsUnit (L t) := by
    have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    exact (Units.isOpen.preimage hc).mem_nhds (show IsUnit (L 0) by rw [hL0]; exact isUnit_one)
  have hderiv_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      HasDerivAt (fun s ↦ Ring.inverse (L s))
        (-(Ring.inverse (L t) * A * Ring.inverse (L t))) t := by
    filter_upwards [hopen] with t ⟨u, hu⟩
    have h1 := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t (hL_d t) hu
    have hinv : Ring.inverse (L t) = (u⁻¹ : (E →L[ℝ] E)ˣ) := by
      rw [← hu]; exact Ring.inverse_unit u
    change HasDerivAt (fun s ↦ Ring.inverse (L s)) _ t at h1
    simpa [hinv, ContinuousLinearMap.mul_def, mul_assoc] using h1
  have h1 : HasDerivAt (fun t ↦ Ring.inverse (L t)) (-A) 0 := by
    have := hderiv_ev.self_of_nhds
    have hR0 : Ring.inverse (L 0) = 1 := by rw [hL0, Ring.inverse_one]
    simpa [hR0] using this
  have h2_aux : HasDerivAt
      (fun t ↦ -(Ring.inverse (L t) * A * Ring.inverse (L t))) ((2 : ℝ) • A.comp A) 0 := by
    have hR0 : Ring.inverse (L 0) = 1 := by rw [hL0, Ring.inverse_one]
    have hm1 : HasDerivAt (fun t ↦ Ring.inverse (L t) * A) ((-A) * A) 0 := h1.mul_const A
    have hm2 := hm1.mul h1
    rw [hR0, one_mul] at hm2
    have hneg := hm2.neg
    convert hneg using 1
    ext x
    simp [two_smul, ContinuousLinearMap.mul_def]
  refine ⟨h1, h2_aux.congr_of_eventuallyEq ?_⟩
  filter_upwards [hderiv_ev] with t ht
  exact ht.deriv

/-- **Master second-variation formula for the cofactor norm**:
for `f(t) = cofactorNorm (1 + t • A) ν` with `‖ν‖ = 1` and `B = P A P`,
we have `f(0) = 1`, `f'(0) = Tr(B)`, and `f''(0) = ‖P(A† ν)‖² + (Tr B)² - Tr(B²)`. -/
theorem cofactorNorm_second_variation (A : E →L[ℝ] E) {ν : E} (hν : ‖ν‖ = 1) :
    let f : ℝ → ℝ := fun t ↦ cofactorNorm (ContinuousLinearMap.id ℝ E + t • A) ν
    let B : E →L[ℝ] E := (tangentialProj ν).comp (A.comp (tangentialProj ν))
    f 0 = 1 ∧
    HasDerivAt f (LinearMap.trace ℝ E B.toLinearMap) 0 ∧
    HasDerivAt (deriv f)
      (‖tangentialProj ν (A.adjoint ν)‖ ^ 2 +
        (LinearMap.trace ℝ E B.toLinearMap) ^ 2 -
        LinearMap.trace ℝ E (B.comp B).toLinearMap) 0 := by
  intro f B
  let L (t : ℝ) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + t • A
  let d (t : ℝ) : ℝ := (L t).det
  let w (t : ℝ) : E := (Ring.inverse (L t)).adjoint ν
  have hL0 : L 0 = (1 : E →L[ℝ] E) := by simp [L, ContinuousLinearMap.one_def]
  have hd0 : d 0 = 1 := by simp [d, L, ContinuousLinearMap.det]
  have hw0 : w 0 = ν := by
    have hR0 : Ring.inverse (L 0) = ContinuousLinearMap.id ℝ E := by
      rw [hL0, Ring.inverse_one, ContinuousLinearMap.one_def]
    simp [w, hR0, ContinuousLinearMap.adjoint_id]
  have hf0 : f 0 = 1 := by
    change ‖d 0 • w 0‖ = 1
    rw [hd0, hw0, one_smul, hν]
  have hd_d1 : HasDerivAt d (LinearMap.trace ℝ E A.toLinearMap) 0 := by
    let b := Module.finBasis ℝ E
    let M := LinearMap.toMatrix b b A.toLinearMap
    have hdet : d = fun s : ℝ ↦ (1 + s • M).det := by
      ext s
      rw [show d s = (L s).det from rfl, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
      congr 1; simp [L, M, map_add, map_smul]
    rw [hdet, LinearMap.trace_eq_matrix_trace ℝ b]
    exact Matrix.hasDerivAt_det_one_add_smul M
  have hd_d2 : HasDerivAt (deriv d)
      ((LinearMap.trace ℝ E A.toLinearMap) ^ 2 -
        LinearMap.trace ℝ E (A.comp A).toLinearMap) 0 :=
    hasDerivAt_det_one_add_smul_second A
  have hd_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ d t := by
    have hcd : ContDiff ℝ 2 d :=
      (contDiff_clm_det.of_le (by simp)).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact Eventually.of_forall fun t ↦ hcd.differentiable (by norm_num) t
  obtain ⟨hR1, hR2⟩ := hasDerivAt_ringInverse_one_add_smul_second A
  let evalAdj : (E →L[ℝ] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply ℝ E ν).comp ContinuousLinearMap.adjoint.toContinuousLinearMap
  have hw_eq : w = fun t ↦ evalAdj (Ring.inverse (L t)) := rfl
  have hw_d1 : HasDerivAt w (-A.adjoint ν) 0 := by
    have h1 := evalAdj.hasFDerivAt.comp_hasDerivAt 0 hR1
    change HasDerivAt w _ 0 at h1
    simpa [evalAdj] using h1
  have hR_open : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (L t) := by
    have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    exact (Units.isOpen.preimage hc).mem_nhds (show IsUnit (L 0) by rw [hL0]; exact isUnit_one)
  have hw_diff_ev :
      ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s ↦ Ring.inverse (L s)) t := by
    filter_upwards [hR_open] with t ⟨u, hu⟩
    have hL_d : HasDerivAt L A t := by
      simpa [L] using ((hasDerivAt_id t).smul_const A).const_add (ContinuousLinearMap.id ℝ E)
    exact ((hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq
      t hL_d hu).differentiableAt
  have hw_d2 : HasDerivAt (deriv w) ((2 : ℝ) • A.adjoint (A.adjoint ν)) 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv w t = evalAdj (deriv (fun s ↦ Ring.inverse (L s)) t) := by
      filter_upwards [hw_diff_ev] with t ht
      exact (evalAdj.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
    have hcomp := evalAdj.hasFDerivAt.comp_hasDerivAt 0 hR2
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [evalAdj, ContinuousLinearMap.adjoint_comp]
  let s (t : ℝ) : ℝ := d t ^ 2
  let n (t : ℝ) : ℝ := ⟪w t, w t⟫
  let g (t : ℝ) : ℝ := s t * n t
  have hs0 : s 0 = 1 := by simp [s, hd0]
  have hn0 : n 0 = 1 := by simp [n, hw0, hν]
  have hs_d1 : HasDerivAt s (2 * LinearMap.trace ℝ E A.toLinearMap) 0 := by
    simpa [s, hd0] using hd_d1.fun_pow 2
  have hs_d2 : HasDerivAt (deriv s)
      (4 * (LinearMap.trace ℝ E A.toLinearMap) ^ 2 -
        2 * LinearMap.trace ℝ E (A.comp A).toLinearMap) 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv s t = 2 * d t * deriv d t := by
      filter_upwards [hd_diff_ev] with t ht
      simpa [s, mul_assoc] using (ht.hasDerivAt.fun_pow 2).deriv
    have h1 := ((hd_d1.const_mul 2).mul hd_d2).congr_of_eventuallyEq hev
    rw [hd0, hd_d1.deriv] at h1
    exact h1.congr_deriv (by ring)
  have hn_d1 : HasDerivAt n (-2 * ⟪ν, A ν⟫) 0 := by
    have h1 := hw_d1.inner ℝ hw_d1
    rw [hw0] at h1
    refine h1.congr_deriv ?_
    simp [inner_neg_left, inner_neg_right, real_inner_comm (A.adjoint ν) ν,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  have hn_d2 : HasDerivAt (deriv n)
      (2 * ‖A.adjoint ν‖ ^ 2 + 4 * ⟪ν, A.adjoint (A.adjoint ν)⟫) 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv n t = 2 * ⟪w t, deriv w t⟫ := by
      filter_upwards [hw_diff_ev] with t ht
      have hwt : DifferentiableAt ℝ w t := evalAdj.differentiableAt.comp t ht
      have := (hwt.hasDerivAt.inner ℝ hwt.hasDerivAt).deriv
      rw [real_inner_comm (w t) (deriv w t), ← two_mul] at this
      exact this
    have h1 := ((hw_d1.inner ℝ hw_d2).const_mul 2).congr_of_eventuallyEq hev
    rw [hw0, hw_d1.deriv] at h1
    refine h1.congr_deriv ?_
    simp [real_inner_smul_right]; ring
  have hg_d1 : HasDerivAt g (2 * LinearMap.trace ℝ E B.toLinearMap) 0 := by
    have h1 := hs_d1.fun_mul hn_d1
    rw [hs0, hn0] at h1
    refine h1.congr_deriv ?_
    rw [show LinearMap.trace ℝ E B.toLinearMap =
      LinearMap.trace ℝ E A.toLinearMap - ⟪ν, A ν⟫ from trace_tangential_comp hν A]
    ring
  have hg_d2 : HasDerivAt (deriv g)
      (4 * (LinearMap.trace ℝ E B.toLinearMap) ^ 2 -
        2 * LinearMap.trace ℝ E (B.comp B).toLinearMap +
        2 * ‖tangentialProj ν (A.adjoint ν)‖ ^ 2) 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv g t = deriv s t * n t + s t * deriv n t := by
      filter_upwards [hd_diff_ev, hw_diff_ev] with t hdt hwt
      have hst : DifferentiableAt ℝ s t := hdt.fun_pow 2
      have hnt : DifferentiableAt ℝ n t :=
        (evalAdj.differentiableAt.comp t hwt).inner ℝ (evalAdj.differentiableAt.comp t hwt)
      exact (hst.hasDerivAt.fun_mul hnt.hasDerivAt).deriv
    have h1 := ((hs_d2.fun_mul hn_d1).fun_add (hs_d1.fun_mul hn_d2)).congr_of_eventuallyEq hev
    rw [hs0, hn0, hs_d1.deriv, hn_d1.deriv] at h1
    refine h1.congr_deriv ?_
    have htrB := trace_tangential_comp hν A
    have htrB2 := trace_sq_tangential_comp hν A
    have hnormA := norm_sq_eq_norm_sq_tangentialProj_add_inner_sq hν (A.adjoint ν)
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm ν (A ν)] at hnormA
    have hAA : ⟪ν, A.adjoint (A.adjoint ν)⟫ =
        ⟪A.adjoint ν, tangentialProj ν (A ν)⟫ + ⟪ν, A ν⟫ ^ 2 := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (A.adjoint ν) (A ν)]
      have hdec : A ν = tangentialProj ν (A ν) + ⟪ν, A ν⟫ • ν := by
        rw [tangentialProj_apply]; abel
      conv_lhs => rw [hdec]
      rw [inner_add_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left]; ring
    dsimp only [B] at htrB2 ⊢
    have htrA2 : LinearMap.trace ℝ E (A.comp A).toLinearMap =
        LinearMap.trace ℝ E (B.comp B).toLinearMap +
          ⟪ν, A ν⟫ ^ 2 + 2 * ⟪A.adjoint ν, tangentialProj ν (A ν)⟫ := by
      linarith [htrB2]
    rw [htrB, htrA2, hnormA, hAA]; ring
  have hg_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t :=
    hg_d1.continuousAt.eventually (Ioi_mem_nhds (by simp [g, hs0, hn0]))
  have hf_eq_sqrt : ∀ᶠ t in 𝓝 (0 : ℝ), f t = √(g t) := by
    filter_upwards [hg_pos_ev] with t _
    have hsq : f t ^ 2 = g t := by
      simp only [f, cofactorNorm, g, s, n, d, w, L, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_self_eq_norm_sq]
    have hf_nn : 0 ≤ f t := norm_nonneg _
    rw [← hsq, Real.sqrt_sq hf_nn]
  have hf_d1 : HasDerivAt f (LinearMap.trace ℝ E B.toLinearMap) 0 := by
    have hsq := (Real.hasDerivAt_sqrt (by simp [g, hs0, hn0] : g 0 ≠ 0)).comp 0 hg_d1
    refine (hsq.congr_of_eventuallyEq hf_eq_sqrt).congr_deriv ?_
    simp [g, hs0, hn0]
  have hf_d2 : HasDerivAt (deriv f)
      (‖tangentialProj ν (A.adjoint ν)‖ ^ 2 +
        (LinearMap.trace ℝ E B.toLinearMap) ^ 2 -
        LinearMap.trace ℝ E (B.comp B).toLinearMap) 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv f t = deriv g t / (2 * f t) := by
      filter_upwards [hg_pos_ev, hd_diff_ev, hw_diff_ev, hf_eq_sqrt.eventually_nhds] with
        t hgt hdt hwt hfeq
      have hgt_d : DifferentiableAt ℝ g t :=
        (hdt.fun_pow 2).fun_mul
          ((evalAdj.differentiableAt.comp t hwt).inner ℝ (evalAdj.differentiableAt.comp t hwt))
      have hcomp := ((Real.hasDerivAt_sqrt hgt.ne').comp t hgt_d.hasDerivAt).congr_of_eventuallyEq
        hfeq
      rw [hcomp.deriv, hfeq.self_of_nhds]; ring
    have hden : 2 * f 0 ≠ 0 := by rw [hf0]; norm_num
    have hq := (hg_d2.fun_div (hf_d1.const_mul 2) hden).congr_of_eventuallyEq hev
    rw [hf0, hg_d1.deriv] at hq
    refine hq.congr_deriv ?_
    ring
  exact ⟨hf0, hf_d1, hf_d2⟩

/-- If `‖L‖ < 1` in `E →L[ℝ] E`, then `1 + L` is a unit. -/
lemma isUnit_id_add_of_norm_lt_one {L : E →L[ℝ] E} (hL : ‖L‖ < 1) :
    IsUnit (ContinuousLinearMap.id ℝ E + L) := by
  have hinj : Injective (ContinuousLinearMap.id ℝ E + L) := by
    intro x y hxy
    have hsub : (x - y) + L (x - y) = 0 := by
      have : (ContinuousLinearMap.id ℝ E + L) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      simpa using this
    by_contra hne
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hle : ‖x - y‖ ≤ ‖L‖ * ‖x - y‖ := by
      calc ‖x - y‖ = ‖-L (x - y)‖ := by conv_lhs => rw [eq_neg_of_add_eq_zero_left hsub]
        _ = ‖L (x - y)‖ := norm_neg _
        _ ≤ ‖L‖ * ‖x - y‖ := L.le_opNorm _
    nlinarith
  let e : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.id ℝ E + L).toLinearMap hinj
  let invL : E →L[ℝ] E := e.symm.toLinearMap.toContinuousLinearMap
  have hmul : (ContinuousLinearMap.id ℝ E + L) * invL = 1 := by
    ext x; exact e.apply_symm_apply x
  have hmul' : invL * (ContinuousLinearMap.id ℝ E + L) = 1 := by
    ext x; exact e.symm_apply_apply x
  exact Units.isUnit ⟨ContinuousLinearMap.id ℝ E + L, invL, hmul, hmul'⟩

/-- Symmetric second-difference bound and limit for any `C²` function `f` on `[-δ, δ]`. -/
private lemma symm_second_diff_bound_and_tendsto {f : ℝ → ℝ} {δ C f''0 : ℝ} (hδ : 0 < δ)
    (_hC : 0 ≤ C) (hcd : ContDiffOn ℝ 2 f (Ioo (-(3 / 2 * δ)) (3 / 2 * δ)))
    (hbd : ∀ s ∈ Icc (-δ) δ, |deriv (deriv f) s| ≤ C)
    (hd2 : HasDerivAt (deriv f) f''0 0) :
    (∀ t : ℝ, 0 < |t| → |t| ≤ δ → |(f t + f (-t) - 2 * f 0) / t ^ 2| ≤ C) ∧
    Tendsto (fun t : ℝ ↦ (f t + f (-t) - 2 * f 0) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 f''0) := by
  let h (s : ℝ) : ℝ := f s + f (-s) - 2 * f 0
  have hsub : Icc (-δ) δ ⊆ Ioo (-(3 / 2 * δ)) (3 / 2 * δ) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hf_d1 (s : ℝ) (hs : s ∈ Icc (-δ) δ) : DifferentiableAt ℝ f s :=
    (hcd.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hs))
  have hf_d2 (s : ℝ) (hs : s ∈ Icc (-δ) δ) : DifferentiableAt ℝ (deriv f) s := by
    have h1 : ContDiffOn ℝ 1 (deriv f) (Ioo (-(3 / 2 * δ)) (3 / 2 * δ)) := by
      have := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mp hcd).2.2
      exact this
    exact (h1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds (hsub hs))
  have hh_d1 (s : ℝ) (hs : s ∈ Icc (-δ) δ) : HasDerivAt h (deriv f s - deriv f (-s)) s := by
    have hneg : -s ∈ Icc (-δ) δ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 := (hf_d1 s hs).hasDerivAt
    have h2 := ((hf_d1 (-s) hneg).hasDerivAt.comp s (hasDerivAt_neg s))
    simpa [h, sub_eq_add_neg] using (h1.fun_add h2).sub_const (2 * f 0)
  have hh_d2 (s : ℝ) (hs : s ∈ Icc (-δ) δ) :
      HasDerivAt (fun r ↦ deriv f r - deriv f (-r))
        (deriv (deriv f) s + deriv (deriv f) (-s)) s := by
    have hneg : -s ∈ Icc (-δ) δ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 := (hf_d2 s hs).hasDerivAt
    have h2 := (hf_d2 (-s) hneg).hasDerivAt.comp s (hasDerivAt_neg s)
    simpa [sub_eq_add_neg] using h1.fun_sub h2
  have hh_ratio {t : ℝ} (ht0 : 0 < |t|) (htδ : |t| ≤ δ) :
      ∃ c ∈ Ioo (0 : ℝ) |t|, h t / t ^ 2 = (deriv f c - deriv f (-c)) / (2 * c) := by
    have heven : h t = h |t| := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht]; dsimp only [h]; rw [neg_neg]; ring
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have hc_mem : Icc (0 : ℝ) |t| ⊆ Icc (-δ) δ :=
      fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans htδ⟩
    have hratio := exists_ratio_hasDerivAt_eq_ratio_slope h (fun s ↦ deriv f s - deriv f (-s))
      ht0 (fun s hs ↦ (hh_d1 s (hc_mem hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hh_d1 s (hc_mem (Ioo_subset_Icc_self hs)))
      (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s)
      (continuous_pow 2).continuousOn
      (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s))
    obtain ⟨c, hc, hce⟩ := hratio
    refine ⟨c, hc, ?_⟩
    have hh0 : h 0 = 0 := by simp [h]; ring
    have hc0 : c ≠ 0 := hc.1.ne'
    have ht_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 (abs_pos.mp ht0)
    rw [heven, hsq]
    rw [hh0, sub_zero, zero_pow two_ne_zero, sub_zero] at hce
    field_simp [ht_ne, hc0] at hce ⊢
    linarith
  refine ⟨fun t ht0 htδ ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hceq⟩ := hh_ratio ht0 htδ
    rw [hceq]
    have hsub_c : Icc (0 : ℝ) c ⊆ Icc (-δ) δ := fun s hs ↦
      ⟨by linarith [hs.1], hs.2.trans (hc.2.le.trans htδ)⟩
    have hmv := exists_hasDerivAt_eq_slope (fun r ↦ deriv f r - deriv f (-r))
      (fun r ↦ deriv (deriv f) r + deriv (deriv f) (-r)) hc.1
      (fun s hs ↦ (hh_d2 s (hsub_c hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hh_d2 s (hsub_c (Ioo_subset_Icc_self hs)))
    obtain ⟨d, hd, hde⟩ := hmv
    have hd_mem : d ∈ Icc (-δ) δ := hsub_c (Ioo_subset_Icc_self hd)
    have hnd_mem : -d ∈ Icc (-δ) δ := ⟨by linarith [hd_mem.2], by linarith [hd_mem.1]⟩
    have hdiff_eq : deriv f c - deriv f (-c) =
        (deriv (deriv f) d + deriv (deriv f) (-d)) * c := by
      have h0 : deriv f 0 - deriv f (-0) = 0 := by simp
      rw [h0, sub_zero, sub_zero, eq_div_iff hc.1.ne'] at hde
      exact hde.symm
    rw [hdiff_eq, show ((deriv (deriv f) d + deriv (deriv f) (-d)) * c) / (2 * c) =
        (deriv (deriv f) d + deriv (deriv f) (-d)) / 2 by field_simp [hc.1.ne']]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ two_pos]
    calc |deriv (deriv f) d + deriv (deriv f) (-d)|
        ≤ |deriv (deriv f) d| + |deriv (deriv f) (-d)| := abs_add_le _ _
      _ ≤ C + C := add_le_add (hbd d hd_mem) (hbd (-d) hnd_mem)
      _ = C * 2 := by ring
  · have hslope : Tendsto (fun c : ℝ ↦ (deriv f c - deriv f (-c)) / (2 * c))
        (𝓝[≠] (0 : ℝ)) (𝓝 f''0) := by
      have h1 : HasDerivAt (fun r ↦ deriv f r - deriv f (-r)) (2 * f''0) 0 := by
        have hneg : HasDerivAt (fun r ↦ deriv f (-r)) (-f''0) 0 := by
          have hc := hd2.comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
          exact hc.congr_deriv (by ring)
        simpa [two_mul] using hd2.fun_sub hneg
      have hq := h1.tendsto_slope_zero
      have heq : (fun c : ℝ ↦ (deriv f c - deriv f (-c)) / (2 * c)) =
          fun c : ℝ ↦ (1 / 2 : ℝ) * (c⁻¹ • ((deriv f c - deriv f (-c)) -
            (deriv f 0 - deriv f (-0)))) := by
        ext c; simp [smul_eq_mul]; ring
      rw [heq]
      simpa using hq.const_mul (1 / 2 : ℝ)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope ε hε
    have hmin_pos : 0 < min η δ := lt_min hη hδ
    have hmem_iio : Iio (min η δ) ∈ 𝓝 |(0 : ℝ)| :=
      Iio_mem_nhds (by rw [abs_zero]; exact hmin_pos)
    filter_upwards [((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually
      hmem_iio, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    have ht_pos : 0 < |t| := abs_pos.mpr ht0
    have ht_δ : |t| ≤ δ := (ht.trans_le (min_le_right _ _)).le
    obtain ⟨c, hc, hceq⟩ := hh_ratio ht_pos ht_δ
    rw [hceq]
    refine hη_bd hc.1.ne' ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans (ht.trans_le (min_le_left _ _))

/-- Uniform symmetric second-difference bound and pointwise limit for `cofactorNorm` on any
compact operator ball `{‖A‖ ≤ M}` and unit sphere `{‖ν‖ = 1}` with `δ * M ≤ 1/2`. -/
theorem exists_cofactorNorm_symm_second_diff_bound {M δ : ℝ} (_hM : 0 ≤ M) (hδ : 0 < δ)
    (hδM : δ * M ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : E →L[ℝ] E) {ν : E}, ‖A‖ ≤ M → ‖ν‖ = 1 →
        (∀ t : ℝ, 0 < |t| → |t| ≤ δ →
          |(cofactorNorm (ContinuousLinearMap.id ℝ E + t • A) ν +
            cofactorNorm (ContinuousLinearMap.id ℝ E + (-t) • A) ν - 2) / t ^ 2| ≤ C) ∧
        Tendsto
          (fun t : ℝ ↦ (cofactorNorm (ContinuousLinearMap.id ℝ E + t • A) ν +
            cofactorNorm (ContinuousLinearMap.id ℝ E + (-t) • A) ν - 2) / t ^ 2)
          (𝓝[≠] (0 : ℝ))
          (𝓝 (‖tangentialProj ν (A.adjoint ν)‖ ^ 2 +
            (LinearMap.trace ℝ E
              ((tangentialProj ν).comp (A.comp (tangentialProj ν))).toLinearMap) ^ 2 -
            LinearMap.trace ℝ E
              (((tangentialProj ν).comp (A.comp (tangentialProj ν))).comp
                ((tangentialProj ν).comp (A.comp (tangentialProj ν)))).toLinearMap)) := by
  let Φ : (E →L[ℝ] E) × E × ℝ → ℝ := fun p ↦
    cofactorNorm (ContinuousLinearMap.id ℝ E + p.2.2 • p.1) p.2.1
  let U : Set ((E →L[ℝ] E) × E × ℝ) :=
    {p | IsUnit (ContinuousLinearMap.id ℝ E + p.2.2 • p.1) ∧ p.2.1 ≠ 0}
  have hL_cd : ContDiff ℝ 2 (fun p : (E →L[ℝ] E) × E × ℝ ↦
      ContinuousLinearMap.id ℝ E + p.2.2 • p.1) :=
    contDiff_const.add ((contDiff_snd.comp contDiff_snd).smul contDiff_fst)
  have hU_open : IsOpen U :=
    (Units.isOpen.preimage hL_cd.continuous).inter
      (isOpen_ne.preimage (continuous_fst.comp continuous_snd))
  have hΦ_cd : ContDiffOn ℝ 2 Φ U := by
    intro p hp
    rcases hp with ⟨⟨u, hu⟩, hν0⟩
    have hinv : ContDiffAt ℝ 2 (fun q : (E →L[ℝ] E) × E × ℝ ↦
        Ring.inverse (ContinuousLinearMap.id ℝ E + q.2.2 • q.1)) p := by
      have h1 : ContDiffAt ℝ 2 Ring.inverse (u : E →L[ℝ] E) := contDiffAt_ringInverse ℝ u
      rw [hu] at h1
      exact h1.comp p hL_cd.contDiffAt
    have hdet : ContDiffAt ℝ 2 (fun q : (E →L[ℝ] E) × E × ℝ ↦
        (ContinuousLinearMap.id ℝ E + q.2.2 • q.1).det) p :=
      (contDiff_clm_det.of_le (by simp)).contDiffAt.comp p hL_cd.contDiffAt
    have hadj : ContDiffAt ℝ 2 (fun q : (E →L[ℝ] E) × E × ℝ ↦
        (Ring.inverse (ContinuousLinearMap.id ℝ E + q.2.2 • q.1)).adjoint q.2.1) p := by
      let adjCLM : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
        (ContinuousLinearMap.adjoint (E := E) (F := E)).toLinearEquiv
          |>.toLinearMap.toContinuousLinearMap
      have h1 : ContDiffAt ℝ 2 (fun q : (E →L[ℝ] E) × E × ℝ ↦
          (Ring.inverse (ContinuousLinearMap.id ℝ E + q.2.2 • q.1)).adjoint) p := by
        change ContDiffAt ℝ 2 (fun q : (E →L[ℝ] E) × E × ℝ ↦
          adjCLM (Ring.inverse (ContinuousLinearMap.id ℝ E + q.2.2 • q.1))) p
        exact (adjCLM.contDiff (n := 2)).contDiffAt.comp p hinv
      exact h1.clm_apply (contDiff_fst.comp contDiff_snd).contDiffAt
    have hvec : ContDiffAt ℝ 2 (fun q : (E →L[ℝ] E) × E × ℝ ↦
        (ContinuousLinearMap.id ℝ E + q.2.2 • q.1).det •
          (Ring.inverse (ContinuousLinearMap.id ℝ E + q.2.2 • q.1)).adjoint q.2.1) p :=
      hdet.smul hadj
    have hvec_ne : (ContinuousLinearMap.id ℝ E + p.2.2 • p.1).det •
        (Ring.inverse (ContinuousLinearMap.id ℝ E + p.2.2 • p.1)).adjoint p.2.1 ≠ 0 := by
      have hdet_ne : (ContinuousLinearMap.id ℝ E + p.2.2 • p.1).det ≠ 0 := by
        rw [← hu]
        have hmul_det : (u : E →L[ℝ] E).det * (u⁻¹ : (E →L[ℝ] E)ˣ).val.det = 1 := by
          rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
          have h1 :
              (u : E →L[ℝ] E).toLinearMap.comp (u⁻¹ : (E →L[ℝ] E)ˣ).val.toLinearMap =
                LinearMap.id := by
            ext x; exact congrArg (fun L : E →L[ℝ] E ↦ L x) u.mul_inv
          rw [h1, LinearMap.det_id]
        exact left_ne_zero_of_mul_eq_one hmul_det
      have hw_ne :
          (Ring.inverse (ContinuousLinearMap.id ℝ E + p.2.2 • p.1)).adjoint p.2.1 ≠ 0 := by
        intro h0
        have hu_inv : Ring.inverse (ContinuousLinearMap.id ℝ E + p.2.2 • p.1) =
            (u⁻¹ : (E →L[ℝ] E)ˣ) := by rw [← hu]; exact Ring.inverse_unit u
        have : p.2.1 = 0 := by
          have h1 := congrArg (u : E →L[ℝ] E).adjoint h0
          rw [map_zero, hu_inv] at h1
          have hcomp : (u : E →L[ℝ] E).adjoint.comp ((u⁻¹ : (E →L[ℝ] E)ˣ).val.adjoint) =
              ContinuousLinearMap.id ℝ E := by
            rw [← ContinuousLinearMap.adjoint_comp,
              show (u⁻¹ : (E →L[ℝ] E)ˣ).val.comp (u : E →L[ℝ] E) =
                ContinuousLinearMap.id ℝ E from u.inv_mul,
              ContinuousLinearMap.adjoint_id]
          have h2 := congrArg (fun L : E →L[ℝ] E ↦ L p.2.1) hcomp
          simpa [h1] using h2.symm
        exact hν0 this
      exact smul_ne_zero hdet_ne hw_ne
    exact (hvec.norm ℝ hvec_ne).contDiffWithinAt
  let K : Set ((E →L[ℝ] E) × E × ℝ) :=
    closedBall (0 : E →L[ℝ] E) M ×ˢ (sphere (0 : E) 1 ×ˢ Icc (-δ) δ)
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod isCompact_Icc)
  have hK_sub : K ⊆ U := by
    rintro ⟨A, ν, s⟩ ⟨hA, hν, hs⟩
    refine ⟨isUnit_id_add_of_norm_lt_one ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hA
      rw [norm_smul, Real.norm_eq_abs]
      have hs1 : |s| ≤ δ := abs_le.mpr hs
      calc |s| * ‖A‖ ≤ δ * M := mul_le_mul hs1 hA (norm_nonneg _) hδ.le
        _ ≤ 1 / 2 := hδM
        _ < 1 := by norm_num
    · rw [mem_sphere_zero_iff_norm] at hν
      intro h0; rw [h0, norm_zero] at hν; norm_num at hν
  let e_t : (E →L[ℝ] E) × E × ℝ := (0, 0, 1)
  have hD2_cont : ContinuousOn (fun p ↦ fderiv ℝ (fderiv ℝ Φ) p e_t e_t) U := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ Φ) U :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU_open).mp hΦ_cd).2.2
    have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ Φ)) U :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU_open).mp h1).2.2.continuousOn
    exact (h2.clm_apply continuousOn_const).clm_apply continuousOn_const
  obtain ⟨C0, hC0⟩ := hK_cpt.exists_bound_of_continuousOn (hD2_cont.mono hK_sub)
  let C : ℝ := max C0 0
  refine ⟨C, le_max_right _ _, fun A ν hA hν ↦ ?_⟩
  have hslice_sub (s : ℝ) (hs : |s| < 3 / 2 * δ) : (A, ν, s) ∈ U := by
    refine ⟨isUnit_id_add_of_norm_lt_one ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖A‖ ≤ (3 / 2 * δ) * M := mul_le_mul hs.le hA (norm_nonneg _) (by positivity)
        _ = 3 / 2 * (δ * M) := by ring
        _ ≤ 3 / 2 * (1 / 2) := by linarith
        _ < 1 := by norm_num
    · intro h0; dsimp only at h0; rw [h0, norm_zero] at hν; norm_num at hν
  let γ : ℝ → (E →L[ℝ] E) × E × ℝ := fun s ↦ (A, ν, s)
  have hγ_d (s : ℝ) : HasDerivAt γ e_t s :=
    (hasDerivAt_const s A).prodMk ((hasDerivAt_const s ν).prodMk (hasDerivAt_id s))
  have hγ_cd : ContDiff ℝ 2 γ :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  let f : ℝ → ℝ := fun s ↦ Φ (γ s)
  have hf_cd_at (s : ℝ) (hs : |s| < 3 / 2 * δ) : ContDiffAt ℝ 2 f s := by
    change ContDiffAt ℝ 2 (Φ ∘ γ) s
    exact (hΦ_cd.contDiffAt (hU_open.mem_nhds (hslice_sub s hs))).comp s hγ_cd.contDiffAt
  have hf_d2_eq (s : ℝ) (hs : s ∈ Icc (-δ) δ) :
      deriv (deriv f) s = fderiv ℝ (fderiv ℝ Φ) (A, ν, s) e_t e_t := by
    have hhs : |s| < 3 / 2 * δ := (abs_le.mpr hs).trans_lt (by linarith)
    have hΦ_d2 : ContDiffAt ℝ 2 Φ (γ s) :=
      hΦ_cd.contDiffAt (hU_open.mem_nhds (hslice_sub s hhs))
    have h1_ev : ∀ᶠ r in 𝓝 s, deriv f r = fderiv ℝ Φ (γ r) e_t := by
      filter_upwards [(continuous_abs.tendsto s).eventually (Iio_mem_nhds hhs)] with r hr
      have hΦ_r : DifferentiableAt ℝ Φ (γ r) :=
        (hΦ_cd.contDiffAt (hU_open.mem_nhds (hslice_sub r hr))).differentiableAt (by norm_num)
      exact (hΦ_r.hasFDerivAt.comp_hasDerivAt r (hγ_d r)).deriv
    have hDΦ_d : DifferentiableAt ℝ (fderiv ℝ Φ) (γ s) :=
      (hΦ_d2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        one_ne_zero
    have h2 : HasDerivAt (fun r ↦ fderiv ℝ Φ (γ r) e_t)
        (fderiv ℝ (fderiv ℝ Φ) (γ s) e_t e_t) s :=
      ((ContinuousLinearMap.apply ℝ ℝ e_t).hasFDerivAt.comp (γ s)
        hDΦ_d.hasFDerivAt).comp_hasDerivAt s (hγ_d s)
    exact (h2.congr_of_eventuallyEq h1_ev).deriv
  have hbd_f (s : ℝ) (hs : s ∈ Icc (-δ) δ) : |deriv (deriv f) s| ≤ C := by
    rw [hf_d2_eq s hs]
    have hpK : (A, ν, s) ∈ K :=
      ⟨mem_closedBall_zero_iff.mpr hA, mem_sphere_zero_iff_norm.mpr hν, hs⟩
    have h1 : |fderiv ℝ (fderiv ℝ Φ) (A, ν, s) e_t e_t| ≤ C0 := by
      simpa [Real.norm_eq_abs] using hC0 (A, ν, s) hpK
    exact h1.trans (le_max_left _ _)
  have hcd_open : ContDiffOn ℝ 2 f (Ioo (-(3 / 2 * δ)) (3 / 2 * δ)) := fun s hs ↦
    (hf_cd_at s (abs_lt.mpr hs)).contDiffWithinAt
  obtain ⟨hf0, _, hfd2⟩ := cofactorNorm_second_variation A hν
  have hres := symm_second_diff_bound_and_tendsto (δ := δ) (C := C) hδ (le_max_right _ _)
    hcd_open hbd_f hfd2
  simpa [f, Φ, γ, hf0] using hres

end SecondVariation

/-! ### Section 2: Graphical second fundamental form, Weingarten map, and normal variations -/

section GraphSecondFF

/-- Explicit symmetric square root `R(p) = I - (v (v + 1))⁻¹ (p ⊗ p)` of
`invGraphMetricMatrix p`, where `v = √(1 + ‖p‖²)`. -/
noncomputable def sqrtInvGraphMetricMatrix {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let v : ℝ := √(1 + ‖p‖ ^ 2)
  Matrix.of fun i j ↦ (if i = j then 1 else 0) - p i * p j / (v * (v + 1))

/-- Explicit inverse `I + (v + 1)⁻¹ (p ⊗ p)` of `sqrtInvGraphMetricMatrix p`. -/
noncomputable def invSqrtInvGraphMetricMatrix {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let v : ℝ := √(1 + ‖p‖ ^ 2)
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + p i * p j / (v + 1)

lemma sqrtInvGraphMetricMatrix_isSymm {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    (sqrtInvGraphMetricMatrix p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sqrtInvGraphMetricMatrix, Matrix.of_apply, eq_comm]
  ring

lemma sqrtInvGraphMetricMatrix_mul_self {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    sqrtInvGraphMetricMatrix p * sqrtInvGraphMetricMatrix p = invGraphMetricMatrix p := by
  set v : ℝ := √(1 + ‖p‖ ^ 2)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hv_sq : v ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsum_sq : (∑ j : Fin n, p j ^ 2) = v ^ 2 - 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]; linarith
  have hv1 : v + 1 ≠ 0 := by linarith
  ext i k
  simp only [Matrix.mul_apply, sqrtInvGraphMetricMatrix, Matrix.of_apply,
    invGraphMetricMatrix_apply]
  have hexp : (∑ j : Fin n,
      ((if i = j then (1 : ℝ) else 0) - p i * p j / (v * (v + 1))) *
      ((if j = k then (1 : ℝ) else 0) - p j * p k / (v * (v + 1)))) =
      (if i = k then (1 : ℝ) else 0) - 2 * (p i * p k) / (v * (v + 1)) +
        (p i * p k / (v * (v + 1)) ^ 2) * ∑ j : Fin n, p j ^ 2 := by
    have h1 : (∑ j : Fin n,
        ((if i = j then (1 : ℝ) else 0) - p i * p j / (v * (v + 1))) *
        ((if j = k then (1 : ℝ) else 0) - p j * p k / (v * (v + 1)))) =
        (∑ j : Fin n, if i = j then (if j = k then (1 : ℝ) else 0) else 0) -
        (∑ j : Fin n, if i = j then p j * p k / (v * (v + 1)) else 0) -
        (∑ j : Fin n, if j = k then p i * p j / (v * (v + 1)) else 0) +
        ∑ j : Fin n, (p i * p k / (v * (v + 1)) ^ 2) * p j ^ 2 := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> field_simp [hv_pos.ne', hv1] <;> ring
    rw [h1, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hexp, hsum_sq, ← hv_sq]
  field_simp [hv_pos.ne', hv1]
  ring

lemma sqrtInvGraphMetricMatrix_mul_invSqrt {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    sqrtInvGraphMetricMatrix p * invSqrtInvGraphMetricMatrix p = 1 := by
  set v : ℝ := √(1 + ‖p‖ ^ 2)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hv_sq : v ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsum_sq : (∑ j : Fin n, p j ^ 2) = v ^ 2 - 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]; linarith
  have hv1 : v + 1 ≠ 0 := by linarith
  ext i k
  simp only [Matrix.mul_apply, sqrtInvGraphMetricMatrix, invSqrtInvGraphMetricMatrix,
    Matrix.of_apply, Matrix.one_apply]
  have hexp : (∑ j : Fin n,
      ((if i = j then (1 : ℝ) else 0) - p i * p j / (v * (v + 1))) *
      ((if j = k then (1 : ℝ) else 0) + p j * p k / (v + 1))) =
      (if i = k then (1 : ℝ) else 0) + p i * p k / (v + 1) -
        p i * p k / (v * (v + 1)) -
        (p i * p k / (v * (v + 1) ^ 2)) * ∑ j : Fin n, p j ^ 2 := by
    have h1 : (∑ j : Fin n,
        ((if i = j then (1 : ℝ) else 0) - p i * p j / (v * (v + 1))) *
        ((if j = k then (1 : ℝ) else 0) + p j * p k / (v + 1))) =
        (∑ j : Fin n, if i = j then (if j = k then (1 : ℝ) else 0) else 0) +
        (∑ j : Fin n, if i = j then p j * p k / (v + 1) else 0) -
        (∑ j : Fin n, if j = k then p i * p j / (v * (v + 1)) else 0) -
        ∑ j : Fin n, (p i * p k / (v * (v + 1) ^ 2)) * p j ^ 2 := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> field_simp [hv_pos.ne', hv1] <;> ring
    rw [h1, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hexp, hsum_sq]
  field_simp [hv_pos.ne', hv1]
  ring

/-- The coordinate Hessian matrix `D²u(x)` in the standard basis of `ℝⁿ`. -/
noncomputable def graphHessianMatrix {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma graphHessianMatrix_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    graphHessianMatrix u x i j =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rfl

lemma graphHessianMatrix_isSymm {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    (graphHessianMatrix u x).IsSymm := by
  ext i j
  exact (hu.isSymmSndFDerivAt (by simp)).eq _ _

/-- Squared norm `|A_u(x)|² = Tr(S²) = v⁻² Tr((g⁻¹ D²u)²)` of the graphical second
fundamental form of `u` at `x`. -/
noncomputable def graphSecondFFNormSq {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (graphAreaElement u x)⁻¹ ^ 2 *
    Matrix.trace ((invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x) *
      (invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x))

lemma graphSecondFFNormSq_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphSecondFFNormSq u x =
      (graphAreaElement u x)⁻¹ ^ 2 *
        Matrix.trace ((invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x) *
          (invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x)) := by
  rfl

lemma graphSecondFFNormSq_eq_sum_sq {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    let R := sqrtInvGraphMetricMatrix (∇ u x)
    let M := R * graphHessianMatrix u x * R
    graphSecondFFNormSq u x =
      (graphAreaElement u x)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 := by
  intro R M
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      (sqrtInvGraphMetricMatrix_isSymm _).eq, (graphHessianMatrix_isSymm hu).eq,
      ← Matrix.mul_assoc]
  have htr : Matrix.trace ((invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x) *
        (invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x)) =
      Matrix.trace (M * M) := by
    rw [← sqrtInvGraphMetricMatrix_mul_self (∇ u x)]
    have hassoc : (R * R * graphHessianMatrix u x) * (R * R * graphHessianMatrix u x) =
        R * (R * graphHessianMatrix u x * R * R * graphHessianMatrix u x) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
    simp only [M, Matrix.mul_assoc]
  rw [graphSecondFFNormSq, htr, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := congrFun (congrFun hM_symm.eq i) j
  rw [hij, sq]

lemma graphSecondFFNormSq_nonneg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    0 ≤ graphSecondFFNormSq u x := by
  rw [graphSecondFFNormSq_eq_sum_sq hu]
  positivity

lemma graphSecondFFNormSq_eq_zero_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    graphSecondFFNormSq u x = 0 ↔ fderiv ℝ (fderiv ℝ u) x = 0 := by
  set R := sqrtInvGraphMetricMatrix (∇ u x)
  set Ri := invSqrtInvGraphMetricMatrix (∇ u x)
  set H := graphHessianMatrix u x
  set M := R * H * R
  have hRRi : R * Ri = 1 := sqrtInvGraphMetricMatrix_mul_invSqrt (∇ u x)
  have hRiR : Ri * R = 1 := by
    have hRi_symm : Ri.IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, Ri, invSqrtInvGraphMetricMatrix, Matrix.of_apply,
        eq_comm]; ring
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_one, hRi_symm.eq,
      (sqrtInvGraphMetricMatrix_isSymm _).eq, hRRi]
  rw [graphSecondFFNormSq_eq_sum_sq hu, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (inv_ne_zero (graphAreaElement_ne_zero u x)))]
  constructor
  · intro hsum
    have hM0 : M = 0 := by
      ext i j
      have h1 : ∀ a ∈ Finset.univ, ∑ b : Fin n, M a b ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum
      have h2 : ∀ b ∈ Finset.univ, M i b ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (h1 i (Finset.mem_univ i))
      exact sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))
    have hH0 : H = 0 := by
      calc H = (Ri * R) * H * (R * Ri) := by rw [hRiR, hRRi, Matrix.one_mul, Matrix.mul_one]
        _ = Ri * M * Ri := by simp only [M, Matrix.mul_assoc]
        _ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]
    ext v w
    have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    have hw : w = ∑ j : Fin n, w j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hv, map_sum, sum_apply]
    simp only [ContinuousLinearMap.map_smul, _root_.smul_apply, smul_eq_mul, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ ?_
    rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hij : H i j = 0 := congrFun (congrFun hH0 i) j
    rw [show fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      H i j from rfl, hij, mul_zero]
  · intro h0
    have hH0 : H = 0 := by ext i j; simp [H, graphHessianMatrix, h0]
    have hM0 : M = 0 := by simp [M, hH0]
    change ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 = 0
    rw [hM0]; simp

lemma graphSecondFFNormSq_at_grad_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hp : ∇ u x = 0) :
    graphSecondFFNormSq u x = ∑ i : Fin n, ∑ j : Fin n, (graphHessianMatrix u x i j) ^ 2 := by
  rw [graphSecondFFNormSq_eq_sum_sq hu, graphAreaElement_apply, hp, norm_zero]
  have hR : sqrtInvGraphMetricMatrix (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
    ext i j; simp [sqrtInvGraphMetricMatrix, Matrix.one_apply]
  simp [hR]

lemma graphSecondFFNormSq_eq_trace_sq_shapeOperator {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    let S := shapeOperator (graphImmersion u) x (graphUpwardNormal u x)
    graphSecondFFNormSq u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (S ∘ₗ S) := by
  intro S
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b S =
      (graphAreaElement u x)⁻¹ •
        (invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x) := by
    ext i k
    rw [LinearMap.toMatrix_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    have hbk : b k = EuclideanSpace.single k (1 : ℝ) := by simp [b]
    rw [hbk, shapeOperator_graphImmersion_graphUpwardNormal hu]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : graphHessianMatrix u x j k = graphHessianMatrix u x k j :=
      congrFun (congrFun (graphHessianMatrix_isSymm hu).eq k) j
    rw [hsymm]; rfl
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b, hmat,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, ← sq, Matrix.trace_smul,
    smul_eq_mul, graphSecondFFNormSq]

lemma contDiffOn_graphUpwardNormal {n k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u s) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (graphUpwardNormal u) s := by
  have hf1 : ContDiffOn ℝ (k : WithTop ℕ∞) (fderiv ℝ u) s :=
    hu.fderiv_of_isOpen hs (by push_cast; rfl)
  have hcoord (i : Fin n) : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ (∇ u x) i) s := by
    have heq : (fun x ↦ (∇ u x) i) = fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) :=
      funext fun x ↦ gradient_euclidean_apply u x i
    rw [heq]; exact hf1.clm_apply contDiffOn_const
  have hsq : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ 1 + ‖∇ u x‖ ^ 2) s := by
    have heq : (fun x ↦ 1 + ‖∇ u x‖ ^ 2) = fun x ↦ 1 + ∑ i : Fin n, ((∇ u x) i) ^ 2 :=
      funext fun x ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    exact contDiffOn_const.add (ContDiffOn.sum fun i _ ↦ (hcoord i).pow 2)
  have hv_inv : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ (graphAreaElement u x)⁻¹) s := by
    have heq : graphAreaElement u = fun y ↦ √(1 + ‖∇ u y‖ ^ 2) :=
      funext fun y ↦ graphAreaElement_apply u y
    have hsqrt : ContDiffOn ℝ (k : WithTop ℕ∞) (graphAreaElement u) s := by
      rw [heq]; exact hsq.sqrt fun x _ ↦ by positivity
    exact hsqrt.inv fun x _ ↦ graphAreaElement_ne_zero u x
  have hrep : graphUpwardNormal u = fun x ↦
      (∑ i : Fin n, (-(graphAreaElement u x)⁻¹ * (∇ u x) i) •
        EuclideanSpace.single i.castSucc (1 : ℝ)) +
      (graphAreaElement u x)⁻¹ • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
    ext x j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [Fin.castSucc_ne_last]
    · simp [Fin.castSucc_inj, Pi.single_apply, Fin.castSucc_ne_last]
  rw [hrep]
  exact (ContDiffOn.sum fun i _ ↦ (hv_inv.neg.mul (hcoord i)).smul contDiffOn_const).add
    (hv_inv.smul contDiffOn_const)

lemma contDiffOn_graphSecondFFNormSq {n k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) u s) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (graphSecondFFNormSq u) s := by
  have hf1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ u) s :=
    hu.fderiv_of_isOpen hs (by push_cast; rfl)
  have hf2 : ContDiffOn ℝ (k : WithTop ℕ∞) (fderiv ℝ (fderiv ℝ u)) s :=
    hf1.fderiv_of_isOpen hs (by push_cast; rfl)
  have hgrad (i : Fin n) : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ (∇ u x) i) s := by
    have heq : (fun x ↦ (∇ u x) i) = fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) :=
      funext fun x ↦ gradient_euclidean_apply u x i
    rw [heq]
    exact (hf1.of_le (by norm_cast; omega)).clm_apply contDiffOn_const
  have hden : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ 1 + ‖∇ u x‖ ^ 2) s := by
    have heq : (fun x ↦ 1 + ‖∇ u x‖ ^ 2) = fun x ↦ 1 + ∑ i : Fin n, ((∇ u x) i) ^ 2 :=
      funext fun x ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]; exact contDiffOn_const.add (ContDiffOn.sum fun i _ ↦ (hgrad i).pow 2)
  have hinv_sq :
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ (graphAreaElement u x)⁻¹ ^ 2) s := by
    have heq : (fun x ↦ (graphAreaElement u x)⁻¹ ^ 2) =
        fun x ↦ (1 + ‖∇ u x‖ ^ 2)⁻¹ :=
      funext fun x ↦ by rw [inv_pow, sq_graphAreaElement]
    rw [heq]; exact hden.inv fun x _ ↦ by positivity
  have hg (i j : Fin n) :
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ invGraphMetricMatrix (∇ u x) i j) s := by
    have heq : (fun x ↦ invGraphMetricMatrix (∇ u x) i j) =
        fun x ↦ (if i = j then (1 : ℝ) else 0) -
          (∇ u x) i * (∇ u x) j / (1 + ‖∇ u x‖ ^ 2) :=
      funext fun x ↦ invGraphMetricMatrix_apply (∇ u x) i j
    rw [heq]
    exact contDiffOn_const.sub (((hgrad i).mul (hgrad j)).div hden fun x _ ↦ by positivity)
  have hH (i j : Fin n) :
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ graphHessianMatrix u x i j) s :=
    (hf2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hM (i j : Fin n) :
      ContDiffOn ℝ (k : WithTop ℕ∞)
        (fun x ↦ (invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x) i j) s := by
    have heq : (fun x ↦ (invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x) i j) =
        fun x ↦ ∑ l : Fin n, invGraphMetricMatrix (∇ u x) i l * graphHessianMatrix u x l j :=
      funext fun x ↦ Matrix.mul_apply
    rw [heq]; exact ContDiffOn.sum fun l _ ↦ (hg i l).mul (hH l j)
  refine hinv_sq.mul ?_
  have htr : (fun x ↦ Matrix.trace ((invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x) *
        (invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x))) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        (invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x) i j *
        (invGraphMetricMatrix (∇ u x) * graphHessianMatrix u x) j i :=
    funext fun x ↦ by simp [Matrix.trace, Matrix.mul_apply]
  rw [htr]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hM i j).mul (hM j i)

/-- **Weingarten equation** on a `C²` graph: `Dν_u(x) v = -DX_u(x) (S_u(x) v)`. -/
theorem fderiv_graphUpwardNormal {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (graphUpwardNormal u) x v =
      -fderiv ℝ (graphImmersion u) x
        (shapeOperator (graphImmersion u) x (graphUpwardNormal u x) v) := by
  obtain ⟨U₀, hU₀_nhds, huU₀⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U, hUU₀, hU_open, hUx⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
  have huU : ContDiffOn ℝ 2 u U := huU₀.mono hUU₀
  have hN_cd : ContDiffOn ℝ 1 (graphUpwardNormal u) U :=
    contDiffOn_graphUpwardNormal (k := 1) hU_open (by simpa using huU)
  have hN_diff : DifferentiableAt ℝ (graphUpwardNormal u) x :=
    (hN_cd.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hUx)
  have hu_diff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hX_cd : ContDiffAt ℝ 2 (graphImmersion u) x := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      ∑ i : Fin n,
        (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1 : ℝ))
    have hrep : graphImmersion u = fun y ↦
        L y + u y • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext y j
      simp only [L, PiLp.add_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
        simp [Fin.castSucc_ne_last, Fin.castSucc_inj, Pi.single_apply]
    rw [hrep]
    exact L.contDiff.contDiffAt.add (hu.smul contDiffAt_const)
  have hN_orth : ⟪graphUpwardNormal u x, fderiv ℝ (graphUpwardNormal u) x v⟫ = 0 := by
    have h1 := hN_diff.hasFDerivAt.inner ℝ hN_diff.hasFDerivAt
    have hconst :
        (fun y ↦ ⟪graphUpwardNormal u y, graphUpwardNormal u y⟫) = fun _ ↦ (1 : ℝ) :=
      funext fun y ↦ by rw [real_inner_self_eq_norm_sq, norm_graphUpwardNormal_eq_one, one_pow]
    have h0 :
        fderiv ℝ (fun y ↦ ⟪graphUpwardNormal u y, graphUpwardNormal u y⟫) x v = 0 := by
      rw [hconst]; simp
    rw [h1.fderiv] at h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, real_inner_comm] at h0
    linarith
  have horth_tan (w : EuclideanSpace ℝ (Fin n)) :
      ⟪fderiv ℝ (graphImmersion u) x w,
        fderiv ℝ (graphUpwardNormal u) x v +
          fderiv ℝ (graphImmersion u) x
            (shapeOperator (graphImmersion u) x (graphUpwardNormal u x) v)⟫ = 0 := by
    have hXw_diff : HasFDerivAt (fun y ↦ fderiv ℝ (graphImmersion u) y w)
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) w).comp
          (fderiv ℝ (fderiv ℝ (graphImmersion u)) x)) x := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) w).hasFDerivAt.comp x
          ((hX_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
            one_ne_zero).hasFDerivAt)
    have hprod := hN_diff.hasFDerivAt.inner ℝ hXw_diff
    have hev : (fun y ↦ ⟪graphUpwardNormal u y, fderiv ℝ (graphImmersion u) y w⟫) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hUx] with y hy
      have hy_diff : DifferentiableAt ℝ u y :=
        (huU.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hy)
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (K := (fderiv ℝ (graphImmersion u) y).range) ⟨w, rfl⟩
        (graphUpwardNormal_mem_orthogonal hy_diff)
    have h0 :
        fderiv ℝ (fun y ↦ ⟪graphUpwardNormal u y, fderiv ℝ (graphImmersion u) y w⟫) x v =
          0 := by
      rw [hev.fderiv_eq]; simp
    rw [hprod.fderiv] at h0
    have h0' : ⟪fderiv ℝ (graphImmersion u) x w, fderiv ℝ (graphUpwardNormal u) x v⟫ +
        ⟪graphUpwardNormal u x, fderiv ℝ (fderiv ℝ (graphImmersion u)) x v w⟫ = 0 := by
      simpa [real_inner_comm, add_comm] using h0
    have hS_eq : ⟪fderiv ℝ (graphImmersion u) x w,
        fderiv ℝ (graphImmersion u) x
          (shapeOperator (graphImmersion u) x (graphUpwardNormal u x) v)⟫ =
        ⟪graphUpwardNormal u x, fderiv ℝ (fderiv ℝ (graphImmersion u)) x v w⟫ := by
      rw [real_inner_comm,
        inner_fderiv_shapeOperator_apply (injective_fderiv_graphImmersion hu_diff),
        inner_secondFundamentalForm_apply_of_mem_orthogonal
          (graphUpwardNormal_mem_orthogonal hu_diff)]
    rw [inner_add_right, hS_eq]; exact h0'
  set z := fderiv ℝ (graphUpwardNormal u) x v +
    fderiv ℝ (graphImmersion u) x (shapeOperator (graphImmersion u) x (graphUpwardNormal u x) v)
  have hz_mem : z ∈ (fderiv ℝ (graphImmersion u) x).rangeᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨w, rfl⟩; rw [real_inner_comm]; exact horth_tan w
  have hz_N : ⟪graphUpwardNormal u x, z⟫ = 0 := by
    rw [inner_add_right, hN_orth, zero_add, real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (K := (fderiv ℝ (graphImmersion u) x).range) ⟨_, rfl⟩
      (graphUpwardNormal_mem_orthogonal hu_diff)
  have hz0 : z = 0 := by
    rw [(mem_orthogonal_fderiv_graphImmersion_iff hu_diff).mp hz_mem, hz_N, zero_smul]
  exact eq_neg_of_add_eq_zero_left hz0

/-- **Intrinsic normal-variation trace formula**: for any scaled/rotated `C²` graph chart
`φ(y) = x₀ + r • Q (graphImmersion u y)` and any `C¹` vector field `V` agreeing with
`ψ • (σ • Q ∘ graphUpwardNormal u)` along the graph near `y`, letting `A = DV(φ y)` and
`B = P_ν ∘ A ∘ P_ν`, we have:
1. `P_ν (A† ν) = P_ν (∇ ψ (φ y))`,
2. `Tr(B) = -(σ * ψ(φ y) / r) * H_u(y)`,
3. `Tr(B²) = (ψ(φ y) / r)² * |A_u(y)|²`. -/
theorem trace_tangential_and_sq_of_normal_variation {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u y) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {V : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hψ : DifferentiableAt ℝ ψ (x₀ + r • Q (graphImmersion u y)))
    (hV : DifferentiableAt ℝ V (x₀ + r • Q (graphImmersion u y)))
    (hV_eq : ∀ᶠ y' in 𝓝 y, V (x₀ + r • Q (graphImmersion u y')) =
      ψ (x₀ + r • Q (graphImmersion u y')) • (σ • Q (graphUpwardNormal u y'))) :
    let z := x₀ + r • Q (graphImmersion u y)
    let ν := σ • Q (graphUpwardNormal u y)
    let A := fderiv ℝ V z
    let B := (tangentialProj ν).comp (A.comp (tangentialProj ν))
    tangentialProj ν (A.adjoint ν) = tangentialProj ν (∇ ψ z) ∧
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) B.toLinearMap =
      -(σ * ψ z / r) * graphMeanCurvature u y ∧
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (B.comp B).toLinearMap =
      (ψ z / r) ^ 2 * graphSecondFFNormSq u y := by
  intro z ν A B
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hν : ‖ν‖ = 1 := by
    simp [ν, norm_smul, Real.norm_eq_abs, hσ_abs, Q.norm_map, norm_graphUpwardNormal_eq_one]
  have hu_diff : DifferentiableAt ℝ u y := hu.differentiableAt (by norm_num)
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y' ↦ x₀ + r • Q (graphImmersion u y')
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    r • Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (graphImmersion u) y)
  have hX_diff : DifferentiableAt ℝ (graphImmersion u) y := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      ∑ i : Fin n,
        (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1 : ℝ))
    have hrep : graphImmersion u = fun y' ↦
        L y' + u y' • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext y' j
      simp only [L, PiLp.add_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
        simp [Fin.castSucc_ne_last, Fin.castSucc_inj, Pi.single_apply]
    rw [hrep]
    exact L.differentiableAt.add (hu_diff.smul_const _)
  have hφ_d : HasFDerivAt φ T y := by
    have h1 := (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
      hX_diff.hasFDerivAt).const_smul r
    simpa [φ, T, Function.comp_def] using h1.const_add x₀
  have hT_orth (v : EuclideanSpace ℝ (Fin n)) : ⟪ν, T v⟫ = 0 := by
    change ⟪σ • Q (graphUpwardNormal u y), r • Q (fderiv ℝ (graphImmersion u) y v)⟫ = 0
    rw [real_inner_smul_left, real_inner_smul_right, Q.inner_map_map, real_inner_comm]
    have h0 : ⟪fderiv ℝ (graphImmersion u) y v, graphUpwardNormal u y⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (K := (fderiv ℝ (graphImmersion u) y).range) ⟨v, rfl⟩
        (graphUpwardNormal_mem_orthogonal hu_diff)
    rw [h0, mul_zero, mul_zero]
  have hT_proj (v : EuclideanSpace ℝ (Fin n)) : tangentialProj ν (T v) = T v := by
    rw [tangentialProj_apply, hT_orth v, zero_smul, sub_zero]
  have hT_inj : Injective T := by
    intro v w hvw
    have h1 : Q (fderiv ℝ (graphImmersion u) y v) = Q (fderiv ℝ (graphImmersion u) y w) :=
      smul_right_injective _ hr.ne' hvw
    exact injective_fderiv_graphImmersion hu_diff (Q.injective h1)
  obtain ⟨U₀, hU₀_nhds, huU₀⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U, hUU₀, hU_open, hUy⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
  have huU : ContDiffOn ℝ 2 u U := huU₀.mono hUU₀
  have hN_diff : DifferentiableAt ℝ (graphUpwardNormal u) y :=
    ((contDiffOn_graphUpwardNormal (k := 1) hU_open (by simpa using huU)).differentiableOn
      one_ne_zero).differentiableAt (hU_open.mem_nhds hUy)
  let S := shapeOperator (graphImmersion u) y (graphUpwardNormal u y)
  have hAT (v : EuclideanSpace ℝ (Fin n)) :
      A (T v) = fderiv ℝ ψ z (T v) • ν - (σ * ψ z / r) • T (S v) := by
    have hL := hV.hasFDerivAt.comp y hφ_d
    have hψφ : HasFDerivAt (fun y' ↦ ψ (φ y')) ((fderiv ℝ ψ z).comp T) y :=
      hψ.hasFDerivAt.comp y hφ_d
    have hNφ : HasFDerivAt (fun y' ↦ σ • Q (graphUpwardNormal u y'))
        (σ • Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (fderiv ℝ (graphUpwardNormal u) y)) y :=
      (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
        hN_diff.hasFDerivAt).const_smul σ
    have hR := (hψφ.smul hNφ).congr_of_eventuallyEq hV_eq
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] _ ↦ L v)
      (hL.unique hR)
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply] at heq
    change A (T v) = _ at heq
    rw [heq, fderiv_graphUpwardNormal hu v]
    have hQneg : Q.toContinuousLinearEquiv.toContinuousLinearMap
        (-fderiv ℝ (graphImmersion u) y (S v)) =
        -Q (fderiv ℝ (graphImmersion u) y (S v)) := map_neg Q _
    have hTr : T (S v) = r • Q (fderiv ℝ (graphImmersion u) y (S v)) := rfl
    change ψ (φ y) • σ • Q.toContinuousLinearEquiv.toContinuousLinearMap
        (-fderiv ℝ (graphImmersion u) y (S v)) +
        fderiv ℝ ψ z (T v) • ν =
      fderiv ℝ ψ z (T v) • ν - (σ * ψ z / r) • T (S v)
    rw [hQneg, smul_neg, smul_neg, hTr, smul_smul (ψ (φ y)), smul_smul (σ * ψ z / r),
      div_mul_cancel₀ _ hr.ne', sub_eq_add_neg, mul_comm σ (ψ z)]
    exact add_comm _ _
  -- Linear isomorphism `Φ : ℝⁿ × ℝ ≃ₗ[ℝ] ℝ^{n+1}`, `(v, c) ↦ T v + c • ν`.
  let Φ_lm : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun p ↦ T p.1 + p.2 • ν
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_smul, RingHom.id_apply,
          smul_eq_mul] }
  have hΦ_inj : Injective Φ_lm := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, c⟩ h0
    have hc : c = 0 := by
      have hi := congrArg (fun w ↦ ⟪ν, w⟫) h0
      simp only [Φ_lm, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, hT_orth v, zero_add,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
        inner_zero_right] at hi
      exact hi
    have hv : v = 0 := hT_inj (by simpa [Φ_lm, hc] using h0)
    exact Prod.ext hv hc
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  let Φ : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearEquiv.ofBijective Φ_lm
      ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj⟩
  have hΦ_apply (q : EuclideanSpace ℝ (Fin n) × ℝ) : Φ q = T q.1 + q.2 • ν := rfl
  have hB_Φ (p : EuclideanSpace ℝ (Fin n) × ℝ) :
      B (Φ p) = Φ ((-(σ * ψ z / r)) • S p.1, 0) := by
    have hP : tangentialProj ν (Φ p) = T p.1 := by
      rw [hΦ_apply, map_add, map_smul, hT_proj, tangentialProj_self hν, smul_zero, add_zero]
    have hPν0 : tangentialProj ν (fderiv ℝ ψ z (T p.1) • ν) = 0 := by
      rw [map_smul, tangentialProj_self hν, smul_zero]
    have hPT0 : tangentialProj ν ((σ * ψ z / r) • T (S p.1)) = (σ * ψ z / r) • T (S p.1) := by
      rw [map_smul, hT_proj]
    rw [hΦ_apply]
    change tangentialProj ν (A (tangentialProj ν (Φ p))) =
      T ((-(σ * ψ z / r)) • S p.1) + (0 : ℝ) • ν
    rw [hP, hAT p.1, map_sub, hPν0, hPT0, zero_sub, map_smul, neg_smul, zero_smul, add_zero]
  let c₀ : ℝ := -(σ * ψ z / r)
  have hconj : Φ.symm.toLinearMap ∘ₗ B.toLinearMap ∘ₗ Φ.toLinearMap =
      (c₀ • S).prodMap (0 : ℝ →ₗ[ℝ] ℝ) := by
    refine LinearMap.ext fun p ↦ ?_
    change Φ.symm (B (Φ p)) = (c₀ • S p.1, 0)
    rw [hB_Φ p, LinearEquiv.symm_apply_apply]
  have hconj2 : Φ.symm.toLinearMap ∘ₗ (B.comp B).toLinearMap ∘ₗ Φ.toLinearMap =
      ((c₀ • S) ∘ₗ (c₀ • S)).prodMap (0 : ℝ →ₗ[ℝ] ℝ) := by
    have hcomp : Φ.symm.toLinearMap ∘ₗ (B.comp B).toLinearMap ∘ₗ Φ.toLinearMap =
        (Φ.symm.toLinearMap ∘ₗ B.toLinearMap ∘ₗ Φ.toLinearMap) ∘ₗ
          (Φ.symm.toLinearMap ∘ₗ B.toLinearMap ∘ₗ Φ.toLinearMap) :=
      LinearMap.ext fun p ↦ by simp
    rw [hcomp, hconj]
    exact LinearMap.ext fun p ↦ by simp
  refine ⟨?_, ?_, ?_⟩
  · refine ext_inner_right ℝ fun w ↦ ?_
    obtain ⟨⟨v, c⟩, rfl⟩ := Φ.surjective w
    have hPν (u' : EuclideanSpace ℝ (Fin (n + 1))) : ⟪tangentialProj ν u', c • ν⟫ = 0 := by
      rw [real_inner_smul_right, real_inner_comm, inner_tangentialProj_self hν, mul_zero]
    have h1 : ⟪ν, fderiv ℝ ψ z (T v) • ν⟫ = fderiv ℝ ψ z (T v) := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    have h2 : ⟪ν, (σ * ψ z / r) • T (S v)⟫ = 0 := by
      rw [real_inner_smul_right, hT_orth, mul_zero]
    change ⟪tangentialProj ν (A.adjoint ν), T v + c • ν⟫ =
      ⟪tangentialProj ν (∇ ψ z), T v + c • ν⟫
    rw [inner_add_right, inner_add_right, hPν, hPν, add_zero, add_zero,
      inner_tangentialProj_left, inner_tangentialProj_left, hT_proj,
      ContinuousLinearMap.adjoint_inner_left, hAT v, inner_sub_right, h1, h2, sub_zero,
      inner_gradient_left]
  · rw [← LinearMap.trace_conj' B.toLinearMap Φ.symm, LinearEquiv.conj_apply,
      LinearEquiv.symm_symm, LinearMap.comp_assoc, hconj, LinearMap.trace_prodMap', map_zero,
      add_zero, map_smul, smul_eq_mul, ← graphMeanCurvature_eq_trace_shapeOperator]
  · rw [← LinearMap.trace_conj' (B.comp B).toLinearMap Φ.symm, LinearEquiv.conj_apply,
      LinearEquiv.symm_symm, LinearMap.comp_assoc, hconj2, LinearMap.trace_prodMap', map_zero,
      add_zero,
      show (c₀ • S) ∘ₗ (c₀ • S) = (c₀ ^ 2) • (S ∘ₗ S) by
        ext v; simp [sq, mul_smul],
      map_smul, smul_eq_mul, ← graphSecondFFNormSq_eq_trace_sq_shapeOperator hu]
    have hc₀_sq : c₀ ^ 2 = (ψ z / r) ^ 2 := by
      dsimp only [c₀]
      calc (-(σ * ψ z / r)) ^ 2 = σ ^ 2 * (ψ z / r) ^ 2 := by ring
        _ = (ψ z / r) ^ 2 := by rw [hσ, one_mul]
    rw [hc₀_sq]

end GraphSecondFF

end TauCeti
