module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Analysis.Fredholm.Adjoint

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Block Schur Complements, the Analytic Fredholm Theorem, and Meromorphic Resolvents

Holomorphic perturbation and meromorphic inversion for bounded Fredholm operators between complex
Banach spaces (Bleher, 1966; Steinberg, 1968; Gohberg–Sigal, 1971):

1. **Block Schur complement (`PaperLib.ContinuousLinearMap.FredholmPackage`)**: finite-dimensional
   Schur complement $S = D - C A^{-1} B$ (`schurComplement`), bijectivity/invertibility
   equivalences, explicit inverse $T^{-1} = \iota_{E_1} A^{-1} \pi_{F_1} + L_1 S^{-1} L_2$
   (`schurBlockInverse`), and analytic determinant / Cramer–adjugate inversion (`toFinMatrix`,
   `ofFinMatrix`).
2. **The Analytic Fredholm Theorem (`analytic_fredholm_dichotomy`)**: index constancy and dichotomy
   for holomorphic Fredholm families on open connected $U \subseteq \mathbb{C}$, with finite-rank
   Laurent principal parts (`laurentPrincipalPart`, `HasFiniteRankPoleAt`).
3. **Compact-perturbation alternative (`analytic_fredholm_one_sub_compact`)**: meromorphic
   inversion of $I_E - K(z)$ for holomorphic compact $K(z) \in \mathcal{K}(E)$, with
   infinite-dimensional witnesses on $\ell^2(\mathbb{N}; \mathbb{C})$ for both branches.

## Main declarations

- `PaperLib.ContinuousLinearMap.FredholmPackage.projDom₀`, `projDom₀_def`,
  `PaperLib.ContinuousLinearMap.FredholmPackage.projCodom₀`, `projCodom₀_def`,
  `PaperLib.ContinuousLinearMap.FredholmPackage.schurComplement`,
  `PaperLib.ContinuousLinearMap.FredholmPackage.schurRightLift`,
  `PaperLib.ContinuousLinearMap.FredholmPackage.schurLeftProj`,
  `PaperLib.ContinuousLinearMap.FredholmPackage.schurBlockInverse`,
  `PaperLib.ContinuousLinearMap.FredholmPackage.bijective_iff_bijective_schurComplement`,
  `PaperLib.ContinuousLinearMap.FredholmPackage.isInvertible_iff_isInvertible_schurComplement`,
  `PaperLib.ContinuousLinearMap.FredholmPackage.inverse_eq_schurBlockInverse`
- `PaperLib.ContinuousLinearMap.toFinMatrix`, `PaperLib.ContinuousLinearMap.ofFinMatrix`,
  `PaperLib.ContinuousLinearMap.bijective_iff_det_toFinMatrix_ne_zero`,
  `PaperLib.ContinuousLinearMap.inverse_eq_ofFinMatrix_adjugate`,
  `PaperLib.ContinuousLinearMap.analyticAt_det_and_adjugate_toFinMatrix`
- `PaperLib.ContinuousLinearMap.laurentPrincipalPart`,
  `PaperLib.ContinuousLinearMap.laurentPrincipalPart_apply`,
  `PaperLib.ContinuousLinearMap.laurentPrincipalPart_zero`,
  `PaperLib.ContinuousLinearMap.laurentPrincipalPart_congr`,
  `PaperLib.ContinuousLinearMap.laurentPrincipalPart_order_eq`,
  `PaperLib.ContinuousLinearMap.laurentPrincipalPart_coeff_eq`,
  `PaperLib.ContinuousLinearMap.differentiableOn_laurentPrincipalPart`,
  `PaperLib.ContinuousLinearMap.hasFiniteRange_laurentPrincipalPart`,
  `PaperLib.ContinuousLinearMap.isCompactOperator_laurentPrincipalPart`
- `PaperLib.ContinuousLinearMap.fredholmSingularSet`,
  `PaperLib.ContinuousLinearMap.fredholmResolvent`,
  `PaperLib.ContinuousLinearMap.index_eq_of_differentiableOn_isFredholm`,
  `PaperLib.ContinuousLinearMap.not_bijective_of_index_ne_zero`,
  `PaperLib.ContinuousLinearMap.HasFiniteRankPoleAt`,
  `PaperLib.ContinuousLinearMap.analytic_fredholm_dichotomy`,
  `PaperLib.ContinuousLinearMap.fredholmPoleOrder`,
  `PaperLib.ContinuousLinearMap.fredholmPolarCoeff`,
  `PaperLib.ContinuousLinearMap.fredholmPoleOrder_eq_of_laurent`,
  `PaperLib.ContinuousLinearMap.fredholmPolarCoeff_eq_of_laurent`
- `PaperLib.ContinuousLinearMap.analytic_fredholm_one_sub_compact`,
  `PaperLib.ContinuousLinearMap.lpCoordProjZero`
-/

public section
noncomputable section

namespace PaperLib

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

namespace FredholmPackage

section DomBlock
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  {T₀ : E →L[𝕜] F} (pkg : T₀.FredholmPackage)

/-- Continuous linear projection from `E` onto `pkg.decDom.X₀` along `pkg.decDom.X₁`. -/
@[expose] def projDom₀ : E →L[𝕜] pkg.decDom.X₀ :=
  pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm

/-- Definitional unfolding of `FredholmPackage.projDom₀`. -/
lemma projDom₀_def :
    projDom₀ pkg = pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm := rfl

/-- Pointwise evaluation of `FredholmPackage.projDom₀`. -/
@[simp, grind =] lemma projDom₀_apply (x : E) :
    projDom₀ pkg x = pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm x := rfl

/-- Right Schur column lift $L_1 = \iota_{E_0} - \iota_{E_1} A^{-1} B \colon E_0 \to E$. -/
@[expose] def schurRightLift (T : E →L[𝕜] F) (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) :
    pkg.decDom.X₀ →L[𝕜] E :=
  pkg.decDom.X₀.subtypeL -
    pkg.decDom.X₁.subtypeL ∘L A_inv ∘L (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₀.subtypeL)

/-- Definitional unfolding of `FredholmPackage.schurRightLift`. -/
lemma schurRightLift_def (T : E →L[𝕜] F) (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) :
    schurRightLift pkg T A_inv = pkg.decDom.X₀.subtypeL -
      pkg.decDom.X₁.subtypeL ∘L A_inv ∘L (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₀.subtypeL) := rfl

/-- Pointwise evaluation of `FredholmPackage.schurRightLift`. -/
@[simp, grind =] lemma schurRightLift_apply (T : E →L[𝕜] F)
    (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) (x₀ : pkg.decDom.X₀) :
    schurRightLift pkg T A_inv x₀ = (x₀ : E) - (A_inv (pkg.decCodom.proj (T x₀)) : E) := rfl
end DomBlock

section CodomBlock
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {T₀ : E →L[𝕜] F} (pkg : T₀.FredholmPackage)

/-- Continuous linear projection from `F` onto `pkg.decCodom.X₀` along `pkg.decCodom.X₁`. -/
@[expose] def projCodom₀ : F →L[𝕜] pkg.decCodom.X₀ :=
  pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm

/-- Definitional unfolding of `FredholmPackage.projCodom₀`. -/
lemma projCodom₀_def :
    projCodom₀ pkg = pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm :=
  rfl

/-- Pointwise evaluation of `FredholmPackage.projCodom₀`. -/
@[simp, grind =] lemma projCodom₀_apply (y : F) : projCodom₀ pkg y =
    pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm y := rfl

/-- Finite-dimensional Schur complement $S = D - C A^{-1} B \colon E_0 \to F_0$. -/
@[expose] def schurComplement (T : E →L[𝕜] F) (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) :
    pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₀ :=
  projCodom₀ pkg ∘L T ∘L pkg.decDom.X₀.subtypeL -
    (projCodom₀ pkg ∘L T ∘L pkg.decDom.X₁.subtypeL) ∘L A_inv ∘L
      (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₀.subtypeL)

/-- Definitional unfolding of `FredholmPackage.schurComplement`. -/
lemma schurComplement_def (T : E →L[𝕜] F) (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) :
    schurComplement pkg T A_inv = projCodom₀ pkg ∘L T ∘L pkg.decDom.X₀.subtypeL -
      (projCodom₀ pkg ∘L T ∘L pkg.decDom.X₁.subtypeL) ∘L A_inv ∘L
        (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₀.subtypeL) := rfl

/-- Pointwise evaluation of `FredholmPackage.schurComplement`. -/
@[simp, grind =] lemma schurComplement_apply (T : E →L[𝕜] F)
    (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) (x₀ : pkg.decDom.X₀) :
    schurComplement pkg T A_inv x₀ =
      projCodom₀ pkg (T x₀) - projCodom₀ pkg (T (A_inv (pkg.decCodom.proj (T x₀)))) := rfl

/-- Left Schur row projection $L_2 = \pi_{F_0} - C A^{-1} \pi_{F_1} \colon F \to F_0$. -/
@[expose] def schurLeftProj (T : E →L[𝕜] F) (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) :
    F →L[𝕜] pkg.decCodom.X₀ :=
  projCodom₀ pkg - (projCodom₀ pkg ∘L T ∘L pkg.decDom.X₁.subtypeL) ∘L A_inv ∘L pkg.decCodom.proj

/-- Definitional unfolding of `FredholmPackage.schurLeftProj`. -/
lemma schurLeftProj_def (T : E →L[𝕜] F) (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) :
    schurLeftProj pkg T A_inv = projCodom₀ pkg -
      (projCodom₀ pkg ∘L T ∘L pkg.decDom.X₁.subtypeL) ∘L A_inv ∘L pkg.decCodom.proj := rfl

/-- Pointwise evaluation of `FredholmPackage.schurLeftProj`. -/
@[simp, grind =] lemma schurLeftProj_apply (T : E →L[𝕜] F)
    (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) (y : F) :
    schurLeftProj pkg T A_inv y =
      projCodom₀ pkg y - projCodom₀ pkg (T (A_inv (pkg.decCodom.proj y))) := rfl
end CodomBlock

section BothBlock
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {T₀ : E →L[𝕜] F} (pkg : T₀.FredholmPackage)

/-- Explicit Schur block inverse $\iota_{E_1} A^{-1} \pi_{F_1} + L_1 S^{-1} L_2 \colon F \to E$. -/
@[expose] def schurBlockInverse (T : E →L[𝕜] F) (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁)
    (S_inv : pkg.decCodom.X₀ →L[𝕜] pkg.decDom.X₀) : F →L[𝕜] E :=
  pkg.decDom.X₁.subtypeL ∘L A_inv ∘L pkg.decCodom.proj +
    schurRightLift pkg T A_inv ∘L S_inv ∘L schurLeftProj pkg T A_inv

/-- Definitional unfolding of `FredholmPackage.schurBlockInverse`. -/
lemma schurBlockInverse_def (T : E →L[𝕜] F) (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁)
    (S_inv : pkg.decCodom.X₀ →L[𝕜] pkg.decDom.X₀) :
    schurBlockInverse pkg T A_inv S_inv = pkg.decDom.X₁.subtypeL ∘L A_inv ∘L pkg.decCodom.proj +
      schurRightLift pkg T A_inv ∘L S_inv ∘L schurLeftProj pkg T A_inv := rfl

/-- Pointwise evaluation of `FredholmPackage.schurBlockInverse`. -/
@[simp, grind =] lemma schurBlockInverse_apply (T : E →L[𝕜] F)
    (A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) (S_inv : pkg.decCodom.X₀ →L[𝕜] pkg.decDom.X₀)
    (y : F) : schurBlockInverse pkg T A_inv S_inv y = (A_inv (pkg.decCodom.proj y) : E) +
      schurRightLift pkg T A_inv (S_inv (schurLeftProj pkg T A_inv y)) := rfl

/-- Right triangular intertwining identity $T L_1 = \iota_{F_0} S$ when $A A^{-1} = I_{F_1}$. -/
theorem comp_schurRightLift (T : E →L[𝕜] F) {A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁}
    (hA_right : (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) ∘L A_inv =
      .id 𝕜 pkg.decCodom.X₁) :
    T ∘L schurRightLift pkg T A_inv = pkg.decCodom.X₀.subtypeL ∘L schurComplement pkg T A_inv := by
  ext x₀; simp only [comp_apply, Submodule.subtypeL_apply]
  have h1 : pkg.decCodom.proj (T (schurRightLift pkg T A_inv x₀)) = 0 := by
    have hA_ap := DFunLike.congr_fun hA_right (pkg.decCodom.proj (T x₀))
    simp only [schurRightLift_apply, comp_apply, Submodule.subtypeL_apply, map_sub, id_apply]
      at hA_ap ⊢; rw [hA_ap, sub_self]
  have h2 : projCodom₀ pkg (T (schurRightLift pkg T A_inv x₀)) =
      schurComplement pkg T A_inv x₀ := by
    simp only [schurRightLift_apply, schurComplement_apply, projCodom₀_apply, map_sub]
  rw [← Submodule.projectionL_add_projectionL_eq_self pkg.decCodom.isTopCompl
    (T (schurRightLift pkg T A_inv x₀))]
  simp only [projCodom₀, FredholmDecomposition.proj, ← Submodule.coe_projectionOntoL_apply]
    at h1 h2 ⊢; rw [h1, h2, ZeroMemClass.coe_zero, zero_add]

/-- Left triangular intertwining identity $L_2 T = S \pi_{E_0}$ when $A^{-1} A = I_{E_1}$. -/
theorem schurLeftProj_comp (T : E →L[𝕜] F) {A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁}
    (hA_left : A_inv ∘L (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) =
      .id 𝕜 pkg.decDom.X₁) :
    schurLeftProj pkg T A_inv ∘L T = schurComplement pkg T A_inv ∘L projDom₀ pkg := by
  ext x; conv_lhs => rw [comp_apply,
    (Submodule.projectionL_add_projectionL_eq_self pkg.decDom.isTopCompl x).symm]
  simp only [projDom₀_apply, FredholmDecomposition.proj, ← Submodule.coe_projectionOntoL_apply,
    map_add, comp_apply, schurLeftProj_apply, schurComplement_apply, projCodom₀_apply]
  have hA_ap := DFunLike.congr_fun hA_left
    (pkg.decDom.X₁.projectionOntoL pkg.decDom.X₀ pkg.decDom.isTopCompl x)
  simp only [comp_apply, id_apply, Submodule.subtypeL_apply, FredholmDecomposition.proj] at hA_ap ⊢
  rw [hA_ap]; abel_nf

private lemma apply_add_schurRightLift_eq (T : E →L[𝕜] F)
    {A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁}
    (hA_right : (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) ∘L A_inv =
      .id 𝕜 pkg.decCodom.X₁) (y : F) {x₀ : pkg.decDom.X₀}
    (hx₀ : schurComplement pkg T A_inv x₀ = schurLeftProj pkg T A_inv y) :
    T ((A_inv (pkg.decCodom.proj y) : E) + schurRightLift pkg T A_inv x₀) = y := by
  have hT_lift := DFunLike.congr_fun (comp_schurRightLift pkg T hA_right) x₀
  have hA_ap := DFunLike.congr_fun hA_right (pkg.decCodom.proj y)
  simp only [comp_apply, id_apply, Submodule.subtypeL_apply] at hT_lift hA_ap
  rw [map_add, hT_lift, hx₀, (Submodule.projectionL_add_projectionL_eq_self pkg.decCodom.isTopCompl
    (T (A_inv (pkg.decCodom.proj y)))).symm]
  conv_rhs => rw [(Submodule.projectionL_add_projectionL_eq_self pkg.decCodom.isTopCompl y).symm]
  simp only [schurLeftProj_apply, projCodom₀_apply, FredholmDecomposition.proj,
    ← Submodule.coe_projectionOntoL_apply, Submodule.coe_sub] at hA_ap ⊢; rw [hA_ap]; abel

/-- Right inverse identity $T (\iota_{E_1} A^{-1} \pi_{F_1} + L_1 S^{-1} L_2) = I_F$. -/
theorem comp_schurBlockInverse (T : E →L[𝕜] F) {A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁}
    {S_inv : pkg.decCodom.X₀ →L[𝕜] pkg.decDom.X₀}
    (hA_right : (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) ∘L A_inv =
      .id 𝕜 pkg.decCodom.X₁)
    (hS_right : schurComplement pkg T A_inv ∘L S_inv = .id 𝕜 pkg.decCodom.X₀) :
    T ∘L schurBlockInverse pkg T A_inv S_inv = .id 𝕜 F :=
  ext fun y ↦ apply_add_schurRightLift_eq pkg T hA_right y
    (DFunLike.congr_fun hS_right (schurLeftProj pkg T A_inv y))

/-- Left inverse identity $(\iota_{E_1} A^{-1} \pi_{F_1} + L_1 S^{-1} L_2) T = I_E$. -/
theorem schurBlockInverse_comp (T : E →L[𝕜] F) {A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁}
    {S_inv : pkg.decCodom.X₀ →L[𝕜] pkg.decDom.X₀}
    (hA_left : A_inv ∘L (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) =
      .id 𝕜 pkg.decDom.X₁)
    (hS_left : S_inv ∘L schurComplement pkg T A_inv = .id 𝕜 pkg.decDom.X₀) :
    schurBlockInverse pkg T A_inv S_inv ∘L T = .id 𝕜 E := by
  have hproj := schurLeftProj_comp pkg T hA_left; ext x
  have hproj_ap : schurLeftProj pkg T A_inv (T x) =
      schurComplement pkg T A_inv (projDom₀ pkg x) := DFunLike.congr_fun hproj x
  have hS_ap := DFunLike.congr_fun hS_left (projDom₀ pkg x)
  have hA_ap := DFunLike.congr_fun hA_left (pkg.decDom.proj x)
  simp only [comp_apply, id_apply, Submodule.subtypeL_apply] at hS_ap hA_ap
  have hx := (Submodule.projectionL_add_projectionL_eq_self pkg.decDom.isTopCompl x).symm
  simp only [comp_apply, schurBlockInverse_apply, hproj_ap, hS_ap, id_apply, schurRightLift_apply]
  have hTx : T x = T (pkg.decDom.proj x) + T (projDom₀ pkg x) := by
    conv_lhs => rw [hx]
    simp only [projDom₀_apply, FredholmDecomposition.proj, ← Submodule.coe_projectionOntoL_apply,
      map_add]
  rw [hTx]; conv_rhs => rw [hx]
  simp only [projDom₀_apply, FredholmDecomposition.proj, ← Submodule.coe_projectionOntoL_apply,
    map_add, Submodule.coe_add] at hA_ap ⊢; rw [hA_ap]; abel

/-- **Schur Complement Bijectivity Criterion**: `T` is bijective iff `schurComplement` is. -/
theorem bijective_iff_bijective_schurComplement (T : E →L[𝕜] F)
    {A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁}
    (hA_right : (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) ∘L A_inv =
      .id 𝕜 pkg.decCodom.X₁)
    (hA_left : A_inv ∘L (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) =
      .id 𝕜 pkg.decDom.X₁) :
    Function.Bijective T ↔ Function.Bijective (schurComplement pkg T A_inv) := by
  have hlift := comp_schurRightLift pkg T hA_right; have hproj := schurLeftProj_comp pkg T hA_left
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨fun x₀ y₀ hxy ↦ ?_, fun y₀ ↦ ?_⟩,
    fun ⟨hSinj, hSsurj⟩ ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩⟩
  · have hT_eq : T (schurRightLift pkg T A_inv x₀) = T (schurRightLift pkg T A_inv y₀) := by
      have h1 := DFunLike.congr_fun hlift x₀; have h2 := DFunLike.congr_fun hlift y₀
      simp only [comp_apply, Submodule.subtypeL_apply] at h1 h2; rw [h1, h2, hxy]
    simpa only [schurRightLift_apply, projDom₀_apply, map_sub,
      Submodule.projectionOntoL_apply_left, Submodule.projectionOntoL_apply_right, sub_zero]
      using congrArg (projDom₀ pkg) (hinj hT_eq)
  · obtain ⟨x, hx⟩ := hsurj (y₀ : F); refine ⟨projDom₀ pkg x, ?_⟩
    have hp := DFunLike.congr_fun hproj x; simp only [comp_apply] at hp; rw [← hp, hx]
    simp only [schurLeftProj_apply, projCodom₀_apply, Submodule.projectionOntoL_apply_left,
      Submodule.projectionOntoL_apply_right, ZeroMemClass.coe_zero, map_zero, sub_zero]
  · have h0 : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hp := DFunLike.congr_fun hproj (x - y); simp only [comp_apply, h0, map_zero] at hp
    have hp0 : projDom₀ pkg (x - y) = 0 := hSinj (by rw [← hp, map_zero])
    have hsub1 : x - y = (pkg.decDom.proj (x - y) : E) := by
      conv_lhs => rw [(Submodule.projectionL_add_projectionL_eq_self pkg.decDom.isTopCompl
        (x - y)).symm]
      simp only [projDom₀_apply, FredholmDecomposition.proj, ← Submodule.coe_projectionOntoL_apply]
        at hp0 ⊢; rw [hp0, ZeroMemClass.coe_zero, add_zero]
    have hA_ap := DFunLike.congr_fun hA_left (pkg.decDom.proj (x - y))
    simp only [comp_apply, id_apply, Submodule.subtypeL_apply] at hA_ap
    rw [← hsub1, h0, map_zero, map_zero] at hA_ap
    exact sub_eq_zero.mp (by rw [hsub1, ← hA_ap, ZeroMemClass.coe_zero])
  · obtain ⟨x₀, hx₀⟩ := hSsurj (schurLeftProj pkg T A_inv y)
    exact ⟨_, apply_add_schurRightLift_eq pkg T hA_right y hx₀⟩

/-- **Schur Complement Invertibility Criterion**: `T` is invertible iff `schurComplement` is. -/
theorem isInvertible_iff_isInvertible_schurComplement (T : E →L[𝕜] F)
    {A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁}
    (hA_right : (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) ∘L A_inv =
      .id 𝕜 pkg.decCodom.X₁)
    (hA_left : A_inv ∘L (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) =
      .id 𝕜 pkg.decDom.X₁) :
    T.IsInvertible ↔ (schurComplement pkg T A_inv).IsInvertible := by
  have hlift := comp_schurRightLift pkg T hA_right; have hproj := schurLeftProj_comp pkg T hA_left
  refine ⟨fun hT ↦ IsInvertible.of_inverse
    (g := projDom₀ pkg ∘L T.inverse ∘L pkg.decCodom.X₀.subtypeL) ?_ ?_, fun hS ↦
    IsInvertible.of_inverse (comp_schurBlockInverse pkg T hA_right hS.self_comp_inverse)
      (schurBlockInverse_comp pkg T hA_left hS.inverse_comp_self)⟩
  · ext y₀; have hp := DFunLike.congr_fun hproj (T.inverse (pkg.decCodom.X₀.subtypeL y₀))
    simp only [comp_apply, hT.self_apply_inverse] at hp ⊢; rw [← hp]
    simp only [schurLeftProj_apply, projCodom₀_apply, Submodule.subtypeL_apply,
      Submodule.projectionOntoL_apply_left, Submodule.projectionOntoL_apply_right,
      ZeroMemClass.coe_zero, map_zero, sub_zero, id_apply]
  · ext x₀; have hl := DFunLike.congr_fun hlift x₀
    simp only [comp_apply] at hl ⊢; rw [← hl, hT.inverse_apply_self]
    simp only [schurRightLift_apply, projDom₀_apply, map_sub,
      Submodule.projectionOntoL_apply_left, Submodule.projectionOntoL_apply_right, sub_zero,
      id_apply]

/-- **Explicit Schur Block Inverse Formula**:
`T.inverse = FredholmPackage.schurBlockInverse pkg T A_inv S_inv`. -/
theorem inverse_eq_schurBlockInverse (T : E →L[𝕜] F)
    {A_inv : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁} {S_inv : pkg.decCodom.X₀ →L[𝕜] pkg.decDom.X₀}
    (hA_right : (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) ∘L A_inv =
      .id 𝕜 pkg.decCodom.X₁)
    (hA_left : A_inv ∘L (pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL) =
      .id 𝕜 pkg.decDom.X₁)
    (hS_right : schurComplement pkg T A_inv ∘L S_inv = .id 𝕜 pkg.decCodom.X₀)
    (hS_left : S_inv ∘L schurComplement pkg T A_inv = .id 𝕜 pkg.decDom.X₀) :
    T.inverse = schurBlockInverse pkg T A_inv S_inv :=
  _root_.ContinuousLinearMap.inverse_eq
    (comp_schurBlockInverse pkg T hA_right hS_right) (schurBlockInverse_comp pkg T hA_left hS_left)
end BothBlock

end FredholmPackage

section FinDimMatrix
variable {d : ℕ} {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]

/-- Coordinate $d \times d$ complex matrix of `S : E₀ →L[ℂ] F₀` in `eDom` and `eCod`. -/
@[expose] def toFinMatrix (eDom : E₀ ≃L[ℂ] (Fin d → ℂ)) (eCod : F₀ ≃L[ℂ] (Fin d → ℂ))
    (S : E₀ →L[ℂ] F₀) : Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrix' (eCod.toLinearMap.comp (S.toLinearMap.comp eDom.symm.toLinearMap))

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.toFinMatrix`. -/
lemma toFinMatrix_def (eDom : E₀ ≃L[ℂ] (Fin d → ℂ)) (eCod : F₀ ≃L[ℂ] (Fin d → ℂ))
    (S : E₀ →L[ℂ] F₀) : toFinMatrix eDom eCod S =
      LinearMap.toMatrix' (eCod.toLinearMap.comp (S.toLinearMap.comp eDom.symm.toLinearMap)) := rfl

/-- Matrix entry `(i, j)` of `toFinMatrix eDom eCod S`. -/
@[simp, grind =] lemma toFinMatrix_apply (eDom : E₀ ≃L[ℂ] (Fin d → ℂ))
    (eCod : F₀ ≃L[ℂ] (Fin d → ℂ)) (S : E₀ →L[ℂ] F₀) (i j : Fin d) :
    toFinMatrix eDom eCod S i j = eCod (S (eDom.symm (Pi.single j 1))) i := rfl

/-- Continuous linear map `E₀ →L[ℂ] F₀` reconstructed from a $d \times d$ complex matrix `M`. -/
@[expose] def ofFinMatrix (eDom : E₀ ≃L[ℂ] (Fin d → ℂ)) (eCod : F₀ ≃L[ℂ] (Fin d → ℂ))
    (M : Matrix (Fin d) (Fin d) ℂ) : E₀ →L[ℂ] F₀ :=
  eCod.symm.toContinuousLinearMap ∘L
    (Matrix.toLin' M).toContinuousLinearMap ∘L eDom.toContinuousLinearMap

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.ofFinMatrix`. -/
lemma ofFinMatrix_def (eDom : E₀ ≃L[ℂ] (Fin d → ℂ)) (eCod : F₀ ≃L[ℂ] (Fin d → ℂ))
    (M : Matrix (Fin d) (Fin d) ℂ) : ofFinMatrix eDom eCod M = eCod.symm.toContinuousLinearMap ∘L
      (Matrix.toLin' M).toContinuousLinearMap ∘L eDom.toContinuousLinearMap := rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.ofFinMatrix`. -/
@[simp, grind =] lemma ofFinMatrix_apply (eDom : E₀ ≃L[ℂ] (Fin d → ℂ))
    (eCod : F₀ ≃L[ℂ] (Fin d → ℂ)) (M : Matrix (Fin d) (Fin d) ℂ) (x : E₀) :
    ofFinMatrix eDom eCod M x = eCod.symm (Matrix.toLin' M (eDom x)) := rfl

/-- Reconstructing the identity matrix via `ofFinMatrix e e` yields the identity operator. -/
@[simp] theorem ofFinMatrix_one (e : E₀ ≃L[ℂ] (Fin d → ℂ)) : ofFinMatrix e e 1 = .id ℂ E₀ := by
  ext x; simp [ofFinMatrix_apply]

/-- Scalar homogeneity of `PaperLib.ContinuousLinearMap.ofFinMatrix`. -/
@[simp] theorem ofFinMatrix_smul (eDom : E₀ ≃L[ℂ] (Fin d → ℂ)) (eCod : F₀ ≃L[ℂ] (Fin d → ℂ))
    (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    ofFinMatrix eDom eCod (c • M) = c • ofFinMatrix eDom eCod M := by
  ext x; simp [ofFinMatrix_apply]

/-- Left inverse identity `ofFinMatrix eDom eCod (toFinMatrix eDom eCod S) = S`. -/
@[simp] theorem ofFinMatrix_toFinMatrix (eDom : E₀ ≃L[ℂ] (Fin d → ℂ))
    (eCod : F₀ ≃L[ℂ] (Fin d → ℂ)) (S : E₀ →L[ℂ] F₀) :
    ofFinMatrix eDom eCod (toFinMatrix eDom eCod S) = S := by
  ext x; simp [ofFinMatrix_apply, toFinMatrix_def, Matrix.toLin'_toMatrix']

/-- Functoriality of `ofFinMatrix` under matrix multiplication. -/
theorem ofFinMatrix_comp_ofFinMatrix (e₁ : E₀ ≃L[ℂ] (Fin d → ℂ))
    {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℂ G₀]
    (e₂ : F₀ ≃L[ℂ] (Fin d → ℂ)) (e₃ : G₀ ≃L[ℂ] (Fin d → ℂ)) (M N : Matrix (Fin d) (Fin d) ℂ) :
    ofFinMatrix e₂ e₃ M ∘L ofFinMatrix e₁ e₂ N = ofFinMatrix e₁ e₃ (M * N) := by
  ext x; simp [ofFinMatrix_apply, Matrix.toLin'_mul]

private lemma comp_ofFinMatrix_adjugate (eDom : E₀ ≃L[ℂ] (Fin d → ℂ))
    (eCod : F₀ ≃L[ℂ] (Fin d → ℂ)) {S : E₀ →L[ℂ] F₀}
    (hdet : (toFinMatrix eDom eCod S).det ≠ 0) :
    S ∘L ofFinMatrix eCod eDom
        (((toFinMatrix eDom eCod S).det)⁻¹ • (toFinMatrix eDom eCod S).adjugate) = .id ℂ F₀ ∧
      ofFinMatrix eCod eDom
        (((toFinMatrix eDom eCod S).det)⁻¹ • (toFinMatrix eDom eCod S).adjugate) ∘L S =
        .id ℂ E₀ := by
  set M := toFinMatrix eDom eCod S
  refine ⟨?_, ?_⟩
  · calc S ∘L ofFinMatrix eCod eDom ((M.det)⁻¹ • M.adjugate)
        = ofFinMatrix eDom eCod M ∘L ofFinMatrix eCod eDom ((M.det)⁻¹ • M.adjugate) := by
            rw [ofFinMatrix_toFinMatrix eDom eCod S]
      _ = .id ℂ F₀ := by
          rw [ofFinMatrix_comp_ofFinMatrix, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
            inv_mul_cancel₀ hdet, one_smul, ofFinMatrix_one]
  · calc ofFinMatrix eCod eDom ((M.det)⁻¹ • M.adjugate) ∘L S
        = ofFinMatrix eCod eDom ((M.det)⁻¹ • M.adjugate) ∘L ofFinMatrix eDom eCod M := by
            rw [ofFinMatrix_toFinMatrix eDom eCod S]
      _ = .id ℂ E₀ := by
          rw [ofFinMatrix_comp_ofFinMatrix, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
            inv_mul_cancel₀ hdet, one_smul, ofFinMatrix_one]

/-- **Determinant Bijectivity Criterion**: `S` is bijective iff its determinant is non-zero. -/
theorem bijective_iff_det_toFinMatrix_ne_zero
    (eDom : E₀ ≃L[ℂ] (Fin d → ℂ)) (eCod : F₀ ≃L[ℂ] (Fin d → ℂ)) (S : E₀ →L[ℂ] F₀) :
    Function.Bijective S ↔ (toFinMatrix eDom eCod S).det ≠ 0 := by
  refine ⟨fun hbij h0 ↦ ?_, fun hdet ↦ ?_⟩
  · let gL := (LinearEquiv.ofBijective S.toLinearMap hbij).symm.toLinearMap
    let N := LinearMap.toMatrix' (eDom.toLinearMap.comp (gL.comp eCod.symm.toLinearMap))
    have hMN : toFinMatrix eDom eCod S * N = 1 := by
      rw [toFinMatrix_def, ← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
      refine congrArg LinearMap.toMatrix' (LinearMap.ext fun w ↦ ?_)
      change eCod (S (eDom.symm (eDom ((LinearEquiv.ofBijective S.toLinearMap hbij).symm
        (eCod.symm w))))) = w
      rw [eDom.symm_apply_apply]
      have hS_inv : S ((LinearEquiv.ofBijective S.toLinearMap hbij).symm (eCod.symm w)) =
          eCod.symm w := (LinearEquiv.ofBijective S.toLinearMap hbij).apply_symm_apply (eCod.symm w)
      rw [hS_inv, eCod.apply_symm_apply]
    have h1 : (toFinMatrix eDom eCod S * N).det = 0 := by rw [Matrix.det_mul, h0, zero_mul]
    rw [hMN, Matrix.det_one] at h1; exact one_ne_zero h1
  · obtain ⟨h1, h2⟩ := comp_ofFinMatrix_adjugate eDom eCod hdet
    exact ⟨Function.LeftInverse.injective (g := ofFinMatrix eCod eDom _)
      (fun x ↦ DFunLike.congr_fun h2 x),
      Function.RightInverse.surjective (g := ofFinMatrix eCod eDom _)
      (fun y ↦ DFunLike.congr_fun h1 y)⟩

/-- **Cramer–Adjugate Operator Inversion Formula** when `(toFinMatrix eDom eCod S).det ≠ 0`. -/
theorem inverse_eq_ofFinMatrix_adjugate (eDom : E₀ ≃L[ℂ] (Fin d → ℂ))
    (eCod : F₀ ≃L[ℂ] (Fin d → ℂ)) {S : E₀ →L[ℂ] F₀} (hdet : (toFinMatrix eDom eCod S).det ≠ 0) :
    S.inverse = ((toFinMatrix eDom eCod S).det)⁻¹ •
      ofFinMatrix eCod eDom (toFinMatrix eDom eCod S).adjugate := by
  rw [← ofFinMatrix_smul]; obtain ⟨h1, h2⟩ := comp_ofFinMatrix_adjugate eDom eCod hdet
  exact _root_.ContinuousLinearMap.inverse_eq h1 h2

private lemma analyticAt_det_of_entries {M : ℂ → Matrix (Fin d) (Fin d) ℂ} {z₀ : ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z ↦ M z i j) z₀) : AnalyticAt ℂ (fun z ↦ (M z).det) z₀ := by
  rw [show (fun z ↦ (M z).det) = fun z ↦ ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin d, M z (σ i) i from funext fun z ↦ by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ hM (σ i) i)

/-- Analyticity of the determinant and adjugate operator of an analytic family `S`. -/
theorem analyticAt_det_and_adjugate_toFinMatrix (eDom : E₀ ≃L[ℂ] (Fin d → ℂ))
    (eCod : F₀ ≃L[ℂ] (Fin d → ℂ)) {S : ℂ → E₀ →L[ℂ] F₀} {z₀ : ℂ} (hS : AnalyticAt ℂ S z₀) :
    AnalyticAt ℂ (fun z ↦ (toFinMatrix eDom eCod (S z)).det) z₀ ∧
      AnalyticAt ℂ (fun z ↦ ofFinMatrix eCod eDom (toFinMatrix eDom eCod (S z)).adjugate) z₀ := by
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix (Fin d) (Fin d) ℂ) := Matrix.normedSpace
  have hentry : ∀ i j, AnalyticAt ℂ (fun z ↦ toFinMatrix eDom eCod (S z) i j) z₀ := fun i j ↦
    (((_root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).comp
      (eCod.toContinuousLinearMap.comp
        (_root_.ContinuousLinearMap.apply ℂ F₀ (eDom.symm (Pi.single j 1))))).analyticAt
      (S z₀)).comp hS
  refine ⟨analyticAt_det_of_entries hentry, ?_⟩
  let L : Matrix (Fin d) (Fin d) ℂ →L[ℂ] (F₀ →L[ℂ] E₀) := LinearMap.toContinuousLinearMap
    { toFun := ofFinMatrix eCod eDom, map_add' := fun M N ↦ by ext x; simp [ofFinMatrix_apply],
      map_smul' := fun c M ↦ by ext x; simp [ofFinMatrix_apply] }
  have hadj_mat : AnalyticAt ℂ (fun z : ℂ ↦ (toFinMatrix eDom eCod (S z)).adjugate) z₀ :=
    AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ by
      change AnalyticAt ℂ (fun z : ℂ ↦ (toFinMatrix eDom eCod (S z)).adjugate i j) z₀
      rw [funext fun z ↦ Matrix.adjugate_apply (toFinMatrix eDom eCod (S z)) i j]
      refine analyticAt_det_of_entries fun r c ↦ ?_
      by_cases hrj : r = j
      · subst hrj; simp only [Matrix.updateRow_self, analyticAt_const]
      · simp only [Matrix.updateRow_ne hrj]; exact hentry r c
  exact (L.analyticAt _).comp hadj_mat
end FinDimMatrix

section SingularSetAndResolvent
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Singular (non-bijective) locus $\Sigma = \{z \in U \mid \neg\,\mathrm{Bijective}(T(z))\}$. -/
@[expose] def fredholmSingularSet (U : Set ℂ) (T : ℂ → E →L[ℂ] F) : Set ℂ :=
  {z : ℂ | z ∈ U ∧ ¬ Function.Bijective (T z)}

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.fredholmSingularSet`. -/
lemma fredholmSingularSet_def (U : Set ℂ) (T : ℂ → E →L[ℂ] F) :
    fredholmSingularSet U T = {z : ℂ | z ∈ U ∧ ¬ Function.Bijective (T z)} := rfl

/-- Membership in `fredholmSingularSet U T`: `z ∈ U` and `T z` is not bijective. -/
@[grind =] lemma mem_fredholmSingularSet_iff {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z : ℂ} :
    z ∈ fredholmSingularSet U T ↔ z ∈ U ∧ ¬ Function.Bijective (T z) := Iff.rfl

/-- Membership in the regular locus `U \ fredholmSingularSet U T`: `z ∈ U` and `T z` is
bijective. -/
lemma mem_sdiff_fredholmSingularSet_iff {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z : ℂ} :
    z ∈ U \ fredholmSingularSet U T ↔ z ∈ U ∧ Function.Bijective (T z) := by
  simp only [Set.mem_sdiff, mem_fredholmSingularSet_iff, not_and, not_not]
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, h hz⟩, fun ⟨hz, hbij⟩ ↦ ⟨hz, fun _ ↦ hbij⟩⟩

section BanachResolvent
variable [CompleteSpace E] [CompleteSpace F]

/-- Canonical Banach-space resolvent $R(z) = T(z)^{-1}$ via `ContinuousLinearEquiv.ofBijective`
when `T z` is bijective and `0` otherwise. -/
@[expose] def fredholmResolvent (T : ℂ → E →L[ℂ] F) (z : ℂ) : F →L[ℂ] E :=
  @dite _ (Function.Bijective (T z)) (Classical.propDecidable _)
    (fun h ↦ ((ContinuousLinearEquiv.ofBijective (T z) (LinearMap.ker_eq_bot.mpr h.injective)
      (LinearMap.range_eq_top.mpr h.surjective)).symm : F →L[ℂ] E)) (fun _ ↦ 0)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.fredholmResolvent`. -/
lemma fredholmResolvent_def (T : ℂ → E →L[ℂ] F) (z : ℂ) :
    fredholmResolvent T z = @dite _ (Function.Bijective (T z)) (Classical.propDecidable _)
      (fun h ↦ ((ContinuousLinearEquiv.ofBijective (T z) (LinearMap.ker_eq_bot.mpr h.injective)
        (LinearMap.range_eq_top.mpr h.surjective)).symm : F →L[ℂ] E)) (fun _ ↦ 0) := rfl

/-- Right inverse identity `(T z).comp (fredholmResolvent T z) = id` when `T z` is bijective. -/
theorem comp_fredholmResolvent_of_bijective {T : ℂ → E →L[ℂ] F} {z : ℂ}
    (hbij : Function.Bijective (T z)) : (T z).comp (fredholmResolvent T z) = .id ℂ F := by
  rw [fredholmResolvent_def, dite_eq_left hbij]
  ext y; exact (ContinuousLinearEquiv.ofBijective (T z) (LinearMap.ker_eq_bot.mpr hbij.injective)
    (LinearMap.range_eq_top.mpr hbij.surjective)).apply_symm_apply y

/-- Left inverse identity `(fredholmResolvent T z).comp (T z) = id` when `T z` is bijective. -/
theorem fredholmResolvent_comp_of_bijective {T : ℂ → E →L[ℂ] F} {z : ℂ}
    (hbij : Function.Bijective (T z)) : (fredholmResolvent T z).comp (T z) = .id ℂ E := by
  rw [fredholmResolvent_def, dite_eq_left hbij]
  ext x; exact (ContinuousLinearEquiv.ofBijective (T z) (LinearMap.ker_eq_bot.mpr hbij.injective)
    (LinearMap.range_eq_top.mpr hbij.surjective)).symm_apply_apply x

/-- Outside the bijective locus, `fredholmResolvent T z` defaults to `0`. -/
@[simp] theorem fredholmResolvent_of_not_bijective {T : ℂ → E →L[ℂ] F} {z : ℂ}
    (hnot : ¬ Function.Bijective (T z)) : fredholmResolvent T z = 0 := by
  rw [fredholmResolvent_def, dite_eq_right hnot]

/-- Agreement of `fredholmResolvent T z` with `_root_.ContinuousLinearMap.inverse (T z)`. -/
theorem fredholmResolvent_eq_inverse (T : ℂ → E →L[ℂ] F) (z : ℂ) :
    fredholmResolvent T z = (T z).inverse := by
  by_cases hbij : Function.Bijective (T z)
  · exact (_root_.ContinuousLinearMap.inverse_eq (comp_fredholmResolvent_of_bijective hbij)
      (fredholmResolvent_comp_of_bijective hbij)).symm
  · rw [fredholmResolvent_of_not_bijective hbij,
      inverse_of_not_isInvertible fun hinv ↦ hbij hinv.bijective]
end BanachResolvent
end SingularSetAndResolvent

section Helpers
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma analyticAt_clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (c : ℂ → F →L[ℂ] G) (d : ℂ → E →L[ℂ] F) {z₀ : ℂ}
    (hc : AnalyticAt ℂ c z₀) (hd : AnalyticAt ℂ d z₀) :
    AnalyticAt ℂ (fun z ↦ (c z).comp (d z)) z₀ :=
  ((_root_.ContinuousLinearMap.compL ℂ E F G).analyticAt_bilinear (c z₀, d z₀)).comp₂ hc hd

private lemma analyticAt_sandwich {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L : F →L[ℂ] H) (R : G →L[ℂ] E) {T : ℂ → E →L[ℂ] F} {z₀ : ℂ} (hT : AnalyticAt ℂ T z₀) :
    AnalyticAt ℂ (fun z ↦ L ∘L T z ∘L R) z₀ :=
  analyticAt_clm_comp (fun _ ↦ L) _ analyticAt_const
    (analyticAt_clm_comp T (fun _ ↦ R) hT analyticAt_const)

private lemma analyticAt_clm_inverse [CompleteSpace E] {T : E →L[ℂ] F} (hT : T.IsInvertible) :
    AnalyticAt ℂ _root_.ContinuousLinearMap.inverse T := by
  rcases hT with ⟨e, rfl⟩; rcases subsingleton_or_nontrivial E with hsub | hnt
  · have : Subsingleton (E →L[ℂ] F) := inferInstance
    have : Subsingleton (F →L[ℂ] E) := inferInstance
    convert analyticAt_const (v := (0 : F →L[ℂ] E))
  · let O₁ : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] E) :=
      (_root_.ContinuousLinearMap.compL ℂ F E E).flip (e.symm : F →L[ℂ] E)
    let O₂ : (E →L[ℂ] F) →L[ℂ] (E →L[ℂ] E) :=
      _root_.ContinuousLinearMap.compL ℂ E F E (e.symm : F →L[ℂ] E)
    rw [funext (_root_.ContinuousLinearMap.inverse_eq_ringInverse e :
      ∀ f, _root_.ContinuousLinearMap.inverse f = O₁ (Ring.inverse (O₂ f)))]
    exact (O₁.analyticAt _).comp ((analyticAt_inverse (𝕜 := ℂ) (1 : (E →L[ℂ] E)ˣ)).comp_of_eq
      (O₂.analyticAt _) (ext fun x ↦ e.symm_apply_apply x))

private lemma singularValue_iterate_dslope_eq_zero {W : Set ℂ} (hW : IsOpen W)
    {Ψ : ℂ → F →L[ℂ] E} (hΨ : AnalyticOnNhd ℂ Ψ W) {z_p : ℂ} (hz_p : z_p ∈ W) {d : ℕ}
    (hrank : ∀ z ∈ W, (Ψ z).singularValue d = 0) (j : ℕ) :
    (∀ z ∈ W, ((Function.swap dslope z_p)^[j] Ψ z).singularValue (2 ^ j * d) = 0) ∧
      AnalyticOnNhd ℂ ((Function.swap dslope z_p)^[j] Ψ) W := by
  induction j with
  | zero => simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul] using ⟨hrank, hΨ⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have hoff : ∀ z ∈ W, z ≠ z_p → (dslope ((Function.swap dslope z_p)^[j] Ψ) z_p z).singularValue
        (2 * (2 ^ j * d)) = 0 := fun z hz hne ↦ by
      set Φ := (Function.swap dslope z_p)^[j] Ψ; set N := 2 ^ j * d
      rw [dslope_of_ne Φ hne, slope_def_module, _root_.ContinuousLinearMap.singularValue_smul]
      have hneg : (-Φ z_p).singularValue N = 0 := by
        rw [← neg_one_smul ℂ (Φ z_p), _root_.ContinuousLinearMap.singularValue_smul,
          ih.1 z_p hz_p, mul_zero]
      have hsub : (Φ z - Φ z_p).singularValue (N + N) = 0 := nonpos_iff_eq_zero.mp <| by
        rw [sub_eq_add_neg]; exact (_root_.ContinuousLinearMap.singularValue_add_index_le _ _ N
          N).trans_eq (by rw [ih.1 z hz, hneg, add_zero])
      rw [show 2 * N = N + N by omega, hsub, mul_zero]
    refine ⟨fun z hz ↦ ?_, ih.2.dslope z_p⟩; by_cases hne : z ≠ z_p
    · exact hoff z hz hne
    · push Not at hne; subst hne
      have hcont : ContinuousAt (fun w ↦
          (dslope ((Function.swap dslope z)^[j] Ψ) z w).singularValue (2 * (2 ^ j * d))) z :=
        (_root_.ContinuousLinearMap.continuous_singularValue _).continuousAt.comp
          ((ih.2 z hz).dslope z).continuousAt
      refine tendsto_nhds_unique_of_eventuallyEq (l := nhdsWithin z {z}ᶜ)
        hcont.continuousWithinAt continuousWithinAt_const ?_
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hW.mem_nhds hz] with w hw hw_ne using hoff w hw hw_ne

private lemma discrete_and_dense_of_isolated {U S : Set ℂ} (hOpen : IsOpen (U \ S))
    (hIso : ∀ z ∈ S, ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ W ∩ S = {z}) :
    DiscreteTopology S ∧ (∀ K : Set ℂ, IsCompact K → K ⊆ U → Set.Finite (S ∩ K)) ∧
      U ⊆ closure (U \ S) ∧ Dense (Subtype.val ⁻¹' (U \ S) : Set U) := by
  have hDiscS : IsDiscrete S := isDiscrete_iff_forall_mem_exists_isOpen.mpr fun z hz ↦
    let ⟨W, hWo, _, _, hWS⟩ := hIso z hz; ⟨W, hWo, hWS⟩
  have hFinK : ∀ K : Set ℂ, IsCompact K → K ⊆ U → Set.Finite (S ∩ K) := fun K hK hKU ↦ by
    have hClosed : IsClosed (S ∩ K) := (Set.ext fun z ↦
      ⟨fun ⟨hzS, hzK⟩ ↦ ⟨hzK, fun ⟨_, hn⟩ ↦ hn hzS⟩,
        fun ⟨hzK, hn⟩ ↦ ⟨by_contra fun hzS ↦ hn ⟨hKU hzK, hzS⟩, hzK⟩⟩ : S ∩ K = K \ (U \ S)) ▸
      hK.isClosed.sdiff hOpen
    have hDisc' : IsDiscrete (S ∩ K) := isDiscrete_iff_forall_mem_exists_isOpen.mpr
      fun z ⟨hzS, hzK⟩ ↦ let ⟨W, hWo, hzW, _, hWS⟩ := hIso z hzS
        ⟨W, hWo, Set.ext fun w ↦ ⟨fun ⟨hwW, hwS, _⟩ ↦
          Set.mem_singleton_iff.mp (hWS ▸ ⟨hwW, hwS⟩), fun h ↦ h ▸ ⟨hzW, hzS, hzK⟩⟩⟩
    exact (hK.of_isClosed_subset hClosed Set.inter_subset_right).finite hDisc'
  have hclos : U ⊆ closure (U \ S) := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · obtain ⟨W, hWo, hzW, hWU, hWS⟩ := hIso z hzS; rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
        (hWo.inter (Metric.isOpen_ball (x := z) (ε := ε))) z ⟨hzW, Metric.mem_ball_self hε⟩
      let w : ℂ := z + (r / 2 : ℝ)
      obtain ⟨hwW, hw_ball⟩ := hr_sub (show dist w z < r by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]; linarith)
      have hw_ne : w ≠ z := fun heq ↦ by
        linarith [Complex.ofReal_eq_zero.mp (by linear_combination heq : ((r / 2 : ℝ) : ℂ) = 0)]
      exact ⟨w, ⟨hWU hwW, fun hwS ↦ hw_ne <| Set.mem_singleton_iff.mp <| hWS ▸ ⟨hwW, hwS⟩⟩,
        dist_comm z w ▸ hw_ball⟩
    · exact subset_closure ⟨hz, hzS⟩
  refine ⟨isDiscrete_iff_discreteTopology.mp hDiscS, hFinK, hclos, fun ⟨z, hz⟩ ↦ ?_⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨w, ⟨hwU, hwS⟩, hw_dist⟩ := Metric.mem_closure_iff.mp (hclos hz) ε hε
  exact ⟨⟨w, hwU⟩, ⟨hwU, hwS⟩, hw_dist⟩
end Helpers

section LaurentPrincipalPart
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Singular Laurent principal part $\sum_{k = 0}^{m - 1} (z - z_p)^{-(k + 1)} A_k$ of
pole order $m \in \mathbb{N}$ at $z_p \in \mathbb{C}$. -/
@[expose] def laurentPrincipalPart (m : ℕ) (A : ℕ → (F →L[ℂ] E)) (z_p z : ℂ) : F →L[ℂ] E :=
  ∑ k ∈ Finset.range m, ((z - z_p) ^ (k + 1))⁻¹ • A k

/-- Evaluation formula for `laurentPrincipalPart` as a finite sum over `Finset.range m`. -/
@[grind =]
lemma laurentPrincipalPart_apply (m : ℕ) (A : ℕ → (F →L[ℂ] E)) (z_p z : ℂ) :
    laurentPrincipalPart m A z_p z =
      ∑ k ∈ Finset.range m, ((z - z_p) ^ (k + 1))⁻¹ • A k := rfl

/-- Order-zero singular Laurent principal part vanishes identically. -/
@[simp] theorem laurentPrincipalPart_zero (A : ℕ → (F →L[ℂ] E)) (z_p z : ℂ) :
    laurentPrincipalPart 0 A z_p z = 0 := by
  simp [laurentPrincipalPart_apply]

/-- Congruence of `laurentPrincipalPart` on the polar indices `k < m`. -/
theorem laurentPrincipalPart_congr {m : ℕ} {A B : ℕ → (F →L[ℂ] E)} (h : ∀ k < m, A k = B k)
    (z_p z : ℂ) : laurentPrincipalPart m A z_p z = laurentPrincipalPart m B z_p z :=
  Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)]

private lemma tendsto_pow_smul_of_laurentPrincipalPart {R H : ℂ → (F →L[ℂ] E)} {z_p : ℂ}
    {m : ℕ} (hm : 1 ≤ m) {A : ℕ → (F →L[ℂ] E)} {W : Set ℂ} (hW_open : IsOpen W)
    (hz_pW : z_p ∈ W) (hH_cont : ContinuousAt H z_p)
    (hEq : ∀ z ∈ W \ {z_p}, R z - laurentPrincipalPart m A z_p z = H z) :
    Filter.Tendsto (fun z : ℂ ↦ (z - z_p) ^ m • R z) (nhdsWithin z_p {z_p}ᶜ)
      (nhds (A (m - 1))) := by
  have hsub : Filter.Tendsto (fun z : ℂ ↦ z - z_p) (nhds z_p) (nhds 0) := by
    simpa [sub_self] using (continuous_sub_right z_p).tendsto z_p
  have hreg : Filter.Tendsto (fun z : ℂ ↦ (z - z_p) ^ m • H z) (nhds z_p) (nhds 0) := by
    simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hm)] using (hsub.pow m).smul hH_cont.tendsto
  have hlow : ∀ n ≤ m - 1, Filter.Tendsto (fun z : ℂ ↦
      ∑ k ∈ Finset.range n, (z - z_p) ^ (m - 1 - k) • A k) (nhds z_p) (nhds 0) := fun n ↦ by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn; simp_rw [Finset.sum_range_succ]
      simpa [zero_pow (show m - 1 - n ≠ 0 by omega)] using
        (ih (by omega)).add ((hsub.pow (m - 1 - n)).smul (tendsto_const_nhds (x := A n)))
  have hfull : Filter.Tendsto (fun z : ℂ ↦
      (∑ k ∈ Finset.range (m - 1), (z - z_p) ^ (m - 1 - k) • A k + A (m - 1)) +
        (z - z_p) ^ m • H z) (nhds z_p) (nhds (A (m - 1))) := by
    simpa using ((hlow (m - 1) le_rfl).add (tendsto_const_nhds (x := A (m - 1)))).add hreg
  refine (hfull.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (hW_open.mem_nhds hz_pW))
    self_mem_nhdsWithin] with z hz
  have hzne : z - z_p ≠ 0 := sub_ne_zero.mpr hz.2
  rw [eq_add_of_sub_eq' (hEq z hz), laurentPrincipalPart_apply, smul_add, Finset.smul_sum]; congr 1
  conv_rhs => rw [show m = m - 1 + 1 from (Nat.sub_add_cancel hm).symm]
  rw [Finset.sum_range_succ]; congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [smul_smul]; congr 1
    calc (z - z_p) ^ (m - 1 - k)
        = (z - z_p) ^ (m - 1 - k) * ((z - z_p) ^ (k + 1) * ((z - z_p) ^ (k + 1))⁻¹) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hzne), mul_one]
      _ = (z - z_p) ^ (m - 1 + 1) * ((z - z_p) ^ (k + 1))⁻¹ := by
            rw [← mul_assoc, ← pow_add, show m - 1 - k + (k + 1) = m - 1 + 1 by omega]
  · rw [Nat.sub_add_cancel hm, smul_smul, mul_inv_cancel₀ (pow_ne_zero m hzne), one_smul]

/-- Uniqueness of the exact pole order in a Laurent principal-part expansion with nonvanishing
leading polar coefficient. -/
theorem laurentPrincipalPart_order_eq {R H₁ H₂ : ℂ → (F →L[ℂ] E)} {z_p : ℂ}
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {A₁ A₂ : ℕ → (F →L[ℂ] E)}
    (hA₁ : A₁ (m₁ - 1) ≠ 0) (hA₂ : A₂ (m₂ - 1) ≠ 0)
    {W₁ W₂ : Set ℂ} (hW₁ : IsOpen W₁) (hz₁ : z_p ∈ W₁) (hW₂ : IsOpen W₂) (hz₂ : z_p ∈ W₂)
    (hH₁ : ContinuousAt H₁ z_p) (hH₂ : ContinuousAt H₂ z_p)
    (hEq₁ : ∀ z ∈ W₁ \ {z_p}, R z - laurentPrincipalPart m₁ A₁ z_p z = H₁ z)
    (hEq₂ : ∀ z ∈ W₂ \ {z_p}, R z - laurentPrincipalPart m₂ A₂ z_p z = H₂ z) : m₁ = m₂ := by
  have hnot_lt : ∀ {n₁ n₂ : ℕ} {B₁ B₂ : ℕ → (F →L[ℂ] E)} {V₁ V₂ : Set ℂ}
      {G₁ G₂ : ℂ → (F →L[ℂ] E)}, 1 ≤ n₁ → 1 ≤ n₂ → B₂ (n₂ - 1) ≠ 0 →
      IsOpen V₁ → z_p ∈ V₁ → IsOpen V₂ → z_p ∈ V₂ → ContinuousAt G₁ z_p → ContinuousAt G₂ z_p →
      (∀ z ∈ V₁ \ {z_p}, R z - laurentPrincipalPart n₁ B₁ z_p z = G₁ z) →
      (∀ z ∈ V₂ \ {z_p}, R z - laurentPrincipalPart n₂ B₂ z_p z = G₂ z) → ¬ n₁ < n₂ := by
    intro n₁ n₂ B₁ B₂ V₁ V₂ G₁ G₂ hn₁ hn₂ hB₂ hV₁ hzV₁ hV₂ hzV₂ hG₁ hG₂ hE₁ hE₂ hlt
    have hsub : Filter.Tendsto (fun z : ℂ ↦ z - z_p) (nhds z_p) (nhds 0) := by
      simpa [sub_self] using (continuous_sub_right z_p).tendsto z_p
    have hpow : Filter.Tendsto (fun z : ℂ ↦ (z - z_p) ^ (n₂ - n₁))
        (nhdsWithin z_p {z_p}ᶜ) (nhds 0) := by
      simpa [zero_pow (show n₂ - n₁ ≠ 0 by omega)] using
        (hsub.pow (n₂ - n₁)).mono_left nhdsWithin_le_nhds
    exact hB₂ (tendsto_nhds_unique (tendsto_pow_smul_of_laurentPrincipalPart hn₂ hV₂ hzV₂ hG₂ hE₂)
      ((by simpa using hpow.smul (tendsto_pow_smul_of_laurentPrincipalPart hn₁ hV₁ hzV₁ hG₁ hE₁) :
        Filter.Tendsto (fun z : ℂ ↦ (z - z_p) ^ (n₂ - n₁) • ((z - z_p) ^ n₁ • R z))
          (nhdsWithin z_p {z_p}ᶜ) (nhds 0)).congr fun z ↦ by
        rw [smul_smul, ← pow_add, Nat.sub_add_cancel hlt.le]))
  exact le_antisymm
    (not_lt.mp (hnot_lt hm₂ hm₁ hA₁ hW₂ hz₂ hW₁ hz₁ hH₂ hH₁ hEq₂ hEq₁))
    (not_lt.mp (hnot_lt hm₁ hm₂ hA₂ hW₁ hz₁ hW₂ hz₂ hH₁ hH₂ hEq₁ hEq₂))

/-- Uniqueness of the polar Laurent coefficients `A k` (`k < m`) in a Laurent principal-part
expansion of a given order `m`. -/
theorem laurentPrincipalPart_coeff_eq {z_p : ℂ} {W₁ W₂ : Set ℂ}
    (hW₁ : IsOpen W₁) (hz₁ : z_p ∈ W₁) (hW₂ : IsOpen W₂) (hz₂ : z_p ∈ W₂)
    {H₁ H₂ : ℂ → (F →L[ℂ] E)} (hH₁ : ContinuousAt H₁ z_p) (hH₂ : ContinuousAt H₂ z_p) :
    ∀ {m : ℕ} {R : ℂ → (F →L[ℂ] E)} {A₁ A₂ : ℕ → (F →L[ℂ] E)},
      (∀ z ∈ W₁ \ {z_p}, R z - laurentPrincipalPart m A₁ z_p z = H₁ z) →
      (∀ z ∈ W₂ \ {z_p}, R z - laurentPrincipalPart m A₂ z_p z = H₂ z) →
      ∀ k < m, A₁ k = A₂ k
  | 0, _, _, _, _, _, _, hk => (Nat.not_lt_zero _ hk).elim
  | m + 1, R, A₁, A₂, hEq₁, hEq₂, k, hk => by
    have htop : A₁ m = A₂ m := tendsto_nhds_unique
      (tendsto_pow_smul_of_laurentPrincipalPart (Nat.succ_le_succ (Nat.zero_le m)) hW₁ hz₁ hH₁ hEq₁)
      (tendsto_pow_smul_of_laurentPrincipalPart (Nat.succ_le_succ (Nat.zero_le m)) hW₂ hz₂ hH₂ hEq₂)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · refine laurentPrincipalPart_coeff_eq hW₁ hz₁ hW₂ hz₂ hH₁ hH₂
        (R := fun z ↦ R z - ((z - z_p) ^ (m + 1))⁻¹ • A₁ m) (fun z hz ↦ ?_) (fun z hz ↦ ?_) k hlt
      · have h := hEq₁ z hz
        rw [laurentPrincipalPart_apply, Finset.sum_range_succ, ← laurentPrincipalPart_apply] at h
        rw [← h]; abel
      · have h := hEq₂ z hz
        rw [laurentPrincipalPart_apply, Finset.sum_range_succ, ← htop,
          ← laurentPrincipalPart_apply] at h
        rw [← h]; abel
    · exact htop

/-- Every singular Laurent principal part is holomorphic on $\mathbb{C} \setminus \{z_p\}$. -/
theorem differentiableOn_laurentPrincipalPart (m : ℕ) (A : ℕ → (F →L[ℂ] E)) (z_p : ℂ) :
    DifferentiableOn ℂ (laurentPrincipalPart m A z_p) ({z_p}ᶜ) := by
  intro z hz
  have hsub : z - z_p ≠ 0 := sub_ne_zero.mpr hz
  have hdiff : DifferentiableAt ℂ
      (∑ k ∈ Finset.range m, fun w : ℂ ↦ ((w - z_p) ^ (k + 1))⁻¹ • A k) z :=
    DifferentiableAt.sum fun k _ ↦
      ((((differentiableAt_id (𝕜 := ℂ)).sub_const z_p).pow (k + 1)).inv
        (pow_ne_zero (k + 1) hsub)).smul_const (A k)
  have heq : laurentPrincipalPart m A z_p =
      ∑ k ∈ Finset.range m, fun w : ℂ ↦ ((w - z_p) ^ (k + 1))⁻¹ • A k :=
    funext fun w ↦ by rw [laurentPrincipalPart_apply, Finset.sum_apply]
  exact (heq ▸ hdiff).differentiableWithinAt

/-- If every polar coefficient of index $k < m$ has finite range, then so does the Laurent
principal part. -/
theorem hasFiniteRange_laurentPrincipalPart {m : ℕ} {A : ℕ → (F →L[ℂ] E)} (z_p z : ℂ)
    (hfin : ∀ k < m, LinearMap.HasFiniteRange (A k).toLinearMap) :
    LinearMap.HasFiniteRange (laurentPrincipalPart m A z_p z).toLinearMap := by
  rw [laurentPrincipalPart_apply]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, _root_.ContinuousLinearMap.toLinearMap_add,
      _root_.ContinuousLinearMap.toLinearMap_smul]
    exact (ih fun k hk ↦ hfin k (Nat.lt_succ_of_lt hk)).add
      ((hfin n (Nat.lt_succ_self n)).smul _)

/-- Every Laurent principal part with finite-rank polar coefficients is a compact operator. -/
theorem isCompactOperator_laurentPrincipalPart {m : ℕ} {A : ℕ → (F →L[ℂ] E)} (z_p z : ℂ)
    (hfin : ∀ k < m, LinearMap.HasFiniteRange (A k).toLinearMap) :
    IsCompactOperator (laurentPrincipalPart m A z_p z) :=
  LinearMap.HasFiniteRange.isCompactOperator (hasFiniteRange_laurentPrincipalPart z_p z hfin)
end LaurentPrincipalPart

section MainTheorems
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Holomorphic Fredholm Index Constancy**: `index (T z)` is constant on preconnected `U`. -/
theorem index_eq_of_differentiableOn_isFredholm {U : Set ℂ} (hU_conn : IsPreconnected U)
    {T : ℂ → E →L[ℂ] F} (hDiff : DifferentiableOn ℂ T U)
    (hFred : ∀ z ∈ U, (T z).IsFredholm) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) :
    (T z₁).index = (T z₂).index :=
  hDiff.continuousOn.index_eq_of_isPreconnected hFred hU_conn hz₁ hz₂

/-- **Non-Zero Index Obstruction**: non-zero index at `z₀ ∈ U` prevents bijectivity on `U`. -/
theorem not_bijective_of_index_ne_zero {U : Set ℂ} (hU_conn : IsPreconnected U)
    {T : ℂ → E →L[ℂ] F} (hDiff : DifferentiableOn ℂ T U)
    (hFred : ∀ z ∈ U, (T z).IsFredholm) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hidx : (T z₀).index ≠ 0) {z : ℂ} (hz : z ∈ U) :
    ¬ Function.Bijective (T z) := fun hbij ↦
  hidx ((index_eq_of_differentiableOn_isFredholm hU_conn hDiff hFred hz₀ hz).trans
    ((T z).index_eq_zero_of_bijective hbij))

section CompleteCodomain
variable [CompleteSpace F]

/-- Isolated finite-rank Laurent pole at a singular point `z_p` of `T` on `U`:
there exist an exact pole order `m ≥ 1` and finite-rank polar coefficients `A 0, ..., A (m - 1)`
with nonvanishing leading coefficient `A (m - 1) ≠ 0` such that
`fredholmResolvent T z - laurentPrincipalPart m A z_p z` extends holomorphically across `z_p`. -/
@[expose] def HasFiniteRankPoleAt (U : Set ℂ) (T : ℂ → E →L[ℂ] F) (z_p : ℂ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∃ A : ℕ → (F →L[ℂ] E),
    A (m - 1) ≠ 0 ∧ (∀ k < m, LinearMap.HasFiniteRange (A k).toLinearMap) ∧
    ∃ W : Set ℂ, IsOpen W ∧ z_p ∈ W ∧ W ⊆ U ∧ W ∩ fredholmSingularSet U T = {z_p} ∧
      ∃ H : ℂ → (F →L[ℂ] E), AnalyticOnNhd ℂ H W ∧ DifferentiableOn ℂ H W ∧
        ∀ z ∈ W \ {z_p}, fredholmResolvent T z - laurentPrincipalPart m A z_p z = H z

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.HasFiniteRankPoleAt`. -/
lemma hasFiniteRankPoleAt_def (U : Set ℂ) (T : ℂ → E →L[ℂ] F) (z_p : ℂ) :
    HasFiniteRankPoleAt U T z_p =
      (∃ m : ℕ, 1 ≤ m ∧ ∃ A : ℕ → (F →L[ℂ] E),
        A (m - 1) ≠ 0 ∧ (∀ k < m, LinearMap.HasFiniteRange (A k).toLinearMap) ∧
        ∃ W : Set ℂ, IsOpen W ∧ z_p ∈ W ∧ W ⊆ U ∧ W ∩ fredholmSingularSet U T = {z_p} ∧
          ∃ H : ℂ → (F →L[ℂ] E), AnalyticOnNhd ℂ H W ∧ DifferentiableOn ℂ H W ∧
            ∀ z ∈ W \ {z_p},
              fredholmResolvent T z - laurentPrincipalPart m A z_p z = H z) := rfl

/-- Equivalence unfolding `HasFiniteRankPoleAt U T z_p` to a finite-rank Laurent principal
part with nonvanishing leading polar coefficient. -/
@[grind =] lemma hasFiniteRankPoleAt_iff {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z_p : ℂ} :
    HasFiniteRankPoleAt U T z_p ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ A : ℕ → (F →L[ℂ] E),
        A (m - 1) ≠ 0 ∧ (∀ k < m, LinearMap.HasFiniteRange (A k).toLinearMap) ∧
        ∃ W : Set ℂ, IsOpen W ∧ z_p ∈ W ∧ W ⊆ U ∧ W ∩ fredholmSingularSet U T = {z_p} ∧
          ∃ H : ℂ → (F →L[ℂ] E), AnalyticOnNhd ℂ H W ∧ DifferentiableOn ℂ H W ∧
            ∀ z ∈ W \ {z_p},
              fredholmResolvent T z - laurentPrincipalPart m A z_p z = H z := Iff.rfl

/-- Every point satisfying `HasFiniteRankPoleAt U T z_p` belongs to `fredholmSingularSet U T`. -/
theorem HasFiniteRankPoleAt.mem_fredholmSingularSet {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z_p : ℂ}
    (h : HasFiniteRankPoleAt U T z_p) : z_p ∈ fredholmSingularSet U T := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hWS, _⟩ := h
  exact (hWS ▸ Set.mem_singleton z_p).2

private lemma bijective_of_fredholmResolvent_eq_continuousAt {U W : Set ℂ} {T : ℂ → E →L[ℂ] F}
    {z₀ : ℂ} (hW_open : IsOpen W) (hz₀W : z₀ ∈ W) (hWU : W ⊆ U)
    (hWS : W ∩ fredholmSingularSet U T = {z₀}) (hT_cont : ContinuousAt T z₀)
    {H : ℂ → F →L[ℂ] E} (hH_cont : ContinuousAt H z₀)
    (hEq : ∀ z ∈ W \ {z₀}, fredholmResolvent T z = H z) : Function.Bijective (T z₀) := by
  have hmem : W \ {z₀} ∈ nhdsWithin z₀ {z₀}ᶜ :=
    Filter.inter_mem (nhdsWithin_le_nhds (hW_open.mem_nhds hz₀W)) self_mem_nhdsWithin
  have hbij_off : ∀ z ∈ W \ {z₀}, Function.Bijective (T z) := fun z hz ↦ by
    by_contra hnbij; exact hz.2 (Set.mem_singleton_iff.mp (hWS ▸ ⟨hz.1, hWU hz.1, hnbij⟩))
  have hR : (T z₀).comp (H z₀) = .id ℂ F := tendsto_nhds_unique
    ((((_root_.ContinuousLinearMap.compL ℂ F E F).isBoundedBilinearMap.continuous.continuousAt).comp
      (hT_cont.prodMk hH_cont)).tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds (x := _root_.ContinuousLinearMap.id ℂ F)).congr' <| by
      filter_upwards [hmem] with z hz
      dsimp only [Function.comp_apply, _root_.ContinuousLinearMap.compL_apply]
      rw [← hEq z hz, comp_fredholmResolvent_of_bijective (hbij_off z hz)])
  have hL : (H z₀).comp (T z₀) = .id ℂ E := tendsto_nhds_unique
    ((((_root_.ContinuousLinearMap.compL ℂ E F E).isBoundedBilinearMap.continuous.continuousAt).comp
      (hH_cont.prodMk hT_cont)).tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds (x := _root_.ContinuousLinearMap.id ℂ E)).congr' <| by
      filter_upwards [hmem] with z hz
      dsimp only [Function.comp_apply, _root_.ContinuousLinearMap.compL_apply]
      rw [← hEq z hz, fredholmResolvent_comp_of_bijective (hbij_off z hz)])
  exact (IsInvertible.of_inverse hR hL).bijective

private lemma hasFiniteRankPoleAt_of_laurent {U W : Set ℂ} {T : ℂ → E →L[ℂ] F} {z₀ : ℂ}
    (hW_open : IsOpen W) (hz₀W : z₀ ∈ W) (hWU : W ⊆ U)
    (hWS : W ∩ fredholmSingularSet U T = {z₀}) (hT_cont : ContinuousAt T z₀) :
    ∀ (m : ℕ) {A : ℕ → (F →L[ℂ] E)} (_ : ∀ k < m, LinearMap.HasFiniteRange (A k).toLinearMap)
      {H : ℂ → (F →L[ℂ] E)} (_ : AnalyticOnNhd ℂ H W)
      (_ : ∀ z ∈ W \ {z₀}, fredholmResolvent T z - laurentPrincipalPart m A z₀ z = H z),
      HasFiniteRankPoleAt U T z₀
  | 0, _, _, H, hAnH, hEq => ((hWS ▸ Set.mem_singleton z₀).2.2 <|
      bijective_of_fredholmResolvent_eq_continuousAt hW_open hz₀W hWU hWS hT_cont
        (hAnH z₀ hz₀W).continuousAt fun z hz ↦ by
          simpa [laurentPrincipalPart_zero] using hEq z hz).elim
  | m + 1, A, hAfin, H, hAnH, hEq => by
      by_cases hAm : A m = 0
      · exact hasFiniteRankPoleAt_of_laurent hW_open hz₀W hWU hWS hT_cont m
          (fun k hk ↦ hAfin k (Nat.lt_succ_of_lt hk)) hAnH fun z hz ↦ by
            have hstep : laurentPrincipalPart (m + 1) A z₀ z = laurentPrincipalPart m A z₀ z := by
              rw [laurentPrincipalPart_apply, Finset.sum_range_succ, hAm, smul_zero, add_zero,
                ← laurentPrincipalPart_apply]
            rw [← hstep]; exact hEq z hz
      · exact ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), A, by simpa using hAm, hAfin,
          W, hW_open, hz₀W, hWU, hWS, H, hAnH, hAnH.differentiableOn, hEq⟩

private lemma hasFiniteRankPoleAt_of_schur_factor {U W : Set ℂ} {T : ℂ → E →L[ℂ] F}
    {z₀ : ℂ} (m : ℕ) {d : ℕ} (hW_open : IsOpen W) (hz₀W : z₀ ∈ W) (hWU : W ⊆ U)
    (hWS : W ∩ fredholmSingularSet U T = {z₀}) (hT_cont : ContinuousAt T z₀)
    {A_reg Ψ : ℂ → F →L[ℂ] E} (hAn_reg : AnalyticOnNhd ℂ A_reg W) (hAn_Ψ : AnalyticOnNhd ℂ Ψ W)
    (hΨ_sv : ∀ z ∈ W, (Ψ z).singularValue d = 0)
    (hR_eq : ∀ z ∈ W \ {z₀}, fredholmResolvent T z = A_reg z + ((z - z₀) ^ m)⁻¹ • Ψ z) :
    HasFiniteRankPoleAt U T z₀ := by
  let A_coeff : ℕ → F →L[ℂ] E := fun k ↦
    if k < m then (Function.swap dslope z₀)^[m - 1 - k] Ψ z₀ else 0
  have hA_fin : ∀ k < m, LinearMap.HasFiniteRange (A_coeff k).toLinearMap := fun k hk ↦ by
    simp only [A_coeff, ite_eq_left_iff.mpr fun hnot ↦ (hnot hk).elim]
    have hsv := (singularValue_iterate_dslope_eq_zero hW_open hAn_Ψ hz₀W hΨ_sv
      (m - 1 - k)).1 z₀ hz₀W
    exact Module.Finite.iff_fg.mp <| Module.rank_lt_aleph0_iff.mp <|
      (_root_.ContinuousLinearMap.singularValue_eq_zero_iff_rank_le.mp hsv).trans_lt
        Cardinal.natCast_lt_aleph0
  let H : ℂ → F →L[ℂ] E := fun z ↦ A_reg z + (Function.swap dslope z₀)^[m] Ψ z
  have hAn_H : AnalyticOnNhd ℂ H W := fun z hz ↦
    (hAn_reg z hz).add ((singularValue_iterate_dslope_eq_zero hW_open hAn_Ψ hz₀W hΨ_sv m).2 z hz)
  refine hasFiniteRankPoleAt_of_laurent hW_open hz₀W hWU hWS hT_cont m hA_fin hAn_H fun z hz ↦ ?_
  have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr (Set.mem_singleton_iff.not.mp hz.2)
  have hΨ_div : ((z - z₀) ^ m)⁻¹ • Ψ z =
      (∑ j ∈ Finset.range m, ((z - z₀) ^ m)⁻¹ • ((z - z₀) ^ j •
        (Function.swap dslope z₀)^[j] Ψ z₀)) + (Function.swap dslope z₀)^[m] Ψ z := by
    conv_lhs => rw [← TauCeti.sum_add_pow_sub_smul_iterate_dslope Ψ z₀ z m]
    rw [smul_add, Finset.smul_sum, smul_smul, inv_mul_cancel₀ (pow_ne_zero m hsub_ne), one_smul]
  have hSum_eq : (∑ j ∈ Finset.range m, ((z - z₀) ^ m)⁻¹ • ((z - z₀) ^ j •
      (Function.swap dslope z₀)^[j] Ψ z₀)) =
      laurentPrincipalPart m A_coeff z₀ z := by
    rw [laurentPrincipalPart_apply, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hpow_eq : ((z - z₀) ^ m)⁻¹ * (z - z₀) ^ (m - 1 - k) = ((z - z₀) ^ (k + 1))⁻¹ := by
      apply mul_right_cancel₀ (pow_ne_zero (k + 1) hsub_ne)
      rw [inv_mul_cancel₀ (pow_ne_zero (k + 1) hsub_ne), mul_assoc, ← pow_add,
        show m - 1 - k + (k + 1) = m by omega, inv_mul_cancel₀ (pow_ne_zero m hsub_ne)]
    simp only [A_coeff, ite_eq_left_iff.mpr fun hnot ↦ (hnot hk_lt).elim, smul_smul, hpow_eq]
  rw [hR_eq z hz, hΨ_div, hSum_eq]; dsimp only [H]; abel

private lemma local_laurent_or_zero_at {U : Set ℂ} (hU : IsOpen U) {T : ℂ → E →L[ℂ] F}
    (hDiff : DifferentiableOn ℂ T U) (hFred : ∀ z ∈ U, (T z).IsFredholm)
    (hIdx : ∀ z ∈ U, (T z).index = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    (∀ᶠ z in nhds z₀, z ∈ fredholmSingularSet U T) ∨
      ((∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ∉ fredholmSingularSet U T) ∧
        (z₀ ∈ fredholmSingularSet U T → HasFiniteRankPoleAt U T z₀)) := by
  obtain ⟨pkg⟩ := (hFred z₀ hz₀).nonempty_fredholmPackage
  have hDom_compl : CompleteSpace pkg.decDom.X₁ :=
    pkg.decDom.isTopCompl.isClosed.isComplete.completeSpace_coe
  let A : ℂ → pkg.decDom.X₁ →L[ℂ] pkg.decCodom.X₁ :=
    fun z ↦ pkg.decCodom.proj ∘L T z ∘L pkg.decDom.X₁.subtypeL
  have hAnT : AnalyticOnNhd ℂ T U := hDiff.analyticOnNhd hU
  have hAnA : AnalyticOnNhd ℂ A U := fun z hz ↦ analyticAt_sandwich _ _ (hAnT z hz)
  have hA₀_inv : (A z₀).IsInvertible := ⟨pkg.equiv, by ext x; simp [A, pkg.eq_equiv]⟩
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.eventually_nhds_iff_ball.mp <|
    Filter.inter_mem (hU.mem_nhds hz₀)
      ((hAnA z₀ hz₀).continuousAt.tendsto.eventually hA₀_inv.eventually_nhds)
  let V := Metric.ball z₀ r₁; have hVU : V ⊆ U := fun z hz ↦ (hr₁_ball z hz).1
  have hA_inv_on : ∀ z ∈ V, (A z).IsInvertible := fun z hz ↦ (hr₁_ball z hz).2
  let A_inv : ℂ → pkg.decCodom.X₁ →L[ℂ] pkg.decDom.X₁ := fun z ↦ (A z).inverse
  have hAn_Ainv : AnalyticOnNhd ℂ A_inv V := fun z hz ↦
    (analyticAt_clm_inverse (hA_inv_on z hz)).comp (hAnA z (hVU hz))
  let B := fun z ↦ pkg.decCodom.proj ∘L T z ∘L pkg.decDom.X₀.subtypeL
  let C := fun z ↦ FredholmPackage.projCodom₀ pkg ∘L T z ∘L pkg.decDom.X₁.subtypeL
  let D := fun z ↦ FredholmPackage.projCodom₀ pkg ∘L T z ∘L pkg.decDom.X₀.subtypeL
  have hAn_B : AnalyticOnNhd ℂ B U := fun z hz ↦ analyticAt_sandwich _ _ (hAnT z hz)
  have hAn_C : AnalyticOnNhd ℂ C U := fun z hz ↦ analyticAt_sandwich _ _ (hAnT z hz)
  have hAn_D : AnalyticOnNhd ℂ D U := fun z hz ↦ analyticAt_sandwich _ _ (hAnT z hz)
  let S : ℂ → pkg.decDom.X₀ →L[ℂ] pkg.decCodom.X₀ :=
    fun z ↦ FredholmPackage.schurComplement pkg (T z) (A_inv z)
  have hAn_S : AnalyticOnNhd ℂ S V := fun z hz ↦
    AnalyticAt.sub (hAn_D z (hVU hz)) (analyticAt_clm_comp C _ (hAn_C z (hVU hz))
      (analyticAt_clm_comp A_inv B (hAn_Ainv z hz) (hAn_B z (hVU hz))))
  have hfin_dom : FiniteDimensional ℂ pkg.decDom.X₀ := pkg.decDom.finite_X₀
  have hfin_cod : FiniteDimensional ℂ pkg.decCodom.X₀ := pkg.decCodom.finite_X₀
  have hdim_eq : Module.finrank ℂ pkg.decDom.X₀ = Module.finrank ℂ pkg.decCodom.X₀ := by
    have hidx0 : (T z₀).index = 0 := hIdx z₀ hz₀
    rw [_root_.ContinuousLinearMap.index_eq_finrank_sub, pkg.ker_eq, pkg.range_eq,
      (pkg.decCodom.X₁.quotientEquivOfIsCompl pkg.decCodom.X₀
        pkg.decCodom.isTopCompl.isCompl).finrank_eq] at hidx0; omega
  let d : ℕ := Module.finrank ℂ pkg.decDom.X₀
  let eDom : pkg.decDom.X₀ ≃L[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ pkg.decDom.X₀).equivFunL
  let eCod : pkg.decCodom.X₀ ≃L[ℂ] (Fin d → ℂ) :=
    ((Module.finBasis ℂ pkg.decCodom.X₀).reindex (finCongr hdim_eq.symm)).equivFunL
  let f : ℂ → ℂ := fun z ↦ (toFinMatrix eDom eCod (S z)).det
  let Adj := fun z ↦ ofFinMatrix eCod eDom (toFinMatrix eDom eCod (S z)).adjugate
  let A_reg : ℂ → F →L[ℂ] E := fun z ↦ pkg.decDom.X₁.subtypeL ∘L A_inv z ∘L pkg.decCodom.proj
  let L₁ := fun z ↦ FredholmPackage.schurRightLift pkg (T z) (A_inv z)
  let L₂ := fun z ↦ FredholmPackage.schurLeftProj pkg (T z) (A_inv z)
  let G : ℂ → F →L[ℂ] E := fun z ↦ L₁ z ∘L Adj z ∘L L₂ z
  have hbij_f : ∀ z ∈ V, Function.Bijective (T z) ↔ f z ≠ 0 := fun z hz ↦
    (FredholmPackage.bijective_iff_bijective_schurComplement pkg (T z)
      (hA_inv_on z hz).self_comp_inverse (hA_inv_on z hz).inverse_comp_self).trans
      (bijective_iff_det_toFinMatrix_ne_zero eDom eCod (S z))
  have hf_an : AnalyticAt ℂ f z₀ :=
    (analyticAt_det_and_adjugate_toFinMatrix eDom eCod (hAn_S z₀ (Metric.mem_ball_self hr₁_pos))).1
  rcases hf_an.eventually_eq_zero_or_eventually_ne_zero with hf0 | hf_ne
  · refine Or.inl ?_; filter_upwards [Metric.ball_mem_nhds z₀ hr₁_pos, hf0] with z hz_ball hfz0
    exact ⟨hVU hz_ball, fun hbij ↦ (hbij_f z hz_ball).mp hbij hfz0⟩
  · have hIsol : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ∉ fredholmSingularSet U T := by
      rw [eventually_nhdsWithin_iff] at hf_ne ⊢
      filter_upwards [Metric.ball_mem_nhds z₀ hr₁_pos, hf_ne] with z hz_ball hfz_ne hz_ne hzS
      exact hzS.2 ((hbij_f z hz_ball).mpr (hfz_ne hz_ne))
    refine Or.inr ⟨hIsol, fun hz₀_sing ↦ ?_⟩
    have hf_not_zero : ¬ ∀ᶠ z in nhds z₀, f z = 0 := fun hall ↦ by
      have hbot : (nhdsWithin z₀ {z₀}ᶜ).NeBot := inferInstance
      exact hbot.ne (Filter.eventually_false_iff_eq_bot.mp <| by
        filter_upwards [hf_ne, hall.filter_mono nhdsWithin_le_nhds] with z h1 h2 using h1 h2)
    obtain ⟨g, hg_an, hgz₀_ne, hfg_ev⟩ :=
      hf_an.analyticOrderAt_ne_top.mp (mt analyticOrderAt_eq_top.mp hf_not_zero)
    set m : ℕ := analyticOrderNatAt f z₀
    rw [eventually_nhdsWithin_iff] at hIsol
    obtain ⟨r, hr_pos, hr_spec⟩ := Metric.eventually_nhds_iff_ball.mp (show ∀ᶠ z in nhds z₀,
        z ∈ V ∧ AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
        f z = (z - z₀) ^ m * g z ∧ (z ≠ z₀ → z ∉ fredholmSingularSet U T) by
      filter_upwards [Metric.ball_mem_nhds z₀ hr₁_pos, hg_an.eventually_analyticAt,
        hg_an.continuousAt.eventually_ne hgz₀_ne, hfg_ev, hIsol] with z h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, by simpa only [smul_eq_mul] using h4, h5⟩)
    let W := Metric.ball z₀ r; have hz₀W : z₀ ∈ W := Metric.mem_ball_self hr_pos
    have hWV : W ⊆ V := fun z hz ↦ (hr_spec z hz).1
    have hWS : W ∩ fredholmSingularSet U T = {z₀} := Set.ext fun z ↦
      ⟨fun ⟨hzW, hzS⟩ ↦ by_contra fun hne ↦ (hr_spec z hzW).2.2.2.2 hne hzS,
        fun h ↦ (Set.mem_singleton_iff.mp h) ▸ ⟨hz₀W, hz₀_sing⟩⟩
    have hAn_L₁ : AnalyticOnNhd ℂ L₁ V := fun z hz ↦
      AnalyticAt.sub analyticAt_const (analyticAt_clm_comp (fun _ ↦ pkg.decDom.X₁.subtypeL) _
        analyticAt_const (analyticAt_clm_comp A_inv B (hAn_Ainv z hz) (hAn_B z (hVU hz))))
    have hAn_L₂ : AnalyticOnNhd ℂ L₂ V := fun z hz ↦
      AnalyticAt.sub analyticAt_const (analyticAt_clm_comp C _ (hAn_C z (hVU hz))
        (analyticAt_clm_comp A_inv (fun _ ↦ pkg.decCodom.proj) (hAn_Ainv z hz) analyticAt_const))
    have hAn_G : AnalyticOnNhd ℂ G V := fun z hz ↦ analyticAt_clm_comp L₁ _ (hAn_L₁ z hz)
      (analyticAt_clm_comp Adj L₂
        (analyticAt_det_and_adjugate_toFinMatrix eDom eCod (hAn_S z hz)).2 (hAn_L₂ z hz))
    let Ψ : ℂ → F →L[ℂ] E := fun z ↦ (g z)⁻¹ • G z
    have hAn_Ψ : AnalyticOnNhd ℂ Ψ W := fun z hz ↦
      ((analyticAt_inv (hr_spec z hz).2.2.1).comp (hr_spec z hz).2.1).smul (hAn_G z (hWV hz))
    have hΨ_sv : ∀ z ∈ W, (Ψ z).singularValue d = 0 := fun z _ ↦ by
      have h0 : (Adj z).singularValue d = 0 :=
        _root_.ContinuousLinearMap.singularValue_eq_zero_of_rank_le
          ((LinearMap.rank_le_range _).trans (by rw [← Module.finrank_eq_rank ℂ pkg.decDom.X₀]))
      have h1 : (Adj z ∘L L₂ z).singularValue d = 0 := nonpos_iff_eq_zero.mp <|
        (_root_.ContinuousLinearMap.singularValue_comp_le_right _ _ d).trans_eq
          (by rw [h0, zero_mul])
      have hG : (G z).singularValue d = 0 := nonpos_iff_eq_zero.mp <|
        (_root_.ContinuousLinearMap.singularValue_comp_le_left _ _ d).trans_eq
          (by rw [h1, mul_zero])
      rw [_root_.ContinuousLinearMap.singularValue_smul, hG, mul_zero]
    have hAn_Areg : AnalyticOnNhd ℂ A_reg W := fun z hz ↦
      analyticAt_sandwich pkg.decDom.X₁.subtypeL pkg.decCodom.proj (hAn_Ainv z (hWV hz))
    refine hasFiniteRankPoleAt_of_schur_factor m Metric.isOpen_ball hz₀W (hWV.trans hVU) hWS
      (hAnT z₀ hz₀).continuousAt hAn_Areg hAn_Ψ hΨ_sv fun z ⟨hzW, hz_ne⟩ ↦ ?_
    have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr (Set.mem_singleton_iff.not.mp hz_ne)
    have hfz_eq : f z = (z - z₀) ^ m * g z := (hr_spec z hzW).2.2.2.1
    have hfz_ne : f z ≠ 0 := hfz_eq ▸ mul_ne_zero (pow_ne_zero m hsub_ne) (hr_spec z hzW).2.2.1
    have hbijS : Function.Bijective (S z) :=
      (bijective_iff_det_toFinMatrix_ne_zero eDom eCod (S z)).mpr hfz_ne
    have hSi : (S z).IsInvertible :=
      ((S z).isFredholm_of_finiteDimensional).isInvertible_of_injective_of_index_eq_zero
        hbijS.injective ((S z).index_eq_zero_of_bijective hbijS)
    have hSinv_eq : (S z).inverse = (f z)⁻¹ • Adj z :=
      inverse_eq_ofFinMatrix_adjugate eDom eCod hfz_ne
    have hInv_eq : (T z).inverse = A_reg z + (f z)⁻¹ • G z := by
      rw [FredholmPackage.inverse_eq_schurBlockInverse pkg (T z)
          (hA_inv_on z (hWV hzW)).self_comp_inverse (hA_inv_on z (hWV hzW)).inverse_comp_self
          hSi.self_comp_inverse hSi.inverse_comp_self,
        FredholmPackage.schurBlockInverse_def, hSinv_eq]
      ext y; simp only [add_apply, comp_apply, smul_apply, map_smul, A_reg, G, L₁, L₂, A_inv]
    rw [fredholmResolvent_eq_inverse, hInv_eq, hfz_eq, mul_inv, mul_smul]

/-- **The Analytic Fredholm Theorem**: for open connected
$U \subseteq \mathbb{C}$ and holomorphic Fredholm $T \colon \mathbb{C} \to \mathcal{B}(E, F)$,
either $T(z)$ is nowhere bijective on $U$, or $\Sigma$ (`fredholmSingularSet U T`) is discrete in
$U$ (finite in compacts), `fredholmResolvent T` is complex-analytic on the open dense complement
$U \setminus \Sigma$ with two-sided inverse identities, and each $z_p \in \Sigma$ is a finite-order
pole with nonvanishing leading polar coefficient and finite-rank Laurent principal-part
coefficients. -/
theorem analytic_fredholm_dichotomy {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {T : ℂ → E →L[ℂ] F} (hDiff : DifferentiableOn ℂ T U) (hFred : ∀ z ∈ U, (T z).IsFredholm) :
    (∀ z ∈ U, ¬ Function.Bijective (T z)) ∨
    ((∃ z₀ ∈ U, Function.Bijective (T z₀)) ∧ IsOpen (U \ fredholmSingularSet U T) ∧
      DiscreteTopology (fredholmSingularSet U T) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U → Set.Finite (fredholmSingularSet U T ∩ K)) ∧
      U ⊆ closure (U \ fredholmSingularSet U T) ∧
      Dense (Subtype.val ⁻¹' (U \ fredholmSingularSet U T) : Set U) ∧
      DifferentiableOn ℂ (fredholmResolvent T) (U \ fredholmSingularSet U T) ∧
      AnalyticOnNhd ℂ (fredholmResolvent T) (U \ fredholmSingularSet U T) ∧
      (∀ z ∈ U \ fredholmSingularSet U T,
        (T z).comp (fredholmResolvent T z) = .id ℂ F ∧
        (fredholmResolvent T z).comp (T z) = .id ℂ E) ∧
      ∀ z_p ∈ fredholmSingularSet U T,
        ∃ m : ℕ, 1 ≤ m ∧ ∃ A : ℕ → (F →L[ℂ] E),
          A (m - 1) ≠ 0 ∧ (∀ k < m, LinearMap.HasFiniteRange (A k).toLinearMap) ∧
          ∃ W : Set ℂ, IsOpen W ∧ z_p ∈ W ∧ W ⊆ U ∧ W ∩ fredholmSingularSet U T = {z_p} ∧
            ∃ H : ℂ → (F →L[ℂ] E), AnalyticOnNhd ℂ H W ∧ DifferentiableOn ℂ H W ∧
              ∀ z ∈ W \ {z_p},
                fredholmResolvent T z - laurentPrincipalPart m A z_p z = H z) := by
  by_cases hex : ∃ z₀ ∈ U, Function.Bijective (T z₀)
  · right; rcases hex with ⟨z_star, hz_star, hbij_star⟩
    have hIdx : ∀ z ∈ U, (T z).index = 0 := fun z hz ↦
      (index_eq_of_differentiableOn_isFredholm hU_conn.isPreconnected hDiff hFred hz hz_star).trans
        ((T z_star).index_eq_zero_of_bijective hbij_star)
    let Sset := fredholmSingularSet U T
    have hOpenReg : IsOpen (U \ Sset) := isOpen_iff_mem_nhds.mpr fun z hz ↦ by
      obtain ⟨hzU, hbij⟩ := mem_sdiff_fredholmSingularSet_iff.mp hz
      have hInv : (T z).IsInvertible :=
        isInvertible_iff_isFredholm_and_bijective.mpr ⟨hFred z hzU, hbij⟩
      filter_upwards [Filter.inter_mem (hU_open.mem_nhds hzU)
        ((hDiff.continuousOn.continuousAt (hU_open.mem_nhds hzU)).tendsto.eventually
          hInv.eventually_nhds)] with w ⟨hwU, hwInv⟩
      exact mem_sdiff_fredholmSingularSet_iff.mpr ⟨hwU, hwInv.bijective⟩
    let U_reg : Set ℂ := {z₀ ∈ U | ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ∉ Sset}
    let U_sing : Set ℂ := {z₀ ∈ U | ∀ᶠ z in nhds z₀, z ∈ Sset}
    have hU_reg_open : IsOpen U_reg := isOpen_iff_mem_nhds.mpr fun z₀ ⟨hz₀U, hz₀_isol⟩ ↦ by
      rw [eventually_nhdsWithin_iff] at hz₀_isol
      obtain ⟨V, hV_sub, hV_open, hz₀V⟩ :=
        mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds hz₀U) hz₀_isol)
      refine Filter.mem_of_superset (hV_open.mem_nhds hz₀V) fun w hw ↦ ⟨(hV_sub hw).1, ?_⟩
      by_cases hwz₀ : w = z₀
      · subst hwz₀; rwa [eventually_nhdsWithin_iff]
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [hV_open.mem_nhds hw, isOpen_ne.mem_nhds hwz₀] with u hu huz₀ _
        exact (hV_sub hu).2 huz₀
    have hU_sing_open : IsOpen U_sing := isOpen_iff_mem_nhds.mpr fun z₀ ⟨hz₀U, hz₀_in⟩ ↦ by
      obtain ⟨V, hV_sub, hV_open, hz₀V⟩ :=
        mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds hz₀U) hz₀_in)
      exact Filter.mem_of_superset (hV_open.mem_nhds hz₀V) fun w hw ↦
        ⟨(hV_sub hw).1, Filter.mem_of_superset (hV_open.mem_nhds hw) fun u hu ↦ (hV_sub hu).2⟩
    have hCover : U ⊆ U_reg ∪ U_sing := fun z₀ hz₀ ↦
      (local_laurent_or_zero_at hU_open hDiff hFred hIdx hz₀).elim
        (fun h0 ↦ Or.inr ⟨hz₀, h0⟩) (fun ⟨h1, _⟩ ↦ Or.inl ⟨hz₀, h1⟩)
    have hz_star_reg : z_star ∈ U ∩ U_reg := ⟨hz_star, hz_star, by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hOpenReg.mem_nhds ⟨hz_star, fun hS ↦ hS.2 hbij_star⟩] with z hz _
      exact hz.2⟩
    have hNotSing : ∀ z₀ ∈ U, ¬ ∀ᶠ z in nhds z₀, z ∈ Sset := fun z₀ hz₀ h0 ↦ by
      obtain ⟨w, _, ⟨_, hw_reg⟩, ⟨_, hw_sing⟩⟩ :=
        hU_conn.isPreconnected U_reg U_sing hU_reg_open hU_sing_open hCover
          ⟨z_star, hz_star_reg⟩ ⟨z₀, hz₀, hz₀, h0⟩
      have hbot : (nhdsWithin w {w}ᶜ).NeBot := inferInstance
      exact hbot.ne (Filter.eventually_false_iff_eq_bot.mp <| by
        filter_upwards [hw_reg, hw_sing.filter_mono nhdsWithin_le_nhds] with u h1 h2 using h1 h2)
    have hLaurent : ∀ z_p ∈ Sset, HasFiniteRankPoleAt U T z_p := fun z_p hz_p ↦
      ((local_laurent_or_zero_at hU_open hDiff hFred hIdx hz_p.1).resolve_left
        (hNotSing z_p hz_p.1)).2 hz_p
    obtain ⟨hDisc, hFinK, hClos, hDense⟩ := discrete_and_dense_of_isolated hOpenReg fun z_p hz_p ↦
      let ⟨_, _, _, _, _, W, hWo, hz_pW, hWU, hWS, _⟩ := hLaurent z_p hz_p
      ⟨W, hWo, hz_pW, hWU, hWS⟩
    have hAnRes : AnalyticOnNhd ℂ (fredholmResolvent T) (U \ Sset) := fun z hz ↦ by
      obtain ⟨hzU, hbij⟩ := mem_sdiff_fredholmSingularSet_iff.mp hz
      have hInv : (T z).IsInvertible :=
        isInvertible_iff_isFredholm_and_bijective.mpr ⟨hFred z hzU, hbij⟩
      exact ((analyticAt_clm_inverse hInv).comp ((hDiff.analyticOnNhd hU_open) z hzU)).congr
        (Filter.Eventually.of_forall fun w ↦ (fredholmResolvent_eq_inverse T w).symm)
    refine ⟨⟨z_star, hz_star, hbij_star⟩, hOpenReg, hDisc, hFinK, hClos, hDense,
      hAnRes.differentiableOn, hAnRes, fun z hz ↦ ?_, hLaurent⟩
    obtain ⟨_, hbij⟩ := mem_sdiff_fredholmSingularSet_iff.mp hz
    exact ⟨comp_fredholmResolvent_of_bijective hbij, fredholmResolvent_comp_of_bijective hbij⟩
  · push Not at hex; exact Or.inl hex

/-- Canonical pole order extracted at each singular point of a holomorphic Fredholm family `T`.
At any `z_p` satisfying `HasFiniteRankPoleAt U T z_p`, this is the unique integer `m ≥ 1` whose
leading polar coefficient `A (m - 1)` is nonzero; elsewhere it defaults to `0`. -/
@[expose] def fredholmPoleOrder (U : Set ℂ) (T : ℂ → E →L[ℂ] F) (z_p : ℂ) : ℕ :=
  @dite _ (z_p ∈ fredholmSingularSet U T ∧ HasFiniteRankPoleAt U T z_p) (Classical.propDecidable _)
    (fun h ↦ h.2.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.fredholmPoleOrder`. -/
lemma fredholmPoleOrder_def (U : Set ℂ) (T : ℂ → E →L[ℂ] F) (z_p : ℂ) :
    fredholmPoleOrder U T z_p =
      @dite _ (z_p ∈ fredholmSingularSet U T ∧ HasFiniteRankPoleAt U T z_p)
        (Classical.propDecidable _) (fun h ↦ h.2.choose) (fun _ ↦ 0) := rfl

/-- Canonical finite-rank polar Laurent coefficients at each singular point of `T`.
At any `z_p` satisfying `HasFiniteRankPoleAt U T z_p` of canonical order `m`,
`fredholmPolarCoeff U T z_p k` is the unique coefficient of `(z - z_p)^{-(k + 1)}` for `k < m`,
and `0` for `k ≥ m`; outside such singular points it defaults to `0`. -/
@[expose] def fredholmPolarCoeff (U : Set ℂ) (T : ℂ → E →L[ℂ] F) (z_p : ℂ) : ℕ → F →L[ℂ] E :=
  @dite _ (z_p ∈ fredholmSingularSet U T ∧ HasFiniteRankPoleAt U T z_p) (Classical.propDecidable _)
    (fun h k ↦ if k < h.2.choose then h.2.choose_spec.2.choose k else 0) (fun _ _ ↦ 0)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.fredholmPolarCoeff`. -/
lemma fredholmPolarCoeff_def (U : Set ℂ) (T : ℂ → E →L[ℂ] F) (z_p : ℂ) :
    fredholmPolarCoeff U T z_p =
      @dite _ (z_p ∈ fredholmSingularSet U T ∧ HasFiniteRankPoleAt U T z_p)
        (Classical.propDecidable _)
        (fun h k ↦ if k < h.2.choose then h.2.choose_spec.2.choose k else 0) (fun _ _ ↦ 0) := rfl

/-- Outside `fredholmSingularSet U T`, `fredholmPoleOrder U T z` defaults to `0`. -/
@[simp] theorem fredholmPoleOrder_of_not_mem {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z : ℂ}
    (hz : z ∉ fredholmSingularSet U T) : fredholmPoleOrder U T z = 0 :=
  dite_eq_right fun h ↦ hz h.1

/-- Outside `fredholmSingularSet U T`, every coefficient `fredholmPolarCoeff U T z k` defaults
to `0`. -/
@[simp] theorem fredholmPolarCoeff_of_not_mem {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z : ℂ}
    (hz : z ∉ fredholmSingularSet U T) (k : ℕ) : fredholmPolarCoeff U T z k = 0 :=
  congrFun (dite_eq_right fun h ↦ hz h.1) k

/-- At any finite-rank pole `z_p`, the canonical pole order is at least `1`. -/
theorem one_le_fredholmPoleOrder {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z_p : ℂ}
    (h : HasFiniteRankPoleAt U T z_p) : 1 ≤ fredholmPoleOrder U T z_p := by
  have hcond : z_p ∈ fredholmSingularSet U T ∧ HasFiniteRankPoleAt U T z_p :=
    ⟨h.mem_fredholmSingularSet, h⟩
  rw [fredholmPoleOrder_def, dite_eq_left hcond]; exact hcond.2.choose_spec.1

/-- At any finite-rank pole `z_p`, the leading polar coefficient
`fredholmPolarCoeff U T z_p (fredholmPoleOrder U T z_p - 1)` is nonzero. -/
theorem fredholmPolarCoeff_leading_ne_zero {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z_p : ℂ}
    (h : HasFiniteRankPoleAt U T z_p) :
    fredholmPolarCoeff U T z_p (fredholmPoleOrder U T z_p - 1) ≠ 0 := by
  have hcond : z_p ∈ fredholmSingularSet U T ∧ HasFiniteRankPoleAt U T z_p :=
    ⟨h.mem_fredholmSingularSet, h⟩
  rw [fredholmPoleOrder_def, fredholmPolarCoeff_def, dite_eq_left hcond, dite_eq_left hcond]
  have hm : 1 ≤ hcond.2.choose := hcond.2.choose_spec.1
  have hlt : hcond.2.choose - 1 < hcond.2.choose := by omega
  simp only [hlt, ↓reduceIte]; exact hcond.2.choose_spec.2.choose_spec.1

/-- Every canonical polar coefficient at index `k ≥ fredholmPoleOrder U T z_p` vanishes. -/
theorem fredholmPolarCoeff_eq_zero_of_ge {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z_p : ℂ} {k : ℕ}
    (hk : fredholmPoleOrder U T z_p ≤ k) : fredholmPolarCoeff U T z_p k = 0 := by
  by_cases hcond : z_p ∈ fredholmSingularSet U T ∧ HasFiniteRankPoleAt U T z_p
  · rw [fredholmPoleOrder_def, dite_eq_left hcond] at hk
    rw [fredholmPolarCoeff_def, dite_eq_left hcond]
    simp only [not_lt.mpr hk, ↓reduceIte]
  · exact congrFun (dite_eq_right hcond) k

/-- Every canonical polar coefficient `fredholmPolarCoeff U T z_p k` has finite range. -/
theorem hasFiniteRange_fredholmPolarCoeff (U : Set ℂ) (T : ℂ → E →L[ℂ] F) (z_p : ℂ) (k : ℕ) :
    LinearMap.HasFiniteRange (fredholmPolarCoeff U T z_p k).toLinearMap := by
  by_cases hcond : z_p ∈ fredholmSingularSet U T ∧ HasFiniteRankPoleAt U T z_p
  · rw [fredholmPolarCoeff_def, dite_eq_left hcond]
    by_cases hk : k < hcond.2.choose
    · simp only [hk, ↓reduceIte]; exact hcond.2.choose_spec.2.choose_spec.2.1 k hk
    · rw [ite_eq_right_iff.mpr fun hlt ↦ (hk hlt).elim]; simp
  · rw [fredholmPolarCoeff_def, dite_eq_right hcond]; simp

/-- At any finite-rank pole `z_p`, `fredholmResolvent T` admits a holomorphic remainder `H`
against the canonical principal part built from `fredholmPoleOrder` and `fredholmPolarCoeff`. -/
theorem exists_laurent_expansion_fredholmPoleOrder_polarCoeff {U : Set ℂ} {T : ℂ → E →L[ℂ] F}
    {z_p : ℂ} (h : HasFiniteRankPoleAt U T z_p) :
    ∃ W : Set ℂ, IsOpen W ∧ z_p ∈ W ∧ W ⊆ U ∧ W ∩ fredholmSingularSet U T = {z_p} ∧
      ∃ H : ℂ → (F →L[ℂ] E), AnalyticOnNhd ℂ H W ∧ DifferentiableOn ℂ H W ∧
        ∀ z ∈ W \ {z_p},
          fredholmResolvent T z -
            laurentPrincipalPart (fredholmPoleOrder U T z_p)
              (fredholmPolarCoeff U T z_p) z_p z = H z := by
  have hcond : z_p ∈ fredholmSingularSet U T ∧ HasFiniteRankPoleAt U T z_p :=
    ⟨h.mem_fredholmSingularSet, h⟩
  rw [fredholmPoleOrder_def, fredholmPolarCoeff_def, dite_eq_left hcond, dite_eq_left hcond]
  rcases hcond.2.choose_spec.2.choose_spec with
    ⟨_, _, W, hW_open, hz_pW, hWU, hWS, H, hAnH, hDiffH, hEq⟩
  exact ⟨W, hW_open, hz_pW, hWU, hWS, H, hAnH, hDiffH, fun z hz ↦ by
    rw [laurentPrincipalPart_congr (fun k hk ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot hk).elim),
      hEq z hz]⟩

/-- **Canonicality of `fredholmPoleOrder`**: at any `z_p` with `HasFiniteRankPoleAt U T z_p`,
`fredholmPoleOrder U T z_p` equals the exact pole order `m` of every Laurent principal-part
expansion of `fredholmResolvent T` at `z_p` with `1 ≤ m` and `A (m - 1) ≠ 0`. -/
theorem fredholmPoleOrder_eq_of_laurent {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z_p : ℂ}
    (hpole : HasFiniteRankPoleAt U T z_p) {m : ℕ} (hm : 1 ≤ m) {A : ℕ → (F →L[ℂ] E)}
    (hAm : A (m - 1) ≠ 0) {W : Set ℂ} (hW_open : IsOpen W) (hz_pW : z_p ∈ W)
    {H : ℂ → (F →L[ℂ] E)} (hH_cont : ContinuousAt H z_p)
    (hEq : ∀ z ∈ W \ {z_p}, fredholmResolvent T z - laurentPrincipalPart m A z_p z = H z) :
    fredholmPoleOrder U T z_p = m := by
  obtain ⟨W₀, hW₀_open, hz_pW₀, _, _, H₀, hAnH₀, _, hEq₀⟩ :=
    exists_laurent_expansion_fredholmPoleOrder_polarCoeff hpole
  exact laurentPrincipalPart_order_eq (one_le_fredholmPoleOrder hpole) hm
    (fredholmPolarCoeff_leading_ne_zero hpole) hAm hW₀_open hz_pW₀ hW_open hz_pW
    (hAnH₀ z_p hz_pW₀).continuousAt hH_cont hEq₀ hEq

/-- **Canonicality of `fredholmPolarCoeff`**: at any `z_p` with `HasFiniteRankPoleAt U T z_p`,
for every Laurent principal-part expansion of `fredholmResolvent T` at `z_p` with `1 ≤ m` and
`A (m - 1) ≠ 0`, `fredholmPolarCoeff U T z_p k = A k` for all `k < m` (and `0` for `m ≤ k`). -/
theorem fredholmPolarCoeff_eq_of_laurent {U : Set ℂ} {T : ℂ → E →L[ℂ] F} {z_p : ℂ}
    (hpole : HasFiniteRankPoleAt U T z_p) {m : ℕ} (hm : 1 ≤ m) {A : ℕ → (F →L[ℂ] E)}
    (hAm : A (m - 1) ≠ 0) {W : Set ℂ} (hW_open : IsOpen W) (hz_pW : z_p ∈ W)
    {H : ℂ → (F →L[ℂ] E)} (hH_cont : ContinuousAt H z_p)
    (hEq : ∀ z ∈ W \ {z_p}, fredholmResolvent T z - laurentPrincipalPart m A z_p z = H z)
    {k : ℕ} (hk : k < m) : fredholmPolarCoeff U T z_p k = A k := by
  have hord := fredholmPoleOrder_eq_of_laurent hpole hm hAm hW_open hz_pW hH_cont hEq
  obtain ⟨W₀, hW₀_open, hz_pW₀, _, _, H₀, hAnH₀, _, hEq₀⟩ :=
    exists_laurent_expansion_fredholmPoleOrder_polarCoeff hpole
  rw [hord] at hEq₀
  exact laurentPrincipalPart_coeff_eq hW₀_open hz_pW₀ hW_open hz_pW
    (hAnH₀ z_p hz_pW₀).continuousAt hH_cont hEq₀ hEq k hk

end CompleteCodomain
end MainTheorems

section CompactPerturbation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Compact-Perturbation Analytic Fredholm Alternative**:
for open connected $U \subseteq \mathbb{C}$ and holomorphic compact $K \colon \mathbb{C} \to
\mathcal{K}(E)$, either $1$ is an eigenvalue of $K(z)$ on all of $U$, or $\{z \in U \mid \neg
\mathrm{IsUnit}(1 - K(z))\}$ is relatively closed and discrete in $U$ (finite in compacts),
$z \mapsto \mathrm{Ring.inverse}(1 - K(z))$ is complex-analytic off it, and each singular point is
an eigenvalue-$1$ point with finite-order finite-rank Laurent principal part and nonvanishing
leading polar coefficient. -/
theorem analytic_fredholm_one_sub_compact {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {K : ℂ → E →L[ℂ] E} (hDiff : DifferentiableOn ℂ K U)
    (hComp : ∀ z ∈ U, IsCompactOperator (K z)) :
    (∀ z ∈ U, Module.End.HasEigenvalue (K z : Module.End ℂ E) 1) ∨
    ((∃ z₀ ∈ U, IsUnit (1 - K z₀)) ∧ IsOpen (U \ {z ∈ U | ¬ IsUnit (1 - K z)}) ∧
      DiscreteTopology {z ∈ U | ¬ IsUnit (1 - K z)} ∧
      (∀ K₀ : Set ℂ, IsCompact K₀ → K₀ ⊆ U → Set.Finite ({z ∈ U | ¬ IsUnit (1 - K z)} ∩ K₀)) ∧
      U ⊆ closure (U \ {z ∈ U | ¬ IsUnit (1 - K z)}) ∧
      DifferentiableOn ℂ (fun z ↦ Ring.inverse (1 - K z)) (U \ {z ∈ U | ¬ IsUnit (1 - K z)}) ∧
      AnalyticOnNhd ℂ (fun z ↦ Ring.inverse (1 - K z)) (U \ {z ∈ U | ¬ IsUnit (1 - K z)}) ∧
      ∀ z_p ∈ {z ∈ U | ¬ IsUnit (1 - K z)},
        Module.End.HasEigenvalue (K z_p : Module.End ℂ E) 1 ∧
        ∃ m : ℕ, 1 ≤ m ∧ ∃ A : ℕ → (E →L[ℂ] E),
          A (m - 1) ≠ 0 ∧ (∀ k < m, LinearMap.HasFiniteRange (A k).toLinearMap) ∧
          ∃ W : Set ℂ, IsOpen W ∧ z_p ∈ W ∧ W ⊆ U ∧ W ∩ {z ∈ U | ¬ IsUnit (1 - K z)} = {z_p} ∧
            ∃ H : ℂ → (E →L[ℂ] E), AnalyticOnNhd ℂ H W ∧ DifferentiableOn ℂ H W ∧
              ∀ z ∈ W \ {z_p},
                Ring.inverse (1 - K z) - laurentPrincipalPart m A z_p z = H z) := by
  let T : ℂ → E →L[ℂ] E := fun z ↦ 1 - K z
  have hEig_iff : ∀ z ∈ U, ¬ IsUnit (1 - K z) ↔
      Module.End.HasEigenvalue (K z : Module.End ℂ E) 1 := fun z hz ↦ by
    rw [(hComp z hz).hasEigenvalue_iff_mem_spectrum one_ne_zero, spectrum.mem_iff,
      Algebra.algebraMap_eq_smul_one, one_smul]
  have hSing_eq : {z ∈ U | ¬ IsUnit (1 - K z)} = fredholmSingularSet U T := by
    ext z; simp only [Set.mem_ofPred_eq, mem_fredholmSingularSet_iff, isUnit_iff_bijective, T]
  have hRes_eq : ∀ z : ℂ, Ring.inverse (1 - K z) = fredholmResolvent T z := fun z ↦ by
    rw [fredholmResolvent_eq_inverse, ← _root_.ContinuousLinearMap.ringInverse_eq_inverse]
  rcases analytic_fredholm_dichotomy hU_open hU_conn ((differentiableOn_const 1).sub hDiff)
      (fun z hz ↦ TauCeti.isFredholm_one_sub (hComp z hz)) with hall | hdich
  · exact Or.inl fun z hz ↦ (hEig_iff z hz).mp (isUnit_iff_bijective.not.mpr (hall z hz))
  · right
    rcases hdich with ⟨⟨z₀, hz₀, hbij₀⟩, hOpen, hDisc, hFin, hClos, _, hDiffR, hAnR, _, hLaur⟩
    rw [hSing_eq]; have hFun_eq : (fun z ↦ Ring.inverse (1 - K z)) = fredholmResolvent T :=
      funext hRes_eq
    simp_rw [hRes_eq]
    exact ⟨⟨z₀, hz₀, isUnit_iff_bijective.mpr hbij₀⟩, hOpen, hDisc, hFin, hClos,
      hFun_eq ▸ hDiffR, hFun_eq ▸ hAnR,
      fun z_p hz_p ↦ ⟨(hEig_iff z_p hz_p.1).mp (isUnit_iff_bijective.not.mpr hz_p.2),
        hLaur z_p hz_p⟩⟩
end CompactPerturbation

section LpTwoWitnesses

/-- Rank-one coordinate projection $v \mapsto v_0 e_0$ on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
@[expose] def lpCoordProjZero : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (_root_.ContinuousLinearMap.toSpanSingleton ℂ
    (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))).comp
    (lp.evalCLM (𝕜 := ℂ) (E := fun _ : ℕ ↦ ℂ) (p := 2) 0)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.lpCoordProjZero`. -/
lemma lpCoordProjZero_def : lpCoordProjZero =
    (_root_.ContinuousLinearMap.toSpanSingleton ℂ
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))).comp
      (lp.evalCLM (𝕜 := ℂ) (E := fun _ : ℕ ↦ ℂ) (p := 2) 0) := rfl

/-- Pointwise evaluation of the rank-one projection `lpCoordProjZero` on
$\ell^2(\mathbb{N}; \mathbb{C})$. -/
@[simp, grind =] lemma lpCoordProjZero_apply (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpCoordProjZero v = (v 0) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) := rfl

/-- Idempotence of the rank-one coordinate projection `lpCoordProjZero`. -/
@[simp] theorem lpCoordProjZero_mul_self :
    lpCoordProjZero * lpCoordProjZero = lpCoordProjZero := by
  ext v n; simp only [mul_def, comp_apply, lpCoordProjZero_apply]
  rw [show ((v 0) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) 0 = v 0 by simp [lp.single_apply]]

/-- Compactness of the rank-one coordinate projection `lpCoordProjZero` on $\ell^2$. -/
theorem isCompactOperator_lpCoordProjZero : IsCompactOperator lpCoordProjZero := by
  refine _root_.ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue ?_
  have h0 : (lp.evalCLM (𝕜 := ℂ) (E := fun _ : ℕ ↦ ℂ) (p := 2) 0).singularValue 1 = 0 :=
    _root_.ContinuousLinearMap.singularValue_eq_zero_of_rank_le
      ((LinearMap.rank_le_range _).trans (by simp))
  have h1 : lpCoordProjZero.singularValue 1 = 0 := nonpos_iff_eq_zero.mp <|
    (_root_.ContinuousLinearMap.singularValue_comp_le_left _ _ 1).trans_eq (by rw [h0, mul_zero])
  exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦
    nonpos_iff_eq_zero.mp ((lpCoordProjZero.antitone_singularValue hn).trans h1.le)

/-- The operator `1 - z • lpCoordProjZero` on $\ell^2(\mathbb{N}; \mathbb{C})$ is a unit iff
`z ≠ 1`. -/
@[simp] theorem isUnit_one_sub_smul_lpCoordProjZero_iff (z : ℂ) :
    IsUnit (1 - z • lpCoordProjZero) ↔ z ≠ 1 := by
  refine ⟨fun hu hz ↦ ?_, fun hne ↦ ?_⟩
  · subst hz; rw [_root_.ContinuousLinearMap.isUnit_iff_bijective] at hu
    have h0 : (1 - (1 : ℂ) • lpCoordProjZero) (lp.single 2 0 (1 : ℂ)) =
        (1 - (1 : ℂ) • lpCoordProjZero) 0 := by
      ext n; by_cases hn : n = 0 <;> simp [hn, lp.single_apply]
    exact (one_ne_zero (α := ℂ))
      (by simpa using congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) (hu.1 h0))
  · have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hne.symm; let c : ℂ := z * (1 - z)⁻¹
    have hc : c - z - z * c = 0 := by
      calc c - z - z * c = z * ((1 - z)⁻¹ * (1 - z)) - z := by dsimp [c]; ring
        _ = 0 := by rw [inv_mul_cancel₀ h1z]; ring
    refine isUnit_iff_exists.mpr ⟨1 + c • lpCoordProjZero, ?_, ?_⟩
      <;> apply _root_.ContinuousLinearMap.ext
      <;> intro v <;> have hp : lpCoordProjZero (lpCoordProjZero v) = lpCoordProjZero v :=
        DFunLike.congr_fun lpCoordProjZero_mul_self v
    · simp only [mul_def, comp_apply, add_apply, sub_apply, one_def, id_apply, smul_apply,
        map_add, map_smul, hp]
      calc v - z • lpCoordProjZero v + c • (lpCoordProjZero v - z • lpCoordProjZero v)
          = v + (c - z - z * c) • lpCoordProjZero v := by module
        _ = v := by rw [hc, zero_smul, add_zero]
    · simp only [mul_def, comp_apply, add_apply, sub_apply, one_def, id_apply, smul_apply,
        map_sub, map_smul, hp]
      calc v + c • lpCoordProjZero v - z • (lpCoordProjZero v + c • lpCoordProjZero v)
          = v + (c - z - z * c) • lpCoordProjZero v := by module
        _ = v := by rw [hc, zero_smul, add_zero]

private theorem analytic_fredholm_lp_two_meromorphic_witness :
    let H : Type := lp (fun _ : ℕ ↦ ℂ) 2
    let T : ℂ → H →L[ℂ] H := fun z ↦ 1 - z • lpCoordProjZero
    ¬ FiniteDimensional ℂ H ∧ Nontrivial H ∧ {z ∈ (Set.univ : Set ℂ) | ¬ IsUnit (T z)} = {1} ∧
    Module.End.HasEigenvalue (lpCoordProjZero : Module.End ℂ H) 1 ∧
    ((∃ z₀ ∈ (Set.univ : Set ℂ), Function.Bijective (T z₀)) ∧
      DifferentiableOn ℂ (fredholmResolvent T) (Set.univ \ fredholmSingularSet Set.univ T) ∧
      ∀ z ∈ Set.univ \ fredholmSingularSet Set.univ T,
        (T z).comp (fredholmResolvent T z) = .id ℂ H ∧
        (fredholmResolvent T z).comp (T z) = .id ℂ H) := by
  intro H T
  have hinf : ¬ FiniteDimensional ℂ H := fun _ ↦ @not_finite ℕ _
    (lp.linearIndependent_single_one (𝕜 := ℂ) (ι := ℕ) (p := 2)).finite_of_isNoetherian
  have hnt : Nontrivial H := ⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦
    (one_ne_zero (α := ℂ)) (by simpa using congrArg (fun v : H ↦ v 0) h)⟩
  have hSing : {z ∈ (Set.univ : Set ℂ) | ¬ IsUnit (T z)} = {1} := by
    ext z; simp [T, H]
  have hDiffK : DifferentiableOn ℂ (fun z : ℂ ↦ z • lpCoordProjZero) Set.univ :=
    (differentiable_id.smul_const lpCoordProjZero).differentiableOn
  have hCompK : ∀ z ∈ (Set.univ : Set ℂ), IsCompactOperator (z • lpCoordProjZero) :=
    fun z _ ↦ by simpa using isCompactOperator_lpCoordProjZero.smul z
  have hEig : Module.End.HasEigenvalue (lpCoordProjZero : Module.End ℂ H) 1 := by
    rcases analytic_fredholm_one_sub_compact isOpen_univ isConnected_univ hDiffK hCompK
      with hall | hdich
    · simpa using hall 1 (Set.mem_univ 1)
    · simpa using (hdich.2.2.2.2.2.2.2 1 (hSing ▸ Set.mem_singleton 1)).1
  have hdich := (analytic_fredholm_dichotomy isOpen_univ isConnected_univ
    ((differentiableOn_const 1).sub hDiffK) fun z hz ↦ TauCeti.isFredholm_one_sub (hCompK z hz))
    |>.resolve_left fun hall ↦ hall 0 (Set.mem_univ 0)
      (isUnit_iff_bijective.mp ((isUnit_one_sub_smul_lpCoordProjZero_iff 0).mpr zero_ne_one))
  rcases hdich with ⟨hEx, _, _, _, _, _, hDiffR, _, hInv, _⟩
  exact ⟨hinf, hnt, hSing, hEig, hEx, hDiffR, hInv⟩

private theorem analytic_fredholm_lp_two_singular_witness :
    let H : Type := lp (fun _ : ℕ ↦ ℂ) 2
    let T : ℂ → H →L[ℂ] H := fun _ ↦ 1 - lpCoordProjZero
    ¬ FiniteDimensional ℂ H ∧ Nontrivial H ∧
    (∀ z ∈ (Set.univ : Set ℂ), (T z).IsFredholm ∧ (T z).index = 0 ∧ ¬ Function.Bijective (T z) ∧
      Module.End.HasEigenvalue (lpCoordProjZero : Module.End ℂ H) 1) := by
  intro H T
  obtain ⟨hinf, hnt, _, hEig, _⟩ := analytic_fredholm_lp_two_meromorphic_witness
  have hnot_bij : ¬ Function.Bijective (T 0) := isUnit_iff_bijective.not.mp
    (by simpa [T] using (isUnit_one_sub_smul_lpCoordProjZero_iff 1).not.mpr (not_not.mpr rfl))
  exact ⟨hinf, hnt, fun _ _ ↦ ⟨TauCeti.isFredholm_one_sub isCompactOperator_lpCoordProjZero,
    _root_.ContinuousLinearMap.index_one_sub_eq_zero isCompactOperator_lpCoordProjZero,
    hnot_bij, hEig⟩⟩
end LpTwoWitnesses
end ContinuousLinearMap
end PaperLib
