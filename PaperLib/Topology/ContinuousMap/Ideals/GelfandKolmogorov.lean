module

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
public import TauCeti.Analysis.Normed.Algebra.Character.ZeroAtInfty

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ideals
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization

/-!
# Character Spectrum and Gelfand–Kolmogorov Theory for $C_0(X, \mathbb{K})$

This module develops the non-unital character spectrum and locally compact Gelfand–Kolmogorov
rigidity for the algebra $C_0(X, \mathbb{K})$ of continuous functions vanishing at infinity on a
locally compact Hausdorff space $X$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

1. **Automatic continuity and character spectrum**: Every non-unital $\mathbb{K}$-algebra
   homomorphism $\psi \colon C_0(X, \mathbb{K}) \to \mathbb{K}$ is contractive (hence continuous),
   and every nonzero one is point evaluation at a unique point of $X$ with operator norm $1$. Point
   evaluation defines a homeomorphism $X \simeq_{\mathrm{top}} \Omega(C_0(X, \mathbb{K}))$ onto the
   weak-$\star$ character spectrum.
2. **Locally compact Gelfand–Kolmogorov theorems**: Every non-unital $\mathbb{K}$-algebra
   isomorphism $C_0(X, \mathbb{K}) \simeq C_0(Y, \mathbb{K})$ is induced by precomposition with a
   unique homeomorphism $Y \simeq_{\mathrm{top}} X$ and is automatically $\star$-preserving and
   isometric. Over $\mathbb{R}$, every pure ring homomorphism $C_0(X, \mathbb{R}) \to
   C_0(Y, \mathbb{R})$ is automatically $\mathbb{R}$-linear, giving pure-ring Gelfand–Kolmogorov
   rigidity and automatic isometricity.

## Main declarations

- `ZeroAtInftyContinuousMap.norm_nonUnitalAlgHom_apply_le`,
  `ZeroAtInftyContinuousMap.continuous_of_nonUnitalAlgHom`,
  `ZeroAtInftyContinuousMap.toCLMOfNonUnitalAlgHom`,
  `ZeroAtInftyContinuousMap.opNorm_toCLMOfNonUnitalAlgHom_le_one`,
  `ZeroAtInftyContinuousMap.norm_evalCLM`,
  `ZeroAtInftyContinuousMap.existsUnique_eval_of_nonUnitalAlgHom`,
  `ZeroAtInftyContinuousMap.opNorm_toCLMOfNonUnitalAlgHom_eq_one`,
  `WeakDual.CharacterSpace.zeroAtInftyEval`,
  `WeakDual.CharacterSpace.opNorm_toCLM_zeroAtInftyEval`,
  `WeakDual.CharacterSpace.zeroAtInftyEval_bijective`,
  `WeakDual.CharacterSpace.zeroAtInftyHomeoEval_def`:
  automatic continuity, norm $1$, and point-evaluation homeomorphism
  $X \simeq_{\mathrm{top}} \Omega(C_0(X, \mathbb{K}))$ for the non-unital character spectrum.
- `WeakDual.CharacterSpace.zeroAtInftyCharacterComap`,
  `WeakDual.CharacterSpace.zeroAtInftyCharacterCongr`,
  `ZeroAtInftyContinuousMap.existsUnique_homeomorph_of_nonUnitalAlgEquiv`,
  `ZeroAtInftyContinuousMap.homeomorphOfNonUnitalAlgEquiv`,
  `ZeroAtInftyContinuousMap.map_star_of_nonUnitalAlgEquiv`,
  `ZeroAtInftyContinuousMap.norm_map_of_nonUnitalAlgEquiv`,
  `ZeroAtInftyContinuousMap.map_smul_of_nonUnitalRingHom`,
  `ZeroAtInftyContinuousMap.toNonUnitalAlgEquivOfRingEquiv`,
  `ZeroAtInftyContinuousMap.existsUnique_homeomorph_of_ringEquiv`,
  `ZeroAtInftyContinuousMap.homeomorphOfRingEquiv`,
  `ZeroAtInftyContinuousMap.norm_map_of_ringEquiv`:
  locally compact Gelfand–Kolmogorov theorems, automatic $\star$-preservation, automatic
  $\mathbb{R}$-linearity, and automatic isometricity.
-/

@[expose] public section

open Filter Topology OnePoint
open scoped ZeroAtInfty NonUnitalAlgEquiv

/-! ### Automatic continuity and character evaluation on $C_0(X, \mathbb{K})$ -/

namespace ZeroAtInftyContinuousMap

section CharacterTheory

section LiftOnePoint

variable {X 𝕜 : Type*} [TopologicalSpace X] [R1Space X] [NormedField 𝕜]

private noncomputable def liftToOnePointAlgHom (ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜) :
    C(OnePoint X, 𝕜) →ₐ[𝕜] 𝕜 :=
  (Unitization.lift ψ).comp (unitizationAlgEquiv X 𝕜 𝕜).symm.toAlgHom

private lemma liftToOnePointAlgHom_toOnePoint (ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜) (f : C₀(X, 𝕜)) :
    liftToOnePointAlgHom ψ f.toOnePoint = ψ f := by
  have hinr :
      (unitizationAlgEquiv X 𝕜 𝕜).symm f.toOnePoint = (f : Unitization 𝕜 C₀(X, 𝕜)) := by
    rw [← unitizationEquiv_inr (X := X) (R := 𝕜) f, coe_unitizationAlgEquiv_symm]
    exact (unitizationEquiv X 𝕜).symm_apply_apply _
  change (Unitization.lift ψ) ((unitizationAlgEquiv X 𝕜 𝕜).symm f.toOnePoint) = ψ f
  rw [hinr, ← Unitization.lift_symm_apply_apply, Equiv.symm_apply_apply]

end LiftOnePoint

section R1Space

variable {X 𝕜 : Type*} [TopologicalSpace X] [R1Space X] [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma norm_liftToOnePointAlgHom_le (ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜) (g : C(OnePoint X, 𝕜)) :
    ‖liftToOnePointAlgHom ψ g‖ ≤ ‖g‖ := by
  have hmem : liftToOnePointAlgHom ψ g ∈ Set.range g :=
    ContinuousMap.spectrum_eq_range g ▸ AlgHom.apply_mem_spectrum (liftToOnePointAlgHom ψ) g
  obtain ⟨p, hp⟩ := hmem
  rw [← hp]
  exact g.norm_coe_le_norm p

/-- Every non-unital $\mathbb{K}$-algebra homomorphism
$\psi \colon C_0(X, \mathbb{K}) \to \mathbb{K}$ on an $R_1$ space over a complete normed field
$\mathbb{K}$ is contractive: $\|\psi(f)\| \le \|f\|$. -/
theorem norm_nonUnitalAlgHom_apply_le (ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜) (f : C₀(X, 𝕜)) :
    ‖ψ f‖ ≤ ‖f‖ := by
  rw [← liftToOnePointAlgHom_toOnePoint ψ f]
  have hmem : liftToOnePointAlgHom ψ f.toOnePoint ∈ Set.range f.toOnePoint :=
    ContinuousMap.spectrum_eq_range f.toOnePoint ▸
      AlgHom.apply_mem_spectrum (liftToOnePointAlgHom ψ) f.toOnePoint
  obtain ⟨p, hp⟩ := hmem
  rw [← hp]
  induction p using OnePoint.rec with
  | infty => simp
  | coe x => simpa using norm_coe_le_norm f x

/-- Every non-unital $\mathbb{K}$-algebra homomorphism
$\psi \colon C_0(X, \mathbb{K}) \to \mathbb{K}$ is automatically continuous. -/
theorem continuous_of_nonUnitalAlgHom (ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜) : Continuous ψ :=
  AddMonoidHomClass.continuous_of_bound ψ 1 fun f ↦ by
    simpa using norm_nonUnitalAlgHom_apply_le ψ f

/-- Bundle a non-unital $\mathbb{K}$-algebra homomorphism
$\psi \colon C_0(X, \mathbb{K}) \to \mathbb{K}$ as a continuous linear map using its automatic
continuity. -/
def toCLMOfNonUnitalAlgHom (ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜) : C₀(X, 𝕜) →L[𝕜] 𝕜 where
  toFun := ψ
  map_add' := map_add ψ
  map_smul' := map_smul ψ
  cont := continuous_of_nonUnitalAlgHom ψ

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.toCLMOfNonUnitalAlgHom`. -/
theorem toCLMOfNonUnitalAlgHom_def (ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜) :
    toCLMOfNonUnitalAlgHom ψ =
      { toFun := ψ, map_add' := map_add ψ, map_smul' := map_smul ψ,
        cont := continuous_of_nonUnitalAlgHom ψ } := rfl

/-- Pointwise evaluation of `toCLMOfNonUnitalAlgHom ψ` equals `ψ f`. -/
@[simp, grind =]
theorem toCLMOfNonUnitalAlgHom_apply (ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜) (f : C₀(X, 𝕜)) :
    toCLMOfNonUnitalAlgHom ψ f = ψ f := rfl

end R1Space

section NontriviallyNormedField

variable {X 𝕜 : Type*} [TopologicalSpace X] [R1Space X] [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜]

/-- Every bundled non-unital algebra homomorphism into $\mathbb{K}$ has operator norm at most
$1$. -/
theorem opNorm_toCLMOfNonUnitalAlgHom_le_one (ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜) :
    ‖toCLMOfNonUnitalAlgHom ψ‖ ≤ 1 :=
  (toCLMOfNonUnitalAlgHom ψ).opNorm_le_bound zero_le_one fun f ↦ by
    rw [toCLMOfNonUnitalAlgHom_apply, one_mul]
    exact norm_nonUnitalAlgHom_apply_le ψ f

end NontriviallyNormedField

section LocallyCompactT2

variable {X 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜]

/-- On a locally compact Hausdorff space $X$, point evaluation at any $x \in X$ on
$C_0(X, \mathbb{K})$ has operator norm $1$. -/
@[simp, grind =]
theorem norm_evalCLM (x : X) : ‖(evalCLM 𝕜 x : C₀(X, 𝕜) →L[𝕜] 𝕜)‖ = 1 := by
  let ev : C₀(X, 𝕜) →L[𝕜] 𝕜 := evalCLM 𝕜 x
  change ‖ev‖ = 1
  refine le_antisymm
    (ev.opNorm_le_bound zero_le_one fun f ↦ by
      rw [show ev f = f x from evalCLM_apply 𝕜 x f, one_mul]
      exact norm_coe_le_norm f x) ?_
  obtain ⟨f, hfx_eq, hf_norm⟩ := exists_apply_eq_one (𝕜 := 𝕜) x
  have hfx : ‖ev f‖ = 1 := by
    rw [show ev f = f x from evalCLM_apply 𝕜 x f, hfx_eq, norm_one]
  calc
    (1 : ℝ) = ‖ev f‖ := hfx.symm
    _ ≤ ‖ev‖ * ‖f‖ := ev.le_opNorm f
    _ ≤ ‖ev‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg ev)
    _ = ‖ev‖ := mul_one _

/-- Every nonzero non-unital $\mathbb{K}$-algebra homomorphism
$\psi \colon C_0(X, \mathbb{K}) \to \mathbb{K}$ on a locally compact Hausdorff space $X$ is point
evaluation at a unique point $x \in X$. -/
theorem existsUnique_eval_of_nonUnitalAlgHom {ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜} (hψ : ψ ≠ 0) :
    ∃! x : X, ∀ f : C₀(X, 𝕜), ψ f = f x := by
  let ψ1 := liftToOnePointAlgHom ψ
  have hcont : Continuous ψ1 :=
    AddMonoidHomClass.continuous_of_bound ψ1 1 fun g ↦ by
      simpa using norm_liftToOnePointAlgHom_le ψ g
  let χ_weak : WeakDual 𝕜 C(OnePoint X, 𝕜) :=
    StrongDual.toWeakDual
      { toFun := ψ1, map_add' := map_add ψ1, map_smul' := map_smul ψ1, cont := hcont }
  have hχ_mem : χ_weak ∈ WeakDual.characterSpace 𝕜 C(OnePoint X, 𝕜) := by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨map_one ψ1, map_mul ψ1⟩
  obtain ⟨p, hp⟩ :=
    (WeakDual.CharacterSpace.continuousMapEval_bijective (OnePoint X) 𝕜).2 ⟨χ_weak, hχ_mem⟩
  have hp_eval : ∀ f : C₀(X, 𝕜), ψ f = f.toOnePoint p := fun f ↦ by
    rw [← liftToOnePointAlgHom_toOnePoint ψ f]
    exact (congrArg (fun χ : WeakDual.characterSpace 𝕜 C(OnePoint X, 𝕜) ↦ χ f.toOnePoint) hp).symm
  induction p using OnePoint.rec with
  | infty =>
    exfalso
    apply hψ
    ext f
    simpa using hp_eval f
  | coe x =>
    refine ⟨x, fun f ↦ by simpa using hp_eval f, fun y hy ↦ ?_⟩
    by_contra hyx
    obtain ⟨f, hfy, hfx⟩ := exists_apply_eq_one_apply_eq_zero (𝕜 := 𝕜) hyx
    exact one_ne_zero (hfy.symm.trans ((hy f).symm.trans ((hp_eval f).trans hfx)))

/-- Every nonzero non-unital $\mathbb{K}$-algebra homomorphism
$\psi \colon C_0(X, \mathbb{K}) \to \mathbb{K}$ on a locally compact Hausdorff space $X$ has
operator norm $1$. -/
theorem opNorm_toCLMOfNonUnitalAlgHom_eq_one {ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜} (hψ : ψ ≠ 0) :
    ‖toCLMOfNonUnitalAlgHom ψ‖ = 1 := by
  obtain ⟨x, hx, -⟩ := existsUnique_eval_of_nonUnitalAlgHom hψ
  have hEq : toCLMOfNonUnitalAlgHom ψ = evalCLM 𝕜 x := by
    ext f
    rw [toCLMOfNonUnitalAlgHom_apply, evalCLM_apply]
    exact hx f
  rw [hEq, norm_evalCLM]

end LocallyCompactT2

end CharacterTheory

end ZeroAtInftyContinuousMap

/-! ### Point-evaluation homeomorphism with the weak-* character spectrum -/

namespace WeakDual

namespace CharacterSpace

section ZeroAtInfty

variable {X 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜]

variable (X 𝕜) in
/-- Continuous point-evaluation map $x \mapsto \mathrm{ev}_x$ from a locally compact Hausdorff
space $X$ into the non-unital weak-$\star$ character spectrum
`WeakDual.characterSpace 𝕜 C₀(X, 𝕜)`. -/
noncomputable def zeroAtInftyEval : C(X, WeakDual.characterSpace 𝕜 C₀(X, 𝕜)) where
  toFun x :=
    ⟨StrongDual.toWeakDual (ZeroAtInftyContinuousMap.evalCLM 𝕜 x), by
      refine ⟨?_, fun f g ↦ ?_⟩
      · intro h0
        have hEq : (ZeroAtInftyContinuousMap.evalCLM 𝕜 x : C₀(X, 𝕜) →L[𝕜] 𝕜) = 0 :=
          (StrongDual.toWeakDual_inj _ _).mp h0
        have hnorm : ‖(ZeroAtInftyContinuousMap.evalCLM 𝕜 x : C₀(X, 𝕜) →L[𝕜] 𝕜)‖ = 0 := by
          rw [hEq, norm_zero]
        rw [ZeroAtInftyContinuousMap.norm_evalCLM] at hnorm
        exact one_ne_zero hnorm
      · simp [ZeroAtInftyContinuousMap.evalCLM_apply]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact WeakDual.continuous_of_continuous_eval fun f ↦ by
      simpa [ZeroAtInftyContinuousMap.evalCLM_apply] using map_continuous f

/-- Applying the character `zeroAtInftyEval X 𝕜 x` to `f` evaluates `f x`. -/
@[simp, grind =]
theorem zeroAtInftyEval_apply_apply (x : X) (f : C₀(X, 𝕜)) :
    zeroAtInftyEval X 𝕜 x f = f x := by
  change StrongDual.toWeakDual (ZeroAtInftyContinuousMap.evalCLM 𝕜 x) f = f x
  rw [StrongDual.toWeakDual_apply, ZeroAtInftyContinuousMap.evalCLM_apply]

/-- Point evaluation in the character space of $C_0(X, \mathbb{K})$ has continuous-linear-map
operator norm $1$. -/
@[simp, grind =]
theorem opNorm_toCLM_zeroAtInftyEval (x : X) :
    ‖toCLM (zeroAtInftyEval X 𝕜 x)‖ = 1 :=
  ZeroAtInftyContinuousMap.norm_evalCLM x

variable (X 𝕜) in
/-- Point evaluation $X \to \Omega(C_0(X, \mathbb{K}))$ is bijective on locally compact Hausdorff
spaces. -/
theorem zeroAtInftyEval_bijective : Function.Bijective (zeroAtInftyEval X 𝕜) := by
  constructor
  · intro x y hxy
    have hne : toNonUnitalAlgHom (zeroAtInftyEval X 𝕜 x) ≠ 0 := by
      intro h0
      apply (zeroAtInftyEval X 𝕜 x).prop.1
      exact DFunLike.ext _ _ fun f ↦ DFunLike.congr_fun h0 f
    obtain ⟨z, -, huniq⟩ := ZeroAtInftyContinuousMap.existsUnique_eval_of_nonUnitalAlgHom hne
    have hx : x = z := huniq x fun f ↦ zeroAtInftyEval_apply_apply x f
    have hy : y = z := huniq y fun f ↦ by
      have hval := congrArg (fun χ : WeakDual.characterSpace 𝕜 C₀(X, 𝕜) ↦ χ f) hxy
      exact hval.trans (zeroAtInftyEval_apply_apply y f)
    exact hx.trans hy.symm
  · intro φ
    have hne : toNonUnitalAlgHom φ ≠ 0 := by
      intro h0
      apply φ.prop.1
      exact DFunLike.ext _ _ fun f ↦ DFunLike.congr_fun h0 f
    obtain ⟨x, hx, -⟩ := ZeroAtInftyContinuousMap.existsUnique_eval_of_nonUnitalAlgHom hne
    exact ⟨x, CharacterSpace.ext fun f ↦ (zeroAtInftyEval_apply_apply x f).trans (hx f).symm⟩

/-- Coercion of `zeroAtInftyHomeoEval X 𝕜` to a function agrees with `zeroAtInftyEval X 𝕜`. -/
theorem zeroAtInftyHomeoEval_def :
    ⇑(zeroAtInftyHomeoEval X 𝕜) = zeroAtInftyEval X 𝕜 := by
  ext x f
  simp

/-- Applying `zeroAtInftyHomeoEval X 𝕜 x` to `f` evaluates `f x`. -/
@[grind =]
theorem zeroAtInftyHomeoEval_apply_apply (x : X) (f : C₀(X, 𝕜)) :
    zeroAtInftyHomeoEval X 𝕜 x f = f x :=
  zeroAtInftyHomeoEval_apply X 𝕜 x f

/-- Evaluating `f` at `(zeroAtInftyHomeoEval X 𝕜).symm φ` equals `φ f`. -/
@[simp, grind =]
theorem apply_zeroAtInftyHomeoEval_symm (φ : WeakDual.characterSpace 𝕜 C₀(X, 𝕜)) (f : C₀(X, 𝕜)) :
    f ((zeroAtInftyHomeoEval X 𝕜).symm φ) = φ f := by
  simpa using (zeroAtInftyHomeoEval_apply X 𝕜 ((zeroAtInftyHomeoEval X 𝕜).symm φ) f).symm

/-- On a nonempty locally compact Hausdorff space $X$, the character space of $C_0(X, \mathbb{K})$
is nonempty. -/
instance instNonemptyCharacterSpaceZeroAtInfty [Nonempty X] :
    Nonempty (WeakDual.characterSpace 𝕜 C₀(X, 𝕜)) :=
  Nonempty.map (zeroAtInftyHomeoEval X 𝕜) inferInstance

/-- On a nontrivial locally compact Hausdorff space $X$, the character space of $C_0(X, \mathbb{K})$
is nontrivial. -/
instance instNontrivialCharacterSpaceZeroAtInfty [Nontrivial X] :
    Nontrivial (WeakDual.characterSpace 𝕜 C₀(X, 𝕜)) :=
  (zeroAtInftyHomeoEval X 𝕜).toEquiv.symm.nontrivial

end ZeroAtInfty

section CharacterCongr

variable {X Y 𝕜 : Type*} [TopologicalSpace X] [R1Space X]
  [TopologicalSpace Y] [R1Space Y] [RCLike 𝕜]

/-- Continuous contravariant pullback on weak-$\star$ character spaces induced by a non-unital
$\mathbb{K}$-algebra isomorphism $\Phi \colon C_0(X, \mathbb{K}) \simeq C_0(Y, \mathbb{K})$. -/
noncomputable def zeroAtInftyCharacterComap (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) :
    C(WeakDual.characterSpace 𝕜 C₀(Y, 𝕜), WeakDual.characterSpace 𝕜 C₀(X, 𝕜)) where
  toFun χ :=
    ⟨StrongDual.toWeakDual
        (ZeroAtInftyContinuousMap.toCLMOfNonUnitalAlgHom
          ((toNonUnitalAlgHom χ).comp Φ.toNonUnitalAlgHom)), by
      refine ⟨?_, fun f g ↦ by simp [map_mul]⟩
      intro h0
      apply χ.prop.1
      refine DFunLike.ext _ _ fun g ↦ ?_
      have hfg :
          StrongDual.toWeakDual
            (ZeroAtInftyContinuousMap.toCLMOfNonUnitalAlgHom
              ((toNonUnitalAlgHom χ).comp Φ.toNonUnitalAlgHom)) (Φ.symm g) = 0 := by
        rw [h0]; rfl
      change χ g = 0
      simpa only [StrongDual.toWeakDual_apply,
        ZeroAtInftyContinuousMap.toCLMOfNonUnitalAlgHom_apply, NonUnitalAlgHom.comp_apply,
        coe_toNonUnitalAlgHom, NonUnitalAlgEquiv.coe_toNonUnitalAlgHom,
        NonUnitalAlgEquiv.apply_symm_apply] using hfg⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact WeakDual.continuous_of_continuous_eval fun f ↦
      (WeakDual.eval_continuous (Φ f)).comp continuous_subtype_val

omit [R1Space Y] in
/-- Evaluating the pulled-back character `zeroAtInftyCharacterComap Φ χ` at `f` gives `χ (Φ f)`.
-/
@[simp, grind =]
theorem zeroAtInftyCharacterComap_apply_apply (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜))
    (χ : WeakDual.characterSpace 𝕜 C₀(Y, 𝕜)) (f : C₀(X, 𝕜)) :
    zeroAtInftyCharacterComap Φ χ f = χ (Φ f) := rfl

/-- Contravariant homeomorphism between weak-$\star$ character spectra induced by a non-unital
$\mathbb{K}$-algebra isomorphism $\Phi \colon C_0(X, \mathbb{K}) \simeq C_0(Y, \mathbb{K})$. -/
noncomputable def zeroAtInftyCharacterCongr (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) :
    WeakDual.characterSpace 𝕜 C₀(Y, 𝕜) ≃ₜ WeakDual.characterSpace 𝕜 C₀(X, 𝕜) where
  toFun := zeroAtInftyCharacterComap Φ
  invFun := zeroAtInftyCharacterComap Φ.symm
  left_inv χ := CharacterSpace.ext fun g ↦ by simp
  right_inv χ := CharacterSpace.ext fun f ↦ by simp
  continuous_toFun := map_continuous (zeroAtInftyCharacterComap Φ)
  continuous_invFun := map_continuous (zeroAtInftyCharacterComap Φ.symm)

/-- Evaluating `zeroAtInftyCharacterCongr Φ χ` at `f` gives `χ (Φ f)`. -/
@[simp, grind =]
theorem zeroAtInftyCharacterCongr_apply_apply (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜))
    (χ : WeakDual.characterSpace 𝕜 C₀(Y, 𝕜)) (f : C₀(X, 𝕜)) :
    zeroAtInftyCharacterCongr Φ χ f = χ (Φ f) := rfl

/-- The inverse of `zeroAtInftyCharacterCongr Φ` is `zeroAtInftyCharacterCongr Φ.symm`. -/
@[simp, grind =]
theorem zeroAtInftyCharacterCongr_symm (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) :
    (zeroAtInftyCharacterCongr Φ).symm = zeroAtInftyCharacterCongr Φ.symm := rfl

end CharacterCongr

end CharacterSpace

end WeakDual

/-! ### Locally compact Gelfand–Kolmogorov theorems -/

namespace ZeroAtInftyContinuousMap

section NonUnitalAlgEquivGelfandKolmogorov

variable {X Y 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] [RCLike 𝕜]

/-- The canonical homeomorphism $\varphi \colon Y \simeq_{\mathrm{top}} X$ inducing a non-unital
$\mathbb{K}$-algebra isomorphism $\Phi \colon C_0(X, \mathbb{K}) \simeq C_0(Y, \mathbb{K})$ via
precomposition $\Phi(f) = f \circ \varphi$. -/
noncomputable def homeomorphOfNonUnitalAlgEquiv (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) : Y ≃ₜ X :=
  (WeakDual.CharacterSpace.zeroAtInftyHomeoEval Y 𝕜).trans
    ((WeakDual.CharacterSpace.zeroAtInftyCharacterCongr Φ).trans
      (WeakDual.CharacterSpace.zeroAtInftyHomeoEval X 𝕜).symm)

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.homeomorphOfNonUnitalAlgEquiv`. -/
theorem homeomorphOfNonUnitalAlgEquiv_def (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) (y : Y) :
    homeomorphOfNonUnitalAlgEquiv Φ y =
      (WeakDual.CharacterSpace.zeroAtInftyHomeoEval X 𝕜).symm
        (WeakDual.CharacterSpace.zeroAtInftyCharacterCongr Φ
          (WeakDual.CharacterSpace.zeroAtInftyHomeoEval Y 𝕜 y)) := rfl

/-- Evaluating `f` at `homeomorphOfNonUnitalAlgEquiv Φ y` equals `Φ f y`. -/
@[simp, grind =]
theorem apply_homeomorphOfNonUnitalAlgEquiv (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) (f : C₀(X, 𝕜))
    (y : Y) :
    f (homeomorphOfNonUnitalAlgEquiv Φ y) = Φ f y := by
  rw [homeomorphOfNonUnitalAlgEquiv_def,
    WeakDual.CharacterSpace.apply_zeroAtInftyHomeoEval_symm,
    WeakDual.CharacterSpace.zeroAtInftyCharacterCongr_apply_apply,
    WeakDual.CharacterSpace.zeroAtInftyHomeoEval_apply_apply]

/-- Every non-unital $\mathbb{K}$-algebra isomorphism
$\Phi \colon C_0(X, \mathbb{K}) \simeq C_0(Y, \mathbb{K})$ acts by precomposition with
`homeomorphOfNonUnitalAlgEquiv Φ`. -/
theorem apply_eq_comp_homeomorphOfNonUnitalAlgEquiv (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜))
    (f : C₀(X, 𝕜)) :
    Φ f = f.comp (homeomorphOfNonUnitalAlgEquiv Φ).toCocompactMap := by
  ext y
  exact (apply_homeomorphOfNonUnitalAlgEquiv Φ f y).symm

/-- Precomposing `f` with `homeomorphOfNonUnitalAlgEquiv Φ` equals `Φ f`. -/
@[simp, grind =]
theorem comp_homeomorphOfNonUnitalAlgEquiv (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) (f : C₀(X, 𝕜)) :
    f.comp (homeomorphOfNonUnitalAlgEquiv Φ).toCocompactMap = Φ f :=
  (apply_eq_comp_homeomorphOfNonUnitalAlgEquiv Φ f).symm

/-- **Locally compact Gelfand–Kolmogorov theorem (non-unital $\mathbb{K}$-algebra form).**
Every non-unital $\mathbb{K}$-algebra isomorphism
$\Phi \colon C_0(X, \mathbb{K}) \simeq C_0(Y, \mathbb{K})$ between locally compact Hausdorff spaces
is induced by precomposition with a unique homeomorphism
$\varphi \colon Y \simeq_{\mathrm{top}} X$. -/
theorem existsUnique_homeomorph_of_nonUnitalAlgEquiv (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) :
    ∃! φ : Y ≃ₜ X, ∀ f : C₀(X, 𝕜), Φ f = f.comp φ.toCocompactMap := by
  refine ⟨homeomorphOfNonUnitalAlgEquiv Φ, apply_eq_comp_homeomorphOfNonUnitalAlgEquiv Φ,
    fun ψ hψ ↦ ?_⟩
  ext y
  apply (WeakDual.CharacterSpace.zeroAtInftyEval_bijective X 𝕜).1
  ext f
  rw [WeakDual.CharacterSpace.zeroAtInftyEval_apply_apply,
    WeakDual.CharacterSpace.zeroAtInftyEval_apply_apply, apply_homeomorphOfNonUnitalAlgEquiv]
  exact (DFunLike.congr_fun (hψ f) y).symm

/-- The inverse of `homeomorphOfNonUnitalAlgEquiv Φ` is `homeomorphOfNonUnitalAlgEquiv Φ.symm`.
-/
@[simp, grind =]
theorem homeomorphOfNonUnitalAlgEquiv_symm (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) :
    (homeomorphOfNonUnitalAlgEquiv Φ).symm = homeomorphOfNonUnitalAlgEquiv Φ.symm := by
  refine (existsUnique_homeomorph_of_nonUnitalAlgEquiv Φ.symm).unique (fun g ↦ ?_)
    (apply_eq_comp_homeomorphOfNonUnitalAlgEquiv Φ.symm)
  ext x
  change Φ.symm g x = g ((homeomorphOfNonUnitalAlgEquiv Φ).symm x)
  have h :=
    apply_homeomorphOfNonUnitalAlgEquiv Φ (Φ.symm g) ((homeomorphOfNonUnitalAlgEquiv Φ).symm x)
  rw [Homeomorph.apply_symm_apply, NonUnitalAlgEquiv.apply_symm_apply] at h
  exact h

/-- The homeomorphism induced by `NonUnitalAlgEquiv.refl 𝕜 C₀(X, 𝕜)` is `Homeomorph.refl X`. -/
@[simp, grind =]
theorem homeomorphOfNonUnitalAlgEquiv_refl :
    homeomorphOfNonUnitalAlgEquiv (NonUnitalAlgEquiv.refl 𝕜 C₀(X, 𝕜)) = Homeomorph.refl X := by
  symm
  exact (existsUnique_homeomorph_of_nonUnitalAlgEquiv (NonUnitalAlgEquiv.refl 𝕜 C₀(X, 𝕜))).unique
    (fun _ ↦ rfl)
    (apply_eq_comp_homeomorphOfNonUnitalAlgEquiv (NonUnitalAlgEquiv.refl 𝕜 C₀(X, 𝕜)))

/-- Every non-unital $\mathbb{K}$-algebra isomorphism between $C_0(X, \mathbb{K})$ and
$C_0(Y, \mathbb{K})$ on locally compact Hausdorff spaces automatically commutes with the pointwise
involution $\star$. -/
theorem map_star_of_nonUnitalAlgEquiv (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) (f : C₀(X, 𝕜)) :
    Φ (star f) = star (Φ f) := by
  ext y
  rw [← apply_homeomorphOfNonUnitalAlgEquiv, star_apply, star_apply,
    apply_homeomorphOfNonUnitalAlgEquiv]

/-- Every non-unital $\mathbb{K}$-algebra isomorphism between $C_0(X, \mathbb{K})$ and
$C_0(Y, \mathbb{K})$ on locally compact Hausdorff spaces is automatically an isometry. -/
theorem norm_map_of_nonUnitalAlgEquiv (Φ : C₀(X, 𝕜) ≃ₙₐ[𝕜] C₀(Y, 𝕜)) (f : C₀(X, 𝕜)) :
    ‖Φ f‖ = ‖f‖ := by
  rw [apply_eq_comp_homeomorphOfNonUnitalAlgEquiv Φ f]
  exact norm_comp_toCocompactMap f (homeomorphOfNonUnitalAlgEquiv Φ)

end NonUnitalAlgEquivGelfandKolmogorov

/-! ### Automatic $\mathbb{R}$-linearity and Gelfand–Kolmogorov for pure ring isomorphisms -/

section RealRingHom

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma forall_nonneg_iff_exists_mul_self (f : C₀(X, ℝ)) :
    (∀ x : X, 0 ≤ f x) ↔ ∃ h : C₀(X, ℝ), f = h * h := by
  constructor
  · intro hf
    refine ⟨{ toFun := fun x ↦ Real.sqrt (f x)
              continuous_toFun := Real.continuous_sqrt.comp (map_continuous f)
              zero_at_infty' :=
                Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp (zero_at_infty f) }, ?_⟩
    ext x
    exact (Real.mul_self_sqrt (hf x)).symm
  · rintro ⟨h, rfl⟩ x
    exact mul_self_nonneg (h x)

private lemma apply_nonneg_of_nonUnitalRingHom (ψ : C₀(X, ℝ) →ₙ+* C₀(Y, ℝ)) {f : C₀(X, ℝ)}
    (hf : ∀ x : X, 0 ≤ f x) (y : Y) :
    0 ≤ ψ f y := by
  obtain ⟨h, rfl⟩ := (forall_nonneg_iff_exists_mul_self f).mp hf
  rw [map_mul, _root_.mul_apply]
  exact mul_self_nonneg (ψ h y)

private lemma apply_mono_of_nonUnitalRingHom (ψ : C₀(X, ℝ) →ₙ+* C₀(Y, ℝ)) {f₁ f₂ : C₀(X, ℝ)}
    (hle : ∀ x : X, f₁ x ≤ f₂ x) (y : Y) :
    ψ f₁ y ≤ ψ f₂ y := by
  have hsub : 0 ≤ ψ (f₂ - f₁) y :=
    apply_nonneg_of_nonUnitalRingHom ψ (fun x ↦ sub_nonneg.mpr (hle x)) y
  rw [map_sub, _root_.sub_apply] at hsub
  exact sub_nonneg.mp hsub

private lemma map_smul_of_nonUnitalRingHom_of_nonneg (ψ : C₀(X, ℝ) →ₙ+* C₀(Y, ℝ)) (r : ℝ)
    {f : C₀(X, ℝ)} (hf : ∀ x : X, 0 ≤ f x) :
    ψ (r • f) = r • ψ f := by
  ext y
  change ψ (r • f) y = r * ψ f y
  have hfy : 0 ≤ ψ f y := apply_nonneg_of_nonUnitalRingHom ψ hf y
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    rcases eq_or_lt_of_le hfy with hfy0 | hfy_pos
    · obtain ⟨q, hq⟩ := exists_rat_gt r
      have hle := apply_mono_of_nonUnitalRingHom ψ (f₁ := r • f) (f₂ := (q : ℝ) • f)
        (fun x ↦ mul_le_mul_of_nonneg_right hq.le (hf x)) y
      rw [map_ratCast_smul ψ ℝ ℝ q f, _root_.smul_apply, smul_eq_mul, ← hfy0, mul_zero] at hle
      rw [← hfy0, mul_zero] at hlt
      linarith
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn ((lt_div_iff₀ hfy_pos).mpr hlt)
      have hle := apply_mono_of_nonUnitalRingHom ψ (f₁ := r • f) (f₂ := (q : ℝ) • f)
        (fun x ↦ mul_le_mul_of_nonneg_right hq₁.le (hf x)) y
      rw [map_ratCast_smul ψ ℝ ℝ q f, _root_.smul_apply, smul_eq_mul] at hle
      linarith [(lt_div_iff₀ hfy_pos).mp hq₂]
  · by_contra! hlt
    rcases eq_or_lt_of_le hfy with hfy0 | hfy_pos
    · obtain ⟨q, hq⟩ := exists_rat_lt r
      have hle := apply_mono_of_nonUnitalRingHom ψ (f₁ := (q : ℝ) • f) (f₂ := r • f)
        (fun x ↦ mul_le_mul_of_nonneg_right hq.le (hf x)) y
      rw [map_ratCast_smul ψ ℝ ℝ q f, _root_.smul_apply, smul_eq_mul, ← hfy0, mul_zero] at hle
      rw [← hfy0, mul_zero] at hlt
      linarith
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn ((div_lt_iff₀ hfy_pos).mpr hlt)
      have hle := apply_mono_of_nonUnitalRingHom ψ (f₁ := (q : ℝ) • f) (f₂ := r • f)
        (fun x ↦ mul_le_mul_of_nonneg_right hq₂.le (hf x)) y
      rw [map_ratCast_smul ψ ℝ ℝ q f, _root_.smul_apply, smul_eq_mul] at hle
      linarith [(div_lt_iff₀ hfy_pos).mp hq₁]

/-- Every non-unital ring homomorphism $\psi \colon C_0(X, \mathbb{R}) \to C_0(Y, \mathbb{R})$
between spaces of real continuous functions vanishing at infinity is automatically
$\mathbb{R}$-linear. -/
theorem map_smul_of_nonUnitalRingHom (ψ : C₀(X, ℝ) →ₙ+* C₀(Y, ℝ)) (r : ℝ) (f : C₀(X, ℝ)) :
    ψ (r • f) = r • ψ f := by
  have hf_eq : f = f⁺ - f⁻ := (posPart_sub_negPart_eq f).symm
  have hdecomp : r • f = r • f⁺ - r • f⁻ := by
    ext x
    have hfx : f x = f⁺ x - f⁻ x := DFunLike.congr_fun hf_eq x
    change r * f x = r * f⁺ x - r * f⁻ x
    rw [hfx, mul_sub]
  rw [hdecomp, map_sub,
    map_smul_of_nonUnitalRingHom_of_nonneg ψ r
      (fun x ↦ by rw [posPart_apply]; exact posPart_nonneg (f x)),
    map_smul_of_nonUnitalRingHom_of_nonneg ψ r
      (fun x ↦ by rw [negPart_apply]; exact negPart_nonneg (f x))]
  ext y
  have hψ : ψ f y = ψ f⁺ y - ψ f⁻ y := by
    simpa only [map_sub, _root_.sub_apply] using
      DFunLike.congr_fun (congrArg ψ hf_eq) y
  change r * ψ f⁺ y - r * ψ f⁻ y = r * ψ f y
  rw [hψ, mul_sub]

/-- Upgrade any pure ring isomorphism
$\Phi \colon C_0(X, \mathbb{R}) \simeq_{+\cdot} C_0(Y, \mathbb{R})$ to a non-unital
$\mathbb{R}$-algebra isomorphism using automatic $\mathbb{R}$-linearity. -/
def toNonUnitalAlgEquivOfRingEquiv (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) : C₀(X, ℝ) ≃ₙₐ[ℝ] C₀(Y, ℝ) where
  __ := Φ
  map_smul' := map_smul_of_nonUnitalRingHom Φ.toNonUnitalRingHom

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.toNonUnitalAlgEquivOfRingEquiv`. -/
theorem toNonUnitalAlgEquivOfRingEquiv_def (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) :
    toNonUnitalAlgEquivOfRingEquiv Φ =
      { Φ with map_smul' := map_smul_of_nonUnitalRingHom Φ.toNonUnitalRingHom } := rfl

/-- Coercing `toNonUnitalAlgEquivOfRingEquiv Φ` to a function agrees with coercing `Φ`. -/
@[simp]
theorem coe_toNonUnitalAlgEquivOfRingEquiv (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) :
    ⇑(toNonUnitalAlgEquivOfRingEquiv Φ) = Φ := rfl

/-- Taking the inverse of `toNonUnitalAlgEquivOfRingEquiv Φ` commutes with `symm`. -/
@[simp, grind =]
theorem toNonUnitalAlgEquivOfRingEquiv_symm (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) :
    (toNonUnitalAlgEquivOfRingEquiv Φ).symm = toNonUnitalAlgEquivOfRingEquiv Φ.symm := rfl

end RealRingHom

section RingEquivGelfandKolmogorov

variable {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]

/-- The canonical homeomorphism $\varphi \colon Y \simeq_{\mathrm{top}} X$ inducing a pure ring
isomorphism $\Phi \colon C_0(X, \mathbb{R}) \simeq_{+\cdot} C_0(Y, \mathbb{R})$ via precomposition
$\Phi(f) = f \circ \varphi$. -/
noncomputable def homeomorphOfRingEquiv (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) : Y ≃ₜ X :=
  homeomorphOfNonUnitalAlgEquiv (toNonUnitalAlgEquivOfRingEquiv Φ)

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.homeomorphOfRingEquiv`. -/
theorem homeomorphOfRingEquiv_def (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) (y : Y) :
    homeomorphOfRingEquiv Φ y =
      homeomorphOfNonUnitalAlgEquiv (toNonUnitalAlgEquivOfRingEquiv Φ) y := rfl

/-- Evaluating `f` at `homeomorphOfRingEquiv Φ y` equals `Φ f y`. -/
@[simp, grind =]
theorem apply_homeomorphOfRingEquiv (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) (f : C₀(X, ℝ)) (y : Y) :
    f (homeomorphOfRingEquiv Φ y) = Φ f y :=
  apply_homeomorphOfNonUnitalAlgEquiv (toNonUnitalAlgEquivOfRingEquiv Φ) f y

/-- Every pure ring isomorphism $\Phi \colon C_0(X, \mathbb{R}) \simeq_{+\cdot} C_0(Y, \mathbb{R})$
acts by precomposition with `homeomorphOfRingEquiv Φ`. -/
theorem apply_eq_comp_homeomorphOfRingEquiv (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) (f : C₀(X, ℝ)) :
    Φ f = f.comp (homeomorphOfRingEquiv Φ).toCocompactMap :=
  apply_eq_comp_homeomorphOfNonUnitalAlgEquiv (toNonUnitalAlgEquivOfRingEquiv Φ) f

/-- Precomposing `f` with `homeomorphOfRingEquiv Φ` equals `Φ f`. -/
@[simp, grind =]
theorem comp_homeomorphOfRingEquiv (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) (f : C₀(X, ℝ)) :
    f.comp (homeomorphOfRingEquiv Φ).toCocompactMap = Φ f :=
  (apply_eq_comp_homeomorphOfRingEquiv Φ f).symm

/-- **Locally compact Gelfand–Kolmogorov theorem (pure real ring form).** Every pure ring
isomorphism $\Phi \colon C_0(X, \mathbb{R}) \simeq_{+\cdot} C_0(Y, \mathbb{R})$ between locally
compact Hausdorff spaces (with no linearity or continuity assumed) is induced by precomposition
with a unique homeomorphism $\varphi \colon Y \simeq_{\mathrm{top}} X$. -/
theorem existsUnique_homeomorph_of_ringEquiv (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) :
    ∃! φ : Y ≃ₜ X, ∀ f : C₀(X, ℝ), Φ f = f.comp φ.toCocompactMap :=
  existsUnique_homeomorph_of_nonUnitalAlgEquiv (toNonUnitalAlgEquivOfRingEquiv Φ)

/-- The inverse of `homeomorphOfRingEquiv Φ` is `homeomorphOfRingEquiv Φ.symm`. -/
@[simp, grind =]
theorem homeomorphOfRingEquiv_symm (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) :
    (homeomorphOfRingEquiv Φ).symm = homeomorphOfRingEquiv Φ.symm :=
  homeomorphOfNonUnitalAlgEquiv_symm (toNonUnitalAlgEquivOfRingEquiv Φ)

/-- The homeomorphism induced by `RingEquiv.refl C₀(X, ℝ)` is `Homeomorph.refl X`. -/
@[simp, grind =]
theorem homeomorphOfRingEquiv_refl :
    homeomorphOfRingEquiv (RingEquiv.refl C₀(X, ℝ)) = Homeomorph.refl X :=
  homeomorphOfNonUnitalAlgEquiv_refl

/-- Every pure ring isomorphism $\Phi \colon C_0(X, \mathbb{R}) \simeq_{+\cdot} C_0(Y, \mathbb{R})$
between locally compact Hausdorff spaces is automatically an isometry. -/
theorem norm_map_of_ringEquiv (Φ : C₀(X, ℝ) ≃+* C₀(Y, ℝ)) (f : C₀(X, ℝ)) :
    ‖Φ f‖ = ‖f‖ :=
  norm_map_of_nonUnitalAlgEquiv (toNonUnitalAlgEquivOfRingEquiv Φ) f

end RingEquivGelfandKolmogorov

end ZeroAtInftyContinuousMap
