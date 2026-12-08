module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FreeLocus
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Covering.Convex

/-!
# The Modular `j`-Covering of `ℂ \ {0, 1728}` and Punctured-Disc Monodromy

This module builds the modular-covering infrastructure and monodromy reductions on a punctured disc
from TauCeti's modular invariant `j : ℍ → ℂ`:

1. **The modular covering map** `Complex.modularJCover`: the restriction of `TauCeti.ModularForm.j`
   to the free locus `TauCeti.freeLocus TauCeti.ModularGroup.psl2zToPSL2R.range ℍ` takes values in
   the twice-punctured plane `ℂ \ {0, 1728}` (`Complex.j_mem_puncturedPlane01728_iff`), is a
   topological covering map (`Complex.isCoveringMap_modularJCover`), and is locally injective and
   holomorphic (`Complex.isLocalHomeomorph_modularJCover`,
   `Complex.differentiableOn_of_j_comp_differentiableOn`).
2. **Deck transformations and lifting on convex domains**: any holomorphic map from a convex open
   subset `U ⊆ ℂ` into `ℂ \ {0, 1728}` lifts holomorphically to `ℍ`
   (`Complex.exists_differentiableOn_lift_j_of_convex`). Any two continuous lifts of the same map on
   a preconnected set differ by a constant element of `SL(2, ℤ)`
   (`Complex.exists_sl2z_smul_eq_of_j_comp_eq`).
3. **Hyperbolic Schwarz–Pick bound and `SL(2, ℤ)` classification**:
   - Any holomorphic map from a left half-plane `L_a = {w : ℂ | w.re < a}` to `ℍ` contracts the
     hyperbolic distance (`Complex.cosh_dist_add_two_pi_I_le`), forcing
     `dist (H (w + 2πi)) (H w) → 0` as `w.re → -∞`.
   - Combining this with `Matrix.SpecialLinearGroup.trace_sq_sub_four_le` rules out hyperbolic
     monodromy (`|tr A| ≥ 3`) in `SL(2, ℤ)` (`Complex.abs_trace_le_two_of_period_smul`).
   - Every matrix `A ∈ SL(2, ℤ)` with `|tr A| < 2` satisfies `A ^ 6 • z = z` for all `z : ℍ`
     (`Complex.pow_six_smul_eq_self_of_abs_trace_lt_two`), and every matrix `A ∈ SL(2, ℤ)` with
     `|tr A| = 2` is conjugate in `SL(2, ℤ)` to a power of `T` up to sign, hence acts as
     `σ • (A • z) = (σ • z) + k` (`Complex.exists_conj_T_zpow_smul_of_abs_trace_eq_two`).
4. **Elliptic and parabolic monodromy cases**: given a holomorphic lift `H` on
   `{w : ℂ | w.re < Real.log r}` with `j (H w) = g (Complex.exp w)` and monodromy
   `H (w + 2πi) = A • H w`, `g` is meromorphic at `0` both in the elliptic case `|tr A| < 2`
   (`Complex.meromorphicAt_zero_of_elliptic_lift`) and in the parabolic/central case `|tr A| = 2`
   (`Complex.meromorphicAt_zero_of_parabolic_lift`).

## Main declarations

* `Complex.puncturedPlane01728`: the twice-punctured complex plane `({0, 1728} : Set ℂ)ᶜ`.
* `Complex.j_mem_puncturedPlane01728_iff`: `j z ∈ ({0, 1728} : Set ℂ)ᶜ` iff `z` lies in the free
  locus of `psl2zToPSL2R.range`.
* `Complex.modularJCover`: the covering projection from the free locus of `ℍ` onto
  `Complex.puncturedPlane01728`.
* `Complex.isCoveringMap_modularJCover`: `Complex.modularJCover` is a covering map.
* `Complex.exists_differentiableOn_lift_j_of_convex`: holomorphic lifting from convex open subsets
  of `ℂ` into `ℍ`.
* `Complex.exists_sl2z_smul_eq_of_j_comp_eq`: deck-transformation rigidity for lifts on
  preconnected domains.
* `Complex.abs_trace_le_two_of_period_smul`: a holomorphic map `H : {w | w.re < a} → ℍ`
  with `H (w + 2πi) = A • H w` has `|tr A| ≤ 2`.
* `Complex.pow_six_smul_eq_self_of_abs_trace_lt_two`: elliptic/central `SL(2, ℤ)` matrices have
  projective order dividing `6`.
* `Complex.exists_conj_T_zpow_smul_of_abs_trace_eq_two`: parabolic/central `SL(2, ℤ)` matrices
  conjugate to translations `z ↦ z + k`.
* `Complex.meromorphicAt_zero_of_elliptic_lift`,
  `Complex.meromorphicAt_zero_of_parabolic_lift`: elliptic and parabolic monodromy cases of the
  normalized Great Picard Theorem on `Metric.ball 0 r \ {0}`.
-/

public noncomputable section

open Filter Function Matrix Matrix.SpecialLinearGroup Metric MulAction OnePoint Set Topology
  UpperHalfPlane TauCeti TauCeti.ModularForm TauCeti.ModularGroup
open _root_.Subgroup.CompactifiedQuotient
open scoped ComplexConjugate Manifold MatrixGroups Modular Real

namespace Complex

/-! ### 1. The Modular Covering Map `freeLocus → ℂ \ {0, 1728}` -/

/-- The twice-punctured complex plane `ℂ \ {0, 1728}`. -/
def puncturedPlane01728 : Set ℂ := ({(0 : ℂ), 1728} : Set ℂ)ᶜ

/-- Definitional unfolding of `Complex.puncturedPlane01728`. -/
theorem puncturedPlane01728_def :
    puncturedPlane01728 = ({(0 : ℂ), 1728} : Set ℂ)ᶜ := by
  rfl

@[simp, grind =]
theorem mem_puncturedPlane01728_iff {w : ℂ} :
    w ∈ puncturedPlane01728 ↔ w ≠ 0 ∧ w ≠ 1728 := by
  simp [puncturedPlane01728]

/-- A point `z ∈ ℍ` lies in the free locus of `psl2zToPSL2R.range` if and only if
`j z ≠ 0` and `j z ≠ 1728`. -/
theorem j_mem_puncturedPlane01728_iff (z : ℍ) :
    j z ∈ puncturedPlane01728 ↔ z ∈ freeLocus psl2zToPSL2R.range ℍ := by
  rw [mem_puncturedPlane01728_iff, mem_freeLocus, stabilizer_psl2zToPSL2RRange_eq_bot_iff]
  have h0 : j z ≠ 0 ↔ Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) z ≠
      Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) ρ := by
    rw [← j_ρ, ← jQuotient_mk z, ← jQuotient_mk ρ, jQuotient_injective.ne_iff]
  have h1728 : j z ≠ 1728 ↔ Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) z ≠
      Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) UpperHalfPlane.I := by
    rw [← j_I, ← jQuotient_mk z, ← jQuotient_mk UpperHalfPlane.I, jQuotient_injective.ne_iff]
  rw [h0, h1728, and_comm]

/-- The image of the elliptic orbits and the cusp under `jBiholomorph` is `{0, 1728, ∞}`. -/
private theorem image_jBiholomorph_compl_elliptic_cusps :
    ⇑jBiholomorph.toHomeomorph ''
      (ofQuotient '' psl2zToPSL2R.range.ellipticOrbits ∪ range ofCusp)ᶜ =
      ((↑) : ℂ → OnePoint ℂ) '' puncturedPlane01728 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | ofCusp C =>
      exact absurd (Or.inr ⟨C, rfl⟩) hx
    | ofQuotient q =>
      induction q using Quotient.inductionOn with
      | h z =>
        have hz : z ∈ freeLocus psl2zToPSL2R.range ℍ := by
          by_contra hnf
          exact hx (Or.inl ⟨Quotient.mk _ z,
            (Subgroup.quotientMk_mem_ellipticOrbits_iff _ z).mpr hnf, rfl⟩)
        exact ⟨j z, (j_mem_puncturedPlane01728_iff z).mpr hz, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz⟩ := j_surjective w
    have hzf : z ∈ freeLocus psl2zToPSL2R.range ℍ :=
      (j_mem_puncturedPlane01728_iff z).mp (hz ▸ hw)
    refine ⟨ofQuotient (Quotient.mk _ z), ?_, by simp [hz]⟩
    rintro (⟨q, hq, hqeq⟩ | ⟨C, hC⟩)
    · have hqz : q = Quotient.mk _ z := ofQuotient_injective hqeq
      rw [hqz, Subgroup.quotientMk_mem_ellipticOrbits_iff] at hq
      exact hq hzf
    · simp at hC

/-- The modular `j`-invariant restricted to the free locus of `ℍ` as a map onto
`ℂ \ {0, 1728}`. -/
def modularJCover (z : freeLocus psl2zToPSL2R.range ℍ) : puncturedPlane01728 :=
  ⟨j z.1, (j_mem_puncturedPlane01728_iff z.1).mpr z.2⟩

/-- Definitional unfolding of `Complex.modularJCover`. -/
theorem modularJCover_def (z : freeLocus psl2zToPSL2R.range ℍ) :
    modularJCover z = ⟨j z.1, (j_mem_puncturedPlane01728_iff z.1).mpr z.2⟩ := by
  rfl

@[simp, grind =]
theorem coe_modularJCover (z : freeLocus psl2zToPSL2R.range ℍ) :
    (modularJCover z : ℂ) = j z.1 := by
  rfl

private def puncturedPlaneHomeomorphOnePoint :
    puncturedPlane01728 ≃ₜ ↥(((↑) : ℂ → OnePoint ℂ) '' puncturedPlane01728) :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [Set.range_comp, Subtype.range_coe]))

private theorem coe_puncturedPlaneHomeomorphOnePoint (w : puncturedPlane01728) :
    (puncturedPlaneHomeomorphOnePoint w : OnePoint ℂ) = (w.1 : OnePoint ℂ) := by
  rfl

private def puncturedCompactifiedHomeomorph :
    ↥(ofQuotient '' psl2zToPSL2R.range.ellipticOrbits ∪ range ofCusp)ᶜ ≃ₜ puncturedPlane01728 :=
  (jBiholomorph.toHomeomorph.image _).trans
    ((Homeomorph.setCongr image_jBiholomorph_compl_elliptic_cusps).trans
      puncturedPlaneHomeomorphOnePoint.symm)

private theorem puncturedCompactifiedHomeomorph_freeLocusQuotientHomeomorph
    (z : freeLocus psl2zToPSL2R.range ℍ) :
    puncturedCompactifiedHomeomorph
      (freeLocusQuotientHomeomorph psl2zToPSL2R.range (Quotient.mk _ z)) = modularJCover z := by
  apply Subtype.ext
  apply OnePoint.coe_injective
  have hspec : ∀ y : ↥(ofQuotient '' psl2zToPSL2R.range.ellipticOrbits ∪ range ofCusp)ᶜ,
      ((puncturedCompactifiedHomeomorph y : ℂ) : OnePoint ℂ) = jBiholomorph.toHomeomorph y.1 := by
    intro y
    rw [← coe_puncturedPlaneHomeomorphOnePoint]
    dsimp only [puncturedCompactifiedHomeomorph, Homeomorph.trans_apply]
    rw [Homeomorph.apply_symm_apply]
    rfl
  simpa using hspec (freeLocusQuotientHomeomorph psl2zToPSL2R.range (Quotient.mk _ z))

/-- **The modular covering map**: `j : freeLocus → ℂ \ {0, 1728}` is a topological covering map. -/
theorem isCoveringMap_modularJCover : IsCoveringMap modularJCover := by
  have hcov : IsCoveringMap (Quotient.mk (orbitRel psl2zToPSL2R.range
      (freeLocus psl2zToPSL2R.range ℍ))) :=
    isCoveringMap_quotientMk_freeLocus psl2zToPSL2R.range ℍ
  let e := (freeLocusQuotientHomeomorph psl2zToPSL2R.range).trans puncturedCompactifiedHomeomorph
  have heq : modularJCover =
      e ∘ Quotient.mk (orbitRel psl2zToPSL2R.range (freeLocus psl2zToPSL2R.range ℍ)) := by
    funext z
    exact (puncturedCompactifiedHomeomorph_freeLocusQuotientHomeomorph z).symm
  rw [heq]
  exact hcov.homeomorph_comp e

/-- `modularJCover` is a local homeomorphism. -/
theorem isLocalHomeomorph_modularJCover : IsLocalHomeomorph modularJCover :=
  isCoveringMap_modularJCover.isLocalHomeomorph

/-- `modularJCover` is surjective onto `ℂ \ {0, 1728}`. -/
theorem modularJCover_surjective : Surjective modularJCover := by
  intro w
  obtain ⟨z, hz⟩ := j_surjective w.1
  exact ⟨⟨z, (j_mem_puncturedPlane01728_iff z).mp (hz ▸ w.2)⟩, Subtype.ext hz⟩

/-- Any continuous map `H : ℂ → ℍ` on an open set `U` whose composition `j ∘ H` is holomorphic on
`U` and takes values in `ℂ \ {0, 1728}` is itself holomorphic on `U`. -/
theorem differentiableOn_of_j_comp_differentiableOn {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℍ}
    (hH_cont : ContinuousOn H U) (hH_free : ∀ z ∈ U, H z ∈ freeLocus psl2zToPSL2R.range ℍ)
    (hcomp : DifferentiableOn ℂ (fun z ↦ j (H z)) U) :
    DifferentiableOn ℂ (fun z ↦ (H z : ℂ)) U := by
  intro z₀ hz₀
  have hH_contAt : ContinuousAt H z₀ := hH_cont.continuousAt (hU.mem_nhds hz₀)
  have hcomp_nhds : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (j ∘ H) z := by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    exact mdifferentiableAt_iff_differentiableAt.mpr
      (hcomp.differentiableAt (hU.mem_nhds hz))
  have hinj : ∃ V ∈ 𝓝 (H z₀), InjOn j V := by
    obtain ⟨e, he_mem, he_eq⟩ := isLocalHomeomorph_modularJCover ⟨H z₀, hH_free z₀ hz₀⟩
    have hV_open : IsOpen (Subtype.val '' e.source : Set ℍ) :=
      (isOpen_freeLocus psl2zToPSL2R.range ℍ).isOpenMap_subtype_val _ e.open_source
    have hV_mem : H z₀ ∈ Subtype.val '' e.source := ⟨⟨H z₀, hH_free z₀ hz₀⟩, he_mem, rfl⟩
    refine ⟨Subtype.val '' e.source, hV_open.mem_nhds hV_mem, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hjab
    have hcov_eq : modularJCover a = modularJCover b := Subtype.ext hjab
    have heab : e a = e b := by
      rw [← congrFun he_eq a, ← congrFun he_eq b, hcov_eq]
    exact congrArg Subtype.val (e.injOn ha hb heab)
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H z₀ :=
    TauCeti.mdifferentiableAt_of_comp_of_injOn hH_contAt
      (Eventually.of_forall j_mdifferentiable) hinj hcomp_nhds
  have hcoe : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ (H z : ℂ)) z₀ :=
    UpperHalfPlane.mdifferentiable_coe (H z₀) |>.comp z₀ hmd
  exact (mdifferentiableAt_iff_differentiableAt.mp hcoe).differentiableWithinAt

/-! ### 2. Holomorphic Lifting on Convex Domains and Deck Rigidity -/

/-- **Holomorphic lifting through the modular `j`-invariant**: every holomorphic map `g : ℂ → ℂ`
on a nonempty open convex set `U ⊆ ℂ` omitting `0` and `1728` lifts to a holomorphic map
`H : ℂ → ℍ` with `j (H z) = g z` for all `z ∈ U`. -/
theorem exists_differentiableOn_lift_j_of_convex {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hU_ne : U.Nonempty) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hg0 : ∀ z ∈ U, g z ≠ 0) (hg1728 : ∀ z ∈ U, g z ≠ 1728) :
    ∃ H : ℂ → ℍ, ContinuousOn H U ∧ DifferentiableOn ℂ (fun z ↦ (H z : ℂ)) U ∧
      (∀ z ∈ U, H z ∈ freeLocus psl2zToPSL2R.range ℍ) ∧ ∀ z ∈ U, j (H z) = g z := by
  obtain ⟨z₀, hz₀⟩ := hU_ne
  let gSub : C(U, puncturedPlane01728) :=
    ⟨fun z ↦ ⟨g z.1, by simp [hg0 z.1 z.2, hg1728 z.1 z.2]⟩,
      Continuous.subtype_mk
        (hg.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2)
        fun z ↦ by simp [hg0 z.1 z.2, hg1728 z.1 z.2]⟩
  obtain ⟨e₀, he₀⟩ := modularJCover_surjective (gSub ⟨z₀, hz₀⟩)
  obtain ⟨F, ⟨_, hFcomp⟩, -⟩ :=
    isCoveringMap_modularJCover.existsUnique_continuousMap_lifts_of_convex hU_conv gSub
      ⟨z₀, hz₀⟩ e₀ he₀
  classical
  let H : ℂ → ℍ := fun z ↦ if hz : z ∈ U then (F ⟨z, hz⟩).1 else UpperHalfPlane.I
  have hH_eq : ∀ z (hz : z ∈ U), H z = (F ⟨z, hz⟩).1 := fun z hz ↦ dite_eq_left hz
  have hH_cont : ContinuousOn H U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : U.domRestrict H = fun z : U ↦ (F z).1 := by
      funext z; exact hH_eq z.1 z.2
    rw [hres]
    exact continuous_subtype_val.comp F.continuous
  have hH_free : ∀ z ∈ U, H z ∈ freeLocus psl2zToPSL2R.range ℍ := fun z hz ↦ by
    rw [hH_eq z hz]; exact (F ⟨z, hz⟩).2
  have hH_j : ∀ z ∈ U, j (H z) = g z := fun z hz ↦ by
    rw [hH_eq z hz]
    have := congrArg (fun k : U → puncturedPlane01728 ↦ (k ⟨z, hz⟩ : ℂ)) hFcomp
    simpa [gSub] using this
  exact ⟨H, hH_cont,
    differentiableOn_of_j_comp_differentiableOn hU_open hH_cont hH_free
      (hg.congr fun z hz ↦ hH_j z hz),
    hH_free, hH_j⟩

/-- **Deck-transformation rigidity**: if two continuous maps `H₁, H₂ : ℂ → ℍ` on a nonempty
preconnected set `U ⊆ ℂ` land in the free locus and satisfy `j (H₁ z) = j (H₂ z)` for all `z ∈ U`,
then there is a constant matrix `γ : SL(2, ℤ)` such that `H₂ z = γ • H₁ z` for all `z ∈ U`. -/
theorem exists_sl2z_smul_eq_of_j_comp_eq {U : Set ℂ} (hU_pre : IsPreconnected U)
    (hU_ne : U.Nonempty) {H₁ H₂ : ℂ → ℍ}
    (hH₁_cont : ContinuousOn H₁ U) (hH₂_cont : ContinuousOn H₂ U)
    (hH₁_free : ∀ z ∈ U, H₁ z ∈ freeLocus psl2zToPSL2R.range ℍ)
    (hH₂_free : ∀ z ∈ U, H₂ z ∈ freeLocus psl2zToPSL2R.range ℍ)
    (hj : ∀ z ∈ U, j (H₁ z) = j (H₂ z)) :
    ∃ γ : SL(2, ℤ), ∀ z ∈ U, H₂ z = γ • H₁ z := by
  obtain ⟨z₀, hz₀⟩ := hU_ne
  obtain ⟨γ, hγ₀⟩ := j_eq_j_iff.mp (hj z₀ hz₀)
  refine ⟨γ, ?_⟩
  let f₁ : U → freeLocus psl2zToPSL2R.range ℍ := fun z ↦
    ⟨γ • H₁ z.1, by
      rw [← j_mem_puncturedPlane01728_iff, j_smul_SL2Z, j_mem_puncturedPlane01728_iff]
      exact hH₁_free z.1 z.2⟩
  let f₂ : U → freeLocus psl2zToPSL2R.range ℍ := fun z ↦ ⟨H₂ z.1, hH₂_free z.1 z.2⟩
  have hsmul_cont : Continuous (fun τ : ℍ ↦ γ • τ) := by
    have : (fun τ : ℍ ↦ γ • τ) = fun τ : ℍ ↦ Matrix.SpecialLinearGroup.mapGL ℝ γ • τ := rfl
    rw [this]; exact continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ γ)
  have hf₁_cont : Continuous f₁ :=
    Continuous.subtype_mk (hsmul_cont.comp (continuousOn_iff_continuous_domRestrict.mp hH₁_cont)) _
  have hf₂_cont : Continuous f₂ :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hH₂_cont) _
  have hcomp : modularJCover ∘ f₁ = modularJCover ∘ f₂ := by
    funext z; apply Subtype.ext
    change j (γ • H₁ z.1) = j (H₂ z.1)
    rw [j_smul_SL2Z]; exact hj z.1 z.2
  have hpre : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU_pre
  have heq : f₁ = f₂ :=
    isCoveringMap_modularJCover.eq_of_comp_eq hf₁_cont hf₂_cont hcomp ⟨z₀, hz₀⟩ (Subtype.ext hγ₀)
  exact fun z hz ↦ (congrArg (fun k : U → freeLocus psl2zToPSL2R.range ℍ ↦ (k ⟨z, hz⟩).1) heq).symm

/-! ### 3. Schwarz–Pick Contraction on a Left Half-Plane and `SL(2, ℤ)` Classification -/

private theorem two_mul_hyperbolicDist_cayley (z w : ℍ) :
    2 * TauCeti.hyperbolicDist (((z : ℂ) - I) / ((z : ℂ) + I))
        (((w : ℂ) - I) / ((w : ℂ) + I)) = dist z w := by
  have hz : ‖((z : ℂ) - I) / ((z : ℂ) + I)‖ < 1 :=
    (TauCeti.norm_sub_I_div_add_I_lt_one_iff
      (TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le)).mpr z.im_pos
  have hw : ‖((w : ℂ) - I) / ((w : ℂ) + I)‖ < 1 :=
    (TauCeti.norm_sub_I_div_add_I_lt_one_iff
      (TauCeti.add_I_ne_zero_of_im_nonneg w.im_pos.le)).mpr w.im_pos
  have hzI : (z : ℂ) + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le
  have hwI : (w : ℂ) + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg w.im_pos.le
  have h1z : 1 - ‖((z : ℂ) - I) / ((z : ℂ) + I)‖ ^ 2 = 4 * z.im / ‖(z : ℂ) + I‖ ^ 2 := by
    rw [norm_div, div_pow, one_sub_div (by positivity)]
    have hsq : ‖(z : ℂ) + I‖ ^ 2 - ‖(z : ℂ) - I‖ ^ 2 = 4 * z.im := by
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im, coe_im]
      ring
    rw [hsq]
  have h1w : 1 - ‖((w : ℂ) - I) / ((w : ℂ) + I)‖ ^ 2 = 4 * w.im / ‖(w : ℂ) + I‖ ^ 2 := by
    rw [norm_div, div_pow, one_sub_div (by positivity)]
    have hsq : ‖(w : ℂ) + I‖ ^ 2 - ‖(w : ℂ) - I‖ ^ 2 = 4 * w.im := by
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im, coe_im]
      ring
    rw [hsq]
  have hdiff : ‖((z : ℂ) - I) / ((z : ℂ) + I) - ((w : ℂ) - I) / ((w : ℂ) + I)‖ ^ 2 =
      4 * ‖(z : ℂ) - w‖ ^ 2 / (‖(z : ℂ) + I‖ ^ 2 * ‖(w : ℂ) + I‖ ^ 2) := by
    rw [TauCeti.sub_I_div_add_I_sub_sub_I_div_add_I hzI hwI]
    simp only [norm_div, norm_mul, norm_ofNat, norm_I, mul_one, div_pow, mul_pow]; norm_num
  have hcosh : Real.cosh (2 * TauCeti.hyperbolicDist (((z : ℂ) - I) / ((z : ℂ) + I))
      (((w : ℂ) - I) / ((w : ℂ) + I))) = Real.cosh (dist z w) := by
    rw [TauCeti.cosh_two_mul_hyperbolicDist hz hw, UpperHalfPlane.cosh_dist, h1z, h1w, hdiff,
      Complex.dist_eq]
    have hzim : z.im ≠ 0 := z.im_pos.ne'
    have hwim : w.im ≠ 0 := w.im_pos.ne'
    have hzI' : ‖(z : ℂ) + I‖ ≠ 0 := norm_ne_zero_iff.mpr hzI
    have hwI' : ‖(w : ℂ) + I‖ ≠ 0 := norm_ne_zero_iff.mpr hwI
    field_simp; ring
  have hnonneg₁ : 0 ≤ 2 * TauCeti.hyperbolicDist (((z : ℂ) - I) / ((z : ℂ) + I))
      (((w : ℂ) - I) / ((w : ℂ) + I)) :=
    mul_nonneg zero_le_two (TauCeti.hyperbolicDist_nonneg _ _)
  have hnonneg₂ : 0 ≤ dist z w := dist_nonneg
  have hle₁ : 2 * TauCeti.hyperbolicDist (((z : ℂ) - I) / ((z : ℂ) + I))
      (((w : ℂ) - I) / ((w : ℂ) + I)) ≤ dist z w := by
    have := Real.cosh_le_cosh.mp hcosh.le
    rwa [abs_of_nonneg hnonneg₁, abs_of_nonneg hnonneg₂] at this
  have hle₂ : dist z w ≤ 2 * TauCeti.hyperbolicDist (((z : ℂ) - I) / ((z : ℂ) + I))
      (((w : ℂ) - I) / ((w : ℂ) + I)) := by
    have := Real.cosh_le_cosh.mp hcosh.ge
    rwa [abs_of_nonneg hnonneg₁, abs_of_nonneg hnonneg₂] at this
  exact le_antisymm hle₁ hle₂

/-- **Schwarz–Pick on the upper half-plane**: every holomorphic map `F : ℍ → ℍ` does not increase
the hyperbolic distance. -/
theorem dist_map_le_of_upperHalfPlane {F : ℂ → ℍ}
    (hF : DifferentiableOn ℂ (fun z ↦ (F z : ℂ)) UpperHalfPlane.upperHalfPlaneSet)
    (z w : ℍ) : dist (F z) (F w) ≤ dist z w := by
  let cay : ℂ → ℂ := fun u ↦ (u - I) / (u + I)
  let icay : ℂ → ℂ := fun ζ ↦ I * (1 + ζ) / (1 - ζ)
  let f : ℂ → ℂ := fun ζ ↦ cay (F (icay ζ) : ℂ)
  have hicay_maps : MapsTo icay (ball 0 1) UpperHalfPlane.upperHalfPlaneSet :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hicay_diff : DifferentiableOn ℂ icay (ball 0 1) := fun ζ hζ ↦ by
    have h1 : ζ ≠ 1 := by rintro rfl; simp at hζ
    exact (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub h1).differentiableAt.differentiableWithinAt
  have hcay_diff : DifferentiableOn ℂ cay UpperHalfPlane.upperHalfPlaneSet :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun u hu ↦
      show (0 : ℝ) ≤ u.im from le_of_lt hu
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) :=
    hcay_diff.comp (hF.comp hicay_diff hicay_maps) fun ζ _ ↦ (F (icay ζ)).im_pos
  have hf_maps : MapsTo f (ball 0 1) (ball 0 1) := fun ζ _ ↦
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (F (icay ζ)).im_pos
  have hsp := TauCeti.hyperbolicDist_map_le hf_diff hf_maps
    (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo z.im_pos)
    (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo w.im_pos)
  have hfz : f (cay (z : ℂ)) = cay (F z : ℂ) := by
    dsimp only [f, cay, icay]
    rw [TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le)]
  have hfw : f (cay (w : ℂ)) = cay (F w : ℂ) := by
    dsimp only [f, cay, icay]
    rw [TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg w.im_pos.le)]
  rw [hfz, hfw] at hsp
  rw [← two_mul_hyperbolicDist_cayley (F z) (F w), ← two_mul_hyperbolicDist_cayley z w]
  linarith

/-- **Hyperbolic contraction on a left half-plane**: if `H : ℂ → ℍ` is holomorphic on
`{w : ℂ | w.re < a}`, then for any `w` with `w.re < a`,
`Real.cosh (dist (H (w + 2πi)) (H w)) ≤ 1 + 2 * π ^ 2 / (a - w.re) ^ 2`. -/
theorem cosh_dist_add_two_pi_I_le {a : ℝ} {H : ℂ → ℍ}
    (hH : DifferentiableOn ℂ (fun w ↦ (H w : ℂ)) {w : ℂ | w.re < a})
    {w : ℂ} (hw : w.re < a) :
    Real.cosh (dist (H (w + 2 * π * I)) (H w)) ≤ 1 + 2 * π ^ 2 / (a - w.re) ^ 2 := by
  let φ : ℂ → ℂ := fun u ↦ (a : ℂ) + I * u
  let F : ℂ → ℍ := fun u ↦ H (φ u)
  have hφ_maps : MapsTo φ UpperHalfPlane.upperHalfPlaneSet {w : ℂ | w.re < a} := fun u hu ↦ by
    change ((a : ℂ) + I * u).re < a
    simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
    have hu' : 0 < u.im := hu; linarith
  have hF_diff : DifferentiableOn ℂ (fun u ↦ (F u : ℂ)) UpperHalfPlane.upperHalfPlaneSet :=
    hH.comp (differentiableOn_const _ |>.add (differentiableOn_const _ |>.mul differentiableOn_id))
      hφ_maps
  have him_pos : 0 < (-I * (w - (a : ℂ))).im := by
    simp only [mul_im, neg_re, I_re, neg_zero, sub_im, ofReal_im, sub_zero, zero_mul, neg_im,
      I_im, sub_re, ofReal_re, zero_add]; linarith
  let u₁ : ℍ := ⟨-I * (w - (a : ℂ)), him_pos⟩
  let u₂ : ℍ := ⟨-I * (w + 2 * π * I - (a : ℂ)), by
    have : (-I * (w + 2 * π * I - (a : ℂ))).im = a - w.re := by
      simp [mul_im, add_re, add_im, mul_re]
    linarith⟩
  have hφu₁ : φ (u₁ : ℂ) = w := by
    change (a : ℂ) + I * (-I * (w - (a : ℂ))) = w
    calc (a : ℂ) + I * (-I * (w - (a : ℂ)))
        = (a : ℂ) + (-(I * I)) * (w - (a : ℂ)) := by ring
      _ = w := by rw [I_mul_I]; ring
  have hφu₂ : φ (u₂ : ℂ) = w + 2 * π * I := by
    change (a : ℂ) + I * (-I * (w + 2 * π * I - (a : ℂ))) = w + 2 * π * I
    calc (a : ℂ) + I * (-I * (w + 2 * π * I - (a : ℂ)))
        = (a : ℂ) + (-(I * I)) * (w + 2 * π * I - (a : ℂ)) := by ring
      _ = w + 2 * π * I := by rw [I_mul_I]; ring
  have hle : dist (F u₂) (F u₁) ≤ dist u₂ u₁ := dist_map_le_of_upperHalfPlane hF_diff u₂ u₁
  simp only [F, hφu₁, hφu₂] at hle
  have hcosh_le : Real.cosh (dist (H (w + 2 * π * I)) (H w)) ≤ Real.cosh (dist u₂ u₁) :=
    Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])
  have hu₁_im : u₁.im = a - w.re := by change (-I * (w - (a : ℂ))).im = a - w.re; simp [mul_im]
  have hu₂_im : u₂.im = a - w.re := by
    change (-I * (w + 2 * π * I - (a : ℂ))).im = a - w.re; simp [mul_im, add_re, add_im, mul_re]
  have hdiff_u : (u₂ : ℂ) - (u₁ : ℂ) = (2 * π : ℝ) := by
    change -I * (w + 2 * π * I - (a : ℂ)) - (-I * (w - (a : ℂ))) = (2 * π : ℝ)
    calc -I * (w + 2 * π * I - (a : ℂ)) - (-I * (w - (a : ℂ)))
        = -(I * I) * (2 * π) := by ring
      _ = ((2 * π : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
  have hcosh_u : Real.cosh (dist u₂ u₁) = 1 + 2 * π ^ 2 / (a - w.re) ^ 2 := by
    rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, hdiff_u, hu₁_im, hu₂_im,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)]
    have haw : a - w.re ≠ 0 := by linarith
    field_simp
  linarith

/-- **Elimination of hyperbolic monodromy**: if `H : ℂ → ℍ` is holomorphic on `{w | w.re < a}` and
satisfies `H (w + 2πi) = A • H w` for a fixed matrix `A ∈ SL(2, ℤ)`, then `|tr A| ≤ 2`. -/
theorem abs_trace_le_two_of_period_smul {a : ℝ} {H : ℂ → ℍ} {A : SL(2, ℤ)}
    (hH : DifferentiableOn ℂ (fun w ↦ (H w : ℂ)) {w : ℂ | w.re < a})
    (hper : ∀ w : ℂ, w.re < a → H (w + 2 * π * I) = A • H w) :
    |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤ 2 := by
  let A_R : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A
  have htr_cast : ((A_R : Matrix (Fin 2) (Fin 2) ℝ).trace) =
      (((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ℝ) := by simp [A_R, Matrix.trace_fin_two]
  have hsmul_cast : ∀ z : ℍ, A_R • z = A • z := fun _ ↦ rfl
  by_contra hgt; push Not at hgt
  have htr_ge : (3 : ℤ) ≤ |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| := by omega
  have hsq : (9 : ℝ) ≤ (A_R : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 := by
    rw [htr_cast]
    have htr_ge_R : (3 : ℝ) ≤ |((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ)| := by
      exact_mod_cast htr_ge
    nlinarith [sq_abs ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ)]
  let w : ℂ := ((a - 2 * π : ℝ) : ℂ)
  have hw : w.re < a := by simp only [w, ofReal_re]; linarith [Real.pi_pos]
  have hdisp := Matrix.SpecialLinearGroup.trace_sq_sub_four_le A_R (H w)
  have hcosh := cosh_dist_add_two_pi_I_le hH hw
  rw [hper w hw, ← hsmul_cast (H w)] at hcosh
  have hval : 2 * π ^ 2 / (a - w.re) ^ 2 = 1 / 2 := by
    simp only [w, ofReal_re]; have hpi : π ≠ 0 := Real.pi_ne_zero; field_simp; ring
  rw [hval] at hcosh; linarith

/-- Any `A ∈ SL(2, ℤ)` with `|tr A| < 2` has `A ^ 6 • z = z` for all `z : ℍ`. -/
theorem pow_six_smul_eq_self_of_abs_trace_lt_two {A : SL(2, ℤ)}
    (htr : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| < 2) (z : ℍ) :
    A ^ 6 • z = z := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := A.prop
  have htr_bounds : -2 < (A : Matrix (Fin 2) (Fin 2) ℤ).trace ∧
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace < 2 := abs_lt.mp htr
  have htr_cases : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 ∨
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace = -1 := by omega
  have hch : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 =
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace • (A : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
    have h := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)
    simpa [hdet] using h
  have hpow6 : (A ^ 6 : SL(2, ℤ)) = 1 ∨ (A ^ 6 : SL(2, ℤ)) = -1 := by
    rcases htr_cases with h0 | h1 | hm1
    · right; ext i j
      have hA2 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = -1 := by simpa [h0] using hch
      have hA6 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 6 = -1 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hA2]; simp [pow_succ]
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M i j) hA6
    · left; ext i j
      have hA2 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = (A : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
        simpa [h1] using hch
      have hA3 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = -1 := by
        rw [pow_succ, hA2, sub_mul, one_mul, ← sq, hA2]; abel
      have hA6 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 6 = 1 := by
        rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hA3]; simp [sq]
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M i j) hA6
    · left; ext i j
      have hA2 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = -(A : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
        simpa [hm1] using hch
      have hA3 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = 1 := by
        rw [pow_succ, hA2, sub_mul, neg_mul, one_mul, ← sq, hA2]; abel
      have hA6 : (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 6 = 1 := by
        rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hA3, one_pow]
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M i j) hA6
  rcases hpow6 with h1 | hm1
  · rw [h1, one_smul]
  · rw [hm1]; exact UpperHalfPlane.ext (by simp)

/-- Any `A ∈ SL(2, ℤ)` with `|tr A| = 2` is conjugate in `SL(2, ℤ)` to a translation `T ^ k` up to
sign: there exist `σ : SL(2, ℤ)` and `k : ℤ` such that `σ • (A • z) = (σ • z) + k` for all
`z : ℍ`. -/
theorem exists_conj_T_zpow_smul_of_abs_trace_eq_two {A : SL(2, ℤ)}
    (htr : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| = 2) :
    ∃ (σ : SL(2, ℤ)) (k : ℤ), ∀ z : ℍ, ((σ • (A • z) : ℍ) : ℂ) = ((σ • z : ℍ) : ℂ) + k := by
  by_cases hscalar : A = 1 ∨ A = -1
  · refine ⟨1, 0, fun z ↦ ?_⟩; rcases hscalar with rfl | rfl <;> simp
  · push Not at hscalar
    have hdetZ : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      have h := A.det_coe; rwa [Matrix.det_fin_two] at h
    have hpar : (Matrix.SpecialLinearGroup.mapGL ℝ A).IsParabolic := by
      refine ⟨?_, ?_⟩
      · rintro ⟨c, hc⟩
        have hc00 : (A 0 0 : ℝ) = c := by
          simpa using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hc).symm
        have hc11 : (A 1 1 : ℝ) = c := by
          simpa using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hc).symm
        have hc01 : (A 0 1 : ℝ) = 0 := by
          simpa using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hc).symm
        have hc10 : (A 1 0 : ℝ) = 0 := by
          simpa using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hc).symm
        have h00 : A 0 0 = A 1 1 := by exact_mod_cast hc00.trans hc11.symm
        have h01 : A 0 1 = 0 := by exact_mod_cast hc01
        have h10 : A 1 0 = 0 := by exact_mod_cast hc10
        rw [h00, h01, h10, mul_zero, sub_zero] at hdetZ
        have hsq1 : A 1 1 = 1 ∨ A 1 1 = -1 := by
          have hfac : (A 1 1 - 1) * (A 1 1 + 1) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> omega
        rcases hsq1 with h1 | hm1
        · apply hscalar.1; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h1]
        · apply hscalar.2; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, hm1]
      · rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
        have htrZ : (A 0 0 + A 1 1) ^ 2 = 4 := by
          have := sq_abs (A 0 0 + A 1 1); rw [Matrix.trace_fin_two] at htr; nlinarith
        have htrR : ((A 0 0 : ℝ) + (A 1 1 : ℝ)) ^ 2 = 4 := by exact_mod_cast htrZ
        have hdetR : (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) * (A 1 0 : ℝ) = 1 := by
          exact_mod_cast hdetZ
        have hentries :
            ((Matrix.SpecialLinearGroup.mapGL ℝ A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = A 0 0) ∧
            ((Matrix.SpecialLinearGroup.mapGL ℝ A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = A 0 1) ∧
            ((Matrix.SpecialLinearGroup.mapGL ℝ A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = A 1 0) ∧
            ((Matrix.SpecialLinearGroup.mapGL ℝ A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = A 1 1) := by
          simp [Matrix.SpecialLinearGroup.mapGL]
        rw [hentries.1, hentries.2.1, hentries.2.2.1, hentries.2.2.2]; linarith
    let gA : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ A
    let c : OnePoint ℝ := gA.parabolicFixedPoint
    have hfix : gA • c = c := hpar.smul_eq_self_iff.mpr rfl
    have hcusp : _root_.IsCusp c 𝒮ℒ := ⟨gA, ⟨A, rfl⟩, hpar, hfix⟩
    obtain ⟨γ, hγ⟩ := _root_.isCusp_SL2Z_iff'.mp hcusp
    let σ : SL(2, ℤ) := γ⁻¹
    let B : SL(2, ℤ) := σ * A * σ⁻¹
    have hB_fix : Matrix.SpecialLinearGroup.mapGL ℝ B • (∞ : OnePoint ℝ) = ∞ := by
      have hmap : Matrix.SpecialLinearGroup.mapGL ℝ B =
          (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹ * gA *
            Matrix.SpecialLinearGroup.mapGL ℝ γ := by simp [B, σ, gA, map_mul, map_inv]
      rw [hmap, mul_smul, mul_smul, ← hγ, hfix, hγ, inv_smul_smul]
    have hBc : B 1 0 = 0 := by
      rw [OnePoint.smul_infty_eq_self_iff] at hB_fix
      exact_mod_cast
        (by simpa [Matrix.SpecialLinearGroup.mapGL] using hB_fix : ((B 1 0 : ℤ) : ℝ) = 0)
    obtain ⟨k, hk⟩ := _root_.ModularGroup.exists_eq_T_zpow_of_c_eq_zero hBc
    refine ⟨σ, k, fun z ↦ ?_⟩
    have h1 : σ • (A • z) = B • (σ • z) := by rw [← mul_smul, ← mul_smul]; simp [B, mul_assoc]
    rw [h1, hk (σ • z), _root_.ModularGroup.coe_T_zpow_smul_eq]

/-! ### 4. Elliptic and Parabolic Monodromy Cases on a Punctured Disc -/

private theorem exists_analyticAt_zero_norm_lt_one_of_puncturedBall {r : ℝ} (hr : 0 < r)
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball 0 r \ {0}))
    (hφ_lt : ∀ z ∈ ball 0 r \ {0}, ‖φ z‖ < 1) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 r) ∧ EqOn Φ φ (ball 0 r \ {0}) ∧ ‖Φ 0‖ < 1 := by
  let Φ : ℂ → ℂ := Function.update φ 0 (limUnder (𝓝[≠] 0) φ)
  have hbdd : BddAbove (norm ∘ φ '' (ball 0 r \ {0})) :=
    ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact le_of_lt (hφ_lt z hz)⟩
  have hΦ_diff : DifferentiableOn ℂ Φ (ball 0 r) :=
    differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hr) hφ_diff hbdd
  have hΦ_eq : EqOn Φ φ (ball 0 r \ {0}) := fun z hz ↦ Function.update_of_ne hz.2 _ _
  have hΦ_le : ∀ z ∈ ball 0 r, ‖Φ z‖ ≤ 1 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · have htend : Tendsto Φ (𝓝[≠] 0) (𝓝 (Φ 0)) :=
        (hΦ_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr)).tendsto.mono_left
          nhdsWithin_le_nhds
      have hle_ev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖Φ w‖ ≤ 1 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin]
          with w hw hw0
        rw [hΦ_eq ⟨hw, hw0⟩]; exact le_of_lt (hφ_lt w ⟨hw, hw0⟩)
      exact le_of_tendsto htend.norm hle_ev
    · rw [hΦ_eq ⟨hz, hz0⟩]; exact le_of_lt (hφ_lt z ⟨hz, hz0⟩)
  have hΦ0_lt : ‖Φ 0‖ < 1 := by
    by_contra hge; push Not at hge
    have hΦ0_eq : ‖Φ 0‖ = 1 := le_antisymm (hΦ_le 0 (Metric.mem_ball_self hr)) hge
    have hmax : IsMaxOn (norm ∘ Φ) (ball 0 r) 0 := fun z hz ↦ by
      change ‖Φ z‖ ≤ ‖Φ 0‖; rw [hΦ0_eq]; exact hΦ_le z hz
    have hconst : EqOn Φ (fun _ ↦ Φ 0) (ball 0 r) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 r).isPreconnected
        Metric.isOpen_ball hΦ_diff (Metric.mem_ball_self hr) hmax
    let z₁ : ℂ := ((r / 2 : ℝ) : ℂ)
    have hz₁_mem : z₁ ∈ ball 0 r \ {0} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
      · simp only [z₁, mem_singleton_iff, Complex.ofReal_eq_zero]; linarith
    have h1 := hconst hz₁_mem.1; rw [hΦ_eq hz₁_mem] at h1
    have hlt := hφ_lt z₁ hz₁_mem; rw [h1, hΦ0_eq] at hlt
    exact lt_irrefl 1 hlt
  exact ⟨Φ, hΦ_diff, hΦ_eq, hΦ0_lt⟩

private theorem exists_descend_exp_of_periodic {a : ℝ} {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ {w : ℂ | w.re < a})
    (hψ_per : ∀ w : ℂ, w.re < a → ψ (w + 2 * π * I) = ψ w) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 (Real.exp a) \ {0}) ∧
      ∀ w : ℂ, w.re < a → q (Complex.exp w) = ψ w := by
  let q : ℂ → ℂ := fun ζ ↦ ψ (Complex.log ζ)
  have hlog_re : ∀ ζ ∈ ball (0 : ℂ) (Real.exp a) \ {0}, (Complex.log ζ).re < a := fun ζ hζ ↦ by
    rw [Complex.log_re]
    exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hζ.2)).mpr (mem_ball_zero_iff.mp hζ.1)
  have hper_int : ∀ (k : ℤ) (w : ℂ), w.re < a → ψ (w + (k : ℂ) * (2 * π * I)) = ψ w := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w _; simp
    | succ n ih =>
      intro w hw
      have hre : (w + ((n : ℤ) : ℂ) * (2 * π * I)).re < a := by simpa [add_re, mul_re] using hw
      have hcast : w + (((n : ℤ) + 1 : ℤ) : ℂ) * (2 * π * I) =
          (w + ((n : ℤ) : ℂ) * (2 * π * I)) + 2 * π * I := by push_cast; ring
      rw [hcast, hψ_per _ hre, ih w hw]
    | pred n ih =>
      intro w hw
      have hre : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I)).re < a := by
        simpa [add_re, mul_re] using hw
      have hstep := hψ_per (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I)) hre
      have heq : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I)) + 2 * π * I =
          w + ((-(n : ℤ) : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
      rw [heq] at hstep; exact hstep.symm.trans (ih w hw)
  have hq_exp : ∀ w : ℂ, w.re < a → q (Complex.exp w) = ψ w := by
    intro w hw; dsimp only [q]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (Complex.exp_log (Complex.exp_ne_zero w))
    rw [hk]; exact hper_int k w hw
  have hq_diff : DifferentiableOn ℂ q (ball 0 (Real.exp a) \ {0}) := by
    intro ζ₀ hζ₀
    let w₀ : ℂ := Complex.log ζ₀
    have hw₀ : w₀.re < a := hlog_re ζ₀ hζ₀
    have hexp_w₀ : Complex.exp w₀ = ζ₀ := Complex.exp_log hζ₀.2
    have hderiv := Complex.hasStrictDerivAt_exp w₀
    have hne := Complex.exp_ne_zero w₀
    let L := hderiv.localInverse Complex.exp (Complex.exp w₀) w₀ hne
    have hL_diff : DifferentiableAt ℂ L ζ₀ := by
      rw [← hexp_w₀]; exact (hderiv.to_localInverse hne).hasStrictFDerivAt.differentiableAt
    have hL_right : Complex.exp ∘ L =ᶠ[𝓝 ζ₀] id := by
      rw [← hexp_w₀]; exact (hderiv.hasStrictFDerivAt_equiv hne).eventually_right_inverse
    have hL_val : L ζ₀ = w₀ := by
      rw [← hexp_w₀]
      exact (hderiv.hasStrictFDerivAt_equiv hne).eventually_left_inverse.self_of_nhds
    have hopen : IsOpen {w : ℂ | w.re < a} := isOpen_lt Complex.continuous_re continuous_const
    have hL_re : ∀ᶠ ζ in 𝓝 ζ₀, (L ζ).re < a :=
      hL_diff.continuousAt.eventually (hopen.mem_nhds (hL_val.symm ▸ hw₀))
    have hq_eq_ev : q =ᶠ[𝓝 ζ₀] ψ ∘ L := by
      filter_upwards [hL_right, hL_re] with ζ hζ_r hζ_re
      have hexpL : Complex.exp (L ζ) = ζ := hζ_r
      rw [← hexpL, hq_exp (L ζ) hζ_re, Function.comp_apply, hexpL]
    have hψ_at : DifferentiableAt ℂ ψ (L ζ₀) := by
      rw [hL_val]; exact hψ_diff.differentiableAt (hopen.mem_nhds hw₀)
    exact ((hψ_at.comp ζ₀ hL_diff).congr_of_eventuallyEq hq_eq_ev).differentiableWithinAt
  exact ⟨q, hq_diff, hq_exp⟩

/-- Elliptic monodromy case (`|tr A| < 2`) of the normalized Great Picard Theorem: passing to a
6-fold cover makes `H (6 * w)` `2πi`-periodic, so `g` is bounded near `0` and extends
meromorphically across `0`. -/
theorem meromorphicAt_zero_of_elliptic_lift {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 r \ {0})) {H : ℂ → ℍ} {A : SL(2, ℤ)}
    (hH_diff : DifferentiableOn ℂ (fun w ↦ (H w : ℂ)) {w : ℂ | w.re < Real.log r})
    (hH_j : ∀ w : ℂ, w.re < Real.log r → j (H w) = g (Complex.exp w))
    (hA : ∀ w : ℂ, w.re < Real.log r → H (w + 2 * π * I) = A • H w)
    (htr_lt : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| < 2) :
    _root_.MeromorphicAt g 0 := by
  let a : ℝ := Real.log r
  have hH_6per : ∀ w : ℂ, w.re < a / 6 → H (6 * (w + 2 * π * I)) = H (6 * w) := by
    intro w hw
    have hstep : ∀ n : ℕ, H (6 * w + (n : ℂ) * (2 * π * I)) = A ^ n • H (6 * w) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hre : (6 * w + (n : ℂ) * (2 * π * I)).re < a := by
          have h1 : (6 * w + (n : ℂ) * (2 * π * I)).re = 6 * w.re := by simp [add_re, mul_re]
          linarith
        have heq : 6 * w + ((n + 1 : ℕ) : ℂ) * (2 * π * I) =
            (6 * w + (n : ℂ) * (2 * π * I)) + 2 * π * I := by push_cast; ring
        rw [heq, hA _ hre, ih, ← mul_smul, pow_succ']
    have heq6 : 6 * (w + 2 * π * I) = 6 * w + ((6 : ℕ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [heq6, hstep 6]
    exact pow_six_smul_eq_self_of_abs_trace_lt_two htr_lt (H (6 * w))
  let ψ : ℂ → ℂ := fun w ↦ (((H (6 * w) : ℂ) - I) / ((H (6 * w) : ℂ) + I))
  have h6_maps : MapsTo (fun w : ℂ ↦ 6 * w) {w : ℂ | w.re < a / 6} {w : ℂ | w.re < a} := by
    intro w hw; change (6 * w).re < a
    have hw' : w.re < a / 6 := hw
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith
  have hψ_diff : DifferentiableOn ℂ ψ {w : ℂ | w.re < a / 6} := by
    have hH6 := hH_diff.comp (differentiableOn_const 6 |>.mul differentiableOn_id) h6_maps
    exact (hH6.sub (differentiableOn_const I)).div (hH6.add (differentiableOn_const I))
      fun w _ ↦ TauCeti.add_I_ne_zero_of_im_nonneg (H (6 * w)).im_pos.le
  obtain ⟨q, hq_diff, hq_exp⟩ :=
    exists_descend_exp_of_periodic hψ_diff (fun w hw ↦ by dsimp only [ψ]; rw [hH_6per w hw])
  let r₆ : ℝ := Real.exp (a / 6)
  have hr₆_pos : 0 < r₆ := Real.exp_pos _
  have hq_lt : ∀ ζ ∈ ball 0 r₆ \ {0}, ‖q ζ‖ < 1 := fun ζ hζ ↦ by
    have hlog_re : (Complex.log ζ).re < a / 6 := by
      rw [Complex.log_re]
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hζ.2)).mpr (mem_ball_zero_iff.mp hζ.1)
    rw [← Complex.exp_log hζ.2, hq_exp (Complex.log ζ) hlog_re]
    exact (TauCeti.norm_sub_I_div_add_I_lt_one_iff
      (TauCeti.add_I_ne_zero_of_im_nonneg (H (6 * Complex.log ζ)).im_pos.le)).mpr
      (H (6 * Complex.log ζ)).im_pos
  obtain ⟨Q, hQ_diff, hQ_eq, hQ0_lt⟩ :=
    exists_analyticAt_zero_norm_lt_one_of_puncturedBall hr₆_pos hq_diff hq_lt
  let icay : ℂ → ℂ := fun u ↦ I * (1 + u) / (1 - u)
  have hicay_cont : ContinuousAt icay (Q 0) := by
    have hne : 1 - Q 0 ≠ 0 := fun h ↦ by
      have h1 : Q 0 = 1 := (sub_eq_zero.mp h).symm
      rw [h1, norm_one] at hQ0_lt; exact lt_irrefl 1 hQ0_lt
    exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) hne
  have him0 : 0 < (icay (Q 0)).im :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (mem_ball_zero_iff.mpr hQ0_lt)
  have hj_ofC_cont : ContinuousAt (j ∘ UpperHalfPlane.ofComplex) (icay (Q 0)) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (j_mdifferentiable ⟨icay (Q 0), him0⟩)).continuousAt
  have hcomp_cont : ContinuousAt (fun ζ ↦ j (UpperHalfPlane.ofComplex (icay (Q ζ)))) 0 :=
    (hj_ofC_cont.comp hicay_cont).comp
      (hQ_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr₆_pos))
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ > 0, δ ≤ r₆ ∧
      ∀ ζ ∈ ball (0 : ℂ) δ, ‖j (UpperHalfPlane.ofComplex (icay (Q ζ)))‖ ≤
        ‖j (UpperHalfPlane.ofComplex (icay (Q 0)))‖ + 1 := by
    have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖j (UpperHalfPlane.ofComplex (icay (Q ζ)))‖ ≤
        ‖j (UpperHalfPlane.ofComplex (icay (Q 0)))‖ + 1 := by
      filter_upwards [hcomp_cont.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with ζ hζ
      have hdist : ‖j (UpperHalfPlane.ofComplex (icay (Q ζ))) -
          j (UpperHalfPlane.ofComplex (icay (Q 0)))‖ < 1 := by simpa [dist_eq_norm] using hζ
      linarith [norm_sub_norm_le (j (UpperHalfPlane.ofComplex (icay (Q ζ))))
        (j (UpperHalfPlane.ofComplex (icay (Q 0))))]
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff_ball.mp hev
    exact ⟨min δ₁ r₆, lt_min hδ₁_pos hr₆_pos, min_le_right _ _,
      fun ζ hζ ↦ hδ₁ ζ (Metric.ball_subset_ball (min_le_left _ _) hζ)⟩
  let ρ₀ : ℝ := min r (δ ^ 6)
  have hρ₀_pos : 0 < ρ₀ := lt_min hr (pow_pos hδ_pos 6)
  have hg_bdd : BddAbove (norm ∘ g '' (ball 0 ρ₀ \ {0})) := by
    refine ⟨‖j (UpperHalfPlane.ofComplex (icay (Q 0)))‖ + 1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    let w : ℂ := Complex.log z / 6
    have hlog : (Complex.log z).re < a := by
      have hz_lt : ‖z‖ < r := (mem_ball_zero_iff.mp hz.1).trans_le (min_le_left _ _)
      rw [Complex.log_re]
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz.2)).mpr (by rwa [Real.exp_log hr])
    have hw_re : w.re < a / 6 := by
      have hwre : w.re = (Complex.log z).re / 6 := by simp [w, div_ofNat_re]
      linarith
    let ζ : ℂ := Complex.exp w
    have hζ_norm : ‖ζ‖ = ‖z‖ ^ ((1 : ℝ) / 6) := by
      rw [Complex.norm_exp]
      have hwre : w.re = Real.log ‖z‖ / 6 := by rw [← Complex.log_re]; simp [w, div_ofNat_re]
      rw [hwre, Real.rpow_def_of_pos (norm_pos_iff.mpr hz.2)]; congr 1; ring
    have hζ_ball_δ : ζ ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, hζ_norm]
      have hz_lt : ‖z‖ < δ ^ 6 := (mem_ball_zero_iff.mp hz.1).trans_le (min_le_right _ _)
      have h1 : (‖z‖ ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) < δ ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]; norm_num; exact hz_lt
      by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ hδ_pos.le hge 6]
    have hQζ : Q ζ = ψ w := by
      rw [hQ_eq ⟨Metric.ball_subset_ball hδ_le.1 hζ_ball_δ, Complex.exp_ne_zero w⟩, hq_exp w hw_re]
    have hicayQ : icay (Q ζ) = (H (6 * w) : ℂ) := by
      rw [hQζ]
      exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg (H (6 * w)).im_pos.le)
    have hgz : g z = j (UpperHalfPlane.ofComplex (icay (Q ζ))) := by
      have h6w : 6 * w = Complex.log z := by simp only [w]; ring
      rw [hicayQ, UpperHalfPlane.ofComplex_apply, h6w,
        hH_j (Complex.log z) hlog, Complex.exp_log hz.2]
    change ‖g z‖ ≤ _
    rw [hgz]; exact hδ_le.2 ζ hζ_ball_δ
  have hg_an : AnalyticAt ℂ (Function.update g 0 (limUnder (𝓝[≠] 0) g)) 0 :=
    (differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hρ₀_pos)
      (hg.mono (sdiff_subset_sdiff_left (Metric.ball_subset_ball (min_le_left _ _))))
      hg_bdd).analyticAt (Metric.ball_mem_nhds 0 hρ₀_pos)
  refine hg_an.meromorphicAt.congr ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact Function.update_of_ne hz _ _

/-- Parabolic / central monodromy case (`|tr A| = 2`) of the normalized Great Picard Theorem:
conjugating `A` to a translation `T ^ k` makes `qParam 1 (H₁ w)` `2πi`-periodic and yields a
holomorphic map `Q : ball 0 r → ball 0 1` factoring `g = cuspFunction 1 j ∘ Q`. -/
theorem meromorphicAt_zero_of_parabolic_lift {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    {H : ℂ → ℍ} {A : SL(2, ℤ)}
    (hH_diff : DifferentiableOn ℂ (fun w ↦ (H w : ℂ)) {w : ℂ | w.re < Real.log r})
    (hH_j : ∀ w : ℂ, w.re < Real.log r → j (H w) = g (Complex.exp w))
    (hA : ∀ w : ℂ, w.re < Real.log r → H (w + 2 * π * I) = A • H w)
    (htr_eq : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| = 2) :
    _root_.MeromorphicAt g 0 := by
  let a : ℝ := Real.log r
  let L : Set ℂ := {w : ℂ | w.re < a}
  obtain ⟨σ, k, hσk⟩ := exists_conj_T_zpow_smul_of_abs_trace_eq_two htr_eq
  let H₁ : ℂ → ℍ := fun w ↦ σ • H w
  have hH₁_j : ∀ w ∈ L, j (H₁ w) = g (Complex.exp w) := fun w hw ↦ by
    simp only [H₁, j_smul_SL2Z, hH_j w hw]
  have hH₁_per : ∀ w ∈ L, ((H₁ (w + 2 * π * I) : ℍ) : ℂ) = ((H₁ w : ℍ) : ℂ) + k := fun w hw ↦ by
    simp only [H₁, hA w hw, hσk (H w)]
  have hH₁_diff : DifferentiableOn ℂ (fun w ↦ (H₁ w : ℂ)) L := by
    have hsmul_diff : DifferentiableOn ℂ (fun u : ℂ ↦ ((σ • UpperHalfPlane.ofComplex u : ℍ) : ℂ))
        UpperHalfPlane.upperHalfPlaneSet := by
      intro u hu
      have hden : ((σ 1 0 : ℤ) : ℂ) * u + ((σ 1 1 : ℤ) : ℂ) ≠ 0 := by
        have h := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ σ) ⟨u, hu⟩
        simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL] using h
      have hev : (fun v : ℂ ↦ ((σ • UpperHalfPlane.ofComplex v : ℍ) : ℂ)) =ᶠ[𝓝 u]
          fun v ↦ (((σ 0 0 : ℤ) : ℂ) * v + ((σ 0 1 : ℤ) : ℂ)) /
            (((σ 1 0 : ℤ) : ℂ) * v + ((σ 1 1 : ℤ) : ℂ)) := by
        filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hu] with v hv
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hv]
        simp [UpperHalfPlane.specialLinearGroup_apply]
      have hrat : DifferentiableAt ℂ
          (fun v : ℂ ↦ (((σ 0 0 : ℤ) : ℂ) * v + ((σ 0 1 : ℤ) : ℂ)) /
            (((σ 1 0 : ℤ) : ℂ) * v + ((σ 1 1 : ℤ) : ℂ))) u :=
        (((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _)).div
          (((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _)) hden
      exact (hrat.congr_of_eventuallyEq hev).differentiableWithinAt
    exact (hsmul_diff.comp hH_diff (fun w _ ↦ (H w).im_pos)).congr
      fun w _ ↦ by simp [H₁, UpperHalfPlane.ofComplex_apply]
  let ψ : ℂ → ℂ := fun w ↦ Function.Periodic.qParam 1 (H₁ w : ℂ)
  have hψ_diff : DifferentiableOn ℂ ψ L := by
    have hq_diff : Differentiable ℂ (fun u : ℂ ↦ Function.Periodic.qParam 1 u) := fun u ↦ by
      simp only [Function.Periodic.qParam]; fun_prop
    exact hq_diff.differentiableOn.comp hH₁_diff (mapsTo_univ _ _)
  have hψ_per : ∀ w : ℂ, w.re < a → ψ (w + 2 * π * I) = ψ w := fun w hw ↦ by
    dsimp only [ψ]; rw [hH₁_per w hw]
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, mul_add, Complex.exp_add]
    rw [mul_comm (2 * π * I) (k : ℂ), Complex.exp_int_mul_two_pi_mul_I k, mul_one]
  obtain ⟨q, hq_diff, hq_exp⟩ := exists_descend_exp_of_periodic hψ_diff hψ_per
  have hexp_a : Real.exp a = r := Real.exp_log hr
  rw [hexp_a] at hq_diff
  have hq_lt : ∀ z ∈ ball 0 r \ {0}, ‖q z‖ < 1 := fun z hz ↦ by
    have hlog_re : (Complex.log z).re < a := by
      rw [Complex.log_re]
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz.2)).mpr
        (by rw [hexp_a]; exact mem_ball_zero_iff.mp hz.1)
    rw [← Complex.exp_log hz.2, hq_exp (Complex.log z) hlog_re]
    simpa [ψ] using (H₁ (Complex.log z)).norm_qParam_lt_one 1
  obtain ⟨Q, hQ_diff, hQ_eq, hQ0_lt⟩ :=
    exists_analyticAt_zero_norm_lt_one_of_puncturedBall hr hq_diff hq_lt
  have hQ_an : AnalyticAt ℂ Q 0 := hQ_diff.analyticAt (Metric.ball_mem_nhds 0 hr)
  have hper_j : Function.Periodic (j ∘ UpperHalfPlane.ofComplex) (1 : ℝ) := by
    intro u
    by_cases hu : 0 < u.im
    · have hu1 : 0 < (u + (1 : ℝ)).im := by simp [hu]
      have hT : ModularGroup.T • (⟨u, hu⟩ : ℍ) = ⟨u + (1 : ℝ), hu1⟩ :=
        UpperHalfPlane.ext (by simpa using ModularGroup.coe_T_zpow_smul_eq (⟨u, hu⟩ : ℍ) (n := 1))
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hu,
        UpperHalfPlane.ofComplex_apply_of_im_pos hu1]
      rw [← hT, j_smul_SL2Z]
    · have hu1 : ¬ 0 < (u + (1 : ℝ)).im := by simpa using hu
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hu),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hu1)]
  have hg_eq_cusp : ∀ z ∈ ball 0 r \ {0}, g z = cuspFunction 1 j (Q z) := fun z hz ↦ by
    have hlog_re : (Complex.log z).re < a := by
      rw [Complex.log_re]
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz.2)).mpr
        (by rw [hexp_a]; exact mem_ball_zero_iff.mp hz.1)
    have hQz : Q z = Function.Periodic.qParam 1 (H₁ (Complex.log z) : ℂ) := by
      have h1 : Q z = q z := hQ_eq hz
      have h2 : q (Complex.exp (Complex.log z)) = ψ (Complex.log z) :=
        hq_exp (Complex.log z) hlog_re
      rw [Complex.exp_log hz.2] at h2; exact h1.trans h2
    rw [hQz, UpperHalfPlane.eq_cuspFunction (H₁ (Complex.log z)) one_ne_zero hper_j,
      hH₁_j (Complex.log z) hlog_re, Complex.exp_log hz.2]
  have hcusp_mero : _root_.MeromorphicAt (cuspFunction 1 j) (Q 0) := by
    rcases eq_or_ne (Q 0) 0 with hQ0_eq | hQ0_ne
    · rw [hQ0_eq]; exact TauCeti.ModularForm.meromorphicAt_cuspFunction_j
    · have hcusp_diff : DifferentiableOn ℂ (cuspFunction 1 j) (ball 0 1 \ {0}) := fun u hu ↦ by
        have hu_im := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
          (mem_ball_zero_iff.mp hu.1) hu.2
        have hdiff_at := UpperHalfPlane.mdifferentiableAt_iff.mp (j_mdifferentiable ⟨_, hu_im⟩)
        have h := Function.Periodic.differentiableAt_cuspFunction one_ne_zero hper_j hdiff_at
        rw [Function.Periodic.qParam_right_inv one_ne_zero hu.2] at h
        exact h.differentiableWithinAt
      exact (hcusp_diff.analyticAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds
        ⟨mem_ball_zero_iff.mpr hQ0_lt, hQ0_ne⟩)).meromorphicAt
  refine (hcusp_mero.comp_analyticAt hQ_an).congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin]
    with z hz hz0
  exact (hg_eq_cusp z ⟨hz, hz0⟩).symm

end Complex
