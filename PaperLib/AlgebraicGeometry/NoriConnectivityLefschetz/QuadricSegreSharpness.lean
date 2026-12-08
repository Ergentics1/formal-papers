module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicTopology.Cellular.Comparison
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
import TauCeti.Topology.CWComplex.Classical.ComplexProjective

/-!
# Smooth Quadric Surface Segre Embedding and Middle-Dimension Lefschetz Sharpness

Constructs the genuine Segre closed topological embedding
`AlgebraicGeometry.quadricSegreEmbedding : ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³` onto the smooth quadric surface
`{[z₀ : z₁ : z₂ : z₃] ∈ ℂℙ³ | z₀ z₃ = z₁ z₂}`, proves its sub-middle integral singular homology
and compactly supported singular cohomology bijectivities (`k < 2`), and computes its degree-`2`
integral singular homology pushforward `H_2(ℂℙ¹ × ℂℙ¹; ℤ) ⟶ H_2(ℂℙ³; ℤ)` as `(a, b) ↦ a + b` via
Künneth rank computation, ruling homotopy on the unit sphere, and the cellular 3-skeleton
isomorphism on `H_2(ℂℙ³; ℤ)`.

## Main declarations

* `AlgebraicGeometry.quadricSegreEmbedding`: the Segre embedding `ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³`.
* `AlgebraicGeometry.isClosedEmbedding_quadricSegreEmbedding`,
  `AlgebraicGeometry.isProperMap_quadricSegreEmbedding`,
  `AlgebraicGeometry.range_quadricSegreEmbedding`: closed embedding, properness, and exact
  quadric equation `z₀ z₃ = z₁ z₂`.
* `AlgebraicGeometry.quadricSegre_singularHomology_bijective`,
  `AlgebraicGeometry.quadricSegre_compactSupportCohomology_bijective`,
  `AlgebraicGeometry.quadricSegre_middle_dimension_sharpness_core`: sub-middle Lefschetz
  bijectivities and degree-`2` non-injectivity witness.
-/

public section

namespace AlgebraicGeometry

open CategoryTheory AlgebraicTopology MonoidalCategory TauCeti

local notation3 "ℤₘ" => ModuleCat.of ℤ ℤ

private abbrev CP (n : ℕ) := TauCeti.ComplexProjectiveSpace n

private lemma cp1_sphere_norm_sq (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖u.1 0‖ ^ 2 + ‖u.1 1‖ ^ 2 = 1 := by
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hsq : ‖u.1‖ ^ 2 = 1 := by rw [hu]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simpa using hsq

private lemma cp3_sphere_norm_sq (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1) :
    ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 + ‖z.1 2‖ ^ 2 + ‖z.1 3‖ ^ 2 = 1 := by
  have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hsq : ‖z.1‖ ^ 2 = 1 := by rw [hz]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hsq
  simpa [add_assoc] using hsq

private noncomputable def quadricSegreVec
    (u v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦
    match j with
    | 0 => u.1 0 * v.1 0
    | 1 => u.1 0 * v.1 1
    | 2 => u.1 1 * v.1 0
    | 3 => u.1 1 * v.1 1

private lemma norm_quadricSegreVec (u v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖quadricSegreVec u v‖ = 1 := by
  have hsq : ‖quadricSegreVec u v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [quadricSegreVec, norm_mul, mul_pow]
    have hu := cp1_sphere_norm_sq u
    have hv := cp1_sphere_norm_sq v
    nlinarith
  nlinarith [norm_nonneg (quadricSegreVec u v)]

private noncomputable def quadricSegreSphere
    (u v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 :=
  ⟨quadricSegreVec u v, mem_sphere_zero_iff_norm.mpr (norm_quadricSegreVec u v)⟩

private lemma continuous_quadricSegreSphere :
    Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ quadricSegreSphere p.1 p.2) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)) _
  have hc0 : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ p.1.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst)
  have hc1 : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ p.1.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_fst)
  have hd0 : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ p.2.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
  have hd1 : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ p.2.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)
  fin_cases j <;> dsimp [quadricSegreVec] <;> fun_prop

private lemma quadricSegreSphere_smul_left (c : Metric.sphere (0 : ℂ) 1)
    (u v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    quadricSegreSphere (c • u) v = c • quadricSegreSphere u v := by
  ext j
  fin_cases j <;> simp [quadricSegreSphere, quadricSegreVec, Sphere.coe_sphere_smul] <;> ring

private lemma quadricSegreSphere_smul_right (d : Metric.sphere (0 : ℂ) 1)
    (u v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    quadricSegreSphere u (d • v) = d • quadricSegreSphere u v := by
  ext j
  fin_cases j <;> simp [quadricSegreSphere, quadricSegreVec, Sphere.coe_sphere_smul] <;> ring

private noncomputable def quadricSegreFun : CP 1 × CP 1 → CP 3 := fun p ↦
  ComplexProjectiveSpace.lift 1
    (fun u ↦ ComplexProjectiveSpace.lift 1
      (fun v ↦ ComplexProjectiveSpace.mk 3 (quadricSegreSphere u v))
      (fun d v ↦ by rw [quadricSegreSphere_smul_right, ComplexProjectiveSpace.mk_smul]) p.2)
    (fun c u ↦ by
      obtain ⟨v, hv⟩ := ComplexProjectiveSpace.mk_surjective 1 p.2
      rw [← hv, ComplexProjectiveSpace.lift_mk, ComplexProjectiveSpace.lift_mk,
        quadricSegreSphere_smul_left, ComplexProjectiveSpace.mk_smul])
    p.1

private lemma quadricSegreFun_mk (u v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    quadricSegreFun (ComplexProjectiveSpace.mk 1 u, ComplexProjectiveSpace.mk 1 v) =
      ComplexProjectiveSpace.mk 3 (quadricSegreSphere u v) := by
  simp only [quadricSegreFun, ComplexProjectiveSpace.lift_mk]

private lemma continuous_quadricSegreFun : Continuous quadricSegreFun := by
  let q : (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) → CP 1 × CP 1 :=
    Prod.map (ComplexProjectiveSpace.mk 1) (ComplexProjectiveSpace.mk 1)
  have hq : Topology.IsQuotientMap q := by
    have hcont : Continuous q :=
      (ComplexProjectiveSpace.continuous_mk 1).prodMap (ComplexProjectiveSpace.continuous_mk 1)
    have hsurj : Function.Surjective q :=
      (ComplexProjectiveSpace.mk_surjective 1).prodMap (ComplexProjectiveSpace.mk_surjective 1)
    exact hcont.isClosedMap.isQuotientMap hcont hsurj
  rw [hq.continuous_iff]
  have hcomp : quadricSegreFun ∘ q = fun p ↦ ComplexProjectiveSpace.mk 3
      (quadricSegreSphere p.1 p.2) := by
    ext ⟨u, v⟩
    exact quadricSegreFun_mk u v
  rw [hcomp]
  exact (ComplexProjectiveSpace.continuous_mk 3).comp continuous_quadricSegreSphere

/-- The Segre closed embedding `ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³`, sending `([u₀ : u₁], [v₀ : v₁])` to
`[u₀ v₀ : u₀ v₁ : u₁ v₀ : u₁ v₁]`, whose image is the smooth quadric surface
`Q = {[z₀ : z₁ : z₂ : z₃] ∈ ℂℙ³ | z₀ z₃ = z₁ z₂}`. -/
noncomputable def quadricSegreEmbedding :
    TopCat.of (ComplexProjectiveSpace 1 × ComplexProjectiveSpace 1) ⟶
      TopCat.of (ComplexProjectiveSpace 3) :=
  TopCat.ofHom ⟨quadricSegreFun, continuous_quadricSegreFun⟩

private lemma quadricSegreFun_injective : Function.Injective quadricSegreFun := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
  obtain ⟨u₁, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 p₁
  obtain ⟨v₁, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 q₁
  obtain ⟨u₂, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 p₂
  obtain ⟨v₂, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 q₂
  rw [quadricSegreFun_mk, quadricSegreFun_mk, ComplexProjectiveSpace.mk_eq_mk_iff 3] at heq
  obtain ⟨c, hc⟩ := heq
  have h00 : c.1 * (u₂.1 0 * v₂.1 0) = u₁.1 0 * v₁.1 0 := by
    simpa [quadricSegreSphere, quadricSegreVec, Sphere.coe_sphere_smul] using
      congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ↦ x.1 0) hc
  have h01 : c.1 * (u₂.1 0 * v₂.1 1) = u₁.1 0 * v₁.1 1 := by
    simpa [quadricSegreSphere, quadricSegreVec, Sphere.coe_sphere_smul] using
      congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ↦ x.1 1) hc
  have h10 : c.1 * (u₂.1 1 * v₂.1 0) = u₁.1 1 * v₁.1 0 := by
    simpa [quadricSegreSphere, quadricSegreVec, Sphere.coe_sphere_smul] using
      congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ↦ x.1 2) hc
  have h11 : c.1 * (u₂.1 1 * v₂.1 1) = u₁.1 1 * v₁.1 1 := by
    simpa [quadricSegreSphere, quadricSegreVec, Sphere.coe_sphere_smul] using
      congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ↦ x.1 3) hc
  have hu₁ : u₁.1 0 ≠ 0 ∨ u₁.1 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hsq := cp1_sphere_norm_sq u₁
    simp [h.1, h.2] at hsq
  have hv₁ : v₁.1 0 ≠ 0 ∨ v₁.1 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hsq := cp1_sphere_norm_sq v₁
    simp [h.1, h.2] at hsq
  have hmk_u : ComplexProjectiveSpace.mk 1 u₁ = ComplexProjectiveSpace.mk 1 u₂ := by
    rw [ComplexProjectiveSpace.mk_eq_mk_iff 1]
    have hex : ∃ α : ℂ, α • u₂.1 = u₁.1 := by
      rcases hv₁ with hv0 | hv1
      · refine ⟨c.1 * v₂.1 0 / v₁.1 0, ?_⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
          field_simp [hv0]; linear_combination h00
        · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
          field_simp [hv0]; linear_combination h10
      · refine ⟨c.1 * v₂.1 1 / v₁.1 1, ?_⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
          field_simp [hv1]; linear_combination h01
        · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
          field_simp [hv1]; linear_combination h11
    obtain ⟨α, hα⟩ := hex
    have hnorm : ‖α‖ = 1 := by
      have h1 : ‖α • u₂.1‖ = ‖u₁.1‖ := congrArg norm hα
      rw [norm_smul, mem_sphere_zero_iff_norm.mp u₂.2, mem_sphere_zero_iff_norm.mp u₁.2,
        mul_one] at h1
      exact h1
    exact ⟨⟨α, mem_sphere_zero_iff_norm.mpr hnorm⟩, Subtype.ext hα⟩
  have hmk_v : ComplexProjectiveSpace.mk 1 v₁ = ComplexProjectiveSpace.mk 1 v₂ := by
    rw [ComplexProjectiveSpace.mk_eq_mk_iff 1]
    have hex : ∃ β : ℂ, β • v₂.1 = v₁.1 := by
      rcases hu₁ with hu0 | hu1
      · refine ⟨c.1 * u₂.1 0 / u₁.1 0, ?_⟩
        ext j; fin_cases j
        · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
          field_simp [hu0]; linear_combination h00
        · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
          field_simp [hu0]; linear_combination h01
      · refine ⟨c.1 * u₂.1 1 / u₁.1 1, ?_⟩
        ext j; fin_cases j
        · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
          field_simp [hu1]; linear_combination h10
        · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
          field_simp [hu1]; linear_combination h11
    obtain ⟨β, hβ⟩ := hex
    have hnorm : ‖β‖ = 1 := by
      have h1 : ‖β • v₂.1‖ = ‖v₁.1‖ := congrArg norm hβ
      rw [norm_smul, mem_sphere_zero_iff_norm.mp v₂.2, mem_sphere_zero_iff_norm.mp v₁.2,
        mul_one] at h1
      exact h1
    exact ⟨⟨β, mem_sphere_zero_iff_norm.mpr hnorm⟩, Subtype.ext hβ⟩
  exact Prod.ext hmk_u hmk_v

/-- `quadricSegreEmbedding : ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³` is a closed topological embedding. -/
theorem isClosedEmbedding_quadricSegreEmbedding :
    Topology.IsClosedEmbedding quadricSegreEmbedding :=
  continuous_quadricSegreFun.isClosedEmbedding quadricSegreFun_injective

/-- `quadricSegreEmbedding : ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³` is a proper continuous map. -/
theorem isProperMap_quadricSegreEmbedding :
    IsProperMap quadricSegreEmbedding :=
  isClosedEmbedding_quadricSegreEmbedding.isProperMap

/-- The image of `quadricSegreEmbedding : ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³` is precisely the smooth quadric locus
`{[z₀ : z₁ : z₂ : z₃] ∈ ℂℙ³ | z₀ z₃ = z₁ z₂}`. -/
theorem range_quadricSegreEmbedding (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1) :
    ComplexProjectiveSpace.mk 3 z ∈ Set.range quadricSegreEmbedding ↔
      z.1 0 * z.1 3 = z.1 1 * z.1 2 := by
  constructor
  · rintro ⟨⟨p, q⟩, hpq⟩
    obtain ⟨u, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 p
    obtain ⟨v, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 q
    change quadricSegreFun _ = _ at hpq
    rw [quadricSegreFun_mk, ComplexProjectiveSpace.mk_eq_mk_iff 3] at hpq
    obtain ⟨c, hc⟩ := hpq
    have hc0 : c.1 * z.1 0 = u.1 0 * v.1 0 := by
      simpa [quadricSegreSphere, quadricSegreVec, Sphere.coe_sphere_smul] using
        congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ↦ x.1 0) hc
    have hc1 : c.1 * z.1 1 = u.1 0 * v.1 1 := by
      simpa [quadricSegreSphere, quadricSegreVec, Sphere.coe_sphere_smul] using
        congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ↦ x.1 1) hc
    have hc2 : c.1 * z.1 2 = u.1 1 * v.1 0 := by
      simpa [quadricSegreSphere, quadricSegreVec, Sphere.coe_sphere_smul] using
        congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ↦ x.1 2) hc
    have hc3 : c.1 * z.1 3 = u.1 1 * v.1 1 := by
      simpa [quadricSegreSphere, quadricSegreVec, Sphere.coe_sphere_smul] using
        congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ↦ x.1 3) hc
    have hcne : c.1 ≠ 0 := by
      intro h0
      have h1 : ‖c.1‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
      simp [h0] at h1
    have hmul : c.1 * c.1 * (z.1 0 * z.1 3) = c.1 * c.1 * (z.1 1 * z.1 2) := by
      calc c.1 * c.1 * (z.1 0 * z.1 3) = (c.1 * z.1 0) * (c.1 * z.1 3) := by ring
        _ = (u.1 0 * v.1 0) * (u.1 1 * v.1 1) := by rw [hc0, hc3]
        _ = (u.1 0 * v.1 1) * (u.1 1 * v.1 0) := by ring
        _ = (c.1 * z.1 1) * (c.1 * z.1 2) := by rw [hc1, hc2]
        _ = c.1 * c.1 * (z.1 1 * z.1 2) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hcne hcne) hmul
  · intro hquad
    have hsq := cp3_sphere_norm_sq z
    by_cases h01 : z.1 0 = 0 ∧ z.1 1 = 0
    · let u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
        ⟨WithLp.toLp 2 ![0, 1], by
          rw [mem_sphere_zero_iff_norm]
          have h : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
          nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))]⟩
      let v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
        ⟨WithLp.toLp 2 ![z.1 2, z.1 3], by
          rw [mem_sphere_zero_iff_norm]
          have h : ‖(WithLp.toLp 2 ![z.1 2, z.1 3] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            simp only [h01.1, h01.2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, add_zero, zero_add] at hsq
            exact hsq
          nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 2, z.1 3] : EuclideanSpace ℂ (Fin 2))]⟩
      refine ⟨(ComplexProjectiveSpace.mk 1 u, ComplexProjectiveSpace.mk 1 v), ?_⟩
      change quadricSegreFun _ = _
      rw [quadricSegreFun_mk]
      congr 1
      ext j
      fin_cases j <;> simp [quadricSegreSphere, quadricSegreVec, u, v, h01.1, h01.2]
    · set r : ℝ := Real.sqrt (‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2)
      have hr2_pos : 0 < ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : ‖z.1 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1 0‖, sq_nonneg ‖z.1 1‖]
        have h1 : ‖z.1 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1 0‖, sq_nonneg ‖z.1 1‖]
        exact h01 ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h0),
          norm_eq_zero.mp (sq_eq_zero_iff.mp h1)⟩
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
      have hr_sq : r ^ 2 = ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 := Real.sq_sqrt hr2_pos.le
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      let vVec : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![z.1 0 / r, z.1 1 / r]
      let v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
        ⟨vVec, by
          rw [mem_sphere_zero_iff_norm]
          have h : ‖vVec‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [vVec, Matrix.cons_val_zero, Matrix.cons_val_one, norm_div,
              Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_pow]
            rw [← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
          nlinarith [norm_nonneg vVec]⟩
      have hlam : ∃ lam : ℂ, lam * (z.1 0 / r) = z.1 2 ∧ lam * (z.1 1 / r) = z.1 3 := by
        by_cases hz0 : z.1 0 ≠ 0
        · refine ⟨(r : ℂ) * z.1 2 / z.1 0, ?_, ?_⟩
          · field_simp [hz0, hr_ne]
          · field_simp [hz0, hr_ne]
            linear_combination -hquad
        · push Not at hz0
          have hz1 : z.1 1 ≠ 0 := fun h ↦ h01 ⟨hz0, h⟩
          have hz2 : z.1 2 = 0 := by
            have : z.1 1 * z.1 2 = 0 := by simpa [hz0] using hquad.symm
            exact (mul_eq_zero.mp this).resolve_left hz1
          refine ⟨(r : ℂ) * z.1 3 / z.1 1, ?_, ?_⟩
          · simp [hz0, hz2]
          · field_simp [hz1, hr_ne]
      obtain ⟨lam, hlam0, hlam1⟩ := hlam
      have hlam_norm : ‖lam‖ ^ 2 = ‖z.1 2‖ ^ 2 + ‖z.1 3‖ ^ 2 := by
        have hvsq := cp1_sphere_norm_sq v
        have h0 : ‖z.1 2‖ ^ 2 = ‖lam‖ ^ 2 * ‖z.1 0 / r‖ ^ 2 := by
          rw [← hlam0, norm_mul, mul_pow]
        have h1 : ‖z.1 3‖ ^ 2 = ‖lam‖ ^ 2 * ‖z.1 1 / r‖ ^ 2 := by
          rw [← hlam1, norm_mul, mul_pow]
        simp only [v, vVec, Matrix.cons_val_zero, Matrix.cons_val_one] at hvsq
        nlinarith
      let u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
        ⟨WithLp.toLp 2 ![(r : ℂ), lam], by
          rw [mem_sphere_zero_iff_norm]
          have h : ‖(WithLp.toLp 2 ![(r : ℂ), lam] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hr_sq, hlam_norm]
            linarith
          nlinarith [norm_nonneg (WithLp.toLp 2 ![(r : ℂ), lam] : EuclideanSpace ℂ (Fin 2))]⟩
      refine ⟨(ComplexProjectiveSpace.mk 1 u, ComplexProjectiveSpace.mk 1 v), ?_⟩
      change quadricSegreFun _ = _
      rw [quadricSegreFun_mk]
      congr 1
      ext j
      fin_cases j
      · simp [quadricSegreSphere, quadricSegreVec, u, v, vVec, mul_div_cancel₀ _ hr_ne]
      · simp [quadricSegreSphere, quadricSegreVec, u, v, vVec, mul_div_cancel₀ _ hr_ne]
      · simpa [quadricSegreSphere, quadricSegreVec, u, v, vVec] using hlam0
      · simpa [quadricSegreSphere, quadricSegreVec, u, v, vVec] using hlam1

private lemma cp1_homology_free (p : ℕ) :
    Module.Free ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj (TopCat.of (CP 1))) := by
  by_cases hp : p ≤ 2
  · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | hodd
    · have hi : i ≤ 1 := by omega
      have e := (ComplexProjectiveSpace.singularHomologyIso (n := 1)
        (A := ModuleCat.{0} ℤ) ℤₘ (i := i) hi).toLinearEquiv
      have h2i : i + i = 2 * i := by omega
      rw [h2i]
      exact Module.Free.of_equiv e.symm
    · have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj
          (TopCat.of (CP 1))) :=
        ModuleCat.subsingleton_of_isZero
          (ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := 1) ℤₘ hodd)
      exact inferInstance
  · have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj
        (TopCat.of (CP 1))) :=
      ModuleCat.subsingleton_of_isZero
        (ComplexProjectiveSpace.isZero_singularHomology_of_lt (n := 1) ℤₘ (by omega))
    exact inferInstance

private lemma cp1_homology_finite (p : ℕ) :
    Module.Finite ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj (TopCat.of (CP 1))) := by
  by_cases hp : p ≤ 2
  · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | hodd
    · have hi : i ≤ 1 := by omega
      have e := (ComplexProjectiveSpace.singularHomologyIso (n := 1)
        (A := ModuleCat.{0} ℤ) ℤₘ (i := i) hi).toLinearEquiv
      have h2i : i + i = 2 * i := by omega
      rw [h2i]
      exact Module.Finite.equiv e.symm
    · have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj
          (TopCat.of (CP 1))) :=
        ModuleCat.subsingleton_of_isZero
          (ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := 1) ℤₘ hodd)
      exact inferInstance
  · have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj
        (TopCat.of (CP 1))) :=
      ModuleCat.subsingleton_of_isZero
        (ComplexProjectiveSpace.isZero_singularHomology_of_lt (n := 1) ℤₘ (by omega))
    exact inferInstance

private lemma cp1_homology_finrank (p : ℕ) :
    Module.finrank ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj (TopCat.of (CP 1))) =
      if p = 0 ∨ p = 2 then 1 else 0 := by
  by_cases h02 : p = 0 ∨ p = 2
  · simp only [h02, ↓reduceIte]
    rcases h02 with rfl | rfl
    · have e := (ComplexProjectiveSpace.singularHomologyIso (n := 1)
        (A := ModuleCat.{0} ℤ) ℤₘ (i := 0) (by omega)).toLinearEquiv
      simpa using e.finrank_eq
    · have e := (ComplexProjectiveSpace.singularHomologyIso (n := 1)
        (A := ModuleCat.{0} ℤ) ℤₘ (i := 1) le_rfl).toLinearEquiv
      simpa using e.finrank_eq
  · simp only [h02, ↓reduceIte]
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj
        (TopCat.of (CP 1))) := by
      rcases Nat.even_or_odd p with ⟨i, rfl⟩ | hodd
      · exact ModuleCat.subsingleton_of_isZero
          (ComplexProjectiveSpace.isZero_singularHomology_of_lt (n := 1) ℤₘ (by omega))
      · exact ModuleCat.subsingleton_of_isZero
          (ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := 1) ℤₘ hodd)
    exact Module.finrank_zero_of_subsingleton

private noncomputable def cp1ProdHomologyIsoTensorCoeff (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ℤₘ ⊗ ℤₘ)).obj
        (TopCat.of (CP 1) ⊗ TopCat.of (CP 1)) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).obj (TopCat.of (CP 1 × CP 1)) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso (λ_ ℤₘ)).app _)

private lemma cp1Prod_homology_free (k : ℕ) :
    Module.Free ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).obj (TopCat.of (CP 1 × CP 1))) := by
  have : ∀ p, Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj
      (TopCat.of (CP 1))) := cp1_homology_free
  exact Module.Free.of_equiv (cp1ProdHomologyIsoTensorCoeff k).toLinearEquiv

private lemma cp1Prod_homology_finite (k : ℕ) :
    Module.Finite ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).obj (TopCat.of (CP 1 × CP 1))) := by
  have : ∀ p, Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj
      (TopCat.of (CP 1))) := cp1_homology_free
  have : ∀ p, Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj
      (TopCat.of (CP 1))) := cp1_homology_finite
  exact Module.Finite.equiv (cp1ProdHomologyIsoTensorCoeff k).toLinearEquiv

private lemma cp1Prod_homology_finrank (k : ℕ) :
    Module.finrank ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).obj (TopCat.of (CP 1 × CP 1))) =
      ∑ x ∈ Finset.antidiagonal k,
        (if x.1 = 0 ∨ x.1 = 2 then 1 else 0) * (if x.2 = 0 ∨ x.2 = 2 then 1 else 0) := by
  have : ∀ p, Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj
      (TopCat.of (CP 1))) := cp1_homology_free
  have : ∀ p, Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj ℤₘ).obj
      (TopCat.of (CP 1))) := cp1_homology_finite
  rw [← (cp1ProdHomologyIsoTensorCoeff k).toLinearEquiv.finrank_eq,
    TopCat.finrank_singularHomology_tensor (X := TopCat.of (CP 1)) (Y := TopCat.of (CP 1))
      (M := ℤₘ) (N := ℤₘ) k]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [cp1_homology_finrank x.1, cp1_homology_finrank x.2]

private lemma isZero_cp1Prod_homology_one :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj ℤₘ).obj
      (TopCat.of (CP 1 × CP 1))) := by
  have := cp1Prod_homology_free 1
  have := cp1Prod_homology_finite 1
  have hrank : Module.finrank ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj ℤₘ).obj (TopCat.of (CP 1 × CP 1))) =
      0 := by
    rw [cp1Prod_homology_finrank 1]
    decide
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj ℤₘ).obj
      (TopCat.of (CP 1 × CP 1))) :=
    Module.subsingleton_of_rank_zero (R := ℤ) (by
      rw [← Module.finrank_eq_rank (R := ℤ), hrank]; rfl)
  exact ModuleCat.isZero_of_subsingleton _

private lemma bijective_singularHomologyZero_of_pathConnected {X Y : TopCat.{0}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map f) := by
  have hcomp := TauCeti.singularHomologyMap_singularHomology₀ε (C := ModuleCat.{0} ℤ) ℤₘ f
  have hcompIso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map f ≫
      Y.singularHomology₀ε ℤₘ) := by
    rw [hcomp]
    infer_instance
  have hIso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map f) :=
    IsIso.of_isIso_comp_right _ (Y.singularHomology₀ε ℤₘ)
  exact (ConcreteCategory.isIso_iff_bijective _).mp hIso

/-- Sub-middle (`k < 2`) integral singular homology bijectivity for
`quadricSegreEmbedding : ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³`. -/
theorem quadricSegre_singularHomology_bijective {k : ℕ} (hk : k < 2) :
    Function.Bijective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map quadricSegreEmbedding) := by
  match k with
  | 0 =>
    exact bijective_singularHomologyZero_of_pathConnected quadricSegreEmbedding
  | 1 =>
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj ℤₘ).obj
        (TopCat.of (CP 1 × CP 1))) :=
      ModuleCat.subsingleton_of_isZero isZero_cp1Prod_homology_one
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj ℤₘ).obj
        (TopCat.of (CP 3))) :=
      ModuleCat.subsingleton_of_isZero
        (ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := 3) ℤₘ ⟨0, rfl⟩)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

private lemma compactSupportCohomologyIsoOfCompactSpace_naturality {X Y : TopCat.{0}}
    [CompactSpace X] [CompactSpace Y] (f : X ⟶ Y) (hf : IsProperMap f) (k : ℕ) :
    (Y.compactSupportCohomologyIsoOfCompactSpace (R := ℤₘ) (k := ℤ) (M := ℤₘ) k).inv ≫
        TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) f hf k ≫
        (X.compactSupportCohomologyIsoOfCompactSpace (R := ℤₘ) (k := ℤ) (M := ℤₘ) k).hom =
      TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) f k := by
  let ιY := TopCat.compactSupportCohomologyι (R := ℤₘ) (k := ℤ) (M := ℤₘ) (X := Y) k ⊤
  have h1 :
      ιY ≫ TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) f hf k ≫
        (X.compactSupportCohomologyIsoOfCompactSpace (R := ℤₘ) (k := ℤ) (M := ℤₘ) k).hom =
      (TopPair.ofSubset ((⊤ : TopologicalSpace.Compacts Y) : Set Y)ᶜ).singularCohomologyπ
          ℤₘ ℤ ℤₘ k ≫
        TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) f k := by
    rw [TopCat.compactSupportCohomologyι_compactSupportCohomologyMap_assoc]
    have hcomap : TopologicalSpace.Compacts.comap f hf ⊤ = ⊤ := by ext x; simp
    have hX : TopCat.compactSupportCohomologyι (R := ℤₘ) (k := ℤ) (M := ℤₘ) k
          (TopologicalSpace.Compacts.comap f hf ⊤) ≫
          (X.compactSupportCohomologyIsoOfCompactSpace (R := ℤₘ) (k := ℤ) (M := ℤₘ) k).hom =
        (TopPair.ofSubset ((TopologicalSpace.Compacts.comap f hf ⊤ : Set X)ᶜ)).singularCohomologyπ
          ℤₘ ℤ ℤₘ k := by
      rw [hcomap]
      exact TopCat.compactSupportCohomologyι_compactSupportCohomologyIsoOfCompactSpace_hom k
    rw [hX]
    have hnat := (TopPair.singularCohomologyπ_naturality (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      (TopPair.ofSubsetMap f (TopCat.mapsTo_compl_compacts_comap f hf ⊤)) k).symm
    rw [TopPair.ofSubsetMap_fst] at hnat
    exact hnat
  have h2 :
      ιY ≫ (Y.compactSupportCohomologyIsoOfCompactSpace (R := ℤₘ) (k := ℤ) (M := ℤₘ) k).hom =
      (TopPair.ofSubset ((⊤ : TopologicalSpace.Compacts Y) : Set Y)ᶜ).singularCohomologyπ
        ℤₘ ℤ ℤₘ k :=
    TopCat.compactSupportCohomologyι_compactSupportCohomologyIsoOfCompactSpace_hom k
  have h1' :
      ιY ≫ (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) f hf k ≫
        (X.compactSupportCohomologyIsoOfCompactSpace (R := ℤₘ) (k := ℤ) (M := ℤₘ) k).hom) =
      ιY ≫ ((Y.compactSupportCohomologyIsoOfCompactSpace (R := ℤₘ) (k := ℤ) (M := ℤₘ) k).hom ≫
        TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) f k) := by
    rw [h1, ← Category.assoc, h2]
    rfl
  have h3 := (cancel_epi ιY).mp h1'
  rw [h3, Iso.inv_hom_id_assoc]

/-- Sub-middle (`k + 1 < 3`) compactly supported integral singular cohomology bijectivity for
`quadricSegreEmbedding : ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³`. -/
theorem quadricSegre_compactSupportCohomology_bijective {k : ℕ} (hk : k + 1 < 3) :
    Function.Bijective (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      quadricSegreEmbedding isProperMap_quadricSegreEmbedding k) := by
  have hnat := compactSupportCohomologyIsoOfCompactSpace_naturality
    quadricSegreEmbedding isProperMap_quadricSegreEmbedding k
  suffices hsing : IsIso (TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
      quadricSegreEmbedding k) by
    let eY := (TopCat.of (CP 3)).compactSupportCohomologyIsoOfCompactSpace
      (R := ℤₘ) (k := ℤ) (M := ℤₘ) k
    let eX := (TopCat.of (CP 1 × CP 1)).compactSupportCohomologyIsoOfCompactSpace
      (R := ℤₘ) (k := ℤ) (M := ℤₘ) k
    have hcomp : IsIso (eY.inv ≫
        TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
          quadricSegreEmbedding isProperMap_quadricSegreEmbedding k ≫ eX.hom) := by
      simpa only [eY, eX, hnat] using hsing
    have h1 : IsIso
        (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
          quadricSegreEmbedding isProperMap_quadricSegreEmbedding k ≫ eX.hom) :=
      IsIso.of_isIso_comp_left eY.inv _
    have h2 : IsIso (TopCat.compactSupportCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ)
        quadricSegreEmbedding isProperMap_quadricSegreEmbedding k) :=
      IsIso.of_isIso_comp_right _ eX.hom
    exact (ConcreteCategory.isIso_iff_bijective _).mp h2
  match k with
  | 0 =>
    have h0Iso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map
        quadricSegreEmbedding) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (bijective_singularHomologyZero_of_pathConnected quadricSegreEmbedding)
    have hKrSrc : Function.Bijective
        ((TopCat.of (CP 3)).singularKronecker (R := ℤₘ) (M := ℤₘ) ℤ 0) :=
      TopCat.singularKronecker_bijective_zero (TopCat.of (CP 3)) ℤ
    have hKrTgt : Function.Bijective
        ((TopCat.of (CP 1 × CP 1)).singularKronecker (R := ℤₘ) (M := ℤₘ) ℤ 0) :=
      TopCat.singularKronecker_bijective_zero (TopCat.of (CP 1 × CP 1)) ℤ
    have hpreBij : Function.Bijective (fun φ :
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).obj (TopCat.of (CP 3)) ⟶ ℤₘ) ↦
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map quadricSegreEmbedding) ≫ φ) :=
      ⟨fun φ₁ φ₂ h ↦ (cancel_epi _).mp h,
        fun ψ ↦ ⟨inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map
          quadricSegreEmbedding) ≫ ψ, by simp⟩⟩
    have hcompEq :
        (TopCat.of (CP 1 × CP 1)).singularKronecker (R := ℤₘ) (M := ℤₘ) ℤ 0 ∘
          (TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) quadricSegreEmbedding 0) =
        (fun φ ↦ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).map
            quadricSegreEmbedding) ≫ φ) ∘
          ((TopCat.of (CP 3)).singularKronecker (R := ℤₘ) (M := ℤₘ) ℤ 0) := by
      funext α
      exact TopCat.singularKronecker_naturality quadricSegreEmbedding ℤ 0 α
    have hcompBij : Function.Bijective
        ((TopCat.of (CP 1 × CP 1)).singularKronecker (R := ℤₘ) (M := ℤₘ) ℤ 0 ∘
          (TopCat.singularCohomologyMap (R := ℤₘ) (k := ℤ) (M := ℤₘ) quadricSegreEmbedding 0)) := by
      rw [hcompEq]
      exact hpreBij.comp hKrSrc
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ((Function.Bijective.of_comp_iff' hKrTgt _).mp hcompBij)
  | 1 =>
    have : Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).obj
        (TopCat.of (CP 1 × CP 1))) := cp1Prod_homology_free 0
    have : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj ℤₘ).obj
        (TopCat.of (CP 1 × CP 1))) :=
      ModuleCat.projective_of_categoryTheory_projective _
    have hzProd : Limits.IsZero ((TopCat.of (CP 1 × CP 1)).singularCohomology ℤₘ ℤ ℤₘ 1) :=
      TopCat.isZero_singularCohomology_succ_of_projective_homology (X := TopCat.of (CP 1 × CP 1))
        (R := ℤₘ) (k := ℤ) (M := ℤₘ) 0 isZero_cp1Prod_homology_one
    have hzCP3 : Limits.IsZero ((TopCat.of (CP 3)).singularCohomology ℤₘ ℤ ℤₘ 1) :=
      ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := 3) (R := ℤₘ) (k := ℤ)
        (M := ℤₘ) ⟨0, rfl⟩
    have : Subsingleton ((TopCat.of (CP 1 × CP 1)).singularCohomology ℤₘ ℤ ℤₘ 1) :=
      ModuleCat.subsingleton_of_isZero hzProd
    have : Subsingleton ((TopCat.of (CP 3)).singularCohomology ℤₘ ℤ ℤₘ 1) :=
      ModuleCat.subsingleton_of_isZero hzCP3
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

private noncomputable def cp1BaseSphere : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm]
    have h : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2))]⟩

private noncomputable def cp1Base : CP 1 :=
  ComplexProjectiveSpace.mk 1 cp1BaseSphere

private noncomputable def quadricRuling₁ : TopCat.of (CP 1) ⟶ TopCat.of (CP 1 × CP 1) :=
  TopCat.ofHom ⟨fun u ↦ (u, cp1Base), continuous_id.prodMk continuous_const⟩

private noncomputable def quadricRuling₂ : TopCat.of (CP 1) ⟶ TopCat.of (CP 1 × CP 1) :=
  TopCat.ofHom ⟨fun v ↦ (cp1Base, v), continuous_const.prodMk continuous_id⟩

private noncomputable def quadricProj₁ : TopCat.of (CP 1 × CP 1) ⟶ TopCat.of (CP 1) :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private noncomputable def quadricProj₂ : TopCat.of (CP 1 × CP 1) ⟶ TopCat.of (CP 1) :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

private noncomputable def rulingHomotopyVec (t : unitInterval)
    (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦
    match j with
    | 0 => u.1 0
    | 1 => (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) * u.1 1
    | 2 => (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) * u.1 1
    | 3 => 0

private lemma norm_rulingHomotopyVec (t : unitInterval)
    (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖rulingHomotopyVec t u‖ = 1 := by
  have hsq : ‖rulingHomotopyVec t u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [rulingHomotopyVec, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 2 * (t : ℝ))
    have hu := cp1_sphere_norm_sq u
    nlinarith
  nlinarith [norm_nonneg (rulingHomotopyVec t u)]

private noncomputable def rulingHomotopySphere (t : unitInterval)
    (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 :=
  ⟨rulingHomotopyVec t u, mem_sphere_zero_iff_norm.mpr (norm_rulingHomotopyVec t u)⟩

private lemma rulingHomotopySphere_smul (t : unitInterval) (c : Metric.sphere (0 : ℂ) 1)
    (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    rulingHomotopySphere t (c • u) = c • rulingHomotopySphere t u := by
  ext j
  fin_cases j <;>
    simp [rulingHomotopySphere, rulingHomotopyVec, Sphere.coe_sphere_smul] <;> ring

private lemma homotopic_quadricRuling₁_quadricRuling₂ :
    (quadricRuling₁ ≫ quadricSegreEmbedding).hom.Homotopic
      (quadricRuling₂ ≫ quadricSegreEmbedding).hom := by
  let Hfun : unitInterval × CP 1 → CP 3 := fun p ↦
    ComplexProjectiveSpace.lift 1
      (fun u ↦ ComplexProjectiveSpace.mk 3 (rulingHomotopySphere p.1 u))
      (fun c u ↦ by rw [rulingHomotopySphere_smul, ComplexProjectiveSpace.mk_smul]) p.2
  have hHcont : Continuous Hfun := by
    let q : unitInterval × Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → unitInterval × CP 1 :=
      Prod.map id (ComplexProjectiveSpace.mk 1)
    have hq : Topology.IsQuotientMap q := by
      have hcont : Continuous q := continuous_id.prodMap (ComplexProjectiveSpace.continuous_mk 1)
      have hsurj : Function.Surjective q :=
        Function.surjective_id.prodMap (ComplexProjectiveSpace.mk_surjective 1)
      exact hcont.isClosedMap.isQuotientMap hcont hsurj
    rw [hq.continuous_iff]
    have hcomp : Hfun ∘ q = fun p ↦ ComplexProjectiveSpace.mk 3
        (rulingHomotopySphere p.1 p.2) := by
      ext ⟨t, u⟩
      simp only [Function.comp_apply, q, Prod.map_apply, id_eq, Hfun,
        ComplexProjectiveSpace.lift_mk]
    rw [hcomp]
    refine (ComplexProjectiveSpace.continuous_mk 3).comp
      (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)) _)
    have ht : Continuous fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have hu0 : Continuous fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        p.2.1 0 := (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
    have hu1 : Continuous fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        p.2.1 1 := (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)
    fin_cases j <;> dsimp [rulingHomotopySphere, rulingHomotopyVec] <;> fun_prop
  refine ⟨⟨⟨Hfun, hHcont⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨u, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 x
    change Hfun (0, ComplexProjectiveSpace.mk 1 u) =
      quadricSegreFun (ComplexProjectiveSpace.mk 1 u, cp1Base)
    simp only [Hfun, ComplexProjectiveSpace.lift_mk, cp1Base, quadricSegreFun_mk]
    congr 1; ext j
    fin_cases j <;> simp [rulingHomotopySphere, rulingHomotopyVec, quadricSegreSphere,
      quadricSegreVec, cp1BaseSphere]
  · obtain ⟨u, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 x
    change Hfun (1, ComplexProjectiveSpace.mk 1 u) =
      quadricSegreFun (cp1Base, ComplexProjectiveSpace.mk 1 u)
    simp only [Hfun, ComplexProjectiveSpace.lift_mk, cp1Base, quadricSegreFun_mk]
    congr 1; ext j
    fin_cases j <;> simp [rulingHomotopySphere, rulingHomotopyVec, quadricSegreSphere,
      quadricSegreVec, cp1BaseSphere]

private lemma range_ruling₂_segre_eq_skeleton :
    let _ := ComplexProjectiveSpace.cwComplex (n := 3)
    Set.range (quadricRuling₂ ≫ quadricSegreEmbedding) =
      (Topology.RelCWComplex.skeletonLT (Set.univ : Set (CP 3))
        ((3 + 1 : ℕ) : ℕ∞) : Set (CP 3)) := by
  let _ := ComplexProjectiveSpace.cwComplex (n := 3)
  let _ := ComplexProjectiveSpace.finite_cwComplex (n := 3)
  have : ∀ m, Finite (Topology.RelCWComplex.cell (Set.univ : Set (CP 3)) m) := fun m ↦
    Topology.RelCWComplex.FiniteType.finite_cell m
  ext y
  obtain ⟨z, rfl⟩ := ComplexProjectiveSpace.mk_surjective 3 y
  have hskel : ComplexProjectiveSpace.mk 3 z ∈
      (Topology.RelCWComplex.skeletonLT (Set.univ : Set (CP 3))
        ((3 + 1 : ℕ) : ℕ∞) : Set (CP 3)) ↔ z.1 2 = 0 ∧ z.1 3 = 0 := by
    rw [← Topology.CWComplex.iUnion_openCell_eq_skeletonLT]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm, c, hc⟩
      have hm' : m < 4 := by exact_mod_cast hm
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
      · have hmap0 : Topology.RelCWComplex.map (C := (Set.univ : Set (CP 3))) 0 c =
            ComplexProjectiveSpace.cellMap (0 : Fin 4) rfl :=
          ComplexProjectiveSpace.map_cwComplex (n := 3) 0 c
        rw [Topology.RelCWComplex.openCell, hmap0,
          ComplexProjectiveSpace.image_cellMap_ball] at hc
        have hzero := (ComplexProjectiveSpace.mk_mem_openCell_iff.mp hc).2
        exact ⟨hzero 2 (by decide), hzero 3 (by decide)⟩
      · have hcard : Nat.card (Topology.RelCWComplex.cell (Set.univ : Set (CP 3)) 1) = 0 := by
          rw [ComplexProjectiveSpace.nat_card_cell_cwComplex]; decide
        exact ((Finite.card_eq_zero_iff.mp hcard).false c).elim
      · have hmap2 : Topology.RelCWComplex.map (C := (Set.univ : Set (CP 3))) 2 c =
            ComplexProjectiveSpace.cellMap (1 : Fin 4) rfl :=
          ComplexProjectiveSpace.map_cwComplex (n := 3) 1 c
        rw [Topology.RelCWComplex.openCell, hmap2,
          ComplexProjectiveSpace.image_cellMap_ball] at hc
        have hzero := (ComplexProjectiveSpace.mk_mem_openCell_iff.mp hc).2
        exact ⟨hzero 2 (by decide), hzero 3 (by decide)⟩
      · have hcard : Nat.card (Topology.RelCWComplex.cell (Set.univ : Set (CP 3)) 3) = 0 := by
          rw [ComplexProjectiveSpace.nat_card_cell_cwComplex]; decide
        exact ((Finite.card_eq_zero_iff.mp hcard).false c).elim
    · rintro ⟨hz2, hz3⟩
      by_cases hz1 : z.1 1 = 0
      · have hz0 : z.1 0 ≠ 0 := by
          intro h0
          have hsq := cp3_sphere_norm_sq z
          simp [h0, hz1, hz2, hz3] at hsq
        obtain ⟨c⟩ := (Nat.card_eq_one_iff_unique.mp (by
          rw [ComplexProjectiveSpace.nat_card_cell_cwComplex (n := 3) 0]; decide)).2
        refine ⟨0, by norm_cast, c, ?_⟩
        have hmap0 : Topology.RelCWComplex.map (C := (Set.univ : Set (CP 3))) 0 c =
            ComplexProjectiveSpace.cellMap (0 : Fin 4) rfl :=
          ComplexProjectiveSpace.map_cwComplex (n := 3) 0 c
        rw [Topology.RelCWComplex.openCell, hmap0, ComplexProjectiveSpace.image_cellMap_ball]
        refine ComplexProjectiveSpace.mk_mem_openCell_iff.mpr ⟨hz0, fun j hj ↦ ?_⟩
        fin_cases j
        · exact absurd hj (by decide)
        · exact hz1
        · exact hz2
        · exact hz3
      · obtain ⟨c⟩ := (Nat.card_eq_one_iff_unique.mp (by
          rw [ComplexProjectiveSpace.nat_card_cell_cwComplex (n := 3) 2]; decide)).2
        refine ⟨2, by norm_cast, c, ?_⟩
        have hmap2 : Topology.RelCWComplex.map (C := (Set.univ : Set (CP 3))) 2 c =
            ComplexProjectiveSpace.cellMap (1 : Fin 4) rfl :=
          ComplexProjectiveSpace.map_cwComplex (n := 3) 1 c
        rw [Topology.RelCWComplex.openCell, hmap2, ComplexProjectiveSpace.image_cellMap_ball]
        refine ComplexProjectiveSpace.mk_mem_openCell_iff.mpr ⟨hz1, fun j hj ↦ ?_⟩
        fin_cases j
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
        · exact hz2
        · exact hz3
  rw [hskel]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 x
    change quadricSegreFun (cp1Base, ComplexProjectiveSpace.mk 1 u) =
      ComplexProjectiveSpace.mk 3 z at hx
    rw [cp1Base, quadricSegreFun_mk] at hx
    obtain ⟨c, hc⟩ := (ComplexProjectiveSpace.mk_eq_mk_iff 3 _ _).mp hx
    have hcne : c.1 ≠ 0 := by
      intro h0
      have h1 : ‖c.1‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
      simp [h0] at h1
    have h2 : c.1 * z.1 2 = 0 := by
      simpa [quadricSegreSphere, quadricSegreVec, cp1BaseSphere, Sphere.coe_sphere_smul] using
        congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ↦ x.1 2) hc
    have h3 : c.1 * z.1 3 = 0 := by
      simpa [quadricSegreSphere, quadricSegreVec, cp1BaseSphere, Sphere.coe_sphere_smul] using
        congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ↦ x.1 3) hc
    exact ⟨(mul_eq_zero.mp h2).resolve_left hcne, (mul_eq_zero.mp h3).resolve_left hcne⟩
  · rintro ⟨hz2, hz3⟩
    let u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
      ⟨WithLp.toLp 2 ![z.1 0, z.1 1], by
        rw [mem_sphere_zero_iff_norm]
        have h : ‖(WithLp.toLp 2 ![z.1 0, z.1 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq := cp3_sphere_norm_sq z
          simp only [hz2, hz3, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero] at hsq
          exact hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 0, z.1 1] : EuclideanSpace ℂ (Fin 2))]⟩
    refine ⟨ComplexProjectiveSpace.mk 1 u, ?_⟩
    change quadricSegreFun (cp1Base, ComplexProjectiveSpace.mk 1 u) =
      ComplexProjectiveSpace.mk 3 z
    rw [cp1Base, quadricSegreFun_mk]
    congr 1; ext j
    fin_cases j <;> simp [quadricSegreSphere, quadricSegreVec, cp1BaseSphere, u, hz2, hz3]

private lemma isIso_ruling₂_segre_homology_two :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
      (quadricRuling₂ ≫ quadricSegreEmbedding)) := by
  let C : Set (CP 3) := Set.univ
  let _ := ComplexProjectiveSpace.cwComplex (n := 3)
  let _ := ComplexProjectiveSpace.finite_cwComplex (n := 3)
  have hemb : Topology.IsClosedEmbedding (quadricRuling₂ ≫ quadricSegreEmbedding) :=
    isClosedEmbedding_quadricSegreEmbedding.comp
      ((continuous_const.prodMk continuous_id).isClosedEmbedding fun a b h ↦
        congrArg Prod.snd h)
  let eRange : CP 1 ≃ₜ Set.range (quadricRuling₂ ≫ quadricSegreEmbedding) :=
    hemb.toIsEmbedding.toHomeomorph
  let eSkel : CP 1 ≃ₜ (TauCeti.skeletonBasePair C 3).fst :=
    eRange.trans (Homeomorph.setCongr range_ruling₂_segre_eq_skeleton)
  let eTop : TopCat.of (CP 1) ≅ (TauCeti.skeletonBasePair C 3).fst :=
    TopCat.isoOfHomeo eSkel
  let eComplex : (TauCeti.complexBasePair C).fst ≅ TopCat.of (CP 3) :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ (CP 3))
  have hfac : quadricRuling₂ ≫ quadricSegreEmbedding =
      eTop.hom ≫ TopPair.Hom.fst (TauCeti.skeletonBasePairToComplex C 3) ≫
        eComplex.hom := by
    rw [TauCeti.skeletonBasePairToComplex_fst]
    ext x
    rfl
  rw [hfac, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have hSkelIso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
      (TopPair.Hom.fst (TauCeti.skeletonBasePairToComplex C 3))) :=
    TauCeti.isIso_homologyMap_skeletonBasePairToComplex_fst C ℤₘ (m := 3) (k := 2) (by decide)
      (fun _ _ ↦ inferInstance)
  infer_instance

private lemma homology_two_const_eq_zero {X Y : TopCat.{0}} (y₀ : Y) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
      (TopCat.ofHom (ContinuousMap.const X y₀)) = 0 := by
  let p₁ : X ⟶ TopCat.of (CP 0) :=
    TopCat.ofHom ⟨fun _ ↦ Classical.arbitrary (CP 0), continuous_const⟩
  let p₂ : TopCat.of (CP 0) ⟶ Y := TopCat.ofHom ⟨fun _ ↦ y₀, continuous_const⟩
  have hfac : TopCat.ofHom (ContinuousMap.const X y₀) = p₁ ≫ p₂ := by ext x; rfl
  rw [hfac, CategoryTheory.Functor.map_comp]
  have hz : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).obj
      (TopCat.of (CP 0))) :=
    ComplexProjectiveSpace.isZero_singularHomology_of_lt (n := 0) ℤₘ (by decide)
  rw [hz.eq_of_tgt (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map p₁) 0,
    Limits.zero_comp]

/-- Degree-`2` integral singular homology pushforward computation for
`quadricSegreEmbedding : ℂℙ¹ × ℂℙ¹ ↪ ℂℙ³`: under explicit identifications
`H_2(ℂℙ¹ × ℂℙ¹; ℤ) ≃+ ℤ × ℤ` and `H_2(ℂℙ³; ℤ) ≃+ ℤ`, the pushforward sends `(a, b) ↦ a + b`,
so it fails injectivity on the two distinct ruling classes `(1, 0) ≠ (0, 1)`. -/
theorem quadricSegre_middle_dimension_sharpness_core :
    ¬ Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
        quadricSegreEmbedding) ∧
      ∃ (eSec₂ : (ℤ × ℤ) ≃+
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).obj
            (TopCat.of (ComplexProjectiveSpace 1 × ComplexProjectiveSpace 1)))
        (eAmb₂ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).obj
            (TopCat.of (ComplexProjectiveSpace 3)) ≃+ ℤ),
        (∀ a b : ℤ, eAmb₂ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
          quadricSegreEmbedding (eSec₂ (a, b))) = a + b) ∧
        eSec₂ (1, 0) ≠ eSec₂ (0, 1) ∧
        eAmb₂ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
          quadricSegreEmbedding (eSec₂ (1, 0))) = 1 ∧
        eAmb₂ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
          quadricSegreEmbedding (eSec₂ (0, 1))) = 1 ∧
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
          quadricSegreEmbedding (eSec₂ (1, 0)) =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ).map
          quadricSegreEmbedding (eSec₂ (0, 1)) := by
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj ℤₘ
  let eCP1 : F.obj (TopCat.of (CP 1)) ≅ ℤₘ :=
    ComplexProjectiveSpace.singularHomologyIso (n := 1) (A := ModuleCat.{0} ℤ) ℤₘ (i := 1) le_rfl
  let g₁ : F.obj (TopCat.of (CP 1)) := eCP1.inv (1 : ℤ)
  have hg₁ : eCP1.hom g₁ = (1 : ℤ) := by
    change (eCP1.inv ≫ eCP1.hom) (1 : ℤ) = 1
    simp
  let L₁ : F.obj (TopCat.of (CP 1 × CP 1)) := F.map quadricRuling₁ g₁
  let L₂ : F.obj (TopCat.of (CP 1 × CP 1)) := F.map quadricRuling₂ g₁
  have hp₁L₁ : eCP1.hom (F.map quadricProj₁ L₁) = 1 := by
    have hcomp : quadricRuling₁ ≫ quadricProj₁ = 𝟙 _ := by ext x; rfl
    change eCP1.hom ((F.map quadricRuling₁ ≫ F.map quadricProj₁) g₁) = 1
    rw [← CategoryTheory.Functor.map_comp, hcomp, CategoryTheory.Functor.map_id]
    exact hg₁
  have hp₂L₁ : eCP1.hom (F.map quadricProj₂ L₁) = 0 := by
    have hcomp : quadricRuling₁ ≫ quadricProj₂ =
        TopCat.ofHom (ContinuousMap.const (TopCat.of (CP 1)) cp1Base) := by
      ext x; rfl
    have hzero : F.map (quadricRuling₁ ≫ quadricProj₂) = 0 := by
      rw [hcomp]
      exact homology_two_const_eq_zero (X := TopCat.of (CP 1)) (Y := TopCat.of (CP 1)) cp1Base
    change eCP1.hom ((F.map quadricRuling₁ ≫ F.map quadricProj₂) g₁) = 0
    rw [← CategoryTheory.Functor.map_comp, hzero]
    simp
  have hp₁L₂ : eCP1.hom (F.map quadricProj₁ L₂) = 0 := by
    have hcomp : quadricRuling₂ ≫ quadricProj₁ =
        TopCat.ofHom (ContinuousMap.const (TopCat.of (CP 1)) cp1Base) := by
      ext x; rfl
    have hzero : F.map (quadricRuling₂ ≫ quadricProj₁) = 0 := by
      rw [hcomp]
      exact homology_two_const_eq_zero (X := TopCat.of (CP 1)) (Y := TopCat.of (CP 1)) cp1Base
    change eCP1.hom ((F.map quadricRuling₂ ≫ F.map quadricProj₁) g₁) = 0
    rw [← CategoryTheory.Functor.map_comp, hzero]
    simp
  have hp₂L₂ : eCP1.hom (F.map quadricProj₂ L₂) = 1 := by
    have hcomp : quadricRuling₂ ≫ quadricProj₂ = 𝟙 _ := by ext x; rfl
    change eCP1.hom ((F.map quadricRuling₂ ≫ F.map quadricProj₂) g₁) = 1
    rw [← CategoryTheory.Functor.map_comp, hcomp, CategoryTheory.Functor.map_id]
    exact hg₁
  let Φ : F.obj (TopCat.of (CP 1 × CP 1)) →ₗ[ℤ] ℤ × ℤ :=
    (eCP1.hom.hom.comp (F.map quadricProj₁).hom).prod
      (eCP1.hom.hom.comp (F.map quadricProj₂).hom)
  let Ψ : (ℤ × ℤ) →ₗ[ℤ] F.obj (TopCat.of (CP 1 × CP 1)) :=
    (LinearMap.toSpanSingleton ℤ _ L₁).coprod (LinearMap.toSpanSingleton ℤ _ L₂)
  have hΦΨ : ∀ p : ℤ × ℤ, Φ (Ψ p) = p := fun ⟨a, b⟩ ↦ by
    ext <;> simp [Φ, Ψ, hp₁L₁, hp₂L₁, hp₁L₂, hp₂L₂]
  have hΦ_inj : Function.Injective Φ := by
    have : Module.Free ℤ (F.obj (TopCat.of (CP 1 × CP 1))) := cp1Prod_homology_free 2
    have : Module.Finite ℤ (F.obj (TopCat.of (CP 1 × CP 1))) := cp1Prod_homology_finite 2
    have hrankH : Module.finrank ℤ (F.obj (TopCat.of (CP 1 × CP 1))) = 2 := by
      rw [cp1Prod_homology_finrank 2]
      decide
    let splitAdd : F.obj (TopCat.of (CP 1 × CP 1)) ≃+ LinearMap.ker Φ × (ℤ × ℤ) :=
      { toFun := fun x ↦ (⟨x - Ψ (Φ x), by
          rw [LinearMap.mem_ker, map_sub, hΦΨ, sub_self]⟩, Φ x)
        invFun := fun y ↦ y.1.1 + Ψ y.2
        left_inv := fun x ↦ by simp
        right_inv := fun ⟨⟨k, hk⟩, p⟩ ↦ by
          refine Prod.ext (Subtype.ext ?_) ?_
          · simp [map_add, LinearMap.mem_ker.mp hk, hΦΨ]
          · simp [map_add, LinearMap.mem_ker.mp hk, hΦΨ]
        map_add' := fun x y ↦ by
          refine Prod.ext (Subtype.ext ?_) (Φ.map_add x y)
          change x + y - Ψ (Φ (x + y)) = (x - Ψ (Φ x)) + (y - Ψ (Φ y))
          rw [Φ.map_add, Ψ.map_add]
          abel }
    let splitEquiv : F.obj (TopCat.of (CP 1 × CP 1)) ≃ₗ[ℤ] LinearMap.ker Φ × (ℤ × ℤ) :=
      splitAdd.toIntLinearEquiv
    have hkerFin : Module.Finite ℤ (LinearMap.ker Φ) :=
      Module.Finite.of_surjective ((LinearMap.fst ℤ _ _).comp splitEquiv.toLinearMap)
        fun k ↦ ⟨splitEquiv.symm (k, 0), by simp⟩
    have hkerTF : Module.IsTorsionFree ℤ (LinearMap.ker Φ) := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro r x hrx
      by_cases hr : r = 0
      · exact Or.inl hr
      · right
        let b := Module.Free.chooseBasis ℤ (F.obj (TopCat.of (CP 1 × CP 1)))
        have hx1 : r • x.1 = 0 := congrArg Subtype.val hrx
        have hrepr : b.repr x.1 = 0 := by
          ext i
          have hi : r * b.repr x.1 i = 0 := by
            have := congrArg (fun v ↦ b.repr v i) hx1
            simpa [map_smul] using this
          exact (mul_eq_zero.mp hi).resolve_left hr
        exact Subtype.ext (b.repr.injective (hrepr.trans (map_zero _).symm))
    have hkerFree : Module.Free ℤ (LinearMap.ker Φ) :=
      Module.free_of_finite_type_torsion_free'
    have hkerRank : Module.finrank ℤ (LinearMap.ker Φ) = 0 := by
      have hsum : Module.finrank ℤ (LinearMap.ker Φ) + Module.finrank ℤ (ℤ × ℤ) =
          Module.finrank ℤ (F.obj (TopCat.of (CP 1 × CP 1))) := by
        rw [← Module.finrank_prod, ← splitEquiv.finrank_eq]
      have hZZ : Module.finrank ℤ (ℤ × ℤ) = 2 := by
        rw [Module.finrank_prod, Module.finrank_self]
      omega
    have : Subsingleton (LinearMap.ker Φ) := Module.subsingleton_of_rank_zero (R := ℤ) (by
      rw [← Module.finrank_eq_rank (R := ℤ), hkerRank]; rfl)
    exact LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker Φ) 0))
  let eSec₂ : (ℤ × ℤ) ≃+ F.obj (TopCat.of (CP 1 × CP 1)) :=
    { toFun := Ψ
      invFun := Φ
      left_inv := hΦΨ
      right_inv := fun x ↦ hΦ_inj (hΦΨ (Φ x))
      map_add' := Ψ.map_add }
  have : IsIso (F.map (quadricRuling₂ ≫ quadricSegreEmbedding)) :=
    isIso_ruling₂_segre_homology_two
  let eAmbIso : F.obj (TopCat.of (CP 3)) ≅ ℤₘ :=
    (asIso (F.map (quadricRuling₂ ≫ quadricSegreEmbedding))).symm ≪≫ eCP1
  let eAmb₂ : F.obj (TopCat.of (CP 3)) ≃+ ℤ := eAmbIso.toLinearEquiv.toAddEquiv
  have hruling_eq : F.map (quadricRuling₁ ≫ quadricSegreEmbedding) =
      F.map (quadricRuling₂ ≫ quadricSegreEmbedding) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      homotopic_quadricRuling₁_quadricRuling₂.some ℤₘ 2
  have hsegreL₂ : eAmb₂ (F.map quadricSegreEmbedding L₂) = 1 := by
    have h1 : F.map quadricSegreEmbedding L₂ =
        F.map (quadricRuling₂ ≫ quadricSegreEmbedding) g₁ := by
      change (F.map quadricRuling₂ ≫ F.map quadricSegreEmbedding) g₁ = _
      rw [← CategoryTheory.Functor.map_comp]
    rw [h1]
    change (F.map (quadricRuling₂ ≫ quadricSegreEmbedding) ≫ eAmbIso.hom) g₁ = 1
    simp [eAmbIso, hg₁]
  have hsegreL₁ : eAmb₂ (F.map quadricSegreEmbedding L₁) = 1 := by
    have h1 : F.map quadricSegreEmbedding L₁ = F.map quadricSegreEmbedding L₂ := by
      change (F.map quadricRuling₁ ≫ F.map quadricSegreEmbedding) g₁ =
        (F.map quadricRuling₂ ≫ F.map quadricSegreEmbedding) g₁
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hruling_eq]
    rw [h1, hsegreL₂]
  let g : (ℤ × ℤ) →ₗ[ℤ] ℤ :=
    eAmbIso.toLinearEquiv.toLinearMap.comp
      ((ConcreteCategory.hom (F.map quadricSegreEmbedding)).comp Ψ)
  have hg_eq : ∀ p : ℤ × ℤ, g p = eAmb₂ (F.map quadricSegreEmbedding (eSec₂ p)) := fun _ ↦ rfl
  have hformula : ∀ a b : ℤ, eAmb₂ (F.map quadricSegreEmbedding (eSec₂ (a, b))) = a + b := by
    intro a b
    rw [← hg_eq]
    have hab : (a, b) = a • ((1 : ℤ), (0 : ℤ)) + b • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp
    rw [hab, g.map_add, g.map_smul, g.map_smul]
    simp only [smul_eq_mul, hg_eq]
    have h10 : eSec₂ (1, 0) = L₁ := by
      change LinearMap.toSpanSingleton ℤ _ L₁ 1 + LinearMap.toSpanSingleton ℤ _ L₂ 0 = L₁
      rw [LinearMap.toSpanSingleton_apply_one, map_zero, add_zero]
    have h01 : eSec₂ (0, 1) = L₂ := by
      change LinearMap.toSpanSingleton ℤ _ L₁ 0 + LinearMap.toSpanSingleton ℤ _ L₂ 1 = L₂
      rw [map_zero, LinearMap.toSpanSingleton_apply_one, zero_add]
    rw [h10, h01, hsegreL₁, hsegreL₂]
    ring
  have hne : eSec₂ (1, 0) ≠ eSec₂ (0, 1) := fun h ↦ by
    have := eSec₂.injective h
    exact one_ne_zero (congrArg Prod.fst this)
  have heq : F.map quadricSegreEmbedding (eSec₂ (1, 0)) =
      F.map quadricSegreEmbedding (eSec₂ (0, 1)) :=
    eAmb₂.injective (by rw [hformula, hformula]; ring)
  refine ⟨fun hinj ↦ hne (hinj heq), eSec₂, eAmb₂, hformula, hne,
    by simpa using hformula 1 0, by simpa using hformula 0 1, heq⟩

end AlgebraicGeometry

end
