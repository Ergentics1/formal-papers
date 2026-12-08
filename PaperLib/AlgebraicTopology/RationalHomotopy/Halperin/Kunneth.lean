module

public import PaperLib.AlgebraicTopology.RationalHomotopy.PoincareSeries
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Prod.Differential

import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology
import TauCeti.Algebra.Homology.DG.Algebra.KoszulTwist
import TauCeti.Algebra.Module.GradedModule.KoszulTwist.Algebra

/-!
# Künneth Theorem for Differential Graded Algebras over a Field

This module establishes the algebraic Künneth isomorphism for the Koszul graded tensor product
`(𝒜 ᵍ⊗[K] ℬ, dgTensorDifferential)` of two differential graded algebras over a field `K`,
together with its consequences for finite graded cohomology dimension, Hilbert–Poincaré
polynomials, graded Euler characteristics, and `SignedSym.prodDifferential`.

## Main declarations

* `TauCeti.cohomologyGradingGradedTensorLinearEquiv`: degree-`n` Künneth isomorphism
  `gradedTensorGrading hA.cohomologyGrading hB.cohomologyGrading n ≃ₗ[K] H^n(𝒜 ᵍ⊗[K] ℬ)`.
* `TauCeti.gradedTensorGradingNatLinearEquiv`: identification of the degree-`n` piece of
  `𝒞 ᵍ⊗[K] 𝒟` with `GradedTensor K` when `𝒞` and `𝒟` vanish in negative degrees.
* `TauCeti.cohomologyGrading_gradedTensor_eq_bot_of_neg`: preservation of non-negative
  cohomology concentration under graded tensor products.
* `TauCeti.hasFiniteGradedDim_cohomology_gradedTensor`,
  `TauCeti.hilbertPoincarePoly_cohomology_gradedTensor`,
  `TauCeti.gradedEulerChar_cohomology_gradedTensor`: Künneth multiplicativity of finite graded
  dimension, Hilbert–Poincaré polynomials, and graded Euler characteristics.
* `TauCeti.cohomologyGradingLinearEquivOfDGAlgEquiv`,
  `TauCeti.cohomologyGradingProdDifferentialLinearEquiv`,
  `TauCeti.hasFiniteGradedDim_cohomology_prodDifferential`,
  `TauCeti.hilbertPoincarePoly_cohomology_prodDifferential`,
  `TauCeti.gradedEulerChar_cohomology_prodDifferential`: cohomology invariance under DG algebra
  isomorphisms and Künneth multiplicativity for `SignedSym.prodDifferential`.
-/

open scoped DirectSum TensorProduct

public section

namespace TauCeti

section DGAlgebraKunneth

private structure DGContraction {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} (h : IsDGAlgebra 𝒜 d) where
  proj : A →ₗ[K] A
  homotopy : A →ₗ[K] A
  proj_mem : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → proj a ∈ 𝒜 p
  homotopy_mem : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → homotopy a ∈ 𝒜 (p - 1)
  d_proj : ∀ a : A, d (proj a) = 0
  proj_d : ∀ a : A, proj (d a) = 0
  proj_proj : ∀ a : A, proj (proj a) = proj a
  d_homotopy_add : ∀ a : A, d (homotopy a) + homotopy (d a) = a - proj a

private theorem isCompl_H_B_sup_C {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B H Z C : Submodule K V} (hBZ : B ≤ Z) (hHZ : H ≤ Z)
    (hBH_inf : B ⊓ H = ⊥) (hBH_sup : B ⊔ H = Z) (hZC : IsCompl Z C) :
    IsCompl H (B ⊔ C) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro x hx
    have hxH : x ∈ H := hx.1
    have hxBC : x ∈ B ⊔ C := hx.2
    rw [Submodule.mem_sup] at hxBC
    obtain ⟨b, hb, c, hc, rfl⟩ := hxBC
    have hcZ : c ∈ Z := by
      have hsub := Z.sub_mem (hHZ hxH) (hBZ hb)
      simpa only [add_sub_cancel_left] using hsub
    have hc0 : c = 0 := by
      have hbot : c ∈ (⊥ : Submodule K V) := hZC.disjoint.le_bot ⟨hcZ, hc⟩
      simpa using hbot
    subst hc0; rw [add_zero] at hxH ⊢
    exact hBH_inf ▸ ⟨hb, hxH⟩
  · rw [← sup_assoc, sup_comm H B, hBH_sup, hZC.codisjoint.eq_top]

private theorem isCompl_B_H_sup_C {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B H Z C : Submodule K V} (hBZ : B ≤ Z) (hHZ : H ≤ Z)
    (hBH_inf : B ⊓ H = ⊥) (hBH_sup : B ⊔ H = Z) (hZC : IsCompl Z C) :
    IsCompl B (H ⊔ C) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro x hx
    have hxB : x ∈ B := hx.1
    have hxHC : x ∈ H ⊔ C := hx.2
    rw [Submodule.mem_sup] at hxHC
    obtain ⟨h, hh, c, hc, rfl⟩ := hxHC
    have hcZ : c ∈ Z := by
      have hsub := Z.sub_mem (hBZ hxB) (hHZ hh)
      simpa only [add_sub_cancel_left] using hsub
    have hc0 : c = 0 := by
      have hbot : c ∈ (⊥ : Submodule K V) := hZC.disjoint.le_bot ⟨hcZ, hc⟩
      simpa using hbot
    subst hc0; rw [add_zero] at hxB ⊢
    exact hBH_inf ▸ ⟨hxB, hh⟩
  · rw [← sup_assoc, hBH_sup, hZC.codisjoint.eq_top]

private theorem decompose_d_eq {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} (h : IsDGAlgebra 𝒜 d)
    (p : ℤ) (y : A) :
    (DirectSum.decompose 𝒜 (d y) p : A) = d (DirectSum.decompose 𝒜 y (p - 1) : A) := by
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous q a =>
    have hda : d a.1 ∈ 𝒜 (q + 1) := h.map_mem a.2
    by_cases hqp : q + 1 = p
    · have hq : q = p - 1 := by omega
      subst hq
      rw [DirectSum.decompose_of_mem_same 𝒜 (by simpa [sub_add_cancel] using hda),
        DirectSum.decompose_of_mem_same 𝒜 a.2]
    · have hq : q ≠ p - 1 := by omega
      rw [DirectSum.decompose_of_mem_ne 𝒜 hda hqp,
        DirectSum.decompose_of_mem_ne 𝒜 a.2 hq]
      simp
  | add u v hu hv =>
    rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
      DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, map_add, hu, hv]

private theorem exists_preimage_deg_of_mem_range {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} (h : IsDGAlgebra 𝒜 d)
    {p : ℤ} {x : A} (hx : x ∈ 𝒜 p) (hr : x ∈ LinearMap.range d) :
    ∃ a ∈ 𝒜 (p - 1), d a = x := by
  obtain ⟨y, hy⟩ := hr
  refine ⟨(DirectSum.decompose 𝒜 y (p - 1) : A), (DirectSum.decompose 𝒜 y (p - 1)).2, ?_⟩
  rw [← decompose_d_eq h p y, hy, DirectSum.decompose_of_mem_same 𝒜 hx]

private noncomputable def dgContraction {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} (h : IsDGAlgebra 𝒜 d) :
    DGContraction h := by
  let Z : ∀ p : ℤ, Submodule K (𝒜 p) := fun p ↦ LinearMap.ker (d.comp (𝒜 p).subtype)
  let B : ∀ p : ℤ, Submodule K (𝒜 p) := fun p ↦ (LinearMap.range d).comap (𝒜 p).subtype
  have hBZ : ∀ p : ℤ, B p ≤ Z p := fun p x hx ↦ by
    obtain ⟨a, ha⟩ := hx
    change d x.1 = 0
    have hax : d a = x.1 := ha
    rw [← hax, h.sq_zero]
  let Hsub : ∀ p : ℤ, Submodule K (Z p) :=
    fun p ↦ Classical.choose (Submodule.exists_isCompl ((B p).comap (Z p).subtype))
  have hHsub : ∀ p : ℤ, IsCompl ((B p).comap (Z p).subtype) (Hsub p) :=
    fun p ↦ Classical.choose_spec (Submodule.exists_isCompl ((B p).comap (Z p).subtype))
  let H : ∀ p : ℤ, Submodule K (𝒜 p) := fun p ↦ (Hsub p).map (Z p).subtype
  have hHZ : ∀ p : ℤ, H p ≤ Z p := fun p ↦ by
    rintro x ⟨z, _, rfl⟩; exact z.2
  have hBH_inf : ∀ p : ℤ, B p ⊓ H p = ⊥ := fun p ↦ by
    rw [eq_bot_iff]
    rintro x ⟨hxB, ⟨z, hzH, rfl⟩⟩
    have hzB : z ∈ (B p).comap (Z p).subtype := hxB
    have hz0 : z = 0 := by
      have hbot : z ∈ (⊥ : Submodule K (Z p)) := (hHsub p).disjoint.le_bot ⟨hzB, hzH⟩
      simpa using hbot
    simp [hz0]
  have hBH_sup : ∀ p : ℤ, B p ⊔ H p = Z p := fun p ↦ by
    refine le_antisymm (sup_le (hBZ p) (hHZ p)) fun x hx ↦ ?_
    have htop : (⟨x, hx⟩ : Z p) ∈ (B p).comap (Z p).subtype ⊔ Hsub p := by
      rw [(hHsub p).codisjoint.eq_top]; trivial
    rw [Submodule.mem_sup] at htop
    obtain ⟨b, hb, u, hu, hbu⟩ := htop
    rw [Submodule.mem_sup]
    exact ⟨b.1, hb, u.1, ⟨u, hu, rfl⟩, congrArg Subtype.val hbu⟩
  let C : ∀ p : ℤ, Submodule K (𝒜 p) :=
    fun p ↦ Classical.choose (Submodule.exists_isCompl (Z p))
  have hZC : ∀ p : ℤ, IsCompl (Z p) (C p) :=
    fun p ↦ Classical.choose_spec (Submodule.exists_isCompl (Z p))
  have hHcompl : ∀ p : ℤ, IsCompl (H p) (B p ⊔ C p) :=
    fun p ↦ isCompl_H_B_sup_C (hBZ p) (hHZ p) (hBH_inf p) (hBH_sup p) (hZC p)
  have hBcompl : ∀ p : ℤ, IsCompl (B p) (H p ⊔ C p) :=
    fun p ↦ isCompl_B_H_sup_C (hBZ p) (hHZ p) (hBH_inf p) (hBH_sup p) (hZC p)
  let πdeg : ∀ p : ℤ, 𝒜 p →ₗ[K] 𝒜 p :=
    fun p ↦ (H p).subtype.comp (Submodule.projectionOnto (H p) (B p ⊔ C p) (hHcompl p))
  let dC : ∀ p : ℤ, C (p - 1) →ₗ[K] B p := fun p ↦
    { toFun := fun c ↦
        ⟨⟨d c.1.1, by simpa only [sub_add_cancel] using h.map_mem c.1.2⟩,
          LinearMap.mem_range_self d c.1.1⟩
      map_add' := fun _ _ ↦ by ext; exact map_add d _ _
      map_smul' := fun r _ ↦ by ext; exact map_smul d r _ }
  have hdC_bij : ∀ p : ℤ, Function.Bijective (dC p) := fun p ↦ by
    constructor
    · intro c₁ c₂ hEq
      have hd0 : d (c₁.1.1 - c₂.1.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg (fun b : B p ↦ b.1.1) hEq
      have hmemZ : c₁.1 - c₂.1 ∈ Z (p - 1) := hd0
      have hmemC : c₁.1 - c₂.1 ∈ C (p - 1) := sub_mem c₁.2 c₂.2
      have hsub0 : c₁.1 - c₂.1 = 0 := by
        have hbot : c₁.1 - c₂.1 ∈ (⊥ : Submodule K (𝒜 (p - 1))) :=
          (hZC (p - 1)).disjoint.le_bot ⟨hmemZ, hmemC⟩
        simpa using hbot
      exact Subtype.ext (sub_eq_zero.mp hsub0)
    · rintro ⟨⟨x, hx⟩, hxr⟩
      obtain ⟨a, ha_mem, hda⟩ := exists_preimage_deg_of_mem_range h hx hxr
      have htop : (⟨a, ha_mem⟩ : 𝒜 (p - 1)) ∈ Z (p - 1) ⊔ C (p - 1) := by
        rw [(hZC (p - 1)).codisjoint.eq_top]; trivial
      rw [Submodule.mem_sup] at htop
      obtain ⟨z, hzZ, c, hcC, hzc⟩ := htop
      refine ⟨⟨c, hcC⟩, Subtype.ext (Subtype.ext ?_)⟩
      change d c.1 = x
      have hdz : d z.1 = 0 := hzZ
      have ha_eq : z.1 + c.1 = a := congrArg Subtype.val hzc
      rw [← hda, ← ha_eq, map_add, hdz, zero_add]
  let sdeg : ∀ p : ℤ, 𝒜 p →ₗ[K] 𝒜 (p - 1) := fun p ↦
    (C (p - 1)).subtype.comp
      ((LinearEquiv.ofBijective (dC p) (hdC_bij p)).symm.toLinearMap.comp
        (Submodule.projectionOnto (B p) (H p ⊔ C p) (hBcompl p)))
  let proj : A →ₗ[K] A :=
    (DirectSum.toModule K ℤ A fun p ↦ (𝒜 p).subtype.comp (πdeg p)).comp
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  let homotopy : A →ₗ[K] A :=
    (DirectSum.toModule K ℤ A fun p ↦ (𝒜 (p - 1)).subtype.comp (sdeg p)).comp
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  have hproj_hom : ∀ (p : ℤ) (a : 𝒜 p), proj a.1 = (πdeg p a).1 := fun p a ↦ by
    change DirectSum.toModule K ℤ A (fun q ↦ (𝒜 q).subtype.comp (πdeg q))
        (DirectSum.decompose 𝒜 a.1) = (πdeg p a).1
    rw [DirectSum.decompose_coe 𝒜 a, ← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
    rfl
  have hhom_hom : ∀ (p : ℤ) (a : 𝒜 p), homotopy a.1 = (sdeg p a).1 := fun p a ↦ by
    change DirectSum.toModule K ℤ A (fun q ↦ (𝒜 (q - 1)).subtype.comp (sdeg q))
        (DirectSum.decompose 𝒜 a.1) = (sdeg p a).1
    rw [DirectSum.decompose_coe 𝒜 a, ← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
    rfl
  have hd_proj_hom : ∀ (p : ℤ) (a : 𝒜 p), d (proj a.1) = 0 := fun p a ↦ by
    rw [hproj_hom p a]
    exact hHZ p (Submodule.projectionOnto (H p) (B p ⊔ C p) (hHcompl p) a).2
  have hproj_d_hom : ∀ (p : ℤ) (a : 𝒜 p), proj (d a.1) = 0 := fun p a ↦ by
    have hda : d a.1 ∈ 𝒜 (p + 1) := h.map_mem a.2
    rw [hproj_hom (p + 1) ⟨d a.1, hda⟩]
    have hmemB : (⟨d a.1, hda⟩ : 𝒜 (p + 1)) ∈ B (p + 1) := LinearMap.mem_range_self d a.1
    have hmemBC : (⟨d a.1, hda⟩ : 𝒜 (p + 1)) ∈ B (p + 1) ⊔ C (p + 1) :=
      Submodule.mem_sup_left hmemB
    have hzero := Submodule.projectionOnto_apply_right (hHcompl (p + 1)) ⟨_, hmemBC⟩
    change ((Submodule.projectionOnto (H (p + 1)) (B (p + 1) ⊔ C (p + 1))
      (hHcompl (p + 1)) ⟨d a.1, hda⟩ : H (p + 1)) : 𝒜 (p + 1)).1 = 0
    rw [hzero]; rfl
  have hproj_proj_hom : ∀ (p : ℤ) (a : 𝒜 p), proj (proj a.1) = proj a.1 := fun p a ↦ by
    rw [hproj_hom p a, hproj_hom p (πdeg p a)]
    have hmemH : πdeg p a ∈ H p :=
      (Submodule.projectionOnto (H p) (B p ⊔ C p) (hHcompl p) a).2
    have hfix := Submodule.projectionOnto_apply_left (hHcompl p) ⟨πdeg p a, hmemH⟩
    change ((Submodule.projectionOnto (H p) (B p ⊔ C p) (hHcompl p) (πdeg p a) : H p) : 𝒜 p).1 =
      (πdeg p a).1
    rw [hfix]
  have hd_hom_add_hom : ∀ (p : ℤ) (a : 𝒜 p), d (homotopy a.1) + homotopy (d a.1) = a.1 - proj a.1 :=
    fun p a ↦ by
      have htop1 : a ∈ Z p ⊔ C p := by rw [(hZC p).codisjoint.eq_top]; trivial
      rw [Submodule.mem_sup] at htop1
      obtain ⟨z, hzZ, c, hcC, hzc⟩ := htop1
      rw [← hBH_sup p, Submodule.mem_sup] at hzZ
      obtain ⟨b, hbB, u, huH, rfl⟩ := hzZ
      have ha_eq : a = b + u + c := hzc.symm
      subst ha_eq
      have hb_d : d b.1 = 0 := hBZ p hbB
      have hu_d : d u.1 = 0 := hHZ p huH
      have hproj_b : πdeg p b = 0 := by
        have h0 := Submodule.projectionOnto_apply_right (hHcompl p) ⟨b, Submodule.mem_sup_left hbB⟩
        change ((Submodule.projectionOnto (H p) (B p ⊔ C p) (hHcompl p) b : H p) : 𝒜 p) = 0
        rw [h0]; rfl
      have hproj_u : πdeg p u = u := by
        have h1 := Submodule.projectionOnto_apply_left (hHcompl p) ⟨u, huH⟩
        change ((Submodule.projectionOnto (H p) (B p ⊔ C p) (hHcompl p) u : H p) : 𝒜 p) = u
        rw [h1]
      have hproj_c : πdeg p c = 0 := by
        have h0 := Submodule.projectionOnto_apply_right (hHcompl p)
          ⟨c, Submodule.mem_sup_right hcC⟩
        change ((Submodule.projectionOnto (H p) (B p ⊔ C p) (hHcompl p) c : H p) : 𝒜 p) = 0
        rw [h0]; rfl
      have hs_b : d (sdeg p b).1 = b.1 := by
        have hpr : Submodule.projectionOnto (B p) (H p ⊔ C p) (hBcompl p) b = ⟨b, hbB⟩ :=
          Submodule.projectionOnto_apply_left (hBcompl p) ⟨b, hbB⟩
        have happly := (LinearEquiv.ofBijective (dC p) (hdC_bij p)).apply_symm_apply ⟨b, hbB⟩
        have hval := congrArg (fun q : B p ↦ q.1.1) happly
        change d ((LinearEquiv.ofBijective (dC p) (hdC_bij p)).symm
          (Submodule.projectionOnto (B p) (H p ⊔ C p) (hBcompl p) b)).1.1 = b.1
        rw [hpr]
        exact hval
      have hs_u : sdeg p u = 0 := by
        have h0 := Submodule.projectionOnto_apply_right (hBcompl p) ⟨u, Submodule.mem_sup_left huH⟩
        change ((LinearEquiv.ofBijective (dC p) (hdC_bij p)).symm
          (Submodule.projectionOnto (B p) (H p ⊔ C p) (hBcompl p) u) : 𝒜 (p - 1)) = 0
        rw [h0, map_zero]; rfl
      have hs_c : sdeg p c = 0 := by
        have h0 := Submodule.projectionOnto_apply_right (hBcompl p)
          ⟨c, Submodule.mem_sup_right hcC⟩
        change ((LinearEquiv.ofBijective (dC p) (hdC_bij p)).symm
          (Submodule.projectionOnto (B p) (H p ⊔ C p) (hBcompl p) c) : 𝒜 (p - 1)) = 0
        rw [h0, map_zero]; rfl
      have hs_dc : homotopy (d c.1) = c.1 := by
        have hdc_mem : d c.1 ∈ 𝒜 (p + 1) := h.map_mem c.2
        rw [hhom_hom (p + 1) ⟨d c.1, hdc_mem⟩]
        have hdcB : (⟨d c.1, hdc_mem⟩ : 𝒜 (p + 1)) ∈ B (p + 1) := LinearMap.mem_range_self d c.1
        have hpr : Submodule.projectionOnto (B (p + 1)) (H (p + 1) ⊔ C (p + 1))
            (hBcompl (p + 1)) ⟨d c.1, hdc_mem⟩ = ⟨⟨d c.1, hdc_mem⟩, hdcB⟩ :=
          Submodule.projectionOnto_apply_left (hBcompl (p + 1)) ⟨_, hdcB⟩
        have hc' : c.1 ∈ 𝒜 (p + 1 - 1) := by rw [add_sub_cancel_right]; exact c.2
        have hcast : ∀ (q : ℤ) (hq : p = q) (x : 𝒜 p), x ∈ C p →
            (⟨x.1, hq ▸ x.2⟩ : 𝒜 q) ∈ C q := by
          rintro q rfl x hx; exact hx
        let c' : C (p + 1 - 1) :=
          ⟨⟨c.1, hc'⟩, hcast (p + 1 - 1) (add_sub_cancel_right p 1).symm c hcC⟩
        have harg : (⟨⟨d c.1, hdc_mem⟩, hdcB⟩ : B (p + 1)) = dC (p + 1) c' := by
          ext; rfl
        have hsymm := (LinearEquiv.ofBijective (dC (p + 1)) (hdC_bij (p + 1))).symm_apply_apply c'
        have hval := congrArg (fun q : C (p + 1 - 1) ↦ q.1.1) hsymm
        change ((LinearEquiv.ofBijective (dC (p + 1)) (hdC_bij (p + 1))).symm
          (Submodule.projectionOnto (B (p + 1)) (H (p + 1) ⊔ C (p + 1))
            (hBcompl (p + 1)) ⟨d c.1, hdc_mem⟩)).1.1 = c.1
        rw [hpr, harg]
        exact hval
      have hproj_sum : proj (b + u + c : 𝒜 p).1 = u.1 := by
        rw [hproj_hom p (b + u + c)]
        simp [map_add, hproj_b, hproj_u, hproj_c]
      have hd_hom_sum : d (homotopy (b + u + c : 𝒜 p).1) = b.1 := by
        rw [hhom_hom p (b + u + c)]
        simp [map_add, hs_b, hs_u, hs_c]
      have hhom_d_sum : homotopy (d (b + u + c : 𝒜 p).1) = c.1 := by
        simp only [Submodule.coe_add, map_add, hb_d, hu_d, zero_add, hs_dc]
      rw [hd_hom_sum, hhom_d_sum, hproj_sum]
      simp only [Submodule.coe_add]
      abel
  refine
    { proj := proj
      homotopy := homotopy
      proj_mem := fun {p a} ha ↦ by rw [hproj_hom p ⟨a, ha⟩]; exact (πdeg p ⟨a, ha⟩).2
      homotopy_mem := fun {p a} ha ↦ by rw [hhom_hom p ⟨a, ha⟩]; exact (sdeg p ⟨a, ha⟩).2
      d_proj := fun a ↦ by
        induction a using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | homogeneous x => exact hd_proj_hom _ x
        | add x y hx hy => simp [map_add, hx, hy]
      proj_d := fun a ↦ by
        induction a using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | homogeneous x => exact hproj_d_hom _ x
        | add x y hx hy => simp [map_add, hx, hy]
      proj_proj := fun a ↦ by
        induction a using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | homogeneous x => exact hproj_proj_hom _ x
        | add x y hx hy => simp [map_add, hx, hy]
      d_homotopy_add := fun a ↦ by
        induction a using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | homogeneous x => exact hd_hom_add_hom _ x
        | add x y hx hy =>
          simp only [map_add]
          calc d (homotopy x) + d (homotopy y) + (homotopy (d x) + homotopy (d y))
            _ = (d (homotopy x) + homotopy (d x)) + (d (homotopy y) + homotopy (d y)) := by abel
            _ = (x - proj x) + (y - proj y) := by rw [hx, hy]
            _ = x + y - (proj x + proj y) := by abel }

private noncomputable def DGContraction.toCohom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} {h : IsDGAlgebra 𝒜 d}
    (c : DGContraction h) : A →ₗ[K] h.Cohomology where
  toFun a := Ideal.Quotient.mk h.boundaries.asIdeal ⟨c.proj a, h.mem_cycles.mpr (c.d_proj a)⟩
  map_add' a b := by
    rw [← map_add]
    congr 1; ext; exact map_add c.proj a b
  map_smul' r a := by
    simp only [RingHom.id_apply]
    have hsm : Ideal.Quotient.mk h.boundaries.asIdeal
        ⟨c.proj (r • a), h.mem_cycles.mpr (c.d_proj (r • a))⟩ =
        Ideal.Quotient.mk h.boundaries.asIdeal
          (r • (⟨c.proj a, h.mem_cycles.mpr (c.d_proj a)⟩ : h.cycles)) := by
      congr 1; ext; exact map_smul c.proj r a
    rw [hsm]
    exact map_smul (Ideal.Quotient.mkₐ K h.boundaries.asIdeal) r _

private noncomputable def liftCohomLinear {K A M : Type*} [CommRing K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A}
    (h : IsDGAlgebra 𝒜 d) (f : A →ₗ[K] M) (hf : ∀ a : A, f (d a) = 0) :
    h.Cohomology →ₗ[K] M :=
  let g : h.Cohomology →+ M :=
    QuotientAddGroup.lift h.boundaries.asIdeal.toAddSubgroup
      (f.comp h.cycles.toSubmodule.subtype).toAddMonoidHom fun z hz ↦ by
        obtain ⟨a, ha⟩ := h.mem_boundaries.mp (TwoSidedIdeal.mem_asIdeal.mp hz)
        change f z.1 = 0
        rw [← ha, hf]
  { toFun := g
    map_add' := g.map_add
    map_smul' := fun r x ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hsm : r • Ideal.Quotient.mk h.boundaries.asIdeal z =
          Ideal.Quotient.mk h.boundaries.asIdeal (r • z) :=
        (map_smul (Ideal.Quotient.mkₐ K h.boundaries.asIdeal) r z).symm
      rw [hsm, RingHom.id_apply]
      change f (r • z.1) = r • f z.1
      exact map_smul f r z.1 }

private theorem liftCohomLinear_mk {K A M : Type*} [CommRing K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A}
    (h : IsDGAlgebra 𝒜 d) (f : A →ₗ[K] M) (hf : ∀ a : A, f (d a) = 0) (z : h.cycles) :
    liftCohomLinear h f hf (Ideal.Quotient.mk h.boundaries.asIdeal z) = f z.1 :=
  rfl

private noncomputable def DGContraction.ofCohom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} {h : IsDGAlgebra 𝒜 d}
    (c : DGContraction h) : h.Cohomology →ₗ[K] A :=
  liftCohomLinear h c.proj c.proj_d

private theorem DGContraction.ofCohom_mk {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} {h : IsDGAlgebra 𝒜 d}
    (c : DGContraction h) (z : h.cycles) :
    c.ofCohom (Ideal.Quotient.mk h.boundaries.asIdeal z) = c.proj z.1 :=
  rfl

private theorem DGContraction.toCohom_ofCohom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} {h : IsDGAlgebra 𝒜 d}
    (c : DGContraction h) (x : h.Cohomology) : c.toCohom (c.ofCohom x) = x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [c.ofCohom_mk]
  change Ideal.Quotient.mk h.boundaries.asIdeal
      ⟨c.proj (c.proj z.1), h.mem_cycles.mpr (c.d_proj _)⟩ =
    Ideal.Quotient.mk h.boundaries.asIdeal z
  rw [← sub_eq_zero, ← map_sub, h.quotientMk_eq_zero_iff, h.mem_boundaries]
  refine ⟨-c.homotopy z.1, ?_⟩
  have hdz : d z.1 = 0 := h.mem_cycles.mp z.2
  have hsub := c.d_homotopy_add z.1
  rw [hdz, map_zero, add_zero] at hsub
  simp only [Subalgebra.coe_sub, c.proj_proj, map_neg, hsub, neg_sub]

private theorem DGContraction.ofCohom_toCohom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} {h : IsDGAlgebra 𝒜 d}
    (c : DGContraction h) (a : A) : c.ofCohom (c.toCohom a) = c.proj a := by
  change c.ofCohom (Ideal.Quotient.mk h.boundaries.asIdeal ⟨c.proj a, _⟩) = c.proj a
  rw [c.ofCohom_mk, c.proj_proj]

private theorem DGContraction.toCohom_d {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} {h : IsDGAlgebra 𝒜 d}
    (c : DGContraction h) (a : A) : c.toCohom (d a) = 0 := by
  change Ideal.Quotient.mk h.boundaries.asIdeal ⟨c.proj (d a), _⟩ = 0
  rw [h.quotientMk_eq_zero_iff, h.mem_boundaries]
  exact ⟨0, by simp [c.proj_d]⟩

private theorem DGContraction.d_ofCohom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} {h : IsDGAlgebra 𝒜 d}
    (c : DGContraction h) (x : h.Cohomology) : d (c.ofCohom x) = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [c.ofCohom_mk]
  exact c.d_proj z.1

private theorem DGContraction.toCohom_mem {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} {h : IsDGAlgebra 𝒜 d}
    (c : DGContraction h) {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) :
    c.toCohom a ∈ h.cohomologyGrading p :=
  h.mem_cohomologyGrading.mpr ⟨⟨c.proj a, h.mem_cycles.mpr (c.d_proj a)⟩, c.proj_mem ha, rfl⟩

private theorem DGContraction.ofCohom_mem {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} {h : IsDGAlgebra 𝒜 d}
    (c : DGContraction h) {p : ℤ} {x : h.Cohomology} (hx : x ∈ h.cohomologyGrading p) :
    c.ofCohom x ∈ 𝒜 p := by
  obtain ⟨z, hz, rfl⟩ := h.mem_cohomologyGrading.mp hx
  rw [c.ofCohom_mk]
  exact c.proj_mem hz

private noncomputable def dgTensorIncBase {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    (hA.cohomologyGrading ᵍ⊗[K] hB.cohomologyGrading) →ₗ[K] (𝒜 ᵍ⊗[K] ℬ) :=
  (GradedTensorProduct.of K 𝒜 ℬ).toLinearMap.comp
    ((TensorProduct.map (dgContraction hA).ofCohom (dgContraction hB).ofCohom).comp
      (GradedTensorProduct.of K hA.cohomologyGrading hB.cohomologyGrading).symm.toLinearMap)

private theorem dgTensorIncBase_tmul {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (x : hA.Cohomology) (y : hB.Cohomology) :
    dgTensorIncBase hA hB (x ᵍ⊗ₜ[K] y) =
      (dgContraction hA).ofCohom x ᵍ⊗ₜ[K] (dgContraction hB).ofCohom y := by
  simp [dgTensorIncBase, GradedTensorProduct.tmul]

private theorem dgTensorDifferential_incBase {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    (z : hA.cohomologyGrading ᵍ⊗[K] hB.cohomologyGrading) :
    dgTensorDifferential 𝒜 ℬ dA dB (dgTensorIncBase hA hB z) = 0 := by
  have key : (dgTensorDifferential 𝒜 ℬ dA dB).comp (dgTensorIncBase hA hB) = 0 := by
    refine gradedTensor_linearMap_ext hA.cohomologyGrading hB.cohomologyGrading
      fun p _ x hx y _ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, dgTensorIncBase_tmul]
    rw [dgTensorDifferential_tmul_of_mem ((dgContraction hA).ofCohom_mem hx),
      (dgContraction hA).d_ofCohom, (dgContraction hB).d_ofCohom]
    simp
  exact LinearMap.congr_fun key z

private noncomputable def dgTensorProjBase {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    (𝒜 ᵍ⊗[K] ℬ) →ₗ[K] (hA.cohomologyGrading ᵍ⊗[K] hB.cohomologyGrading) :=
  (GradedTensorProduct.of K hA.cohomologyGrading hB.cohomologyGrading).toLinearMap.comp
    ((TensorProduct.map (dgContraction hA).toCohom (dgContraction hB).toCohom).comp
      (GradedTensorProduct.of K 𝒜 ℬ).symm.toLinearMap)

private theorem dgTensorProjBase_tmul {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (a : A) (b : B) :
    dgTensorProjBase hA hB (a ᵍ⊗ₜ[K] b) =
      (dgContraction hA).toCohom a ᵍ⊗ₜ[K] (dgContraction hB).toCohom b := by
  simp [dgTensorProjBase, GradedTensorProduct.tmul]

private theorem dgTensorProjBase_d {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (u : 𝒜 ᵍ⊗[K] ℬ) :
    dgTensorProjBase hA hB (dgTensorDifferential 𝒜 ℬ dA dB u) = 0 := by
  have key : (dgTensorProjBase hA hB).comp (dgTensorDifferential 𝒜 ℬ dA dB) = 0 := by
    refine gradedTensor_linearMap_ext 𝒜 ℬ fun p _ a ha b _ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [dgTensorDifferential_tmul_of_mem ha, map_add, map_zsmul_unit, dgTensorProjBase_tmul,
      dgTensorProjBase_tmul, (dgContraction hA).toCohom_d, (dgContraction hB).toCohom_d]
    simp
  exact LinearMap.congr_fun key u

private noncomputable def dgTensorKunnethFwd {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    (hA.cohomologyGrading ᵍ⊗[K] hB.cohomologyGrading) →ₗ[K]
      (isDGAlgebra_gradedTensorGrading hA hB).Cohomology :=
  (Ideal.Quotient.mkₐ K (isDGAlgebra_gradedTensorGrading hA hB).boundaries.asIdeal).toLinearMap.comp
    ((dgTensorIncBase hA hB).codRestrict
      (isDGAlgebra_gradedTensorGrading hA hB).cycles.toSubmodule
      fun z ↦ (isDGAlgebra_gradedTensorGrading hA hB).mem_cycles.mpr
        (dgTensorDifferential_incBase hA hB z))

private noncomputable def dgTensorKunnethBwd {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    (isDGAlgebra_gradedTensorGrading hA hB).Cohomology →ₗ[K]
      (hA.cohomologyGrading ᵍ⊗[K] hB.cohomologyGrading) :=
  liftCohomLinear (isDGAlgebra_gradedTensorGrading hA hB)
    (dgTensorProjBase hA hB) (dgTensorProjBase_d hA hB)

private theorem dgTensorKunnethFwd_comp_bwd {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    (dgTensorKunnethFwd hA hB).comp (dgTensorKunnethBwd hA hB) = LinearMap.id := by
  let cA := dgContraction hA
  let cB := dgContraction hB
  let hT := isDGAlgebra_gradedTensorGrading hA hB
  let dT := dgTensorDifferential 𝒜 ℬ dA dB
  let S : (𝒜 ᵍ⊗[K] ℬ) →ₗ[K] (𝒜 ᵍ⊗[K] ℬ) :=
    (GradedTensorProduct.of K 𝒜 ℬ).toLinearMap.comp
      ((TensorProduct.map cA.homotopy LinearMap.id +
        TensorProduct.map ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 ∘ₗ cA.proj)
          cB.homotopy).comp
        (GradedTensorProduct.of K 𝒜 ℬ).symm.toLinearMap)
  have hS_tmul : ∀ {p : ℤ} {a : A} (_ : a ∈ 𝒜 p) (b : B),
      S (a ᵍ⊗ₜ[K] b) = cA.homotopy a ᵍ⊗ₜ[K] b +
        p.negOnePow • (cA.proj a ᵍ⊗ₜ[K] cB.homotopy b : 𝒜 ᵍ⊗[K] ℬ) := by
    intro p a ha b
    simp only [S, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
      GradedTensorProduct.tmul, LinearEquiv.symm_apply_apply, map_add, TensorProduct.map_tmul,
      LinearMap.id_apply]
    congr 1
    rw [(InternalGrading.ofDecomposition 𝒜).koszulTwist_apply_of_mem
        (by simpa only [InternalGrading.ofDecomposition_piece] using cA.proj_mem ha) 1,
      one_mul, ← map_zsmul_unit, Units.smul_def,
      ← Int.cast_smul_eq_zsmul K, TensorProduct.smul_tmul']
  have hhomotopy : ∀ u : 𝒜 ᵍ⊗[K] ℬ,
      dT (S u) + S (dT u) = u - dgTensorIncBase hA hB (dgTensorProjBase hA hB u) := fun u ↦ by
    have key : dT.comp S + S.comp dT =
        LinearMap.id - (dgTensorIncBase hA hB).comp (dgTensorProjBase hA hB) := by
      refine gradedTensor_linearMap_ext 𝒜 ℬ fun p _ a ha b _ ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, dgTensorProjBase_tmul, dgTensorIncBase_tmul]
      rw [(dgContraction hA).ofCohom_toCohom, (dgContraction hB).ofCohom_toCohom,
        hS_tmul ha, dgTensorDifferential_tmul_of_mem ha, map_add, map_zsmul_unit,
        map_add, map_zsmul_unit,
        dgTensorDifferential_tmul_of_mem (cA.homotopy_mem ha),
        dgTensorDifferential_tmul_of_mem (cA.proj_mem ha),
        hS_tmul (hA.map_mem ha), hS_tmul ha,
        cA.d_proj, cA.proj_d, gradedTensor_zero_tmul, zero_add,
        smul_zero, add_zero]
      have hsign1 : (p - 1).negOnePow = -p.negOnePow := by
        rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, mul_neg_one]
      have hsign2 : p.negOnePow * p.negOnePow = 1 := Int.units_mul_self p.negOnePow
      rw [hsign1, smul_smul, hsign2, one_smul, smul_add, smul_smul, hsign2, one_smul,
        Units.neg_smul]
      have hA_eq := cA.d_homotopy_add a
      have hB_eq := cB.d_homotopy_add b
      have h1 : (dA (cA.homotopy a) ᵍ⊗ₜ[K] b : 𝒜 ᵍ⊗[K] ℬ) + cA.homotopy (dA a) ᵍ⊗ₜ[K] b =
          (a ᵍ⊗ₜ[K] b : 𝒜 ᵍ⊗[K] ℬ) - cA.proj a ᵍ⊗ₜ[K] b := by
        rw [← gradedTensor_add_tmul, hA_eq, sub_eq_add_neg, gradedTensor_add_tmul]
        simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul, sub_eq_add_neg]
      have h2 : (cA.proj a ᵍ⊗ₜ[K] dB (cB.homotopy b) : 𝒜 ᵍ⊗[K] ℬ) +
            cA.proj a ᵍ⊗ₜ[K] cB.homotopy (dB b) =
          (cA.proj a ᵍ⊗ₜ[K] b : 𝒜 ᵍ⊗[K] ℬ) - cA.proj a ᵍ⊗ₜ[K] cB.proj b := by
        rw [← gradedTensor_tmul_add, hB_eq, sub_eq_add_neg, gradedTensor_tmul_add]
        simp [GradedTensorProduct.tmul, TensorProduct.tmul_neg, sub_eq_add_neg]
      let t1 : 𝒜 ᵍ⊗[K] ℬ := dA (cA.homotopy a) ᵍ⊗ₜ[K] b
      let t2 : 𝒜 ᵍ⊗[K] ℬ := p.negOnePow • (cA.homotopy a ᵍ⊗ₜ[K] dB b : 𝒜 ᵍ⊗[K] ℬ)
      let t3 : 𝒜 ᵍ⊗[K] ℬ := cA.proj a ᵍ⊗ₜ[K] dB (cB.homotopy b)
      let t4 : 𝒜 ᵍ⊗[K] ℬ := cA.homotopy (dA a) ᵍ⊗ₜ[K] b
      let t5 : 𝒜 ᵍ⊗[K] ℬ := cA.proj a ᵍ⊗ₜ[K] cB.homotopy (dB b)
      change (t1 + -t2) + t3 + (t4 + (t2 + t5)) =
        (a ᵍ⊗ₜ[K] b : 𝒜 ᵍ⊗[K] ℬ) - cA.proj a ᵍ⊗ₜ[K] cB.proj b
      calc (t1 + -t2) + t3 + (t4 + (t2 + t5))
        _ = (t1 + t4) + (t3 + t5) := by abel
        _ = ((a ᵍ⊗ₜ[K] b : 𝒜 ᵍ⊗[K] ℬ) - cA.proj a ᵍ⊗ₜ[K] b) +
            ((cA.proj a ᵍ⊗ₜ[K] b : 𝒜 ᵍ⊗[K] ℬ) - cA.proj a ᵍ⊗ₜ[K] cB.proj b) := by rw [h1, h2]
        _ = (a ᵍ⊗ₜ[K] b : 𝒜 ᵍ⊗[K] ℬ) - cA.proj a ᵍ⊗ₜ[K] cB.proj b := by abel
    exact LinearMap.congr_fun key u
  apply LinearMap.ext; intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  change Ideal.Quotient.mk hT.boundaries.asIdeal
      ⟨dgTensorIncBase hA hB (dgTensorProjBase hA hB z.1), _⟩ =
    Ideal.Quotient.mk hT.boundaries.asIdeal z
  rw [← sub_eq_zero, ← map_sub, hT.quotientMk_eq_zero_iff, hT.mem_boundaries]
  refine ⟨-S z.1, ?_⟩
  have hdz : dT z.1 = 0 := hT.mem_cycles.mp z.2
  have hsub := hhomotopy z.1
  rw [hdz, map_zero, add_zero] at hsub
  change dT (-S z.1) = dgTensorIncBase hA hB (dgTensorProjBase hA hB z.1) - z.1
  rw [map_neg, hsub, neg_sub]

private theorem dgTensorKunnethBwd_comp_fwd {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    (dgTensorKunnethBwd hA hB).comp (dgTensorKunnethFwd hA hB) = LinearMap.id := by
  refine gradedTensor_linearMap_ext hA.cohomologyGrading hB.cohomologyGrading
    fun p _ x _ y _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  change dgTensorProjBase hA hB (dgTensorIncBase hA hB (x ᵍ⊗ₜ[K] y)) = x ᵍ⊗ₜ[K] y
  rw [dgTensorIncBase_tmul, dgTensorProjBase_tmul,
    (dgContraction hA).toCohom_ofCohom, (dgContraction hB).toCohom_ofCohom]

private noncomputable def dgTensorKunnethEquiv {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    (hA.cohomologyGrading ᵍ⊗[K] hB.cohomologyGrading) ≃ₗ[K]
      (isDGAlgebra_gradedTensorGrading hA hB).Cohomology :=
  LinearEquiv.ofLinearMap (dgTensorKunnethFwd hA hB) (dgTensorKunnethBwd hA hB)
    (dgTensorKunnethFwd_comp_bwd hA hB) (dgTensorKunnethBwd_comp_fwd hA hB)

private theorem dgTensorKunnethEquiv_map_mem {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) {n : ℤ}
    {x : hA.cohomologyGrading ᵍ⊗[K] hB.cohomologyGrading}
    (hx : x ∈ gradedTensorGrading hA.cohomologyGrading hB.cohomologyGrading n) :
    dgTensorKunnethEquiv hA hB x ∈ (isDGAlgebra_gradedTensorGrading hA hB).cohomologyGrading n := by
  let hT := isDGAlgebra_gradedTensorGrading hA hB
  refine gradedTensorGrading_le_of_add_eq hA.cohomologyGrading hB.cohomologyGrading
    (C := (hT.cohomologyGrading n).comap (dgTensorKunnethFwd hA hB))
    (fun p q hpq a ha b hb ↦ ?_) hx
  rw [Submodule.mem_comap]
  refine hT.mem_cohomologyGrading.mpr ?_
  have hcyc : (dgContraction hA).ofCohom a ᵍ⊗ₜ[K] (dgContraction hB).ofCohom b ∈ hT.cycles := by
    rw [hT.mem_cycles,
      dgTensorDifferential_tmul_of_mem ((dgContraction hA).ofCohom_mem ha),
      (dgContraction hA).d_ofCohom, (dgContraction hB).d_ofCohom]
    simp
  refine ⟨⟨(dgContraction hA).ofCohom a ᵍ⊗ₜ[K] (dgContraction hB).ofCohom b, hcyc⟩, ?_, ?_⟩
  · rw [← hpq]
    exact tmul_mem_gradedTensorGrading 𝒜 ℬ
      ((dgContraction hA).ofCohom_mem ha) ((dgContraction hB).ofCohom_mem hb)
  · change Ideal.Quotient.mk hT.boundaries.asIdeal
        ⟨(dgContraction hA).ofCohom a ᵍ⊗ₜ[K] (dgContraction hB).ofCohom b, hcyc⟩ =
      Ideal.Quotient.mk hT.boundaries.asIdeal
        ⟨dgTensorIncBase hA hB (a ᵍ⊗ₜ[K] b), hT.mem_cycles.mpr (dgTensorDifferential_incBase _ _ _)⟩
    exact congrArg (Ideal.Quotient.mk hT.boundaries.asIdeal)
      (Subtype.ext (dgTensorIncBase_tmul hA hB a b).symm)

private theorem dgTensorKunnethEquiv_symm_map_mem {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) {n : ℤ}
    {y : (isDGAlgebra_gradedTensorGrading hA hB).Cohomology}
    (hy : y ∈ (isDGAlgebra_gradedTensorGrading hA hB).cohomologyGrading n) :
    (dgTensorKunnethEquiv hA hB).symm y ∈
      gradedTensorGrading hA.cohomologyGrading hB.cohomologyGrading n := by
  obtain ⟨z, hz, rfl⟩ := (isDGAlgebra_gradedTensorGrading hA hB).mem_cohomologyGrading.mp hy
  change dgTensorProjBase hA hB z.1 ∈
    gradedTensorGrading hA.cohomologyGrading hB.cohomologyGrading n
  refine gradedTensorGrading_le_of_add_eq 𝒜 ℬ
    (C := (gradedTensorGrading hA.cohomologyGrading hB.cohomologyGrading n).comap
      (dgTensorProjBase hA hB)) (fun p q hpq a ha b hb ↦ ?_) hz
  rw [Submodule.mem_comap, ← hpq, dgTensorProjBase_tmul]
  exact tmul_mem_gradedTensorGrading hA.cohomologyGrading hB.cohomologyGrading
    ((dgContraction hA).toCohom_mem ha) ((dgContraction hB).toCohom_mem hb)

/-- **Künneth isomorphism for DG algebras over a field `K` (degree `n : ℤ`):** the degree-`n`
cohomology of the Koszul graded tensor product `(𝒜 ᵍ⊗[K] ℬ, dgTensorDifferential)` is `K`-linearly
equivalent to the degree-`n` piece of `hA.cohomologyGrading ᵍ⊗[K] hB.cohomologyGrading`. -/
noncomputable def cohomologyGradingGradedTensorLinearEquiv {K A B : Type*} [Field K]
    [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (n : ℤ) :
    gradedTensorGrading hA.cohomologyGrading hB.cohomologyGrading n ≃ₗ[K]
      (isDGAlgebra_gradedTensorGrading hA hB).cohomologyGrading n :=
  LinearEquiv.ofLinearMap
    (((dgTensorKunnethEquiv hA hB).toLinearMap.comp (Submodule.subtype _)).codRestrict _
      fun x ↦ dgTensorKunnethEquiv_map_mem hA hB x.2)
    (((dgTensorKunnethEquiv hA hB).symm.toLinearMap.comp (Submodule.subtype _)).codRestrict _
      fun y ↦ dgTensorKunnethEquiv_symm_map_mem hA hB y.2)
    (by ext y; exact (dgTensorKunnethEquiv hA hB).apply_symm_apply y.1)
    (by ext x; exact (dgTensorKunnethEquiv hA hB).symm_apply_apply x.1)

/-- If two `ℤ`-graded algebras vanish in negative degrees, then the degree-`n` piece of their
graded tensor product is `K`-linearly equivalent to `GradedTensor K (fun p ↦ 𝒞 p) (fun q ↦ 𝒟 q) n`.
-/
noncomputable def gradedTensorGradingNatLinearEquiv {K C D : Type*} [Field K]
    [Ring C] [Ring D] [Algebra K C] [Algebra K D]
    (𝒞 : ℤ → Submodule K C) (𝒟 : ℤ → Submodule K D) [GradedAlgebra 𝒞] [GradedAlgebra 𝒟]
    (hCneg : ∀ p : ℤ, p < 0 → 𝒞 p = ⊥) (hDneg : ∀ q : ℤ, q < 0 → 𝒟 q = ⊥) (n : ℕ) :
    GradedTensor K (fun p : ℕ ↦ 𝒞 (p : ℤ)) (fun q : ℕ ↦ 𝒟 (q : ℤ)) n ≃ₗ[K]
      gradedTensorGrading 𝒞 𝒟 (n : ℤ) := by
  let V : Fin (n + 1) → Type _ := fun i ↦ 𝒞 (i.1 : ℤ) ⊗[K] 𝒟 ((n - i.1 : ℕ) : ℤ)
  let fwd : (⨁ p : Fin (n + 1), V p) →ₗ[K] gradedTensorGrading 𝒞 𝒟 (n : ℤ) :=
    DirectSum.toModule K (Fin (n + 1)) (gradedTensorGrading 𝒞 𝒟 (n : ℤ)) fun p ↦
      (TensorProduct.lift
        { toFun := fun x ↦
            { toFun := fun y ↦
                ⟨(x : C) ᵍ⊗ₜ[K] (y : D), by
                  have hdeg : (p.1 : ℤ) + ((n - p.1 : ℕ) : ℤ) = (n : ℤ) := by omega
                  rw [← hdeg]
                  exact tmul_mem_gradedTensorGrading 𝒞 𝒟 x.2 y.2⟩
              map_add' := fun y₁ y₂ ↦ Subtype.ext (gradedTensor_tmul_add _ _ _ _ _)
              map_smul' := fun r y ↦ Subtype.ext (gradedTensor_tmul_smul _ _ r _ _) }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦
            Subtype.ext (gradedTensor_add_tmul _ _ _ _ _)
          map_smul' := fun r x ↦ LinearMap.ext fun y ↦
            Subtype.ext (gradedTensor_smul_tmul _ _ r _ _) })
  let bwdPiece (p : Fin (n + 1)) : (𝒞 ᵍ⊗[K] 𝒟) →ₗ[K] V p :=
    (TensorProduct.map
      ((DirectSum.component K ℤ (fun i ↦ 𝒞 i) (p.1 : ℤ)).comp
        (DirectSum.decomposeLinearEquiv 𝒞).toLinearMap)
      ((DirectSum.component K ℤ (fun j ↦ 𝒟 j) ((n - p.1 : ℕ) : ℤ)).comp
        (DirectSum.decomposeLinearEquiv 𝒟).toLinearMap)).comp
      (GradedTensorProduct.of K 𝒞 𝒟).symm.toLinearMap
  let bwdAll : (𝒞 ᵍ⊗[K] 𝒟) →ₗ[K] (⨁ p : Fin (n + 1), V p) :=
    ∑ p : Fin (n + 1), (DirectSum.lof K (Fin (n + 1)) V p).comp (bwdPiece p)
  let bwd : gradedTensorGrading 𝒞 𝒟 (n : ℤ) →ₗ[K] (⨁ p : Fin (n + 1), V p) :=
    bwdAll.comp (Submodule.subtype _)
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; rintro ⟨z, hz⟩
    apply Subtype.ext
    let F : (𝒞 ᵍ⊗[K] 𝒟) →ₗ[K] (𝒞 ᵍ⊗[K] 𝒟) := (Submodule.subtype _).comp (fwd.comp bwdAll)
    change F z = z
    have hle : gradedTensorGrading 𝒞 𝒟 (n : ℤ) ≤ LinearMap.ker (F - LinearMap.id) := by
      refine gradedTensorGrading_le_of_add_eq 𝒞 𝒟 fun p q hpq c hc d hd ↦ ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      by_cases hp0 : p < 0
      · have hc0 : c = 0 := by
          have hbot : c ∈ (⊥ : Submodule K C) := hCneg p hp0 ▸ hc
          simpa using hbot
        subst hc0; rw [gradedTensor_zero_tmul, map_zero]
      · by_cases hq0 : q < 0
        · have hd0 : d = 0 := by
            have hbot : d ∈ (⊥ : Submodule K D) := hDneg q hq0 ▸ hd
            simpa using hbot
          subst hd0; rw [gradedTensor_tmul_zero, map_zero]
        · have hp_nat : p.toNat < n + 1 := by omega
          let idx : Fin (n + 1) := ⟨p.toNat, hp_nat⟩
          have hp_eq : (idx.1 : ℤ) = p := Int.toNat_of_nonneg (not_lt.mp hp0)
          have hq_eq : ((n - idx.1 : ℕ) : ℤ) = q := by omega
          have hF : F (c ᵍ⊗ₜ[K] d) = ∑ i : Fin (n + 1),
              (fwd (DirectSum.lof K (Fin (n + 1)) V i (bwdPiece i (c ᵍ⊗ₜ[K] d))) : 𝒞 ᵍ⊗[K] 𝒟) := by
            simp only [F, bwdAll, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
              Submodule.subtype_apply]
          rw [hF, Finset.sum_eq_single idx]
          · have hdecC : DirectSum.decompose 𝒞 c (idx.1 : ℤ) = ⟨c, hp_eq.symm ▸ hc⟩ :=
              Subtype.ext (DirectSum.decompose_of_mem_same 𝒞 (hp_eq.symm ▸ hc))
            have hdecD : DirectSum.decompose 𝒟 d ((n - idx.1 : ℕ) : ℤ) =
                ⟨d, hq_eq.symm ▸ hd⟩ :=
              Subtype.ext (DirectSum.decompose_of_mem_same 𝒟 (hq_eq.symm ▸ hd))
            have hbwd : bwdPiece idx (c ᵍ⊗ₜ[K] d) =
                (⟨c, hp_eq.symm ▸ hc⟩ : 𝒞 (idx.1 : ℤ)) ⊗ₜ[K]
                  (⟨d, hq_eq.symm ▸ hd⟩ : 𝒟 ((n - idx.1 : ℕ) : ℤ)) := by
              simp only [bwdPiece, LinearMap.comp_apply, LinearEquiv.coe_coe,
                GradedTensorProduct.tmul, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
                DirectSum.decomposeLinearEquiv_apply]
              change DirectSum.decompose 𝒞 c (idx.1 : ℤ) ⊗ₜ[K]
                  DirectSum.decompose 𝒟 d ((n - idx.1 : ℕ) : ℤ) = _
              rw [hdecC, hdecD]
            rw [hbwd]
            simp only [fwd, DirectSum.toModule_lof]
            rw [TensorProduct.lift.tmul]
            rfl
          · intro i _ hi
            have hine : (i.1 : ℤ) ≠ p := by intro h; apply hi; ext; omega
            have hdecC : DirectSum.decompose 𝒞 c (i.1 : ℤ) = 0 :=
              Subtype.ext (DirectSum.decompose_of_mem_ne 𝒞 hc hine.symm)
            have hbwd0 : bwdPiece i (c ᵍ⊗ₜ[K] d) = 0 := by
              simp only [bwdPiece, LinearMap.comp_apply, LinearEquiv.coe_coe,
                GradedTensorProduct.tmul, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
                DirectSum.decomposeLinearEquiv_apply]
              change DirectSum.decompose 𝒞 c (i.1 : ℤ) ⊗ₜ[K]
                  DirectSum.decompose 𝒟 d ((n - i.1 : ℕ) : ℤ) = 0
              rw [hdecC, TensorProduct.zero_tmul]
            rw [hbwd0, map_zero, map_zero, ZeroMemClass.coe_zero]
          · intro h; exact absurd (Finset.mem_univ idx) h
    exact sub_eq_zero.mp (hle hz)
  · refine DirectSum.linearMap_ext K fun p ↦ TensorProduct.ext (LinearMap.ext fun x ↦
      LinearMap.ext fun y ↦ ?_)
    change bwd (fwd (DirectSum.lof K (Fin (n + 1)) V p (x ⊗ₜ[K] y))) =
      DirectSum.lof K (Fin (n + 1)) V p (x ⊗ₜ[K] y)
    have hfwd : fwd (DirectSum.lof K (Fin (n + 1)) V p (x ⊗ₜ[K] y)) =
        ⟨(x : C) ᵍ⊗ₜ[K] (y : D), by
          have hdeg : (p.1 : ℤ) + ((n - p.1 : ℕ) : ℤ) = (n : ℤ) := by omega
          rw [← hdeg]; exact tmul_mem_gradedTensorGrading 𝒞 𝒟 x.2 y.2⟩ := by
      simp only [fwd, DirectSum.toModule_lof]
      rw [TensorProduct.lift.tmul]
      rfl
    rw [hfwd]
    simp only [bwd, bwdAll, LinearMap.comp_apply, LinearMap.sum_apply, Submodule.subtype_apply]
    rw [Finset.sum_eq_single p]
    · have hdecC : DirectSum.decompose 𝒞 x.1 (p.1 : ℤ) = x :=
        Subtype.ext (DirectSum.decompose_of_mem_same 𝒞 x.2)
      have hdecD : DirectSum.decompose 𝒟 y.1 ((n - p.1 : ℕ) : ℤ) = y :=
        Subtype.ext (DirectSum.decompose_of_mem_same 𝒟 y.2)
      have hbwd : bwdPiece p ((x : C) ᵍ⊗ₜ[K] (y : D)) = x ⊗ₜ[K] y := by
        simp only [bwdPiece, LinearMap.comp_apply, LinearEquiv.coe_coe,
          GradedTensorProduct.tmul, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
          DirectSum.decomposeLinearEquiv_apply]
        change DirectSum.decompose 𝒞 x.1 (p.1 : ℤ) ⊗ₜ[K]
            DirectSum.decompose 𝒟 y.1 ((n - p.1 : ℕ) : ℤ) = x ⊗ₜ[K] y
        rw [hdecC, hdecD]
      rw [hbwd]
    · intro i _ hip
      have hine : (p.1 : ℤ) ≠ (i.1 : ℤ) := by intro h; apply hip; ext; omega
      have hdecC : DirectSum.decompose 𝒞 x.1 (i.1 : ℤ) = 0 :=
        Subtype.ext (DirectSum.decompose_of_mem_ne 𝒞 x.2 hine)
      have hbwd0 : bwdPiece i ((x : C) ᵍ⊗ₜ[K] (y : D)) = 0 := by
        simp only [bwdPiece, LinearMap.comp_apply, LinearEquiv.coe_coe,
          GradedTensorProduct.tmul, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
          DirectSum.decomposeLinearEquiv_apply]
        change DirectSum.decompose 𝒞 x.1 (i.1 : ℤ) ⊗ₜ[K]
            DirectSum.decompose 𝒟 y.1 ((n - i.1 : ℕ) : ℤ) = 0
        rw [hdecC, TensorProduct.zero_tmul]
      rw [hbwd0, map_zero]
    · intro h; exact absurd (Finset.mem_univ p) h

/-- If both `hA` and `hB` have cohomology concentrated in non-negative degrees, then so does
`isDGAlgebra_gradedTensorGrading hA hB`. -/
theorem cohomologyGrading_gradedTensor_eq_bot_of_neg {K A B : Type*} [Field K]
    [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    (hAneg : ∀ p : ℤ, p < 0 → hA.cohomologyGrading p = ⊥)
    (hBneg : ∀ q : ℤ, q < 0 → hB.cohomologyGrading q = ⊥) {n : ℤ} (hn : n < 0) :
    (isDGAlgebra_gradedTensorGrading hA hB).cohomologyGrading n = ⊥ := by
  have hgt : gradedTensorGrading hA.cohomologyGrading hB.cohomologyGrading n = ⊥ := by
    rw [eq_bot_iff]
    refine gradedTensorGrading_le_of_add_eq hA.cohomologyGrading hB.cohomologyGrading
      fun p q hpq a ha b hb ↦ ?_
    by_cases hp : p < 0
    · have ha0 : a = 0 := by
        have hbot : a ∈ (⊥ : Submodule K hA.Cohomology) := hAneg p hp ▸ ha
        simpa using hbot
      subst ha0; simp
    · have hq : q < 0 := by omega
      have hb0 : b = 0 := by
        have hbot : b ∈ (⊥ : Submodule K hB.Cohomology) := hBneg q hq ▸ hb
        simpa using hbot
      subst hb0; simp
  rw [Submodule.eq_bot_iff]
  intro y hy
  let hx := (cohomologyGradingGradedTensorLinearEquiv hA hB n).symm ⟨y, hy⟩
  have hx0 : hx = 0 := by
    apply Subtype.ext
    have hbot : hx.1 ∈ (⊥ : Submodule K (hA.cohomologyGrading ᵍ⊗[K] hB.cohomologyGrading)) :=
      hgt ▸ hx.2
    simpa using hbot
  have hy0 : (⟨y, hy⟩ : (isDGAlgebra_gradedTensorGrading hA hB).cohomologyGrading n) = 0 := by
    have happ := (cohomologyGradingGradedTensorLinearEquiv hA hB n).apply_symm_apply ⟨y, hy⟩
    change (cohomologyGradingGradedTensorLinearEquiv hA hB n) hx = ⟨y, hy⟩ at happ
    rw [hx0, map_zero] at happ
    exact happ.symm
  exact congrArg Subtype.val hy0

/-- **Künneth theorem for finite graded cohomology dimension of a graded tensor product of DG
algebras over a field `K`.** -/
theorem hasFiniteGradedDim_cohomology_gradedTensor {K A B : Type*} [Field K]
    [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    (hAneg : ∀ p : ℤ, p < 0 → hA.cohomologyGrading p = ⊥)
    (hBneg : ∀ q : ℤ, q < 0 → hB.cohomologyGrading q = ⊥)
    (hAfin : HasFiniteGradedDim K (fun n : ℕ ↦ hA.cohomologyGrading (n : ℤ)))
    (hBfin : HasFiniteGradedDim K (fun n : ℕ ↦ hB.cohomologyGrading (n : ℤ))) :
    HasFiniteGradedDim K
      (fun n : ℕ ↦ (isDGAlgebra_gradedTensorGrading hA hB).cohomologyGrading (n : ℤ)) := by
  refine (HasFiniteGradedDim.congr fun n ↦
    (gradedTensorGradingNatLinearEquiv hA.cohomologyGrading hB.cohomologyGrading hAneg hBneg n
      ≪≫ₗ cohomologyGradingGradedTensorLinearEquiv hA hB (n : ℤ))).mp ?_
  exact hAfin.gradedTensor hBfin

/-- Multiplicativity of the cohomological Hilbert–Poincaré polynomial under graded tensor products
of DG algebras over a field `K`. -/
theorem hilbertPoincarePoly_cohomology_gradedTensor {K A B : Type*} [Field K]
    [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    (hAneg : ∀ p : ℤ, p < 0 → hA.cohomologyGrading p = ⊥)
    (hBneg : ∀ q : ℤ, q < 0 → hB.cohomologyGrading q = ⊥)
    (hAfin : HasFiniteGradedDim K (fun n : ℕ ↦ hA.cohomologyGrading (n : ℤ)))
    (hBfin : HasFiniteGradedDim K (fun n : ℕ ↦ hB.cohomologyGrading (n : ℤ))) :
    hilbertPoincarePoly K
        (fun n : ℕ ↦ (isDGAlgebra_gradedTensorGrading hA hB).cohomologyGrading (n : ℤ)) =
      hilbertPoincarePoly K (fun n : ℕ ↦ hA.cohomologyGrading (n : ℤ)) *
        hilbertPoincarePoly K (fun n : ℕ ↦ hB.cohomologyGrading (n : ℤ)) := by
  rw [← hilbertPoincarePoly_gradedTensor hAfin hBfin]
  exact (hilbertPoincarePoly_congr_equiv fun n ↦
    gradedTensorGradingNatLinearEquiv hA.cohomologyGrading hB.cohomologyGrading hAneg hBneg n
      ≪≫ₗ cohomologyGradingGradedTensorLinearEquiv hA hB (n : ℤ)).symm

/-- Multiplicativity of the cohomological graded Euler characteristic under graded tensor products
of DG algebras over a field `K`. -/
theorem gradedEulerChar_cohomology_gradedTensor {K A B : Type*} [Field K]
    [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    (hAneg : ∀ p : ℤ, p < 0 → hA.cohomologyGrading p = ⊥)
    (hBneg : ∀ q : ℤ, q < 0 → hB.cohomologyGrading q = ⊥)
    (hAfin : HasFiniteGradedDim K (fun n : ℕ ↦ hA.cohomologyGrading (n : ℤ)))
    (hBfin : HasFiniteGradedDim K (fun n : ℕ ↦ hB.cohomologyGrading (n : ℤ))) :
    gradedEulerChar K
        (fun n : ℕ ↦ (isDGAlgebra_gradedTensorGrading hA hB).cohomologyGrading (n : ℤ)) =
      gradedEulerChar K (fun n : ℕ ↦ hA.cohomologyGrading (n : ℤ)) *
        gradedEulerChar K (fun n : ℕ ↦ hB.cohomologyGrading (n : ℤ)) := by
  simp only [gradedEulerChar_def,
    hilbertPoincarePoly_cohomology_gradedTensor hA hB hAneg hBneg hAfin hBfin, Polynomial.eval_mul]

/-- A pair of mutually inverse `DGAlgHom`s induces a degreewise `K`-linear equivalence on
cohomology. -/
noncomputable def cohomologyGradingLinearEquivOfDGAlgEquiv {K A B : Type*} [CommRing K]
    [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) (g : DGAlgHom hB hA)
    (hfg : f.comp g = DGAlgHom.id hB) (hgf : g.comp f = DGAlgHom.id hA) (p : ℤ) :
    hA.cohomologyGrading p ≃ₗ[K] hB.cohomologyGrading p :=
  LinearEquiv.ofLinearMap
    ((f.cohomologyMap.toAlgHom.toLinearMap.comp (Submodule.subtype _)).codRestrict _
      fun x ↦ f.cohomologyMap.map_mem x.2)
    ((g.cohomologyMap.toAlgHom.toLinearMap.comp (Submodule.subtype _)).codRestrict _
      fun y ↦ g.cohomologyMap.map_mem y.2)
    (by
      ext y
      have hcomp := congrArg (fun m ↦ m y.1)
        ((DGAlgHom.cohomologyMap_comp f g).symm.trans
          (congrArg DGAlgHom.cohomologyMap hfg |>.trans (DGAlgHom.cohomologyMap_id hB)))
      exact hcomp)
    (by
      ext x
      have hcomp := congrArg (fun m ↦ m x.1)
        ((DGAlgHom.cohomologyMap_comp g f).symm.trans
          (congrArg DGAlgHom.cohomologyMap hgf |>.trans (DGAlgHom.cohomologyMap_id hA)))
      exact hcomp)

/-- Degreewise `K`-linear equivalence between the cohomology of `SignedSym.prodDifferential` and
the cohomology of the graded tensor product `signedSymPiece G ᵍ⊗[K] signedSymPiece H`. -/
noncomputable def cohomologyGradingProdDifferentialLinearEquiv {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {G : InternalGrading K V ℤ} {H : InternalGrading K W ℤ}
    {dV : SignedSym G →ₗ[K] SignedSym G} {dW : SignedSym H →ₗ[K] SignedSym H}
    (hV : IsDGAlgebra (signedSymPiece G) dV) (hW : IsDGAlgebra (signedSymPiece H) dW) (p : ℤ) :
    (SignedSym.isDGAlgebra_prodDifferential hV hW).cohomologyGrading p ≃ₗ[K]
      (isDGAlgebra_gradedTensorGrading hV hW).cohomologyGrading p :=
  cohomologyGradingLinearEquivOfDGAlgEquiv
    (SignedSym.dgOfProd hV hW) (SignedSym.dgToProd hV hW)
    (SignedSym.dgOfProd_comp_dgToProd hV hW)
    (SignedSym.dgToProd_comp_dgOfProd hV hW) p

private theorem eq_bot_of_linearEquiv_eq_bot {K M N : Type*} [Ring K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {P : Submodule K M} {Q : Submodule K N} (e : P ≃ₗ[K] Q) (hQ : Q = ⊥) : P = ⊥ := by
  rw [Submodule.eq_bot_iff] at hQ ⊢
  intro x hx
  have hex : e ⟨x, hx⟩ = 0 := Subtype.ext (hQ _ (e ⟨x, hx⟩).2)
  exact congrArg Subtype.val (e.injective (hex.trans (map_zero e).symm))

/-- Preservation of non-negative cohomology concentration under `SignedSym.prodDifferential`. -/
theorem cohomologyGrading_prodDifferential_eq_bot_of_neg {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {G : InternalGrading K V ℤ} {H : InternalGrading K W ℤ}
    {dV : SignedSym G →ₗ[K] SignedSym G} {dW : SignedSym H →ₗ[K] SignedSym H}
    (hV : IsDGAlgebra (signedSymPiece G) dV) (hW : IsDGAlgebra (signedSymPiece H) dW)
    (hVneg : ∀ p : ℤ, p < 0 → hV.cohomologyGrading p = ⊥)
    (hWneg : ∀ q : ℤ, q < 0 → hW.cohomologyGrading q = ⊥) {n : ℤ} (hn : n < 0) :
    (SignedSym.isDGAlgebra_prodDifferential hV hW).cohomologyGrading n = ⊥ :=
  eq_bot_of_linearEquiv_eq_bot (cohomologyGradingProdDifferentialLinearEquiv hV hW n)
    (cohomologyGrading_gradedTensor_eq_bot_of_neg hV hW hVneg hWneg hn)

/-- Finite graded cohomology dimension of `SignedSym.prodDifferential` from its two factors. -/
theorem hasFiniteGradedDim_cohomology_prodDifferential {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {G : InternalGrading K V ℤ} {H : InternalGrading K W ℤ}
    {dV : SignedSym G →ₗ[K] SignedSym G} {dW : SignedSym H →ₗ[K] SignedSym H}
    (hV : IsDGAlgebra (signedSymPiece G) dV) (hW : IsDGAlgebra (signedSymPiece H) dW)
    (hVneg : ∀ p : ℤ, p < 0 → hV.cohomologyGrading p = ⊥)
    (hWneg : ∀ q : ℤ, q < 0 → hW.cohomologyGrading q = ⊥)
    (hVfin : HasFiniteGradedDim K (fun n : ℕ ↦ hV.cohomologyGrading (n : ℤ)))
    (hWfin : HasFiniteGradedDim K (fun n : ℕ ↦ hW.cohomologyGrading (n : ℤ))) :
    HasFiniteGradedDim K
      (fun n : ℕ ↦ (SignedSym.isDGAlgebra_prodDifferential hV hW).cohomologyGrading (n : ℤ)) :=
  (HasFiniteGradedDim.congr fun n ↦
    (cohomologyGradingProdDifferentialLinearEquiv hV hW (n : ℤ)).symm).mp
      (hasFiniteGradedDim_cohomology_gradedTensor hV hW hVneg hWneg hVfin hWfin)

/-- Künneth multiplicativity of the Hilbert–Poincaré polynomial on `SignedSym.prodDifferential`. -/
theorem hilbertPoincarePoly_cohomology_prodDifferential {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {G : InternalGrading K V ℤ} {H : InternalGrading K W ℤ}
    {dV : SignedSym G →ₗ[K] SignedSym G} {dW : SignedSym H →ₗ[K] SignedSym H}
    (hV : IsDGAlgebra (signedSymPiece G) dV) (hW : IsDGAlgebra (signedSymPiece H) dW)
    (hVneg : ∀ p : ℤ, p < 0 → hV.cohomologyGrading p = ⊥)
    (hWneg : ∀ q : ℤ, q < 0 → hW.cohomologyGrading q = ⊥)
    (hVfin : HasFiniteGradedDim K (fun n : ℕ ↦ hV.cohomologyGrading (n : ℤ)))
    (hWfin : HasFiniteGradedDim K (fun n : ℕ ↦ hW.cohomologyGrading (n : ℤ))) :
    hilbertPoincarePoly K
        (fun n : ℕ ↦ (SignedSym.isDGAlgebra_prodDifferential hV hW).cohomologyGrading (n : ℤ)) =
      hilbertPoincarePoly K (fun n : ℕ ↦ hV.cohomologyGrading (n : ℤ)) *
        hilbertPoincarePoly K (fun n : ℕ ↦ hW.cohomologyGrading (n : ℤ)) := by
  rw [hilbertPoincarePoly_congr_equiv
      (fun n : ℕ ↦ cohomologyGradingProdDifferentialLinearEquiv hV hW (n : ℤ)),
    hilbertPoincarePoly_cohomology_gradedTensor hV hW hVneg hWneg hVfin hWfin]

/-- Künneth multiplicativity of the graded Euler characteristic on `SignedSym.prodDifferential`. -/
theorem gradedEulerChar_cohomology_prodDifferential {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {G : InternalGrading K V ℤ} {H : InternalGrading K W ℤ}
    {dV : SignedSym G →ₗ[K] SignedSym G} {dW : SignedSym H →ₗ[K] SignedSym H}
    (hV : IsDGAlgebra (signedSymPiece G) dV) (hW : IsDGAlgebra (signedSymPiece H) dW)
    (hVneg : ∀ p : ℤ, p < 0 → hV.cohomologyGrading p = ⊥)
    (hWneg : ∀ q : ℤ, q < 0 → hW.cohomologyGrading q = ⊥)
    (hVfin : HasFiniteGradedDim K (fun n : ℕ ↦ hV.cohomologyGrading (n : ℤ)))
    (hWfin : HasFiniteGradedDim K (fun n : ℕ ↦ hW.cohomologyGrading (n : ℤ))) :
    gradedEulerChar K
        (fun n : ℕ ↦ (SignedSym.isDGAlgebra_prodDifferential hV hW).cohomologyGrading (n : ℤ)) =
      gradedEulerChar K (fun n : ℕ ↦ hV.cohomologyGrading (n : ℤ)) *
        gradedEulerChar K (fun n : ℕ ↦ hW.cohomologyGrading (n : ℤ)) := by
  simp only [gradedEulerChar_def,
    hilbertPoincarePoly_cohomology_prodDifferential hV hW hVneg hWneg hVfin hWfin,
    Polynomial.eval_mul]

/-- If `W 0` has a nonzero vector over a field `K` and `GradedTensor K V W` has finite graded
dimension, then `V` also has finite graded dimension. -/
theorem hasFiniteGradedDim_left_of_gradedTensor {K : Type*} [Field K]
    {V W : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]
    (hw0 : Nontrivial (W 0)) (hVW : HasFiniteGradedDim K (GradedTensor K V W)) :
    HasFiniteGradedDim K V := by
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W 0)
  have hker : LinearMap.ker (LinearMap.toSpanSingleton K (W 0) w₀) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro r hr
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_zero] at hr
    exact hr.resolve_right hw₀
  obtain ⟨φ, hφcomp⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton K (W 0) w₀) hker
  have hφ : φ w₀ = 1 := by
    have h1 := LinearMap.congr_fun hφcomp (1 : K)
    simpa [LinearMap.toSpanSingleton_apply] using h1
  have hretract : ∀ n : ℕ, ∃ (i : V n →ₗ[K] GradedTensor K V W n)
      (r : GradedTensor K V W n →ₗ[K] V n), r.comp i = LinearMap.id := fun n ↦ by
    have hsub : 0 = n - (Fin.last n).1 := (Nat.sub_self n).symm
    let w : W (n - (Fin.last n).1) := hsub ▸ w₀
    let ψ : W (n - (Fin.last n).1) →ₗ[K] K := hsub ▸ φ
    have hψw : ψ w = 1 := by
      have aux : ∀ {m : ℕ} (hm : 0 = m), (hm ▸ φ : W m →ₗ[K] K) (hm ▸ w₀ : W m) = 1 := by
        rintro _ rfl; exact hφ
      exact aux hsub
    let i : V n →ₗ[K] GradedTensor K V W n :=
      (DirectSum.lof K (Fin (n + 1)) (fun p ↦ V p.1 ⊗[K] W (n - p.1)) (Fin.last n)).comp
        (TensorProduct.mk K (V n) (W (n - (Fin.last n).1)) |>.flip w)
    let r : GradedTensor K V W n →ₗ[K] V n :=
      ((TensorProduct.rid K (V n)).toLinearMap.comp (TensorProduct.map LinearMap.id ψ)).comp
        (DirectSum.component K (Fin (n + 1)) (fun p ↦ V p.1 ⊗[K] W (n - p.1)) (Fin.last n))
    refine ⟨i, r, LinearMap.ext fun v ↦ ?_⟩
    simp only [LinearMap.id_apply, i, r]
    change (TensorProduct.rid K (V n))
      ((TensorProduct.map LinearMap.id ψ)
        (DirectSum.lof K (Fin (n + 1)) (fun p ↦ V p.1 ⊗[K] W (n - p.1)) (Fin.last n)
          (v ⊗ₜ[K] w) (Fin.last n))) = v
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, TensorProduct.map_tmul, LinearMap.id_apply,
      hψw, TensorProduct.rid_tmul, one_smul]
  obtain ⟨N, hN⟩ := hVW.exists_bound
  have hfinV : ∀ n, Module.Finite K (V n) := fun n ↦ by
    obtain ⟨i, r, hri⟩ := hretract n
    have : Module.Finite K (GradedTensor K V W n) := hVW.finite n
    exact Module.Finite.of_surjective r (Function.RightInverse.surjective (LinearMap.congr_fun hri))
  exact HasFiniteGradedDim.of_gt_subsingleton (N := N) fun n hn ↦ by
    obtain ⟨i, r, hri⟩ := hretract n
    refine ⟨fun x y ↦ ?_⟩
    have hx := LinearMap.congr_fun hri x
    have hy := LinearMap.congr_fun hri y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, (hN n hn).elim (i x) (i y)]

/-- If the cohomology of `SignedSym.prodDifferential hV hW` has finite graded dimension and `H^0`
of the second factor is nontrivial, then the first factor has finite graded cohomology dimension. -/
theorem hasFiniteGradedDim_left_of_cohomology_prodDifferential {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {G : InternalGrading K V ℤ} {H : InternalGrading K W ℤ}
    {dV : SignedSym G →ₗ[K] SignedSym G} {dW : SignedSym H →ₗ[K] SignedSym H}
    (hV : IsDGAlgebra (signedSymPiece G) dV) (hW : IsDGAlgebra (signedSymPiece H) dW)
    (hVneg : ∀ p : ℤ, p < 0 → hV.cohomologyGrading p = ⊥)
    (hWneg : ∀ q : ℤ, q < 0 → hW.cohomologyGrading q = ⊥)
    (hW0 : Nontrivial (hW.cohomologyGrading 0))
    (hfin : HasFiniteGradedDim K
      (fun n : ℕ ↦ (SignedSym.isDGAlgebra_prodDifferential hV hW).cohomologyGrading (n : ℤ))) :
    HasFiniteGradedDim K (fun n : ℕ ↦ hV.cohomologyGrading (n : ℤ)) := by
  refine hasFiniteGradedDim_left_of_gradedTensor
    (V := fun n : ℕ ↦ hV.cohomologyGrading (n : ℤ))
    (W := fun n : ℕ ↦ hW.cohomologyGrading (n : ℤ)) hW0 ?_
  exact (HasFiniteGradedDim.congr fun n ↦
    (gradedTensorGradingNatLinearEquiv hV.cohomologyGrading hW.cohomologyGrading hVneg hWneg n
      ≪≫ₗ cohomologyGradingGradedTensorLinearEquiv hV hW (n : ℤ)
      ≪≫ₗ (cohomologyGradingProdDifferentialLinearEquiv hV hW (n : ℤ)).symm)).mpr hfin

end DGAlgebraKunneth

end TauCeti
