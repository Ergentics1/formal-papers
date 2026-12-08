module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor

/-!
# Type $\mathrm{II}_\infty$ Unit-Dimension Corners

Foundations (under standard Lean axioms) for finite and unit-dimension corners of Type
$\mathrm{II}_\infty$ concrete
von Neumann algebras: dimension-value surjectivity and unit-dimension projections in
Type $\mathrm{II}_\infty$ factors, nontriviality of nonzero corner Hilbert spaces, existence of
subprojections of prescribed dimension via Murray–von Neumann comparability, Type $\mathrm{II}_1$
factor preservation on nonzero finite-dimension corners (in particular unit-dimension corners),
and simultaneous preservation of injectivity, separability, nontriviality, and Type $\mathrm{II}_1$
factor properties on unit corners.

## Main declarations

* In `namespace StarProjection`:
  * `StarProjection.IsTypeIIInftyFactor.apply_one_eq_top`: in a Type $\mathrm{II}_\infty$ factor
    $(M, D)$, the unit projection has dimension $D(1) = \infty$.
  * `StarProjection.IsTypeIIInftyFactor.exists_proj_apply_eq`: every $r \in [0, \infty]$ is
    realized as $D(p)$ for a $*$-projection $p \in M$.
  * `StarProjection.IsDimensionFunction.ne_zero_of_apply_ne_zero`: $D(p) \ne 0$ implies $p \ne 0$.
* In `namespace VonNeumannAlgebra`:
  * `VonNeumannAlgebra.cornerDimension_of_apply_eq_one`: at a unit-dimension projection
    $D(p) = 1$, `cornerDimension D hp x` equals $D(\iota_p(x))$.
  * `VonNeumannAlgebra.dimension_one_eq_top_of_isTypeIIInftyFactor`: $D(1) = \infty$ for a
    Type $\mathrm{II}_\infty$ concrete von Neumann algebra $(M, D)$.
  * `VonNeumannAlgebra.exists_unit_dimension_proj_of_isTypeIIInftyFactor`: existence of a
    $*$-projection $p_0 \in M$ with $D(p_0) = 1$.
  * `VonNeumannAlgebra.nontrivial_cornerSubspace_of_ne_zero`: nontriviality of the corner
    subspace $p H$ for any nonzero idempotent $p \in \mathcal{B}(H)$.
  * `VonNeumannAlgebra.nontrivial_cornerSubspace_of_dimension_eq_one`: nontriviality of the
    corner subspace $p_0 H$ when $D(p_0) = 1$.
  * `VonNeumannAlgebra.exists_projLe_with_dimension_of_isTypeIIInftyFactor`: for any
    $*$-projection $p \in M$ and $r \le D(p)$, existence of a subprojection
    $q \le_{\mathrm{proj}} p$ with $D(q) = r$.
  * `VonNeumannAlgebra.isTypeII1Factor_cornerVonNeumannAlgebra_of_lt_top`: every nonzero
    finite-dimension corner $(p M p, D_p)$ of a Type $\mathrm{II}_\infty$ factor is Type
    $\mathrm{II}_1$.
  * `VonNeumannAlgebra.isTypeII1Factor_cornerVonNeumannAlgebra_of_dimension_eq_one`: every
    unit-dimension corner $(p_0 M p_0, D_{p_0})$ of a Type $\mathrm{II}_\infty$ factor is Type
    $\mathrm{II}_1$.
  * `VonNeumannAlgebra.isInjective_and_isTypeII1Factor_corner_of_dimension_eq_one`: on a
    separable Hilbert space, a unit-dimension corner of an injective Type $\mathrm{II}_\infty$
    factor is a separable, nontrivial, injective Type $\mathrm{II}_1$ factor.
  * `VonNeumannAlgebra.exists_nontrivial_separable_unit_corner_of_isTypeIIInftyFactor`:
    existence of a unit-dimension projection $p_0 \in M$ whose corner is a separable, nontrivial,
    injective Type $\mathrm{II}_1$ factor.
-/

open scoped ENNReal InnerProductSpace
open TauCeti TopologicalSpace

@[expose] public section

namespace StarProjection

section TypeIIInftyDimension

variable {M : Type*}

/-- In a Type $\mathrm{II}_\infty$ factor $(M, D)$, every $r \in [0, \infty]$ is achieved as
$D(p)$ for some $*$-projection $p \in \mathcal{P}(M)$. -/
theorem IsTypeIIInftyFactor.exists_proj_apply_eq [Add M] [Mul M] [Star M] [Zero M] [One M]
    {D : M → ℝ≥0∞} (h : IsTypeIIInftyFactor M D) (r : ℝ≥0∞) :
    ∃ p : M, IsStarProjection p ∧ D p = r := by
  have hmem : r ∈ dimensionRange M D := by
    rw [(isTypeIIInftyFactor_iff.mp h).2.2.2]
    exact mem_typeIIInftyRange r
  exact mem_dimensionRange_iff.mp hmem

/-- In a Type $\mathrm{II}_\infty$ factor $(M, D)$, the identity projection has dimension
$D(1) = \infty$. -/
theorem IsTypeIIInftyFactor.apply_one_eq_top [NonAssocRing M] [StarRing M]
    {D : M → ℝ≥0∞} (h : IsTypeIIInftyFactor M D) : D 1 = ⊤ := by
  obtain ⟨p, hp, hDp⟩ := h.exists_proj_apply_eq ⊤
  exact top_unique (hDp ▸ (isTypeIIInftyFactor_iff.mp h).2.2.1.apply_le_apply_one hp)

/-- If a Murray–von Neumann dimension function satisfies $D(p) \ne 0$, then $p \ne 0$. -/
theorem IsDimensionFunction.ne_zero_of_apply_ne_zero [Add M] [Mul M] [Star M] [Zero M]
    {D : M → ℝ≥0∞} (hD : IsDimensionFunction D) {p : M} (hDp : D p ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hDp hD.apply_zero

end TypeIIInftyDimension

end StarProjection

namespace VonNeumannAlgebra

section UnitCornerBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every nonzero idempotent $p \in \mathcal{B}(H)$ has a nontrivial corner subspace
$p H = \ker(1 - p)$. -/
theorem nontrivial_cornerSubspace_of_ne_zero {p : H →L[ℂ] H}
    (hp : IsIdempotentElem p) (hp0 : p ≠ 0) : Nontrivial (cornerSubspace p) := by
  have hx : ∃ x : H, p x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp0 (ContinuousLinearMap.ext hall)
  obtain ⟨x, hpx⟩ := hx
  have hmem : p x ∈ cornerSubspace p := mem_cornerSubspace_iff.mpr <| by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hp.eq x
  exact ⟨⟨⟨p x, hmem⟩, 0, fun h ↦ hpx (congrArg Subtype.val h)⟩⟩

end UnitCornerBasic

section UnitCornerComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- When $p \in M$ is a $*$-projection of dimension $D(p) = 1$, the rescaled corner dimension
`cornerDimension D hp x` agrees with $D(\iota_p(x))$. -/
theorem cornerDimension_of_apply_eq_one {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    {p : M} (hp : IsStarProjection p) (hDp : D p = 1)
    (x : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    cornerDimension D hp x = D ⟨liftCornerOp p.1 x.1, x.2⟩ := by
  rw [cornerDimension_def, hDp, inv_one, one_mul]

/-- In a Type $\mathrm{II}_\infty$ concrete von Neumann algebra $(M, D)$, the unit projection has
dimension $D(1) = \infty$. -/
theorem dimension_one_eq_top_of_isTypeIIInftyFactor {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeIIInftyFactor M D) : D 1 = ⊤ :=
  hT.apply_one_eq_top

/-- Every Type $\mathrm{II}_\infty$ concrete von Neumann algebra $(M, D)$ contains a
$*$-projection $p_0 \in M$ of dimension $D(p_0) = 1$. -/
theorem exists_unit_dimension_proj_of_isTypeIIInftyFactor {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeIIInftyFactor M D) :
    ∃ p₀ : M, IsStarProjection p₀ ∧ D p₀ = 1 :=
  hT.exists_proj_apply_eq 1

/-- If $p_0 \in M$ is a $*$-projection with $D(p_0) = 1$ for a Murray–von Neumann dimension
function $D$, then the corner Hilbert space `cornerSubspace p₀.1` is nontrivial. -/
theorem nontrivial_cornerSubspace_of_dimension_eq_one {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hD : StarProjection.IsDimensionFunction D) {p₀ : M} (hp₀ : IsStarProjection p₀)
    (hDp₀ : D p₀ = 1) : Nontrivial (cornerSubspace p₀.1) := by
  have hp₀_ne : p₀ ≠ 0 := hD.ne_zero_of_apply_ne_zero (by rw [hDp₀]; exact one_ne_zero)
  have hp₀_val_ne : p₀.1 ≠ 0 := fun h ↦ hp₀_ne (Subtype.ext h)
  exact nontrivial_cornerSubspace_of_ne_zero (isStarProjection_coe hp₀).isIdempotentElem hp₀_val_ne

/-- In a Type $\mathrm{II}_\infty$ concrete von Neumann algebra $(M, D)$, every $*$-projection
$p \in M$ admits a subprojection $q \le_{\mathrm{proj}} p$ of any prescribed dimension
$r \le D(p)$. -/
theorem exists_projLe_with_dimension_of_isTypeIIInftyFactor {M : VonNeumannAlgebra H}
    {D : M → ℝ≥0∞} (hT : StarProjection.IsTypeIIInftyFactor M D)
    {p : M} (hp : IsStarProjection p) {r : ℝ≥0∞} (hr : r ≤ D p) :
    ∃ q : M, IsStarProjection q ∧ StarProjection.ProjLe q p ∧ D q = r := by
  have hT' := StarProjection.isTypeIIInftyFactor_iff.mp hT
  have hPC := hT'.1
  have hD := hT'.2.2.1
  obtain ⟨r₀, hr₀, hDr₀⟩ := hT.exists_proj_apply_eq r
  rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hPC hr₀ hp with hsub | hsub
  · obtain ⟨q, hq, hqp, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
    exact ⟨q, hq, hqp, (hD.congr_of_murrayVonNeumannEquiv hr₀ hq heq).symm.trans hDr₀⟩
  · obtain ⟨s, hs, hsr₀, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
    have hDp_le : D p ≤ r := calc
      D p = D s := hD.congr_of_murrayVonNeumannEquiv hp hs heq
      _ ≤ D r₀ := hD.mono_of_projLe hr₀ hs hsr₀
      _ = r := hDr₀
    exact ⟨p, hp, StarProjection.projLe_refl hp, le_antisymm hDp_le hr⟩

/-- **Finite corner Type $\mathrm{II}_1$ preservation (under standard Lean axioms):** if $(M, D)$
is a
Type $\mathrm{II}_\infty$ concrete von Neumann algebra and $p \in M$ is a nonzero
$*$-projection with $D(p) < \infty$, then the corner $(p M p, D_p)$ is a Type $\mathrm{II}_1$
factor. -/
theorem isTypeII1Factor_cornerVonNeumannAlgebra_of_lt_top {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeIIInftyFactor M D) {p : M} (hp : IsStarProjection p)
    (hp0 : p ≠ 0) (hDp : D p < ⊤) :
    StarProjection.IsTypeII1Factor
      (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp))
      (cornerDimension D hp) := by
  have hT' := StarProjection.isTypeIIInftyFactor_iff.mp hT
  have hPC := hT'.1
  have hDiff := hT'.2.1
  have hD := hT'.2.2.1
  let hp' := isStarProjection_coe hp
  let ι := cornerEmbed M p.2 hp'
  have hι_inj : Function.Injective ι := cornerEmbed_injective M p.2 hp'
  have hι_zero : ι 0 = 0 := ι.map_zero'
  have hι_add (x y : cornerVonNeumannAlgebra M p.2 hp') : ι (x + y) = ι x + ι y := ι.map_add' x y
  have hι_mul (x y : cornerVonNeumannAlgebra M p.2 hp') : ι (x * y) = ι x * ι y := ι.map_mul' x y
  have hι_star (x : cornerVonNeumannAlgebra M p.2 hp') : ι (star x) = star (ι x) := ι.map_star' x
  have hD_corner (x : cornerVonNeumannAlgebra M p.2 hp') :
      cornerDimension D hp x = (D p)⁻¹ * D (ι x) :=
    cornerDimension_def D hp x
  have hι_projLe (x : cornerVonNeumannAlgebra M p.2 hp') : StarProjection.ProjLe (ι x) p :=
    StarProjection.projLe_iff.mpr <| Subtype.ext (mul_liftCornerOp_eq hp' x.1).2
  have hsurj {r : M} (hr : IsStarProjection r) (hrp : StarProjection.ProjLe r p) :
      ∃ q : cornerVonNeumannAlgebra M p.2 hp', IsStarProjection q ∧ ι q = r := by
    let q : cornerVonNeumannAlgebra M p.2 hp' :=
      ⟨compressOp p.1 r.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp' r.2⟩
    have hιq : ι q = r := Subtype.ext <| by
      have hpr : p.1 * r.1 = r.1 := congrArg Subtype.val (hrp.mul_eq_right hr hp)
      have hrp' : r.1 * p.1 = r.1 := congrArg Subtype.val hrp.mul_eq
      change liftCornerOp p.1 (compressOp p.1 r.1) = r.1
      rw [liftCornerOp_compressOp hp', hpr, hrp']
    exact ⟨q, ⟨hι_inj (by rw [hι_mul, hιq, hr.isIdempotentElem.eq]),
      hι_inj (by rw [hι_star, hιq, hr.isSelfAdjoint.star_eq])⟩, hιq⟩
  have hDp0 : D p ≠ 0 := (hD.pos_of_ne_zero hp hp0).ne'
  have hDp_top : D p ≠ ⊤ := hDp.ne
  have hinv : (D p)⁻¹ * D p = 1 := ENNReal.inv_mul_cancel hDp0 hDp_top
  rw [StarProjection.isTypeII1Factor_iff]
  refine ⟨isProjectionCentral_cornerVonNeumannAlgebra hPC hp hp0, ?_, ?_, ?_⟩
  · rw [StarProjection.isDiffuse_iff]
    intro q hq
    apply StarProjection.isDiffuse_iff.mp hDiff (ι q)
    rw [StarProjection.isMinimalProjection_iff]
    refine ⟨fun h0 ↦ hq.ne_zero (hι_inj (h0.trans hι_zero.symm)),
      hq.isStarProjection.map ι, fun r hr hrq ↦ ?_⟩
    obtain ⟨q', hq', hιq'⟩ := hsurj hr (hrq.trans (hι_projLe q))
    rcases hq.eq_zero_or_eq_of_projLe hq'
        (StarProjection.projLe_iff.mpr (hι_inj (by rw [hι_mul, hιq', hrq.mul_eq]))) with
      rfl | rfl
    · exact Or.inl (by rw [← hιq', hι_zero])
    · exact Or.inr hιq'.symm
  · rw [StarProjection.isDimensionFunction_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hD_corner 0, hι_zero, hD.apply_zero, mul_zero]
    · intro q hq hq0
      rw [hD_corner q]
      exact ENNReal.mul_pos (ENNReal.inv_pos.mpr hDp_top).ne'
        (hD.pos_of_ne_zero (hq.map ι)
          (fun h ↦ hq0 (hι_inj (h.trans hι_zero.symm)))).ne'
    · intro q₁ q₂ hq₁ hq₂ hq12
      rw [hD_corner (q₁ + q₂), hD_corner q₁, hD_corner q₂, hι_add]
      have hmul0 : ι q₁ * ι q₂ = 0 := by rw [← hι_mul, hq12, hι_zero]
      rw [hD.map_add_of_mul_eq_zero (hq₁.map ι) (hq₂.map ι) hmul0, mul_add]
    · intro q₁ q₂ hq₁ hq₂ heq
      rw [hD_corner q₁, hD_corner q₂,
        hD.congr_of_murrayVonNeumannEquiv (hq₁.map ι) (hq₂.map ι) (heq.map ι)]
    · intro q hq
      rw [hD_corner q]
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left
        (hD.mono_of_projLe hp (hq.isStarProjection.map ι) (hι_projLe q)) zero_le).trans hinv.le)
        ENNReal.one_lt_top
  · ext t
    rw [StarProjection.mem_dimensionRange_iff, StarProjection.mem_typeII1Range_iff]
    refine ⟨fun ⟨q, hq, ht⟩ ↦ ?_, fun ht ↦ ?_⟩
    · rw [← ht, hD_corner q]
      exact (mul_le_mul_of_nonneg_left
        (hD.mono_of_projLe hp (hq.map ι) (hι_projLe q)) zero_le).trans hinv.le
    · have htr_le : t * D p ≤ D p :=
        (mul_le_mul_of_nonneg_right ht zero_le).trans (by rw [one_mul])
      obtain ⟨r, hr, hrp, hDr⟩ :=
        exists_projLe_with_dimension_of_isTypeIIInftyFactor hT hp htr_le
      obtain ⟨q, hq, hιq⟩ := hsurj hr hrp
      refine ⟨q, hq, ?_⟩
      rw [hD_corner q, hιq, hDr, mul_comm t, ← mul_assoc, hinv, one_mul]

/-- **Unit corner Type $\mathrm{II}_1$ preservation (under standard Lean axioms):** if $(M, D)$ is
a
Type $\mathrm{II}_\infty$ concrete von Neumann algebra and $p_0 \in M$ is a $*$-projection with
$D(p_0) = 1$, then $(p_0 M p_0, D_{p_0})$ is a Type $\mathrm{II}_1$ factor. -/
theorem isTypeII1Factor_cornerVonNeumannAlgebra_of_dimension_eq_one {M : VonNeumannAlgebra H}
    {D : M → ℝ≥0∞} (hT : StarProjection.IsTypeIIInftyFactor M D)
    {p₀ : M} (hp₀ : IsStarProjection p₀) (hDp₀ : D p₀ = 1) :
    StarProjection.IsTypeII1Factor
      (cornerVonNeumannAlgebra M p₀.2 (isStarProjection_coe hp₀))
      (cornerDimension D hp₀) := by
  have hD := (StarProjection.isTypeIIInftyFactor_iff.mp hT).2.2.1
  have hp₀_ne : p₀ ≠ 0 := hD.ne_zero_of_apply_ne_zero (by rw [hDp₀]; exact one_ne_zero)
  have hDp₀_lt : D p₀ < ⊤ := by rw [hDp₀]; exact ENNReal.one_lt_top
  exact isTypeII1Factor_cornerVonNeumannAlgebra_of_lt_top hT hp₀ hp₀_ne hDp₀_lt

/-- On a separable Hilbert space, the corner of an injective Type $\mathrm{II}_\infty$ concrete
von Neumann algebra $(M, D)$ at any unit-dimension $*$-projection $p_0 \in M$ ($D(p_0) = 1$) acts
on a separable, nontrivial Hilbert space and is an injective Type $\mathrm{II}_1$ factor. -/
theorem isInjective_and_isTypeII1Factor_corner_of_dimension_eq_one [SeparableSpace H]
    {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞} (hM : M.IsInjective)
    (hT : StarProjection.IsTypeIIInftyFactor M D)
    {p₀ : M} (hp₀ : IsStarProjection p₀) (hDp₀ : D p₀ = 1) :
    SeparableSpace (cornerSubspace p₀.1) ∧
      Nontrivial (cornerSubspace p₀.1) ∧
      (cornerVonNeumannAlgebra M p₀.2 (isStarProjection_coe hp₀)).IsInjective ∧
      StarProjection.IsTypeII1Factor
        (cornerVonNeumannAlgebra M p₀.2 (isStarProjection_coe hp₀))
        (cornerDimension D hp₀) :=
  ⟨separableSpace_cornerSubspace p₀.1,
    nontrivial_cornerSubspace_of_dimension_eq_one
      (StarProjection.isTypeIIInftyFactor_iff.mp hT).2.2.1 hp₀ hDp₀,
    hM.cornerVonNeumannAlgebra p₀.2 (isStarProjection_coe hp₀),
    isTypeII1Factor_cornerVonNeumannAlgebra_of_dimension_eq_one hT hp₀ hDp₀⟩

/-- Every injective Type $\mathrm{II}_\infty$ concrete von Neumann algebra $(M, D)$ on a separable
Hilbert space admits a unit-dimension $*$-projection $p_0 \in M$ ($D(p_0) = 1$) whose corner
$(p_0 M p_0, D_{p_0})$ acts on a separable, nontrivial Hilbert space and is an injective
Type $\mathrm{II}_1$ factor. -/
theorem exists_nontrivial_separable_unit_corner_of_isTypeIIInftyFactor [SeparableSpace H]
    {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞} (hM : M.IsInjective)
    (hT : StarProjection.IsTypeIIInftyFactor M D) :
    ∃ (p₀ : M) (hp₀ : IsStarProjection p₀),
      D p₀ = 1 ∧
      SeparableSpace (cornerSubspace p₀.1) ∧
      Nontrivial (cornerSubspace p₀.1) ∧
      (cornerVonNeumannAlgebra M p₀.2 (isStarProjection_coe hp₀)).IsInjective ∧
      StarProjection.IsTypeII1Factor
        (cornerVonNeumannAlgebra M p₀.2 (isStarProjection_coe hp₀))
        (cornerDimension D hp₀) := by
  obtain ⟨p₀, hp₀, hDp₀⟩ := exists_unit_dimension_proj_of_isTypeIIInftyFactor hT
  exact ⟨p₀, hp₀, hDp₀,
    isInjective_and_isTypeII1Factor_corner_of_dimension_eq_one hM hT hp₀ hDp₀⟩

end UnitCornerComplete

end VonNeumannAlgebra
