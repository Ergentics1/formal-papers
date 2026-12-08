module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import Mathlib.Topology.Bases

import Mathlib.Analysis.InnerProductSpace.Subspace
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.PartialIsometry

/-!
# Corner Von Neumann Algebras and Projection Comparability

Foundations (under standard Lean axioms) for corner (reduced) von Neumann algebras $p M p$ acting on
`cornerSubspace p`, corner permanence of injectivity and projection-centrality,
Murray–von Neumann projection comparability in projection-central von Neumann algebras,
and preservation of Type $\mathrm{II}_1$ structure on nonzero corners.

## Main declarations

* `VonNeumannAlgebra.cornerSubspace`, `VonNeumannAlgebra.compressOp`,
  `VonNeumannAlgebra.liftCornerOp`, `VonNeumannAlgebra.cornerVonNeumannAlgebra`,
  `VonNeumannAlgebra.cornerVonNeumannAlgebraOneStarAlgEquiv`,
  `VonNeumannAlgebra.IsInjective.cornerVonNeumannAlgebra`.
* `VonNeumannAlgebra.isStarProjection_coe`,
  `VonNeumannAlgebra.isProjectionCentral_cornerVonNeumannAlgebra`,
  `VonNeumannAlgebra.murrayVonNeumannSubequiv_or_of_isProjectionCentral`,
  `VonNeumannAlgebra.cornerDimension`,
  `VonNeumannAlgebra.isTypeII1Factor_cornerVonNeumannAlgebra`.
-/

open scoped ComplexOrder ENNReal InnerProductSpace
open TauCeti TopologicalSpace

namespace VonNeumannAlgebra

@[expose] public section

section CornerAlgebras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The fixed-point (corner) subspace $p H = \ker(1 - p)$ of an operator $p \in \mathcal{B}(H)$. -/
def cornerSubspace (p : H →L[ℂ] H) : Submodule ℂ H := LinearMap.ker (1 - p).toLinearMap

/-- Definitional unfolding of `VonNeumannAlgebra.cornerSubspace`. -/
theorem cornerSubspace_def (p : H →L[ℂ] H) : cornerSubspace p = LinearMap.ker (1 - p).toLinearMap :=
  rfl

/-- Membership characterization for `VonNeumannAlgebra.cornerSubspace`. -/
@[simp, grind =] theorem mem_cornerSubspace_iff {p : H →L[ℂ] H} {x : H} :
    x ∈ cornerSubspace p ↔ p x = x := by
  change (1 - p) x = 0 ↔ p x = x; rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]

/-- The corner subspace $\ker(1 - p)$ is norm-closed in $H$. -/
theorem isClosed_cornerSubspace (p : H →L[ℂ] H) : IsClosed (cornerSubspace p : Set H) :=
  isClosed_singleton.preimage (1 - p : H →L[ℂ] H).continuous

/-- When `H` is separable, every corner subspace $\ker(1 - p)$ is separable. -/
theorem separableSpace_cornerSubspace [SeparableSpace H] (p : H →L[ℂ] H) :
    SeparableSpace (cornerSubspace p) := inferInstance

variable [CompleteSpace H]

/-- The corner subspace $\ker(1 - p)$ is a Hilbert space. -/
instance instCompleteSpaceCornerSubspace (p : H →L[ℂ] H) : CompleteSpace (cornerSubspace p) :=
  (isClosed_cornerSubspace p).completeSpace_coe

/-- The corner subspace $\ker(1 - p)$ admits an orthogonal projection. -/
instance instHasOrthogonalProjectionCornerSubspace (p : H →L[ℂ] H) :
    (cornerSubspace p).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (cornerSubspace p)

/-- For a $*$-projection $p$, the orthogonal projection onto `cornerSubspace p` equals $p$. -/
theorem starProjection_cornerSubspace_eq {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    (cornerSubspace p).starProjection = p := by
  ext x; refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := x)
    (mem_cornerSubspace_iff.mpr <| by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hp.isIdempotentElem.eq x) fun y hy ↦ by
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq,
      mem_cornerSubspace_iff.mp hy, sub_self]

/-- Compression $T \mapsto P_{p H} \circ T \circ \iota_{p H}$ of an operator to $p H$. -/
noncomputable def compressOp (p T : H →L[ℂ] H) : cornerSubspace p →L[ℂ] cornerSubspace p :=
  (cornerSubspace p).orthogonalProjectionOnto.comp (T.comp (cornerSubspace p).subtypeL)

/-- Definitional unfolding of `VonNeumannAlgebra.compressOp`. -/
theorem compressOp_def (p T : H →L[ℂ] H) : compressOp p T =
    (cornerSubspace p).orthogonalProjectionOnto.comp (T.comp (cornerSubspace p).subtypeL) := rfl

/-- Pointwise evaluation of `VonNeumannAlgebra.compressOp`. -/
@[simp, grind =] theorem compressOp_apply (p T : H →L[ℂ] H) (x : cornerSubspace p) :
    compressOp p T x = (cornerSubspace p).orthogonalProjectionOnto (T x.1) := rfl

/-- Lifting $S \mapsto \iota_{p H} \circ S \circ P_{p H}$ of a corner operator back to $H$. -/
noncomputable def liftCornerOp (p : H →L[ℂ] H) (S : cornerSubspace p →L[ℂ] cornerSubspace p) :
    H →L[ℂ] H :=
  (cornerSubspace p).subtypeL.comp (S.comp (cornerSubspace p).orthogonalProjectionOnto)

/-- Definitional unfolding of `VonNeumannAlgebra.liftCornerOp`. -/
theorem liftCornerOp_def (p : H →L[ℂ] H) (S : cornerSubspace p →L[ℂ] cornerSubspace p) :
    liftCornerOp p S = (cornerSubspace p).subtypeL.comp
      (S.comp (cornerSubspace p).orthogonalProjectionOnto) := rfl

/-- Pointwise evaluation of `VonNeumannAlgebra.liftCornerOp`. -/
@[simp, grind =] theorem liftCornerOp_apply (p : H →L[ℂ] H)
    (S : cornerSubspace p →L[ℂ] cornerSubspace p) (x : H) :
    liftCornerOp p S x = (S ((cornerSubspace p).orthogonalProjectionOnto x) : H) := rfl

/-- Compressing a lifted corner operator recovers the original operator. -/
@[simp] theorem compressOp_liftCornerOp (p : H →L[ℂ] H)
    (S : cornerSubspace p →L[ℂ] cornerSubspace p) : compressOp p (liftCornerOp p S) = S := by
  ext x; simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Lifting the compression of `T` to a $*$-projection corner equals $p T p$. -/
theorem liftCornerOp_compressOp {p : H →L[ℂ] H} (hp : IsStarProjection p) (T : H →L[ℂ] H) :
    liftCornerOp p (compressOp p T) = p * T * p := by
  ext x; change (cornerSubspace p).starProjection (T ((cornerSubspace p).starProjection x)) = _
  rw [starProjection_cornerSubspace_eq hp]; rfl

/-- Lifting the identity on `cornerSubspace p` recovers $p$ when $p$ is a $*$-projection. -/
theorem liftCornerOp_one {p : H →L[ℂ] H} (hp : IsStarProjection p) : liftCornerOp p 1 = p := by
  ext x; change (cornerSubspace p).starProjection x = p x; rw [starProjection_cornerSubspace_eq hp]

/-- Compressing an operator $p$ to its own fixed-point corner gives `1`. -/
@[simp] theorem compressOp_self (p : H →L[ℂ] H) : compressOp p p = 1 := by
  ext x; change ((cornerSubspace p).orthogonalProjectionOnto (p x.1) : H) = x.1
  rw [mem_cornerSubspace_iff.mp x.2, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Lifting `0` gives `0`. -/
@[simp] theorem liftCornerOp_zero (p : H →L[ℂ] H) : liftCornerOp p 0 = 0 := by ext x; simp

/-- Lifting preserves addition. -/
@[simp] theorem liftCornerOp_add (p : H →L[ℂ] H) (S₁ S₂ : cornerSubspace p →L[ℂ] cornerSubspace p) :
    liftCornerOp p (S₁ + S₂) = liftCornerOp p S₁ + liftCornerOp p S₂ := by ext x; simp

/-- Lifting preserves scalar multiplication. -/
@[simp] theorem liftCornerOp_smul (p : H →L[ℂ] H) (c : ℂ)
    (S : cornerSubspace p →L[ℂ] cornerSubspace p) :
    liftCornerOp p (c • S) = c • liftCornerOp p S := by ext x; simp

/-- Lifting preserves operator multiplication. -/
@[simp] theorem liftCornerOp_mul (p : H →L[ℂ] H) (S₁ S₂ : cornerSubspace p →L[ℂ] cornerSubspace p) :
    liftCornerOp p (S₁ * S₂) = liftCornerOp p S₁ * liftCornerOp p S₂ := by
  ext x; exact congrArg (fun y ↦ (S₁ y : H))
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

/-- Lifting preserves the adjoint involution. -/
@[simp] theorem liftCornerOp_star (p : H →L[ℂ] H) (S : cornerSubspace p →L[ℂ] cornerSubspace p) :
    liftCornerOp p (star S) = star (liftCornerOp p S) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint, liftCornerOp_def,
    liftCornerOp_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto]; rfl

private lemma nonneg_comp_adjoint {K₁ K₂ : Type*} [NormedAddCommGroup K₁]
    [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    [CompleteSpace K₂] (A : K₁ →L[ℂ] K₂) {T : K₂ →L[ℂ] K₂} (hT : 0 ≤ T) :
    0 ≤ (ContinuousLinearMap.adjoint A).comp (T.comp A) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff] at hT ⊢
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hT.1]; rfl),
    fun x ↦ by simpa [ContinuousLinearMap.adjoint_inner_left] using hT.2 (A x)⟩

/-- Left and right absorption of a $*$-projection $p$ on a lifted corner operator. -/
theorem mul_liftCornerOp_eq {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (S : cornerSubspace p →L[ℂ] cornerSubspace p) :
    p * liftCornerOp p S = liftCornerOp p S ∧ liftCornerOp p S * p = liftCornerOp p S :=
  ⟨Eq.trans (congrArg (· * _) (liftCornerOp_one hp).symm) (by rw [← liftCornerOp_mul, one_mul]),
   Eq.trans (congrArg (_ * ·) (liftCornerOp_one hp).symm) (by rw [← liftCornerOp_mul, mul_one])⟩

/-- The **corner (reduced) von Neumann algebra** $p M p$ acting on `cornerSubspace p`. -/
noncomputable def cornerVonNeumannAlgebra (M : VonNeumannAlgebra H) {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) : VonNeumannAlgebra (cornerSubspace p) where
  toStarSubalgebra :=
    { carrier := {S | liftCornerOp p S ∈ M}
      mul_mem' := fun h₁ h₂ ↦ by
        change liftCornerOp p _ ∈ M; rw [liftCornerOp_mul]; exact mul_mem h₁ h₂
      one_mem' := by change liftCornerOp p 1 ∈ M; rw [liftCornerOp_one hp]; exact hpM
      add_mem' := fun h₁ h₂ ↦ by
        change liftCornerOp p _ ∈ M; rw [liftCornerOp_add]; exact add_mem h₁ h₂
      zero_mem' := by change liftCornerOp p 0 ∈ M; rw [liftCornerOp_zero]; exact zero_mem M
      algebraMap_mem' := fun c ↦ by
        change liftCornerOp p _ ∈ M; rw [Algebra.algebraMap_eq_smul_one, liftCornerOp_smul,
          liftCornerOp_one hp]; exact SMulMemClass.smul_mem c hpM
      star_mem' := fun hS ↦ by
        change liftCornerOp p _ ∈ M; rw [liftCornerOp_star]; exact star_mem hS }
  centralizer_centralizer' := by
    let C : Set (cornerSubspace p →L[ℂ] cornerSubspace p) := {S | liftCornerOp p S ∈ M}
    refine Set.Subset.antisymm (fun S hS ↦ ?_) Set.subset_centralizer_centralizer
    change liftCornerOp p S ∈ M; rw [← M.commutant_commutant, mem_commutant_iff]; intro B hB
    have hBp := mem_commutant_iff.mp hB p hpM
    have hcomp : compressOp p B ∈ C.centralizer := fun A hA ↦ by
      ext x; refine Eq.trans (congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          (A ((cornerSubspace p).orthogonalProjectionOnto (B x.1)))).symm) ?_
      change ((cornerSubspace p).orthogonalProjectionOnto ((liftCornerOp p A * B) x.1) : H) = _
      rw [mem_commutant_iff.mp hB (liftCornerOp p A) hA]
      exact congrArg (fun y ↦ ((cornerSubspace p).orthogonalProjectionOnto (B (A y : H)) : H))
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x)
    have hlift := congrArg (liftCornerOp p) (hS (compressOp p B) hcomp)
    rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp] at hlift
    have hpS := mul_liftCornerOp_eq hp S
    rw [show p * B * p * liftCornerOp p S = B * liftCornerOp p S by
        rw [hBp, mul_assoc, mul_assoc, hpS.1, hpS.1],
      show liftCornerOp p S * (p * B * p) = liftCornerOp p S * B by
        rw [← mul_assoc, ← mul_assoc, hpS.2, mul_assoc, ← hBp, ← mul_assoc, hpS.2]] at hlift
    exact hlift

/-- Membership characterization for `VonNeumannAlgebra.cornerVonNeumannAlgebra`. -/
@[simp, grind =] theorem mem_cornerVonNeumannAlgebra_iff {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    {hpM : p ∈ M} {hp : IsStarProjection p} {S : cornerSubspace p →L[ℂ] cornerSubspace p} :
    S ∈ cornerVonNeumannAlgebra M hpM hp ↔ liftCornerOp p S ∈ M := Iff.rfl

/-- Compression of any $T \in M$ belongs to the corner von Neumann algebra $p M p$. -/
theorem compressOp_mem_cornerVonNeumannAlgebra {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) {T : H →L[ℂ] H} (hT : T ∈ M) :
    compressOp p T ∈ cornerVonNeumannAlgebra M hpM hp := by
  rw [mem_cornerVonNeumannAlgebra_iff, liftCornerOp_compressOp hp]
  exact mul_mem (mul_mem hpM hT) hpM

/-- Non-unital $*$-algebra embedding of the corner $p M p$ into $M$. -/
noncomputable def cornerEmbed (M : VonNeumannAlgebra H) {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) : cornerVonNeumannAlgebra M hpM hp →⋆ₙₐ[ℂ] M where
  toFun x := ⟨liftCornerOp p x.1, x.2⟩; map_zero' := Subtype.ext (liftCornerOp_zero p)
  map_smul' c x := Subtype.ext (liftCornerOp_smul p c x.1)
  map_add' x y := Subtype.ext (liftCornerOp_add p x.1 y.1)
  map_mul' x y := Subtype.ext (liftCornerOp_mul p x.1 y.1)
  map_star' x := Subtype.ext (liftCornerOp_star p x.1)

/-- Injectivity of the non-unital corner embedding `cornerEmbed`. -/
theorem cornerEmbed_injective (M : VonNeumannAlgebra H) {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) : Function.Injective (cornerEmbed M hpM hp) :=
  fun _ _ h ↦ Subtype.ext <|
    Function.LeftInverse.injective (compressOp_liftCornerOp p) (congrArg Subtype.val h)

/-- The corner of `M` at the identity projection $1$ is canonically $*$-isomorphic to `M`. -/
noncomputable def cornerVonNeumannAlgebraOneStarAlgEquiv (M : VonNeumannAlgebra H) :
    cornerVonNeumannAlgebra M M.one_mem (IsStarProjection.one (H →L[ℂ] H)) ≃⋆ₐ[ℂ] M where
  toFun S := ⟨liftCornerOp 1 S.1, S.2⟩
  invFun T := ⟨compressOp 1 T.1, compressOp_mem_cornerVonNeumannAlgebra M.one_mem (.one _) T.2⟩
  left_inv S := Subtype.ext (compressOp_liftCornerOp 1 S.1)
  right_inv T := Subtype.ext (by simp [liftCornerOp_compressOp (IsStarProjection.one (H →L[ℂ] H))])
  map_mul' S₁ S₂ := Subtype.ext (liftCornerOp_mul 1 S₁.1 S₂.1)
  map_add' S₁ S₂ := Subtype.ext (liftCornerOp_add 1 S₁.1 S₂.1)
  map_smul' c S := Subtype.ext (liftCornerOp_smul 1 c S.1)
  map_star' S := Subtype.ext (liftCornerOp_star 1 S.1)

/-- **Corner permanence of injectivity (under standard Lean axioms):** if `M` is injective and $p
\in M$ is a
$*$-projection, then `cornerVonNeumannAlgebra M hpM hp` is injective. -/
theorem IsInjective.cornerVonNeumannAlgebra {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    {p : H →L[ℂ] H} (hpM : p ∈ M) (hp : IsStarProjection p) :
    (VonNeumannAlgebra.cornerVonNeumannAlgebra M hpM hp).IsInjective := by
  rw [isInjective_iff_nonempty_subtype] at hM ⊢; obtain ⟨E⟩ := hM
  have hL (b : VonNeumannAlgebra.cornerVonNeumannAlgebra M hpM hp) (T : H →L[ℂ] H) :
      compressOp p (liftCornerOp p b.1 * T) = b.1 * compressOp p T := by
    ext x; exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (b.1 ((cornerSubspace p).orthogonalProjectionOnto (T x.1))))
  have hR (T : H →L[ℂ] H) (b : VonNeumannAlgebra.cornerVonNeumannAlgebra M hpM hp) :
      compressOp p (T * liftCornerOp p b.1) = compressOp p T * b.1 := by
    ext x; exact congrArg (fun y ↦ ((cornerSubspace p).orthogonalProjectionOnto
      (T (b.1 y : H)) : H)) (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x)
  have hEp : E p = ⟨p, hpM⟩ := E.map_inclusion ⟨p, hpM⟩
  let φ : (cornerSubspace p →L[ℂ] cornerSubspace p) →ₗ[ℂ]
      VonNeumannAlgebra.cornerVonNeumannAlgebra M hpM hp :=
    { toFun := fun S ↦ ⟨compressOp p (E (liftCornerOp p S)).1,
        compressOp_mem_cornerVonNeumannAlgebra hpM hp (E (liftCornerOp p S)).2⟩
      map_add' := fun _ _ ↦ Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
        simp [compressOp_apply, liftCornerOp_add, map_add]
      map_smul' := fun _ _ ↦ Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
        simp [compressOp_apply, liftCornerOp_smul, map_smul] }
  refine ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀ φ fun S hS ↦ Subtype.coe_le_coe.mp (by
      have hLift : 0 ≤ liftCornerOp p S := by
        simpa [liftCornerOp_def, Submodule.adjoint_orthogonalProjectionOnto] using
          nonneg_comp_adjoint (cornerSubspace p).orthogonalProjectionOnto hS
      have hE_nn : (0 : H →L[ℂ] H) ≤ (E (liftCornerOp p S)).1 := by
        simpa only [ZeroMemClass.coe_zero] using Subtype.coe_le_coe.mpr (map_nonneg E hLift)
      change (0 : cornerSubspace p →L[ℂ] cornerSubspace p) ≤ compressOp p (E (liftCornerOp p S)).1
      simpa [compressOp_def, Submodule.adjoint_subtypeL] using
        nonneg_comp_adjoint (cornerSubspace p).subtypeL hE_nn)
    map_one' := Subtype.ext <| by
      change compressOp p (E (liftCornerOp p 1)).1 = 1
      rw [liftCornerOp_one hp, hEp, compressOp_self p]
    map_mul_left' := fun b S ↦ Subtype.ext <| by
      have h1 : (E (liftCornerOp p b.1 * liftCornerOp p S)).1 =
          liftCornerOp p b.1 * (E (liftCornerOp p S)).1 :=
        congrArg Subtype.val (E.map_mul_left ⟨liftCornerOp p b.1, b.2⟩ (liftCornerOp p S))
      change compressOp p (E (liftCornerOp p (b.1 * S))).1 =
        b.1 * compressOp p (E (liftCornerOp p S)).1; rw [liftCornerOp_mul, h1, hL]
    map_mul_right' := fun S b ↦ Subtype.ext <| by
      have h1 : (E (liftCornerOp p S * liftCornerOp p b.1)).1 =
          (E (liftCornerOp p S)).1 * liftCornerOp p b.1 :=
        congrArg Subtype.val (E.map_mul_right (liftCornerOp p S) ⟨liftCornerOp p b.1, b.2⟩)
      change compressOp p (E (liftCornerOp p (S * b.1))).1 =
        compressOp p (E (liftCornerOp p S)).1 * b.1; rw [liftCornerOp_mul, h1, hR] }⟩

/-- Coercion of a $*$-projection in `M` to $\mathcal{B}(H)$ is a $*$-projection. -/
theorem isStarProjection_coe {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p) :
    IsStarProjection (p : H →L[ℂ] H) :=
  ⟨congrArg Subtype.val hp.isIdempotentElem.eq, congrArg Subtype.val hp.isSelfAdjoint.star_eq⟩

private lemma norm_eq_of_mem_initial {T : H →L[ℂ] H} {x : H} (hx : (star T * T) x = x) :
    ‖T x‖ = ‖x‖ := by
  have hre := congrArg Complex.re <| calc
    ⟪T x, T x⟫_ℂ = ⟪x, (star T * T) x⟫_ℂ := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪x, x⟫_ℂ := by rw [hx]
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

private lemma exists_mul_ne_zero_of_isProjectionCentral {M : VonNeumannAlgebra H}
    (hM : StarProjection.IsProjectionCentral M) {e f : M} (hf : IsStarProjection f)
    (he0 : e ≠ 0) (hf0 : f ≠ 0) : ∃ a : M, f * a * e ≠ 0 := by
  by_contra hzero; push Not at hzero
  let S₀ : Set H := {y | ∃ a : M, ∃ x : H, y = a.1 (e.1 x)}
  let K : Submodule ℂ H := (Submodule.span ℂ S₀).topologicalClosure
  have : CompleteSpace K := (Submodule.span ℂ S₀).isClosed_topologicalClosure.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hcl {T : H →L[ℂ] H} (hS : ∀ y ∈ S₀, T y ∈ Submodule.span ℂ S₀) :
      K ∈ Module.End.invtSubmodule (T : Module.End ℂ H) := (Module.End.mem_invtSubmodule _).mpr <|
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun y hy ↦ (Submodule.span ℂ S₀).le_topologicalClosure (hS y hy))
      ((Submodule.span ℂ S₀).isClosed_topologicalClosure.preimage T.continuous)
  have hinvM {T : H →L[ℂ] H} (hTM : T ∈ M) := hcl (T := T) fun _ ⟨a, v, hv⟩ ↦
    hv ▸ Submodule.subset_span ⟨⟨T, hTM⟩ * a, v, rfl⟩
  have hinvC {B : H →L[ℂ] H} (hB : B ∈ M.commutant) := hcl (T := B) fun _ ⟨a, v, hv⟩ ↦
    hv ▸ Submodule.subset_span ⟨a, B v,
      (show B (a.1 (e.1 v)) = a.1 (B (e.1 v)) from
        (DFunLike.congr_fun (mem_commutant_iff.mp hB a.1 a.2) (e.1 v)).symm).trans
        (congrArg a.1 (DFunLike.congr_fun (mem_commutant_iff.mp hB e.1 e.2) v).symm)⟩
  let Z : H →L[ℂ] H := K.starProjection
  have hred {T : H →L[ℂ] H} (h1 : K ∈ Module.End.invtSubmodule (T : Module.End ℂ H))
      (h2 : K ∈ Module.End.invtSubmodule ((star T : H →L[ℂ] H) : Module.End ℂ H)) :
      T * Z = Z * T := (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨h1, by simpa [← ContinuousLinearMap.star_eq_adjoint] using h2⟩)).eq.symm
  have hZc : Z ∈ M.commutant := mem_commutant_iff.mpr fun _ hT ↦
    hred (hinvM hT) (hinvM (star_mem hT))
  have hZm : Z ∈ M := M.commutant_commutant ▸ mem_commutant_iff.mpr fun _ hB ↦
    hred (hinvC hB) (hinvC (star_mem hB))
  have hZcent : StarProjection.IsCentralStarProjection (⟨Z, hZm⟩ : M) :=
    ⟨⟨Subtype.ext (isStarProjection_starProjection (U := K)).isIdempotentElem.eq,
      Subtype.ext (isStarProjection_starProjection (U := K)).isSelfAdjoint.star_eq⟩,
      fun a ↦ Subtype.ext (mem_commutant_iff.mp hZc a.1 a.2)⟩
  rcases hM.eq_zero_or_eq_one hZcent with hZ0 | hZ1
  · apply he0; ext x
    have hZex : Z (e.1 x) = e.1 x := Submodule.starProjection_eq_self_iff.mpr
      ((Submodule.span ℂ S₀).le_topologicalClosure (Submodule.subset_span ⟨1, x, rfl⟩))
    have hZv : Z = 0 := congrArg Subtype.val hZ0; rw [hZv, zero_apply] at hZex; exact hZex.symm
  · apply hf0; ext y
    have hfy : f.1 y ∈ Kᗮ := (Submodule.mem_orthogonal K _).mpr fun u hu ↦
      closure_minimal (fun v hv ↦ Submodule.span_induction (p := fun w _ ↦ ⟪w, f.1 y⟫_ℂ = 0)
        (by rintro _ ⟨a, x, rfl⟩
            rw [← (isStarProjection_coe hf).isSelfAdjoint.star_eq,
              ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
            change ⟪(f * a * e).1 x, y⟫_ℂ = 0; rw [congrArg Subtype.val (hzero a)]; simp)
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun c _ _ hw ↦ by rw [inner_smul_left, hw, mul_zero]) hv)
        (isClosed_singleton.preimage (continuous_id.inner continuous_const)) hu
    have hZfy : Z (f.1 y) = 0 := Submodule.eq_starProjection_of_mem_of_inner_eq_zero K.zero_mem
      fun w hw ↦ by rw [sub_zero]; exact (Submodule.mem_orthogonal' K _).mp hfy w hw
    have hZv : Z = 1 := congrArg Subtype.val hZ1; rwa [hZv, one_apply_eq_self] at hZfy

/-- Every corner of a projection-central concrete von Neumann algebra at a nonzero $*$-projection
is projection-central. -/
theorem isProjectionCentral_cornerVonNeumannAlgebra {M : VonNeumannAlgebra H}
    (hM : StarProjection.IsProjectionCentral M) {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    StarProjection.IsProjectionCentral
      (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) := by
  let hp' := isStarProjection_coe hp; let ι := cornerEmbed M p.2 hp'
  have hι_inj := cornerEmbed_injective M p.2 hp'; rw [StarProjection.isProjectionCentral_iff]
  refine ⟨fun h10 ↦ hp0 (Subtype.ext <| by
    simpa [liftCornerOp_one hp', liftCornerOp_zero] using
      congrArg (fun x : cornerVonNeumannAlgebra M p.2 hp' ↦ liftCornerOp p.1 x.1) h10),
    fun z hz ↦ ?_⟩
  by_contra hne; push Not at hne
  have h1z := (StarProjection.projLe_one_right z).isStarProjection_sub hz.isStarProjection (.one _)
  obtain ⟨a, ha⟩ := exists_mul_ne_zero_of_isProjectionCentral hM (h1z.map ι)
    (fun h ↦ hne.1 (hι_inj (h.trans (map_zero ι).symm)))
    (fun h ↦ hne.2 (sub_eq_zero.mp (hι_inj (h.trans (map_zero ι).symm))).symm)
  let aC : cornerVonNeumannAlgebra M p.2 hp' :=
    ⟨compressOp p.1 a.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp' a.2⟩
  apply ha; rw [show ι (1 - z) * a * ι z = ι ((1 - z) * aC * z) from Subtype.ext <| by
    change liftCornerOp p.1 (1 - z).1 * a.1 * liftCornerOp p.1 z.1 =
      liftCornerOp p.1 ((1 - z).1 * compressOp p.1 a.1 * z.1)
    rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp']
    simp only [← mul_assoc]
    rw [(mul_liftCornerOp_eq hp' (1 - z).1).2, mul_assoc _ p.1, (mul_liftCornerOp_eq hp' z.1).1],
    show (1 - z) * aC * z = 0 by
      rw [mul_assoc, hz.mul_comm aC, ← mul_assoc, sub_mul, one_mul,
        hz.isStarProjection.isIdempotentElem.eq, sub_self, zero_mul], map_zero]

/-- **Murray–von Neumann projection comparability (under standard Lean axioms):** in any
projection-central concrete
von Neumann algebra `M`, any two $*$-projections $e, f \in M$ are comparable. -/
theorem murrayVonNeumannSubequiv_or_of_isProjectionCentral {M : VonNeumannAlgebra H}
    (hM : StarProjection.IsProjectionCentral M) {e f : M} (he : IsStarProjection e)
    (hf : IsStarProjection f) :
    StarProjection.MurrayVonNeumannSubequiv e f ∨ StarProjection.MurrayVonNeumannSubequiv f e := by
  let P : Set (Set M) := {S | (∀ v ∈ S, IsPartialIsometry v ∧
      StarProjection.ProjLe (star v * v) e ∧ StarProjection.ProjLe (v * star v) f) ∧
    S.Pairwise fun v w ↦ (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0}
  obtain ⟨S, hSmax⟩ := zorn_subset P fun c hc hch ↦ ⟨⋃₀ c, ⟨fun v ⟨T, hTc, hvT⟩ ↦ (hc hTc).1 v hvT,
    fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ (hch.total hT₁ hT₂).elim
      (fun h ↦ (hc hT₂).2 (h hv) hw hne) (fun h ↦ (hc hT₁).2 hv (h hw) hne)⟩,
    fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hSP := hSmax.prop
  let U_src (v : S) := cornerSubspace (star v.1.1 * v.1.1)
  let U_rng (v : S) := cornerSubspace (v.1.1 * star v.1.1)
  have horth {a b : H →L[ℂ] H} (ha : IsStarProjection a) (hab : a * b = 0) {x y : H}
      (hx : x ∈ cornerSubspace a) (hy : y ∈ cornerSubspace b) : ⟪x, y⟫_ℂ = 0 := by
    rw [← mem_cornerSubspace_iff.mp hx, ← mem_cornerSubspace_iff.mp hy,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ha.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hab, zero_apply, inner_zero_right]
  have hU_src : OrthogonalFamily ℂ (fun v : S ↦ U_src v) (fun v ↦ (U_src v).subtypeₗᵢ) :=
    fun v w hvw x y ↦ horth (isStarProjection_coe (hSP.1 v.1 v.2).1.isStarProjection_star_mul_self)
      (congrArg Subtype.val (hSP.2 v.2 w.2 (Subtype.coe_ne_coe.mpr hvw)).1) x.2 y.2
  have hU_rng : OrthogonalFamily ℂ (fun v : S ↦ U_rng v) (fun v ↦ (U_rng v).subtypeₗᵢ) :=
    fun v w hvw x y ↦ horth (isStarProjection_coe (hSP.1 v.1 v.2).1.isStarProjection_mul_star_self)
      (congrArg Subtype.val (hSP.2 v.2 w.2 (Subtype.coe_ne_coe.mpr hvw)).2) x.2 y.2
  have hv_rng (v : S) (x : H) : v.1.1 x ∈ U_rng v := mem_cornerSubspace_iff.mpr <|
    DFunLike.congr_fun (congrArg Subtype.val (hSP.1 v.1 v.2).1.mul_star_mul_self) x
  have hv_src (v : S) (x : H) : (star v.1.1 * v.1.1) x ∈ U_src v := mem_cornerSubspace_iff.mpr <|
    DFunLike.congr_fun (congrArg Subtype.val
      (hSP.1 v.1 v.2).1.isStarProjection_star_mul_self.isIdempotentElem.eq) x
  have hv_norm (v : S) (x : H) : ‖v.1.1 x‖ = ‖(star v.1.1 * v.1.1) x‖ := by
    rw [← show v.1.1 ((star v.1.1 * v.1.1) x) = v.1.1 x from
      DFunLike.congr_fun (congrArg Subtype.val (hSP.1 v.1 v.2).1.mul_star_mul_self) x]
    exact norm_eq_of_mem_initial (mem_cornerSubspace_iff.mp (hv_src v x))
  have hs_le (x : H) (F : Finset S) : ∑ v ∈ F, ‖v.1.1 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    let q (v : S) : U_src v := ⟨(star v.1.1 * v.1.1) x, hv_src v x⟩
    set A : ℝ := ∑ v ∈ F, ‖v.1.1 x‖ ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsn : ‖∑ v ∈ F, (q v : H)‖ ^ 2 = A := (hU_src.norm_sum q F).trans <| Finset.sum_congr rfl
      fun v _ ↦ by change ‖(star v.1.1 * v.1.1) x‖ ^ 2 = ‖v.1.1 x‖ ^ 2; rw [hv_norm v x]
    have hin : ⟪x, ∑ v ∈ F, (q v : H)⟫_ℂ = (A : ℂ) := by
      rw [inner_sum, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      change ⟪x, (star v.1.1 * v.1.1) x⟫_ℂ = _
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; simp
    have hcs : A ≤ ‖x‖ * ‖∑ v ∈ F, (q v : H)‖ := by
      rw [← show ‖(A : ℂ)‖ = A by rw [Complex.norm_real, Real.norm_of_nonneg hA_nn], ← hin]
      exact norm_inner_le_norm _ _
    nlinarith [(pow_le_pow_left₀ hA_nn hcs 2).trans_eq (by rw [mul_pow, hsn])]
  have hsum_v (x : H) : Summable fun v : S ↦ v.1.1 x :=
    (hU_rng.summable_iff_norm_sq_summable (fun v ↦ ⟨v.1.1 x, hv_rng v x⟩)).mpr
      (summable_of_sum_le (fun _ ↦ sq_nonneg _) (hs_le x))
  have hmap {A : H →L[ℂ] H} {g : S → H} {y : H} (hg : HasSum g y) :
      HasSum (fun v ↦ A (g v)) (A y) := hg.map A.toLinearMap.toAddMonoidHom A.continuous
  let W : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' v : S, v.1.1 x
      map_add' := fun x y ↦ by simp_rw [map_add]; exact (hsum_v x).tsum_add (hsum_v y)
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, RingHom.id_apply]; exact ((hsum_v x).hasSum.const_smul c).tsum_eq }
    1 fun x ↦ by
      rw [one_mul]
      refine le_of_tendsto (hsum_v x).hasSum.norm (Filter.Eventually.of_forall fun F ↦ ?_)
      have hF : ‖∑ v ∈ F, v.1.1 x‖ ^ 2 = ∑ v ∈ F, ‖v.1.1 x‖ ^ 2 :=
        hU_rng.norm_sum (fun v ↦ ⟨v.1.1 x, hv_rng v x⟩) F
      nlinarith [hs_le x F, norm_nonneg (∑ v ∈ F, v.1.1 x), norm_nonneg x]
  let Wm : M := ⟨W, M.commutant_commutant ▸ mem_commutant_iff.mpr fun B hB ↦
    ContinuousLinearMap.ext fun x ↦ by
      change B (∑' v : S, v.1.1 x) = ∑' v : S, v.1.1 (B x)
      rw [← (hmap (A := B) (hsum_v x).hasSum).tsum_eq]
      exact tsum_congr fun v ↦ (DFunLike.congr_fun (mem_commutant_iff.mp hB v.1.1 v.1.2) x).symm⟩
  have hW_src_v (v : S) (x : H) : W ((star v.1.1 * v.1.1) x) = v.1.1 x := by
    change ∑' w : S, w.1.1 ((star v.1.1 * v.1.1) x) = v.1.1 x
    rw [tsum_eq_single v fun w hw ↦ by
      change (w.1 * (star v.1 * v.1)).1 x = 0
      rw [show w.1 * (star v.1 * v.1) = 0 by
        rw [← (hSP.1 w.1 w.2).1.mul_star_mul_self, mul_assoc w.1, mul_assoc w.1,
          (hSP.2 w.2 v.2 (Subtype.coe_ne_coe.mpr hw)).1, mul_zero]]; simp]
    exact DFunLike.congr_fun (congrArg Subtype.val (hSP.1 v.1 v.2).1.mul_star_mul_self) x
  have hstarW_v (v : S) (x : H) : star W (v.1.1 x) = (star v.1.1 * v.1.1) x := by
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    let g : H →+ ℂ := ⟨⟨fun z ↦ ⟪z, v.1.1 x⟫_ℂ, inner_zero_left _⟩, fun _ _ ↦ inner_add_left _ _ _⟩
    have hs1 : HasSum (fun w : S ↦ ⟪w.1.1 y, v.1.1 x⟫_ℂ) ⟪W y, v.1.1 x⟫_ℂ :=
      (hsum_v y).hasSum.map g (continuous_id.inner continuous_const)
    have hs2 : HasSum (fun w : S ↦ ⟪w.1.1 y, v.1.1 x⟫_ℂ) ⟪v.1.1 y, v.1.1 x⟫_ℂ :=
      hasSum_single v fun w hw ↦ hU_rng hw ⟨w.1.1 y, hv_rng w y⟩ ⟨v.1.1 x, hv_rng v x⟩
    rw [hs1.unique hs2, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hsum_src (x : H) : HasSum (fun v : S ↦ (star v.1.1 * v.1.1) x) ((star W * W) x) := by
    have h := hmap (A := star W) (hsum_v x).hasSum; simp_rw [hstarW_v] at h; exact h
  have hW_pi : IsPartialIsometry Wm := by
    rw [TauCeti.isPartialIsometry_iff]; apply Subtype.ext; ext x
    have hs := hmap (A := W) (hsum_src x); simp_rw [hW_src_v] at hs
    exact hs.unique (hsum_v x).hasSum
  have hW_le_e : StarProjection.ProjLe (star Wm * Wm) e := by
    have hWe : W * e.1 = W := ContinuousLinearMap.ext fun x ↦ by
      change ∑' v : S, v.1.1 (e.1 x) = ∑' v : S, v.1.1 x
      refine tsum_congr fun v ↦ DFunLike.congr_fun (congrArg Subtype.val (show v.1 * e = v.1 by
        rw [← (hSP.1 v.1 v.2).1.mul_star_mul_self, mul_assoc v.1 (star v.1) v.1,
          mul_assoc v.1 (star v.1 * v.1) e, (hSP.1 v.1 v.2).2.1.mul_eq])) x
    exact Subtype.ext (by change star W * W * e.1 = star W * W; rw [mul_assoc, hWe])
  have hW_le_f : StarProjection.ProjLe (Wm * star Wm) f := by
    have hfW : f.1 * W = W := ContinuousLinearMap.ext fun x ↦ by
      have hs := hmap (A := f.1) (hsum_v x).hasSum
      have heq (v : S) : f.1 (v.1.1 x) = v.1.1 x := DFunLike.congr_fun (congrArg Subtype.val (show
        f * v.1 = v.1 by rw [← (hSP.1 v.1 v.2).1.mul_star_mul_self, ← mul_assoc,
          (hSP.1 v.1 v.2).2.2.mul_eq_right (hSP.1 v.1 v.2).1.isStarProjection_mul_star_self hf])) x
      simp_rw [heq] at hs; exact hs.unique (hsum_v x).hasSum
    rw [StarProjection.projLe_iff_mul_eq_right hW_pi.isStarProjection_mul_star_self hf]
    exact Subtype.ext (by change f.1 * (W * star W) = W * star W; rw [← mul_assoc, hfW])
  have hv_le_src (v : S) : (star Wm * Wm) * (star v.1 * v.1) = star v.1 * v.1 := Subtype.ext <|
    ContinuousLinearMap.ext fun x ↦ by
      change star W (W ((star v.1.1 * v.1.1) x)) = (star v.1.1 * v.1.1) x; rw [hW_src_v, hstarW_v]
  have hv_le_rng (v : S) : (Wm * star Wm) * (v.1 * star v.1) = v.1 * star v.1 := Subtype.ext <|
    ContinuousLinearMap.ext fun x ↦ by
      change W (star W (v.1.1 (star v.1.1 x))) = v.1.1 (star v.1.1 x); rw [hstarW_v, hW_src_v]
  let e' : M := e - star Wm * Wm; let f' : M := f - Wm * star Wm
  have he' := hW_le_e.isStarProjection_sub hW_pi.isStarProjection_star_mul_self he
  have hf' := hW_le_f.isStarProjection_sub hW_pi.isStarProjection_mul_star_self hf
  by_cases he'0 : e' = 0
  · exact Or.inl ⟨Wm * star Wm, hW_pi.isStarProjection_mul_star_self, hW_le_f,
      ⟨Wm, (sub_eq_zero.mp he'0).symm, rfl⟩⟩
  · by_cases hf'0 : f' = 0
    · exact Or.inr ⟨star Wm * Wm, hW_pi.isStarProjection_star_mul_self, hW_le_e,
        ⟨star Wm, by simpa using (sub_eq_zero.mp hf'0).symm, by simp⟩⟩
    · exfalso; obtain ⟨a, ha⟩ := exists_mul_ne_zero_of_isProjectionCentral hM hf' he'0 hf'0
      let T : M := f' * a * e'; let u : M := ⟨T.1.polarFactor, M.polarFactor_mem T.2⟩
      have hu_src_eq : (star u * u).1 = T.1.kerᗮ.starProjection := by
        change star T.1.polarFactor * T.1.polarFactor = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
          T.1.adjoint_polarFactor_comp_polarFactor]
      have hu_rng_eq : (u * star u).1 = T.1.range.topologicalClosure.starProjection := by
        change T.1.polarFactor * star T.1.polarFactor = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
          T.1.polarFactor_comp_adjoint_polarFactor]
      have hu_pi : IsPartialIsometry u := by
        have h1 : IsPartialIsometry u.1 := ContinuousLinearMap.isPartialIsometry_iff_starMul.mp
          (ContinuousLinearMap.isPartialIsometry_iff_isStarProjection_adjoint_comp_self.mpr <| by
            rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
            change IsStarProjection (star u * u).1; rw [hu_src_eq]
            exact isStarProjection_starProjection)
        rw [TauCeti.isPartialIsometry_iff]; exact Subtype.ext h1.mul_star_mul_self
      have hu_ne : u ≠ 0 := fun hu0 ↦ ha <| Subtype.ext <| by
        have hu0' : T.1.polarFactor = 0 := congrArg Subtype.val hu0
        rw [T.1.polarFactor_comp_modulus.symm, hu0']; simp
      have hu_src : StarProjection.ProjLe (star u * u) e' := by
        rw [StarProjection.projLe_iff]; apply Subtype.ext
        rw [MulMemClass.coe_mul, hu_src_eq,
          ← starProjection_cornerSubspace_eq (isStarProjection_coe he')]
        refine T.1.kerᗮ.starProjection_comp_starProjection_of_le ?_
        have horth := Submodule.orthogonal_le (show (cornerSubspace e'.1)ᗮ ≤ T.1.ker from
          fun x hx ↦ by
            have he'x : e'.1 x = 0 := by
              rw [← starProjection_cornerSubspace_eq (isStarProjection_coe he')]
              exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
                (cornerSubspace e'.1).zero_mem fun y hy ↦ by
                  rw [sub_zero]; exact (Submodule.mem_orthogonal' _ _).mp hx y hy
            change (f'.1 * a.1) (e'.1 x) = 0; rw [he'x, map_zero])
        rwa [Submodule.orthogonal_orthogonal_eq_closure,
          (isClosed_cornerSubspace e'.1).submodule_topologicalClosure_eq] at horth
      have hu_rng : StarProjection.ProjLe (u * star u) f' := by
        rw [StarProjection.projLe_iff]; apply Subtype.ext
        rw [MulMemClass.coe_mul, hu_rng_eq,
          ← starProjection_cornerSubspace_eq (isStarProjection_coe hf')]
        refine T.1.range.topologicalClosure.starProjection_comp_starProjection_of_le
          (closure_minimal ?_ (isClosed_cornerSubspace f'.1))
        rintro _ ⟨x, rfl⟩; change T.1 x ∈ cornerSubspace f'.1; rw [mem_cornerSubspace_iff]
        change (f'.1 * (f'.1 * a.1 * e'.1)) x = (f'.1 * a.1 * e'.1) x
        rw [← mul_assoc, ← mul_assoc, (isStarProjection_coe hf').isIdempotentElem.eq]
      have hsrc0 : (star u * u) * (star Wm * Wm) = 0 := by
        rw [← hu_src.mul_eq, mul_assoc, hW_le_e.sub_mul hW_pi.isStarProjection_star_mul_self he,
          mul_zero]
      have hrng0 : (u * star u) * (Wm * star Wm) = 0 := by
        rw [← hu_rng.mul_eq, mul_assoc, hW_le_f.sub_mul hW_pi.isStarProjection_mul_star_self hf,
          mul_zero]
      have hinsP : insert u S ∈ P := ⟨by
        rintro v (rfl | hvS)
        · exact ⟨hu_pi, hu_src.trans (by
              rw [StarProjection.projLe_iff, sub_mul, he.isIdempotentElem.eq, hW_le_e.mul_eq]),
            hu_rng.trans (by
              rw [StarProjection.projLe_iff, sub_mul, hf.isIdempotentElem.eq, hW_le_f.mul_eq])⟩
        · exact hSP.1 v hvS, by
        have horth_uv (v : S) :
            (star u * u) * (star v.1 * v.1) = 0 ∧ (u * star u) * (v.1 * star v.1) = 0 :=
          ⟨by rw [← hv_le_src v, ← mul_assoc, hsrc0, zero_mul],
           by rw [← hv_le_rng v, ← mul_assoc, hrng0, zero_mul]⟩
        rintro v (rfl | hv) w (rfl | hw) hne
        · exact absurd rfl hne
        · exact horth_uv ⟨w, hw⟩
        · exact ⟨StarProjection.mul_eq_zero_symm_of_isStarProjection
              hu_pi.isStarProjection_star_mul_self (hSP.1 v hv).1.isStarProjection_star_mul_self
              (horth_uv ⟨v, hv⟩).1,
            StarProjection.mul_eq_zero_symm_of_isStarProjection
              hu_pi.isStarProjection_mul_star_self (hSP.1 v hv).1.isStarProjection_mul_star_self
              (horth_uv ⟨v, hv⟩).2⟩
        · exact hSP.2 hv hw hne⟩
      have huS : u ∈ S := hSmax.eq_of_le hinsP (Set.subset_insert u S) ▸ Set.mem_insert u S
      exact hu_ne (star_mul_self_eq_zero.mp <| by
        rw [← hv_le_src ⟨u, huS⟩]
        exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          hu_pi.isStarProjection_star_mul_self hW_pi.isStarProjection_star_mul_self hsrc0)

/-- The rescaled dimension function $D_p(x) = D(p)^{-1} D(\iota_p(x))$ on $p M p$. -/
noncomputable def cornerDimension {M : VonNeumannAlgebra H} (D : M → ℝ≥0∞) {p : M}
    (hp : IsStarProjection p) (x : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    ℝ≥0∞ := (D p)⁻¹ * D ⟨liftCornerOp p.1 x.1, x.2⟩

/-- Definitional unfolding of `VonNeumannAlgebra.cornerDimension`. -/
theorem cornerDimension_def {M : VonNeumannAlgebra H} (D : M → ℝ≥0∞) {p : M}
    (hp : IsStarProjection p) (x : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    cornerDimension D hp x = (D p)⁻¹ * D ⟨liftCornerOp p.1 x.1, x.2⟩ := rfl

/-- **Under standard Lean axioms, corner Type $\mathrm{II}_1$ preservation:** if $(M, D)$ is a
Type $\mathrm{II}_1$
factor and $p \in M$ is a nonzero $*$-projection, then $(p M p, D_p)$ is Type $\mathrm{II}_1$. -/
theorem isTypeII1Factor_cornerVonNeumannAlgebra {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    StarProjection.IsTypeII1Factor (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp))
      (cornerDimension D hp) := by
  let hp' := isStarProjection_coe hp; let ι := cornerEmbed M p.2 hp'
  have hι_inj := cornerEmbed_injective M p.2 hp'
  have hι_projLe (x : cornerVonNeumannAlgebra M p.2 hp') : StarProjection.ProjLe (ι x) p :=
    Subtype.ext (mul_liftCornerOp_eq hp' x.1).2
  have hsurj {r : M} (hr : IsStarProjection r) (hrp : StarProjection.ProjLe r p) :
      ∃ q : cornerVonNeumannAlgebra M p.2 hp', IsStarProjection q ∧ ι q = r := by
    let q : cornerVonNeumannAlgebra M p.2 hp' :=
      ⟨compressOp p.1 r.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp' r.2⟩
    have hιq : ι q = r := Subtype.ext <| by
      have hpr : p.1 * r.1 = r.1 := congrArg Subtype.val (hrp.mul_eq_right hr hp)
      have hrp' : r.1 * p.1 = r.1 := congrArg Subtype.val hrp.mul_eq
      change liftCornerOp p.1 (compressOp p.1 r.1) = r.1
      rw [liftCornerOp_compressOp hp', hpr, hrp']
    exact ⟨q, ⟨hι_inj (by rw [map_mul, hιq, hr.isIdempotentElem.eq]),
      hι_inj (by rw [map_star, hιq, hr.isSelfAdjoint.star_eq])⟩, hιq⟩
  have hD := hT.2.2.1; have hDp0 : D p ≠ 0 := (hD.pos_of_ne_zero hp hp0).ne'
  have hDp1 : D p ≤ 1 := by
    have hm : D p ∈ StarProjection.dimensionRange M D :=
      StarProjection.mem_dimensionRange_iff.mpr ⟨p, hp, rfl⟩
    rwa [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
  have hDp_top : D p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hDp1
  have hinv : (D p)⁻¹ * D p = 1 := ENNReal.inv_mul_cancel hDp0 hDp_top
  refine ⟨isProjectionCentral_cornerVonNeumannAlgebra hT.1 hp hp0, fun q hq ↦ ?_,
    ⟨by change (D p)⁻¹ * D (ι 0) = 0; rw [map_zero, hD.apply_zero, mul_zero],
      fun q hq hq0 ↦ ENNReal.mul_pos (ENNReal.inv_pos.mpr hDp_top).ne'
        (hD.pos_of_ne_zero (hq.map ι) (fun h ↦ hq0 (hι_inj (h.trans (map_zero ι).symm)))).ne',
      fun q₁ q₂ hq₁ hq₂ hq12 ↦ by
        change (D p)⁻¹ * D (ι (q₁ + q₂)) = (D p)⁻¹ * D (ι q₁) + (D p)⁻¹ * D (ι q₂)
        have hadd : ι (q₁ + q₂) = ι q₁ + ι q₂ := ι.map_add' q₁ q₂
        have hmul0 : ι q₁ * ι q₂ = 0 := by
          have hm : ι (q₁ * q₂) = ι q₁ * ι q₂ := ι.map_mul' q₁ q₂
          have hz : ι 0 = 0 := ι.map_zero'
          rw [← hm, hq12, hz]
        rw [hadd, hD.map_add_of_mul_eq_zero (hq₁.map ι) (hq₂.map ι) hmul0, mul_add],
      fun q₁ q₂ hq₁ hq₂ heq ↦ by
        change (D p)⁻¹ * D (ι q₁) = (D p)⁻¹ * D (ι q₂)
        rw [hD.congr_of_murrayVonNeumannEquiv (hq₁.map ι) (hq₂.map ι) (heq.map ι)],
      fun q hq ↦ by
        change (D p)⁻¹ * D (ι q) < ⊤
        exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left
          (hD.mono_of_projLe hp (hq.isStarProjection.map ι) (hι_projLe q)) zero_le).trans hinv.le)
          ENNReal.one_lt_top⟩, ?_⟩
  · apply hT.2.1 (ι q)
    refine ⟨fun h0 ↦ hq.ne_zero (hι_inj (h0.trans (map_zero ι).symm)),
      hq.isStarProjection.map ι, fun r hr hrq ↦ ?_⟩
    obtain ⟨q', hq', hιq'⟩ := hsurj hr (hrq.trans (hι_projLe q))
    rcases hq.eq_zero_or_eq_of_projLe hq' (hι_inj (by rw [map_mul, hιq', hrq.mul_eq])) with
      rfl | rfl
    · exact Or.inl (by rw [← hιq', map_zero])
    · exact Or.inr hιq'.symm
  · ext t; rw [StarProjection.mem_dimensionRange_iff, StarProjection.mem_typeII1Range_iff]
    refine ⟨fun ⟨q, hq, ht⟩ ↦ ht ▸ (mul_le_mul_of_nonneg_left
      (hD.mono_of_projLe hp (hq.map ι) (hι_projLe q)) zero_le).trans hinv.le, fun ht ↦ ?_⟩
    obtain ⟨r₀, hr₀, hDr₀⟩ := StarProjection.mem_dimensionRange_iff.mp
      (show t * D p ∈ StarProjection.dimensionRange M D by
        rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff]
        exact (mul_le_mul_of_nonneg_right ht zero_le).trans (by simpa using hDp1))
    rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hT.1 hr₀ hp with hsub | hsub
    · obtain ⟨r, hr, hrp, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
      obtain ⟨q, hq, hιq⟩ := hsurj hr hrp; refine ⟨q, hq, ?_⟩; change (D p)⁻¹ * D (ι q) = t
      rw [hιq, ← hD.congr_of_murrayVonNeumannEquiv hr₀ hr heq, hDr₀, mul_comm t, ← mul_assoc,
        hinv, one_mul]
    · obtain ⟨s, hs, hsr₀, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
      have hDp_le : D p ≤ t * D p := calc
        D p = D s := hD.congr_of_murrayVonNeumannEquiv hp hs heq
        _ ≤ D r₀ := hD.mono_of_projLe hr₀ hs hsr₀
        _ = t * D p := hDr₀
      have ht1 : t = 1 := le_antisymm ht <| calc
        (1 : ℝ≥0∞) = (D p)⁻¹ * D p := hinv.symm
        _ ≤ (D p)⁻¹ * (t * D p) := mul_le_mul_of_nonneg_left hDp_le zero_le
        _ = t := by rw [mul_comm t, ← mul_assoc, hinv, one_mul]
      exact ⟨1, .one _, by
        change (D p)⁻¹ * D (ι 1) = t; rw [show ι 1 = p from Subtype.ext (liftCornerOp_one hp'),
          hinv, ht1]⟩

end CornerAlgebras

end

end VonNeumannAlgebra
