module

public import PaperLib.Algebra.LeavittPathAlgebra.Grading
public import PaperLib.Algebra.Star.FormParameter
public import Mathlib.Algebra.Star.StarAlgHom
public import TauCeti.Algebra.Star.PartialIsometry
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic

import Mathlib.Algebra.Star.BigOperators

/-!
# Canonical Path-Reversal Involution and `⋆`-Algebra Universal Property of Leavitt Path Algebras

For a semiring or commutative ring `R` equipped with a ring involution `r ↦ star r` and a quiver
`Q` with involutive arrow reversal (or the doubled quiver `Quiver.Symmetrify E` of a quiver `E`),
this module equips `TauCeti.pathAlgebra` and `TauCeti.leavittPathAlgebra` with their canonical
conjugate-linear path-reversal involutions, establishes partial-isometry and star-projection laws
for self-adjoint Cuntz--Krieger families and canonical generators, and proves the universal
`⋆`-algebra factorization property of `TauCeti.leavittPathAlgebra R E`.

## Main declarations

* `TauCeti.PathAlgebra.instStar`, `TauCeti.PathAlgebra.instStarRing`,
  `TauCeti.PathAlgebra.instStarModule`, `TauCeti.PathAlgebra.star_single`: conjugate-linear
  path-reversal involution on `TauCeti.pathAlgebra k Q` and on `Quiver.Symmetrify E`.
* `TauCeti.CuntzKriegerFamily.IsSelfAdjoint`, `TauCeti.oneLoopScaledCKFamily`: self-adjoint
  Cuntz--Krieger `E`-families, star-projection and partial-isometry laws, and `ℚ`-witnesses.
* `TauCeti.star_mem_doubledGrade`, `TauCeti.star_mem_doubledGrade_iff`,
  `TauCeti.star_doubledGrade_iff`, `TauCeti.image_star_doubledGrade`: degree reversal of
  `doubledGrade R E` under `star`.
* `TauCeti.LeavittPathAlgebra.instIsStarClosedLeavittIdeal`,
  `TauCeti.LeavittPathAlgebra.instStarModule`, `TauCeti.LeavittPathAlgebra.mkStarAlgHom`,
  `TauCeti.LeavittPathAlgebra.isSelfAdjoint_canonicalCKFamily`,
  `TauCeti.LeavittPathAlgebra.star_mem_grade`, `TauCeti.LeavittPathAlgebra.star_mem_grade_iff`,
  `TauCeti.LeavittPathAlgebra.image_star_grade`: star-ring descent, canonical projections and
  partial isometries, ghost-monomial adjoint swap, and `ℤ`-grading degree reversal.
* `TauCeti.LeavittPathAlgebra.starAlgHom_ext`,
  `TauCeti.LeavittPathAlgebra.lift_map_star_iff_isSelfAdjoint`,
  `TauCeti.LeavittPathAlgebra.liftStarAlgHom`, `TauCeti.LeavittPathAlgebra.liftStarAlgEquiv`:
  universal `⋆`-algebra lifting and bijection with self-adjoint Cuntz--Krieger `E`-families.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra

universe u v w z

/-! ### 1. Path-reversal involution on `pathAlgebra k Q` and `Symmetrify E` -/

namespace PathAlgebra

section Star

variable {k : Type w} {Q : Type u} [Semiring k] [StarRing k] [Quiver.{v} Q]
  [HasInvolutiveReverse Q]

/-- Coordinatewise conjugate path-reversal star operation on `pathAlgebra k Q` for any quiver `Q`
with involutive arrow reversal, sending `∑_γ c_γ γ` to `∑_γ (star c_γ) γ.reverse`. -/
noncomputable instance instStar : Star (pathAlgebra k Q) where
  star f := ((pathAlgebraBasis k Q).repr f).sum fun x c ↦ single x.reverse (star c)

/-- Explicit path-basis coordinate expansion of `star` on `pathAlgebra k Q`. -/
theorem star_def (f : pathAlgebra k Q) :
    star f = ((pathAlgebraBasis k Q).repr f).sum fun x c ↦ single x.reverse (star c) := rfl

/-- Path reversal on a single-path element `single x c` conjugates `c` and reverses `x`. -/
@[simp, grind =] theorem star_single (x : Quiver.TotalPath Q) (c : k) :
    star (single x c : pathAlgebra k Q) = single x.reverse (star c) := by
  rw [star_def, pathAlgebraBasis_repr_single, Finsupp.sum_single_index (by simp)]

private theorem star_zero_aux : star (0 : pathAlgebra k Q) = 0 := by
  rw [star_def, map_zero, Finsupp.sum_zero_index]

private theorem star_add_aux (f g : pathAlgebra k Q) : star (f + g) = star f + star g := by
  rw [star_def, star_def, star_def, map_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [star_add, single_add])

private theorem star_involutive_aux (f : pathAlgebra k Q) : star (star f) = f := by
  induction f using PathAlgebra.induction_linear with
  | zero => rw [star_zero_aux, star_zero_aux]
  | add f g hf hg => rw [star_add_aux, star_add_aux, hf, hg]
  | single x c => rw [star_single, star_single, Quiver.TotalPath.reverse_reverse, star_star]

/-- Additive star-monoid structure on `pathAlgebra k Q` induced by involutive path reversal and
coefficient conjugation. -/
noncomputable instance instStarAddMonoid : StarAddMonoid (pathAlgebra k Q) where
  star_involutive := by exact star_involutive_aux
  star_add := by exact star_add_aux

/-- Multiplicative star structure on `pathAlgebra k Q`: path reversal reverses composable
concatenations while preserving non-composability, and `star` anti-distributes over scalar
products. -/
noncomputable instance instStarMul : StarMul (pathAlgebra k Q) where
  star_involutive := by exact star_involutive_aux
  star_mul f g := by
    induction f using PathAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ => rw [add_mul, star_add, star_add, mul_add, hf₁, hf₂]
    | single x a =>
      induction g using PathAlgebra.induction_linear with
      | zero => simp
      | add g₁ g₂ hg₁ hg₂ => rw [mul_add, star_add, star_add, add_mul, hg₁, hg₂]
      | single y b =>
        rw [single_mul_single, star_single, star_single, single_mul_single,
          ← Quiver.TotalPath.map_reverse_mul?]
        cases x.mul? y <;> simp

/-- Canonical `StarRing` structure on `pathAlgebra k Q` (valid non-unitally for arbitrary `Q` and
unitally whenever `[Finite Q]`). -/
noncomputable instance instStarRing : StarRing (pathAlgebra k Q) where
  star_add := by exact star_add_aux

/-- Path reversal sends a basis path `ofPath x` in `pathAlgebra k Q` to `ofPath x.reverse`. -/
@[simp, grind =] theorem star_ofPath (x : Quiver.TotalPath Q) :
    star (ofPath x : pathAlgebra k Q) = ofPath x.reverse := by
  rw [ofPath_eq_single, star_single, star_one, ← ofPath_eq_single]

/-- Every vertex idempotent in `pathAlgebra k Q` is self-adjoint under path reversal. -/
@[simp] theorem star_vertexIdempotent (v : Q) :
    star (vertexIdempotent k v : pathAlgebra k Q) = vertexIdempotent k v := by
  rw [vertexIdempotent_eq_ofPath, star_ofPath, Quiver.TotalPath.reverse_mk, Path.reverse,
    ← vertexIdempotent_eq_ofPath]

/-- Path reversal sends an arrow basis element `ofArrow e` to `ofArrow (Quiver.reverse e)`. -/
theorem star_ofArrow {a b : Q} (e : a ⟶ b) :
    star (ofArrow e : pathAlgebra k Q) = ofArrow (Quiver.reverse e) := by
  rw [ofArrow_eq_ofPath, star_ofPath, Quiver.TotalPath.reverse_mk, Path.reverse_toPath,
    ← ofArrow_eq_ofPath]

end Star

section StarModule

variable {k : Type w} {Q : Type u} [CommSemiring k] [StarRing k] [Quiver.{v} Q]
  [HasInvolutiveReverse Q]

/-- Conjugate-linear `StarModule k (pathAlgebra k Q)` structure over a commutative star semiring
`k`. -/
instance instStarModule : StarModule k (pathAlgebra k Q) where
  star_smul r f := by
    induction f using PathAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [smul_add, star_add, hf, hg, star_add, smul_add]
    | single x c => rw [smul_single, star_single, star_mul', star_single, smul_single]

end StarModule

end PathAlgebra

section DoubledStar

variable (R : Type w) {E : Type u} [Semiring R] [StarRing R] [Quiver.{v} E]

/-- Every doubled vertex idempotent `doubledVertexIdempotent R v` is self-adjoint. -/
@[simp] theorem star_doubledVertexIdempotent (v : E) :
    star (doubledVertexIdempotent R v) = doubledVertexIdempotent R v := by
  rw [doubledVertexIdempotent_def, star_vertexIdempotent]

/-- Every head backtrack `headBacktrackElem R e` in `pathAlgebra R (Symmetrify E)` is
self-adjoint. -/
@[simp] theorem star_headBacktrackElem {u v : E} (e : u ⟶ v) :
    star (headBacktrackElem R e) = headBacktrackElem R e := by
  rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, star_mul, star_ofArrow, star_ofArrow,
    Quiver.reverse_reverse, ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem]

/-- Every tail backtrack `tailBacktrackElem R e` in `pathAlgebra R (Symmetrify E)` is
self-adjoint. -/
@[simp] theorem star_tailBacktrackElem {u v : E} (e : u ⟶ v) :
    star (tailBacktrackElem R e) = tailBacktrackElem R e := by
  rw [← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, star_mul, star_ofArrow, star_ofArrow,
    Quiver.reverse_reverse, ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem]

variable (E)

/-- Path reversal maps `doubledGrade R E n` into `doubledGrade R E (-n)`. -/
theorem star_mem_doubledGrade {n : ℤ} {x : pathAlgebra R (Symmetrify E)}
    (hx : x ∈ doubledGrade R E n) : star x ∈ doubledGrade R E (-n) := by
  rw [doubledGrade_eq_gradeBy, PathAlgebra.mem_gradeBy_iff] at hx
  rw [star_def, doubledGrade_eq_gradeBy, Finsupp.sum]
  refine Submodule.sum_mem _ fun y hy ↦ PathAlgebra.single_mem_gradeBy_of_addWeight ?_ _
  obtain ⟨u, v, p⟩ := y
  rw [Quiver.TotalPath.reverse_mk, addWeight_reverse_leavittArrowWeight, hx ⟨u, v, p⟩ hy]

/-- `star x` lies in `doubledGrade R E n` if and only if `x` lies in `doubledGrade R E (-n)`. -/
@[simp, grind =] theorem star_mem_doubledGrade_iff {n : ℤ} {x : pathAlgebra R (Symmetrify E)} :
    star x ∈ doubledGrade R E n ↔ x ∈ doubledGrade R E (-n) :=
  ⟨fun hx ↦ by simpa only [star_star] using star_mem_doubledGrade R E hx,
    fun hx ↦ by simpa only [neg_neg] using star_mem_doubledGrade R E hx⟩

/-- Membership of `x` in `doubledGrade R E n` is equivalent to membership of `star x` in
`doubledGrade R E (-n)`. -/
theorem star_doubledGrade_iff {n : ℤ} {x : pathAlgebra R (Symmetrify E)} :
    x ∈ doubledGrade R E n ↔ star x ∈ doubledGrade R E (-n) := by
  rw [star_mem_doubledGrade_iff, neg_neg]

/-- The path-reversal involution maps `doubledGrade R E n` onto `doubledGrade R E (-n)`. -/
theorem image_star_doubledGrade (n : ℤ) :
    (Star.star : pathAlgebra R (Symmetrify E) → pathAlgebra R (Symmetrify E)) ''
        (doubledGrade R E n : Set (pathAlgebra R (Symmetrify E))) =
      (doubledGrade R E (-n) : Set (pathAlgebra R (Symmetrify E))) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact star_mem_doubledGrade R E hy
  · intro hx
    exact ⟨star x, SetLike.mem_coe.mpr ((star_mem_doubledGrade_iff R E).mpr hx), star_star x⟩

end DoubledStar

section DoubledRelatorsStar

variable (R : Type w) {E : Type u} [CommRing R] [StarRing R] [Quiver.{v} E]

/-- Path reversal maps `doubledRealArrow R e` to `doubledGhostArrow R e`. -/
@[simp] theorem star_doubledRealArrow {u v : E} (e : u ⟶ v) :
    star (doubledRealArrow R e) = doubledGhostArrow R e := by
  rw [doubledRealArrow_def, doubledGhostArrow_def, star_ofArrow]

/-- Path reversal maps `doubledGhostArrow R e` to `doubledRealArrow R e`. -/
@[simp] theorem star_doubledGhostArrow {u v : E} (e : u ⟶ v) :
    star (doubledGhostArrow R e) = doubledRealArrow R e := by
  rw [doubledGhostArrow_def, doubledRealArrow_def, star_ofArrow, Quiver.reverse_reverse]

/-- Path reversal maps `doubledRealPath R p` to `doubledGhostPath R p`. -/
@[simp] theorem star_doubledRealPath {u v : E} (p : Path u v) :
    star (doubledRealPath R p) = doubledGhostPath R p := by
  rw [doubledRealPath_def, doubledGhostPath_def, star_ofPath, Quiver.TotalPath.reverse_mk]

/-- Path reversal maps `doubledGhostPath R p` to `doubledRealPath R p`. -/
@[simp] theorem star_doubledGhostPath {u v : E} (p : Path u v) :
    star (doubledGhostPath R p) = doubledRealPath R p := by
  rw [← star_doubledRealPath, star_star]

/-- Every diagonal CK1 relator `x_e y_e - p_v` in `pathAlgebra R (Symmetrify E)` is
self-adjoint. -/
@[simp] theorem star_ckOneDiagRelator {u v : E} (e : u ⟶ v) :
    star (ckOneDiagRelator R e) = ckOneDiagRelator R e := by
  rw [ckOneDiagRelator_def, star_sub, star_headBacktrackElem, star_doubledVertexIdempotent]

/-- The adjoint of an off-diagonal CK1 relator `x_e y_f` is the opposite relator `x_f y_e`. -/
@[simp] theorem star_ckOneOffDiagRelator {u v v' : E} (e : u ⟶ v) (f : u ⟶ v') :
    star (ckOneOffDiagRelator R e f) = ckOneOffDiagRelator R f e := by
  rw [ckOneOffDiagRelator_def, ckOneOffDiagRelator_def, star_mul, star_doubledGhostArrow,
    star_doubledRealArrow]

/-- Every regular-vertex CK2 relator `p_u - ∑_{s ∈ Star(u)} y_{s.2} x_{s.2}` in
`pathAlgebra R (Symmetrify E)` is self-adjoint. -/
@[simp] theorem star_ckTwoRelator (u : E) (hu : Quiver.IsRegularVertex u) :
    star (ckTwoRelator R u hu) = ckTwoRelator R u hu := by
  let _ : Fintype (Quiver.Star u) := @Fintype.ofFinite (Quiver.Star u) hu.2
  rw [ckTwoRelator_eq_sub_sum, star_sub, star_doubledVertexIdempotent, star_sum]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ star_tailBacktrackElem R s.2)

/-- The Cuntz--Krieger relator set `ckRelatorSet R E` is closed under `star`. -/
theorem star_mem_ckRelatorSet {r : pathAlgebra R (Symmetrify E)}
    (hr : r ∈ ckRelatorSet R E) : star r ∈ ckRelatorSet R E := by
  rcases (mem_ckRelatorSet_iff R E).mp hr with
    ⟨u, v, e, rfl⟩ | ⟨u, v, v', e, f, hef, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [star_ckOneDiagRelator]
    exact (mem_ckRelatorSet_iff R E).mpr (Or.inl ⟨u, v, e, rfl⟩)
  · rw [star_ckOneOffDiagRelator]
    exact (mem_ckRelatorSet_iff R E).mpr (Or.inr (Or.inl ⟨u, v', v, f, e, hef.symm, rfl⟩))
  · rw [star_ckTwoRelator]
    exact (mem_ckRelatorSet_iff R E).mpr (Or.inr (Or.inr ⟨u, hu, rfl⟩))

end DoubledRelatorsStar

/-! ### 2. Self-adjoint Cuntz--Krieger families and partial-isometry consequences -/

namespace CuntzKriegerFamily

section Star

variable {E : Type u} [Quiver.{v} E] [Finite E] {A : Type z} [Semiring A] [Star A]

/-- A Cuntz--Krieger `E`-family `C` in a semiring `A` equipped with `Star` is *self-adjoint* (or a
*Cuntz--Krieger `⋆`-family*) if every vertex idempotent `C.vertex v` is self-adjoint and
`star (C.realArrow e) = C.ghostArrow e` for every arrow `e`. -/
def IsSelfAdjoint (C : CuntzKriegerFamily E A) : Prop :=
  (∀ v : E, star (C.vertex v) = C.vertex v) ∧
    ∀ {u v : E} (e : u ⟶ v), star (C.realArrow e) = C.ghostArrow e

/-- Explicit conjunction unfolding `CuntzKriegerFamily.IsSelfAdjoint`. -/
theorem isSelfAdjoint_def (C : CuntzKriegerFamily E A) :
    C.IsSelfAdjoint = ((∀ v : E, star (C.vertex v) = C.vertex v) ∧
      ∀ {u v : E} (e : u ⟶ v), star (C.realArrow e) = C.ghostArrow e) := by
  rw [IsSelfAdjoint]

/-- Characterization of `CuntzKriegerFamily.IsSelfAdjoint` on vertices and real arrows. -/
@[simp, grind =] theorem isSelfAdjoint_iff {C : CuntzKriegerFamily E A} :
    C.IsSelfAdjoint ↔ (∀ v : E, star (C.vertex v) = C.vertex v) ∧
      ∀ {u v : E} (e : u ⟶ v), star (C.realArrow e) = C.ghostArrow e := by
  rw [isSelfAdjoint_def]

end Star

section IsSelfAdjointAPI

variable {E : Type u} [Quiver.{v} E] [Finite E] {A : Type z} [Semiring A]

/-- Every vertex idempotent of a self-adjoint Cuntz--Krieger family satisfies
`star (C.vertex v) = C.vertex v`. -/
theorem IsSelfAdjoint.star_vertex [Star A] {C : CuntzKriegerFamily E A} (hC : C.IsSelfAdjoint)
    (v : E) : star (C.vertex v) = C.vertex v := hC.1 v

/-- Every real-arrow element of a self-adjoint Cuntz--Krieger family satisfies
`star (C.realArrow e) = C.ghostArrow e`. -/
theorem IsSelfAdjoint.star_realArrow [Star A] {C : CuntzKriegerFamily E A} (hC : C.IsSelfAdjoint)
    {u v : E} (e : u ⟶ v) : star (C.realArrow e) = C.ghostArrow e := hC.2 e

/-- Under an involutive star operation, every ghost-arrow element of a self-adjoint Cuntz--Krieger
family satisfies `star (C.ghostArrow e) = C.realArrow e`. -/
theorem IsSelfAdjoint.star_ghostArrow [InvolutiveStar A] {C : CuntzKriegerFamily E A}
    (hC : C.IsSelfAdjoint) {u v : E} (e : u ⟶ v) : star (C.ghostArrow e) = C.realArrow e := by
  rw [← hC.star_realArrow e, star_star]

/-- Path evaluation of a self-adjoint Cuntz--Krieger family sends `star (C.realPath p)` to
`C.ghostPath p`. -/
theorem IsSelfAdjoint.star_realPath [StarMul A] {C : CuntzKriegerFamily E A}
    (hC : C.IsSelfAdjoint) {u v : E} (p : Path u v) :
    star (C.realPath p) = C.ghostPath p := by
  induction p with
  | nil => rw [realPath_nil, ghostPath_nil, hC.star_vertex]
  | cons p e ih => rw [realPath_cons, ghostPath_cons, star_mul, ih, hC.star_realArrow]

/-- Path evaluation of a self-adjoint Cuntz--Krieger family sends `star (C.ghostPath p)` to
`C.realPath p`. -/
theorem IsSelfAdjoint.star_ghostPath [StarMul A] {C : CuntzKriegerFamily E A}
    (hC : C.IsSelfAdjoint) {u v : E} (p : Path u v) :
    star (C.ghostPath p) = C.realPath p := by
  rw [← hC.star_realPath p, star_star]

/-- Every vertex idempotent of a self-adjoint Cuntz--Krieger family is a star projection. -/
theorem IsSelfAdjoint.isStarProjection_vertex [Star A] {C : CuntzKriegerFamily E A}
    (hC : C.IsSelfAdjoint) (v : E) : IsStarProjection (C.vertex v) :=
  ⟨C.vertex_idem v, hC.star_vertex v⟩

/-- Every real-arrow generator of a self-adjoint Cuntz--Krieger family is a partial isometry. -/
theorem IsSelfAdjoint.isPartialIsometry_realArrow [Star A] {C : CuntzKriegerFamily E A}
    (hC : C.IsSelfAdjoint) {u v : E} (e : u ⟶ v) : IsPartialIsometry (C.realArrow e) := by
  rw [isPartialIsometry_iff, hC.star_realArrow e]
  exact C.realArrow_mul_ghostArrow_mul_realArrow e

/-- Under an involutive star operation, every ghost-arrow generator of a self-adjoint
Cuntz--Krieger family is a partial isometry. -/
theorem IsSelfAdjoint.isPartialIsometry_ghostArrow [InvolutiveStar A] {C : CuntzKriegerFamily E A}
    (hC : C.IsSelfAdjoint) {u v : E} (e : u ⟶ v) : IsPartialIsometry (C.ghostArrow e) := by
  rw [isPartialIsometry_iff, hC.star_ghostArrow e]
  exact C.ghostArrow_mul_realArrow_mul_ghostArrow e

/-- Every range idempotent `C.ghostArrow e * C.realArrow e` of a self-adjoint Cuntz--Krieger family
in a `StarMul` semiring is a star projection. -/
theorem IsSelfAdjoint.isStarProjection_rangeIdempotent [StarMul A] {C : CuntzKriegerFamily E A}
    (hC : C.IsSelfAdjoint) {u v : E} (e : u ⟶ v) :
    IsStarProjection (C.ghostArrow e * C.realArrow e) := by
  rw [← hC.star_realArrow e]
  exact (hC.isPartialIsometry_realArrow e).isStarProjection_star_mul_self

/-- Pushing a self-adjoint Cuntz--Krieger family forward along a star-preserving ring homomorphism
preserves self-adjointness. -/
theorem IsSelfAdjoint.map {B : Type*} [Semiring B] [Star B] {F : Type*} [Star A]
    [FunLike F A B] [RingHomClass F A B] [StarHomClass F A B]
    {C : CuntzKriegerFamily E A} (hC : C.IsSelfAdjoint) (φ : F) :
    (C.map φ).IsSelfAdjoint := by
  refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
  · rw [map_vertex, ← map_star, hC.star_vertex]
  · rw [map_realArrow, map_ghostArrow, ← map_star, hC.star_realArrow]

end IsSelfAdjointAPI

end CuntzKriegerFamily

section SelfAdjointWitnesses

private theorem subsingleton_star_oneLoop (a : Quiver.OneLoop) :
    Subsingleton (Quiver.Star a) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ ↦
    Sigma.ext (Subsingleton.elim _ _) (heq_of_eq (Subsingleton.elim _ _))⟩

/-- Concrete Cuntz--Krieger family on `Quiver.OneLoop` in `ℚ` assigning `1` to the vertex, `q` to
the loop arrow, and `q_inv` to its ghost arrow whenever `q * q_inv = 1`. -/
def oneLoopScaledCKFamily (q q_inv : ℚ) (hq : q * q_inv = 1) :
    CuntzKriegerFamily Quiver.OneLoop ℚ where
  vertex _ := 1
  realArrow _ := q
  ghostArrow _ := q_inv
  vertex_idem _ := mul_one 1
  vertex_ortho {a b} h := absurd (Subsingleton.elim a b) h
  sum_vertex := by intro _; rw [Fintype.sum_unique]
  vertex_mul_realArrow _ := one_mul q
  realArrow_mul_vertex _ := mul_one q
  vertex_mul_ghostArrow _ := one_mul q_inv
  ghostArrow_mul_vertex _ := mul_one q_inv
  ck_one_diag _ := hq
  ck_one_offDiag {a _ _} _ _ h := by
    have _ := subsingleton_star_oneLoop a
    exact absurd (Subsingleton.elim _ _) h
  ck_two a _ := by
    intro _
    have _ := subsingleton_star_oneLoop a
    have _ : Unique (Quiver.Star a) :=
      ⟨⟨Quiver.OneLoop.vertex,
        Subsingleton.elim a Quiver.OneLoop.vertex ▸ Quiver.OneLoop.loop⟩,
       fun _ ↦ Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique, mul_comm, hq]

@[simp, grind =] theorem oneLoopScaledCKFamily_vertex (q q_inv : ℚ) (hq : q * q_inv = 1)
    (v : Quiver.OneLoop) : (oneLoopScaledCKFamily q q_inv hq).vertex v = 1 := by
  rw [oneLoopScaledCKFamily]

@[simp, grind =] theorem oneLoopScaledCKFamily_realArrow (q q_inv : ℚ) (hq : q * q_inv = 1)
    {a b : Quiver.OneLoop} (e : a ⟶ b) :
    (oneLoopScaledCKFamily q q_inv hq).realArrow e = q := by rw [oneLoopScaledCKFamily]

@[simp, grind =] theorem oneLoopScaledCKFamily_ghostArrow (q q_inv : ℚ) (hq : q * q_inv = 1)
    {a b : Quiver.OneLoop} (e : a ⟶ b) :
    (oneLoopScaledCKFamily q q_inv hq).ghostArrow e = q_inv := by rw [oneLoopScaledCKFamily]

/-- Positive non-vacuity witness: `oneLoopScaledCKFamily (-1) (-1)` is a nontrivial self-adjoint
Cuntz--Krieger family on `Quiver.OneLoop` in `ℚ`. -/
theorem exists_isSelfAdjoint_oneLoop :
    ∃ C : CuntzKriegerFamily Quiver.OneLoop ℚ,
      C.realArrow Quiver.OneLoop.loop ≠ 1 ∧ C.IsSelfAdjoint :=
  ⟨oneLoopScaledCKFamily (-1) (-1) (by norm_num), by norm_num,
    ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

/-- Negative non-tautology witness: scaling the loop generator by `2` and its ghost inverse by
`2⁻¹` in `ℚ` yields a genuine Cuntz--Krieger family on `Quiver.OneLoop` that is not
self-adjoint. -/
theorem exists_not_isSelfAdjoint_oneLoop :
    ∃ C : CuntzKriegerFamily Quiver.OneLoop ℚ, ¬ C.IsSelfAdjoint := by
  refine ⟨oneLoopScaledCKFamily 2 2⁻¹ (by norm_num), fun hC ↦ ?_⟩
  have he := hC.star_realArrow Quiver.OneLoop.loop
  simp only [oneLoopScaledCKFamily_realArrow, oneLoopScaledCKFamily_ghostArrow, star_trivial] at he
  norm_num at he

end SelfAdjointWitnesses

/-! ### 3. Star-ring descent to `leavittPathAlgebra` and partial isometries -/

namespace LeavittPathAlgebra

section StarDescent

variable (R : Type w) (E : Type u) [CommRing R] [StarRing R] [Quiver.{v} E] [Finite E]

/-- The two-sided Cuntz--Krieger ideal `(leavittIdeal R E).asIdeal` in
`pathAlgebra R (Symmetrify E)` is closed under the path-reversal involution `star`, endowing
`leavittPathAlgebra R E` with a canonical `StarRing` instance via
`PaperLib.Algebra.Star.instQuotientStarRing`. -/
instance instIsStarClosedLeavittIdeal : (leavittIdeal R E).asIdeal.IsStarClosed where
  star_mem' {x} hx := by
    rw [TwoSidedIdeal.mem_asIdeal, leavittIdeal_def] at hx ⊢
    induction hx using TwoSidedIdeal.span_induction with
    | mem r hr => exact TwoSidedIdeal.subset_span (star_mem_ckRelatorSet R hr)
    | zero => rw [star_zero]; exact TwoSidedIdeal.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact TwoSidedIdeal.add_mem _ ha hb
    | neg a _ ha => rw [star_neg]; exact TwoSidedIdeal.neg_mem _ ha
    | left_absorb a b _ hb => rw [star_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hb
    | right_absorb b a _ ha => rw [star_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ ha

/-- Conjugate-linear `StarModule R (leavittPathAlgebra R E)` structure descended from
`pathAlgebra R (Symmetrify E)`. -/
instance instStarModule : StarModule R (leavittPathAlgebra R E) where
  star_smul r x := Quotient.inductionOn' x fun a ↦ by
    change Ideal.Quotient.mk (leavittIdeal R E).asIdeal (star (r • a)) =
      star r • star (Ideal.Quotient.mk (leavittIdeal R E).asIdeal a)
    rw [star_smul, ← Ideal.Quotient.mk_star]
    rfl

/-- The quotient `R`-algebra projection `LeavittPathAlgebra.mk R E` commutes with `star`. -/
@[simp, grind =] theorem mk_star (x : pathAlgebra R (Symmetrify E)) :
    mk R E (star x) = star (mk R E x) := by
  rw [mk_apply, mk_apply, Ideal.Quotient.mk_star]

/-- Canonical quotient `⋆`-algebra projection
`π_E : pathAlgebra R (Symmetrify E) →⋆ₐ[R] leavittPathAlgebra R E`. -/
noncomputable def mkStarAlgHom : pathAlgebra R (Symmetrify E) →⋆ₐ[R] leavittPathAlgebra R E :=
  { toAlgHom := mk R E, map_star' := mk_star R E }

/-- Explicit unfolding equation for `LeavittPathAlgebra.mkStarAlgHom`. -/
theorem mkStarAlgHom_def :
    mkStarAlgHom R E = { toAlgHom := mk R E, map_star' := mk_star R E } := by rw [mkStarAlgHom]

@[simp] theorem toAlgHom_mkStarAlgHom : (mkStarAlgHom R E).toAlgHom = mk R E := by
  rw [mkStarAlgHom_def]

@[simp, grind =] theorem mkStarAlgHom_apply (x : pathAlgebra R (Symmetrify E)) :
    mkStarAlgHom R E x = mk R E x := by rw [mkStarAlgHom_def]; rfl

variable {E}

/-- Every canonical vertex idempotent `vertex R v` is self-adjoint. -/
@[simp, grind =] theorem star_vertex (v : E) : star (vertex R v) = vertex R v := by
  rw [vertex_def, ← mk_star, star_doubledVertexIdempotent]

/-- The involution maps each real-arrow generator `realArrow R e` to `ghostArrow R e`. -/
@[simp, grind =] theorem star_realArrow {u v : E} (e : u ⟶ v) :
    star (realArrow R e) = ghostArrow R e := by
  rw [realArrow_def, ghostArrow_def, ← mk_star, star_doubledRealArrow]

/-- The involution maps each ghost-arrow generator `ghostArrow R e` to `realArrow R e`. -/
@[simp, grind =] theorem star_ghostArrow {u v : E} (e : u ⟶ v) :
    star (ghostArrow R e) = realArrow R e := by
  rw [ghostArrow_def, realArrow_def, ← mk_star, star_doubledGhostArrow]

/-- The involution maps each positive path element `realPath R p` to `ghostPath R p`. -/
@[simp, grind =] theorem star_realPath {u v : E} (p : Path u v) :
    star (realPath R p) = ghostPath R p := by
  rw [← mk_doubledRealPath, ← mk_doubledGhostPath, ← mk_star, star_doubledRealPath]

/-- The involution maps each reversed ghost-path element `ghostPath R p` to `realPath R p`. -/
@[simp, grind =] theorem star_ghostPath {u v : E} (p : Path u v) :
    star (ghostPath R p) = realPath R p := by
  rw [← mk_doubledGhostPath, ← mk_doubledRealPath, ← mk_star, star_doubledGhostPath]

/-- The involution swaps ghost-monomial factors: `star (ȳ_μ x̄_ν) = ȳ_ν x̄_μ`. -/
@[simp, grind =] theorem star_ghostPath_mul_realPath {u v u' v' : E}
    (μ : Path u v) (ν : Path u' v') :
    star (ghostPath R μ * realPath R ν) = ghostPath R ν * realPath R μ := by
  rw [star_mul, star_realPath, star_ghostPath]

variable (E) in
/-- The canonical Cuntz--Krieger `E`-family in `leavittPathAlgebra R E` is self-adjoint. -/
theorem isSelfAdjoint_canonicalCKFamily : (canonicalCKFamily R E).IsSelfAdjoint :=
  ⟨fun v ↦ by simp, fun e ↦ by simp⟩

/-- Every vertex idempotent `vertex R v` in `leavittPathAlgebra R E` is a star projection. -/
theorem isStarProjection_vertex (v : E) : IsStarProjection (vertex R v) := by
  simpa only [canonicalCKFamily_vertex] using
    (isSelfAdjoint_canonicalCKFamily R E).isStarProjection_vertex v

/-- Every range idempotent `ghostArrow R e * realArrow R e` in `leavittPathAlgebra R E` is a star
projection. -/
theorem isStarProjection_ghostArrow_mul_realArrow {u v : E} (e : u ⟶ v) :
    IsStarProjection (ghostArrow R e * realArrow R e) := by
  simpa only [canonicalCKFamily_ghostArrow, canonicalCKFamily_realArrow] using
    (isSelfAdjoint_canonicalCKFamily R E).isStarProjection_rangeIdempotent e

/-- Every real-arrow generator `realArrow R e` in `leavittPathAlgebra R E` is a partial
isometry. -/
theorem isPartialIsometry_realArrow {u v : E} (e : u ⟶ v) :
    IsPartialIsometry (realArrow R e) := by
  simpa only [canonicalCKFamily_realArrow] using
    (isSelfAdjoint_canonicalCKFamily R E).isPartialIsometry_realArrow e

/-- Every ghost-arrow generator `ghostArrow R e` in `leavittPathAlgebra R E` is a partial
isometry. -/
theorem isPartialIsometry_ghostArrow {u v : E} (e : u ⟶ v) :
    IsPartialIsometry (ghostArrow R e) := by
  simpa only [canonicalCKFamily_ghostArrow] using
    (isSelfAdjoint_canonicalCKFamily R E).isPartialIsometry_ghostArrow e

/-- Every positive path element `realPath R p` in `leavittPathAlgebra R E` is a partial
isometry. -/
theorem isPartialIsometry_realPath {u v : E} (p : Path u v) :
    IsPartialIsometry (realPath R p) := by
  rw [isPartialIsometry_iff, star_realPath, realPath_mul_ghostPath_self, vertex_mul_realPath]

/-- Every reversed ghost-path element `ghostPath R p` in `leavittPathAlgebra R E` is a partial
isometry. -/
theorem isPartialIsometry_ghostPath {u v : E} (p : Path u v) :
    IsPartialIsometry (ghostPath R p) := by
  rw [← star_realPath]
  exact (isPartialIsometry_realPath R p).star

variable (E)

/-- The canonical involution on `leavittPathAlgebra R E` reverses degree in the `ℤ`-grading,
mapping `grade R E n` into `grade R E (-n)`. -/
theorem star_mem_grade {n : ℤ} {z : leavittPathAlgebra R E} (hz : z ∈ grade R E n) :
    star z ∈ grade R E (-n) := by
  obtain ⟨x, hx, rfl⟩ := (mem_grade_iff R E).mp hz
  rw [← mk_star]
  exact mk_mem_grade R E (star_mem_doubledGrade R E hx)

/-- `star z` lies in `grade R E n` if and only if `z` lies in `grade R E (-n)`. -/
@[simp high, grind =] theorem star_mem_grade_iff {n : ℤ} {z : leavittPathAlgebra R E} :
    star z ∈ grade R E n ↔ z ∈ grade R E (-n) :=
  ⟨fun hz ↦ by simpa only [star_star] using star_mem_grade R E hz,
    fun hz ↦ by simpa only [neg_neg] using star_mem_grade R E hz⟩

/-- **Degree reversal of the canonical `ℤ`-grading under `star`**: the image of `grade R E n`
under `star` is `grade R E (-n)` for every `n : ℤ`. -/
theorem image_star_grade (n : ℤ) :
    (Star.star : leavittPathAlgebra R E → leavittPathAlgebra R E) ''
        (grade R E n : Set (leavittPathAlgebra R E)) =
      (grade R E (-n) : Set (leavittPathAlgebra R E)) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact star_mem_grade R E hw
  · intro hz
    exact ⟨star z, SetLike.mem_coe.mpr ((star_mem_grade_iff R E).mpr hz), star_star z⟩

end StarDescent

/-! ### 4. Universal `⋆`-algebra property of `leavittPathAlgebra` -/

section UniversalStarProperty

variable {R : Type w} {E : Type u} [CommRing R] [StarRing R] [Quiver.{v} E] [Finite E]

/-- Two `R`-linear `⋆`-algebra homomorphisms out of `leavittPathAlgebra R E` are equal as soon as
they agree on all vertex idempotents and real-arrow generators. -/
@[ext]
theorem starAlgHom_ext {A : Type z} [Semiring A] [Algebra R A] [Star A]
    {φ ψ : leavittPathAlgebra R E →⋆ₐ[R] A}
    (hv : ∀ v : E, φ (vertex R v) = ψ (vertex R v))
    (hx : ∀ {u v : E} (e : u ⟶ v), φ (realArrow R e) = ψ (realArrow R e)) :
    φ = ψ := by
  suffices φ.toAlgHom = ψ.toAlgHom from StarAlgHom.ext (AlgHom.congr_fun this)
  refine algHom_ext hv hx fun e ↦ ?_
  change φ (ghostArrow R e) = ψ (ghostArrow R e)
  rw [← star_realArrow, map_star, map_star, hx e]

variable (R) {A : Type z} [Semiring A] [Algebra R A] [StarRing A] [StarModule R A]

/-- The universal `R`-algebra lift `LeavittPathAlgebra.lift R C` commutes with `star` if and only
if the Cuntz--Krieger `E`-family `C` is self-adjoint. -/
theorem lift_map_star_iff_isSelfAdjoint (C : CuntzKriegerFamily E A) :
    (∀ z : leavittPathAlgebra R E, lift R C (star z) = star (lift R C z)) ↔
      C.IsSelfAdjoint := by
  constructor
  · intro h
    refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
    · simpa only [star_vertex, lift_vertex] using (h (vertex R v)).symm
    · simpa only [star_realArrow, lift_ghostArrow, lift_realArrow] using
        (h (realArrow R e)).symm
  · intro hC z
    have hmem : z ∈ Submodule.span R (ghostMonomialSet R E) := by
      rw [span_ghostMonomialSet]; trivial
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, v, w, μ, ν, rfl⟩ := (mem_ghostMonomialSet_iff R E).mp hx
      rw [star_ghostPath_mul_realPath, map_mul, map_mul, lift_ghostPath, lift_realPath,
        lift_ghostPath, lift_realPath, star_mul, hC.star_realPath, hC.star_ghostPath]
    | zero => simp
    | add x y _ _ hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | smul r x _ hx => rw [star_smul, map_smul, map_smul, hx, star_smul]

/-- **Universal `⋆`-algebra lift for `leavittPathAlgebra`**: every self-adjoint Cuntz--Krieger
`E`-family `(C, hC)` in a unital star `R`-algebra `A` lifts to a unital `R`-linear `⋆`-algebra
homomorphism `leavittPathAlgebra R E →⋆ₐ[R] A`. -/
noncomputable def liftStarAlgHom (C : CuntzKriegerFamily E A) (hC : C.IsSelfAdjoint) :
    leavittPathAlgebra R E →⋆ₐ[R] A :=
  { toAlgHom := lift R C, map_star' := (lift_map_star_iff_isSelfAdjoint R C).mpr hC }

/-- Explicit unfolding equation for `LeavittPathAlgebra.liftStarAlgHom`. -/
theorem liftStarAlgHom_def (C : CuntzKriegerFamily E A) (hC : C.IsSelfAdjoint) :
    liftStarAlgHom R C hC =
      { toAlgHom := lift R C
        map_star' := (lift_map_star_iff_isSelfAdjoint R C).mpr hC } := by rw [liftStarAlgHom]

@[simp] theorem toAlgHom_liftStarAlgHom (C : CuntzKriegerFamily E A) (hC : C.IsSelfAdjoint) :
    (liftStarAlgHom R C hC).toAlgHom = lift R C := by rw [liftStarAlgHom_def]

@[simp, grind =] theorem liftStarAlgHom_apply (C : CuntzKriegerFamily E A)
    (hC : C.IsSelfAdjoint) (z : leavittPathAlgebra R E) :
    liftStarAlgHom R C hC z = lift R C z := by rw [liftStarAlgHom_def]; rfl

/-- Evaluation of `liftStarAlgHom R C hC` at a canonical vertex idempotent `vertex R v`. -/
@[grind =] theorem liftStarAlgHom_vertex (C : CuntzKriegerFamily E A)
    (hC : C.IsSelfAdjoint) (v : E) : liftStarAlgHom R C hC (vertex R v) = C.vertex v := by
  rw [liftStarAlgHom_apply, lift_vertex]

/-- Evaluation of `liftStarAlgHom R C hC` at a canonical real-arrow generator `realArrow R e`. -/
@[grind =] theorem liftStarAlgHom_realArrow (C : CuntzKriegerFamily E A)
    (hC : C.IsSelfAdjoint) {u v : E} (e : u ⟶ v) :
    liftStarAlgHom R C hC (realArrow R e) = C.realArrow e := by
  rw [liftStarAlgHom_apply, lift_realArrow]

/-- Evaluation of `liftStarAlgHom R C hC` at a canonical ghost-arrow generator `ghostArrow R e`. -/
@[grind =] theorem liftStarAlgHom_ghostArrow (C : CuntzKriegerFamily E A)
    (hC : C.IsSelfAdjoint) {u v : E} (e : u ⟶ v) :
    liftStarAlgHom R C hC (ghostArrow R e) = C.ghostArrow e := by
  rw [liftStarAlgHom_apply, lift_ghostArrow]

/-- Uniqueness of the universal `⋆`-algebra lift out of `leavittPathAlgebra R E`. -/
theorem liftStarAlgHom_unique (C : CuntzKriegerFamily E A) (hC : C.IsSelfAdjoint)
    (φ : leavittPathAlgebra R E →⋆ₐ[R] A)
    (hv : ∀ v : E, φ (vertex R v) = C.vertex v)
    (hx : ∀ {u v : E} (e : u ⟶ v), φ (realArrow R e) = C.realArrow e) :
    φ = liftStarAlgHom R C hC :=
  starAlgHom_ext (fun v ↦ (hv v).trans (liftStarAlgHom_vertex R C hC v).symm)
    (fun e ↦ (hx e).trans (liftStarAlgHom_realArrow R C hC e).symm)

variable (E A) in
/-- **Universal `⋆`-algebra equivalence for `leavittPathAlgebra`**: canonical bijection between
self-adjoint Cuntz--Krieger `E`-families in `A` and unital `R`-linear `⋆`-algebra homomorphisms
`leavittPathAlgebra R E →⋆ₐ[R] A`. -/
noncomputable def liftStarAlgEquiv :
    {C : CuntzKriegerFamily E A // C.IsSelfAdjoint} ≃
      (leavittPathAlgebra R E →⋆ₐ[R] A) where
  toFun C := liftStarAlgHom R C.1 C.2
  invFun φ := ⟨(canonicalCKFamily R E).map φ, (isSelfAdjoint_canonicalCKFamily R E).map φ⟩
  left_inv _ := Subtype.ext <|
    CuntzKriegerFamily.ext_data (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  right_inv φ := (liftStarAlgHom_unique R _ _ φ (fun _ ↦ by simp) (fun _ ↦ by simp)).symm

@[simp] theorem liftStarAlgEquiv_apply (C : {C : CuntzKriegerFamily E A // C.IsSelfAdjoint}) :
    liftStarAlgEquiv R E A C = liftStarAlgHom R C.1 C.2 := by rw [liftStarAlgEquiv]; rfl

@[simp] theorem liftStarAlgEquiv_symm_apply (φ : leavittPathAlgebra R E →⋆ₐ[R] A) :
    (liftStarAlgEquiv R E A).symm φ =
      ⟨(canonicalCKFamily R E).map φ, (isSelfAdjoint_canonicalCKFamily R E).map φ⟩ := by
  rw [liftStarAlgEquiv]; rfl

end UniversalStarProperty

end LeavittPathAlgebra

end TauCeti
