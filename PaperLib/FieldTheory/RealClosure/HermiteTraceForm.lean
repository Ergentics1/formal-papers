module

public import PaperLib.FieldTheory.IsRealClosed.RealClosure
public import PaperLib.Geometry.Symplectic.KashiwaraIndex
public import PaperLib.RingTheory.PrimeSpectrum.RealSpectrum.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.Matrix.Signature

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import PaperLib.FieldTheory.RealClosure.OrderConvexValuation.Basic
import PaperLib.RingTheory.AdjoinRoot.Localization
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.RealClosure.Hom
import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Sylvester–Hermite Trace Signatures and Becker–Serre Order Extensions

Weighted trace pairings over strictly ordered fields and real closures: the Sylvester–Hermite
root-counting signature theorem on polynomial quotients and the Becker–Serre theorem on extending
orderings of finite field extensions.

## Main declarations

- `Algebra.weightedTraceBilin`, `Algebra.weightedTraceQuadForm`, `Algebra.traceQuadForm`,
  `Polynomial.hermiteQuadForm`, `PaperLib.Polynomial.hermiteMatrix`
- `RealSpectrum.extendingOrderings`, `RealSpectrum.algHomEquivExtendingOrderings`,
  `RealSpectrum.exists_extending_linearOrder_iff_nonempty_algHom`,
  `Algebra.weightedTraceQuadFormProdIsometryEquiv`, `Algebra.trace_adjoinRoot_pow_mk`,
  `Polynomial.signature_hermiteQuadForm_pow`, `QuadraticForm.signature_baseChange_of_strictMono`,
  `Algebra.weightedTraceQuadForm_baseChange`, `Algebra.signature_weightedTraceQuadForm_self`,
  `Algebra.signature_weightedTraceQuadForm_quadraticAlgebra_neg_one`
- `Polynomial.signature_hermiteQuadForm_eq_signature_hermiteMatrix`,
  `Polynomial.signature_hermiteQuadForm_eq_tarskiQuery`,
  `Polynomial.signature_hermiteQuadForm_one_eq_card_roots`,
  `Polynomial.posDef_traceQuadForm_adjoinRoot_iff`, `Algebra.nondegenerate_traceQuadForm`,
  `Algebra.signature_traceQuadForm_eq_card_algHom`,
  `Algebra.signature_traceQuadForm_eq_card_extendingOrderings`
- `RealSpectrum.card_extendingOrderings_le_finrank`,
  `RealSpectrum.even_finrank_sub_card_extendingOrderings`,
  `RealSpectrum.card_extendingOrderings_modEq_finrank`,
  `RealSpectrum.odd_card_extendingOrderings_of_odd_finrank`,
  `RealSpectrum.card_extendingOrderings_eq_finrank_iff_posDef`,
  `Polynomial.rat_adjoinRoot_X_sq_sub_two_witness`,
  `Polynomial.rat_adjoinRoot_X_sq_add_one_witness`,
  `Polynomial.rat_adjoinRoot_X_cube_sub_two_witness`
-/

@[expose] public section

open Polynomial SignType TensorProduct QuadraticForm QuadraticMap
namespace Algebra
section CommRing
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
/-- The `g`-weighted trace bilinear form `(x, y) ↦ Tr_{A/R}(g * (x * y))` on `A`. -/
noncomputable def weightedTraceBilin (g : A) : LinearMap.BilinForm R A :=
  LinearMap.compr₂ (Algebra.lmul R A).toLinearMap ((Algebra.trace R A).comp (LinearMap.mulLeft R g))

/-- The `g`-weighted trace quadratic form `x ↦ Tr_{A/R}(g * (x * x))` on `A`. -/
noncomputable def weightedTraceQuadForm (g : A) : QuadraticForm R A :=
  LinearMap.BilinMap.toQuadraticMap (weightedTraceBilin R A g)

/-- The unweighted trace quadratic form `x ↦ Tr_{A/R}(x * x)` on `A`. -/
noncomputable def traceQuadForm : QuadraticForm R A :=
  LinearMap.BilinMap.toQuadraticMap (Algebra.traceForm R A)

/-- Definitional unfolding of `Algebra.weightedTraceBilin`. -/
theorem weightedTraceBilin_def (g : A) : weightedTraceBilin R A g =
    LinearMap.compr₂ (Algebra.lmul R A).toLinearMap
      ((Algebra.trace R A).comp (LinearMap.mulLeft R g)) := rfl

/-- Evaluation formula for `Algebra.weightedTraceBilin`. -/
@[simp, grind =] theorem weightedTraceBilin_apply (g x y : A) :
    weightedTraceBilin R A g x y = Algebra.trace R A (g * (x * y)) := rfl

/-- `Algebra.weightedTraceBilin R A g` is symmetric for every weight `g : A`. -/
theorem weightedTraceBilin_isSymm (g : A) : (weightedTraceBilin R A g).IsSymm :=
  ⟨fun x y ↦ by simp only [weightedTraceBilin_apply, mul_comm x y]⟩

/-- With unit weight `1`, `weightedTraceBilin` coincides with `Algebra.traceForm`. -/
@[simp] theorem weightedTraceBilin_one : weightedTraceBilin R A 1 = Algebra.traceForm R A := by
  ext x y; simp [Algebra.traceForm_apply]

/-- Definitional unfolding of `Algebra.weightedTraceQuadForm` via `weightedTraceBilin`. -/
theorem weightedTraceQuadForm_def (g : A) : weightedTraceQuadForm R A g =
    LinearMap.BilinMap.toQuadraticMap (weightedTraceBilin R A g) := rfl

/-- Evaluation formula for `Algebra.weightedTraceQuadForm`. -/
@[simp, grind =] theorem weightedTraceQuadForm_apply (g x : A) :
    weightedTraceQuadForm R A g x = Algebra.trace R A (g * (x * x)) := rfl

/-- Definitional unfolding of `Algebra.traceQuadForm` via `Algebra.traceForm`. -/
theorem traceQuadForm_def :
    traceQuadForm R A = LinearMap.BilinMap.toQuadraticMap (Algebra.traceForm R A) := rfl

/-- Evaluation formula for `Algebra.traceQuadForm`. -/
@[simp, grind =] theorem traceQuadForm_apply (x : A) :
    traceQuadForm R A x = Algebra.trace R A (x * x) := rfl

/-- With unit weight `1`, `weightedTraceQuadForm` coincides with `Algebra.traceQuadForm`. -/
@[simp] theorem weightedTraceQuadForm_one : weightedTraceQuadForm R A 1 = traceQuadForm R A := by
  ext x; simp

/-- Polarization formula for `Algebra.weightedTraceQuadForm`. -/
@[simp] theorem polar_weightedTraceQuadForm (g x y : A) :
    QuadraticMap.polar (weightedTraceQuadForm R A g) x y = 2 • Algebra.trace R A (g * (x * y)) := by
  rw [weightedTraceQuadForm_def, LinearMap.BilinMap.polar_toQuadraticMap,
    weightedTraceBilin_apply, weightedTraceBilin_apply, mul_comm y x, two_nsmul]

/-- Polarization formula for `Algebra.traceQuadForm`. -/
@[simp] theorem polar_traceQuadForm (x y : A) :
    QuadraticMap.polar (traceQuadForm R A) x y = 2 • Algebra.trace R A (x * y) := by
  simpa using polar_weightedTraceQuadForm R A (1 : A) x y

/-- When `2` is invertible in `R`, the bilinear form associated to `weightedTraceQuadForm` is
`weightedTraceBilin`. -/
@[simp] theorem associated_weightedTraceQuadForm [Invertible (2 : R)] (g : A) :
    QuadraticMap.associated (R := R) (weightedTraceQuadForm R A g) = weightedTraceBilin R A g :=
  QuadraticMap.associated_left_inverse R (weightedTraceBilin_isSymm R A g).1

/-- When `2` is invertible in `R`, the bilinear form associated to `traceQuadForm` is
`Algebra.traceForm`. -/
@[simp] theorem associated_traceQuadForm [Invertible (2 : R)] :
    QuadraticMap.associated (R := R) (traceQuadForm R A) = Algebra.traceForm R A :=
  QuadraticMap.associated_left_inverse R (Algebra.traceForm_isSymm R).1
variable {R A}
/-- Transport of `weightedTraceQuadForm` along `e : A ≃ₐ[R] B`. -/
noncomputable def weightedTraceQuadFormCongr {B : Type*} [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B)
    (g : A) : (weightedTraceQuadForm R A g).IsometryEquiv (weightedTraceQuadForm R B (e g)) where
  toLinearEquiv := e.toLinearEquiv
  map_app' x := by
    change trace R B (e g * (e x * e x)) = trace R A (g * (x * x))
    rw [← map_mul, ← map_mul, trace_eq_of_algEquiv e]

/-- Underlying function of `Algebra.weightedTraceQuadFormCongr`. -/
@[simp] theorem weightedTraceQuadFormCongr_apply {B : Type*} [CommRing B] [Algebra R B]
    (e : A ≃ₐ[R] B) (g x : A) : weightedTraceQuadFormCongr e g x = e x := rfl

/-- Inverse function of `Algebra.weightedTraceQuadFormCongr`. -/
@[simp] theorem weightedTraceQuadFormCongr_symm_apply {B : Type*} [CommRing B] [Algebra R B]
    (e : A ≃ₐ[R] B) (g : A) (y : B) : (weightedTraceQuadFormCongr e g).symm y = e.symm y := rfl
end CommRing
end Algebra
namespace QuadraticForm
section Field
variable {K M M' : Type*} [Field K] [LinearOrder K]
  [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
/-- The integer signature of `A.toQuadraticForm'` agrees with `Matrix.signature A`. -/
@[simp] theorem signature_toQuadraticForm' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) : signature A.toQuadraticForm' = A.signature := (Matrix.signature_def A).symm

/-- For any finite basis `b` of `M`, `signature B.toQuadraticMap = (B.toMatrix b).signature`. -/
theorem signature_toQuadraticMap_eq_matrix_signature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K M) (B : LinearMap.BilinForm K M) :
    signature (LinearMap.BilinMap.toQuadraticMap B) = (B.toMatrix b).signature := by
  have heq : ((B.toMatrix b).toQuadraticForm').Equivalent (LinearMap.BilinMap.toQuadraticMap B) :=
    ⟨{ toLinearEquiv := b.equivFun.symm
       map_app' := fun v ↦ by
         rw [Matrix.toQuadraticForm'_apply, LinearMap.BilinMap.toQuadraticMap_apply]
         exact (B.dotProduct_toMatrix_mulVec b v v).symm }⟩
  rw [← signature_toQuadraticForm', signature_eq_of_equiv heq]

section StrictOrdered
variable [IsStrictOrderedRing K] [FiniteDimensional K M]
/-- Quotienting a quadratic form by its radical preserves its integer signature. -/
@[simp] theorem signature_lift_radical (Q : QuadraticForm K M) :
    signature (Q.lift Q.radical le_rfl) = Q.signature := signature_lift Q Q.radical le_rfl

/-- Over a strictly ordered field, `Q.PosDef` holds iff `Q.signature = Module.finrank K M`. -/
theorem posDef_iff_signature_eq_finrank (Q : QuadraticForm K M) :
    Q.PosDef ↔ Q.signature = (Module.finrank K M : ℤ) := by
  have := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [posDef_iff_sigNeg_eq_zero_and_radical_eq_bot, signature_def, ← Submodule.finrank_eq_zero]
  omega
end StrictOrdered
end Field
end QuadraticForm
namespace QuadraticMap
export QuadraticForm (signature)
end QuadraticMap
namespace Polynomial
section CommRing
variable {R : Type*} [CommRing R]
/-- The **Hermite quadratic form** `H_{p, q}` on `AdjoinRoot p = R[X] ⧸ (p)`. -/
noncomputable def hermiteQuadForm (p q : R[X]) : QuadraticForm R (AdjoinRoot p) :=
  Algebra.weightedTraceQuadForm R (AdjoinRoot p) (AdjoinRoot.mk p q)

/-- Definitional unfolding of `Polynomial.hermiteQuadForm` as a weighted trace quadratic form. -/
theorem hermiteQuadForm_def (p q : R[X]) :
    hermiteQuadForm p q = Algebra.weightedTraceQuadForm R (AdjoinRoot p) (AdjoinRoot.mk p q) := rfl

/-- Evaluation formula for `Polynomial.hermiteQuadForm`. -/
@[simp, grind =] theorem hermiteQuadForm_apply (p q : R[X]) (x : AdjoinRoot p) :
    hermiteQuadForm p q x = Algebra.trace R (AdjoinRoot p) (AdjoinRoot.mk p q * (x * x)) := rfl

/-- Evaluation of `Polynomial.hermiteQuadForm` on a quotient class `AdjoinRoot.mk p f`. -/
@[simp] theorem hermiteQuadForm_mk (p q f : R[X]) : hermiteQuadForm p q (AdjoinRoot.mk p f) =
    Algebra.trace R (AdjoinRoot p) (AdjoinRoot.mk p (q * (f * f))) := by simp [← map_mul]

/-- With weight `1`, `Polynomial.hermiteQuadForm` coincides with `Algebra.traceQuadForm`. -/
@[simp] theorem hermiteQuadForm_one (p : R[X]) :
    hermiteQuadForm p 1 = Algebra.traceQuadForm R (AdjoinRoot p) := by simp [hermiteQuadForm_def]

end CommRing
end Polynomial

namespace PaperLib.Polynomial
section CommRing
variable {R : Type*} [CommRing R]

/-- The `deg(p) × deg(p)` **Hermite matrix** `H(p, q)` on `AdjoinRoot p`. -/
noncomputable def hermiteMatrix (p q : R[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) R :=
  Matrix.of fun i j ↦ Algebra.trace R (AdjoinRoot p) (AdjoinRoot.mk p (q * X ^ (i.val + j.val)))

/-- Definitional unfolding of `PaperLib.Polynomial.hermiteMatrix` via `Matrix.of`. -/
theorem hermiteMatrix_def (p q : R[X]) : hermiteMatrix p q = Matrix.of fun i j ↦
    Algebra.trace R (AdjoinRoot p) (AdjoinRoot.mk p (q * X ^ (i.val + j.val))) := rfl

/-- Entry formula for `PaperLib.Polynomial.hermiteMatrix`. -/
@[simp, grind =] theorem hermiteMatrix_apply (p q : R[X]) (i j : Fin p.natDegree) :
    hermiteMatrix p q i j =
      Algebra.trace R (AdjoinRoot p) (AdjoinRoot.mk p (q * X ^ (i.val + j.val))) := rfl
end CommRing
end PaperLib.Polynomial

namespace Polynomial
/-- Gram matrix of `weightedTraceBilin` in the power basis of `AdjoinRoot p` (`p ≠ 0`). -/
theorem toMatrix_weightedTraceBilin_powerBasisAux {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0)
    (q : K[X]) : (Algebra.weightedTraceBilin K (AdjoinRoot p) (AdjoinRoot.mk p q)).toMatrix
      (AdjoinRoot.powerBasisAux hp) = PaperLib.Polynomial.hermiteMatrix p q := by
  ext i j
  have hb (k : Fin p.natDegree) : AdjoinRoot.powerBasisAux hp k = AdjoinRoot.root p ^ k.val :=
    (AdjoinRoot.powerBasis hp).basis_eq_pow k
  rw [LinearMap.BilinForm.toMatrix_apply, Algebra.weightedTraceBilin_apply, hb, hb,
    ← pow_add, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul, PaperLib.Polynomial.hermiteMatrix_apply]
end Polynomial
namespace RealSpectrum
open PaperLib.RealSpectrum
/-- The set `Ord(L / K)` of prime cones `O ∈ Sper(L)` on `L / K` extending the order on `K`. -/
def extendingOrderings (K L : Type*) [CommSemiring K] [Preorder K] [CommRing L] [Algebra K L] :
    Set (PaperLib.RealSpectrum L) :=
  {O : PaperLib.RealSpectrum L | ∀ c : K, 0 ≤ c → algebraMap K L c ∈ O}

/-- Definitional characterization of `RealSpectrum.extendingOrderings K L`. -/
theorem extendingOrderings_def (K L : Type*) [CommSemiring K] [Preorder K] [CommRing L]
    [Algebra K L] :
    extendingOrderings K L =
      {O : PaperLib.RealSpectrum L | ∀ c : K, 0 ≤ c → algebraMap K L c ∈ O} := rfl

/-- Membership criterion for `RealSpectrum.extendingOrderings K L`. -/
theorem mem_extendingOrderings {K L : Type*} [CommSemiring K] [Preorder K] [CommRing L]
    [Algebra K L] {O : PaperLib.RealSpectrum L} :
    O ∈ extendingOrderings K L ↔ ∀ c : K, 0 ≤ c → algebraMap K L c ∈ O := Iff.rfl

/-- `O ∈ RealSpectrum.extendingOrderings K L` iff `comap (algebraMap K L) O = ofLinearOrder K`. -/
@[simp, grind =] theorem mem_extendingOrderings_iff_comap_eq {K L : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [Field L] [Algebra K L]
    {O : PaperLib.RealSpectrum L} :
    O ∈ extendingOrderings K L ↔ comap (algebraMap K L) O = ofLinearOrder K := by
  refine ⟨fun h ↦ ?_, fun h c hc ↦
    mem_comap_iff.mp (((ext_iff_mem.mp h c).trans mem_ofLinearOrder_iff).mpr hc)⟩
  ext c; rw [mem_comap_iff, mem_ofLinearOrder_iff]
  refine ⟨fun hc ↦ by_contra fun hneg ↦ ?_, fun hc ↦ h c hc⟩
  have hlt := lt_of_not_ge hneg
  have hmc : -algebraMap K L c ∈ O := by simpa only [map_neg] using h (-c) (neg_nonneg.mpr hlt.le)
  exact hlt.ne ((algebraMap K L).injective
    ((O.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem hc hmc).trans (map_zero _).symm))
end RealSpectrum
namespace Algebra
section ProdSplitting
variable {R A₁ A₂ : Type*} [CommRing R] [CommRing A₁] [CommRing A₂] [Algebra R A₁] [Algebra R A₂]
  [Module.Free R A₁] [Module.Finite R A₁] [Module.Free R A₂] [Module.Finite R A₂]
/-- Product algebra evaluation of `weightedTraceQuadForm` on `A₁ × A₂`. -/
theorem weightedTraceQuadForm_prod_apply (g₁ : A₁) (g₂ : A₂) (x : A₁ × A₂) :
    weightedTraceQuadForm R (A₁ × A₂) (g₁, g₂) x =
      weightedTraceQuadForm R A₁ g₁ x.1 + weightedTraceQuadForm R A₂ g₂ x.2 := by
  simp only [weightedTraceQuadForm_apply, Prod.mul_def, Algebra.trace_prod_apply]

/-- Isometric identification of `weightedTraceQuadForm` on `A₁ × A₂` with the orthogonal product. -/
noncomputable def weightedTraceQuadFormProdIsometryEquiv (g₁ : A₁) (g₂ : A₂) :
    (weightedTraceQuadForm R (A₁ × A₂) (g₁, g₂)).IsometryEquiv
      ((weightedTraceQuadForm R A₁ g₁).prod (weightedTraceQuadForm R A₂ g₂)) where
  toLinearEquiv := LinearEquiv.refl R (A₁ × A₂)
  map_app' x := (weightedTraceQuadForm_prod_apply g₁ g₂ x).symm

/-- Underlying function of `Algebra.weightedTraceQuadFormProdIsometryEquiv`. -/
@[simp] theorem weightedTraceQuadFormProdIsometryEquiv_apply (g₁ : A₁) (g₂ : A₂) (x : A₁ × A₂) :
    weightedTraceQuadFormProdIsometryEquiv (R := R) g₁ g₂ x = x := rfl
end ProdSplitting
/-- Signature additivity of weighted trace quadratic forms on product algebras `A₁ × A₂`. -/
theorem signature_weightedTraceQuadForm_prod {K A₁ A₂ : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [CommRing A₁] [CommRing A₂] [Algebra K A₁] [Algebra K A₂]
    [FiniteDimensional K A₁] [FiniteDimensional K A₂] (g₁ : A₁) (g₂ : A₂) :
    (weightedTraceQuadForm K (A₁ × A₂) (g₁, g₂)).signature =
      (weightedTraceQuadForm K A₁ g₁).signature + (weightedTraceQuadForm K A₂ g₂).signature := by
  simp [QuadraticForm.signature_eq_of_equiv ⟨weightedTraceQuadFormProdIsometryEquiv g₁ g₂⟩]

section MultiplicityInvariance
/-- **Trace multiplicity formula**: `Tr_{K[X]/(f^m)}(π_{f^m}(h)) = m • Tr_{K[X]/(f)}(π_f(h))`. -/
theorem trace_adjoinRoot_pow_mk {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0) (m : ℕ) (h : K[X]) :
    Algebra.trace K (AdjoinRoot (f ^ m)) (AdjoinRoot.mk (f ^ m) h) =
      m • Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f h) := by
  induction m with
  | zero =>
    rw [show AdjoinRoot.mk (f ^ 0) h = 0 from AdjoinRoot.mk_eq_zero.mpr (pow_zero f ▸ one_dvd h),
      map_zero, zero_smul]
  | succ n ih =>
    have hfn : f ^ n ≠ 0 := pow_ne_zero n hf
    have : Module.Finite K (AdjoinRoot (f ^ (n + 1))) :=
      (AdjoinRoot.powerBasis (pow_ne_zero (n + 1) hf)).finite
    let i : AdjoinRoot f →ₗ[K] AdjoinRoot (f ^ (n + 1)) :=
      Submodule.mapQ ((Ideal.span {f} : Ideal K[X]).restrictScalars K)
        ((Ideal.span {f ^ (n + 1)} : Ideal K[X]).restrictScalars K) (LinearMap.mulLeft K (f ^ n))
        fun x hx ↦ by
          rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hx
          rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
          obtain ⟨q, rfl⟩ := hx; exact ⟨q, by rw [LinearMap.mulLeft_apply, pow_succ, mul_assoc]⟩
    let π := (AdjoinRoot.algHomOfDvd K (f ^ (n + 1)) (f ^ n) (pow_dvd_pow f n.le_succ)).toLinearMap
    have hi_mk (g : K[X]) : i (AdjoinRoot.mk f g) = AdjoinRoot.mk (f ^ (n + 1)) (f ^ n * g) := rfl
    have hπ_mk (g : K[X]) : π (AdjoinRoot.mk (f ^ (n + 1)) g) = AdjoinRoot.mk (f ^ n) g :=
      AdjoinRoot.algHomOfDvd_mk (pow_dvd_pow f n.le_succ) g
    have hi_inj : Function.Injective i := (injective_iff_map_eq_zero i).mpr fun x hx ↦ by
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
      rwa [hi_mk, AdjoinRoot.mk_eq_zero, pow_succ, mul_dvd_mul_iff_left hfn,
        ← AdjoinRoot.mk_eq_zero] at hx
    have hπ_surj : Function.Surjective π := fun y ↦
      let ⟨g, hg⟩ := AdjoinRoot.mk_surjective y; ⟨AdjoinRoot.mk _ g, (hπ_mk g).trans hg⟩
    have hex : Function.Exact i π := fun x ↦ by
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x; rw [hπ_mk, AdjoinRoot.mk_eq_zero]
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨AdjoinRoot.mk f q, by rw [hi_mk, ← hq]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y; rw [hi_mk, AdjoinRoot.mk_eq_mk] at hy
      obtain ⟨u, hu⟩ := hy; exact ⟨q - f * u, by linear_combination -hu⟩
    have hstep : Algebra.trace K (AdjoinRoot (f ^ (n + 1))) (AdjoinRoot.mk (f ^ (n + 1)) h) =
        Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f h) +
          Algebra.trace K (AdjoinRoot (f ^ n)) (AdjoinRoot.mk (f ^ n) h) := by
      rw [Algebra.trace_apply, Algebra.trace_apply, Algebra.trace_apply]
      refine LinearMap.trace_eq_add_of_exact hi_inj hπ_surj hex ?_ ?_
      · ext x; obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
        simp only [LinearMap.comp_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', hi_mk,
          ← map_mul]; congr 1; ring
      · ext x; obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
        simp only [LinearMap.comp_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', hπ_mk,
          ← map_mul]
    rw [hstep, ih, succ_nsmul']
end MultiplicityInvariance
end Algebra
namespace Polynomial
/-- **Multiplicity invariance** of `(hermiteQuadForm (f ^ m) q).signature` (`f ≠ 0`, `0 < m`). -/
theorem signature_hermiteQuadForm_pow {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f : K[X]} (hf : f ≠ 0) {m : ℕ} (hm : 0 < m) (q : K[X]) :
    (hermiteQuadForm (f ^ m) q).signature = (hermiteQuadForm f q).signature := by
  have : FiniteDimensional K (AdjoinRoot (f ^ m)) :=
    (AdjoinRoot.powerBasis (pow_ne_zero m hf)).finite
  let π := AdjoinRoot.algHomOfDvd K (f ^ m) f (dvd_pow_self f hm.ne')
  have hπ_mk (g : K[X]) : π (AdjoinRoot.mk (f ^ m) g) = AdjoinRoot.mk f g :=
    AdjoinRoot.algHomOfDvd_mk _ g
  have hπ_surj : Function.Surjective π.toLinearMap := fun y ↦
    let ⟨g, hg⟩ := AdjoinRoot.mk_surjective y; ⟨AdjoinRoot.mk _ g, (hπ_mk g).trans hg⟩
  have hval (x : AdjoinRoot (f ^ m)) :
      ((m : K) • hermiteQuadForm f q) (π.toLinearMap x) = hermiteQuadForm (f ^ m) q x := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [smul_apply, AlgHom.toLinearMap_apply, hπ_mk, hermiteQuadForm_mk,
      hermiteQuadForm_mk, Algebra.trace_adjoinRoot_pow_mk hf m, Nat.cast_smul_eq_nsmul]
  rw [QuadraticForm.signature_eq_of_comp_surjective π.toLinearMap hπ_surj hval,
    QuadraticForm.signature_smul_of_pos _ (Nat.cast_pos.mpr hm)]
end Polynomial
namespace QuadraticForm
section OrderedBaseChange
variable {K E W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field E] [LinearOrder E] [IsStrictOrderedRing E] [Algebra K E] [AddCommGroup W] [Module K W]
/-- Extending scalars of a quadratic form along a strictly monotone field map preserves `sigPos`. -/
theorem sigPos_baseChange_of_strictMono [Invertible (2 : K)] (hι : StrictMono (algebraMap K E))
    (Q : QuadraticForm K W) : sigPos (Q.baseChange E) = sigPos Q := by
  by_cases hW : FiniteDimensional K W
  swap
  · have hE : ¬ Module.Finite E (E ⊗[K] W) := fun _ ↦ by
      let b := Module.Free.chooseBasis K W
      have : Infinite (Module.Free.ChooseBasisIndex K W) :=
        not_finite_iff_infinite.mp fun _ ↦ hW (Module.Finite.of_basis b)
      exact not_finite_iff_infinite.mpr inferInstance (Module.Finite.finite_basis (b.baseChange E))
    rw [sigPos_eq_zero_of_not_finite _ hE, sigPos_eq_zero_of_not_finite _ hW]
  obtain ⟨w, hw⟩ := Q.equivalent_weightedSumSquares
  have heq : (Q.baseChange E).Equivalent (weightedSumSquares E fun i ↦ algebraMap K E (w i)) :=
    (hw.baseChange E).trans ⟨baseChangeWeightedSumSquares w⟩
  rw [sigPos_of_equiv_weightedSumSquares heq, sigPos_of_equiv_weightedSumSquares hw]
  congr 1; ext i
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← map_zero (algebraMap K E), hι.lt_iff_lt]

/-- Extending scalars of a quadratic form along a strictly monotone field map preserves `sigNeg`. -/
theorem sigNeg_baseChange_of_strictMono [Invertible (2 : K)] (hι : StrictMono (algebraMap K E))
    (Q : QuadraticForm K W) : sigNeg (Q.baseChange E) = sigNeg Q := by
  rw [← sigPos_neg, ← baseChange_neg, sigPos_baseChange_of_strictMono hι (-Q), sigPos_neg]

/-- Extending scalars of `Q` along a strictly monotone field map preserves `signature`. -/
theorem signature_baseChange_of_strictMono [Invertible (2 : K)] (hι : StrictMono (algebraMap K E))
    (Q : QuadraticForm K W) : (Q.baseChange E).signature = Q.signature := by
  simp [signature_def, sigPos_baseChange_of_strictMono hι, sigNeg_baseChange_of_strictMono hι]

omit [IsStrictOrderedRing K] in
private lemma strictMono_algebraMap [SMulPosMono K E] : StrictMono (algebraMap K E) :=
  (algebraMap_mono E).strictMono_of_injective (algebraMap K E).injective

/-- Extending scalars of `Q` along an order-compatible field extension (`SMulPosMono K E`)
preserves `sigPos`. -/
@[simp] theorem sigPos_baseChange [Invertible (2 : K)] [SMulPosMono K E] (Q : QuadraticForm K W) :
    sigPos (Q.baseChange E) = sigPos Q :=
  sigPos_baseChange_of_strictMono strictMono_algebraMap Q

/-- Extending scalars of `Q` along an order-compatible field extension (`SMulPosMono K E`)
preserves `sigNeg`. -/
@[simp] theorem sigNeg_baseChange [Invertible (2 : K)] [SMulPosMono K E] (Q : QuadraticForm K W) :
    sigNeg (Q.baseChange E) = sigNeg Q :=
  sigNeg_baseChange_of_strictMono strictMono_algebraMap Q

/-- Extending scalars of `Q` along an order-compatible field extension (`SMulPosMono K E`)
preserves `signature`. -/
@[simp] theorem signature_baseChange [Invertible (2 : K)] [SMulPosMono K E]
    (Q : QuadraticForm K W) : (Q.baseChange E).signature = Q.signature :=
  signature_baseChange_of_strictMono strictMono_algebraMap Q
end OrderedBaseChange
end QuadraticForm
namespace Algebra
/-- Scalar extension of `weightedTraceQuadForm R A g` along `E` (`2 ∈ Rˣ`, `A` free over `R`). -/
@[simp] theorem weightedTraceQuadForm_baseChange {R E A : Type*} [CommRing R] [Invertible (2 : R)]
    [CommRing E] [Algebra R E] [CommRing A] [Algebra R A] [Module.Free R A]
    (g : A) : (weightedTraceQuadForm R A g).baseChange E =
      weightedTraceQuadForm E (E ⊗[R] A) (1 ⊗ₜ[R] g) := by
  apply baseChange_ext; intro x; rw [QuadraticForm.baseChange_one_tmul]
  change algebraMap R E (Algebra.trace R A (g * (x * x))) =
    Algebra.trace E (E ⊗[R] A) ((1 ⊗ₜ[R] g) * ((1 ⊗ₜ[R] x) * (1 ⊗ₜ[R] x)))
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, TauCeti.Algebra.trace_baseChange_tmul]

/-- Signature invariance of `weightedTraceQuadForm` along a strictly monotone field extension. -/
theorem signature_weightedTraceQuadForm_baseChange {K E A : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field E] [LinearOrder E] [IsStrictOrderedRing E] [Algebra K E]
    (hι : StrictMono (algebraMap K E)) [CommRing A] [Algebra K A] [FiniteDimensional K A] (g : A) :
    (weightedTraceQuadForm E (E ⊗[K] A) (1 ⊗ₜ[K] g)).signature =
      (weightedTraceQuadForm K A g).signature := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [← weightedTraceQuadForm_baseChange, QuadraticForm.signature_baseChange_of_strictMono hι]

/-- Rank-one local model: `(weightedTraceQuadForm R R c).signature = sign c`. -/
@[simp] theorem signature_weightedTraceQuadForm_self {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (c : R) : (weightedTraceQuadForm R R c).signature = (sign c : ℤ) := by
  have hQ : (weightedTraceQuadForm R R c).Equivalent
      ((Matrix.diagonal fun _ : Fin 1 ↦ c).toQuadraticForm') :=
    ⟨{ toLinearEquiv := (LinearEquiv.funUnique (Fin 1) R R).symm
       map_app' := fun x ↦ by
         change (Matrix.diagonal fun _ : Fin 1 ↦ c).toQuadraticForm' (fun _ ↦ x) =
           Algebra.trace R R (c * (x * x))
         simp [Matrix.toQuadraticForm'_apply, Matrix.mulVec, dotProduct]; ring }⟩
  rw [QuadraticForm.signature_eq_of_equiv hQ, QuadraticForm.signature_toQuadraticForm',
    Matrix.signature_diagonal, Finset.univ_unique, Finset.sum_singleton]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simp [hc, asymm hc, sign_neg hc]
  · simp
  · simp [hc, sign_pos hc]

/-- Explicit coordinate formula for `weightedTraceQuadForm` on `QuadraticAlgebra R (-1) 0`. -/
theorem weightedTraceQuadForm_quadraticAlgebra_neg_one_apply {R : Type*} [CommRing R]
    (w z : QuadraticAlgebra R (-1) 0) :
    weightedTraceQuadForm R (QuadraticAlgebra R (-1) 0) w z =
      2 * w.re * (z.re ^ 2 - z.im ^ 2) - 4 * w.im * z.re * z.im := by
  rw [weightedTraceQuadForm_apply, Algebra.trace_quadraticAlgebra_apply, QuadraticAlgebra.trace_def]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring

/-- Complexification local model: signature `0` via multiplication by `QuadraticAlgebra.omega`. -/
@[simp] theorem signature_weightedTraceQuadForm_quadraticAlgebra_neg_one {R : Type*} [CommRing R]
    [LinearOrder R] (w : QuadraticAlgebra R (-1) 0) :
    (weightedTraceQuadForm R (QuadraticAlgebra R (-1) 0) w).signature = 0 := by
  let C := QuadraticAlgebra R (-1) 0
  have hω : (QuadraticAlgebra.omega : C) * QuadraticAlgebra.omega = -1 := by
    ext <;> simp [QuadraticAlgebra.omega]
  let e : C ≃ₗ[R] C := LinearEquiv.ofLinearMap (LinearMap.mulLeft R (QuadraticAlgebra.omega : C))
    (-LinearMap.mulLeft R (QuadraticAlgebra.omega : C))
    (LinearMap.ext fun z ↦ by simp [LinearMap.mulLeft_apply, ← mul_assoc, hω])
    (LinearMap.ext fun z ↦ by simp [LinearMap.mulLeft_apply, ← mul_assoc, hω])
  have he (z : C) : weightedTraceQuadForm R C w (e z) = -weightedTraceQuadForm R C w z := by
    change Algebra.trace R C (w * ((QuadraticAlgebra.omega * z) * (QuadraticAlgebra.omega * z))) =
      -Algebra.trace R C (w * (z * z))
    rw [show w * ((QuadraticAlgebra.omega * z) * (QuadraticAlgebra.omega * z)) = -(w * (z * z)) by
      calc w * ((QuadraticAlgebra.omega * z) * (QuadraticAlgebra.omega * z))
          = w * ((QuadraticAlgebra.omega * QuadraticAlgebra.omega) * (z * z)) := by ring
        _ = -(w * (z * z)) := by rw [hω]; ring, map_neg]
  rw [QuadraticForm.signature_def, QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg _ e he, sub_self]
end Algebra
namespace Polynomial
section Helpers
/-- Scalar extension of `hermiteQuadForm p q` along `K →+* E` (`2 ∈ Kˣ`, `p ≠ 0`). -/
theorem equivalent_baseChange_hermiteQuadForm {K E : Type*} [Field K] [Invertible (2 : K)]
    [Field E] [Algebra K E] {p : K[X]} (hp : p ≠ 0) (q : K[X]) :
    ((hermiteQuadForm p q).baseChange E).Equivalent
      (hermiteQuadForm (p.map (algebraMap K E)) (q.map (algebraMap K E))) := by
  have : Module.Free K (AdjoinRoot p) := .of_basis (AdjoinRoot.powerBasisAux hp)
  have : Module.Finite K (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  let pT := p.map (Algebra.TensorProduct.includeRight (R := K) (A := E) (B := K)).toRingHom
  let e : E ⊗[K] AdjoinRoot p ≃ₐ[E] AdjoinRoot (p.map (algebraMap K E)) :=
    (AdjoinRoot.tensorAlgEquiv p pT rfl).trans
      (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid K E E) pT (p.map (algebraMap K E))
        (Associated.of_eq (by rw [Polynomial.map_map]; congr 1; ext x; simp [Algebra.smul_def])))
  let φ : AdjoinRoot p →ₐ[K] AdjoinRoot (p.map (algebraMap K E)) :=
    (e.toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight
  have hroot : φ (AdjoinRoot.root p) = AdjoinRoot.root (p.map (algebraMap K E)) := by
    change e (1 ⊗ₜ AdjoinRoot.root p) = _; rw [AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root,
      AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
  have he_mk : φ (AdjoinRoot.mk p q) =
      AdjoinRoot.mk (p.map (algebraMap K E)) (q.map (algebraMap K E)) := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, hf, hg, Polynomial.map_add, map_add]
    | monomial n c =>
      have hc : φ (AdjoinRoot.of p c) =
          AdjoinRoot.of (p.map (algebraMap K E)) (algebraMap K E c) :=
        (congrArg φ (AdjoinRoot.algebraMap_eq p ▸ rfl)).trans (φ.commutes c)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        map_mul, map_pow, hc, hroot, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rw [hermiteQuadForm_def, Algebra.weightedTraceQuadForm_baseChange (AdjoinRoot.mk p q),
    hermiteQuadForm_def, ← he_mk]
  exact ⟨Algebra.weightedTraceQuadFormCongr e _⟩

private lemma signature_hermiteQuadForm_of_isUnit {R : Type*} [Field R] [LinearOrder R]
    {u : R[X]} (hu : IsUnit u) (q : R[X]) : (hermiteQuadForm u q).signature = 0 := by
  have : Subsingleton (AdjoinRoot u) := Ideal.Quotient.subsingleton_iff.mpr
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) hu)
  rw [show hermiteQuadForm u q = 0 from QuadraticMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero]; rfl, QuadraticForm.signature_zero]

private lemma signature_hermiteQuadForm_eq_tarskiQuery_of_isRealClosed
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {p : R[X]} (hp : p ≠ 0) (q : R[X]) : (hermiteQuadForm p q).signature = p.tarskiQuery q := by
  induction p using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hp
  | @h1 u hu =>
    rw [signature_hermiteQuadForm_of_isUnit hu,
      eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu), tarskiQuery_C_left]
  | @hpr f m hprime =>
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [pow_zero, signature_hermiteQuadForm_of_isUnit isUnit_one, ← C_1, tarskiQuery_C_left]
    · have hf0 := hprime.ne_zero
      rw [signature_hermiteQuadForm_pow hf0 (Nat.pos_of_ne_zero hm0) q,
        tarskiQuery_pow_left f q hm0]
      let fm : R[X] := f * C f.leadingCoeff⁻¹
      have hfm_monic : fm.Monic := monic_mul_leadingCoeff_inv hf0
      have hfm_irr : Irreducible fm := irreducible_mul_leadingCoeff_inv.mpr hprime.irreducible
      obtain ⟨u, hu⟩ := isUnit_C.mpr ((inv_ne_zero (leadingCoeff_ne_zero.mpr hf0)).isUnit)
      have hassoc : Associated f fm := ⟨u, by rw [hu]⟩
      let eA : AdjoinRoot f ≃ₐ[R] AdjoinRoot fm := AdjoinRoot.algEquivOfAssociated R f fm hassoc
      have hsig_a : (hermiteQuadForm f q).signature = (hermiteQuadForm fm q).signature := by
        rw [hermiteQuadForm_def, hermiteQuadForm_def,
          ← AdjoinRoot.algHomOfDvd_mk (R := R) hassoc.symm.dvd q]
        exact QuadraticForm.signature_eq_of_equiv ⟨Algebra.weightedTraceQuadFormCongr eA _⟩
      rw [hsig_a, hassoc.tarskiQuery_eq q]
      rcases natDegree_eq_one_or_two_of_irreducible hfm_irr with hd1 | hd2
      · have hr : fm = X - C (-fm.coeff 0) := by
          conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hd1.le]
          have hc1 : fm.coeff 1 = 1 := by simpa only [Monic.def, leadingCoeff, hd1] using hfm_monic
          rw [hc1, C_1, one_mul, C_neg, sub_neg_eq_add]
        have hisom : (hermiteQuadForm (X - C (-fm.coeff 0)) q).Equivalent
            (Algebra.weightedTraceQuadForm R R (q.eval (-fm.coeff 0))) := by
          rw [hermiteQuadForm_def, ← quotientSpanXSubCAlgEquiv_mk (-fm.coeff 0) q]
          exact ⟨Algebra.weightedTraceQuadFormCongr (quotientSpanXSubCAlgEquiv (-fm.coeff 0)) _⟩
        rw [hr, QuadraticForm.signature_eq_of_equiv hisom,
          Algebra.signature_weightedTraceQuadForm_self, tarskiQuery_eq_sum, roots_X_sub_C,
          Multiset.toFinset_singleton, Finset.sum_singleton]
      · have : Fact (Irreducible fm) := ⟨hfm_irr⟩
        have hrepr := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hd2.le)
        have hc2 : fm.coeff 2 = 1 := by simpa only [Monic.def, leadingCoeff, hd2] using hfm_monic
        have hdisc : discrim (1 : R) (fm.coeff 1) (fm.coeff 0) < 0 := by
          rw [← hc2]
          exact ((irreducible_iff_natDegree_or_discrim_neg.mp hfm_irr).resolve_left (by omega)).2
        obtain ⟨s, hs⟩ := IsSquare.of_nonneg (by rw [discrim] at hdisc; linarith :
          0 ≤ fm.coeff 0 - (fm.coeff 1 / 2) ^ 2)
        let z : QuadraticAlgebra R (-1) 0 := ⟨-(fm.coeff 1 / 2), s⟩
        have hhq : fm = X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) := by
          have h1 : 2 * z.re = -fm.coeff 1 := by dsimp [z]; ring
          have h0 : z.re ^ 2 + z.im ^ 2 = fm.coeff 0 := by dsimp [z]; linear_combination -hs
          rw [hrepr, hc2, h1, h0, C_1, one_mul, C_neg]; ring
        have hz_root : aeval z fm = 0 := by
          rw [aeval_def, ← eval_map, hhq, Polynomial.map_quadratic_eq_mul_star]; simp
        let φ := AdjoinRoot.liftAlgHom fm (Algebra.ofId R (QuadraticAlgebra R (-1) 0)) z hz_root
        have hsurj : Function.Surjective φ := by
          change Function.Surjective φ.toLinearMap; rw [← LinearMap.range_eq_top]
          refine Submodule.eq_top_of_finrank_eq ?_
          rw [LinearMap.finrank_range_of_inj φ.toRingHom.injective,
            PowerBasis.finrank (AdjoinRoot.powerBasis hfm_irr.ne_zero), AdjoinRoot.powerBasis_dim,
            hd2, QuadraticAlgebra.finrank_eq_two]
        let eQ := AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, hsurj⟩
        have hnr := ((irreducible_iff_of_isRealClosed.mp hfm_irr).resolve_left (by omega)).2
        rw [hermiteQuadForm_def,
          QuadraticForm.signature_eq_of_equiv ⟨Algebra.weightedTraceQuadFormCongr eQ _⟩,
          Algebra.signature_weightedTraceQuadForm_quadraticAlgebra_neg_one]
        simp [tarskiQuery_eq_sum, (roots_eq_zero_iff_not_isRoot hfm_monic.ne_zero).mpr hnr]
  | @hcp f g hrel ihf ihg =>
    have hf := left_ne_zero_of_mul hp; have hg := right_ne_zero_of_mul hp
    have : FiniteDimensional R (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
    have : FiniteDimensional R (AdjoinRoot g) := (AdjoinRoot.powerBasis hg).finite
    have hisom : (hermiteQuadForm (f * g) q).Equivalent (Algebra.weightedTraceQuadForm R
        (AdjoinRoot f × AdjoinRoot g) (AdjoinRoot.mk f q, AdjoinRoot.mk g q)) := by
      rw [hermiteQuadForm_def, ← AdjoinRoot.mulCoprimeAlgEquiv_mk hrel.isCoprime q]
      exact ⟨Algebra.weightedTraceQuadFormCongr (AdjoinRoot.mulCoprimeAlgEquiv hrel.isCoprime) _⟩
    rw [QuadraticForm.signature_eq_of_equiv hisom, Algebra.signature_weightedTraceQuadForm_prod,
      ← hermiteQuadForm_def, ← hermiteQuadForm_def, ihf hf, ihg hg,
      tarskiQuery_mul_left_of_isCoprime hrel.isCoprime q]
end Helpers

section SylvesterHermite
/-- For `p ≠ 0`,
`(hermiteQuadForm p q).signature = (PaperLib.Polynomial.hermiteMatrix p q).signature`. -/
theorem signature_hermiteQuadForm_eq_signature_hermiteMatrix {F : Type*} [Field F] [LinearOrder F]
    {p : F[X]} (hp : p ≠ 0) (q : F[X]) :
    (hermiteQuadForm p q).signature = (PaperLib.Polynomial.hermiteMatrix p q).signature := by
  rw [hermiteQuadForm_def, Algebra.weightedTraceQuadForm_def,
    QuadraticForm.signature_toQuadraticMap_eq_matrix_signature (AdjoinRoot.powerBasisAux hp),
    toMatrix_weightedTraceBilin_powerBasisAux hp q]
variable {K R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R] [IsRealClosure K R]
/-- **Sylvester–Hermite Trace-Signature Theorem** on `AdjoinRoot p` (`p ≠ 0`). -/
theorem signature_hermiteQuadForm_eq_tarskiQuery {p : K[X]} (hp : p ≠ 0) (q : K[X]) :
    (hermiteQuadForm p q).signature =
      (p.map (algebraMap K R)).tarskiQuery (q.map (algebraMap K R)) := by
  have : IsRealClosed R := IsRealClosure.toIsRealClosed K
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [← QuadraticForm.signature_baseChange_of_strictMono
      (IsRealClosure.algebraMap_strictMono (K := K) (R := R)) (hermiteQuadForm p q),
    QuadraticForm.signature_eq_of_equiv (equivalent_baseChange_hermiteQuadForm hp q),
    signature_hermiteQuadForm_eq_tarskiQuery_of_isRealClosed (Polynomial.map_ne_zero hp)]

/-- Matrix form of Sylvester–Hermite: `(PaperLib.Polynomial.hermiteMatrix p q).signature` equals
the Tarski query. -/
theorem signature_hermiteMatrix_eq_tarskiQuery {p : K[X]} (hp : p ≠ 0) (q : K[X]) :
    (PaperLib.Polynomial.hermiteMatrix p q).signature =
      (p.map (algebraMap K R)).tarskiQuery (q.map (algebraMap K R)) :=
  (signature_hermiteQuadForm_eq_signature_hermiteMatrix hp q).symm.trans
    (signature_hermiteQuadForm_eq_tarskiQuery (R := R) hp q)

/-- **Sylvester–Hermite root counting (`q = 1`)** on `AdjoinRoot p` (`p ≠ 0`). -/
theorem signature_hermiteQuadForm_one_eq_card_roots {p : K[X]} (hp : p ≠ 0) :
    (hermiteQuadForm p 1).signature = ((p.map (algebraMap K R)).roots.toFinset.card : ℤ) := by
  rw [signature_hermiteQuadForm_eq_tarskiQuery (R := R) hp 1, Polynomial.map_one,
    tarskiQuery_one_right]

/-- Unweighted `traceQuadForm` form of Sylvester–Hermite root counting on `AdjoinRoot p`. -/
theorem signature_traceQuadForm_adjoinRoot_eq_card_roots {p : K[X]} (hp : p ≠ 0) :
    (Algebra.traceQuadForm K (AdjoinRoot p)).signature =
      ((p.map (algebraMap K R)).roots.toFinset.card : ℤ) := by
  rw [← hermiteQuadForm_one, signature_hermiteQuadForm_one_eq_card_roots (R := R) hp]

/-- **Positive-definiteness criterion** on `AdjoinRoot p` (`p ≠ 0`). -/
theorem posDef_traceQuadForm_adjoinRoot_iff {p : K[X]} (hp : p ≠ 0) :
    (Algebra.traceQuadForm K (AdjoinRoot p)).PosDef ↔
      (p.map (algebraMap K R)).roots.toFinset.card = p.natDegree := by
  have : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  rw [QuadraticForm.posDef_iff_signature_eq_finrank,
    PowerBasis.finrank (AdjoinRoot.powerBasis hp), AdjoinRoot.powerBasis_dim,
    signature_traceQuadForm_adjoinRoot_eq_card_roots (R := R) hp, Nat.cast_inj]
end SylvesterHermite
end Polynomial
namespace RealSpectrum
open PaperLib.RealSpectrum
section BeckerSerreAlgebraic
variable {K L R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [Field R] [Algebra K R] [IsRealClosure K R]
private lemma isRealClosure_realClosure_of_extendingOrdering (O : extendingOrderings K L) :
    let _ := O.1.linearOrder
    let _ := O.1.isStrictOrderedRing
    IsRealClosure K (RealClosure L) := by
  let _ := O.1.linearOrder; have := O.1.isStrictOrderedRing
  have hmono : Monotone (algebraMap K L) := (monotone_iff_map_nonneg (algebraMap K L)).mpr
    fun c hc ↦ O.1.linearOrder_nonneg_iff.mpr (O.2 c hc)
  exact { isRealClosed := inferInstance
          isAlgebraic := Algebra.IsAlgebraic.trans K L (RealClosure L)
          isSquare_algebraMap_of_nonneg := fun {c} hc ↦ by
            rw [IsScalarTower.algebraMap_apply K L (RealClosure L)]
            exact IsRealClosure.isSquare_algebraMap_of_nonneg
              (by simpa only [map_zero] using hmono hc) }

/-- **Becker–Serre bijection** `(L →ₐ[K] R) ≃ RealSpectrum.extendingOrderings K L`. -/
@[no_expose] noncomputable def algHomEquivExtendingOrderings :
    (L →ₐ[K] R) ≃ extendingOrderings K L :=
  let toOrd (σ : L →ₐ[K] R) : extendingOrderings K L := by
    have : IsRealClosed R := IsRealClosure.toIsRealClosed K
    let := IsRealClosed.linearOrder R; have := IsRealClosed.isStrictOrderedRing R
    refine ⟨ofRingHom σ.toRingHom, fun c hc ↦ ?_⟩
    rw [mem_ofRingHom_iff]; change 0 ≤ σ (algebraMap K L c)
    rw [σ.commutes, ← map_zero (algebraMap K R)]
    exact (IsRealClosure.algebraMap_strictMono (K := K) (R := R)).monotone hc
  let ofOrd (O : extendingOrderings K L) : L →ₐ[K] R := by
    let _ := O.1.linearOrder; have := O.1.isStrictOrderedRing
    have := isRealClosure_realClosure_of_extendingOrdering O
    exact (IsRealClosure.equiv K (RealClosure L) R).toAlgHom.comp
      (IsScalarTower.toAlgHom K L (RealClosure L))
  { toFun := toOrd
    invFun := ofOrd
    left_inv := fun σ ↦ by
      have : IsRealClosed R := IsRealClosure.toIsRealClosed K
      let := IsRealClosed.linearOrder R; have := IsRealClosed.isStrictOrderedRing R
      set O := toOrd σ
      let _ := O.1.linearOrder; have := O.1.isStrictOrderedRing
      have := isRealClosure_realClosure_of_extendingOrdering O
      have hσ_mono : Monotone σ.toRingHom := (monotone_iff_map_nonneg σ.toRingHom).mpr
        fun x hx ↦ mem_ofRingHom_iff.mp (O.1.linearOrder_nonneg_iff.mp hx)
      let liftσ := IsRealClosure.liftRingHom (K := L) (R := RealClosure L) (L := R) σ.toRingHom
        (fun x hx ↦ IsSquare.of_nonneg (by simpa only [map_zero] using hσ_mono hx))
      let liftσAlg : RealClosure L →ₐ[K] R :=
        { liftσ with
          commutes' := fun c ↦ by
            rw [IsScalarTower.algebraMap_apply K L (RealClosure L)]
            exact (IsRealClosure.liftRingHom_algebraMap _ _ _).trans (σ.commutes c) }
      ext x; change ((IsRealClosure.equiv K (RealClosure L) R).toAlgHom.comp
        (IsScalarTower.toAlgHom K L (RealClosure L))) x = σ x
      rw [Subsingleton.elim (IsRealClosure.equiv K (RealClosure L) R).toAlgHom liftσAlg,
        AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
      exact IsRealClosure.liftRingHom_algebraMap _ _ x
    right_inv := fun O ↦ by
      have : IsRealClosed R := IsRealClosure.toIsRealClosed K
      let := IsRealClosed.linearOrder R; have := IsRealClosed.isStrictOrderedRing R
      let _ := O.1.linearOrder; have := O.1.isStrictOrderedRing
      have := isRealClosure_realClosure_of_extendingOrdering O
      apply Subtype.ext; ext x; change x ∈ ofRingHom (ofOrd O).toRingHom ↔ x ∈ O.1
      rw [mem_ofRingHom_iff, ← O.1.linearOrder_nonneg_iff]
      change 0 ≤ (IsRealClosure.equiv K (RealClosure L) R) (algebraMap L (RealClosure L) x) ↔ 0 ≤ x
      let ψ := (IsRealClosure.equiv K (RealClosure L) R).toRingEquiv.toRingHom
      have hcomp : StrictMono (fun y : L ↦
          (IsRealClosure.equiv K (RealClosure L) R) (algebraMap L (RealClosure L) y)) :=
        ψ.strictMono_of_isRealClosed.comp (RealClosure.algebraMap_strictMono L)
      simpa only [map_zero] using hcomp.le_iff_le (a := (0 : L)) (b := x) }

/-- Membership in the prime cone `algHomEquivExtendingOrderings σ` is equivalent to
`IsSquare (σ x)`. -/
@[simp] theorem mem_algHomEquivExtendingOrderings_iff (σ : L →ₐ[K] R) (x : L) :
    x ∈ (algHomEquivExtendingOrderings σ : PaperLib.RealSpectrum L) ↔ IsSquare (σ x) := by
  have : IsRealClosed R := IsRealClosure.toIsRealClosed K
  let := IsRealClosed.linearOrder R; have := IsRealClosed.isStrictOrderedRing R
  change x ∈ ofRingHom σ.toRingHom ↔ IsSquare (σ x)
  rw [mem_ofRingHom_iff, IsRealClosed.nonneg_iff_isSquare]; rfl

/-- When `R` carries a compatible strict linear order, `algHomEquivExtendingOrderings σ` is
`RealSpectrum.ofRingHom σ`. -/
@[simp] theorem coe_algHomEquivExtendingOrderings_of_linearOrder [LinearOrder R]
    [IsStrictOrderedRing R] (σ : L →ₐ[K] R) :
    (algHomEquivExtendingOrderings σ : PaperLib.RealSpectrum L) = ofRingHom (σ : L →+* R) := by
  have : IsRealClosed R := IsRealClosure.toIsRealClosed K
  ext x; rw [mem_algHomEquivExtendingOrderings_iff, mem_ofRingHom_iff,
    IsRealClosed.nonneg_iff_isSquare]; rfl

/-- Under `(algHomEquivExtendingOrderings).symm O`, squares in `R` pull back to `O`. -/
@[simp] theorem isSquare_algHomEquivExtendingOrderings_symm_apply (O : extendingOrderings K L)
    (x : L) : IsSquare ((algHomEquivExtendingOrderings (R := R)).symm O x) ↔ x ∈ O.1 := by
  rw [← mem_algHomEquivExtendingOrderings_iff, Equiv.apply_symm_apply]

/-- When `R` carries a compatible strict linear order, pulling back along
`(algHomEquivExtendingOrderings).symm O` recovers `O`. -/
@[simp] theorem ofRingHom_algHomEquivExtendingOrderings_symm_apply [LinearOrder R]
    [IsStrictOrderedRing R] (O : extendingOrderings K L) :
    ofRingHom (((algHomEquivExtendingOrderings (R := R)).symm O : L →ₐ[K] R) : L →+* R) = O.1 := by
  rw [← coe_algHomEquivExtendingOrderings_of_linearOrder, Equiv.apply_symm_apply]

variable (R) in
/-- An algebraic extension `L / K` admits an order extending `K` iff `Nonempty (L →ₐ[K] R)`. -/
theorem exists_extending_linearOrder_iff_nonempty_algHom :
    (∃ o : LinearOrder L, let := o; IsStrictOrderedRing L ∧ StrictMono (algebraMap K L)) ↔
      Nonempty (L →ₐ[K] R) := by
  refine Iff.trans ?_ (algHomEquivExtendingOrderings (K := K) (L := L) (R := R)).nonempty_congr.symm
  refine ⟨fun ⟨o, ho, hsm⟩ ↦ ?_, fun ⟨⟨O, hO⟩⟩ ↦ ?_⟩
  · let := o; exact ⟨⟨ofLinearOrder L, fun c hc ↦ by
      rw [mem_ofLinearOrder_iff, ← map_zero (algebraMap K L)]; exact hsm.monotone hc⟩⟩
  · let _ := O.linearOrder; have := O.isStrictOrderedRing
    exact ⟨O.linearOrder, inferInstance,
      ((monotone_iff_map_nonneg (algebraMap K L)).mpr fun c hc ↦
        O.linearOrder_nonneg_iff.mpr (hO c hc)).strictMono_of_injective
        (algebraMap K L).injective⟩
end BeckerSerreAlgebraic
end RealSpectrum
namespace Algebra
section BeckerSerreFinite
variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [Algebra K L] [FiniteDimensional K L]
/-- `Algebra.traceQuadForm K L` of a finite extension `L / K` is nondegenerate. -/
theorem nondegenerate_traceQuadForm : (traceQuadForm K L).Nondegenerate := by
  have : CharZero K := inferInstance; have : Algebra.IsSeparable K L := inferInstance
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [← QuadraticMap.nondegenerate_associated_iff, associated_traceQuadForm]
  exact traceForm_nondegenerate K L

/-- **Becker–Serre trace-signature formula**: `(traceQuadForm K L).signature = #Hom_K(L, R)`. -/
theorem signature_traceQuadForm_eq_card_algHom (R : Type*) [Field R] [Algebra K R]
    [IsRealClosure K R] : (traceQuadForm K L).signature = (Nat.card (L →ₐ[K] R) : ℤ) := by
  classical
  have : IsRealClosed R := IsRealClosure.toIsRealClosed K
  let := IsRealClosed.linearOrder R; have := IsRealClosed.isStrictOrderedRing R
  have : CharZero K := inferInstance; have : Algebra.IsSeparable K L := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  let pb := (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral α)).map
    ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  let μ := minpoly K pb.gen
  have hμ0 : μ ≠ 0 := (minpoly.irreducible (Algebra.IsIntegral.isIntegral pb.gen)).ne_zero
  let e := AdjoinRoot.equiv' μ pb (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (minpoly.aeval K pb.gen)
  have hisom : (traceQuadForm K (AdjoinRoot μ)).Equivalent (traceQuadForm K L) := by
    rw [← weightedTraceQuadForm_one, ← weightedTraceQuadForm_one, ← map_one e]
    exact ⟨weightedTraceQuadFormCongr e 1⟩
  let eHom : (L →ₐ[K] R) ≃ (AdjoinRoot μ →ₐ[K] R) :=
    { toFun := fun σ ↦ σ.comp e.toAlgHom, invFun := fun τ ↦ τ.comp e.symm.toAlgHom,
      left_inv := fun σ ↦ by ext; simp, right_inv := fun τ ↦ by ext; simp }
  have hfin : {x : R // x ∈ μ.aroots R} ≃ (μ.map (algebraMap K R)).roots.toFinset :=
    Equiv.subtypeEquivRight fun x ↦ by rw [Multiset.mem_toFinset, aroots_def]
  rw [← QuadraticForm.signature_eq_of_equiv hisom,
    Polynomial.signature_traceQuadForm_adjoinRoot_eq_card_roots (R := R) hμ0,
    Nat.card_congr eHom, Nat.card_congr (AdjoinRoot.equiv R K μ hμ0), Nat.card_congr hfin,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Becker–Serre trace-signature theorem**: `(traceQuadForm K L).signature = #Ord(L / K)`. -/
theorem signature_traceQuadForm_eq_card_extendingOrderings :
    (traceQuadForm K L).signature = (Nat.card (RealSpectrum.extendingOrderings K L) : ℤ) := by
  rw [signature_traceQuadForm_eq_card_algHom (L := L) (RealClosure K),
    Nat.card_congr RealSpectrum.algHomEquivExtendingOrderings]
end BeckerSerreFinite
end Algebra
namespace RealSpectrum
section BeckerSerreCorollaries
variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [Algebra K L] [FiniteDimensional K L]
/-- For a finite extension `L / K` of an ordered field `K`, `extendingOrderings K L` is finite. -/
instance instFiniteExtendingOrderings : Finite (extendingOrderings K L) :=
  have : Finite (L →ₐ[K] RealClosure K) := inferInstance
  Finite.of_equiv (L →ₐ[K] RealClosure K) algHomEquivExtendingOrderings

/-- A finite field extension `L / K` admits at most `Module.finrank K L` extending orderings. -/
theorem card_extendingOrderings_le_finrank :
    Nat.card (extendingOrderings K L) ≤ Module.finrank K L := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Algebra.traceQuadForm K L)
    Algebra.nondegenerate_traceQuadForm
  have hsig := Algebra.signature_traceQuadForm_eq_card_extendingOrderings (K := K) (L := L)
  rw [QuadraticForm.signature_def] at hsig; omega

/-- Parity: `Module.finrank K L - Nat.card (extendingOrderings K L)` is even. -/
theorem even_finrank_sub_card_extendingOrderings :
    Even (Module.finrank K L - Nat.card (extendingOrderings K L)) := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Algebra.traceQuadForm K L)
    Algebra.nondegenerate_traceQuadForm
  have h := Algebra.signature_traceQuadForm_eq_card_extendingOrderings (K := K) (L := L)
  rw [QuadraticForm.signature_def] at h; exact ⟨_root_.sigNeg (Algebra.traceQuadForm K L), by omega⟩

/-- Congruence modulo `2` between the number of extending orderings and `[L : K]`. -/
theorem card_extendingOrderings_modEq_finrank :
    Nat.card (extendingOrderings K L) ≡ Module.finrank K L [MOD 2] := by
  have := card_extendingOrderings_le_finrank (K := K) (L := L)
  obtain ⟨k, hk⟩ := even_finrank_sub_card_extendingOrderings (K := K) (L := L)
  rw [Nat.ModEq]; omega

/-- Every finite extension `L / K` of odd degree admits an odd number of extending orderings. -/
theorem odd_card_extendingOrderings_of_odd_finrank (hodd : Odd (Module.finrank K L)) :
    Odd (Nat.card (extendingOrderings K L)) := by
  have := card_extendingOrderings_le_finrank (K := K) (L := L)
  obtain ⟨k, hk⟩ := even_finrank_sub_card_extendingOrderings (K := K) (L := L)
  obtain ⟨m, hm⟩ := hodd; exact ⟨m - k, by omega⟩

/-- **Totally real characterization**: `#Ord(L / K) = [L : K]` iff `(traceQuadForm K L).PosDef`. -/
theorem card_extendingOrderings_eq_finrank_iff_posDef :
    Nat.card (extendingOrderings K L) = Module.finrank K L ↔
      (Algebra.traceQuadForm K L).PosDef := by
  simp [QuadraticForm.posDef_iff_signature_eq_finrank,
    Algebra.signature_traceQuadForm_eq_card_extendingOrderings]
end BeckerSerreCorollaries
end RealSpectrum
namespace Polynomial
section Witnesses
/-- Scoped `Fact` instance for irreducibility of `X ^ 2 - 2 : ℚ[X]`. -/
scoped instance instFactIrreducibleXSqSubTwoRat :
    Fact (Irreducible (X ^ 2 - 2 : ℚ[X])) :=
  ⟨by simpa only [Nat.cast_ofNat, C_ofNat] using
    TauCeti.Multiquadratic.irreducible_X_sq_sub_C_natCast_of_prime Nat.prime_two⟩

/-- `Fact` instance for irreducibility of `X ^ 2 + 1 : ℚ[X]`. -/
instance instFactIrreducibleXSqAddOneRat :
    Fact (Irreducible (X ^ 2 + 1 : ℚ[X])) := ⟨irreducible_X_sq_add_one ℚ⟩

/-- Scoped `Fact` instance for irreducibility of `X ^ 3 - 2 : ℚ[X]`. -/
scoped instance instFactIrreducibleXCubeSubTwoRat :
    Fact (Irreducible (X ^ 3 - 2 : ℚ[X])) := ⟨TauCeti.irreducible_X_pow_three_sub_two⟩

private lemma rat_witness_eval {p : ℚ[X]} [hi : Fact (Irreducible p)] {r : ℕ}
    (hreal : (p.map (algebraMap ℚ ℝ)).roots.toFinset.card = r) :
    Nontrivial (AdjoinRoot p) ∧ (Algebra.traceQuadForm ℚ (AdjoinRoot p)).signature = (r : ℤ) ∧
      ((Algebra.traceQuadForm ℚ (AdjoinRoot p)).PosDef ↔ r = p.natDegree) ∧
      Nat.card (RealSpectrum.extendingOrderings ℚ (AdjoinRoot p)) = r := by
  have hp0 : p ≠ 0 := hi.out.ne_zero
  have : FiniteDimensional ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp0).finite
  have hrc := (card_roots_toFinset_map_eq_of_strictMono (RealClosure.algebraMap_strictMono ℚ)
    Rat.cast_strictMono p).trans hreal
  have hsig : (Algebra.traceQuadForm ℚ (AdjoinRoot p)).signature = (r : ℤ) :=
    (signature_traceQuadForm_adjoinRoot_eq_card_roots (R := RealClosure ℚ) hp0).trans (by rw [hrc])
  have hpos : (Algebra.traceQuadForm ℚ (AdjoinRoot p)).PosDef ↔ r = p.natDegree :=
    (posDef_traceQuadForm_adjoinRoot_iff (R := RealClosure ℚ) hp0).trans (by rw [hrc])
  have h := Algebra.signature_traceQuadForm_eq_card_extendingOrderings (K := ℚ) (L := AdjoinRoot p)
  exact ⟨inferInstance, hsig, hpos, by omega⟩

/-- Real quadratic witness `ℚ(√2) = AdjoinRoot (X ^ 2 - 2 : ℚ[X])` over `ℚ`. -/
theorem rat_adjoinRoot_X_sq_sub_two_witness :
    Nontrivial (AdjoinRoot (X ^ 2 - 2 : ℚ[X])) ∧
      (Algebra.traceQuadForm ℚ (AdjoinRoot (X ^ 2 - 2 : ℚ[X]))).signature = 2 ∧
      (Algebra.traceQuadForm ℚ (AdjoinRoot (X ^ 2 - 2 : ℚ[X]))).PosDef ∧
      Nat.card (RealSpectrum.extendingOrderings ℚ (AdjoinRoot (X ^ 2 - 2 : ℚ[X]))) = 2 := by
  have hreal : ((X ^ 2 - 2 : ℚ[X]).map (algebraMap ℚ ℝ)).roots.toFinset.card = 2 := by
    have hp : (X ^ 2 - 2 : ℚ[X]).map (algebraMap ℚ ℝ) =
        (X - C (Real.sqrt 2)) * (X - C (-Real.sqrt 2)) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_ofNat, map_X]
      rw [show (X - C (Real.sqrt 2)) * (X - C (-Real.sqrt 2)) =
          X ^ 2 - C (Real.sqrt 2) * C (Real.sqrt 2) by rw [C_neg, sub_neg_eq_add]; ring,
        ← C_mul, Real.mul_self_sqrt (by norm_num), C_ofNat]
    have hne : Real.sqrt 2 ≠ -Real.sqrt 2 := by
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hp, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C, Multiset.toFinset_add, Multiset.toFinset_singleton,
      Multiset.toFinset_singleton,
      Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne)]; simp
  obtain ⟨hnt, hsig, hpos, hord⟩ := rat_witness_eval (p := (X ^ 2 - 2 : ℚ[X])) hreal
  exact ⟨hnt, hsig, hpos.mpr (by compute_degree! : (X ^ 2 - 2 : ℚ[X]).natDegree = 2).symm, hord⟩

/-- Imaginary quadratic witness `ℚ(√(-1)) = AdjoinRoot (X ^ 2 + 1 : ℚ[X])` over `ℚ`. -/
theorem rat_adjoinRoot_X_sq_add_one_witness :
    Nontrivial (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) ∧
      (Algebra.traceQuadForm ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))).signature = 0 ∧
      ¬ (Algebra.traceQuadForm ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))).PosDef ∧
      IsEmpty (RealSpectrum.extendingOrderings ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))) := by
  have hreal : ((X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ ℝ)).roots.toFinset.card = 0 := by
    let p : ℝ[X] := (X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ ℝ)
    have hp_eq : p = X ^ 2 + 1 := by simp [p]
    have h0 : p.roots = 0 := (roots_eq_zero_iff_not_isRoot
        (hp_eq ▸ X_pow_add_C_ne_zero (by decide) 1)).mpr fun x hx ↦ by
      rw [IsRoot.def, hp_eq, eval_add, eval_pow, eval_X, eval_one] at hx; nlinarith [sq_nonneg x]
    change p.roots.toFinset.card = 0; simp [h0]
  obtain ⟨hnt, hsig, hpos, hord⟩ := rat_witness_eval (p := (X ^ 2 + 1 : ℚ[X])) hreal
  have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have : FiniteDimensional ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) :=
    (AdjoinRoot.powerBasis (irreducible_X_sq_add_one ℚ).ne_zero).finite
  exact ⟨hnt, hsig, fun hp ↦ by have := hpos.mp hp; omega,
    (Nat.card_eq_zero.mp hord).resolve_right (not_infinite_iff_finite.mpr inferInstance)⟩

/-- Pure cubic witness `ℚ(∛2) = AdjoinRoot (X ^ 3 - 2 : ℚ[X])` over `ℚ`. -/
theorem rat_adjoinRoot_X_cube_sub_two_witness :
    Nontrivial (AdjoinRoot (X ^ 3 - 2 : ℚ[X])) ∧
      (Algebra.traceQuadForm ℚ (AdjoinRoot (X ^ 3 - 2 : ℚ[X]))).signature = 1 ∧
      ¬ (Algebra.traceQuadForm ℚ (AdjoinRoot (X ^ 3 - 2 : ℚ[X]))).PosDef ∧
      Nat.card (RealSpectrum.extendingOrderings ℚ (AdjoinRoot (X ^ 3 - 2 : ℚ[X]))) = 1 := by
  have hreal : ((X ^ 3 - 2 : ℚ[X]).map (algebraMap ℚ ℝ)).roots.toFinset.card = 1 := by
    let p : ℝ[X] := (X ^ 3 - 2 : ℚ[X]).map (algebraMap ℚ ℝ)
    have hp_eq : p = X ^ 3 - 2 := by simp [p]
    have hpR0 : p ≠ 0 := hp_eq ▸ X_pow_sub_C_ne_zero (by decide) 2
    have hpR_deg : p.natDegree = 3 := by rw [hp_eq]; compute_degree!
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := p) (by rw [hpR_deg]; decide)
    have huniq : p.roots.toFinset = {r} := by
      ext x; rw [Multiset.mem_toFinset, mem_roots hpR0, Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hr⟩
      rw [IsRoot.def, hp_eq, eval_sub, eval_pow, eval_X, eval_ofNat, sub_eq_zero] at hx hr
      exact Odd.pow_injective (by decide : Odd 3) (hx.trans hr.symm)
    change p.roots.toFinset.card = 1; rw [huniq, Finset.card_singleton]
  obtain ⟨hnt, hsig, hpos, hord⟩ := rat_witness_eval (p := (X ^ 3 - 2 : ℚ[X])) hreal
  have hd : (X ^ 3 - 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  exact ⟨hnt, hsig, fun hp ↦ by have := hpos.mp hp; omega, hord⟩
end Witnesses
end Polynomial

end
