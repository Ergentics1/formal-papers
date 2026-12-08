module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.RingTheory.MvPolynomial.PoincareLemma

/-!
# Planar Polynomial Vector Fields, Pullbacks, Poincaré Compactification, and Root Bounds

Reusable algebraic and analytic infrastructure for planar polynomial vector fields modeled directly
on `MvPolynomial (Fin 2) R` (`X 0` for $x$, `X 1` for $y$) and maps `R × R → R × R`.

## Main declarations

* `MvPolynomial.planarJacobian`, `MvPolynomial.planarJacobian_eq_det_jacobiMatrixAt`,
  `MvPolynomial.hamiltonianField`, `MvPolynomial.hamiltonianField_orthogonal`,
  `Dynamics.annularField`, `Dynamics.radialField`, `Dynamics.stripField`,
  `MvPolynomial.scaledPullback`, `MvPolynomial.smul_scaledPullback_annular`,
  `MvPolynomial.scaledPullback_annular`, `MvPolynomial.scaledPullback_strip`,
  `MvPolynomial.scaledPullback_radial`, `Dynamics.pullbackField`,
  `Dynamics.jacobiMatrix_mulVec_pullbackField`, `Dynamics.pullbackField_eq_zero_iff`,
  `Dynamics.eval_planarJacobian_smul_pullbackField`: planar Jacobians, Hamiltonian and canonical
  parallel vector fields, and adjugate-scaled / pointwise pullbacks.
* `MvPolynomial.negCoordSubst`, `MvPolynomial.IsOddBivariate`, `MvPolynomial.IsEvenBivariate`,
  `MvPolynomial.hamiltonianField_negCoordSubst_of_even`,
  `MvPolynomial.hamiltonianField_negCoordSubst_of_odd`,
  `MvPolynomial.scaledPullback_radial_negCoordSubst_of_odd`: central-inversion symmetry transfer.
* `MvPolynomial.homogU1`, `MvPolynomial.homogU2`, `MvPolynomial.poincareChartU1`,
  `MvPolynomial.poincareChartU2`, `MvPolynomial.eval_homogU1_of_totalDegree_le`,
  `MvPolynomial.eval_homogU2_of_totalDegree_le`, `MvPolynomial.eval_poincareChartU1_snd_at_inf`,
  `MvPolynomial.eval_poincareChartU2_snd_at_inf`, `MvPolynomial.eval_poincareChartU1_fst_at_inf`,
  `MvPolynomial.eval_poincareChartU2_fst_at_inf`,
  `MvPolynomial.euler_bivariate_homogeneousComponent`,
  `MvPolynomial.eval_poincareChartU1_hamiltonian_at_inf`,
  `MvPolynomial.eval_poincareChartU2_hamiltonian_at_inf`,
  `MvPolynomial.eval_poincareChartU1_radialPullback_at_inf`,
  `MvPolynomial.eval_poincareChartU2_radialPullback_at_inf`: Poincaré compactification charts $U_1$
  and $U_2$, Euler's bivariate identity, and infinite singular points.
* `MvPolynomial.charPoly`, `MvPolynomial.wBlowupSubst`, `MvPolynomial.zBlowupSubst`,
  `MvPolynomial.translateSubst`, `MvPolynomial.translateField`,
  `Polynomial.IsRoot.norm_lt_one_add_sum_norm_div_leadingCoeff`,
  `Polynomial.aeval_eq_zero_norm_lt_one_add_sum`: characteristic polynomial, directional blow-ups,
  translations, and Cauchy's $L^1$ root bound.
-/

public section

/-! ### 1. Planar Jacobian, Hamiltonian fields, canonical parallel fields, and pullbacks -/

namespace MvPolynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The planar Jacobian determinant $f_x g_y - f_y g_x$ of a pair of bivariate polynomials. -/
noncomputable def planarJacobian (f g : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

theorem planarJacobian_def (f g : MvPolynomial (Fin 2) R) :
    planarJacobian f g = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := (rfl)

@[simp] theorem eval_planarJacobian (v : Fin 2 → R) (f g : MvPolynomial (Fin 2) R) :
    eval v (planarJacobian f g) =
      eval v (pderiv 0 f) * eval v (pderiv 1 g) - eval v (pderiv 1 f) * eval v (pderiv 0 g) := by
  simp [planarJacobian_def]

/-- Evaluating `planarJacobian f g` at `v` equals the $2 \times 2$ determinant of
`TauCeti.jacobiMatrixAt ![f, g] v`. -/
theorem planarJacobian_eq_det_jacobiMatrixAt (v : Fin 2 → R) (f g : MvPolynomial (Fin 2) R) :
    eval v (planarJacobian f g) = (TauCeti.jacobiMatrixAt ![f, g] v).det := by
  rw [Matrix.det_fin_two]; simp [planarJacobian_def]

@[simp] theorem planarJacobian_X_zero_X_one :
    planarJacobian (X (0 : Fin 2) : MvPolynomial (Fin 2) R) (X 1) = 1 := by
  simp [planarJacobian_def, pderiv_X]

@[simp] theorem planarJacobian_self (f : MvPolynomial (Fin 2) R) : planarJacobian f f = 0 := by
  rw [planarJacobian_def]; ring

theorem planarJacobian_antisymm (f g : MvPolynomial (Fin 2) R) :
    planarJacobian g f = -planarJacobian f g := by
  rw [planarJacobian_def, planarJacobian_def]; ring

/-- The planar Hamiltonian vector field $\nabla H^{\perp} = (-H_y, H_x)$. -/
noncomputable def hamiltonianField (H : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R :=
  (-pderiv 1 H, pderiv 0 H)

theorem hamiltonianField_def (H : MvPolynomial (Fin 2) R) :
    hamiltonianField H = (-pderiv 1 H, pderiv 0 H) := (rfl)

@[simp] theorem hamiltonianField_fst (H : MvPolynomial (Fin 2) R) :
    (hamiltonianField H).1 = -pderiv 1 H := (rfl)

@[simp] theorem hamiltonianField_snd (H : MvPolynomial (Fin 2) R) :
    (hamiltonianField H).2 = pderiv 0 H := (rfl)

/-- The Hamiltonian vector field is everywhere orthogonal to the formal gradient of `H`. -/
theorem hamiltonianField_orthogonal (H : MvPolynomial (Fin 2) R) :
    pderiv 0 H * (hamiltonianField H).1 + pderiv 1 H * (hamiltonianField H).2 = 0 := by
  simp only [hamiltonianField_fst, hamiltonianField_snd]; ring

/-- The adjugate-scaled pullback `(g_y X₁ - f_y X₂, -g_x X₁ + f_x X₂)` of `(X₁, X₂)`
under `(f, g)`. -/
noncomputable def scaledPullback (f g X₁ X₂ : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R :=
  (pderiv 1 g * X₁ - pderiv 1 f * X₂, -pderiv 0 g * X₁ + pderiv 0 f * X₂)

theorem scaledPullback_def (f g X₁ X₂ : MvPolynomial (Fin 2) R) :
    scaledPullback f g X₁ X₂ =
      (pderiv 1 g * X₁ - pderiv 1 f * X₂, -pderiv 0 g * X₁ + pderiv 0 f * X₂) := (rfl)

@[simp] theorem scaledPullback_fst (f g X₁ X₂ : MvPolynomial (Fin 2) R) :
    (scaledPullback f g X₁ X₂).1 = pderiv 1 g * X₁ - pderiv 1 f * X₂ := (rfl)

@[simp] theorem scaledPullback_snd (f g X₁ X₂ : MvPolynomial (Fin 2) R) :
    (scaledPullback f g X₁ X₂).2 = -pderiv 0 g * X₁ + pderiv 0 f * X₂ := (rfl)

/-- Over any commutative ring `R`, twice the adjugate-scaled pullback of `(-g, f)` equals the
Hamiltonian vector field of `f ^ 2 + g ^ 2`. -/
theorem smul_scaledPullback_annular (f g : MvPolynomial (Fin 2) R) :
    (2 : R) • scaledPullback f g (-g) f = hamiltonianField (f ^ 2 + g ^ 2) := by
  apply Prod.ext
  · simp only [Prod.smul_fst, scaledPullback_fst, hamiltonianField_fst, map_add,
      Derivation.leibniz_pow, smul_eq_mul, smul_eq_C_mul]
    rw [show C (2 : R) = 2 from map_ofNat C 2]; ring
  · simp only [Prod.smul_snd, scaledPullback_snd, hamiltonianField_snd, map_add,
      Derivation.leibniz_pow, smul_eq_mul, smul_eq_C_mul]
    rw [show C (2 : R) = 2 from map_ofNat C 2]; ring

/-- The adjugate-scaled pullback of the strip field `(0, 1)` equals `hamiltonianField f`. -/
theorem scaledPullback_strip (f g : MvPolynomial (Fin 2) R) :
    scaledPullback f g 0 1 = hamiltonianField f := by apply Prod.ext <;> simp

/-- The adjugate-scaled pullback of the radial field `(f, g)` equals
`(f g_y - g f_y, -f g_x + g f_x)`. -/
theorem scaledPullback_radial (f g : MvPolynomial (Fin 2) R) :
    scaledPullback f g f g =
      (f * pderiv 1 g - g * pderiv 1 f, -f * pderiv 0 g + g * pderiv 0 f) := by
  apply Prod.ext <;> simp only [scaledPullback_fst, scaledPullback_snd] <;> ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field `K` with `2 ≠ 0`, `scaledPullback f g (-g) f` equals the Hamiltonian vector
field of `(f ^ 2 + g ^ 2) / 2`. -/
theorem scaledPullback_annular (h2 : (2 : K) ≠ 0) (f g : MvPolynomial (Fin 2) K) :
    scaledPullback f g (-g) f = hamiltonianField (C ((2 : K)⁻¹) * (f ^ 2 + g ^ 2)) := by
  have h := smul_scaledPullback_annular f g
  have hham : hamiltonianField (C ((2 : K)⁻¹) * (f ^ 2 + g ^ 2)) =
      (2 : K)⁻¹ • hamiltonianField (f ^ 2 + g ^ 2) := by
    apply Prod.ext
    · simp [hamiltonianField_fst, ← smul_eq_C_mul]
    · simp [hamiltonianField_snd, ← smul_eq_C_mul]
  rw [hham, ← h, inv_smul_smul₀ h2]

end Field

end MvPolynomial

namespace Dynamics

section CanonicalParallelFields

variable {R : Type*}

/-- The canonical annular parallel vector field $(-y, x)$ on `R × R`. -/
@[expose] def annularField [Neg R] (p : R × R) : R × R := (-p.2, p.1)

theorem annularField_def [Neg R] (p : R × R) : annularField p = (-p.2, p.1) := (rfl)

@[simp] theorem annularField_fst [Neg R] (p : R × R) : (annularField p).1 = -p.2 := (rfl)

@[simp] theorem annularField_snd [Neg R] (p : R × R) : (annularField p).2 = p.1 := (rfl)

/-- The canonical radial parallel vector field $(x, y)$ on `R × R`. -/
@[expose] def radialField (p : R × R) : R × R := (p.1, p.2)

theorem radialField_def (p : R × R) : radialField p = (p.1, p.2) := (rfl)

@[simp] theorem radialField_apply (p : R × R) : radialField p = p := (rfl)

/-- The canonical strip parallel vector field $(0, 1)$ on `R × R`. -/
@[expose] def stripField [Zero R] [One R] (_p : R × R) : R × R := (0, 1)

theorem stripField_def [Zero R] [One R] (p : R × R) : stripField p = (0, 1) := (rfl)

@[simp] theorem stripField_fst [Zero R] [One R] (p : R × R) : (stripField p).1 = 0 := (rfl)

@[simp] theorem stripField_snd [Zero R] [One R] (p : R × R) : (stripField p).2 = 1 := (rfl)

end CanonicalParallelFields

section PullbackField

variable {K : Type*} [Field K]

/-- Pointwise matrix-inverse pullback $(DF(v))^{-1} X(F(v))$ of `X : K × K → K × K` by a
polynomial map `F = (f, g)`, defined via Cramer's formula as `J⁻¹ • adj(DF) (X (F v))`. -/
noncomputable def pullbackField (f g : MvPolynomial (Fin 2) K) (X : K × K → K × K)
    (v : Fin 2 → K) : K × K :=
  let J := MvPolynomial.eval v (MvPolynomial.planarJacobian f g)
  let x := X (MvPolynomial.eval v f, MvPolynomial.eval v g)
  (J⁻¹ * (MvPolynomial.eval v (MvPolynomial.pderiv 1 g) * x.1 -
      MvPolynomial.eval v (MvPolynomial.pderiv 1 f) * x.2),
    J⁻¹ * (-MvPolynomial.eval v (MvPolynomial.pderiv 0 g) * x.1 +
      MvPolynomial.eval v (MvPolynomial.pderiv 0 f) * x.2))

theorem pullbackField_def (f g : MvPolynomial (Fin 2) K) (X : K × K → K × K) (v : Fin 2 → K) :
    pullbackField f g X v =
      (let J := MvPolynomial.eval v (MvPolynomial.planarJacobian f g)
       let x := X (MvPolynomial.eval v f, MvPolynomial.eval v g)
       (J⁻¹ * (MvPolynomial.eval v (MvPolynomial.pderiv 1 g) * x.1 -
          MvPolynomial.eval v (MvPolynomial.pderiv 1 f) * x.2),
        J⁻¹ * (-MvPolynomial.eval v (MvPolynomial.pderiv 0 g) * x.1 +
          MvPolynomial.eval v (MvPolynomial.pderiv 0 f) * x.2))) := (rfl)

@[simp] theorem pullbackField_fst (f g : MvPolynomial (Fin 2) K) (X : K × K → K × K)
    (v : Fin 2 → K) :
    (pullbackField f g X v).1 =
      (MvPolynomial.eval v (MvPolynomial.planarJacobian f g))⁻¹ *
        (MvPolynomial.eval v (MvPolynomial.pderiv 1 g) *
          (X (MvPolynomial.eval v f, MvPolynomial.eval v g)).1 -
          MvPolynomial.eval v (MvPolynomial.pderiv 1 f) *
          (X (MvPolynomial.eval v f, MvPolynomial.eval v g)).2) := (rfl)

@[simp] theorem pullbackField_snd (f g : MvPolynomial (Fin 2) K) (X : K × K → K × K)
    (v : Fin 2 → K) :
    (pullbackField f g X v).2 =
      (MvPolynomial.eval v (MvPolynomial.planarJacobian f g))⁻¹ *
        (-MvPolynomial.eval v (MvPolynomial.pderiv 0 g) *
          (X (MvPolynomial.eval v f, MvPolynomial.eval v g)).1 +
          MvPolynomial.eval v (MvPolynomial.pderiv 0 f) *
          (X (MvPolynomial.eval v f, MvPolynomial.eval v g)).2) := (rfl)

private lemma cramer_mul_inv_left {a b c d u w : K} (hdet : a * d - b * c ≠ 0) :
    let j := (a * d - b * c)⁻¹
    a * (j * (d * u - b * w)) + b * (j * (-c * u + a * w)) = u ∧
      c * (j * (d * u - b * w)) + d * (j * (-c * u + a * w)) = w := by
  refine ⟨?_, ?_⟩
  · rw [show a * ((a * d - b * c)⁻¹ * (d * u - b * w)) +
        b * ((a * d - b * c)⁻¹ * (-c * u + a * w)) =
        (a * d - b * c)⁻¹ * ((a * d - b * c) * u) by ring, inv_mul_cancel_left₀ hdet]
  · rw [show c * ((a * d - b * c)⁻¹ * (d * u - b * w)) +
        d * ((a * d - b * c)⁻¹ * (-c * u + a * w)) =
        (a * d - b * c)⁻¹ * ((a * d - b * c) * w) by ring, inv_mul_cancel_left₀ hdet]

/-- At a regular point where `planarJacobian f g` is nonzero, applying the Jacobian matrix
`DF(v)` to `pullbackField f g X v` recovers `X (F v)`. -/
theorem jacobiMatrix_mulVec_pullbackField {f g : MvPolynomial (Fin 2) K}
    {X : K × K → K × K} {v : Fin 2 → K}
    (hJ : MvPolynomial.eval v (MvPolynomial.planarJacobian f g) ≠ 0) :
    Matrix.mulVec (TauCeti.jacobiMatrixAt ![f, g] v)
      ![(pullbackField f g X v).1, (pullbackField f g X v).2] =
      ![(X (MvPolynomial.eval v f, MvPolynomial.eval v g)).1,
        (X (MvPolynomial.eval v f, MvPolynomial.eval v g)).2] := by
  have hJ' : MvPolynomial.eval v (MvPolynomial.pderiv 0 f) *
      MvPolynomial.eval v (MvPolynomial.pderiv 1 g) -
      MvPolynomial.eval v (MvPolynomial.pderiv 1 f) *
      MvPolynomial.eval v (MvPolynomial.pderiv 0 g) ≠ 0 := by
    simpa [MvPolynomial.eval_planarJacobian] using hJ
  have hc := cramer_mul_inv_left
    (u := (X (MvPolynomial.eval v f, MvPolynomial.eval v g)).1)
    (w := (X (MvPolynomial.eval v f, MvPolynomial.eval v g)).2) hJ'
  ext i; fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply,
      MvPolynomial.eval_planarJacobian] using hc.1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply,
      MvPolynomial.eval_planarJacobian] using hc.2

/-- At a regular point where `planarJacobian f g` is nonzero, the pullback vector field vanishes
if and only if `X` vanishes at `F(v)`. -/
theorem pullbackField_eq_zero_iff {f g : MvPolynomial (Fin 2) K} {X : K × K → K × K}
    {v : Fin 2 → K} (hJ : MvPolynomial.eval v (MvPolynomial.planarJacobian f g) ≠ 0) :
    pullbackField f g X v = (0, 0) ↔
      X (MvPolynomial.eval v f, MvPolynomial.eval v g) = (0, 0) := by
  constructor
  · intro h0
    have hmv := jacobiMatrix_mulVec_pullbackField (X := X) hJ
    rw [h0] at hmv
    have h1 := congrFun hmv 0; have h2 := congrFun hmv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero] at h1 h2
    exact Prod.ext h1.symm h2.symm
  · intro hX; apply Prod.ext <;> simp [hX]

/-- At a regular point `v`, multiplying `pullbackField f g X v` by the Jacobian determinant
recovers the evaluated `scaledPullback` for polynomial vector fields `(X₁, X₂)`. -/
theorem eval_planarJacobian_smul_pullbackField {f g X₁ X₂ : MvPolynomial (Fin 2) K}
    {X : K × K → K × K} {v : Fin 2 → K}
    (hJ : MvPolynomial.eval v (MvPolynomial.planarJacobian f g) ≠ 0)
    (hX : X (MvPolynomial.eval v f, MvPolynomial.eval v g) =
      (MvPolynomial.eval v X₁, MvPolynomial.eval v X₂)) :
    MvPolynomial.eval v (MvPolynomial.planarJacobian f g) • pullbackField f g X v =
      (MvPolynomial.eval v (MvPolynomial.scaledPullback f g X₁ X₂).1,
        MvPolynomial.eval v (MvPolynomial.scaledPullback f g X₁ X₂).2) := by
  apply Prod.ext
  · simp only [Prod.smul_fst, pullbackField_fst, hX, smul_eq_mul, mul_inv_cancel_left₀ hJ,
      MvPolynomial.scaledPullback_fst, map_sub, map_mul]
  · simp only [Prod.smul_snd, pullbackField_snd, hX, smul_eq_mul, mul_inv_cancel_left₀ hJ,
      MvPolynomial.scaledPullback_snd, map_add, map_neg, map_mul]

end PullbackField

end Dynamics

/-! ### 2. Central-inversion symmetry transfer for bivariate polynomials -/

namespace MvPolynomial

section Symmetry

variable {R : Type*} [CommRing R]

/-- The central inversion algebra endomorphism $(x, y) \mapsto (-x, -y)$ on
`MvPolynomial (Fin 2) R`. -/
noncomputable def negCoordSubst : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval (fun i : Fin 2 ↦ -X i)

theorem negCoordSubst_def :
    (negCoordSubst : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) =
      aeval (fun i : Fin 2 ↦ -X i) := (rfl)

@[simp] theorem negCoordSubst_X (i : Fin 2) : negCoordSubst (R := R) (X i) = -X i := by
  simp [negCoordSubst_def]

@[simp] theorem eval_negCoordSubst (v : Fin 2 → R) (p : MvPolynomial (Fin 2) R) :
    eval v (negCoordSubst p) = eval (-v) p := by
  have h : (aeval v).comp (negCoordSubst (R := R)) = aeval (-v) := by
    ext i; simp [negCoordSubst_def]
  simpa [aeval_eq_eval] using AlgHom.congr_fun h p

/-- Partial differentiation anticommutes with central inversion $(x, y) \mapsto (-x, -y)$. -/
theorem negCoordSubst_pderiv (i : Fin 2) (p : MvPolynomial (Fin 2) R) :
    negCoordSubst (pderiv i p) = -pderiv i (negCoordSubst p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp,
      negCoordSubst_X, map_mul, negCoordSubst_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_neg, pderiv_X]
    by_cases hij : j = i
    · subst hij; simp only [Pi.single_eq_same, map_one]; ring
    · simp only [Pi.single_eq_of_ne hij, map_zero]; ring

/-- A bivariate polynomial `p` is odd under central inversion if $p(-x, -y) = -p(x, y)$. -/
def IsOddBivariate (p : MvPolynomial (Fin 2) R) : Prop := negCoordSubst p = -p

theorem isOddBivariate_iff (p : MvPolynomial (Fin 2) R) :
    IsOddBivariate p ↔ negCoordSubst p = -p := Iff.rfl

/-- A bivariate polynomial `p` is even under central inversion if $p(-x, -y) = p(x, y)$. -/
def IsEvenBivariate (p : MvPolynomial (Fin 2) R) : Prop := negCoordSubst p = p

theorem isEvenBivariate_iff (p : MvPolynomial (Fin 2) R) :
    IsEvenBivariate p ↔ negCoordSubst p = p := Iff.rfl

/-- If `f` is odd under central inversion, then its partial derivatives are even. -/
theorem isEvenBivariate_pderiv_of_isOddBivariate {f : MvPolynomial (Fin 2) R}
    (hf : IsOddBivariate f) (i : Fin 2) : IsEvenBivariate (pderiv i f) := by
  rw [isEvenBivariate_iff, negCoordSubst_pderiv, (isOddBivariate_iff f).mp hf, map_neg, neg_neg]

/-- If `H` is even under central inversion, then its partial derivatives are odd. -/
theorem isOddBivariate_pderiv_of_isEvenBivariate {H : MvPolynomial (Fin 2) R}
    (hH : IsEvenBivariate H) (i : Fin 2) : IsOddBivariate (pderiv i H) := by
  rw [isOddBivariate_iff, negCoordSubst_pderiv, (isEvenBivariate_iff H).mp hH]

/-- If `f` and `g` are odd, then `f ^ 2 + g ^ 2` is even. -/
theorem isEvenBivariate_sq_add_sq_of_isOddBivariate {f g : MvPolynomial (Fin 2) R}
    (hf : IsOddBivariate f) (hg : IsOddBivariate g) : IsEvenBivariate (f ^ 2 + g ^ 2) := by
  rw [isEvenBivariate_iff, map_add, map_pow, map_pow, (isOddBivariate_iff f).mp hf,
    (isOddBivariate_iff g).mp hg]; ring

/-- If `H` is even under central inversion, then
$\nabla H^{\perp}(-x, -y) = -\nabla H^{\perp}(x, y)$. -/
theorem hamiltonianField_negCoordSubst_of_even {H : MvPolynomial (Fin 2) R}
    (hH : IsEvenBivariate H) :
    (negCoordSubst (hamiltonianField H).1, negCoordSubst (hamiltonianField H).2) =
      (-(hamiltonianField H).1, -(hamiltonianField H).2) := by
  apply Prod.ext
  · simp [hamiltonianField_fst, negCoordSubst_pderiv, (isEvenBivariate_iff H).mp hH]
  · simp [hamiltonianField_snd, negCoordSubst_pderiv, (isEvenBivariate_iff H).mp hH]

/-- If `f` is odd under central inversion, then
$\nabla f^{\perp}(-x, -y) = \nabla f^{\perp}(x, y)$. -/
theorem hamiltonianField_negCoordSubst_of_odd {f : MvPolynomial (Fin 2) R}
    (hf : IsOddBivariate f) :
    (negCoordSubst (hamiltonianField f).1, negCoordSubst (hamiltonianField f).2) =
      hamiltonianField f := by
  apply Prod.ext
  · simp [hamiltonianField_fst, negCoordSubst_pderiv, (isOddBivariate_iff f).mp hf]
  · simp [hamiltonianField_snd, negCoordSubst_pderiv, (isOddBivariate_iff f).mp hf]

/-- If `f` and `g` are odd under central inversion, then `scaledPullback f g f g` is odd. -/
theorem scaledPullback_radial_negCoordSubst_of_odd {f g : MvPolynomial (Fin 2) R}
    (hf : IsOddBivariate f) (hg : IsOddBivariate g) :
    (negCoordSubst (scaledPullback f g f g).1, negCoordSubst (scaledPullback f g f g).2) =
      (-(scaledPullback f g f g).1, -(scaledPullback f g f g).2) := by
  apply Prod.ext
  · simp only [scaledPullback_fst, map_sub, map_mul, negCoordSubst_pderiv]
    rw [(isOddBivariate_iff f).mp hf, (isOddBivariate_iff g).mp hg]
    simp only [map_neg, neg_neg]; ring
  · simp only [scaledPullback_snd, map_add, map_neg, map_mul, negCoordSubst_pderiv]
    rw [(isOddBivariate_iff f).mp hf, (isOddBivariate_iff g).mp hg]
    simp only [map_neg, neg_neg]; ring
end Symmetry

/-! ### 3. Poincaré compactification charts `U₁` and `U₂` and infinite equilibria -/

section PoincareCharts

variable {R : Type*}

/-- Exponent map for the degree-`d` chart $U_1$ homogenization:
$x^a y^b \mapsto w^b z^{d - a - b}$. -/
noncomputable def homogU1Exp (d : ℕ) (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![m 1, d - (m 0 + m 1)]

/-- Exponent map for the degree-`d` chart $U_2$ homogenization:
$x^a y^b \mapsto w^a z^{d - a - b}$. -/
noncomputable def homogU2Exp (d : ℕ) (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![m 0, d - (m 0 + m 1)]

@[simp] lemma homogU1Exp_zero (d : ℕ) (m : Fin 2 →₀ ℕ) : homogU1Exp d m 0 = m 1 := (rfl)

@[simp] lemma homogU1Exp_one (d : ℕ) (m : Fin 2 →₀ ℕ) :
    homogU1Exp d m 1 = d - (m 0 + m 1) := (rfl)

@[simp] lemma homogU2Exp_zero (d : ℕ) (m : Fin 2 →₀ ℕ) : homogU2Exp d m 0 = m 0 := (rfl)

@[simp] lemma homogU2Exp_one (d : ℕ) (m : Fin 2 →₀ ℕ) :
    homogU2Exp d m 1 = d - (m 0 + m 1) := (rfl)

private lemma fin2_degree_eq (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma fin2_finsupp_sum_eq (m : Fin 2 →₀ ℕ) : (m.sum fun _ e ↦ e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

section CommSemiring

variable [CommSemiring R]

private lemma eval_monomial_fin2 (v : Fin 2 → R) (m : Fin 2 →₀ ℕ) (c : R) :
    eval v (monomial m c) = c * (v 0 ^ m 0 * v 1 ^ m 1) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]

/-- The degree-`d` Poincaré chart $U_1$ homogenization of `P`: each monomial $c\, x^a y^b$ with
$a + b \le d$ is sent to $c\, w^b z^{d - a - b}$. -/
noncomputable def homogU1 (d : ℕ) (P : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  ∑ m ∈ P.support, if m 0 + m 1 ≤ d then monomial (homogU1Exp d m) (P.coeff m) else 0

/-- The degree-`d` Poincaré chart $U_2$ homogenization of `P`: each monomial $c\, x^a y^b$ with
$a + b \le d$ is sent to $c\, w^a z^{d - a - b}$. -/
noncomputable def homogU2 (d : ℕ) (P : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  ∑ m ∈ P.support, if m 0 + m 1 ≤ d then monomial (homogU2Exp d m) (P.coeff m) else 0

theorem homogU1_def (d : ℕ) (P : MvPolynomial (Fin 2) R) :
    homogU1 d P = ∑ m ∈ P.support,
      if m 0 + m 1 ≤ d then monomial (homogU1Exp d m) (P.coeff m) else 0 := (rfl)

theorem homogU2_def (d : ℕ) (P : MvPolynomial (Fin 2) R) :
    homogU2 d P = ∑ m ∈ P.support,
      if m 0 + m 1 ≤ d then monomial (homogU2Exp d m) (P.coeff m) else 0 := (rfl)

@[simp] theorem homogU1_zero (d : ℕ) : homogU1 d (0 : MvPolynomial (Fin 2) R) = 0 := by
  simp [homogU1_def]

@[simp] theorem homogU2_zero (d : ℕ) : homogU2 d (0 : MvPolynomial (Fin 2) R) = 0 := by
  simp [homogU2_def]

@[simp] theorem homogU1_monomial (d : ℕ) (m : Fin 2 →₀ ℕ) (c : R) :
    homogU1 d (monomial m c) = if m 0 + m 1 ≤ d then monomial (homogU1Exp d m) c else 0 := by
  classical
  rw [homogU1_def]; by_cases hc : c = 0
  · subst hc; simp
  · simp [support_monomial, hc]

@[simp] theorem homogU2_monomial (d : ℕ) (m : Fin 2 →₀ ℕ) (c : R) :
    homogU2 d (monomial m c) = if m 0 + m 1 ≤ d then monomial (homogU2Exp d m) c else 0 := by
  classical
  rw [homogU2_def]; by_cases hc : c = 0
  · subst hc; simp
  · simp [support_monomial, hc]

private lemma homog_sum_eq_of_support_subset {d : ℕ} {e : (Fin 2 →₀ ℕ) → Fin 2 →₀ ℕ}
    {P : MvPolynomial (Fin 2) R} {s : Finset (Fin 2 →₀ ℕ)} (hs : P.support ⊆ s) :
    (∑ m ∈ P.support, if m 0 + m 1 ≤ d then monomial (e m) (P.coeff m) else 0) =
      ∑ m ∈ s, if m 0 + m 1 ≤ d then monomial (e m) (P.coeff m) else 0 :=
  Finset.sum_subset hs fun m _ hm ↦ by simp [notMem_support_iff.mp hm]

theorem homogU1_add (d : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    homogU1 d (P + Q) = homogU1 d P + homogU1 d Q := by
  classical
  rw [homogU1_def, homogU1_def, homogU1_def,
    homog_sum_eq_of_support_subset (s := P.support ∪ Q.support) support_add,
    homog_sum_eq_of_support_subset Finset.subset_union_left,
    homog_sum_eq_of_support_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp [map_add]

theorem homogU2_add (d : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    homogU2 d (P + Q) = homogU2 d P + homogU2 d Q := by
  classical
  rw [homogU2_def, homogU2_def, homogU2_def,
    homog_sum_eq_of_support_subset (s := P.support ∪ Q.support) support_add,
    homog_sum_eq_of_support_subset Finset.subset_union_left,
    homog_sum_eq_of_support_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp [map_add]

private lemma eval_homog_at_zero_aux {d : ℕ} {e : (Fin 2 →₀ ℕ) → Fin 2 →₀ ℕ}
    {P : MvPolynomial (Fin 2) R} {v₁ v₂ : Fin 2 → R}
    (hv : ∀ m, m 0 + m 1 ≤ d → eval v₁ (monomial (e m) (P.coeff m)) =
      if m 0 + m 1 = d then eval v₂ (monomial m (P.coeff m)) else 0) :
    eval v₁ (∑ m ∈ P.support, if m 0 + m 1 ≤ d then monomial (e m) (P.coeff m) else 0) =
      eval v₂ (homogeneousComponent d P) := by
  classical
  rw [homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fin2_degree_eq]
  split_ifs with hle heq heq
  · simpa [heq] using hv m hle
  · simpa [heq] using hv m hle
  · omega
  · simp

/-- Evaluating `homogU1 d P` at `z = 0` extracts `homogeneousComponent d P` at `(1, w)`. -/
@[simp] theorem eval_homogU1_at_zero (d : ℕ) (P : MvPolynomial (Fin 2) R) (w : R) :
    eval ![w, 0] (homogU1 d P) = eval ![1, w] (homogeneousComponent d P) := by
  refine eval_homog_at_zero_aux fun m hle ↦ ?_
  rw [eval_monomial_fin2, eval_monomial_fin2]
  split_ifs with heq
  · simp [heq]
  · simp [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle heq))]

/-- Evaluating `homogU2 d P` at `z = 0` extracts `homogeneousComponent d P` at `(w, 1)`. -/
@[simp] theorem eval_homogU2_at_zero (d : ℕ) (P : MvPolynomial (Fin 2) R) (w : R) :
    eval ![w, 0] (homogU2 d P) = eval ![w, 1] (homogeneousComponent d P) := by
  refine eval_homog_at_zero_aux fun m hle ↦ ?_
  rw [eval_monomial_fin2, eval_monomial_fin2]
  split_ifs with heq
  · simp [heq]
  · simp [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle heq))]

/-- **Euler's homogeneous identity** for bivariate homogeneous components:
`x ∂_x P_d + y ∂_y P_d = d • P_d`. -/
theorem euler_bivariate_homogeneousComponent (d : ℕ) (P : MvPolynomial (Fin 2) R) :
    X 0 * pderiv 0 (homogeneousComponent d P) + X 1 * pderiv 1 (homogeneousComponent d P) =
      (d : R) • homogeneousComponent d P := by
  simpa [Fin.sum_univ_two, nsmul_eq_mul, smul_eq_C_mul] using
    (homogeneousComponent_isHomogeneous d P).sum_X_mul_pderiv

/-- Top homogeneous component of a product when total degrees are bounded by `n` and `m`. -/
theorem homogeneousComponent_mul_of_totalDegree_le {n m : ℕ} {f g : MvPolynomial (Fin 2) R}
    (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ m) :
    homogeneousComponent (n + m) (f * g) =
      homogeneousComponent n f * homogeneousComponent m g := by
  classical
  have hdecomp : ∀ (k : ℕ) (p : MvPolynomial (Fin 2) R), p.totalDegree ≤ k →
      p = ∑ i ∈ Finset.range (k + 1), homogeneousComponent i p := fun k p hp ↦ by
    have hsub : ∑ i ∈ Finset.range (p.totalDegree + 1), homogeneousComponent i p =
        ∑ i ∈ Finset.range (k + 1), homogeneousComponent i p :=
      Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun i _ hi ↦
        homogeneousComponent_eq_zero i p (by simp only [Finset.mem_range, not_lt] at hi; omega)
    rw [← hsub, sum_homogeneousComponent]
  conv_lhs => rw [hdecomp n f hf, hdecomp m g hg]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [map_sum]
  trans ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
      if i = n ∧ j = m then homogeneousComponent n f * homogeneousComponent m g else 0
  · refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [homogeneousComponent_of_mem
      ((homogeneousComponent_isHomogeneous i f).mul (homogeneousComponent_isHomogeneous j g))]
    by_cases hij : i = n ∧ j = m
    · rcases hij with ⟨rfl, rfl⟩; simp
    · simp [hij, show n + m ≠ i + j by omega]
  · rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [hjm]
      · exact fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
    · exact fun i _ hin ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hin]
    · exact fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

end CommSemiring

section CommRing

variable [CommRing R]

/-- The degree-`d` Poincaré compactification of `(P, Q)` in chart $U_1$, in coordinates
$(w, z) = (y/x, 1/x)$: $(\tilde Q - w \tilde P, -z \tilde P)$. -/
noncomputable def poincareChartU1 (d : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R :=
  (homogU1 d Q - X 0 * homogU1 d P, -(X 1 * homogU1 d P))

/-- The degree-`d` Poincaré compactification of `(P, Q)` in chart $U_2$, in coordinates
$(w, z) = (x/y, 1/y)$: $(\tilde P - w \tilde Q, -z \tilde Q)$. -/
noncomputable def poincareChartU2 (d : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R :=
  (homogU2 d P - X 0 * homogU2 d Q, -(X 1 * homogU2 d Q))

theorem poincareChartU1_def (d : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    poincareChartU1 d P Q = (homogU1 d Q - X 0 * homogU1 d P, -(X 1 * homogU1 d P)) := (rfl)

theorem poincareChartU2_def (d : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    poincareChartU2 d P Q = (homogU2 d P - X 0 * homogU2 d Q, -(X 1 * homogU2 d Q)) := (rfl)

@[simp] theorem poincareChartU1_fst (d : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    (poincareChartU1 d P Q).1 = homogU1 d Q - X 0 * homogU1 d P := (rfl)

@[simp] theorem poincareChartU1_snd (d : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    (poincareChartU1 d P Q).2 = -(X 1 * homogU1 d P) := (rfl)

@[simp] theorem poincareChartU2_fst (d : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    (poincareChartU2 d P Q).1 = homogU2 d P - X 0 * homogU2 d Q := (rfl)

@[simp] theorem poincareChartU2_snd (d : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    (poincareChartU2 d P Q).2 = -(X 1 * homogU2 d Q) := (rfl)

/-- The line at infinity `z = 0` is invariant in chart $U_1$. -/
theorem eval_poincareChartU1_snd_at_inf (d : ℕ) (P Q : MvPolynomial (Fin 2) R) (w : R) :
    eval ![w, 0] (poincareChartU1 d P Q).2 = 0 := by simp

/-- The line at infinity `z = 0` is invariant in chart $U_2$. -/
theorem eval_poincareChartU2_snd_at_inf (d : ℕ) (P Q : MvPolynomial (Fin 2) R) (w : R) :
    eval ![w, 0] (poincareChartU2 d P Q).2 = 0 := by simp

/-- Tangent component along `z = 0` in chart $U_1$: `Q_d(1, w) - w P_d(1, w)`. -/
theorem eval_poincareChartU1_fst_at_inf (d : ℕ) (P Q : MvPolynomial (Fin 2) R) (w : R) :
    eval ![w, 0] (poincareChartU1 d P Q).1 =
      eval ![1, w] (homogeneousComponent d Q) - w * eval ![1, w] (homogeneousComponent d P) := by
  simp

/-- Tangent component along `z = 0` in chart $U_2$: `P_d(w, 1) - w Q_d(w, 1)`. -/
theorem eval_poincareChartU2_fst_at_inf (d : ℕ) (P Q : MvPolynomial (Fin 2) R) (w : R) :
    eval ![w, 0] (poincareChartU2 d P Q).1 =
      eval ![w, 1] (homogeneousComponent d P) - w * eval ![w, 1] (homogeneousComponent d Q) := by
  simp

private lemma eval_smul_eq_mul (v : Fin 2 → R) (c : R) (P : MvPolynomial (Fin 2) R) :
    eval v (c • P) = c * eval v P := by rw [smul_eq_C_mul, map_mul, eval_C]

/-- **Infinite singular points of a Hamiltonian vector field in chart $U_1$**: along `z = 0`,
the first component of `poincareChartU1 m (-H_y) H_x` equals `(m + 1) * H_{m+1}(1, w)`. -/
theorem eval_poincareChartU1_hamiltonian_at_inf (m : ℕ) (H : MvPolynomial (Fin 2) R) (w : R) :
    eval ![w, 0] (poincareChartU1 m (-pderiv 1 H) (pderiv 0 H)).1 =
      ((m + 1 : ℕ) : R) * eval ![1, w] (homogeneousComponent (m + 1) H) := by
  rw [eval_poincareChartU1_fst_at_inf, map_neg, homogeneousComponent_pderiv,
    homogeneousComponent_pderiv]
  have heuler := congrArg (eval ![1, w]) (euler_bivariate_homogeneousComponent (m + 1) H)
  rw [eval_smul_eq_mul] at heuler
  simp only [map_add, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    map_neg, mul_neg, sub_neg_eq_add] at heuler ⊢
  exact heuler

/-- **Infinite singular points of a Hamiltonian vector field in chart $U_2$**: along `z = 0`,
the first component of `poincareChartU2 m (-H_y) H_x` equals `-((m + 1) * H_{m+1}(w, 1))`. -/
theorem eval_poincareChartU2_hamiltonian_at_inf (m : ℕ) (H : MvPolynomial (Fin 2) R) (w : R) :
    eval ![w, 0] (poincareChartU2 m (-pderiv 1 H) (pderiv 0 H)).1 =
      -(((m + 1 : ℕ) : R) * eval ![w, 1] (homogeneousComponent (m + 1) H)) := by
  rw [eval_poincareChartU2_fst_at_inf, map_neg, homogeneousComponent_pderiv,
    homogeneousComponent_pderiv]
  have heuler := congrArg (eval ![w, 1]) (euler_bivariate_homogeneousComponent (m + 1) H)
  rw [eval_smul_eq_mul] at heuler
  simp only [map_add, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    map_neg] at heuler ⊢
  linear_combination -heuler

private lemma radialPullback_top_components {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {f g : MvPolynomial (Fin 2) R} (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ m) :
    homogeneousComponent (n + m - 1) (f * pderiv 1 g - g * pderiv 1 f) =
      homogeneousComponent n f * pderiv 1 (homogeneousComponent m g) -
        homogeneousComponent m g * pderiv 1 (homogeneousComponent n f) ∧
    homogeneousComponent (n + m - 1) (-f * pderiv 0 g + g * pderiv 0 f) =
      -(homogeneousComponent n f * pderiv 0 (homogeneousComponent m g)) +
        homogeneousComponent m g * pderiv 0 (homogeneousComponent n f) := by
  have hd1 : n + m - 1 = n + (m - 1) := by omega
  have hd2 : n + m - 1 = m + (n - 1) := by omega
  have hfn : ∀ i, (pderiv i f).totalDegree ≤ n - 1 := fun i ↦
    (totalDegree_pderiv_le i f).trans (Nat.sub_le_sub_right hf 1)
  have hgm : ∀ i, (pderiv i g).totalDegree ≤ m - 1 := fun i ↦
    (totalDegree_pderiv_le i g).trans (Nat.sub_le_sub_right hg 1)
  refine ⟨?_, ?_⟩
  · rw [map_sub, hd1, homogeneousComponent_mul_of_totalDegree_le hf (hgm 1),
      ← hd1, hd2, homogeneousComponent_mul_of_totalDegree_le hg (hfn 1),
      homogeneousComponent_pderiv, homogeneousComponent_pderiv,
      Nat.sub_add_cancel hm, Nat.sub_add_cancel hn]
  · rw [map_add, neg_mul, map_neg, hd1, homogeneousComponent_mul_of_totalDegree_le hf (hgm 0),
      ← hd1, hd2, homogeneousComponent_mul_of_totalDegree_le hg (hfn 0),
      homogeneousComponent_pderiv, homogeneousComponent_pderiv,
      Nat.sub_add_cancel hm, Nat.sub_add_cancel hn]

/-- **Infinite singular points of a radial pullback vector field in chart $U_1$**: for `f` of
degree at most `n` and `g` of degree at most `m` (`1 ≤ n, m`), along `z = 0` in degree
`d = n + m - 1`, the first component equals `(n - m) * f_n(1, w) * g_m(1, w)`. -/
theorem eval_poincareChartU1_radialPullback_at_inf {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {f g : MvPolynomial (Fin 2) R} (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ m) (w : R) :
    eval ![w, 0] (poincareChartU1 (n + m - 1)
      (f * pderiv 1 g - g * pderiv 1 f) (-f * pderiv 0 g + g * pderiv 0 f)).1 =
      ((n : R) - (m : R)) * eval ![1, w] (homogeneousComponent n f) *
        eval ![1, w] (homogeneousComponent m g) := by
  obtain ⟨hcompP, hcompQ⟩ := radialPullback_top_components hn hm hf hg
  rw [eval_poincareChartU1_fst_at_inf, hcompP, hcompQ]
  have heuler_f := congrArg (eval ![1, w]) (euler_bivariate_homogeneousComponent n f)
  have heuler_g := congrArg (eval ![1, w]) (euler_bivariate_homogeneousComponent m g)
  rw [eval_smul_eq_mul] at heuler_f heuler_g
  simp only [map_add, map_sub, map_neg, map_mul, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul] at heuler_f heuler_g ⊢
  linear_combination eval ![1, w] (homogeneousComponent m g) * heuler_f -
    eval ![1, w] (homogeneousComponent n f) * heuler_g

/-- **Infinite singular points of a radial pullback vector field in chart $U_2$**: for `f` of
degree at most `n` and `g` of degree at most `m` (`1 ≤ n, m`), along `z = 0` in degree
`d = n + m - 1`, the first component equals `(m - n) * f_n(w, 1) * g_m(w, 1)`. -/
theorem eval_poincareChartU2_radialPullback_at_inf {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {f g : MvPolynomial (Fin 2) R} (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ m) (w : R) :
    eval ![w, 0] (poincareChartU2 (n + m - 1)
      (f * pderiv 1 g - g * pderiv 1 f) (-f * pderiv 0 g + g * pderiv 0 f)).1 =
      ((m : R) - (n : R)) * eval ![w, 1] (homogeneousComponent n f) *
        eval ![w, 1] (homogeneousComponent m g) := by
  obtain ⟨hcompP, hcompQ⟩ := radialPullback_top_components hn hm hf hg
  rw [eval_poincareChartU2_fst_at_inf, hcompP, hcompQ]
  have heuler_f := congrArg (eval ![w, 1]) (euler_bivariate_homogeneousComponent n f)
  have heuler_g := congrArg (eval ![w, 1]) (euler_bivariate_homogeneousComponent m g)
  rw [eval_smul_eq_mul] at heuler_f heuler_g
  simp only [map_add, map_sub, map_neg, map_mul, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul] at heuler_f heuler_g ⊢
  linear_combination eval ![w, 1] (homogeneousComponent n f) * heuler_g -
    eval ![w, 1] (homogeneousComponent m g) * heuler_f

end CommRing

section Field
variable {K : Type*} [Field K]

private lemma eval_homog_field_aux {d : ℕ} {e : (Fin 2 →₀ ℕ) → Fin 2 →₀ ℕ}
    {P : MvPolynomial (Fin 2) K} (hP : P.totalDegree ≤ d) (v₁ v₂ : Fin 2 → K) (z : K)
    (hmon : ∀ m, m 0 + m 1 ≤ d →
      v₁ 0 ^ e m 0 * v₁ 1 ^ e m 1 = z ^ d * (v₂ 0 ^ m 0 * v₂ 1 ^ m 1)) :
    eval v₁ (∑ m ∈ P.support, if m 0 + m 1 ≤ d then monomial (e m) (P.coeff m) else 0) =
      z ^ d * eval v₂ P := by
  classical
  rw [map_sum]; conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m 0 + m 1 ≤ d := (fin2_finsupp_sum_eq m ▸ le_totalDegree hm).trans hP
  simp only [hle, ↓reduceIte]; rw [eval_monomial_fin2, eval_monomial_fin2, hmon m hle]; ring

/-- Coordinate-change identity for `homogU1` away from `z = 0`:
when `P.totalDegree ≤ d`, `eval ![w, z] (homogU1 d P) = z ^ d * eval ![z⁻¹, w * z⁻¹] P`. -/
theorem eval_homogU1_of_totalDegree_le {d : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : P.totalDegree ≤ d) (w : K) {z : K} (hz : z ≠ 0) :
    eval ![w, z] (homogU1 d P) = z ^ d * eval ![z⁻¹, w * z⁻¹] P := by
  refine eval_homog_field_aux hP ![w, z] ![z⁻¹, w * z⁻¹] z fun m hle ↦ ?_
  simp only [homogU1Exp_zero, homogU1Exp_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_pow, inv_pow]
  rw [show z ^ d = z ^ (m 0 + m 1) * z ^ (d - (m 0 + m 1)) by
    rw [← pow_add, Nat.add_sub_of_le hle], pow_add]; field_simp [hz]

/-- Coordinate-change identity for `homogU2` away from `z = 0`:
when `P.totalDegree ≤ d`, `eval ![w, z] (homogU2 d P) = z ^ d * eval ![w * z⁻¹, z⁻¹] P`. -/
theorem eval_homogU2_of_totalDegree_le {d : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : P.totalDegree ≤ d) (w : K) {z : K} (hz : z ≠ 0) :
    eval ![w, z] (homogU2 d P) = z ^ d * eval ![w * z⁻¹, z⁻¹] P := by
  refine eval_homog_field_aux hP ![w, z] ![w * z⁻¹, z⁻¹] z fun m hle ↦ ?_
  simp only [homogU2Exp_zero, homogU2Exp_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_pow, inv_pow]
  rw [show z ^ d = z ^ (m 0 + m 1) * z ^ (d - (m 0 + m 1)) by
    rw [← pow_add, Nat.add_sub_of_le hle], pow_add]; field_simp [hz]
end Field
end PoincareCharts

/-! ### 4. Characteristic polynomial, directional blow-ups, and translations -/

section BlowupAndTranslation
variable {R : Type*}
section CommRing
variable [CommRing R]

/-- The characteristic polynomial $\mathcal{F}(x, y) = x Q_m(x, y) - y P_m(x, y)$ of `(P, Q)`
at homogeneous degree `m`. -/
noncomputable def charPoly (m : ℕ) (P Q : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  X 0 * homogeneousComponent m Q - X 1 * homogeneousComponent m P

theorem charPoly_def (m : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    charPoly m P Q = X 0 * homogeneousComponent m Q - X 1 * homogeneousComponent m P := (rfl)

@[simp] theorem eval_charPoly (m : ℕ) (P Q : MvPolynomial (Fin 2) R) (v : Fin 2 → R) :
    eval v (charPoly m P Q) =
      v 0 * eval v (homogeneousComponent m Q) - v 1 * eval v (homogeneousComponent m P) := by
  simp [charPoly_def]

/-- The characteristic polynomial at degree `m` is homogeneous of degree `m + 1`. -/
theorem isHomogeneous_charPoly (m : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    (charPoly m P Q).IsHomogeneous (m + 1) := by
  rw [charPoly_def, sub_eq_add_neg]
  have h1 : (X (0 : Fin 2) * homogeneousComponent m Q).IsHomogeneous (1 + m) :=
    (isHomogeneous_X R 0).mul (homogeneousComponent_isHomogeneous m Q)
  have h2 : (X (1 : Fin 2) * homogeneousComponent m P).IsHomogeneous (1 + m) :=
    (isHomogeneous_X R 1).mul (homogeneousComponent_isHomogeneous m P)
  rw [Nat.add_comm] at h1 h2; exact h1.add h2.neg

/-- A planar vector field `(P, Q)` is dicritical at degree `m` (`charPoly m P Q = 0`) whenever
its degree-`m` homogeneous part is radial: `(P_m, Q_m) = (x W, y W)`. -/
theorem charPoly_eq_zero_of_radial_part {m : ℕ} {P Q W : MvPolynomial (Fin 2) R}
    (hP : homogeneousComponent m P = X 0 * W) (hQ : homogeneousComponent m Q = X 1 * W) :
    charPoly m P Q = 0 := by rw [charPoly_def, hP, hQ]; ring

end CommRing

section CommSemiring

variable [CommSemiring R]

/-- The $w$-directional blow-up substitution $(w, z) \mapsto (w, w z)$. -/
noncomputable def wBlowupSubst : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![X 0, X 0 * X 1]

/-- The $z$-directional blow-up substitution $(w, z) \mapsto (w z, z)$. -/
noncomputable def zBlowupSubst : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![X 0 * X 1, X 1]

/-- The affine translation substitution $(x, y) \mapsto (x + a, y + b)$. -/
noncomputable def translateSubst (a b : R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![X 0 + C a, X 1 + C b]

/-- Affine translation of a planar polynomial vector field `(P, Q)` moving `(a, b)` to `(0, 0)`. -/
noncomputable def translateField (a b : R) (P Q : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R :=
  (translateSubst a b P, translateSubst a b Q)

theorem wBlowupSubst_def :
    (wBlowupSubst : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) =
      aeval ![X 0, X 0 * X 1] := (rfl)

theorem zBlowupSubst_def :
    (zBlowupSubst : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) =
      aeval ![X 0 * X 1, X 1] := (rfl)

theorem translateSubst_def (a b : R) :
    translateSubst a b = aeval ![X 0 + C a, X 1 + C b] := (rfl)

theorem translateField_def (a b : R) (P Q : MvPolynomial (Fin 2) R) :
    translateField a b P Q = (translateSubst a b P, translateSubst a b Q) := (rfl)

@[simp] theorem wBlowupSubst_X_zero : wBlowupSubst (R := R) (X 0) = X 0 := by
  simp [wBlowupSubst_def]

@[simp] theorem wBlowupSubst_X_one : wBlowupSubst (R := R) (X 1) = X 0 * X 1 := by
  simp [wBlowupSubst_def]

@[simp] theorem zBlowupSubst_X_zero : zBlowupSubst (R := R) (X 0) = X 0 * X 1 := by
  simp [zBlowupSubst_def]

@[simp] theorem zBlowupSubst_X_one : zBlowupSubst (R := R) (X 1) = X 1 := by
  simp [zBlowupSubst_def]

@[simp] theorem translateSubst_X_zero (a b : R) : translateSubst a b (X 0) = X 0 + C a := by
  simp [translateSubst_def]

@[simp] theorem translateSubst_X_one (a b : R) : translateSubst a b (X 1) = X 1 + C b := by
  simp [translateSubst_def]

@[simp] theorem translateField_fst (a b : R) (P Q : MvPolynomial (Fin 2) R) :
    (translateField a b P Q).1 = translateSubst a b P := (rfl)

@[simp] theorem translateField_snd (a b : R) (P Q : MvPolynomial (Fin 2) R) :
    (translateField a b P Q).2 = translateSubst a b Q := (rfl)

@[simp] theorem eval_wBlowupSubst (w z : R) (P : MvPolynomial (Fin 2) R) :
    eval ![w, z] (wBlowupSubst P) = eval ![w, w * z] P := by
  have h : (aeval ![w, z]).comp (wBlowupSubst (R := R)) = aeval ![w, w * z] := by
    ext i; fin_cases i <;> simp [wBlowupSubst_def]
  simpa [aeval_eq_eval] using AlgHom.congr_fun h P

@[simp] theorem eval_zBlowupSubst (w z : R) (P : MvPolynomial (Fin 2) R) :
    eval ![w, z] (zBlowupSubst P) = eval ![w * z, z] P := by
  have h : (aeval ![w, z]).comp (zBlowupSubst (R := R)) = aeval ![w * z, z] := by
    ext i; fin_cases i <;> simp [zBlowupSubst_def]
  simpa [aeval_eq_eval] using AlgHom.congr_fun h P

@[simp] theorem eval_translateSubst (a b x y : R) (P : MvPolynomial (Fin 2) R) :
    eval ![x, y] (translateSubst a b P) = eval ![x + a, y + b] P := by
  have h : (aeval ![x, y]).comp (translateSubst a b) = aeval ![x + a, y + b] := by
    ext i; fin_cases i <;> simp [translateSubst_def]
  simpa [aeval_eq_eval] using AlgHom.congr_fun h P

@[simp] theorem translateSubst_zero_zero (P : MvPolynomial (Fin 2) R) :
    translateSubst (0 : R) 0 P = P := by
  have h : translateSubst (0 : R) 0 = AlgHom.id R (MvPolynomial (Fin 2) R) := by
    ext i; fin_cases i <;> simp [translateSubst_def]
  exact AlgHom.congr_fun h P

end CommSemiring

/-! ### 5. Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness: `X 0` is odd under central inversion while `1` is not odd (assuming
`2 ≠ 0`), and `1` is even while `X 0` is not even. -/
theorem exists_isOddBivariate_and_not_isOddBivariate {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    (∃ p : MvPolynomial (Fin 2) R, IsOddBivariate p) ∧
      (∃ q : MvPolynomial (Fin 2) R, ¬ IsOddBivariate q) ∧
      (∃ p : MvPolynomial (Fin 2) R, IsEvenBivariate p) ∧
      (∃ q : MvPolynomial (Fin 2) R, ¬ IsEvenBivariate q) := by
  have hne : (1 : R) ≠ -1 := fun h ↦ h2 (by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + -1 := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel 1)
  refine ⟨⟨X 0, by rw [isOddBivariate_iff, negCoordSubst_X]⟩, ⟨1, fun h ↦ ?_⟩,
    ⟨1, by rw [isEvenBivariate_iff, map_one]⟩, ⟨X 0, fun h ↦ ?_⟩⟩
  · have hev := congrArg (eval ![0, 0]) ((isOddBivariate_iff 1).mp h)
    simp only [map_one, map_neg] at hev; exact hne hev
  · have hev := congrArg (eval ![1, 0]) ((isEvenBivariate_iff (X 0)).mp h)
    simp only [negCoordSubst_X, map_neg, eval_X, Matrix.cons_val_zero] at hev; exact hne hev.symm

/-- Non-vacuity witnesses for `planarJacobian` and `charPoly` over any nontrivial commutative
ring. -/
theorem exists_planarJacobian_and_charPoly_witnesses {R : Type*} [CommRing R] [Nontrivial R] :
    (∃ f g : MvPolynomial (Fin 2) R, planarJacobian f g ≠ 0) ∧
      (∃ f g : MvPolynomial (Fin 2) R, planarJacobian f g = 0) ∧
      (∃ P Q : MvPolynomial (Fin 2) R, charPoly 1 P Q ≠ 0) ∧
      (∃ P Q : MvPolynomial (Fin 2) R, charPoly 1 P Q = 0) := by
  refine ⟨⟨X 0, X 1, by simp⟩, ⟨X 0, X 0, by simp⟩,
    ⟨-X 1, X 0, fun h ↦ ?_⟩, ⟨X 0, X 1, ?_⟩⟩
  · have hev := congrArg (eval ![1, 0]) h
    have h0 : homogeneousComponent 1 (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = X 0 :=
      homogeneousComponent_eq_self (isHomogeneous_X R 0)
    simp [h0] at hev
  · exact charPoly_eq_zero_of_radial_part (W := 1)
      (by simpa using homogeneousComponent_eq_self (isHomogeneous_X R 0))
      (by simpa using homogeneousComponent_eq_self (isHomogeneous_X R 1))

end Witnesses
end BlowupAndTranslation
end MvPolynomial

/-! ### 6. Cauchy $L^1$ polynomial root bound -/

namespace Polynomial

section CauchyL1Bound

/-- **Cauchy's $L^1$ root bound**: for any nonzero polynomial $P$ over a normed field $K$ and any
root $\alpha \in K$ of $P$, $\|\alpha\| < 1 + \sum_{i = 0}^{\deg P - 1} \|a_i / a_n\|$. -/
theorem IsRoot.norm_lt_one_add_sum_norm_div_leadingCoeff {K : Type*} [NormedField K]
    {P : K[X]} (hP : P ≠ 0) {α : K} (hα : P.IsRoot α) :
    ‖α‖ < 1 + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i / P.leadingCoeff‖ := by
  set S : NNReal := (Finset.range P.natDegree).sup (fun i ↦ ‖P.coeff i‖₊)
  have hcb : (‖α‖₊ : ℝ) < (cauchyBound P : ℝ) := by
    exact_mod_cast hα.norm_lt_cauchyBound hP
  have hnn : S ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖₊ :=
    Finset.sup_le fun i hi ↦ Finset.single_le_sum (f := fun j ↦ ‖P.coeff j‖₊)
      (fun _ _ ↦ bot_le) hi
  have hsup_real : (S : ℝ) ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ := by
    simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.mpr hnn
  have hsup : (S : ℝ) / ‖P.leadingCoeff‖ ≤
      ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i / P.leadingCoeff‖ := by
    rw [show ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i / P.leadingCoeff‖ =
        (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖) / ‖P.leadingCoeff‖ by
      simp_rw [norm_div, div_eq_mul_inv, ← Finset.sum_mul]]
    gcongr
  have hcb_eq : (cauchyBound P : ℝ) = (S : ℝ) / ‖P.leadingCoeff‖ + 1 := by
    simp [cauchyBound, S]
  calc ‖α‖ = (‖α‖₊ : ℝ) := rfl
    _ < (cauchyBound P : ℝ) := hcb
    _ = 1 + (S : ℝ) / ‖P.leadingCoeff‖ := by rw [hcb_eq, add_comm]
    _ ≤ 1 + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i / P.leadingCoeff‖ := by gcongr

/-- **Cauchy's $L^1$ root bound for real polynomials and complex roots**: for any nonzero
$P \in \mathbb{R}[X]$ and $\alpha \in \mathbb{C}$ with $P(\alpha) = 0$,
$\|\alpha\| < 1 + \sum_{i = 0}^{\deg P - 1} |a_i / a_n|$. -/
theorem aeval_eq_zero_norm_lt_one_add_sum {P : ℝ[X]} (hP : P ≠ 0) {α : ℂ}
    (hα : aeval α P = 0) :
    ‖α‖ < 1 + ∑ i ∈ Finset.range P.natDegree, |P.coeff i / P.leadingCoeff| := by
  let Pc : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hPc : Pc ≠ 0 := fun h0 ↦ hP (Polynomial.map_injective (algebraMap ℝ ℂ)
    Complex.ofReal_injective (by simpa [Pc] using h0))
  have hdeg : Pc.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective Complex.ofReal_injective P
  have hlead : Pc.leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [leadingCoeff, leadingCoeff, hdeg, coeff_map]; rfl
  have hroot : Pc.IsRoot α := by rw [IsRoot.def, eval_map_algebraMap]; exact hα
  have hbound := hroot.norm_lt_one_add_sum_norm_div_leadingCoeff hPc
  rw [hdeg, hlead] at hbound
  convert hbound using 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_map]
  change |P.coeff i / P.leadingCoeff| = ‖((P.coeff i : ℂ) / (P.leadingCoeff : ℂ))‖
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]

end CauchyL1Bound
end Polynomial
