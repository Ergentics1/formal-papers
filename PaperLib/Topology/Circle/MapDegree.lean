module

public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.FreeLoop
public import TauCeti.Topology.Circle.Loop

import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.Topology.Covering.Quotient

/-!
# Mapping Degree, Pontryagin Characters, and Homotopy Classification of Circle Self-Maps

Every continuous self-map `f : C(Circle, Circle)` of the complex unit circle `Circle` lifts along
the universal covering map `Circle.exp : ℝ → Circle` (`t ↦ e^{i t}`) to a continuous angle
function `F : ℝ → ℝ` (`ContinuousMap.IsCircleLift f F`), unique up to addition of a constant
integer multiple of `2π`. Over a single period `2π`, any continuous lift shifts by `2π` times an
integer `ContinuousMap.circleDegree f : ℤ`, equal to the loop degree `Circle.degree` of the
pushed-forward generator `Circle.expLoop.map f.continuous`.

This module develops three foundational aspects of circle topology on `Circle`:

1. **Integer power maps, complex conjugation, and Pontryagin characters of `Circle`**:
   * `Circle.zpowContinuousMap n : C(Circle, Circle)` (`z ↦ z ^ n`),
     `Circle.zpowContinuousMonoidHom n : ContinuousMonoidHom Circle Circle`, and the involutive
     complex-conjugation homeomorphism `Circle.conjHomeomorph : Circle ≃ₜ Circle` (`z ↦ z⁻¹`).
   * Lifting a continuous character `χ : ContinuousMonoidHom Circle Circle` along `Circle.exp`
     produces a continuous additive homomorphism `ℝ →+ ℝ`, hence a real-linear map `t ↦ d * t`
     with `d : ℤ`, yielding canonical multiplicative group isomorphisms
     `Circle.continuousMonoidHomMulEquivInt : ContinuousMonoidHom Circle Circle ≃* Multiplicative ℤ`
     and `Circle.pontryaginDualMulEquivInt : PontryaginDual Circle ≃* Multiplicative ℤ`.

2. **Quasi-periodic angle lifts and algebraic laws of `ContinuousMap.circleDegree`**:
   * Existence and uniqueness modulo `2πℤ` of continuous angle lifts
     (`ContinuousMap.exists_isCircleLift`, `ContinuousMap.IsCircleLift.exists_int_forall_eq_add`),
     quasi-periodicity
     `F (t + k * (2 * π)) = F t + k * f.circleDegree * (2 * π)`, and `2π`-periodicity of the
     displacement `t ↦ F t - f.circleDegree * t`.
   * Compatibility with `Circle.degree` (`ContinuousMap.degree_map_eq_circleDegree_mul`) and loop
     factorization `Path.toCircle` (`ContinuousMap.circleDegree_toCircle`), together with the
     complete `@[simp]` calculus under composition, pointwise group operations, integer powers,
     antipodal negation, and conjugation, packaged in `ContinuousMap.circleDegreeMonoidHom`.

3. **Hopf–Brouwer homotopy classification and orientation sign of circle self-homeomorphisms**:
   * Straight-line interpolation of continuous angle lifts descends along `id × Circle.exp` to show
     that every `f : C(Circle, Circle)` is homotopic to `Circle.zpowContinuousMap f.circleDegree`,
     identifying free homotopy classes `[Circle, Circle]` bijectively with `ℤ` via `circleDegree`
     (`ContinuousMap.homotopic_iff_circleDegree_eq`,
     `ContinuousMap.existsUnique_homotopic_zpowContinuousMap`).
   * For self-homeomorphisms `h : Circle ≃ₜ Circle`, the degree is `±1`, assembling into the
     surjective orientation homomorphism
     `Homeomorph.circleOrientationHom : (Circle ≃ₜ Circle) →* ℤˣ`
     that classifies circle self-homeomorphisms up to homotopy and characterizes strict
     monotonicity (`circleOrientationHom h = 1 ↔ StrictMono F`) versus strict antitonicity
     (`circleOrientationHom h = -1 ↔ StrictAnti F`) of every continuous angle lift `F`.

## Main declarations

* `Circle.zpowContinuousMap`, `Circle.zpowContinuousMonoidHom`, `Circle.conjHomeomorph`:
  integer power continuous maps, continuous characters, and complex-conjugation homeomorphism on
  `Circle`.
* `Circle.continuousMonoidHomMulEquivInt`, `Circle.pontryaginDualMulEquivInt`:
  canonical group isomorphisms identifying `ContinuousMonoidHom Circle Circle` and
  `PontryaginDual Circle` with `Multiplicative ℤ`.
* `ContinuousMap.IsCircleLift`, `ContinuousMap.exists_isCircleLift`,
  `ContinuousMap.IsCircleLift.exists_int_forall_eq_add`: continuous angle lifts along `Circle.exp`
  and their uniqueness up to `2πℤ`.
* `ContinuousMap.circleDegree_def`, `ContinuousMap.circleDegreeMonoidHom`,
  `ContinuousMap.IsCircleLift.add_two_pi`, `ContinuousMap.IsCircleLift.add_int_mul_two_pi`,
  `ContinuousMap.IsCircleLift.periodic_sub_mul`: characterization of mapping degree of
  `f : C(Circle, Circle)`, quasi-periodicity of lifts, and additivity under pointwise
  multiplication.
* `ContinuousMap.degree_map_eq_circleDegree_mul`:
  compatibility of `ContinuousMap.circleDegree` with `Circle.degree`.
* `ContinuousMap.homotopic_zpowContinuousMap_circleDegree`,
  `ContinuousMap.circleDegree_eq_of_homotopic`, `ContinuousMap.homotopic_iff_circleDegree_eq`,
  `ContinuousMap.existsUnique_homotopic_zpowContinuousMap`: Hopf–Brouwer degree classification of
  continuous self-maps of `Circle` up to homotopy.
* `Homeomorph.circleOrientationHom`, `Homeomorph.circleOrientationHom_surjective`,
  `Homeomorph.homotopic_iff_circleOrientationHom_eq`,
  `Homeomorph.injective_of_isCircleLift`, `Homeomorph.circleOrientationHom_eq_one_iff_strictMono`,
  `Homeomorph.circleOrientationHom_eq_neg_one_iff_strictAnti`: orientation sign homomorphism on
  `Circle ≃ₜ Circle`, homotopy classification, and order-theoretic characterization of lifts.
-/

public section

noncomputable section

open Real Function
open scoped ComplexConjugate

/-! ### Integer power maps, conjugation homeomorphism, and Pontryagin characters of `Circle` -/

namespace Circle

/-- `Circle` has at least two distinct points (`1` and `-1`). -/
instance instNontrivial : Nontrivial Circle :=
  ⟨⟨-1, 1, Circle.neg_ne_self 1⟩⟩

/-- The `n`-th integer power map `z ↦ z ^ n` on the unit circle `Circle` as a bundled continuous
self-map. -/
def zpowContinuousMap (n : ℤ) : C(Circle, Circle) :=
  ⟨fun z ↦ z ^ n, continuous_zpow n⟩

/-- Definitional unfolding of `Circle.zpowContinuousMap`. -/
theorem zpowContinuousMap_def (n : ℤ) :
    zpowContinuousMap n = ⟨fun z ↦ z ^ n, continuous_zpow n⟩ :=
  (rfl)

@[simp, grind =]
theorem zpowContinuousMap_apply (n : ℤ) (z : Circle) :
    zpowContinuousMap n z = z ^ n :=
  (rfl)

@[simp]
theorem zpowContinuousMap_zero :
    zpowContinuousMap 0 = 1 := by
  ext z
  simp

@[simp]
theorem zpowContinuousMap_one :
    zpowContinuousMap 1 = ContinuousMap.id Circle := by
  ext z
  simp

@[simp]
theorem zpowContinuousMap_neg_one :
    zpowContinuousMap (-1) = (ContinuousMap.id Circle)⁻¹ := by
  ext z
  simp

/-- Pointwise multiplication of integer power maps on `Circle` adds their exponents. -/
theorem zpowContinuousMap_add (m n : ℤ) :
    zpowContinuousMap (m + n) = zpowContinuousMap m * zpowContinuousMap n := by
  ext z
  simp [zpow_add]

/-- Composition of integer power maps on `Circle` multiplies their exponents. -/
theorem zpowContinuousMap_comp (m n : ℤ) :
    (zpowContinuousMap m).comp (zpowContinuousMap n) = zpowContinuousMap (m * n) := by
  ext z
  simp [mul_comm m n, zpow_mul]

/-- Evaluating `Circle.zpowContinuousMap n` on `Circle.exp t` multiplies the angle `t` by `n`. -/
theorem zpowContinuousMap_exp (n : ℤ) (t : ℝ) :
    zpowContinuousMap n (Circle.exp t) = Circle.exp (n * t) := by
  rw [zpowContinuousMap_apply, Circle.exp_intCast_mul]

/-- Distinct integer exponents determine distinct continuous power maps on `Circle`. -/
theorem zpowContinuousMap_injective : Function.Injective zpowContinuousMap := by
  intro m n h
  have hexp (t : ℝ) : Circle.exp (m * t) = Circle.exp (n * t) := by
    rw [← zpowContinuousMap_exp, ← zpowContinuousMap_exp, h]
  obtain ⟨k, hk⟩ := Circle.exists_int_forall_eq_add_of_exp_eq (by fun_prop) (by fun_prop) hexp
  have hk0 : (k : ℝ) * (2 * π) = 0 := by
    have h0 := hk 0
    linarith
  have h1 := hk 1
  have hmn : (m : ℝ) = n := by linarith
  exact_mod_cast hmn

@[simp]
theorem zpowContinuousMap_inj {m n : ℤ} :
    zpowContinuousMap m = zpowContinuousMap n ↔ m = n :=
  zpowContinuousMap_injective.eq_iff

/-- The `n`-th integer power map `z ↦ z ^ n` on `Circle` as a continuous group endomorphism. -/
def zpowContinuousMonoidHom (n : ℤ) : ContinuousMonoidHom Circle Circle :=
  ⟨zpowGroupHom n, continuous_zpow n⟩

/-- Definitional unfolding of `Circle.zpowContinuousMonoidHom`. -/
theorem zpowContinuousMonoidHom_def (n : ℤ) :
    zpowContinuousMonoidHom n = ⟨zpowGroupHom n, continuous_zpow n⟩ :=
  (rfl)

@[simp, grind =]
theorem zpowContinuousMonoidHom_apply (n : ℤ) (z : Circle) :
    zpowContinuousMonoidHom n z = z ^ n :=
  (rfl)

@[simp]
theorem toContinuousMap_zpowContinuousMonoidHom (n : ℤ) :
    (zpowContinuousMonoidHom n : C(Circle, Circle)) = zpowContinuousMap n :=
  (rfl)

@[simp]
theorem zpowContinuousMonoidHom_zero :
    zpowContinuousMonoidHom 0 = 1 := by
  ext z
  simp

@[simp]
theorem zpowContinuousMonoidHom_one :
    zpowContinuousMonoidHom 1 = ContinuousMonoidHom.id Circle := by
  ext z
  simp

/-- Pointwise multiplication of integer power characters on `Circle` adds their exponents. -/
theorem zpowContinuousMonoidHom_add (m n : ℤ) :
    zpowContinuousMonoidHom (m + n) = zpowContinuousMonoidHom m * zpowContinuousMonoidHom n := by
  ext z
  simp [zpow_add]

/-- Distinct integer exponents determine distinct continuous characters of `Circle`. -/
theorem zpowContinuousMonoidHom_injective : Function.Injective zpowContinuousMonoidHom := by
  intro m n h
  exact zpowContinuousMap_injective (congrArg ContinuousMonoidHom.toContinuousMap h)

@[simp]
theorem zpowContinuousMonoidHom_inj {m n : ℤ} :
    zpowContinuousMonoidHom m = zpowContinuousMonoidHom n ↔ m = n :=
  zpowContinuousMonoidHom_injective.eq_iff

/-- Complex conjugation `z ↦ z⁻¹` (`conj z` in `ℂ`) as a self-homeomorphism of `Circle`. -/
def conjHomeomorph : Circle ≃ₜ Circle :=
  Homeomorph.inv Circle

/-- Definitional unfolding of `Circle.conjHomeomorph`. -/
theorem conjHomeomorph_def :
    conjHomeomorph = Homeomorph.inv Circle :=
  (rfl)

@[simp, grind =]
theorem conjHomeomorph_apply (z : Circle) :
    conjHomeomorph z = z⁻¹ :=
  (rfl)

/-- Evaluating `Circle.conjHomeomorph` in `ℂ` agrees with complex conjugation `conj`. -/
theorem coe_conjHomeomorph_apply (z : Circle) :
    (conjHomeomorph z : ℂ) = conj (z : ℂ) :=
  Circle.coe_inv_eq_conj z

@[simp]
theorem conjHomeomorph_symm :
    conjHomeomorph.symm = conjHomeomorph :=
  (rfl)

/-- Complex conjugation on `Circle` is an involution. -/
theorem conjHomeomorph_involutive : Function.Involutive conjHomeomorph :=
  inv_involutive

/-- Complex conjugation on `Circle` negates angles under `Circle.exp`. -/
theorem conjHomeomorph_exp (t : ℝ) :
    conjHomeomorph (Circle.exp t) = Circle.exp (-t) := by
  rw [conjHomeomorph_apply, Circle.exp_neg]

/-- As a bundled continuous self-map, `Circle.conjHomeomorph` equals
`Circle.zpowContinuousMap (-1)`. -/
theorem toContinuousMap_conjHomeomorph :
    (conjHomeomorph : C(Circle, Circle)) = zpowContinuousMap (-1) := by
  ext z
  simp

/-- **Classification of continuous endomorphisms of `Circle`.** Every continuous monoid
endomorphism `χ : ContinuousMonoidHom Circle Circle` is `Circle.zpowContinuousMonoidHom d` for a
unique integer `d : ℤ`. -/
theorem existsUnique_zpowContinuousMonoidHom (χ : ContinuousMonoidHom Circle Circle) :
    ∃! d : ℤ, zpowContinuousMonoidHom d = χ := by
  let g : C(ℝ, Circle) := χ.toContinuousMap.comp Circle.exp
  have hg0 : Circle.exp (0 : ℝ) = g 0 := by simp [g]
  obtain ⟨F, ⟨hF0, hFexp⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 0 hg0
  have hFlift (t : ℝ) : Circle.exp (F t) = χ (Circle.exp t) := congrFun hFexp t
  have hFadd (s t : ℝ) : F (s + t) = F s + F t := by
    have hexp (u : ℝ) : Circle.exp (F (s + u)) = Circle.exp (F s + F u) := by
      rw [hFlift, Circle.exp_add, map_mul, ← hFlift, ← hFlift, Circle.exp_add]
    obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
      (G := fun u ↦ F (s + u)) (G' := fun u ↦ F s + F u)
      (F.continuous.comp (continuous_const.add continuous_id))
      (continuous_const.add F.continuous) hexp
    have hm0 : (m : ℝ) * (2 * π) = 0 := by
      have h0 := hm 0
      rw [add_zero, hF0, add_zero] at h0
      linarith
    linarith [hm t]
  let φ : ℝ →+ ℝ :=
    { toFun := F
      map_zero' := hF0
      map_add' := hFadd }
  let L : ℝ →L[ℝ] ℝ := φ.toRealLinearMap F.continuous
  have hL (t : ℝ) : L t = F t := rfl
  have hFmul (t : ℝ) : F t = F 1 * t := by
    have ht := L.map_smul t 1
    rw [smul_eq_mul, mul_one, smul_eq_mul, hL, hL] at ht
    linarith
  have hexp2pi : Circle.exp (F (2 * π)) = 1 := by
    rw [hFlift, Circle.exp_two_pi, map_one]
  obtain ⟨d, hd⟩ := Circle.exp_eq_one.1 hexp2pi
  have hF1 : F 1 = d := by
    have hp : (2 * π) ≠ 0 := by positivity
    rw [hFmul] at hd
    exact mul_right_cancel₀ hp hd
  have hdχ : zpowContinuousMonoidHom d = χ := by
    ext z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [zpowContinuousMonoidHom_apply, ← Circle.exp_intCast_mul, ← hF1, ← hFmul, hFlift]
  exact ⟨d, hdχ, fun e he ↦ zpowContinuousMonoidHom_injective (he.trans hdχ.symm)⟩

private theorem degree_map_zpowContinuousMonoidHom (d : ℤ) :
    Circle.degree (Circle.expLoop.map (map_continuous (zpowContinuousMonoidHom d))) = d :=
  Circle.degree_eq_of_sub_eq _ (θ := fun s : unitInterval ↦ d * (2 * π * s))
    (continuous_const.mul (continuous_const.mul continuous_subtype_val))
    (fun s ↦ by
      rw [Circle.exp_intCast_mul, Path.map_coe, Function.comp_apply, Circle.expLoop_apply,
        zpowContinuousMonoidHom_apply])
    (n := d) (by simp)

/-- Canonical multiplicative group isomorphism identifying the topological group endomorphisms
`ContinuousMonoidHom Circle Circle` with `Multiplicative ℤ`, sending `χ` to
`Multiplicative.ofAdd (Circle.degree (Circle.expLoop.map (map_continuous χ)))` with inverse
`n ↦ Circle.zpowContinuousMonoidHom n.toAdd`. -/
def continuousMonoidHomMulEquivInt :
    ContinuousMonoidHom Circle Circle ≃* Multiplicative ℤ where
  toFun χ := Multiplicative.ofAdd (Circle.degree (Circle.expLoop.map (map_continuous χ)))
  invFun n := zpowContinuousMonoidHom n.toAdd
  left_inv χ := by
    dsimp only
    obtain ⟨d, rfl, -⟩ := existsUnique_zpowContinuousMonoidHom χ
    rw [toAdd_ofAdd, degree_map_zpowContinuousMonoidHom]
  right_inv n := by
    dsimp only
    rw [degree_map_zpowContinuousMonoidHom, ofAdd_toAdd]
  map_mul' χ₁ χ₂ := by
    rw [← ofAdd_add,
      Circle.degree_congr (Circle.expLoop.map (map_continuous (χ₁ * χ₂)))
        ((Circle.expLoop.map (map_continuous χ₁)).mul (Circle.expLoop.map (map_continuous χ₂)))
        (fun _ ↦ rfl),
      Circle.degree_mul]

/-- Definitional unfolding of `Circle.continuousMonoidHomMulEquivInt`. -/
theorem continuousMonoidHomMulEquivInt_def (χ : ContinuousMonoidHom Circle Circle) :
    continuousMonoidHomMulEquivInt χ =
      Multiplicative.ofAdd (Circle.degree (Circle.expLoop.map (map_continuous χ))) :=
  (rfl)

@[simp]
theorem continuousMonoidHomMulEquivInt_symm_apply (n : Multiplicative ℤ) :
    continuousMonoidHomMulEquivInt.symm n = zpowContinuousMonoidHom n.toAdd :=
  (rfl)

@[simp]
theorem continuousMonoidHomMulEquivInt_apply_zpowContinuousMonoidHom (n : ℤ) :
    continuousMonoidHomMulEquivInt (zpowContinuousMonoidHom n) = Multiplicative.ofAdd n :=
  continuousMonoidHomMulEquivInt.apply_symm_apply (Multiplicative.ofAdd n)

/-- Canonical multiplicative group isomorphism identifying the Pontryagin dual
`PontryaginDual Circle` with `Multiplicative ℤ`. -/
def pontryaginDualMulEquivInt : PontryaginDual Circle ≃* Multiplicative ℤ :=
  continuousMonoidHomMulEquivInt

/-- Definitional unfolding of `Circle.pontryaginDualMulEquivInt`. -/
theorem pontryaginDualMulEquivInt_def :
    pontryaginDualMulEquivInt = continuousMonoidHomMulEquivInt :=
  (rfl)

@[simp]
theorem pontryaginDualMulEquivInt_symm_apply (n : Multiplicative ℤ) :
    pontryaginDualMulEquivInt.symm n = zpowContinuousMonoidHom n.toAdd :=
  (rfl)

/-- Evaluating `Circle.pontryaginDualMulEquivInt.symm n` at `z : Circle` gives `z ^ n.toAdd`. -/
theorem pontryaginDualMulEquivInt_symm_apply_apply (n : Multiplicative ℤ) (z : Circle) :
    pontryaginDualMulEquivInt.symm n z = z ^ n.toAdd :=
  (rfl)

@[simp]
theorem pontryaginDualMulEquivInt_apply_zpowContinuousMonoidHom (n : ℤ) :
    pontryaginDualMulEquivInt (zpowContinuousMonoidHom n : PontryaginDual Circle) =
      Multiplicative.ofAdd n :=
  pontryaginDualMulEquivInt.apply_symm_apply (Multiplicative.ofAdd n)

/-- A character `χ : PontryaginDual Circle` corresponds to `n : Multiplicative ℤ` if and only if
`χ z = z ^ n.toAdd` for every `z : Circle`. -/
theorem pontryaginDualMulEquivInt_apply_eq_iff (χ : PontryaginDual Circle)
    (n : Multiplicative ℤ) :
    pontryaginDualMulEquivInt χ = n ↔ ∀ z : Circle, χ z = z ^ n.toAdd := by
  rw [← pontryaginDualMulEquivInt.eq_symm_apply, PontryaginDual.ext_iff]
  simp only [pontryaginDualMulEquivInt_symm_apply_apply]

/-- `ContinuousMonoidHom Circle Circle` is nontrivial, witnessed by the identity character and the
trivial character. -/
instance instNontrivialContinuousMonoidHom : Nontrivial (ContinuousMonoidHom Circle Circle) :=
  continuousMonoidHomMulEquivInt.symm.injective.nontrivial

/-- The Pontryagin dual `PontryaginDual Circle` is nontrivial. -/
instance instNontrivialPontryaginDual : Nontrivial (PontryaginDual Circle) :=
  pontryaginDualMulEquivInt.symm.injective.nontrivial

end Circle

/-! ### Quasi-periodic angle lifts and mapping degree `ContinuousMap.circleDegree` -/

namespace ContinuousMap

/-- A function `F : ℝ → ℝ` is a continuous angle lift of `f : C(Circle, Circle)` along the
universal covering `Circle.exp : ℝ → Circle` if `F` is continuous and satisfies
`Circle.exp (F t) = f (Circle.exp t)` for every `t : ℝ`. -/
def IsCircleLift (f : C(Circle, Circle)) (F : ℝ → ℝ) : Prop :=
  Continuous F ∧ ∀ t : ℝ, Circle.exp (F t) = f (Circle.exp t)

/-- Definitional unfolding of `ContinuousMap.IsCircleLift`. -/
theorem isCircleLift_def (f : C(Circle, Circle)) (F : ℝ → ℝ) :
    f.IsCircleLift F = (Continuous F ∧ ∀ t : ℝ, Circle.exp (F t) = f (Circle.exp t)) :=
  (rfl)

@[simp, grind =]
theorem isCircleLift_iff {f : C(Circle, Circle)} {F : ℝ → ℝ} :
    f.IsCircleLift F ↔ Continuous F ∧ ∀ t : ℝ, Circle.exp (F t) = f (Circle.exp t) :=
  Iff.rfl

/-- Continuity component of a circle lift `f.IsCircleLift F`. -/
theorem IsCircleLift.continuous {f : C(Circle, Circle)} {F : ℝ → ℝ} (hF : f.IsCircleLift F) :
    Continuous F :=
  hF.1

/-- Covering relation `Circle.exp (F t) = f (Circle.exp t)` of a circle lift `f.IsCircleLift F`. -/
theorem IsCircleLift.exp_eq {f : C(Circle, Circle)} {F : ℝ → ℝ} (hF : f.IsCircleLift F) (t : ℝ) :
    Circle.exp (F t) = f (Circle.exp t) :=
  hF.2 t

/-- The identity map on `ℝ` is a continuous angle lift of `ContinuousMap.id Circle`. -/
theorem isCircleLift_id : (ContinuousMap.id Circle).IsCircleLift id :=
  ⟨continuous_id, fun _ ↦ rfl⟩

/-- Non-tautology witness for `ContinuousMap.IsCircleLift`: the constant zero map on `ℝ` is not a
circle lift of `ContinuousMap.id Circle`. -/
theorem not_isCircleLift_id_zero : ¬ (ContinuousMap.id Circle).IsCircleLift (fun _ ↦ 0) := by
  rw [isCircleLift_iff, not_and]
  intro _ h
  have hπ := h π
  rw [Circle.exp_zero, ContinuousMap.id_apply] at hπ
  exact Circle.exp_pi_ne_one hπ.symm

/-- Every continuous self-map `f : C(Circle, Circle)` admits a continuous angle lift `F : ℝ → ℝ`
along `Circle.exp`. -/
theorem exists_isCircleLift (f : C(Circle, Circle)) : ∃ F : ℝ → ℝ, f.IsCircleLift F := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f 1)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp Circle.exp) 0 e₀ (by simpa using he₀)
  exact ⟨F, F.continuous, fun t ↦ congrFun hF t⟩

/-- Any two continuous angle lifts of the same map `f : C(Circle, Circle)` differ by a constant
integer multiple of `2π`. -/
theorem IsCircleLift.exists_int_forall_eq_add {f : C(Circle, Circle)} {F₁ F₂ : ℝ → ℝ}
    (h₁ : f.IsCircleLift F₁) (h₂ : f.IsCircleLift F₂) :
    ∃ m : ℤ, ∀ t : ℝ, F₁ t = F₂ t + m * (2 * π) :=
  Circle.exists_int_forall_eq_add_of_exp_eq h₁.continuous h₂.continuous fun t ↦
    (h₁.exp_eq t).trans (h₂.exp_eq t).symm

/-- Adding a constant integer multiple of `2π` to a circle lift yields another circle lift of the
same map. -/
theorem IsCircleLift.add_int_mul_const {f : C(Circle, Circle)} {F : ℝ → ℝ}
    (hF : f.IsCircleLift F) (m : ℤ) :
    f.IsCircleLift (fun t ↦ F t + m * (2 * π)) :=
  ⟨hF.continuous.add continuous_const, fun t ↦ by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hF.exp_eq]⟩

/-- Composing circle lifts lifts the composite of continuous self-maps of `Circle`. -/
theorem IsCircleLift.comp {f g : C(Circle, Circle)} {F G : ℝ → ℝ}
    (hF : f.IsCircleLift F) (hG : g.IsCircleLift G) :
    (f.comp g).IsCircleLift (F ∘ G) :=
  ⟨hF.continuous.comp hG.continuous, fun t ↦ by
    rw [Function.comp_apply, hF.exp_eq, hG.exp_eq, ContinuousMap.comp_apply]⟩

/-- Adding circle lifts lifts the pointwise product of continuous self-maps of `Circle`. -/
theorem IsCircleLift.add {f g : C(Circle, Circle)} {F G : ℝ → ℝ}
    (hF : f.IsCircleLift F) (hG : g.IsCircleLift G) :
    (f * g).IsCircleLift (fun t ↦ F t + G t) :=
  ⟨hF.continuous.add hG.continuous, fun t ↦ by
    rw [Circle.exp_add, hF.exp_eq, hG.exp_eq, ContinuousMap.mul_apply]⟩

/-- Negating a circle lift lifts the pointwise inverse of a continuous self-map of `Circle`. -/
theorem IsCircleLift.neg {f : C(Circle, Circle)} {F : ℝ → ℝ} (hF : f.IsCircleLift F) :
    f⁻¹.IsCircleLift (fun t ↦ -F t) :=
  ⟨hF.continuous.neg, fun t ↦ by
    rw [Circle.exp_neg, hF.exp_eq, ContinuousMap.inv_apply]⟩

/-- Characterization of `ContinuousMap.circleDegree` via `Circle.expLoop`. -/
theorem circleDegree_def (f : C(Circle, Circle)) :
    f.circleDegree = Circle.degree (Circle.expLoop.map f.continuous) :=
  f.circleDegree_eq_degree (Circle.expLoop.map f.continuous) fun t ↦ by
    simp [TauCeti.unitToCircle_apply]

/-- **Quasi-periodicity of circle lifts.** Every continuous angle lift `F` of
`f : C(Circle, Circle)` shifts by `f.circleDegree * (2 * π)` over one period `2π`. -/
theorem IsCircleLift.add_two_pi {f : C(Circle, Circle)} {F : ℝ → ℝ} (hF : f.IsCircleLift F)
    (t : ℝ) : F (t + 2 * π) = F t + f.circleDegree * (2 * π) := by
  have h0 : F (2 * π) - F 0 = f.circleDegree * (2 * π) := by
    have hsub := Circle.sub_eq_degree_mul (Circle.expLoop.map f.continuous)
      (θ := fun s : unitInterval ↦ F (2 * π * s))
      (hF.continuous.comp (continuous_const.mul continuous_subtype_val))
      (fun s ↦ by
        rw [hF.exp_eq (2 * π * s), Path.map_coe, Function.comp_apply, Circle.expLoop_apply])
    simpa [circleDegree_def] using hsub
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
    (G := fun s : ℝ ↦ F (s + 2 * π)) (G' := F)
    (hF.continuous.comp (continuous_id.add continuous_const)) hF.continuous
    (fun s ↦ by rw [hF.exp_eq, hF.exp_eq, Circle.exp_add_two_pi])
  have hm0 := hm 0
  rw [zero_add] at hm0
  linarith [hm t]

/-- Over `k` periods of `2π`, any continuous angle lift `F` of `f : C(Circle, Circle)` shifts by
`k * f.circleDegree * (2 * π)`. -/
theorem IsCircleLift.add_int_mul_two_pi {f : C(Circle, Circle)} {F : ℝ → ℝ}
    (hF : f.IsCircleLift F) (t : ℝ) (k : ℤ) :
    F (t + k * (2 * π)) = F t + k * f.circleDegree * (2 * π) := by
  have hk := AddConstMapClass.map_add_zsmul
    (⟨F, hF.add_two_pi⟩ : AddConstMap ℝ ℝ (2 * π) (f.circleDegree * (2 * π))) t k
  simpa only [zsmul_eq_mul, AddConstMap.coe_mk, Int.cast_mul, mul_assoc] using hk

/-- The mapping degree `f.circleDegree` can be read off from the increment `F (2 * π) - F 0` of any
continuous angle lift `F` of `f`. -/
theorem circleDegree_eq_of_isCircleLift {f : C(Circle, Circle)} {F : ℝ → ℝ}
    (hF : f.IsCircleLift F) {d : ℤ} (hd : F (2 * π) - F 0 = d * (2 * π)) :
    f.circleDegree = d := by
  have hF0 := hF.add_two_pi 0
  rw [zero_add] at hF0
  have hmul : (f.circleDegree : ℝ) * (2 * π) = d * (2 * π) := by linarith
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hmul

/-- Subtracting the linear drift `t ↦ f.circleDegree * t` from any continuous angle lift `F` of
`f : C(Circle, Circle)` yields a `2π`-periodic function. -/
theorem IsCircleLift.periodic_sub_mul {f : C(Circle, Circle)} {F : ℝ → ℝ}
    (hF : f.IsCircleLift F) :
    Periodic (fun t ↦ F t - f.circleDegree * t) (2 * π) := fun t ↦ by
  simp only [hF.add_two_pi]
  ring

/-- Pushing any loop `γ : Path x x` in `Circle` forward along `f : C(Circle, Circle)` multiplies
its loop degree `Circle.degree` by `f.circleDegree`. -/
theorem degree_map_eq_circleDegree_mul (f : C(Circle, Circle)) {x : Circle} (γ : Path x x) :
    Circle.degree (γ.map f.continuous) = f.circleDegree * Circle.degree γ := by
  obtain ⟨F, hF⟩ := f.exists_isCircleLift
  obtain ⟨θ, hθ⟩ := Circle.exists_lift γ
  have hsub := Circle.sub_eq_degree_mul γ θ.continuous hθ
  have h1 : θ 1 = θ 0 + Circle.degree γ * (2 * π) := by linarith
  refine Circle.degree_eq_of_sub_eq (γ.map f.continuous)
    (θ := fun t ↦ F (θ t)) (hF.continuous.comp θ.continuous)
    (fun t ↦ by rw [hF.exp_eq, hθ, Path.map_coe, Function.comp_apply]) ?_
  rw [h1, hF.add_int_mul_two_pi]
  push_cast
  ring

/-- The constant unit map `1 : C(Circle, Circle)` has mapping degree `0`. -/
@[simp]
theorem circleDegree_one : (1 : C(Circle, Circle)).circleDegree = 0 :=
  circleDegree_const 1

/-- The `n`-th power map `Circle.zpowContinuousMap n` has mapping degree `n`. -/
@[simp]
theorem circleDegree_zpowContinuousMap (n : ℤ) :
    (Circle.zpowContinuousMap n).circleDegree = n :=
  circleDegree_eq_of_isCircleLift (F := fun t ↦ n * t)
    ⟨continuous_const.mul continuous_id, fun t ↦ (Circle.zpowContinuousMap_exp n t).symm⟩
    (by ring)

/-- Mapping degree multiplies under composition of continuous self-maps of `Circle`. -/
@[simp]
theorem circleDegree_comp (f g : C(Circle, Circle)) :
    (f.comp g).circleDegree = f.circleDegree * g.circleDegree := by
  obtain ⟨F, hF⟩ := f.exists_isCircleLift
  obtain ⟨G, hG⟩ := g.exists_isCircleLift
  refine circleDegree_eq_of_isCircleLift (hF.comp hG) ?_
  have hG0 := hG.add_two_pi 0
  rw [zero_add] at hG0
  simp only [Function.comp_apply, hG0, hF.add_int_mul_two_pi]
  push_cast
  ring

/-- Mapping degree is additive under pointwise multiplication in `C(Circle, Circle)`. -/
@[simp]
theorem circleDegree_mul (f g : C(Circle, Circle)) :
    (f * g).circleDegree = f.circleDegree + g.circleDegree := by
  rw [circleDegree_def, Circle.degree_congr (Circle.expLoop.map (f * g).continuous)
      ((Circle.expLoop.map f.continuous).mul (Circle.expLoop.map g.continuous))
      (fun _ ↦ rfl),
    Circle.degree_mul, ← circleDegree_def, ← circleDegree_def]

/-- Pointwise inversion on `C(Circle, Circle)` negates the mapping degree. -/
@[simp]
theorem circleDegree_inv (f : C(Circle, Circle)) :
    f⁻¹.circleDegree = -f.circleDegree := by
  rw [circleDegree_def, Circle.degree_congr (Circle.expLoop.map f⁻¹.continuous)
      (Circle.expLoop.map f.continuous).inv (fun _ ↦ rfl),
    Circle.degree_inv, ← circleDegree_def]

/-- Pointwise division on `C(Circle, Circle)` subtracts mapping degrees. -/
@[simp]
theorem circleDegree_div (f g : C(Circle, Circle)) :
    (f / g).circleDegree = f.circleDegree - g.circleDegree := by
  rw [div_eq_mul_inv, circleDegree_mul, circleDegree_inv, sub_eq_add_neg]

/-- Mapping degree as a group homomorphism from `C(Circle, Circle)` under pointwise multiplication
to `Multiplicative ℤ`. -/
def circleDegreeMonoidHom : C(Circle, Circle) →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd f.circleDegree
  map_one' := by simp
  map_mul' f g := by simp [ofAdd_add]

/-- Definitional unfolding of `ContinuousMap.circleDegreeMonoidHom`. -/
theorem circleDegreeMonoidHom_def :
    circleDegreeMonoidHom =
      { toFun := fun f ↦ Multiplicative.ofAdd f.circleDegree
        map_one' := by simp
        map_mul' := fun f g ↦ by simp [ofAdd_add] } :=
  (rfl)

@[simp]
theorem circleDegreeMonoidHom_apply (f : C(Circle, Circle)) :
    circleDegreeMonoidHom f = Multiplicative.ofAdd f.circleDegree :=
  (rfl)

/-- Pointwise `n`-th natural powers scale the mapping degree by `n`. -/
@[simp]
theorem circleDegree_pow (f : C(Circle, Circle)) (n : ℕ) :
    (f ^ n).circleDegree = n * f.circleDegree := by
  have h := congrArg Multiplicative.toAdd (circleDegreeMonoidHom.map_pow f n)
  simpa using h

/-- Pointwise `n`-th integer powers scale the mapping degree by `n`. -/
@[simp]
theorem _root_.PaperLib.Topology.Circle.circleDegree_zpow (f : C(Circle, Circle)) (n : ℤ) :
    (f ^ n).circleDegree = n * f.circleDegree := by
  have h := congrArg Multiplicative.toAdd (circleDegreeMonoidHom.map_zpow f n)
  simpa using h

/-- Pointwise antipodal negation `-f` preserves the mapping degree of `f : C(Circle, Circle)`. -/
@[simp]
theorem circleDegree_neg (f : C(Circle, Circle)) :
    (-f).circleDegree = f.circleDegree := by
  have hneg : -f = ContinuousMap.const Circle (-1) * f := by
    ext z
    simp
  rw [hneg, circleDegree_mul, circleDegree_const, zero_add]

/-- Complex conjugation `Circle.conjHomeomorph` on `Circle` has mapping degree `-1`. -/
@[simp]
theorem circleDegree_conjHomeomorph :
    (Circle.conjHomeomorph : C(Circle, Circle)).circleDegree = -1 := by
  rw [Circle.toContinuousMap_conjHomeomorph, circleDegree_zpowContinuousMap]

/-- Under `Circle.continuousMonoidHomMulEquivInt`, any continuous character `χ` maps to
`Multiplicative.ofAdd (χ : C(Circle, Circle)).circleDegree`. -/
theorem _root_.Circle.continuousMonoidHomMulEquivInt_eq_ofAdd_circleDegree
    (χ : ContinuousMonoidHom Circle Circle) :
    Circle.continuousMonoidHomMulEquivInt χ =
      Multiplicative.ofAdd (χ : C(Circle, Circle)).circleDegree := by
  rw [Circle.continuousMonoidHomMulEquivInt_def, ContinuousMap.circleDegree_def]

/-- Under `Circle.pontryaginDualMulEquivInt`, any character `χ : PontryaginDual Circle` maps to
`Multiplicative.ofAdd (χ : C(Circle, Circle)).circleDegree`. -/
theorem _root_.Circle.pontryaginDualMulEquivInt_eq_ofAdd_circleDegree
    (χ : PontryaginDual Circle) :
    Circle.pontryaginDualMulEquivInt χ =
      Multiplicative.ofAdd (χ : C(Circle, Circle)).circleDegree :=
  Circle.continuousMonoidHomMulEquivInt_eq_ofAdd_circleDegree χ

/-! ### Hopf–Brouwer homotopy classification of circle self-maps -/

/-- **Straight-line homotopy to a power map.** Every continuous self-map `f : C(Circle, Circle)` is
freely homotopic to the integer power map `Circle.zpowContinuousMap f.circleDegree`. -/
theorem homotopic_zpowContinuousMap_circleDegree (f : C(Circle, Circle)) :
    f.Homotopic (Circle.zpowContinuousMap f.circleDegree) := by
  obtain ⟨F, hF⟩ := f.exists_isCircleLift
  have hψ : Periodic (fun t ↦ F t - f.circleDegree * t) (2 * π) := hF.periodic_sub_mul
  let q : C(unitInterval × ℝ, unitInterval × Circle) :=
    ⟨Prod.map id Circle.exp, continuous_id.prodMap Circle.exp.continuous⟩
  have hq : Topology.IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap
      (Circle.isCoveringMap_exp.isOpenQuotientMap Circle.exp_surjective)).isQuotientMap
  have hΦcont : Continuous (fun p : unitInterval × ℝ ↦
      Circle.exp (f.circleDegree * p.2 + (1 - (p.1 : ℝ)) * (F p.2 - f.circleDegree * p.2))) :=
    Circle.exp.continuous.comp <|
      (continuous_const.mul continuous_snd).add <|
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((hF.continuous.comp continuous_snd).sub (continuous_const.mul continuous_snd))
  let Φ : C(unitInterval × ℝ, Circle) :=
    ⟨fun p ↦ Circle.exp (f.circleDegree * p.2 +
      (1 - (p.1 : ℝ)) * (F p.2 - f.circleDegree * p.2)), hΦcont⟩
  have hΦ : FactorsThrough Φ q := by
    rintro ⟨s, u⟩ ⟨t, v⟩ h
    simp only [q, ContinuousMap.coe_mk, Prod.map_apply, id_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, huv⟩ := h
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 huv
    have hper :
        F (v + m * (2 * π)) - f.circleDegree * (v + m * (2 * π)) =
          F v - f.circleDegree * v :=
      (hψ.int_mul m) v
    simp only [Φ, ContinuousMap.coe_mk, hper]
    rw [Circle.exp_eq_exp]
    exact ⟨f.circleDegree * m, by push_cast; ring⟩
  let H := hq.lift Φ hΦ
  have hH (s : unitInterval) (t : ℝ) : H (s, Circle.exp t) = Φ (s, t) :=
    DFunLike.congr_fun (hq.lift_comp Φ hΦ) (s, t)
  refine ⟨⟨H, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    simp only [ContinuousMap.toFun_eq_coe, hH, Φ, ContinuousMap.coe_mk, Set.Icc.coe_zero,
      sub_zero, one_mul, add_sub_cancel, hF.exp_eq]
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    simp only [ContinuousMap.toFun_eq_coe, hH, Φ, ContinuousMap.coe_mk, Set.Icc.coe_one,
      sub_self, zero_mul, add_zero, Circle.exp_intCast_mul, Circle.zpowContinuousMap_apply]

/-- Homotopic continuous self-maps of `Circle` have the same mapping degree. -/
theorem circleDegree_eq_of_homotopic {f g : C(Circle, Circle)} (h : f.Homotopic g) :
    f.circleDegree = g.circleDegree :=
  h.circleDegree_eq

/-- **Hopf–Brouwer homotopy classification on `Circle`.** Two continuous self-maps of `Circle` are
freely homotopic if and only if they have the same mapping degree. -/
theorem homotopic_iff_circleDegree_eq {f g : C(Circle, Circle)} :
    f.Homotopic g ↔ f.circleDegree = g.circleDegree :=
  ⟨circleDegree_eq_of_homotopic, fun h ↦
    f.homotopic_zpowContinuousMap_circleDegree.trans <|
      h ▸ g.homotopic_zpowContinuousMap_circleDegree.symm⟩

/-- Two integer power maps on `Circle` are homotopic if and only if their exponents are equal. -/
theorem zpowContinuousMap_homotopic_iff {m n : ℤ} :
    (Circle.zpowContinuousMap m).Homotopic (Circle.zpowContinuousMap n) ↔ m = n := by
  rw [homotopic_iff_circleDegree_eq, circleDegree_zpowContinuousMap, circleDegree_zpowContinuousMap]

/-- Every continuous self-map `f : C(Circle, Circle)` is homotopic to `Circle.zpowContinuousMap n`
for a unique integer `n : ℤ`, namely `f.circleDegree`. -/
theorem existsUnique_homotopic_zpowContinuousMap (f : C(Circle, Circle)) :
    ∃! n : ℤ, f.Homotopic (Circle.zpowContinuousMap n) := by
  refine ⟨f.circleDegree, f.homotopic_zpowContinuousMap_circleDegree, fun n hn ↦ ?_⟩
  dsimp only at hn
  rw [homotopic_iff_circleDegree_eq, circleDegree_zpowContinuousMap] at hn
  exact hn.symm

end ContinuousMap

/-! ### Orientation sign and monotonicity of lifts of circle self-homeomorphisms -/

namespace Homeomorph

/-- The mapping degree of any self-homeomorphism `h : Circle ≃ₜ Circle` is a unit in `ℤ`. -/
theorem isUnit_circleDegree (h : Circle ≃ₜ Circle) :
    IsUnit (h : C(Circle, Circle)).circleDegree := by
  refine ⟨⟨(h : C(Circle, Circle)).circleDegree,
    (h.symm : C(Circle, Circle)).circleDegree, ?_, ?_⟩, rfl⟩
  · rw [← ContinuousMap.circleDegree_comp, h.toContinuousMap_comp_symm,
      ContinuousMap.circleDegree_id]
  · rw [← ContinuousMap.circleDegree_comp, h.symm_comp_toContinuousMap,
      ContinuousMap.circleDegree_id]

/-- Every self-homeomorphism `h : Circle ≃ₜ Circle` has mapping degree `1`
(orientation-preserving) or `-1` (orientation-reversing). -/
theorem circleDegree_eq_one_or_neg_one (h : Circle ≃ₜ Circle) :
    (h : C(Circle, Circle)).circleDegree = 1 ∨ (h : C(Circle, Circle)).circleDegree = -1 :=
  Int.isUnit_iff.1 (isUnit_circleDegree h)

/-- The **orientation sign homomorphism** `(Circle ≃ₜ Circle) →* ℤˣ` sending a circle
self-homeomorphism `h` to its mapping degree `±1` inside `ℤˣ`. -/
def circleOrientationHom : (Circle ≃ₜ Circle) →* ℤˣ where
  toFun h :=
    { val := (h : C(Circle, Circle)).circleDegree
      inv := (h.symm : C(Circle, Circle)).circleDegree
      val_inv := by
        rw [← ContinuousMap.circleDegree_comp, h.toContinuousMap_comp_symm,
          ContinuousMap.circleDegree_id]
      inv_val := by
        rw [← ContinuousMap.circleDegree_comp, h.symm_comp_toContinuousMap,
          ContinuousMap.circleDegree_id] }
  map_one' := Units.ext <| by
    rw [Homeomorph.one_def]
    exact ContinuousMap.circleDegree_id
  map_mul' f g := Units.ext <| by
    have hfg : ((f * g : Circle ≃ₜ Circle) : C(Circle, Circle)) =
        (f : C(Circle, Circle)).comp (g : C(Circle, Circle)) := by
      ext z
      rfl
    simp [hfg]

/-- Definitional unfolding of `Homeomorph.circleOrientationHom` as a unit in `ℤˣ`. -/
theorem circleOrientationHom_def (h : Circle ≃ₜ Circle) :
    circleOrientationHom h = h.isUnit_circleDegree.unit :=
  Units.ext rfl

@[simp, grind =]
theorem val_circleOrientationHom (h : Circle ≃ₜ Circle) :
    (circleOrientationHom h : ℤ) = (h : C(Circle, Circle)).circleDegree :=
  (rfl)

@[simp]
theorem circleOrientationHom_refl :
    circleOrientationHom (Homeomorph.refl Circle) = 1 :=
  circleOrientationHom.map_one

@[simp]
theorem circleOrientationHom_trans (f g : Circle ≃ₜ Circle) :
    circleOrientationHom (f.trans g) = circleOrientationHom g * circleOrientationHom f :=
  circleOrientationHom.map_mul g f

@[simp]
theorem circleOrientationHom_symm (h : Circle ≃ₜ Circle) :
    circleOrientationHom h.symm = (circleOrientationHom h)⁻¹ :=
  circleOrientationHom.map_inv h

@[simp]
theorem circleOrientationHom_conjHomeomorph :
    circleOrientationHom Circle.conjHomeomorph = -1 := by
  ext
  simp

/-- Both orientation signs `+1` and `-1` in `ℤˣ` are realized by self-homeomorphisms of `Circle`
(`Homeomorph.refl Circle` and `Circle.conjHomeomorph`). -/
theorem circleOrientationHom_surjective : Function.Surjective circleOrientationHom := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨Homeomorph.refl Circle, circleOrientationHom_refl⟩
  · exact ⟨Circle.conjHomeomorph, circleOrientationHom_conjHomeomorph⟩

/-- Two self-homeomorphisms of `Circle` are homotopic as continuous maps if and only if they have
the same orientation sign in `ℤˣ`. -/
theorem homotopic_iff_circleOrientationHom_eq {h₁ h₂ : Circle ≃ₜ Circle} :
    (h₁ : C(Circle, Circle)).Homotopic (h₂ : C(Circle, Circle)) ↔
      circleOrientationHom h₁ = circleOrientationHom h₂ := by
  rw [ContinuousMap.homotopic_iff_circleDegree_eq, Units.ext_iff, val_circleOrientationHom,
    val_circleOrientationHom]

/-- Every continuous angle lift `F : ℝ → ℝ` of a circle self-homeomorphism `h : Circle ≃ₜ Circle`
is injective. -/
theorem injective_of_isCircleLift (h : Circle ≃ₜ Circle) {F : ℝ → ℝ}
    (hF : (h : C(Circle, Circle)).IsCircleLift F) : Function.Injective F := by
  obtain ⟨G, hG⟩ := (h.symm : C(Circle, Circle)).exists_isCircleLift
  have hGF : (ContinuousMap.id Circle).IsCircleLift (G ∘ F) := by
    refine ⟨hG.continuous.comp hF.continuous, fun t ↦ ?_⟩
    rw [Function.comp_apply, hG.exp_eq, hF.exp_eq]
    exact h.symm_apply_apply (Circle.exp t)
  obtain ⟨m, hm⟩ := hGF.exists_int_forall_eq_add ContinuousMap.isCircleLift_id
  intro x y hxy
  have hx := hm x
  have hy := hm y
  simp only [Function.comp_apply, id_eq] at hx hy
  rw [hxy] at hx
  linarith

/-- Every continuous angle lift `F : ℝ → ℝ` of a circle self-homeomorphism `h : Circle ≃ₜ Circle`
is either strictly monotone or strictly antitone. -/
theorem strictMono_or_strictAnti_of_isCircleLift (h : Circle ≃ₜ Circle) {F : ℝ → ℝ}
    (hF : (h : C(Circle, Circle)).IsCircleLift F) : StrictMono F ∨ StrictAnti F :=
  hF.continuous.strictMono_of_inj (h.injective_of_isCircleLift hF)

/-- A circle self-homeomorphism `h : Circle ≃ₜ Circle` is orientation-preserving
(`circleOrientationHom h = 1`) if and only if its continuous angle lift `F` is strictly
monotone. -/
theorem circleOrientationHom_eq_one_iff_strictMono (h : Circle ≃ₜ Circle) {F : ℝ → ℝ}
    (hF : (h : C(Circle, Circle)).IsCircleLift F) :
    circleOrientationHom h = 1 ↔ StrictMono F := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hper := hF.add_two_pi 0
  rw [zero_add] at hper
  constructor
  · intro horient
    have hd : (h : C(Circle, Circle)).circleDegree = 1 := by
      simpa using congrArg Units.val horient
    rcases h.strictMono_or_strictAnti_of_isCircleLift hF with hm | ha
    · exact hm
    · have hlt : F (2 * π) < F 0 := ha hp
      rw [hd, Int.cast_one, one_mul] at hper
      linarith
  · intro hm
    have hgt : F 0 < F (2 * π) := hm hp
    ext
    simp only [val_circleOrientationHom, Units.val_one]
    rcases h.circleDegree_eq_one_or_neg_one with hd | hd
    · exact hd
    · rw [hd, Int.cast_neg, Int.cast_one, neg_one_mul] at hper
      linarith

/-- A circle self-homeomorphism `h : Circle ≃ₜ Circle` is orientation-reversing
(`circleOrientationHom h = -1`) if and only if its continuous angle lift `F` is strictly
antitone. -/
theorem circleOrientationHom_eq_neg_one_iff_strictAnti (h : Circle ≃ₜ Circle) {F : ℝ → ℝ}
    (hF : (h : C(Circle, Circle)).IsCircleLift F) :
    circleOrientationHom h = -1 ↔ StrictAnti F := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hper := hF.add_two_pi 0
  rw [zero_add] at hper
  constructor
  · intro horient
    have hd : (h : C(Circle, Circle)).circleDegree = -1 := by
      simpa using congrArg Units.val horient
    rcases h.strictMono_or_strictAnti_of_isCircleLift hF with hm | ha
    · have hgt : F 0 < F (2 * π) := hm hp
      rw [hd, Int.cast_neg, Int.cast_one, neg_one_mul] at hper
      linarith
    · exact ha
  · intro ha
    have hlt : F (2 * π) < F 0 := ha hp
    ext
    simp only [val_circleOrientationHom, Units.val_neg, Units.val_one]
    rcases h.circleDegree_eq_one_or_neg_one with hd | hd
    · rw [hd, Int.cast_one, one_mul] at hper
      linarith
    · exact hd

end Homeomorph

end
