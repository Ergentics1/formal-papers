/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Local Elliptic Conductors, Ordinary Inertia, and Inertia Image Arguments

This module formalizes local reduction types grounded in Tate's algorithm (`TauCeti.ReductionSymbol`
and `WeierstrassCurve.reductionSymbol`), tame elliptic conductor exponents and their comparison with
`WeierstrassCurve.algorithmicOggExponent`, representation-theoretic tame Artin conductor exponents
$\dim_k(V / V^I)$ via `Representation.invariants`, Kraus's signed conductor defect, Serre's tame
local conductor exponent on Kodaira symbols (proved to agree with cyclic
$\mathrm{SL}_2(\mathbb{F}_\ell)$ tame inertia actions across all Kodaira types), upper-triangular
inertia representations, ordinary characteristic-$p$ order and quotient laws, and inertia image
cardinality non-isomorphism arguments, all under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.EllipticGaloisRep.ReductionType`, `ReductionType.ofReductionSymbol`,
  `ReductionType.ofCurve`, `tameEllipticConductorExp`,
  `tameEllipticConductorExp_ofCurve_le_algorithmicOggExponent`
- `PaperLib.EllipticGaloisRep.toRepresentation`, `tameArtinConductorExp`,
  `tameArtinConductorExp_eq_zero_iff`, `tameArtinConductorExp_eq_two_of_det_one_trace_ne_two`,
  `tameArtinConductorExp_eq_one_of_zpowers_det_one_trace_eq_two`, `krausConductorDefect`,
  `krausConductorDefect_eq_zero_iff`, `curveConductorDefect`
- `PaperLib.EllipticGaloisRep.serreConductorExp`, `serreConductorExp_eq_two_of_additive`,
  `serreConductorExp_eq_zero_iff`, `prime_dvd_mul_add_prime_mul_iff`,
  `serreConductorExp_I_mul_add_prime`, `curveSerreConductorExp`,
  `curveSerreConductorExp_le_algorithmicOggExponent`
- `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep`, `upperTriangularTransvection`,
  `IsUpperTriangularInertiaRep.kerCharHom`,
  `IsUpperTriangularInertiaRep.orderOf_eq_prime_of_char_eq_one`,
  `IsUpperTriangularInertiaRep.prime_dvd_natCard_range_of_nonsplit`,
  `IsUpperTriangularInertiaRep.one_lt_card_quotient_of_ker_le`
- `PaperLib.EllipticGaloisRep.inertiaRangeMulEquiv`, `inertia_range_natCard_eq`,
  `not_isomorphic_of_inertia_dvd_of_not_dvd`, `not_isomorphic_of_inertia_prime_dvd_of_dvd_24`,
  `not_isomorphic_of_ordinary_nonsplit_of_dvd_24`

## References

- J.-P. Serre, *Sur les représentations modulaires de degré 2 de $\mathrm{Gal}(\bar{\mathbb{Q}}/
  \mathbb{Q})$*, Duke Math. J. 54 (1987), no. 1, 179–230. DOI: `10.1215/s0012-7094-87-05413-5`.
- A. Kraus, *Sur le défaut de semi-stabilité des courbes elliptiques à réduction additive*,
  Manuscripta Math. 69 (1990), no. 4, 353–385.
- N. Freitas, B. V. Le Hung, and S. Siksek, *Elliptic curves over real quadratic fields are
  modular*, Invent. Math. 201 (2015), no. 1, 159–206. DOI: `10.1007/s00222-014-0550-z`.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, GTM 106, Springer, 2009.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, Springer, 2005.
-/

public section

namespace PaperLib.EllipticGaloisRep

section ReductionAndConductor

/-- Local reduction type of an elliptic curve at a non-archimedean place. -/
inductive ReductionType : Type
  /-- Good reduction of the elliptic curve at the non-archimedean place. -/
  | good : ReductionType
  /-- Multiplicative (split or non-split) reduction of the elliptic curve at the place. -/
  | multiplicative : ReductionType
  /-- Additive (potentially good or potentially multiplicative) reduction at the place. -/
  | additive : ReductionType
  deriving DecidableEq

/-- Default local reduction type (`PaperLib.EllipticGaloisRep.ReductionType.good`). -/
instance instInhabitedReductionType : Inhabited ReductionType := ⟨.good⟩

/-- There are at least two distinct local reduction types (`.good` and `.multiplicative`). -/
instance instNontrivialReductionType : Nontrivial ReductionType :=
  ⟨⟨.good, .multiplicative, nofun⟩⟩

/-- Coarse local reduction type extracted from a Kodaira reduction symbol
`TauCeti.ReductionSymbol`: `I 0` is good, `I (n + 1)` is multiplicative, and all other symbols are
additive. -/
@[expose]
def ReductionType.ofReductionSymbol (s : TauCeti.ReductionSymbol) : ReductionType :=
  match s with
  | .I 0 => .good
  | .I (_ + 1) => .multiplicative
  | .II | .III | .IV | .IStar _ | .IVStar | .IIIStar | .IIStar => .additive

/-- `ReductionType.ofReductionSymbol s = .good` if and only if `s = .I 0`. -/
theorem ReductionType.ofReductionSymbol_eq_good_iff (s : TauCeti.ReductionSymbol) :
    ReductionType.ofReductionSymbol s = .good ↔ s = .I 0 := by
  cases s with
  | I n => cases n <;> simp [ofReductionSymbol]
  | _ => simp [ofReductionSymbol]

/-- `ReductionType.ofReductionSymbol s = .multiplicative` iff `s = .I (n + 1)` for some `n`. -/
theorem ReductionType.ofReductionSymbol_eq_multiplicative_iff (s : TauCeti.ReductionSymbol) :
    ReductionType.ofReductionSymbol s = .multiplicative ↔ ∃ n, s = .I (n + 1) := by
  cases s with
  | I n => cases n <;> simp [ofReductionSymbol]
  | _ => simp [ofReductionSymbol]

/-- `ReductionType.ofReductionSymbol s = .additive` iff `s ≠ .I n` for all `n`. -/
theorem ReductionType.ofReductionSymbol_eq_additive_iff (s : TauCeti.ReductionSymbol) :
    ReductionType.ofReductionSymbol s = .additive ↔ ∀ n, s ≠ .I n := by
  cases s with
  | I n => cases n <;> simp [ofReductionSymbol]
  | _ => simp [ofReductionSymbol]

/-- Tame local conductor exponent: $0$ (good), $1$ (multiplicative), $2$ (additive). -/
@[expose]
def tameEllipticConductorExp (red : ReductionType) : ℕ :=
  match red with | .good => 0 | .multiplicative => 1 | .additive => 2

/-- Definitional unfolding of `PaperLib.EllipticGaloisRep.tameEllipticConductorExp`. -/
theorem tameEllipticConductorExp_def (red : ReductionType) :
    tameEllipticConductorExp red =
      match red with | .good => 0 | .multiplicative => 1 | .additive => 2 := rfl

/-- At good reduction, the tame elliptic conductor exponent is $0$. -/
@[simp, grind =] lemma tameEllipticConductorExp_good : tameEllipticConductorExp .good = 0 := rfl

/-- At multiplicative reduction, the tame elliptic conductor exponent is $1$. -/
@[simp, grind =]
lemma tameEllipticConductorExp_multiplicative : tameEllipticConductorExp .multiplicative = 1 := rfl

/-- At additive reduction, the tame elliptic conductor exponent is $2$. -/
@[simp, grind =]
lemma tameEllipticConductorExp_additive : tameEllipticConductorExp .additive = 2 := rfl

/-- The tame elliptic conductor exponent is at most $2$. -/
theorem tameEllipticConductorExp_le_two (red : ReductionType) :
    tameEllipticConductorExp red ≤ 2 := by cases red <;> decide

/-- The tame elliptic conductor exponent vanishes if and only if the reduction is good. -/
theorem tameEllipticConductorExp_eq_zero_iff (red : ReductionType) :
    tameEllipticConductorExp red = 0 ↔ red = .good := by cases red <;> decide

/-- View $\rho : I \to \mathrm{GL}_2(R)$ as a linear representation of $I$ on $R^2$ via left
matrix-vector multiplication. -/
@[expose]
def toRepresentation {I R : Type*} [Group I] [CommRing R]
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R) : Representation R I (Fin 2 → R) where
  toFun g :=
    { toFun := (ρ g).1.mulVec
      map_add' := Matrix.mulVec_add (ρ g).1
      map_smul' := fun r v ↦ Matrix.mulVec_smul (ρ g).1 r v }
  map_one' := LinearMap.ext fun v ↦ by simp
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec]

/-- Evaluating `toRepresentation ρ` at `g` and `v` multiplies `v` on the left by `ρ g`. -/
@[simp, grind =]
lemma toRepresentation_apply {I R : Type*} [Group I] [CommRing R]
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R) (g : I) (v : Fin 2 → R) :
    toRepresentation ρ g v = (ρ g).1.mulVec v := rfl

/-- Membership characterization for `(toRepresentation ρ).invariants`. -/
theorem mem_invariants_toRepresentation_iff {I R : Type*} [Group I] [CommRing R]
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R) (v : Fin 2 → R) :
    v ∈ (toRepresentation ρ).invariants ↔ ∀ g : I, (ρ g).1.mulVec v = v := Iff.rfl

/-- Tame Artin conductor exponent $\mathrm{codim}_k(V^I) = \dim_k(V / V^I)$ of a linear
representation $\rho : I \to \mathrm{Aut}_k(V)$ over a field $k$. -/
@[expose]
noncomputable def tameArtinConductorExp {I k V : Type*} [Group I] [Field k]
    [AddCommGroup V] [Module k V] (ρ : Representation k I V) : ℕ :=
  Module.finrank k (V ⧸ ρ.invariants)

/-- Definitional unfolding of `PaperLib.EllipticGaloisRep.tameArtinConductorExp`. -/
theorem tameArtinConductorExp_def {I k V : Type*} [Group I] [Field k]
    [AddCommGroup V] [Module k V] (ρ : Representation k I V) :
    tameArtinConductorExp ρ = Module.finrank k (V ⧸ ρ.invariants) := rfl

/-- Exact rank-nullity identity $\mathrm{codim}_k(V^I) + \dim_k(V^I) = \dim_k(V)$. -/
theorem tameArtinConductorExp_add_finrank_invariants {I k V : Type*} [Group I] [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (ρ : Representation k I V) :
    tameArtinConductorExp ρ + Module.finrank k ρ.invariants = Module.finrank k V :=
  Submodule.finrank_quotient_add_finrank ρ.invariants

/-- For any finite-dimensional representation $\rho$, `tameArtinConductorExp ρ` is at most
`Module.finrank k V`. -/
theorem tameArtinConductorExp_le_finrank {I k V : Type*} [Group I] [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (ρ : Representation k I V) :
    tameArtinConductorExp ρ ≤ Module.finrank k V := by
  have h := tameArtinConductorExp_add_finrank_invariants ρ; omega

/-- The tame Artin conductor exponent vanishes iff the inertia action is trivial (unramified). -/
theorem tameArtinConductorExp_eq_zero_iff {I k V : Type*} [Group I] [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (ρ : Representation k I V) :
    tameArtinConductorExp ρ = 0 ↔ ∀ g : I, ρ g = LinearMap.id := by
  rw [tameArtinConductorExp_def, Module.finrank_eq_zero_iff_of_free,
    Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun h g ↦ LinearMap.ext fun _ ↦ h trivial g,
    fun h v _ g ↦ congrArg (fun f : V →ₗ[k] V ↦ f v) (h g)⟩

/-- Any $I$-equivariant linear isomorphism preserves the tame Artin conductor exponent. -/
theorem tameArtinConductorExp_congr {I k V W : Type*} [Group I] [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    {ρ₁ : Representation k I V} {ρ₂ : Representation k I W} (e : V ≃ₗ[k] W)
    (he : ∀ (g : I) (v : V), e (ρ₁ g v) = ρ₂ g (e v)) :
    tameArtinConductorExp ρ₁ = tameArtinConductorExp ρ₂ := by
  have hmap : ρ₁.invariants.map e.toLinearMap = ρ₂.invariants := by
    ext w; simp only [Submodule.mem_map, Representation.mem_invariants, LinearEquiv.coe_coe]
    refine ⟨by rintro ⟨v, hv, rfl⟩ g; rw [← he g v, hv g], fun hw ↦
      ⟨e.symm w, fun g ↦ e.injective (by rw [he g (e.symm w), e.apply_symm_apply, hw g]),
        e.apply_symm_apply w⟩⟩
  have hinv : Module.finrank k ρ₁.invariants = Module.finrank k ρ₂.invariants := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective ρ₁.invariants).finrank_eq
  have h1 := tameArtinConductorExp_add_finrank_invariants ρ₁
  have h2 := tameArtinConductorExp_add_finrank_invariants ρ₂
  have hdim := e.finrank_eq; omega

/-- Determinant identity $\det(A - I_2) = \det(A) - \mathrm{tr}(A) + 1$ for $2\times 2$ matrices. -/
theorem det_sub_one_fin_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A - 1).det = A.det - A.trace + 1 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
  ring

section TwoDimInertia

variable {I k : Type*} [Group I] [Field k]

/-- The tame Artin conductor exponent of $\rho : I \to \mathrm{GL}_2(k)$ is at most $2$. -/
theorem tameArtinConductorExp_toRepresentation_le_two
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    tameArtinConductorExp (toRepresentation ρ) ≤ 2 := by
  simpa using tameArtinConductorExp_le_finrank (toRepresentation ρ)

/-- For $\rho : I \to \mathrm{GL}_2(k)$, `tameArtinConductorExp (toRepresentation ρ) = 0` iff
$\rho(g) = 1$ for all $g \in I$. -/
theorem tameArtinConductorExp_toRepresentation_eq_zero_iff
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    tameArtinConductorExp (toRepresentation ρ) = 0 ↔ ∀ g : I, ρ g = 1 := by
  rw [tameArtinConductorExp_eq_zero_iff]
  refine ⟨fun h g ↦ Units.ext (Matrix.ext fun i j ↦ ?_),
    fun h g ↦ LinearMap.ext fun v ↦ by simp [toRepresentation_apply, h g]⟩
  have hgj := congrArg (fun f : (Fin 2 → k) →ₗ[k] (Fin 2 → k) ↦ f (Pi.single j 1) i) (h g)
  simpa [toRepresentation_apply, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply,
    eq_comm] using hgj

/-- For $\rho : I \to \mathrm{GL}_2(k)$, `tameArtinConductorExp (toRepresentation ρ) = 1` iff
$\dim_k((k^2)^I) = 1$. -/
theorem tameArtinConductorExp_toRepresentation_eq_one_iff
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    tameArtinConductorExp (toRepresentation ρ) = 1 ↔
      Module.finrank k (toRepresentation ρ).invariants = 1 := by
  have h := tameArtinConductorExp_add_finrank_invariants (toRepresentation ρ)
  have hdim : Module.finrank k (Fin 2 → k) = 2 := by simp
  omega

/-- For $\rho : I \to \mathrm{GL}_2(k)$, `tameArtinConductorExp (toRepresentation ρ) = 2` iff
$(k^2)^I = 0$. -/
theorem tameArtinConductorExp_toRepresentation_eq_two_iff
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    tameArtinConductorExp (toRepresentation ρ) = 2 ↔
      (toRepresentation ρ).invariants = ⊥ := by
  have h := tameArtinConductorExp_add_finrank_invariants (toRepresentation ρ)
  have hdim : Module.finrank k (Fin 2 → k) = 2 := by simp
  rw [show tameArtinConductorExp (toRepresentation ρ) = 2 ↔
      Module.finrank k (toRepresentation ρ).invariants = 0 by omega,
    Module.finrank_eq_zero_iff_of_free, Submodule.subsingleton_iff_eq_bot]

/-- If some $g \in I$ acts with $\det(\rho(g)) = 1$ and $\mathrm{tr}(\rho(g)) \ne 2$, then
$(k^2)^I = 0$. -/
theorem invariants_toRepresentation_eq_bot_of_det_one_trace_ne_two
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k)
    (h : ∃ g : I, (ρ g).1.det = 1 ∧ (ρ g).1.trace ≠ 2) :
    (toRepresentation ρ).invariants = ⊥ := by
  obtain ⟨g, hdet, htr⟩ := h
  rw [eq_bot_iff]; intro v hv
  have hdet' : ((ρ g).1 - 1).det ≠ 0 := by
    rw [det_sub_one_fin_two, hdet]; intro h0; apply htr; linear_combination -h0
  have hinj : Function.Injective ((ρ g).1 - 1).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet'))
  have hgv : (ρ g).1.mulVec v = v := hv g
  exact hinj (by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hgv, sub_self, Matrix.mulVec_zero])

/-- If some $g \in I$ acts with $\det(\rho(g)) = 1$ and $\mathrm{tr}(\rho(g)) \ne 2$, then the
tame Artin conductor exponent equals $2$. -/
theorem tameArtinConductorExp_eq_two_of_det_one_trace_ne_two
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k)
    (h : ∃ g : I, (ρ g).1.det = 1 ∧ (ρ g).1.trace ≠ 2) :
    tameArtinConductorExp (toRepresentation ρ) = 2 :=
  (tameArtinConductorExp_toRepresentation_eq_two_iff ρ).mpr
    (invariants_toRepresentation_eq_bot_of_det_one_trace_ne_two ρ h)

private lemma mem_invariants_of_zpowers_eq
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k} {A : Matrix.GeneralLinearGroup (Fin 2) k}
    (hgen : ∀ g : I, ρ g ∈ Subgroup.zpowers A) (hmem : ∃ g : I, ρ g = A) (v : Fin 2 → k) :
    v ∈ (toRepresentation ρ).invariants ↔ A.1.mulVec v = v := by
  refine ⟨fun hv ↦ by obtain ⟨g, hg⟩ := hmem; simpa [hg] using hv g, fun hv g ↦ ?_⟩
  obtain ⟨n, hn⟩ := hgen g
  have hpow : ∀ m : ℕ, (A ^ m).1.mulVec v = v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, hv]
  have hinv : (A⁻¹).1.mulVec v = v := by
    calc (A⁻¹).1.mulVec v = (A⁻¹).1.mulVec (A.1.mulVec v) := by rw [hv]
      _ = ((A⁻¹ * A).1).mulVec v := by rw [Units.val_mul, Matrix.mulVec_mulVec]
      _ = v := by simp
  have hzpow : ∀ m : ℤ, (A ^ m).1.mulVec v = v := fun m ↦ by
    cases m with
    | ofNat m => simpa using hpow m
    | negSucc m =>
      rw [zpow_negSucc]
      induction m with
      | zero => simpa using hinv
      | succ m ih =>
        rw [show (A ^ (m + 2))⁻¹ = A⁻¹ * (A ^ (m + 1))⁻¹ by rw [pow_succ, mul_inv_rev],
          Units.val_mul, ← Matrix.mulVec_mulVec, ih, hinv]
  simpa [hn] using hzpow n

/-- If a cyclic inertia representation $\rho : I \to \mathrm{GL}_2(k)$ is generated by
$A \in \mathrm{SL}_2(k)$ with $\mathrm{tr}(A) = 2$ and $A \ne 1$, then its tame Artin conductor
exponent equals $1$. -/
theorem tameArtinConductorExp_eq_one_of_zpowers_det_one_trace_eq_two
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) {A : Matrix.GeneralLinearGroup (Fin 2) k}
    (hgen : ∀ g : I, ρ g ∈ Subgroup.zpowers A) (hmem : ∃ g : I, ρ g = A)
    (hdet : A.1.det = 1) (htr : A.1.trace = 2) (hne : A ≠ 1) :
    tameArtinConductorExp (toRepresentation ρ) = 1 := by
  have hle := tameArtinConductorExp_toRepresentation_le_two ρ
  have hne0 : tameArtinConductorExp (toRepresentation ρ) ≠ 0 := fun h0 ↦ by
    obtain ⟨g, hg⟩ := hmem
    exact hne (hg.symm.trans ((tameArtinConductorExp_toRepresentation_eq_zero_iff ρ).mp h0 g))
  have hne2 : tameArtinConductorExp (toRepresentation ρ) ≠ 2 := fun h2 ↦ by
    have hbot := (tameArtinConductorExp_toRepresentation_eq_two_iff ρ).mp h2
    have hnotinj : ¬ Function.Injective (A.1 - 1).mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        not_not, det_sub_one_fin_two, hdet, htr]; ring
    have hex : ∃ v : Fin 2 → k, v ≠ 0 ∧ (A.1 - 1).mulVec v = 0 := by
      by_contra hall; push Not at hall
      refine hnotinj fun u w huw ↦ by_contra fun hneuw ↦
        hall (u - w) (sub_ne_zero.mpr hneuw) (by rw [Matrix.mulVec_sub, huw, sub_self])
    obtain ⟨v, hv0, hAv⟩ := hex
    have hfix : A.1.mulVec v = v := by
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hAv
    have hmemv := (mem_invariants_of_zpowers_eq hgen hmem v).mpr hfix
    rw [hbot, Submodule.mem_bot] at hmemv; exact hv0 hmemv
  omega

/-- Signed tame Kraus conductor defect $\delta_{\mathrm{Kr}}(\mathrm{red}, \rho) =
f_{\mathrm{ell}}(\mathrm{red}) - f_{\mathrm{Artin}}(\rho) \in \mathbb{Z}$. -/
@[expose]
noncomputable def krausConductorDefect
    (red : ReductionType) (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) : ℤ :=
  (tameEllipticConductorExp red : ℤ) - (tameArtinConductorExp (toRepresentation ρ) : ℤ)

/-- Definitional unfolding of `PaperLib.EllipticGaloisRep.krausConductorDefect`. -/
theorem krausConductorDefect_def
    (red : ReductionType) (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    krausConductorDefect red ρ =
      (tameEllipticConductorExp red : ℤ) - (tameArtinConductorExp (toRepresentation ρ) : ℤ) := rfl

/-- For good reduction, `krausConductorDefect .good ρ = -f_Artin(ρ)`. -/
@[simp, grind =]
lemma krausConductorDefect_good (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    krausConductorDefect .good ρ = -(tameArtinConductorExp (toRepresentation ρ) : ℤ) := by
  simp [krausConductorDefect_def]

/-- For multiplicative reduction, `krausConductorDefect .multiplicative ρ = 1 - f_Artin(ρ)`. -/
@[simp, grind =]
lemma krausConductorDefect_multiplicative (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    krausConductorDefect .multiplicative ρ =
      1 - (tameArtinConductorExp (toRepresentation ρ) : ℤ) := rfl

/-- For additive reduction, `krausConductorDefect .additive ρ = 2 - f_Artin(ρ)`. -/
@[simp, grind =]
lemma krausConductorDefect_additive (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    krausConductorDefect .additive ρ =
      2 - (tameArtinConductorExp (toRepresentation ρ) : ℤ) := rfl

/-- Integer decomposition $f_{\mathrm{ell}} = f_{\mathrm{Artin}} + \delta_{\mathrm{Kr}}$. -/
theorem tameEllipticConductorExp_eq_artin_add_defect
    (red : ReductionType) (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    (tameEllipticConductorExp red : ℤ) =
      (tameArtinConductorExp (toRepresentation ρ) : ℤ) + krausConductorDefect red ρ := by
  simp only [krausConductorDefect_def]; omega

/-- For every reduction type `red` and $\rho : I \to \mathrm{GL}_2(k)$,
`krausConductorDefect red ρ ≤ 2`. -/
theorem krausConductorDefect_le_two
    (red : ReductionType) (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    krausConductorDefect red ρ ≤ 2 := by
  have h1 := tameEllipticConductorExp_le_two red; simp only [krausConductorDefect_def]; omega

/-- For additive reduction, `0 ≤ krausConductorDefect .additive ρ`. -/
theorem krausConductorDefect_additive_nonneg (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    0 ≤ krausConductorDefect .additive ρ := by
  have h := tameArtinConductorExp_toRepresentation_le_two ρ
  simp only [krausConductorDefect_additive]; omega

/-- For multiplicative reduction, `krausConductorDefect .multiplicative ρ = 1` iff $\rho$ is
unramified ($\forall g, \rho(g) = 1$). -/
theorem krausConductorDefect_multiplicative_eq_one_iff
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    krausConductorDefect .multiplicative ρ = 1 ↔ ∀ g : I, ρ g = 1 := by
  rw [krausConductorDefect_multiplicative,
    ← tameArtinConductorExp_toRepresentation_eq_zero_iff ρ]; omega

/-- For multiplicative reduction, `krausConductorDefect .multiplicative ρ = 0` iff
$\dim_k((k^2)^I) = 1$. -/
theorem krausConductorDefect_multiplicative_eq_zero_iff
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    krausConductorDefect .multiplicative ρ = 0 ↔
      Module.finrank k (toRepresentation ρ).invariants = 1 := by
  rw [krausConductorDefect_multiplicative,
    ← tameArtinConductorExp_toRepresentation_eq_one_iff ρ]; omega

/-- Vanishing characterization for `krausConductorDefect`. -/
theorem krausConductorDefect_eq_zero_iff
    (red : ReductionType) (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    krausConductorDefect red ρ = 0 ↔
      (red = .good ∧ ∀ g : I, ρ g = 1) ∨
        (red = .multiplicative ∧ Module.finrank k (toRepresentation ρ).invariants = 1) ∨
        (red = .additive ∧ (toRepresentation ρ).invariants = ⊥) := by
  cases red with
  | good =>
    simp only [krausConductorDefect_good, reduceCtorEq, false_and, true_and, or_false]
    rw [← tameArtinConductorExp_toRepresentation_eq_zero_iff ρ]; omega
  | multiplicative =>
    simp only [krausConductorDefect_multiplicative, reduceCtorEq, false_and, true_and, or_false,
      false_or]
    rw [← tameArtinConductorExp_toRepresentation_eq_one_iff ρ]; omega
  | additive =>
    simp only [krausConductorDefect_additive, reduceCtorEq, false_and, true_and, false_or]
    rw [← tameArtinConductorExp_toRepresentation_eq_two_iff ρ]; omega

end TwoDimInertia

/-- No matrix $M \in \mathrm{SL}_2(\mathbb{Z})$ with $\mathrm{tr}(M) = -1$ (Kodaira
$\mathrm{IV}/\mathrm{IV}^*$) reduces to the identity modulo $3$. -/
theorem map_ne_one_zmod_three_of_det_one_trace_neg_one (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = 1) (htr : M.trace = -1) :
    M.map (Int.castRingHom (ZMod 3)) ≠ 1 := by
  intro h1
  have he : ∀ i j : Fin 2, (M i j : ZMod 3) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j :=
    fun i j ↦ congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod 3) ↦ X i j) h1
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 0 0 - 1) 3).mp
    (by simpa [sub_eq_zero] using he 0 0)
  obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 1 1 - 1) 3).mp
    (by simpa [sub_eq_zero] using he 1 1)
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 0 1) 3).mp (by simpa using he 0 1)
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 1 0) 3).mp (by simpa using he 1 0)
  rw [Matrix.trace_fin_two] at htr; rw [Matrix.det_fin_two] at hdet
  have ha' : M 0 0 = 1 + 3 * a := by omega
  have hd' : M 1 1 = 1 + 3 * d := by omega
  rw [ha', hd'] at htr; rw [ha', hd', hb, hc] at hdet
  have had : a + d = -1 := by omega
  have h9 : 9 * (a * d - b * c) = 3 := by linear_combination hdet - 3 * had
  omega

/-- No matrix $M \in M_2(\mathbb{Z})$ with $M^2 = -I_2$ (Kodaira $\mathrm{III}/\mathrm{III}^*$)
reduces to the identity modulo $2$. -/
theorem map_ne_one_zmod_two_of_sq_eq_neg_one (M : Matrix (Fin 2) (Fin 2) ℤ) (hsq : M * M = -1) :
    M.map (Int.castRingHom (ZMod 2)) ≠ 1 := by
  intro h1
  have he : ∀ i j : Fin 2, (M i j : ZMod 2) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j :=
    fun i j ↦ congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ X i j) h1
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 0 0 - 1) 2).mp
    (by simpa [sub_eq_zero] using he 0 0)
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 0 1) 2).mp (by simpa using he 0 1)
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 1 0) 2).mp (by simpa using he 1 0)
  have hsq00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X 0 0) hsq
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply_eq] at hsq00
  have ha' : M 0 0 = 1 + 2 * a := by omega
  rw [ha', hb, hc] at hsq00
  have h4 : 4 * (a + a * a + b * c) = -2 := by linear_combination hsq00
  omega

/-- Serre's tame local conductor exponent $n_q(\bar{\rho}_{E, \ell})$ at residue characteristic
$q \ge 5$, $q \ne \ell$ ($\ell$ prime), from Kodaira symbol `s : TauCeti.ReductionSymbol`:
`I n` gives $0$ if $\ell \mid n$ else $1$; `IStar n` gives $0$ ($\ell = 2, 2 \mid n$), $1$
($\ell = 2, 2 \nmid n$), else $2$; `III`/`IIIStar` gives $1$ iff $\ell = 2$ else $2$;
`IV`/`IVStar` gives $1$ iff $\ell = 3$ else $2$; `II`/`IIStar` gives $2$. -/
@[expose]
def serreConductorExp (s : TauCeti.ReductionSymbol) (ell : ℕ) : ℕ :=
  match s with
  | .I n => if ell ∣ n then 0 else 1
  | .II | .IIStar => 2
  | .III | .IIIStar => if ell = 2 then 1 else 2
  | .IV | .IVStar => if ell = 3 then 1 else 2
  | .IStar n => if ell = 2 then (if 2 ∣ n then 0 else 1) else 2

/-- Definitional unfolding of `PaperLib.EllipticGaloisRep.serreConductorExp`. -/
theorem serreConductorExp_def (s : TauCeti.ReductionSymbol) (ell : ℕ) :
    serreConductorExp s ell =
      match s with
      | .I n => if ell ∣ n then 0 else 1
      | .II | .IIStar => 2
      | .III | .IIIStar => if ell = 2 then 1 else 2
      | .IV | .IVStar => if ell = 3 then 1 else 2
      | .IStar n => if ell = 2 then (if 2 ∣ n then 0 else 1) else 2 := rfl

/-- At `I 0` (good reduction), `serreConductorExp (.I 0) ell = 0`. -/
lemma serreConductorExp_I_zero (ell : ℕ) : serreConductorExp (.I 0) ell = 0 := by
  simp [serreConductorExp_def]

/-- At `I n`, `serreConductorExp (.I n) ell = if ell ∣ n then 0 else 1`. -/
@[simp, grind =]
lemma serreConductorExp_I (n ell : ℕ) :
    serreConductorExp (.I n) ell = if ell ∣ n then 0 else 1 := rfl

/-- At `IStar n`, `serreConductorExp (.IStar n) ell` is $0$ ($\ell = 2, 2 \mid n$), $1$
($\ell = 2, 2 \nmid n$), or $2$ ($\ell \ne 2$). -/
@[simp, grind =]
lemma serreConductorExp_IStar (n ell : ℕ) :
    serreConductorExp (.IStar n) ell = if ell = 2 then (if 2 ∣ n then 0 else 1) else 2 := rfl

/-- Serre's tame local conductor exponent never exceeds `tameEllipticConductorExp`. -/
theorem serreConductorExp_le_tameEllipticConductorExp (s : TauCeti.ReductionSymbol) (ell : ℕ) :
    serreConductorExp s ell ≤ tameEllipticConductorExp (ReductionType.ofReductionSymbol s) := by
  cases s with
  | I n => cases n with
    | zero => simp
    | succ n =>
      simp only [serreConductorExp_I, ReductionType.ofReductionSymbol,
        tameEllipticConductorExp_multiplicative]; split_ifs <;> decide
  | II | IIStar => simp [serreConductorExp_def, ReductionType.ofReductionSymbol]
  | III | IIIStar | IV | IVStar | IStar _ =>
    simp only [serreConductorExp_def, ReductionType.ofReductionSymbol,
      tameEllipticConductorExp_additive]; split_ifs <;> decide

/-- For any Kodaira symbol `s` and $\ell \in \mathbb{N}$, `serreConductorExp s ell ≤ 2`. -/
theorem serreConductorExp_le_two (s : TauCeti.ReductionSymbol) (ell : ℕ) :
    serreConductorExp s ell ≤ 2 :=
  (serreConductorExp_le_tameEllipticConductorExp s ell).trans (tameEllipticConductorExp_le_two _)

/-- For every $\ell \notin \{2, 3\}$ (in particular every prime $\ell \ge 5$), `serreConductorExp`
at every additive Kodaira symbol equals $2$. -/
theorem serreConductorExp_eq_two_of_additive {s : TauCeti.ReductionSymbol} {ell : ℕ}
    (hadd : ReductionType.ofReductionSymbol s = .additive) (h2 : ell ≠ 2) (h3 : ell ≠ 3) :
    serreConductorExp s ell = 2 := by
  cases s with
  | I n => cases n <;> simp [ReductionType.ofReductionSymbol] at hadd
  | II | IIStar => rfl
  | III | IIIStar => simp [serreConductorExp_def, h2]
  | IV | IVStar => simp [serreConductorExp_def, h3]
  | IStar n => simp [serreConductorExp_IStar, h2]

/-- Exact vanishing characterization: `serreConductorExp s ell = 0` iff `s = .I n` with
$\ell \mid n$, or $\ell = 2$ and `s = .IStar n` with $2 \mid n$. -/
theorem serreConductorExp_eq_zero_iff (s : TauCeti.ReductionSymbol) (ell : ℕ) :
    serreConductorExp s ell = 0 ↔
      (∃ n, s = .I n ∧ ell ∣ n) ∨ (ell = 2 ∧ ∃ n, s = .IStar n ∧ 2 ∣ n) := by
  cases s with
  | I n =>
    simp only [serreConductorExp_I, TauCeti.ReductionSymbol.I.injEq, reduceCtorEq, false_and,
      exists_false, and_false, or_false, exists_eq_left', ite_eq_left_iff, one_ne_zero, imp_false,
      Decidable.not_not]
  | IStar n =>
    simp only [serreConductorExp_IStar, reduceCtorEq, false_and, exists_false, false_or,
      TauCeti.ReductionSymbol.IStar.injEq, exists_eq_left']
    by_cases h2 : ell = 2 <;> by_cases hn : 2 ∣ n <;> simp [h2, hn]
  | II | IIStar => simp [serreConductorExp_def]
  | III | IIIStar | IV | IVStar =>
    simp only [serreConductorExp_def, reduceCtorEq, false_and, exists_false, and_false, or_self,
      iff_false]
    split_ifs <;> decide

/-- For $\ell \ne 2$, `serreConductorExp s ell = 0` iff `s = .I n` with $\ell \mid n$. -/
theorem serreConductorExp_eq_zero_iff_of_ne_two (s : TauCeti.ReductionSymbol) {ell : ℕ}
    (h2 : ell ≠ 2) :
    serreConductorExp s ell = 0 ↔ ∃ n, s = .I n ∧ ell ∣ n := by
  rw [serreConductorExp_eq_zero_iff]; simp [h2]

/-- Whenever $0 < m < \ell$, `serreConductorExp (.I m) ell = 1`. -/
theorem serreConductorExp_I_of_pos_of_lt {ell m : ℕ} (hm : 0 < m) (hml : m < ell) :
    serreConductorExp (.I m) ell = 1 := by
  simp only [serreConductorExp_I, ite_eq_right_iff]
  exact fun hdvd ↦ absurd (Nat.le_of_dvd hm hdvd) (not_le_of_gt hml)

/-- For any prime $p$ and $a, r, k \in \mathbb{N}$ with $p \nmid a$,
$p \mid a r + p k \iff p \mid r$. -/
theorem prime_dvd_mul_add_prime_mul_iff {p a r k : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) :
    p ∣ a * r + p * k ↔ p ∣ r := by
  rw [Nat.dvd_add_left (dvd_mul_right p k)]
  exact ⟨fun h ↦ (hp.dvd_mul.mp h).resolve_left hpa, fun h ↦ dvd_mul_of_dvd_right h a⟩

/-- For any prime $p$ and $a, r, k \in \mathbb{N}$ with $p \nmid a$,
`serreConductorExp (.I (a * r + p * k)) p = if p ∣ r then 0 else 1`. -/
theorem serreConductorExp_I_mul_add_prime {p a r k : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) :
    serreConductorExp (.I (a * r + p * k)) p = if p ∣ r then 0 else 1 := by
  simp only [serreConductorExp_I, prime_dvd_mul_add_prime_mul_iff hp hpa]

section CurveConductors

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (IsLocalRing.ResidueField R)]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Coarse local reduction type of an elliptic curve `W` over `K = Frac(R)`, read off Tate's
algorithm via `WeierstrassCurve.reductionSymbol`. -/
@[expose]
noncomputable def ReductionType.ofCurve (W : WeierstrassCurve K) [W.IsElliptic] : ReductionType :=
  ReductionType.ofReductionSymbol (W.reductionSymbol R)

/-- `ReductionType.ofCurve R W = .good` iff `W.minimal R` has good reduction. -/
theorem ReductionType.ofCurve_eq_good_iff (W : WeierstrassCurve K) [W.IsElliptic] :
    ReductionType.ofCurve R W = .good ↔ (W.minimal R).HasGoodReduction R := by
  rw [ReductionType.ofCurve, ReductionType.ofReductionSymbol_eq_good_iff,
    WeierstrassCurve.reductionSymbol_eq_I_zero_iff]

/-- `ReductionType.ofCurve R W = .multiplicative` iff `W.minimal R` has multiplicative reduction. -/
theorem ReductionType.ofCurve_eq_multiplicative_iff (W : WeierstrassCurve K) [W.IsElliptic] :
    ReductionType.ofCurve R W = .multiplicative ↔ (W.minimal R).HasMultiplicativeReduction R := by
  rw [ReductionType.ofCurve, ReductionType.ofReductionSymbol_eq_multiplicative_iff,
    WeierstrassCurve.exists_reductionSymbol_eq_I_add_one_iff]

/-- `ReductionType.ofCurve R W = .additive` iff `W.minimal R` has additive reduction. -/
theorem ReductionType.ofCurve_eq_additive_iff (W : WeierstrassCurve K) [W.IsElliptic] :
    ReductionType.ofCurve R W = .additive ↔ (W.minimal R).HasAdditiveReduction R := by
  rw [ReductionType.ofCurve, ReductionType.ofReductionSymbol_eq_additive_iff,
    WeierstrassCurve.forall_reductionSymbol_ne_I_iff]

/-- The tame elliptic conductor exponent of `W` never exceeds `W.algorithmicOggExponent R`. -/
theorem tameEllipticConductorExp_ofCurve_le_algorithmicOggExponent (W : WeierstrassCurve K)
    [W.IsElliptic] :
    tameEllipticConductorExp (ReductionType.ofCurve R W) ≤ W.algorithmicOggExponent R := by
  cases h : ReductionType.ofCurve R W with
  | good => simp
  | multiplicative =>
    rw [tameEllipticConductorExp_multiplicative,
      (WeierstrassCurve.algorithmicOggExponent_eq_one_iff W).mpr
        ((ReductionType.ofCurve_eq_multiplicative_iff R W).mp h)]
  | additive =>
    rw [tameEllipticConductorExp_additive]
    exact (WeierstrassCurve.two_le_algorithmicOggExponent_iff W).mpr
      ((ReductionType.ofCurve_eq_additive_iff R W).mp h)

/-- At good or multiplicative reduction, `W.algorithmicOggExponent R` equals the tame elliptic
conductor exponent. -/
theorem algorithmicOggExponent_eq_tameEllipticConductorExp_of_not_additive (W : WeierstrassCurve K)
    [W.IsElliptic] (hnotadd : ¬ (W.minimal R).HasAdditiveReduction R) :
    W.algorithmicOggExponent R = tameEllipticConductorExp (ReductionType.ofCurve R W) := by
  cases h : ReductionType.ofCurve R W with
  | good =>
    rw [tameEllipticConductorExp_good, (WeierstrassCurve.algorithmicOggExponent_eq_zero_iff W).mpr
      ((ReductionType.ofCurve_eq_good_iff R W).mp h)]
  | multiplicative =>
    rw [tameEllipticConductorExp_multiplicative,
      (WeierstrassCurve.algorithmicOggExponent_eq_one_iff W).mpr
        ((ReductionType.ofCurve_eq_multiplicative_iff R W).mp h)]
  | additive => exact absurd ((ReductionType.ofCurve_eq_additive_iff R W).mp h) hnotadd

/-- Signed local conductor defect comparing `W.algorithmicOggExponent R` with the tame Artin
conductor exponent of $\rho : I \to \mathrm{GL}_2(k)$. -/
@[expose]
noncomputable def curveConductorDefect {I k : Type*} [Group I] [Field k]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) : ℤ :=
  (W.algorithmicOggExponent R : ℤ) - (tameArtinConductorExp (toRepresentation ρ) : ℤ)

/-- The tame Kraus conductor defect never exceeds `curveConductorDefect`. -/
theorem krausConductorDefect_le_curveConductorDefect {I k : Type*} [Group I] [Field k]
    (W : WeierstrassCurve K) [W.IsElliptic] (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k) :
    krausConductorDefect (ReductionType.ofCurve R W) ρ ≤ curveConductorDefect R W ρ := by
  have h := tameEllipticConductorExp_ofCurve_le_algorithmicOggExponent R W
  simp only [krausConductorDefect_def, curveConductorDefect]; omega

/-- At good or multiplicative reduction, `curveConductorDefect` equals `krausConductorDefect`. -/
theorem curveConductorDefect_eq_krausConductorDefect_of_not_additive {I k : Type*} [Group I]
    [Field k] (W : WeierstrassCurve K) [W.IsElliptic]
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k)
    (hnotadd : ¬ (W.minimal R).HasAdditiveReduction R) :
    curveConductorDefect R W ρ = krausConductorDefect (ReductionType.ofCurve R W) ρ := by
  simp [curveConductorDefect, krausConductorDefect_def,
    algorithmicOggExponent_eq_tameEllipticConductorExp_of_not_additive R W hnotadd]

/-- Tame Serre local conductor exponent of an elliptic curve `W` at a DVR `R` (valid for residue
characteristic $q \ge 5$, $q \ne \ell$), computed from `W.reductionSymbol R`. -/
@[expose]
noncomputable def curveSerreConductorExp (W : WeierstrassCurve K) [W.IsElliptic]
    (ell : ℕ) : ℕ :=
  serreConductorExp (W.reductionSymbol R) ell

/-- `curveSerreConductorExp R W ell` never exceeds `W.algorithmicOggExponent R`. -/
theorem curveSerreConductorExp_le_algorithmicOggExponent (W : WeierstrassCurve K) [W.IsElliptic]
    (ell : ℕ) :
    curveSerreConductorExp R W ell ≤ W.algorithmicOggExponent R :=
  (serreConductorExp_le_tameEllipticConductorExp (W.reductionSymbol R) ell).trans
    (tameEllipticConductorExp_ofCurve_le_algorithmicOggExponent R W)

/-- At multiplicative reduction, `curveSerreConductorExp R W ell` is $0$ if
$\ell \mid v(\Delta_{\min})$ and $1$ otherwise. -/
theorem curveSerreConductorExp_of_hasMultiplicativeReduction (W : WeierstrassCurve K)
    [W.IsElliptic] (ell : ℕ) (hmult : (W.minimal R).HasMultiplicativeReduction R) :
    curveSerreConductorExp R W ell =
      if ell ∣ W.localMinimalDiscriminantValuation R then 0 else 1 := by
  have hsym := (WeierstrassCurve.reductionSymbol_eq_I_iff W
    (W.localMinimalDiscriminantValuation R)).mpr ⟨hmult.not_hasAdditiveReduction R, rfl⟩
  rw [curveSerreConductorExp, hsym, serreConductorExp_I]

/-- At additive reduction, for every $\ell \notin \{2, 3\}$ (in particular prime $\ell \ge 5$),
`curveSerreConductorExp R W ell = 2`. -/
theorem curveSerreConductorExp_eq_two_of_hasAdditiveReduction (W : WeierstrassCurve K)
    [W.IsElliptic] {ell : ℕ} (hadd : (W.minimal R).HasAdditiveReduction R) (h2 : ell ≠ 2)
    (h3 : ell ≠ 3) :
    curveSerreConductorExp R W ell = 2 :=
  serreConductorExp_eq_two_of_additive ((ReductionType.ofCurve_eq_additive_iff R W).mpr hadd) h2 h3

/-- For $\ell \ne 2$, `curveSerreConductorExp R W ell = 0` iff `W.minimal R` has good reduction, or
multiplicative reduction with $\ell \mid v(\Delta_{\min})$. -/
theorem curveSerreConductorExp_eq_zero_iff_of_ne_two (W : WeierstrassCurve K) [W.IsElliptic]
    {ell : ℕ} (h2 : ell ≠ 2) :
    curveSerreConductorExp R W ell = 0 ↔
      (W.minimal R).HasGoodReduction R ∨
        ((W.minimal R).HasMultiplicativeReduction R ∧
          ell ∣ W.localMinimalDiscriminantValuation R) := by
  rw [curveSerreConductorExp, serreConductorExp_eq_zero_iff_of_ne_two _ h2]
  constructor
  · rintro ⟨n, hn, hdvd⟩
    cases n with
    | zero => exact Or.inl ((WeierstrassCurve.reductionSymbol_eq_I_zero_iff W).mp hn)
    | succ n =>
      exact Or.inr ⟨(WeierstrassCurve.exists_reductionSymbol_eq_I_add_one_iff W).mp ⟨n, hn⟩,
        ((WeierstrassCurve.reductionSymbol_eq_I_iff W (n + 1)).mp hn).2 ▸ hdvd⟩
  · rintro (hgood | ⟨hmult, hdvd⟩)
    · exact ⟨0, (WeierstrassCurve.reductionSymbol_eq_I_zero_iff W).mpr hgood, dvd_zero ell⟩
    · exact ⟨W.localMinimalDiscriminantValuation R,
        (WeierstrassCurve.reductionSymbol_eq_I_iff W _).mpr
          ⟨hmult.not_hasAdditiveReduction R, rfl⟩, hdvd⟩

end CurveConductors

private lemma zmod_natCast_eq_zero_iff_eq_of_prime {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime) :
    (q : ZMod p) = 0 ↔ p = q := by
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨fun h ↦ (hq.eq_one_or_self_of_dvd p h).resolve_left hp.out.ne_one,
    fun h ↦ h ▸ dvd_rfl⟩

section SerreArtinAgreement

variable {I : Type*} [Group I] {ell : ℕ} [hell : Fact ell.Prime]

/-- Representation-theoretic agreement for Kodaira types $\mathrm{IV}/\mathrm{IV}^*$: cyclic
inertia generated by $A \ne 1$ with $\det(A) = 1$, $\mathrm{tr}(A) = -1$ has tame Artin conductor
exponent `serreConductorExp .IV ell`. -/
theorem tameArtinConductorExp_eq_serreConductorExp_IV
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod ell))
    {A : Matrix.GeneralLinearGroup (Fin 2) (ZMod ell)}
    (hgen : ∀ g : I, ρ g ∈ Subgroup.zpowers A) (hmem : ∃ g : I, ρ g = A)
    (hdet : A.1.det = 1) (htr : A.1.trace = -1) (hne : A ≠ 1) :
    tameArtinConductorExp (toRepresentation ρ) = serreConductorExp .IV ell := by
  by_cases h3 : ell = 3
  · subst h3; simp only [serreConductorExp_def, ite_true]
    have h30 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    exact tameArtinConductorExp_eq_one_of_zpowers_det_one_trace_eq_two ρ hgen hmem hdet
      (htr.trans (by linear_combination -h30)) hne
  · simp only [serreConductorExp_def, h3, ite_false]
    obtain ⟨g, hg⟩ := hmem
    refine tameArtinConductorExp_eq_two_of_det_one_trace_ne_two ρ ⟨g, hg ▸ hdet, ?_⟩
    rw [hg, htr]
    exact fun htr2 ↦ h3 ((zmod_natCast_eq_zero_iff_eq_of_prime Nat.prime_three).mp
      (by linear_combination -htr2))

/-- Representation-theoretic agreement for Kodaira types $\mathrm{III}/\mathrm{III}^*$: cyclic
inertia generated by $A \ne 1$ with $\det(A) = 1$, $\mathrm{tr}(A) = 0$ has tame Artin conductor
exponent `serreConductorExp .III ell`. -/
theorem tameArtinConductorExp_eq_serreConductorExp_III
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod ell))
    {A : Matrix.GeneralLinearGroup (Fin 2) (ZMod ell)}
    (hgen : ∀ g : I, ρ g ∈ Subgroup.zpowers A) (hmem : ∃ g : I, ρ g = A)
    (hdet : A.1.det = 1) (htr : A.1.trace = 0) (hne : A ≠ 1) :
    tameArtinConductorExp (toRepresentation ρ) = serreConductorExp .III ell := by
  by_cases h2 : ell = 2
  · subst h2; simp only [serreConductorExp_def, ite_true]
    have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    exact tameArtinConductorExp_eq_one_of_zpowers_det_one_trace_eq_two ρ hgen hmem hdet
      (htr.trans (by linear_combination -h20)) hne
  · simp only [serreConductorExp_def, h2, ite_false]
    obtain ⟨g, hg⟩ := hmem
    refine tameArtinConductorExp_eq_two_of_det_one_trace_ne_two ρ ⟨g, hg ▸ hdet, ?_⟩
    rw [hg, htr]
    exact fun htr2 ↦ h2 ((zmod_natCast_eq_zero_iff_eq_of_prime Nat.prime_two).mp
      (by linear_combination -htr2))

/-- Representation-theoretic agreement for Kodaira types $\mathrm{II}/\mathrm{II}^*$: an inertia
element with $\det = 1$ and $\mathrm{tr} = 1$ gives `serreConductorExp .II ell = 2` for all prime
$\ell$. -/
theorem tameArtinConductorExp_eq_serreConductorExp_II
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod ell))
    (h : ∃ g : I, (ρ g).1.det = 1 ∧ (ρ g).1.trace = 1) :
    tameArtinConductorExp (toRepresentation ρ) = serreConductorExp .II ell := by
  obtain ⟨g, hdet, htr⟩ := h
  refine tameArtinConductorExp_eq_two_of_det_one_trace_ne_two ρ ⟨g, hdet, ?_⟩
  rw [htr]; exact fun h12 ↦ one_ne_zero (show (1 : ZMod ell) = 0 by linear_combination -h12)

/-- Representation-theoretic agreement for Kodaira type $\mathrm{I}_n$: cyclic inertia generated by
$\begin{pmatrix} 1 & n \\ 0 & 1 \end{pmatrix} \pmod \ell$ has tame Artin conductor exponent
`serreConductorExp (.I n) ell`. -/
theorem tameArtinConductorExp_eq_serreConductorExp_I (n : ℕ)
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod ell))
    {A : Matrix.GeneralLinearGroup (Fin 2) (ZMod ell)}
    (hgen : ∀ g : I, ρ g ∈ Subgroup.zpowers A) (hmem : ∃ g : I, ρ g = A)
    (hA : A.1 = Matrix.of fun | 0, 0 => 1 | 0, 1 => (n : ZMod ell) | 1, 0 => 0 | 1, 1 => 1) :
    tameArtinConductorExp (toRepresentation ρ) = serreConductorExp (.I n) ell := by
  by_cases hdvd : ell ∣ n
  · simp only [serreConductorExp_I, hdvd, ite_true]
    have hA1 : A = 1 := by
      apply Units.ext; ext i j; rw [hA]
      fin_cases i <;> fin_cases j <;> simp [(ZMod.natCast_eq_zero_iff n ell).mpr hdvd]
    refine (tameArtinConductorExp_toRepresentation_eq_zero_iff ρ).mpr fun g ↦ ?_
    obtain ⟨m, hm⟩ := hgen g; simpa [hA1] using hm.symm
  · simp only [serreConductorExp_I, hdvd, ite_false]
    have hne : A ≠ 1 := fun h1 ↦
      hdvd ((ZMod.natCast_eq_zero_iff n ell).mp (by
        have h01 := congrArg (fun X : Matrix.GeneralLinearGroup (Fin 2) (ZMod ell) ↦ X.1 0 1) h1
        rw [hA] at h01; simpa using h01))
    exact tameArtinConductorExp_eq_one_of_zpowers_det_one_trace_eq_two ρ hgen hmem
      (by rw [hA, Matrix.det_fin_two]; simp) (by rw [hA, Matrix.trace_fin_two]; norm_num) hne

/-- Representation-theoretic agreement for Kodaira type $\mathrm{I}_n^*$: cyclic inertia generated
by $-\begin{pmatrix} 1 & n \\ 0 & 1 \end{pmatrix} \pmod \ell$ has tame Artin conductor exponent
`serreConductorExp (.IStar n) ell`. -/
theorem tameArtinConductorExp_eq_serreConductorExp_IStar (n : ℕ)
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod ell))
    {A : Matrix.GeneralLinearGroup (Fin 2) (ZMod ell)}
    (hgen : ∀ g : I, ρ g ∈ Subgroup.zpowers A) (hmem : ∃ g : I, ρ g = A)
    (hA : A.1 = Matrix.of fun | 0, 0 => -1 | 0, 1 => -(n : ZMod ell) | 1, 0 => 0 | 1, 1 => -1) :
    tameArtinConductorExp (toRepresentation ρ) = serreConductorExp (.IStar n) ell := by
  by_cases h2 : ell = 2
  · subst h2; simp only [serreConductorExp_IStar, ite_true]
    have hA' : A.1 = Matrix.of fun | 0, 0 => 1 | 0, 1 => (n : ZMod 2) | 1, 0 => 0 | 1, 1 => 1 := by
      rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp [CharTwo.neg_eq]
    simpa [serreConductorExp_I] using
      tameArtinConductorExp_eq_serreConductorExp_I n ρ hgen hmem hA'
  · simp only [serreConductorExp_IStar, h2, ite_false]
    obtain ⟨g, hg⟩ := hmem
    refine tameArtinConductorExp_eq_two_of_det_one_trace_ne_two ρ ⟨g, ?_, ?_⟩
    · rw [hg, hA, Matrix.det_fin_two]; simp
    · rw [hg, hA, Matrix.trace_fin_two]
      intro htr
      have h4 : (4 : ZMod ell) = 0 := by
        have htr' : (-1 : ZMod ell) + (-1 : ZMod ell) = 2 := by simpa using htr
        linear_combination -htr'
      have h2dvd : ell ∣ 2 := hell.out.dvd_of_dvd_pow
        (show ell ∣ 2 ^ 2 by simpa using (ZMod.natCast_eq_zero_iff 4 ell).mp h4)
      exact h2 ((Nat.prime_two.eq_one_or_self_of_dvd ell h2dvd).resolve_left hell.out.ne_one)

/-- Representation-theoretic agreement for Kodaira type $\mathrm{I}_0^*$: cyclic inertia generated
by $-I_2$ has tame Artin conductor exponent `serreConductorExp (.IStar 0) ell` ($0$ for $\ell = 2$,
$2$ for $\ell \ne 2$). -/
theorem tameArtinConductorExp_eq_serreConductorExp_IStar_zero
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod ell))
    (hgen : ∀ g : I, ρ g ∈ Subgroup.zpowers (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ell)))
    (hmem : ∃ g : I, ρ g = -1) :
    tameArtinConductorExp (toRepresentation ρ) = serreConductorExp (.IStar 0) ell :=
  tameArtinConductorExp_eq_serreConductorExp_IStar 0 ρ hgen hmem (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)

end SerreArtinAgreement

end ReductionAndConductor

section UpperTriangularInertia

/-- A group homomorphism $\rho : I \to \mathrm{GL}_2(R)$ is an upper-triangular inertia
representation with diagonal characters $\chi_1, \chi_2 : I \to R^\times$ if
$\rho(g)_{0,0} = \chi_1(g)$, $\rho(g)_{1,1} = \chi_2(g)$, and $\rho(g)_{1,0} = 0$ for all
$g \in I$. -/
@[expose]
def IsUpperTriangularInertiaRep {I R : Type*} [Group I] [CommRing R]
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R) (χ₁ χ₂ : I →* Rˣ) : Prop :=
  ∀ g : I, (ρ g).1 0 0 = ↑(χ₁ g) ∧ (ρ g).1 1 1 = ↑(χ₂ g) ∧ (ρ g).1 1 0 = 0

/-- Definitional characterization of `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep`. -/
lemma isUpperTriangularInertiaRep_iff {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ} :
    IsUpperTriangularInertiaRep ρ χ₁ χ₂ ↔
      ∀ g : I, (ρ g).1 0 0 = ↑(χ₁ g) ∧ (ρ g).1 1 1 = ↑(χ₂ g) ∧ (ρ g).1 1 0 = 0 := Iff.rfl

/-- Unipotent upper-triangular transvection homomorphism
$\mathrm{Multiplicative}(R) \to \mathrm{GL}_2(R)$ sending $x$ to
$\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$. -/
@[expose]
def upperTriangularTransvection {R : Type*} [CommRing R] :
    Multiplicative R →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun x :=
    { val := Matrix.of fun | 0, 0 => 1 | 0, 1 => x.toAdd | 1, 0 => 0 | 1, 1 => 1
      inv := Matrix.of fun | 0, 0 => 1 | 0, 1 => -x.toAdd | 1, 0 => 0 | 1, 1 => 1
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, toAdd_mul, add_comm]

/-- Explicit matrix formula for `upperTriangularTransvection`. -/
theorem upperTriangularTransvection_def {R : Type*} [CommRing R] (x : Multiplicative R) :
    (upperTriangularTransvection x).1 =
      Matrix.of fun | 0, 0 => 1 | 0, 1 => x.toAdd | 1, 0 => 0 | 1, 1 => 1 := rfl

/-- The $(0, 0)$ entry of `upperTriangularTransvection x` is $1$. -/
@[simp, grind =] lemma upperTriangularTransvection_apply_zero_zero {R : Type*} [CommRing R]
    (x : Multiplicative R) : (upperTriangularTransvection x).1 0 0 = 1 := rfl

/-- The $(0, 1)$ entry of `upperTriangularTransvection x` is `x.toAdd`. -/
@[simp, grind =] lemma upperTriangularTransvection_apply_zero_one {R : Type*} [CommRing R]
    (x : Multiplicative R) : (upperTriangularTransvection x).1 0 1 = x.toAdd := rfl

/-- The $(1, 0)$ entry of `upperTriangularTransvection x` is $0$. -/
@[simp, grind =] lemma upperTriangularTransvection_apply_one_zero {R : Type*} [CommRing R]
    (x : Multiplicative R) : (upperTriangularTransvection x).1 1 0 = 0 := rfl

/-- The $(1, 1)$ entry of `upperTriangularTransvection x` is $1$. -/
@[simp, grind =] lemma upperTriangularTransvection_apply_one_one {R : Type*} [CommRing R]
    (x : Multiplicative R) : (upperTriangularTransvection x).1 1 1 = 1 := rfl

/-- The unipotent transvection homomorphism `upperTriangularTransvection` is injective. -/
theorem upperTriangularTransvection_injective {R : Type*} [CommRing R] :
    Function.Injective (@upperTriangularTransvection R _) := fun _ _ h ↦
  Multiplicative.toAdd.injective (by
    simpa using congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) R ↦ g.1 0 1) h)

/-- Over any commutative ring $R$, `upperTriangularTransvection` is upper-triangular with trivial
diagonal characters $(1, 1)$. -/
theorem isUpperTriangularInertiaRep_upperTriangularTransvection {R : Type*} [CommRing R] :
    IsUpperTriangularInertiaRep (@upperTriangularTransvection R _) 1 1 := fun _ ↦ ⟨rfl, rfl, rfl⟩

/-- Every image matrix $\rho(g)$ of an upper-triangular inertia representation satisfies
`Matrix.IsUpperTriangular`. -/
lemma IsUpperTriangularInertiaRep.isUpperTriangular {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) (g : I) : (ρ g).1.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hij).elim
  · exact (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hij).elim
  · exact (hρ g).2.2
  · exact (lt_irrefl _ hij).elim

/-- The $(1, 0)$ entry of $\rho(g)^n$ vanishes for an upper-triangular inertia representation. -/
lemma IsUpperTriangularInertiaRep.pow_apply_one_zero {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) (g : I) (n : ℕ) : ((ρ g) ^ n).1 1 0 = 0 := by
  rw [← map_pow]; exact (hρ (g ^ n)).2.2

/-- The $(0, 0)$ entry of $\rho(g)^n$ equals $\chi_1(g)^n$. -/
lemma IsUpperTriangularInertiaRep.pow_apply_zero_zero {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) (g : I) (n : ℕ) :
    ((ρ g) ^ n).1 0 0 = ((χ₁ g ^ n : Rˣ) : R) := by rw [← map_pow, (hρ (g ^ n)).1, map_pow]

/-- The $(1, 1)$ entry of $\rho(g)^n$ equals $\chi_2(g)^n$. -/
lemma IsUpperTriangularInertiaRep.pow_apply_one_one {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) (g : I) (n : ℕ) :
    ((ρ g) ^ n).1 1 1 = ((χ₂ g ^ n : Rˣ) : R) := by rw [← map_pow, (hρ (g ^ n)).2.1, map_pow]

/-- For an upper-triangular inertia representation, if $\rho(g)^n = 1$, then $\chi_1(g)^n = 1$. -/
theorem IsUpperTriangularInertiaRep.char_left_pow_eq_one_of_pow_eq_one
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) {g : I} {n : ℕ} (hpow : (ρ g) ^ n = 1) :
    χ₁ g ^ n = 1 := Units.ext (by rw [← hρ.pow_apply_zero_zero g n, hpow]; rfl)

/-- For an upper-triangular inertia representation, if $\rho(g)^n = 1$, then $\chi_2(g)^n = 1$. -/
theorem IsUpperTriangularInertiaRep.char_right_pow_eq_one_of_pow_eq_one
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) {g : I} {n : ℕ} (hpow : (ρ g) ^ n = 1) :
    χ₂ g ^ n = 1 := Units.ext (by rw [← hρ.pow_apply_one_one g n, hpow]; rfl)

private lemma unit_zmod_eq_one_of_pow_prime_eq_one {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ}
    (hu : u ^ p = 1) : u = 1 := Units.ext <| by
  calc (u : ZMod p) = (u : ZMod p) ^ p := (ZMod.pow_card _).symm
    _ = ((u ^ p : (ZMod p)ˣ) : ZMod p) := (Units.val_pow_eq_pow_val u p).symm
    _ = 1 := congr_arg Units.val hu

private lemma pow_eq_one_of_range_natCard_eq_one_or {I G : Type*} [Group I] [Group G] {p : ℕ}
    {ρ : I →* G} (hcard : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = p) (g : I) :
    (ρ g) ^ p = 1 := by
  let x : ρ.range := ⟨ρ g, g, rfl⟩
  obtain ⟨k, hk⟩ := orderOf_dvd_natCard (x := x)
  have hx : x ^ Nat.card ρ.range = 1 := by rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
  rcases hcard with h1 | hp
  · rw [h1, pow_one] at hx; rw [show ρ g = 1 from congr_arg Subtype.val hx, one_pow]
  · rw [hp] at hx; exact congr_arg Subtype.val hx

/-- Fermat's little theorem for $\chi_1$ over $\mathbb{Z}/p\mathbb{Z}$: if $\rho(g)^p = 1$, then
$\chi_1(g) = 1$. -/
theorem IsUpperTriangularInertiaRep.char_left_eq_one_of_pow_prime_eq_one {I : Type*} [Group I]
    {p : ℕ} [Fact p.Prime] {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)}
    {χ₁ χ₂ : I →* (ZMod p)ˣ} (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂)
    {g : I} (hpow : (ρ g) ^ p = 1) : χ₁ g = 1 :=
  unit_zmod_eq_one_of_pow_prime_eq_one (hρ.char_left_pow_eq_one_of_pow_eq_one hpow)

/-- Fermat's little theorem for $\chi_2$ over $\mathbb{Z}/p\mathbb{Z}$: if $\rho(g)^p = 1$, then
$\chi_2(g) = 1$. -/
theorem IsUpperTriangularInertiaRep.char_right_eq_one_of_pow_prime_eq_one {I : Type*} [Group I]
    {p : ℕ} [Fact p.Prime] {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)}
    {χ₁ χ₂ : I →* (ZMod p)ˣ} (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂)
    {g : I} (hpow : (ρ g) ^ p = 1) : χ₂ g = 1 :=
  unit_zmod_eq_one_of_pow_prime_eq_one (hρ.char_right_pow_eq_one_of_pow_eq_one hpow)

/-- If $\rho : I \to \mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ is upper-triangular and
$|\rho(I)| \in \{1, p\}$, then $\chi_1(g) = 1$ for all $g \in I$. -/
theorem IsUpperTriangularInertiaRep.char_left_eq_one_of_card_range {I : Type*} [Group I]
    {p : ℕ} [Fact p.Prime] {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)}
    {χ₁ χ₂ : I →* (ZMod p)ˣ} (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂)
    (hcard : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = p) (g : I) : χ₁ g = 1 :=
  hρ.char_left_eq_one_of_pow_prime_eq_one (pow_eq_one_of_range_natCard_eq_one_or hcard g)

/-- If $\rho : I \to \mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ is upper-triangular and
$|\rho(I)| \in \{1, p\}$, then $\chi_2(g) = 1$ for all $g \in I$. -/
theorem IsUpperTriangularInertiaRep.char_right_eq_one_of_card_range {I : Type*} [Group I]
    {p : ℕ} [Fact p.Prime] {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)}
    {χ₁ χ₂ : I →* (ZMod p)ˣ} (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂)
    (hcard : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = p) (g : I) : χ₂ g = 1 :=
  hρ.char_right_eq_one_of_pow_prime_eq_one (pow_eq_one_of_range_natCard_eq_one_or hcard g)

/-- For an ordinary upper-triangular inertia representation with diagonal $(\psi, 1)$, if
$\psi(g_1) = 1$, then $\rho(g_1 g_2)_{0, 1} = \rho(g_1)_{0, 1} + \rho(g_2)_{0, 1}$. -/
theorem IsUpperTriangularInertiaRep.mul_apply_zero_one_of_char_eq_one
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) {g₁ : I} (h₁ : ψ g₁ = 1) (g₂ : I) :
    (ρ (g₁ * g₂)).1 0 1 = (ρ g₁).1 0 1 + (ρ g₂).1 0 1 := by
  rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, (hρ g₁).1, h₁, Units.val_one,
    one_mul, (hρ g₂).2.1, MonoidHom.one_apply, Units.val_one, mul_one]; exact add_comm _ _

/-- For an ordinary upper-triangular inertia representation with diagonal $(\psi, 1)$, if
$\psi(g) = 1$, then $(\rho(g)^n)_{0, 1} = n \cdot \rho(g)_{0, 1}$. -/
theorem IsUpperTriangularInertiaRep.pow_apply_zero_one_of_char_eq_one
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) {g : I} (hg : ψ g = 1) (n : ℕ) :
    ((ρ g) ^ n).1 0 1 = n • (ρ g).1 0 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← map_pow, ← map_mul, hρ.mul_apply_zero_one_of_char_eq_one hg (g ^ k),
      map_pow, ih, succ_nsmul']

/-- If $\rho(g)_{0, 1} \ne 0$, then $\rho(g) \ne 1$. -/
theorem IsUpperTriangularInertiaRep.ne_one_of_apply_zero_one_ne_zero
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {g : I} (hne : (ρ g).1 0 1 ≠ 0) :
    ρ g ≠ 1 := fun h1 ↦ hne (by rw [h1]; rfl)

/-- Over a commutative ring $R$ of characteristic $p$, if $\rho$ is ordinary upper-triangular with
diagonal $(\psi, 1)$ and $\psi(g) = 1$, then $\rho(g)^p = 1$. -/
theorem IsUpperTriangularInertiaRep.pow_char_eq_one_of_char_eq_one
    {I R : Type*} [Group I] [CommRing R] (p : ℕ) [CharP R p]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) {g : I} (hg : ψ g = 1) :
    (ρ g) ^ p = 1 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j
  · simp [hρ.pow_apply_zero_zero g p, hg]
  · simp [hρ.pow_apply_zero_one_of_char_eq_one hg p, CharP.cast_eq_zero]
  · simp [hρ.pow_apply_one_zero g p]
  · simp [hρ.pow_apply_one_one g p]

/-- Any $g \in \ker(\psi)$ under an ordinary upper-triangular inertia representation maps to
`upperTriangularTransvection` at $\rho(g)_{0, 1}$. -/
theorem IsUpperTriangularInertiaRep.eq_transvection_of_char_eq_one
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) {g : I} (hg : ψ g = 1) :
    ρ g = upperTriangularTransvection (Multiplicative.ofAdd ((ρ g).1 0 1)) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j
  · simp [(hρ g).1, hg]
  · simp
  · simp [(hρ g).2.2]
  · simp [(hρ g).2.1]

/-- Restriction of the upper-right entry on $\ker(\psi)$ to a group homomorphism
$\ker(\psi) \to^* \mathrm{Multiplicative}(R)$. -/
@[expose]
def IsUpperTriangularInertiaRep.kerCharHom
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) : ψ.ker →* Multiplicative R where
  toFun g := Multiplicative.ofAdd ((ρ g.1).1 0 1)
  map_one' := Multiplicative.toAdd.injective (by simp)
  map_mul' g₁ g₂ := Multiplicative.toAdd.injective (hρ.mul_apply_zero_one_of_char_eq_one g₁.2 g₂.1)

/-- Evaluating `IsUpperTriangularInertiaRep.kerCharHom` at `g ∈ ψ.ker` extracts
$\rho(g)_{0, 1}$. -/
@[simp, grind =]
lemma IsUpperTriangularInertiaRep.kerCharHom_apply
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) (g : ψ.ker) :
    (hρ.kerCharHom g).toAdd = (ρ g.1).1 0 1 := rfl

/-- On $\ker(\psi)$, an ordinary upper-triangular inertia representation factors through
`upperTriangularTransvection` via `kerCharHom`. -/
theorem IsUpperTriangularInertiaRep.comp_ker_subtype_eq_transvection
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) :
    ρ.comp ψ.ker.subtype = upperTriangularTransvection.comp hρ.kerCharHom := by
  ext g i j
  exact congrArg (fun m : Matrix.GeneralLinearGroup (Fin 2) R ↦ m.1 i j)
    (hρ.eq_transvection_of_char_eq_one g.2)

/-- Over a commutative ring $R$ of prime characteristic $p$, any $g \in \ker(\psi)$ with
$\rho(g)_{0, 1} \ne 0$ satisfies $\mathrm{orderOf}(\rho(g)) = p$. -/
theorem IsUpperTriangularInertiaRep.orderOf_eq_prime_of_char_eq_one
    {I R : Type*} [Group I] [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) {g : I} (hg : ψ g = 1) (hne : (ρ g).1 0 1 ≠ 0) :
    orderOf (ρ g) = p :=
  (hp.eq_one_or_self_of_dvd _
    (orderOf_dvd_of_pow_eq_one (hρ.pow_char_eq_one_of_char_eq_one p hg))).resolve_left fun h1 ↦
    IsUpperTriangularInertiaRep.ne_one_of_apply_zero_one_ne_zero hne (orderOf_eq_one_iff.mp h1)

/-- In prime characteristic $p$, if an ordinary upper-triangular inertia representation is nonsplit
on $\ker(\psi)$, then $p \mid |\rho(I)|$. -/
theorem IsUpperTriangularInertiaRep.prime_dvd_natCard_range_of_nonsplit
    {I R : Type*} [Group I] [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1)
    (hns : ∃ g : I, ψ g = 1 ∧ (ρ g).1 0 1 ≠ 0) : p ∣ Nat.card ρ.range := by
  obtain ⟨g, hg, hne⟩ := hns
  let x : ρ.range := ⟨ρ g, g, rfl⟩
  have hord : orderOf x = p := by
    simpa [x] using (orderOf_injective ρ.range.subtype Subtype.val_injective x).symm.trans
      (hρ.orderOf_eq_prime_of_char_eq_one hp hg hne)
  simpa [hord] using orderOf_dvd_natCard (x := x)

/-- If $\ker(\pi) \le \ker(\rho)$ and $\rho(g)_{0, 1} \ne 0$, then $\pi(g) \ne 1$. -/
theorem IsUpperTriangularInertiaRep.quotient_ne_one_of_ker_le
    {I Q R : Type*} [Group I] [Group Q] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {π : I →* Q}
    (hker : π.ker ≤ ρ.ker) {g : I} (hne : (ρ g).1 0 1 ≠ 0) : π g ≠ 1 :=
  fun hπ ↦ IsUpperTriangularInertiaRep.ne_one_of_apply_zero_one_ne_zero hne (hker hπ)

/-- If an ordinary upper-triangular inertia representation in prime characteristic $p$ factors
through $\pi : I \to^* Q$, then $p \mid \mathrm{orderOf}(\pi(g))$ for $g \in \ker(\psi)$ with
$\rho(g)_{0, 1} \ne 0$. -/
theorem IsUpperTriangularInertiaRep.prime_dvd_orderOf_quotient_of_ker_le
    {I Q R : Type*} [Group I] [Group Q] [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ} {π : I →* Q}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) (hker : π.ker ≤ ρ.ker)
    {g : I} (hg : ψ g = 1) (hne : (ρ g).1 0 1 ≠ 0) : p ∣ orderOf (π g) := by
  have hpow : (ρ g) ^ orderOf (π g) = 1 := by
    rw [← map_pow]; exact hker (by rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one])
  rw [← hρ.orderOf_eq_prime_of_char_eq_one hp hg hne]; exact orderOf_dvd_of_pow_eq_one hpow

/-- Under an ordinary upper-triangular inertia representation in prime characteristic $p$ that is
nonsplit on $\ker(\psi)$ and factors through $\pi : I \to^* Q$, $p \mid \mathrm{Nat.card}(Q)$. -/
theorem IsUpperTriangularInertiaRep.prime_dvd_natCard_quotient_of_ker_le
    {I Q R : Type*} [Group I] [Group Q] [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ} {π : I →* Q}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) (hker : π.ker ≤ ρ.ker)
    (hns : ∃ g : I, ψ g = 1 ∧ (ρ g).1 0 1 ≠ 0) : p ∣ Nat.card Q := by
  obtain ⟨g, hg, hne⟩ := hns
  exact (hρ.prime_dvd_orderOf_quotient_of_ker_le hp hker hg hne).trans
    (orderOf_dvd_natCard (x := π g))

/-- Under an ordinary upper-triangular inertia representation in prime characteristic $p$ that is
nonsplit on $\ker(\psi)$ and factors through a finite group $Q$, we have $1 < |Q|$. -/
theorem IsUpperTriangularInertiaRep.one_lt_card_quotient_of_ker_le
    {I Q R : Type*} [Group I] [Group Q] [Fintype Q] [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ} {π : I →* Q}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) (hker : π.ker ≤ ρ.ker)
    (hns : ∃ g : I, ψ g = 1 ∧ (ρ g).1 0 1 ≠ 0) : 1 < Fintype.card Q :=
  lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Fintype.card_pos (by
    simpa [Nat.card_eq_fintype_card] using hρ.prime_dvd_natCard_quotient_of_ker_le hp hker hns))

/-- A nonsplit unipotent upper-triangular inertia representation over a field $k$ has invariant
line $\mathrm{span}_k(e_0)$ and tame Artin conductor exponent $1$. -/
theorem IsUpperTriangularInertiaRep.tameArtinConductorExp_eq_one_of_unipotent_nonsplit
    {I k : Type*} [Group I] [Field k] {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k}
    (hρ : IsUpperTriangularInertiaRep ρ 1 1) (hns : ∃ g : I, (ρ g).1 0 1 ≠ 0) :
    tameArtinConductorExp (toRepresentation ρ) = 1 := by
  rw [tameArtinConductorExp_toRepresentation_eq_one_iff]
  let e₀ : Fin 2 → k := Pi.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [e₀] at this
  have hinv : (toRepresentation ρ).invariants = Submodule.span k ({e₀} : Set (Fin 2 → k)) := by
    refine le_antisymm (fun v hv ↦ ?_) ((Submodule.span_singleton_le_iff_mem e₀ _).mpr fun g ↦ by
      ext i; fin_cases i
      · simp [toRepresentation_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e₀, (hρ g).1]
      · simp [toRepresentation_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e₀, (hρ g).2.2])
    obtain ⟨g, hne⟩ := hns
    have hgv0 := congrFun (hv g) 0
    simp only [toRepresentation_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, (hρ g).1,
      MonoidHom.one_apply, Units.val_one, one_mul] at hgv0
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (by linear_combination hgv0)).resolve_left hne
    exact Submodule.mem_span_singleton.mpr ⟨v 0, by ext i; fin_cases i <;> simp [e₀, hv1]⟩
  rw [hinv, finrank_span_singleton he₀_ne]

/-- A nonsplit unipotent upper-triangular inertia representation matches multiplicative reduction
with zero Kraus conductor defect. -/
theorem IsUpperTriangularInertiaRep.krausConductorDefect_multiplicative_of_unipotent_nonsplit
    {I k : Type*} [Group I] [Field k] {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k}
    (hρ : IsUpperTriangularInertiaRep ρ 1 1) (hns : ∃ g : I, (ρ g).1 0 1 ≠ 0) :
    krausConductorDefect .multiplicative ρ = 0 := by
  simp [krausConductorDefect_multiplicative,
    hρ.tameArtinConductorExp_eq_one_of_unipotent_nonsplit hns]

/-- An upper-triangular inertia representation over a field $k$ with both diagonal characters
nontrivial has $(k^2)^I = 0$ and tame Artin conductor exponent $2$. -/
theorem IsUpperTriangularInertiaRep.tameArtinConductorExp_eq_two_of_chars_nontrivial
    {I k : Type*} [Group I] [Field k]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k} {χ₁ χ₂ : I →* kˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂)
    (h₁ : ∃ g₁ : I, χ₁ g₁ ≠ 1) (h₂ : ∃ g₂ : I, χ₂ g₂ ≠ 1) :
    tameArtinConductorExp (toRepresentation ρ) = 2 := by
  rw [tameArtinConductorExp_toRepresentation_eq_two_iff, eq_bot_iff]
  intro v hv; obtain ⟨g₁, hg₁⟩ := h₁; obtain ⟨g₂, hg₂⟩ := h₂
  have hv1 : v 1 = 0 := by
    have hgv1 := congrFun (hv g₂) 1
    simp only [toRepresentation_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      (hρ g₂).2.2, (hρ g₂).2.1, zero_mul, zero_add] at hgv1
    have hmul : ((χ₂ g₂ : k) - 1) * v 1 = 0 := by linear_combination hgv1
    exact (mul_eq_zero.mp hmul).resolve_left fun h0 ↦
      hg₂ (Units.ext (by rw [Units.val_one]; exact sub_eq_zero.mp h0))
  have hv0 : v 0 = 0 := by
    have hgv0 := congrFun (hv g₁) 0
    simp only [toRepresentation_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      (hρ g₁).1, hv1, mul_zero, add_zero] at hgv0
    have hmul : ((χ₁ g₁ : k) - 1) * v 0 = 0 := by linear_combination hgv0
    exact (mul_eq_zero.mp hmul).resolve_left fun h0 ↦
      hg₁ (Units.ext (by rw [Units.val_one]; exact sub_eq_zero.mp h0))
  ext i; fin_cases i <;> assumption

/-- An ordinary upper-triangular inertia representation with nontrivial $\psi$ that is nonsplit on
$\ker(\psi)$ has $(k^2)^I = 0$ and tame Artin conductor exponent $2$. -/
theorem IsUpperTriangularInertiaRep.tameArtinConductorExp_eq_two_of_ordinary_nonsplit
    {I k : Type*} [Group I] [Field k]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) k} {ψ : I →* kˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) (hψ : ∃ g₁ : I, ψ g₁ ≠ 1)
    (hns : ∃ g₂ : I, ψ g₂ = 1 ∧ (ρ g₂).1 0 1 ≠ 0) :
    tameArtinConductorExp (toRepresentation ρ) = 2 := by
  rw [tameArtinConductorExp_toRepresentation_eq_two_iff, eq_bot_iff]
  intro v hv; obtain ⟨g₁, hg₁⟩ := hψ; obtain ⟨g₂, hg₂ψ, hg₂ne⟩ := hns
  have hv1 : v 1 = 0 := by
    have hgv0 := congrFun (hv g₂) 0
    simp only [toRepresentation_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      (hρ g₂).1, hg₂ψ, Units.val_one, one_mul] at hgv0
    exact (mul_eq_zero.mp (by linear_combination hgv0)).resolve_left hg₂ne
  have hv0 : v 0 = 0 := by
    have hgv0 := congrFun (hv g₁) 0
    simp only [toRepresentation_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      (hρ g₁).1, hv1, mul_zero, add_zero] at hgv0
    exact (mul_eq_zero.mp (show ((ψ g₁ : k) - 1) * v 0 = 0 by linear_combination hgv0)).resolve_left
      fun h0 ↦ hg₁ (Units.ext (by rw [Units.val_one]; exact sub_eq_zero.mp h0))
  ext i; fin_cases i <;> assumption

end UpperTriangularInertia

section InertiaArgument

/-- For any prime $p \ge 5$ and $a, b \in \mathbb{N}$, $p \nmid 2^a \cdot 3^b$. -/
theorem not_dvd_two_pow_mul_three_pow_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (a b : ℕ) : ¬ p ∣ 2 ^ a * 3 ^ b := by
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h3
  · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
  · have hle : p ≤ 3 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega

/-- For any prime $p \ge 5$, $p$ does not divide $24$. -/
theorem not_dvd_24_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ¬ (p ∣ 24) := by
  simpa using not_dvd_two_pow_mul_three_pow_of_prime_ge_five hp hp5 3 1

/-- If $d \mid n_1$, $n_2 \mid m$, and $d \nmid m$, then $n_1 \ne n_2$. -/
theorem ne_of_dvd_of_dvd_of_not_dvd {d m n₁ n₂ : ℕ} (h₁ : d ∣ n₁) (h₂ : n₂ ∣ m)
    (hndvd : ¬ d ∣ m) : n₁ ≠ n₂ := by rintro rfl; exact hndvd (dvd_trans h₁ h₂)

/-- For any prime $p \ge 5$, if $p \mid n_1$ and $n_2 \mid 24$, then $n_1 \ne n_2$. -/
theorem ne_of_prime_dvd_of_dvd_24 {p n₁ n₂ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h₁ : p ∣ n₁) (h₂ : n₂ ∣ 24) : n₁ ≠ n₂ :=
  ne_of_dvd_of_dvd_of_not_dvd h₁ h₂ (not_dvd_24_of_prime_ge_five hp hp5)

/-- For integers $d, c, k \in \mathbb{Z}$, if $d \nmid c$, then $d \nmid c - d k$. -/
theorem not_dvd_sub_mul_of_not_dvd {d c k : ℤ} (hdc : ¬ d ∣ c) : ¬ d ∣ c - d * k :=
  fun hdvd ↦ hdc (by simpa using dvd_add hdvd (dvd_mul_right d k))

/-- For any odd prime $p \ne 2$, $a \in \mathbb{N}$, and $k \in \mathbb{Z}$,
$(p : \mathbb{Z}) \nmid 2^a - p k$. -/
theorem not_prime_dvd_two_pow_sub_mul_prime {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℤ) :
    ¬ ((p : ℤ) ∣ (2 ^ a : ℤ) - (p : ℤ) * k) := by
  refine not_dvd_sub_mul_of_not_dvd fun hdvd ↦ ?_
  norm_cast at hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hdvd)
  have hge : 2 ≤ p := hp.two_le; omega

/-- Any group isomorphism $\phi : H_1 \simeq^* H_2$ intertwining $\rho_1$ and $\rho_2$ on $I \le G$
restricts to a canonical isomorphism $(\rho_1|_I)(I) \simeq^* (\rho_2|_I)(I)$. -/
@[expose]
def inertiaRangeMulEquiv {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂) (ϕ : H₁ ≃* H₂)
    (hϕ : ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ) :
    (ρ₁.comp I.subtype).range ≃* (ρ₂.comp I.subtype).range where
  toFun x := ⟨ϕ x.1, by
    rcases x.2 with ⟨⟨σ, hσ⟩, hx⟩; exact ⟨⟨σ, hσ⟩, by simpa [← hx] using (hϕ σ hσ).symm⟩⟩
  invFun y := ⟨ϕ.symm y.1, by
    rcases y.2 with ⟨⟨σ, hσ⟩, hy⟩; exact ⟨⟨σ, hσ⟩, ϕ.injective (by simpa [← hy] using hϕ σ hσ)⟩⟩
  left_inv x := Subtype.ext (ϕ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (ϕ.apply_symm_apply y.1)
  map_mul' x₁ x₂ := Subtype.ext (map_mul ϕ x₁.1 x₂.1)

/-- Explicit subtype characterization of `PaperLib.EllipticGaloisRep.inertiaRangeMulEquiv`. -/
theorem inertiaRangeMulEquiv_def {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂) (ϕ : H₁ ≃* H₂)
    (hϕ : ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ) (x : (ρ₁.comp I.subtype).range) :
    inertiaRangeMulEquiv I ρ₁ ρ₂ ϕ hϕ x =
      ⟨ϕ x.1, by
        rcases x.2 with ⟨⟨σ, hσ⟩, hx⟩
        exact ⟨⟨σ, hσ⟩, by simpa [← hx] using (hϕ σ hσ).symm⟩⟩ := rfl

/-- Applying `inertiaRangeMulEquiv` acts on the underlying element via $\phi$. -/
@[simp, grind =]
lemma inertiaRangeMulEquiv_apply {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂) (ϕ : H₁ ≃* H₂)
    (hϕ : ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ) (x : (ρ₁.comp I.subtype).range) :
    (inertiaRangeMulEquiv I ρ₁ ρ₂ ϕ hϕ x : H₂) = ϕ x.1 := rfl

/-- Applying the inverse of `inertiaRangeMulEquiv` acts via $\phi^{-1}$. -/
@[simp, grind =]
lemma inertiaRangeMulEquiv_symm_apply {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂) (ϕ : H₁ ≃* H₂)
    (hϕ : ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ) (y : (ρ₂.comp I.subtype).range) :
    ((inertiaRangeMulEquiv I ρ₁ ρ₂ ϕ hϕ).symm y : H₁) = ϕ.symm y.1 := rfl

/-- Any group isomorphism intertwining $\rho_1$ and $\rho_2$ on $I \le G$ preserves
`Nat.card` of the restricted image. -/
theorem inertia_range_natCard_eq {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂) (ϕ : H₁ ≃* H₂)
    (hϕ : ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ) :
    Nat.card (ρ₁.comp I.subtype).range = Nat.card (ρ₂.comp I.subtype).range :=
  Nat.card_congr (inertiaRangeMulEquiv I ρ₁ ρ₂ ϕ hϕ).toEquiv

/-- If $p \ge 5$ is prime, $p \mid |\rho_1(I)|$, and $|\rho_2(I)| \mid 24$, then
$|\rho_1(I)| \ne |\rho_2(I)|$. -/
theorem inertia_card_ne_of_prime_dvd_of_dvd_24 {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂)
    (h₁ : p ∣ Nat.card (ρ₁.comp I.subtype).range)
    (h₂ : Nat.card (ρ₂.comp I.subtype).range ∣ 24) :
    Nat.card (ρ₁.comp I.subtype).range ≠ Nat.card (ρ₂.comp I.subtype).range :=
  ne_of_prime_dvd_of_dvd_24 hp hp5 h₁ h₂

/-- General inertia divisibility obstruction to representation isomorphism on $I$. -/
theorem not_isomorphic_of_inertia_dvd_of_not_dvd {G H₁ H₂ : Type*}
    [Group G] [Group H₁] [Group H₂] {d m : ℕ} (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂)
    (h₁ : d ∣ Nat.card (ρ₁.comp I.subtype).range)
    (h₂ : Nat.card (ρ₂.comp I.subtype).range ∣ m) (hndvd : ¬ d ∣ m) :
    ¬ ∃ ϕ : H₁ ≃* H₂, ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ := by
  rintro ⟨ϕ, hϕ⟩
  rw [inertia_range_natCard_eq I ρ₁ ρ₂ ϕ hϕ] at h₁; exact hndvd (dvd_trans h₁ h₂)

/-- If $p \ge 5$ is prime, $p \mid |\rho_1(I)|$, and $|\rho_2(I)| \mid 24$, then no group
isomorphism intertwines $\rho_1$ and $\rho_2$ on $I$. -/
theorem not_isomorphic_of_inertia_prime_dvd_of_dvd_24 {G H₁ H₂ : Type*}
    [Group G] [Group H₁] [Group H₂] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (I : Subgroup G)
    (ρ₁ : G →* H₁) (ρ₂ : G →* H₂)
    (h₁ : p ∣ Nat.card (ρ₁.comp I.subtype).range)
    (h₂ : Nat.card (ρ₂.comp I.subtype).range ∣ 24) :
    ¬ ∃ ϕ : H₁ ≃* H₂, ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ :=
  not_isomorphic_of_inertia_dvd_of_not_dvd I ρ₁ ρ₂ h₁ h₂ (not_dvd_24_of_prime_ge_five hp hp5)

/-- Non-isomorphism criterion combining ordinary characteristic-$p$ upper-triangular inertia with
a potential-good-reduction bound dividing $24$. -/
theorem not_isomorphic_of_ordinary_nonsplit_of_dvd_24 {G H₂ R : Type*}
    [Group G] [Group H₂] [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (I : Subgroup G) (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin 2) R) (ρ₂ : G →* H₂)
    (ψ : I →* Rˣ) (hρ₁ : IsUpperTriangularInertiaRep (ρ₁.comp I.subtype) ψ 1)
    (hns : ∃ σ : I, ψ σ = 1 ∧ (ρ₁ σ.1).1 0 1 ≠ 0)
    (h₂ : Nat.card (ρ₂.comp I.subtype).range ∣ 24) :
    ¬ ∃ ϕ : Matrix.GeneralLinearGroup (Fin 2) R ≃* H₂, ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ :=
  not_isomorphic_of_inertia_prime_dvd_of_dvd_24 hp hp5 I ρ₁ ρ₂
    (hρ₁.prime_dvd_natCard_range_of_nonsplit hp hns) h₂

end InertiaArgument

end PaperLib.EllipticGaloisRep

section Witnesses

open PaperLib.EllipticGaloisRep

example :
    krausConductorDefect .good (1 : Unit →* Matrix.GeneralLinearGroup (Fin 2) ℚ) = 0 ∧
      krausConductorDefect .multiplicative (1 : Unit →* Matrix.GeneralLinearGroup (Fin 2) ℚ) = 1 ∧
      krausConductorDefect .additive (1 : Unit →* Matrix.GeneralLinearGroup (Fin 2) ℚ) = 2 := by
  have h0 : tameArtinConductorExp
      (toRepresentation (1 : Unit →* Matrix.GeneralLinearGroup (Fin 2) ℚ)) = 0 :=
    (tameArtinConductorExp_toRepresentation_eq_zero_iff _).mpr fun _ ↦ rfl
  simp [krausConductorDefect_def, h0]

example :
    tameArtinConductorExp (toRepresentation (upperTriangularTransvection (R := ZMod 2))) = 1 ∧
      krausConductorDefect .multiplicative (upperTriangularTransvection (R := ZMod 2)) = 0 ∧
      krausConductorDefect .additive (upperTriangularTransvection (R := ZMod 2)) = 1 := by
  have h1 : tameArtinConductorExp
      (toRepresentation (upperTriangularTransvection (R := ZMod 2))) = 1 :=
    isUpperTriangularInertiaRep_upperTriangularTransvection
      |>.tameArtinConductorExp_eq_one_of_unipotent_nonsplit ⟨Multiplicative.ofAdd 1, by decide⟩
  exact ⟨h1, by simp [krausConductorDefect_multiplicative, h1],
    by simp [krausConductorDefect_additive, h1]⟩

example :
    serreConductorExp (.I 0) 5 = 0 ∧ serreConductorExp (.I 10) 5 = 0 ∧
      serreConductorExp (.I 4) 5 = 1 ∧ serreConductorExp (.IStar 0) 3 = 2 ∧
      serreConductorExp (.IStar 0) 2 = 0 ∧ serreConductorExp (.IStar 3) 2 = 1 ∧
      serreConductorExp .II 3 = 2 ∧ serreConductorExp .III 2 = 1 ∧
      serreConductorExp .III 3 = 2 ∧ serreConductorExp .IV 3 = 1 ∧
      serreConductorExp .IV 5 = 2 := by decide

example :
    IsUpperTriangularInertiaRep (upperTriangularTransvection (R := ZMod 2)) 1 1 ∧
      orderOf (upperTriangularTransvection (R := ZMod 2) (Multiplicative.ofAdd 1)) = 2 ∧
      2 ∣ Nat.card (upperTriangularTransvection (R := ZMod 2)).range :=
  ⟨isUpperTriangularInertiaRep_upperTriangularTransvection,
    isUpperTriangularInertiaRep_upperTriangularTransvection.orderOf_eq_prime_of_char_eq_one
      Nat.prime_two rfl (by simp),
    isUpperTriangularInertiaRep_upperTriangularTransvection.prime_dvd_natCard_range_of_nonsplit
      Nat.prime_two ⟨Multiplicative.ofAdd 1, rfl, by simp⟩⟩

example : ¬ IsUpperTriangularInertiaRep
    (1 : ℤˣ →* Matrix.GeneralLinearGroup (Fin 2) ℤ) (MonoidHom.id ℤˣ) 1 :=
  fun h ↦ absurd (h (-1)).1 (by decide)

example :
    ¬ ∃ ϕ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) ≃* Multiplicative Unit,
        ∀ σ ∈ (⊤ : Subgroup (Multiplicative (ZMod 5))),
          ϕ (upperTriangularTransvection (R := ZMod 5) σ) =
            (1 : Multiplicative (ZMod 5) →* Multiplicative Unit) σ := by
  refine not_isomorphic_of_ordinary_nonsplit_of_dvd_24 (by decide : Nat.Prime 5) (by decide)
    (⊤ : Subgroup (Multiplicative (ZMod 5))) (upperTriangularTransvection (R := ZMod 5))
    (1 : Multiplicative (ZMod 5) →* Multiplicative Unit) 1
    (fun σ ↦ isUpperTriangularInertiaRep_upperTriangularTransvection σ.1)
    ⟨⟨Multiplicative.ofAdd 1, trivial⟩, rfl, by decide⟩ ?_
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨1, OneMemClass.one_mem _⟩⟩⟩]
  exact one_dvd 24

end Witnesses
