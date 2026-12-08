module

public import PaperLib.Analysis.Normed.LipschitzFreeP.PConvexHull
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Pointed Molecular Spaces and the Intrinsic Lipschitz-Free `p`-Norm

This module constructs the pointed molecular vector space
`PaperLib.NormedSpace.MolecularSpace p d o` associated to a pointed distance carrier `(M, d, o)`
and exponent `p : ℝ` (`0 < p ≤ 1`), equips it with its intrinsic `p`-convex atomic infimum norm
`‖·‖`, and proves the discrete coarea cut bound, isometric Dirac embedding, unit-ball `p`-convex
hull theorem, and finite-subspace norm formula:
1. **Pointed molecular carrier, Dirac masses, atoms, linear lifts, and pushforwards**
   (`MolecularSpace`, `delta`, `atom`, `moleculeSet`, `lift`, `eval`, `basisOfNe`, `map`,
   `changeRoot`).
2. **Intrinsic `p`-norm via atomic decompositions** (`normRpow`, `instNorm`, `isPSubadditiveNorm`,
   `norm_smul`, `norm_delta_sub_le`, `norm_lift_le`, `norm_sum_smul_le`, `norm_map_le`).
3. **Discrete coarea cut lower bound, isometric Dirac embedding, and point separation**
   (`coeff_rpow_mul_le_normRpow_of_cut`, `norm_delta_sub`, `norm_delta`, `norm_eq_zero_iff`,
   `isPBanachSpace_of_finite`).
4. **Unit-ball `p`-convex hull, basis norm formula, and finite-subspace reduction**
   (`openUnitBall_subset_pConvexHull_moleculeSet`, `pConvexHull_moleculeSet_eq_closedUnitBall`,
   `norm_eq_sInf_basis_moleculeSet`, `norm_sum_delta_eq_sInf_finset`,
   `norm_sum_delta_eq_sInf_finite_set`).
5. **Positive and negative `[Nontrivial]` witnesses**: `(ℝ, dist, 0)`,
   `(ℝ, |· - ·| ^ (1 / p), 0)`, `{0, 1} ⊆ ℝ`, and genuine pseudometric failure of faithfulness.

## Main definitions

* `PaperLib.NormedSpace.MolecularSpace`, `PaperLib.NormedSpace.MolecularSpace.toFinsuppEquiv`,
  `PaperLib.NormedSpace.MolecularSpace.toFinsuppLinearEquiv`,
  `PaperLib.NormedSpace.MolecularSpace.coeff`, `PaperLib.NormedSpace.MolecularSpace.delta`,
  `PaperLib.NormedSpace.MolecularSpace.atom`, `PaperLib.NormedSpace.MolecularSpace.moleculeSet`,
  `PaperLib.NormedSpace.MolecularSpace.lift`, `PaperLib.NormedSpace.MolecularSpace.eval`,
  `PaperLib.NormedSpace.MolecularSpace.basisOfNe`, `PaperLib.NormedSpace.MolecularSpace.map`,
  `PaperLib.NormedSpace.MolecularSpace.changeRoot`,
  `PaperLib.NormedSpace.MolecularSpace.normRpowSet`,
  `PaperLib.NormedSpace.MolecularSpace.normRpow`,
  `PaperLib.NormedSpace.MolecularSpace.instNorm`

## Main results

* `PaperLib.NormedSpace.MolecularSpace.ext`,
  `PaperLib.NormedSpace.MolecularSpace.sum_toFinsupp_support_delta`,
  `PaperLib.NormedSpace.MolecularSpace.finrank_eq_card_sub_one`,
  `PaperLib.NormedSpace.MolecularSpace.norm_def`,
  `PaperLib.NormedSpace.MolecularSpace.normRpow_changeRoot`,
  `PaperLib.NormedSpace.MolecularSpace.norm_changeRoot`,
  `PaperLib.NormedSpace.MolecularSpace.normRpow_smul`,
  `PaperLib.NormedSpace.MolecularSpace.norm_smul`,
  `PaperLib.NormedSpace.MolecularSpace.normRpow_add_le`,
  `PaperLib.NormedSpace.MolecularSpace.isPSubadditiveNorm`,
  `PaperLib.NormedSpace.MolecularSpace.norm_delta_sub_le`,
  `PaperLib.NormedSpace.MolecularSpace.norm_lift_le`,
  `PaperLib.NormedSpace.MolecularSpace.norm_sum_smul_le`,
  `PaperLib.NormedSpace.MolecularSpace.abs_eval_le`,
  `PaperLib.NormedSpace.MolecularSpace.norm_map_le`,
  `PaperLib.NormedSpace.MolecularSpace.coeff_rpow_mul_le_normRpow_of_cut`,
  `PaperLib.NormedSpace.MolecularSpace.normRpow_delta_sub`,
  `PaperLib.NormedSpace.MolecularSpace.norm_delta_sub`,
  `PaperLib.NormedSpace.MolecularSpace.norm_delta`,
  `PaperLib.NormedSpace.MolecularSpace.norm_atom`,
  `PaperLib.NormedSpace.MolecularSpace.norm_eq_zero_iff`,
  `PaperLib.NormedSpace.MolecularSpace.normRpow_eq_zero_iff`,
  `PaperLib.NormedSpace.MolecularSpace.isPBanachSpace_of_finite`,
  `PaperLib.NormedSpace.MolecularSpace.openUnitBall_subset_pConvexHull_moleculeSet`,
  `PaperLib.NormedSpace.MolecularSpace.pConvexHull_moleculeSet_eq_closedUnitBall`,
  `PaperLib.NormedSpace.MolecularSpace.exists_basis_moleculeSet_norm_rpow_eq_sum`,
  `PaperLib.NormedSpace.MolecularSpace.norm_eq_sInf_basis_moleculeSet`,
  `PaperLib.NormedSpace.MolecularSpace.norm_map_subtype_le`,
  `PaperLib.NormedSpace.MolecularSpace.norm_sum_delta_eq_sInf_finset`,
  `PaperLib.NormedSpace.MolecularSpace.norm_sum_delta_eq_sInf_finite_set`,
  `PaperLib.NormedSpace.MolecularSpace.norm_delta_sub_real`,
  `PaperLib.NormedSpace.MolecularSpace.norm_delta_sub_abs_rpow_inv`,
  `PaperLib.NormedSpace.MolecularSpace.isPBanachSpace_twoPoint`,
  `PaperLib.NormedSpace.MolecularSpace.exists_ne_zero_norm_eq_zero_of_pseudometric`

## References

* F. Albiac, J. L. Ansorena, M. Cúth, and M. Doucha, *Lipschitz free p-spaces for 0 < p < 1*,
  Israel J. Math. **240** (2020), no. 1, 65–98, DOI `10.1007/s11856-020-2061-5`.
* F. Albiac, J. L. Ansorena, M. Cúth, and M. Doucha, *Embeddability of `ℓ_p` and bases in
  Lipschitz free p-spaces for `0 < p ≤ 1`*, J. Funct. Anal. **278** (2020), no. 4, 108354,
  DOI `10.1016/j.jfa.2019.108354`.
* N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, Cambridge Univ. Press, 1984,
  DOI `10.1017/cbo9780511662447`.
-/

public section

open Filter Finset Function Set
open scoped Topology

universe u v

namespace PaperLib.NormedSpace

open _root_.NormedSpace

/-! ### 1. Pointed Molecular Carrier, Dirac Elements, Atoms, and Evaluation -/

/-- The pointed *molecular vector space* (finitely supported pointed measures) over `(M, d, o)` with
exponent parameter `p : ℝ`, represented as finitely supported real-valued functions on
`{x : M // x ≠ o}`. -/
structure MolecularSpace (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) : Type u where
  /-- Construct an element of `MolecularSpace p d o` from a finitely supported function off `o`. -/
  ofFinsupp ::
  /-- Underlying finitely supported coordinate function on `{x : M // x ≠ o}`. -/
  toFinsupp : {x : M // x ≠ o} →₀ ℝ

namespace MolecularSpace

section Algebraic

variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}

@[ext]
theorem ext {μ ν : MolecularSpace p d o} (h : μ.toFinsupp = ν.toFinsupp) : μ = ν := by
  cases μ; cases ν; congr

/-- Bijection between `MolecularSpace p d o` and `{x : M // x ≠ o} →₀ ℝ`. -/
def toFinsuppEquiv (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    MolecularSpace p d o ≃ ({x : M // x ≠ o} →₀ ℝ) :=
  ⟨toFinsupp, ofFinsupp, fun μ ↦ by cases μ; rfl, fun _ ↦ rfl⟩

@[simp] theorem toFinsupp_ofFinsupp (f : {x : M // x ≠ o} →₀ ℝ) :
    (ofFinsupp f : MolecularSpace p d o).toFinsupp = f := rfl

@[simp] theorem ofFinsupp_toFinsupp (μ : MolecularSpace p d o) :
    ofFinsupp μ.toFinsupp = μ := by cases μ; rfl

noncomputable instance instAddCommGroup : AddCommGroup (MolecularSpace p d o) :=
  (toFinsuppEquiv p d o).addCommGroup

noncomputable instance instModule : Module ℝ (MolecularSpace p d o) :=
  (toFinsuppEquiv p d o).addEquiv.module ℝ

@[simp] theorem toFinsupp_zero : (0 : MolecularSpace p d o).toFinsupp = 0 := by rfl

@[simp] theorem toFinsupp_add (μ ν : MolecularSpace p d o) :
    (μ + ν).toFinsupp = μ.toFinsupp + ν.toFinsupp := by rfl

@[simp] theorem toFinsupp_neg (μ : MolecularSpace p d o) :
    (-μ).toFinsupp = -μ.toFinsupp := by rfl

@[simp] theorem toFinsupp_sub (μ ν : MolecularSpace p d o) :
    (μ - ν).toFinsupp = μ.toFinsupp - ν.toFinsupp := by rfl

@[simp] theorem toFinsupp_smul (c : ℝ) (μ : MolecularSpace p d o) :
    (c • μ).toFinsupp = c • μ.toFinsupp := by rfl

@[simp] theorem toFinsupp_sum {ι : Type*} (s : Finset ι) (g : ι → MolecularSpace p d o) :
    (∑ i ∈ s, g i).toFinsupp = ∑ i ∈ s, (g i).toFinsupp :=
  map_sum (AddMonoidHom.mk' toFinsupp toFinsupp_add) g s

/-- Real-linear isomorphism `MolecularSpace p d o ≃ₗ[ℝ] ({x : M // x ≠ o} →₀ ℝ)`. -/
noncomputable def toFinsuppLinearEquiv (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    MolecularSpace p d o ≃ₗ[ℝ] ({x : M // x ≠ o} →₀ ℝ) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv := ofFinsupp_toFinsupp
  right_inv := toFinsupp_ofFinsupp
  map_add' := toFinsupp_add
  map_smul' := toFinsupp_smul

@[simp] theorem toFinsuppLinearEquiv_apply (μ : MolecularSpace p d o) :
    toFinsuppLinearEquiv p d o μ = μ.toFinsupp := by rfl

@[simp] theorem toFinsuppLinearEquiv_symm_apply (f : {x : M // x ≠ o} →₀ ℝ) :
    (toFinsuppLinearEquiv p d o).symm f = ofFinsupp f := by rfl

/-- Coordinate coefficient of `μ : MolecularSpace p d o` at `x : M` (`0` at `x = o`). -/
noncomputable def coeff (μ : MolecularSpace p d o) (x : M) : ℝ := by
  classical exact if hx : x = o then 0 else μ.toFinsupp ⟨x, hx⟩

theorem coeff_def (μ : MolecularSpace p d o) (x : M) :
    μ.coeff x = by classical exact if hx : x = o then 0 else μ.toFinsupp ⟨x, hx⟩ := by rfl

@[simp] theorem coeff_root (μ : MolecularSpace p d o) : μ.coeff o = 0 := by
  classical simp [coeff_def]

@[simp] theorem coeff_of_ne (μ : MolecularSpace p d o) {x : M} (hx : x ≠ o) :
    μ.coeff x = μ.toFinsupp ⟨x, hx⟩ := by classical simp [coeff_def, hx]

@[simp] theorem coeff_zero (x : M) : (0 : MolecularSpace p d o).coeff x = 0 := by
  rcases eq_or_ne x o with rfl | hx <;> simp [*]

@[simp] theorem coeff_add (μ ν : MolecularSpace p d o) (x : M) :
    (μ + ν).coeff x = μ.coeff x + ν.coeff x := by
  rcases eq_or_ne x o with rfl | hx <;> simp [*]

@[simp] theorem coeff_neg (μ : MolecularSpace p d o) (x : M) :
    (-μ).coeff x = -μ.coeff x := by
  rcases eq_or_ne x o with rfl | hx <;> simp [*]

@[simp] theorem coeff_sub (μ ν : MolecularSpace p d o) (x : M) :
    (μ - ν).coeff x = μ.coeff x - ν.coeff x := by
  rcases eq_or_ne x o with rfl | hx <;> simp [*]

@[simp] theorem coeff_smul (c : ℝ) (μ : MolecularSpace p d o) (x : M) :
    (c • μ).coeff x = c * μ.coeff x := by
  rcases eq_or_ne x o with rfl | hx <;> simp [*]

@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (g : ι → MolecularSpace p d o) (x : M) :
    (∑ i ∈ s, g i).coeff x = ∑ i ∈ s, (g i).coeff x :=
  map_sum (AddMonoidHom.mk' (fun μ : MolecularSpace p d o ↦ μ.coeff x)
    (fun μ ν ↦ coeff_add μ ν x)) g s

theorem ext_coeff {μ ν : MolecularSpace p d o} (h : ∀ x : M, μ.coeff x = ν.coeff x) : μ = ν := by
  ext ⟨x, hx⟩; simpa only [coeff_of_ne _ hx] using h x

/-- The pointed Dirac element `δ(x) : MolecularSpace p d o`, equal to `0` at `x = o` and the unit
basis vector at `⟨x, hx⟩` for `x ≠ o`. -/
noncomputable def delta (x : M) : MolecularSpace p d o := by
  classical exact if hx : x = o then 0 else ofFinsupp (Finsupp.single ⟨x, hx⟩ 1)

theorem delta_def (x : M) :
    (delta x : MolecularSpace p d o) = by
      classical exact if hx : x = o then 0 else ofFinsupp (Finsupp.single ⟨x, hx⟩ 1) := by rfl

@[simp] theorem delta_root : (delta o : MolecularSpace p d o) = 0 := by classical simp [delta_def]

theorem delta_of_ne {x : M} (hx : x ≠ o) :
    (delta x : MolecularSpace p d o) = by
      classical exact ofFinsupp (Finsupp.single ⟨x, hx⟩ 1) := by
  classical simp [delta_def, hx]

theorem coeff_delta_self {x : M} (hx : x ≠ o) :
    (delta x : MolecularSpace p d o).coeff x = 1 := by classical simp [delta_of_ne hx, hx]

theorem coeff_delta [DecidableEq M] (x y : M) :
    (delta x : MolecularSpace p d o).coeff y =
      if y = o then 0 else if x = y then 1 else 0 := by
  by_cases hy : y = o
  · simp [hy]
  · by_cases hx : x = o
    · rw [hx, delta_root, coeff_zero]; simp [hy, Ne.symm hy]
    · classical
      simp only [delta_of_ne hx, coeff_of_ne _ hy, hy, ↓reduceIte,
        Finsupp.single_apply, Subtype.mk.injEq]

/-- Normalized elementary molecule `m_{x, y} = (d x y)⁻¹ • (δ(x) - δ(y))` (`0` when `x = y`). -/
noncomputable def atom (x y : M) : MolecularSpace p d o := by
  classical exact if x = y then 0 else (d x y)⁻¹ • (delta x - delta y)

theorem atom_def (x y : M) :
    (atom x y : MolecularSpace p d o) = by
      classical exact if x = y then 0 else (d x y)⁻¹ • (delta x - delta y) := by rfl

@[simp] theorem atom_self (x : M) : (atom x x : MolecularSpace p d o) = 0 := by
  classical simp [atom_def]

theorem atom_of_ne {x y : M} (hxy : x ≠ y) :
    (atom x y : MolecularSpace p d o) = (d x y)⁻¹ • (delta x - delta y) := by
  classical simp [atom_def, hxy]

theorem atom_neg (hd_symm : ∀ x y, d x y = d y x) (x y : M) :
    -(atom x y : MolecularSpace p d o) = atom y x := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [atom_of_ne hxy, atom_of_ne (Ne.symm hxy), hd_symm x y, ← smul_neg, neg_sub]

/-- The set of elementary molecules `{atom x y | x ≠ y}` in `MolecularSpace p d o`. -/
def moleculeSet (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) : Set (MolecularSpace p d o) :=
  {μ | ∃ x y : M, x ≠ y ∧ atom x y = μ}

theorem moleculeSet_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    moleculeSet p d o = {μ | ∃ x y : M, x ≠ y ∧ atom x y = μ} := by rfl

@[grind =] theorem mem_moleculeSet_iff {μ : MolecularSpace p d o} :
    μ ∈ moleculeSet p d o ↔ ∃ x y : M, x ≠ y ∧ atom x y = μ := by rfl

theorem atom_mem_moleculeSet {x y : M} (hxy : x ≠ y) :
    (atom x y : MolecularSpace p d o) ∈ moleculeSet p d o := ⟨x, y, hxy, rfl⟩

/-- Pointed linear lift `lift f : MolecularSpace p d o →ₗ[ℝ] Y` into any real vector space `Y`,
sending `delta x ↦ f x - f o`. -/
noncomputable def lift {Y : Type v} [AddCommGroup Y] [Module ℝ Y] (f : M → Y) :
    MolecularSpace p d o →ₗ[ℝ] Y :=
  (Finsupp.linearCombination ℝ (fun u : {x : M // x ≠ o} ↦ f u.1 - f o)).comp
    (toFinsuppLinearEquiv p d o).toLinearMap

theorem lift_def {Y : Type v} [AddCommGroup Y] [Module ℝ Y] (f : M → Y) :
    lift (p := p) (d := d) (o := o) f =
      (Finsupp.linearCombination ℝ (fun u : {x : M // x ≠ o} ↦ f u.1 - f o)).comp
        (toFinsuppLinearEquiv p d o).toLinearMap := by rfl

@[simp] theorem lift_delta {Y : Type v} [AddCommGroup Y] [Module ℝ Y] (f : M → Y) (x : M) :
    lift (p := p) (d := d) (o := o) f (delta x) = f x - f o := by
  classical
  by_cases hx : x = o
  · subst hx; simp [lift_def]
  · simp [lift_def, delta_of_ne hx]

@[simp] theorem lift_delta_sub {Y : Type v} [AddCommGroup Y] [Module ℝ Y] (f : M → Y) (x y : M) :
    lift (p := p) (d := d) (o := o) f (delta x - delta y) = f x - f y := by
  rw [map_sub, lift_delta, lift_delta, sub_sub_sub_cancel_right]

theorem lift_atom {Y : Type v} [AddCommGroup Y] [Module ℝ Y] (f : M → Y) {x y : M} (hxy : x ≠ y) :
    lift (p := p) (d := d) (o := o) f (atom x y) = (d x y)⁻¹ • (f x - f y) := by
  rw [atom_of_ne hxy, map_smul, lift_delta_sub]

/-- Pointed scalar evaluation `eval f : MolecularSpace p d o →ₗ[ℝ] ℝ`, sending
`delta x ↦ f x - f o`. -/
noncomputable def eval (f : M → ℝ) : MolecularSpace p d o →ₗ[ℝ] ℝ := lift f

theorem eval_def (f : M → ℝ) : eval (p := p) (d := d) (o := o) f = lift f := by rfl

@[simp] theorem eval_delta (f : M → ℝ) (x : M) :
    eval (p := p) (d := d) (o := o) f (delta x) = f x - f o := lift_delta f x

@[simp] theorem eval_delta_sub (f : M → ℝ) (x y : M) :
    eval (p := p) (d := d) (o := o) f (delta x - delta y) = f x - f y := lift_delta_sub f x y

theorem eval_atom (f : M → ℝ) {x y : M} (hxy : x ≠ y) :
    eval (p := p) (d := d) (o := o) f (atom x y) = (d x y)⁻¹ * (f x - f y) := by
  rw [eval_def]; simpa only [smul_eq_mul] using lift_atom (p := p) (d := d) (o := o) f hxy

/-- Canonical algebraic basis `{delta u.1}_{u : {x : M // x ≠ o}}` of `MolecularSpace p d o`. -/
noncomputable def basisOfNe (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    Module.Basis {x : M // x ≠ o} ℝ (MolecularSpace p d o) :=
  (Finsupp.basisSingleOne).map (toFinsuppLinearEquiv p d o).symm

@[simp] theorem basisOfNe_apply (u : {x : M // x ≠ o}) :
    basisOfNe p d o u = delta u.1 := by simp [basisOfNe, delta_of_ne u.2]

@[simp] theorem basisOfNe_repr_apply (μ : MolecularSpace p d o) (u : {x : M // x ≠ o}) :
    (basisOfNe p d o).repr μ u = μ.coeff u.1 := by simp [basisOfNe, coeff_of_ne _ u.2]

/-- Decomposition of any molecular element over its finite coordinate support. -/
theorem sum_toFinsupp_support_delta (μ : MolecularSpace p d o) :
    ∑ u ∈ μ.toFinsupp.support, μ.toFinsupp u • delta u.1 = μ := by
  ext v
  simp only [toFinsupp_sum, toFinsupp_smul]
  have hcongr :
      ∑ u ∈ μ.toFinsupp.support, μ.toFinsupp u • (delta u.1 : MolecularSpace p d o).toFinsupp =
        μ.toFinsupp.sum Finsupp.single :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [delta_of_ne u.2, toFinsupp_ofFinsupp, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hcongr, Finsupp.sum_single]

/-- Functorial linear pushforward `map g : MolecularSpace p d o →ₗ[ℝ] MolecularSpace p dN oN`
along any map `g : M → N`, sending `delta x ↦ delta (g x) - delta (g o)`. -/
noncomputable def map {N : Type v} {dN : N → N → ℝ} {oN : N} (g : M → N) :
    MolecularSpace p d o →ₗ[ℝ] MolecularSpace p dN oN :=
  lift (fun x ↦ delta (g x))

theorem map_def {N : Type v} {dN : N → N → ℝ} {oN : N} (g : M → N) :
    map (p := p) (d := d) (o := o) (dN := dN) (oN := oN) g = lift (fun x ↦ delta (g x)) := by rfl

@[simp] theorem map_delta_apply {N : Type v} {dN : N → N → ℝ} {oN : N} (g : M → N) (x : M) :
    map (p := p) (d := d) (o := o) (dN := dN) (oN := oN) g (delta x) =
      delta (g x) - delta (g o) := by simp [map_def]

theorem map_delta_of_eq {N : Type v} {dN : N → N → ℝ} {oN : N} (g : M → N) (hg : g o = oN)
    (x : M) :
    map (p := p) (d := d) (o := o) (dN := dN) (oN := oN) g (delta x) = delta (g x) := by
  simp [map_def, hg]

@[simp] theorem map_delta_sub {N : Type v} {dN : N → N → ℝ} {oN : N} (g : M → N) (x y : M) :
    map (p := p) (d := d) (o := o) (dN := dN) (oN := oN) g (delta x - delta y) =
      delta (g x) - delta (g y) := by simp [map_def]

theorem map_atom_of_dist_eq {N : Type v} {dN : N → N → ℝ} {oN : N} {g : M → N}
    {x y : M} (hxy : x ≠ y) (hgxy : g x ≠ g y) (hd_eq : dN (g x) (g y) = d x y) :
    map (p := p) (d := d) (o := o) (dN := dN) (oN := oN) g (atom x y) = atom (g x) (g y) := by
  rw [atom_of_ne hxy, atom_of_ne hgxy, map_smul, map_delta_sub, hd_eq]

/-- Injectivity of `map g` whenever `g : M → N` is injective and preserves the basepoint. -/
theorem map_injective {N : Type v} {dN : N → N → ℝ} {oN : N} {g : M → N}
    (hginj : Function.Injective g) (hgo : g o = oN) :
    Function.Injective (map (p := p) (d := d) (o := o) (dN := dN) (oN := oN) g) := by
  classical
  refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun μ hμ ↦ ?_)
  rw [LinearMap.mem_ker] at hμ
  ext u
  rw [toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hgu_ne : g u.1 ≠ oN := fun h ↦ u.2 (hginj (h.trans hgo.symm))
  have h0 : (map (p := p) (d := d) (o := o) (dN := dN) (oN := oN) g μ).coeff (g u.1) = 0 := by
    rw [hμ, coeff_zero]
  rw [← μ.sum_toFinsupp_support_delta, map_sum, coeff_sum] at h0
  by_cases humem : u ∈ μ.toFinsupp.support
  · rw [← Finset.add_sum_erase _ _ humem, map_smul, map_delta_of_eq g hgo, coeff_smul,
      coeff_delta_self hgu_ne, mul_one,
      Finset.sum_eq_zero fun v hv ↦ by
        have hgvu : g v.1 ≠ g u.1 := fun h ↦
          (Finset.mem_erase.mp hv).1 (Subtype.ext (hginj h))
        rw [map_smul, map_delta_of_eq g hgo, coeff_smul, coeff_delta]
        simp [hgu_ne, hgvu], add_zero] at h0
    exact h0
  · exact Finsupp.notMem_support_iff.mp humem

/-- Basepoint-change linear isomorphism `changeRoot o' : MolecularSpace p d o ≃ₗ[ℝ]
MolecularSpace p d o'`, sending `delta x ↦ delta x - delta o`. -/
noncomputable def changeRoot (o' : M) : MolecularSpace p d o ≃ₗ[ℝ] MolecularSpace p d o' :=
  LinearEquiv.ofLinearMap
    (map (p := p) (d := d) (o := o) (dN := d) (oN := o') id)
    (map (p := p) (d := d) (o := o') (dN := d) (oN := o) id)
    ((basisOfNe p d o').ext fun u ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        basisOfNe_apply, map_delta_apply, map_delta_sub, delta_root, sub_zero])
    ((basisOfNe p d o).ext fun u ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        basisOfNe_apply, map_delta_apply, map_delta_sub, delta_root, sub_zero])

@[simp] theorem changeRoot_delta_sub (o' x y : M) :
    changeRoot (p := p) (d := d) (o := o) o' (delta x - delta y) = delta x - delta y := by
  simp [changeRoot]

@[simp] theorem changeRoot_atom (o' x y : M) :
    changeRoot (p := p) (d := d) (o := o) o' (atom x y) = atom x y := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [changeRoot, atom_of_ne hxy]

instance instFiniteDimensional [Finite M] : FiniteDimensional ℝ (MolecularSpace p d o) :=
  Module.Finite.equiv (toFinsuppLinearEquiv p d o).symm

theorem finrank_eq_card_sub_one [Fintype M] :
    Module.finrank ℝ (MolecularSpace p d o) = Fintype.card M - 1 := by
  classical
  let _ : Unique {x : M // x = o} := ⟨⟨⟨o, rfl⟩⟩, fun u ↦ Subtype.ext u.2⟩
  rw [Module.finrank_eq_card_basis (basisOfNe p d o), Fintype.card_subtype_compl,
    @Fintype.card_unique {x : M // x = o} _ _]

end Algebraic

/-! ### 2. Intrinsic `p`-Norm via Atomic Decompositions -/

section NormUpper

variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}

/-- Set of `p`-sums `∑ i, |c i| ^ p` over all finite molecular decompositions
`μ = ∑ i, c i • atom (x i) (y i)` with `x i ≠ y i`. -/
def normRpowSet (μ : MolecularSpace p d o) : Set ℝ :=
  {s : ℝ | ∃ (n : ℕ) (c : Fin n → ℝ) (x y : Fin n → M),
    (∀ i, x i ≠ y i) ∧ μ = ∑ i, c i • atom (x i) (y i) ∧ s = ∑ i, |c i| ^ p}

theorem normRpowSet_def (μ : MolecularSpace p d o) :
    μ.normRpowSet =
      {s : ℝ | ∃ (n : ℕ) (c : Fin n → ℝ) (x y : Fin n → M),
        (∀ i, x i ≠ y i) ∧ μ = ∑ i, c i • atom (x i) (y i) ∧ s = ∑ i, |c i| ^ p} := by rfl

/-- Exact `p`-th power infimum `normRpow μ = sInf (normRpowSet μ)` of the molecular `p`-norm. -/
noncomputable def normRpow (μ : MolecularSpace p d o) : ℝ := sInf μ.normRpowSet

theorem normRpow_def (μ : MolecularSpace p d o) :
    μ.normRpow =
      sInf {s : ℝ | ∃ (n : ℕ) (c : Fin n → ℝ) (x y : Fin n → M),
        (∀ i, x i ≠ y i) ∧ μ = ∑ i, c i • atom (x i) (y i) ∧ s = ∑ i, |c i| ^ p} := by rfl

/-- Canonical `p`-norm `‖μ‖ = (normRpow μ) ^ (1 / p)` on `MolecularSpace p d o`. -/
noncomputable instance instNorm : Norm (MolecularSpace p d o) where
  norm μ := (μ.normRpow) ^ (1 / p)

theorem norm_def (μ : MolecularSpace p d o) : ‖μ‖ = (μ.normRpow) ^ (1 / p) := by rfl

private lemma bddBelow_normRpowSet (μ : MolecularSpace p d o) : BddBelow μ.normRpowSet :=
  ⟨0, by rintro s ⟨_, c, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun i _ ↦
    Real.rpow_nonneg (abs_nonneg (c i)) p⟩

/-- Every element of `MolecularSpace p d o` admits at least one finite molecular decomposition
whenever `d` separates distinct points from `o` (`∀ x ≠ o, d x o ≠ 0`). -/
theorem normRpowSet_nonempty (hd : ∀ x : M, x ≠ o → d x o ≠ 0) (μ : MolecularSpace p d o) :
    μ.normRpowSet.Nonempty := by
  classical
  let S := μ.toFinsupp.support
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨_, S.card, fun i ↦ μ.toFinsupp (e i).1 * d (e i).1.1 o,
    fun i ↦ (e i).1.1, fun _ ↦ o, fun i ↦ (e i).1.2, ?_, rfl⟩
  conv_lhs => rw [← μ.sum_toFinsupp_support_delta]
  refine Finset.sum_bij (fun (u : {x : M // x ≠ o}) (hu : u ∈ S) ↦ e.symm ⟨u, hu⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective h))
    (fun i _ ↦ ⟨(e i).1, (e i).2, e.symm_apply_apply i⟩)
    (fun u _ ↦ ?_)
  dsimp only
  rw [e.apply_symm_apply, atom_of_ne u.2, delta_root, sub_zero, smul_smul,
    mul_inv_cancel_right₀ (hd u.1 u.2)]

theorem normRpow_nonneg (μ : MolecularSpace p d o) : 0 ≤ μ.normRpow :=
  Real.sInf_nonneg fun _ ⟨_, c, _, _, _, _, hs⟩ ↦
    hs ▸ Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (c i)) p

theorem norm_nonneg (μ : MolecularSpace p d o) : 0 ≤ ‖μ‖ :=
  Real.rpow_nonneg (normRpow_nonneg μ) (1 / p)

@[simp] theorem normRpow_zero : (0 : MolecularSpace p d o).normRpow = 0 :=
  le_antisymm (csInf_le (bddBelow_normRpowSet 0)
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp, by simp⟩)
    (normRpow_nonneg 0)

@[simp] theorem norm_zero (hp : 0 < p) : ‖(0 : MolecularSpace p d o)‖ = 0 := by
  rw [norm_def, normRpow_zero, Real.zero_rpow (one_div_ne_zero hp.ne')]

theorem norm_rpow_eq_normRpow (hp : 0 < p) (μ : MolecularSpace p d o) :
    ‖μ‖ ^ p = μ.normRpow := by
  rw [norm_def, ← Real.rpow_mul (normRpow_nonneg μ), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Basepoint invariance of `normRpow`: `changeRoot o'` preserves `normRpow` identically. -/
@[simp] theorem normRpow_changeRoot (o' : M) (μ : MolecularSpace p d o) :
    (changeRoot (p := p) (d := d) (o := o) o' μ).normRpow = μ.normRpow := by
  have hset : (changeRoot (p := p) (d := d) (o := o) o' μ).normRpowSet = μ.normRpowSet := by
    ext s; refine ⟨?_, ?_⟩
    · rintro ⟨n, c, x, y, hxy, hμ', rfl⟩
      refine ⟨n, c, x, y, hxy, (changeRoot (p := p) (d := d) (o := o) o').injective ?_, rfl⟩
      rw [hμ', map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, changeRoot_atom]
    · rintro ⟨n, c, x, y, hxy, rfl, rfl⟩
      refine ⟨n, c, x, y, hxy, ?_, rfl⟩
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, changeRoot_atom]
  rw [normRpow, normRpow, hset]

/-- Basepoint invariance of the molecular `p`-norm `‖·‖`. -/
@[simp] theorem norm_changeRoot (o' : M) (μ : MolecularSpace p d o) :
    ‖changeRoot (p := p) (d := d) (o := o) o' μ‖ = ‖μ‖ := by
  rw [norm_def, norm_def, normRpow_changeRoot]

/-- Upper bound on `normRpow μ` from any explicit molecular representation. -/
theorem normRpow_le_of_rep {n : ℕ} {c : Fin n → ℝ} {x y : Fin n → M}
    (hxy : ∀ i, x i ≠ y i) {μ : MolecularSpace p d o}
    (hμ : μ = ∑ i, c i • atom (x i) (y i)) :
    μ.normRpow ≤ ∑ i, |c i| ^ p :=
  csInf_le (bddBelow_normRpowSet μ) ⟨n, c, x, y, hxy, hμ, rfl⟩

/-- `normRpow (a • μ) = |a| ^ p * normRpow μ` for `0 < p` when distinct points have nonzero
distance to `o`. -/
theorem normRpow_smul (hp : 0 < p) (hd : ∀ x : M, x ≠ o → d x o ≠ 0) (a : ℝ)
    (μ : MolecularSpace p d o) :
    (a • μ).normRpow = |a| ^ p * μ.normRpow := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, abs_zero, Real.zero_rpow hp.ne', zero_mul, normRpow_zero]
  · have hle : ∀ (b : ℝ) (ν : MolecularSpace p d o), b ≠ 0 →
        (b • ν).normRpow ≤ |b| ^ p * ν.normRpow := fun b ν hb ↦ by
      have hbp : 0 < |b| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hb) p
      rw [← div_le_iff₀' hbp]
      refine le_csInf (normRpowSet_nonempty hd ν) ?_
      rintro _ ⟨n, c, x, y, hxy, rfl, rfl⟩
      rw [div_le_iff₀' hbp, Finset.smul_sum, Finset.mul_sum]
      simp_rw [smul_smul, ← Real.mul_rpow (abs_nonneg b) (abs_nonneg _), ← abs_mul]
      exact normRpow_le_of_rep hxy rfl
    have hinv := hle a⁻¹ (a • μ) (inv_ne_zero ha)
    rw [inv_smul_smul₀ ha, abs_inv, Real.inv_rpow (abs_nonneg a)] at hinv
    exact le_antisymm (hle a μ ha)
      ((le_inv_mul_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr ha) p)).mp hinv)

/-- Real scalar homogeneity of the molecular `p`-norm: `‖a • μ‖ = |a| * ‖μ‖`. -/
theorem norm_smul (hp : 0 < p) (hd : ∀ x : M, x ≠ o → d x o ≠ 0) (a : ℝ)
    (μ : MolecularSpace p d o) :
    ‖a • μ‖ = |a| * ‖μ‖ := by
  rw [norm_def, norm_def, normRpow_smul hp hd a μ,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg a) p) (normRpow_nonneg μ),
    ← Real.rpow_mul (abs_nonneg a), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem norm_neg (hp : 0 < p) (hd : ∀ x : M, x ≠ o → d x o ≠ 0) (μ : MolecularSpace p d o) :
    ‖-μ‖ = ‖μ‖ := by
  rw [← neg_one_smul ℝ μ, norm_smul hp hd, abs_neg, abs_one, one_mul]

/-- Binary subadditivity of `normRpow`: `normRpow (μ + ν) ≤ normRpow μ + normRpow ν`. -/
theorem normRpow_add_le (hd : ∀ x : M, x ≠ o → d x o ≠ 0) (μ ν : MolecularSpace p d o) :
    (μ + ν).normRpow ≤ μ.normRpow + ν.normRpow := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨n₁, c₁, x₁, y₁, hxy₁, hμ, rfl⟩, hs₁⟩ :=
    exists_lt_of_csInf_lt (normRpowSet_nonempty hd μ)
      (lt_add_of_pos_right μ.normRpow (half_pos hε))
  obtain ⟨_, ⟨n₂, c₂, x₂, y₂, hxy₂, hν, rfl⟩, hs₂⟩ :=
    exists_lt_of_csInf_lt (normRpowSet_nonempty hd ν)
      (lt_add_of_pos_right ν.normRpow (half_pos hε))
  have hcat : (μ + ν).normRpow ≤ (∑ i, |c₁ i| ^ p) + ∑ j, |c₂ j| ^ p := by
    refine (normRpow_le_of_rep (n := n₁ + n₂) (c := Fin.addCases c₁ c₂)
      (x := Fin.addCases x₁ x₂) (y := Fin.addCases y₁ y₂)
      (fun k ↦ Fin.addCases (fun i ↦ by simp [hxy₁ i]) (fun j ↦ by simp [hxy₂ j]) k)
      ?_).trans_eq ?_
    · rw [Fin.sum_univ_add, hμ, hν]; simp only [Fin.addCases_left, Fin.addCases_right]
    · rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]
  linarith

/-- Whenever `0 < p ≤ 1` and `∀ x ≠ o, d x o ≠ 0`, `MolecularSpace p d o` satisfies
`IsPSubadditiveNorm (MolecularSpace p d o) p`. -/
theorem isPSubadditiveNorm (hp0 : 0 < p) (hp1 : p ≤ 1) (hd : ∀ x : M, x ≠ o → d x o ≠ 0) :
    IsPSubadditiveNorm (MolecularSpace p d o) p := by
  rw [isPSubadditiveNorm_iff]
  refine ⟨hp0, hp1, norm_nonneg, fun μ ν ↦ ?_⟩
  simp_rw [norm_rpow_eq_normRpow hp0]
  exact normRpow_add_le hd μ ν

/-- Every molecule `atom x y` (`x ≠ y`) has `‖atom x y‖ ≤ 1` for `0 < p`. -/
theorem norm_atom_le_one (hp : 0 < p) {x y : M} (hxy : x ≠ y) :
    ‖(atom x y : MolecularSpace p d o)‖ ≤ 1 := by
  have hrpow : (atom x y : MolecularSpace p d o).normRpow ≤ 1 := by
    simpa using normRpow_le_of_rep (n := 1) (c := fun _ ↦ 1) (x := fun _ ↦ x)
      (y := fun _ ↦ y) (fun _ ↦ hxy) (by simp)
  exact (Real.rpow_le_rpow (normRpow_nonneg _) hrpow (one_div_pos.mpr hp).le).trans_eq
    (Real.one_rpow _)

/-- `moleculeSet p d o` is contained in the closed unit ball `{μ | ‖μ‖ ≤ 1}` for `0 < p`. -/
theorem moleculeSet_subset_closedUnitBall (hp : 0 < p) :
    moleculeSet p d o ⊆ {μ : MolecularSpace p d o | ‖μ‖ ≤ 1} := by
  rintro _ ⟨x, y, hxy, rfl⟩; exact norm_atom_le_one hp hxy

/-- Upper distance bound `‖delta x - delta y‖ ≤ d x y` for any `p`-metric `d`. -/
theorem norm_delta_sub_le (hd : PaperLib.Metric.IsPMetric p d) (x y : M) :
    ‖(delta x - delta y : MolecularSpace p d o)‖ ≤ d x y := by
  by_cases hxy : x = y
  · subst hxy; rw [sub_self, norm_zero hd.pos, hd.self x]
  · have hd_pos : 0 < d x y := hd.pos_of_ne hxy
    have h_eq : (delta x - delta y : MolecularSpace p d o) = d x y • atom x y := by
      rw [atom_of_ne hxy, smul_inv_smul₀ hd_pos.ne']
    rw [h_eq, norm_smul hd.pos (fun z hz ↦ (hd.pos_of_ne hz).ne'), abs_of_pos hd_pos]
    exact mul_le_of_le_one_right hd_pos.le (norm_atom_le_one hd.pos hxy)

/-- Universal `p`-normed Lipschitz bound for `lift f`: if `Y` is `p`-subadditive and
`ℝ`-homogeneous and `f : M → Y` satisfies `∀ x y, ‖f x - f y‖ ≤ L * d x y` with `0 ≤ L`, then
`‖lift f μ‖ ≤ L * ‖μ‖` for every `μ : MolecularSpace p d o`. -/
theorem norm_lift_le {Y : Type v} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : PaperLib.Metric.IsPMetric p d) (hYsub : IsPSubadditiveNorm Y p)
    (hYsmul : ∀ (c : ℝ) (y : Y), ‖c • y‖ = |c| * ‖y‖)
    {L : ℝ} (hL : 0 ≤ L) {f : M → Y} (hf : ∀ x y : M, ‖f x - f y‖ ≤ L * d x y)
    (μ : MolecularSpace p d o) :
    ‖lift (p := p) (d := d) (o := o) f μ‖ ≤ L * ‖μ‖ := by
  have hY0 : ‖(0 : Y)‖ = 0 := by simpa using hYsmul 0 0
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · rw [zero_mul]
    have hrpow0 : ‖lift (p := p) (d := d) (o := o) f μ‖ ^ p ≤ 0 := by
      rw [← μ.sum_toFinsupp_support_delta, map_sum]
      refine (hYsub.norm_sum_rpow_le hY0 _ _).trans_eq (Finset.sum_eq_zero fun u _ ↦ ?_)
      have hfu0 : ‖f u.1 - f o‖ = 0 :=
        le_antisymm (by simpa using hf u.1 o) (hYsub.norm_nonneg _)
      rw [map_smul, lift_delta, hYsmul, hfu0, mul_zero, Real.zero_rpow hYsub.pos.ne']
    exact le_of_eq ((Real.rpow_eq_zero (hYsub.norm_nonneg _) hYsub.pos.ne').mp
      (le_antisymm hrpow0 (Real.rpow_nonneg (hYsub.norm_nonneg _) p)))
  · have hLp_pos : 0 < L ^ p := Real.rpow_pos_of_pos hL_pos p
    have hrpow : ‖lift (p := p) (d := d) (o := o) f μ‖ ^ p ≤ L ^ p * μ.normRpow := by
      rw [← div_le_iff₀' hLp_pos]
      refine le_csInf (normRpowSet_nonempty (fun z hz ↦ (hd.pos_of_ne hz).ne') μ) ?_
      rintro _ ⟨n, c, x, y, hxy, rfl, rfl⟩
      rw [div_le_iff₀' hLp_pos, map_sum, Finset.mul_sum]
      refine (hYsub.norm_sum_rpow_le hY0 Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hd_pos : 0 < d (x i) (y i) := hd.pos_of_ne (hxy i)
      rw [map_smul, lift_atom f (hxy i), smul_smul, hYsmul, abs_mul, abs_inv, abs_of_pos hd_pos,
        Real.mul_rpow (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hd_pos.le)) (hYsub.norm_nonneg _),
        Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr hd_pos.le), Real.inv_rpow hd_pos.le]
      have hfi : ‖f (x i) - f (y i)‖ ^ p ≤ L ^ p * d (x i) (y i) ^ p :=
        (Real.rpow_le_rpow (hYsub.norm_nonneg _) (hf (x i) (y i)) hd.pos.le).trans_eq
          (Real.mul_rpow hL hd_pos.le)
      calc |c i| ^ p * (d (x i) (y i) ^ p)⁻¹ * ‖f (x i) - f (y i)‖ ^ p
          ≤ |c i| ^ p * (d (x i) (y i) ^ p)⁻¹ * (L ^ p * d (x i) (y i) ^ p) :=
            mul_le_mul_of_nonneg_left hfi (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
              (inv_nonneg.mpr (Real.rpow_nonneg hd_pos.le p)))
        _ = L ^ p * |c i| ^ p := by
            have hdp_ne : d (x i) (y i) ^ p ≠ 0 := (Real.rpow_pos_of_pos hd_pos p).ne'
            field_simp [hdp_ne]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hYsub.norm_nonneg _) p) hrpow
      (one_div_pos.mpr hd.pos).le
    rwa [← Real.rpow_mul (hYsub.norm_nonneg _), mul_one_div_cancel hd.pos.ne', Real.rpow_one,
      Real.mul_rpow hLp_pos.le (normRpow_nonneg μ),
      ← Real.rpow_mul hL, mul_one_div_cancel hd.pos.ne', Real.rpow_one, ← norm_def] at hpow

/-- Universal `p`-normed Lipschitz bound for finite linear combinations `∑ x ∈ s, a x • f x` when
`f o = 0`. -/
theorem norm_sum_smul_le {Y : Type v} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : PaperLib.Metric.IsPMetric p d) (hYsub : IsPSubadditiveNorm Y p)
    (hYsmul : ∀ (c : ℝ) (y : Y), ‖c • y‖ = |c| * ‖y‖)
    {L : ℝ} (hL : 0 ≤ L) {f : M → Y} (hfo : f o = 0)
    (hf : ∀ x y : M, ‖f x - f y‖ ≤ L * d x y) (s : Finset M) (a : M → ℝ) :
    ‖∑ x ∈ s, a x • f x‖ ≤ L * ‖∑ x ∈ s, a x • (delta x : MolecularSpace p d o)‖ := by
  have heq : ∑ x ∈ s, a x • f x =
      lift (p := p) (d := d) (o := o) f (∑ x ∈ s, a x • delta x) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, lift_delta, hfo, sub_zero]
  rw [heq]; exact norm_lift_le hd hYsub hYsmul hL hf _

/-- Scalar Lipschitz duality upper bound: `|eval f μ| ≤ L * ‖μ‖` whenever `|f x - f y| ≤ L * d x y`
(`0 ≤ L`). -/
theorem abs_eval_le (hd : PaperLib.Metric.IsPMetric p d) {L : ℝ} (hL : 0 ≤ L) {f : M → ℝ}
    (hf : ∀ x y : M, |f x - f y| ≤ L * d x y) (μ : MolecularSpace p d o) :
    |eval (p := p) (d := d) (o := o) f μ| ≤ L * ‖μ‖ := by
  rw [eval_def, ← Real.norm_eq_abs]
  exact norm_lift_le hd (isPBanachSpace_real hd.pos hd.le_one).isPSubadditiveNorm
    (isPBanachSpace_real hd.pos hd.le_one).norm_smul hL
    (fun x y ↦ by simpa only [Real.norm_eq_abs] using hf x y) μ

/-- Pushforward contraction: if `g : M → N` is `L`-Lipschitz (`0 ≤ L`) between `p`-metric spaces,
then `‖map g μ‖ ≤ L * ‖μ‖`. -/
theorem norm_map_le {N : Type v} {dN : N → N → ℝ} {oN : N}
    (hdM : PaperLib.Metric.IsPMetric p d) (hdN : PaperLib.Metric.IsPMetric p dN)
    {L : ℝ} (hL : 0 ≤ L) {g : M → N} (hg : ∀ x y : M, dN (g x) (g y) ≤ L * d x y)
    (μ : MolecularSpace p d o) :
    ‖map (p := p) (d := d) (o := o) (dN := dN) (oN := oN) g μ‖ ≤ L * ‖μ‖ := by
  rw [map_def]
  exact norm_lift_le hdM
    (isPSubadditiveNorm hdN.pos hdN.le_one fun z hz ↦ (hdN.pos_of_ne hz).ne')
    (norm_smul hdN.pos fun z hz ↦ (hdN.pos_of_ne hz).ne') hL
    (fun x y ↦ (norm_delta_sub_le hdN (g x) (g y)).trans (hg x y)) μ

end NormUpper

/-! ### 3. Discrete Coarea Cut Lower Bound, Isometric Dirac Embedding, and Point Separation -/

section CutLowerBound

variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}

private lemma rpow_sum_le_sum_rpow_fin {n : ℕ} {f : Fin n → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : Fin n, f i) ^ p ≤ ∑ i : Fin n, f i ^ p := by
  have h : ∀ s : Finset (Fin n), (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hp0.ne']
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      have ht_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i _ ↦ hf i
      linarith [Real.rpow_add_le_add_rpow (hf a) ht_nn hp0.le hp1, ih]
  exact h Finset.univ

private lemma ordered_grid_interval_sum {a b : ℝ} (G : Finset ℝ) (haG : a ∈ G) (hbG : b ∈ G) :
    let m := G.card
    let g : Fin G.card ↪o ℝ := G.orderEmbOfFin rfl
    (∑ j : Fin (m - 1),
      if min a b ≤ g ⟨j.1, by omega⟩ ∧ g ⟨j.1 + 1, by omega⟩ ≤ max a b then
        g ⟨j.1 + 1, by omega⟩ - g ⟨j.1, by omega⟩
      else 0) = |a - b| := by
  intro m g
  have hrange : Set.range g = (G : Set ℝ) := G.range_orderEmbOfFin rfl
  have hmin_rng : min a b ∈ Set.range g := by
    rw [hrange]; rcases min_choice a b with h | h <;> rwa [h]
  have hmax_rng : max a b ∈ Set.range g := by
    rw [hrange]; rcases max_choice a b with h | h <;> rwa [h]
  obtain ⟨k₁, hk₁⟩ := hmin_rng
  obtain ⟨k₂, hk₂⟩ := hmax_rng
  have hk_le : k₁.1 ≤ k₂.1 := g.map_rel_iff.mp (by rw [hk₁, hk₂]; exact min_le_max)
  let h : ℕ → ℝ := fun k ↦ if hk : k < m then g ⟨k, hk⟩ else 0
  have hcond : ∀ j : Fin (m - 1),
      (min a b ≤ g ⟨j.1, by omega⟩ ∧ g ⟨j.1 + 1, by omega⟩ ≤ max a b) ↔
        (k₁.1 ≤ j.1 ∧ j.1 < k₂.1) := fun j ↦ by
    rw [← hk₁, ← hk₂, g.le_iff_le, g.le_iff_le]
    change (k₁.1 ≤ j.1 ∧ j.1 + 1 ≤ k₂.1) ↔ (k₁.1 ≤ j.1 ∧ j.1 < k₂.1); omega
  simp_rw [hcond]
  have hstep : ∑ j : Fin (m - 1),
      (if k₁.1 ≤ j.1 ∧ j.1 < k₂.1 then g ⟨j.1 + 1, by omega⟩ - g ⟨j.1, by omega⟩ else 0) =
      ∑ j : Fin (m - 1), (if k₁.1 ≤ j.1 ∧ j.1 < k₂.1 then h (j.1 + 1) - h j.1 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp [h, show j.1 + 1 < m by omega, show j.1 < m by omega]
  rw [hstep, Fin.sum_univ_eq_sum_range
    (fun k ↦ if k₁.1 ≤ k ∧ k < k₂.1 then h (k + 1) - h k else 0) (m - 1),
    Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.range (m - 1)).filter (fun k ↦ k₁.1 ≤ k ∧ k < k₂.1) =
      Finset.Ico k₁.1 k₂.1 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have hk₂_lt : k₂.1 < m := k₂.2; omega
  rw [hfilt, Finset.sum_Ico_eq_sum_range]
  have hcongr : ∑ x ∈ Finset.range (k₂.1 - k₁.1), (h (k₁.1 + x + 1) - h (k₁.1 + x)) =
      ∑ x ∈ Finset.range (k₂.1 - k₁.1), (h (k₁.1 + (x + 1)) - h (k₁.1 + x)) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [Nat.add_assoc]
  rw [hcongr, Finset.sum_range_sub (fun r ↦ h (k₁.1 + r)) (k₂.1 - k₁.1),
    show k₁.1 + (k₂.1 - k₁.1) = k₂.1 by omega, Nat.add_zero]
  have hk₂m : k₂.1 < m := k₂.2
  have hk₁m : k₁.1 < m := k₁.2
  simp only [h, hk₂m, hk₁m, ↓reduceDIte, hk₂, hk₁]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_left hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  · rw [max_eq_left hba, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]

/-- **Combinatorial `p`-metric cut inequality**: for any `p`-metric `d` on `M`, any subset
`S : Set M` containing `o`, any point `x₀ ∉ S`, and any molecular element `μ : MolecularSpace p d o`
satisfying `μ.coeff z = 0` for all `z ∉ S` with `z ≠ x₀`, every lower bound `r ≥ 0` with
`∀ y ∈ S, r ≤ d x₀ y` satisfies `|μ.coeff x₀| ^ p * r ^ p ≤ μ.normRpow`. -/
theorem coeff_rpow_mul_le_normRpow_of_cut (hd : PaperLib.Metric.IsPMetric p d)
    {S : Set M} (hoS : o ∈ S) {x₀ : M} (hx₀S : x₀ ∉ S)
    (μ : MolecularSpace p d o) (hsupp : ∀ z : M, z ∉ S → z ≠ x₀ → μ.coeff z = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ y ∈ S, r ≤ d x₀ y) :
    |μ.coeff x₀| ^ p * r ^ p ≤ μ.normRpow := by
  classical
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [Real.zero_rpow hd.pos.ne', mul_zero]; exact normRpow_nonneg μ
  refine le_csInf (normRpowSet_nonempty (fun z hz ↦ (hd.pos_of_ne hz).ne') μ) ?_
  rintro _ ⟨n, c, x, y, hxy, hμ_eq, rfl⟩
  have hS_ne : S.Nonempty := ⟨o, hoS⟩
  let R : ℝ := r ^ p
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hr_pos p
  let distS : M → ℝ := fun w ↦ sInf ((fun z ↦ d w z ^ p) '' S)
  have hbdd : ∀ w : M, BddBelow ((fun z ↦ d w z ^ p) '' S) := fun w ↦
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact Real.rpow_nonneg (hd.nonneg w z) p⟩
  have hdistS_nn : ∀ w : M, 0 ≤ distS w := fun w ↦
    le_csInf (hS_ne.image (fun z ↦ d w z ^ p))
      (by rintro _ ⟨z, _, rfl⟩; exact Real.rpow_nonneg (hd.nonneg w z) p)
  have hdistS_mem : ∀ z ∈ S, distS z = 0 := fun z hz ↦
    le_antisymm ((csInf_le (hbdd z) ⟨z, hz, rfl⟩).trans_eq
      (by dsimp only; rw [hd.self z, Real.zero_rpow hd.pos.ne'])) (hdistS_nn z)
  have hdistS_x₀ : R ≤ distS x₀ :=
    le_csInf (hS_ne.image (fun z ↦ d x₀ z ^ p)) (by
      rintro _ ⟨z, hz, rfl⟩; exact Real.rpow_le_rpow hr0 (hr z hz) hd.pos.le)
  have hdistS_lip : ∀ u v : M, |distS u - distS v| ≤ d u v ^ p := fun u v ↦ by
    rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
    · rw [sub_le_iff_le_add', add_comm, ← sub_le_iff_le_add']
      refine le_csInf (hS_ne.image (fun z ↦ d v z ^ p)) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hle : distS u ≤ d u z ^ p := csInf_le (hbdd u) ⟨z, hz, rfl⟩
      have htri := hd.rpow_triangle u v z; linarith
    · rw [sub_le_iff_le_add', add_comm, ← sub_le_iff_le_add']
      refine le_csInf (hS_ne.image (fun z ↦ d u z ^ p)) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hle : distS v ≤ d v z ^ p := csInf_le (hbdd v) ⟨z, hz, rfl⟩
      have htri := hd.rpow_triangle v u z; rw [hd.symm v u] at htri; linarith
  let f : M → ℝ := fun z ↦ min R (distS z)
  have hf_nn : ∀ z : M, 0 ≤ f z := fun z ↦ le_min hR_pos.le (hdistS_nn z)
  have hf_le_R : ∀ z : M, f z ≤ R := fun z ↦ min_le_left R (distS z)
  have hf_mem : ∀ z ∈ S, f z = 0 := fun z hz ↦ by
    dsimp only [f]; rw [hdistS_mem z hz, min_eq_right hR_pos.le]
  have hf_x₀ : f x₀ = R := min_eq_left hdistS_x₀
  have hf_lip : ∀ u v : M, |f u - f v| ≤ d u v ^ p := fun u v ↦ by
    dsimp only [f]
    refine (?_ : |min R (distS u) - min R (distS v)| ≤ |distS u - distS v|).trans
      (hdistS_lip u v)
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩ <;>
    · rcases le_total R (distS u) with hu | hu <;> rcases le_total R (distS v) with hv | hv <;>
        simp only [min_eq_left, min_eq_right, hu, hv] <;>
        linarith [le_abs_self (distS u - distS v), neg_le_abs (distS u - distS v)]
  let G : Finset ℝ :=
    insert 0 (insert R ((Finset.univ.image (fun i ↦ f (x i))) ∪
      Finset.univ.image (fun i ↦ f (y i))))
  have h0G : (0 : ℝ) ∈ G := Finset.mem_insert_self 0 _
  have hRG : R ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self R _)
  have hxG : ∀ i : Fin n, f (x i) ∈ G := fun i ↦ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ i))))
  have hyG : ∀ i : Fin n, f (y i) ∈ G := fun i ↦ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_univ i))))
  have hG_sub : ∀ t ∈ G, 0 ≤ t ∧ t ≤ R := fun t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨le_rfl, hR_pos.le⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨hR_pos.le, le_rfl⟩
    rcases Finset.mem_union.mp ht with ht | ht <;>
    · rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩; exact ⟨hf_nn _, hf_le_R _⟩
  let m := G.card
  let g : Fin G.card ↪o ℝ := G.orderEmbOfFin rfl
  have hrange : Set.range g = (G : Set ℝ) := G.range_orderEmbOfFin rfl
  have hG_sum : ∑ j : Fin (m - 1), (g ⟨j.1 + 1, by omega⟩ - g ⟨j.1, by omega⟩) = R := by
    have h0R : (0 : ℝ) ≤ R := hR_pos.le
    have hstep : (∑ j : Fin (m - 1),
        if min (0 : ℝ) R ≤ g ⟨j.1, by omega⟩ ∧ g ⟨j.1 + 1, by omega⟩ ≤ max (0 : ℝ) R then
          g ⟨j.1 + 1, by omega⟩ - g ⟨j.1, by omega⟩
        else 0) = |(0 : ℝ) - R| := ordered_grid_interval_sum G h0G hRG
    have hcond0 : ∀ j : Fin (m - 1),
        min (0 : ℝ) R ≤ g ⟨j.1, by omega⟩ ∧ g ⟨j.1 + 1, by omega⟩ ≤ max (0 : ℝ) R := fun j ↦ by
      rw [min_eq_left h0R, max_eq_right h0R]
      exact ⟨(hG_sub _ (G.orderEmbOfFin_mem rfl _)).1, (hG_sub _ (G.orderEmbOfFin_mem rfl _)).2⟩
    simp only [hcond0, and_self, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg h0R] at hstep
    exact hstep
  let w : Fin n → ℝ := fun i ↦ |c i| * (d (x i) (y i))⁻¹
  have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i ↦
    mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (hd.pos_of_ne (hxy i)).le)
  have hslice : ∀ j : Fin (m - 1),
      g ⟨j.1, by omega⟩ < g ⟨j.1 + 1, by omega⟩ ∧
      |μ.coeff x₀| ≤ ∑ i : Fin n,
        if min (f (x i)) (f (y i)) ≤ g ⟨j.1, by omega⟩ ∧
            g ⟨j.1 + 1, by omega⟩ ≤ max (f (x i)) (f (y i)) then w i else 0 := fun j ↦ by
    let t₀ : ℝ := g ⟨j.1, by omega⟩
    let t₁ : ℝ := g ⟨j.1 + 1, by omega⟩
    have ht_lt : t₀ < t₁ := g.strictMono (by change j.1 < j.1 + 1; omega)
    refine ⟨ht_lt, ?_⟩
    have ht₀_nn : 0 ≤ t₀ := (hG_sub _ (G.orderEmbOfFin_mem rfl _)).1
    have ht₀_lt_R : t₀ < R := lt_of_lt_of_le ht_lt (hG_sub _ (G.orderEmbOfFin_mem rfl _)).2
    let φ : M → ℝ := fun z ↦ if t₀ < f z then 1 else 0
    have hφ_S : ∀ z ∈ S, φ z = 0 := fun z hz ↦ by
      dsimp only [φ]; rw [hf_mem z hz, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht₀_nn)]
    have hφ_o : φ o = 0 := hφ_S o hoS
    have hφ_x₀ : φ x₀ = 1 := by
      dsimp only [φ]; rw [hf_x₀, ite_eq_left_iff.mpr fun h ↦ absurd ht₀_lt_R h]
    have hx₀_ne_o : x₀ ≠ o := fun h ↦ hx₀S (h ▸ hoS)
    have heval_μ : eval (p := p) (d := d) (o := o) φ μ = μ.coeff x₀ := by
      conv_lhs => rw [← μ.sum_toFinsupp_support_delta, map_sum]
      by_cases hx₀_mem : (⟨x₀, hx₀_ne_o⟩ : {z : M // z ≠ o}) ∈ μ.toFinsupp.support
      · rw [← Finset.add_sum_erase _ _ hx₀_mem, map_smul, eval_delta, hφ_x₀, hφ_o, sub_zero,
          smul_eq_mul, mul_one, ← coeff_of_ne μ hx₀_ne_o,
          Finset.sum_eq_zero fun u hu ↦ by
            have hu_ne : u.1 ≠ x₀ := fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)
            rw [map_smul, eval_delta, hφ_o, sub_zero, smul_eq_mul, ← coeff_of_ne μ u.2]
            by_cases huS : u.1 ∈ S
            · rw [hφ_S u.1 huS, mul_zero]
            · rw [hsupp u.1 huS hu_ne, zero_mul], add_zero]
      · rw [coeff_of_ne μ hx₀_ne_o, Finsupp.notMem_support_iff.mp hx₀_mem]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [map_smul, eval_delta, hφ_o, sub_zero, smul_eq_mul, ← coeff_of_ne μ u.2]
        by_cases huS : u.1 ∈ S
        · rw [hφ_S u.1 huS, mul_zero]
        · have hu_ne : u.1 ≠ x₀ := fun h ↦ hx₀_mem (by
            have heq : u = ⟨x₀, hx₀_ne_o⟩ := Subtype.ext h
            rwa [← heq])
          rw [hsupp u.1 huS hu_ne, zero_mul]
    rw [← heval_μ, hμ_eq, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_smul, eval_atom φ (hxy i), smul_eq_mul, ← mul_assoc, abs_mul, abs_mul,
      abs_inv, abs_of_pos (hd.pos_of_ne (hxy i))]
    change w i * |φ (x i) - φ (y i)| ≤
      if min (f (x i)) (f (y i)) ≤ t₀ ∧ t₁ ≤ max (f (x i)) (f (y i)) then w i else 0
    have hno_between : ∀ v ∈ G, t₀ < v → t₁ ≤ v := fun v hv hlt ↦ by
      have hv_rng : v ∈ Set.range g := by rw [hrange]; exact hv
      obtain ⟨k, hk⟩ := hv_rng
      have hjk : j.1 < k.1 := g.lt_iff_lt.mp (hk.symm ▸ hlt)
      calc t₁ = g ⟨j.1 + 1, by omega⟩ := rfl
        _ ≤ g k := g.monotone (by change j.1 + 1 ≤ k.1; omega)
        _ = v := hk
    split_ifs with hcross
    · exact mul_le_of_le_one_right (hw_nn i) (by dsimp only [φ]; split_ifs <;> norm_num)
    · have hsame : (t₀ < f (x i)) ↔ (t₀ < f (y i)) := ⟨
        fun hlt ↦ by by_contra hle; push Not at hle; exact hcross ⟨min_le_of_right_le hle,
          (hno_between _ (hxG i) hlt).trans (le_max_left _ _)⟩,
        fun hlt ↦ by by_contra hle; push Not at hle; exact hcross ⟨min_le_of_left_le hle,
          (hno_between _ (hyG i) hlt).trans (le_max_right _ _)⟩⟩
      have hφ_eq : φ (x i) = φ (y i) := by
        dsimp only [φ]
        by_cases h1 : t₀ < f (x i)
        · simp [h1, hsame.mp h1]
        · simp [h1, mt hsame.mpr h1]
      rw [hφ_eq, sub_self, abs_zero, mul_zero]
  let cross : Fin (m - 1) → Fin n → Prop := fun j i ↦
    min (f (x i)) (f (y i)) ≤ g ⟨j.1, by omega⟩ ∧
      g ⟨j.1 + 1, by omega⟩ ≤ max (f (x i)) (f (y i))
  calc |μ.coeff x₀| ^ p * R
      = ∑ j : Fin (m - 1), |μ.coeff x₀| ^ p * (g ⟨j.1 + 1, by omega⟩ - g ⟨j.1, by omega⟩) := by
          rw [← Finset.mul_sum, hG_sum]
    _ ≤ ∑ j : Fin (m - 1),
          (∑ i : Fin n, if cross j i then w i ^ p else 0) *
            (g ⟨j.1 + 1, by omega⟩ - g ⟨j.1, by omega⟩) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_
            (sub_nonneg.mpr (hslice j).1.le)
          calc |μ.coeff x₀| ^ p
              ≤ (∑ i : Fin n, if cross j i then w i else 0) ^ p :=
                Real.rpow_le_rpow (abs_nonneg _) (hslice j).2 hd.pos.le
            _ ≤ ∑ i : Fin n, (if cross j i then w i else 0) ^ p :=
                rpow_sum_le_sum_rpow_fin hd.pos hd.le_one
                  (fun i ↦ by split_ifs <;> [exact hw_nn i; exact le_rfl])
            _ = ∑ i : Fin n, if cross j i then w i ^ p else 0 :=
                Finset.sum_congr rfl fun i _ ↦ by
                  split_ifs <;> [rfl; exact Real.zero_rpow hd.pos.ne']
    _ = ∑ i : Fin n, w i ^ p * |f (x i) - f (y i)| := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpull : ∑ j : Fin (m - 1),
              (if cross j i then w i ^ p else 0) * (g ⟨j.1 + 1, by omega⟩ - g ⟨j.1, by omega⟩) =
              w i ^ p * ∑ j : Fin (m - 1),
                if cross j i then g ⟨j.1 + 1, by omega⟩ - g ⟨j.1, by omega⟩ else 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
          rw [hpull, ordered_grid_interval_sum G (hxG i) (hyG i)]
    _ ≤ ∑ i : Fin n, |c i| ^ p := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hd_pos : 0 < d (x i) (y i) := hd.pos_of_ne (hxy i)
          calc w i ^ p * |f (x i) - f (y i)|
              ≤ w i ^ p * d (x i) (y i) ^ p :=
                mul_le_mul_of_nonneg_left (hf_lip (x i) (y i)) (Real.rpow_nonneg (hw_nn i) p)
            _ = |c i| ^ p := by
                dsimp only [w]; rw [Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr hd_pos.le),
                  Real.inv_rpow hd_pos.le, mul_assoc,
                  inv_mul_cancel₀ (Real.rpow_pos_of_pos hd_pos p).ne', mul_one]

/-- **Isometric Dirac embedding (`p`-th power)**: `normRpow (delta x - delta y) = d x y ^ p` for
every `p`-metric `d`. -/
theorem normRpow_delta_sub (hd : PaperLib.Metric.IsPMetric p d) (x y : M) :
    (delta x - delta y : MolecularSpace p d o).normRpow = d x y ^ p := by
  have hroot : ∀ z : M, (delta z : MolecularSpace p d y).normRpow = d z y ^ p := fun z ↦ by
    by_cases hzy : z = y
    · subst hzy; rw [delta_root, normRpow_zero, hd.self z, Real.zero_rpow hd.pos.ne']
    · refine le_antisymm ?_ ?_
      · have hle := norm_delta_sub_le (o := y) hd z y
        rw [delta_root, sub_zero] at hle; rw [← norm_rpow_eq_normRpow hd.pos]
        exact Real.rpow_le_rpow (norm_nonneg _) hle hd.pos.le
      · have hcut := coeff_rpow_mul_le_normRpow_of_cut (o := y) hd (Set.mem_singleton y)
          (Set.notMem_singleton_iff.mpr hzy) (delta z)
          (fun w hw hwz ↦ by
            classical rw [coeff_delta]; simp [Set.notMem_singleton_iff.mp hw, Ne.symm hwz])
          (hd.nonneg z y) (fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu])
        rwa [coeff_delta_self hzy, abs_one, Real.one_rpow, one_mul] at hcut
  rw [← normRpow_changeRoot y, changeRoot_delta_sub, delta_root, sub_zero, hroot x]

/-- **Isometric Dirac embedding**: `‖delta x - delta y‖ = d x y` for every `p`-metric `d`. -/
theorem norm_delta_sub (hd : PaperLib.Metric.IsPMetric p d) (x y : M) :
    ‖(delta x - delta y : MolecularSpace p d o)‖ = d x y := by
  rw [norm_def, normRpow_delta_sub hd, ← Real.rpow_mul (hd.nonneg x y),
    mul_one_div_cancel hd.pos.ne', Real.rpow_one]

/-- Pointed Dirac norm evaluation: `‖delta x‖ = d x o` for every `p`-metric `d`. -/
theorem norm_delta (hd : PaperLib.Metric.IsPMetric p d) (x : M) :
    ‖(delta x : MolecularSpace p d o)‖ = d x o := by
  simpa only [delta_root, sub_zero] using norm_delta_sub (o := o) hd x o

/-- Every elementary molecule `atom x y` (`x ≠ y`) has exact `p`-norm `1`. -/
theorem norm_atom (hd : PaperLib.Metric.IsPMetric p d) {x y : M} (hxy : x ≠ y) :
    ‖(atom x y : MolecularSpace p d o)‖ = 1 := by
  have hd_pos : 0 < d x y := hd.pos_of_ne hxy
  rw [atom_of_ne hxy, norm_smul hd.pos (fun z hz ↦ (hd.pos_of_ne hz).ne'),
    norm_delta_sub hd, abs_inv, abs_of_pos hd_pos, inv_mul_cancel₀ hd_pos.ne']

/-- **Faithfulness of the molecular `p`-norm**: for any `p`-metric `d`, `‖μ‖ = 0 ↔ μ = 0`. -/
theorem norm_eq_zero_iff (hd : PaperLib.Metric.IsPMetric p d) {μ : MolecularSpace p d o} :
    ‖μ‖ = 0 ↔ μ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ norm_zero hd.pos⟩
  classical
  have hrpow0 : μ.normRpow = 0 := by
    rw [← norm_rpow_eq_normRpow hd.pos, h0, Real.zero_rpow hd.pos.ne']
  by_contra hne
  obtain ⟨u₀, hu₀_mem⟩ := Finsupp.support_nonempty_iff.mpr fun h ↦ hne (ext h)
  let T : Finset M := insert o ((μ.toFinsupp.support.erase u₀).image Subtype.val)
  have hoT : o ∈ (T : Set M) := Finset.mem_coe.mpr (Finset.mem_insert_self o _)
  have hu₀_not_T : u₀.1 ∉ (T : Set M) := by
    intro hmem
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hmem) with h_eq | h_im
    · exact u₀.2 h_eq
    · rcases Finset.mem_image.mp h_im with ⟨v, hv_er, hval⟩
      exact (Finset.mem_erase.mp hv_er).1 (Subtype.ext hval)
  have hT_ne : T.Nonempty := ⟨o, Finset.mem_insert_self o _⟩
  let r : ℝ := T.inf' hT_ne (d u₀.1)
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hT_ne).mpr fun y hy ↦
    hd.pos_of_ne fun h_eq ↦ hu₀_not_T (h_eq ▸ Finset.mem_coe.mpr hy)
  have hcut := coeff_rpow_mul_le_normRpow_of_cut hd hoT hu₀_not_T μ
    (fun z hz hzu₀ ↦ by
      by_cases hzo : z = o
      · subst hzo; exact coeff_root μ
      · rw [coeff_of_ne μ hzo]; by_contra hz_supp
        exact hz (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
          Subtype.val (Finset.mem_erase.mpr ⟨fun h ↦ hzu₀ (congrArg Subtype.val h),
            Finsupp.mem_support_iff.mpr hz_supp⟩)))))
    hr_pos.le (fun y hy ↦ Finset.inf'_le (d u₀.1) (Finset.mem_coe.mp hy))
  rw [hrpow0, coeff_of_ne μ u₀.2] at hcut
  have hpos_lhs : 0 < |μ.toFinsupp u₀| ^ p * r ^ p :=
    mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Finsupp.mem_support_iff.mp hu₀_mem)) p)
      (Real.rpow_pos_of_pos hr_pos p)
  linarith

theorem normRpow_eq_zero_iff (hd : PaperLib.Metric.IsPMetric p d) {μ : MolecularSpace p d o} :
    μ.normRpow = 0 ↔ μ = 0 := by
  rw [← norm_rpow_eq_normRpow hd.pos,
    Real.rpow_eq_zero (norm_nonneg μ) hd.pos.ne', norm_eq_zero_iff hd]

/-- On any finite `p`-metric space `(M, d)`, `MolecularSpace p d o` is sequentially quasi-complete
and hence a finite-dimensional `p`-Banach space (`IsPBanachSpace (MolecularSpace p d o) p`). -/
theorem isPBanachSpace_of_finite [Finite M] (hd : PaperLib.Metric.IsPMetric p d) :
    IsPBanachSpace (MolecularSpace p d o) p := by
  classical
  cases nonempty_fintype M
  have hsub := isPSubadditiveNorm (o := o) hd.pos hd.le_one fun z hz ↦ (hd.pos_of_ne hz).ne'
  have hsmul := norm_smul (o := o) hd.pos fun z hz ↦ (hd.pos_of_ne hz).ne'
  refine (isPBanachSpace_iff _ _).mpr ⟨hsub, fun _ ↦ norm_eq_zero_iff hd, hsmul, ?_⟩
  rw [isQuasiComplete_iff]
  intro seq hqc
  rw [isQuasiCauchy_iff] at hqc
  have hcoord_cauchy : ∀ u : {x : M // x ≠ o}, CauchySeq (fun n ↦ (seq n).toFinsupp u) := fun u ↦ by
    let T : Finset M := Finset.univ.erase u.1
    have hoT : o ∈ (T : Set M) :=
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Ne.symm u.2, Finset.mem_univ o⟩)
    have hu_not_T : u.1 ∉ (T : Set M) := fun h ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp h)).1 rfl
    have hT_ne : T.Nonempty := ⟨o, Finset.mem_coe.mp hoT⟩
    let r : ℝ := T.inf' hT_ne (d u.1)
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hT_ne).mpr fun y hy ↦
      hd.pos_of_ne (Finset.mem_erase.mp hy).1.symm
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hqc (ε * r) (mul_pos hε hr_pos)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hcut := coeff_rpow_mul_le_normRpow_of_cut hd hoT hu_not_T (seq m - seq k)
      (fun z hz hzu ↦ False.elim (hz (Finset.mem_coe.mpr
        (Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩))))
      hr_pos.le (fun y hy ↦ Finset.inf'_le (d u.1) (Finset.mem_coe.mp hy))
    rw [← norm_rpow_eq_normRpow hd.pos, coeff_sub, coeff_of_ne _ u.2, coeff_of_ne _ u.2] at hcut
    have hcomb : |(seq m).toFinsupp u - (seq k).toFinsupp u| ^ p * r ^ p < ε ^ p * r ^ p :=
      (hcut.trans_lt (Real.rpow_lt_rpow (norm_nonneg _) (hN m hm k hk) hd.pos)).trans_eq
        (Real.mul_rpow hε.le hr_pos.le)
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg _) p)
      (lt_of_mul_lt_mul_right hcomb (Real.rpow_nonneg hr_pos.le p)) (one_div_pos.mpr hd.pos)
    rwa [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hε.le,
      mul_one_div_cancel hd.pos.ne', Real.rpow_one, Real.rpow_one] at hpow
  let limCoord : {x : M // x ≠ o} → ℝ := fun u ↦ limUnder atTop (fun n ↦ (seq n).toFinsupp u)
  let l : MolecularSpace p d o := ∑ u : {x : M // x ≠ o}, limCoord u • delta u.1
  refine ⟨l, (quasiTendsto_iff_forall_lt norm_nonneg).mpr fun ε hε ↦ ?_⟩
  have hdiff_eq : ∀ n : ℕ,
      seq n - l =
        ∑ u : {x : M // x ≠ o}, ((seq n).toFinsupp u - limCoord u) • delta u.1 := fun n ↦ by
    have hseq_eq : seq n = ∑ u : {x : M // x ≠ o}, (seq n).toFinsupp u • delta u.1 := by
      conv_lhs => rw [← (seq n).sum_toFinsupp_support_delta]
      exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ by
        rw [Finsupp.notMem_support_iff.mp hu, zero_smul]
    conv_lhs => rw [hseq_eq]; dsimp only [l]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [sub_smul]
  have hrpow_tend : Tendsto (fun n ↦ ∑ u : {x : M // x ≠ o},
      |(seq n).toFinsupp u - limCoord u| ^ p * d u.1 o ^ p) atTop (𝓝 0) := by
    have hterm : ∀ u : {x : M // x ≠ o},
        Tendsto (fun n ↦ |(seq n).toFinsupp u - limCoord u| ^ p * d u.1 o ^ p) atTop (𝓝 0) :=
      fun u ↦ by
        have hsub_tend : Tendsto (fun n ↦ |(seq n).toFinsupp u - limCoord u|) atTop (𝓝 0) := by
          simpa using tendsto_iff_norm_sub_tendsto_zero.mp (hcoord_cauchy u).tendsto_limUnder
        have hp_tend : Tendsto (fun n ↦ |(seq n).toFinsupp u - limCoord u| ^ p) atTop (𝓝 0) := by
          have hcomp := (Real.continuous_rpow_const hd.pos.le).continuousAt.tendsto.comp hsub_tend
          simpa [Function.comp_def, Real.zero_rpow hd.pos.ne'] using hcomp
        simpa using hp_tend.mul_const (d u.1 o ^ p)
    have hsum_tend : ∀ s : Finset {x : M // x ≠ o},
        Tendsto (fun n ↦ ∑ u ∈ s, |(seq n).toFinsupp u - limCoord u| ^ p * d u.1 o ^ p)
          atTop (𝓝 0) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih => simpa [Finset.sum_insert hat] using (hterm a).add ih
    exact hsum_tend Finset.univ
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrpow_tend) (ε ^ p) (Real.rpow_pos_of_pos hε p)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ u : {x : M // x ≠ o},
      |(seq n).toFinsupp u - limCoord u| ^ p * d u.1 o ^ p :=
    Finset.sum_nonneg fun u _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hd.nonneg u.1 o) p)
  have hN_lt : (∑ u : {x : M // x ≠ o},
      |(seq n).toFinsupp u - limCoord u| ^ p * d u.1 o ^ p) < ε ^ p := by
    have hdist := hN n hn; rwa [Real.dist_0_eq_abs, abs_of_nonneg hsum_nn] at hdist
  have hnorm_p : ‖seq n - l‖ ^ p ≤ ∑ u : {x : M // x ≠ o},
      |(seq n).toFinsupp u - limCoord u| ^ p * d u.1 o ^ p := by
    rw [hdiff_eq n]
    refine (hsub.norm_sum_rpow_le (norm_zero hd.pos) Finset.univ _).trans
      (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [hsmul, norm_delta hd, Real.mul_rpow (abs_nonneg _) (hd.nonneg u.1 o)]
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) p) (hnorm_p.trans_lt hN_lt)
    (one_div_pos.mpr hd.pos)
  rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le,
    mul_one_div_cancel hd.pos.ne', Real.rpow_one, Real.rpow_one] at hpow

end CutLowerBound

/-! ### 4. Unit-Ball `p`-Convex Hull, Basis Norm Formula, and Finite-Subspace Reduction -/

section UnitBallAndFiniteReduction

variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}

theorem moleculeSet_symmetric (hd_symm : ∀ x y, d x y = d y x) :
    ∀ μ ∈ moleculeSet p d o, -μ ∈ moleculeSet p d o := by
  rintro _ ⟨x, y, hxy, rfl⟩; exact ⟨y, x, hxy.symm, (atom_neg hd_symm x y).symm⟩

theorem moleculeSet_nonempty [Nontrivial M] : (moleculeSet p d o).Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M; exact ⟨atom x y, atom_mem_moleculeSet hxy⟩

/-- The `p`-convex hull of `moleculeSet p d o` is always contained in the closed unit ball
`{μ | ‖μ‖ ≤ 1}` on any `p`-metric space `(M, d)`. -/
theorem pConvexHull_moleculeSet_subset_closedUnitBall (hd : PaperLib.Metric.IsPMetric p d) :
    PaperLib.Convex.pConvexHull p (moleculeSet p d o) ⊆ {μ : MolecularSpace p d o | ‖μ‖ ≤ 1} :=
  PaperLib.Convex.pConvexHull_min (moleculeSet_subset_closedUnitBall hd.pos)
    (PaperLib.Convex.isPConvex_closedBall_of_isPSubadditiveNorm
      (isPSubadditiveNorm hd.pos hd.le_one fun _ hz ↦ (hd.pos_of_ne hz).ne')
      (norm_smul hd.pos fun _ hz ↦ (hd.pos_of_ne hz).ne') 1)

/-- On any nontrivial `p`-metric space `(M, d)`, the open unit ball `{μ | ‖μ‖ < 1}` is contained
in `pConvexHull p (moleculeSet p d o)`. -/
theorem openUnitBall_subset_pConvexHull_moleculeSet [Nontrivial M]
    (hd : PaperLib.Metric.IsPMetric p d) :
    {μ : MolecularSpace p d o | ‖μ‖ < 1} ⊆ PaperLib.Convex.pConvexHull p (moleculeSet p d o) := by
  intro μ hμ
  change ‖μ‖ < 1 at hμ
  have hrpow_lt : μ.normRpow < 1 := by
    rw [← norm_rpow_eq_normRpow hd.pos]
    exact (Real.rpow_lt_rpow (norm_nonneg μ) hμ hd.pos).trans_eq (Real.one_rpow p)
  obtain ⟨s, ⟨n, c, x, y, hxy, rfl, rfl⟩, hs_lt⟩ :=
    exists_lt_of_csInf_lt
      (normRpowSet_nonempty (fun z hz ↦ (hd.pos_of_ne hz).ne') μ) hrpow_lt
  have h0 : (0 : MolecularSpace p d o) ∈ PaperLib.Convex.pConvexHull p (moleculeSet p d o) :=
    PaperLib.Convex.zero_mem_pConvexHull_of_symmetric_nonempty hd.pos moleculeSet_nonempty
      (moleculeSet_symmetric hd.symm)
  let v : Fin n → MolecularSpace p d o := fun i ↦
    if 0 ≤ c i then atom (x i) (y i) else atom (y i) (x i)
  have hv_mem : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      v i ∈ PaperLib.Convex.pConvexHull p (moleculeSet p d o) := fun i _ ↦ by
    dsimp only [v]; split_ifs
    · exact PaperLib.Convex.subset_pConvexHull p _ (atom_mem_moleculeSet (hxy i))
    · exact PaperLib.Convex.subset_pConvexHull p _ (atom_mem_moleculeSet (hxy i).symm)
  have hmem := (PaperLib.Convex.isPConvex_pConvexHull p (moleculeSet p d o)).sum_smul_mem_of_le_one
    hd.pos h0 hv_mem (fun i _ ↦ abs_nonneg (c i)) hs_lt.le
  refine Eq.subst (motive := (· ∈ PaperLib.Convex.pConvexHull p (moleculeSet p d o)))
    (Finset.sum_congr rfl fun i _ ↦ ?_) hmem
  dsimp only [v]; split_ifs with hci
  · rw [abs_of_nonneg hci]
  · rw [abs_of_neg (not_le.mp hci), ← atom_neg hd.symm (x i) (y i), smul_neg, neg_smul, neg_neg]

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i t hit ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i t, f j a) = fun a ↦ f i a + ∑ j ∈ t, f j a := by
      ext a; exact Finset.sum_insert hit
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Closed unit ball = `p`-convex hull of molecules on finite `p`-metric spaces**:
for any nontrivial finite `p`-metric space `(M, d)`,
`PaperLib.Convex.pConvexHull p (moleculeSet p d o) = {μ : MolecularSpace p d o | ‖μ‖ ≤ 1}`. -/
theorem pConvexHull_moleculeSet_eq_closedUnitBall [Finite M] [Nontrivial M]
    (hd : PaperLib.Metric.IsPMetric p d) :
    PaperLib.Convex.pConvexHull p (moleculeSet p d o) = {μ : MolecularSpace p d o | ‖μ‖ ≤ 1} := by
  classical
  cases nonempty_fintype M
  refine Subset.antisymm (pConvexHull_moleculeSet_subset_closedUnitBall hd) fun μ hμ ↦ ?_
  change ‖μ‖ ≤ 1 at hμ
  let pairs : Finset (M × M) := Finset.univ.filter fun q : M × M ↦ q.1 ≠ q.2
  let K : Finset (MolecularSpace p d o) := pairs.image fun q ↦ atom q.1 q.2
  have hK_coe : (K : Set (MolecularSpace p d o)) = moleculeSet p d o := by
    ext ν; simp only [K, pairs, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image, Set.mem_ofPred_eq, Prod.exists, mem_moleculeSet_iff]
  have heq_image : ∀ w : MolecularSpace p d o,
      w ∈ PaperLib.Convex.pConvexHull p (moleculeSet p d o) ↔
        ∃ c : K → ℝ, (∀ u : K, |c u| ≤ 1) ∧ (∑ u : K, |c u| ^ p ≤ 1) ∧
          ∑ u : K, c u • u.1 = w := fun w ↦ by
    rw [PaperLib.Convex.mem_pConvexHull_iff_abs_of_symmetric_nonempty hd.pos hd.le_one
      moleculeSet_nonempty (moleculeSet_symmetric hd.symm)]
    refine ⟨?_, ?_⟩
    · rintro ⟨F, c, hFK, hsum, rfl⟩
      have hsubK : F ⊆ K := Finset.coe_subset.mp (hK_coe.symm ▸ hFK)
      let c' : K → ℝ := fun u ↦ if u.1 ∈ F then c u.1 else 0
      have hc'_sum : ∑ u : K, |c' u| ^ p = ∑ v ∈ F, |c v| ^ p := by
        change ∑ x ∈ K.attach, |if x.1 ∈ F then c x.1 else 0| ^ p = _
        rw [K.sum_attach (fun v ↦ |if v ∈ F then c v else 0| ^ p)]
        refine (Finset.sum_subset hsubK fun v _ hvF ↦ ?_).symm.trans
          (Finset.sum_congr rfl fun v hvF ↦ by simp [hvF])
        simp [hvF, Real.zero_rpow hd.pos.ne']
      have hc'_le1 : ∀ u : K, |c' u| ≤ 1 := fun u ↦ by
        have hup : |c' u| ^ p ≤ 1 :=
          (Finset.single_le_sum (fun v _ ↦ Real.rpow_nonneg (abs_nonneg (c' v)) p)
            (Finset.mem_univ u)).trans (hc'_sum.trans_le hsum)
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (c' u)) p) hup
          (one_div_pos.mpr hd.pos).le
        rwa [← Real.rpow_mul (abs_nonneg (c' u)), mul_one_div_cancel hd.pos.ne',
          Real.rpow_one, Real.one_rpow] at hpow
      refine ⟨c', hc'_le1, hc'_sum.trans_le hsum, ?_⟩
      change ∑ x ∈ K.attach, (if x.1 ∈ F then c x.1 else 0) • x.1 = _
      rw [K.sum_attach (fun v ↦ (if v ∈ F then c v else 0) • v)]
      exact (Finset.sum_subset hsubK fun v _ hvF ↦ by simp [hvF]).symm.trans
        (Finset.sum_congr rfl fun v hvF ↦ by simp [hvF])
    · rintro ⟨c, _, hsum, rfl⟩
      refine ⟨K, fun v ↦ if hv : v ∈ K then c ⟨v, hv⟩ else 0, hK_coe.le, ?_, ?_⟩
      · refine (le_of_eq ?_).trans hsum
        rw [← K.sum_attach (fun v ↦ |if hv : v ∈ K then c ⟨v, hv⟩ else 0| ^ p)]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [u.2]
      · rw [← K.sum_attach (fun v ↦ (if hv : v ∈ K then c ⟨v, hv⟩ else 0) • v)]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [u.2]
  let S_box : Set (K → ℝ) := {c : K → ℝ | ∀ u : K, c u ∈ Set.Icc (-1 : ℝ) 1}
  let S_p : Set (K → ℝ) := {c : K → ℝ | ∑ u : K, |c u| ^ p ≤ 1}
  have hbox_compact : IsCompact S_box := by
    have heq : S_box = Set.pi Set.univ (fun _ : K ↦ Set.Icc (-1 : ℝ) 1) := by
      ext c; exact ⟨fun hc u _ ↦ hc u, fun hc u ↦ hc u trivial⟩
    rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSp_closed : IsClosed S_p := isClosed_le
    (continuous_sum_finset Finset.univ _ fun u _ ↦
      (Real.continuous_rpow_const hd.pos.le).comp (continuous_abs.comp (continuous_apply u)))
    continuous_const
  let evalMap : (K → ℝ) → ({x : M // x ≠ o} → ℝ) := fun c v ↦ (∑ u : K, c u • u.1).toFinsupp v
  have hcont_eval : Continuous evalMap := continuous_pi fun v ↦ by
    have heq : (fun c : K → ℝ ↦ evalMap c v) = fun c : K → ℝ ↦ ∑ u : K, c u * u.1.toFinsupp v := by
      ext c; simp [evalMap]
    rw [heq]; exact continuous_sum_finset Finset.univ _ fun u _ ↦
      (continuous_apply u).mul continuous_const
  have himg_closed : IsClosed (evalMap '' (S_box ∩ S_p)) :=
    ((hbox_compact.inter_right hSp_closed).image hcont_eval).isClosed
  let rSeq : ℕ → ℝ := fun n ↦ (n : ℝ) / ((n : ℝ) + 1)
  have hr_mem : ∀ n : ℕ, (fun v : {x : M // x ≠ o} ↦ (rSeq n • μ).toFinsupp v) ∈
      evalMap '' (S_box ∩ S_p) := fun n ↦ by
    have hr_nn : 0 ≤ rSeq n := div_nonneg (Nat.cast_nonneg n) (by positivity)
    have hr_lt : rSeq n < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hnorm_lt : ‖rSeq n • μ‖ < 1 := by
      rw [norm_smul hd.pos (fun z hz ↦ (hd.pos_of_ne hz).ne'), abs_of_nonneg hr_nn]
      calc rSeq n * ‖μ‖ ≤ rSeq n * 1 := mul_le_mul_of_nonneg_left hμ hr_nn
        _ < 1 := by linarith
    obtain ⟨c, hc_le1, hc_sum, hc_eq⟩ :=
      (heq_image _).mp (openUnitBall_subset_pConvexHull_moleculeSet hd hnorm_lt)
    refine ⟨c, ⟨fun u ↦ abs_le.mp (hc_le1 u), hc_sum⟩, ?_⟩
    ext v; dsimp only [evalMap]; rw [hc_eq]
  have hr_tend : Tendsto (fun n : ℕ ↦ (fun v : {x : M // x ≠ o} ↦ (rSeq n • μ).toFinsupp v))
      atTop (𝓝 (fun v ↦ μ.toFinsupp v)) := tendsto_pi_nhds.mpr fun v ↦ by
    simpa [toFinsupp_smul] using (tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (μ.toFinsupp v)
  obtain ⟨c, ⟨hc_box, hc_sum⟩, hc_eq⟩ := himg_closed.mem_of_tendsto hr_tend
    (Filter.Eventually.of_forall hr_mem)
  refine (heq_image μ).mpr ⟨c, fun u ↦ abs_le.mpr (hc_box u), hc_sum, ?_⟩
  ext v; exact congrFun hc_eq v

/-- **Algebraic-basis `p`-norm attainment on finite `p`-metric spaces**: for any nontrivial finite
`p`-metric space `(M, d)`, every `μ : MolecularSpace p d o` attains its `p`-norm on an algebraic
basis of `MolecularSpace p d o` drawn from `moleculeSet p d o`. -/
theorem exists_basis_moleculeSet_norm_rpow_eq_sum [Finite M] [Nontrivial M]
    (hd : PaperLib.Metric.IsPMetric p d) (μ : MolecularSpace p d o) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ (MolecularSpace p d o))) ℝ (MolecularSpace p d o))
      (a : Fin (Module.finrank ℝ (MolecularSpace p d o)) → ℝ),
      (∀ i, b i ∈ moleculeSet p d o) ∧ μ = ∑ i, a i • b i ∧ ‖μ‖ ^ p = ∑ i, |a i| ^ p :=
  (isPBanachSpace_of_finite (o := o) hd).exists_basis_norm_rpow_eq_sum
    (moleculeSet_subset_closedUnitBall hd.pos) (pConvexHull_moleculeSet_eq_closedUnitBall hd) μ

/-- **Algebraic-basis `p`-norm infimum formula on finite `p`-metric spaces**. -/
theorem norm_eq_sInf_basis_moleculeSet [Finite M] [Nontrivial M]
    (hd : PaperLib.Metric.IsPMetric p d) (μ : MolecularSpace p d o) :
    ‖μ‖ =
      sInf {r : ℝ |
        ∃ (b : Module.Basis (Fin (Module.finrank ℝ (MolecularSpace p d o))) ℝ
            (MolecularSpace p d o))
          (a : Fin (Module.finrank ℝ (MolecularSpace p d o)) → ℝ),
          (∀ i, b i ∈ moleculeSet p d o) ∧ μ = ∑ i, a i • b i ∧
            r = (∑ i, |a i| ^ p) ^ (1 / p)} :=
  (isPBanachSpace_of_finite (o := o) hd).norm_eq_sInf_basis
    (moleculeSet_subset_closedUnitBall hd.pos) (pConvexHull_moleculeSet_eq_closedUnitBall hd) μ

/-- Monotonicity of intrinsic molecular norms under isometric subset inclusion `N ⊆ M` (`o ∈ N`):
the pushforward of any molecular element on `N` to `M` has norm at most its intrinsic norm on `N`.
-/
theorem norm_map_subtype_le (hd : PaperLib.Metric.IsPMetric p d) {N : Set M} (hoN : o ∈ N)
    (μ : MolecularSpace p (fun u v : N ↦ d u.1 v.1) ⟨o, hoN⟩) :
    ‖map (p := p) (d := fun u v : N ↦ d u.1 v.1) (o := ⟨o, hoN⟩) (dN := d) (oN := o)
      Subtype.val μ‖ ≤ ‖μ‖ := by
  simpa only [one_mul] using
    norm_map_le (hd.restrict N) hd zero_le_one (fun _ _ ↦ by simp) μ

/-- **Finite-subspace exhaustion of the molecular `p`-norm (`Finset M` formulation)**:
for any `p`-metric `d` on `M`, any finite subset `F : Finset M` with `o ∈ F`, and scalars
`a : M → ℝ`, the molecular `p`-norm of `∑ x ∈ F, a x • delta x` in `MolecularSpace p d o` equals
the infimum over all finite supersets `N : Finset M` (`F ⊆ N`) of its intrinsic `p`-norm in
`MolecularSpace p (fun u v : N ↦ d u.1 v.1) ⟨o, ...⟩`. -/
theorem norm_sum_delta_eq_sInf_finset (hd : PaperLib.Metric.IsPMetric p d)
    {F : Finset M} (hoF : o ∈ F) (a : M → ℝ) :
    ‖∑ x ∈ F, a x • (delta x : MolecularSpace p d o)‖ =
      sInf {r : ℝ | ∃ (N : Finset M) (hFN : F ⊆ N),
        r = ‖∑ x ∈ F.attach, a x.1 •
          (delta (⟨x.1, hFN x.2⟩ : N) :
            MolecularSpace p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩)‖} := by
  classical
  let μM : MolecularSpace p d o := ∑ x ∈ F, a x • delta x
  let S_fin : Set ℝ := {r : ℝ | ∃ (N : Finset M) (hFN : F ⊆ N),
    r = ‖∑ x ∈ F.attach, a x.1 •
      (delta (⟨x.1, hFN x.2⟩ : N) :
        MolecularSpace p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩)‖}
  have hmap_eq : ∀ (N : Finset M) (hFN : F ⊆ N),
      map (p := p) (d := fun u v : N ↦ d u.1 v.1) (o := ⟨o, hFN hoF⟩) (dN := d) (oN := o)
        Subtype.val
        (∑ x ∈ F.attach, a x.1 •
          (delta (⟨x.1, hFN x.2⟩ : N) :
            MolecularSpace p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩)) = μM := fun N hFN ↦ by
    rw [map_sum]; dsimp only [μM]
    rw [← F.sum_attach (fun x ↦ a x • (delta x : MolecularSpace p d o))]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, map_delta_of_eq Subtype.val rfl]
  have h_le : ∀ r ∈ S_fin, ‖μM‖ ≤ r := by
    rintro _ ⟨N, hFN, rfl⟩; rw [← hmap_eq N hFN]; exact norm_map_subtype_le hd (hFN hoF) _
  refine le_antisymm (le_csInf ⟨_, F, Finset.Subset.rfl, rfl⟩ h_le)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hrpow_lt : μM.normRpow < (‖μM‖ + ε) ^ p := by
    rw [← norm_rpow_eq_normRpow hd.pos]
    exact Real.rpow_lt_rpow (norm_nonneg μM) (lt_add_of_pos_right ‖μM‖ hε) hd.pos
  obtain ⟨_, ⟨n, c, x, y, hxy, hμ_rep, rfl⟩, hs_lt⟩ :=
    exists_lt_of_csInf_lt
      (normRpowSet_nonempty (fun z hz ↦ (hd.pos_of_ne hz).ne') μM) hrpow_lt
  let N : Finset M := F ∪ Finset.univ.image x ∪ Finset.univ.image y
  have hFN : F ⊆ N := Finset.subset_union_left.trans Finset.subset_union_left
  let xN : Fin n → N := fun i ↦ ⟨x i, Finset.subset_union_left
    (Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))⟩
  let yN : Fin n → N := fun i ↦
    ⟨y i, Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))⟩
  have hxyN : ∀ i : Fin n, xN i ≠ yN i := fun i h ↦ hxy i (congrArg Subtype.val h)
  let μN : MolecularSpace p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩ :=
    ∑ u ∈ F.attach, a u.1 • delta ⟨u.1, hFN u.2⟩
  have hμN_rep : μN = ∑ i : Fin n, c i • atom (xN i) (yN i) := by
    apply map_injective (dN := d) (oN := o) Subtype.val_injective rfl
    rw [hmap_eq N hFN, hμ_rep, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_atom_of_dist_eq (hxyN i) (hxy i) rfl]
  have hpow := Real.rpow_le_rpow (normRpow_nonneg μN)
    ((normRpow_le_of_rep hxyN hμN_rep).trans hs_lt.le) (one_div_pos.mpr hd.pos).le
  rw [← norm_def, ← Real.rpow_mul (add_nonneg (norm_nonneg μM) hε.le),
    mul_one_div_cancel hd.pos.ne', Real.rpow_one] at hpow
  exact (csInf_le ⟨‖μM‖, h_le⟩ ⟨N, hFN, rfl⟩).trans hpow

/-- **Finite-subspace exhaustion of the molecular `p`-norm (`Set.Finite` formulation)**:
for any `p`-metric `d` on `M`, any `F : Finset M` with `o ∈ F`, and `a : M → ℝ`,
`‖∑ x ∈ F, a x • delta x‖` equals the infimum of its intrinsic norms across all finite subsets
`N : Set M` containing `F`. -/
theorem norm_sum_delta_eq_sInf_finite_set (hd : PaperLib.Metric.IsPMetric p d)
    {F : Finset M} (hoF : o ∈ F) (a : M → ℝ) :
    ‖∑ x ∈ F, a x • (delta x : MolecularSpace p d o)‖ =
      sInf {r : ℝ | ∃ (N : Set M) (_ : N.Finite) (hFN : (F : Set M) ⊆ N),
        r = ‖∑ x ∈ F.attach, a x.1 •
          (delta (⟨x.1, hFN x.2⟩ : N) :
            MolecularSpace p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩)‖} := by
  rw [norm_sum_delta_eq_sInf_finset hd hoF a]
  congr 1; ext r; refine ⟨?_, ?_⟩
  · rintro ⟨N, hFN, rfl⟩; exact ⟨(N : Set M), N.finite_toSet, Finset.coe_subset.mpr hFN, rfl⟩
  · rintro ⟨N, hNfin, hFN, rfl⟩
    let Nfin : Finset M := hNfin.toFinset
    have hFN' : F ⊆ Nfin := fun x hx ↦ hNfin.mem_toFinset.mpr (hFN hx)
    refine ⟨Nfin, hFN', ?_⟩
    let e : N ≃ Nfin := ⟨fun u ↦ ⟨u.1, hNfin.mem_toFinset.mpr u.2⟩,
      fun v ↦ ⟨v.1, hNfin.mem_toFinset.mp v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let μ₁ : MolecularSpace p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩ :=
      ∑ x ∈ F.attach, a x.1 • delta ⟨x.1, hFN x.2⟩
    let μ₂ : MolecularSpace p (fun u v : Nfin ↦ d u.1 v.1) ⟨o, hFN' hoF⟩ :=
      ∑ x ∈ F.attach, a x.1 • delta ⟨x.1, hFN' x.2⟩
    have h1 : ‖map (p := p) (d := fun u v : N ↦ d u.1 v.1) (o := ⟨o, hFN hoF⟩)
        (dN := fun u v : Nfin ↦ d u.1 v.1) (oN := ⟨o, hFN' hoF⟩) e μ₁‖ ≤ 1 * ‖μ₁‖ :=
      norm_map_le (hd.restrict N) (hd.restrict (Nfin : Set M)) zero_le_one
        (fun _ _ ↦ by simp [e]) μ₁
    have h2 : ‖map (p := p) (d := fun u v : Nfin ↦ d u.1 v.1) (o := ⟨o, hFN' hoF⟩)
        (dN := fun u v : N ↦ d u.1 v.1) (oN := ⟨o, hFN hoF⟩) e.symm μ₂‖ ≤ 1 * ‖μ₂‖ :=
      norm_map_le (hd.restrict (Nfin : Set M)) (hd.restrict N) zero_le_one
        (fun _ _ ↦ by simp [e]) μ₂
    have hmap1 :
        map (p := p) (d := fun u v : N ↦ d u.1 v.1) (o := ⟨o, hFN hoF⟩)
          (dN := fun u v : Nfin ↦ d u.1 v.1) (oN := ⟨o, hFN' hoF⟩) e μ₁ = μ₂ := by
      dsimp only [μ₁, μ₂]; rw [map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, map_delta_of_eq e rfl]; rfl
    have hmap2 :
        map (p := p) (d := fun u v : Nfin ↦ d u.1 v.1) (o := ⟨o, hFN' hoF⟩)
          (dN := fun u v : N ↦ d u.1 v.1) (oN := ⟨o, hFN hoF⟩) e.symm μ₂ = μ₁ := by
      dsimp only [μ₁, μ₂]; rw [map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, map_delta_of_eq e.symm rfl]; rfl
    rw [hmap1, one_mul] at h1; rw [hmap2, one_mul] at h2; exact le_antisymm h2 h1

end UnitBallAndFiniteReduction

/-! ### 5. Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness on `(ℝ, dist, 0)`: `‖delta x - delta y‖ = |x - y|` for every `0 < p ≤ 1`. -/
theorem norm_delta_sub_real {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x y : ℝ) :
    ‖(delta x - delta y : MolecularSpace p (dist : ℝ → ℝ → ℝ) 0)‖ = |x - y| := by
  rw [norm_delta_sub (PaperLib.Metric.isPMetric_dist_real hp0 hp1), Real.dist_eq]

/-- Positive non-metric witness on `(ℝ, |· - ·| ^ (1 / p), 0)`: even though `(ℝ, |· - ·| ^ (1 / p))`
admits no nonzero real-valued Lipschitz functionals for `0 < p < 1`, the molecular `p`-norm
satisfies `‖delta x - delta y‖ = |x - y| ^ (1 / p)`. -/
theorem norm_delta_sub_abs_rpow_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x y : ℝ) :
    ‖(delta x - delta y : MolecularSpace p (fun u v : ℝ ↦ |u - v| ^ (1 / p)) 0)‖ =
      |x - y| ^ (1 / p) :=
  norm_delta_sub (PaperLib.Metric.isPMetric_abs_rpow_inv hp0 hp1) x y

/-- Concrete finite `p`-Banach witness on the two-point subset `{0, 1} ⊆ ℝ` (`0 < p ≤ 1`):
`MolecularSpace p dist ⟨0, ...⟩` is a `1`-dimensional `p`-Banach space whose closed unit ball
equals `pConvexHull p (moleculeSet p dist ⟨0, ...⟩)`. -/
theorem isPBanachSpace_twoPoint {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let P2 : Set ℝ := {(0 : ℝ), 1}
    let d2 : P2 → P2 → ℝ := fun u v ↦ dist u.1 v.1
    let o2 : P2 := ⟨0, Or.inl rfl⟩
    IsPBanachSpace (MolecularSpace p d2 o2) p ∧
      PaperLib.Convex.pConvexHull p (moleculeSet p d2 o2) =
        {μ : MolecularSpace p d2 o2 | ‖μ‖ ≤ 1} := by
  intro P2 d2 o2
  have hd2 : PaperLib.Metric.IsPMetric p d2 :=
    (PaperLib.Metric.isPMetric_dist_real hp0 hp1).restrict P2
  have : Nontrivial P2 :=
    ⟨⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  exact ⟨isPBanachSpace_of_finite hd2, pConvexHull_moleculeSet_eq_closedUnitBall hd2⟩

/-- Negative sharpness witness: on the `p`-pseudometric space `ℝ × Bool` with
`d u v = |u.1 - v.1|` and basepoint `(0, false)` (`0 < p ≤ 1`), `d` satisfies the `p`-triangle
inequality, yet `μ = delta (0, true) ≠ 0` has `μ.normRpowSet.Nonempty` and `‖μ‖ = 0`. -/
theorem exists_ne_zero_norm_eq_zero_of_pseudometric {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let d : (ℝ × Bool) → (ℝ × Bool) → ℝ := fun u v ↦ |u.1 - v.1|
    let o : ℝ × Bool := (0, false)
    (∀ u v w, d u w ^ p ≤ d u v ^ p + d v w ^ p) ∧
      ∃ μ : MolecularSpace p d o, μ ≠ 0 ∧ μ.normRpowSet.Nonempty ∧ ‖μ‖ = 0 := by
  intro d o; let μ : MolecularSpace p d o := delta (0, true)
  have hmem : ∀ ε : ℝ, 0 < ε → 2 * ε ^ p ∈ μ.normRpowSet := fun ε hε ↦ by
    have h0 : ((0 : ℝ), true) ≠ (ε, false) := by simp
    have h1 : (ε, false) ≠ o := fun h ↦ hε.ne' (congrArg Prod.fst h)
    refine ⟨2, fun _ ↦ ε, Fin.cases (0, true) fun _ ↦ (ε, false),
      Fin.cases (ε, false) fun _ ↦ o, fun i ↦ by fin_cases i <;> assumption, ?_,
      by rw [Fin.sum_univ_two, abs_of_pos hε]; ring⟩
    rw [Fin.sum_univ_two]; change μ = ε • atom (0, true) (ε, false) + ε • atom (ε, false) o
    rw [atom_of_ne h0, atom_of_ne h1, show d (0, true) (ε, false) = ε by simp [d, abs_of_pos hε],
      show d (ε, false) o = ε by simp [d, o, abs_of_pos hε], smul_inv_smul₀ hε.ne',
      smul_inv_smul₀ hε.ne', delta_root, sub_zero, sub_add_cancel]
  refine ⟨fun u v w ↦ (Real.rpow_le_rpow (abs_nonneg _) (by
    simpa only [Real.dist_eq] using dist_triangle u.1 v.1 w.1) hp0.le).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp0.le hp1),
    μ, fun h0 ↦ one_ne_zero (by
      have hc := congrArg (fun ν : MolecularSpace p d o ↦ ν.coeff (0, true)) h0
      rwa [coeff_delta_self (by simp [o]), coeff_zero] at hc), ⟨_, hmem 1 one_pos⟩, ?_⟩
  rw [norm_def, show μ.normRpow = 0 from le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by
    rw [zero_add]; refine (csInf_le (bddBelow_normRpowSet μ)
      (hmem _ (Real.rpow_pos_of_pos (half_pos hδ) (1 / p)))).trans_eq ?_
    rw [← Real.rpow_mul (half_pos hδ).le, one_div_mul_cancel hp0.ne', Real.rpow_one]; ring)
    (normRpow_nonneg μ), Real.zero_rpow (one_div_ne_zero hp0.ne')]

end Witnesses
end MolecularSpace
end PaperLib.NormedSpace
