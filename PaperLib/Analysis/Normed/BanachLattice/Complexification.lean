module

public import PaperLib.Analysis.Normed.BanachLattice.ContinuousMap
public import PaperLib.Analysis.Normed.BanachLattice.Kakutani
public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
public import PaperLib.MeasureTheory.Function.Lp.Dual
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Dual.Complexification
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complexification of Banach Lattices, Duals, and Canonical Function Spaces

This module develops Banach-lattice order, integral, duality, and supremum infrastructure on
`TauCeti.Complexification` and canonical function-space Banach lattices:

1. **Real positive cone in complexifications (`BanachLattice.nonnegCone`)**: characterization,
   closure under addition and nonnegative real scaling, norm-closedness under solid norms, and
   spanning of `TauCeti.Complexification E` by four nonnegative real vectors.
2. **Exact Taylor-norm integral bounds**: for `0 ≤ u(s)` and `‖ε(s)‖ ≤ 1`,
   `‖∫ ε(s) • ofReal (u(s))‖ ≤ ‖∫ ofReal (u(s))‖` for both general Bochner integrals and interval
   integrals.
3. **Complexification dual decomposition and norm recovery**: splitting any
   `φ : StrongDual ℂ (TauCeti.Complexification E)` on real elements into four nonnegative elements
   of `OrderedDual E` of norm at most `‖φ‖`, together with Hahn–Banach norm recovery from
   nonnegative unit dual functionals.
4. **Compact supremum theorem**: `IsCompact.exists_isLUB_of_hasAMNorm` (Schaefer,
   Proposition II.7.6) showing every nonempty norm-compact subset of an `AM`-Banach lattice admits
   a least upper bound with inherited norm and sign bounds (reusing `OrderedDual.instHasALNorm`
   from `Kakutani`).
5. **Canonical `Lᵖ` and `C(K)` complexifications**: `MeasureTheory.Lp.instOneHasALNorm`,
   `MeasureTheory.Lp.complexificationEquiv`,
   `MeasureTheory.Lp.dualEquivOfHolderConjugate_nonneg_iff`, and the linear isometry equivalence
   `ContinuousMap.complexificationEquiv` (reusing `ContinuousMap.instHasSolidNorm` and
   `ContinuousMap.instHasAMNorm` from `ContinuousMap` and `ContinuousMap.instPosSMulMono` from
   `OrderUnit`).

## Main declarations

- `BanachLattice.nonnegCone` (`_def`, `mem_nonnegCone_iff`, `ofReal_mem_nonnegCone_iff`,
  `nonnegCone_zero_mem`, `nonnegCone_add_mem`, `nonnegCone_smul_mem`, `isClosed_nonnegCone`,
  `nonnegCone_spans`)
- `BanachLattice.norm_integral_smul_ofReal_le`,
  `BanachLattice.norm_intervalIntegral_smul_ofReal_le`
- `BanachLattice.exists_posPart_negPart_strongDual_complexification`,
  `BanachLattice.norm_apply_ofReal_le_of_strongDual_complexification`,
  `BanachLattice.norm_le_two_mul_of_forall_nonneg_orderedDual_le`,
  `BanachLattice.norm_le_of_nonneg_of_forall_nonneg_orderedDual_le`
- `IsCompact.exists_isLUB_of_hasAMNorm`, `IsCompact.exists_isLUB_of_hasAMNorm_nonneg`
- `MeasureTheory.Lp.instOneHasALNorm`, `MeasureTheory.Lp.complexificationEquiv` (`_apply`,
  `_apply_ofReal`, `_re_symm`, `_im_symm`, `symm_mem_nonnegCone_iff_ae`),
  `MeasureTheory.Lp.dualEquivOfHolderConjugate_nonneg_iff`
- `ContinuousMap.complexificationEquiv` (`_apply`, `_symm_re_apply`, `_symm_im_apply`,
  `symm_mem_nonnegCone_iff`)
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace BanachLattice

/-! ### Real Positive Cone in Complexifications -/

section NonnegCone

/-- The real nonnegative cone `{z | z.im = 0 ∧ 0 ≤ z.re}` inside `TauCeti.Complexification E`. -/
def nonnegCone (E : Type*) [Zero E] [Preorder E] : Set (TauCeti.Complexification E) :=
  {z | z.im = 0 ∧ 0 ≤ z.re}

/-- Definitional characterization of `BanachLattice.nonnegCone`. -/
theorem nonnegCone_def (E : Type*) [Zero E] [Preorder E] :
    nonnegCone E = {z | z.im = 0 ∧ 0 ≤ z.re} := by rfl

/-- Membership characterization for `BanachLattice.nonnegCone`. -/
@[simp, grind =]
theorem mem_nonnegCone_iff {E : Type*} [Zero E] [Preorder E] {z : TauCeti.Complexification E} :
    z ∈ nonnegCone E ↔ z.im = 0 ∧ 0 ≤ z.re := by rfl

/-- A real vector embeds into `BanachLattice.nonnegCone E` if and only if it is nonnegative. -/
theorem ofReal_mem_nonnegCone_iff {E : Type*} [Zero E] [Preorder E] {x : E} :
    TauCeti.Complexification.ofReal x ∈ nonnegCone E ↔ 0 ≤ x := by simp

/-- Zero belongs to `BanachLattice.nonnegCone E`. -/
theorem nonnegCone_zero_mem (E : Type*) [Zero E] [Preorder E] :
    (0 : TauCeti.Complexification E) ∈ nonnegCone E := by simp

/-- `BanachLattice.nonnegCone E` is closed under addition. -/
theorem nonnegCone_add_mem {E : Type*} [AddMonoid E] [Preorder E] [AddLeftMono E]
    {z w : TauCeti.Complexification E} (hz : z ∈ nonnegCone E) (hw : w ∈ nonnegCone E) :
    z + w ∈ nonnegCone E := by
  simp only [mem_nonnegCone_iff] at hz hw ⊢
  exact ⟨by simp [hz.1, hw.1], add_nonneg hz.2 hw.2⟩

/-- `BanachLattice.nonnegCone E` is closed under scaling by nonnegative real numbers. -/
theorem nonnegCone_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Preorder E] [PosSMulMono ℝ E] {r : ℝ} (hr : 0 ≤ r) {z : TauCeti.Complexification E}
    (hz : z ∈ nonnegCone E) : r • z ∈ nonnegCone E := by
  simp only [mem_nonnegCone_iff, TauCeti.Complexification.real_smul_im,
    TauCeti.Complexification.real_smul_re] at hz ⊢
  exact ⟨by simp [hz.1], smul_nonneg hr hz.2⟩

/-- In a normed real space with an order-closed topology (in particular, any normed lattice with a
solid norm), `BanachLattice.nonnegCone E` is norm-closed. -/
theorem isClosed_nonnegCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [OrderClosedTopology E] : IsClosed (nonnegCone E) := by
  have heq : nonnegCone E = (TauCeti.Complexification.imCLM E ⁻¹' {0}) ∩
      (TauCeti.Complexification.reCLM E ⁻¹' Ici (0 : E)) := by ext z; simp
  rw [heq]
  exact (isClosed_singleton.preimage (TauCeti.Complexification.imCLM E).continuous).inter
    (isClosed_Ici.preimage (TauCeti.Complexification.reCLM E).continuous)

/-- Every element of `TauCeti.Complexification E` is a complex combination of four nonnegative
vectors `(ofReal a - ofReal b) + Complex.I • (ofReal c - ofReal d)`. -/
theorem nonnegCone_spans {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] (z : TauCeti.Complexification E) :
    ∃ a b c d : E, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
      z = (TauCeti.Complexification.ofReal a - TauCeti.Complexification.ofReal b) +
        Complex.I • (TauCeti.Complexification.ofReal c - TauCeti.Complexification.ofReal d) := by
  refine ⟨z.re⁺, z.re⁻, z.im⁺, z.im⁻,
    posPart_nonneg z.re, negPart_nonneg z.re, posPart_nonneg z.im, negPart_nonneg z.im, ?_⟩
  have hre : TauCeti.Complexification.ofReal z.re⁺ - TauCeti.Complexification.ofReal z.re⁻ =
      TauCeti.Complexification.ofReal z.re := by ext <;> simp [posPart_sub_negPart]
  have him : TauCeti.Complexification.ofReal z.im⁺ - TauCeti.Complexification.ofReal z.im⁻ =
      TauCeti.Complexification.ofReal z.im := by ext <;> simp [posPart_sub_negPart]
  rw [hre, him, TauCeti.Complexification.re_add_I_smul_im]

end NonnegCone

/-! ### Exact Taylor-Norm Integral Bounds -/

section IntegralBounds

private lemma norm_smul_le_of_nonneg_of_abs_le_one {E : Type*} [NormedAddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {c : ℝ}
    (hc : |c| ≤ 1) {u : E} (hu : 0 ≤ u) : -u ≤ c • u ∧ c • u ≤ u := by
  rw [abs_le] at hc
  refine ⟨?_, ?_⟩
  · have h : 0 ≤ (c + 1) • u := smul_nonneg (by linarith [hc.1]) hu
    rw [add_smul, one_smul, add_comm] at h; exact neg_le_iff_add_nonneg'.mpr h
  · have h : 0 ≤ (1 - c) • u := smul_nonneg (by linarith [hc.2]) hu
    rwa [sub_smul, one_smul, sub_nonneg] at h

/-- **Exact Taylor-norm Bochner integral bound**: if `u` is nonnegative almost everywhere and
`‖ε s‖ ≤ 1` almost everywhere, then `‖∫ s, ε s • ofReal (u s) ∂μ‖ ≤ ‖∫ s, ofReal (u s) ∂μ‖`. -/
theorem norm_integral_smul_ofReal_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {ε : α → ℂ} {u : α → E}
    (hεm : AEStronglyMeasurable ε μ) (hε1 : ∀ᵐ s ∂μ, ‖ε s‖ ≤ 1)
    (hu0 : ∀ᵐ s ∂μ, 0 ≤ u s) (hui : Integrable u μ) :
    ‖∫ s, ε s • TauCeti.Complexification.ofReal (u s) ∂μ‖ ≤
      ‖∫ s, TauCeti.Complexification.ofReal (u s) ∂μ‖ := by
  have heq_ofReal : (fun s ↦ TauCeti.Complexification.ofReal (u s)) =
      fun s ↦ (TauCeti.Complexification.ofRealLI E).toContinuousLinearMap (u s) :=
    funext fun s ↦ (TauCeti.Complexification.ofRealLI_apply (u s)).symm
  have hint_ofReal : Integrable (fun s ↦ TauCeti.Complexification.ofReal (u s)) μ :=
    heq_ofReal ▸ (TauCeti.Complexification.ofRealLI E).toContinuousLinearMap.integrable_comp hui
  have hofReal_int : ∫ s, TauCeti.Complexification.ofReal (u s) ∂μ =
      TauCeti.Complexification.ofReal (∫ s, u s ∂μ) := by
    simpa only [TauCeti.Complexification.ofRealLI_apply] using
      (TauCeti.Complexification.ofRealLI E).integral_comp_comm u
  rw [hofReal_int, TauCeti.Complexification.norm_ofReal]
  have hint_prod : Integrable (fun s ↦ ε s • TauCeti.Complexification.ofReal (u s)) μ := by
    refine hui.mono (hεm.smul hint_ofReal.aestronglyMeasurable) ?_
    filter_upwards [hε1] with s hs
    rw [norm_smul, TauCeti.Complexification.norm_ofReal]
    exact mul_le_of_le_one_left (norm_nonneg (u s)) hs
  refine TauCeti.Complexification.norm_le_iff.mpr fun w ↦ ?_
  set c : ℂ := (w : ℂ)
  have hsmul_int : Integrable (fun s ↦ c • (ε s • TauCeti.Complexification.ofReal (u s))) μ :=
    hint_prod.smul c
  have hre_fun : (fun s ↦ TauCeti.Complexification.reCLM E
        (c • (ε s • TauCeti.Complexification.ofReal (u s)))) =
      fun s ↦ (c * ε s).re • u s := funext fun s ↦ by
    rw [TauCeti.Complexification.reCLM_apply, smul_smul, TauCeti.Complexification.smul_re,
      TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im, smul_zero, sub_zero]
  have hre_eq : (c • ∫ s, ε s • TauCeti.Complexification.ofReal (u s) ∂μ).re =
      ∫ s, (c * ε s).re • u s ∂μ := by
    rw [← integral_smul c, ← TauCeti.Complexification.reCLM_apply,
      ← (TauCeti.Complexification.reCLM E).integral_comp_comm hsmul_int, hre_fun]
  have hint_re : Integrable (fun s ↦ (c * ε s).re • u s) μ :=
    hre_fun ▸ (TauCeti.Complexification.reCLM E).integrable_comp hsmul_int
  have : IsOrderedModule ℝ E := {}
  have hae : ∀ᵐ s ∂μ, -u s ≤ (c * ε s).re • u s ∧ (c * ε s).re • u s ≤ u s := by
    filter_upwards [hε1, hu0] with s hs hu
    refine norm_smul_le_of_nonneg_of_abs_le_one ?_ hu
    exact (Complex.abs_re_le_norm _).trans ((norm_mul c (ε s)).trans_le (by simp [c, hs]))
  have hle1 : -(∫ s, u s ∂μ) ≤ ∫ s, (c * ε s).re • u s ∂μ := by
    rw [← integral_neg]; exact integral_mono_ae hui.neg hint_re (hae.mono fun _ h ↦ h.1)
  have hle2 : ∫ s, (c * ε s).re • u s ∂μ ≤ ∫ s, u s ∂μ :=
    integral_mono_ae hint_re hui (hae.mono fun _ h ↦ h.2)
  rw [hre_eq]
  exact HasSolidNorm.solid <| (sup_le hle2 (neg_le.mp hle1)).trans_eq
    (abs_of_nonneg (integral_nonneg_of_ae hu0)).symm

/-- **Exact Taylor-norm interval integral bound**: if `u` is interval-integrable on `a..b` and
nonnegative a.e. on `Set.uIoc a b`, and `ε` is a.e.-strongly measurable with `‖ε s‖ ≤ 1` a.e. on
`Set.uIoc a b`, then `‖∫ s in a..b, ε s • ofReal (u s) ∂μ‖ ≤ ‖∫ s in a..b, ofReal (u s) ∂μ‖`. -/
theorem norm_intervalIntegral_smul_ofReal_le {E : Type*} {μ : Measure ℝ} {a b : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {ε : ℝ → ℂ} {u : ℝ → E}
    (hεm : AEStronglyMeasurable ε (μ.restrict (uIoc a b)))
    (hε1 : ∀ᵐ s ∂μ.restrict (uIoc a b), ‖ε s‖ ≤ 1)
    (hu0 : ∀ᵐ s ∂μ.restrict (uIoc a b), 0 ≤ u s)
    (hui : IntervalIntegrable u μ a b) :
    ‖∫ s in a..b, ε s • TauCeti.Complexification.ofReal (u s) ∂μ‖ ≤
      ‖∫ s in a..b, TauCeti.Complexification.ofReal (u s) ∂μ‖ := by
  wlog hab : a ≤ b generalizing a b
  · rw [uIoc_comm] at hεm hε1 hu0
    rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a,
      norm_neg, norm_neg]
    exact this hεm hε1 hu0 hui.symm (le_of_not_ge hab)
  rw [uIoc_of_le hab] at hεm hε1 hu0
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact norm_integral_smul_ofReal_le hεm hε1 hu0
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hui)

end IntegralBounds

/-! ### Complexification Dual Decomposition and Hahn–Banach Norm Recovery -/

section DualDecomposition

private lemma norm_posPart_le_of_hasSolidNorm {Z : Type*} [NormedAddCommGroup Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [HasSolidNorm Z] (η : Z) : ‖η⁺‖ ≤ ‖η‖ :=
  (norm_le_norm_of_nonneg_of_le (posPart_nonneg η)
    (posPart_def η ▸ sup_le (le_abs_self η) (abs_nonneg η))).trans_eq (norm_abs_eq_norm η)

private lemma norm_negPart_le_of_hasSolidNorm {Z : Type*} [NormedAddCommGroup Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [HasSolidNorm Z] (η : Z) : ‖η⁻‖ ≤ ‖η‖ :=
  (norm_le_norm_of_nonneg_of_le (negPart_nonneg η)
    (negPart_def η ▸ sup_le (neg_le_abs η) (abs_nonneg η))).trans_eq (norm_abs_eq_norm η)

private lemma abs_orderedDual_apply_le_apply_abs {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] {ψ : OrderedDual E} (hψ : 0 ≤ ψ)
    (x : E) : |OrderedDual.ofOrderedDual ψ x| ≤ OrderedDual.ofOrderedDual ψ |x| := by
  have hmono : Monotone (OrderedDual.ofOrderedDual ψ) := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢
    simpa only [map_sub] using (OrderedDual.nonneg_iff.mp hψ) (b - a) hab
  exact abs_le.mpr
    ⟨neg_le.mp (by simpa only [map_neg] using hmono (neg_le_abs x)), hmono (le_abs_self x)⟩

/-- Any continuous `ℂ`-linear functional `φ` on `TauCeti.Complexification E` restricts on real
vectors `ofReal x` to a difference of two nonnegative real functionals for the real part plus `i`
times a difference of two nonnegative real functionals for the imaginary part, each of norm at
most `‖φ‖`. -/
theorem exists_posPart_negPart_strongDual_complexification {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    (φ : StrongDual ℂ (TauCeti.Complexification E)) :
    ∃ ψ₁ ψ₂ ψ₃ ψ₄ : OrderedDual E,
      0 ≤ ψ₁ ∧ 0 ≤ ψ₂ ∧ 0 ≤ ψ₃ ∧ 0 ≤ ψ₄ ∧
      ‖ψ₁‖ ≤ ‖φ‖ ∧ ‖ψ₂‖ ≤ ‖φ‖ ∧ ‖ψ₃‖ ≤ ‖φ‖ ∧ ‖ψ₄‖ ≤ ‖φ‖ ∧
      ∀ x : E, φ (TauCeti.Complexification.ofReal x) =
        ((OrderedDual.ofOrderedDual ψ₁ x - OrderedDual.ofOrderedDual ψ₂ x : ℝ) : ℂ) +
          Complex.I *
            ((OrderedDual.ofOrderedDual ψ₃ x - OrderedDual.ofOrderedDual ψ₄ x : ℝ) : ℂ) := by
  let q := (TauCeti.Complexification.strongDualEquiv E).symm φ
  have hq : ‖q‖ ≤ ‖φ‖ := TauCeti.Complexification.norm_strongDualEquiv_symm_apply_le E φ
  let ηre : OrderedDual E := OrderedDual.toOrderedDual q.re
  let ηim : OrderedDual E := OrderedDual.toOrderedDual q.im
  have hηre : ‖ηre‖ ≤ ‖φ‖ := (OrderedDual.norm_toOrderedDual q.re).trans_le
    ((TauCeti.Complexification.norm_re_le q).trans hq)
  have hηim : ‖ηim‖ ≤ ‖φ‖ := (OrderedDual.norm_toOrderedDual q.im).trans_le
    ((TauCeti.Complexification.norm_im_le q).trans hq)
  refine ⟨ηre⁺, ηre⁻, ηim⁺, ηim⁻,
    posPart_nonneg ηre, negPart_nonneg ηre, posPart_nonneg ηim, negPart_nonneg ηim,
    (norm_posPart_le_of_hasSolidNorm ηre).trans hηre,
    (norm_negPart_le_of_hasSolidNorm ηre).trans hηre,
    (norm_posPart_le_of_hasSolidNorm ηim).trans hηim,
    (norm_negPart_le_of_hasSolidNorm ηim).trans hηim, fun x ↦ ?_⟩
  have hre_eq : OrderedDual.ofOrderedDual ηre⁺ x - OrderedDual.ofOrderedDual ηre⁻ x =
      (φ (TauCeti.Complexification.ofReal x)).re := by
    rw [← sub_apply, ← map_sub, posPart_sub_negPart]; simp [ηre, q]
  have him_eq : OrderedDual.ofOrderedDual ηim⁺ x - OrderedDual.ofOrderedDual ηim⁻ x =
      (φ (TauCeti.Complexification.ofReal x)).im := by
    rw [← sub_apply, ← map_sub, posPart_sub_negPart]; simp [ηim, q]
  rw [hre_eq, him_eq, mul_comm Complex.I, Complex.re_add_im]

/-- Norm bound on `φ (ofReal x)` via four nonnegative ordered dual functionals of norm at most
`‖φ‖`. -/
theorem norm_apply_ofReal_le_of_strongDual_complexification {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    (φ : StrongDual ℂ (TauCeti.Complexification E)) :
    ∃ ψ₁ ψ₂ ψ₃ ψ₄ : OrderedDual E,
      0 ≤ ψ₁ ∧ 0 ≤ ψ₂ ∧ 0 ≤ ψ₃ ∧ 0 ≤ ψ₄ ∧
      ‖ψ₁‖ ≤ ‖φ‖ ∧ ‖ψ₂‖ ≤ ‖φ‖ ∧ ‖ψ₃‖ ≤ ‖φ‖ ∧ ‖ψ₄‖ ≤ ‖φ‖ ∧
      ∀ x : E, ‖φ (TauCeti.Complexification.ofReal x)‖ ≤
        OrderedDual.ofOrderedDual (ψ₁ + ψ₂ + ψ₃ + ψ₄) |x| := by
  obtain ⟨ψ₁, ψ₂, ψ₃, ψ₄, h1, h2, h3, h4, hn1, hn2, hn3, hn4, hdecomp⟩ :=
    exists_posPart_negPart_strongDual_complexification φ
  refine ⟨ψ₁, ψ₂, ψ₃, ψ₄, h1, h2, h3, h4, hn1, hn2, hn3, hn4, fun x ↦ ?_⟩
  rw [hdecomp x]
  have hre : ‖((OrderedDual.ofOrderedDual ψ₁ x - OrderedDual.ofOrderedDual ψ₂ x : ℝ) : ℂ)‖ ≤
      OrderedDual.ofOrderedDual ψ₁ |x| + OrderedDual.ofOrderedDual ψ₂ |x| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_orderedDual_apply_le_apply_abs h1 x)
      (abs_orderedDual_apply_le_apply_abs h2 x))
  have him : ‖Complex.I *
      ((OrderedDual.ofOrderedDual ψ₃ x - OrderedDual.ofOrderedDual ψ₄ x : ℝ) : ℂ)‖ ≤
      OrderedDual.ofOrderedDual ψ₃ |x| + OrderedDual.ofOrderedDual ψ₄ |x| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_orderedDual_apply_le_apply_abs h3 x)
      (abs_orderedDual_apply_le_apply_abs h4 x))
  refine (norm_add_le _ _).trans ((add_le_add hre him).trans_eq ?_)
  simp only [map_add, add_apply]; ring

/-- **Hahn–Banach norm recovery from nonnegative unit dual functionals**: if
`|ofOrderedDual ψ x| ≤ C` for every nonnegative `ψ : OrderedDual E` of norm `≤ 1`, then
`‖x‖ ≤ 2 * C`. -/
theorem norm_le_two_mul_of_forall_nonneg_orderedDual_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {x : E} {C : ℝ}
    (h : ∀ ψ : OrderedDual E, 0 ≤ ψ → ‖ψ‖ ≤ 1 → |OrderedDual.ofOrderedDual ψ x| ≤ C) :
    ‖x‖ ≤ 2 * C := by
  obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' ℝ x
  let η : OrderedDual E := OrderedDual.toOrderedDual g
  have hη : ‖η‖ ≤ 1 := (OrderedDual.norm_toOrderedDual g).trans_le hg1
  have hpos := h η⁺ (posPart_nonneg η) ((norm_posPart_le_of_hasSolidNorm η).trans hη)
  have hneg := h η⁻ (negPart_nonneg η) ((norm_negPart_le_of_hasSolidNorm η).trans hη)
  have hgx' : ‖x‖ = OrderedDual.ofOrderedDual η⁺ x - OrderedDual.ofOrderedDual η⁻ x := by
    rw [← sub_apply, ← map_sub, posPart_sub_negPart]; exact hgx.symm
  calc ‖x‖ = |OrderedDual.ofOrderedDual η⁺ x - OrderedDual.ofOrderedDual η⁻ x| := by
        rw [← hgx', abs_of_nonneg (norm_nonneg x)]
    _ ≤ |OrderedDual.ofOrderedDual η⁺ x| + |OrderedDual.ofOrderedDual η⁻ x| := abs_sub _ _
    _ ≤ C + C := add_le_add hpos hneg
    _ = 2 * C := (two_mul C).symm

/-- For nonnegative `x : E`, testing against nonnegative unit dual functionals recovers `‖x‖ ≤ C`
without the factor of `2`. -/
theorem norm_le_of_nonneg_of_forall_nonneg_orderedDual_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {x : E} (hx : 0 ≤ x) {C : ℝ}
    (h : ∀ ψ : OrderedDual E, 0 ≤ ψ → ‖ψ‖ ≤ 1 → |OrderedDual.ofOrderedDual ψ x| ≤ C) :
    ‖x‖ ≤ C := by
  obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' ℝ x
  let η : OrderedDual E := OrderedDual.toOrderedDual g
  have hη : ‖η‖ ≤ 1 := (OrderedDual.norm_toOrderedDual g).trans_le hg1
  have hpos := h η⁺ (posPart_nonneg η) ((norm_posPart_le_of_hasSolidNorm η).trans hη)
  exact hgx.symm.trans_le (((le_posPart η : η ≤ η⁺) x hx).trans ((le_abs_self _).trans hpos))

end DualDecomposition

end BanachLattice

/-! ### Suprema of Compact Subsets in `AM`-Banach Lattices (Schaefer II.7.6) -/

namespace IsCompact

section AMCompactSup

private lemma norm_sup_le_max_of_hasAMNorm {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [HasAMNorm E] (a b : E) :
    ‖a ⊔ b‖ ≤ max ‖a‖ ‖b‖ := by
  have habs : |a ⊔ b| ≤ |a| ⊔ |b| := by
    refine abs_le'.mpr ⟨sup_le ((le_abs_self a).trans le_sup_left)
        ((le_abs_self b).trans le_sup_right), ?_⟩
    rw [neg_sup]; exact inf_le_of_left_le ((neg_le_abs a).trans le_sup_left)
  exact (HasSolidNorm.solid (habs.trans_eq
    (abs_of_nonneg (le_sup_of_le_left (abs_nonneg a))).symm)).trans_eq <|
    (HasAMNorm.norm_sup_eq_max (abs_nonneg a) (abs_nonneg b)).trans
      (by rw [norm_abs_eq_norm, norm_abs_eq_norm])

private lemma norm_finset_sup'_le_of_hasAMNorm {α E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [HasAMNorm E]
    {F : Finset α} (hF : F.Nonempty) (f : α → E) {M : ℝ} (hM : ∀ a ∈ F, ‖f a‖ ≤ M) :
    ‖F.sup' hF f‖ ≤ M := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hM a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
      rw [Finset.sup'_cons (H := hs)]
      exact (norm_sup_le_max_of_hasAMNorm (f a) (s.sup' hs f)).trans <|
        max_le (hM a (Finset.mem_cons_self a s))
          (ih fun b hb ↦ hM b (Finset.mem_cons_of_mem hb))

private lemma norm_finset_sup'_lt_of_hasAMNorm_nonneg {α E : Type*} [NormedAddCommGroup E]
    [Lattice E] [HasAMNorm E] {F : Finset α} (hF : F.Nonempty) (f : α → E)
    (hf0 : ∀ a ∈ F, 0 ≤ f a) {r : ℝ} (hr : ∀ a ∈ F, ‖f a‖ < r) : ‖F.sup' hF f‖ < r := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hr a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
      obtain ⟨b, hb⟩ := hs
      have hs0 : 0 ≤ s.sup' ⟨b, hb⟩ f :=
        (hf0 b (Finset.mem_cons_of_mem hb)).trans (Finset.le_sup' f hb)
      rw [Finset.sup'_cons (H := ⟨b, hb⟩),
        HasAMNorm.norm_sup_eq_max (hf0 a (Finset.mem_cons_self a s)) hs0]
      exact max_lt (hr a (Finset.mem_cons_self a s))
        (ih (fun c hc ↦ hf0 c (Finset.mem_cons_of_mem hc))
          (fun c hc ↦ hr c (Finset.mem_cons_of_mem hc)))

/-- **Existence of least upper bounds for norm-compact sets in `AM`-Banach lattices (Schaefer,
Proposition II.7.6)**: every nonempty norm-compact subset `s` of a Banach lattice with `HasAMNorm`
admits a least upper bound `y` in `E`, with `‖y‖ ≤ M` whenever `0 ≤ M` and `‖x‖ ≤ M` on `s`, and
`0 ≤ y` whenever `s ⊆ {x | 0 ≤ x}`. -/
theorem exists_isLUB_of_hasAMNorm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [HasAMNorm E]
    {s : Set E} (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ y : E, IsLUB s y ∧ (∀ M : ℝ, 0 ≤ M → (∀ x ∈ s, ‖x‖ ≤ M) → ‖y‖ ≤ M) ∧
      ((∀ x ∈ s, 0 ≤ x) → 0 ≤ y) := by
  classical
  have hex : ∀ n : ℕ, ∃ A : Finset E, (A : Set E) ⊆ s ∧ A.Nonempty ∧
      ∀ x ∈ s, ∃ y ∈ A, dist x y < ((1 : ℝ) / 2) ^ n := fun n ↦ by
    obtain ⟨t, hts, htfin, hcov⟩ :=
      Metric.finite_approx_of_totallyBounded hs.totallyBounded (((1 : ℝ) / 2) ^ n) (by positivity)
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y₀, hy₀, _⟩ := Set.mem_iUnion₂.mp (hcov hx₀)
    refine ⟨htfin.toFinset, by simpa using hts, ⟨y₀, htfin.mem_toFinset.mpr hy₀⟩, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨y, htfin.mem_toFinset.mpr hy, Metric.mem_ball.mp hball⟩
  choose A hAsub hAne hAcov using hex
  let F : ℕ → Finset E := fun n ↦ (Finset.range (n + 1)).biUnion A
  have hFsub : ∀ n, (F n : Set E) ⊆ s := fun n x hx ↦ by
    simp only [F, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_range, mem_iUnion] at hx
    obtain ⟨k, _, hxk⟩ := hx; exact hAsub k hxk
  have hFA : ∀ n, A n ⊆ F n := fun n x hx ↦
    Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hx⟩
  have hFne : ∀ n, (F n).Nonempty := fun n ↦ (hAne n).mono (hFA n)
  have hFmono : ∀ n, F n ⊆ F (n + 1) := fun n ↦
    Finset.biUnion_subset_biUnion_of_subset_left A (Finset.range_mono (Nat.le_succ (n + 1)))
  let v : ℕ → E := fun n ↦ (F n).sup' (hFne n) id
  have hv_mono : ∀ n, v n ≤ v (n + 1) := fun n ↦
    Finset.sup'_le _ _ fun x hx ↦ Finset.le_sup' id (hFmono n hx)
  have hv_diff_eq : ∀ n,
      v (n + 1) - v n = (F (n + 1)).sup' (hFne (n + 1)) fun z ↦ (z - v n)⁺ := fun n ↦
    le_antisymm
      (sub_le_iff_le_add.mpr <| Finset.sup'_le _ _ fun z hz ↦ sub_le_iff_le_add.mp <|
        (le_posPart (z - v n)).trans (Finset.le_sup' (fun w ↦ (w - v n)⁺) hz))
      (Finset.sup'_le _ _ fun z hz ↦ posPart_def (z - v n) ▸
        sup_le (sub_le_sub_right (Finset.le_sup' id hz) (v n)) (sub_nonneg.mpr (hv_mono n)))
  have hv_step : ∀ n, dist (v n) (v (n + 1)) ≤ ((1 : ℝ) / 2) ^ n := fun n ↦ by
    rw [dist_comm, dist_eq_norm, hv_diff_eq n]
    refine (norm_finset_sup'_lt_of_hasAMNorm_nonneg (hFne (n + 1)) (fun z ↦ (z - v n)⁺)
      (fun z _ ↦ posPart_nonneg _) fun z hz ↦ ?_).le
    obtain ⟨w, hwA, hwdist⟩ := hAcov n z (hFsub (n + 1) hz)
    have hle_pos : (z - v n)⁺ ≤ |z - w| := posPart_def (z - v n) ▸
      sup_le ((sub_le_sub_left (Finset.le_sup' id (hFA n hwA)) z).trans (le_abs_self _))
        (abs_nonneg _)
    exact ((norm_le_norm_of_nonneg_of_le (posPart_nonneg _) hle_pos).trans_eq
      (by rw [norm_abs_eq_norm, dist_eq_norm])).trans_lt hwdist
  have hcauchy : CauchySeq v :=
    cauchySeq_of_le_geometric_two (C := 2) fun n ↦ by simpa [one_div] using hv_step n
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩, fun M _ hM ↦ ?_, fun hs0 ↦ ?_⟩
  · choose xseq hxseq using fun n ↦ hAcov n x hx
    have hx_lim : Tendsto xseq atTop (𝓝 x) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      exact lt_trans (lt_of_lt_of_le (hxseq n).2
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)) hN
    exact le_of_tendsto_of_tendsto' hx_lim hy fun n ↦ Finset.le_sup' id (hFA n (hxseq n).1)
  · exact le_of_tendsto hy (Eventually.of_forall fun n ↦
      Finset.sup'_le _ _ fun z hz ↦ hu (hFsub n hz))
  · exact le_of_tendsto hy.norm (Eventually.of_forall fun n ↦
      norm_finset_sup'_le_of_hasAMNorm (hFne n) id fun z hz ↦ hM z (hFsub n hz))
  · exact ge_of_tendsto hy (Eventually.of_forall fun n ↦ by
      obtain ⟨z, hz⟩ := hFne n; exact (hs0 z (hFsub n hz)).trans (Finset.le_sup' id hz))

/-- Nonnegative specialization of `IsCompact.exists_isLUB_of_hasAMNorm`: a nonempty norm-compact
subset of the positive cone of an `AM`-Banach lattice has a nonnegative least upper bound with
inherited norm bound. -/
theorem exists_isLUB_of_hasAMNorm_nonneg {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [HasAMNorm E]
    {s : Set E} (hs : IsCompact s) (hne : s.Nonempty) (hs0 : ∀ x ∈ s, 0 ≤ x) :
    ∃ y : E, 0 ≤ y ∧ IsLUB s y ∧ (∀ M : ℝ, 0 ≤ M → (∀ x ∈ s, ‖x‖ ≤ M) → ‖y‖ ≤ M) := by
  obtain ⟨y, hlub, hnorm, hnonneg⟩ := hs.exists_isLUB_of_hasAMNorm hne
  exact ⟨y, hnonneg hs0, hlub, hnorm⟩

end AMCompactSup

end IsCompact

/-! ### `L¹` `AL`-Norm, `Lᵖ` Complexification, and Dual Positivity -/

namespace MeasureTheory.Lp

section ALNorm

/-- For any measure `μ`, the real space `Lp ℝ 1 μ` carries an abstract `L`-norm
(`‖f + g‖ = ‖f‖ + ‖g‖` for `0 ≤ f, g`). -/
instance instOneHasALNorm {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    HasALNorm (Lp ℝ 1 μ) where
  norm_add_eq_add f g hf hg := by
    rw [MeasureTheory.L1.norm_eq_integral_of_nonneg (add_nonneg hf hg),
      MeasureTheory.L1.norm_eq_integral_of_nonneg hf,
      MeasureTheory.L1.norm_eq_integral_of_nonneg hg,
      ← integral_add (memLp_one_iff_integrable.mp (Lp.memLp f))
        (memLp_one_iff_integrable.mp (Lp.memLp g))]
    exact integral_congr_ae (Lp.coeFn_add f g)

end ALNorm

private lemma coeFn_ofReal_add_I_smul_compLpL {α : Type*} [MeasurableSpace α] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : Measure α) (x y : Lp ℝ p μ) :
    ∀ᵐ a ∂μ, (Complex.ofRealCLM.compLpL p μ x +
        Complex.I • Complex.ofRealCLM.compLpL p μ y) a = (x a : ℂ) + Complex.I * (y a : ℂ) := by
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL p μ x)
      (Complex.I • Complex.ofRealCLM.compLpL p μ y),
    ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (p := p) (μ := μ) x,
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL p μ y),
    ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (p := p) (μ := μ) y]
    with a ha1 ha2 ha3 ha4
  rw [ha1, Pi.add_apply, ha2, ha3, Pi.smul_apply, ha4, Complex.ofRealCLM_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]

section LpComplexification

variable {α : Type*} [MeasurableSpace α] (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α)

/-- Canonical `ℂ`-linear topological isomorphism between `TauCeti.Complexification (Lp ℝ p μ)`
and `Lp ℂ p μ` (`1 ≤ p`). -/
noncomputable def complexificationEquiv :
    TauCeti.Complexification (Lp ℝ p μ) ≃L[ℂ] Lp ℂ p μ where
  toFun z := Complex.ofRealCLM.compLpL p μ z.re + Complex.I • Complex.ofRealCLM.compLpL p μ z.im
  invFun f := ⟨Complex.reCLM.compLpL p μ f, Complex.imCLM.compLpL p μ f⟩
  map_add' z w := by
    simp only [TauCeti.Complexification.add_re, TauCeti.Complexification.add_im, map_add,
      smul_add]; abel
  map_smul' c z := by
    ext1
    filter_upwards [coeFn_ofReal_add_I_smul_compLpL p μ (c • z).re (c • z).im,
      Lp.coeFn_smul c (Complex.ofRealCLM.compLpL p μ z.re +
        Complex.I • Complex.ofRealCLM.compLpL p μ z.im),
      coeFn_ofReal_add_I_smul_compLpL p μ z.re z.im,
      Lp.coeFn_sub (c.re • z.re) (c.im • z.im), Lp.coeFn_add (c.im • z.re) (c.re • z.im),
      Lp.coeFn_smul c.re z.re, Lp.coeFn_smul c.im z.im,
      Lp.coeFn_smul c.im z.re, Lp.coeFn_smul c.re z.im]
      with a ha1 ha2 ha3 hsub hadd hs1 hs2 hs3 hs4
    rw [RingHom.id_apply, ha1, TauCeti.Complexification.smul_re, TauCeti.Complexification.smul_im,
      ha2, Pi.smul_apply, ha3, hsub, hadd]
    simp only [Pi.sub_apply, Pi.add_apply, hs1, hs2, hs3, hs4, Pi.smul_apply, smul_eq_mul]
    apply Complex.ext
    · simp
    · simp; ring
  left_inv z := by
    ext1 <;> ext1
    · filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.reCLM (p := p) (μ := μ)
          (Complex.ofRealCLM.compLpL p μ z.re + Complex.I • Complex.ofRealCLM.compLpL p μ z.im),
        coeFn_ofReal_add_I_smul_compLpL p μ z.re z.im] with a ha1 ha2
      rw [ha1, ha2]; simp [Complex.reCLM_apply]
    · filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.imCLM (p := p) (μ := μ)
          (Complex.ofRealCLM.compLpL p μ z.re + Complex.I • Complex.ofRealCLM.compLpL p μ z.im),
        coeFn_ofReal_add_I_smul_compLpL p μ z.re z.im] with a ha1 ha2
      rw [ha1, ha2]; simp [Complex.imCLM_apply]
  right_inv f := by
    ext1
    filter_upwards [coeFn_ofReal_add_I_smul_compLpL p μ
        (Complex.reCLM.compLpL p μ f) (Complex.imCLM.compLpL p μ f),
      ContinuousLinearMap.coeFn_compLpL Complex.reCLM (p := p) (μ := μ) f,
      ContinuousLinearMap.coeFn_compLpL Complex.imCLM (p := p) (μ := μ) f] with a ha1 ha2 ha3
    rw [ha1, ha2, ha3]
    simp [Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I, Complex.re_add_im]
  continuous_toFun := by
    have hre : Continuous fun z : TauCeti.Complexification (Lp ℝ p μ) ↦ z.re :=
      (TauCeti.Complexification.reCLM _).continuous.congr fun z ↦
        TauCeti.Complexification.reCLM_apply z
    have him : Continuous fun z : TauCeti.Complexification (Lp ℝ p μ) ↦ z.im :=
      (TauCeti.Complexification.imCLM _).continuous.congr fun z ↦
        TauCeti.Complexification.imCLM_apply z
    exact ((Complex.ofRealCLM.compLpL p μ).continuous.comp hre).add
      (((Complex.ofRealCLM.compLpL p μ).continuous.comp him).const_smul Complex.I)
  continuous_invFun :=
    ((TauCeti.Complexification.equivProd (Lp ℝ p μ)).symm.continuous.comp
      ((Complex.reCLM.compLpL p μ).continuous.prodMk
        (Complex.imCLM.compLpL p μ).continuous)).congr fun f ↦
      TauCeti.Complexification.equivProd_symm_apply _

variable {p μ}

/-- Evaluation formula for `MeasureTheory.Lp.complexificationEquiv`. -/
theorem complexificationEquiv_apply (z : TauCeti.Complexification (Lp ℝ p μ)) :
    complexificationEquiv p μ z =
      Complex.ofRealCLM.compLpL p μ z.re + Complex.I • Complex.ofRealCLM.compLpL p μ z.im := by
  rfl

/-- Evaluation of `MeasureTheory.Lp.complexificationEquiv` on a real `Lᵖ` element `ofReal x`. -/
@[simp]
theorem complexificationEquiv_apply_ofReal (x : Lp ℝ p μ) :
    complexificationEquiv p μ (TauCeti.Complexification.ofReal x) =
      Complex.ofRealCLM.compLpL p μ x := by
  rw [complexificationEquiv_apply, TauCeti.Complexification.ofReal_re,
    TauCeti.Complexification.ofReal_im, map_zero, smul_zero, add_zero]

/-- The real part of `(complexificationEquiv p μ).symm f` is `Complex.reCLM.compLpL p μ f`. -/
@[simp]
theorem complexificationEquiv_re_symm (f : Lp ℂ p μ) :
    ((complexificationEquiv p μ).symm f).re = Complex.reCLM.compLpL p μ f := by rfl

/-- Imaginary part of `(complexificationEquiv p μ).symm f` as `Complex.imCLM.compLpL p μ f`. -/
@[simp]
theorem complexificationEquiv_im_symm (f : Lp ℂ p μ) :
    ((complexificationEquiv p μ).symm f).im = Complex.imCLM.compLpL p μ f := by rfl

/-- Membership of `(complexificationEquiv p μ).symm f` in `BanachLattice.nonnegCone (Lp ℝ p μ)`
is equivalent to `f` being almost everywhere real and nonnegative. -/
theorem symm_mem_nonnegCone_iff_ae (f : Lp ℂ p μ) :
    (complexificationEquiv p μ).symm f ∈ BanachLattice.nonnegCone (Lp ℝ p μ) ↔
      ∀ᵐ a ∂μ, (f a).im = 0 ∧ 0 ≤ (f a).re := by
  rw [BanachLattice.mem_nonnegCone_iff, complexificationEquiv_re_symm,
    complexificationEquiv_im_symm, Lp.eq_zero_iff_ae_eq_zero, ← Lp.coeFn_nonneg]
  have him : Complex.imCLM.compLpL p μ f =ᵐ[μ] 0 ↔ ∀ᵐ a ∂μ, (f a).im = 0 :=
    ⟨fun h ↦ by
      filter_upwards [h, ContinuousLinearMap.coeFn_compLpL Complex.imCLM (p := p) (μ := μ) f]
        with a ha1 ha2; rwa [ha2] at ha1,
     fun h ↦ by
      filter_upwards [h, ContinuousLinearMap.coeFn_compLpL Complex.imCLM (p := p) (μ := μ) f]
        with a ha1 ha2; rwa [ha2]⟩
  have hre : (0 : α → ℝ) ≤ᵐ[μ] Complex.reCLM.compLpL p μ f ↔ ∀ᵐ a ∂μ, 0 ≤ (f a).re :=
    ⟨fun h ↦ by
      filter_upwards [h, ContinuousLinearMap.coeFn_compLpL Complex.reCLM (p := p) (μ := μ) f]
        with a ha1 ha2; rwa [ha2] at ha1,
     fun h ↦ by
      filter_upwards [h, ContinuousLinearMap.coeFn_compLpL Complex.reCLM (p := p) (μ := μ) f]
        with a ha1 ha2; rwa [ha2]⟩
  rw [him, hre, ← eventually_and]

end LpComplexification

section DualPositivity

private lemma measure_null_of_setIntegral_nonpos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : Set α} (hA : MeasurableSet A) {h : α → ℝ}
    (hint : IntegrableOn h A μ) (hpos : ∀ x ∈ A, 0 < h x) (hle : ∫ x in A, h x ∂μ ≤ 0) :
    μ A = 0 := by
  have hae_nonneg : 0 ≤ᵐ[μ.restrict A] h := (ae_restrict_mem hA).mono fun x hx ↦ (hpos x hx).le
  have hae0 : h =ᵐ[μ.restrict A] 0 := (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint).mp
    (le_antisymm hle (integral_nonneg_of_ae hae_nonneg))
  have hae_false : ∀ᵐ x ∂μ.restrict A, False := by
    filter_upwards [ae_restrict_mem hA, hae0] with x hx hzx; exact (hpos x hx).ne' hzx
  simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using
    ae_iff.mp hae_false

/-- On a `σ`-finite measure space, an element `g ∈ L^q(μ)` (`1 < q ≤ ∞`, conjugate to `p ≠ ∞`)
is almost everywhere real and nonnegative if and only if its pairing under
`dualEquivOfHolderConjugate ℂ μ q p hp_top` sends every a.e. real nonnegative `f ∈ L^p(μ)` to a
nonnegative real number. -/
theorem dualEquivOfHolderConjugate_nonneg_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp_top : p ≠ ∞) (g : Lp ℂ q μ) :
    (∀ᵐ a ∂μ, (g a).im = 0 ∧ 0 ≤ (g a).re) ↔
      ∀ f : Lp ℂ p μ, (∀ᵐ a ∂μ, (f a).im = 0 ∧ 0 ≤ (f a).re) →
        (dualEquivOfHolderConjugate ℂ μ q p hp_top g f).im = 0 ∧
          0 ≤ (dualEquivOfHolderConjugate ℂ μ q p hp_top g f).re := by
  constructor
  · intro hg f hf
    rw [dualEquivOfHolderConjugate_apply]
    have hint : Integrable (fun a ↦ g a * f a) μ := (Lp.memLp g).integrable_mul (Lp.memLp f)
    have hae : ∀ᵐ a ∂μ, (g a * f a).im = 0 ∧ 0 ≤ (g a * f a).re := by
      filter_upwards [hg, hf] with a hga hfa
      exact ⟨by simp only [Complex.mul_im, hga.1, hfa.1, zero_mul, mul_zero, add_zero],
        by simp only [Complex.mul_re, hga.1, hfa.1, mul_zero, sub_zero]
           exact mul_nonneg hga.2 hfa.2⟩
    exact ⟨by rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
              exact integral_eq_zero_of_ae (hae.mono fun _ h ↦ h.1),
           by rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
              exact integral_nonneg_of_ae (hae.mono fun _ h ↦ h.2)⟩
  · intro htest
    have hg_im_m : Measurable (fun a ↦ (g a).im) :=
      Complex.continuous_im.measurable.comp (Lp.stronglyMeasurable g).measurable
    have hg_re_m : Measurable (fun a ↦ (g a).re) :=
      Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable g).measurable
    have h_ind_int : ∀ (A : Set α) (hA : MeasurableSet A) (hAtop : μ A ≠ ∞),
        IntegrableOn g A μ := fun A hA hAtop ↦ by
      have hint := (Lp.memLp g).integrable_mul (Lp.memLp (indicatorConstLp p hA hAtop (1 : ℂ)))
      have heq : (fun a ↦ g a * indicatorConstLp p hA hAtop (1 : ℂ) a) =ᵐ[μ] A.indicator g := by
        filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hA) (hμs := hAtop) (c := (1 : ℂ))]
          with a ha; by_cases hxa : a ∈ A <;> simp [ha, hxa]
      exact (integrable_indicator_iff hA).mp ((integrable_congr heq).mp hint)
    have h_set : ∀ (A : Set α) (hA : MeasurableSet A) (hAtop : μ A ≠ ∞),
        (∫ a in A, g a ∂μ).im = 0 ∧ 0 ≤ (∫ a in A, g a ∂μ).re := fun A hA hAtop ↦ by
      let f : Lp ℂ p μ := indicatorConstLp p hA hAtop (1 : ℂ)
      have hf : ∀ᵐ a ∂μ, (f a).im = 0 ∧ 0 ≤ (f a).re := by
        filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hA) (hμs := hAtop) (c := (1 : ℂ))]
          with a ha; by_cases hxa : a ∈ A <;> simp [f, ha, hxa]
      have heq_pair : dualEquivOfHolderConjugate ℂ μ q p hp_top g f = ∫ a in A, g a ∂μ := by
        rw [coe_dualEquivOfHolderConjugate, toDual_indicatorConstLp g hA hAtop (1 : ℂ), mul_one]
      simpa only [heq_pair] using htest f hf
    have hnull_clm : ∀ (L : ℂ →L[ℝ] ℝ) (n : ℕ),
        (∀ A (hA : MeasurableSet A) (ht : μ A ≠ ∞), L (∫ a in A, g a ∂μ) ≤ 0) →
        μ (spanningSets μ n ∩ {a | 0 < L (g a)}) = 0 := fun L n hL ↦ by
      let S := spanningSets μ n ∩ {a | 0 < L (g a)}
      have hS : MeasurableSet S := (measurableSet_spanningSets μ n).inter
        (measurableSet_lt measurable_const
          (L.continuous.measurable.comp (Lp.stronglyMeasurable g).measurable))
      have htop : μ S ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)).ne
      have hint := h_ind_int S hS htop
      refine measure_null_of_setIntegral_nonpos hS (L.integrable_comp hint) (fun _ hx ↦ hx.2) ?_
      rw [L.integral_comp_comm hint]; exact hL S hS htop
    have hμApos : ∀ n, μ (spanningSets μ n ∩ {a | 0 < (g a).im}) = 0 := fun n ↦
      hnull_clm Complex.imCLM n fun A hA ht ↦ by simp [(h_set A hA ht).1]
    have hμAneg : ∀ n, μ (spanningSets μ n ∩ {a | (g a).im < 0}) = 0 := fun n ↦ by
      simpa only [neg_apply, Complex.imCLM_apply, Left.neg_pos_iff] using
        hnull_clm (-Complex.imCLM) n fun A hA ht ↦ by simp [(h_set A hA ht).1]
    have hμBneg : ∀ n, μ (spanningSets μ n ∩ {a | (g a).re < 0}) = 0 := fun n ↦ by
      simpa only [neg_apply, Complex.reCLM_apply, Left.neg_pos_iff] using
        hnull_clm (-Complex.reCLM) n fun A hA ht ↦ by simpa using (h_set A hA ht).2
    have hbad : {a | ¬((g a).im = 0 ∧ 0 ≤ (g a).re)} ⊆
        (⋃ n, spanningSets μ n ∩ {a | 0 < (g a).im}) ∪
          (⋃ n, spanningSets μ n ∩ {a | (g a).im < 0}) ∪
          (⋃ n, spanningSets μ n ∩ {a | (g a).re < 0}) := fun a ha ↦ by
      obtain ⟨n, hn⟩ := mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ mem_univ a)
      by_cases him0 : (g a).im = 0
      · exact Or.inr (mem_iUnion.mpr ⟨n, hn, lt_of_not_ge fun hre ↦ ha ⟨him0, hre⟩⟩)
      · rcases lt_or_gt_of_ne him0 with him_lt | him_gt
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨n, hn, him_lt⟩))
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨n, hn, him_gt⟩))
    exact ae_iff.mpr <| measure_mono_null hbad <| measure_union_null
      (measure_union_null (measure_iUnion_null hμApos) (measure_iUnion_null hμAneg))
      (measure_iUnion_null hμBneg)

end DualPositivity

end MeasureTheory.Lp

/-! ### Complexification Isometry on `ContinuousMap` -/

namespace ContinuousMap

section Complexification

private lemma continuous_complexification_toFun {K : Type*} [TopologicalSpace K]
    (z : TauCeti.Complexification C(K, ℝ)) :
    Continuous (fun x ↦ (⟨z.re x, z.im x⟩ : ℂ)) :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    (z.re.continuous.prodMk z.im.continuous)).congr fun _ ↦ Complex.ext (by simp) (by simp)

variable (K : Type*) [TopologicalSpace K] [CompactSpace K]

/-- Canonical `ℂ`-linear isometric equivalence between `TauCeti.Complexification C(K, ℝ)` and
`C(K, ℂ)` for any compact topological space `K`. -/
noncomputable def complexificationEquiv :
    TauCeti.Complexification C(K, ℝ) ≃ₗᵢ[ℂ] C(K, ℂ) where
  toFun z := ⟨fun x ↦ ⟨z.re x, z.im x⟩, continuous_complexification_toFun z⟩
  invFun f := ⟨⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩,
    ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩⟩
  map_add' z w := by ext x; apply Complex.ext <;> simp
  map_smul' c z := by
    ext x; apply Complex.ext
    · simp
    · simp; ring
  left_inv z := by ext x <;> rfl
  right_inv f := by ext x; rfl
  norm_map' z := by
    let Φz : C(K, ℂ) := ⟨fun x ↦ ⟨z.re x, z.im x⟩, continuous_complexification_toFun z⟩
    change ‖Φz‖ = ‖z‖
    refine le_antisymm ((norm_le Φz (norm_nonneg z)).mpr fun x ↦ ?_) ?_
    · change ‖(⟨z.re x, z.im x⟩ : ℂ)‖ ≤ ‖z‖
      set c : ℂ := ⟨z.re x, z.im x⟩
      by_cases hc : c = 0
      · simp [hc, norm_nonneg]
      · let w : Circle := ⟨(‖c‖ : ℂ) / c, by simp [Submonoid.unitSphere, hc]⟩
        have hre : ((w : ℂ) • z).re x = ‖c‖ := by
          calc ((w : ℂ) • z).re x = ((w : ℂ) * c).re := by simp [c, Complex.mul_re]
            _ = ((‖c‖ : ℂ)).re := by rw [div_mul_cancel₀ _ hc]
            _ = ‖c‖ := Complex.ofReal_re ‖c‖
        calc ‖c‖ = ‖((w : ℂ) • z).re x‖ := by rw [hre, Real.norm_of_nonneg (norm_nonneg c)]
          _ ≤ ‖((w : ℂ) • z).re‖ := norm_coe_le_norm _ x
          _ ≤ ‖z‖ := TauCeti.Complexification.norm_circle_smul_re_le w z
    · refine TauCeti.Complexification.norm_le_iff.mpr fun w ↦
        (norm_le ((w : ℂ) • z).re (norm_nonneg Φz)).mpr fun x ↦ ?_
      have hre : ((w : ℂ) • z).re x = ((w : ℂ) * Φz x).re := by simp [Φz, Complex.mul_re]
      rw [hre, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans ((by simp : ‖(w : ℂ) * Φz x‖ = ‖Φz x‖).trans_le
        (Φz.norm_coe_le_norm x))

variable {K}

/-- Pointwise evaluation of `ContinuousMap.complexificationEquiv`. -/
@[simp]
theorem complexificationEquiv_apply (z : TauCeti.Complexification C(K, ℝ)) (x : K) :
    complexificationEquiv K z x = ⟨z.re x, z.im x⟩ := by rfl

/-- Pointwise evaluation of the real part of `(ContinuousMap.complexificationEquiv K).symm f`. -/
@[simp]
theorem complexificationEquiv_symm_re_apply (f : C(K, ℂ)) (x : K) :
    ((complexificationEquiv K).symm f).re x = (f x).re := by rfl

/-- Pointwise evaluation of the imaginary part of
`(ContinuousMap.complexificationEquiv K).symm f`. -/
@[simp]
theorem complexificationEquiv_symm_im_apply (f : C(K, ℂ)) (x : K) :
    ((complexificationEquiv K).symm f).im x = (f x).im := by rfl

/-- Membership of `(ContinuousMap.complexificationEquiv K).symm f` in
`BanachLattice.nonnegCone C(K, ℝ)` is equivalent to `f` taking nonnegative real values everywhere.
-/
theorem symm_mem_nonnegCone_iff (f : C(K, ℂ)) :
    (complexificationEquiv K).symm f ∈ BanachLattice.nonnegCone C(K, ℝ) ↔
      ∀ x : K, (f x).im = 0 ∧ 0 ≤ (f x).re := by
  rw [BanachLattice.mem_nonnegCone_iff, ContinuousMap.ext_iff, le_def]
  simp only [complexificationEquiv_symm_im_apply, coe_zero, Pi.zero_apply,
    complexificationEquiv_symm_re_apply]
  exact forall_and.symm

end Complexification

end ContinuousMap

end
