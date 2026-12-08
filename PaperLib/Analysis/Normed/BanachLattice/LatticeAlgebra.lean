module

public import PaperLib.Algebra.VectorLattice.FAlgebra
public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import PaperLib.Analysis.Normed.BanachLattice.ContinuousMap
public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
public import PaperLib.Topology.ContinuousMap.Cocompact.Order
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import TauCeti.Analysis.Normed.Algebra.Arens.ApproximateUnit

import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Vector and Banach Lattice Algebras, $f$-Algebras, Arens Positivity, and Function-Algebra Rigidity

This module develops Banach lattice algebra infrastructure across canonical normed-lattice and
function-algebra carriers: vector lattice algebras (`BanachLattice.IsVectorLatticeAlgebra`), almost
$f$-algebras (`BanachLattice.IsAlmostFAlgebra`), bridges from `VectorLattice.IsFAlgebra`,
AM-spaces with unit (`BanachLattice.IsAMSpaceWithUnit`), Bernau–Huijsmans identity positivity
(`BanachLattice.nonneg_one_of_norm_one`), canonical instances and separating witnesses on
`C(K, ℝ)`, `C₀(X, ℝ)`, `MonoidLpOneAlgebra ℝ M`, `BanachLattice.AlmostFAlgebraProd`, and `PiLp 1`,
bidual `OrderedDual` and Arens positivity with Palmer's Proposition 5.1.9, Martignon's Proposition
1.4, and Davidson's Theorem I.4.8 approximate units for closed subalgebras of `C(K, ℝ)`.

## Main declarations

- `BanachLattice.IsVectorLatticeAlgebra`, `BanachLattice.isVectorLatticeAlgebra_iff`,
  `BanachLattice.mul_nonneg_of_nonneg`,
  `BanachLattice.IsVectorLatticeAlgebra.mul_le_mul_of_nonneg_left`,
  `BanachLattice.IsVectorLatticeAlgebra.mul_le_mul_of_nonneg_right`,
  `BanachLattice.abs_mul_le_abs_mul_abs`, `BanachLattice.IsAlmostFAlgebra`,
  `BanachLattice.isAlmostFAlgebra_iff`, `BanachLattice.IsAlmostFAlgebra.mul_self_nonneg`,
  `BanachLattice.isAlmostFAlgebra_of_isFAlgebra`, `BanachLattice.IsAMSpaceWithUnit`,
  `BanachLattice.isAMSpaceWithUnit_iff`, `BanachLattice.IsAMSpaceWithUnit.norm_unit_le_one`,
  `BanachLattice.IsAMSpaceWithUnit.hasSolidNorm`,
  `BanachLattice.IsAMSpaceWithUnit.norm_unit_eq_one`,
  `BanachLattice.IsAMSpaceWithUnit.norm_le_iff_abs_le_smul`,
  `BanachLattice.IsAMSpaceWithUnit.norm_le_one_iff_abs_le`,
  `BanachLattice.hasAMNorm_of_isAMSpaceWithUnit`,
  `BanachLattice.isAMSpaceWithUnit_iff_forall_orderedDual_apply_eq_norm`,
  `BanachLattice.nonneg_one_of_norm_one`
- `ContinuousMap.instPosSMulMonoOfContinuousConstSMul`,
  `ContinuousMap.instIsVectorLatticeAlgebra`, `ContinuousMap.instIsFAlgebra`,
  `ContinuousMap.isAMSpaceWithUnit_one`, `ZeroAtInftyContinuousMap.instHasAMNorm`,
  `ZeroAtInftyContinuousMap.instIsVectorLatticeAlgebra`,
  `ZeroAtInftyContinuousMap.instIsFAlgebra`, `DiscreteConvolution.MonoidLpOneAlgebra.instLattice`,
  `DiscreteConvolution.MonoidLpOneAlgebra.instHasSolidNorm`,
  `DiscreteConvolution.MonoidLpOneAlgebra.instHasALNorm`,
  `DiscreteConvolution.MonoidLpOneAlgebra.instIsVectorLatticeAlgebra`,
  `DiscreteConvolution.MonoidLpOneAlgebra.not_isAlmostFAlgebra_multiplicative_nat`,
  `BanachLattice.AlmostFAlgebraProd`, `BanachLattice.AlmostFAlgebraProd.not_isFAlgebra`,
  `BanachLattice.not_isAMSpaceWithUnit_piLp_one_fin_two`
- `OrderedDual.toDoubleDual`, `OrderedDual.inclusionCLM`, `OrderedDual.inclusion_nonneg_iff`,
  `TauCeti.arensMul_nonneg`, `TauCeti.arensMulRev_nonneg`,
  `TauCeti.arensMul_eq_self_right_of_tendsto_weakDual`,
  `TauCeti.arensMulRev_eq_self_left_of_tendsto_weakDual`
- `ContinuousMap.eq_of_isVectorLatticeAlgebra_one`, `ContinuousMap.abs_mem_of_isClosed`,
  `ContinuousMap.sup_mem_of_isClosed`, `ContinuousMap.inf_mem_of_isClosed`,
  `ContinuousMap.exists_approx_unit_of_nonUnitalSubalgebra`,
  `ContinuousMap.exists_closedBall_approx_unit_of_nonUnitalSubalgebra`

## Source correspondence

- Reusable Banach lattice algebra infrastructure supporting
  `PaperLib.Analysis.Normed.BanachLattice`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal ZeroAtInfty

private lemma nonneg_of_forall_orderedDual_nonneg {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {z : X | 0 ≤ z}) {x : X}
    (hinc : ∀ φ : OrderedDual X, 0 ≤ φ → 0 ≤ OrderedDual.ofOrderedDual φ x) : 0 ≤ x := by
  have hdual : IsPositiveLinearMap
      (OrderedDual.dualMap (ContinuousLinearMap.toSpanSingleton ℝ x)) := by
    intro φ hφ t ht
    rw [OrderedDual.dualMap_apply, ContinuousLinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul]
    exact mul_nonneg ht (hinc φ hφ)
  have hpos := (OrderedDual.isPositiveLinearMap_dualMap_iff hclosed
    (ContinuousLinearMap.toSpanSingleton ℝ x)).mp hdual
  simpa using hpos zero_le_one

namespace BanachLattice

/-! ### Core Vector Lattice Algebra, Almost $f$-Algebra, and AM-Space-with-Unit Typeclasses -/

section LatticeAlgebraClasses

/-- A (not necessarily unital) lattice-ordered ring `A` is a *vector lattice algebra* if the
product of nonnegative elements is nonnegative. -/
class IsVectorLatticeAlgebra (A : Type*) [NonUnitalRing A] [Lattice A] : Prop where
  /-- Products of nonnegative elements are nonnegative. -/
  mul_nonneg : ∀ ⦃a b : A⦄, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

/-- Unfolding equivalence for `BanachLattice.IsVectorLatticeAlgebra`. -/
@[simp, grind =]
theorem isVectorLatticeAlgebra_iff (A : Type*) [NonUnitalRing A] [Lattice A] :
    IsVectorLatticeAlgebra A ↔ ∀ ⦃a b : A⦄, 0 ≤ a → 0 ≤ b → 0 ≤ a * b :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- In a vector lattice algebra, the product of nonnegative elements is nonnegative. -/
theorem mul_nonneg_of_nonneg {A : Type*} [NonUnitalRing A] [Lattice A] [IsVectorLatticeAlgebra A]
    {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  IsVectorLatticeAlgebra.mul_nonneg ha hb

namespace IsVectorLatticeAlgebra

variable {A : Type*} [NonUnitalRing A] [Lattice A] [IsOrderedAddMonoid A]
  [IsVectorLatticeAlgebra A]

/-- Left multiplication by a nonnegative element in a vector lattice algebra is monotone. -/
theorem mul_le_mul_of_nonneg_left {a b c : A} (hbc : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := by
  have h := mul_nonneg ha (sub_nonneg.mpr hbc)
  rwa [mul_sub, sub_nonneg] at h

/-- Right multiplication by a nonnegative element in a vector lattice algebra is monotone. -/
theorem mul_le_mul_of_nonneg_right {a b c : A} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h := mul_nonneg (sub_nonneg.mpr hab) hc
  rwa [sub_mul, sub_nonneg] at h

/-- Low-priority `PosMulMono` instance induced by `IsVectorLatticeAlgebra`. -/
instance (priority := 50) toPosMulMono : PosMulMono A where
  mul_le_mul_of_nonneg_left _ ha _ _ hbc :=
    IsVectorLatticeAlgebra.mul_le_mul_of_nonneg_left hbc ha

/-- Low-priority `MulPosMono` instance induced by `IsVectorLatticeAlgebra`. -/
instance (priority := 50) toMulPosMono : MulPosMono A where
  mul_le_mul_of_nonneg_right _ hc _ _ hab :=
    IsVectorLatticeAlgebra.mul_le_mul_of_nonneg_right hab hc

end IsVectorLatticeAlgebra

/-- In any vector lattice algebra with translation-invariant order, `|a * b| ≤ |a| * |b|`. -/
theorem abs_mul_le_abs_mul_abs {A : Type*} [NonUnitalRing A] [Lattice A] [IsOrderedAddMonoid A]
    [IsVectorLatticeAlgebra A] (a b : A) : |a * b| ≤ |a| * |b| := by
  let u : A := a⁺ * b⁺ + a⁻ * b⁻
  let v : A := a⁺ * b⁻ + a⁻ * b⁺
  have hu : 0 ≤ u := add_nonneg (mul_nonneg_of_nonneg (posPart_nonneg a) (posPart_nonneg b))
    (mul_nonneg_of_nonneg (negPart_nonneg a) (negPart_nonneg b))
  have hv : 0 ≤ v := add_nonneg (mul_nonneg_of_nonneg (posPart_nonneg a) (negPart_nonneg b))
    (mul_nonneg_of_nonneg (negPart_nonneg a) (posPart_nonneg b))
  have hab_eq : a * b = u - v := by
    conv_lhs => rw [← posPart_sub_negPart a, ← posPart_sub_negPart b]
    rw [sub_mul, mul_sub, mul_sub]; dsimp only [u, v]; abel
  have hadd_eq : |a| * |b| = u + v := by
    rw [← posPart_add_negPart a, ← posPart_add_negPart b, add_mul, mul_add, mul_add]
    dsimp only [u, v]; abel
  rw [hab_eq, hadd_eq]
  exact abs_le'.mpr ⟨(sub_le_self u hv).trans (le_add_of_nonneg_right hv),
    (neg_sub u v).trans_le ((sub_le_self v hu).trans (le_add_of_nonneg_left hu))⟩

/-- A vector lattice algebra `A` is an *almost $f$-algebra* if disjoint elements have zero
product: `a ⊓ b = 0 → a * b = 0`. -/
class IsAlmostFAlgebra (A : Type*) [NonUnitalRing A] [Lattice A] : Prop extends
    IsVectorLatticeAlgebra A where
  /-- Disjoint elements multiply to zero. -/
  mul_eq_zero_of_inf_eq_zero : ∀ ⦃a b : A⦄, a ⊓ b = 0 → a * b = 0

/-- Unfolding equivalence for `BanachLattice.IsAlmostFAlgebra`. -/
@[simp, grind =]
theorem isAlmostFAlgebra_iff (A : Type*) [NonUnitalRing A] [Lattice A] :
    IsAlmostFAlgebra A ↔
      IsVectorLatticeAlgebra A ∧ ∀ ⦃a b : A⦄, a ⊓ b = 0 → a * b = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦
    { toIsVectorLatticeAlgebra := h1, mul_eq_zero_of_inf_eq_zero := h2 }⟩

/-- In any almost $f$-algebra with translation-invariant order, squares are nonnegative. -/
theorem IsAlmostFAlgebra.mul_self_nonneg {A : Type*} [NonUnitalRing A] [Lattice A]
    [IsOrderedAddMonoid A] [IsAlmostFAlgebra A] (a : A) : 0 ≤ a * a := by
  have hpn : a⁺ * a⁻ = 0 :=
    IsAlmostFAlgebra.mul_eq_zero_of_inf_eq_zero (posPart_inf_negPart_eq_zero a)
  have hnp : a⁻ * a⁺ = 0 :=
    IsAlmostFAlgebra.mul_eq_zero_of_inf_eq_zero (by rw [inf_comm, posPart_inf_negPart_eq_zero])
  have heq : a * a = a⁺ * a⁺ + a⁻ * a⁻ := by
    conv_lhs => rw [← posPart_sub_negPart a]
    rw [sub_mul, mul_sub, mul_sub, hpn, hnp, sub_zero, zero_sub, sub_neg_eq_add]
  rw [heq]
  exact add_nonneg (mul_nonneg_of_nonneg (posPart_nonneg a) (posPart_nonneg a))
    (mul_nonneg_of_nonneg (negPart_nonneg a) (negPart_nonneg a))

/-- Every $f$-algebra (`VectorLattice.IsFAlgebra`) is an almost $f$-algebra. -/
theorem isAlmostFAlgebra_of_isFAlgebra {A : Type*} [NonUnitalRing A] [Lattice A]
    [VectorLattice.IsFAlgebra A] : IsAlmostFAlgebra A where
  mul_nonneg _ _ ha hb := VectorLattice.IsFAlgebra.mul_nonneg ha hb
  mul_eq_zero_of_inf_eq_zero a b hab := by
    have h1 : a ⊓ (a * b) = 0 := by
      rw [inf_comm]
      exact VectorLattice.IsFAlgebra.mul_left_inf_eq_zero (inf_comm a b ▸ hab) (hab ▸ inf_le_left)
    have h2 : (a * b) ⊓ (a * b) = 0 := by
      rw [inf_comm]
      exact VectorLattice.IsFAlgebra.mul_right_inf_eq_zero (inf_comm (a * b) a ▸ h1)
        (hab ▸ inf_le_right)
    simpa only [inf_idem] using h2

end LatticeAlgebraClasses

/-! ### Abstract AM-Spaces with Unit -/

section AMSpaceWithUnit

/-- A real seminormed lattice `X` is an *AM-space with unit `e`* if `0 ≤ e` and the norm of
every element `x : X` is the order-unit gauge `inf {r > 0 | |x| ≤ r • e}`. -/
class IsAMSpaceWithUnit (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    (e : X) : Prop where
  /-- The order unit is nonnegative. -/
  nonneg_unit : 0 ≤ e
  /-- Every norm equals the order-unit gauge relative to `e`. -/
  norm_eq_sInf : ∀ x : X, ‖x‖ = sInf {r : ℝ | 0 < r ∧ |x| ≤ r • e}

/-- Unfolding equivalence for `BanachLattice.IsAMSpaceWithUnit`. -/
@[simp, grind =]
theorem isAMSpaceWithUnit_iff (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    (e : X) :
    IsAMSpaceWithUnit X e ↔ 0 ≤ e ∧ ∀ x : X, ‖x‖ = sInf {r : ℝ | 0 < r ∧ |x| ≤ r • e} :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsAMSpaceWithUnit

private lemma unit_gauge_bddBelow {X : Type*} [AddCommGroup X] [Lattice X] [SMul ℝ X] (e x : X) :
    BddBelow {r : ℝ | 0 < r ∧ |x| ≤ r • e} :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

private lemma unit_gauge_nonempty_of_pos {X : Type*} [AddCommGroup X] [Lattice X] [SMul ℝ X]
    (e x : X) (hpos : 0 < sInf {r : ℝ | 0 < r ∧ |x| ≤ r • e}) :
    {r : ℝ | 0 < r ∧ |x| ≤ r • e}.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Real.sInf_empty] at hpos
  exact lt_irrefl 0 hpos

/-- The order unit `e` of an AM-space with unit satisfies `‖e‖ ≤ 1`. -/
theorem norm_unit_le_one {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] {e : X} (h : IsAMSpaceWithUnit X e) : ‖e‖ ≤ 1 := by
  rw [h.norm_eq_sInf e]
  refine csInf_le (unit_gauge_bddBelow e e) ⟨zero_lt_one, ?_⟩
  rw [abs_of_nonneg h.nonneg_unit, one_smul]

/-- In a normed lattice, being an AM-space with unit automatically makes the norm solid. -/
theorem hasSolidNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] {e : X} (h : IsAMSpaceWithUnit X e) : HasSolidNorm X where
  solid {x y} hxy := by
    by_cases hy : y = 0
    · subst hy
      rw [abs_zero] at hxy
      have hx0 : x = 0 := le_antisymm ((le_abs_self x).trans hxy)
        (neg_nonpos.mp ((neg_le_abs x).trans hxy))
      simp [hx0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      rw [h.norm_eq_sInf y] at hy_pos
      rw [h.norm_eq_sInf x, h.norm_eq_sInf y]
      exact csInf_le_csInf (unit_gauge_bddBelow e x) (unit_gauge_nonempty_of_pos e y hy_pos)
        fun r hr ↦ ⟨hr.1, hxy.trans hr.2⟩

/-- In a nontrivial normed AM-space with unit `e`, `‖e‖ = 1`. -/
theorem norm_unit_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [Nontrivial X] {e : X}
    (h : IsAMSpaceWithUnit X e) : ‖e‖ = 1 := by
  refine le_antisymm h.norm_unit_le_one ?_
  have he_ne : e ≠ 0 := by
    intro he0
    obtain ⟨x, hx0⟩ := exists_ne (0 : X)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [h.norm_eq_sInf x] at hx_pos
    obtain ⟨r, _, hr⟩ := unit_gauge_nonempty_of_pos e x hx_pos
    rw [he0, smul_zero] at hr
    exact hx0 (le_antisymm ((le_abs_self x).trans hr) (neg_nonpos.mp ((neg_le_abs x).trans hr)))
  by_contra! hlt
  rw [h.norm_eq_sInf e] at hlt
  have hne : {r : ℝ | 0 < r ∧ |e| ≤ r • e}.Nonempty :=
    ⟨1, zero_lt_one, by rw [abs_of_nonneg h.nonneg_unit, one_smul]⟩
  obtain ⟨r, hr, hlt_one⟩ := (csInf_lt_iff (unit_gauge_bddBelow e e) hne).mp hlt
  have h1r : 0 < 1 - r := sub_pos.mpr hlt_one
  have hle0 : (1 - r) • e ≤ 0 := by
    have hre := hr.2; rw [abs_of_nonneg h.nonneg_unit] at hre; rwa [sub_smul, one_smul, sub_nonpos]
  have he_nonpos : e ≤ 0 := by
    have hs := smul_le_smul_of_nonneg_left hle0 (inv_nonneg.mpr h1r.le)
    rwa [smul_smul, inv_mul_cancel₀ h1r.ne', one_smul, smul_zero] at hs
  exact he_ne (le_antisymm he_nonpos h.nonneg_unit)

/-- In an AM-space with unit `e` having closed positive cone, `‖x‖ ≤ r ↔ |x| ≤ r • e` for `r > 0`.
-/
theorem norm_le_iff_abs_le_smul_of_isClosed {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {z : X | 0 ≤ z}) {e : X} (h : IsAMSpaceWithUnit X e)
    {x : X} {r : ℝ} (hr : 0 < r) : ‖x‖ ≤ r ↔ |x| ≤ r • e := by
  refine ⟨fun hxr ↦ ?_, fun hle ↦ by
    rw [h.norm_eq_sInf x]; exact csInf_le (unit_gauge_bddBelow e x) ⟨hr, hle⟩⟩
  by_cases hx0 : ‖x‖ = 0
  · have ht0 : Tendsto (fun _ : ℕ ↦ (0 : X)) atTop (𝓝 x) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨0, fun _ _ ↦ by simpa [dist_zero_left, hx0] using hε⟩
    have ht0_neg : Tendsto (fun _ : ℕ ↦ (0 : X)) atTop (𝓝 (-x)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨0, fun _ _ ↦ by
        simpa [dist_zero_left, norm_neg, hx0] using hε⟩
    have hx_eq : x = 0 := le_antisymm
      (neg_nonneg.mp (hclosed.mem_of_tendsto ht0_neg (Eventually.of_forall fun _ ↦ le_rfl)))
      (hclosed.mem_of_tendsto ht0 (Eventually.of_forall fun _ ↦ le_rfl))
    rw [hx_eq, abs_zero]; exact smul_nonneg hr.le h.nonneg_unit
  · have hx_pos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx0
    rw [h.norm_eq_sInf x] at hx_pos hxr
    have hne := unit_gauge_nonempty_of_pos e x hx_pos
    have hseq : ∀ n : ℕ, ∃ s : ℝ, 0 < s ∧ s < r + ((n : ℝ) + 1)⁻¹ ∧ |x| ≤ s • e := fun n ↦ by
      have hlt_r : sInf {s : ℝ | 0 < s ∧ |x| ≤ s • e} < r + ((n : ℝ) + 1)⁻¹ :=
        lt_of_le_of_lt hxr (lt_add_of_pos_right r (by positivity))
      obtain ⟨s, hs, hslt⟩ := (csInf_lt_iff (unit_gauge_bddBelow e x) hne).mp hlt_r
      exact ⟨s, hs.1, hslt, hs.2⟩
    choose s _ hslt hsle using hseq
    have hmem : ∀ n : ℕ, (r + 1 / ((n : ℝ) + 1)) • e - |x| ∈ {z : X | 0 ≤ z} := fun n ↦ by
      change 0 ≤ (r + 1 / ((n : ℝ) + 1)) • e - |x|; rw [sub_nonneg]
      refine (hsle n).trans ?_
      have hdiff : 0 ≤ (r + 1 / ((n : ℝ) + 1) - s n) • e :=
        smul_nonneg (sub_nonneg.mpr (by simpa only [one_div] using (hslt n).le)) h.nonneg_unit
      rwa [sub_smul, sub_nonneg] at hdiff
    have ht_coeff : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    exact sub_nonneg.mp (hclosed.mem_of_tendsto ((ht_coeff.smul_const e).sub tendsto_const_nhds)
      (Eventually.of_forall hmem))

/-- In a normed AM-space with unit `e`, `‖x‖ ≤ r ↔ |x| ≤ r • e` for `r > 0`. -/
theorem norm_le_iff_abs_le_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {e : X} (h : IsAMSpaceWithUnit X e)
    {x : X} {r : ℝ} (hr : 0 < r) : ‖x‖ ≤ r ↔ |x| ≤ r • e :=
  have : HasSolidNorm X := h.hasSolidNorm
  h.norm_le_iff_abs_le_smul_of_isClosed isClosed_nonneg hr

/-- In an AM-space with unit `e` having closed positive cone, `‖x‖ ≤ 1 ↔ |x| ≤ e`. -/
theorem norm_le_one_iff_abs_le_of_isClosed {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {z : X | 0 ≤ z}) {e : X} (h : IsAMSpaceWithUnit X e)
    {x : X} : ‖x‖ ≤ 1 ↔ |x| ≤ e := by
  simpa only [one_smul] using h.norm_le_iff_abs_le_smul_of_isClosed hclosed (x := x) zero_lt_one

/-- In a normed AM-space with unit `e`, `‖x‖ ≤ 1 ↔ |x| ≤ e`. -/
theorem norm_le_one_iff_abs_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {e : X} (h : IsAMSpaceWithUnit X e)
    {x : X} : ‖x‖ ≤ 1 ↔ |x| ≤ e :=
  have : HasSolidNorm X := h.hasSolidNorm
  h.norm_le_one_iff_abs_le_of_isClosed isClosed_nonneg

end IsAMSpaceWithUnit

/-- Every normed AM-space with unit `e` satisfies `HasAMNorm X`. -/
theorem hasAMNorm_of_isAMSpaceWithUnit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {e : X} (h : IsAMSpaceWithUnit X e) :
    HasAMNorm X := by
  have : HasSolidNorm X := h.hasSolidNorm
  refine ⟨fun x y hx hy ↦ le_antisymm ?_ ?_⟩
  · set M : ℝ := max ‖x‖ ‖y‖
    rcases eq_or_lt_of_le (le_max_of_le_left (norm_nonneg x) : 0 ≤ M) with hM0 | hMpos
    · have hxn : ‖x‖ = 0 := le_antisymm ((le_max_left ‖x‖ ‖y‖).trans_eq hM0.symm) (norm_nonneg x)
      have hyn : ‖y‖ = 0 := le_antisymm ((le_max_right ‖x‖ ‖y‖).trans_eq hM0.symm) (norm_nonneg y)
      rw [norm_eq_zero.mp hxn, norm_eq_zero.mp hyn, sup_idem, norm_zero, hM0]
    · have hxle : x ≤ M • e := by
        simpa only [abs_of_nonneg hx] using (h.norm_le_iff_abs_le_smul hMpos).mp (le_max_left _ _)
      have hyle : y ≤ M • e := by
        simpa only [abs_of_nonneg hy] using (h.norm_le_iff_abs_le_smul hMpos).mp (le_max_right _ _)
      refine (h.norm_le_iff_abs_le_smul hMpos).mpr ?_
      rw [abs_of_nonneg (le_sup_of_le_left hx)]
      exact sup_le hxle hyle
  · exact max_le (norm_le_norm_of_nonneg_of_le hx le_sup_left)
      (norm_le_norm_of_nonneg_of_le hy le_sup_right)

private lemma ofOrderedDual_mono {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Preorder X] [IsOrderedAddMonoid X] {φ : OrderedDual X} (hφ : 0 ≤ φ)
    {a b : X} (hab : a ≤ b) : OrderedDual.ofOrderedDual φ a ≤ OrderedDual.ofOrderedDual φ b := by
  have hsub := OrderedDual.nonneg_iff.mp hφ (b - a) (sub_nonneg.mpr hab)
  rw [map_sub] at hsub
  linarith

/-- A normed Riesz space `X` is an AM-space with unit `e` if and only if `0 ≤ e` and every
positive continuous linear functional attains its norm at `e`. -/
theorem isAMSpaceWithUnit_iff_forall_orderedDual_apply_eq_norm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [HasSolidNorm X] {e : X} :
    IsAMSpaceWithUnit X e ↔
      0 ≤ e ∧ ∀ φ : OrderedDual X, 0 ≤ φ → OrderedDual.ofOrderedDual φ e = ‖φ‖ := by
  refine ⟨fun h ↦ ⟨h.nonneg_unit, fun φ hφ ↦ ?_⟩, fun ⟨he0, hdual⟩ ↦ ⟨he0, fun x ↦ ?_⟩⟩
  · refine le_antisymm ?_ ?_
    · exact ((Real.le_norm_self _).trans ((OrderedDual.ofOrderedDual φ).le_opNorm e)).trans
        (mul_le_of_le_one_right (norm_nonneg _) h.norm_unit_le_one)
    · rw [← OrderedDual.norm_ofOrderedDual φ,
        ContinuousLinearMap.opNorm_eq_sSup_nonneg_closedBall (OrderedDual.ofOrderedDual φ)
          (fun _ hx ↦ hφ _ hx)]
      refine csSup_le (ContinuousLinearMap.nonempty_norm_image_nonneg_closedBall _) ?_
      rintro _ ⟨y, hy0, hynorm, rfl⟩
      have hyle : y ≤ e := by
        simpa only [abs_of_nonneg hy0] using h.norm_le_one_iff_abs_le.mp hynorm
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ y hy0)]
      exact ofOrderedDual_mono hφ hyle
  · have h_unit_bound : ∀ ⦃y : X⦄, 0 ≤ y → y ≤ e → ‖y‖ ≤ 1 := fun y hy0 hye ↦ by
      refine NormedSpace.norm_le_dual_bound ℝ y zero_le_one fun f ↦ ?_
      rw [one_mul, Real.norm_eq_abs]
      let φ : OrderedDual X := OrderedDual.toOrderedDual f
      have hp : 0 ≤ φ⁺ := posPart_nonneg φ
      have hn : 0 ≤ φ⁻ := negPart_nonneg φ
      have hp_abs : φ⁺ ≤ |φ| := by
        rw [← posPart_add_negPart φ]
        exact le_add_of_nonneg_right hn
      have hn_abs : φ⁻ ≤ |φ| := by
        rw [← posPart_add_negPart φ]
        exact le_add_of_nonneg_left hp
      have hp_norm : ‖φ⁺‖ ≤ ‖f‖ := by
        have h1 := norm_le_norm_of_nonneg_of_le hp hp_abs
        rwa [norm_abs_eq_norm, OrderedDual.norm_toOrderedDual] at h1
      have hn_norm : ‖φ⁻‖ ≤ ‖f‖ := by
        have h1 := norm_le_norm_of_nonneg_of_le hn hn_abs
        rwa [norm_abs_eq_norm, OrderedDual.norm_toOrderedDual] at h1
      have hpy : 0 ≤ OrderedDual.ofOrderedDual φ⁺ y ∧ OrderedDual.ofOrderedDual φ⁺ y ≤ ‖f‖ :=
        ⟨hp y hy0, (ofOrderedDual_mono hp hye).trans ((hdual φ⁺ hp).symm ▸ hp_norm)⟩
      have hny : 0 ≤ OrderedDual.ofOrderedDual φ⁻ y ∧ OrderedDual.ofOrderedDual φ⁻ y ≤ ‖f‖ :=
        ⟨hn y hy0, (ofOrderedDual_mono hn hye).trans ((hdual φ⁻ hn).symm ▸ hn_norm)⟩
      have hf_eq : f y = OrderedDual.ofOrderedDual φ⁺ y - OrderedDual.ofOrderedDual φ⁻ y := by
        have hdec : φ = φ⁺ - φ⁻ := (posPart_sub_negPart φ).symm
        calc f y = OrderedDual.ofOrderedDual φ y := rfl
          _ = OrderedDual.ofOrderedDual (φ⁺ - φ⁻) y := by rw [← hdec]
          _ = OrderedDual.ofOrderedDual φ⁺ y - OrderedDual.ofOrderedDual φ⁻ y := rfl
      rw [hf_eq, abs_le]
      constructor <;> linarith
    have h_le_of_mem : ∀ r ∈ {r : ℝ | 0 < r ∧ |x| ≤ r • e}, ‖x‖ ≤ r := fun r ⟨hr0, hrle⟩ ↦ by
      have hsub := h_unit_bound (smul_nonneg (inv_nonneg.mpr hr0.le) (abs_nonneg x)) (by
        have hs := smul_le_smul_of_nonneg_left hrle (inv_nonneg.mpr hr0.le)
        rwa [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul] at hs)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), norm_abs_eq_norm,
        inv_mul_le_iff₀ hr0, mul_one] at hsub
      exact hsub
    have h_mem_of_le : ∀ {r : ℝ}, ‖x‖ ≤ r → |x| ≤ r • e := fun {r} hxr ↦ by
      rw [← sub_nonneg]
      refine nonneg_of_forall_orderedDual_nonneg isClosed_nonneg fun φ hφ ↦ ?_
      rw [map_sub, map_smul, smul_eq_mul, sub_nonneg, hdual φ hφ]
      have h1 : OrderedDual.ofOrderedDual φ |x| ≤ ‖φ‖ * ‖x‖ := by
        rw [← norm_abs_eq_norm x]
        exact (Real.le_norm_self _).trans ((OrderedDual.ofOrderedDual φ).le_opNorm |x|)
      exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hxr (norm_nonneg φ))
    have hS_ne : {r : ℝ | 0 < r ∧ |x| ≤ r • e}.Nonempty :=
      ⟨‖x‖ + 1, by positivity, h_mem_of_le (le_add_of_nonneg_right zero_le_one)⟩
    refine le_antisymm (le_csInf hS_ne h_le_of_mem) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    exact csInf_le (IsAMSpaceWithUnit.unit_gauge_bddBelow e x)
      ⟨lt_add_of_le_of_pos (norm_nonneg x) hε, h_mem_of_le (le_add_of_nonneg_right hε.le)⟩

end AMSpaceWithUnit

/-! ### Bernau–Huijsmans Identity Positivity -/

section BernauHuijsmans

private lemma nsmul_mul_left {A : Type*} [NonUnitalRing A] (n : ℕ) (a b : A) :
    (n • a) * b = n • (a * b) := by
  induction n with | zero => simp | succ n ih => simp [add_nsmul, add_mul, ih]

private lemma mul_nsmul_right {A : Type*} [NonUnitalRing A] (n : ℕ) (a b : A) :
    a * (n • b) = n • (a * b) := by
  induction n with | zero => simp | succ n ih => simp [add_nsmul, mul_add, ih]

/-- **Bernau–Huijsmans (1990)**: in a unital normed real vector lattice algebra `A` with solid
norm, if `‖(1 : A)‖ = 1` then `(0 : A) ≤ 1`. -/
theorem nonneg_one_of_norm_one {A : Type*} [NormedRing A] [NormedSpace ℝ A] [Lattice A]
    [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsVectorLatticeAlgebra A]
    (h1 : ‖(1 : A)‖ = 1) : (0 : A) ≤ 1 := by
  have h_abs_one : |(1 : A)| = 1 + (2 : ℕ) • (1 : A)⁻ := by
    have hsub : (1 : A)⁺ = 1 + (1 : A)⁻ := eq_add_of_sub_eq (posPart_sub_negPart 1)
    rw [← posPart_add_negPart (1 : A), hsub, add_assoc, two_nsmul]
  have h_mul_negPart : (1 : A)⁻ ≤ |(1 : A)| * (1 : A)⁻ := by
    rw [h_abs_one, add_mul, one_mul, nsmul_mul_left]
    exact le_add_of_nonneg_right (nsmul_nonneg
      (mul_nonneg_of_nonneg (negPart_nonneg 1) (negPart_nonneg 1)) 2)
  have h_mul_sq : |(1 : A)| + (2 : ℕ) • (1 : A)⁻ ≤ |(1 : A)| * |(1 : A)| :=
    calc |(1 : A)| + (2 : ℕ) • (1 : A)⁻
        ≤ |(1 : A)| + (2 : ℕ) • (|(1 : A)| * (1 : A)⁻) :=
          add_le_add_right (nsmul_le_nsmul_right h_mul_negPart 2) |(1 : A)|
      _ = |(1 : A)| * (1 + (2 : ℕ) • (1 : A)⁻) := by rw [mul_add, mul_one, mul_nsmul_right]
      _ = |(1 : A)| * |(1 : A)| := by rw [← h_abs_one]
  have hind : ∀ n : ℕ, |(1 : A)| + (2 * n : ℝ) • (1 : A)⁻ ≤ |(1 : A)| ^ (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (2 * (n : ℝ)) • (1 : A)⁻ = (2 * n : ℕ) • (1 : A)⁻ by
        rw [← Nat.cast_smul_eq_nsmul ℝ (2 * n), Nat.cast_mul, Nat.cast_ofNat]] at ih
      have hmul := IsVectorLatticeAlgebra.mul_le_mul_of_nonneg_left ih (abs_nonneg (1 : A))
      rw [mul_add, mul_nsmul_right, ← pow_succ'] at hmul
      have hstep : |(1 : A)| + (2 * ((n + 1 : ℕ) : ℝ)) • (1 : A)⁻ ≤
          |(1 : A)| * |(1 : A)| + (2 * n) • (|(1 : A)| * (1 : A)⁻) := by
        rw [show (2 * ((n + 1 : ℕ) : ℝ)) • (1 : A)⁻ = (2 * (n + 1) : ℕ) • (1 : A)⁻ by
            rw [← Nat.cast_smul_eq_nsmul ℝ (2 * (n + 1)), Nat.cast_mul, Nat.cast_ofNat],
          show 2 * (n + 1) = 2 + 2 * n by ring, add_nsmul, ← add_assoc]
        exact add_le_add h_mul_sq (nsmul_le_nsmul_right h_mul_negPart (2 * n))
      exact hstep.trans hmul
  have h_bound : ∀ n : ℕ, (2 * n : ℝ) * ‖(1 : A)⁻‖ ≤ 1 := fun n ↦ by
    have h0 : 0 ≤ (2 * n : ℝ) • (1 : A)⁻ := smul_nonneg (by positivity) (negPart_nonneg 1)
    have hnorm := (norm_le_norm_of_nonneg_of_le h0
      ((le_add_of_nonneg_left (abs_nonneg (1 : A))).trans (hind n))).trans
      (norm_pow_le' |(1 : A)| (Nat.succ_pos n))
    rw [norm_abs_eq_norm, h1, one_pow, norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm
    exact hnorm
  have hnorm0 : ‖(1 : A)⁻‖ = 0 := by
    by_contra hne
    have h2pos : 0 < 2 * ‖(1 : A)⁻‖ := by positivity [((norm_nonneg _).lt_of_ne' hne)]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * ‖(1 : A)⁻‖))
    rw [div_lt_iff₀ h2pos] at hn; linarith [h_bound n]
  exact negPart_eq_zero.mp (norm_eq_zero.mp hnorm0)

end BernauHuijsmans

end BanachLattice

open BanachLattice
open scoped ContinuousMap

/-! ### Canonical Instances on `C(K, ℝ)`, `C₀(X, ℝ)`, and `MonoidLpOneAlgebra ℝ M` -/

namespace ContinuousMap

section LatticeInstances

/-- Pointwise `PosSMulMono` instance on `C(α, M)` for continuous scalar actions. -/
scoped instance instPosSMulMonoOfContinuousConstSMul {α R M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [PartialOrder M] [SMul R M] [ContinuousConstSMul R M]
    [Zero R] [Preorder R] [PosSMulMono R M] : PosSMulMono R C(α, M) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x := smul_le_smul_of_nonneg_left (hfg x) hc

/-- Pointwise vector lattice algebra instance on `C(X, ℝ)`. -/
instance instIsVectorLatticeAlgebra {X : Type*} [TopologicalSpace X] :
    IsVectorLatticeAlgebra C(X, ℝ) where
  mul_nonneg _ _ hf hg x := mul_nonneg (hf x) (hg x)

/-- Pointwise $f$-algebra instance on `C(X, ℝ)`. -/
instance instIsFAlgebra {X : Type*} [TopologicalSpace X] : VectorLattice.IsFAlgebra C(X, ℝ) where
  mul_nonneg _ _ hf hg x := mul_nonneg (hf x) (hg x)
  mul_left_inf_eq_zero a b c hab hc := by
    ext x
    have hx : min (a x) (b x) = 0 := by simpa using congrArg (fun h : C(X, ℝ) ↦ h x) hab
    rcases min_eq_iff.mp hx with ⟨ha, _⟩ | ⟨hb, _⟩
    · simp [ha, hx ▸ min_le_right (a x) (b x)]
    · rw [inf_apply, mul_apply, zero_apply, hb]
      exact min_eq_right (mul_nonneg (hc x) (hx ▸ min_le_left (a x) (b x)))
  mul_right_inf_eq_zero a b c hab hc := by
    ext x
    have hx : min (a x) (b x) = 0 := by simpa using congrArg (fun h : C(X, ℝ) ↦ h x) hab
    rcases min_eq_iff.mp hx with ⟨ha, _⟩ | ⟨hb, _⟩
    · simp [ha, hx ▸ min_le_right (a x) (b x)]
    · rw [inf_apply, mul_apply, zero_apply, hb]
      exact min_eq_right (mul_nonneg (hx ▸ min_le_left (a x) (b x)) (hc x))

/-- On any compact space `K`, `C(K, ℝ)` is an AM-space with unit `1`. -/
theorem isAMSpaceWithUnit_one {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    IsAMSpaceWithUnit C(K, ℝ) 1 where
  nonneg_unit _ := zero_le_one
  norm_eq_sInf f := by
    have hle : ∀ r ∈ {r : ℝ | 0 < r ∧ |f| ≤ r • (1 : C(K, ℝ))}, ‖f‖ ≤ r := fun r ⟨hr0, hrle⟩ ↦
      (norm_le _ hr0.le).mpr fun x ↦ by simpa [Real.norm_eq_abs] using hrle x
    by_cases hf0 : ‖f‖ = 0
    · have hset : {r : ℝ | 0 < r ∧ |f| ≤ r • (1 : C(K, ℝ))} = Set.Ioi 0 := by
        ext r; refine ⟨fun hr ↦ hr.1, fun hr ↦ ⟨hr, fun x ↦ ?_⟩⟩
        have hfx0 : |f x| ≤ 0 := by simpa [hf0] using f.norm_coe_le_norm x
        simpa using hfx0.trans hr.le
      rw [hf0, hset, csInf_Ioi]
    · have hfpos : 0 < ‖f‖ := (norm_nonneg f).lt_of_ne' hf0
      have hmem : ‖f‖ ∈ {r : ℝ | 0 < r ∧ |f| ≤ r • (1 : C(K, ℝ))} :=
        ⟨hfpos, fun x ↦ by simpa using f.norm_coe_le_norm x⟩
      exact le_antisymm (le_csInf ⟨‖f‖, hmem⟩ hle) (csInf_le ⟨0, fun _ (hr : _ ∧ _) ↦ hr.1.le⟩ hmem)

end LatticeInstances

end ContinuousMap

namespace ZeroAtInftyContinuousMap

section LatticeInstances

variable {X : Type*} [TopologicalSpace X]

/-- Abstract `M`-norm instance on `C₀(X, ℝ)`. -/
instance instHasAMNorm : HasAMNorm C₀(X, ℝ) where
  norm_sup_eq_max {f g} hf hg := by
    refine le_antisymm ?_ (max_le (norm_le_norm_of_nonneg_of_le hf le_sup_left)
      (norm_le_norm_of_nonneg_of_le hg le_sup_right))
    refine (norm_le (le_max_of_le_left (norm_nonneg f))).mpr fun x ↦ ?_
    rw [sup_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (le_def.mp hf x))]
    have hfx : f x ≤ ‖f‖ := by
      simpa [Real.norm_of_nonneg (le_def.mp hf x)] using norm_coe_le_norm f x
    have hgx : g x ≤ ‖g‖ := by
      simpa [Real.norm_of_nonneg (le_def.mp hg x)] using norm_coe_le_norm g x
    exact max_le (hfx.trans (le_max_left _ _)) (hgx.trans (le_max_right _ _))

/-- Pointwise vector lattice algebra instance on `C₀(X, ℝ)`. -/
instance instIsVectorLatticeAlgebra : IsVectorLatticeAlgebra C₀(X, ℝ) where
  mul_nonneg _ _ hf hg x := mul_nonneg (le_def.mp hf x) (le_def.mp hg x)

/-- Pointwise $f$-algebra instance on `C₀(X, ℝ)`. -/
instance instIsFAlgebra : VectorLattice.IsFAlgebra C₀(X, ℝ) where
  mul_nonneg _ _ hf hg x := mul_nonneg (le_def.mp hf x) (le_def.mp hg x)
  mul_left_inf_eq_zero a b c hab hc := by
    ext x
    have hx : min (a x) (b x) = 0 := by simpa using congrArg (fun h : C₀(X, ℝ) ↦ h x) hab
    rcases min_eq_iff.mp hx with ⟨ha, _⟩ | ⟨hb, _⟩
    · simp [ha, hx ▸ min_le_right (a x) (b x)]
    · rw [inf_apply, mul_apply, zero_apply, hb]
      exact min_eq_right (mul_nonneg (le_def.mp hc x) (hx ▸ min_le_left (a x) (b x)))
  mul_right_inf_eq_zero a b c hab hc := by
    ext x
    have hx : min (a x) (b x) = 0 := by simpa using congrArg (fun h : C₀(X, ℝ) ↦ h x) hab
    rcases min_eq_iff.mp hx with ⟨ha, _⟩ | ⟨hb, _⟩
    · simp [ha, hx ▸ min_le_right (a x) (b x)]
    · rw [inf_apply, mul_apply, zero_apply, hb]
      exact min_eq_right (mul_nonneg (hx ▸ min_le_left (a x) (b x)) (le_def.mp hc x))

end LatticeInstances

end ZeroAtInftyContinuousMap

namespace DiscreteConvolution

namespace MonoidLpOneAlgebra

section LatticeInstances

variable {M : Type*}

/-- Coordinatewise partial order on `MonoidLpOneAlgebra ℝ M`. -/
instance instPartialOrder : PartialOrder (MonoidLpOneAlgebra ℝ M) :=
  PartialOrder.lift (fun a : MonoidLpOneAlgebra ℝ M ↦ (a.ofConv : M → ℝ))
    (fun _ _ h ↦ MonoidLpOneAlgebra.ext (Subtype.ext h))

/-- Coordinatewise characterization of `≤` on `MonoidLpOneAlgebra ℝ M`. -/
@[simp, grind =]
theorem le_iff {a b : MonoidLpOneAlgebra ℝ M} : a ≤ b ↔ ∀ m : M, a.ofConv m ≤ b.ofConv m :=
  Iff.rfl

/-- Coordinatewise characterization of `0 ≤ a` on `MonoidLpOneAlgebra ℝ M`. -/
@[grind =]
theorem nonneg_iff {a : MonoidLpOneAlgebra ℝ M} : 0 ≤ a ↔ ∀ m : M, 0 ≤ a.ofConv m :=
  Iff.rfl

/-- Coordinatewise lattice structure on `MonoidLpOneAlgebra ℝ M`. -/
instance instLattice : Lattice (MonoidLpOneAlgebra ℝ M) where
  __ := instPartialOrder
  sup a b := toConv ⟨fun m ↦ a.ofConv m ⊔ b.ofConv m, by
    refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_norm_ofConv a).add (summable_norm_ofConv b))
    simp only [Real.norm_eq_abs]
    have ha : |a.ofConv m| ≤ |a.ofConv m| + |b.ofConv m| := le_add_of_nonneg_right (abs_nonneg _)
    have hb : |b.ofConv m| ≤ |a.ofConv m| + |b.ofConv m| := le_add_of_nonneg_left (abs_nonneg _)
    exact abs_le.mpr ⟨le_sup_of_le_left ((neg_abs_le (a.ofConv m)).trans' (neg_le_neg ha)),
      sup_le ((le_abs_self _).trans ha) ((le_abs_self _).trans hb)⟩⟩
  inf a b := toConv ⟨fun m ↦ a.ofConv m ⊓ b.ofConv m, by
    refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_norm_ofConv a).add (summable_norm_ofConv b))
    simp only [Real.norm_eq_abs]
    have ha : |a.ofConv m| ≤ |a.ofConv m| + |b.ofConv m| := le_add_of_nonneg_right (abs_nonneg _)
    have hb : |b.ofConv m| ≤ |a.ofConv m| + |b.ofConv m| := le_add_of_nonneg_left (abs_nonneg _)
    exact abs_le.mpr ⟨le_inf ((neg_abs_le (a.ofConv m)).trans' (neg_le_neg ha))
      ((neg_abs_le (b.ofConv m)).trans' (neg_le_neg hb)),
      inf_le_of_left_le ((le_abs_self _).trans ha)⟩⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 m := sup_le (h1 m) (h2 m)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 m := le_inf (h1 m) (h2 m)

@[simp, grind =] theorem ofConv_sup_apply (a b : MonoidLpOneAlgebra ℝ M) (m : M) :
    (a ⊔ b).ofConv m = a.ofConv m ⊔ b.ofConv m := rfl
@[simp, grind =] theorem ofConv_inf_apply (a b : MonoidLpOneAlgebra ℝ M) (m : M) :
    (a ⊓ b).ofConv m = a.ofConv m ⊓ b.ofConv m := rfl
@[simp, grind =] theorem ofConv_abs_apply (a : MonoidLpOneAlgebra ℝ M) (m : M) :
    |a|.ofConv m = |a.ofConv m| := rfl
@[simp, grind =] theorem ofConv_posPart_apply (a : MonoidLpOneAlgebra ℝ M) (m : M) :
    a⁺.ofConv m = (a.ofConv m)⁺ := rfl
@[simp, grind =] theorem ofConv_negPart_apply (a : MonoidLpOneAlgebra ℝ M) (m : M) :
    a⁻.ofConv m = (a.ofConv m)⁻ := rfl

/-- Coordinatewise ordered additive monoid structure on `MonoidLpOneAlgebra ℝ M`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (MonoidLpOneAlgebra ℝ M) where
  add_le_add_left _ _ h c m := add_le_add_left (h m) (c.ofConv m)

/-- Coordinatewise scalar monotonicity on `MonoidLpOneAlgebra ℝ M`. -/
instance instPosSMulMono : PosSMulMono ℝ (MonoidLpOneAlgebra ℝ M) where
  smul_le_smul_of_nonneg_left _ hc _ _ h m := mul_le_mul_of_nonneg_left (h m) hc

/-- Solid-norm instance on `MonoidLpOneAlgebra ℝ M`. -/
instance instHasSolidNorm : HasSolidNorm (MonoidLpOneAlgebra ℝ M) where
  solid {a b} hab := by
    rw [← tsum_norm_ofConv a, ← tsum_norm_ofConv b]
    refine (summable_norm_ofConv a).tsum_le_tsum (fun m ↦ ?_) (summable_norm_ofConv b)
    simpa only [Real.norm_eq_abs, ofConv_abs_apply] using hab m

/-- Abstract `L`-norm instance on `MonoidLpOneAlgebra ℝ M`. -/
instance instHasALNorm : HasALNorm (MonoidLpOneAlgebra ℝ M) where
  norm_add_eq_add {a b} ha hb := by
    rw [← tsum_norm_ofConv (a + b), ← tsum_norm_ofConv a, ← tsum_norm_ofConv b,
      ← (summable_norm_ofConv a).tsum_add (summable_norm_ofConv b)]
    refine tsum_congr fun m ↦ ?_
    rw [ofConv_add_apply, Real.norm_of_nonneg (add_nonneg (ha m) (hb m)),
      Real.norm_of_nonneg (ha m), Real.norm_of_nonneg (hb m)]

/-- Vector lattice algebra instance on `MonoidLpOneAlgebra ℝ M`. -/
instance instIsVectorLatticeAlgebra [Monoid M] :
    IsVectorLatticeAlgebra (MonoidLpOneAlgebra ℝ M) where
  mul_nonneg a b ha hb := nonneg_iff.mpr fun m ↦ by
    rw [ofConv_mul_apply]
    exact tsum_nonneg fun p ↦ mul_nonneg (ha p.1.1) (hb p.1.2)

/-- `MonoidLpOneAlgebra ℝ (Multiplicative ℕ)` is a Banach lattice algebra that fails
`IsAlmostFAlgebra` (disjoint elements `1` and `δ₁` multiply to `δ₁ ≠ 0`). -/
theorem not_isAlmostFAlgebra_multiplicative_nat :
    ¬ IsAlmostFAlgebra (MonoidLpOneAlgebra ℝ (Multiplicative ℕ)) := fun h ↦ by
  let a : MonoidLpOneAlgebra ℝ (Multiplicative ℕ) := single (1 : Multiplicative ℕ) 1
  let b : MonoidLpOneAlgebra ℝ (Multiplicative ℕ) := single (Multiplicative.ofAdd (1 : ℕ)) 1
  have hne : (1 : Multiplicative ℕ) ≠ Multiplicative.ofAdd (1 : ℕ) := fun h1 ↦
    absurd (congrArg Multiplicative.toAdd h1) (by decide)
  have hdisj : a ⊓ b = 0 := by
    ext m
    rw [ofConv_inf_apply, ofConv_zero_apply]
    by_cases hm1 : m = (1 : Multiplicative ℕ)
    · subst hm1
      rw [ofConv_single_self, ofConv_single_of_ne 1 hne, inf_comm, min_eq_left zero_le_one]
    · rw [ofConv_single_of_ne 1 hm1]
      by_cases hm2 : m = Multiplicative.ofAdd (1 : ℕ)
      · subst hm2; rw [ofConv_single_self, min_eq_left zero_le_one]
      · rw [ofConv_single_of_ne 1 hm2, min_self]
  have hmul0 : a * b = 0 := @IsAlmostFAlgebra.mul_eq_zero_of_inf_eq_zero _ _ _ h a b hdisj
  have hcoord := congrArg (fun x : MonoidLpOneAlgebra ℝ (Multiplicative ℕ) ↦
    x.ofConv (Multiplicative.ofAdd (1 : ℕ))) hmul0
  have hmul_eq : a * b = b := (single_mul_single (1 : Multiplicative ℕ)
    (Multiplicative.ofAdd (1 : ℕ)) (1 : ℝ) (1 : ℝ)).trans (by simp [b])
  rw [hmul_eq, ofConv_single_self, ofConv_zero_apply] at hcoord
  exact one_ne_zero hcoord

end LatticeInstances

end MonoidLpOneAlgebra

end DiscreteConvolution

/-! ### Strictness Witnesses: Almost-$f$-Algebra vs $f$-Algebra and `IsAMSpaceWithUnit` -/

namespace BanachLattice

section Witnesses

/-- Coordinatewise ordered `ℝ × ℝ` with multiplication `(x₁, y₁) * (x₂, y₂) = (0, x₁ * x₂)`,
witnessing a commutative Banach lattice AM-space almost $f$-algebra that is not an $f$-algebra. -/
@[ext]
structure AlmostFAlgebraProd where
  /-- Convert a pair in `ℝ × ℝ` to `AlmostFAlgebraProd`. -/
  ofProd ::
  /-- Underlying pair in `ℝ × ℝ`. -/
  toProd : ℝ × ℝ

namespace AlmostFAlgebraProd

/-- Equivalence `AlmostFAlgebraProd ≃ ℝ × ℝ`. -/
def equivProd : AlmostFAlgebraProd ≃ ℝ × ℝ :=
  ⟨toProd, ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `AlmostFAlgebraProd`. -/
instance instAddCommGroup : AddCommGroup AlmostFAlgebraProd := equivProd.addCommGroup

/-- Additive equivalence `AlmostFAlgebraProd ≃+ ℝ × ℝ`. -/
def addEquivProd : AlmostFAlgebraProd ≃+ ℝ × ℝ :=
  { equivProd with map_add' _ _ := rfl }

/-- Real module structure on `AlmostFAlgebraProd`. -/
instance instModule : Module ℝ AlmostFAlgebraProd := addEquivProd.module ℝ

/-- Linear equivalence `AlmostFAlgebraProd ≃ₗ[ℝ] ℝ × ℝ`. -/
def toProdLinearEquiv : AlmostFAlgebraProd ≃ₗ[ℝ] ℝ × ℝ :=
  { addEquivProd with map_smul' _ _ := rfl }

/-- `ℓ^∞` normed additive commutative group structure on `AlmostFAlgebraProd`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup AlmostFAlgebraProd :=
  NormedAddCommGroup.induced _ _ toProdLinearEquiv toProdLinearEquiv.injective

/-- Real normed space structure on `AlmostFAlgebraProd`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ AlmostFAlgebraProd :=
  NormedSpace.induced ℝ _ _ toProdLinearEquiv

/-- Coordinatewise lattice structure on `AlmostFAlgebraProd`. -/
instance instLattice : Lattice AlmostFAlgebraProd where
  le a b := a.toProd ≤ b.toProd
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := AlmostFAlgebraProd.ext (le_antisymm h1 h2)
  sup a b := ofProd (a.toProd ⊔ b.toProd)
  inf a b := ofProd (a.toProd ⊓ b.toProd)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2

@[simp, grind =] theorem toProd_zero : (0 : AlmostFAlgebraProd).toProd = 0 := rfl
@[simp, grind =] theorem toProd_add (a b : AlmostFAlgebraProd) :
    (a + b).toProd = a.toProd + b.toProd := rfl
@[simp, grind =] theorem toProd_neg (a : AlmostFAlgebraProd) : (-a).toProd = -a.toProd := rfl
@[simp, grind =] theorem toProd_sup (a b : AlmostFAlgebraProd) :
    (a ⊔ b).toProd = a.toProd ⊔ b.toProd := rfl
@[simp, grind =] theorem toProd_inf (a b : AlmostFAlgebraProd) :
    (a ⊓ b).toProd = a.toProd ⊓ b.toProd := rfl
@[simp, grind =] theorem toProd_abs (a : AlmostFAlgebraProd) : |a|.toProd = |a.toProd| := by
  change (a ⊔ -a).toProd = a.toProd ⊔ (-a.toProd); rfl
@[simp, grind =] theorem le_iff {a b : AlmostFAlgebraProd} :
    a ≤ b ↔ a.toProd.1 ≤ b.toProd.1 ∧ a.toProd.2 ≤ b.toProd.2 := Iff.rfl

/-- Translation-invariant order on `AlmostFAlgebraProd`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid AlmostFAlgebraProd where
  add_le_add_left _ _ h c := le_iff.mpr
    ⟨add_le_add_left (le_iff.mp h).1 c.toProd.1, add_le_add_left (le_iff.mp h).2 c.toProd.2⟩

/-- Norm equality `‖a‖ = max |a.toProd.1| |a.toProd.2|` on `AlmostFAlgebraProd`. -/
@[simp, grind =]
theorem norm_eq (a : AlmostFAlgebraProd) : ‖a‖ = max |a.toProd.1| |a.toProd.2| := by
  change ‖toProdLinearEquiv a‖ = max |a.toProd.1| |a.toProd.2|
  simp [toProdLinearEquiv, addEquivProd, equivProd, Prod.norm_def, Real.norm_eq_abs]

/-- Solid-norm instance on `AlmostFAlgebraProd`. -/
instance instHasSolidNorm : HasSolidNorm AlmostFAlgebraProd where
  solid {a b} h := by
    rw [norm_eq, norm_eq]; have h' := le_iff.mp h; exact max_le_max h'.1 h'.2

/-- Abstract `M`-norm instance on `AlmostFAlgebraProd`. -/
instance instHasAMNorm : HasAMNorm AlmostFAlgebraProd where
  norm_sup_eq_max {a b} ha hb := by
    have ha' := le_iff.mp ha
    have hb' := le_iff.mp hb
    rw [norm_eq, norm_eq, norm_eq, toProd_sup, Prod.fst_sup, Prod.snd_sup,
      abs_of_nonneg (le_max_of_le_left ha'.1), abs_of_nonneg (le_max_of_le_left ha'.2),
      abs_of_nonneg ha'.1, abs_of_nonneg ha'.2, abs_of_nonneg hb'.1, abs_of_nonneg hb'.2]
    exact max_max_max_comm _ _ _ _

/-- Commutative non-unital normed ring structure on `AlmostFAlgebraProd` via
`(x₁, y₁) * (x₂, y₂) = (0, x₁ * x₂)`. -/
noncomputable instance instNonUnitalNormedCommRing :
    NonUnitalNormedCommRing AlmostFAlgebraProd where
  __ := instNormedAddCommGroup
  mul a b := ofProd (0, a.toProd.1 * b.toProd.1)
  mul_assoc a b c := AlmostFAlgebraProd.ext (Prod.ext rfl (by
    change (0 : ℝ) * c.toProd.1 = a.toProd.1 * 0; ring))
  left_distrib a b c := AlmostFAlgebraProd.ext (Prod.ext (add_zero (0 : ℝ)).symm (by
    change a.toProd.1 * (b.toProd.1 + c.toProd.1) =
      a.toProd.1 * b.toProd.1 + a.toProd.1 * c.toProd.1; ring))
  right_distrib a b c := AlmostFAlgebraProd.ext (Prod.ext (add_zero (0 : ℝ)).symm (by
    change (a.toProd.1 + b.toProd.1) * c.toProd.1 =
      a.toProd.1 * c.toProd.1 + b.toProd.1 * c.toProd.1; ring))
  zero_mul a := AlmostFAlgebraProd.ext (Prod.ext rfl (by
    change (0 : ℝ) * a.toProd.1 = 0; ring))
  mul_zero a := AlmostFAlgebraProd.ext (Prod.ext rfl (by
    change a.toProd.1 * (0 : ℝ) = 0; ring))
  mul_comm a b := AlmostFAlgebraProd.ext (Prod.ext rfl (by
    change a.toProd.1 * b.toProd.1 = b.toProd.1 * a.toProd.1; ring))
  norm_mul_le a b := by
    rw [norm_eq, norm_eq, norm_eq]
    change max |0| |a.toProd.1 * b.toProd.1| ≤
      max |a.toProd.1| |a.toProd.2| * max |b.toProd.1| |b.toProd.2|
    rw [abs_zero, max_eq_right (abs_nonneg _), abs_mul]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _)
      (le_max_of_le_left (abs_nonneg _))

@[simp, grind =] theorem toProd_mul (a b : AlmostFAlgebraProd) :
    (a * b).toProd = (0, a.toProd.1 * b.toProd.1) := rfl

/-- `AlmostFAlgebraProd` is an almost $f$-algebra. -/
instance instIsAlmostFAlgebra : IsAlmostFAlgebra AlmostFAlgebraProd where
  mul_nonneg _ _ ha hb := le_iff.mpr ⟨le_rfl, mul_nonneg (le_iff.mp ha).1 (le_iff.mp hb).1⟩
  mul_eq_zero_of_inf_eq_zero a b hab := by
    have h1 : min a.toProd.1 b.toProd.1 = 0 := by
      have := congrArg (fun u : AlmostFAlgebraProd ↦ u.toProd.1) hab
      simpa using this
    rcases min_eq_iff.mp h1 with ⟨ha, _⟩ | ⟨hb, _⟩
    · ext <;> simp [ha]
    · ext <;> simp [hb]

/-- `AlmostFAlgebraProd` is not an $f$-algebra, separating `BanachLattice.IsAlmostFAlgebra`
from `VectorLattice.IsFAlgebra`. -/
theorem not_isFAlgebra : ¬ VectorLattice.IsFAlgebra AlmostFAlgebraProd := fun h ↦ by
  let a : AlmostFAlgebraProd := ofProd (1, 0)
  let b : AlmostFAlgebraProd := ofProd (0, 1)
  have hdisj : a ⊓ b = 0 := AlmostFAlgebraProd.ext (Prod.ext (by simp [a, b]) (by simp [a, b]))
  have hc : 0 ≤ a := le_iff.mpr ⟨zero_le_one, le_rfl⟩
  have h0 := @VectorLattice.IsFAlgebra.mul_left_inf_eq_zero _ _ _ h a b a hdisj hc
  have hbad : min (1 * 1 : ℝ) 1 = 0 := by
    simpa [a, b] using congrArg (fun u : AlmostFAlgebraProd ↦ u.toProd.2) h0
  norm_num at hbad

end AlmostFAlgebraProd

/-- `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` cannot be an AM-space with any unit `e`, since it lacks
`HasAMNorm`. -/
theorem not_isAMSpaceWithUnit_piLp_one_fin_two (e : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    ¬ IsAMSpaceWithUnit (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) e := fun h ↦
  not_hasAMNorm_piLp_one_fin_two (hasAMNorm_of_isAMSpaceWithUnit h)

end Witnesses

end BanachLattice

/-! ### Bidual `OrderedDual`, Arens Positivity, and Palmer's Proposition 5.1.9 -/

namespace OrderedDual

section BidualEquiv

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Canonical linear isometric equivalence identifying `OrderedDual (OrderedDual X)` with
`StrongDual ℝ (StrongDual ℝ X)` via `ofOrderedDual` and `toOrderedDual`. -/
noncomputable def toDoubleDual :
    OrderedDual (OrderedDual X) ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) where
  toFun Φ := (ofOrderedDual Φ).comp (toOrderedDual (X := X) : StrongDual ℝ X →L[ℝ] OrderedDual X)
  invFun Ψ := toOrderedDual (Ψ.comp (ofOrderedDual (X := X) : OrderedDual X →L[ℝ] StrongDual ℝ X))
  left_inv Φ := by ext φ; simp
  right_inv Ψ := by ext f; simp
  map_add' _ _ := by ext f; simp
  map_smul' _ _ := by ext f; simp
  norm_map' Φ := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun f ↦ by
      simpa using (ofOrderedDual Φ).le_opNorm (toOrderedDual f))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ by
      change ‖((ofOrderedDual Φ).comp (toOrderedDual (X := X) :
        StrongDual ℝ X →L[ℝ] OrderedDual X)) (ofOrderedDual φ)‖ ≤ _
      exact ((ofOrderedDual Φ).comp (toOrderedDual (X := X) :
        StrongDual ℝ X →L[ℝ] OrderedDual X)).le_opNorm (ofOrderedDual φ))

/-- Evaluation formula for `OrderedDual.toDoubleDual`. -/
@[simp, grind =]
theorem toDoubleDual_apply (Φ : OrderedDual (OrderedDual X)) (f : StrongDual ℝ X) :
    toDoubleDual Φ f = ofOrderedDual Φ (toOrderedDual f) := by
  simp [toDoubleDual]

/-- Inverse evaluation formula for `OrderedDual.toDoubleDual`. -/
@[simp, grind =]
theorem toDoubleDual_symm_apply (Ψ : StrongDual ℝ (StrongDual ℝ X)) (φ : OrderedDual X) :
    ofOrderedDual ((toDoubleDual (X := X)).symm Ψ) φ = Ψ (ofOrderedDual φ) :=
  rfl

/-- Positivity on `OrderedDual (OrderedDual X)` corresponds under `toDoubleDual` to positivity
on the cone of positive strong dual functionals. -/
theorem toDoubleDual_nonneg_iff [Preorder X] {Φ : OrderedDual (OrderedDual X)} :
    0 ≤ Φ ↔ ∀ f : StrongDual ℝ X, (∀ x : X, 0 ≤ x → 0 ≤ f x) → 0 ≤ toDoubleDual Φ f := by
  refine ⟨fun hΦ f hf ↦ ?_, fun h φ hφ ↦ ?_⟩
  · rw [toDoubleDual_apply]
    exact hΦ (toOrderedDual f) (nonneg_iff.mpr hf)
  · have hpos := h (ofOrderedDual φ) (fun x hx ↦ nonneg_iff.mp hφ x hx)
    rw [toDoubleDual_apply, toOrderedDual_ofOrderedDual] at hpos
    exact hpos

/-- Canonical continuous linear embedding `X →L[ℝ] OrderedDual (OrderedDual X)` extending
`NormedSpace.inclusionInDoubleDual ℝ X`. -/
noncomputable def inclusionCLM : X →L[ℝ] OrderedDual (OrderedDual X) :=
  ((toDoubleDual (X := X)).symm :
    StrongDual ℝ (StrongDual ℝ X) →L[ℝ] OrderedDual (OrderedDual X)).comp
      (NormedSpace.inclusionInDoubleDual ℝ X)

@[simp, grind =] theorem inclusionCLM_apply (x : X) (φ : OrderedDual X) :
    ofOrderedDual (inclusionCLM x) φ = ofOrderedDual φ x := by simp [inclusionCLM]
@[simp, grind =] theorem toDoubleDual_inclusionCLM (x : X) :
    toDoubleDual (inclusionCLM x) = NormedSpace.inclusionInDoubleDual ℝ X x := by
  simp [inclusionCLM]
@[simp, grind =] theorem norm_inclusionCLM_apply (x : X) : ‖inclusionCLM x‖ = ‖x‖ := by
  rw [← toDoubleDual.norm_map, toDoubleDual_inclusionCLM]
  exact (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map x

/-- When `X` has a closed convex positive cone, `inclusionCLM` is an order embedding:
`0 ≤ inclusionCLM x ↔ 0 ≤ x`. -/
theorem inclusion_nonneg_iff_of_isClosed [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {z : X | 0 ≤ z}) {x : X} :
    0 ≤ inclusionCLM x ↔ 0 ≤ x :=
  ⟨fun hinc ↦ nonneg_of_forall_orderedDual_nonneg hclosed fun φ hφ ↦ by
    simpa [inclusionCLM_apply] using hinc φ hφ,
   fun hx φ hφ ↦ by simpa [inclusionCLM_apply] using nonneg_iff.mp hφ x hx⟩

end BidualEquiv

section NormedRieszBidual

/-- In any normed Riesz space `Z`, `0 ≤ OrderedDual.inclusionCLM x ↔ 0 ≤ x`. -/
theorem inclusion_nonneg_iff {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z] {x : Z} :
    0 ≤ inclusionCLM x ↔ 0 ≤ x :=
  ⟨fun hinc ↦ nonneg_of_forall_orderedDual_nonneg
      (_root_.isClosed_nonneg : IsClosed {z : Z | 0 ≤ z}) fun φ hφ ↦ by
        simpa [inclusionCLM_apply] using hinc φ hφ,
   fun hx φ hφ ↦ by simpa [inclusionCLM_apply] using nonneg_iff.mp hφ x hx⟩

/-- In any normed Riesz space `Z`, `OrderedDual.inclusionCLM x ≤ OrderedDual.inclusionCLM y ↔
x ≤ y`. -/
theorem inclusion_le_iff {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z] {x y : Z} :
    inclusionCLM x ≤ inclusionCLM y ↔ x ≤ y := by
  rw [← sub_nonneg, ← map_sub, inclusion_nonneg_iff, sub_nonneg]

end NormedRieszBidual

end OrderedDual

namespace TauCeti

section ArensPositivity

variable {A : Type*} [NonUnitalSeminormedRing A] [NormedSpace ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [Lattice A] [IsVectorLatticeAlgebra A]

/-- The first Arens product `TauCeti.arensMul` preserves the bidual positive cone of any normed
vector lattice algebra. -/
theorem arensMul_nonneg {F G : StrongDual ℝ (StrongDual ℝ A)}
    (hF : ∀ f : StrongDual ℝ A, (∀ a : A, 0 ≤ a → 0 ≤ f a) → 0 ≤ F f)
    (hG : ∀ f : StrongDual ℝ A, (∀ a : A, 0 ≤ a → 0 ≤ f a) → 0 ≤ G f) :
    ∀ f : StrongDual ℝ A, (∀ a : A, 0 ≤ a → 0 ≤ f a) → 0 ≤ arensMul ℝ A F G f := by
  intro f hf
  rw [arensMul_apply]
  refine hF _ fun a ha ↦ ?_
  rw [ContinuousLinearMap.bilinearTranspose_apply]
  exact hG _ fun b hb ↦ by
    rw [ContinuousLinearMap.bilinearTranspose_apply]
    exact hf (a * b) (mul_nonneg_of_nonneg ha hb)

/-- The second Arens product `TauCeti.arensMulRev` preserves the bidual positive cone of any normed
vector lattice algebra. -/
theorem arensMulRev_nonneg {F G : StrongDual ℝ (StrongDual ℝ A)}
    (hF : ∀ f : StrongDual ℝ A, (∀ a : A, 0 ≤ a → 0 ≤ f a) → 0 ≤ F f)
    (hG : ∀ f : StrongDual ℝ A, (∀ a : A, 0 ≤ a → 0 ≤ f a) → 0 ≤ G f) :
    ∀ f : StrongDual ℝ A, (∀ a : A, 0 ≤ a → 0 ≤ f a) → 0 ≤ arensMulRev ℝ A F G f := by
  intro f hf
  rw [arensMulRev_apply]
  refine hG _ fun b hb ↦ ?_
  rw [ContinuousLinearMap.bilinearTranspose_apply]
  exact hF _ fun a ha ↦ by
    rw [ContinuousLinearMap.bilinearTranspose_apply]
    exact hf (a * b) (mul_nonneg_of_nonneg ha hb)

end ArensPositivity

section PalmerProp519

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- **Palmer (1994), Proposition 5.1.9 (right approximate identity)**: if `(e i)` is a right
approximate identity along a nontrivial filter `l` whose canonical bidual image weak*-converges to
`E`, then `E` is a right identity for the first Arens product `TauCeti.arensMul`. -/
theorem arensMul_eq_self_right_of_tendsto_weakDual {ι : Type*} {l : Filter ι} [l.NeBot]
    {e : ι → A} {E : StrongDual 𝕜 (StrongDual 𝕜 A)}
    (hright : ∀ a : A, Tendsto (fun i ↦ a * e i) l (𝓝 a))
    (hE : Tendsto (fun i ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A (e i)))
      l (𝓝 (StrongDual.toWeakDual E)))
    (F : StrongDual 𝕜 (StrongDual 𝕜 A)) : arensMul 𝕜 A F E = F := by
  ext f
  rw [arensMul_apply]
  congr 1
  ext a
  rw [ContinuousLinearMap.bilinearTranspose_apply]
  let g : StrongDual 𝕜 A := (ContinuousLinearMap.mul 𝕜 A).bilinearTranspose f a
  have h1 : Tendsto (fun i ↦ f (a * e i)) l (𝓝 (E g)) := by
    simpa [Function.comp_def, g, ContinuousLinearMap.bilinearTranspose_apply] using
      ((WeakDual.eval_continuous g).tendsto (StrongDual.toWeakDual E)).comp hE
  have h2 : Tendsto (fun i ↦ f (a * e i)) l (𝓝 (f a)) :=
    (f.continuous.tendsto a).comp (hright a)
  exact tendsto_nhds_unique h1 h2

/-- **Palmer (1994), Proposition 5.1.9 (left approximate identity)**: if `(e i)` is a left
approximate identity along a nontrivial filter `l` whose canonical bidual image weak*-converges to
`E`, then `E` is a left identity for the second Arens product `TauCeti.arensMulRev`. -/
theorem arensMulRev_eq_self_left_of_tendsto_weakDual {ι : Type*} {l : Filter ι} [l.NeBot]
    {e : ι → A} {E : StrongDual 𝕜 (StrongDual 𝕜 A)}
    (hleft : ∀ a : A, Tendsto (fun i ↦ e i * a) l (𝓝 a))
    (hE : Tendsto (fun i ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A (e i)))
      l (𝓝 (StrongDual.toWeakDual E)))
    (F : StrongDual 𝕜 (StrongDual 𝕜 A)) : arensMulRev 𝕜 A E F = F := by
  ext f
  rw [arensMulRev_apply]
  congr 1
  ext b
  rw [ContinuousLinearMap.bilinearTranspose_apply]
  let g : StrongDual 𝕜 A := (ContinuousLinearMap.mul 𝕜 A).flip.bilinearTranspose f b
  have h1 : Tendsto (fun i ↦ f (e i * b)) l (𝓝 (E g)) := by
    simpa [Function.comp_def, g, ContinuousLinearMap.bilinearTranspose_apply] using
      ((WeakDual.eval_continuous g).tendsto (StrongDual.toWeakDual E)).comp hE
  have h2 : Tendsto (fun i ↦ f (e i * b)) l (𝓝 (f b)) :=
    (f.continuous.tendsto b).comp (hleft b)
  exact tendsto_nhds_unique h1 h2

end PalmerProp519

end TauCeti

/-! ### Martignon (1980) Proposition 1.4 and Davidson (1996) Theorem I.4.8 -/

namespace ContinuousMap

section Martignon

private lemma starMul_smul_one_left_of_nonneg {K : Type*} [TopologicalSpace K]
    (starMul : C(K, ℝ) → C(K, ℝ) → C(K, ℝ))
    (hadd : ∀ f₁ f₂ g : C(K, ℝ), starMul (f₁ + f₂) g = starMul f₁ g + starMul f₂ g)
    (hnonneg : ∀ ⦃f g : C(K, ℝ)⦄, 0 ≤ f → 0 ≤ g → 0 ≤ starMul f g)
    (hone : ∀ f : C(K, ℝ), starMul 1 f = f)
    (r : ℝ) {h : C(K, ℝ)} (hh : 0 ≤ h) : starMul (r • (1 : C(K, ℝ))) h = r • h := by
  have hzero : starMul 0 h = 0 := by
    have h0 := hadd 0 0 h; rw [zero_add] at h0
    exact add_left_cancel (a := starMul 0 h) (by rw [← h0, add_zero])
  have hneg : ∀ a : C(K, ℝ), starMul (-a) h = -starMul a h := fun a ↦
    eq_neg_of_add_eq_zero_left (by rw [← hadd, neg_add_cancel, hzero])
  have hsub : ∀ a b : C(K, ℝ), starMul (a - b) h = starMul a h - starMul b h := fun a b ↦ by
    rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]
  have hnsmul : ∀ (n : ℕ) (a : C(K, ℝ)), starMul (n • a) h = n • starMul a h := fun n a ↦ by
    induction n with
    | zero => simp [hzero]
    | succ n ih => rw [add_nsmul, one_nsmul, hadd, ih, add_nsmul, one_nsmul]
  have hnat : ∀ n : ℕ, starMul ((n : ℝ) • (1 : C(K, ℝ))) h = (n : ℝ) • h := fun n ↦ by
    rw [Nat.cast_smul_eq_nsmul ℝ, hnsmul, hone, Nat.cast_smul_eq_nsmul ℝ]
  have hrat : ∀ q : ℚ, starMul ((q : ℝ) • (1 : C(K, ℝ))) h = (q : ℝ) • h := fun q ↦ by
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hq_mul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def, mul_div_cancel₀ _ hden]
    have hmul : (q.den : ℕ) • starMul ((q : ℝ) • (1 : C(K, ℝ))) h =
        (q.den : ℕ) • ((q : ℝ) • h) := by
      rw [← hnsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hq_mul,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hq_mul]
      rcases Int.eq_nat_or_neg q.num with ⟨m, hm | hm⟩
      · rw [hm, Int.cast_natCast, hnat]
      · rw [hm, Int.cast_neg, Int.cast_natCast, neg_smul, neg_smul, hneg, hnat]
    ext x
    have hpt := congrArg (fun u : C(K, ℝ) ↦ u x) hmul
    simp only [nsmul_eq_mul] at hpt; exact mul_left_cancel₀ hden hpt
  ext x
  have hden_pos : 0 < h x + 1 := add_pos_of_nonneg_of_pos (hh x) zero_lt_one
  refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  · obtain ⟨q, hrq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right r (div_pos hε hden_pos))
    have hq0 : (0 : C(K, ℝ)) ≤ (q : ℝ) • 1 - r • 1 := fun y ↦ by
      change 0 ≤ (q : ℝ) * 1 - r * 1; linarith
    have hle := hnonneg hq0 hh
    rw [hsub, hrat] at hle
    have h1 : ((q : ℝ) - r) * h x ≤ ε := by
      have h1' : (q : ℝ) - r < ε / (h x + 1) := by linarith
      calc ((q : ℝ) - r) * h x ≤ (ε / (h x + 1)) * h x :=
            mul_le_mul_of_nonneg_right h1'.le (hh x)
        _ ≤ (ε / (h x + 1)) * (h x + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hε hden_pos).le
        _ = ε := div_mul_cancel₀ ε hden_pos.ne'
    have hsmul : (r • h) x = r * h x := rfl
    have hle_x : (starMul (r • 1) h) x ≤ (q : ℝ) * h x := by simpa using hle x
    linarith
  · obtain ⟨q, hqr, hrq⟩ := exists_rat_btwn (sub_lt_self r (div_pos hε hden_pos))
    have hq0 : (0 : C(K, ℝ)) ≤ r • 1 - (q : ℝ) • 1 := fun y ↦ by
      change 0 ≤ r * 1 - (q : ℝ) * 1; linarith
    have hle := hnonneg hq0 hh
    rw [hsub, hrat] at hle
    have h1 : (r - (q : ℝ)) * h x ≤ ε := by
      have h1' : r - (q : ℝ) < ε / (h x + 1) := by linarith
      calc (r - (q : ℝ)) * h x ≤ (ε / (h x + 1)) * h x :=
            mul_le_mul_of_nonneg_right h1'.le (hh x)
        _ ≤ (ε / (h x + 1)) * (h x + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hε hden_pos).le
        _ = ε := div_mul_cancel₀ ε hden_pos.ne'
    have hsmul : (r • h) x = r * h x := rfl
    have hle_x : (q : ℝ) * h x ≤ (starMul (r • 1) h) x := by simpa using hle x
    linarith

/-- **Martignon (1980), Proposition 1.4**: on a compact space `K`, pointwise multiplication is the
unique additive, positive-cone-preserving product on `C(K, ℝ)` having `1` as two-sided identity.
-/
theorem eq_of_isVectorLatticeAlgebra_one {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (starMul : C(K, ℝ) → C(K, ℝ) → C(K, ℝ))
    (hadd_left : ∀ f₁ f₂ g : C(K, ℝ), starMul (f₁ + f₂) g = starMul f₁ g + starMul f₂ g)
    (hadd_right : ∀ f g₁ g₂ : C(K, ℝ), starMul f (g₁ + g₂) = starMul f g₁ + starMul f g₂)
    (hnonneg : ∀ ⦃f g : C(K, ℝ)⦄, 0 ≤ f → 0 ≤ g → 0 ≤ starMul f g)
    (hone_left : ∀ f : C(K, ℝ), starMul 1 f = f)
    (hone_right : ∀ f : C(K, ℝ), starMul f 1 = f) (f g : C(K, ℝ)) :
    starMul f g = f * g := by
  have hsub_left : ∀ a b h : C(K, ℝ), starMul (a - b) h = starMul a h - starMul b h :=
    fun a b h ↦ by
      have h0' := hadd_left 0 0 h; rw [zero_add] at h0'
      have h0 : starMul 0 h = 0 := add_left_cancel (a := starMul 0 h) (by rw [← h0', add_zero])
      have hn : starMul (-b) h = -starMul b h :=
        eq_neg_of_add_eq_zero_left (by rw [← hadd_left, neg_add_cancel, h0])
      rw [sub_eq_add_neg, hadd_left, hn, ← sub_eq_add_neg]
  have hsub_right : ∀ a b c : C(K, ℝ), starMul a (b - c) = starMul a b - starMul a c :=
    fun a b c ↦ by
      have h0' := hadd_right a 0 0; rw [zero_add] at h0'
      have h0 : starMul a 0 = 0 := add_left_cancel (a := starMul a 0) (by rw [← h0', add_zero])
      have hn : starMul a (-c) = -starMul a c :=
        eq_neg_of_add_eq_zero_left (by rw [← hadd_right, neg_add_cancel, h0])
      rw [sub_eq_add_neg, hadd_right, hn, ← sub_eq_add_neg]
  have hreal_left : ∀ (r : ℝ) {h : C(K, ℝ)}, 0 ≤ h → starMul (r • (1 : C(K, ℝ))) h = r • h :=
    fun r h hh ↦ starMul_smul_one_left_of_nonneg starMul hadd_left hnonneg hone_left r hh
  have hreal_right : ∀ (r : ℝ) (a : C(K, ℝ)), starMul a (r • (1 : C(K, ℝ))) = r • a := fun r a ↦ by
    have hr := fun {u : C(K, ℝ)} (hu : 0 ≤ u) ↦
      starMul_smul_one_left_of_nonneg (fun x y ↦ starMul y x)
        (fun x y z ↦ hadd_right z x y) (fun _ _ hx hy ↦ hnonneg hy hx) hone_right r hu
    rw [← posPart_sub_negPart a, hsub_left, hr (posPart_nonneg a), hr (negPart_nonneg a),
      ← smul_sub]
  have hzero_at : ∀ {a b : C(K, ℝ)} {x : K}, 0 ≤ a → 0 ≤ b → b x = 0 →
      starMul a b x = 0 := fun {a b x} ha hb hbx ↦ by
    have ha_le : (0 : C(K, ℝ)) ≤ ‖a‖ • 1 - a := fun y ↦
      sub_nonneg.mpr (by simpa using a.apply_le_norm y)
    have h1 := hnonneg ha_le hb
    rw [hsub_left, hreal_left ‖a‖ hb, sub_nonneg] at h1
    exact le_antisymm (by simpa [hbx] using h1 x) (hnonneg ha hb x)
  ext x
  let h : C(K, ℝ) := g - (g x) • (1 : C(K, ℝ))
  have hhx : h x = 0 := by simp [h]
  have hg_eq : g = (g x) • (1 : C(K, ℝ)) + (h⁺ - h⁻) := by rw [posPart_sub_negPart h]; simp [h]
  have hzero_gen : ∀ u : C(K, ℝ), 0 ≤ u → u x = 0 → starMul f u x = 0 := fun u hu hux ↦ by
    rw [← posPart_sub_negPart f, hsub_left, sub_apply,
      hzero_at (posPart_nonneg f) hu hux, hzero_at (negPart_nonneg f) hu hux, sub_zero]
  conv_lhs =>
    rw [hg_eq, hadd_right, hsub_right, hreal_right (g x) f, add_apply, sub_apply, smul_apply,
      smul_eq_mul, hzero_gen h⁺ (posPart_nonneg h) (by simp [posPart_def, hhx]),
      hzero_gen h⁻ (negPart_nonneg h) (by simp [negPart_def, hhx]), sub_zero, add_zero]
  rw [mul_apply, mul_comm]

end Martignon

section DavidsonApproxUnit

private lemma pow_succ_mem_nonUnitalSubalgebra {K : Type*} [TopologicalSpace K]
    (A : NonUnitalSubalgebra ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : f ∈ A) (n : ℕ) : f ^ (n + 1) ∈ A := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [pow_succ]; exact A.mul_mem ih hf

/-- If `A` is a closed non-unital `ℝ`-subalgebra of `C(K, ℝ)` on a compact space `K` and `f ∈ A`,
then `x ↦ φ (f x)` belongs to `A` for any `φ : ℝ → ℝ` continuous on `[-‖f‖, ‖f‖]` with `φ 0 = 0`.
-/
theorem comp_mem_of_isClosed_nonUnitalSubalgebra {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : NonUnitalSubalgebra ℝ C(K, ℝ)) (hA : IsClosed (A : Set C(K, ℝ)))
    {f : C(K, ℝ)} (hf : f ∈ A) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc (-‖f‖) ‖f‖)) (hφ0 : φ 0 = 0) :
    (⟨fun x ↦ φ (f x), hφ_cont.comp_continuous f.continuous
      fun x ↦ ⟨f.neg_norm_le_apply x, f.apply_le_norm x⟩⟩ : C(K, ℝ)) ∈ A := by
  let g : C(K, ℝ) := ⟨fun x ↦ φ (f x), hφ_cont.comp_continuous f.continuous
    fun x ↦ ⟨f.neg_norm_le_apply x, f.apply_le_norm x⟩⟩
  change g ∈ (A : Set C(K, ℝ))
  rw [← hA.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-‖f‖) ‖f‖ φ hφ_cont (ε / 2)
    (half_pos hε)
  have hp0 : |p.eval 0| < ε / 2 := by
    simpa [hφ0] using hp 0 ⟨neg_nonpos.mpr (norm_nonneg f), norm_nonneg f⟩
  let q : Polynomial ℝ := p - Polynomial.C (p.eval 0)
  have hq0 : q.coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]
  let u : C(K, ℝ) := ∑ k ∈ Finset.range q.natDegree, q.coeff (k + 1) • f ^ (k + 1)
  have huA : u ∈ (A : Set C(K, ℝ)) := A.toSubmodule.sum_mem fun k _ ↦
    A.toSubmodule.smul_mem _ (pow_succ_mem_nonUnitalSubalgebra A hf k)
  refine ⟨u, huA, ?_⟩
  rw [dist_comm, dist_eq_norm, norm_lt_iff _ hε]
  intro x
  have hu_eq : u x = q.eval (f x) := by
    have hev := Polynomial.eval_eq_sum_range (p := q) (f x)
    rw [Finset.sum_range_succ', hq0, zero_mul, add_zero] at hev
    rw [hev]; simp [u]
  rw [sub_apply, hu_eq, Real.norm_eq_abs]
  have hpx := hp (f x) ⟨f.neg_norm_le_apply x, f.apply_le_norm x⟩
  have hq_eq : q.eval (f x) - g x = (p.eval (f x) - φ (f x)) - p.eval 0 := by
    dsimp [q, g]; simp only [Polynomial.eval_sub, Polynomial.eval_C]; ring
  rw [hq_eq]
  calc |(p.eval (f x) - φ (f x)) - p.eval 0|
      ≤ |p.eval (f x) - φ (f x)| + |p.eval 0| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpx hp0
    _ = ε := add_halves ε

/-- Every closed non-unital `ℝ`-subalgebra of `C(K, ℝ)` on a compact space `K` is closed under
pointwise modulus. -/
theorem abs_mem_of_isClosed {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : NonUnitalSubalgebra ℝ C(K, ℝ)) (hA : IsClosed (A : Set C(K, ℝ)))
    {f : C(K, ℝ)} (hf : f ∈ A) : |f| ∈ A := by
  have hmem := comp_mem_of_isClosed_nonUnitalSubalgebra A hA hf (φ := abs)
    continuous_abs.continuousOn abs_zero
  rwa [show (⟨fun x ↦ |f x|, _⟩ : C(K, ℝ)) = |f| by ext x; simp] at hmem

/-- Every closed non-unital `ℝ`-subalgebra of `C(K, ℝ)` on a compact space `K` is closed under
pointwise supremum. -/
theorem sup_mem_of_isClosed {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : NonUnitalSubalgebra ℝ C(K, ℝ)) (hA : IsClosed (A : Set C(K, ℝ)))
    {f g : C(K, ℝ)} (hf : f ∈ A) (hg : g ∈ A) : f ⊔ g ∈ A := by
  have heq : f ⊔ g = (2⁻¹ : ℝ) • (f + g + |f - g|) := by
    ext x; change max (f x) (g x) = 2⁻¹ * (f x + g x + |f x - g x|)
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [heq]
  exact A.toSubmodule.smul_mem 2⁻¹
    (add_mem (add_mem hf hg) (abs_mem_of_isClosed A hA (sub_mem hf hg)))

/-- Every closed non-unital `ℝ`-subalgebra of `C(K, ℝ)` on a compact space `K` is closed under
pointwise infimum. -/
theorem inf_mem_of_isClosed {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : NonUnitalSubalgebra ℝ C(K, ℝ)) (hA : IsClosed (A : Set C(K, ℝ)))
    {f g : C(K, ℝ)} (hf : f ∈ A) (hg : g ∈ A) : f ⊓ g ∈ A := by
  have heq : f ⊓ g = (2⁻¹ : ℝ) • (f + g - |f - g|) := by
    ext x; change min (f x) (g x) = 2⁻¹ * (f x + g x - |f x - g x|)
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [heq]
  exact A.toSubmodule.smul_mem 2⁻¹
    (sub_mem (add_mem hf hg) (abs_mem_of_isClosed A hA (sub_mem hf hg)))

private lemma approx_unit_of_nonUnitalSubalgebra_aux {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (A : NonUnitalSubalgebra ℝ C(K, ℝ)) (hA : IsClosed (A : Set C(K, ℝ)))
    (P : ℝ → Prop) (hP0 : P 0) (hP_max : ∀ {a b : ℝ}, P a → P b → P (max a b))
    (hP_le : ∀ {r : ℝ}, P r → r ≤ 1) (hP_lt : ∀ {r : ℝ}, 0 ≤ r → r < 1 → P r) :
    let B : Set A := {e : A | 0 ≤ (e : C(K, ℝ)) ∧ P ‖(e : C(K, ℝ))‖}
    B.Nonempty ∧ DirectedOn (· ≤ ·) B ∧
      (∀ f ∈ A,
        Tendsto (fun e : B ↦ ‖((e : A) : C(K, ℝ)) * f - f‖) atTop (𝓝 0) ∧
        Tendsto (fun e : B ↦ ‖f * ((e : A) : C(K, ℝ)) - f‖) atTop (𝓝 0)) ∧
      (∀ φ : OrderedDual A, 0 ≤ φ →
        Tendsto (fun e : B ↦ OrderedDual.ofOrderedDual φ (e : A)) atTop (𝓝 ‖φ‖)) := by
  intro B
  have hB_ne : B.Nonempty := ⟨0, fun _ ↦ le_rfl, by simpa using hP0⟩
  have hB_dir : DirectedOn (· ≤ ·) B := fun e₁ he₁ e₂ he₂ ↦ by
    refine ⟨⟨(e₁ : C(K, ℝ)) ⊔ (e₂ : C(K, ℝ)), sup_mem_of_isClosed A hA e₁.2 e₂.2⟩,
      ⟨le_sup_of_le_left he₁.1, ?_⟩, show (e₁ : C(K, ℝ)) ≤ _ ⊔ _ from le_sup_left,
      show (e₂ : C(K, ℝ)) ≤ _ ⊔ _ from le_sup_right⟩
    rw [norm_sup_eq_max_of_nonneg he₁.1 he₂.1]; exact hP_max he₁.2 he₂.2
  have : Nonempty B := hB_ne.to_subtype
  have : IsDirectedOrder B := ⟨fun a b ↦ by
    obtain ⟨c, hcB, hac, hbc⟩ := hB_dir a.1 a.2 b.1 b.2; exact ⟨⟨c, hcB⟩, hac, hbc⟩⟩
  refine ⟨hB_ne, hB_dir, fun f hf ↦ ?_, fun φ hφ ↦ ?_⟩
  · suffices hleft : Tendsto (fun e : B ↦ ‖((e : A) : C(K, ℝ)) * f - f‖) atTop (𝓝 0) from
      ⟨hleft, by simpa only [mul_comm f] using hleft⟩
    rw [Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    let ψ : ℝ → ℝ := fun t ↦ ((n : ℝ) * |t|) / (1 + (n : ℝ) * |t|)
    have hψ_cont : Continuous ψ := Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
    let e₀C : C(K, ℝ) := ⟨fun x ↦ ψ (f x), hψ_cont.comp f.continuous⟩
    have he₀A : e₀C ∈ A :=
      comp_mem_of_isClosed_nonUnitalSubalgebra A hA hf hψ_cont.continuousOn (by simp [ψ])
    have he₀0 : 0 ≤ e₀C := fun x ↦ by dsimp [e₀C, ψ]; positivity
    have he₀_norm : ‖e₀C‖ < 1 := (norm_lt_iff _ zero_lt_one).mpr fun x ↦ by
      have hx0 : 0 ≤ e₀C x := he₀0 x
      rw [Real.norm_eq_abs, abs_of_nonneg hx0]
      dsimp [e₀C, ψ]; rw [div_lt_one (by positivity)]; linarith
    refine eventually_atTop.mpr ⟨⟨⟨e₀C, he₀A⟩, he₀0, hP_lt (norm_nonneg _) he₀_norm⟩, fun e he ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have he_le1 : ∀ x : K, ((e : A) : C(K, ℝ)) x ≤ 1 := fun x ↦
      (((e : A) : C(K, ℝ)).apply_le_norm x).trans (hP_le e.2.2)
    have hbound : ‖((e : A) : C(K, ℝ)) * f - f‖ ≤ ‖e₀C * f - f‖ := (norm_le _ (norm_nonneg _)).mpr
      fun x ↦ by
        have h0e₀ : 0 ≤ 1 - e₀C x := sub_nonneg.mpr ((he x : e₀C x ≤ _).trans (he_le1 x))
        have hpt : ‖(((e : A) : C(K, ℝ)) * f - f) x‖ ≤ ‖(e₀C * f - f) x‖ := by
          rw [sub_apply, mul_apply, sub_apply, mul_apply, Real.norm_eq_abs, Real.norm_eq_abs,
            show ((e : A) : C(K, ℝ)) x * f x - f x = -(1 - ((e : A) : C(K, ℝ)) x) * f x by ring,
            show e₀C x * f x - f x = -(1 - e₀C x) * f x by ring, abs_mul, abs_mul, abs_neg,
            abs_neg, abs_of_nonneg (sub_nonneg.mpr (he_le1 x)), abs_of_nonneg h0e₀]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_left (he x) 1) (abs_nonneg (f x))
        exact hpt.trans ((e₀C * f - f).norm_coe_le_norm x)
    have he₀_lt : ‖e₀C * f - f‖ < ε := (norm_lt_iff _ hε).mpr fun x ↦ by
      rw [sub_apply, mul_apply, Real.norm_eq_abs]
      have hden : 0 < 1 + (n : ℝ) * |f x| := by positivity
      have heq : e₀C x * f x - f x = -(f x / (1 + (n : ℝ) * |f x|)) := by
        dsimp [e₀C, ψ]; field_simp [hden.ne']; ring
      rw [heq, abs_neg, abs_div, abs_of_pos hden]
      have hinv : 1 / (n : ℝ) < ε := by rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hε] at hn; linarith
      calc |f x| / (1 + (n : ℝ) * |f x|) ≤ 1 / (n : ℝ) := by
            rw [div_le_div_iff₀ hden hn_pos]; nlinarith [abs_nonneg (f x)]
        _ < ε := hinv
    exact hbound.trans_lt he₀_lt
  · rw [Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    by_cases hφ0 : ‖φ‖ = 0
    · refine eventually_atTop.mpr ⟨⟨0, fun _ ↦ le_rfl, by simpa using hP0⟩, fun e _ ↦ ?_⟩
      have hval : OrderedDual.ofOrderedDual φ (e : A) = 0 := norm_eq_zero.mp (le_antisymm
        (by simpa [hφ0] using (OrderedDual.ofOrderedDual φ).le_opNorm (e : A)) (norm_nonneg _))
      simpa [Metric.mem_ball, hφ0, hval] using hε
    · have hφpos : 0 < ‖φ‖ := (norm_nonneg φ).lt_of_ne' hφ0
      obtain ⟨g, hg⟩ := (OrderedDual.ofOrderedDual φ).exists_mul_lt_of_lt_opNorm
        (le_max_left 0 (‖φ‖ - ε / 2))
        (by rw [OrderedDual.norm_ofOrderedDual]; exact max_lt hφpos (sub_lt_self _ (half_pos hε)))
      have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hg
      let f : A := ‖g‖⁻¹ • g
      have hf_lt : ‖φ‖ - ε / 2 < |OrderedDual.ofOrderedDual φ f| := by
        have h1 : max 0 (‖φ‖ - ε / 2) < |OrderedDual.ofOrderedDual φ f| := by
          dsimp [f]
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            ← Real.norm_eq_abs]
          have hmul := mul_lt_mul_of_pos_left hg (inv_pos.mpr hg_pos)
          rwa [mul_comm (max 0 _), ← mul_assoc, inv_mul_cancel₀ hg_pos.ne', one_mul] at hmul
        exact (le_max_right 0 (‖φ‖ - ε / 2)).trans_lt h1
      let fa : A := ⟨|(f : C(K, ℝ))|, abs_mem_of_isClosed A hA f.2⟩
      have hfa0 : 0 ≤ (fa : C(K, ℝ)) := fun x ↦ abs_nonneg ((f : C(K, ℝ)) x)
      have hfa_norm : ‖fa‖ = 1 := by
        change ‖|(f : C(K, ℝ))|‖ = 1; rw [norm_abs_eq_norm]; change ‖f‖ = 1; dsimp [f]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        exact inv_mul_cancel₀ hg_pos.ne'
      have hfa_ge : |OrderedDual.ofOrderedDual φ f| ≤ OrderedDual.ofOrderedDual φ fa := by
        let fp : A := ⟨(f : C(K, ℝ))⁺,
          comp_mem_of_isClosed_nonUnitalSubalgebra A hA f.2 (φ := fun t ↦ max t 0)
            (continuous_id.max continuous_const).continuousOn (by simp)⟩
        let fn : A := ⟨(f : C(K, ℝ))⁻,
          comp_mem_of_isClosed_nonUnitalSubalgebra A hA f.2 (φ := fun t ↦ max (-t) 0)
            (continuous_neg.max continuous_const).continuousOn (by simp)⟩
        have hsub_eq : f = fp - fn := Subtype.ext (posPart_sub_negPart (f : C(K, ℝ))).symm
        have hadd_eq : fa = fp + fn := Subtype.ext (posPart_add_negPart (f : C(K, ℝ))).symm
        have hpv : 0 ≤ OrderedDual.ofOrderedDual φ fp := hφ fp fun _ ↦ le_max_right _ 0
        have hnv : 0 ≤ OrderedDual.ofOrderedDual φ fn := hφ fn fun _ ↦ le_max_right _ 0
        rw [hsub_eq, hadd_eq, map_sub, map_add, abs_le]; constructor <;> linarith
      let M : ℝ := OrderedDual.ofOrderedDual φ fa
      have hM0 : 0 ≤ M := hφ fa hfa0
      let r : ℝ := max (1 / 2) (1 - ε / (4 * (M + 1)))
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hr1 : r < 1 :=
        max_lt (by norm_num) (by linarith [show 0 < ε / (4 * (M + 1)) by positivity])
      let e₀ : B := ⟨r • fa, fun x ↦ mul_nonneg hr0.le (hfa0 x), hP_lt (norm_nonneg _) (by
        change ‖(r • fa : A)‖ < 1
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hfa_norm, mul_one]; exact hr1)⟩
      refine eventually_atTop.mpr ⟨e₀, fun e he ↦ ?_⟩
      have he_ge : OrderedDual.ofOrderedDual φ (e₀ : A) ≤ OrderedDual.ofOrderedDual φ (e : A) :=
        ofOrderedDual_mono hφ he
      have he_le : OrderedDual.ofOrderedDual φ (e : A) ≤ ‖φ‖ :=
        ((Real.le_norm_self _).trans ((OrderedDual.ofOrderedDual φ).le_opNorm (e : A))).trans
          (by simpa using mul_le_mul_of_nonneg_left (hP_le e.2.2) (norm_nonneg φ))
      have hdiff : (1 - r) * M < ε / 4 := by
        calc (1 - r) * M ≤ (ε / (4 * (M + 1))) * M := mul_le_mul_of_nonneg_right
              (by linarith [le_max_right (1 / 2) (1 - ε / (4 * (M + 1)))]) hM0
          _ < ε / 4 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have he₀_eq : OrderedDual.ofOrderedDual φ (e₀ : A) = r * M := by
        change OrderedDual.ofOrderedDual φ (r • fa) = r * M; rw [map_smul, smul_eq_mul]
      have hM_gt : ‖φ‖ - ε / 2 < M := hf_lt.trans_le hfa_ge
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> nlinarith

/-- **Davidson (1996), Theorem I.4.8 (open positive unit ball)**: for any closed non-unital
`ℝ`-subalgebra `A` of `C(K, ℝ)` on a compact space `K`, `B := {e : A | 0 ≤ e ∧ ‖e‖ < 1}` is
nonempty, upward-directed, and forms a two-sided approximate identity such that `φ e → ‖φ‖` for
every positive `φ : OrderedDual A`. -/
theorem exists_approx_unit_of_nonUnitalSubalgebra {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : NonUnitalSubalgebra ℝ C(K, ℝ)) (hA : IsClosed (A : Set C(K, ℝ))) :
    let B : Set A := {e : A | 0 ≤ (e : C(K, ℝ)) ∧ ‖(e : C(K, ℝ))‖ < 1}
    B.Nonempty ∧ DirectedOn (· ≤ ·) B ∧
      (∀ f ∈ A, Tendsto (fun e : B ↦ ‖((e : A) : C(K, ℝ)) * f - f‖) atTop (𝓝 0) ∧
        Tendsto (fun e : B ↦ ‖f * ((e : A) : C(K, ℝ)) - f‖) atTop (𝓝 0)) ∧
      (∀ φ : OrderedDual A, 0 ≤ φ →
        Tendsto (fun e : B ↦ OrderedDual.ofOrderedDual φ (e : A)) atTop (𝓝 ‖φ‖)) :=
  approx_unit_of_nonUnitalSubalgebra_aux A hA (· < 1) (by norm_num)
    (fun ha hb ↦ max_lt ha hb) (fun h ↦ h.le) (fun _ h ↦ h)

/-- **Davidson (1996), Theorem I.4.8 (closed positive unit ball)**: for any closed non-unital
`ℝ`-subalgebra `A` of `C(K, ℝ)` on a compact space `K`, `B := {e : A | 0 ≤ e ∧ ‖e‖ ≤ 1}` is
nonempty, upward-directed, and forms a two-sided approximate identity such that `φ e → ‖φ‖` for
every positive `φ : OrderedDual A`. -/
theorem exists_closedBall_approx_unit_of_nonUnitalSubalgebra {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (A : NonUnitalSubalgebra ℝ C(K, ℝ)) (hA : IsClosed (A : Set C(K, ℝ))) :
    let B : Set A := {e : A | 0 ≤ (e : C(K, ℝ)) ∧ ‖(e : C(K, ℝ))‖ ≤ 1}
    B.Nonempty ∧ DirectedOn (· ≤ ·) B ∧
      (∀ f ∈ A, Tendsto (fun e : B ↦ ‖((e : A) : C(K, ℝ)) * f - f‖) atTop (𝓝 0) ∧
        Tendsto (fun e : B ↦ ‖f * ((e : A) : C(K, ℝ)) - f‖) atTop (𝓝 0)) ∧
      (∀ φ : OrderedDual A, 0 ≤ φ →
        Tendsto (fun e : B ↦ OrderedDual.ofOrderedDual φ (e : A)) atTop (𝓝 ‖φ‖)) :=
  approx_unit_of_nonUnitalSubalgebra_aux A hA (· ≤ 1) (by norm_num)
    (fun ha hb ↦ max_le ha hb) (fun h ↦ h) (fun _ h ↦ h.le)

end DavidsonApproxUnit

end ContinuousMap
