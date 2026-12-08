module

public import PaperLib.Topology.SurfaceMappingClass.CommPolygon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Maps.Basic

/-!
# Closed-Disk Polygon Quotients and Disk Gluing Maps

Constructs the closed-disk `n`-gon side-pairing quotient `DiskPolyQuotient n p`, together with
quotient-map homeomorphism helpers, polar coordinates (`diskPolarMap`), radial piecewise-linear
angular homeomorphisms (`diskAngularHomeo`), the cyclic rotation homeomorphism
`diskPolyQuotientRotate`, half-disk maps (`diskToUpperHalf`, `diskToLowerHalf`), and the
two-disk gluing quotient map `diskGlueMap`.
-/

public section

noncomputable section

open Complex Real Set unitInterval

namespace TopologicalSpace

/-! ### Section 1: Quotient Homeomorphisms and Finite Modular Helpers -/

section QuotientHelpers

private lemma regularPolyVertex_eq (n : ℕ) (k : Fin n) :
    regularPolyVertex n k = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) / n) := rfl

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1 : Fin n).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hi : i.val + 1 = n := by omega
    rw [hi, Nat.mod_self]

/-- Two quotient maps from the same domain with identical fibers induce a homeomorphism. -/
def homeomorphOfIsQuotientMap {X Q₁ Q₂ : Type*}
    [TopologicalSpace X] [TopologicalSpace Q₁] [TopologicalSpace Q₂]
    {q₁ : X → Q₁} {q₂ : X → Q₂}
    (hq₁ : Topology.IsQuotientMap q₁) (hq₂ : Topology.IsQuotientMap q₂)
    (hker : ∀ x y, q₁ x = q₁ y ↔ q₂ x = q₂ y) : Q₁ ≃ₜ Q₂ := by
  classical
  let f : Q₁ → Q₂ := fun a ↦ q₂ (hq₁.surjective a).choose
  let g : Q₂ → Q₁ := fun b ↦ q₁ (hq₂.surjective b).choose
  have hfq : ∀ x, f (q₁ x) = q₂ x := fun x ↦
    (hker _ _).mp (hq₁.surjective (q₁ x)).choose_spec
  have hgq : ∀ x, g (q₂ x) = q₁ x := fun x ↦
    (hker _ _).mpr (hq₂.surjective (q₂ x)).choose_spec
  have hfg : Function.LeftInverse g f := fun a ↦ by
    obtain ⟨x, rfl⟩ := hq₁.surjective a; rw [hfq, hgq]
  have hgf : Function.RightInverse g f := fun b ↦ by
    obtain ⟨x, rfl⟩ := hq₂.surjective b; rw [hgq, hfq]
  have hfc : Continuous f := by
    rw [hq₁.continuous_iff]; convert hq₂.continuous using 1; exact funext hfq
  have hgc : Continuous g := by
    rw [hq₂.continuous_iff]; convert hq₁.continuous using 1; exact funext hgq
  exact ⟨⟨f, g, hfg, hgf⟩, hfc, hgc⟩

theorem homeomorphOfIsQuotientMap_apply {X Q₁ Q₂ : Type*}
    [TopologicalSpace X] [TopologicalSpace Q₁] [TopologicalSpace Q₂]
    {q₁ : X → Q₁} {q₂ : X → Q₂}
    (hq₁ : Topology.IsQuotientMap q₁) (hq₂ : Topology.IsQuotientMap q₂)
    (hker : ∀ x y, q₁ x = q₁ y ↔ q₂ x = q₂ y) (x : X) :
    homeomorphOfIsQuotientMap hq₁ hq₂ hker (q₁ x) = q₂ x := by
  classical
  change q₂ (hq₁.surjective (q₁ x)).choose = q₂ x
  exact (hker _ _).mp (hq₁.surjective (q₁ x)).choose_spec

/-- Lifting an `EqvGen` comparison along a surjective map `q : X → Y`. -/
theorem eqvGen_lift_of_surjective {X Y : Type*} {q : X → Y}
    (hsurj : Function.Surjective q) {rX : X → X → Prop} {rY : Y → Y → Prop}
    (hfiber : ∀ x₁ x₂, q x₁ = q x₂ → Relation.EqvGen rX x₁ x₂)
    (hmap : ∀ x₁ x₂, rX x₁ x₂ → Relation.EqvGen rY (q x₁) (q x₂))
    (hlift : ∀ y₁ y₂, rY y₁ y₂ → ∃ x₁ x₂, q x₁ = y₁ ∧ q x₂ = y₂ ∧ Relation.EqvGen rX x₁ x₂)
    (x₁ x₂ : X) :
    Relation.EqvGen rX x₁ x₂ ↔ Relation.EqvGen rY (q x₁) (q x₂) := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact hmap a b hab
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  · intro h
    suffices ∀ y₁ y₂, Relation.EqvGen rY y₁ y₂ →
        ∀ a b, q a = y₁ → q b = y₂ → Relation.EqvGen rX a b from
      this (q x₁) (q x₂) h x₁ x₂ rfl rfl
    intro y₁ y₂ hy
    induction hy with
    | rel u v huv =>
      intro a b ha hb
      obtain ⟨a', b', ha', hb', hab'⟩ := hlift u v huv
      exact (hfiber a a' (ha.trans ha'.symm)).trans _ _ _
        (hab'.trans _ _ _ (hfiber b' b (hb'.trans hb.symm)))
    | refl _ => intro a b ha hb; exact hfiber a b (ha.trans hb.symm)
    | symm _ _ _ ih => intro a b ha hb; exact (ih b a hb ha).symm
    | trans _ v _ _ _ ih₁ ih₂ =>
      intro a c ha hc
      obtain ⟨b, hb⟩ := hsurj v
      exact (ih₁ a b ha hb).trans _ _ _ (ih₂ b c hb hc)

/-- A quotient map matching `EqvGen rX` and `EqvGen rY` induces a quotient homeomorphism. -/
def quotientHomeomorphOfQuotientMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : Topology.IsQuotientMap q)
    {rX : X → X → Prop} {rY : Y → Y → Prop}
    (hfiber : ∀ x₁ x₂, q x₁ = q x₂ → Relation.EqvGen rX x₁ x₂)
    (hmap : ∀ x₁ x₂, rX x₁ x₂ → Relation.EqvGen rY (q x₁) (q x₂))
    (hlift : ∀ y₁ y₂, rY y₁ y₂ → ∃ x₁ x₂, q x₁ = y₁ ∧ q x₂ = y₂ ∧ Relation.EqvGen rX x₁ x₂) :
    Quotient (Relation.EqvGen.setoid rX) ≃ₜ Quotient (Relation.EqvGen.setoid rY) :=
  homeomorphOfIsQuotientMap
    (isQuotientMap_quotient_mk' (s := Relation.EqvGen.setoid rX))
    ((isQuotientMap_quotient_mk' (s := Relation.EqvGen.setoid rY)).comp hq)
    fun x₁ x₂ ↦ by
      simp only [Function.comp_apply, Quotient.eq']
      exact eqvGen_lift_of_surjective hq.surjective hfiber hmap hlift x₁ x₂

end QuotientHelpers

/-! ### Section 2: Disk `n`-gon Quotient, Polar Coordinates, Angular Homeo, and Rotation -/

section DiskPoly

/-- The `i`-th boundary arc parametrization `t ↦ exp(2πi(i + t)/n)` of `closedBall (0 : ℂ) 1`. -/
@[expose] def diskArc (n : ℕ) (i : Fin n) (t : I) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((i.val : ℝ) + (t : ℝ)) / n)

@[simp]
theorem norm_diskArc (n : ℕ) (i : Fin n) (t : I) :
    ‖diskArc n i t‖ = 1 := by
  unfold diskArc
  have h : (2 * Real.pi * Complex.I * ((i.val : ℝ) + (t : ℝ)) / (n : ℂ)) =
      ((2 * Real.pi * ((i.val : ℝ) + (t : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem diskArc_mem_closedBall (n : ℕ) (i : Fin n) (t : I) :
    diskArc n i t ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_diskArc]

@[simp]
theorem diskArc_zero (n : ℕ) (i : Fin n) :
    diskArc n i 0 = regularPolyVertex n i := by
  rw [regularPolyVertex_eq]; unfold diskArc; simp

@[simp]
theorem diskArc_one (n : ℕ) [NeZero n] (i : Fin n) :
    diskArc n i 1 = regularPolyVertex n (i + 1) := by
  rw [regularPolyVertex_eq]; unfold diskArc
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hn1 : n = 1
  · subst hn1
    have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have hi1 : (i + 1 : Fin 1).val = 0 := Nat.lt_one_iff.mp (i + 1).isLt
    simp only [hi0, hi1, Nat.cast_zero, Set.Icc.coe_one, Complex.ofReal_zero, zero_add,
      Complex.ofReal_one, mul_one, Nat.cast_one, div_one, mul_zero, Complex.exp_zero,
      Complex.exp_two_pi_mul_I]
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    rw [fin_add_one_val hn2]
    split_ifs with h
    · push_cast; rfl
    · have hi : i.val + 1 = n := by omega
      have hiC : ((i.val : ℝ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hi
      have harg : 2 * ↑Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + ((1 : ℝ) : ℂ)) / (n : ℂ) =
          2 * ↑Real.pi * Complex.I := by
        rw [Complex.ofReal_one, hiC, mul_div_cancel_right₀ _ hn]
      simp only [Set.Icc.coe_one, Nat.cast_zero, Complex.ofReal_zero, mul_zero, zero_div,
        Complex.exp_zero]
      rw [harg, Complex.exp_two_pi_mul_I]

/-- Elementary side-pairing step on `closedBall (0 : ℂ) 1`. -/
@[expose] def diskPolyRel (n : ℕ) (p : Equiv.Perm (Fin n))
    (x y : Metric.closedBall (0 : ℂ) 1) : Prop :=
  ∃ (i : Fin n) (t : I),
    x.1 = diskArc n i t ∧
    y.1 = diskArc n (p i) (unitInterval.symm t)

theorem diskPolyRel_iff (n : ℕ) (p : Equiv.Perm (Fin n))
    (x y : Metric.closedBall (0 : ℂ) 1) :
    diskPolyRel n p x y ↔
      ∃ (i : Fin n) (t : I),
        x.1 = diskArc n i t ∧
        y.1 = diskArc n (p i) (unitInterval.symm t) := Iff.rfl

/-- Side-pairing equivalence relation on `closedBall (0 : ℂ) 1`. -/
@[expose] def diskPolySetoid (n : ℕ) (p : Equiv.Perm (Fin n)) :
    Setoid (Metric.closedBall (0 : ℂ) 1) :=
  Relation.EqvGen.setoid (diskPolyRel n p)

@[simp]
theorem diskPolySetoid_r (n : ℕ) (p : Equiv.Perm (Fin n))
    (x y : Metric.closedBall (0 : ℂ) 1) :
    (diskPolySetoid n p).r x y ↔ Relation.EqvGen (diskPolyRel n p) x y := Iff.rfl

theorem diskArc_def (n : ℕ) (i : Fin n) (t : I) :
    diskArc n i t = Complex.exp (2 * Real.pi * Complex.I * ((i.val : ℝ) + (t : ℝ)) / n) := rfl

/-- Quotient of `Metric.closedBall (0 : ℂ) 1` by the side-pairing permutation `p`. -/
@[expose] def DiskPolyQuotient (n : ℕ) (p : Equiv.Perm (Fin n)) : Type :=
  Quotient (diskPolySetoid n p)

instance instTopologicalSpaceDiskPolyQuotient (n : ℕ)
    (p : Equiv.Perm (Fin n)) : TopologicalSpace (DiskPolyQuotient n p) :=
  instTopologicalSpaceQuotient

instance instCompactSpaceDiskPolyQuotient (n : ℕ) (p : Equiv.Perm (Fin n)) :
    CompactSpace (DiskPolyQuotient n p) := by
  have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  exact Quotient.compactSpace

theorem norm_exp_two_pi_I_mul (u : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * u)‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (u : ℂ)) =
      ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma exp_two_pi_I_eq_iff {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) :
    Complex.exp (2 * Real.pi * Complex.I * u) = Complex.exp (2 * Real.pi * Complex.I * v) ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (2 * Real.pi * Complex.I) * (u : ℂ) =
        (2 * Real.pi * Complex.I) * ((v : ℂ) + (m : ℂ)) := by
      calc (2 * Real.pi * Complex.I) * (u : ℂ)
          = 2 * Real.pi * Complex.I * (v : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 * Real.pi * Complex.I) * ((v : ℂ) + (m : ℂ)) := by ring
    have huv : u = v + (m : ℝ) := by exact_mod_cast mul_left_cancel₀ hpi hmul
    have hm_le : m ≤ 1 := by exact_mod_cast (by linarith [hu.2, hv.1] : (m : ℝ) ≤ 1)
    have hm_ge : -1 ≤ m := by exact_mod_cast (by linarith [hu.1, hv.2] : (-1 : ℝ) ≤ (m : ℝ))
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left; push_cast at huv; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    · left; push_cast at huv; linarith
    · right; right; push_cast at huv; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by push_cast; ring⟩
    · exact ⟨1, by push_cast; ring⟩

/-- Polar coordinate surjection `I × I → closedBall (0 : ℂ) 1`. -/
@[expose] def diskPolarMap (ru : I × I) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(ru.1 : ℝ) • Complex.exp (2 * Real.pi * Complex.I * (ru.2 : ℝ)), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ru.1.2.1,
      norm_exp_two_pi_I_mul, mul_one]
    exact ru.1.2.2⟩

theorem diskPolarMap_continuous : Continuous diskPolarMap :=
  Continuous.subtype_mk (by fun_prop) _

theorem diskPolarMap_surjective : Function.Surjective diskPolarMap := by
  rintro ⟨z, hz⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  by_cases hz0 : z = 0
  · exact ⟨(0, 0), Subtype.ext (by simp [diskPolarMap, hz0])⟩
  · let θ : ℝ :=
      if 0 ≤ z.arg then z.arg / (2 * Real.pi) else (z.arg + 2 * Real.pi) / (2 * Real.pi)
    have harg := Complex.arg_mem_Ioc z
    have hθ_mem : θ ∈ I := by
      dsimp only [θ]; split_ifs with h
      · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [harg.2, Real.pi_pos])⟩
      · push Not at h
        exact ⟨div_nonneg (by linarith [harg.1, Real.pi_pos]) (by positivity),
          (div_le_one (by positivity)).mpr (by linarith [harg.2, Real.pi_pos])⟩
    refine ⟨(⟨‖z‖, norm_nonneg z, hz⟩, ⟨θ, hθ_mem⟩), Subtype.ext ?_⟩
    change ‖z‖ • Complex.exp (2 * Real.pi * Complex.I * θ) = z
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      norm_cast; exact mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hexp : Complex.exp (2 * Real.pi * Complex.I * θ) =
        Complex.exp ((z.arg : ℂ) * Complex.I) := by
      dsimp only [θ]; split_ifs with h
      · congr 1; push_cast; field_simp [h2pi]
      · have harg2 : 2 * ↑Real.pi * Complex.I * ((↑z.arg + 2 * ↑Real.pi) / (2 * ↑Real.pi)) =
            (z.arg : ℂ) * Complex.I + 2 * ↑Real.pi * Complex.I := by field_simp [h2pi]
        push_cast; rw [harg2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

theorem diskPolarMap_isQuotientMap : Topology.IsQuotientMap diskPolarMap := by
  have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  exact Topology.IsQuotientMap.of_surjective_continuous diskPolarMap_surjective
    diskPolarMap_continuous

theorem diskPolarMap_eq_iff (a b : I × I) :
    diskPolarMap a = diskPolarMap b ↔
      (a.1 = 0 ∧ b.1 = 0) ∨
      (a.1 = b.1 ∧ (a.2 = b.2 ∨ (a.2 = 0 ∧ b.2 = 1) ∨ (a.2 = 1 ∧ b.2 = 0))) := by
  rw [Subtype.ext_iff]
  change (a.1 : ℝ) • Complex.exp (2 * Real.pi * Complex.I * (a.2 : ℝ)) =
      (b.1 : ℝ) • Complex.exp (2 * Real.pi * Complex.I * (b.2 : ℝ)) ↔ _
  constructor
  · intro h
    have hnorm := congrArg norm h
    simp only [norm_smul, Real.norm_of_nonneg a.1.2.1, Real.norm_of_nonneg b.1.2.1,
      norm_exp_two_pi_I_mul, mul_one] at hnorm
    have hr : a.1 = b.1 := Subtype.ext hnorm
    by_cases ha0 : (a.1 : ℝ) = 0
    · exact Or.inl ⟨Subtype.ext ha0, hr ▸ Subtype.ext ha0⟩
    · right; refine ⟨hr, ?_⟩
      rw [hr] at h
      have hba0 : (b.1 : ℝ) ≠ 0 := hr ▸ ha0
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (a.2 : ℝ)) =
          Complex.exp (2 * Real.pi * Complex.I * (b.2 : ℝ)) := by
        simpa [Complex.real_smul, hba0] using h
      rcases (exp_two_pi_I_eq_iff a.2.2 b.2.2).mp hexp with he | ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact Or.inl (Subtype.ext he)
      · exact Or.inr (Or.inl ⟨Subtype.ext h0, Subtype.ext h1⟩)
      · exact Or.inr (Or.inr ⟨Subtype.ext h1, Subtype.ext h0⟩)
  · rintro (⟨ha, hb⟩ | ⟨hr, h2⟩)
    · simp [ha, hb]
    · rw [hr]; congr 1
      apply (exp_two_pi_I_eq_iff a.2.2 b.2.2).mpr
      rcases h2 with h2 | ⟨h0, h1⟩ | ⟨h1, h0⟩
      · left; rw [h2]
      · right; left; rw [h0, h1]; exact ⟨rfl, rfl⟩
      · right; right; rw [h1, h0]; exact ⟨rfl, rfl⟩

theorem diskPolarMap_val (ru : I × I) :
    (diskPolarMap ru).1 =
      (ru.1 : ℝ) • Complex.exp (2 * Real.pi * Complex.I * (ru.2 : ℝ)) := rfl

/-- Two-piece piecewise-linear homeomorphism of `I` mapping `[0, c]` to `[0, 1/2]`. -/
@[expose] def plSplitFun (c u : ℝ) : ℝ :=
  if u ≤ c then u / (2 * c) else 1 / 2 + (u - c) / (2 * (1 - c))

theorem plSplitFun_def (c u : ℝ) :
    plSplitFun c u = if u ≤ c then u / (2 * c) else 1 / 2 + (u - c) / (2 * (1 - c)) := rfl

/-- Inverse of `plSplitFun c`. -/
@[expose] def plSplitInvFun (c v : ℝ) : ℝ :=
  if v ≤ 1 / 2 then 2 * c * v else c + (1 - c) * (2 * v - 1)

theorem plSplitInvFun_def (c v : ℝ) :
    plSplitInvFun c v = if v ≤ 1 / 2 then 2 * c * v else c + (1 - c) * (2 * v - 1) := rfl

private lemma plSplit_props {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∀ u ∈ I, plSplitFun c u ∈ I) ∧ (∀ v ∈ I, plSplitInvFun c v ∈ I) ∧
    (∀ u, plSplitInvFun c (plSplitFun c u) = u) ∧ (∀ v, plSplitFun c (plSplitInvFun c v) = v) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu; unfold plSplitFun; split_ifs with h
    · exact ⟨div_nonneg hu.1 (by positivity), (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    · push Not at h
      have h0 : 0 ≤ (u - c) / (2 * (1 - c)) := div_nonneg (by linarith) (by positivity)
      have h1 : (u - c) / (2 * (1 - c)) ≤ 1 / 2 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith [hu.2])
      exact ⟨by linarith, by linarith⟩
  · intro v hv; unfold plSplitInvFun; split_ifs with h
    · exact ⟨by positivity [hv.1], by nlinarith [hv.1]⟩
    · push Not at h; exact ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  · intro u; unfold plSplitFun plSplitInvFun; split_ifs with h1 h2 h3
    · field_simp
    · exfalso; exact h2 ((div_le_iff₀ (by positivity)).mpr (by linarith))
    · exfalso; push Not at h1
      have : 0 < (u - c) / (2 * (1 - c)) := div_pos (by linarith) (by positivity); linarith
    · field_simp; ring
  · intro v; unfold plSplitFun plSplitInvFun; split_ifs with h1 h2 h3
    · field_simp
    · exfalso; apply h2; nlinarith
    · exfalso; push Not at h1; nlinarith
    · field_simp; ring

/-- Radial piecewise-linear angular homeomorphism of `closedBall (0 : ℂ) 1` mapping angle
fraction `[0, c]` linearly to `[0, 1/2]` and `[c, 1]` linearly to `[1/2, 1]`. -/
def diskAngularHomeo (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨hmem, hmemi, hli, hri⟩ := plSplit_props hc0 hc1
  let hI : I ≃ₜ I :=
    { toFun := fun u ↦ ⟨plSplitFun c u.1, hmem u.1 u.2⟩
      invFun := fun v ↦ ⟨plSplitInvFun c v.1, hmemi v.1 v.2⟩
      left_inv := fun u ↦ Subtype.ext (hli u.1)
      right_inv := fun v ↦ Subtype.ext (hri v.1)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hc : Continuous (plSplitFun c) := by
          unfold plSplitFun
          refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
          intro u hu; rw [hu]; field_simp; ring
        exact hc.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hc : Continuous (plSplitInvFun c) := by
          unfold plSplitInvFun
          refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
          intro v hv; rw [hv]; ring
        exact hc.comp continuous_subtype_val }
  have h0 : hI 0 = 0 := Subtype.ext (by simp [hI, plSplitFun, hc0.le])
  have h1 : hI 1 = 1 := Subtype.ext <| by
    change plSplitFun c 1 = 1
    unfold plSplitFun
    rw [ite_eq_right (not_le.mpr hc1)]
    have h1c : (1 - c) ≠ 0 := (sub_pos.mpr hc1).ne'
    field_simp; ring
  let q₂ : I × I → Metric.closedBall (0 : ℂ) 1 := diskPolarMap ∘ Prod.map id hI
  have hq₂ : Topology.IsQuotientMap q₂ :=
    diskPolarMap_isQuotientMap.comp (Homeomorph.prodCongr (Homeomorph.refl I) hI).isQuotientMap
  refine homeomorphOfIsQuotientMap diskPolarMap_isQuotientMap hq₂ fun a b ↦ ?_
  have h0_iff : ∀ u : I, hI u = 0 ↔ u = 0 := fun u ↦
    ⟨fun h ↦ hI.injective (h.trans h0.symm), fun h ↦ h ▸ h0⟩
  have h1_iff : ∀ u : I, hI u = 1 ↔ u = 1 := fun u ↦
    ⟨fun h ↦ hI.injective (h.trans h1.symm), fun h ↦ h ▸ h1⟩
  change diskPolarMap a = diskPolarMap b ↔ diskPolarMap (a.1, hI a.2) = diskPolarMap (b.1, hI b.2)
  rw [diskPolarMap_eq_iff, diskPolarMap_eq_iff]
  simp only [hI.injective.eq_iff, h0_iff, h1_iff]

theorem diskAngularHomeo_polar (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (r u : I) :
    (diskAngularHomeo c hc0 hc1 (diskPolarMap (r, u))).1 =
      (r : ℝ) • Complex.exp (2 * Real.pi * Complex.I * plSplitFun c (u : ℝ)) := by
  unfold diskAngularHomeo
  exact congrArg Subtype.val (homeomorphOfIsQuotientMap_apply diskPolarMap_isQuotientMap _ _ (r, u))

/-- Cyclic rotation of a side-pairing permutation `p` by `k : Fin n`: `i ↦ p (i + k) - k`. -/
@[expose] def rotatePerm {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (k : Fin n) :
    Equiv.Perm (Fin n) :=
  (Equiv.addRight k).trans (p.trans (Equiv.addRight k).symm)

@[simp]
theorem rotatePerm_apply {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (k i : Fin n) :
    rotatePerm p k i = p (i + k) - k := by
  simp [rotatePerm, sub_eq_add_neg]

theorem rotatePerm_involutive {n : ℕ} [NeZero n] {p : Equiv.Perm (Fin n)}
    (hp : Function.Involutive p) (k : Fin n) : Function.Involutive (rotatePerm p k) := fun i ↦ by
  rw [rotatePerm_apply, rotatePerm_apply, sub_add_cancel, hp, add_sub_cancel_right]

theorem rotatePerm_ne {n : ℕ} [NeZero n] {p : Equiv.Perm (Fin n)} (hne : ∀ i, p i ≠ i)
    (k i : Fin n) : rotatePerm p k i ≠ i := fun h ↦ by
  rw [rotatePerm_apply] at h; exact hne (i + k) (eq_add_of_sub_eq h)

/-- Rotation of `closedBall (0 : ℂ) 1` by `-2πi k / n`, shifting boundary arc `i + k` to `i`. -/
def diskRotateHomeo (n : ℕ) (k : Fin n) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 := by
  let ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℝ) / n)
  let ω' : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) / n)
  have hω : ‖ω‖ = 1 := by
    dsimp only [ω]
    have h : (-2 * Real.pi * Complex.I * (k.val : ℝ) / (n : ℂ)) =
        ((-2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hω' : ‖ω'‖ = 1 := by
    dsimp only [ω']
    have h : (2 * Real.pi * Complex.I * (k.val : ℝ) / (n : ℂ)) =
        ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hmul : ω' * ω = 1 := by
    dsimp only [ω, ω']; rw [← Complex.exp_add]
    have : (2 * Real.pi * Complex.I * (k.val : ℝ) / (n : ℂ)) +
        (-2 * Real.pi * Complex.I * (k.val : ℝ) / (n : ℂ)) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, ω * z.1 ∈ Metric.closedBall (0 : ℂ) 1 := fun z ↦ by
    have hz : ‖z.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hω, one_mul]; exact hz
  have hmem' : ∀ z : Metric.closedBall (0 : ℂ) 1,
      ω' * z.1 ∈ Metric.closedBall (0 : ℂ) 1 := fun z ↦ by
    have hz : ‖z.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hω', one_mul]; exact hz
  exact
    { toFun := fun z ↦ ⟨ω * z.1, hmem z⟩
      invFun := fun z ↦ ⟨ω' * z.1, hmem' z⟩
      left_inv := fun z ↦ Subtype.ext (by simp [← mul_assoc, hmul])
      right_inv := fun z ↦ Subtype.ext (by simp [← mul_assoc, mul_comm ω ω', hmul])
      continuous_toFun := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) hmem
      continuous_invFun :=
        Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) hmem' }

theorem diskRotateHomeo_diskArc (n : ℕ) [NeZero n] (k i : Fin n) (t : I) :
    (diskRotateHomeo n k ⟨diskArc n (i + k) t, diskArc_mem_closedBall n (i + k) t⟩).1 =
      diskArc n i t := by
  change Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℝ) / n) * diskArc n (i + k) t =
    diskArc n i t
  unfold diskArc; rw [← Complex.exp_add]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases h : i.val + k.val < n
  · have hv : (((i + k : Fin n).val : ℝ) : ℂ) = ((i.val : ℝ) : ℂ) + ((k.val : ℝ) : ℂ) := by
      exact_mod_cast Nat.mod_eq_of_lt h
    congr 1; rw [hv]; ring
  · have h1 : (i + k : Fin n).val + n = i.val + k.val := by
      have hmod : (i.val + k.val) % n = i.val + k.val - n := by
        rw [← Nat.mod_eq_of_lt (by omega : i.val + k.val - n < n)]
        conv_lhs => rw [show i.val + k.val = (i.val + k.val - n) + n by omega]
        exact Nat.add_mod_right _ _
      rw [Fin.val_add, hmod]; omega
    have hv : (((i + k : Fin n).val : ℝ) : ℂ) =
        ((i.val : ℝ) : ℂ) + ((k.val : ℝ) : ℂ) - (n : ℂ) := by
      have h1C : (((i + k : Fin n).val : ℝ) : ℂ) + (n : ℂ) =
          ((i.val : ℝ) : ℂ) + ((k.val : ℝ) : ℂ) := by exact_mod_cast h1
      linear_combination h1C
    have harg : -2 * ↑Real.pi * Complex.I * ((k.val : ℝ) : ℂ) / ↑n +
        2 * ↑Real.pi * Complex.I * (((i + k).val : ℝ) + ((t : ℝ) : ℂ)) / ↑n =
        2 * ↑Real.pi * Complex.I * ((i.val : ℝ) + ((t : ℝ) : ℂ)) / ↑n -
          2 * ↑Real.pi * Complex.I := by rw [hv]; field_simp [hn]; ring
    rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- Cyclic rotation of boundary labels induces a homeomorphism of `DiskPolyQuotient`. -/
def diskPolyQuotientRotate (n : ℕ) [NeZero n] (p : Equiv.Perm (Fin n)) (k : Fin n) :
    DiskPolyQuotient n p ≃ₜ DiskPolyQuotient n (rotatePerm p k) := by
  let R := diskRotateHomeo n k
  refine quotientHomeomorphOfQuotientMap R.isQuotientMap ?_ ?_ ?_
  · intro x₁ x₂ h; rw [R.injective h]; exact Relation.EqvGen.refl _
  · rintro x₁ x₂ ⟨j, t, hx₁, hx₂⟩
    refine Relation.EqvGen.rel _ _ ⟨j - k, t, ?_, ?_⟩
    · have h1 : x₁ = ⟨diskArc n (j - k + k) t, diskArc_mem_closedBall n _ t⟩ :=
        Subtype.ext (by rw [sub_add_cancel]; exact hx₁)
      rw [h1]; exact diskRotateHomeo_diskArc n k (j - k) t
    · have h2 : x₂ = ⟨diskArc n (rotatePerm p k (j - k) + k) (unitInterval.symm t),
          diskArc_mem_closedBall n _ _⟩ := Subtype.ext (by simp [hx₂])
      rw [h2]; exact diskRotateHomeo_diskArc n k (rotatePerm p k (j - k)) (unitInterval.symm t)
  · rintro y₁ y₂ ⟨i, t, hy₁, hy₂⟩
    let x₁ : Metric.closedBall (0 : ℂ) 1 := ⟨diskArc n (i + k) t, diskArc_mem_closedBall n _ t⟩
    let x₂ : Metric.closedBall (0 : ℂ) 1 :=
      ⟨diskArc n (p (i + k)) (unitInterval.symm t), diskArc_mem_closedBall n _ _⟩
    refine ⟨x₁, x₂, Subtype.ext ?_, Subtype.ext ?_, Relation.EqvGen.rel _ _ ⟨i + k, t, rfl, rfl⟩⟩
    · rw [hy₁]; exact diskRotateHomeo_diskArc n k i t
    · rw [hy₂]
      have hx2 : x₂ = ⟨diskArc n (rotatePerm p k i + k) (unitInterval.symm t),
          diskArc_mem_closedBall n _ _⟩ := Subtype.ext (by simp [x₂])
      rw [hx2]; exact diskRotateHomeo_diskArc n k (rotatePerm p k i) (unitInterval.symm t)

end DiskPoly

/-! ### Section 3: Half-Disk Maps and Two-Disk Gluing -/

section CutAndPaste

theorem diskAngularHomeo_symm_polar (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (r v : I) :
    ((diskAngularHomeo c hc0 hc1).symm (diskPolarMap (r, v))).1 =
      (r : ℝ) • Complex.exp (2 * Real.pi * Complex.I * plSplitInvFun c (v : ℝ)) := by
  obtain ⟨_, hmemi, _, hri⟩ := plSplit_props hc0 hc1
  let u : I := ⟨plSplitInvFun c (v : ℝ), hmemi v.1 v.2⟩
  have hfwd : diskAngularHomeo c hc0 hc1 (diskPolarMap (r, u)) = diskPolarMap (r, v) := by
    apply Subtype.ext
    rw [diskAngularHomeo_polar]
    change (r : ℝ) • Complex.exp (2 * Real.pi * Complex.I * plSplitFun c (plSplitInvFun c v.1)) =
      (r : ℝ) • Complex.exp (2 * Real.pi * Complex.I * (v : ℝ))
    rw [hri]
  have hinv := congrArg (diskAngularHomeo c hc0 hc1).symm hfwd
  rw [Homeomorph.symm_apply_apply] at hinv
  exact congrArg Subtype.val hinv.symm

private lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem abs_re_le_one_of_mem_closedBall {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    z.re ^ 2 ≤ 1 ∧ z.im ^ 2 ≤ 1 - z.re ^ 2 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    rw [← norm_sq_eq_re_im]; nlinarith [norm_nonneg z]
  exact ⟨by nlinarith [sq_nonneg z.im], by linarith⟩

private lemma upperHalf_re_im_bounds {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    0 ≤ (z.im + Real.sqrt (1 - z.re ^ 2)) / 2 ∧
      (z.im + Real.sqrt (1 - z.re ^ 2)) / 2 ≤ Real.sqrt (1 - z.re ^ 2) := by
  have ⟨hx, hy⟩ := abs_re_le_one_of_mem_closedBall hz
  have h1x : 0 ≤ 1 - z.re ^ 2 := sub_nonneg.mpr hx
  have habs : |z.im| ≤ Real.sqrt (1 - z.re ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hy
  rw [abs_le] at habs
  exact ⟨by linarith, by linarith⟩

/-- Continuous map collapsing the closed unit disk onto its closed upper half-disk, fixing the
upper semicircle pointwise and mapping the lower semicircle onto `[-1, 1]`. -/
@[expose] def diskToUpperHalf (z : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨⟨z.1.re, (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2⟩, by
    have ⟨hx, _⟩ := abs_re_le_one_of_mem_closedBall z.2
    have ⟨hlo, hhi⟩ := upperHalf_re_im_bounds z.2
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖(⟨z.1.re, (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2⟩ : ℂ)‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_re_im]
      have hsq_im : ((z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2) ^ 2 ≤ 1 - z.1.re ^ 2 := by
        have h1 : ((z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2) ^ 2 ≤
            (Real.sqrt (1 - z.1.re ^ 2)) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (sub_nonneg.mpr hx)] at h1
      linarith
    nlinarith [norm_nonneg (⟨z.1.re, (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2⟩ : ℂ)]⟩

/-- Continuous map collapsing the closed unit disk onto its closed lower half-disk, fixing the
lower semicircle pointwise and mapping the upper semicircle onto `[-1, 1]`. -/
@[expose] def diskToLowerHalf (z : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨⟨z.1.re, (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2⟩, by
    have ⟨hx, hy⟩ := abs_re_le_one_of_mem_closedBall z.2
    have habs : |z.1.im| ≤ Real.sqrt (1 - z.1.re ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hy
    rw [abs_le] at habs
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖(⟨z.1.re, (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2⟩ : ℂ)‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_re_im]
      have hsq_im : ((z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2) ^ 2 ≤ 1 - z.1.re ^ 2 := by
        have h1 : ((z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2) ^ 2 ≤
            (Real.sqrt (1 - z.1.re ^ 2)) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (sub_nonneg.mpr hx)] at h1
      linarith
    nlinarith [norm_nonneg (⟨z.1.re, (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2⟩ : ℂ)]⟩

theorem diskToLowerHalf_re (z : Metric.closedBall (0 : ℂ) 1) :
    (diskToLowerHalf z).1.re = z.1.re := rfl

theorem diskToLowerHalf_im (z : Metric.closedBall (0 : ℂ) 1) :
    (diskToLowerHalf z).1.im = (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2 := rfl

theorem continuous_diskToUpperHalf : Continuous diskToUpperHalf := by
  refine Continuous.subtype_mk ?_ _
  have hre : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦ z.1.re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
      (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2) := by
    have h1 : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦ z.1.im) :=
      Complex.continuous_im.comp continuous_subtype_val
    fun_prop
  exact (Complex.continuous_ofReal.comp hre |>.add
    ((Complex.continuous_ofReal.comp him).mul (continuous_const (y := Complex.I)))).congr fun z ↦ by
      apply Complex.ext <;> simp

theorem continuous_diskToLowerHalf : Continuous diskToLowerHalf := by
  refine Continuous.subtype_mk ?_ _
  have hre : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦ z.1.re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
      (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2) := by
    have h1 : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦ z.1.im) :=
      Complex.continuous_im.comp continuous_subtype_val
    fun_prop
  exact (Complex.continuous_ofReal.comp hre |>.add
    ((Complex.continuous_ofReal.comp him).mul (continuous_const (y := Complex.I)))).congr fun z ↦ by
      apply Complex.ext <;> simp

theorem diskToUpperHalf_injective : Function.Injective diskToUpperHalf := by
  intro a b h
  have hre : a.1.re = b.1.re := by
    simpa [diskToUpperHalf] using congrArg (fun w : Metric.closedBall (0 : ℂ) 1 ↦ w.1.re) h
  have him : (a.1.im + Real.sqrt (1 - a.1.re ^ 2)) / 2 =
      (b.1.im + Real.sqrt (1 - b.1.re ^ 2)) / 2 := by
    simpa [diskToUpperHalf] using congrArg (fun w : Metric.closedBall (0 : ℂ) 1 ↦ w.1.im) h
  rw [hre] at him
  exact Subtype.ext (Complex.ext hre (by linarith))

theorem diskToLowerHalf_injective : Function.Injective diskToLowerHalf := by
  intro a b h
  have hre : a.1.re = b.1.re := by
    simpa [diskToLowerHalf] using congrArg (fun w : Metric.closedBall (0 : ℂ) 1 ↦ w.1.re) h
  have him : (a.1.im - Real.sqrt (1 - a.1.re ^ 2)) / 2 =
      (b.1.im - Real.sqrt (1 - b.1.re ^ 2)) / 2 := by
    simpa [diskToLowerHalf] using congrArg (fun w : Metric.closedBall (0 : ℂ) 1 ↦ w.1.im) h
  rw [hre] at him
  exact Subtype.ext (Complex.ext hre (by linarith))

theorem diskToUpperHalf_im_nonneg (z : Metric.closedBall (0 : ℂ) 1) :
    0 ≤ (diskToUpperHalf z).1.im := (upperHalf_re_im_bounds z.2).1

theorem diskToLowerHalf_im_nonpos (z : Metric.closedBall (0 : ℂ) 1) :
    (diskToLowerHalf z).1.im ≤ 0 := by
  have ⟨_, hy⟩ := abs_re_le_one_of_mem_closedBall z.2
  have habs : |z.1.im| ≤ Real.sqrt (1 - z.1.re ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hy
  rw [abs_le] at habs
  change (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2 ≤ 0; linarith

theorem diskToUpperHalf_surj_of_nonneg {w : Metric.closedBall (0 : ℂ) 1}
    (hw : 0 ≤ w.1.im) : ∃ z, diskToUpperHalf z = w := by
  have ⟨hx, hy⟩ := abs_re_le_one_of_mem_closedBall w.2
  have hsq : w.1.im ≤ Real.sqrt (1 - w.1.re ^ 2) := by
    rw [← Real.sqrt_sq hw]; exact Real.sqrt_le_sqrt hy
  let z : ℂ := ⟨w.1.re, 2 * w.1.im - Real.sqrt (1 - w.1.re ^ 2)⟩
  have hz : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖z‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_re_im]
      have him2 : (2 * w.1.im - Real.sqrt (1 - w.1.re ^ 2)) ^ 2 ≤
          (Real.sqrt (1 - w.1.re ^ 2)) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (sub_nonneg.mpr hx)] at him2
      linarith
    nlinarith [norm_nonneg z]
  exact ⟨⟨z, hz⟩, Subtype.ext (Complex.ext rfl (by
    change (z.im + Real.sqrt (1 - z.re ^ 2)) / 2 = w.1.im; dsimp only [z]; ring))⟩

theorem diskToLowerHalf_surj_of_nonpos {w : Metric.closedBall (0 : ℂ) 1}
    (hw : w.1.im ≤ 0) : ∃ z, diskToLowerHalf z = w := by
  have ⟨hx, hy⟩ := abs_re_le_one_of_mem_closedBall w.2
  have hsq : -w.1.im ≤ Real.sqrt (1 - w.1.re ^ 2) := by
    rw [← Real.sqrt_sq (neg_nonneg.mpr hw)]; exact Real.sqrt_le_sqrt (by simpa using hy)
  let z : ℂ := ⟨w.1.re, 2 * w.1.im + Real.sqrt (1 - w.1.re ^ 2)⟩
  have hz : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖z‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_re_im]
      have him2 : (2 * w.1.im + Real.sqrt (1 - w.1.re ^ 2)) ^ 2 ≤
          (Real.sqrt (1 - w.1.re ^ 2)) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (sub_nonneg.mpr hx)] at him2
      linarith
    nlinarith [norm_nonneg z]
  exact ⟨⟨z, hz⟩, Subtype.ext (Complex.ext rfl (by
    change (z.im - Real.sqrt (1 - z.re ^ 2)) / 2 = w.1.im; dsimp only [z]; ring))⟩

theorem diskToUpperHalf_eq_self_of_upper {z : Metric.closedBall (0 : ℂ) 1}
    (hnorm : ‖z.1‖ = 1) (him : 0 ≤ z.1.im) : diskToUpperHalf z = z := by
  have hsq : 1 - z.1.re ^ 2 = z.1.im ^ 2 := by
    have := norm_sq_eq_re_im z.1; rw [hnorm, one_pow] at this; linarith
  refine Subtype.ext (Complex.ext rfl ?_)
  change (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2 = z.1.im
  rw [hsq, Real.sqrt_sq him]; ring

theorem diskToLowerHalf_eq_self_of_lower {z : Metric.closedBall (0 : ℂ) 1}
    (hnorm : ‖z.1‖ = 1) (him : z.1.im ≤ 0) : diskToLowerHalf z = z := by
  have hsq : 1 - z.1.re ^ 2 = (-z.1.im) ^ 2 := by
    have := norm_sq_eq_re_im z.1; rw [hnorm, one_pow] at this; linarith
  refine Subtype.ext (Complex.ext rfl ?_)
  change (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2 = z.1.im
  rw [hsq, Real.sqrt_sq (neg_nonneg.mpr him)]; ring

theorem diskToUpperHalf_eq_re_of_lower {z : Metric.closedBall (0 : ℂ) 1}
    (hnorm : ‖z.1‖ = 1) (him : z.1.im ≤ 0) :
    (diskToUpperHalf z).1 = (z.1.re : ℂ) := by
  have hsq : 1 - z.1.re ^ 2 = (-z.1.im) ^ 2 := by
    have := norm_sq_eq_re_im z.1; rw [hnorm, one_pow] at this; linarith
  apply Complex.ext
  · rfl
  · change (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2 = 0
    rw [hsq, Real.sqrt_sq (neg_nonneg.mpr him)]; ring

theorem diskToLowerHalf_eq_re_of_upper {z : Metric.closedBall (0 : ℂ) 1}
    (hnorm : ‖z.1‖ = 1) (him : 0 ≤ z.1.im) :
    (diskToLowerHalf z).1 = (z.1.re : ℂ) := by
  have hsq : 1 - z.1.re ^ 2 = z.1.im ^ 2 := by
    have := norm_sq_eq_re_im z.1; rw [hnorm, one_pow] at this; linarith
  apply Complex.ext
  · rfl
  · change (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2 = 0
    rw [hsq, Real.sqrt_sq him]; ring

private lemma diskToLowerHalf_eq_diskToUpperHalf_iff (z₁ z₂ : Metric.closedBall (0 : ℂ) 1) :
    diskToLowerHalf z₁ = diskToUpperHalf z₂ ↔
      ∃ t : I, z₁.1 = Complex.exp (Real.pi * Complex.I * (t : ℝ)) ∧
        z₂.1 = Complex.exp (Real.pi * Complex.I * (2 - (t : ℝ))) := by
  constructor
  · intro h
    have hre : z₁.1.re = z₂.1.re := by
      simpa [diskToLowerHalf, diskToUpperHalf] using
        congrArg (fun w : Metric.closedBall (0 : ℂ) 1 ↦ w.1.re) h
    have him_eq : (diskToLowerHalf z₁).1.im = (diskToUpperHalf z₂).1.im :=
      congrArg (fun w : Metric.closedBall (0 : ℂ) 1 ↦ w.1.im) h
    have hlo := diskToLowerHalf_im_nonpos z₁
    have hup := diskToUpperHalf_im_nonneg z₂
    have him1_0 : (diskToLowerHalf z₁).1.im = 0 := by linarith
    have him2_0 : (diskToUpperHalf z₂).1.im = 0 := by linarith
    have hz1_im : z₁.1.im = Real.sqrt (1 - z₁.1.re ^ 2) := by
      change (z₁.1.im - Real.sqrt (1 - z₁.1.re ^ 2)) / 2 = 0 at him1_0; linarith
    have hz2_im : z₂.1.im = -Real.sqrt (1 - z₁.1.re ^ 2) := by
      change (z₂.1.im + Real.sqrt (1 - z₂.1.re ^ 2)) / 2 = 0 at him2_0
      rw [← hre] at him2_0; linarith
    have ⟨hx1, _⟩ := abs_re_le_one_of_mem_closedBall z₁.2
    have hx_abs : z₁.1.re ∈ Set.Icc (-1 : ℝ) 1 := by
      have : |z₁.1.re| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact hx1
      exact abs_le.mp this
    let θ : ℝ := Real.arccos z₁.1.re
    have hθ_mem : θ / Real.pi ∈ I :=
      ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩
    refine ⟨⟨θ / Real.pi, hθ_mem⟩, ?_, ?_⟩
    · have harg : Real.pi * Complex.I * ((θ / Real.pi : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
      rw [harg]
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]; exact (Real.cos_arccos hx_abs.1 hx_abs.2).symm
      · rw [Complex.exp_ofReal_mul_I_im]; simp [θ, Real.sin_arccos, hz1_im]
    · have harg : Real.pi * Complex.I * (2 - ((θ / Real.pi : ℝ) : ℂ)) =
          ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
      rw [harg]
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, Real.cos_two_pi_sub, ← hre]
        exact (Real.cos_arccos hx_abs.1 hx_abs.2).symm
      · rw [Complex.exp_ofReal_mul_I_im, Real.sin_two_pi_sub]; simp [θ, Real.sin_arccos, hz2_im]
  · rintro ⟨t, hz1, hz2⟩
    have harg1 : Real.pi * Complex.I * (t : ℝ) = ((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have harg2 : Real.pi * Complex.I * (2 - (t : ℝ)) =
        ((2 * Real.pi - Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hn1 : ‖z₁.1‖ = 1 := by rw [hz1, harg1, Complex.norm_exp_ofReal_mul_I]
    have hn2 : ‖z₂.1‖ = 1 := by rw [hz2, harg2, Complex.norm_exp_ofReal_mul_I]
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (t : ℝ)) :=
      Real.sin_nonneg_of_mem_Icc ⟨by positivity [t.2.1], by nlinarith [Real.pi_pos, t.2.2]⟩
    have him1 : 0 ≤ z₁.1.im := by
      rw [hz1, harg1, Complex.exp_ofReal_mul_I_im]; exact hsin_nonneg
    have him2 : z₂.1.im ≤ 0 := by
      rw [hz2, harg2, Complex.exp_ofReal_mul_I_im, Real.sin_two_pi_sub]; linarith
    apply Subtype.ext
    rw [diskToLowerHalf_eq_re_of_upper hn1 him1, diskToUpperHalf_eq_re_of_lower hn2 him2]
    congr 1
    rw [hz1, hz2, harg1, harg2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_two_pi_sub]

/-- Quotient map gluing two closed unit disks (`n₁`-gon on `inl`, `n₂`-gon on `inr`) along
side `0` (with opposite orientation) into a single closed unit disk (`(n₁ + n₂ - 2)`-gon). -/
def diskGlueMap (n₁ n₂ : ℕ) (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) :
    Metric.closedBall (0 : ℂ) 1 ⊕ Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := by
  have _ : NeZero n₂ := ⟨by omega⟩
  have h1_0 : (0 : ℝ) < 1 / (n₁ : ℝ) := by positivity
  have h1_1 : (1 : ℝ) / (n₁ : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < n₁))
  have h2_0 : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) := by
    have : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h2_1 : ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : n₂ - 1 < n₂))
  have hc_0 : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) / ((n₁ + n₂ - 2 : ℕ) : ℝ) := by
    have hnum : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : (0 : ℝ) < ((n₁ + n₂ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hc_1 : ((n₂ - 1 : ℕ) : ℝ) / ((n₁ + n₂ - 2 : ℕ) : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr
      (by exact_mod_cast (by omega : n₂ - 1 < n₁ + n₂ - 2))
  let post := (diskAngularHomeo (((n₂ - 1 : ℕ) : ℝ) / ((n₁ + n₂ - 2 : ℕ) : ℝ)) hc_0 hc_1).symm
  exact fun x ↦ match x with
    | Sum.inl z => post (diskToLowerHalf (diskAngularHomeo (1 / (n₁ : ℝ)) h1_0 h1_1 z))
    | Sum.inr z => post (diskToUpperHalf
        (diskAngularHomeo (((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ)) h2_0 h2_1 (diskRotateHomeo n₂ 1 z)))

theorem diskGlueMap_isQuotientMap (n₁ n₂ : ℕ) (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) :
    Topology.IsQuotientMap (diskGlueMap n₁ n₂ hn₁ hn₂) := by
  have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have _ : NeZero n₂ := ⟨by omega⟩
  have h1_0 : (0 : ℝ) < 1 / (n₁ : ℝ) := by positivity
  have h1_1 : (1 : ℝ) / (n₁ : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < n₁))
  have h2_0 : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) := by
    have : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have h2_1 : ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : n₂ - 1 < n₂))
  have hc_0 : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) / ((n₁ + n₂ - 2 : ℕ) : ℝ) := by
    have hnum : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : (0 : ℝ) < ((n₁ + n₂ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hc_1 : ((n₂ - 1 : ℕ) : ℝ) / ((n₁ + n₂ - 2 : ℕ) : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr
      (by exact_mod_cast (by omega : n₂ - 1 < n₁ + n₂ - 2))
  refine Topology.IsQuotientMap.of_surjective_continuous ?_ ?_
  · intro y
    let w := diskAngularHomeo (((n₂ - 1 : ℕ) : ℝ) / ((n₁ + n₂ - 2 : ℕ) : ℝ)) hc_0 hc_1 y
    by_cases hw : 0 ≤ w.1.im
    · obtain ⟨u, hu⟩ := diskToUpperHalf_surj_of_nonneg hw
      let z := (diskRotateHomeo n₂ 1).symm
        ((diskAngularHomeo (((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ)) h2_0 h2_1).symm u)
      refine ⟨Sum.inr z, ?_⟩
      dsimp only [diskGlueMap]
      simp only [z, Homeomorph.apply_symm_apply, hu, w, Homeomorph.symm_apply_apply]
    · push Not at hw
      obtain ⟨u, hu⟩ := diskToLowerHalf_surj_of_nonpos hw.le
      let z := (diskAngularHomeo (1 / (n₁ : ℝ)) h1_0 h1_1).symm u
      refine ⟨Sum.inl z, ?_⟩
      dsimp only [diskGlueMap]
      simp only [z, Homeomorph.apply_symm_apply, hu, w, Homeomorph.symm_apply_apply]
  · unfold diskGlueMap
    refine continuous_sum_dom.mpr ⟨?_, ?_⟩
    · exact (Homeomorph.continuous _).comp
        (continuous_diskToLowerHalf.comp (Homeomorph.continuous _))
    · exact (Homeomorph.continuous _).comp (continuous_diskToUpperHalf.comp
        ((Homeomorph.continuous _).comp (Homeomorph.continuous _)))

theorem diskGlueMap_eq_iff (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (a b : Metric.closedBall (0 : ℂ) 1 ⊕ Metric.closedBall (0 : ℂ) 1) :
    diskGlueMap n₁ n₂ hn₁ hn₂ a = diskGlueMap n₁ n₂ hn₁ hn₂ b ↔
      a = b ∨
      (∃ (z₁ z₂ : Metric.closedBall (0 : ℂ) 1) (t : I),
        ((a = Sum.inl z₁ ∧ b = Sum.inr z₂) ∨ (a = Sum.inr z₂ ∧ b = Sum.inl z₁)) ∧
        z₁.1 = diskArc n₁ 0 t ∧ z₂.1 = diskArc n₂ 0 (unitInterval.symm t)) := by
  have h1_0 : (0 : ℝ) < 1 / (n₁ : ℝ) := by positivity
  have h1_1 : (1 : ℝ) / (n₁ : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < n₁))
  have h2_0 : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) := by
    have : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have h2_1 : ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : n₂ - 1 < n₂))
  have hn1R : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2R : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA1 : ∀ (z₁ : Metric.closedBall (0 : ℂ) 1) (t : I),
      (diskAngularHomeo (1 / (n₁ : ℝ)) h1_0 h1_1 z₁).1 =
          Complex.exp (Real.pi * Complex.I * (t : ℝ)) ↔
        z₁.1 = diskArc n₁ 0 t := by
    intro z₁ t
    have h1n : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₁)
    let u : I := ⟨(t : ℝ) / (n₁ : ℝ), div_nonneg t.2.1 hn1R.le,
      (div_le_one hn1R).mpr (by linarith [t.2.2])⟩
    have hval : (diskAngularHomeo (1 / (n₁ : ℝ)) h1_0 h1_1 (diskPolarMap (1, u))).1 =
        Complex.exp (Real.pi * Complex.I * (t : ℝ)) := by
      rw [diskAngularHomeo_polar]; simp only [Set.Icc.coe_one, one_smul]
      have hle : (u : ℝ) ≤ 1 / (n₁ : ℝ) := div_le_div_of_nonneg_right t.2.2 hn1R.le
      have hpl : plSplitFun (1 / (n₁ : ℝ)) (u : ℝ) = (t : ℝ) / 2 := by
        unfold plSplitFun; rw [ite_eq_left hle]; dsimp only [u]; field_simp [hn1R.ne']
      rw [hpl]; congr 1; push_cast; ring
    have hpol : (diskPolarMap (1, u)).1 = diskArc n₁ 0 t := by
      simp only [diskPolarMap, Set.Icc.coe_one, one_smul, u, diskArc, Fin.val_zero, Nat.cast_zero]
      congr 1; push_cast; ring
    constructor
    · intro h
      have heq : diskAngularHomeo (1 / (n₁ : ℝ)) h1_0 h1_1 z₁ =
          diskAngularHomeo (1 / (n₁ : ℝ)) h1_0 h1_1 (diskPolarMap (1, u)) :=
        Subtype.ext (h.trans hval.symm)
      rw [(diskAngularHomeo _ _ _).injective heq, hpol]
    · intro h
      have heq : z₁ = diskPolarMap (1, u) := Subtype.ext (h.trans hpol.symm)
      rw [heq, hval]
  have hA2 : ∀ (z₂ : Metric.closedBall (0 : ℂ) 1) (t : I),
      (diskAngularHomeo (((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ)) h2_0 h2_1 (diskRotateHomeo n₂ 1 z₂)).1 =
          Complex.exp (Real.pi * Complex.I * (2 - (t : ℝ))) ↔
        z₂.1 = diskArc n₂ 0 (unitInterval.symm t) := by
    intro z₂ t
    let s : ℝ := ((n₂ - 1 : ℕ) : ℝ) + (1 - (t : ℝ))
    have hn2_sub : ((n₂ - 1 : ℕ) : ℝ) + 1 = (n₂ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n₂)
    let u : I := ⟨s / (n₂ : ℝ),
      div_nonneg (add_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr t.2.2)) hn2R.le,
      (div_le_one hn2R).mpr (by dsimp only [s]; linarith [t.2.1])⟩
    have hval : (diskAngularHomeo (((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ)) h2_0 h2_1
        (diskPolarMap (1, u))).1 = Complex.exp (Real.pi * Complex.I * (2 - (t : ℝ))) := by
      rw [diskAngularHomeo_polar]; simp only [Set.Icc.coe_one, one_smul]
      have hpl : plSplitFun (((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ)) (u : ℝ) = 1 - (t : ℝ) / 2 := by
        unfold plSplitFun; split_ifs with hle
        · have ht1 : (t : ℝ) = 1 := by
            have := (div_le_div_iff_of_pos_right hn2R).mp hle
            dsimp only [u, s] at this; linarith [t.2.2]
          have hu_eq : (u : ℝ) = ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) := by
            dsimp only [u, s]; rw [ht1]; ring
          have hnum_ne : ((n₂ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [hu_eq, ht1]; field_simp [hn2R.ne', hnum_ne]; ring
        · have h1c : 1 - ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) = 1 / (n₂ : ℝ) := by
            field_simp [hn2R.ne']; linarith
          rw [h1c]; dsimp only [u, s]; field_simp [hn2R.ne']; ring
      rw [hpl]; congr 1; push_cast; ring
    let klast : Fin n₂ := ⟨n₂ - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
    have hk_add : klast + 1 = 0 := Fin.ext <| by
      rw [fin_add_one_val hn₂, ite_eq_right (by dsimp [klast]; omega), Fin.val_zero]
    have hpol : (diskPolarMap (1, u)).1 = diskArc n₂ klast (unitInterval.symm t) := by
      simp only [diskPolarMap, Set.Icc.coe_one, one_smul, u, s, diskArc, klast,
        unitInterval.coe_symm_eq]
      congr 1; push_cast; ring
    have hrot : diskRotateHomeo n₂ 1
        ⟨diskArc n₂ 0 (unitInterval.symm t), diskArc_mem_closedBall n₂ _ _⟩ =
        diskPolarMap (1, u) := by
      apply Subtype.ext; rw [hpol, ← hk_add]
      exact diskRotateHomeo_diskArc n₂ 1 klast (unitInterval.symm t)
    constructor
    · intro h
      have heq : diskRotateHomeo n₂ 1 z₂ = diskPolarMap (1, u) :=
        (diskAngularHomeo _ _ _).injective (Subtype.ext (h.trans hval.symm))
      have heq2 := (diskRotateHomeo n₂ 1).injective (heq.trans hrot.symm)
      exact congrArg Subtype.val heq2
    · intro h
      have hz2 : z₂ = ⟨diskArc n₂ 0 (unitInterval.symm t), diskArc_mem_closedBall n₂ _ _⟩ :=
        Subtype.ext h
      rw [hz2, hrot, hval]
  cases a with
  | inl z₁ =>
    cases b with
    | inl z₂ =>
      simp only [Sum.inl.injEq, reduceCtorEq, false_and, and_false, or_self, exists_false, or_false]
      unfold diskGlueMap
      exact ⟨fun h ↦ (diskAngularHomeo _ _ _).injective
        (diskToLowerHalf_injective ((diskAngularHomeo _ _ _).symm.injective h)), fun h ↦ h ▸ rfl⟩
    | inr z₂ =>
      have hne : Sum.inl z₁ ≠ Sum.inr z₂ := Sum.inl_ne_inr
      simp only [hne, false_or]
      unfold diskGlueMap
      rw [(diskAngularHomeo _ _ _).symm.injective.eq_iff, diskToLowerHalf_eq_diskToUpperHalf_iff]
      constructor
      · rintro ⟨t, h1, h2⟩
        exact ⟨z₁, z₂, t, Or.inl ⟨rfl, rfl⟩, (hA1 z₁ t).mp h1, (hA2 z₂ t).mp h2⟩
      · rintro ⟨w₁, w₂, t, (⟨h1, h2⟩ | ⟨h1, _⟩), ha, hb⟩
        · cases h1; cases h2
          exact ⟨t, (hA1 z₁ t).mpr ha, (hA2 z₂ t).mpr hb⟩
        · cases h1
  | inr z₁ =>
    cases b with
    | inl z₂ =>
      have hne : Sum.inr z₁ ≠ Sum.inl z₂ := Sum.inr_ne_inl
      simp only [hne, false_or]
      unfold diskGlueMap
      rw [(diskAngularHomeo _ _ _).symm.injective.eq_iff, eq_comm,
        diskToLowerHalf_eq_diskToUpperHalf_iff]
      constructor
      · rintro ⟨t, h1, h2⟩
        exact ⟨z₂, z₁, t, Or.inr ⟨rfl, rfl⟩, (hA1 z₂ t).mp h1, (hA2 z₁ t).mp h2⟩
      · rintro ⟨w₁, w₂, t, (⟨h1, _⟩ | ⟨h1, h2⟩), ha, hb⟩
        · cases h1
        · cases h1; cases h2
          exact ⟨t, (hA1 z₂ t).mpr ha, (hA2 z₁ t).mpr hb⟩
    | inr z₂ =>
      simp only [Sum.inr.injEq, reduceCtorEq, false_and, and_false, or_self, exists_false, or_false]
      unfold diskGlueMap
      exact ⟨fun h ↦ (diskRotateHomeo n₂ 1).injective ((diskAngularHomeo _ _ _).injective
        (diskToUpperHalf_injective ((diskAngularHomeo _ _ _).symm.injective h))), fun h ↦ h ▸ rfl⟩

theorem diskGlueMap_inr_arc (n₁ n₂ : ℕ) (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (j : Fin (n₂ - 1)) (t : I) :
    (diskGlueMap n₁ n₂ hn₁ hn₂
      (Sum.inr ⟨diskArc n₂ ⟨j.val + 1, by omega⟩ t, diskArc_mem_closedBall n₂ _ t⟩)).1 =
      diskArc (n₁ + n₂ - 2) ⟨j.val, by omega⟩ t := by
  have _ : NeZero n₂ := ⟨by omega⟩
  have hn2R : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2mR : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNR : (0 : ℝ) < ((n₁ + n₂ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_0 : (0 : ℝ) < ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) := by positivity
  have h2_1 : ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) < 1 :=
    (div_lt_one hn2R).mpr (by exact_mod_cast (by omega : n₂ - 1 < n₂))
  dsimp only [diskGlueMap]
  have hj1_le : (j.val : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ n₂)
  let u : I := ⟨((j.val : ℝ) + (t : ℝ)) / (n₂ : ℝ),
    div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) hn2R.le,
    (div_le_one hn2R).mpr (by linarith [t.2.2])⟩
  have hrot : diskRotateHomeo n₂ 1
      ⟨diskArc n₂ ⟨j.val + 1, by omega⟩ t, diskArc_mem_closedBall n₂ _ t⟩ =
      diskPolarMap (1, u) := by
    apply Subtype.ext
    have hjlt : j.val + 1 < n₂ := by have := j.isLt; omega
    have hidx : (⟨j.val, by omega⟩ : Fin n₂) + 1 = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (by rw [fin_add_one_val hn₂, ite_eq_left hjlt])
    rw [← hidx, diskRotateHomeo_diskArc]
    simp only [diskPolarMap, Set.Icc.coe_one, one_smul, u, diskArc]; congr 1; push_cast; ring
  rw [hrot]
  let v : I := ⟨((j.val : ℝ) + (t : ℝ)) / (2 * ((n₂ - 1 : ℕ) : ℝ)),
    div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) (by positivity),
    (div_le_one (by positivity)).mpr (by
      have hj : (j.val : ℝ) + 1 ≤ ((n₂ - 1 : ℕ) : ℝ) := by exact_mod_cast j.2
      linarith [t.2.2])⟩
  have h_ang : diskAngularHomeo (((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ)) h2_0 h2_1 (diskPolarMap (1, u)) =
      diskPolarMap (1, v) := by
    apply Subtype.ext; rw [diskAngularHomeo_polar]
    simp only [diskPolarMap, Set.Icc.coe_one, one_smul]
    have hj_le : (j.val : ℝ) + 1 ≤ ((n₂ - 1 : ℕ) : ℝ) := by exact_mod_cast j.2
    have hle : (u : ℝ) ≤ ((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [t.2.2]) hn2R.le
    have hpl : plSplitFun (((n₂ - 1 : ℕ) : ℝ) / (n₂ : ℝ)) (u : ℝ) = (v : ℝ) := by
      unfold plSplitFun; rw [ite_eq_left hle]; dsimp only [u, v]; field_simp [hn2R.ne', hn2mR.ne']
    rw [hpl]
  rw [h_ang]
  have hv_le_half : (v : ℝ) ≤ 1 / 2 := by
    dsimp only [v]; rw [div_le_iff₀ (by positivity)]
    have : (j.val : ℝ) + 1 ≤ ((n₂ - 1 : ℕ) : ℝ) := by exact_mod_cast j.2
    linarith [t.2.2]
  have hup : diskToUpperHalf (diskPolarMap (1, v)) = diskPolarMap (1, v) := by
    refine diskToUpperHalf_eq_self_of_upper ?_ ?_
    · simp only [diskPolarMap, Set.Icc.coe_one, one_smul, norm_exp_two_pi_I_mul]
    · simp only [diskPolarMap, Set.Icc.coe_one, one_smul]
      have harg : 2 * ↑Real.pi * Complex.I * ((v : ℝ) : ℂ) =
          ((2 * Real.pi * (v : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_mem_Icc ⟨by positivity [v.2.1], by nlinarith [Real.pi_pos]⟩
  rw [hup, diskAngularHomeo_symm_polar]
  simp only [Set.Icc.coe_one, one_smul, diskArc]
  have hinv : plSplitInvFun (((n₂ - 1 : ℕ) : ℝ) / ((n₁ + n₂ - 2 : ℕ) : ℝ)) (v : ℝ) =
      ((j.val : ℝ) + (t : ℝ)) / ((n₁ + n₂ - 2 : ℕ) : ℝ) := by
    unfold plSplitInvFun; rw [ite_eq_left hv_le_half]; dsimp only [v]
    field_simp [hn2mR.ne', hNR.ne']
  rw [hinv]; congr 1; push_cast; ring

theorem diskGlueMap_inl_arc (n₁ n₂ : ℕ) (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (j : Fin (n₁ - 1)) (t : I) :
    (diskGlueMap n₁ n₂ hn₁ hn₂
      (Sum.inl ⟨diskArc n₁ ⟨j.val + 1, by omega⟩ t, diskArc_mem_closedBall n₁ _ t⟩)).1 =
      diskArc (n₁ + n₂ - 2) ⟨(n₂ - 1) + j.val, by omega⟩ t := by
  have hn1R : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1mR : (0 : ℝ) < ((n₁ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNR : (0 : ℝ) < ((n₁ + n₂ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_0 : (0 : ℝ) < 1 / (n₁ : ℝ) := by positivity
  have h1_1 : (1 : ℝ) / (n₁ : ℝ) < 1 :=
    (div_lt_one hn1R).mpr (by exact_mod_cast (by omega : 1 < n₁))
  have hN_sum : ((n₁ - 1 : ℕ) : ℝ) + ((n₂ - 1 : ℕ) : ℝ) = ((n₁ + n₂ - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (n₁ - 1) + (n₂ - 1) = n₁ + n₂ - 2)
  have hn1_sub : ((n₁ - 1 : ℕ) : ℝ) + 1 = (n₁ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n₁)
  dsimp only [diskGlueMap]
  have hj1_le : ((j.val + 1 : ℕ) : ℝ) + 1 ≤ (n₁ : ℝ) := by
    exact_mod_cast (by omega : j.val + 1 + 1 ≤ n₁)
  let u : I := ⟨(((j.val + 1 : ℕ) : ℝ) + (t : ℝ)) / (n₁ : ℝ),
    div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) hn1R.le,
    (div_le_one hn1R).mpr (by linarith [t.2.2])⟩
  have hpol : (⟨diskArc n₁ ⟨j.val + 1, by omega⟩ t, diskArc_mem_closedBall n₁ _ t⟩ :
      Metric.closedBall (0 : ℂ) 1) = diskPolarMap (1, u) := by
    apply Subtype.ext; simp only [diskPolarMap, Set.Icc.coe_one, one_smul, u, diskArc]
    congr 1; push_cast; ring
  rw [hpol]
  let v : I := ⟨1 / 2 + ((j.val : ℝ) + (t : ℝ)) / (2 * ((n₁ - 1 : ℕ) : ℝ)),
    by have : 0 ≤ ((j.val : ℝ) + (t : ℝ)) / (2 * ((n₁ - 1 : ℕ) : ℝ)) :=
         div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) (by positivity)
       linarith,
    by have hj : (j.val : ℝ) + 1 ≤ ((n₁ - 1 : ℕ) : ℝ) := by exact_mod_cast j.2
       have hle : ((j.val : ℝ) + (t : ℝ)) / (2 * ((n₁ - 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
         (div_le_iff₀ (by positivity)).mpr (by linarith [t.2.2])
       linarith⟩
  have h_ang : diskAngularHomeo (1 / (n₁ : ℝ)) h1_0 h1_1 (diskPolarMap (1, u)) =
      diskPolarMap (1, v) := by
    apply Subtype.ext; rw [diskAngularHomeo_polar]
    simp only [diskPolarMap, Set.Icc.coe_one, one_smul]
    have hpl : plSplitFun (1 / (n₁ : ℝ)) (u : ℝ) = (v : ℝ) := by
      unfold plSplitFun; split_ifs with hle
      · have hjt0 : (j.val : ℝ) + (t : ℝ) = 0 := by
          have := (div_le_div_iff_of_pos_right hn1R).mp hle
          push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) j.val, t.2.1]
        have hu_eq : (u : ℝ) = 1 / (n₁ : ℝ) := by
          dsimp only [u]; push_cast; rw [show (j.val : ℝ) + 1 + (t : ℝ) = 1 by linarith]
        dsimp only [v]; rw [hu_eq, hjt0, zero_div, add_zero]; field_simp [hn1R.ne']
      · have h1c : 1 - 1 / (n₁ : ℝ) = ((n₁ - 1 : ℕ) : ℝ) / (n₁ : ℝ) := by
          field_simp [hn1R.ne']; linarith
        rw [h1c]; dsimp only [u, v]; push_cast; field_simp [hn1R.ne', hn1mR.ne']; ring
    rw [hpl]
  rw [h_ang]
  have hv_ge_half : 1 / 2 ≤ (v : ℝ) := by
    dsimp only [v]
    have : 0 ≤ ((j.val : ℝ) + (t : ℝ)) / (2 * ((n₁ - 1 : ℕ) : ℝ)) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) (by positivity)
    linarith
  have hlo : diskToLowerHalf (diskPolarMap (1, v)) = diskPolarMap (1, v) := by
    refine diskToLowerHalf_eq_self_of_lower ?_ ?_
    · simp only [diskPolarMap, Set.Icc.coe_one, one_smul, norm_exp_two_pi_I_mul]
    · simp only [diskPolarMap, Set.Icc.coe_one, one_smul]
      have harg : 2 * ↑Real.pi * Complex.I * ((v : ℝ) : ℂ) =
          ((2 * Real.pi * (v : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_im]
      have hsub : Real.sin (2 * Real.pi * (v : ℝ)) =
          -Real.sin (2 * Real.pi - 2 * Real.pi * (v : ℝ)) := by
        rw [Real.sin_two_pi_sub, neg_neg]
      rw [hsub]
      have hnn : 0 ≤ Real.sin (2 * Real.pi - 2 * Real.pi * (v : ℝ)) :=
        Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, v.2.2], by nlinarith [Real.pi_pos]⟩
      linarith
  rw [hlo, diskAngularHomeo_symm_polar]
  simp only [Set.Icc.coe_one, one_smul, diskArc]
  have hinv : plSplitInvFun (((n₂ - 1 : ℕ) : ℝ) / ((n₁ + n₂ - 2 : ℕ) : ℝ)) (v : ℝ) =
      ((((n₂ - 1) + j.val : ℕ) : ℝ) + (t : ℝ)) / ((n₁ + n₂ - 2 : ℕ) : ℝ) := by
    unfold plSplitInvFun; split_ifs with hle
    · have hv_eq : (v : ℝ) = 1 / 2 := le_antisymm hle hv_ge_half
      have hjt0 : (j.val : ℝ) + (t : ℝ) = 0 := by
        dsimp only [v] at hv_eq
        have h0 : ((j.val : ℝ) + (t : ℝ)) / (2 * ((n₁ - 1 : ℕ) : ℝ)) = 0 := by linarith
        exact (div_eq_zero_iff.mp h0).resolve_right (by positivity)
      rw [hv_eq]; push_cast
      have hsum : ((n₂ - 1 : ℕ) : ℝ) + (j.val : ℝ) + (t : ℝ) = ((n₂ - 1 : ℕ) : ℝ) := by linarith
      rw [hsum]; field_simp [hNR.ne']
    · have h1c : 1 - ((n₂ - 1 : ℕ) : ℝ) / ((n₁ + n₂ - 2 : ℕ) : ℝ) =
          ((n₁ - 1 : ℕ) : ℝ) / ((n₁ + n₂ - 2 : ℕ) : ℝ) := by field_simp [hNR.ne']; linarith
      rw [h1c]; dsimp only [v]; push_cast; field_simp [hn1mR.ne', hNR.ne']; ring
  rw [hinv]; congr 1; push_cast; ring

end CutAndPaste

end TopologicalSpace
