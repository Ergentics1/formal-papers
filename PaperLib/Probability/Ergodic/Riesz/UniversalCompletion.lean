module

public import PaperLib.Probability.Ergodic.Riesz.OrthPartition
public import PaperLib.Algebra.VectorLattice.FAlgebra
public import PaperLib.Algebra.VectorLattice.OrderIdealAlgebra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Completion $E^u$ of a Dedekind Complete Vector Lattice

This module constructs the universal completion $E^u$ (`VectorLattice.UniversalCompletion`) of a
Dedekind complete real vector lattice $E$ with nonnegative element $e \ge 0$ via orthogonal
partitions of unity (`VectorLattice.OrthPartition`), and equips $E^u$ with its canonical unital
commutative $f$-algebra structure with weak order unit $1$.

## Main declarations

- `VectorLattice.PreUniversalElem`, `VectorLattice.PreUniversalElem.Rel`,
  `VectorLattice.PreUniversalElem.setoid`, `VectorLattice.UniversalCompletion`,
  `VectorLattice.UniversalCompletion.mk`, `VectorLattice.UniversalCompletion.mk_sound`,
  `VectorLattice.UniversalCompletion.mk_eq_mk_iff`, `VectorLattice.UniversalCompletion.exists_rep`,
  `VectorLattice.UniversalCompletion.exists_common_rep₂`,
  `VectorLattice.UniversalCompletion.exists_common_rep₃`,
  `VectorLattice.UniversalCompletion.le_mk_iff`,
  `VectorLattice.UniversalCompletion.zero_eq_mk_on`,
  `VectorLattice.UniversalCompletion.one_eq_mk_on`, `VectorLattice.UniversalCompletion.add_mk`,
  `VectorLattice.UniversalCompletion.sup_mk`, `VectorLattice.UniversalCompletion.inf_mk`,
  `VectorLattice.UniversalCompletion.mul_mk`
- `VectorLattice.instLatticeUniversalCompletion`, `VectorLattice.instCommRingUniversalCompletion`,
  `VectorLattice.instAlgebraRealUniversalCompletion`,
  `VectorLattice.instIsFAlgebraUniversalCompletion`,
  `VectorLattice.instIsWeakOrderUnitOneUniversalCompletion`
-/

public section

namespace VectorLattice

open PaperLib.VectorLattice

section Helpers

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

omit [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma disjoint_of_le_of_nonneg {a b a' b' : E} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : a ≤ a') (hbb : b ≤ b') (hd : Disjoint a' b') : Disjoint a b :=
  disjoint_of_abs_le_left (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans haa)])
    (disjoint_of_abs_le_right (by rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hbb)]) hd)

omit [IsDedekindComplete E] in
private lemma disjoint_of_mem_principalBand {a b y : E} (hy : y ∈ principalBand a)
    (hab : Disjoint a b) : Disjoint y b :=
  ((principalBand_le_iff (isBand_disjointComplementSubmodule {b})).mpr
    fun _ hz ↦ Set.mem_singleton_iff.mp hz ▸ hab) hy b (Set.mem_singleton b)

omit [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma isFragment_inf_left {e u v : E} (he : 0 ≤ e)
    (hu : IsFragment u e) (hv : IsFragment v e) : IsFragment (u ⊓ v) u :=
  ((hu.inf_mem he hv).le_iff_isFragment_of_nonneg he hu).mp inf_le_left

omit [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma isFragment_inf_right {e u v : E} (he : 0 ≤ e)
    (hu : IsFragment u e) (hv : IsFragment v e) : IsFragment (u ⊓ v) v :=
  ((hu.inf_mem he hv).le_iff_isFragment_of_nonneg he hv).mp inf_le_right

private abbrev posMem {p a : E} (ha : a ∈ principalOrderIdeal p) :
    a⁺ ∈ principalOrderIdeal p :=
  (principalOrderIdeal p).posPart_mem ha

private abbrev negMem {p a : E} (ha : a ∈ principalOrderIdeal p) :
    a⁻ ∈ principalOrderIdeal p :=
  (principalOrderIdeal p).negPart_mem ha

private lemma idealPosMul_inf_eq_zero {p x y z : E} (hp : 0 ≤ p) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hz0 : 0 ≤ z) (hxI : x ∈ principalOrderIdeal p) (hzI : z ∈ principalOrderIdeal p)
    (hxy : x ⊓ y = 0) :
    (idealPosMul p z x) ⊓ y = 0 := by
  obtain ⟨r, hr, hzr⟩ := (mem_principalOrderIdeal_iff_of_nonneg hp).mp hzI
  rw [abs_of_nonneg hz0] at hzr
  have hle := idealPosMul_le_smul_left hp hx0 hxI hz0 hr hzr
  rw [idealPosMul_comm hp hx0 hz0 hxI hzI] at hle
  exact (disjoint_iff_of_nonneg (idealPosMul_nonneg hp hzI hx0) hy0).mp
    (disjoint_of_abs_le_left
      (by rwa [abs_of_nonneg (idealPosMul_nonneg hp hzI hx0), abs_of_nonneg (smul_nonneg hr hx0)])
      (disjoint_smul_left r ((disjoint_iff_of_nonneg hx0 hy0).mpr hxy)))

private abbrev idealMul_of_nonneg {p a b : E} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haI : a ∈ principalOrderIdeal p) (hbI : b ∈ principalOrderIdeal p) :
    idealMul p a b = idealPosMul p a b :=
  idealMul_eq_idealPosMul_of_nonneg hp ha hb haI hbI

private lemma principalBandProj_idealMul_of_isFragment {x u a b : E} (hx : 0 ≤ x)
    (hu : IsFragment u x) (haI : a ∈ principalOrderIdeal x) (hbI : b ∈ principalOrderIdeal x) :
    principalBandProj u (idealMul x a b) =
      idealMul u (principalBandProj u a) (principalBandProj u b) := by
  rw [idealMul_def, idealMul_def]
  rw [map_add, map_sub, map_sub,
    principalBandProj_idealPosMul_of_isFragment hx hu (posPart_nonneg a) (posPart_nonneg b)
      (posMem haI) (posMem hbI),
    principalBandProj_idealPosMul_of_isFragment hx hu (posPart_nonneg a) (negPart_nonneg b)
      (posMem haI) (negMem hbI),
    principalBandProj_idealPosMul_of_isFragment hx hu (negPart_nonneg a) (posPart_nonneg b)
      (negMem haI) (posMem hbI),
    principalBandProj_idealPosMul_of_isFragment hx hu (negPart_nonneg a) (negPart_nonneg b)
      (negMem haI) (negMem hbI),
    (isLatticeHom_principalBandProj u).map_posPart, (isLatticeHom_principalBandProj u).map_negPart,
    (isLatticeHom_principalBandProj u).map_posPart, (isLatticeHom_principalBandProj u).map_negPart]

end Helpers

/-! ### Section 1: Universal Completion $E^u$ -/

section UniversalCompletionDef

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- A pre-element of the universal completion of `(E, e)`: an orthogonal partition `part` of `e`
equipped with local sections `val p ∈ principalOrderIdeal p` for `p ∈ part.carrier`. -/
structure PreUniversalElem (e : E) (he : 0 ≤ e) where
  /-- Orthogonal partition of `e`. -/
  part : OrthPartition e
  /-- Section values indexed by elements of `part.carrier`. -/
  val : E → E
  /-- Each section value `val p` lies in `principalOrderIdeal p`. -/
  mem : ∀ p ∈ part.carrier, val p ∈ principalOrderIdeal p

namespace PreUniversalElem

variable {e : E} {he : 0 ≤ e}

/-- Common-refinement compatibility relation on `PreUniversalElem e he`. -/
@[expose] def Rel (a b : PreUniversalElem e he) : Prop :=
  ∀ p ∈ a.part.carrier, ∀ q ∈ b.part.carrier,
    principalBandProj q (a.val p) = principalBandProj p (b.val q)

theorem Rel.refl (a : PreUniversalElem e he) : Rel a a := by
  intro p hp q hq
  by_cases hpq : p = q
  · subst hpq; rfl
  · rw [principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal
        (a.part.pairwiseDisjoint hq hp (Ne.symm hpq)) (a.mem p hp),
      principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal
        (a.part.pairwiseDisjoint hp hq hpq) (a.mem q hq)]

theorem Rel.symm {a b : PreUniversalElem e he} (h : Rel a b) : Rel b a :=
  fun p hp q hq ↦ (h q hq p hp).symm

theorem Rel.trans {a b c : PreUniversalElem e he} (hab : Rel a b) (hbc : Rel b c) : Rel a c := by
  intro p hp r hr
  have hp_f := a.part.isFragment p hp; have hr_f := c.part.isFragment r hr
  have hpr_f := hp_f.inf_mem he hr_f
  have hpr0 : 0 ≤ p ⊓ r := (hpr_f.nonneg_of_nonneg he).1
  have hlhs : principalBandProj r (a.val p) = principalBandProj (p ⊓ r) (a.val p) := by
    have hself_p :=
      principalBandProj_eq_self_of_mem_principalOrderIdeal (a.part.nonneg he hp) (a.mem p hp)
    rw [← hself_p, principalBandProj_principalBandProj he hr_f hp_f, inf_comm, hself_p]
  have hrhs : principalBandProj p (c.val r) = principalBandProj (p ⊓ r) (c.val r) := by
    have hself_r :=
      principalBandProj_eq_self_of_mem_principalOrderIdeal (c.part.nonneg he hr) (c.mem r hr)
    rw [← hself_r, principalBandProj_principalBandProj he hp_f hr_f, hself_r]
  let Qb : OrthPartition (p ⊓ r) :=
    { carrier := ((p ⊓ r) ⊓ ·) '' b.part.carrier
      nonempty := b.part.nonempty.image _
      isFragment := by
        rintro _ ⟨q, hq, rfl⟩; exact isFragment_inf_left he hpr_f (b.part.isFragment q hq)
      pairwiseDisjoint := by
        rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hne
        exact disjoint_of_le_of_nonneg (le_inf hpr0 (b.part.nonneg he hq₁))
          (le_inf hpr0 (b.part.nonneg he hq₂)) inf_le_right inf_le_right
          (b.part.pairwiseDisjoint hq₁ hq₂ fun h ↦ hne (by rw [h]))
      isLUB_carrier := by
        have hlub := isLUB_image_inf_left b.part.isLUB_carrier (p ⊓ r)
        rwa [inf_eq_left.mpr (hpr_f.nonneg_of_nonneg he).2] at hlub }
  have hproj_eq : principalBandProj (p ⊓ r) (principalBandProj r (a.val p)) =
      principalBandProj (p ⊓ r) (principalBandProj p (c.val r)) := by
    refine principalBandProj_eq_of_orthPartition_eq hpr0 Qb ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq_f := b.part.isFragment q hq
    have h1 : principalBandProj ((p ⊓ r) ⊓ q) (principalBandProj r (a.val p)) =
        principalBandProj (p ⊓ r) (principalBandProj q (a.val p)) := by
      rw [principalBandProj_principalBandProj he (hpr_f.inf_mem he hq_f) hr_f,
        principalBandProj_principalBandProj he hpr_f hq_f,
        inf_of_le_left (inf_le_of_left_le inf_le_right)]
    have h2 : principalBandProj ((p ⊓ r) ⊓ q) (principalBandProj p (c.val r)) =
        principalBandProj (p ⊓ r) (principalBandProj q (c.val r)) := by
      rw [principalBandProj_principalBandProj he (hpr_f.inf_mem he hq_f) hp_f,
        principalBandProj_principalBandProj he hpr_f hq_f,
        inf_of_le_left (inf_le_of_left_le inf_le_left)]
    have hmid : principalBandProj (p ⊓ r) (principalBandProj p (b.val q)) =
        principalBandProj (p ⊓ r) (principalBandProj r (b.val q)) := by
      rw [principalBandProj_inf_left he hp_f hr_f, principalBandProj_inf_right he hp_f hr_f]
    rw [h1, hab p hp q hq, hmid, hbc q hq r hr, ← h2]
  have hlhs_mem : principalBandProj (p ⊓ r) (a.val p) ∈ principalOrderIdeal (p ⊓ r) :=
    hlhs ▸ principalBandProj_mem_principalOrderIdeal (isFragment_inf_left he hp_f hr_f) (a.mem p hp)
  have hrhs_mem : principalBandProj (p ⊓ r) (c.val r) ∈ principalOrderIdeal (p ⊓ r) :=
    hrhs ▸ principalBandProj_mem_principalOrderIdeal
      (isFragment_inf_right he hp_f hr_f) (c.mem r hr)
  rw [hlhs, hrhs] at hproj_eq
  rw [hlhs, hrhs, ← principalBandProj_eq_self_of_mem_principalOrderIdeal hpr0 hlhs_mem,
    ← principalBandProj_eq_self_of_mem_principalOrderIdeal hpr0 hrhs_mem, hproj_eq]

/-- Setoid of common-refinement equivalence on `PreUniversalElem e he`. -/
def setoid (e : E) (he : 0 ≤ e) : Setoid (PreUniversalElem e he) where
  r := Rel
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

end PreUniversalElem

/-- The *universal completion* $E^u$ of `(E, e)` (`0 ≤ e`), constructed as the quotient of
`PreUniversalElem e he` under common-refinement compatibility. -/
def UniversalCompletion (e : E) (he : 0 ≤ e) : Type _ :=
  Quotient (PreUniversalElem.setoid e he)

end UniversalCompletionDef

/-! ### Section 2: Algebraic, Lattice, and $f$-Algebra Structure on $E^u$ -/

section UniversalCompletionInstances

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}

/-- Canonical quotient map `PreUniversalElem e he → UniversalCompletion e he`. -/
def UniversalCompletion.mk (a : PreUniversalElem e he) : UniversalCompletion e he :=
  Quotient.mk _ a

/-- Quotient soundness for `UniversalCompletion.mk`. -/
theorem UniversalCompletion.mk_sound {a b : PreUniversalElem e he} (h : PreUniversalElem.Rel a b) :
    (UniversalCompletion.mk a : UniversalCompletion e he) = UniversalCompletion.mk b :=
  Quotient.sound h

/-- Every element of `UniversalCompletion e he` is represented by some `PreUniversalElem e he`. -/
theorem UniversalCompletion.exists_rep (x : UniversalCompletion e he) :
    ∃ a : PreUniversalElem e he, UniversalCompletion.mk a = x :=
  Quotient.exists_rep x

private abbrev mkU (a : PreUniversalElem e he) : UniversalCompletion e he :=
  UniversalCompletion.mk a

private noncomputable def pickLeft (a b : PreUniversalElem e he) (r : E) : E := by
  classical
  exact if h : ∃ p ∈ a.part.carrier, ∃ q ∈ b.part.carrier, r = p ⊓ q then
    principalBandProj r (a.val h.choose)
  else 0

private noncomputable def pickRight (a b : PreUniversalElem e he) (r : E) : E := by
  classical
  exact if h : ∃ p ∈ a.part.carrier, ∃ q ∈ b.part.carrier, r = p ⊓ q then
    principalBandProj r (b.val h.choose_spec.2.choose)
  else 0

private lemma pickLeft_inf {a b : PreUniversalElem e he} {p q : E}
    (hp : p ∈ a.part.carrier) (hq : q ∈ b.part.carrier) :
    pickLeft a b (p ⊓ q) = principalBandProj (p ⊓ q) (a.val p) := by
  classical
  have hex : ∃ p' ∈ a.part.carrier, ∃ q' ∈ b.part.carrier, p ⊓ q = p' ⊓ q' := ⟨p, hp, q, hq, rfl⟩
  dsimp only [pickLeft]
  split_ifs
  set p' := hex.choose
  have hp' := hex.choose_spec.1
  have hpq_eq : p ⊓ q = p' ⊓ hex.choose_spec.2.choose := hex.choose_spec.2.choose_spec.2
  rcases eq_or_ne p' p with hpp | hpp
  · rw [hpp]
  · have hpq0 := le_inf (a.part.nonneg he hp) (b.part.nonneg he hq)
    have hd : p ⊓ q = 0 := by
      have hdisj := (disjoint_iff_of_nonneg hpq0 hpq0).mp
        (disjoint_of_le_of_nonneg hpq0 hpq0 inf_le_left (le_trans (le_of_eq hpq_eq) inf_le_left)
          (a.part.pairwiseDisjoint hp hp' (Ne.symm hpp)))
      rwa [inf_idem] at hdisj
    rw [hd, principalBandProj_zero_left, principalBandProj_zero_left]

private lemma pickRight_inf {a b : PreUniversalElem e he} {p q : E}
    (hp : p ∈ a.part.carrier) (hq : q ∈ b.part.carrier) :
    pickRight a b (p ⊓ q) = principalBandProj (p ⊓ q) (b.val q) := by
  classical
  have hex : ∃ p' ∈ a.part.carrier, ∃ q' ∈ b.part.carrier, p ⊓ q = p' ⊓ q' := ⟨p, hp, q, hq, rfl⟩
  dsimp only [pickRight]
  split_ifs
  set q' := hex.choose_spec.2.choose
  have hq' := hex.choose_spec.2.choose_spec.1
  have hpq_eq : p ⊓ q = hex.choose ⊓ q' := hex.choose_spec.2.choose_spec.2
  rcases eq_or_ne q' q with hqq | hqq
  · rw [hqq]
  · have hpq0 := le_inf (a.part.nonneg he hp) (b.part.nonneg he hq)
    have hd : p ⊓ q = 0 := by
      have hdisj := (disjoint_iff_of_nonneg hpq0 hpq0).mp
        (disjoint_of_le_of_nonneg hpq0 hpq0 inf_le_right (le_trans (le_of_eq hpq_eq) inf_le_right)
          (b.part.pairwiseDisjoint hq hq' (Ne.symm hqq)))
      rwa [inf_idem] at hdisj
    rw [hd, principalBandProj_zero_left, principalBandProj_zero_left]

private lemma pickLeft_mem {a b : PreUniversalElem e he} {r : E}
    (hr : r ∈ (a.part.refine he b.part).carrier) : pickLeft a b r ∈ principalOrderIdeal r := by
  rcases hr with ⟨p, hp, q, hq, rfl⟩; rw [pickLeft_inf hp hq]
  exact principalBandProj_mem_principalOrderIdeal
    (isFragment_inf_left he (a.part.isFragment p hp) (b.part.isFragment q hq)) (a.mem p hp)

private lemma pickRight_mem {a b : PreUniversalElem e he} {r : E}
    (hr : r ∈ (a.part.refine he b.part).carrier) : pickRight a b r ∈ principalOrderIdeal r := by
  rcases hr with ⟨p, hp, q, hq, rfl⟩; rw [pickRight_inf hp hq]
  exact principalBandProj_mem_principalOrderIdeal
    (isFragment_inf_right he (a.part.isFragment p hp) (b.part.isFragment q hq)) (b.mem q hq)

private noncomputable def refineLeft (a b : PreUniversalElem e he) : PreUniversalElem e he :=
  ⟨a.part.refine he b.part, pickLeft a b, fun _ ↦ pickLeft_mem⟩

private noncomputable def refineRight (a b : PreUniversalElem e he) : PreUniversalElem e he :=
  ⟨a.part.refine he b.part, pickRight a b, fun _ ↦ pickRight_mem⟩

private lemma rel_refineLeft (a b : PreUniversalElem e he) :
    PreUniversalElem.Rel a (refineLeft a b) := by
  rintro p hp _ ⟨p', hp', q', hq', rfl⟩
  dsimp only [refineLeft]
  rw [pickLeft_inf hp' hq',
    ← principalBandProj_eq_self_of_mem_principalOrderIdeal (a.part.nonneg he hp) (a.mem p hp),
    principalBandProj_principalBandProj he
      ((a.part.isFragment p' hp').inf_mem he (b.part.isFragment q' hq'))
      (a.part.isFragment p hp)]
  rcases eq_or_ne p p' with rfl | hne
  · rw [principalBandProj_principalBandProj he (a.part.isFragment p hp)
        ((a.part.isFragment p hp).inf_mem he (b.part.isFragment q' hq')),
      inf_of_le_right inf_le_left, inf_of_le_left inf_le_left]
  · have hd := disjoint_of_le_of_nonneg (a.part.nonneg he hp)
      (le_inf (a.part.nonneg he hp') (b.part.nonneg he hq')) le_rfl inf_le_left
      (a.part.pairwiseDisjoint hp hp' hne)
    rw [(disjoint_iff_of_nonneg (le_inf (a.part.nonneg he hp') (b.part.nonneg he hq'))
        (a.part.nonneg he hp)).mp hd.symm, principalBandProj_zero_left,
      principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal hd
        (by rw [← pickLeft_inf hp' hq']; exact pickLeft_mem ⟨p', hp', q', hq', rfl⟩)]

private lemma rel_refineRight (a b : PreUniversalElem e he) :
    PreUniversalElem.Rel b (refineRight a b) := by
  rintro q hq _ ⟨p', hp', q', hq', rfl⟩
  dsimp only [refineRight]
  rw [pickRight_inf hp' hq',
    ← principalBandProj_eq_self_of_mem_principalOrderIdeal (b.part.nonneg he hq) (b.mem q hq),
    principalBandProj_principalBandProj he
      ((a.part.isFragment p' hp').inf_mem he (b.part.isFragment q' hq'))
      (b.part.isFragment q hq)]
  rcases eq_or_ne q q' with rfl | hne
  · rw [principalBandProj_principalBandProj he (b.part.isFragment q hq)
        ((a.part.isFragment p' hp').inf_mem he (b.part.isFragment q hq)),
      inf_of_le_right inf_le_right, inf_of_le_left inf_le_right]
  · have hd := disjoint_of_le_of_nonneg (b.part.nonneg he hq)
      (le_inf (a.part.nonneg he hp') (b.part.nonneg he hq')) le_rfl inf_le_right
      (b.part.pairwiseDisjoint hq hq' hne)
    rw [(disjoint_iff_of_nonneg (le_inf (a.part.nonneg he hp') (b.part.nonneg he hq'))
        (b.part.nonneg he hq)).mp hd.symm, principalBandProj_zero_left,
      principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal hd
        (by rw [← pickRight_inf hp' hq']; exact pickRight_mem ⟨p', hp', q', hq', rfl⟩)]

/-- Two elements of `UniversalCompletion e he` defined on the same orthogonal partition `P` are
equal iff their local sections agree on every `p ∈ P.carrier`. -/
theorem UniversalCompletion.mk_eq_mk_iff {P : OrthPartition e} {f g : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p}
    {hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p} :
    (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) =
        UniversalCompletion.mk ⟨P, g, hg⟩ ↔
      ∀ p ∈ P.carrier, f p = g p := by
  change Quotient.mk _ _ = Quotient.mk _ _ ↔ _
  rw [Quotient.eq]
  refine ⟨fun h p hp ↦ ?_, fun h p hp q hq ↦ ?_⟩
  · have hpp := h p hp p hp; dsimp only at hpp
    rwa [principalBandProj_eq_self_of_mem_principalOrderIdeal (P.nonneg he hp) (hf p hp),
      principalBandProj_eq_self_of_mem_principalOrderIdeal (P.nonneg he hp) (hg p hp)] at hpp
  · dsimp only; by_cases hpq : p = q
    · subst hpq; rw [h p hp]
    · rw [principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal
            (P.pairwiseDisjoint hq hp (Ne.symm hpq)) (hf p hp),
        principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal
            (P.pairwiseDisjoint hp hq hpq) (hg q hq)]

/-- Any two elements of `UniversalCompletion e he` admit representatives over a common partition. -/
theorem UniversalCompletion.exists_common_rep₂ (x y : UniversalCompletion e he) :
    ∃ (P : OrthPartition e) (f g : E → E)
      (hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p)
      (hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p),
      x = UniversalCompletion.mk ⟨P, f, hf⟩ ∧ y = UniversalCompletion.mk ⟨P, g, hg⟩ :=
  Quotient.inductionOn₂ x y fun a b ↦
    ⟨a.part.refine he b.part, pickLeft a b, pickRight a b,
      fun _ ↦ pickLeft_mem, fun _ ↦ pickRight_mem,
      Quotient.sound (rel_refineLeft a b), Quotient.sound (rel_refineRight a b)⟩

/-- Any three elements of `UniversalCompletion e he` admit representatives over a common
partition. -/
theorem UniversalCompletion.exists_common_rep₃ (x y z : UniversalCompletion e he) :
    ∃ (P : OrthPartition e) (f g h : E → E)
      (hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p)
      (hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p)
      (hh : ∀ p ∈ P.carrier, h p ∈ principalOrderIdeal p),
      x = UniversalCompletion.mk ⟨P, f, hf⟩ ∧
        y = UniversalCompletion.mk ⟨P, g, hg⟩ ∧
        z = UniversalCompletion.mk ⟨P, h, hh⟩ := by
  obtain ⟨P₁, f₁, g₁, hf₁, hg₁, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
  refine Quotient.inductionOn z fun c ↦ ?_
  let a : PreUniversalElem e he := ⟨P₁, f₁, hf₁⟩; let b : PreUniversalElem e he := ⟨P₁, g₁, hg₁⟩
  exact ⟨P₁.refine he c.part, pickLeft a c, pickLeft b c, pickRight a c,
    fun _ hr ↦ pickLeft_mem hr, fun _ hr ↦ pickLeft_mem hr, fun _ hr ↦ pickRight_mem hr,
    Quotient.sound (rel_refineLeft a c), Quotient.sound (rel_refineLeft b c),
    Quotient.sound (rel_refineRight a c)⟩

private noncomputable def univMap₁ (op : E → E → E)
    (hop : ∀ {p x}, 0 ≤ p → x ∈ principalOrderIdeal p → op p x ∈ principalOrderIdeal p)
    (hproj : ∀ {p q x}, 0 ≤ p → IsFragment q p → x ∈ principalOrderIdeal p →
      principalBandProj q (op p x) = op q (principalBandProj q x)) :
    UniversalCompletion e he → UniversalCompletion e he :=
  Quotient.lift (fun a ↦ mkU ⟨a.part, fun p ↦ op p (a.val p),
      fun p hp ↦ hop (a.part.nonneg he hp) (a.mem p hp)⟩) fun a b hab ↦ by
    refine Quotient.sound fun p hp q hq ↦ ?_
    dsimp only
    have hp_f := a.part.isFragment p hp; have hq_f := b.part.isFragment q hq
    rw [← principalBandProj_eq_self_of_mem_principalOrderIdeal (a.part.nonneg he hp)
        (hop (a.part.nonneg he hp) (a.mem p hp)),
      ← principalBandProj_eq_self_of_mem_principalOrderIdeal (b.part.nonneg he hq)
        (hop (b.part.nonneg he hq) (b.mem q hq)),
      principalBandProj_principalBandProj he hq_f hp_f,
      principalBandProj_principalBandProj he hp_f hq_f, inf_comm q p,
      hproj (a.part.nonneg he hp) (isFragment_inf_left he hp_f hq_f) (a.mem p hp),
      hproj (b.part.nonneg he hq) (isFragment_inf_right he hp_f hq_f) (b.mem q hq)]
    congr 1
    have hself_b :=
      principalBandProj_eq_self_of_mem_principalOrderIdeal (b.part.nonneg he hq) (b.mem q hq)
    rw [← principalBandProj_principalBandProj he hp_f hq_f, hab p hp q hq,
      principalBandProj_principalBandProj he hp_f hp_f, inf_idem]
    conv_lhs => rw [← hself_b]
    rw [principalBandProj_principalBandProj he hp_f hq_f]

private noncomputable def univMap₂ (op : E → E → E → E)
    (hop : ∀ {p x y}, 0 ≤ p → x ∈ principalOrderIdeal p → y ∈ principalOrderIdeal p →
      op p x y ∈ principalOrderIdeal p)
    (hproj : ∀ {p q x y}, 0 ≤ p → IsFragment q p → x ∈ principalOrderIdeal p →
      y ∈ principalOrderIdeal p →
      principalBandProj q (op p x y) = op q (principalBandProj q x) (principalBandProj q y)) :
    UniversalCompletion e he → UniversalCompletion e he → UniversalCompletion e he :=
  Quotient.lift₂
    (fun a b ↦ mkU ⟨a.part.refine he b.part, fun r ↦ op r (pickLeft a b r) (pickRight a b r),
      fun r hr ↦ hop ((a.part.refine he b.part).nonneg he hr) (pickLeft_mem hr) (pickRight_mem hr)⟩)
    fun a₁ b₁ a₂ b₂ ha hb ↦ by
      refine Quotient.sound ?_
      rintro _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ _ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
      dsimp only [Set.image2]
      set r₁ := p₁ ⊓ q₁; set r₂ := p₂ ⊓ q₂
      have hr₁_f := (a₁.part.isFragment p₁ hp₁).inf_mem he (b₁.part.isFragment q₁ hq₁)
      have hr₂_f := (a₂.part.isFragment p₂ hp₂).inf_mem he (b₂.part.isFragment q₂ hq₂)
      have hr₁0 := (hr₁_f.nonneg_of_nonneg he).1; have hr₂0 := (hr₂_f.nonneg_of_nonneg he).1
      have hpl₁ : principalBandProj r₁ (a₁.val p₁) ∈ principalOrderIdeal r₁ := by
        rw [← pickLeft_inf hp₁ hq₁]; exact pickLeft_mem ⟨p₁, hp₁, q₁, hq₁, rfl⟩
      have hpr₁ : principalBandProj r₁ (b₁.val q₁) ∈ principalOrderIdeal r₁ := by
        rw [← pickRight_inf hp₁ hq₁]; exact pickRight_mem ⟨p₁, hp₁, q₁, hq₁, rfl⟩
      have hpl₂ : principalBandProj r₂ (a₂.val p₂) ∈ principalOrderIdeal r₂ := by
        rw [← pickLeft_inf hp₂ hq₂]; exact pickLeft_mem ⟨p₂, hp₂, q₂, hq₂, rfl⟩
      have hpr₂ : principalBandProj r₂ (b₂.val q₂) ∈ principalOrderIdeal r₂ := by
        rw [← pickRight_inf hp₂ hq₂]; exact pickRight_mem ⟨p₂, hp₂, q₂, hq₂, rfl⟩
      rw [pickLeft_inf hp₁ hq₁, pickRight_inf hp₁ hq₁, pickLeft_inf hp₂ hq₂, pickRight_inf hp₂ hq₂,
        ← principalBandProj_eq_self_of_mem_principalOrderIdeal hr₁0 (hop hr₁0 hpl₁ hpr₁),
        ← principalBandProj_eq_self_of_mem_principalOrderIdeal hr₂0 (hop hr₂0 hpl₂ hpr₂),
        principalBandProj_principalBandProj he hr₂_f hr₁_f,
        principalBandProj_principalBandProj he hr₁_f hr₂_f, inf_comm r₂ r₁,
        hproj hr₁0 (isFragment_inf_left he hr₁_f hr₂_f) hpl₁ hpr₁,
        hproj hr₂0 (isFragment_inf_right he hr₁_f hr₂_f) hpl₂ hpr₂]
      congr 1
      · rw [principalBandProj_inf_left he hr₁_f hr₂_f, principalBandProj_inf_right he hr₁_f hr₂_f,
          show (p₁ ⊓ q₁) ⊓ (p₂ ⊓ q₂) = (q₁ ⊓ q₂) ⊓ (p₁ ⊓ p₂) by ac_rfl,
          ← principalBandProj_principalBandProj he
            ((b₁.part.isFragment q₁ hq₁).inf_mem he (b₂.part.isFragment q₂ hq₂))
            ((a₁.part.isFragment p₁ hp₁).inf_mem he (a₂.part.isFragment p₂ hp₂)),
          ← principalBandProj_principalBandProj he (a₁.part.isFragment p₁ hp₁)
            (a₂.part.isFragment p₂ hp₂),
          ha p₁ hp₁ p₂ hp₂]
        have hself_a₂ := principalBandProj_eq_self_of_mem_principalOrderIdeal
          (a₂.part.nonneg he hp₂) (a₂.mem p₂ hp₂)
        rw [← hself_a₂,
          principalBandProj_principalBandProj he (a₁.part.isFragment p₁ hp₁)
            (a₂.part.isFragment p₂ hp₂),
          principalBandProj_principalBandProj he (a₁.part.isFragment p₁ hp₁)
            ((a₁.part.isFragment p₁ hp₁).inf_mem he (a₂.part.isFragment p₂ hp₂)),
          inf_left_idem,
          principalBandProj_principalBandProj he
            ((b₁.part.isFragment q₁ hq₁).inf_mem he (b₂.part.isFragment q₂ hq₂))
            ((a₁.part.isFragment p₁ hp₁).inf_mem he (a₂.part.isFragment p₂ hp₂)),
          principalBandProj_principalBandProj he
            (((b₁.part.isFragment q₁ hq₁).inf_mem he (b₂.part.isFragment q₂ hq₂)).inf_mem he
              ((a₁.part.isFragment p₁ hp₁).inf_mem he (a₂.part.isFragment p₂ hp₂)))
            (a₂.part.isFragment p₂ hp₂),
          inf_of_le_left (inf_le_of_right_le inf_le_right)]
      · rw [principalBandProj_inf_left he hr₁_f hr₂_f, principalBandProj_inf_right he hr₁_f hr₂_f,
          show (p₁ ⊓ q₁) ⊓ (p₂ ⊓ q₂) = (p₁ ⊓ p₂) ⊓ (q₁ ⊓ q₂) by ac_rfl,
          ← principalBandProj_principalBandProj he
            ((a₁.part.isFragment p₁ hp₁).inf_mem he (a₂.part.isFragment p₂ hp₂))
            ((b₁.part.isFragment q₁ hq₁).inf_mem he (b₂.part.isFragment q₂ hq₂)),
          ← principalBandProj_principalBandProj he (b₁.part.isFragment q₁ hq₁)
            (b₂.part.isFragment q₂ hq₂),
          hb q₁ hq₁ q₂ hq₂]
        have hself_b₂ := principalBandProj_eq_self_of_mem_principalOrderIdeal
          (b₂.part.nonneg he hq₂) (b₂.mem q₂ hq₂)
        rw [← hself_b₂,
          principalBandProj_principalBandProj he (b₁.part.isFragment q₁ hq₁)
            (b₂.part.isFragment q₂ hq₂),
          principalBandProj_principalBandProj he (b₁.part.isFragment q₁ hq₁)
            ((b₁.part.isFragment q₁ hq₁).inf_mem he (b₂.part.isFragment q₂ hq₂)),
          inf_left_idem,
          principalBandProj_principalBandProj he
            ((a₁.part.isFragment p₁ hp₁).inf_mem he (a₂.part.isFragment p₂ hp₂))
            ((b₁.part.isFragment q₁ hq₁).inf_mem he (b₂.part.isFragment q₂ hq₂)),
          principalBandProj_principalBandProj he
            (((a₁.part.isFragment p₁ hp₁).inf_mem he (a₂.part.isFragment p₂ hp₂)).inf_mem he
              ((b₁.part.isFragment q₁ hq₁).inf_mem he (b₂.part.isFragment q₂ hq₂)))
            (b₂.part.isFragment q₂ hq₂),
          inf_of_le_left (inf_le_of_right_le inf_le_right)]

private lemma univMap₂_mk {op hop hproj} {P : OrthPartition e} {f g : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p}
    {hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p} :
    univMap₂ op hop hproj (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he)
        (UniversalCompletion.mk ⟨P, g, hg⟩) =
      UniversalCompletion.mk ⟨P, fun p ↦ op p (f p) (g p),
        fun p hp ↦ hop (P.nonneg he hp) (hf p hp) (hg p hp)⟩ := by
  refine Quotient.sound ?_
  rintro _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩ q hq
  dsimp only [Set.image2]
  rw [pickLeft_inf hp₁ hp₂, pickRight_inf hp₁ hp₂]
  by_cases h12 : p₁ = p₂ ∧ p₂ = q
  · rcases h12 with ⟨rfl, rfl⟩
    rw [inf_idem,
      principalBandProj_eq_self_of_mem_principalOrderIdeal (P.nonneg he hp₁) (hf p₁ hp₁),
      principalBandProj_eq_self_of_mem_principalOrderIdeal (P.nonneg he hp₁) (hg p₁ hp₁),
      principalBandProj_eq_self_of_mem_principalOrderIdeal (P.nonneg he hp₁)
        (hop (P.nonneg he hp₁) (hf p₁ hp₁) (hg p₁ hp₁))]
  · have hd : Disjoint (p₁ ⊓ p₂) q := by
      by_cases hq1 : q = p₁
      · exact disjoint_of_le_of_nonneg (le_inf (P.nonneg he hp₁) (P.nonneg he hp₂)) (P.nonneg he hq)
          inf_le_right le_rfl
          (P.pairwiseDisjoint hp₂ hq fun h ↦ h12 ⟨hq1.symm.trans h.symm, h⟩)
      · exact disjoint_of_le_of_nonneg (le_inf (P.nonneg he hp₁) (P.nonneg he hp₂)) (P.nonneg he hq)
          inf_le_left le_rfl (P.pairwiseDisjoint hp₁ hq (Ne.symm hq1))
    let a0 : PreUniversalElem e he := ⟨P, f, hf⟩
    let b0 : PreUniversalElem e he := ⟨P, g, hg⟩
    have hmem_op : op (p₁ ⊓ p₂) (principalBandProj (p₁ ⊓ p₂) (f p₁))
          (principalBandProj (p₁ ⊓ p₂) (g p₂)) ∈ principalOrderIdeal (p₁ ⊓ p₂) :=
      hop ((P.refine he P).nonneg he ⟨p₁, hp₁, p₂, hp₂, rfl⟩)
        (by rw [← @pickLeft_inf E _ _ _ _ _ _ e he a0 b0 p₁ p₂ hp₁ hp₂]
            exact @pickLeft_mem E _ _ _ _ _ _ e he a0 b0 (p₁ ⊓ p₂) ⟨p₁, hp₁, p₂, hp₂, rfl⟩)
        (by rw [← @pickRight_inf E _ _ _ _ _ _ e he a0 b0 p₁ p₂ hp₁ hp₂]
            exact @pickRight_mem E _ _ _ _ _ _ e he a0 b0 (p₁ ⊓ p₂) ⟨p₁, hp₁, p₂, hp₂, rfl⟩)
    have hproj0 : principalBandProj q (op (p₁ ⊓ p₂) (principalBandProj (p₁ ⊓ p₂) (f p₁))
          (principalBandProj (p₁ ⊓ p₂) (g p₂))) = 0 :=
      principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal hd.symm hmem_op
    rw [hproj0,
      ← principalBandProj_eq_self_of_mem_principalOrderIdeal (P.nonneg he hq)
        (hop (P.nonneg he hq) (hf q hq) (hg q hq)),
      principalBandProj_principalBandProj he
        ((P.isFragment p₁ hp₁).inf_mem he (P.isFragment p₂ hp₂)) (P.isFragment q hq),
      (disjoint_iff_of_nonneg (le_inf (P.nonneg he hp₁) (P.nonneg he hp₂)) (P.nonneg he hq)).mp hd,
      principalBandProj_zero_left]

@[no_expose] noncomputable instance : SMul ℝ (UniversalCompletion e he) where
  smul r := univMap₁ (fun _ x ↦ r • x) (fun _ hx ↦ (principalOrderIdeal _).smul_mem r hx)
    (fun _ _ _ ↦ map_smul _ r _)

/-- Binary supremum on `UniversalCompletion e he`, induced sectionwise on common refinements. -/
noncomputable def UniversalCompletion.uSup :
    UniversalCompletion e he → UniversalCompletion e he → UniversalCompletion e he :=
  univMap₂ (fun _ x y ↦ x ⊔ y)
    (fun _ hx hy ↦ (principalOrderIdeal _).sup_mem hx hy)
    (fun _ _ _ _ ↦ (isLatticeHom_principalBandProj _).map_sup _ _)

/-- Binary infimum on `UniversalCompletion e he`, induced sectionwise on common refinements. -/
noncomputable def UniversalCompletion.uInf :
    UniversalCompletion e he → UniversalCompletion e he → UniversalCompletion e he :=
  univMap₂ (fun _ x y ↦ x ⊓ y)
    (fun _ hx hy ↦ (principalOrderIdeal _).inf_mem hx hy)
    (fun _ _ _ _ ↦ (isLatticeHom_principalBandProj _).map_inf _ _)

instance : LE (UniversalCompletion e he) where le x y := UniversalCompletion.uInf x y = x

instance : LT (UniversalCompletion e he) where lt x y := x ≤ y ∧ ¬ y ≤ x

@[no_expose] noncomputable instance : Mul (UniversalCompletion e he) where
  mul := univMap₂ idealMul (fun hp hx hy ↦ idealMul_mem_principalOrderIdeal hp hx hy)
    (fun hp hu hx hy ↦ principalBandProj_idealMul_of_isFragment hp hu hx hy)

/-- Zero element of `UniversalCompletion e he`, represented by `0` on the trivial partition. -/
noncomputable def UniversalCompletion.uZero : UniversalCompletion e he :=
  mkU ⟨OrthPartition.trivial e, fun _ ↦ 0,
    fun _ hp ↦ Set.mem_singleton_iff.mp hp ▸ (principalOrderIdeal e).zero_mem⟩

/-- Multiplicative unit of `UniversalCompletion e he`, represented by `e` on the trivial
partition. -/
noncomputable def UniversalCompletion.uOne : UniversalCompletion e he :=
  mkU ⟨OrthPartition.trivial e, fun _ ↦ e,
    fun _ hp ↦ by rw [Set.mem_singleton_iff.mp hp]; exact mem_principalOrderIdeal_self e⟩

/-- Addition on `UniversalCompletion e he`, induced sectionwise on common refinements. -/
noncomputable def UniversalCompletion.uAdd :
    UniversalCompletion e he → UniversalCompletion e he → UniversalCompletion e he :=
  univMap₂ (fun _ x y ↦ x + y) (fun _ hx hy ↦ (principalOrderIdeal _).add_mem hx hy)
    (fun _ _ _ _ ↦ map_add _ _ _)

/-- Additive negation on `UniversalCompletion e he`, induced sectionwise. -/
noncomputable def UniversalCompletion.uNeg :
    UniversalCompletion e he → UniversalCompletion e he :=
  univMap₁ (fun _ x ↦ -x) (fun _ hx ↦ (principalOrderIdeal _).neg_mem hx)
    (fun _ _ _ ↦ map_neg _ _)

open UniversalCompletion (uSup uInf uZero uOne uAdd uNeg)

private lemma uSup_mk {P : OrthPartition e} {f g : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p}
    {hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p} :
    uSup (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he)
        (UniversalCompletion.mk ⟨P, g, hg⟩) =
      UniversalCompletion.mk ⟨P, fun p ↦ f p ⊔ g p,
        fun p hp ↦ (principalOrderIdeal p).sup_mem (hf p hp) (hg p hp)⟩ := univMap₂_mk

private lemma uInf_mk {P : OrthPartition e} {f g : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p}
    {hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p} :
    uInf (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he)
        (UniversalCompletion.mk ⟨P, g, hg⟩) =
      UniversalCompletion.mk ⟨P, fun p ↦ f p ⊓ g p,
        fun p hp ↦ (principalOrderIdeal p).inf_mem (hf p hp) (hg p hp)⟩ := univMap₂_mk

private lemma uAdd_mk {P : OrthPartition e} {f g : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p}
    {hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p} :
    uAdd (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he)
        (UniversalCompletion.mk ⟨P, g, hg⟩) =
      UniversalCompletion.mk ⟨P, fun p ↦ f p + g p,
        fun p hp ↦ (principalOrderIdeal p).add_mem (hf p hp) (hg p hp)⟩ :=
  univMap₂_mk

private lemma uNeg_mk {P : OrthPartition e} {f : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p} :
    uNeg (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) =
      UniversalCompletion.mk ⟨P, fun p ↦ -f p,
        fun p hp ↦ (principalOrderIdeal p).neg_mem (hf p hp)⟩ := rfl

private lemma smul_mk (r : ℝ) {P : OrthPartition e} {f : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p} :
    r • (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) =
      UniversalCompletion.mk ⟨P, fun p ↦ r • f p,
        fun p hp ↦ (principalOrderIdeal p).smul_mem r (hf p hp)⟩ :=
  rfl

/-- Sectionwise multiplication formula on `UniversalCompletion.mk` over a common partition. -/
theorem UniversalCompletion.mul_mk {P : OrthPartition e} {f g : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p}
    {hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p} :
    (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) *
        UniversalCompletion.mk ⟨P, g, hg⟩ =
      UniversalCompletion.mk ⟨P, fun p ↦ idealMul p (f p) (g p),
        fun p hp ↦ idealMul_mem_principalOrderIdeal (P.nonneg he hp) (hf p hp) (hg p hp)⟩ :=
  univMap₂_mk

noncomputable instance instLatticeUniversalCompletion : Lattice (UniversalCompletion e he) where
  sup := uSup
  inf := uInf
  le_refl x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change uInf _ _ = _
    rw [uInf_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun _ _ ↦ inf_idem _
  le_trans x y z hxy hyz := by
    obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
    change uInf _ _ = _ at hxy hyz ⊢
    rw [uInf_mk, UniversalCompletion.mk_eq_mk_iff] at hxy hyz ⊢
    exact fun p hp ↦ inf_eq_left.mpr ((inf_eq_left.mp (hxy p hp)).trans (inf_eq_left.mp (hyz p hp)))
  le_antisymm x y hxy hyx := by
    obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
    change uInf _ _ = _ at hxy hyx
    rw [uInf_mk, UniversalCompletion.mk_eq_mk_iff] at hxy hyx
    exact UniversalCompletion.mk_eq_mk_iff.mpr fun p hp ↦
      le_antisymm (inf_eq_left.mp (hxy p hp)) (inf_eq_left.mp (hyx p hp))
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_sup_left x y := by
    obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
    change uInf _ (uSup _ _) = _
    rw [uSup_mk, uInf_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun _ _ ↦ inf_eq_left.mpr le_sup_left
  le_sup_right x y := by
    obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
    change uInf _ (uSup _ _) = _
    rw [uSup_mk, uInf_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun _ _ ↦ inf_eq_left.mpr le_sup_right
  sup_le x y z hxz hyz := by
    obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
    change uInf _ _ = _ at hxz hyz
    change uInf (uSup _ _) _ = _
    rw [uInf_mk, UniversalCompletion.mk_eq_mk_iff] at hxz hyz
    rw [uSup_mk, uInf_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun p hp ↦ inf_eq_left.mpr
      (sup_le (inf_eq_left.mp (hxz p hp)) (inf_eq_left.mp (hyz p hp)))
  inf_le_left x y := by
    obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
    change uInf (uInf _ _) _ = _
    rw [uInf_mk, uInf_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun _ _ ↦ inf_eq_left.mpr inf_le_left
  inf_le_right x y := by
    obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
    change uInf (uInf _ _) _ = _
    rw [uInf_mk, uInf_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun _ _ ↦ inf_eq_left.mpr inf_le_right
  le_inf x y z hxy hxz := by
    obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
    change uInf _ _ = _ at hxy hxz
    change uInf _ (uInf _ _) = _
    rw [uInf_mk, UniversalCompletion.mk_eq_mk_iff] at hxy hxz
    rw [uInf_mk, uInf_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun p hp ↦ inf_eq_left.mpr
      (le_inf (inf_eq_left.mp (hxy p hp)) (inf_eq_left.mp (hxz p hp)))

/-- Sectionwise supremum formula on `UniversalCompletion.mk` over a common partition. -/
theorem UniversalCompletion.sup_mk {P : OrthPartition e} {f g : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p}
    {hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p} :
    (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) ⊔
        UniversalCompletion.mk ⟨P, g, hg⟩ =
      UniversalCompletion.mk ⟨P, fun p ↦ f p ⊔ g p,
        fun p hp ↦ (principalOrderIdeal p).sup_mem (hf p hp) (hg p hp)⟩ := uSup_mk

/-- Sectionwise infimum formula on `UniversalCompletion.mk` over a common partition. -/
theorem UniversalCompletion.inf_mk {P : OrthPartition e} {f g : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p}
    {hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p} :
    (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) ⊓
        UniversalCompletion.mk ⟨P, g, hg⟩ =
      UniversalCompletion.mk ⟨P, fun p ↦ f p ⊓ g p,
        fun p hp ↦ (principalOrderIdeal p).inf_mem (hf p hp) (hg p hp)⟩ := uInf_mk

private lemma uZero_eq_mk_on (P : OrthPartition e) :
    (uZero : UniversalCompletion e he) =
      mkU ⟨P, fun _ ↦ 0, fun _ _ ↦ (principalOrderIdeal _).zero_mem⟩ :=
  Quotient.sound fun _ _ _ _ ↦ by simp

private lemma uOne_eq_mk_on (P : OrthPartition e) :
    (uOne : UniversalCompletion e he) =
      mkU ⟨P, fun p ↦ p, fun p _ ↦ mem_principalOrderIdeal_self p⟩ :=
  Quotient.sound fun _ hp q hq ↦ by
    rw [Set.mem_singleton_iff.mp hp, principalBandProj_self_of_isFragment (P.isFragment q hq),
      ← principalBandProj_eq_self_of_mem_principalOrderIdeal (P.nonneg he hq)
        (mem_principalOrderIdeal_self q),
      principalBandProj_principalBandProj he (isFragment_self e) (P.isFragment q hq),
      inf_of_le_right (P.le_unit he hq)]

/-- Order comparison on `UniversalCompletion e he` over a common partition `P`. -/
theorem UniversalCompletion.le_mk_iff {P : OrthPartition e} {f g : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p}
    {hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p} :
    (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) ≤
        UniversalCompletion.mk ⟨P, g, hg⟩ ↔
      ∀ p ∈ P.carrier, f p ≤ g p := by
  change uInf _ _ = _ ↔ _
  rw [uInf_mk, UniversalCompletion.mk_eq_mk_iff]
  simp only [inf_eq_left]

private lemma mul_nonneg_univ {x y : UniversalCompletion e he} (hx : uZero ≤ x) (hy : uZero ≤ y) :
    uZero ≤ x * y := by
  obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
  rw [uZero_eq_mk_on P, UniversalCompletion.le_mk_iff] at hx hy
  rw [uZero_eq_mk_on P, UniversalCompletion.mul_mk, UniversalCompletion.le_mk_iff]
  intro p hp
  rw [idealMul_of_nonneg (P.nonneg he hp) (hx p hp) (hy p hp) (hf p hp) (hg p hp)]
  exact idealPosMul_nonneg (P.nonneg he hp) (hf p hp) (hy p hp)

private lemma mul_assoc_nonneg_univ {x y z : UniversalCompletion e he}
    (hx : uZero ≤ x) (hy : uZero ≤ y) (hz : uZero ≤ z) :
    (x * y) * z = x * (y * z) := by
  obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
  rw [uZero_eq_mk_on P, UniversalCompletion.le_mk_iff] at hx hy hz
  rw [UniversalCompletion.mul_mk, UniversalCompletion.mul_mk, UniversalCompletion.mul_mk,
    UniversalCompletion.mul_mk, UniversalCompletion.mk_eq_mk_iff]
  intro p hp
  rw [idealMul_of_nonneg (P.nonneg he hp) (hx p hp) (hy p hp) (hf p hp) (hg p hp),
    idealMul_of_nonneg (P.nonneg he hp) (idealPosMul_nonneg (P.nonneg he hp) (hf p hp) (hy p hp))
      (hz p hp)
      (idealPosMul_mem_principalOrderIdeal (P.nonneg he hp) (hf p hp) (hy p hp) (hg p hp))
      (hh p hp),
    idealMul_of_nonneg (P.nonneg he hp) (hy p hp) (hz p hp) (hg p hp) (hh p hp),
    idealMul_of_nonneg (P.nonneg he hp) (hx p hp)
      (idealPosMul_nonneg (P.nonneg he hp) (hg p hp) (hz p hp)) (hf p hp)
      (idealPosMul_mem_principalOrderIdeal (P.nonneg he hp) (hg p hp) (hz p hp) (hh p hp)),
    idealPosMul_assoc (P.nonneg he hp) (hx p hp) (hy p hp) (hz p hp) (hf p hp) (hg p hp) (hh p hp)]

noncomputable instance instCommRingUniversalCompletion : CommRing (UniversalCompletion e he) where
  zero := uZero
  one := uOne
  add := uAdd
  neg := uNeg
  sub x y := uAdd x (uNeg y)
  mul := (· * ·)
  add_assoc x y z := by
    obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
    change uAdd (uAdd _ _) _ = uAdd _ (uAdd _ _)
    simp only [uAdd_mk, add_assoc]
  zero_add x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change uAdd uZero (UniversalCompletion.mk a) = UniversalCompletion.mk a
    rw [uZero_eq_mk_on a.part, uAdd_mk]; simp
  add_zero x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change uAdd (UniversalCompletion.mk a) uZero = UniversalCompletion.mk a
    rw [uZero_eq_mk_on a.part, uAdd_mk]; simp
  nsmul n x := (n : ℝ) • x
  nsmul_zero x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change ((0 : ℕ) : ℝ) • UniversalCompletion.mk a = uZero
    rw [uZero_eq_mk_on a.part, Nat.cast_zero, smul_mk, UniversalCompletion.mk_eq_mk_iff]; simp
  nsmul_succ n x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change ((n + 1 : ℕ) : ℝ) • UniversalCompletion.mk a =
      uAdd (((n : ℕ) : ℝ) • UniversalCompletion.mk a) (UniversalCompletion.mk a)
    rw [Nat.cast_add, Nat.cast_one, smul_mk, smul_mk, uAdd_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun p _ ↦ by rw [add_smul, one_smul]
  zsmul z x := (z : ℝ) • x
  zsmul_zero' x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change ((0 : ℤ) : ℝ) • UniversalCompletion.mk a = uZero
    rw [uZero_eq_mk_on a.part, Int.cast_zero, smul_mk, UniversalCompletion.mk_eq_mk_iff]; simp
  zsmul_succ' n x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change ((Int.ofNat n.succ : ℤ) : ℝ) • UniversalCompletion.mk a =
      uAdd (((Int.ofNat n : ℤ) : ℝ) • UniversalCompletion.mk a) (UniversalCompletion.mk a)
    have hcast : ((Int.ofNat n.succ : ℤ) : ℝ) = ((Int.ofNat n : ℤ) : ℝ) + 1 := by
      simp only [Int.ofNat_eq_natCast]; push_cast; ring
    rw [hcast, smul_mk, smul_mk, uAdd_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun p _ ↦ by rw [add_smul, one_smul]
  zsmul_neg' n x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change ((Int.negSucc n : ℤ) : ℝ) • UniversalCompletion.mk a =
      uNeg (((n.succ : ℤ) : ℝ) • UniversalCompletion.mk a)
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n.succ : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast, smul_mk, smul_mk, uNeg_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun p _ ↦ by rw [neg_smul]
  neg_add_cancel x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change uAdd (uNeg (UniversalCompletion.mk a)) (UniversalCompletion.mk a) = uZero
    rw [uZero_eq_mk_on a.part, uNeg_mk, uAdd_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun p _ ↦ neg_add_cancel _
  add_comm x y := by
    obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
    change uAdd _ _ = uAdd _ _
    simp only [uAdd_mk, add_comm]
  one_mul x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change uOne * UniversalCompletion.mk a = UniversalCompletion.mk a
    rw [uOne_eq_mk_on a.part, UniversalCompletion.mul_mk, UniversalCompletion.mk_eq_mk_iff]
    intro p hp
    conv_lhs => rw [← posPart_sub_negPart (a.val p)]
    rw [idealMul_sub_right (a.part.nonneg he hp)
        (mem_principalOrderIdeal_self p) (posMem (a.mem p hp)) (negMem (a.mem p hp)),
      idealMul_of_nonneg (a.part.nonneg he hp) (a.part.nonneg he hp) (posPart_nonneg _)
        (mem_principalOrderIdeal_self p) (posMem (a.mem p hp)),
      idealMul_of_nonneg (a.part.nonneg he hp) (a.part.nonneg he hp) (negPart_nonneg _)
        (mem_principalOrderIdeal_self p) (negMem (a.mem p hp)),
      idealPosMul_one_left (a.part.nonneg he hp) (posPart_nonneg _) (posMem (a.mem p hp)),
      idealPosMul_one_left (a.part.nonneg he hp) (negPart_nonneg _) (negMem (a.mem p hp)),
      posPart_sub_negPart]
  mul_one x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change UniversalCompletion.mk a * uOne = UniversalCompletion.mk a
    rw [uOne_eq_mk_on a.part, UniversalCompletion.mul_mk, UniversalCompletion.mk_eq_mk_iff]
    intro p hp
    rw [idealMul_comm (a.part.nonneg he hp) (a.mem p hp) (mem_principalOrderIdeal_self p)]
    conv_lhs => rw [← posPart_sub_negPart (a.val p)]
    rw [idealMul_sub_right (a.part.nonneg he hp)
        (mem_principalOrderIdeal_self p) (posMem (a.mem p hp)) (negMem (a.mem p hp)),
      idealMul_of_nonneg (a.part.nonneg he hp) (a.part.nonneg he hp) (posPart_nonneg _)
        (mem_principalOrderIdeal_self p) (posMem (a.mem p hp)),
      idealMul_of_nonneg (a.part.nonneg he hp) (a.part.nonneg he hp) (negPart_nonneg _)
        (mem_principalOrderIdeal_self p) (negMem (a.mem p hp)),
      idealPosMul_one_left (a.part.nonneg he hp) (posPart_nonneg _) (posMem (a.mem p hp)),
      idealPosMul_one_left (a.part.nonneg he hp) (negPart_nonneg _) (negMem (a.mem p hp)),
      posPart_sub_negPart]
  left_distrib x y z := by
    obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
    change _ * uAdd _ _ = uAdd (_ * _) (_ * _)
    rw [uAdd_mk, UniversalCompletion.mul_mk, UniversalCompletion.mul_mk,
      UniversalCompletion.mul_mk, uAdd_mk, UniversalCompletion.mk_eq_mk_iff]
    intro p hp
    rw [idealMul_comm (P.nonneg he hp) (hf p hp)
        ((principalOrderIdeal p).add_mem (hg p hp) (hh p hp)),
      idealMul_add_left (P.nonneg he hp) (hg p hp) (hh p hp) (hf p hp),
      idealMul_comm (P.nonneg he hp) (hg p hp) (hf p hp),
      idealMul_comm (P.nonneg he hp) (hh p hp) (hf p hp)]
  right_distrib x y z := by
    obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
    change uAdd _ _ * _ = uAdd (_ * _) (_ * _)
    rw [uAdd_mk, UniversalCompletion.mul_mk, UniversalCompletion.mul_mk,
      UniversalCompletion.mul_mk, uAdd_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun p hp ↦ idealMul_add_left (P.nonneg he hp) (hf p hp) (hg p hp) (hh p hp)
  zero_mul x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change uZero * UniversalCompletion.mk a = uZero
    rw [uZero_eq_mk_on a.part, UniversalCompletion.mul_mk, UniversalCompletion.mk_eq_mk_iff]
    intro p hp; rw [idealMul_def]
    rw [posPart_zero, negPart_zero,
      idealPosMul_zero_left (a.part.nonneg he hp) (posPart_nonneg _) (posMem (a.mem p hp)),
      idealPosMul_zero_left (a.part.nonneg he hp) (negPart_nonneg _) (negMem (a.mem p hp))]
    abel
  mul_zero x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    change UniversalCompletion.mk a * uZero = uZero
    rw [uZero_eq_mk_on a.part, UniversalCompletion.mul_mk, UniversalCompletion.mk_eq_mk_iff]
    intro p hp; rw [idealMul_def]
    rw [posPart_zero, negPart_zero,
      idealPosMul_zero_right (a.part.nonneg he hp) (posPart_nonneg _) (posMem (a.mem p hp)),
      idealPosMul_zero_right (a.part.nonneg he hp) (negPart_nonneg _) (negMem (a.mem p hp))]
    abel
  mul_comm x y := by
    obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
    rw [UniversalCompletion.mul_mk, UniversalCompletion.mul_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun p hp ↦ idealMul_comm (P.nonneg he hp) (hf p hp) (hg p hp)
  mul_assoc x y z := by
    have hsub_l : ∀ u v w : UniversalCompletion e he,
        uAdd u (uNeg v) * w = uAdd (u * w) (uNeg (v * w)) := fun u v w ↦ by
      obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ u v w
      rw [uNeg_mk, uAdd_mk, UniversalCompletion.mul_mk, UniversalCompletion.mul_mk,
        UniversalCompletion.mul_mk, uNeg_mk, uAdd_mk, UniversalCompletion.mk_eq_mk_iff]
      intro p hp
      rw [show f p + -g p = f p - g p from (sub_eq_add_neg (f p) (g p)).symm,
        idealMul_sub_left (P.nonneg he hp) (hf p hp) (hg p hp) (hh p hp), sub_eq_add_neg]
    have hsub_r : ∀ u v w : UniversalCompletion e he,
        u * uAdd v (uNeg w) = uAdd (u * v) (uNeg (u * w)) := fun u v w ↦ by
      obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ u v w
      rw [uNeg_mk, uAdd_mk, UniversalCompletion.mul_mk, UniversalCompletion.mul_mk,
        UniversalCompletion.mul_mk, uNeg_mk, uAdd_mk, UniversalCompletion.mk_eq_mk_iff]
      intro p hp
      rw [show g p + -h p = g p - h p from (sub_eq_add_neg (g p) (h p)).symm,
        idealMul_sub_right (P.nonneg he hp) (hf p hp) (hg p hp) (hh p hp), sub_eq_add_neg]
    have hdecomp : ∀ u : UniversalCompletion e he,
        u = uAdd (u ⊔ uZero) (uNeg (uNeg u ⊔ uZero)) := fun u ↦ by
      obtain ⟨⟨P, f, hf⟩, rfl⟩ := UniversalCompletion.exists_rep u
      rw [uZero_eq_mk_on P, uNeg_mk, UniversalCompletion.sup_mk, UniversalCompletion.sup_mk,
        uNeg_mk, uAdd_mk, UniversalCompletion.mk_eq_mk_iff]
      intro p _; change f p = (f p)⁺ + -(f p)⁻; rw [← sub_eq_add_neg, posPart_sub_negPart]
    have hpos : ∀ u : UniversalCompletion e he, uZero ≤ u ⊔ uZero := fun _ ↦ le_sup_right
    conv_lhs => rw [hdecomp x, hdecomp y, hdecomp z]
    conv_rhs => rw [hdecomp x, hdecomp y, hdecomp z]
    simp only [hsub_l, hsub_r,
      mul_assoc_nonneg_univ (hpos x) (hpos y) (hpos z),
      mul_assoc_nonneg_univ (hpos x) (hpos y) (hpos (uNeg z)),
      mul_assoc_nonneg_univ (hpos x) (hpos (uNeg y)) (hpos z),
      mul_assoc_nonneg_univ (hpos x) (hpos (uNeg y)) (hpos (uNeg z)),
      mul_assoc_nonneg_univ (hpos (uNeg x)) (hpos y) (hpos z),
      mul_assoc_nonneg_univ (hpos (uNeg x)) (hpos y) (hpos (uNeg z)),
      mul_assoc_nonneg_univ (hpos (uNeg x)) (hpos (uNeg y)) (hpos z),
      mul_assoc_nonneg_univ (hpos (uNeg x)) (hpos (uNeg y)) (hpos (uNeg z))]
  natCast n := (n : ℝ) • uOne
  natCast_zero := by
    change ((0 : ℕ) : ℝ) • uOne = uZero
    dsimp only [uOne]
    rw [Nat.cast_zero, smul_mk, uZero_eq_mk_on (OrthPartition.trivial e),
      UniversalCompletion.mk_eq_mk_iff]
    simp
  natCast_succ n := by
    change ((n + 1 : ℕ) : ℝ) • uOne = uAdd (((n : ℕ) : ℝ) • uOne) uOne
    dsimp only [uOne]
    rw [Nat.cast_add, Nat.cast_one, smul_mk, smul_mk, uAdd_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun p _ ↦ by rw [add_smul, one_smul]
  intCast z := (z : ℝ) • uOne
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : ℝ) • uOne = uNeg (((n + 1 : ℕ) : ℝ) • uOne)
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      push_cast; ring
    dsimp only [uOne]
    rw [hcast, smul_mk, smul_mk, uNeg_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun p _ ↦ by rw [neg_smul]

/-- Sectionwise addition formula on `UniversalCompletion.mk` over a common partition. -/
theorem UniversalCompletion.add_mk {P : OrthPartition e} {f g : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p}
    {hg : ∀ p ∈ P.carrier, g p ∈ principalOrderIdeal p} :
    (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) +
        UniversalCompletion.mk ⟨P, g, hg⟩ =
      UniversalCompletion.mk ⟨P, fun p ↦ f p + g p,
        fun p hp ↦ (principalOrderIdeal p).add_mem (hf p hp) (hg p hp)⟩ :=
  uAdd_mk

/-- Sectionwise negation formula on `UniversalCompletion.mk`. -/
theorem UniversalCompletion.neg_mk {P : OrthPartition e} {f : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p} :
    -(UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) =
      UniversalCompletion.mk ⟨P, fun p ↦ -f p,
        fun p hp ↦ (principalOrderIdeal p).neg_mem (hf p hp)⟩ :=
  uNeg_mk

/-- Sectionwise scalar multiplication formula on `UniversalCompletion.mk`. -/
@[simp]
theorem UniversalCompletion.smul_mk (r : ℝ) {P : OrthPartition e} {f : E → E}
    {hf : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p} :
    r • (UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) =
      UniversalCompletion.mk ⟨P, fun p ↦ r • f p,
        fun p hp ↦ (principalOrderIdeal p).smul_mem r (hf p hp)⟩ :=
  VectorLattice.smul_mk r

/-- Canonical representation of `0 : UniversalCompletion e he` over any orthogonal partition `P`. -/
theorem UniversalCompletion.zero_eq_mk_on (P : OrthPartition e) :
    (0 : UniversalCompletion e he) =
      UniversalCompletion.mk ⟨P, fun _ ↦ 0, fun p _ ↦ (principalOrderIdeal p).zero_mem⟩ :=
  uZero_eq_mk_on P

/-- Canonical representation of `1 : UniversalCompletion e he` over any orthogonal partition `P`. -/
theorem UniversalCompletion.one_eq_mk_on (P : OrthPartition e) :
    (1 : UniversalCompletion e he) =
      UniversalCompletion.mk ⟨P, fun p ↦ p, fun p _ ↦ mem_principalOrderIdeal_self p⟩ :=
  uOne_eq_mk_on P

noncomputable instance : Module ℝ (UniversalCompletion e he) where
  one_smul x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    rw [smul_mk, UniversalCompletion.mk_eq_mk_iff]; exact fun _ _ ↦ one_smul ℝ _
  mul_smul r s x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    rw [smul_mk, smul_mk, smul_mk, UniversalCompletion.mk_eq_mk_iff]; exact fun _ _ ↦ mul_smul r s _
  smul_zero r := by
    rw [UniversalCompletion.zero_eq_mk_on (OrthPartition.trivial e), smul_mk,
      UniversalCompletion.mk_eq_mk_iff]; exact fun _ _ ↦ smul_zero r
  smul_add r x y := by
    obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
    simp only [UniversalCompletion.add_mk, smul_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun _ _ ↦ smul_add r _ _
  add_smul r s x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    rw [smul_mk, smul_mk, smul_mk, UniversalCompletion.add_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun _ _ ↦ add_smul r s _
  zero_smul x := by
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    rw [UniversalCompletion.zero_eq_mk_on a.part, smul_mk, UniversalCompletion.mk_eq_mk_iff]
    exact fun _ _ ↦ zero_smul ℝ _

instance : IsOrderedAddMonoid (UniversalCompletion e he) where
  add_le_add_left x y hxy z := by
    obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
    rw [UniversalCompletion.le_mk_iff] at hxy
    simp only [UniversalCompletion.add_mk, UniversalCompletion.le_mk_iff]
    exact fun p hp ↦ add_le_add_left (hxy p hp) (h p)

instance : PosSMulMono ℝ (UniversalCompletion e he) where
  smul_le_smul_of_nonneg_left r hr x y hxy := by
    obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
    rw [UniversalCompletion.le_mk_iff] at hxy; simp only [smul_mk, UniversalCompletion.le_mk_iff]
    exact fun p hp ↦ smul_le_smul_of_nonneg_left (hxy p hp) hr

noncomputable instance instAlgebraRealUniversalCompletion : Algebra ℝ (UniversalCompletion e he) :=
  Algebra.ofModule'
    (fun r x ↦ by
      obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
      rw [UniversalCompletion.one_eq_mk_on a.part, smul_mk, UniversalCompletion.mul_mk]
      change UniversalCompletion.mk ⟨a.part, fun p ↦ idealMul p (r • p) (a.val p), _⟩ =
        UniversalCompletion.mk ⟨a.part, fun p ↦ r • a.val p,
          fun p hp ↦ (principalOrderIdeal p).smul_mem r (a.mem p hp)⟩
      rw [UniversalCompletion.mk_eq_mk_iff]
      exact fun p hp ↦ by
        rw [idealMul_smul_left (a.part.nonneg he hp) r
            (mem_principalOrderIdeal_self p) (a.mem p hp),
          ← posPart_sub_negPart (a.val p),
          idealMul_sub_right (a.part.nonneg he hp)
            (mem_principalOrderIdeal_self p) (posMem (a.mem p hp)) (negMem (a.mem p hp)),
          idealMul_of_nonneg (a.part.nonneg he hp) (a.part.nonneg he hp) (posPart_nonneg _)
            (mem_principalOrderIdeal_self p) (posMem (a.mem p hp)),
          idealMul_of_nonneg (a.part.nonneg he hp) (a.part.nonneg he hp) (negPart_nonneg _)
            (mem_principalOrderIdeal_self p) (negMem (a.mem p hp)),
          idealPosMul_one_left (a.part.nonneg he hp) (posPart_nonneg _) (posMem (a.mem p hp)),
          idealPosMul_one_left (a.part.nonneg he hp) (negPart_nonneg _) (negMem (a.mem p hp)),
          posPart_sub_negPart])
    (fun r x ↦ by
      obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
      rw [UniversalCompletion.one_eq_mk_on a.part, smul_mk, UniversalCompletion.mul_mk]
      change UniversalCompletion.mk ⟨a.part, fun p ↦ idealMul p (a.val p) (r • p), _⟩ =
        UniversalCompletion.mk ⟨a.part, fun p ↦ r • a.val p,
          fun p hp ↦ (principalOrderIdeal p).smul_mem r (a.mem p hp)⟩
      rw [UniversalCompletion.mk_eq_mk_iff]
      exact fun p hp ↦ by
        rw [idealMul_comm (a.part.nonneg he hp) (a.mem p hp)
            ((principalOrderIdeal p).smul_mem r (mem_principalOrderIdeal_self p)),
          idealMul_smul_left (a.part.nonneg he hp) r
            (mem_principalOrderIdeal_self p) (a.mem p hp),
          ← posPart_sub_negPart (a.val p),
          idealMul_sub_right (a.part.nonneg he hp)
            (mem_principalOrderIdeal_self p) (posMem (a.mem p hp)) (negMem (a.mem p hp)),
          idealMul_of_nonneg (a.part.nonneg he hp) (a.part.nonneg he hp) (posPart_nonneg _)
            (mem_principalOrderIdeal_self p) (posMem (a.mem p hp)),
          idealMul_of_nonneg (a.part.nonneg he hp) (a.part.nonneg he hp) (negPart_nonneg _)
            (mem_principalOrderIdeal_self p) (negMem (a.mem p hp)),
          idealPosMul_one_left (a.part.nonneg he hp) (posPart_nonneg _) (posMem (a.mem p hp)),
          idealPosMul_one_left (a.part.nonneg he hp) (negPart_nonneg _) (negMem (a.mem p hp)),
          posPart_sub_negPart])

private lemma mul_left_inf_eq_zero_univ {x y z : UniversalCompletion e he}
    (hxy : x ⊓ y = 0) (hz : 0 ≤ z) : (z * x) ⊓ y = 0 := by
  obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
  have hx0 : (0 : UniversalCompletion e he) ≤ mkU ⟨P, f, hf⟩ := hxy ▸ inf_le_left
  have hy0 : (0 : UniversalCompletion e he) ≤ mkU ⟨P, g, hg⟩ := hxy ▸ inf_le_right
  rw [UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.le_mk_iff] at hx0 hy0 hz
  rw [UniversalCompletion.inf_mk, UniversalCompletion.zero_eq_mk_on P,
    UniversalCompletion.mk_eq_mk_iff] at hxy
  simp only [UniversalCompletion.mul_mk, UniversalCompletion.inf_mk,
    UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.mk_eq_mk_iff]
  exact fun p hp ↦ by
    rw [idealMul_of_nonneg (P.nonneg he hp) (hz p hp) (hx0 p hp) (hh p hp) (hf p hp)]
    exact idealPosMul_inf_eq_zero (P.nonneg he hp) (hx0 p hp) (hy0 p hp) (hz p hp)
      (hf p hp) (hh p hp) (hxy p hp)

instance instIsFAlgebraUniversalCompletion : IsFAlgebra (UniversalCompletion e he) where
  mul_nonneg _ _ hx hy := mul_nonneg_univ hx hy
  mul_left_inf_eq_zero _ _ _ hxy hz := mul_left_inf_eq_zero_univ hxy hz
  mul_right_inf_eq_zero _ _ _ hxy hz := by
    rw [mul_comm]; exact mul_left_inf_eq_zero_univ hxy hz

/-- `1 : UniversalCompletion e he` is a weak order unit. -/
instance instIsWeakOrderUnitOneUniversalCompletion :
    IsWeakOrderUnit (1 : UniversalCompletion e he) where
  nonneg := by
    rw [UniversalCompletion.zero_eq_mk_on (OrthPartition.trivial e),
      UniversalCompletion.one_eq_mk_on (OrthPartition.trivial e), UniversalCompletion.le_mk_iff]
    exact fun _ hp ↦ Set.mem_singleton_iff.mp hp ▸ he
  eq_zero_of_inf_abs_eq_zero {x} hx := by
    obtain ⟨⟨P, f, hf⟩, rfl⟩ := UniversalCompletion.exists_rep x
    change ((UniversalCompletion.mk ⟨P, f, hf⟩ : UniversalCompletion e he) ⊔
      uNeg (UniversalCompletion.mk ⟨P, f, hf⟩)) ⊓ 1 = 0 at hx
    rw [uNeg_mk, UniversalCompletion.one_eq_mk_on P, UniversalCompletion.sup_mk,
      UniversalCompletion.inf_mk, UniversalCompletion.zero_eq_mk_on P,
      UniversalCompletion.mk_eq_mk_iff] at hx
    rw [UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.mk_eq_mk_iff]
    intro p hp; have hxp : |f p| ⊓ p = 0 := hx p hp
    obtain ⟨r, hr, hfr⟩ := (mem_principalOrderIdeal_iff_of_nonneg (P.nonneg he hp)).mp (hf p hp)
    have hdisj := disjoint_smul_right r
      ((disjoint_iff_of_nonneg (abs_nonneg _) (P.nonneg he hp)).mpr hxp)
    have habs0 : |f p| = 0 := (inf_of_le_left hfr).symm.trans
      ((disjoint_iff_of_nonneg (abs_nonneg _) (smul_nonneg hr (P.nonneg he hp))).mp hdisj)
    have hp0 : (f p)⁺ = 0 :=
      le_antisymm ((sup_le (le_abs_self (f p)) (abs_nonneg _)).trans_eq habs0) (posPart_nonneg _)
    have hn0 : (f p)⁻ = 0 :=
      le_antisymm ((sup_le (neg_le_abs _) (abs_nonneg _)).trans_eq habs0) (negPart_nonneg _)
    rw [← posPart_sub_negPart (f p), hp0, hn0, sub_zero]

attribute [irreducible] UniversalCompletion

end UniversalCompletionInstances

end VectorLattice
