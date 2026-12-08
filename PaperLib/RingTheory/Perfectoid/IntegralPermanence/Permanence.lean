module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Perfectoid.Integral
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.Pair
public import TauCeti.RingTheory.Perfectoid.Plus
public import TauCeti.RingTheory.WittVector.Primitive.Basic

import PaperLib.RingTheory.Huber.Prod
import PaperLib.RingTheory.Perfectoid.IntegralPermanence.PreTilt
import PaperLib.RingTheory.WittVector.Truncated
import TauCeti.RingTheory.Jacobson.Associated

/-!
# Integral Perfectoid Kernel Regularity, Permanence, and the Plus-Ring Bridge

Fix a prime `p`. Building on `PaperLib.RingTheory.Perfectoid.IntegralPermanence.PreTilt`, this
module establishes Fontaine kernel regularity, isomorphism and product permanence, and the
plus-ring bridge for integral perfectoid rings:

1. **Fontaine kernel generators, isomorphism invariance, and product permanence**:
   in an integral perfectoid ring `A` with
   `¬IsUnit (p : A)`, `θ_A` is surjective (`surjective_fontaineTheta`), every generator `ξ` of
   `ker θ_A` is distinguished, regular, and unique up to a unique unit factor
   (`isDistinguished_of_ker_fontaineTheta_eq_span`,
   `mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span`,
   `ker_fontaineTheta_eq_span_iff_existsUnique_unit_mul`), and `IsIntegralPerfectoid p` is
   invariant under ring isomorphisms and binary products (`of_ringEquiv`,
   `isIntegralPerfectoid_congr`, `instProd`, `of_prod_left`, `of_prod_right`,
   `isIntegralPerfectoid_prod_iff`).
2. **Plus rings of perfectoid Tate rings and nontrivial witnesses**:
   combining `TauCeti.Huber.IsRingOfIntegralElements.isIntegralPerfectoid` (from
   `TauCeti.RingTheory.Perfectoid.Pair`) with product permanence gives
   `TauCeti.Perfectoid.IsPerfectoidTateRing.instIsIntegralPerfectoidPowerBoundedSubring`, and
   `TauCeti.Perfectoid.exists_nontrivial_isIntegralPerfectoid_and_not` exhibits nontrivial positive
   and negative witnesses (`𝒪_{ℂ_p} × 𝔽_p`, `ℤ_p`, and `𝔽_p[X]`).

## Main declarations

* `TauCeti.Perfectoid.isIntegralPerfectoid_iff`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_existsUnique_unit_mul`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.of_ringEquiv`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.isIntegralPerfectoid_congr`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.instProd`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.of_prod_left`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.of_prod_right`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.isIntegralPerfectoid_prod_iff`
* `TauCeti.Perfectoid.IsPerfectoidTateRing.instIsIntegralPerfectoidPowerBoundedSubring`,
  `TauCeti.Perfectoid.exists_nontrivial_isIntegralPerfectoid_and_not`
-/

public section

open Ideal
open scoped nonZeroDivisors

section Helpers

private theorem isUnit_of_add_isUnit_of_mem_jacobson {R : Type*} [CommRing R] {a b : R}
    (ha : a ∈ Ring.jacobson R) (hab : IsUnit (a + b)) : IsUnit b := by
  have := isLocalHom_of_le_jacobson (I := Ring.jacobson R) le_rfl
  exact isUnit_of_map_unit (Ideal.Quotient.mk (Ring.jacobson R)) b <| by
    simpa only [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add] using
      hab.map (Ideal.Quotient.mk (Ring.jacobson R))

private theorem isDistinguished_p_add_teichmuller_mul_of_mem_jacobson {p : ℕ} [Fact p.Prime]
    {S : Type*} [CommRing S] [CharP S p] {w : S} (hw : w ∈ Ideal.jacobson ⊥)
    (α : WittVector p S) :
    ((p : WittVector p S) + WittVector.teichmuller p w * α).IsDistinguished := by
  obtain ⟨v, hv⟩ := WittVector.exists_eq_teichmuller_add_verschiebung
    (WittVector.teichmuller p w * α)
  have hv0 : v.coeff 0 = (WittVector.teichmuller p w * α).coeff 1 := by
    rw [hv, WittVector.teichmuller_add_verschiebung_coeff_succ]
  have h_eq : (p : WittVector p S) + WittVector.teichmuller p w * α =
      WittVector.teichmuller p ((WittVector.teichmuller p w * α).coeff 0) +
        WittVector.verschiebung (1 + v) := by
    rw [map_add, ← map_one (WittVector.frobenius (p := p) (R := S)),
      WittVector.verschiebung_frobenius]
    linear_combination hv
  rw [WittVector.isDistinguished_iff, h_eq, WittVector.teichmuller_add_verschiebung_coeff_succ,
    WittVector.add_coeff_zero, WittVector.one_coeff_zero, hv0, WittVector.mul_coeff_one_charP,
    WittVector.teichmuller_coeff_pos p w 1 one_pos, mul_zero, add_zero, add_comm,
    WittVector.teichmuller_coeff_zero]
  have hwp : w ^ p ∈ Ring.jacobson S := by
    simpa only [Ideal.jacobson_bot] using
      Ideal.pow_mem_of_mem _ hw p (Fact.out : p.Prime).pos
  exact Ring.mem_jacobson_iff.mp hwp (α.coeff 1)

private theorem span_singleton_prod_eq {A B : Type*} [CommRing A] [CommRing B] (a : A) (b : B) :
    span {(a, b)} = (span {a}).prod (span {b}) := by
  rw [← Set.singleton_prod_singleton, Ideal.span_prod (by simp)]

private theorem smodEq_prod_iff {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
    {x y : A × B} {n : ℕ} :
    x ≡ y [SMOD I.prod J ^ n • (⊤ : Ideal (A × B))] ↔
      x.1 ≡ y.1 [SMOD I ^ n • (⊤ : Ideal A)] ∧ x.2 ≡ y.2 [SMOD J ^ n • (⊤ : Ideal B)] := by
  simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.prod_pow, Ideal.mem_prod,
    Prod.fst_sub, Prod.snd_sub]

private theorem isAdicComplete_span_singleton_prod_iff {A B : Type*} [CommRing A] [CommRing B]
    {a : A} {b : B} :
    IsAdicComplete (span {(a, b)}) (A × B) ↔
      IsAdicComplete (span {a}) A ∧ IsAdicComplete (span {b}) B := by
  rw [span_singleton_prod_eq, isAdicComplete_iff, isAdicComplete_iff, isAdicComplete_iff]
  refine ⟨fun ⟨hH, hP⟩ ↦ ⟨⟨⟨fun x hx ↦ congrArg Prod.fst <| hH.haus (x, 0) fun n ↦
      smodEq_prod_iff.mpr ⟨hx n, SModEq.refl 0⟩⟩, ⟨fun f hf ↦ ?_⟩⟩,
    ⟨⟨fun y hy ↦ congrArg Prod.snd <| hH.haus (0, y) fun n ↦
      smodEq_prod_iff.mpr ⟨SModEq.refl 0, hy n⟩⟩, ⟨fun g hg ↦ ?_⟩⟩⟩,
    fun ⟨⟨hHA, hPA⟩, ⟨hHB, hPB⟩⟩ ↦ ⟨⟨fun x hx ↦ Prod.ext
      (hHA.haus x.1 fun n ↦ (smodEq_prod_iff.mp (hx n)).1)
      (hHB.haus x.2 fun n ↦ (smodEq_prod_iff.mp (hx n)).2)⟩, ⟨fun f hf ↦ ?_⟩⟩⟩
  · obtain ⟨L, hL⟩ := hP.prec (f := fun n ↦ (f n, (0 : B))) fun hmn ↦
      smodEq_prod_iff.mpr ⟨hf hmn, SModEq.refl 0⟩
    exact ⟨L.1, fun n ↦ (smodEq_prod_iff.mp (hL n)).1⟩
  · obtain ⟨L, hL⟩ := hP.prec (f := fun n ↦ ((0 : A), g n)) fun hmn ↦
      smodEq_prod_iff.mpr ⟨SModEq.refl 0, hg hmn⟩
    exact ⟨L.2, fun n ↦ (smodEq_prod_iff.mp (hL n)).2⟩
  · obtain ⟨LA, hLA⟩ := hPA.prec (f := fun n ↦ (f n).1) fun hmn ↦
      (smodEq_prod_iff.mp (hf hmn)).1
    obtain ⟨LB, hLB⟩ := hPB.prec (f := fun n ↦ (f n).2) fun hmn ↦
      (smodEq_prod_iff.mp (hf hmn)).2
    exact ⟨(LA, LB), fun n ↦ smodEq_prod_iff.mpr ⟨hLA n, hLB n⟩⟩

private def modPProdEquiv {p : ℕ} (A B : Type*) [CommRing A] [CommRing B] :
    ModP (A × B) p ≃+* ModP A p × ModP B p :=
  (Ideal.quotEquivOfEq (show span {(p : A × B)} = (span {(p : A)}).prod (span {(p : B)}) by
    rw [show (p : A × B) = ((p : A), (p : B)) from Prod.ext rfl rfl,
      span_singleton_prod_eq])).trans
    (Ideal.quotientProdEquiv (span {(p : A)}) (span {(p : B)}))

private def preTiltMap {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)] (f : A →+* B) :
    PreTilt A p →+* PreTilt B p :=
  Perfection.map p (ModP.map p f)

private theorem coeff_preTiltMap_mk {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)] (f : A →+* B) (x : PreTilt A p) (n : ℕ)
    {a : A} (ha : Ideal.Quotient.mk (span {(p : A)}) a = PreTilt.coeff n x) :
    PreTilt.coeff n (preTiltMap f x) = Ideal.Quotient.mk (span {(p : B)}) (f a) := by
  change ModP.map p f (PreTilt.coeff n x) = _
  rw [← ha, ModP.map_mk]

private def preTiltProdInv {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)]
    (z : PreTilt A p × PreTilt B p) : PreTilt (A × B) p :=
  ⟨fun n ↦ (modPProdEquiv A B).symm (PreTilt.coeff n z.1, PreTilt.coeff n z.2),
    fun n ↦ by dsimp only; rw [← map_pow, Prod.pow_mk, PreTilt.coeff_pow_p, PreTilt.coeff_pow_p]⟩

private def preTiltProdEquiv {p : ℕ} [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
    [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)] [Fact ¬IsUnit (p : A × B)] :
    PreTilt (A × B) p ≃+* PreTilt A p × PreTilt B p where
  toFun := (preTiltMap (RingHom.fst A B)).prod (preTiltMap (RingHom.snd A B))
  invFun := preTiltProdInv
  left_inv x := PreTilt.ext fun n ↦ by
    obtain ⟨⟨a, b⟩, hab⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
    have h1 := coeff_preTiltMap_mk (RingHom.fst A B) x n hab
    have h2 := coeff_preTiltMap_mk (RingHom.snd A B) x n hab
    change (modPProdEquiv A B).symm
      (PreTilt.coeff n (preTiltMap (RingHom.fst A B) x),
        PreTilt.coeff n (preTiltMap (RingHom.snd A B) x)) = PreTilt.coeff n x
    rw [h1, h2, ← hab]
    simp [modPProdEquiv]
  right_inv := fun ⟨x, y⟩ ↦ by
    have hmk (n : ℕ) {a : A} {b : B}
        (ha : Ideal.Quotient.mk _ a = PreTilt.coeff n x)
        (hb : Ideal.Quotient.mk _ b = PreTilt.coeff n y) :
        Ideal.Quotient.mk (span {(p : A × B)}) (a, b) =
          PreTilt.coeff n (preTiltProdInv (x, y)) := by
      change Ideal.Quotient.mk _ (a, b) =
        (modPProdEquiv A B).symm (PreTilt.coeff n x, PreTilt.coeff n y)
      rw [← ha, ← hb]
      simp [modPProdEquiv]
    refine Prod.ext (PreTilt.ext fun n ↦ ?_) (PreTilt.ext fun n ↦ ?_)
    · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
      exact (coeff_preTiltMap_mk (RingHom.fst A B) _ n (hmk n ha hb)).trans ha
    · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
      exact (coeff_preTiltMap_mk (RingHom.snd A B) _ n (hmk n ha hb)).trans hb
  map_mul' := map_mul _
  map_add' := map_add _

private noncomputable def wittProdEquiv {p : ℕ} [Fact p.Prime] (R S : Type*) [CommRing R]
    [CommRing S] : WittVector p (R × S) ≃+* WittVector p R × WittVector p S where
  toFun := (WittVector.map (RingHom.fst R S)).prod (WittVector.map (RingHom.snd R S))
  invFun z := WittVector.mk p fun n ↦ (z.1.coeff n, z.2.coeff n)
  left_inv x := WittVector.ext fun n ↦ by ext <;> simp [WittVector.map_coeff]
  right_inv z := Prod.ext (WittVector.ext fun n ↦ by simp [WittVector.map_coeff])
    (WittVector.ext fun n ↦ by simp [WittVector.map_coeff])
  map_mul' := map_mul _
  map_add' := map_add _

private noncomputable def wittPreTiltProdEquiv {p : ℕ} [Fact p.Prime] (A B : Type*) [CommRing A]
    [CommRing B] [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)] [Fact ¬IsUnit (p : A × B)] :
    WittVector p (PreTilt (A × B) p) ≃+*
      WittVector p (PreTilt A p) × WittVector p (PreTilt B p) :=
  (WittVector.mapEquiv (preTiltProdEquiv (p := p) A B)).trans
    (wittProdEquiv (PreTilt A p) (PreTilt B p))

private theorem untilt_preTiltMap {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)]
    [IsAdicComplete (span {(p : A)}) A] [IsAdicComplete (span {(p : B)}) B]
    (f : A →+* B) (x : PreTilt A p) :
    (preTiltMap f x).untilt = f x.untilt := by
  refine Perfection.teichmuller_spec fun n ↦ ?_
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
  refine ⟨f z, by rw [← PreTilt.coeff_def, coeff_preTiltMap_mk f x n hz], ?_⟩
  have hA : x.untilt ≡ z ^ p ^ n [SMOD span {(p : A)} ^ (n + 1)] :=
    Perfection.teichmuller_sModEq (p := p) (I := span {(p : A)}) hz
  obtain ⟨c, hc⟩ :=
    mem_span_singleton.mp (span_singleton_pow (p : A) (n + 1) ▸ SModEq.sub_mem.mp hA)
  rw [SModEq.sub_mem, span_singleton_pow, mem_span_singleton]
  refine ⟨-f c, ?_⟩
  have hf := congrArg f hc
  rw [map_sub, map_pow, map_mul, map_pow, map_natCast] at hf
  linear_combination -hf

private theorem fontaineTheta_map_preTiltMap {p : ℕ} [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)]
    [IsAdicComplete (span {(p : A)}) A] [IsAdicComplete (span {(p : B)}) B]
    (f : A →+* B) (w : WittVector p (PreTilt A p)) :
    WittVector.fontaineTheta B p (WittVector.map (preTiltMap f) w) =
      f (WittVector.fontaineTheta A p w) := by
  apply (IsHausdorff.eq_iff_smodEq (I := span {(p : B)})).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top]
  let qB := Ideal.Quotient.mk (span {(p : B)} ^ n)
  suffices hq : qB.comp ((WittVector.fontaineTheta B p).comp (WittVector.map (preTiltMap f))) =
      qB.comp (f.comp (WittVector.fontaineTheta A p)) by
    exact SModEq.idealQuotientMk.mpr (RingHom.congr_fun hq w)
  refine WittVector.eq_of_apply_teichmuller_eq _ _ ⟨n, ?_⟩ fun x ↦ ?_
  · rw [← map_natCast qB, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (mem_span_singleton_self _) n
  · simp only [RingHom.comp_apply, WittVector.map_teichmuller,
      WittVector.fontaineTheta_teichmuller, untilt_preTiltMap]

private theorem fontaineTheta_wittPreTiltProdEquiv {p : ℕ} [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)]
    [Fact ¬IsUnit (p : A × B)] [IsAdicComplete (span {(p : A)}) A]
    [IsAdicComplete (span {(p : B)}) B] [IsAdicComplete (span {(p : A × B)}) (A × B)]
    (x : WittVector p (PreTilt (A × B) p)) :
    WittVector.fontaineTheta (A × B) p x =
      (WittVector.fontaineTheta A p (wittPreTiltProdEquiv A B x).1,
        WittVector.fontaineTheta B p (wittPreTiltProdEquiv A B x).2) := by
  have h1 : (wittPreTiltProdEquiv A B x).1 = WittVector.map (preTiltMap (RingHom.fst A B)) x :=
    WittVector.ext fun _ ↦ rfl
  have h2 : (wittPreTiltProdEquiv A B x).2 = WittVector.map (preTiltMap (RingHom.snd A B)) x :=
    WittVector.ext fun _ ↦ rfl
  refine Prod.ext ?_ ?_
  · change RingHom.fst A B (WittVector.fontaineTheta (A × B) p x) = _
    rw [h1, fontaineTheta_map_preTiltMap]
  · change RingHom.snd A B (WittVector.fontaineTheta (A × B) p x) = _
    rw [h2, fontaineTheta_map_preTiltMap]

end Helpers

namespace TauCeti.Perfectoid

/-- Unfolding characterization of `IsIntegralPerfectoid p A`. -/
@[grind =]
theorem isIntegralPerfectoid_iff (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] :
    IsIntegralPerfectoid p A ↔
      (∃ π : A, π ^ p ∣ (p : A) ∧ IsAdicComplete (span {π}) A) ∧
      Function.Surjective (fun x : ModP A p ↦ x ^ p) ∧
      ∀ (hp : ¬IsUnit (p : A)) (hc : IsAdicComplete (span {(p : A)}) A),
        let : Fact (¬IsUnit (p : A)) := ⟨hp⟩
        let := hc
        (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal :=
  ⟨fun h ↦ ⟨h.exists_adic_element, h.frobenius_surjective, h.theta_kernel_principal⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsIntegralPerfectoid

section Kernel

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- In an integral perfectoid ring `A` with `¬IsUnit (p : A)`, every generator `ξ` of
`RingHom.ker (WittVector.fontaineTheta A p)` is distinguished. -/
theorem isDistinguished_of_ker_fontaineTheta_eq_span {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = span {ξ}) : ξ.IsDistinguished := by
  have hp : p.Prime := Fact.out
  obtain ⟨π, hπp, hπc⟩ := exists_adic_element (p := p) (A := A)
  have hπjac : π ∈ Ideal.jacobson (⊥ : Ideal A) := by
    have hj := IsAdicComplete.le_jacobson (span {π}) (mem_span_singleton_self π)
    rwa [← Ideal.jacobson_bot] at hj
  obtain ⟨w, hw⟩ := PreTilt.coeff_zero_surjective (frobenius_surjective (p := p) (A := A))
    (Ideal.Quotient.mk (span {(p : A)}) π)
  have hw_jac : w ∈ Ideal.jacobson ⊥ := PreTilt.mem_jacobson_of_coeff_zero_mem hπjac hw
  have hpdvd : (p : A) ∣ w.untilt - π := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq, PreTilt.mk_untilt_eq_coeff_zero, hw]
  have hassoc : Associated π w.untilt :=
    TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson
      (Ideal.pow_mem_of_mem _ hπjac (p - 1) (Nat.sub_pos_of_lt hp.one_lt))
      (by rw [← pow_succ', Nat.sub_add_cancel hp.one_le]; exact hπp.trans hpdvd)
  obtain ⟨c, hc⟩ := hassoc.pow_pow.dvd_iff_dvd_left.mp hπp
  obtain ⟨γ, rfl⟩ := surjective_fontaineTheta (p := p) (A := A) c
  let α : WittVector p (PreTilt A p) := -(WittVector.teichmuller p (w ^ (p - 1)) * γ)
  let η : WittVector p (PreTilt A p) :=
    (p : WittVector p (PreTilt A p)) + WittVector.teichmuller p w * α
  have hη_mem : η ∈ RingHom.ker (WittVector.fontaineTheta A p) := by
    rw [RingHom.mem_ker]
    have hmul : WittVector.teichmuller p w * α = -(WittVector.teichmuller p (w ^ p) * γ) := by
      simp only [α, mul_neg, ← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [show η = p + WittVector.teichmuller p w * α from rfl, hmul, map_add, map_natCast, map_neg,
      map_mul, WittVector.fontaineTheta_teichmuller, map_pow, hc]
    ring
  rw [hξ, mem_span_singleton] at hη_mem
  obtain ⟨y, hy⟩ := hη_mem
  have hη_dist : η.IsDistinguished :=
    isDistinguished_p_add_teichmuller_mul_of_mem_jacobson hw_jac α
  have hξ_mem : WittVector.fontaineTheta A p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ mem_span_singleton_self ξ)
  have hξ0_coeff : PreTilt.coeff 0 (ξ.coeff 0) = 0 := by
    rw [← WittVector.mk_fontaineTheta, hξ_mem, map_zero]
  have hξ0_jac : ξ.coeff 0 ∈ Ideal.jacobson ⊥ :=
    PreTilt.mem_jacobson_of_coeff_zero_eq_zero hξ0_coeff
  have hξ0p_mul_jac : ξ.coeff 0 ^ p * y.coeff 1 ∈ Ring.jacobson (PreTilt A p) := by
    simpa only [Ideal.jacobson_bot] using
      Ideal.mul_mem_right (y.coeff 1) _ (Ideal.pow_mem_of_mem _ hξ0_jac p hp.pos)
  rw [WittVector.isDistinguished_iff, hy, WittVector.mul_coeff_one_charP] at hη_dist
  exact WittVector.isDistinguished_iff.mpr
    (isUnit_of_mul_isUnit_right (isUnit_of_add_isUnit_of_mem_jacobson hξ0p_mul_jac hη_dist))

/-- Every principal generator `ξ` of `RingHom.ker (WittVector.fontaineTheta A p)` in an integral
perfectoid ring `A` with `¬IsUnit (p : A)` belongs to `(WittVector p (PreTilt A p))⁰`. -/
theorem mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = span {ξ}) :
    ξ ∈ (WittVector p (PreTilt A p))⁰ :=
  (isDistinguished_of_ker_fontaineTheta_eq_span hξ).mem_nonZeroDivisors_of_perfectRing

/-- Given a principal generator `ξ` of `RingHom.ker (WittVector.fontaineTheta A p)` in an integral
perfectoid ring `A` with `¬IsUnit (p : A)`, another element `ξ'` generates `ker θ_A` iff there
exists a unique unit `u` of `WittVector p (PreTilt A p)` such that `ξ' = u * ξ`. -/
theorem ker_fontaineTheta_eq_span_iff_existsUnique_unit_mul {ξ ξ' : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = span {ξ}) :
    RingHom.ker (WittVector.fontaineTheta A p) = span {ξ'} ↔
      ∃! u : (WittVector p (PreTilt A p))ˣ, ξ' = (u : WittVector p (PreTilt A p)) * ξ := by
  have hreg := mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hξ
  rw [hξ]
  refine ⟨fun hspan ↦ ?_, fun ⟨u, hmul, _⟩ ↦ hmul ▸
    (Ideal.span_singleton_mul_left_unit u.isUnit ξ).symm⟩
  obtain ⟨u, hu⟩ := mem_span_singleton.mp (hspan ▸ mem_span_singleton_self ξ')
  obtain ⟨v, hv⟩ := mem_span_singleton.mp (hspan.symm ▸ mem_span_singleton_self ξ)
  have huv : ξ * (u * v - 1) = 0 := by linear_combination -v * hu - hv
  have huv1 : u * v = 1 := sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hreg _ huv)
  let uUnit : (WittVector p (PreTilt A p))ˣ := ⟨u, v, huv1, mul_comm v u ▸ huv1⟩
  refine ⟨uUnit, ?_, fun w hw ↦ Units.ext ?_⟩
  · change ξ' = u * ξ; rw [mul_comm]; exact hu
  · exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hreg _ (by linear_combination -hw + hu))

end Kernel

section Permanence

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]

/-- Integral perfectoidness transports forward along a ring isomorphism `A ≃+* B`. -/
theorem of_ringEquiv [IsIntegralPerfectoid p A] (e : A ≃+* B) : IsIntegralPerfectoid p B where
  exists_adic_element := by
    obtain ⟨π, hπp, hπc⟩ := exists_adic_element (p := p) (A := A)
    have hmap : (span {π}).map (e : A →+* B) = span {e π} := by
      rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom]
    exact ⟨e π, by simpa only [map_pow, map_natCast] using map_dvd e hπp,
      hmap ▸ (IsAdicComplete.congr_ringEquiv (span {π}) e).mpr hπc⟩
  frobenius_surjective := (TauCeti.surjective_pow_modP_iff (p := p) B).mpr fun b ↦ by
    obtain ⟨y, hy⟩ := exists_natCast_dvd_sub_pow (p := p) (e.symm b)
    have hdvd := map_dvd e hy
    rw [map_natCast, map_sub, map_pow, e.apply_symm_apply] at hdvd
    exact ⟨e y, hdvd⟩
  theta_kernel_principal hpB hcB := by
    let : Fact (¬IsUnit (p : B)) := ⟨hpB⟩
    let := hcB
    have hpA : ¬IsUnit (p : A) := fun hu ↦ hpB (by simpa only [map_natCast] using hu.map e)
    let : Fact (¬IsUnit (p : A)) := ⟨hpA⟩
    obtain ⟨ξ, hξ⟩ := isPrincipal_ker_fontaineTheta (p := p) (A := A)
    let eMod : ModP A p ≃+* ModP B p :=
      RingEquiv.ofRingHom (ModP.map p e.toRingHom) (ModP.map p e.symm.toRingHom)
        (Ideal.Quotient.ringHom_ext <| RingHom.ext fun b ↦ by simp)
        (Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by simp)
    let ePreTilt : PreTilt A p ≃+* PreTilt B p := Perfection.mapEquiv p eMod
    let ew := WittVector.mapEquiv (p := p) ePreTilt
    refine ⟨⟨ew ξ, ?_⟩⟩
    ext x
    rw [RingHom.mem_ker, mem_span_singleton]
    have hew : ew.symm x = WittVector.map (preTiltMap (e.symm : B →+* A)) x :=
      WittVector.ext fun n ↦ PreTilt.ext fun k ↦
        Perfection.coeff_mapEquiv_symm (p := p) eMod (x.coeff n) k
    have hx : WittVector.fontaineTheta B p x = e (WittVector.fontaineTheta A p (ew.symm x)) :=
      (e.apply_symm_apply _).symm.trans
        (congrArg e (hew ▸ (fontaineTheta_map_preTiltMap (p := p) (e.symm : B →+* A) x).symm))
    rw [hx, map_eq_zero_iff e e.injective, ← RingHom.mem_ker, hξ, mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨ew c, ew.symm.injective <| by
        rw [map_mul, ew.symm_apply_apply, ew.symm_apply_apply]; exact hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨ew.symm c, by
        simpa only [map_mul, ew.symm_apply_apply] using congrArg ew.symm hc⟩⟩

/-- Two isomorphic commutative rings are simultaneously integral perfectoid at `p`. -/
theorem isIntegralPerfectoid_congr (e : A ≃+* B) :
    IsIntegralPerfectoid p A ↔ IsIntegralPerfectoid p B :=
  ⟨fun _ ↦ of_ringEquiv e, fun _ ↦ of_ringEquiv e.symm⟩

/-- Binary products of integral perfectoid rings are integral perfectoid. -/
instance instProd [IsIntegralPerfectoid p A] [IsIntegralPerfectoid p B] :
    IsIntegralPerfectoid p (A × B) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact of_ringEquiv (p := p)
      ((RingEquiv.prodZeroRing B A).trans (RingEquiv.prodComm (R := B) (S := A)))
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact of_ringEquiv (p := p) (RingEquiv.prodZeroRing A B)
  have hpA : ¬IsUnit (p : A) := not_isUnit_natCast (p := p) (A := A)
  have hpB : ¬IsUnit (p : B) := not_isUnit_natCast (p := p) (A := B)
  let : Fact (¬IsUnit (p : A)) := ⟨hpA⟩
  let : Fact (¬IsUnit (p : B)) := ⟨hpB⟩
  refine {
    exists_adic_element := ?_
    frobenius_surjective := ?_
    theta_kernel_principal := fun hpAB hcAB ↦ ?_
  }
  · obtain ⟨πA, ⟨cA, hcA⟩, hπAc⟩ := exists_adic_element (p := p) (A := A)
    obtain ⟨πB, ⟨cB, hcB⟩, hπBc⟩ := exists_adic_element (p := p) (A := B)
    exact ⟨(πA, πB), ⟨(cA, cB), Prod.ext hcA hcB⟩,
      isAdicComplete_span_singleton_prod_iff.mpr ⟨hπAc, hπBc⟩⟩
  · refine (TauCeti.surjective_pow_modP_iff (p := p) (A × B)).mpr fun ⟨a, b⟩ ↦ ?_
    obtain ⟨ya, ca, hca⟩ := exists_natCast_dvd_sub_pow (p := p) a
    obtain ⟨yb, cb, hcb⟩ := exists_natCast_dvd_sub_pow (p := p) b
    exact ⟨(ya, yb), ⟨(ca, cb), Prod.ext hca hcb⟩⟩
  · let : Fact (¬IsUnit (p : A × B)) := ⟨hpAB⟩
    let := hcAB
    obtain ⟨ξA, hξA⟩ := isPrincipal_ker_fontaineTheta (p := p) (A := A)
    obtain ⟨ξB, hξB⟩ := isPrincipal_ker_fontaineTheta (p := p) (A := B)
    let eWitt := wittPreTiltProdEquiv (p := p) A B
    refine ⟨⟨eWitt.symm (ξA, ξB), ?_⟩⟩
    ext x
    rw [RingHom.mem_ker, mem_span_singleton, fontaineTheta_wittPreTiltProdEquiv x,
      Prod.mk_eq_zero, ← RingHom.mem_ker, ← RingHom.mem_ker, hξA, hξB, mem_span_singleton,
      mem_span_singleton]
    refine ⟨fun ⟨⟨cA, hcA⟩, ⟨cB, hcB⟩⟩ ↦ ⟨eWitt.symm (cA, cB), eWitt.injective ?_⟩, ?_⟩
    · rw [map_mul, eWitt.apply_symm_apply, eWitt.apply_symm_apply]; exact Prod.ext hcA hcB
    · rintro ⟨c, rfl⟩
      rw [map_mul, eWitt.apply_symm_apply]
      exact ⟨⟨(eWitt c).1, rfl⟩, ⟨(eWitt c).2, rfl⟩⟩

/-- If `A × B` is integral perfectoid at `p`, then its left factor `A` is integral perfectoid at
`p`. -/
theorem of_prod_left [IsIntegralPerfectoid p (A × B)] : IsIntegralPerfectoid p A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact of_subsingleton p A
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact of_ringEquiv (p := p) (RingEquiv.prodZeroRing A B).symm
  obtain ⟨⟨πA, πB⟩, ⟨c, hc⟩, hπc⟩ := exists_adic_element (p := p) (A := A × B)
  obtain ⟨hπAc, hπBc⟩ := isAdicComplete_span_singleton_prod_iff.mp hπc
  have hπAp : πA ^ p ∣ (p : A) := ⟨c.1, congrArg Prod.fst hc⟩
  have hπBp : πB ^ p ∣ (p : B) := ⟨c.2, congrArg Prod.snd hc⟩
  have : IsAdicComplete (span {(p : B)}) B :=
    IsAdicComplete.span_singleton_of_dvd ((dvd_pow_self πB (Fact.out : p.Prime).ne_zero).trans hπBp)
  have hpB : ¬IsUnit (p : B) := IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self (p : B))
  let : Fact (¬IsUnit (p : B)) := ⟨hpB⟩
  refine {
    exists_adic_element := ⟨πA, hπAp, hπAc⟩
    frobenius_surjective := (TauCeti.surjective_pow_modP_iff (p := p) A).mpr fun a ↦ by
      obtain ⟨y, d, hd⟩ := exists_natCast_dvd_sub_pow (p := p) ((a, (0 : B)) : A × B)
      exact ⟨y.1, ⟨d.1, congrArg Prod.fst hd⟩⟩
    theta_kernel_principal := fun hpA hcA ↦ ?_
  }
  let : Fact (¬IsUnit (p : A)) := ⟨hpA⟩
  let := hcA
  have hpAB : ¬IsUnit (p : A × B) := fun hu ↦
    hpA (by simpa only [map_natCast] using hu.map (RingHom.fst A B))
  let : Fact (¬IsUnit (p : A × B)) := ⟨hpAB⟩
  obtain ⟨ξ, hξ⟩ := isPrincipal_ker_fontaineTheta (p := p) (A := A × B)
  let eWitt := wittPreTiltProdEquiv (p := p) A B
  refine ⟨⟨(eWitt ξ).1, ?_⟩⟩
  ext xA
  rw [RingHom.mem_ker, mem_span_singleton]
  constructor
  · intro hxA
    have hmem : eWitt.symm (xA, 0) ∈ RingHom.ker (WittVector.fontaineTheta (A × B) p) := by
      rw [RingHom.mem_ker, fontaineTheta_wittPreTiltProdEquiv, eWitt.apply_symm_apply, hxA,
        map_zero]
      rfl
    obtain ⟨d, hd⟩ := mem_span_singleton.mp (hξ ▸ hmem)
    exact ⟨(eWitt d).1, by
      simpa only [map_mul, eWitt.apply_symm_apply, Prod.fst_mul] using
        congrArg (fun z ↦ (eWitt z).1) hd⟩
  · rintro ⟨cA, rfl⟩
    have hξ_ker : WittVector.fontaineTheta (A × B) p ξ = 0 :=
      RingHom.mem_ker.mp (hξ ▸ mem_span_singleton_self ξ)
    rw [fontaineTheta_wittPreTiltProdEquiv] at hξ_ker
    rw [map_mul, (Prod.mk_eq_zero.mp hξ_ker).1, zero_mul]

/-- If `A × B` is integral perfectoid at `p`, then its right factor `B` is integral perfectoid at
`p`. -/
theorem of_prod_right [IsIntegralPerfectoid p (A × B)] : IsIntegralPerfectoid p B :=
  have : IsIntegralPerfectoid p (B × A) := of_ringEquiv (RingEquiv.prodComm (R := A) (S := B))
  of_prod_left (p := p) (A := B) (B := A)

/-- A binary product `A × B` is integral perfectoid at `p` iff both `A` and `B` are. -/
@[grind =]
theorem isIntegralPerfectoid_prod_iff :
    IsIntegralPerfectoid p (A × B) ↔ IsIntegralPerfectoid p A ∧ IsIntegralPerfectoid p B :=
  ⟨fun _ ↦ ⟨of_prod_left (B := B), of_prod_right (A := A)⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

end Permanence

end IsIntegralPerfectoid

end TauCeti.Perfectoid

namespace TauCeti.Perfectoid

open TauCeti.Huber

namespace IsPerfectoidTateRing

/-- The power-bounded subring `R°` of a perfectoid Tate ring `R` at `p` is an integral perfectoid
ring at `p`. -/
instance instIsIntegralPerfectoidPowerBoundedSubring {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R] [IsPerfectoidTateRing p R] :
    IsIntegralPerfectoid p (powerBoundedSubring R) :=
  (isRingOfIntegralElements_powerBoundedSubring R).isIntegralPerfectoid

end IsPerfectoidTateRing

/-- Nontrivial positive and negative witnesses for `IsIntegralPerfectoid p`:
1. `powerBoundedSubring ℂ_[p] × ZMod p` is nontrivial, neither a domain nor of characteristic `p`,
   and is integral perfectoid at `p`;
2. `ℤ_[p]` is nontrivial, `(p)`-adically complete with surjective Frobenius modulo `p`, yet is not
   integral perfectoid at `p`;
3. `Polynomial (ZMod p)` is nontrivial of characteristic `p` (`0 ^ p ∣ p` and `(0)`-adically
   complete), yet is not integral perfectoid at `p`. -/
theorem exists_nontrivial_isIntegralPerfectoid_and_not (p : ℕ) [Fact p.Prime] :
    (Nontrivial (powerBoundedSubring ℂ_[p] × ZMod p) ∧
      ¬IsDomain (powerBoundedSubring ℂ_[p] × ZMod p) ∧
      (p : powerBoundedSubring ℂ_[p] × ZMod p) ≠ 0 ∧
      IsIntegralPerfectoid p (powerBoundedSubring ℂ_[p] × ZMod p)) ∧
    (Nontrivial ℤ_[p] ∧
      IsAdicComplete (span {(p : ℤ_[p])}) ℤ_[p] ∧
      Function.Surjective (fun x : ModP ℤ_[p] p ↦ x ^ p) ∧
      ¬IsIntegralPerfectoid p ℤ_[p]) ∧
    (Nontrivial (Polynomial (ZMod p)) ∧
      (0 : Polynomial (ZMod p)) ^ p ∣ (p : Polynomial (ZMod p)) ∧
      IsAdicComplete (span {(0 : Polynomial (ZMod p))}) (Polynomial (ZMod p)) ∧
      ¬IsIntegralPerfectoid p (Polynomial (ZMod p))) := by
  have hp : p.Prime := Fact.out
  refine ⟨⟨inferInstance, ?_, ?_, inferInstance⟩, ⟨inferInstance, ?_, ?_, ?_⟩,
    ⟨inferInstance, ?_, inferInstance, ?_⟩⟩
  · intro hdom
    have hmul : ((1, 0) : powerBoundedSubring ℂ_[p] × ZMod p) * (0, 1) = 0 := by ext <;> simp
    exact (mul_eq_zero.mp hmul).elim (fun h1 ↦ one_ne_zero (congrArg Prod.fst h1))
      (fun h2 ↦ one_ne_zero (congrArg Prod.snd h2))
  · exact fun hp0 ↦ (Nat.cast_ne_zero.mpr hp.ne_zero)
      (congrArg Subtype.val (congrArg Prod.fst hp0) : (p : ℂ_[p]) = 0)
  · rw [← _root_.PadicInt.maximalIdeal_eq_span_p]; infer_instance
  · refine (TauCeti.surjective_pow_modP_iff (p := p) ℤ_[p]).mpr fun x ↦ ?_
    let r : ZMod p := _root_.PadicInt.toZMod x
    have hk : (p : ℤ_[p]) ∣ x - r.val := by
      rw [← mem_span_singleton, ← _root_.PadicInt.maximalIdeal_eq_span_p,
        ← _root_.PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    have hfermat : (p : ℤ_[p]) ∣ (r.val : ℤ_[p]) - (r.val : ℤ_[p]) ^ p := by
      rw [← mem_span_singleton, ← _root_.PadicInt.maximalIdeal_eq_span_p,
        ← _root_.PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, map_natCast,
        ZMod.pow_card, sub_self]
    exact ⟨r.val, by convert dvd_add hk hfermat using 1; ring⟩
  · intro hperf
    obtain ⟨π, ⟨b, hb⟩, hπc⟩ := hperf.exists_adic_element
    have hnu : ¬IsUnit π :=
      IsAdicComplete.not_isUnit_of_mem (I := span {π}) (mem_span_singleton_self π)
    have hmem : π ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal π).mpr (mem_nonunits_iff.mpr hnu)
    rw [_root_.PadicInt.maximalIdeal_eq_span_p, mem_span_singleton] at hmem
    obtain ⟨a, rfl⟩ := hmem
    have h1 : (p : ℤ_[p]) * 1 = (p : ℤ_[p]) * ((p : ℤ_[p]) ^ (p - 1) * a ^ p * b) := by
      calc
        (p : ℤ_[p]) * 1 = (p * a) ^ p * b := (mul_one _).trans hb
        _ = p * (p ^ (p - 1) * a ^ p * b) := by
          rw [mul_pow, ← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    have h2 : (p : ℤ_[p]) ^ (p - 1) * (a ^ p * b) = 1 := by
      have hcancel := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) h1
      linear_combination -hcancel
    have hp_u : IsUnit (p : ℤ_[p]) :=
      (isUnit_pow_iff (Nat.sub_pos_of_lt hp.one_lt).ne').mp (isUnit_iff_exists_inv.mpr ⟨_, h2⟩)
    exact mem_nonunits_iff.mp (_root_.PadicInt.p_nonunit (p := p)) hp_u
  · rw [CharP.cast_eq_zero (Polynomial (ZMod p)) p]; exact dvd_zero _
  · intro hperf
    obtain ⟨q, hq⟩ := (TauCeti.surjective_pow_modP_iff (p := p) (Polynomial (ZMod p))).mp
      hperf.frobenius_surjective (Polynomial.X : Polynomial (ZMod p))
    rw [CharP.cast_eq_zero (Polynomial (ZMod p)) p, zero_dvd_iff, sub_eq_zero] at hq
    have hd := congrArg Polynomial.derivative hq
    rw [Polynomial.derivative_X, Polynomial.derivative_pow,
      CharP.cast_eq_zero (ZMod p) p, map_zero, zero_mul, zero_mul] at hd
    exact one_ne_zero hd

end TauCeti.Perfectoid
