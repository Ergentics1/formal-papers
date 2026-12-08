module

public import PaperLib.Analysis.PositiveOperator.Basic
public import PaperLib.Analysis.PositiveOperator.Cordes
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.RingInverseOrder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Operator Convexity, Convex-Combination Norm Bounds, and Operator Young Inequalities

This module develops operator convexity of real powers in $C^*$-algebras,
Aujla–Silva convex-combination norm inequalities for monotone convex functions in the continuous
functional calculus, and Hirzallah–Kittaneh operator Young norm inequalities:

1. **Operator convexity of fractional powers (`namespace CFC`)**:
   - `CFC.convexOn_nnrpow_of_mem_Icc_one_two`:
     $a \mapsto a^p$ is operator convex on $\{a \in A \mid 0 \le a\}$ for $p \in [1, 2]$, proved
     via the Löwner integral representation over resolvent kernels $(t + a)^{-1}$.
2. **Aujla–Silva convex-combination norm bounds (`CStarAlgebra`, `ContinuousLinearMap`)**:
   - `CStarAlgebra.norm_cfc_of_monotoneOn` and `ContinuousLinearMap.norm_cfc_of_monotoneOn`:
     $\|\mathrm{cfc}\,f\,a\| = f(\|a\|)$ for continuous nonnegative nondecreasing $f$ on
     $[0, \infty)$ and $0 \le a$ in a nontrivial unital $C^*$-algebra (or complex Hilbert space).
   - `CStarAlgebra.norm_cfc_weightedAdd_le` and `ContinuousLinearMap.norm_cfc_weightedAdd_le`:
     $\|\mathrm{cfc}\,f\,((1 - t) a + t b)\| \le
     \|(1 - t)\,\mathrm{cfc}\,f\,a + t\,\mathrm{cfc}\,f\,b\|$
     for $0 \le a, b$, $t \in [0, 1]$, and nonnegative nondecreasing convex $f$ on $[0, \infty)$,
     together with `CStarAlgebra.norm_cfc_sub_le_norm_cfc_add`.
3. **Hirzallah–Kittaneh operator Young and Bhatia–Kittaneh norm inequalities**:
   - `CStarAlgebra.norm_rpow_mul_rpow_le_young` and
     `CStarAlgebra.norm_rpow_mul_rpow_le_young_rpow`:
     $\|X^{1/p} Y^{1/q}\| \le \|\frac{1}{p} X + \frac{1}{q} Y\|$ for $0 \le X, Y$ and conjugate
     exponents $(p, q)$, plus its Cordes power-interpolated extension
     $\|X^{s/p} Y^{s/q}\| \le \|\frac{1}{p} X + \frac{1}{q} Y\|^s$ for $s \in [0, 1]$.
   - `CStarAlgebra.norm_mul_le_norm_rpow_half_add`,
     `CStarAlgebra.norm_mul_le_half_norm_sq_add_sq`,
     `CStarAlgebra.two_mul_norm_mul_le_norm_sq_add_sq`, and complex Hilbert-space specializations
     `ContinuousLinearMap.norm_comp_le_half_norm_sq_add_sq`,
     `ContinuousLinearMap.norm_comp_le_norm_rpow_half_add`, and
     `ContinuousLinearMap.norm_comp_le_norm_rpow_modulus_add`.
4. **Two-dimensional sharpness and strictness witnesses on `EuclideanSpace ℂ (Fin 2)`**:
   - `ContinuousLinearMap.exists_rpow_three_not_convexOn_finTwo`: $a \mapsto a^3$ fails operator
     convexity on strictly positive $2 \times 2$ operators.
   - `ContinuousLinearMap.exists_norm_comp_lt_half_norm_sq_add_sq_finTwo`: strict inequality in
     the Bhatia–Kittaneh operator arithmetic-geometric norm bound for noncommuting projections.

## Main declarations

* `CFC.convexOn_nnrpow_of_mem_Icc_one_two`
* `CStarAlgebra.norm_cfc_of_monotoneOn`
* `CStarAlgebra.norm_cfc_weightedAdd_le`
* `CStarAlgebra.norm_cfc_sub_le_norm_cfc_add`
* `ContinuousLinearMap.norm_cfc_of_monotoneOn`
* `ContinuousLinearMap.norm_cfc_weightedAdd_le`
* `CStarAlgebra.norm_rpow_mul_rpow_le_young`
* `CStarAlgebra.norm_rpow_mul_rpow_le_young_rpow`
* `CStarAlgebra.norm_mul_le_norm_rpow_half_add`
* `CStarAlgebra.norm_mul_le_half_norm_sq_add_sq`
* `CStarAlgebra.two_mul_norm_mul_le_norm_sq_add_sq`
* `ContinuousLinearMap.norm_comp_le_half_norm_sq_add_sq`
* `ContinuousLinearMap.norm_comp_le_norm_rpow_half_add`
* `ContinuousLinearMap.norm_comp_le_norm_rpow_modulus_add`
* `ContinuousLinearMap.exists_rpow_three_not_convexOn_finTwo`
* `ContinuousLinearMap.exists_norm_comp_lt_half_norm_sq_add_sq_finTwo`
-/

public section

open Filter Topology
open scoped InnerProduct InnerProductSpace NNReal CStarAlgebra

/-! ### 1. Operator Convexity ($p \in [1, 2]$) -/

namespace CFC

section OperatorConvexity

private lemma convexOn_cfc_rpowIntegrand₁₂ {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (p : ℝ) {t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ (Set.Ici (0 : A)) (cfc (Real.rpowIntegrand₁₂ p t)) := by
  have h₁ : (Set.Ici (0 : A)).EqOn (cfc (Real.rpowIntegrand₁₂ p t))
      (fun x : A ↦ t ^ (p - 1) • (t⁻¹ • x + t • Ring.inverse (algebraMap ℝ A t + x) - 1)) := by
    intro x (hx : 0 ≤ x)
    have hspec_ne : ∀ r ∈ spectrum ℝ x, t + r ≠ 0 :=
      fun r hr ↦ by linarith [spectrum_nonneg_of_nonneg hx hr]
    have hinv_cont : ContinuousOn (fun z : ℝ ↦ (t + z)⁻¹) (spectrum ℝ x) :=
      (continuousOn_const.add continuousOn_id).inv₀ hspec_ne
    calc cfc (Real.rpowIntegrand₁₂ p t) x
        = t ^ (p - 1) • cfc (fun z : ℝ ↦ t⁻¹ * z + t * (t + z)⁻¹ - 1) x :=
          cfc_smul (R := ℝ) (t ^ (p - 1)) _ x
            (((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hinv_cont)).sub
              continuousOn_const)
      _ = t ^ (p - 1) • (cfc (fun z : ℝ ↦ t⁻¹ * z + t * (t + z)⁻¹) x - 1) := by
          rw [cfc_sub (fun z : ℝ ↦ t⁻¹ * z + t * (t + z)⁻¹) (fun _ : ℝ ↦ 1) x
            ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hinv_cont))
            continuousOn_const, cfc_const_one ℝ x hx.isSelfAdjoint]
      _ = t ^ (p - 1) • (t⁻¹ • x + t • Ring.inverse (algebraMap ℝ A t + x) - 1) := by
          rw [cfc_add x (fun z : ℝ ↦ t⁻¹ * z) (fun z : ℝ ↦ t * (t + z)⁻¹)
            (continuousOn_const.mul continuousOn_id) (continuousOn_const.mul hinv_cont),
            cfc_const_mul_id t⁻¹ x hx.isSelfAdjoint,
            cfc_const_mul t (fun z : ℝ ↦ (t + z)⁻¹) x hinv_cont,
            cfc_inv (fun z : ℝ ↦ t + z) x hspec_ne (continuousOn_const.add continuousOn_id)
              hx.isSelfAdjoint,
            cfc_add x (fun _ : ℝ ↦ t) (fun z : ℝ ↦ z) continuousOn_const continuousOn_id,
            cfc_const t x hx.isSelfAdjoint, cfc_id' ℝ x hx.isSelfAdjoint]
  refine ConvexOn.congr ?_ h₁.symm
  refine ConvexOn.smul (by positivity) ?_
  have hlin : ConvexOn ℝ (Set.Ici (0 : A)) (fun x : A ↦ t⁻¹ • x - 1) :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ le_of_eq <| by
      simp only [sub_eq_add_neg]
      rw [smul_add, smul_add, smul_add, smul_comm a t⁻¹ x, smul_comm b t⁻¹ y,
        add_add_add_comm, ← add_smul a b (-1 : A), hab, one_smul]⟩
  have hsum := hlin.add ((CStarAlgebra.convexOn_ringInverse_algebraMap_add ht).smul ht.le)
  rwa [show (fun x : A ↦ t⁻¹ • x - 1) + (fun x : A ↦ t • Ring.inverse (algebraMap ℝ A t + x)) =
      fun x : A ↦ t⁻¹ • x + t • Ring.inverse (algebraMap ℝ A t + x) - 1 by
    ext x; simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]] at hsum

private lemma convexOn_cfcₙ_rpowIntegrand₁₂ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (p : ℝ) {t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ (Set.Ici (0 : A)) (cfcₙ (Real.rpowIntegrand₁₂ p t)) := by
  apply CStarAlgebra.convexOn_cfcₙ_of_convexOn_cfc
  refine ConvexOn.subset (convexOn_cfc_rpowIntegrand₁₂ p ht) CStarAlgebra.inr_map_Ici_zero
    (Convex.linear_image (convex_Ici _) (Unitization.inrHom ℝ ℂ A))

/-- **Operator convexity of `a ↦ a ^ p` for `p ∈ [1, 2]`** (non-unital `ℝ≥0` power): in any
non-unital $C^*$-algebra, `a ↦ a ^ p` is operator convex on `{a : A | 0 ≤ a}` whenever
`1 ≤ p` and `p ≤ 2`. -/
theorem convexOn_nnrpow_of_mem_Icc_one_two {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ConvexOn ℝ {a : A | 0 ≤ a} (fun a ↦ a ^ p) := by
  change ConvexOn ℝ (Set.Ici (0 : A)) (fun a : A ↦ a ^ p)
  rcases hp1.eq_or_lt with rfl | hp1_lt
  · exact ConvexOn.congr (convexOn_id (convex_Ici (0 : A))) nnrpow_one_eqOn.symm
  rcases hp2.eq_or_lt with rfl | hp2_lt
  · refine ⟨convex_Ici 0, fun a (ha : 0 ≤ a) b (hb : 0 ≤ b) u v hu hv huv ↦ ?_⟩
    have hdiff_nn : 0 ≤ (u * v) • ((a - b) * (a - b)) := smul_nonneg (mul_nonneg hu hv) (by
      calc 0 ≤ star (a - b) * (a - b) := star_mul_self_nonneg _
        _ = (a - b) * (a - b) := by rw [(ha.isSelfAdjoint.sub hb.isSelfAdjoint).star_eq])
    have hid : u • (a * a) + v • (b * b) - (u • a + v • b) * (u • a + v • b) =
        (u * v) • ((a - b) * (a - b)) := by
      have huv' : v = 1 - u := by linarith
      subst huv'
      simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_sub, sub_smul, one_smul, smul_smul, mul_one]
      abel
    dsimp only
    rw [nnrpow_two a ha, nnrpow_two b hb,
      nnrpow_two _ (add_nonneg (smul_nonneg hu ha) (smul_nonneg hv hb)), ← sub_nonneg, hid]
    exact hdiff_nn
  · obtain ⟨μ, hμ⟩ := exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₁₂ A ⟨hp1_lt, hp2_lt⟩
    refine ConvexOn.congr (MeasureTheory.integral_convexOn_of_integrand_ae (convex_Ici _) ?_
      fun a ha ↦ (hμ a ha).1) (fun a ha ↦ (hμ a ha).2.symm)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact convexOn_cfcₙ_rpowIntegrand₁₂ p ht

/-- **Operator convexity of `a ↦ a ^ p` for `p ∈ [1, 2]`**: in any unital $C^*$-algebra,
`a ↦ a ^ p` is operator convex on `{a : A | 0 ≤ a}` whenever `p ∈ [1, 2]`. -/
private theorem convexOn_rpow_of_mem_Icc_one_two {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    ConvexOn ℝ {a : A | 0 ≤ a} (fun a ↦ a ^ p) := by
  let q : ℝ≥0 := ⟨p, zero_le_one.trans hp.1⟩
  exact (convexOn_nnrpow_of_mem_Icc_one_two (A := A) (p := q)
    (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)).congr
    fun _ _ ↦ nnrpow_eq_rpow (by exact_mod_cast zero_lt_one.trans_le hp.1)

end OperatorConvexity

end CFC

/-! ### 2. Aujla–Silva Convex-Combination Norm Bounds -/

namespace CStarAlgebra

section WeightedNorm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma continuousOn_Ici_of_convexOn_of_monotoneOn {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0)) :
    ContinuousOn f (Set.Ici 0) := by
  refine hf_conv.continuousOn_Ici ?_
  have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio 1, Iio_mem_nhds zero_lt_one, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  have hlo : ∀ᶠ x in 𝓝[≥] (0 : ℝ), f 0 ≤ f x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
    exact hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
  have hhi : ∀ᶠ x in 𝓝[≥] (0 : ℝ), f x ≤ (1 - x) * f 0 + x * f 1 := by
    filter_upwards [hmem] with x hx
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    simpa using hf_conv.2 (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (zero_le_one : (1 : ℝ) ∈ Set.Ici 0) h1x hx.1 (sub_add_cancel 1 x)
  have htend_hi : Tendsto (fun x : ℝ ↦ (1 - x) * f 0 + x * f 1) (𝓝[≥] 0) (𝓝 (f 0)) := by
    have hc : Continuous (fun x : ℝ ↦ (1 - x) * f 0 + x * f 1) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Set.Ici 0) (x := 0)).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi hlo hhi

/-- For a continuous nonnegative nondecreasing function `f` on `[0, ∞)` and `0 ≤ a` in a
nontrivial unital $C^*$-algebra, `‖cfc f a‖ = f ‖a‖`. -/
theorem norm_cfc_of_monotoneOn [Nontrivial A] {a : A} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_nn : ∀ t ∈ Set.Ici 0, 0 ≤ f t) : ‖cfc f a‖ = f ‖a‖ := by
  have hspec_sub : spectrum ℝ a ⊆ Set.Ici 0 := fun r hr ↦ spectrum_nonneg_of_nonneg ha hr
  have hle : ‖cfc f a‖ ≤ f ‖a‖ := norm_cfc_le (hf_nn ‖a‖ (norm_nonneg a)) fun r hr ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn r (hspec_sub hr))]
    exact hf_mono (hspec_sub hr) (norm_nonneg a)
      ((Real.le_norm_self r).trans (spectrum.norm_le_norm_of_mem hr))
  have hge : f ‖a‖ ≤ ‖cfc f a‖ := by
    have hval := norm_apply_le_norm_cfc f a (norm_mem_spectrum_of_nonneg a ha)
      (hf_cont.mono hspec_sub)
    rwa [Real.norm_eq_abs, abs_of_nonneg (hf_nn ‖a‖ (norm_nonneg a))] at hval
  exact le_antisymm hle hge

/-- **Aujla–Silva convex-combination norm inequality**: in any unital $C^*$-algebra, for `0 ≤ a`,
`0 ≤ b`, `t ∈ [0, 1]`, and a nonnegative nondecreasing convex function `f` on `[0, ∞)`,
`‖cfc f ((1 - t) • a + t • b)‖ ≤ ‖(1 - t) • cfc f a + t • cfc f b‖`. -/
theorem norm_cfc_weightedAdd_le {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_nn : ∀ s ∈ Set.Ici 0, 0 ≤ f s) :
    ‖cfc f ((1 - t) • a + t • b)‖ ≤ ‖(1 - t) • cfc f a + t • cfc f b‖ := by
  cases subsingleton_or_nontrivial A with
  | inl hsub =>
    exact (norm_eq_zero.mpr (Subsingleton.elim _ 0)).le.trans (norm_nonneg _)
  | inr hnontriv =>
    have hf_cont : ContinuousOn f (Set.Ici 0) :=
      continuousOn_Ici_of_convexOn_of_monotoneOn hf_conv hf_mono
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    set d : A := (1 - t) • a + t • b
    have hd : 0 ≤ d := add_nonneg (smul_nonneg h1t ha) (smul_nonneg ht.1 hb)
    set R : A := (1 - t) • cfc f a + t • cfc f b
    have hfa_nn : 0 ≤ cfc f a := cfc_nonneg fun r hr ↦ hf_nn r (spectrum_nonneg_of_nonneg ha hr)
    have hfb_nn : 0 ≤ cfc f b := cfc_nonneg fun r hr ↦ hf_nn r (spectrum_nonneg_of_nonneg hb hr)
    have hR_nn : 0 ≤ R := add_nonneg (smul_nonneg h1t hfa_nn) (smul_nonneg ht.1 hfb_nn)
    rw [norm_cfc_of_monotoneOn hd hf_cont hf_mono hf_nn]
    by_contra! hlt
    set α : ℝ := (‖R‖ + f ‖d‖) / 2
    have hα_lt : α < f ‖d‖ := by dsimp [α]; linarith
    obtain ⟨m, k, hmk_le, hmk_eq⟩ :=
      hf_conv.exists_affine_le_of_lt_real (norm_nonneg d) hα_lt isClosed_Ici
        hf_cont.lowerSemicontinuousOn
    have haff_cfc : ∀ x : A, 0 ≤ x →
        m • x + algebraMap ℝ A k = cfc (fun y : ℝ ↦ m * y + k) x := fun x hx ↦ by
      rw [cfc_add x (fun y : ℝ ↦ m * y) (fun _ : ℝ ↦ k) (by fun_prop) continuousOn_const,
        cfc_const_mul m (fun y : ℝ ↦ y) x continuousOn_id,
        cfc_id' ℝ x hx.isSelfAdjoint, cfc_const k x hx.isSelfAdjoint]
    have haff_le : ∀ x : A, 0 ≤ x → m • x + algebraMap ℝ A k ≤ cfc f x := fun x hx ↦ by
      rw [haff_cfc x hx]
      exact cfc_mono (f := fun y : ℝ ↦ m * y + k) (g := f)
        (fun y hy ↦ hmk_le y (spectrum_nonneg_of_nonneg hx hy))
        (by fun_prop) (hf_cont.mono fun y hy ↦ spectrum_nonneg_of_nonneg hx hy)
    have hcomb_le : m • d + algebraMap ℝ A k ≤ R := by
      have hlin : (1 - t) • (m • a + algebraMap ℝ A k) + t • (m • b + algebraMap ℝ A k) =
          m • d + algebraMap ℝ A k := by
        dsimp [d]
        rw [smul_add, smul_add, smul_add, smul_comm (1 - t) m a, smul_comm t m b,
          add_add_add_comm, ← add_smul (1 - t) t (algebraMap ℝ A k), sub_add_cancel, one_smul]
      rw [← hlin]
      exact add_le_add (smul_le_smul_of_nonneg_left (haff_le a ha) h1t)
        (smul_le_smul_of_nonneg_left (haff_le b hb) ht.1)
    have hle_norm : cfc (fun y : ℝ ↦ m * y + k) d ≤ algebraMap ℝ A ‖R‖ := by
      rw [← haff_cfc d hd]
      exact hcomb_le.trans hR_nn.isSelfAdjoint.le_algebraMap_norm_self
    have hmem : m * ‖d‖ + k ∈ spectrum ℝ (cfc (fun y : ℝ ↦ m * y + k) d) := by
      rw [cfc_map_spectrum (fun y : ℝ ↦ m * y + k) d hd.isSelfAdjoint (by fun_prop)]
      exact ⟨‖d‖, norm_mem_spectrum_of_nonneg d hd, rfl⟩
    have hα_le : α ≤ ‖R‖ := hmk_eq ▸
      (le_algebraMap_iff_spectrum_le IsSelfAdjoint.cfc).mp hle_norm (m * ‖d‖ + k) hmem
    dsimp [α] at hα_le
    linarith

/-- For `0 ≤ a`, `0 ≤ b` in a unital $C^*$-algebra and a function `f : ℝ → ℝ` nonnegative on
`[0, ∞)`, `‖cfc f a - cfc f b‖ ≤ ‖cfc f a + cfc f b‖`. -/
theorem norm_cfc_sub_le_norm_cfc_add {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf_nn : ∀ s ∈ Set.Ici 0, 0 ≤ f s) :
    ‖cfc f a - cfc f b‖ ≤ ‖cfc f a + cfc f b‖ :=
  norm_sub_le_norm_add_of_nonneg
    (cfc_nonneg fun r hr ↦ hf_nn r (spectrum_nonneg_of_nonneg ha hr))
    (cfc_nonneg fun r hr ↦ hf_nn r (spectrum_nonneg_of_nonneg hb hr))

end WeightedNorm

end CStarAlgebra

namespace ContinuousLinearMap

section WeightedNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a continuous nonnegative nondecreasing function `f` on `[0, ∞)` and `0 ≤ P` on a
nontrivial complex Hilbert space `H`, `‖cfc f P‖ = f ‖P‖`. -/
theorem norm_cfc_of_monotoneOn [Nontrivial H] {P : H →L[ℂ] H} (hP : 0 ≤ P) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_nn : ∀ t ∈ Set.Ici 0, 0 ≤ f t) : ‖cfc f P‖ = f ‖P‖ :=
  CStarAlgebra.norm_cfc_of_monotoneOn hP hf_cont hf_mono hf_nn

/-- **Aujla–Silva convex-combination norm inequality** for positive bounded operators on a complex
Hilbert space `H`: for `0 ≤ A`, `0 ≤ B`, `t ∈ [0, 1]`, and a nonnegative nondecreasing convex
function `f` on `[0, ∞)`,
`‖cfc f ((1 - t) • A + t • B)‖ ≤ ‖(1 - t) • cfc f A + t • cfc f B‖`. -/
theorem norm_cfc_weightedAdd_le {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_nn : ∀ s ∈ Set.Ici 0, 0 ≤ f s) :
    ‖cfc f ((1 - t) • A + t • B)‖ ≤ ‖(1 - t) • cfc f A + t • cfc f B‖ :=
  CStarAlgebra.norm_cfc_weightedAdd_le hA hB ht hf_conv hf_mono hf_nn

end WeightedNorm

end ContinuousLinearMap

/-! ### 3. Hirzallah–Kittaneh Operator Young Norm Inequalities -/

namespace CStarAlgebra

section OperatorYoung

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma rpow_smul_of_pos {a : A} (ha : 0 ≤ a) {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r) :
    (c • a) ^ r = (c ^ r) • (a ^ r) := by
  rw [CFC.rpow_eq_cfc_real (smul_nonneg hc.le ha), CFC.rpow_eq_cfc_real ha,
    ← cfc_const_mul_id c a ha.isSelfAdjoint,
    ← cfc_comp' (fun u : ℝ ↦ u ^ r) (fun t : ℝ ↦ c * t) a
      (Real.continuous_rpow_const hr.le).continuousOn (by fun_prop) ha.isSelfAdjoint,
    ← cfc_smul (R := ℝ) (c ^ r) (fun t : ℝ ↦ t ^ r) a
      (Real.continuous_rpow_const hr.le).continuousOn]
  exact cfc_congr fun t ht ↦ by
    simp only [smul_eq_mul, Real.mul_rpow hc.le (spectrum_nonneg_of_nonneg ha ht)]

private lemma norm_rpow_mul_rpow_le_one_of_two_le {p q : ℝ} (hpq : p.HolderConjugate q)
    (hp2 : 2 ≤ p) {X Y : A} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hsum : (1 / p) • X + (1 / q) • Y ≤ 1) : ‖X ^ (1 / p) * Y ^ (1 / q)‖ ≤ 1 := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hX_le : X ≤ p • (1 - (1 / q) • Y) := by
    have h2 := smul_le_smul_of_nonneg_left (le_sub_iff_add_le.mpr hsum) hp_pos.le
    simpa [smul_smul, hp_pos.ne'] using h2
  have hconj := (CFC.rpow_nonneg (a := Y) (y := 1 / q)).isSelfAdjoint.conjugate_le_conjugate
    (CFC.rpow_le_rpow ⟨by positivity, (div_le_one hp_pos).mpr hp2⟩ hX_le)
  have hY_spec : ∀ t ∈ spectrum ℝ Y, 0 ≤ t ∧ t ≤ q := fun t ht ↦ by
    refine ⟨spectrum_nonneg_of_nonneg hY ht, ?_⟩
    have hYq : (1 / q) • Y ≤ 1 :=
      (le_add_of_nonneg_left (smul_nonneg (by positivity) hX)).trans hsum
    have hY_le_q : Y ≤ algebraMap ℝ A q := by
      have h2 := smul_le_smul_of_nonneg_left hYq hq_pos.le
      simpa [smul_smul, hq_pos.ne', Algebra.algebraMap_eq_smul_one] using h2
    exact (le_algebraMap_iff_spectrum_le hY.isSelfAdjoint).mp hY_le_q t ht
  have h_lin : p • (1 - (1 / q) • Y) = cfc (fun t : ℝ ↦ p * (1 - t / q)) Y := by
    rw [cfc_const_mul p (fun t : ℝ ↦ 1 - t / q) Y (by fun_prop),
      cfc_sub (fun _ : ℝ ↦ 1) (fun t : ℝ ↦ t / q) Y continuousOn_const (by fun_prop),
      cfc_const_one ℝ Y hY.isSelfAdjoint]
    have hdiv : cfc (fun t : ℝ ↦ t / q) Y = (1 / q) • Y := by
      have heq : (fun t : ℝ ↦ t / q) = fun t : ℝ ↦ (1 / q) * t := by ext t; ring
      rw [heq, cfc_const_mul (1 / q) (fun t : ℝ ↦ t) Y continuousOn_id,
        cfc_id' ℝ Y hY.isSelfAdjoint]
    rw [hdiv]
  have h_pow : (p • (1 - (1 / q) • Y)) ^ (2 / p) =
      cfc (fun t : ℝ ↦ (p * (1 - t / q)) ^ (2 / p)) Y := by
    rw [h_lin, CFC.rpow_eq_cfc_real (cfc_nonneg fun t ht ↦ mul_nonneg hp_pos.le
      (sub_nonneg.mpr ((div_le_one hq_pos).mpr (hY_spec t ht).2)))]
    exact (cfc_comp' (fun u : ℝ ↦ u ^ (2 / p)) (fun t : ℝ ↦ p * (1 - t / q)) Y
      (Real.continuous_rpow_const (by positivity)).continuousOn (by fun_prop)
      hY.isSelfAdjoint).symm
  have hrhs_cfc : Y ^ (1 / q) * (p • (1 - (1 / q) • Y)) ^ (2 / p) * Y ^ (1 / q) =
      cfc (fun t : ℝ ↦ t ^ (1 / q) * (p * (1 - t / q)) ^ (2 / p) * t ^ (1 / q)) Y := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ (1 / q)) (spectrum ℝ Y) :=
      (Real.continuous_rpow_const (by positivity)).continuousOn
    have hc2 : ContinuousOn (fun t : ℝ ↦ (p * (1 - t / q)) ^ (2 / p)) (spectrum ℝ Y) :=
      ((Real.continuous_rpow_const (by positivity)).comp (by fun_prop)).continuousOn
    rw [h_pow, CFC.rpow_eq_cfc_real hY,
      cfc_mul (fun t : ℝ ↦ t ^ (1 / q) * (p * (1 - t / q)) ^ (2 / p))
        (fun t : ℝ ↦ t ^ (1 / q)) Y (hc1.mul hc2) hc1,
      cfc_mul (fun t : ℝ ↦ t ^ (1 / q))
        (fun t : ℝ ↦ (p * (1 - t / q)) ^ (2 / p)) Y hc1 hc2]
  have hrhs_le_one : Y ^ (1 / q) * (p • (1 - (1 / q) • Y)) ^ (2 / p) * Y ^ (1 / q) ≤ 1 := by
    rw [hrhs_cfc]
    refine cfc_le_one _ Y fun t ht ↦ ?_
    obtain ⟨ht0, htq⟩ := hY_spec t ht
    have hpt_nn : 0 ≤ p * (1 - t / q) := mul_nonneg hp_pos.le (sub_nonneg.mpr
      ((div_le_one hq_pos).mpr htq))
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / q)
      (by positivity : 0 ≤ 1 / p) ht0 hpt_nn
      (by simpa [one_div, add_comm] using hpq.inv_add_inv_eq_one)
    rw [show (1 / q) * t + (1 / p) * (p * (1 - t / q)) = 1 by
      field_simp [hp_pos.ne', hq_pos.ne']; ring] at hamgm
    calc t ^ (1 / q) * (p * (1 - t / q)) ^ (2 / p) * t ^ (1 / q)
        = (t ^ (1 / q) * (p * (1 - t / q)) ^ (1 / p)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_two ((p * (1 - t / q)) ^ (1 / p)), ← Real.rpow_mul hpt_nn,
              show (1 / p) * 2 = 2 / p by ring]; ring
      _ ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) hamgm 2
  have hX_sq : X ^ (2 / p) = X ^ (1 / p) * X ^ (1 / p) := by
    rw [CFC.rpow_eq_cfc_real hX, CFC.rpow_eq_cfc_real hX,
      ← cfc_mul _ _ X (Real.continuous_rpow_const (by positivity)).continuousOn
        (Real.continuous_rpow_const (by positivity)).continuousOn]
    refine cfc_congr fun t ht ↦ ?_
    rcases (spectrum_nonneg_of_nonneg hX ht).eq_or_lt with rfl | ht_pos
    · rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
    · rw [← Real.rpow_add ht_pos]; congr 1; ring
  have hlhs_eq : Y ^ (1 / q) * X ^ (2 / p) * Y ^ (1 / q) =
      star (X ^ (1 / p) * Y ^ (1 / q)) * (X ^ (1 / p) * Y ^ (1 / q)) := by
    rw [star_mul, (CFC.rpow_nonneg (a := X) (y := 1 / p)).isSelfAdjoint.star_eq,
      (CFC.rpow_nonneg (a := Y) (y := 1 / q)).isSelfAdjoint.star_eq, hX_sq]
    simp only [mul_assoc]
  have hsq_le : ‖X ^ (1 / p) * Y ^ (1 / q)‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr
      (hlhs_eq ▸ hconj.trans hrhs_le_one)
  nlinarith [norm_nonneg (X ^ (1 / p) * Y ^ (1 / q))]

/-- **Hirzallah–Kittaneh operator Young norm inequality** (positive-operator form): for `0 ≤ X`,
`0 ≤ Y` in a unital $C^*$-algebra and conjugate exponents `p.HolderConjugate q`,
`‖X ^ (1 / p) * Y ^ (1 / q)‖ ≤ ‖(1 / p) • X + (1 / q) • Y‖`. -/
theorem norm_rpow_mul_rpow_le_young {p q : ℝ} (hpq : p.HolderConjugate q) {X Y : A}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ‖X ^ (1 / p) * Y ^ (1 / q)‖ ≤ ‖(1 / p) • X + (1 / q) • Y‖ := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set m : ℝ := ‖(1 / p) • X + (1 / q) • Y‖ + ε
  have hm_pos : 0 < m := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
  set X' : A := m⁻¹ • X
  set Y' : A := m⁻¹ • Y
  have hX' : 0 ≤ X' := smul_nonneg (inv_nonneg.mpr hm_pos.le) hX
  have hY' : 0 ≤ Y' := smul_nonneg (inv_nonneg.mpr hm_pos.le) hY
  have hnorm1 : ‖(1 / p) • X' + (1 / q) • Y'‖ ≤ 1 := by
    have hid : (1 / p) • X' + (1 / q) • Y' = m⁻¹ • ((1 / p) • X + (1 / q) • Y) := by
      dsimp only [X', Y']
      rw [smul_add, smul_comm (1 / p) m⁻¹ X, smul_comm (1 / q) m⁻¹ Y]
    rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    exact (inv_mul_le_one₀ hm_pos).mpr (by dsimp [m]; linarith)
  have hle1_op := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (add_nonneg (smul_nonneg (by positivity) hX') (smul_nonneg (by positivity) hY'))).mp hnorm1
  have hunit_bound : ‖X' ^ (1 / p) * Y' ^ (1 / q)‖ ≤ 1 := by
    rcases le_or_gt 2 p with hp2 | hp_lt
    · exact norm_rpow_mul_rpow_le_one_of_two_le hpq hp2 hX' hY' hle1_op
    · have hq2 : 2 ≤ q := by
        have h1 : (2 : ℝ)⁻¹ < p⁻¹ := (inv_lt_inv₀ two_pos hp_pos).mpr hp_lt
        have h2 : q⁻¹ < (2 : ℝ)⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
        exact ((inv_lt_inv₀ hq_pos two_pos).mp h2).le
      have hswap : ‖X' ^ (1 / p) * Y' ^ (1 / q)‖ = ‖Y' ^ (1 / q) * X' ^ (1 / p)‖ := by
        rw [← norm_star, star_mul, (CFC.rpow_nonneg).isSelfAdjoint.star_eq,
          (CFC.rpow_nonneg).isSelfAdjoint.star_eq]
      exact hswap ▸ norm_rpow_mul_rpow_le_one_of_two_le hpq.symm hq2 hY' hX'
        (by rwa [add_comm] : (1 / q) • Y' + (1 / p) • X' ≤ 1)
  have hscale : X' ^ (1 / p) * Y' ^ (1 / q) = m⁻¹ • (X ^ (1 / p) * Y ^ (1 / q)) := by
    rw [rpow_smul_of_pos hX (inv_pos.mpr hm_pos) (by positivity),
      rpow_smul_of_pos hY (inv_pos.mpr hm_pos) (by positivity), smul_mul_smul_comm,
      ← Real.rpow_add (inv_pos.mpr hm_pos),
      show 1 / p + 1 / q = 1 by simpa [one_div] using hpq.inv_add_inv_eq_one, Real.rpow_one]
  rw [hscale, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hm_pos.le)] at hunit_bound
  exact (inv_mul_le_one₀ hm_pos).mp hunit_bound

/-- **Power-interpolated Cordes–Young operator norm inequality**: for `0 ≤ X`, `0 ≤ Y` in a unital
$C^*$-algebra, conjugate exponents `p.HolderConjugate q`, and `s ∈ [0, 1]`,
`‖X ^ (s / p) * Y ^ (s / q)‖ ≤ ‖(1 / p) • X + (1 / q) • Y‖ ^ s`. -/
theorem norm_rpow_mul_rpow_le_young_rpow {p q : ℝ} (hpq : p.HolderConjugate q) {X Y : A}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖X ^ (s / p) * Y ^ (s / q)‖ ≤ ‖(1 / p) • X + (1 / q) • Y‖ ^ s := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hXs : (X ^ (1 / p)) ^ s = X ^ (s / p) := by
    rw [CFC.rpow_rpow_of_exponent_nonneg X (1 / p) s (by positivity) hs.1 hX]
    congr 1; ring
  have hYs : (Y ^ (1 / q)) ^ s = Y ^ (s / q) := by
    rw [CFC.rpow_rpow_of_exponent_nonneg Y (1 / q) s (by positivity) hs.1 hY]
    congr 1; ring
  rw [← hXs, ← hYs]
  exact (norm_rpow_mul_rpow_le CFC.rpow_nonneg CFC.rpow_nonneg hs).trans
    (Real.rpow_le_rpow (norm_nonneg _) (norm_rpow_mul_rpow_le_young hpq hX hY) hs.1)

/-- **Hirzallah–Kittaneh operator Young norm inequality**: for all `a, b : A` in a unital
$C^*$-algebra and conjugate exponents `p.HolderConjugate q`,
`‖a * b‖ ≤ ‖(1 / p) • (star a * a) ^ (p / 2) + (1 / q) • (b * star b) ^ (q / 2)‖`. -/
theorem norm_mul_le_norm_rpow_half_add {p q : ℝ} (hpq : p.HolderConjugate q) (a b : A) :
    ‖a * b‖ ≤ ‖(1 / p) • (star a * a) ^ (p / 2) + (1 / q) • (b * star b) ^ (q / 2)‖ := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  set P : A := CFC.sqrt (star a * a)
  set Q : A := CFC.sqrt (b * star b)
  have hP_sa : IsSelfAdjoint P := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hQ_sa : IsSelfAdjoint Q := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hnorm_ab : ‖a * b‖ = ‖P * Q‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    calc ‖a * b‖ ^ 2 = ‖star (a * b) * (a * b)‖ := by rw [sq, ← CStarRing.norm_star_mul_self]
      _ = ‖star b * (P * P) * b‖ := by
          rw [star_mul, CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg a)]; simp only [mul_assoc]
      _ = ‖(P * b) * star (P * b)‖ := by
          have h1 : star b * (P * P) * b = star (P * b) * (P * b) := by
            rw [star_mul, hP_sa.star_eq]; simp only [mul_assoc]
          rw [h1, CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star]
      _ = ‖P * (Q * Q) * P‖ := by
          rw [star_mul, CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg b), hP_sa.star_eq]
          simp only [mul_assoc]
      _ = ‖P * Q‖ ^ 2 := by
          rw [sq, ← CStarRing.norm_self_mul_star, star_mul, hQ_sa.star_eq, hP_sa.star_eq]
          simp only [mul_assoc])
  have hX_p : ((star a * a) ^ (p / 2)) ^ (1 / p) = P := by
    rw [CFC.rpow_rpow_of_exponent_nonneg _ (p / 2) (1 / p) (by positivity) (by positivity)
        (star_mul_self_nonneg a), show p / 2 * (1 / p) = 1 / 2 by field_simp [hpq.ne_zero],
      ← CFC.sqrt_eq_rpow]
  have hY_q : ((b * star b) ^ (q / 2)) ^ (1 / q) = Q := by
    rw [CFC.rpow_rpow_of_exponent_nonneg _ (q / 2) (1 / q) (by positivity) (by positivity)
        (mul_star_self_nonneg b), show q / 2 * (1 / q) = 1 / 2 by field_simp [hpq.symm.ne_zero],
      ← CFC.sqrt_eq_rpow]
  rw [hnorm_ab, ← hX_p, ← hY_q]
  exact norm_rpow_mul_rpow_le_young hpq CFC.rpow_nonneg CFC.rpow_nonneg

/-- **Bhatia–Kittaneh arithmetic-geometric operator norm inequality**: for all `a, b : A` in a
unital $C^*$-algebra, `‖a * b‖ ≤ (1 / 2) * ‖star a * a + b * star b‖`. -/
theorem norm_mul_le_half_norm_sq_add_sq (a b : A) :
    ‖a * b‖ ≤ (1 / 2 : ℝ) * ‖star a * a + b * star b‖ := by
  have h := norm_mul_le_norm_rpow_half_add Real.HolderConjugate.two_two a b
  have h_eq : (1 / (2 : ℝ)) • (star a * a) ^ ((2 : ℝ) / 2) +
      (1 / (2 : ℝ)) • (b * star b) ^ ((2 : ℝ) / 2) =
        (1 / (2 : ℝ)) • (star a * a + b * star b) := by
    rw [div_self two_ne_zero, CFC.rpow_one _ (star_mul_self_nonneg a),
      CFC.rpow_one _ (mul_star_self_nonneg b), ← smul_add]
  rwa [h_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at h

/-- Homogeneous refinement of submultiplicativity in any unital $C^*$-algebra:
`2 * ‖a‖ * ‖b‖ * ‖a * b‖ ≤ ‖‖b‖ ^ 2 • (star a * a) + ‖a‖ ^ 2 • (b * star b)‖`. -/
theorem two_mul_norm_mul_le_norm_sq_add_sq (a b : A) :
    2 * ‖a‖ * ‖b‖ * ‖a * b‖ ≤ ‖‖b‖ ^ 2 • (star a * a) + ‖a‖ ^ 2 • (b * star b)‖ := by
  by_cases ha : ‖a‖ = 0
  · simp [norm_eq_zero.mp ha]
  by_cases hb : ‖b‖ = 0
  · simp [norm_eq_zero.mp hb]
  have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha)
  have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)
  set s : ℝ := √(‖b‖ / ‖a‖)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
  have hs_sq : s ^ 2 = ‖b‖ / ‖a‖ := Real.sq_sqrt (div_nonneg hb_pos.le ha_pos.le)
  have h := norm_mul_le_half_norm_sq_add_sq (s • a) (s⁻¹ • b)
  have hab_eq : (s • a) * (s⁻¹ • b) = a * b := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hs_pos.ne', one_smul]
  have ha_eq : star (s • a) * (s • a) = (‖b‖ / ‖a‖) • (star a * a) := by
    rw [star_smul, star_trivial, smul_mul_smul_comm, ← sq, hs_sq]
  have hb_eq : (s⁻¹ • b) * star (s⁻¹ • b) = (‖a‖ / ‖b‖) • (b * star b) := by
    rw [star_smul, star_trivial, smul_mul_smul_comm, ← sq, inv_pow, hs_sq, inv_div]
  rw [hab_eq, ha_eq, hb_eq] at h
  have hscale : (2 * ‖a‖ * ‖b‖) • ((‖b‖ / ‖a‖) • (star a * a) + (‖a‖ / ‖b‖) • (b * star b)) =
      (2 : ℝ) • (‖b‖ ^ 2 • (star a * a) + ‖a‖ ^ 2 • (b * star b)) := by
    simp only [smul_add, smul_smul]; congr 2
    · field_simp [ha_pos.ne']
    · field_simp [hb_pos.ne']
  have hnorm_sc : (2 * ‖a‖ * ‖b‖) * ‖(‖b‖ / ‖a‖) • (star a * a) +
      (‖a‖ / ‖b‖) • (b * star b)‖ =
      2 * ‖‖b‖ ^ 2 • (star a * a) + ‖a‖ ^ 2 • (b * star b)‖ := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * ‖a‖ * ‖b‖), ← Real.norm_eq_abs, ← norm_smul,
      hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * ‖a‖ * ‖b‖)]

end OperatorYoung

end CStarAlgebra

namespace ContinuousLinearMap

section ProductNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Bhatia–Kittaneh arithmetic-geometric operator norm inequality** on complex Hilbert spaces:
`‖A ∘L B‖ ≤ (1 / 2) * ‖A† ∘L A + B ∘L B†‖`. -/
theorem norm_comp_le_half_norm_sq_add_sq (A B : H →L[ℂ] H) :
    ‖A ∘L B‖ ≤ (1 / 2 : ℝ) * ‖A† ∘L A + B ∘L B†‖ := by
  simpa only [mul_def, star_eq_adjoint] using CStarAlgebra.norm_mul_le_half_norm_sq_add_sq A B

/-- **Hirzallah–Kittaneh operator Young norm inequality** on complex Hilbert spaces:
for conjugate exponents `p.HolderConjugate q`,
`‖A ∘L B‖ ≤ ‖(1 / p) • (A† ∘L A) ^ (p / 2) + (1 / q) • (B ∘L B†) ^ (q / 2)‖`. -/
theorem norm_comp_le_norm_rpow_half_add {p q : ℝ} (hpq : p.HolderConjugate q) (A B : H →L[ℂ] H) :
    ‖A ∘L B‖ ≤ ‖(1 / p) • (A† ∘L A) ^ (p / 2) + (1 / q) • (B ∘L B†) ^ (q / 2)‖ := by
  simpa only [mul_def, star_eq_adjoint] using CStarAlgebra.norm_mul_le_norm_rpow_half_add hpq A B

/-- **Modulus form of the Hirzallah–Kittaneh operator Young norm inequality** on complex Hilbert
spaces: for conjugate exponents `p.HolderConjugate q`,
`‖A ∘L B‖ ≤ ‖(1 / p) • A.modulus ^ p + (1 / q) • (B†).modulus ^ q‖`. -/
theorem norm_comp_le_norm_rpow_modulus_add {p q : ℝ} (hpq : p.HolderConjugate q)
    (A B : H →L[ℂ] H) :
    ‖A ∘L B‖ ≤ ‖(1 / p) • A.modulus ^ p + (1 / q) • (B†).modulus ^ q‖ := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hmod_rpow : ∀ (T : H →L[ℂ] H) {r : ℝ}, 0 < r → (T† ∘L T) ^ (r / 2) = T.modulus ^ r := by
    intro T r hr
    have hsq : T† ∘L T = T.modulus ^ (2 : ℝ) := by
      rw [← modulus_comp_modulus T, ← mul_def, ← sq,
        ← show ((2 : ℕ) : ℝ) = 2 by norm_num, CFC.rpow_natCast T.modulus 2 T.modulus_nonneg]
    rw [hsq, CFC.rpow_rpow_of_exponent_nonneg T.modulus 2 (r / 2) (by norm_num)
      (by positivity) T.modulus_nonneg]
    congr 1; ring
  have hA : (A† ∘L A) ^ (p / 2) = A.modulus ^ p := hmod_rpow A hp_pos
  have hB : (B ∘L B†) ^ (q / 2) = (B†).modulus ^ q := by
    simpa only [adjoint_adjoint] using hmod_rpow (B†) hq_pos
  rw [← hA, ← hB]
  exact norm_comp_le_norm_rpow_half_add hpq A B

end ProductNorm

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private noncomputable def basisFinTwo (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single i 1

private noncomputable def diagProjFinTwo (i : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (basisFinTwo i) (basisFinTwo i)

private noncomputable def matFinTwo (a b c d : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  a • diagProjFinTwo 0 + b • jordanShiftFinTwo + c • jordanShiftFinTwo† + d • diagProjFinTwo 1

private lemma basisFinTwo_inner :
    ‖basisFinTwo 0‖ = 1 ∧ ‖basisFinTwo 1‖ = 1 ∧
      ⟪basisFinTwo 0, basisFinTwo 0⟫_ℂ = 1 ∧ ⟪basisFinTwo 1, basisFinTwo 1⟫_ℂ = 1 ∧
      ⟪basisFinTwo 0, basisFinTwo 1⟫_ℂ = 0 ∧ ⟪basisFinTwo 1, basisFinTwo 0⟫_ℂ = 0 := by
  have h := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h0 : ‖basisFinTwo 0‖ = 1 := h.1 0
  have h1 : ‖basisFinTwo 1‖ = 1 := h.1 1
  refine ⟨h0, h1, ?_, ?_, h.2 (by decide), h.2 (by decide)⟩
  · rw [inner_self_eq_norm_sq_to_K, h0]; norm_num
  · rw [inner_self_eq_norm_sq_to_K, h1]; norm_num

private lemma diagProjFinTwo_apply (i : Fin 2) (x : EuclideanSpace ℂ (Fin 2)) :
    diagProjFinTwo i x = x.ofLp i • basisFinTwo i := by
  rw [diagProjFinTwo, InnerProductSpace.rankOne_apply]
  congr 1; rw [basisFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma diagProjFinTwo_sum_one : diagProjFinTwo 0 + diagProjFinTwo 1 = 1 := by
  ext x j
  rw [add_apply, diagProjFinTwo_apply, diagProjFinTwo_apply, one_apply_eq_self, PiLp.add_apply,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, basisFinTwo, basisFinTwo]
  fin_cases j <;> simp

private lemma matFinTwo_apply (a b c d : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    matFinTwo a b c d x = ((a : ℂ) * x.ofLp 0 + (b : ℂ) * x.ofLp 1) • basisFinTwo 0 +
      ((c : ℂ) * x.ofLp 0 + (d : ℂ) * x.ofLp 1) • basisFinTwo 1 := by
  have hadj : jordanShiftFinTwo† =
      InnerProductSpace.rankOne ℂ (basisFinTwo 1) (basisFinTwo 0) :=
    jordanShiftFinTwo_def ▸ InnerProductSpace.adjoint_rankOne _ _
  have hj0 : jordanShiftFinTwo x = x.ofLp 1 • basisFinTwo 0 := by
    rw [jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]
    congr 1; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
  have hj1 : (jordanShiftFinTwo†) x = x.ofLp 0 • basisFinTwo 1 := by
    rw [hadj, InnerProductSpace.rankOne_apply]
    congr 1
    rw [basisFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp
  simp only [matFinTwo, add_apply, smul_apply, diagProjFinTwo_apply, hj0, hj1, ← Complex.coe_smul]
  rw [add_smul, add_smul, smul_smul, smul_smul, smul_smul, smul_smul]; abel

private lemma matFinTwo_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    matFinTwo a₁ b₁ c₁ d₁ * matFinTwo a₂ b₂ c₂ d₂ =
      matFinTwo (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext x i
  rw [mul_def, comp_apply, matFinTwo_apply, matFinTwo_apply, matFinTwo_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisFinTwo]
  fin_cases i <;> simp <;> ring

private lemma isPositive_matFinTwo {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hdet : b ^ 2 ≤ a * d) :
    0 ≤ matFinTwo a b b d := by
  rw [nonneg_iff_isPositive, isPositive_def]
  have h0' : ∀ z : EuclideanSpace ℂ (Fin 2), ⟪basisFinTwo 0, z⟫_ℂ = z.ofLp 0 := fun z ↦ by
    rw [basisFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
  have h1' : ∀ z : EuclideanSpace ℂ (Fin 2), ⟪basisFinTwo 1, z⟫_ℂ = z.ofLp 1 := fun z ↦ by
    rw [basisFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
  have h0 : ∀ z : EuclideanSpace ℂ (Fin 2), ⟪z, basisFinTwo 0⟫_ℂ = star (z.ofLp 0) := fun z ↦ by
    rw [← inner_conj_symm z (basisFinTwo 0), h0', Complex.star_def]
  have h1 : ∀ z : EuclideanSpace ℂ (Fin 2), ⟪z, basisFinTwo 1⟫_ℂ = star (z.ofLp 1) := fun z ↦ by
    rw [← inner_conj_symm z (basisFinTwo 1), h1', Complex.star_def]
  have hsym : (matFinTwo a b b d :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric := by
    intro x y
    simp only [coe_coe, matFinTwo_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, h0, h1, h0', h1', map_add, map_mul, Complex.conj_ofReal,
      Complex.star_def]; ring
  refine ⟨hsym, fun x ↦ ?_⟩
  have hsym_xx : ⟪matFinTwo a b b d x, x⟫_ℂ = ⟪x, matFinTwo a b b d x⟫_ℂ := hsym x x
  rw [reApplyInnerSelf_apply, hsym_xx, matFinTwo_apply, inner_add_right, inner_smul_right,
    inner_smul_right, h0, h1]
  have hre : RCLike.re (((a : ℂ) * x.ofLp 0 + (b : ℂ) * x.ofLp 1) * star (x.ofLp 0) +
      ((b : ℂ) * x.ofLp 0 + (d : ℂ) * x.ofLp 1) * star (x.ofLp 1)) =
      a * ((x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2) +
        2 * b * ((x.ofLp 0).re * (x.ofLp 1).re + (x.ofLp 0).im * (x.ofLp 1).im) +
        d * ((x.ofLp 1).re ^ 2 + (x.ofLp 1).im ^ 2) := by
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  rw [hre]
  rcases ha.eq_or_lt with rfl | _
  · have hb0 : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa using hdet) (sq_nonneg b))
    rw [hb0]; simp only [zero_mul, mul_zero, zero_add]; positivity
  · nlinarith [sq_nonneg (a * (x.ofLp 0).re + b * (x.ofLp 1).re),
      sq_nonneg (a * (x.ofLp 0).im + b * (x.ofLp 1).im),
      mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg (x.ofLp 1).re),
      mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg (x.ofLp 1).im)]

/-- Sharpness witness showing `a ↦ a ^ 3` is not operator convex on positive operators on
`EuclideanSpace ℂ (Fin 2)` (contrasting with `CFC.convexOn_rpow_of_mem_Icc_one_two` for
`p ∈ [1, 2]`): there exist strictly positive operators `A, B` such that
`¬ (((1 / 2) • A + (1 / 2) • B) ^ 3 ≤ (1 / 2) • A ^ 3 + (1 / 2) • B ^ 3)`. -/
theorem exists_rpow_three_not_convexOn_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧
        ¬ (((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) ^ (3 : ℝ) ≤
            (1 / 2 : ℝ) • (A ^ (3 : ℝ)) + (1 / 2 : ℝ) • (B ^ (3 : ℝ))) := by
  set A := matFinTwo 16 2 2 2
  set B := matFinTwo 4 (-2) (-2) 2
  have hA_sp : IsStrictlyPositive A := isStrictlyPositive_one.of_le (by
    rw [← sub_nonneg, show A - 1 = matFinTwo 15 2 2 1 by
      rw [← diagProjFinTwo_sum_one]; dsimp [A, matFinTwo]; module]
    exact isPositive_matFinTwo (by norm_num) (by norm_num) (by norm_num))
  have hB_sp : IsStrictlyPositive B :=
    (IsStrictlyPositive.smul (by norm_num : (0 : ℝ) < 1 / 2) isStrictlyPositive_one).of_le (by
      rw [← sub_nonneg, show B - (1 / 2 : ℝ) • 1 = matFinTwo (7 / 2) (-2) (-2) (3 / 2) by
        rw [← diagProjFinTwo_sum_one]; dsimp [B, matFinTwo]; module]
      exact isPositive_matFinTwo (by norm_num) (by norm_num) (by norm_num))
  have hpow3 : ∀ X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ X → X ^ (3 : ℝ) = X * X * X := fun X hX ↦ by
    rw [← show ((3 : ℕ) : ℝ) = 3 by norm_num, CFC.rpow_natCast X 3 hX, pow_succ, pow_succ,
      pow_one]
  have hM3 : ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) ^ (3 : ℝ) = matFinTwo 1000 0 0 8 := by
    rw [hpow3 _ (add_nonneg (smul_nonneg (by norm_num) hA_sp.nonneg)
        (smul_nonneg (by norm_num) hB_sp.nonneg)),
      show (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = matFinTwo 10 0 0 2 by
        dsimp [A, B, matFinTwo]; module,
      matFinTwo_mul, matFinTwo_mul]
    norm_num
  have hRHS : (1 / 2 : ℝ) • (A ^ (3 : ℝ)) + (1 / 2 : ℝ) • (B ^ (3 : ℝ)) =
      matFinTwo 2168 264 264 64 := by
    rw [hpow3 A hA_sp.nonneg, hpow3 B hB_sp.nonneg]
    dsimp [A, B]; rw [matFinTwo_mul, matFinTwo_mul, matFinTwo_mul, matFinTwo_mul]
    dsimp [matFinTwo]; module
  refine ⟨A, B, hA_sp, hB_sp, fun hle ↦ ?_⟩
  let u : EuclideanSpace ℂ (Fin 2) := basisFinTwo 0 - (5 : ℂ) • basisFinTwo 1
  have hpos := nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)
  have hre_nn := hpos.re_inner_nonneg_right u
  rw [sub_apply, inner_sub_right, map_sub, hM3, hRHS] at hre_nn
  have h_eval : ∀ a b c d : ℝ,
      RCLike.re ⟪u, matFinTwo a b c d u⟫_ℂ = a - 5 * b - 5 * c + 25 * d := fun a b c d ↦ by
    have hprops := basisFinTwo_inner
    have h0 : ⟪u, basisFinTwo 0⟫_ℂ = 1 := by
      rw [show u = basisFinTwo 0 - (5 : ℂ) • basisFinTwo 1 from rfl,
        inner_sub_left, inner_smul_left, hprops.2.2.1, hprops.2.2.2.2.2, mul_zero, sub_zero]
    have h1 : ⟪u, basisFinTwo 1⟫_ℂ = -5 := by
      rw [show u = basisFinTwo 0 - (5 : ℂ) • basisFinTwo 1 from rfl,
        inner_sub_left, inner_smul_left, hprops.2.2.2.2.1, hprops.2.2.2.1, mul_one, zero_sub,
        map_ofNat]
    have hu0 : u.ofLp 0 = 1 := by simp [u, basisFinTwo]
    have hu1 : u.ofLp 1 = -5 := by simp [u, basisFinTwo]
    rw [matFinTwo_apply, hu0, hu1, inner_add_right, inner_smul_right, inner_smul_right, h0, h1]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat]; norm_num; ring
  rw [h_eval 2168 264 264 64, h_eval 1000 0 0 8] at hre_nn
  norm_num at hre_nn

/-- Strict-inequality witness on `EuclideanSpace ℂ (Fin 2)` for
`norm_comp_le_half_norm_sq_add_sq`: two noncommuting rank-one orthogonal projections `A, B`
satisfy `A ∘L B ≠ 0` and `‖A ∘L B‖ < (1 / 2) * ‖A† ∘L A + B ∘L B†‖`. -/
theorem exists_norm_comp_lt_half_norm_sq_add_sq_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ 0 ≤ B ∧ A ∘L B ≠ 0 ∧
        ‖A ∘L B‖ < (1 / 2 : ℝ) * ‖A† ∘L A + B ∘L B†‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := basisFinTwo 0
  let e₁ : EuclideanSpace ℂ (Fin 2) := basisFinTwo 1
  set c : ℂ := ((1 / √2 : ℝ) : ℂ)
  let u : EuclideanSpace ℂ (Fin 2) := c • e₀ + c • e₁
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ u u
  have hprops := basisFinTwo_inner
  have hc_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hu_uu : ⟪u, u⟫_ℂ = 1 := by
    simp only [u, e₀, e₁, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2.1, hprops.2.2.2.2.2, mul_zero,
      add_zero, zero_add, mul_one, c, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    exact_mod_cast (by linarith [hc_sq] : (1 / √2 : ℝ) * (1 / √2) + (1 / √2) * (1 / √2) = 1)
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u, hu_uu]; norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
  have he0u : ⟪e₀, u⟫_ℂ = c := by
    rw [show u = c • e₀ + c • e₁ from rfl, inner_add_right, inner_smul_right, inner_smul_right,
      hprops.2.2.1, hprops.2.2.2.2.1, mul_one, mul_zero, add_zero]
  have hue0 : ⟪u, e₀⟫_ℂ = c := by
    rw [show u = c • e₀ + c • e₁ from rfl, inner_add_left, inner_smul_left, inner_smul_left,
      hprops.2.2.1, hprops.2.2.2.2.2, mul_one, mul_zero, add_zero]
    dsimp only [c]
    rw [Complex.conj_ofReal]
  have hA0 : 0 ≤ A := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hB0 : 0 ≤ B := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self u)
  have hAA : A† ∘L A = A := by
    rw [hA0.isSelfAdjoint.adjoint_eq]
    ext x
    rw [comp_apply, show A = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
      hprops.2.2.1, mul_one]
  have hBB : B ∘L B† = B := by
    rw [hB0.isSelfAdjoint.adjoint_eq]
    ext x
    rw [comp_apply, show B = InnerProductSpace.rankOne ℂ u u from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
      hu_uu, mul_one]
  have hAB : A ∘L B = (1 / √2 : ℝ) • InnerProductSpace.rankOne ℂ e₀ u := by
    ext x
    rw [comp_apply, show A = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl,
      show B = InnerProductSpace.rankOne ℂ u u from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
      he0u, smul_apply, InnerProductSpace.rankOne_apply, ← Complex.coe_smul, smul_smul,
      mul_comm ⟪u, x⟫_ℂ c]
  have hAB_norm : ‖A ∘L B‖ = 1 / √2 := by
    rw [hAB, norm_smul, Real.norm_of_nonneg (by positivity), InnerProductSpace.norm_rankOne,
      hprops.1, hu_norm, mul_one, mul_one]
  have hAB_ne : A ∘L B ≠ 0 := fun h ↦ by
    have h0 : (1 / √2 : ℝ) = 0 := by rw [← hAB_norm, h, norm_zero]
    linarith [show (0 : ℝ) < 1 / √2 by positivity]
  have hsum_ge : (3 / 2 : ℝ) ≤ ‖A + B‖ := by
    have hinner : RCLike.re ⟪e₀, (A + B) e₀⟫_ℂ = 3 / 2 := by
      rw [add_apply, inner_add_right, show A = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl,
        show B = InnerProductSpace.rankOne ℂ u u from rfl,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        inner_smul_right, inner_smul_right, hprops.2.2.1, hue0, he0u, mul_one,
        map_add, RCLike.one_re]
      simp only [c, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
      linarith [hc_sq]
    calc (3 / 2 : ℝ) = RCLike.re ⟪e₀, (A + B) e₀⟫_ℂ := hinner.symm
      _ ≤ ‖⟪e₀, (A + B) e₀⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖e₀‖ * ‖(A + B) e₀‖ := norm_inner_le_norm _ _
      _ ≤ ‖e₀‖ * (‖A + B‖ * ‖e₀‖) :=
          mul_le_mul_of_nonneg_left ((A + B).le_opNorm e₀) (norm_nonneg e₀)
      _ = ‖A + B‖ := by rw [hprops.1, one_mul, mul_one]
  have hlt : (1 / √2 : ℝ) < (1 / 2 : ℝ) * (3 / 2 : ℝ) := by
    have hsq_lt : (1 / √2 : ℝ) ^ 2 < (3 / 4 : ℝ) ^ 2 := by rw [hc_sq]; norm_num
    have h1 : (1 / √2 : ℝ) < 3 / 4 := by nlinarith [show (0 : ℝ) ≤ 1 / √2 by positivity]
    linarith
  refine ⟨A, B, hA0, hB0, hAB_ne, ?_⟩
  rw [hAB_norm, hAA, hBB]
  linarith

end Witnesses

end ContinuousLinearMap
