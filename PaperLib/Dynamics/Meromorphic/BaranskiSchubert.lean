module

public import PaperLib.Dynamics.Meromorphic.LogarithmicCantor

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Barański–Schubert Full-Dimension Theorem and Sharpness Witnesses

This module proves the Barański–Schubert / Bergweiler–Kotus full-dimension theorem for the escaping
set of finite-order transcendental meromorphic functions in the Eremenko–Lyubich class
$\mathcal{B}$ admitting $\infty$ as a meromorphic asymptotic value, strictly under standard Lean
axioms, together with universal planar dimension upper bounds, the positive base case
$z \mapsto 2 z$, and hypothesis-sharpness counterexamples showing that neither
`ValueDistribution.IsTranscendental f` nor `Dynamics.IsMeromorphicAsymptoticValue f ∞` can be
dropped:

1. **Universal planar upper bounds**: every planar set $s \subseteq \mathbb{C}$, and in
   particular $\mathcal{I}(f)$, $\mathcal{I}_R(f)$, and $\mathcal{I}(f, U)$, has Hausdorff
   dimension at most $2$ (`Dynamics.dimH_complex_le_two`,
   `Dynamics.dimH_meromorphicEscapingSet_le_two`,
   `Dynamics.dimH_meromorphicEventuallyLargeSet_le_two`,
   `Dynamics.dimH_meromorphicOrbitInSet_le_two`).
2. **Barański–Schubert full-dimension theorem
   (`Dynamics.dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty`)**:
   every transcendental meromorphic function $f \in \mathcal{B}$ of finite Nevanlinna order for
   which $\infty$ is a meromorphic asymptotic value satisfies
   $\dim_{\mathrm{H}}(\mathcal{I}(f)) = 2$ (McMullen 1987; Barański 2008; Schubert 2007;
   Bergweiler–Kotus 2012), deduced by combining `Dynamics.dimH_meromorphicEscapingSet_le_two`
   with `Dynamics.two_le_dimH_meromorphicEscapingSet_of_logarithmicTract`.
3. **Expanding base-case witness and hypothesis-sharpness counterexamples**:
   - For the linear expansion $z \mapsto 2 z$, $\mathcal{I}(z \mapsto 2 z) = \mathbb{C} \setminus
     \{0\}$ and $\dim_{\mathrm{H}}(\mathcal{I}(z \mapsto 2 z)) = 2$
     (`Dynamics.meromorphicEscapingSet_mul_two`, `Dynamics.dimH_meromorphicEscapingSet_mul_two`).
   - *Dropping `IsTranscendental`*: $f(z) = z / 2$ has finite Nevanlinna order, belongs to class
     $\mathcal{B}$, and admits $\infty$ as a meromorphic asymptotic value, yet
     $\mathcal{I}(z \mapsto z / 2) = \emptyset$ and $\dim_{\mathrm{H}}(\mathcal{I}(z \mapsto z / 2))
     = 0$ (`Dynamics.exists_sharpness_drop_isTranscendental`).
   - *Dropping `IsMeromorphicAsymptoticValue f ∞`*: the transcendental meromorphic map
     $f(z) = (\exp z - 1)^{-1}$ is transcendental, has finite Nevanlinna order, and belongs to class
     $\mathcal{B}$, while $\infty$ is not a meromorphic asymptotic value and
     $\dim_{\mathrm{H}}(\mathcal{I}(z \mapsto (\exp z - 1)^{-1})) \le 1 < 2$
     (`Dynamics.dimH_meromorphicEscapingSet_inv_exp_sub_one_le_one`,
     `Dynamics.exists_sharpness_drop_asymptoticValue_infty`).
   - For the rational Möbius map $z \mapsto (z - 1)^{-1}$ we also record its finite order and empty
     escaping set (`Dynamics.isFiniteNevanlinnaOrder_inv_sub_one`,
     `Dynamics.meromorphicEscapingSet_inv_sub_one`,
     `Dynamics.dimH_meromorphicEscapingSet_inv_sub_one`).

## Main declarations

* `Dynamics.dimH_complex_le_two`, `Dynamics.dimH_meromorphicEscapingSet_le_two`,
  `Dynamics.dimH_meromorphicEventuallyLargeSet_le_two`,
  `Dynamics.dimH_meromorphicOrbitInSet_le_two`
* `Dynamics.dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty`
* `Dynamics.meromorphicEscapingSet_mul_two`, `Dynamics.dimH_meromorphicEscapingSet_mul_two`
* `Dynamics.isFiniteNevanlinnaOrder_div_two`, `Dynamics.isMeromorphicAsymptoticValue_div_two_infty`,
  `Dynamics.meromorphicEscapingSet_div_two`, `Dynamics.dimH_meromorphicEscapingSet_div_two`,
  `Dynamics.exists_sharpness_drop_isTranscendental`
* `Dynamics.isFiniteNevanlinnaOrder_inv_sub_one`, `Dynamics.meromorphicEscapingSet_inv_sub_one`,
  `Dynamics.dimH_meromorphicEscapingSet_inv_sub_one`
* `Dynamics.isTranscendental_inv_exp_sub_one`, `Dynamics.isFiniteNevanlinnaOrder_inv_exp_sub_one`,
  `Dynamics.inClassB_inv_exp_sub_one`,
  `Dynamics.not_isMeromorphicAsymptoticValue_inv_exp_sub_one_infty`,
  `Dynamics.dimH_meromorphicEscapingSet_inv_exp_sub_one_le_one`,
  `Dynamics.dimH_meromorphicEscapingSet_inv_exp_sub_one_lt_two`,
  `Dynamics.exists_sharpness_drop_asymptoticValue_infty`
-/

public section

namespace Dynamics

open Filter MeasureTheory Metric OnePoint Polynomial Real Set Topology ValueDistribution
open scoped ENNReal NNReal MeasureTheory

/-! ### Section 1: Universal Planar Upper Bounds and Barański–Schubert Theorem -/

section BaranskiSchubertTheorem

/-- Every subset of `ℂ` has Hausdorff dimension at most `2`. -/
theorem dimH_complex_le_two (s : Set ℂ) : dimH s ≤ 2 := by
  calc dimH s ≤ dimH (Set.univ : Set ℂ) := dimH_mono (Set.subset_univ s)
    _ = (Module.finrank ℝ ℂ : ℝ≥0∞) := Real.dimH_univ_eq_finrank ℂ
    _ = 2 := by simp [Complex.finrank_real_complex]

/-- For every `f : ℂ → ℂ`, `dimH (meromorphicEscapingSet f) ≤ 2`. -/
theorem dimH_meromorphicEscapingSet_le_two (f : ℂ → ℂ) :
    dimH (meromorphicEscapingSet f) ≤ 2 :=
  dimH_complex_le_two _

/-- For every `f : ℂ → ℂ` and `R : ℝ`, `dimH (meromorphicEventuallyLargeSet f R) ≤ 2`. -/
theorem dimH_meromorphicEventuallyLargeSet_le_two (f : ℂ → ℂ) (R : ℝ) :
    dimH (meromorphicEventuallyLargeSet f R) ≤ 2 :=
  dimH_complex_le_two _

/-- For every `f : ℂ → ℂ` and `U : Set ℂ`, `dimH (meromorphicOrbitInSet f U) ≤ 2`. -/
theorem dimH_meromorphicOrbitInSet_le_two (f : ℂ → ℂ) (U : Set ℂ) :
    dimH (meromorphicOrbitInSet f U) ≤ 2 :=
  dimH_complex_le_two _

/-- **Barański–Schubert full-dimension theorem for logarithmic tracts in class $\mathcal{B}$.**
Every transcendental meromorphic function `f ∈ B` of finite Nevanlinna order admitting `∞` as a
meromorphic asymptotic value has escaping set of full planar Hausdorff dimension `2`.

References:
* K. Barański (2008), *Hausdorff dimension of hairs and ends for entire maps of finite order*,
  Math. Proc. Cambridge Philos. Soc. **145**(3), 719–737.
* H. Schubert (2007), *Über die Hausdorff-Dimension der Juliamenge von Funktionen endlicher
  Ordnung*, Dissertation, Christian-Albrechts-Universität zu Kiel.
* W. Bergweiler and J. Kotus (2012), *On the Hausdorff dimension of the escaping set of certain
  meromorphic functions*, Trans. Amer. Math. Soc. **364**(10), 5369–5394, Section 1.
* V. Mayer and M. Urbański (2022), *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, Geom. Funct. Anal. **32**(1), 53–80.
-/
theorem dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty (f : ℂ → ℂ)
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f)
    (hav : IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) :
    dimH (meromorphicEscapingSet f) = 2 :=
  le_antisymm (dimH_meromorphicEscapingSet_le_two f)
    (two_le_dimH_meromorphicEscapingSet_of_logarithmicTract hf_tr hf_ord hfB hav)

end BaranskiSchubertTheorem

/-! ### Section 2: Expanding Base Case and Hypothesis-Sharpness Counterexamples -/

section BaseCaseAndSharpness

private lemma mul_const_iterate (c : ℂ) (n : ℕ) (z : ℂ) :
    (fun w : ℂ ↦ c * w)^[n] z = c ^ n * z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]

/-- Computation of the escaping set of `z ↦ 2 * z`:
`meromorphicEscapingSet (fun z ↦ 2 * z) = {(0 : ℂ)}ᶜ`. -/
@[simp]
theorem meromorphicEscapingSet_mul_two :
    meromorphicEscapingSet (fun z : ℂ ↦ 2 * z) = {(0 : ℂ)}ᶜ := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ 2 * z) := differentiable_id.const_mul (2 : ℂ)
  ext z
  rw [hd.mem_meromorphicEscapingSet_iff, mem_compl_singleton_iff]
  simp_rw [mul_const_iterate (2 : ℂ), norm_mul, norm_pow, Complex.norm_ofNat]
  refine ⟨fun h hz0 ↦ ?_, fun hz0 ↦
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (norm_pos_iff.mpr hz0)⟩
  rw [hz0, norm_zero] at h
  simp only [mul_zero] at h
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds h

/-- Positive witness achieving full escaping Hausdorff dimension `2`:
`dimH (meromorphicEscapingSet (fun z ↦ 2 * z)) = 2`. -/
theorem dimH_meromorphicEscapingSet_mul_two :
    dimH (meromorphicEscapingSet (fun z : ℂ ↦ 2 * z)) = 2 := by
  rw [meromorphicEscapingSet_mul_two]
  have hnhds : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 (1 : ℂ) :=
    isOpen_compl_singleton.mem_nhds one_ne_zero
  rw [Real.dimH_of_mem_nhds hnhds, Complex.finrank_real_complex]
  rfl

/-- The linear contraction `z ↦ z / 2` has finite Nevanlinna order. -/
theorem isFiniteNevanlinnaOrder_div_two :
    ValueDistribution.IsFiniteNevanlinnaOrder (fun z : ℂ ↦ z / 2) := by
  let P : Polynomial ℂ := Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.X
  have heq : (fun z : ℂ ↦ z / 2) = P.eval := by
    ext z
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_mul_inv,
      mul_comm]
  rw [← nevanlinnaOrder_lt_top_iff, heq, nevanlinnaOrder_polynomial_eval]
  exact ENNReal.zero_lt_top

/-- `∞` is a meromorphic asymptotic value of the linear contraction `z ↦ z / 2`. -/
theorem isMeromorphicAsymptoticValue_div_two_infty :
    IsMeromorphicAsymptoticValue (fun z : ℂ ↦ z / 2) (∞ : OnePoint ℂ) := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ z / 2) := differentiable_id.div_const (2 : ℂ)
  rw [isMeromorphicAsymptoticValue_iff]
  refine ⟨inClassB_div_two.meromorphicOn, fun t : ℝ ↦ (2 : ℂ) * (t : ℂ),
    continuous_const.mul Complex.continuous_ofReal, ?_, ?_⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm : (fun t : ℝ ↦ ‖(2 : ℂ) * (t : ℂ)‖) = fun t : ℝ ↦ 2 * |t| := by
      ext t; simp
    rw [hnorm]
    exact tendsto_const_nhds.pos_mul_atTop two_pos (tendsto_abs_atTop_atTop.comp tendsto_id)
  · have hval : (fun t : ℝ ↦ TauCeti.RiemannSurface.sphereMap (fun z : ℂ ↦ z / 2)
        ((2 : ℂ) * (t : ℂ))) = fun t : ℝ ↦ ((t : ℂ) : OnePoint ℂ) := by
      ext t
      rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt hd.continuous.continuousAt]
      congr 1; ring
    rw [hval]
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact.symm,
      ← tendsto_norm_atTop_iff_cobounded]
    exact (tendsto_abs_atTop_atTop.comp tendsto_id).congr fun t ↦ by simp

/-- The escaping set of `z ↦ z / 2` is empty. -/
@[simp]
theorem meromorphicEscapingSet_div_two :
    meromorphicEscapingSet (fun z : ℂ ↦ z / 2) = ∅ := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ z / 2) := differentiable_id.div_const (2 : ℂ)
  have hrew : (fun z : ℂ ↦ z / 2) = fun z : ℂ ↦ (2 : ℂ)⁻¹ * z := by
    ext z; ring
  ext z
  simp only [hd.mem_meromorphicEscapingSet_iff, mem_empty_iff_false, iff_false]
  intro hinf
  rw [hrew] at hinf
  simp_rw [mul_const_iterate (2 : ℂ)⁻¹, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat] at hinf
  have hlim0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * ‖z‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num)).mul_const ‖z‖
  exact not_tendsto_atTop_of_tendsto_nhds hlim0 hinf

/-- The escaping set of `z ↦ z / 2` has Hausdorff dimension `0`. -/
theorem dimH_meromorphicEscapingSet_div_two :
    dimH (meromorphicEscapingSet (fun z : ℂ ↦ z / 2)) = 0 := by
  simp

/-- **Sharpness of `ValueDistribution.IsTranscendental` in the Barański–Schubert theorem.** There
exists a map `f : ℂ → ℂ` of finite Nevanlinna order belonging to class $\mathcal{B}$ and admitting
`∞` as a meromorphic asymptotic value whose escaping set has Hausdorff dimension `0 ≠ 2`. -/
theorem exists_sharpness_drop_isTranscendental :
    ∃ f : ℂ → ℂ, ValueDistribution.IsFiniteNevanlinnaOrder f ∧ InClassB f ∧
      IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) ∧
      dimH (meromorphicEscapingSet f) = 0 :=
  ⟨fun z ↦ z / 2, isFiniteNevanlinnaOrder_div_two, inClassB_div_two,
    isMeromorphicAsymptoticValue_div_two_infty, dimH_meromorphicEscapingSet_div_two⟩

/-- The Möbius map `z ↦ (z - 1)⁻¹` has finite Nevanlinna order. -/
theorem isFiniteNevanlinnaOrder_inv_sub_one :
    ValueDistribution.IsFiniteNevanlinnaOrder (fun z : ℂ ↦ (z - 1)⁻¹) := by
  have hsub_diff : Differentiable ℂ (fun z : ℂ ↦ z - (1 : ℂ)) :=
    differentiable_id.sub (differentiable_const 1)
  have hsub_mero : Meromorphic (fun z : ℂ ↦ z - (1 : ℂ)) :=
    fun z ↦ (hsub_diff.differentiableOn.analyticAt Filter.univ_mem).meromorphicAt
  let P : Polynomial ℂ := Polynomial.X - Polynomial.C (1 : ℂ)
  have hpoly : (fun z : ℂ ↦ z - (1 : ℂ)) = P.eval := by
    ext z; simp only [P, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← nevanlinnaOrder_lt_top_iff]
  change ValueDistribution.nevanlinnaOrder (fun z : ℂ ↦ z - (1 : ℂ))⁻¹ < ⊤
  rw [nevanlinnaOrder_inv hsub_mero, hpoly, nevanlinnaOrder_polynomial_eval]
  exact ENNReal.zero_lt_top

/-- The escaping set of `z ↦ (z - 1)⁻¹` is empty. -/
@[simp]
theorem meromorphicEscapingSet_inv_sub_one :
    meromorphicEscapingSet (fun z : ℂ ↦ (z - 1)⁻¹) = ∅ := by
  let g : ℂ → ℂ := fun z ↦ (z - 1)⁻¹
  have hnf : MeromorphicNFOn g Set.univ :=
    meromorphicNFOn_fun_inv.mpr
      ((differentiable_id.sub (differentiable_const (1 : ℂ))).differentiableOn.analyticOnNhd
        isOpen_univ).meromorphicNFOn
  change meromorphicEscapingSet g = ∅
  ext z
  simp only [mem_meromorphicEscapingSet_iff, meroEval_eq_self hnf, mem_empty_iff_false, iff_false]
  rintro ⟨_, hinf⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hinf.eventually_ge_atTop 2)
  let w : ℂ := g^[N] z
  have hw_ge2 : 2 ≤ ‖w‖ := hN N le_rfl
  have hnext_ge2 : 2 ≤ ‖g w‖ := by
    have h := hN (N + 1) (Nat.le_succ N)
    rwa [Function.iterate_succ_apply'] at h
  dsimp [g] at hnext_ge2
  rw [norm_inv] at hnext_ge2
  have htri := norm_sub_norm_le w (1 : ℂ)
  rw [norm_one] at htri
  have hinv_le1 : ‖w - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith

/-- The escaping set of `z ↦ (z - 1)⁻¹` has Hausdorff dimension `0`. -/
theorem dimH_meromorphicEscapingSet_inv_sub_one :
    dimH (meromorphicEscapingSet (fun z : ℂ ↦ (z - 1)⁻¹)) = 0 := by
  simp

private lemma differentiable_exp_sub_one :
    Differentiable ℂ (fun z : ℂ ↦ Complex.exp z - 1) :=
  Complex.differentiable_exp.sub (differentiable_const 1)

private lemma meromorphicOn_inv_exp_sub_one :
    MeromorphicOn (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) Set.univ := fun _ _ ↦
  (differentiable_exp_sub_one.differentiableOn.analyticAt Filter.univ_mem).meromorphicAt.fun_inv

private lemma meromorphicNFOn_inv_exp_sub_one :
    MeromorphicNFOn (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) Set.univ :=
  meromorphicNFOn_fun_inv.mpr
    (differentiable_exp_sub_one.differentiableOn.analyticOnNhd isOpen_univ).meromorphicNFOn

private lemma poleMultiplicity_inv_exp_sub_one_pos_iff (z : ℂ) :
    0 < poleMultiplicity (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) z ↔ Complex.exp z = 1 := by
  have han : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp w - 1) z :=
    differentiable_exp_sub_one.differentiableOn.analyticAt Filter.univ_mem
  constructor
  · intro hpos
    by_contra hne
    have hinv : AnalyticAt ℂ (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) z :=
      han.inv (sub_ne_zero.mpr hne)
    exact hpos.ne' (poleMultiplicity_eq_zero_of_analyticAt hinv)
  · intro hexp
    have hne0 : analyticOrderAt (fun w : ℂ ↦ Complex.exp w - 1) z ≠ 0 :=
      han.analyticOrderAt_ne_zero.mpr (sub_eq_zero.mpr hexp)
    have hnetop : analyticOrderAt (fun w : ℂ ↦ Complex.exp w - 1) z ≠ ⊤ := by
      rw [ne_eq, analyticOrderAt_eq_top]
      intro hev
      have hevEq : (fun w : ℂ ↦ Complex.exp w - 1) =ᶠ[𝓝 z] (fun _ : ℂ ↦ (0 : ℂ)) := hev
      have hd0 : deriv (fun w : ℂ ↦ Complex.exp w - 1) z = 0 := by
        rw [hevEq.deriv_eq, deriv_const]
      have hd1 : HasDerivAt (fun w : ℂ ↦ Complex.exp w - 1) (Complex.exp z) z :=
        (Complex.hasDerivAt_exp z).sub_const (1 : ℂ)
      rw [hd1.deriv, hexp] at hd0
      exact one_ne_zero hd0
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hnetop
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hne0 (by rw [← hm, hm0]; rfl)
    have hord_num : meromorphicOrderAt (fun w : ℂ ↦ Complex.exp w - 1) z = (m : ℤ) := by
      rw [han.meromorphicOrderAt_eq, ← hm]; rfl
    have hord_inv : meromorphicOrderAt (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) z = (-(m : ℤ) : ℤ) := by
      rw [fun_meromorphicOrderAt_inv, hord_num]; rfl
    rw [poleMultiplicity_def,
      MeromorphicOn.divisor_apply meromorphicOn_inv_exp_sub_one (mem_univ z), hord_inv]
    change 0 < (-(-(m : ℤ))).toNat
    simp [hm_pos]

private lemma poleMultiplicity_inv_exp_sub_one_eq_zero_iff (z : ℂ) :
    poleMultiplicity (fun w : ℂ ↦ (Complex.exp w - 1)⁻¹) z = 0 ↔ Complex.exp z ≠ 1 := by
  constructor
  · intro h0 hexp
    exact ((poleMultiplicity_inv_exp_sub_one_pos_iff z).mpr hexp).ne' h0
  · intro hne
    exact Nat.eq_zero_of_not_pos fun hpos ↦
      hne ((poleMultiplicity_inv_exp_sub_one_pos_iff z).mp hpos)

/-- The meromorphic map `z ↦ (Complex.exp z - 1)⁻¹` is transcendental (it has infinitely many
poles `2πik`, `k : ℤ`). -/
theorem isTranscendental_inv_exp_sub_one :
    ValueDistribution.IsTranscendental (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) := by
  refine isTranscendental_of_infinite_meromorphicPoles
    (fun z ↦ meromorphicOn_inv_exp_sub_one z (mem_univ z)) ?_
  have hsub : Set.range (fun k : ℤ ↦ (k : ℂ) * (2 * Real.pi * Complex.I)) ⊆
      meromorphicPoles (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) := by
    rintro _ ⟨k, rfl⟩
    rw [mem_meromorphicPoles_iff, poleMultiplicity_inv_exp_sub_one_pos_iff]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hinj : Function.Injective (fun k : ℤ ↦ (k : ℂ) * (2 * Real.pi * Complex.I)) := by
    intro k₁ k₂ heq
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact Int.cast_injective (mul_right_cancel₀ hpi heq)
  exact (Set.infinite_range_of_injective hinj).mono hsub

/-- The meromorphic map `z ↦ (Complex.exp z - 1)⁻¹` has finite Nevanlinna order. -/
theorem isFiniteNevanlinnaOrder_inv_exp_sub_one :
    ValueDistribution.IsFiniteNevanlinnaOrder (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) := by
  have hexp_mero : Meromorphic Complex.exp := fun z ↦
    (Complex.differentiable_exp.differentiableOn.analyticAt Filter.univ_mem).meromorphicAt
  have h1_mero : Meromorphic (fun _ : ℂ ↦ (1 : ℂ)) := fun _ ↦ analyticAt_const.meromorphicAt
  have hsub_mero : Meromorphic (fun z : ℂ ↦ Complex.exp z - (1 : ℂ)) := fun z ↦
    (differentiable_exp_sub_one.differentiableOn.analyticAt Filter.univ_mem).meromorphicAt
  rw [← nevanlinnaOrder_lt_top_iff]
  change ValueDistribution.nevanlinnaOrder (fun z : ℂ ↦ Complex.exp z - (1 : ℂ))⁻¹ < ⊤
  rw [nevanlinnaOrder_inv hsub_mero]
  refine (nevanlinnaOrder_sub_le hexp_mero h1_mero).trans_lt (max_lt ?_ ?_)
  · exact nevanlinnaOrder_lt_top_iff.mpr isFiniteNevanlinnaOrder_cexp
  · have hpoly : (fun _ : ℂ ↦ (1 : ℂ)) = (Polynomial.C (1 : ℂ)).eval := by
      ext z; simp
    rw [hpoly, nevanlinnaOrder_polynomial_eval]
    exact ENNReal.zero_lt_top

/-- `∞` is *not* a meromorphic asymptotic value of `z ↦ (Complex.exp z - 1)⁻¹`. -/
theorem not_isMeromorphicAsymptoticValue_inv_exp_sub_one_infty :
    ¬ IsMeromorphicAsymptoticValue (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) (∞ : OnePoint ℂ) := by
  let f : ℂ → ℂ := fun z ↦ (Complex.exp z - 1)⁻¹
  change ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)
  rw [isMeromorphicAsymptoticValue_iff]
  rintro ⟨_, γ, hγc, hγ_inf, hγ_lim⟩
  have hexp_one : Tendsto (fun t : ℝ ↦ Complex.exp (γ t)) atTop (𝓝 (1 : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hopen : IsOpen (((↑) '' Metric.closedBall (0 : ℂ) ε⁻¹ : Set (OnePoint ℂ))ᶜ) :=
      ((isCompact_closedBall (0 : ℂ) ε⁻¹).image OnePoint.continuous_coe).isClosed.isOpen_compl
    filter_upwards [hγ_lim (hopen.mem_nhds OnePoint.infty_notMem_image_coe)] with t ht
    rw [dist_eq_norm]
    by_cases hp : Complex.exp (γ t) = 1
    · simpa [hp] using hε
    · have h0 : poleMultiplicity f (γ t) = 0 :=
        (poleMultiplicity_inv_exp_sub_one_eq_zero_iff (γ t)).mpr hp
      have hsph : TauCeti.RiemannSurface.sphereMap f (γ t) = (f (γ t) : OnePoint ℂ) := by
        rw [sphereMap_eq_coe_meroEval meromorphicOn_inv_exp_sub_one h0,
          meroEval_eq_self meromorphicNFOn_inv_exp_sub_one]
      have hgt : ε⁻¹ < ‖f (γ t)‖ := by
        by_contra hle
        push Not at hle
        exact ht ⟨f (γ t), mem_closedBall_zero_iff.mpr hle, hsph.symm⟩
      have hpos : 0 < ‖Complex.exp (γ t) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      dsimp [f] at hgt
      rw [norm_inv] at hgt
      exact (inv_lt_inv₀ hε hpos).mp hgt
  have h1mem : (1 : ℂ) ∈ finiteAsymptoticValues Complex.exp := by
    rw [mem_finiteAsymptoticValues_iff_exists_pole_free_curve inClassB_exp.meromorphicOn,
      Complex.differentiable_exp.meroEval_eq]
    exact ⟨γ, hγc, hγ_inf,
      fun t ↦ poleMultiplicity_eq_zero_of_analyticAt
        (Complex.differentiable_exp.differentiableOn.analyticAt Filter.univ_mem),
      hexp_one⟩
  rw [finiteAsymptoticValues_exp, mem_singleton_iff] at h1mem
  exact one_ne_zero h1mem

/-- `z ↦ (Complex.exp z - 1)⁻¹` belongs to the Eremenko–Lyubich class $\mathcal{B}$. -/
theorem inClassB_inv_exp_sub_one : InClassB (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹) := by
  let f : ℂ → ℂ := fun z ↦ (Complex.exp z - 1)⁻¹
  change InClassB f
  have hnf : meroEval f = f := meroEval_eq_self meromorphicNFOn_inv_exp_sub_one
  have hcrit : meromorphicCriticalValues f = ∅ := by
    ext w
    simp only [mem_meromorphicCriticalValues_iff, mem_meromorphicCriticalPoints_iff, hnf,
      mem_empty_iff_false, iff_false]
    rintro ⟨c, ⟨_, hc0, hderiv⟩, _⟩
    have hne : Complex.exp c ≠ 1 :=
      (poleMultiplicity_inv_exp_sub_one_eq_zero_iff c).mp hc0
    have hd : HasDerivAt f (-(Complex.exp c) / (Complex.exp c - 1) ^ 2) c := by
      have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp z - 1) (Complex.exp c) c :=
        (Complex.hasDerivAt_exp c).sub_const (1 : ℂ)
      exact h1.inv (sub_ne_zero.mpr hne)
    rw [hd.deriv] at hderiv
    exact div_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero c))
      (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hderiv
  have hasym : finiteAsymptoticValues f ⊆ ({0, -1} : Set ℂ) := by
    intro w hw
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    obtain ⟨hw0, hwm1⟩ := hnot
    rw [mem_finiteAsymptoticValues_iff_exists_pole_free_curve meromorphicOn_inv_exp_sub_one,
      hnf] at hw
    obtain ⟨γ, hγc, hγ_inf, _, hγw⟩ := hw
    have hexp_lim : Tendsto (fun t : ℝ ↦ Complex.exp (γ t)) atTop (𝓝 (w⁻¹ + 1)) := by
      have hinv := (hγw.inv₀ hw0).add (tendsto_const_nhds (x := (1 : ℂ)))
      refine hinv.congr fun t ↦ ?_
      dsimp [f]
      rw [inv_inv, sub_add_cancel]
    have hne0 : w⁻¹ + 1 ≠ 0 := by
      intro h0
      have hw1 : w⁻¹ = -1 := eq_neg_of_add_eq_zero_left h0
      exact hwm1 (by simpa using congrArg Inv.inv hw1)
    have hmem : w⁻¹ + 1 ∈ finiteAsymptoticValues Complex.exp := by
      rw [mem_finiteAsymptoticValues_iff_exists_pole_free_curve inClassB_exp.meromorphicOn,
        Complex.differentiable_exp.meroEval_eq]
      exact ⟨γ, hγc, hγ_inf,
        fun t ↦ poleMultiplicity_eq_zero_of_analyticAt
          (Complex.differentiable_exp.differentiableOn.analyticAt Filter.univ_mem),
        hexp_lim⟩
    rw [finiteAsymptoticValues_exp, mem_singleton_iff] at hmem
    exact hne0 hmem
  rw [inClassB_iff, finiteSingularValues_def, hcrit, empty_union]
  refine ⟨meromorphicOn_inv_exp_sub_one, ?_⟩
  exact ((Set.finite_singleton (-1 : ℂ)).insert 0).isBounded.subset hasym

/-! #### Elementary Hausdorff-Dimension Upper Bound for `z ↦ (Complex.exp z - 1)⁻¹` -/

private abbrev LargePoleIdx : Type := {k : ℤ // 16 ≤ |k|}

private noncomputable def invExpPoleBall (k : ℤ) : Set ℂ :=
  Metric.closedBall ((k : ℂ) * (2 * Real.pi * Complex.I)) (1 / 2)

private noncomputable def invExpBranch (k : ℤ) (ζ : ℂ) : ℂ :=
  (k : ℂ) * (2 * Real.pi * Complex.I) + Complex.log (1 + ζ⁻¹)

private noncomputable def invExpWeight (k : LargePoleIdx) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (25 * (k.1 : ℝ) ^ 2))

private noncomputable def invExpCyl :
    (n : ℕ) → LargePoleIdx → (Fin n → LargePoleIdx) → Set ℂ
  | 0, k₀, _ => invExpPoleBall k₀.1
  | n + 1, k₀, σ => invExpBranch k₀.1 '' invExpCyl n (σ 0) (σ ∘ Fin.succ)

private lemma norm_ge_of_mem_invExpPoleBall {k : ℤ} (hk : 16 ≤ |k|) {ζ : ℂ}
    (hζ : ζ ∈ invExpPoleBall k) : 5 * |(k : ℝ)| ≤ ‖ζ‖ := by
  have hk_real : (16 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdist : ‖ζ - (k : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 1 / 2 := by
    simpa [invExpPoleBall, Metric.mem_closedBall, dist_eq_norm] using hζ
  have hcen : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ = 2 * Real.pi * |(k : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    ring
  have htri := norm_sub_norm_le ((k : ℂ) * (2 * Real.pi * Complex.I)) ζ
  rw [norm_sub_rev, hcen] at htri
  nlinarith

private lemma invExpBranch_mapsTo_poleBall (k₀ : ℤ) {k₁ : ℤ} (hk₁ : 16 ≤ |k₁|) :
    Set.MapsTo (invExpBranch k₀) (invExpPoleBall k₁) (invExpPoleBall k₀) := by
  intro ζ hζ
  have hk_real : (16 : ℝ) ≤ |(k₁ : ℝ)| := by exact_mod_cast hk₁
  have hζ_ge : (80 : ℝ) ≤ ‖ζ‖ := by linarith [norm_ge_of_mem_invExpPoleBall hk₁ hζ]
  have hinv_le : ‖ζ⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hlog := Complex.norm_log_one_add_half_le_self hinv_le
  have hinv_small : ‖ζ⁻¹‖ ≤ 1 / 80 := by
    rw [norm_inv]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  rw [invExpPoleBall, Metric.mem_closedBall, dist_eq_norm]
  dsimp [invExpBranch]
  rw [add_sub_cancel_left]
  linarith

private lemma lipschitzOnWith_invExpBranch (k₀ : ℤ) {k₁ : ℤ} (hk₁ : 16 ≤ |k₁|) :
    LipschitzOnWith (Real.toNNReal (1 / (25 * (k₁ : ℝ) ^ 2)))
      (invExpBranch k₀) (invExpPoleBall k₁) := by
  have hk_real : (16 : ℝ) ≤ |(k₁ : ℝ)| := by exact_mod_cast hk₁
  have hk_pos : (0 : ℝ) < |(k₁ : ℝ)| := by linarith
  have hk_sq_pos : (0 : ℝ) < 25 * (k₁ : ℝ) ^ 2 := by
    have : 0 < (k₁ : ℝ) ^ 2 := by rw [← sq_abs]; positivity
    positivity
  have hC_nn : 0 ≤ 1 / (25 * (k₁ : ℝ) ^ 2) := by positivity
  have hconv : Convex ℝ (invExpPoleBall k₁) :=
    convex_closedBall ((k₁ : ℂ) * (2 * Real.pi * Complex.I)) (1 / 2)
  refine hconv.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun ζ : ℂ ↦ -(ζ * (ζ + 1))⁻¹) (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_)
  · have hζ_ge : (80 : ℝ) ≤ ‖ζ‖ := by linarith [norm_ge_of_mem_invExpPoleBall hk₁ hζ]
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hζ1 : ζ + 1 ≠ 0 := by
      intro h0
      have : ‖ζ‖ = 1 := by
        have heq : ζ = -1 := eq_neg_of_add_eq_zero_left h0
        simp [heq]
      linarith
    have hslit : 1 + ζ⁻¹ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      have hre : |(ζ⁻¹).re| ≤ ‖ζ⁻¹‖ := Complex.abs_re_le_norm ζ⁻¹
      have hinv : ‖ζ⁻¹‖ ≤ 1 / 80 := by
        rw [norm_inv]
        exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
      simp only [Complex.add_re, Complex.one_re]
      linarith [(abs_le.mp (hre.trans hinv)).1]
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w⁻¹) (-(ζ ^ 2)⁻¹) ζ :=
      (hasDerivAt_inv hζ0).const_add (1 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w⁻¹))
        ((1 + ζ⁻¹)⁻¹ * (-(ζ ^ 2)⁻¹)) ζ := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp ζ h1
    have h3 : HasDerivAt (invExpBranch k₀) ((1 + ζ⁻¹)⁻¹ * (-(ζ ^ 2)⁻¹)) ζ :=
      h2.const_add ((k₀ : ℂ) * (2 * Real.pi * Complex.I))
    have hval : (1 + ζ⁻¹)⁻¹ * (-(ζ ^ 2)⁻¹) = -(ζ * (ζ + 1))⁻¹ := by
      have h1add : 1 + ζ⁻¹ = (ζ + 1) / ζ := by field_simp [hζ0]
      rw [h1add]
      field_simp [hζ0, hζ1]
    rw [hval] at h3
    exact h3.hasDerivWithinAt
  · have hprod_ge : 25 * (k₁ : ℝ) ^ 2 ≤ ‖ζ‖ * ‖ζ + 1‖ := by
      have hζ_ge6 : 5.5 * |(k₁ : ℝ)| ≤ ‖ζ‖ := by
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hdist : ‖ζ - (k₁ : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 1 / 2 := by
          simpa [invExpPoleBall, Metric.mem_closedBall, dist_eq_norm] using hζ
        have hcen : ‖(k₁ : ℂ) * (2 * Real.pi * Complex.I)‖ = 2 * Real.pi * |(k₁ : ℝ)| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          ring
        have htri := norm_sub_norm_le ((k₁ : ℂ) * (2 * Real.pi * Complex.I)) ζ
        rw [norm_sub_rev, hcen] at htri
        nlinarith
      have hζ1_ge5 : 5 * |(k₁ : ℝ)| ≤ ‖ζ + 1‖ := by
        have htri := norm_sub_norm_le ζ (-1 : ℂ)
        rw [sub_neg_eq_add, norm_neg, norm_one] at htri
        linarith
      have hsq : |(k₁ : ℝ)| * |(k₁ : ℝ)| = (k₁ : ℝ) ^ 2 := by
        rw [← sq, sq_abs]
      nlinarith
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC_nn, norm_neg, norm_inv, norm_mul,
      one_div]
    exact inv_anti₀ hk_sq_pos hprod_ge

private lemma invExpCyl_subset_poleBall (n : ℕ) (k₀ : LargePoleIdx) (σ : Fin n → LargePoleIdx) :
    invExpCyl n k₀ σ ⊆ invExpPoleBall k₀.1 := by
  induction n generalizing k₀ with
  | zero => exact Subset.rfl
  | succ n ih =>
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    exact invExpBranch_mapsTo_poleBall k₀.1 (σ 0).2 (ih (σ 0) (σ ∘ Fin.succ) hw)

private lemma ediam_invExpCyl_le (n : ℕ) (k₀ : LargePoleIdx) (σ : Fin n → LargePoleIdx) :
    ediam (invExpCyl n k₀ σ) ≤ ∏ j : Fin n, invExpWeight (σ j) := by
  induction n generalizing k₀ with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    refine ediam_le fun x hx y hy ↦ ?_
    have hdx : dist x ((k₀.1 : ℂ) * (2 * Real.pi * Complex.I)) ≤ 1 / 2 :=
      Metric.mem_closedBall.mp hx
    have hdy : dist y ((k₀.1 : ℂ) * (2 * Real.pi * Complex.I)) ≤ 1 / 2 :=
      Metric.mem_closedBall.mp hy
    have hdxy : dist x y ≤ 1 := by
      calc dist x y
          ≤ dist x ((k₀.1 : ℂ) * (2 * Real.pi * Complex.I)) +
              dist ((k₀.1 : ℂ) * (2 * Real.pi * Complex.I)) y := dist_triangle _ _ _
        _ = dist x ((k₀.1 : ℂ) * (2 * Real.pi * Complex.I)) +
              dist y ((k₀.1 : ℂ) * (2 * Real.pi * Complex.I)) := by rw [dist_comm y]
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hdx hdy
        _ = 1 := by norm_num
    rw [edist_dist, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hdxy
  | succ n ih =>
    simp only [invExpCyl]
    have hlip := lipschitzOnWith_invExpBranch k₀.1 (σ 0).2
    have hsub := invExpCyl_subset_poleBall n (σ 0) (σ ∘ Fin.succ)
    have hstep : ediam (invExpBranch k₀.1 '' invExpCyl n (σ 0) (σ ∘ Fin.succ)) ≤
        invExpWeight (σ 0) * ediam (invExpCyl n (σ 0) (σ ∘ Fin.succ)) := by
      have h := (hlip.mono hsub).holderOnWith.ediam_image_le
      simpa [invExpWeight, ENNReal.ofReal] using h
    calc ediam (invExpBranch k₀.1 '' invExpCyl n (σ 0) (σ ∘ Fin.succ))
        ≤ invExpWeight (σ 0) * ediam (invExpCyl n (σ 0) (σ ∘ Fin.succ)) := hstep
      _ ≤ invExpWeight (σ 0) * ∏ j : Fin n, invExpWeight (σ j.succ) := by
          gcongr; exact ih (σ 0) (σ ∘ Fin.succ)
      _ = ∏ j : Fin (n + 1), invExpWeight (σ j) :=
          (Fin.prod_univ_succ (fun j : Fin (n + 1) ↦ invExpWeight (σ j))).symm

private lemma invExpWeight_le_inv25 (k : LargePoleIdx) :
    invExpWeight k ≤ (25 : ℝ≥0∞)⁻¹ := by
  have hk_real : (16 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast k.2
  have hk_sq : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hle : 1 / (25 * (k.1 : ℝ) ^ 2) ≤ (25 : ℝ)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  calc invExpWeight k
      ≤ ENNReal.ofReal (25 : ℝ)⁻¹ := ENNReal.ofReal_le_ofReal hle
    _ = (25 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num

private lemma tsum_invExpWeight_le_half :
    (∑' k : LargePoleIdx, invExpWeight k) ≤ (2 : ℝ≥0∞)⁻¹ := by
  let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 / (25 * (((n : ℝ) + 1) * ((n : ℝ) + 2))))
  have hg_sum : (∑' n : ℕ, g n) ≤ ENNReal.ofReal (1 / 25) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have hnn : ∀ n ∈ Finset.range N,
        0 ≤ 1 / (25 * (((n : ℝ) + 1) * ((n : ℝ) + 2))) := fun n _ ↦ by positivity
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hterm : ∀ n : ℕ, 1 / (25 * (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
        (1 / 25 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := fun n ↦ by
      have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have htele : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
        1 / ((0 : ℝ) + 1) - 1 / ((N : ℝ) + 1) := by
      have hsub := Finset.sum_range_sub' (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) N
      have hcongr : (∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) =
          ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        push_cast; ring
      rw [hcongr, hsub]
      simp
    rw [htele]
    have hpos : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
    norm_num
    linarith
  let φ : LargePoleIdx → Bool × ℕ := fun k ↦ (decide (0 ≤ k.1), k.1.natAbs - 2)
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ heq
    have hb : decide (0 ≤ k₁.1) = decide (0 ≤ k₂.1) := congrArg Prod.fst heq
    have hm : k₁.1.natAbs - 2 = k₂.1.natAbs - 2 := congrArg Prod.snd heq
    have h1_ge2 : 2 ≤ k₁.1.natAbs := by
      have : (16 : ℤ) ≤ (k₁.1.natAbs : ℤ) := by simpa [Int.natCast_natAbs] using k₁.2
      omega
    have h2_ge2 : 2 ≤ k₂.1.natAbs := by
      have : (16 : ℤ) ≤ (k₂.1.natAbs : ℤ) := by simpa [Int.natCast_natAbs] using k₂.2
      omega
    have habs : k₁.1.natAbs = k₂.1.natAbs := by omega
    ext
    have hsgn : (0 ≤ k₁.1) ↔ (0 ≤ k₂.1) := by simpa using congrArg (· = true) hb
    rcases le_or_gt 0 k₁.1 with h₁ | h₁
    · have h₂ : 0 ≤ k₂.1 := hsgn.mp h₁
      omega
    · have h₂ : k₂.1 < 0 := not_le.mp fun h ↦ h₁.not_ge (hsgn.mpr h)
      omega
  have hle_g : ∀ k : LargePoleIdx, invExpWeight k ≤ g (φ k).2 := by
    intro k
    dsimp [invExpWeight, g, φ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk_ge16 : 16 ≤ k.1.natAbs := by
      have : (16 : ℤ) ≤ (k.1.natAbs : ℤ) := by simpa [Int.natCast_natAbs] using k.2
      omega
    have hk_ge2 : 2 ≤ k.1.natAbs := by omega
    have hcast : ((k.1.natAbs - 2 : ℕ) : ℝ) + 2 = (k.1.natAbs : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hk_ge2
    have hcast1 : ((k.1.natAbs - 2 : ℕ) : ℝ) + 1 = (k.1.natAbs : ℝ) - 1 := by linarith
    have habs_eq : (k.1.natAbs : ℝ) = |(k.1 : ℝ)| := by simp
    have hsq : ((k.1.natAbs : ℝ)) ^ 2 = (k.1 : ℝ) ^ 2 := by
      rw [habs_eq, sq_abs]
    have hm_ge16 : (16 : ℝ) ≤ (k.1.natAbs : ℝ) := by exact_mod_cast hk_ge16
    have hdenom_pos : 0 < 25 * (((k.1.natAbs : ℝ) - 1) * (k.1.natAbs : ℝ)) := by nlinarith
    rw [hcast, hcast1, one_div, one_div]
    exact inv_anti₀ hdenom_pos (by nlinarith [hsq])
  have htsum_le : (∑' k : LargePoleIdx, invExpWeight k) ≤ ∑' p : Bool × ℕ, g p.2 := by
    calc ∑' k : LargePoleIdx, invExpWeight k
        ≤ ∑' k : LargePoleIdx, g (φ k).2 := tsum_le_tsum hle_g
      _ ≤ ∑' p : Bool × ℕ, g p.2 :=
          tsum_comp_le_tsum_of_injective hφ_inj (fun p : Bool × ℕ ↦ g p.2)
  have hbool : (∑' p : Bool × ℕ, g p.2) = 2 * ∑' n : ℕ, g n := by
    rw [tsum_prod', tsum_bool, two_mul]
  calc ∑' k : LargePoleIdx, invExpWeight k
      ≤ 2 * ∑' n : ℕ, g n := hbool ▸ htsum_le
    _ ≤ 2 * ENNReal.ofReal (1 / 25) := by gcongr
    _ ≤ (2 : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        norm_num

private lemma tsum_fin_prod {α : Type*} (n : ℕ) (c : α → ℝ≥0∞) :
    (∑' σ : Fin n → α, ∏ j : Fin n, c (σ j)) = (∑' a : α, c a) ^ n := by
  induction n with
  | zero =>
    simp [tsum_fintype]
  | succ n ih =>
    have heq : (∑' σ : Fin (n + 1) → α, ∏ j : Fin (n + 1), c (σ j)) =
        ∑' p : α × (Fin n → α), c p.1 * ∏ j : Fin n, c (p.2 j) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).tsum_eq]
      congr 1; ext ⟨a, τ⟩
      simp [Fin.prod_univ_succ]
    rw [heq, tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih, pow_succ']

private lemma exists_invExpPoleBall_of_large {w : ℂ} (hw_norm : 130 ≤ ‖w‖)
    (hw_ne : Complex.exp w ≠ 1) (hfw_norm : 130 ≤ ‖(Complex.exp w - 1)⁻¹‖) :
    ∃ k : LargePoleIdx, w ∈ invExpPoleBall k.1 ∧ w = invExpBranch k.1 ((Complex.exp w - 1)⁻¹) := by
  set u : ℂ := Complex.exp w - 1
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hw_ne
  have hu_le : ‖u‖ ≤ 1 / 130 := by
    rw [norm_inv] at hfw_norm
    rw [one_div]
    exact (le_inv_comm₀ (by norm_num) (norm_pos_iff.mpr hu_ne)).mp hfw_norm
  have hu_half : ‖u‖ ≤ 1 / 2 := hu_le.trans (by norm_num)
  have h1u_ne : 1 + u ≠ 0 := by
    have : 1 + u = Complex.exp w := by dsimp [u]; ring
    rw [this]; exact Complex.exp_ne_zero w
  have hexp_sub : Complex.exp (w - Complex.log (1 + u)) = 1 := by
    rw [Complex.exp_sub, Complex.exp_log h1u_ne]
    have : 1 + u = Complex.exp w := by dsimp [u]; ring
    rw [this, div_self (Complex.exp_ne_zero w)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_sub
  have hw_eq : w = (k : ℂ) * (2 * Real.pi * Complex.I) + Complex.log (1 + u) := by
    linear_combination hk
  have hlog_le : ‖Complex.log (1 + u)‖ ≤ 1 / 2 := by
    have h := Complex.norm_log_one_add_half_le_self hu_half
    linarith
  have hw_ball : w ∈ invExpPoleBall k := by
    rw [invExpPoleBall, Metric.mem_closedBall, dist_eq_norm, hw_eq, add_sub_cancel_left]
    exact hlog_le
  have hk_ge : 16 ≤ |k| := by
    have hcen : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ = 2 * Real.pi * |(k : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      ring
    have htri := norm_add_le ((k : ℂ) * (2 * Real.pi * Complex.I)) (Complex.log (1 + u))
    rw [← hw_eq, hcen] at htri
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have habs_nn : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
    have hk_real : (15 : ℝ) < |(k : ℝ)| := by nlinarith
    have hk_int : (15 : ℤ) < |k| := by exact_mod_cast hk_real
    omega
  refine ⟨⟨k, hk_ge⟩, hw_ball, ?_⟩
  simpa [invExpBranch, u, inv_inv] using hw_eq

private lemma invExpPoleBall_eq_of_mem {k₁ k₂ : ℤ} {z : ℂ}
    (h₁ : z ∈ invExpPoleBall k₁) (h₂ : z ∈ invExpPoleBall k₂) : k₁ = k₂ := by
  have hd1 : ‖z - (k₁ : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 1 / 2 := by
    simpa [invExpPoleBall, Metric.mem_closedBall, dist_eq_norm] using h₁
  have hd2 : ‖z - (k₂ : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 1 / 2 := by
    simpa [invExpPoleBall, Metric.mem_closedBall, dist_eq_norm] using h₂
  have hdiff : ‖((k₁ - k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 1 := by
    have heq : ((k₁ - k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        (z - (k₂ : ℂ) * (2 * Real.pi * Complex.I)) -
          (z - (k₁ : ℂ) * (2 * Real.pi * Complex.I)) := by
      push_cast; ring
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  have hnorm : ‖((k₁ - k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I)‖ =
      2 * Real.pi * |((k₁ - k₂ : ℤ) : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    ring
  rw [hnorm] at hdiff
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt1 : |((k₁ - k₂ : ℤ) : ℝ)| < 1 := by nlinarith
  have hlt1' : |k₁ - k₂| < (1 : ℤ) := by exact_mod_cast hlt1
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hlt1')

private lemma dimH_preimage_inv_exp_sub_one_le (S : Set ℂ) :
    dimH {z : ℂ | Complex.exp z ≠ 1 ∧ (Complex.exp z - 1)⁻¹ ∈ S} ≤ dimH S := by
  let E : Set ℂ := {z : ℂ | Complex.exp z ≠ 1 ∧ (Complex.exp z - 1)⁻¹ ∈ S}
  have hstep1 : dimH E ≤ dimH ((fun z : ℂ ↦ (-1 : ℂ) + Complex.exp z) '' E) :=
    dimH_le_dimH_image_add_exp (-1 : ℂ) E
  have hsub : (fun z : ℂ ↦ (-1 : ℂ) + Complex.exp z) '' E ⊆
      (fun u : ℂ ↦ u⁻¹) '' (S \ {0}) := by
    rintro w ⟨z, ⟨hz_ne, hz_S⟩, rfl⟩
    refine ⟨(Complex.exp z - 1)⁻¹, ⟨hz_S, inv_ne_zero (sub_ne_zero.mpr hz_ne)⟩, ?_⟩
    dsimp only
    rw [inv_inv]; ring
  have hstep2 : dimH ((fun u : ℂ ↦ u⁻¹) '' (S \ {0})) ≤ dimH (S \ {0}) := by
    refine dimH_image_le_of_locally_lipschitzOn fun x hx ↦ ?_
    have hx0 : x ≠ 0 := hx.2
    have hr : 0 < ‖x‖ / 2 := half_pos (norm_pos_iff.mpr hx0)
    refine ⟨Real.toNNReal (4 / ‖x‖ ^ 2), Metric.ball x (‖x‖ / 2),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), ?_⟩
    intro u hu v hv
    have hu_ge : ‖x‖ / 2 ≤ ‖u‖ := by
      have htri := norm_sub_norm_le x u
      have hlt : ‖u - x‖ < ‖x‖ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      rw [norm_sub_rev] at htri
      linarith
    have hv_ge : ‖x‖ / 2 ≤ ‖v‖ := by
      have htri := norm_sub_norm_le x v
      have hlt : ‖v - x‖ < ‖x‖ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      rw [norm_sub_rev] at htri
      linarith
    have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdist : ‖u⁻¹ - v⁻¹‖ ≤ (4 / ‖x‖ ^ 2) * ‖u - v‖ := by
      have heq : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by field_simp [hu0, hv0]
      rw [heq, norm_div, norm_mul, norm_sub_rev, div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hprod : ‖x‖ ^ 2 / 4 ≤ ‖u‖ * ‖v‖ := by nlinarith
      have hxsq : 0 < ‖x‖ ^ 2 / 4 := by positivity
      calc (‖u‖ * ‖v‖)⁻¹ ≤ (‖x‖ ^ 2 / 4)⁻¹ := inv_anti₀ hxsq hprod
        _ = 4 / ‖x‖ ^ 2 := by field_simp
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hnn : 0 ≤ 4 / ‖x‖ ^ 2 := by positivity
    change ENNReal.ofReal ‖u⁻¹ - v⁻¹‖ ≤ ENNReal.ofReal (4 / ‖x‖ ^ 2) * ENNReal.ofReal ‖u - v‖
    rw [← ENNReal.ofReal_mul hnn]
    exact ENNReal.ofReal_le_ofReal hdist
  exact hstep1.trans ((dimH_mono hsub).trans (hstep2.trans (dimH_mono Set.sdiff_subset)))

/-- The escaping set of `z ↦ (Complex.exp z - 1)⁻¹` has Hausdorff dimension at most `1`. -/
theorem dimH_meromorphicEscapingSet_inv_exp_sub_one_le_one :
    dimH (meromorphicEscapingSet (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹)) ≤ 1 := by
  let f : ℂ → ℂ := fun z ↦ (Complex.exp z - 1)⁻¹
  have hnf : meroEval f = f := meroEval_eq_self meromorphicNFOn_inv_exp_sub_one
  let Ecore : Set ℂ :=
    {z : ℂ | ∀ n : ℕ, Complex.exp (f^[n] z) ≠ 1 ∧ 130 ≤ ‖f^[n] z‖}
  have hcore_piece : ∀ k₀ : LargePoleIdx, dimH (Ecore ∩ invExpPoleBall k₀.1) ≤ 1 := by
    intro k₀
    have hμ0 : μH[(1 : ℝ)] (Ecore ∩ invExpPoleBall k₀.1) = 0 := by
      have hle := Measure.hausdorffMeasure_le_liminf_tsum (d := (1 : ℝ))
        (s := Ecore ∩ invExpPoleBall k₀.1)
        (r := fun n : ℕ ↦ ((25 : ℝ≥0∞)⁻¹) ^ n)
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
          rw [ENNReal.inv_lt_one]; norm_num))
        (t := fun n σ ↦ invExpCyl n k₀ σ)
        (Filter.Eventually.of_forall fun n σ ↦ by
          calc ediam (invExpCyl n k₀ σ)
              ≤ ∏ j : Fin n, invExpWeight (σ j) := ediam_invExpCyl_le n k₀ σ
            _ ≤ ∏ _j : Fin n, (25 : ℝ≥0∞)⁻¹ :=
                Finset.prod_le_prod fun j _ ↦ invExpWeight_le_inv25 (σ j)
            _ = ((25 : ℝ≥0∞)⁻¹) ^ n := by simp)
        (Filter.Eventually.of_forall fun n z hz ↦ ?_)
      · have hsum_le : ∀ n : ℕ,
            (∑' σ : Fin n → LargePoleIdx, ediam (invExpCyl n k₀ σ) ^ (1 : ℝ)) ≤
              ((2 : ℝ≥0∞)⁻¹) ^ n := fun n ↦ by
          simp_rw [ENNReal.rpow_one]
          calc (∑' σ : Fin n → LargePoleIdx, ediam (invExpCyl n k₀ σ))
              ≤ ∑' σ : Fin n → LargePoleIdx, ∏ j : Fin n, invExpWeight (σ j) :=
                tsum_le_tsum fun σ ↦ ediam_invExpCyl_le n k₀ σ
            _ = (∑' k : LargePoleIdx, invExpWeight k) ^ n := tsum_fin_prod n invExpWeight
            _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := pow_le_pow_left' tsum_invExpWeight_le_half n
        have hlim_zero : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ n) atTop (𝓝 0) :=
          ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
            rw [ENNReal.inv_lt_one]; norm_num)
        have hliminf0 : liminf (fun n : ℕ ↦
            ∑' σ : Fin n → LargePoleIdx, ediam (invExpCyl n k₀ σ) ^ (1 : ℝ)) atTop ≤ 0 :=
          (liminf_le_liminf (Filter.Eventually.of_forall hsum_le)).trans hlim_zero.liminf_eq.le
        exact le_antisymm (hle.trans hliminf0) bot_le
      · rcases hz with ⟨hz_core, hz_ball⟩
        have hstep : ∀ j : ℕ, ∃ k : LargePoleIdx,
            f^[j] z ∈ invExpPoleBall k.1 ∧ f^[j] z = invExpBranch k.1 (f^[j + 1] z) := by
          intro j
          have hj := hz_core j
          have hj1 := hz_core (j + 1)
          rw [Function.iterate_succ_apply'] at hj1
          simpa [Function.iterate_succ_apply'] using
            exists_invExpPoleBall_of_large hj.2 hj.1 hj1.2
        choose κ hκ_ball hκ_eq using hstep
        have hκ0 : κ 0 = k₀ := Subtype.ext (invExpPoleBall_eq_of_mem (hκ_ball 0) hz_ball)
        have hmem_cyl : ∀ m j : ℕ,
            f^[j] z ∈ invExpCyl m (κ j) (fun i : Fin m ↦ κ (j + i.1 + 1)) := by
          intro m
          induction m with
          | zero => intro j; exact hκ_ball j
          | succ m ih =>
            intro j
            simp only [invExpCyl, mem_image]
            refine ⟨f^[j + 1] z, ?_, (hκ_eq j).symm⟩
            have h := ih (j + 1)
            convert h using 2
            · simp
            · ext i; simp [add_assoc, add_comm, add_left_comm]
        refine mem_iUnion.mpr ⟨fun i : Fin n ↦ κ (i.1 + 1), ?_⟩
        simpa [hκ0] using hmem_cyl n 0
    refine dimH_le_of_hausdorffMeasure_ne_top (d := 1) ?_
    change μH[(1 : ℝ)] (Ecore ∩ invExpPoleBall k₀.1) ≠ ⊤
    rw [hμ0]
    exact ENNReal.zero_ne_top
  have hcore_cov : Ecore ⊆ ⋃ k₀ : LargePoleIdx, Ecore ∩ invExpPoleBall k₀.1 := by
    intro z hz
    have h0 := hz 0
    have h1 := hz 1
    simp only [Function.iterate_zero_apply, Function.iterate_one] at h0 h1
    obtain ⟨k₀, hk₀_ball, _⟩ := exists_invExpPoleBall_of_large h0.2 h0.1 h1.2
    exact mem_iUnion.mpr ⟨k₀, hz, hk₀_ball⟩
  have hcore_le : dimH Ecore ≤ 1 :=
    (dimH_mono hcore_cov).trans (by rw [dimH_iUnion]; exact iSup_le hcore_piece)
  let preSet : ℕ → Set ℂ := fun N ↦
    {z : ℂ | (∀ j < N, Complex.exp (f^[j] z) ≠ 1) ∧ f^[N] z ∈ Ecore}
  have hpre_le : ∀ N : ℕ, dimH (preSet N) ≤ dimH Ecore := by
    intro N
    induction N with
    | zero =>
      have heq : preSet 0 = Ecore := by ext z; simp [preSet]
      rw [heq]
    | succ N ih =>
      have hsub : preSet (N + 1) ⊆ {z : ℂ | Complex.exp z ≠ 1 ∧ f z ∈ preSet N} := by
        intro z ⟨hpoles, hcore⟩
        refine ⟨by simpa using hpoles 0 (Nat.zero_lt_succ N), ?_, ?_⟩
        · intro j hj
          simpa [Function.iterate_succ_apply] using hpoles (j + 1) (Nat.succ_lt_succ hj)
        · simpa [Function.iterate_succ_apply] using hcore
      exact (dimH_mono hsub).trans ((dimH_preimage_inv_exp_sub_one_le (preSet N)).trans ih)
  have hesc_sub : meromorphicEscapingSet f ⊆ ⋃ N : ℕ, preSet N := by
    intro z hz
    rw [mem_meromorphicEscapingSet_iff, hnf] at hz
    obtain ⟨hpoles, hinf⟩ := hz
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hinf.eventually_ge_atTop 130)
    refine mem_iUnion.mpr ⟨N, ?_, ?_⟩
    · intro j _
      have hj := hpoles.poleMultiplicity_iterate_eq_zero j
      rw [hnf] at hj
      exact (poleMultiplicity_inv_exp_sub_one_eq_zero_iff (f^[j] z)).mp hj
    · intro n
      have hmn := hpoles.poleMultiplicity_iterate_eq_zero (n + N)
      rw [hnf] at hmn
      rw [← Function.iterate_add_apply]
      exact ⟨(poleMultiplicity_inv_exp_sub_one_eq_zero_iff (f^[n + N] z)).mp hmn,
        hN (n + N) (Nat.le_add_left N n)⟩
  calc dimH (meromorphicEscapingSet f)
      ≤ dimH (⋃ N : ℕ, preSet N) := dimH_mono hesc_sub
    _ = ⨆ N : ℕ, dimH (preSet N) := dimH_iUnion preSet
    _ ≤ dimH Ecore := iSup_le hpre_le
    _ ≤ 1 := hcore_le

/-- The escaping set of `z ↦ (Complex.exp z - 1)⁻¹` has Hausdorff dimension strictly less than `2`.
-/
theorem dimH_meromorphicEscapingSet_inv_exp_sub_one_lt_two :
    dimH (meromorphicEscapingSet (fun z : ℂ ↦ (Complex.exp z - 1)⁻¹)) < 2 :=
  dimH_meromorphicEscapingSet_inv_exp_sub_one_le_one.trans_lt (by norm_num)

/-- **Sharpness of `IsMeromorphicAsymptoticValue f ∞` in the Barański–Schubert theorem.** There
exists a transcendental meromorphic map `f : ℂ → ℂ` of finite Nevanlinna order belonging to class
$\mathcal{B}$ without `∞` as a meromorphic asymptotic value whose escaping set has Hausdorff
dimension strictly less than `2`. -/
theorem exists_sharpness_drop_asymptoticValue_infty :
    ∃ f : ℂ → ℂ, ValueDistribution.IsTranscendental f ∧
      ValueDistribution.IsFiniteNevanlinnaOrder f ∧ InClassB f ∧
      ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) ∧
      dimH (meromorphicEscapingSet f) < 2 :=
  ⟨fun z ↦ (Complex.exp z - 1)⁻¹, isTranscendental_inv_exp_sub_one,
    isFiniteNevanlinnaOrder_inv_exp_sub_one, inClassB_inv_exp_sub_one,
    not_isMeromorphicAsymptoticValue_inv_exp_sub_one_infty,
    dimH_meromorphicEscapingSet_inv_exp_sub_one_lt_two⟩

end BaseCaseAndSharpness

end Dynamics
