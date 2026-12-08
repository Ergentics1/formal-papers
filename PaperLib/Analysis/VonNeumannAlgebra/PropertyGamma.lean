module

public import PaperLib.Analysis.VonNeumannAlgebra.ContinuousLogic
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType

import PaperLib.Analysis.OperatorAlgebraClassification.DyadicTower
import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.TracialExpectation
import PaperLib.Analysis.VonNeumannAlgebra.SemifiniteFactor
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.GroupTheory.Amenable.Complex
import TauCeti.Topology.Algebra.Group.UCB.Discrete

/-!
# Effros's Theorem, Amenable ICC Group Factors, and Property Gamma

This module builds on `PaperLib.Analysis.VonNeumannAlgebra.ContinuousLogic` to establish:
1. **Effros's conjugation Reiter theorem (1975)**: if all Farah–Hart–Sherman Property $\Gamma$
   sentences vanish on $(L(G), \tau_G)$ (in particular, if $(L(G), \tau_G)$ has Property $\Gamma$),
   then the conjugation action of $G$ on $G \setminus \{1\}$ satisfies the $\ell^1$ Reiter
   condition.
2. **Injectivity of $L(G)$ for discrete amenable groups $G$**: averaging against a left-invariant
   complex mean produces a conditional expectation onto $L(G)'$, whence $L(G)$ is injective by
   commutant invariance.
3. **Type $\mathrm{II}_1$ factor structure of $L(G)$ for infinite ICC groups $G$**: the canonical
   trace induces a normal faithful semifinite trace $D_G$ on the factor $L(G)$; ruling out minimal
   projections via infinite-dimensionality yields `StarProjection.IsTypeII1Factor`.
4. **Property $\Gamma$ for separable injective Type $\mathrm{II}_1$ factors and countable infinite
   amenable discrete ICC groups**: constructed directly from the canonical dyadic matrix-unit
   tower.

## Main declarations

* `VonNeumannAlgebra.effros_conjugation_reiter_of_propertyGammaSentence_eq_zero`,
  `VonNeumannAlgebra.effros_conjugation_reiter_of_hasPropertyGamma`.
* `VonNeumannAlgebra.isInjective_groupVonNeumannAlgebra_of_amenable`,
  `VonNeumannAlgebra.isTypeII1Factor_groupVonNeumannAlgebra_of_icc`.
* `VonNeumannAlgebra.hasPropertyGamma_of_isInjective_isTypeII1Factor`,
  `VonNeumannAlgebra.hasPropertyGamma_groupVonNeumannAlgebra_of_amenable_icc`.
-/

@[expose] public section

open scoped BoundedContinuousFunction CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix
open scoped NNReal Topology
open Filter TauCeti TopologicalSpace

namespace VonNeumannAlgebra

/-! ### Section 1: Effros's Conjugation Reiter Theorem (1975) -/

section EffrosTheorem

private lemma lp_two_norm_sq_eq_tsum {G : Type*} (ξ : lp (fun _ : G ↦ ℂ) 2) :
    ‖ξ‖ ^ 2 = ∑' x : G, ‖ξ x‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa [h2] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ξ

private lemma lp_two_summable_norm_sq {G : Type*} (ξ : lp (fun _ : G ↦ ℂ) 2) :
    Summable (fun x : G ↦ ‖ξ x‖ ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa [h2] using (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private lemma lp_two_sum_emb_sq_le {G α : Type*} (ξ : lp (fun _ : G ↦ ℂ) 2)
    (S : Finset α) (emb : α ↪ G) : ∑ x ∈ S, ‖ξ (emb x)‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  calc ∑ x ∈ S, ‖ξ (emb x)‖ ^ 2
      = ∑ y ∈ S.map emb, ‖ξ y‖ ^ 2 := (Finset.sum_map S emb (fun y ↦ ‖ξ y‖ ^ 2)).symm
    _ ≤ ∑' y : G, ‖ξ y‖ ^ 2 := (lp_two_summable_norm_sq ξ).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
    _ = ‖ξ‖ ^ 2 := (lp_two_norm_sq_eq_tsum ξ).symm

private lemma lp_two_tsum_ne_one {G : Type*} [One G] (ξ : lp (fun _ : G ↦ ℂ) 2) :
    (∑' x : {x : G // x ≠ 1}, ‖ξ x.1‖ ^ 2) + ‖ξ 1‖ ^ 2 = ‖ξ‖ ^ 2 := by
  classical
  let f : G → ℝ := fun g ↦ ‖ξ g‖ ^ 2
  let S : Set G := {x : G | x ≠ 1}
  have hsing := hasSum_ite_eq (1 : G) (f 1)
  have htsum : ∑' x : G, f x = (∑' x : G, S.indicator f x) + f 1 := by
    have hadd : f = fun x : G ↦ S.indicator f x + (if x = 1 then f 1 else 0) :=
      funext fun x ↦ by by_cases hx : x = 1 <;> simp [S, hx]
    conv_lhs => rw [hadd]
    exact (((lp_two_summable_norm_sq ξ).indicator S).tsum_add hsing.summable).trans
      (by rw [hsing.tsum_eq])
  have hsub : (∑' x : {x : G // x ≠ 1}, ‖ξ x.1‖ ^ 2) = ∑' x : G, S.indicator f x :=
    tsum_subtype S f
  rw [hsub]
  exact htsum.symm.trans (lp_two_norm_sq_eq_tsum ξ).symm

private def conjNeOne {G : Type*} [Group G] (g : G) :
    {x : G // x ≠ 1} ≃ {x : G // x ≠ 1} where
  toFun x := ⟨g⁻¹ * x.1 * g, fun h ↦ x.2 (by
    simpa [mul_assoc] using congrArg (fun z ↦ g * z * g⁻¹) h)⟩
  invFun x := ⟨g * x.1 * g⁻¹, fun h ↦ x.2 (by
    simpa [mul_assoc] using congrArg (fun z ↦ g⁻¹ * z * g) h)⟩
  left_inv x := Subtype.ext (by group)
  right_inv x := Subtype.ext (by group)

private lemma comm_leftRegularElem_apply_groupDelta {G : Type*} [Group G]
    (u : groupVonNeumannAlgebra G) (g x : G) :
    ((u * leftRegularElem G g - leftRegularElem G g * u).1 (groupDelta (1 : G))) (x * g) =
      u.1 (groupDelta (1 : G)) x - u.1 (groupDelta (1 : G)) (g⁻¹ * x * g) := by
  have hcomm_r : u.1 * rightRegularCLM G g⁻¹ = rightRegularCLM G g⁻¹ * u.1 :=
    mem_commutant_iff.mp (rightRegularCLM_mem_commutant_groupVonNeumannAlgebra g⁻¹) u.1 u.2
  have hux : (u * leftRegularElem G g).1 (groupDelta (1 : G)) =
      rightRegularCLM G g⁻¹ (u.1 (groupDelta (1 : G))) := by
    change (u.1 * leftRegularCLM G g) (groupDelta (1 : G)) = _
    rw [mul_apply_eq_comp, leftRegularCLM_groupDelta, mul_one,
      show groupDelta g = rightRegularCLM G g⁻¹ (groupDelta (1 : G)) by
        rw [rightRegularCLM_groupDelta, one_mul, inv_inv],
      ← mul_apply_eq_comp, hcomm_r, mul_apply_eq_comp]
  change ((u * leftRegularElem G g).1 (groupDelta (1 : G)) -
    leftRegularCLM G g (u.1 (groupDelta (1 : G)))) (x * g) = _
  rw [lp.coeFn_sub, Pi.sub_apply, hux, rightRegularCLM_apply, leftRegularCLM_apply,
    mul_assoc, mul_inv_cancel, mul_one, mul_assoc]

private lemma effros_conj_l1_variation_bound {G : Type*} [Group G]
    (u : groupVonNeumannAlgebra G) (g : G) {δ : ℝ}
    (hξ_norm : ‖u.1 (groupDelta (1 : G))‖ ≤ 1)
    (hw_norm : ‖(u * leftRegularElem G g - leftRegularElem G g * u).1 (groupDelta (1 : G))‖ < δ) :
    let q₀ : {x : G // x ≠ 1} → ℝ := fun x ↦ ‖u.1 (groupDelta (1 : G)) x.1‖ ^ 2
    Summable (fun x ↦ |q₀ (conjNeOne g x) - q₀ x|) ∧
      ∑' x, |q₀ (conjNeOne g x) - q₀ x| < 2 * δ := by
  intro q₀
  let ξ := u.1 (groupDelta (1 : G))
  let w := (u * leftRegularElem G g - leftRegularElem G g * u).1 (groupDelta (1 : G))
  have hF : ∀ S : Finset {x : G // x ≠ 1},
      ∑ x ∈ S, |q₀ (conjNeOne g x) - q₀ x| ≤ 2 * ‖w‖ * ‖ξ‖ := fun S ↦ by
    have hterm : ∀ x : {x : G // x ≠ 1},
        |q₀ (conjNeOne g x) - q₀ x| ≤ ‖w (x.1 * g)‖ * (‖ξ (g⁻¹ * x.1 * g)‖ + ‖ξ x.1‖) := by
      intro x
      have hnn : 0 ≤ ‖ξ (g⁻¹ * x.1 * g)‖ + ‖ξ x.1‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      change |‖ξ (g⁻¹ * x.1 * g)‖ ^ 2 - ‖ξ x.1‖ ^ 2| ≤
        ‖w (x.1 * g)‖ * (‖ξ (g⁻¹ * x.1 * g)‖ + ‖ξ x.1‖)
      rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_right ?_ hnn
      calc |‖ξ (g⁻¹ * x.1 * g)‖ - ‖ξ x.1‖|
          = |‖ξ x.1‖ - ‖ξ (g⁻¹ * x.1 * g)‖| := abs_sub_comm _ _
        _ ≤ ‖ξ x.1 - ξ (g⁻¹ * x.1 * g)‖ := abs_norm_sub_norm_le _ _
        _ = ‖w (x.1 * g)‖ := by rw [← comm_leftRegularElem_apply_groupDelta u g x.1]
    have hwS : ∑ x ∈ S, ‖w (x.1 * g)‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      lp_two_sum_emb_sq_le w S ⟨fun x ↦ x.1 * g, fun _ _ h ↦ Subtype.ext (mul_right_cancel h)⟩
    have hs1 : ∑ x ∈ S, ‖ξ (g⁻¹ * x.1 * g)‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
      lp_two_sum_emb_sq_le ξ S ⟨fun x ↦ g⁻¹ * x.1 * g, fun _ _ h ↦ Subtype.ext (by
        simpa [mul_assoc] using congrArg (fun z ↦ g * z * g⁻¹) h)⟩
    have hs2 : ∑ x ∈ S, ‖ξ x.1‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
      lp_two_sum_emb_sq_le ξ S ⟨Subtype.val, Subtype.val_injective⟩
    have hξS : ∑ x ∈ S, (‖ξ (g⁻¹ * x.1 * g)‖ + ‖ξ x.1‖) ^ 2 ≤ 4 * ‖ξ‖ ^ 2 := by
      calc ∑ x ∈ S, (‖ξ (g⁻¹ * x.1 * g)‖ + ‖ξ x.1‖) ^ 2
          ≤ ∑ x ∈ S, (2 * ‖ξ (g⁻¹ * x.1 * g)‖ ^ 2 + 2 * ‖ξ x.1‖ ^ 2) :=
            Finset.sum_le_sum fun x _ ↦ by nlinarith [sq_nonneg (‖ξ (g⁻¹ * x.1 * g)‖ - ‖ξ x.1‖)]
        _ = 2 * (∑ x ∈ S, ‖ξ (g⁻¹ * x.1 * g)‖ ^ 2) + 2 * (∑ x ∈ S, ‖ξ x.1‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 4 * ‖ξ‖ ^ 2 := by linarith
    have hsq_bd : (∑ x ∈ S, ‖w (x.1 * g)‖ * (‖ξ (g⁻¹ * x.1 * g)‖ + ‖ξ x.1‖)) ^ 2 ≤
        (2 * ‖w‖ * ‖ξ‖) ^ 2 := by
      calc _ ≤ (∑ x ∈ S, ‖w (x.1 * g)‖ ^ 2) * (∑ x ∈ S, (‖ξ (g⁻¹ * x.1 * g)‖ + ‖ξ x.1‖) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq S _ _
        _ ≤ ‖w‖ ^ 2 * (4 * ‖ξ‖ ^ 2) :=
            mul_le_mul hwS hξS (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (2 * ‖w‖ * ‖ξ‖) ^ 2 := by ring
    exact (Finset.sum_le_sum fun x _ ↦ hterm x).trans (le_of_sq_le_sq hsq_bd (by positivity))
  have hsumm : Summable (fun x : {x : G // x ≠ 1} ↦ |q₀ (conjNeOne g x) - q₀ x|) :=
    summable_of_sum_le (fun _ ↦ abs_nonneg _) hF
  refine ⟨hsumm, (hsumm.tsum_le_of_sum_le hF).trans_lt ?_⟩
  have : 2 * ‖w‖ * ‖ξ‖ ≤ 2 * ‖w‖ * 1 := mul_le_mul_of_nonneg_left hξ_norm (by positivity)
  linarith

private lemma effros_truncate_normalize {G : Type*} [Group G]
    (q₀ : {x : G // x ≠ 1} → ℝ) (hq₀_nn : ∀ x, 0 ≤ q₀ x) (hq₀_sum : Summable q₀)
    (hq₀_gt : 1 / 2 < ∑' x, q₀ x) {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (K : Finset G)
    (hvar : ∀ g ∈ K, Summable (fun x ↦ |q₀ (conjNeOne g x) - q₀ x|) ∧
      ∑' x, |q₀ (conjNeOne g x) - q₀ x| < 2 * δ) :
    ∃ p : {x : G // x ≠ 1} → ℝ,
      (∀ x, 0 ≤ p x) ∧ p.HasFiniteSupport ∧ (∑' x, p x) = 1 ∧
      ∀ g ∈ K, ∑' x, |p (conjNeOne g x) - p x| < 16 * δ := by
  classical
  obtain ⟨S₀, hS₀⟩ := (Metric.tendsto_atTop.mp hq₀_sum.hasSum) δ hδ
  have hS₀_tail : (∑' x, q₀ x) - ∑ x ∈ S₀, q₀ x < δ := by
    have h1 := hS₀ S₀ le_rfl; rw [Real.dist_eq, abs_sub_lt_iff] at h1; exact h1.2
  let q : {x : G // x ≠ 1} → ℝ := fun x ↦ if x ∈ S₀ then q₀ x else 0
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ by
    dsimp [q]; split_ifs <;> [exact hq₀_nn x; exact le_rfl]
  have hq_supp : q.HasFiniteSupport := S₀.finite_toSet.subset fun x hx ↦ by
    simp only [Function.mem_support, q, ne_eq, ite_eq_right_iff, not_forall] at hx; exact hx.1
  have hq_summ : Summable q := summable_of_ne_finset_zero (s := S₀) fun x hx ↦ by simp [q, hx]
  have hq_tsum : ∑' x, q x = ∑ x ∈ S₀, q₀ x :=
    (tsum_eq_sum (s := S₀) (fun x hx ↦ by simp [q, hx])).trans
      (Finset.sum_congr rfl fun x hx ↦ by simp [q, hx])
  let Z : ℝ := ∑' x, q x
  have hZ_gt : 1 / 4 < Z := by linarith
  have hZ_pos : 0 < Z := by linarith
  let p : {x : G // x ≠ 1} → ℝ := fun x ↦ Z⁻¹ * q x
  refine ⟨p, fun x ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hq_nn x),
    hq_supp.subset fun x hx hq0 ↦ hx (by simp [p, hq0]),
    by simp only [p, tsum_mul_left]; exact inv_mul_cancel₀ hZ_pos.ne', fun g hg ↦ ?_⟩
  have hdiff_sub : (fun x : {x : G // x ≠ 1} ↦ |q₀ x - q x|) = fun x ↦ q₀ x - q x :=
    funext fun x ↦ by
      dsimp only [q]; split_ifs
      · simp
      · rw [sub_zero, abs_of_nonneg (hq₀_nn x)]
  have hdiff_q_q₀ : ∑' x : {x : G // x ≠ 1}, |q₀ x - q x| < δ := by
    rw [hdiff_sub, hq₀_sum.tsum_sub hq_summ, hq_tsum]; exact hS₀_tail
  obtain ⟨hvar_sum, hvar_lt⟩ := hvar g hg
  let f1 := fun x ↦ |q (conjNeOne g x) - q₀ (conjNeOne g x)|
  let f2 := fun x ↦ |q₀ (conjNeOne g x) - q₀ x|
  let f3 := fun x ↦ |q₀ x - q x|
  have hf3 : Summable f3 := by
    rw [show f3 = fun x ↦ q₀ x - q x from hdiff_sub]; exact hq₀_sum.sub hq_summ
  have hf1 : Summable f1 := ((conjNeOne g).summable_iff (f := fun x ↦ |q x - q₀ x|)).mpr
    (by simpa only [f3, abs_sub_comm] using hf3)
  have hf1_tsum : ∑' x, f1 x = ∑' x, f3 x := by
    change (∑' x, |q (conjNeOne g x) - q₀ (conjNeOne g x)|) = ∑' x, |q₀ x - q x|
    rw [(conjNeOne g).tsum_eq (fun x ↦ |q x - q₀ x|)]
    congr 1; funext x; exact abs_sub_comm _ _
  have hq_bd : ∀ x, |q (conjNeOne g x) - q x| ≤ f1 x + f2 x + f3 x := fun x ↦ by
    linarith [abs_sub_le (q (conjNeOne g x)) (q₀ (conjNeOne g x)) (q x),
      abs_sub_le (q₀ (conjNeOne g x)) (q₀ x) (q x)]
  have hq_tsum_lt : ∑' x, |q (conjNeOne g x) - q x| < 4 * δ := by
    have hqs := ((hf1.add hvar_sum).add hf3).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hq_bd
    calc ∑' x, |q (conjNeOne g x) - q x|
        ≤ ∑' x, (f1 x + f2 x + f3 x) := hqs.tsum_le_tsum hq_bd ((hf1.add hvar_sum).add hf3)
      _ = (∑' x, f3 x) + (∑' x, f2 x) + (∑' x, f3 x) := by
          rw [(hf1.add hvar_sum).tsum_add hf3, hf1.tsum_add hvar_sum, hf1_tsum]
      _ < 4 * δ := by linarith
  have hp_eq : (fun x ↦ |p (conjNeOne g x) - p x|) = fun x ↦ Z⁻¹ * |q (conjNeOne g x) - q x| :=
    funext fun x ↦ by simp only [p, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
  rw [hp_eq, tsum_mul_left]
  have hZinv : Z⁻¹ < 4 := by rw [inv_lt_iff_one_lt_mul₀ hZ_pos]; linarith
  have hq_nn_tsum : 0 ≤ ∑' x, |q (conjNeOne g x) - q x| := tsum_nonneg fun _ ↦ abs_nonneg _
  nlinarith

/-- **Effros's theorem (1975), Reiter $\ell^1$ form**: if every `propertyGammaSentence k` vanishes
on $(L(G), \tau_G)$, then the conjugation action of $G$ on $G \setminus \{1\}$ admits finitely
supported $\ell^1$-probability measures that are approximately conjugation-invariant. -/
theorem effros_conjugation_reiter_of_propertyGammaSentence_eq_zero {G : Type*} [Group G]
    (hgamma : ∀ k : ℕ,
      (propertyGammaSentence k).eval (groupVonNeumannAlgebra G) (groupTrace G) = 0)
    (K : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : {x : G // x ≠ 1} → ℝ,
      (∀ x, 0 ≤ p x) ∧ p.HasFiniteSupport ∧ (∑' x, p x) = 1 ∧
      ∑ g ∈ K, ∑' x : {x : G // x ≠ 1},
        |p ⟨g⁻¹ * x.1 * g, fun h ↦ x.2 (by
          simpa [mul_assoc] using congrArg (fun z ↦ g * z * g⁻¹) h)⟩ - p x| < ε := by
  classical
  let k : ℕ := Fintype.card K
  have hk_card : k = K.card := Fintype.card_coe K
  let eK : Fin k ≃ K := (Fintype.equivFin K).symm
  let gVec : Fin k → G := fun i ↦ (eK i).1
  let xVec : Fin k → groupVonNeumannAlgebra G := fun i ↦ leftRegularElem G (gVec i)
  let δ : ℝ := min (1 / 4) (ε / (16 * (k + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hxVec_norm : ∀ i : Fin k, ‖xVec i‖ ≤ (1 : ℝ≥0) := fun i ↦
    (lpReindexEquiv (Equiv.mulLeft (gVec i)⁻¹)).toLinearIsometry.norm_toContinuousLinearMap_le
  have hinf_lt : (TracialFormula.infBall 1 (propertyGammaBody k)).eval
      (groupVonNeumannAlgebra G) (groupTrace G) xVec < δ := by
    have hle := le_supBallN_eval k (.infBall 1 (propertyGammaBody k))
      (groupVonNeumannAlgebra G) (groupTrace G) (isTracialState_groupTrace G) xVec hxVec_norm
    have h0 : (supBallN k (.infBall 1 (propertyGammaBody k))).eval
        (groupVonNeumannAlgebra G) (groupTrace G) Fin.elim0 = 0 := by
      simpa [propertyGammaSentence_def, tracialSentence_eval_def] using hgamma k
    linarith
  obtain ⟨_, ⟨u, hu_norm, rfl⟩, hy_lt⟩ := (csInf_lt_iff
    (TracialFormula.bddBelow_eval_ball _ _ (isTracialState_groupTrace G) 1 xVec)
    (TracialFormula.nonempty_eval_ball _ _ _ 1 xVec)).mp hinf_lt
  obtain ⟨hu_unit, _, hu_re, hu_im, hu_comm⟩ := lt_of_propertyGammaBody_eval_lt hy_lt
  let ξ : lp (fun _ : G ↦ ℂ) 2 := u.1 (groupDelta (1 : G))
  have hξ_norm_le : ‖ξ‖ ≤ 1 := by
    have h1 := u.1.le_opNorm (groupDelta (1 : G))
    have hd1 : ‖groupDelta (1 : G)‖ = 1 := by
      have hsq : ‖groupDelta (1 : G)‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_groupDelta_left, groupDelta_eq_single,
          lp.single_apply_self, RCLike.one_re]
      nlinarith [norm_nonneg (groupDelta (1 : G))]
    have hu1 : ‖u.1‖ ≤ 1 := hu_norm
    nlinarith [norm_nonneg ξ]
  have hξ_sq_gt : 1 - δ < ‖ξ‖ ^ 2 := by
    have hre_le : |(groupTrace G (star u * u - 1)).re| < δ :=
      (Complex.abs_re_le_norm _).trans_lt
        ((norm_apply_le_tracialL2Norm (isTracialState_groupTrace G).map_one _).trans_lt hu_unit)
    have htau_eq : (groupTrace G (star u * u - 1)).re = ‖ξ‖ ^ 2 - 1 := by
      rw [map_sub, (isTracialState_groupTrace G).map_one, Complex.sub_re, Complex.one_re,
        ← tracialL2Norm_sq, tracialL2Norm_groupTrace_eq_norm_apply_delta]
    rw [htau_eq] at hre_le; linarith [(abs_lt.mp hre_le).1]
  have hξ1_lt : ‖ξ 1‖ < 2 * δ := by
    have hval : ξ 1 = groupTrace G u := by
      change (u.1 (groupDelta (1 : G))) 1 = ⟪groupDelta (1 : G), u.1 (groupDelta (1 : G))⟫_ℂ
      rw [inner_groupDelta_left]
    rw [hval]; linarith [Complex.norm_le_abs_re_add_abs_im (groupTrace G u)]
  let q₀ : {x : G // x ≠ 1} → ℝ := fun x ↦ ‖ξ x.1‖ ^ 2
  have hq₀_tsum_gt : 1 / 2 < ∑' x, q₀ x := by
    have hsplit := lp_two_tsum_ne_one ξ
    have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
    have h1_lt : ‖ξ 1‖ ^ 2 < δ := by nlinarith [norm_nonneg (ξ 1), hξ1_lt]
    linarith
  have hvar : ∀ g ∈ K, Summable (fun x ↦ |q₀ (conjNeOne g x) - q₀ x|) ∧
      ∑' x, |q₀ (conjNeOne g x) - q₀ x| < 2 * δ := fun g hg ↦ by
    let i := eK.symm ⟨g, hg⟩
    have hw_norm : ‖(u * leftRegularElem G g - leftRegularElem G g * u).1 (groupDelta (1 : G))‖ <
        δ := by
      rw [← tracialL2Norm_groupTrace_eq_norm_apply_delta]
      simpa [i, xVec, gVec] using hu_comm i
    exact effros_conj_l1_variation_bound u g hξ_norm_le hw_norm
  obtain ⟨p, hp_nn, hp_supp, hp_sum, hterm_le⟩ :=
    effros_truncate_normalize q₀ (fun _ ↦ sq_nonneg _)
      ((lp_two_summable_norm_sq ξ).subtype _) hq₀_tsum_gt hδ (min_le_left _ _) K hvar
  refine ⟨p, hp_nn, hp_supp, hp_sum, ?_⟩
  calc ∑ g ∈ K, ∑' x : {x : G // x ≠ 1},
        |p ⟨g⁻¹ * x.1 * g, fun h ↦ x.2 (by
          simpa [mul_assoc] using congrArg (fun z ↦ g * z * g⁻¹) h)⟩ - p x|
      ≤ ∑ _g ∈ K, (16 * δ) := Finset.sum_le_sum fun g hg ↦ (hterm_le g hg).le
    _ = (k : ℝ) * (16 * δ) := by rw [Finset.sum_const, nsmul_eq_mul, hk_card]
    _ ≤ (k : ℝ) * (ε / (k + 1)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by field_simp))
        (Nat.cast_nonneg k)
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- **Effros's theorem (1975), Reiter $\ell^1$ form**: if $(L(G), \tau_G)$ has Property $\Gamma$,
then the conjugation action of $G$ on $G \setminus \{1\}$ admits finitely supported
$\ell^1$-probability measures that are approximately conjugation-invariant. -/
theorem effros_conjugation_reiter_of_hasPropertyGamma {G : Type*} [Group G]
    (hγ : HasPropertyGamma (groupVonNeumannAlgebra G) (groupTrace G))
    (K : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : {x : G // x ≠ 1} → ℝ,
      (∀ x, 0 ≤ p x) ∧ p.HasFiniteSupport ∧ (∑' x, p x) = 1 ∧
      ∑ g ∈ K, ∑' x : {x : G // x ≠ 1},
        |p ⟨g⁻¹ * x.1 * g, fun h ↦ x.2 (by
          simpa [mul_assoc] using congrArg (fun z ↦ g * z * g⁻¹) h)⟩ - p x| < ε :=
  effros_conjugation_reiter_of_propertyGammaSentence_eq_zero
    (hγ.propertyGammaSentence_eval_eq_zero (isTracialState_groupTrace G)) K hε

end EffrosTheorem

/-! ### Section 2: Injectivity, Type $\mathrm{II}_1$, and Property $\Gamma$ for Amenable Groups -/

section AmenableICCPropertyGamma

private noncomputable def mkDiscreteComplexUCB {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (f : G → ℂ) (C : ℝ) (hC : ∀ g, ‖f g‖ ≤ C) : ComplexUCB G :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C hC,
    mem_complexUCB_iff.mpr fun ε hε ↦ by
      rw [nhds_discrete]
      exact Filter.eventually_pure.mpr fun x ↦ by simp [hε]⟩

@[simp] private lemma mkDiscreteComplexUCB_apply {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (f : G → ℂ) (C : ℝ) (hC : ∀ g, ‖f g‖ ≤ C) (g : G) :
    (mkDiscreteComplexUCB f C hC : G →ᵇ ℂ) g = f g := rfl

private lemma leftRegularCLM_conj_inner_norm_le {G : Type*} [Group G]
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)
    (ξ η : lp (fun _ : G ↦ ℂ) 2) (g : G) :
    ‖⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, η⟫_ℂ‖ ≤ ‖T‖ * ‖ξ‖ * ‖η‖ := by
  have hnorm_l : ∀ h : G, ‖leftRegularCLM G h‖ ≤ 1 := fun h ↦
    (lpReindexEquiv (Equiv.mulLeft h⁻¹)).toLinearIsometry.norm_toContinuousLinearMap_le
  calc ‖⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, η⟫_ℂ‖
      ≤ ‖(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ‖ * ‖η‖ := norm_inner_le_norm _ _
    _ ≤ ‖leftRegularCLM G g * T * star (leftRegularCLM G g)‖ * ‖ξ‖ * ‖η‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖leftRegularCLM G g‖ * ‖T‖ * ‖star (leftRegularCLM G g)‖) * ‖ξ‖ * ‖η‖ := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖T‖ * 1) * ‖ξ‖ * ‖η‖ := by
        gcongr
        · exact hnorm_l g
        · rw [star_leftRegularCLM]; exact hnorm_l g⁻¹
    _ = ‖T‖ * ‖ξ‖ * ‖η‖ := by ring

private noncomputable def groupConjCoeff {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)
    (ξ η : lp (fun _ : G ↦ ℂ) 2) : ComplexUCB G :=
  mkDiscreteComplexUCB
    (fun g ↦ ⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, η⟫_ℂ)
    (‖T‖ * ‖ξ‖ * ‖η‖) (leftRegularCLM_conj_inner_norm_le T ξ η)

private noncomputable def groupMeanCLM {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (m : ComplexMean G)
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  let H := lp (fun _ : G ↦ ℂ) 2
  let B : H →L⋆[ℂ] H →L[ℂ] ℂ :=
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun ξ η ↦ m (groupConjCoeff T ξ η))
      (fun ξ₁ ξ₂ η ↦ by
        rw [show groupConjCoeff T (ξ₁ + ξ₂) η =
            groupConjCoeff T ξ₁ η + groupConjCoeff T ξ₂ η from
          ComplexUCB.ext fun g ↦ by simp [groupConjCoeff, map_add], map_add])
      (fun c ξ η ↦ by
        rw [show groupConjCoeff T (c • ξ) η = (starRingEnd ℂ c) • groupConjCoeff T ξ η from
          ComplexUCB.ext fun g ↦ by
            change ⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) (c • ξ), η⟫_ℂ =
              (starRingEnd ℂ c) * ⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, η⟫_ℂ
            rw [map_smul, inner_smul_left], map_smul])
      (fun ξ η₁ η₂ ↦ by
        rw [show groupConjCoeff T ξ (η₁ + η₂) =
            groupConjCoeff T ξ η₁ + groupConjCoeff T ξ η₂ from
          ComplexUCB.ext fun g ↦ by simp [groupConjCoeff], map_add])
      (fun c ξ η ↦ by
        rw [show groupConjCoeff T ξ (c • η) = c • groupConjCoeff T ξ η from
          ComplexUCB.ext fun g ↦ by
            change ⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, c • η⟫_ℂ =
              c * ⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, η⟫_ℂ
            rw [inner_smul_right], map_smul]; rfl)).mkContinuous₂
      ‖T‖ fun ξ η ↦ (m.norm_apply_le _).trans (by
        change ‖(groupConjCoeff T ξ η : G →ᵇ ℂ)‖ ≤ ‖T‖ * ‖ξ‖ * ‖η‖
        rw [BoundedContinuousFunction.norm_le (by positivity)]
        exact leftRegularCLM_conj_inner_norm_le T ξ η)
  ((InnerProductSpace.toDual ℂ H).symm : StrongDual ℂ H →L⋆[ℂ] H).comp B

private lemma groupMeanCLM_inner {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (m : ComplexMean G)
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)
    (ξ η : lp (fun _ : G ↦ ℂ) 2) :
    ⟪groupMeanCLM m T ξ, η⟫_ℂ = m (groupConjCoeff T ξ η) := by
  dsimp only [groupMeanCLM]
  change ⟪(InnerProductSpace.toDual ℂ (lp (fun _ : G ↦ ℂ) 2)).symm _, η⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply]; rfl

private lemma groupMeanCLM_mem_commutant {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {m : ComplexMean G} (hm : m.IsLeftInvariant)
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    groupMeanCLM m T ∈ (groupVonNeumannAlgebra G).commutant := by
  have : IsTopologicalGroup G := ⟨⟩
  rw [groupVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
  have hmul_h : ∀ h : G,
      groupMeanCLM m T * leftRegularCLM G h = leftRegularCLM G h * groupMeanCLM m T := fun h ↦ by
    ext1 ξ; refine ext_inner_right ℂ fun η ↦ ?_
    change ⟪groupMeanCLM m T (leftRegularCLM G h ξ), η⟫_ℂ =
      ⟪leftRegularCLM G h (groupMeanCLM m T ξ), η⟫_ℂ
    have hradj : ⟪leftRegularCLM G h (groupMeanCLM m T ξ), η⟫_ℂ =
        ⟪groupMeanCLM m T ξ, leftRegularCLM G h⁻¹ η⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        star_leftRegularCLM]
    rw [hradj, groupMeanCLM_inner, groupMeanCLM_inner]
    have hltr : ComplexUCB.leftTranslation h (groupConjCoeff T ξ (leftRegularCLM G h⁻¹ η)) =
        groupConjCoeff T (leftRegularCLM G h ξ) η := ComplexUCB.ext fun g ↦ by
      rw [ComplexUCB.leftTranslation_apply]
      simp only [groupConjCoeff, mkDiscreteComplexUCB_apply]
      have hmul1 : leftRegularCLM G (h⁻¹ * g) = leftRegularCLM G h⁻¹ * leftRegularCLM G g :=
        leftRegularCLM_mul h⁻¹ g
      have hmul2 : star (leftRegularCLM G (h⁻¹ * g)) =
          star (leftRegularCLM G g) * leftRegularCLM G h := by
        rw [star_leftRegularCLM, star_leftRegularCLM, mul_inv_rev, inv_inv, leftRegularCLM_mul]
      rw [hmul2, hmul1]; simp only [mul_apply_eq_comp]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      have hcomp : star (leftRegularCLM G h⁻¹) (leftRegularCLM G h⁻¹ η) = η := by
        rw [← mul_apply_eq_comp, star_leftRegularCLM, inv_inv, ← leftRegularCLM_mul,
          mul_inv_cancel, leftRegularCLM_one, one_apply_eq_self]
      rw [hcomp]
    rw [← hltr, hm.apply_leftTranslation]
  rintro s (⟨h, rfl⟩ | hs)
  · exact (hmul_h h).symm
  · obtain ⟨h, hh⟩ := Set.mem_star.mp hs
    rw [show s = leftRegularCLM G h⁻¹ by rw [← star_leftRegularCLM, hh, star_star]]
    exact (hmul_h h⁻¹).symm

private lemma groupMeanCLM_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (m : ComplexMean G)
    {T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} (hT : 0 ≤ T) :
    0 ≤ groupMeanCLM m T := by
  have : IsTopologicalGroup G := ⟨⟩
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro ξ; rw [groupMeanCLM_inner]
  have hT_pos := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT)
  let fR : G → ℝ := fun g ↦
    (⟪T (star (leftRegularCLM G g) ξ), star (leftRegularCLM G g) ξ⟫_ℂ).re
  have hfR_nn : ∀ g, 0 ≤ fR g := fun g ↦ (hT_pos (star (leftRegularCLM G g) ξ)).2
  have hinner_eq : ∀ g, ⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, ξ⟫_ℂ =
      (fR g : ℂ) := fun g ↦ by
    dsimp only [fR]
    rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    exact (hT_pos _).1.symm
  have hfR_bd : ∀ g, ‖fR g‖ ≤ ‖T‖ * ‖ξ‖ * ‖ξ‖ := fun g ↦ by
    have habs : |fR g| =
        |(⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, ξ⟫_ℂ).re| := by
      rw [hinner_eq g, Complex.ofReal_re]
    rw [Real.norm_eq_abs, habs]
    exact (Complex.abs_re_le_norm _).trans (leftRegularCLM_conj_inner_norm_le T ξ ξ g)
  let bR : G →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete fR (‖T‖ * ‖ξ‖ * ‖ξ‖) hfR_bd
  let uR : UCB G := (UCB.discreteAlgEquiv G).symm bR
  have huR_nn : 0 ≤ uR := by
    rw [show (0 : UCB G) = (UCB.discreteAlgEquiv G).symm (0 : G →ᵇ ℝ) from (map_zero _).symm]
    exact (UCB.discreteAlgEquiv_symm_le_discreteAlgEquiv_symm_iff
      (f := (0 : G →ᵇ ℝ)) (h := bR)).mpr fun g ↦ hfR_nn g
  have hcoeff_eq : groupConjCoeff T ξ ξ = ComplexUCB.ofReal uR := ComplexUCB.ext fun g ↦ by
    rw [ComplexUCB.ofReal_apply, show (uR : G →ᵇ ℝ) = bR from UCB.coe_discreteAlgEquiv_symm bR]
    exact hinner_eq g
  rw [hcoeff_eq]
  have hm_nn := Complex.nonneg_iff.mp (m.map_nonneg huR_nn)
  exact ⟨Complex.ext rfl hm_nn.2, hm_nn.1⟩

private noncomputable def groupMeanExpectation {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {m : ComplexMean G} (hm : m.IsLeftInvariant) :
    (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ]
      (groupVonNeumannAlgebra G).commutant where
  toFun T := ⟨groupMeanCLM m T, groupMeanCLM_mem_commutant hm T⟩
  map_add' T S := Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦
      ext_inner_right ℂ fun η ↦ by
    change ⟪groupMeanCLM m (T + S) ξ, η⟫_ℂ = ⟪groupMeanCLM m T ξ + groupMeanCLM m S ξ, η⟫_ℂ
    rw [inner_add_left, groupMeanCLM_inner, groupMeanCLM_inner, groupMeanCLM_inner,
      show groupConjCoeff (T + S) ξ η = groupConjCoeff T ξ η + groupConjCoeff S ξ η from
        ComplexUCB.ext fun g ↦ by
          change ⟪(leftRegularCLM G g * (T + S) * star (leftRegularCLM G g)) ξ, η⟫_ℂ =
            ⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, η⟫_ℂ +
            ⟪(leftRegularCLM G g * S * star (leftRegularCLM G g)) ξ, η⟫_ℂ
          rw [mul_add, add_mul, add_apply, inner_add_left], map_add]
  map_smul' c T := Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦
      ext_inner_right ℂ fun η ↦ by
    change ⟪groupMeanCLM m (c • T) ξ, η⟫_ℂ = ⟪c • groupMeanCLM m T ξ, η⟫_ℂ
    rw [inner_smul_left, groupMeanCLM_inner, groupMeanCLM_inner,
      show groupConjCoeff (c • T) ξ η = (starRingEnd ℂ c) • groupConjCoeff T ξ η from
        ComplexUCB.ext fun g ↦ by
          change ⟪(leftRegularCLM G g * (c • T) * star (leftRegularCLM G g)) ξ, η⟫_ℂ =
            (starRingEnd ℂ c) * ⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, η⟫_ℂ
          rw [mul_smul_comm, smul_mul_assoc, smul_apply, inner_smul_left],
      map_smul, smul_eq_mul]

/-- Every discrete amenable group $G$ has an injective group von Neumann algebra $L(G)$. -/
theorem isInjective_groupVonNeumannAlgebra_of_amenable {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] :
    (groupVonNeumannAlgebra G).IsInjective := by
  have : IsTopologicalGroup G := ⟨⟩
  obtain ⟨m, hm⟩ := TauCeti.amenable_iff_exists_complexMean.mp ‹TauCeti.Amenable G›
  let E := groupMeanExpectation hm
  have hE_inj : (groupVonNeumannAlgebra G).commutant.IsInjective := by
    refine isInjective_of_expectation E (fun _ hT ↦ groupMeanCLM_nonneg m hT) ?_
      (fun b T ↦ ?_) (fun T b ↦ ?_)
    · refine Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
      change ⟪groupMeanCLM m 1 ξ, η⟫_ℂ = ⟪ξ, η⟫_ℂ; rw [groupMeanCLM_inner]
      have hcoeff1 : groupConjCoeff 1 ξ η = ⟪ξ, η⟫_ℂ • (1 : ComplexUCB G) :=
          ComplexUCB.ext fun g ↦ by
        change ⟪(leftRegularCLM G g * 1 * star (leftRegularCLM G g)) ξ, η⟫_ℂ = ⟪ξ, η⟫_ℂ * 1
        rw [mul_one, mul_one, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, star_leftRegularCLM]
        have hcomp : leftRegularCLM G g (leftRegularCLM G g⁻¹ ξ) = ξ := by
          rw [← mul_apply_eq_comp, ← leftRegularCLM_mul, mul_inv_cancel, leftRegularCLM_one,
            one_apply_eq_self]
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          star_leftRegularCLM, inv_inv, hcomp]
      rw [hcoeff1, map_smul, m.map_one, smul_eq_mul, mul_one]
    · refine Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
      change ⟪groupMeanCLM m (b.1 * T) ξ, η⟫_ℂ = ⟪(b.1 * groupMeanCLM m T) ξ, η⟫_ℂ
      have hradj : ⟪(b.1 * groupMeanCLM m T) ξ, η⟫_ℂ = ⟪groupMeanCLM m T ξ, star b.1 η⟫_ℂ := by
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint]
      rw [hradj, groupMeanCLM_inner, groupMeanCLM_inner]
      exact congrArg m <| ComplexUCB.ext fun g ↦ by
        have hb_comm : leftRegularCLM G g * b.1 = b.1 * leftRegularCLM G g :=
          mem_commutant_iff.mp b.2 (leftRegularCLM G g)
            (leftRegularCLM_mem_groupVonNeumannAlgebra g)
        change ⟪(leftRegularCLM G g * (b.1 * T) * star (leftRegularCLM G g)) ξ, η⟫_ℂ =
          ⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) ξ, star b.1 η⟫_ℂ
        rw [← mul_assoc (leftRegularCLM G g) b.1 T, hb_comm, mul_assoc b.1, mul_assoc b.1,
          mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint]
    · refine Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
      change ⟪groupMeanCLM m (T * b.1) ξ, η⟫_ℂ = ⟪groupMeanCLM m T (b.1 ξ), η⟫_ℂ
      rw [groupMeanCLM_inner, groupMeanCLM_inner]
      exact congrArg m <| ComplexUCB.ext fun g ↦ by
        have hb_comm : b.1 * star (leftRegularCLM G g) = star (leftRegularCLM G g) * b.1 := by
          rw [star_leftRegularCLM]
          exact (mem_commutant_iff.mp b.2 (leftRegularCLM G g⁻¹)
            (leftRegularCLM_mem_groupVonNeumannAlgebra g⁻¹)).symm
        change ⟪(leftRegularCLM G g * (T * b.1) * star (leftRegularCLM G g)) ξ, η⟫_ℂ =
          ⟪(leftRegularCLM G g * T * star (leftRegularCLM G g)) (b.1 ξ), η⟫_ℂ
        rw [← mul_assoc (leftRegularCLM G g) T b.1, mul_assoc (leftRegularCLM G g * T) b.1, hb_comm,
          ← mul_assoc (leftRegularCLM G g * T), mul_apply_eq_comp]
  exact (connes_injective_commutant_iff (groupVonNeumannAlgebra G)).mpr hE_inj

private lemma isNormalFaithfulSemifiniteTrace_groupTrace (G : Type*) [Group G] :
    IsNormalFaithfulSemifiniteTrace (groupVonNeumannAlgebra G)
      (fun x ↦ ENNReal.ofReal (groupTrace G x).re) := by
  let D : groupVonNeumannAlgebra G → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (groupTrace G x).re
  have hre_nn : ∀ {x : groupVonNeumannAlgebra G}, 0 ≤ x → 0 ≤ (groupTrace G x).re := fun hx ↦
    (Complex.nonneg_iff.mp (map_nonneg (groupTrace G) hx)).1
  rw [isNormalFaithfulSemifiniteTrace_iff]
  refine ⟨by simp, fun hx hy ↦ ?_, fun r {x} hx ↦ ?_, fun x ↦ ?_, fun {x} hx h0 ↦ ?_,
      fun S x hne hpos hdir hlub ↦ ?_, fun hx hne ↦ ⟨_, hx, le_rfl, hne, ENNReal.ofReal_lt_top⟩⟩
  · rw [map_add, Complex.add_re, ENNReal.ofReal_add (hre_nn hx) (hre_nn hy)]
  · rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · rw [(isTracialState_groupTrace G).map_mul_comm (star x) x]
  · have hx_nonneg : (0 : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) ≤ x.1 :=
      Subtype.coe_le_coe.mpr hx
    have hm_x := Complex.nonneg_iff.mp (map_nonneg (groupTrace G) hx)
    have hx_tr0 : groupTrace G x = 0 :=
      Complex.ext (le_antisymm (ENNReal.ofReal_eq_zero.mp h0) hm_x.1) hm_x.2.symm
    obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx_nonneg
    have hy0 : y (groupDelta (1 : G)) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      have h1 : ⟪groupDelta (1 : G), x.1 (groupDelta (1 : G))⟫_ℂ = 0 := by
        simpa [groupTrace_apply] using hx_tr0
      rwa [hy, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right] at h1
    have hxδ : x.1 (groupDelta (1 : G)) = 0 := by
      rw [hy, mul_apply_eq_comp, hy0, map_zero]
    have htr0 : groupTrace G (star x * x) = 0 := by
      rw [groupTrace_apply]
      change ⟪groupDelta (1 : G), (star x.1 * x.1) (groupDelta (1 : G))⟫_ℂ = 0
      rw [mul_apply_eq_comp, hxδ, map_zero, inner_zero_right]
    exact isFaithful_groupTrace G x htr0
  · have hle_sup : ⨆ s : S, D s.1 ≤ D x := iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (by
      have hsub := hre_nn (sub_nonneg.mpr (hlub.1 s.2))
      rw [map_sub, Complex.sub_re] at hsub; linarith)
    refine le_antisymm ?_ hle_sup
    by_contra hlt; have hstrict : ⨆ s : S, D s.1 < D x := lt_of_not_ge hlt
    let H := lp (fun _ : G ↦ ℂ) 2
    let ofCLM : (H →L[ℂ] H) → (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM
    let K_WOT : Set (H →WOT[ℂ] H) :=
      (ofCLM '' (groupVonNeumannAlgebra G : Set (H →L[ℂ] H))) ∩
        (ofCLM '' Set.Icc (0 : H →L[ℂ] H) x.1)
    have hK_compact : IsCompact K_WOT :=
      (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall
          (0 : H →L[ℂ] H) ‖x‖).of_isClosed_subset
        ((groupVonNeumannAlgebra G).isClosed_image_ofCLM.inter
          ContinuousLinearMapWOT.isClosed_image_ofCLM_Icc)
        (by
          rintro _ ⟨_, ⟨T, hT_mem, rfl⟩⟩; refine ⟨T, ?_, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have hx_nn : (0 : H →L[ℂ] H) ≤ x.1 :=
            Subtype.coe_le_coe.mpr ((hpos _ hne.some_mem).trans (hlub.1 hne.some_mem))
          exact (CStarAlgebra.norm_le_iff_le_algebraMap T (norm_nonneg x) hT_mem.1).mpr
            (hT_mem.2.trans (by
              simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
                hx_nn.isSelfAdjoint.le_algebraMap_norm_self)))
    let tails : S → Set (H →WOT[ℂ] H) := fun s ↦
      closure (ofCLM '' {T : H →L[ℂ] H | ∃ a ∈ S, a.1 = T ∧ s.1 ≤ a})
    have ht_fin : ∀ F : Finset S, (K_WOT ∩ ⋂ s ∈ F, tails s).Nonempty := fun F ↦ by
      have hbound : ∃ t ∈ S, ∀ s ∈ F, s.1 ≤ t := by
        classical
        induction F using Finset.induction_on with
        | empty => exact ⟨hne.some, hne.some_mem, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert a F' _ ih =>
            obtain ⟨t, htS, hFt⟩ := ih; obtain ⟨u, huS, hau, htu⟩ := hdir a.1 a.2 t htS
            exact ⟨u, huS, fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun h ↦ h ▸ hau)
              fun hsF ↦ (hFt s hsF).trans htu⟩
      obtain ⟨t, htS, hFt⟩ := hbound
      exact ⟨ofCLM t.1, ⟨⟨t.1, t.2, rfl⟩, ⟨t.1, ⟨Subtype.coe_le_coe.mpr (hpos t htS),
          Subtype.coe_le_coe.mpr (hlub.1 htS)⟩, rfl⟩⟩,
        Set.mem_iInter₂.mpr fun s hs ↦ subset_closure ⟨t.1, ⟨t, htS, rfl, hFt s hs⟩, rfl⟩⟩
    have hnonempty : (K_WOT ∩ ⋂ s : S, tails s).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
      obtain ⟨F, hF⟩ := (isCompact_iff_finite_subfamily_closed.mp hK_compact) tails
        (fun _ ↦ isClosed_closure) hempty
      exact (ht_fin F).ne_empty (Set.disjoint_iff_inter_eq_empty.mp hF)
    obtain ⟨w, ⟨⟨y₀, hy₀_M, hy₀_w⟩, ⟨y₁, hy₁_icc, hy₁_w⟩⟩, hw_all⟩ := hnonempty
    let y : groupVonNeumannAlgebra G := ⟨y₀, hy₀_M⟩
    have hy₀_eq : y₀ = y₁ := ContinuousLinearMapWOT.ofCLM_injective (hy₀_w.trans hy₁_w.symm)
    have hsy : ∀ s ∈ S, s ≤ y := fun s hs ↦ by
      have hsub : ofCLM '' {T : H →L[ℂ] H | ∃ a ∈ S, a.1 = T ∧ s ≤ a} ⊆ ofCLM '' Set.Ici s.1 := by
        rintro _ ⟨T, ⟨a, _, rfl, hsa⟩, rfl⟩; exact ⟨a.1, Subtype.coe_le_coe.mpr hsa, rfl⟩
      obtain ⟨T, hT_ici, hT_eq⟩ :=
        (ContinuousLinearMapWOT.isClosed_image_ofCLM_Ici.closure_subset_iff.mpr hsub)
          (hy₀_w ▸ Set.mem_iInter.mp hw_all ⟨s, hs⟩)
      have hTy : T = y₀ := ContinuousLinearMapWOT.ofCLM_injective hT_eq
      exact Subtype.coe_le_coe.mp (show s.1 ≤ y₀ from hTy ▸ hT_ici)
    have hy_le_x : y ≤ x := Subtype.coe_le_coe.mp (show y₀ ≤ x.1 from hy₀_eq ▸ hy₁_icc.2)
    have hyx : y = x := le_antisymm hy_le_x (hlub.2 hsy)
    have hx_cl : ofCLM x.1 ∈ closure (ofCLM '' (Subtype.val '' S)) := by
      rw [← show y.1 = x.1 from congrArg Subtype.val hyx, hy₀_w]
      refine closure_mono ?_ (Set.mem_iInter.mp hw_all ⟨hne.some, hne.some_mem⟩)
      rintro _ ⟨T, ⟨a, haS, rfl, _⟩, rfl⟩; exact ⟨a.1, ⟨a, haS, rfl⟩, rfl⟩
    let φ : (H →WOT[ℂ] H) → ℝ≥0∞ := fun T ↦
      ENNReal.ofReal
        (⟪groupDelta (1 : G), ContinuousLinearMapWOT.toCLM T (groupDelta (1 : G))⟫_ℂ).re
    have hφ_cont : Continuous φ :=
      ENNReal.continuous_ofReal.comp <| Complex.continuous_re.comp <|
        ContinuousLinearMapWOT.continuous_inner_apply continuous_id (groupDelta 1) (groupDelta 1)
    have hφ_le := (isClosed_Iic.preimage hφ_cont).closure_subset_iff.mpr
      (by rintro _ ⟨_, ⟨s, hsS, rfl⟩, rfl⟩; exact le_iSup (fun t : S ↦ D t.1) ⟨s, hsS⟩) hx_cl
    exact not_le_of_gt hstrict hφ_le

private lemma corner_lower_bound_of_isMinimalProjection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {p : M} (hp : StarProjection.IsMinimalProjection p)
    {x : M} (hx : 0 ≤ x) (hxp : x = p * x * p) (hcomm_px : Commute p x)
    {c : ℝ} (hc_le : ∀ {t : ℝ}, 0 ≤ t → x ≤ (t : ℂ) • p → c ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ((c - ε : ℝ) : ℂ) • p ≤ x := by
  have hp_proj := hp.isStarProjection
  let q : M := spectralProjGt x hx (c - ε)
  have hq : IsStarProjection q := isStarProjection_spectralProjGt x hx (c - ε)
  have hcomm_pq : Commute p q :=
    (Commute.one_right p).sub_right (commute_spectralProjLe_of_commute hx hcomm_px (c - ε))
  have hpq_proj : IsStarProjection (p * q) :=
    ⟨by calc (p * q) * (p * q) = p * (q * p) * q := by simp only [mul_assoc]
        _ = p * (p * q) * q := by rw [hcomm_pq.eq]
        _ = (p * p) * (q * q) := by simp only [mul_assoc]
        _ = p * q := by rw [hp_proj.isIdempotentElem.eq, hq.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, star_mul, hp_proj.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
          hcomm_pq.eq]⟩
  have hpq_le : StarProjection.ProjLe (p * q) p := by
    rw [StarProjection.projLe_iff, mul_assoc, hcomm_pq.symm.eq, ← mul_assoc,
      hp_proj.isIdempotentElem.eq]
  have hpq_eq_p : p * q = p := by
    rcases hp.eq_zero_or_eq_of_projLe hpq_proj hpq_le with h0 | h1
    · exfalso
      have hple : p * spectralProjLe x hx (c - ε) = p := by
        have h1 : p * (1 - spectralProjLe x hx (c - ε)) = 0 := h0
        rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
      have hpl_comm := commute_spectralProjLe_of_commute hx hcomm_px (c - ε)
      have hx_le : x ≤ ((c - ε : ℝ) : ℂ) • p := by
        have h1 := hp_proj.isSelfAdjoint.conjugate_le_conjugate
          (spectralProjLe_mul_le x hx (c - ε))
        have hlhs : p * (spectralProjLe x hx (c - ε) * x * spectralProjLe x hx (c - ε)) * p =
            x := by
          calc _ = (p * spectralProjLe x hx (c - ε)) * x *
                    (spectralProjLe x hx (c - ε) * p) := by simp only [mul_assoc]
            _ = p * x * p := by rw [hpl_comm.symm.eq, hple]
            _ = x := hxp.symm
        have hrhs : p * (((c - ε : ℝ) : ℂ) • spectralProjLe x hx (c - ε)) * p =
            ((c - ε : ℝ) : ℂ) • p := by
          rw [mul_smul_comm, smul_mul_assoc, hple, hp_proj.isIdempotentElem.eq]
        have h1' : p * (spectralProjLe x hx (c - ε) * x * spectralProjLe x hx (c - ε)) * p ≤
            p * (((c - ε : ℝ) : ℂ) • spectralProjLe x hx (c - ε)) * p := by
          simpa [Complex.real_smul] using h1
        rwa [hlhs, hrhs] at h1'
      have hcm_lt : c - ε < 0 := by
        by_contra hnn
        have hle_c : c ≤ c - ε := hc_le (not_lt.mp hnn) hx_le
        linarith
      have hsm0 : ((c - ε : ℝ) : ℂ) • p = 0 := le_antisymm (by
        have hneg : ((c - ε : ℝ) : ℂ) • p = -((ε - c : ℝ) • p) := by
          have hcoe : ((c - ε : ℝ) : ℂ) = -(((ε - c : ℝ) : ℂ)) := by push_cast; ring
          rw [hcoe, neg_smul]
          exact congrArg Neg.neg (Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl))
        rw [hneg, neg_nonpos]
        exact smul_nonneg (by linarith) hp_proj.nonneg) (hx.trans hx_le)
      exact hp.ne_zero (smul_right_injective M (Complex.ofReal_ne_zero.mpr hcm_lt.ne)
        (hsm0.trans (smul_zero _).symm))
    · exact h1
  have h1 := hp_proj.isSelfAdjoint.conjugate_le_conjugate (le_spectralProjGt_mul x hx (c - ε))
  have hrhs : p * (q * x * q) * p = x := by
    calc _ = (p * q) * x * (q * p) := by simp only [mul_assoc]
      _ = p * x * p := by rw [hcomm_pq.symm.eq, hpq_eq_p]
      _ = x := hxp.symm
  have hlhs : p * (((c - ε : ℝ) : ℂ) • q) * p = ((c - ε : ℝ) : ℂ) • p := by
    rw [mul_smul_comm, hpq_eq_p, smul_mul_assoc, hp_proj.isIdempotentElem.eq]
  have h1' : p * (((c - ε : ℝ) : ℂ) • q) * p ≤ p * (q * x * q) * p := by
    simpa [Complex.real_smul] using h1
  rwa [hlhs, hrhs] at h1'

private lemma eq_real_smul_of_isMinimalProjection_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {p : M} (hp : StarProjection.IsMinimalProjection p)
    {x : M} (hx : 0 ≤ x) (hxp : x = p * x * p) : ∃ c : ℝ, x = (c : ℂ) • p := by
  have hp_proj := hp.isStarProjection
  have hp_star_coe : star p.1 = p.1 := congrArg Subtype.val hp_proj.isSelfAdjoint.star_eq
  have hpx : p * x = x := by rw [hxp, ← mul_assoc, ← mul_assoc, hp_proj.isIdempotentElem.eq]
  have hxp' : x * p = x := by rw [hxp, mul_assoc, hp_proj.isIdempotentElem.eq]
  have hcomm_px : Commute p x := hpx.trans hxp'.symm
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x ≤ (t : ℂ) • p}
  have hS_ne : S.Nonempty := ⟨‖x‖, norm_nonneg x, by
    have hx_le : x ≤ ((‖x‖ : ℝ) : ℂ) • (1 : M) := by
      simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
        hx.isSelfAdjoint.le_algebraMap_norm_self
    simpa [← hxp, hp_proj.isIdempotentElem.eq] using
      hp_proj.isSelfAdjoint.conjugate_le_conjugate hx_le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  let c : ℝ := sInf S
  refine ⟨c, Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  have hdiff_sa : IsSelfAdjoint ((x - (c : ℂ) • p : M) : H →L[ℂ] H) :=
    (Subtype.coe_le_coe.mpr hx).isSelfAdjoint.sub (by
      rw [IsSelfAdjoint, SetLike.val_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
        hp_star_coe])
  have hinner0 : ∀ v : H, ⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ = 0 := fun v ↦ by
    have hre_abs : ∀ ε > 0, |(⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re| ≤ ε * ‖p.1 v‖ ^ 2 := by
      intro ε hε
      obtain ⟨t, htS, htc⟩ := Real.lt_sInf_add_pos hS_ne hε
      have hup : x ≤ ((c + ε : ℝ) : ℂ) • p := by
        have hsub : ((c + ε : ℝ) : ℂ) • p - (t : ℂ) • p = ((c + ε - t : ℝ) : ℂ) • p := by
          rw [← sub_smul]; congr 1; push_cast; ring
        exact htS.2.trans (sub_nonneg.mp (hsub ▸ by
          rw [show ((c + ε - t : ℝ) : ℂ) • p = (c + ε - t : ℝ) • p from
            Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)]
          exact smul_nonneg (by linarith) hp_proj.nonneg))
      have hlo : ((c - ε : ℝ) : ℂ) • p ≤ x :=
        corner_lower_bound_of_isMinimalProjection hp hx hxp hcomm_px
          (fun ht hxt ↦ csInf_le hS_bdd ⟨ht, hxt⟩) hε
      have hp_inner : (⟪p.1 v, v⟫_ℂ).re = ‖p.1 v‖ ^ 2 := by
        have h1 : ⟪p.1 v, v⟫_ℂ = ⟪p.1 v, p.1 v⟫_ℂ := by
          conv_lhs => rw [← congrArg (fun a : M ↦ a.1 v) hp_proj.isIdempotentElem.eq]
          change ⟪(p.1 * p.1) v, v⟫_ℂ = _
          rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, hp_star_coe]
        rw [h1]; simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (p.1 v)
      have hpos1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (sub_nonneg.mpr hup))).2 v
      have hpos2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (sub_nonneg.mpr hlo))).2 v
      have hsmul_re : ∀ r : ℝ, (⟪((r : ℂ) • p : M).1 v, v⟫_ℂ).re = r * ‖p.1 v‖ ^ 2 := fun r ↦ by
        simp only [SetLike.val_smul, smul_apply, inner_smul_left, Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hp_inner]
      simp only [ContinuousLinearMap.reApplyInnerSelf, AddSubgroupClass.coe_sub, sub_apply,
        inner_sub_left, RCLike.re_to_complex, Complex.sub_re, hsmul_re] at hpos1 hpos2
      have hdiff_re : (⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re =
          (⟪x.1 v, v⟫_ℂ).re - c * ‖p.1 v‖ ^ 2 := by
        simp only [AddSubgroupClass.coe_sub, sub_apply, inner_sub_left, Complex.sub_re, hsmul_re]
      rw [hdiff_re, abs_le]; constructor <;> nlinarith
    have hre0 : (⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re = 0 := by
      by_contra hne
      have hpos : 0 < |(⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re| := abs_pos.mpr hne
      by_cases hpv : ‖p.1 v‖ = 0
      · have h := hre_abs 1 zero_lt_one; rw [hpv, zero_pow two_ne_zero, mul_zero] at h; linarith
      · have hvn : 0 < ‖p.1 v‖ ^ 2 := sq_pos_of_ne_zero hpv
        have h := hre_abs (|(⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re| / (2 * ‖p.1 v‖ ^ 2))
          (div_pos hpos (by positivity))
        rw [show |(⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re| / (2 * ‖p.1 v‖ ^ 2) * ‖p.1 v‖ ^ 2 =
          |(⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).re| / 2 by field_simp [hvn.ne']] at h
        linarith
    have him0 : (⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ).im = 0 := by
      have hsym : ⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ =
          starRingEnd ℂ ⟪(x - (c : ℂ) • p : M).1 v, v⟫_ℂ := by
        rw [inner_conj_symm]
        exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hdiff_sa v v
      have him := congrArg Complex.im hsym; rw [Complex.conj_im] at him; linarith
    exact Complex.ext hre0 him0
  have hzero : (((x - (c : ℂ) • p : M) : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0 :=
    (inner_map_self_eq_zero _).mp hinner0
  have hzero_ξ : ((x - (c : ℂ) • p : M) : H →L[ℂ] H) ξ = 0 := LinearMap.congr_fun hzero ξ
  simpa [sub_eq_zero] using hzero_ξ

private lemma eq_real_smul_of_isMinimalProjection_isSelfAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {p : M} (hp : StarProjection.IsMinimalProjection p)
    {y : M} (hy : IsSelfAdjoint y) (hyp : y = p * y * p) : ∃ r : ℝ, y = (r : ℂ) • p := by
  have hp_proj := hp.isStarProjection
  have hy_pos : 0 ≤ y + ((‖y‖ : ℝ) : ℂ) • p := by
    have h1 : -(((‖y‖ : ℝ) : ℂ) • (1 : M)) ≤ y := by
      have h := hy.neg.le_algebraMap_norm_self
      rw [norm_neg, Algebra.algebraMap_eq_smul_one] at h
      have h' : -y ≤ ((‖y‖ : ℝ) : ℂ) • (1 : M) := by
        simpa [Complex.real_smul] using h
      rw [← sub_nonneg, sub_neg_eq_add]
      have h2 := sub_nonneg.mpr h'
      rwa [sub_neg_eq_add, add_comm] at h2
    have hconj := hp_proj.isSelfAdjoint.conjugate_le_conjugate h1
    have hneg : p * (-(((‖y‖ : ℝ) : ℂ) • (1 : M))) * p = -(((‖y‖ : ℝ) : ℂ) • p) := by
      rw [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, hp_proj.isIdempotentElem.eq]
    rw [hneg, ← hyp] at hconj
    have h2 := sub_nonneg.mpr hconj
    rwa [sub_neg_eq_add] at h2
  obtain ⟨c, hc⟩ := eq_real_smul_of_isMinimalProjection_nonneg hp hy_pos (by
    rw [mul_add, add_mul, ← hyp, mul_smul_comm, smul_mul_assoc,
      hp_proj.isIdempotentElem.eq, hp_proj.isIdempotentElem.eq])
  refine ⟨c - ‖y‖, ?_⟩
  have hy_eq : y = (c : ℂ) • p - ((‖y‖ : ℝ) : ℂ) • p := eq_sub_of_add_eq hc
  conv_lhs => rw [hy_eq]
  rw [← sub_smul, ← Complex.ofReal_sub]

private lemma eq_scalar_of_isMinimalProjection_corner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {p : M} (hp : StarProjection.IsMinimalProjection p)
    (z : M) : ∃ c : ℂ, p * z * p = c • p := by
  have hp_proj := hp.isStarProjection
  let w := p * z * p
  let b₁ : M := (2⁻¹ : ℂ) • (w + star w)
  let b₂ : M := (-(2⁻¹ : ℂ) * Complex.I) • (w - star w)
  have hb₁ : IsSelfAdjoint b₁ := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; simp [b₁]
  have hb₂ : IsSelfAdjoint b₂ := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star,
      show star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I by simp,
      ← neg_sub w (star w), smul_neg, ← neg_smul]
    congr 1; ring
  have hw_p : p * w * p = w := by
    calc p * (p * z * p) * p = (p * p) * z * (p * p) := by simp only [mul_assoc]
      _ = w := by rw [hp_proj.isIdempotentElem.eq]
  have hstar_wp : p * star w * p = star w := by
    have h := congrArg star hw_p
    simpa [star_mul, hp_proj.isSelfAdjoint.star_eq, mul_assoc] using h
  obtain ⟨r₁, hr₁⟩ := eq_real_smul_of_isMinimalProjection_isSelfAdjoint hp hb₁ (by
    dsimp [b₁]; rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hw_p, hstar_wp])
  obtain ⟨r₂, hr₂⟩ := eq_real_smul_of_isMinimalProjection_isSelfAdjoint hp hb₂ (by
    dsimp [b₂]; rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hw_p, hstar_wp])
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
  have hw_eq : w = b₁ + Complex.I • b₂ := by
    simp only [b₁, b₂, smul_smul, smul_add, smul_sub]
    rw [show Complex.I * (-2⁻¹ * Complex.I) = 2⁻¹ by
      calc _ = -2⁻¹ * (Complex.I * Complex.I) := by ring
        _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring]
    have hhalf : (2⁻¹ : ℂ) • w + (2⁻¹ : ℂ) • w = w := by rw [← add_smul]; norm_num
    calc w = ((2⁻¹ : ℂ) • w + (2⁻¹ : ℂ) • w) + ((2⁻¹ : ℂ) • star w - (2⁻¹ : ℂ) • star w) := by
          rw [hhalf, sub_self, add_zero]
      _ = _ := by abel
  rw [show p * z * p = w from rfl, hw_eq, hr₁, hr₂, smul_smul, add_smul]

/-- Every infinite ICC group $G$ yields a concrete Type $\mathrm{II}_1$ factor
$(L(G), D_G)$ where $D_G(x) = \mathrm{Re}\,\tau_G(x)$. -/
theorem isTypeII1Factor_groupVonNeumannAlgebra_of_icc {G : Type*} [Group G] [Infinite G]
    (hicc : ∀ g : G, g ≠ 1 → Set.Infinite {h * g * h⁻¹ | h : G}) :
    StarProjection.IsTypeII1Factor (groupVonNeumannAlgebra G)
      (fun x ↦ ENNReal.ofReal (groupTrace G x).re) := by
  classical
  have : Nontrivial (lp (fun _ : G ↦ ℂ) 2) :=
    ⟨⟨groupDelta (1 : G), 0, fun h ↦ one_ne_zero (by
      have h1 := congrArg (fun f : lp (fun _ : G ↦ ℂ) 2 ↦ f 1) h
      rw [groupDelta_eq_single, lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at h1
      exact h1)⟩⟩
  let D : groupVonNeumannAlgebra G → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (groupTrace G x).re
  have hfac : (groupVonNeumannAlgebra G).IsFactor := isFactor_groupVonNeumannAlgebra_of_icc hicc
  have hnfs : IsNormalFaithfulSemifiniteTrace (groupVonNeumannAlgebra G) D :=
    isNormalFaithfulSemifiniteTrace_groupTrace G
  have hsemi : IsSemifiniteFactor (groupVonNeumannAlgebra G) D := ⟨hfac, hnfs⟩
  have hnotI : ¬ IsTypeIFactor (groupVonNeumannAlgebra G) := by
    rintro ⟨_, p₀, hp₀⟩
    obtain ⟨n, _, f, hf_min, _, hf_sum⟩ :=
      exists_nat_mul_of_isTypeIFactor hsemi hp₀ ⟨mul_one 1, star_one _⟩ (by simp [D] : D 1 < ⊤)
    have heqv : ∀ i j : Fin n, StarProjection.MurrayVonNeumannEquiv (f i) (f j) := fun i j ↦
      (murrayVonNeumannEquiv_iff_trace_eq_of_lt_top hsemi (hf_min i).isStarProjection
        (hf_min j).isStarProjection (trace_lt_top_of_isMinimalProjection hnfs (hf_min i)).2).mpr
        (trace_eq_of_isMinimalProjection hsemi (hf_min i) (hf_min j))
    let w : Fin n → Fin n → groupVonNeumannAlgebra G := fun i j ↦ (heqv i j).normalizedWitness
    have hw_span : Submodule.span ℂ (Set.range (fun p : Fin n × Fin n ↦ w p.1 p.2)) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hx_sum : x = ∑ i : Fin n, ∑ j : Fin n, f i * x * f j := by
        calc x = (∑ i, f i) * x * (∑ j, f j) := by rw [hf_sum, one_mul, mul_one]
          _ = ∑ j, ∑ i, f i * x * f j := by simp only [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ i, ∑ j, f i * x * f j := Finset.sum_comm
      rw [hx_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      have hwj : w j i * star (w j i) = f i :=
        (heqv j i).normalizedWitness_mul_star_self (hf_min j).isStarProjection
          (hf_min i).isStarProjection
      have hwR : w j i * f j = w j i :=
        (heqv j i).normalizedWitness_mul_right (hf_min j).isStarProjection
      have hstar_fj : f j * star (w j i) = star (w j i) := by
        have h := congrArg star hwR
        simpa [star_mul, (hf_min j).isStarProjection.isSelfAdjoint.star_eq] using h
      have hcorner : f i * x * f j = w j i * (f j * (star (w j i) * x) * f j) := by
        calc f i * x * f j = (w j i * star (w j i)) * x * f j := by rw [hwj]
          _ = w j i * (star (w j i) * x * f j) := by simp only [mul_assoc]
          _ = w j i * ((f j * star (w j i)) * x * f j) := by rw [hstar_fj]
          _ = w j i * (f j * (star (w j i) * x) * f j) := by simp only [mul_assoc]
      obtain ⟨c, hc⟩ := eq_scalar_of_isMinimalProjection_corner (hf_min j) (star (w j i) * x)
      rw [hcorner, hc, mul_smul_comm, hwR]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(j, i), rfl⟩)
    have : FiniteDimensional ℂ (groupVonNeumannAlgebra G) :=
      Module.Finite.of_fg_top (hw_span ▸ Submodule.fg_span (Set.finite_range _))
    exact not_finiteDimensional_groupVonNeumannAlgebra_of_infinite this
  refine ⟨isProjectionCentral_of_isFactor hfac,
    ((isTypeIIFactor_iff_not_isTypeIFactor hsemi).mpr hnotI).2.2.2,
    hnfs.isDimensionFunction (isProjectionCentral_of_isFactor hfac), ?_⟩
  ext r; simp only [StarProjection.mem_dimensionRange_iff, StarProjection.mem_typeII1Range_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp_nn : (0 : groupVonNeumannAlgebra G) ≤ p := by
      rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero,
        show (p : _ →L[ℂ] _) = star p.1 * p.1 by
          exact (congrArg Subtype.val (by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] :
            star p * p = p)).symm]
      exact star_mul_self_nonneg p.1
    have h1p_nn : (0 : groupVonNeumannAlgebra G) ≤ 1 - p := by
      rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero,
        show ((1 - p : groupVonNeumannAlgebra G) : _ →L[ℂ] _) = star (1 - p).1 * (1 - p).1 by
          exact (congrArg Subtype.val
            (by rw [hp.one_sub.isSelfAdjoint.star_eq, hp.one_sub.isIdempotentElem.eq] :
              star (1 - p) * (1 - p) = 1 - p)).symm]
      exact star_mul_self_nonneg (1 - p).1
    calc D p ≤ D 1 := hnfs.mono hp_nn (sub_nonneg.mp h1p_nn)
      _ = 1 := by simp [D, (isTracialState_groupTrace G).map_one]
  · intro hr
    by_cases hr1 : r = 1
    · subst hr1
      exact ⟨1, ⟨mul_one 1, star_one _⟩, by simp [(isTracialState_groupTrace G).map_one]⟩
    · obtain ⟨q, hq, _, hDq⟩ := exists_projLe_of_le_of_isTypeIIFactor hsemi hnotI
        ⟨mul_one 1, star_one _⟩ (by simpa [D, (isTracialState_groupTrace G).map_one] using hr)
        (lt_of_le_of_lt hr ENNReal.one_lt_top)
      exact ⟨q, hq, hDq⟩

private lemma matrixDoublingIter_exists_le {A : Type*} [NonUnitalCStarAlgebra A]
    (E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → A)
    (hcompat : ∀ k X, matrixUnitsMap (E (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E k) X)
    {k₀ k : ℕ} (hk : k₀ ≤ k) (X : Matrix (Fin (2 ^ k₀)) (Fin (2 ^ k₀)) ℂ) :
    ∃ Y : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
      matrixUnitsMap (E k) Y = matrixUnitsMap (E k₀) X := by
  induction hk with
  | refl => exact ⟨X, rfl⟩
  | @step m _ ih =>
    obtain ⟨Y, hY⟩ := ih; exact ⟨matrixDoubling m Y, (hcompat m Y).trans hY⟩

/-- Every separable injective Type $\mathrm{II}_1$ factor $(M, D, \tau)$ satisfying the
hypotheses of the canonical dyadic tower theorem has Property $\Gamma$. -/
theorem hasPropertyGamma_of_isInjective_isTypeII1Factor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hM : M.IsInjective) (hT : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    HasPropertyGamma M τ := by
  classical
  obtain ⟨E, hE_star, hE_mul, hE_sum, hE_compat, hE_dense⟩ :=
    exists_canonical_dyadic_tower hM hT hτ hτ_proj happrox
  intro F ε hε
  have hex_x : ∀ x ∈ F, ∃ k₀ : ℕ, ∃ X : Matrix (Fin (2 ^ k₀)) (Fin (2 ^ k₀)) ℂ,
      tracialL2Norm τ (x - matrixUnitsMap (E k₀) X) < ε / 2 := fun x _ ↦ by
    obtain ⟨w, hball, hmem⟩ := Metric.dense_iff.mp hE_dense (τ.toGNS x) (ε / 2) (half_pos hε)
    obtain ⟨k₀, X, hX⟩ := Set.mem_iUnion.mp hmem
    refine ⟨k₀, X, ?_⟩
    rw [tracialL2Norm_def, ← norm_toGNS_sq_eq_re, Real.sqrt_sq (norm_nonneg _), map_sub,
      norm_sub_rev, ← dist_eq_norm]
    rw [Metric.mem_ball] at hball; rw [← hX] at hball; exact hball
  choose k_of X_of hkX using fun x : {x // x ∈ F} ↦ hex_x x.1 x.2
  let k : ℕ := F.attach.sup k_of
  have hlev : ∀ x ∈ F, ∃ Y : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
      tracialL2Norm τ (x - matrixUnitsMap (E k) Y) < ε / 2 := fun x hx ↦ by
    obtain ⟨Y, hY⟩ := matrixDoublingIter_exists_le E hE_compat
      (Finset.le_sup (Finset.mem_attach F ⟨x, hx⟩)) (X_of ⟨x, hx⟩)
    exact ⟨Y, hY ▸ hkX ⟨x, hx⟩⟩
  choose Y_of hY_lt using fun x : {x // x ∈ F} ↦ hlev x.1 x.2
  let d : Fin (2 ^ (k + 1)) → ℂ := fun i ↦ if ((dyadicEquiv k 1).symm i).2 = 0 then 1 else -1
  let U : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ := Matrix.diagonal d
  let u : M := matrixUnitsMap (E (k + 1)) U
  have hu_star : star u = u := by
    rw [← matrixUnitsMap_star (hE_star (k + 1))]
    congr 1; rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; dsimp [d]; split_ifs <;> simp
  have hu_sq : u * u = 1 := by
    rw [← matrixUnitsMap_mul (hE_mul (k + 1)), Matrix.diagonal_mul_diagonal,
      show (fun i ↦ d i * d i) = fun _ ↦ (1 : ℂ) from
        funext fun i ↦ by dsimp [d]; split_ifs <;> norm_num,
      Matrix.diagonal_one, matrixUnitsMap_one _ (hE_sum (k + 1))]
  have hτu : τ u = 0 := by
    rw [tau_matrixUnitsMap (by positivity) hτ.map_mul_comm hτ.map_one (hE_mul (k + 1))
      (hE_sum (k + 1)), Matrix.trace_diagonal, ← Equiv.sum_comp (dyadicEquiv k 1),
      Fintype.sum_prod_type, Finset.sum_eq_zero fun a _ ↦ by simp [d, Fin.sum_univ_two], mul_zero]
  have hu_norm : ‖u‖ ≤ 1 := by
    by_cases hH : Nontrivial H
    · have hsq : ‖u‖ ^ 2 = 1 := by rw [sq, ← CStarRing.norm_star_mul_self, hu_star, hu_sq, norm_one]
      nlinarith [norm_nonneg u]
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
      simp [Subsingleton.elim u 0]
  have hU_comm : ∀ Y : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
      U * matrixDoubling k Y = matrixDoubling k Y * U := fun Y ↦ by
    ext i j
    simp only [U, Matrix.diagonal_mul, Matrix.mul_diagonal, matrixDoubling_apply, d]
    by_cases h2 : ((dyadicEquiv k 1).symm i).2 = ((dyadicEquiv k 1).symm j).2
    · simp only [h2, ↓reduceIte]; split_ifs <;> ring
    · simp [h2]
  refine ⟨u, by rw [hu_star, hu_sq], by rw [hu_star, hu_sq], hτu, fun x hx ↦ ?_⟩
  let Y := Y_of ⟨x, hx⟩
  let y : M := matrixUnitsMap (E k) Y
  have huy : u * y = y * u := by
    dsimp only [y, u]; rw [← hE_compat k Y, ← matrixUnitsMap_mul (hE_mul (k + 1)),
      ← matrixUnitsMap_mul (hE_mul (k + 1)), hU_comm Y]
  calc tracialL2Norm τ (u * x - x * u)
      = tracialL2Norm τ (u * (x - y) + -((x - y) * u)) := by
        congr 1; rw [mul_sub, sub_mul, huy]; abel
    _ ≤ tracialL2Norm τ (u * (x - y)) + tracialL2Norm τ ((x - y) * u) := by
        rw [← tracialL2Norm_neg τ ((x - y) * u)]; exact tracialL2Norm_add_le τ _ _
    _ ≤ ‖u‖ * tracialL2Norm τ (x - y) + tracialL2Norm τ (x - y) * ‖u‖ :=
        add_le_add (tracialL2Norm_mul_left_le τ u (x - y)) (tracialL2Norm_mul_right_le hτ (x - y) u)
    _ ≤ 1 * tracialL2Norm τ (x - y) + tracialL2Norm τ (x - y) * 1 := by
        gcongr <;> exact tracialL2Norm_nonneg τ _
    _ < ε := by linarith [hY_lt ⟨x, hx⟩]

/-- For every countable infinite amenable discrete ICC group $G$, $(L(G), \tau_G)$ has
Property $\Gamma$, and every Farah–Hart–Sherman sentence `propertyGammaSentence k` vanishes on
$(L(G), \tau_G)$. -/
theorem hasPropertyGamma_groupVonNeumannAlgebra_of_amenable_icc {G : Type*} [Group G]
    [Countable G] [Infinite G] [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    (hicc : ∀ g : G, g ≠ 1 → Set.Infinite {h * g * h⁻¹ | h : G}) :
    HasPropertyGamma (groupVonNeumannAlgebra G) (groupTrace G) ∧
      ∀ k : ℕ, (propertyGammaSentence k).eval (groupVonNeumannAlgebra G) (groupTrace G) = 0 := by
  have : SeparableSpace (lp (fun _ : G ↦ ℂ) 2) := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hγ : HasPropertyGamma (groupVonNeumannAlgebra G) (groupTrace G) :=
    hasPropertyGamma_of_isInjective_isTypeII1Factor
      isInjective_groupVonNeumannAlgebra_of_amenable
      (isTypeII1Factor_groupVonNeumannAlgebra_of_icc hicc)
      (isTracialState_groupTrace G)
      (fun p hp ↦ by
        have hp_nn : (0 : groupVonNeumannAlgebra G) ≤ p := by
          rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero,
            show (p : _ →L[ℂ] _) = star p.1 * p.1 from
              (congrArg Subtype.val
                (by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] :
                  star p * p = p)).symm]
          exact star_mul_self_nonneg p.1
        have hnn := Complex.nonneg_iff.mp (map_nonneg (groupTrace G) hp_nn)
        rw [ENNReal.toReal_ofReal hnn.1]; exact Complex.ext rfl hnn.2.symm)
      (fun ε hε ↦ ⟨1, fun _ ↦ groupDelta (1 : G), fun x ↦ by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          ← groupTrace_apply, sub_self, norm_zero]
        positivity⟩)
  exact ⟨hγ, hγ.propertyGammaSentence_eval_eq_zero (isTracialState_groupTrace G)⟩

end AmenableICCPropertyGamma

end VonNeumannAlgebra
