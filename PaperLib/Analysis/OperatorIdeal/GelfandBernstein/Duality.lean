module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Topology.BorsukUlam.KuhnParity
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Quotient
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Tikhomirov–Borsuk–Ulam Inequality, Adjoint Duality, and Hilbert-Space $s$-Number Collapse

Tikhomirov's Borsuk–Ulam inequality $b_n(T) \le d_n(T)$, Banach-adjoint duality between Gelfand and
Kolmogorov numbers ($d_n(T^*) = c_n(T)$ unconditionally and $c_n(T^*) \le d_n(T)$ with equality on
reflexive codomains), and one-sided and two-sided Hilbert-space collapse $b_n = c_n = d_n = a_n$
over $\mathbb{R}$ and $\mathbb{C}$.

## Main declarations

* `ContinuousLinearMap.bernsteinNumber_le_kolmogorovNumber`,
  `ContinuousLinearMap.bernsteinNumber_le_min_gelfandNumber_kolmogorovNumber`: Tikhomirov's
  Borsuk–Ulam inequality $b_n(T) \le d_n(T)$ and $b_n(T) \le \min(c_n(T), d_n(T))$.
* `ContinuousLinearMap.kolmogorovNumber_precomp`,
  `ContinuousLinearMap.gelfandNumber_precomp_le_kolmogorovNumber`,
  `ContinuousLinearMap.gelfandNumber_precomp_eq_kolmogorovNumber`: Banach-adjoint duality between
  Kolmogorov and Gelfand numbers.
* `ContinuousLinearMap.gelfandNumber_eq_singularValue`,
  `ContinuousLinearMap.kolmogorovNumber_eq_singularValue`,
  `ContinuousLinearMap.bernsteinNumber_eq_singularValue`,
  `ContinuousLinearMap.snumber_hilbert_collapse`: one-sided and two-sided Hilbert-space collapse.
-/

public section

open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

private lemma finiteDimensional_of_rank_le_nat {K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] {n : ℕ} (h : Module.rank K M ≤ n) : FiniteDimensional K M :=
  Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0)

section TikhomirovBorsukUlam

private theorem odd_continuous_sphere_exists_zero {n : ℕ}
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n))
    (hg_cont : Continuous g) (hg_odd : ∀ x, g ⟨-x.1, by simp⟩ = -g x) : ∃ x, g x = 0 := by
  by_contra! hne
  let f : AntipodalSphere (n + 1) → AntipodalSphere n := fun x ↦ ⟨‖g x‖⁻¹ • g x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]⟩
  refine no_antipodal_map_sphere_succ n f (Continuous.subtype_mk
    (((continuous_norm.comp hg_cont).inv₀ fun x ↦ norm_ne_zero_iff.mpr (hne x)).smul hg_cont) _)
    fun u x ↦ ?_
  by_cases hu : u = 1; · subst hu; rw [one_smul, one_smul]
  rcases eq_ofAdd_one_of_ne_one hu with rfl
  have hs : zmod2Sign (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := zmod2Sign_of_ne_one (by decide)
  let x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    Multiplicative.ofAdd (1 : ZMod 2) • x
  have hx' : x' = ⟨-x.1, by simp⟩ :=
    Subtype.ext (by change (_ • x).1 = -x.1; rw [AntipodalSphere.val_smul, hs, neg_one_smul])
  ext i; rw [AntipodalSphere.val_smul_apply]
  change (‖g x'‖⁻¹ • g x') i = zmod2Sign (Multiplicative.ofAdd (1 : ZMod 2)) * ((‖g x‖⁻¹ • g x) i)
  rw [hx', hg_odd x, norm_neg, hs]; simp

private theorem continuous_of_unique_min_compact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (Φ : X → Y → ℝ) (hΦ : Continuous (Function.uncurry Φ)) (f : X → Y)
    (hf : ∀ x y, (∀ y', Φ x y ≤ Φ x y') ↔ y = f x) : Continuous f := by
  rw [continuous_iff_isClosed]; intro F hF
  have hG : IsClosed {p : X × Y | ∀ y' : Y, Φ p.1 p.2 ≤ Φ p.1 y'} := by
    rw [show {p : X × Y | ∀ y', Φ p.1 p.2 ≤ Φ p.1 y'} = ⋂ y', {p | Φ p.1 p.2 ≤ Φ p.1 y'} by
      ext; simp]
    exact isClosed_iInter fun _ ↦
      isClosed_le hΦ (hΦ.comp (continuous_fst.prodMk continuous_const))
  rw [show f ⁻¹' F = Prod.fst '' ({p : X × Y | ∀ y', Φ p.1 p.2 ≤ Φ p.1 y'} ∩ Set.univ ×ˢ F) by
    ext; simp [hf]]
  exact isClosedMap_fst_of_compactSpace _ (hG.inter (isClosed_univ.prod hF))

private theorem perturbed_sq_strict_midpoint {U : Type*} [SeminormedAddCommGroup U]
    [NormedSpace ℝ U] {k : ℕ} (φ : U →L[ℝ] EuclideanSpace ℝ (Fin k)) (hφ : Function.Injective φ)
    {δ : ℝ} (hδ : 0 < δ) {y w₁ w₂ : U} (hne : w₁ ≠ w₂) :
    let ψ := fun z : U ↦ ‖z‖ ^ 2 + δ * ‖φ z‖ ^ 2
    ψ (y - (1 / 2 : ℝ) • (w₁ + w₂)) < (1 / 2 : ℝ) * (ψ (y - w₁) + ψ (y - w₂)) := by
  intro ψ; set u₁ := y - w₁; set u₂ := y - w₂
  have hmid : y - (1 / 2 : ℝ) • (w₁ + w₂) = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ := by
    simp only [u₁, u₂, smul_add, smul_sub]; module
  have hφ_ne : φ u₁ ≠ φ u₂ := fun h ↦ hne (by simpa [u₁, u₂] using congrArg (fun z ↦ y - z) (hφ h))
  have htr : ‖(1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁‖ + (1 / 2 : ℝ) * ‖u₂‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)])
  have hconv1 : ‖(1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖u₁‖ ^ 2 + (1 / 2 : ℝ) * ‖u₂‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htr 2, sq_nonneg (‖u₁‖ - ‖u₂‖)]
  have hconv2 : ‖φ ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂)‖ ^ 2 <
      (1 / 2 : ℝ) * ‖φ u₁‖ ^ 2 + (1 / 2 : ℝ) * ‖φ u₂‖ ^ 2 := by
    rw [map_add, map_smul, map_smul, ← smul_add, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpar : ‖φ u₁ + φ u₂‖ ^ 2 + ‖φ u₁ - φ u₂‖ ^ 2 = 2 * ‖φ u₁‖ ^ 2 + 2 * ‖φ u₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hφ_ne))]
  dsimp only [ψ]; rw [hmid]; nlinarith

private theorem finiteDimensional_tikhomirov_step {V₀ U : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (T₀ : V₀ →L[ℝ] U) {n : ℕ} (hV₀_dim : Module.finrank ℝ V₀ = n + 1)
    {WU : Submodule ℝ U} (hWU_dim : Module.finrank ℝ WU ≤ n)
    {k : ℕ} (φ : U →L[ℝ] EuclideanSpace ℝ (Fin k)) (hφ_inj : Function.Injective φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : V₀, ‖u‖ = 1 ∧ ∀ w : WU, ‖T₀ u‖ ^ 2 ≤ (1 + δ * ‖φ‖ ^ 2) * ‖T₀ u - w.1‖ ^ 2 := by
  let bWU := Module.finBasis ℝ WU
  let pad : (Fin (Module.finrank ℝ WU) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f j ↦ if hj : j.1 < Module.finrank ℝ WU then f ⟨j.1, hj⟩ else 0
      map_add' := fun f g ↦ by ext j; by_cases hj : j.1 < Module.finrank ℝ WU <;> simp [hj]
      map_smul' := fun c f ↦ by ext j; by_cases hj : j.1 < Module.finrank ℝ WU <;> simp [hj] }
  let ι : WU →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
      (pad.comp bWU.equivFun.toLinearMap)).toContinuousLinearMap
  have hι_inj : Function.Injective ι := fun w₁ w₂ hw ↦ bWU.equivFun.injective <| funext fun i ↦ by
    simpa [pad, i.2] using congrFun ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.injective hw)
      ⟨i.1, i.2.trans_le hWU_dim⟩
  let α_lin : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] V₀ :=
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).trans
      (Module.finBasisOfFinrankEq ℝ V₀ hV₀_dim).equivFun.symm
  let α : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] V₀ := α_lin.toLinearMap.toContinuousLinearMap
  set S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hα_ne : ∀ x : S, α x.1 ≠ 0 := fun x h0 ↦ by
    have hx0 : x.1 = 0 := α_lin.injective (h0.trans α.map_zero.symm)
    have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2; simp [hx0] at hx1
  let u_map : S → V₀ := fun x ↦ ‖α x.1‖⁻¹ • α x.1
  have hu_cont : Continuous u_map :=
    (((continuous_norm.comp (α.continuous.comp continuous_subtype_val)).inv₀
      fun x ↦ norm_ne_zero_iff.mpr (hα_ne x)).smul (α.continuous.comp continuous_subtype_val))
  have hu_norm : ∀ x : S, ‖u_map x‖ = 1 := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hα_ne x))]
  set R : ℝ := ‖T₀‖ + Real.sqrt ((1 + δ * ‖φ‖ ^ 2) * ‖T₀‖ ^ 2) + 1
  have hR_nonneg : 0 ≤ R := by positivity
  set K := Metric.closedBall (0 : WU) R
  have : CompactSpace K := isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall 0 R)
  set ψ : U → ℝ := fun z ↦ ‖z‖ ^ 2 + δ * ‖φ z‖ ^ 2
  let Φ : S → K → ℝ := fun x w ↦ ψ (T₀ (u_map x) - w.1.1)
  have hΦ_cont : Continuous (Function.uncurry Φ) :=
    ((continuous_norm.pow 2).add
      (continuous_const.mul ((continuous_norm.comp φ.continuous).pow 2))).comp
      ((T₀.continuous.comp (hu_cont.comp continuous_fst)).sub
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  have hK_uniq : ∀ x : S, ∃! w : K, ∀ w' : K, Φ x w ≤ Φ x w' := fun x ↦ by
    obtain ⟨w₀, _, hw₀_min⟩ := (isCompact_univ (X := K)).exists_isMinOn
      ⟨⟨0, Metric.mem_closedBall_self hR_nonneg⟩, trivial⟩
      (hΦ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine ⟨w₀, fun w' ↦ hw₀_min (Set.mem_univ w'), fun w₁ hw₁ ↦ ?_⟩; by_contra hne
    have hstrict := perturbed_sq_strict_midpoint φ hφ_inj hδ (y := T₀ (u_map x))
      (Subtype.coe_ne_coe.mpr (Subtype.coe_ne_coe.mpr hne) : w₁.1.1 ≠ w₀.1.1)
    have hm_mem : (1 / 2 : ℝ) • (w₁.1 + w₀.1) ∈ K := by
      rw [smul_add]
      exact (convex_closedBall (0 : WU) R) w₁.2 w₀.2 (by positivity) (by positivity) (by norm_num)
    have hm_ge : Φ x w₀ ≤ Φ x ⟨(1 / 2 : ℝ) • (w₁.1 + w₀.1), hm_mem⟩ := hw₀_min (Set.mem_univ _)
    have hw₁_le := hw₁ w₀; have hw₀_le : Φ x w₀ ≤ Φ x w₁ := hw₀_min (Set.mem_univ w₁)
    dsimp only [Φ, ψ] at hm_ge hw₁_le hw₀_le
    rw [Submodule.coe_smul, Submodule.coe_add] at hm_ge; linarith
  choose P hP_min hP_uniq using hK_uniq
  have hP_cont : Continuous P := continuous_of_unique_min_compact Φ hΦ_cont P
    fun x w ↦ ⟨hP_uniq x w, fun h ↦ h ▸ hP_min x⟩
  have hP_all : ∀ (x : S) (w' : WU), Φ x (P x) ≤ ψ (T₀ (u_map x) - w'.1) := fun x w' ↦ by
    by_cases hw' : w' ∈ K; · exact hP_min x ⟨w', hw'⟩
    have hgt : R < ‖w'.1‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hw'
    have hy_le : ‖T₀ (u_map x)‖ ≤ ‖T₀‖ := by simpa [hu_norm x] using T₀.le_opNorm (u_map x)
    have hψy_le : ψ (T₀ (u_map x)) ≤ (1 + δ * ‖φ‖ ^ 2) * ‖T₀‖ ^ 2 := by
      dsimp [ψ]
      have h1 : ‖φ (T₀ (u_map x))‖ ^ 2 ≤ ‖φ‖ ^ 2 * ‖T₀ (u_map x)‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (φ.le_opNorm _) 2
      have h2 : ‖T₀ (u_map x)‖ ^ 2 ≤ ‖T₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_le 2
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖φ‖)]
    have hsqrt_le := Real.sqrt_le_sqrt hψy_le
    have hlt : Real.sqrt (ψ (T₀ (u_map x))) < ‖T₀ (u_map x) - w'.1‖ :=
      (show Real.sqrt (ψ (T₀ (u_map x))) < ‖w'.1‖ - ‖T₀ (u_map x)‖ by
        dsimp [R] at hgt; linarith).trans_le
        (norm_sub_rev (T₀ (u_map x)) w'.1 ▸ norm_sub_norm_le w'.1 (T₀ (u_map x)))
    have h3 : ψ (T₀ (u_map x)) < ‖T₀ (u_map x) - w'.1‖ ^ 2 :=
      (Real.sq_sqrt (by dsimp [ψ]; positivity)).symm.trans_lt
        (sq_lt_sq' (by linarith [Real.sqrt_nonneg (ψ (T₀ (u_map x)))]) hlt)
    have h4 : ‖T₀ (u_map x) - w'.1‖ ^ 2 ≤ ψ (T₀ (u_map x) - w'.1) := by
      dsimp [ψ]; linarith [mul_nonneg hδ.le (sq_nonneg ‖φ (T₀ (u_map x) - w'.1)‖)]
    linarith [show Φ x (P x) ≤ ψ (T₀ (u_map x)) by
      simpa [Φ] using hP_min x ⟨0, Metric.mem_closedBall_self hR_nonneg⟩]
  have hnegS : ∀ x : S, -x.1 ∈ S := fun x ↦ by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp x.2
  have hP_odd : ∀ x : S, (P ⟨-x.1, hnegS x⟩).1 = -(P x).1 := fun x ↦ by
    let negP : K := ⟨-(P x).1, by
      rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp (P x).2⟩
    refine congrArg Subtype.val (hP_uniq ⟨-x.1, hnegS x⟩ negP fun w' ↦ ?_).symm
    have h := hP_min x ⟨-w'.1, by
      rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp w'.2⟩
    have hu_neg : u_map ⟨-x.1, hnegS x⟩ = -u_map x := by
      dsimp [u_map]; rw [map_neg α, norm_neg, smul_neg]
    dsimp only [Φ, ψ, negP] at h ⊢; rw [hu_neg, map_neg T₀]
    rw [show -T₀ (u_map x) - (-(P x).1).1 = -(T₀ (u_map x) - (P x).1.1) by
          rw [Submodule.coe_neg]; abel,
        show -T₀ (u_map x) - w'.1.1 = -(T₀ (u_map x) - (-w'.1).1) by
          rw [Submodule.coe_neg]; abel,
        norm_neg, norm_neg, map_neg, map_neg, norm_neg, norm_neg]; exact h
  obtain ⟨x₀, hx₀_zero⟩ := odd_continuous_sphere_exists_zero (fun x : S ↦ ι (P x).1)
    (ι.continuous.comp (continuous_subtype_val.comp hP_cont))
    (fun x ↦ by rw [hP_odd, map_neg ι])
  have hPx₀ : (P x₀).1 = 0 := hι_inj (hx₀_zero.trans ι.map_zero.symm)
  refine ⟨u_map x₀, hu_norm x₀, fun w ↦ ?_⟩
  have hmin := hP_all x₀ w; dsimp only [Φ, ψ] at hmin
  rw [hPx₀, Submodule.coe_zero, sub_zero] at hmin
  have hφ_le : ‖φ (T₀ (u_map x₀) - w.1)‖ ^ 2 ≤ ‖φ‖ ^ 2 * ‖T₀ (u_map x₀) - w.1‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (φ.le_opNorm _) 2
  nlinarith [mul_nonneg hδ.le (sq_nonneg ‖φ (T₀ (u_map x₀))‖)]

private theorem exists_finrank_succ_le {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] {n : ℕ} {V : Submodule 𝕜 E} (hV : (n : Cardinal) < Module.rank 𝕜 V) :
    ∃ V₀ : Submodule 𝕜 E, V₀ ≤ V ∧ FiniteDimensional 𝕜 V₀ ∧ Module.finrank 𝕜 V₀ = n + 1 := by
  classical
  obtain ⟨vV, hv⟩ := exists_linearIndependent_of_le_rank
    (show ((n + 1 : ℕ) : Cardinal) ≤ Module.rank 𝕜 V by
      rw [Nat.cast_add, Nat.cast_one]; exact Cardinal.add_one_le_of_lt hV)
  let v : Fin (n + 1) → E := fun i ↦ (vV i).1
  have hv_li : LinearIndependent 𝕜 v := hv.map' V.subtype V.ker_subtype
  refine ⟨Submodule.span 𝕜 (Set.range v),
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (vV i).2),
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v), ?_⟩
  rw [finrank_span_eq_card hv_li, Fintype.card_fin]

private theorem tikhomirov_real_coercive_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {n : ℕ} {V : Submodule ℝ E} (hV : (n : Cardinal) < Module.rank ℝ V)
    {r : ℝ≥0} (hr : ∀ x ∈ V, (r : ℝ) * ‖x‖ ≤ ‖T x‖)
    {W : Submodule ℝ F} (hW : Module.rank ℝ W ≤ n) : r ≤ ‖W.mkQL ∘L T‖₊ := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0; · exact bot_le
  obtain ⟨V₀, hV₀_sub, _, hV₀_dim⟩ := exists_finrank_succ_le hV
  have : FiniteDimensional ℝ W := finiteDimensional_of_rank_le_nat hW
  have hW_dim : Module.finrank ℝ W ≤ n := by rwa [← Module.finrank_eq_rank, Nat.cast_le] at hW
  set U : Submodule ℝ F := W ⊔ V₀.map (T : E →ₗ[ℝ] F)
  have : FiniteDimensional ℝ (V₀.map (T : E →ₗ[ℝ] F)) := inferInstance
  have : FiniteDimensional ℝ U := inferInstance
  let eU : U ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ U)) :=
    (Module.finBasis ℝ U).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  let φ : U →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ U)) :=
    eU.toLinearMap.toContinuousLinearMap
  set WU : Submodule ℝ U := W.comap U.subtype
  have hWU_dim : Module.finrank ℝ WU ≤ n := by
    have heq := (Submodule.equivMapOfInjective U.subtype Subtype.coe_injective WU).finrank_eq
    rw [Submodule.map_comap_eq, Submodule.range_subtype,
      inf_eq_right.mpr (le_sup_left : W ≤ U)] at heq; exact heq.trans_le hW_dim
  let T₀ : V₀ →L[ℝ] U := (T ∘L V₀.subtypeL).codRestrict U fun z ↦
    Submodule.mem_sup_right (Submodule.mem_map_of_mem z.2)
  have hbound (δ : ℝ) (hδ : 0 < δ) : (r : ℝ) ^ 2 ≤ (1 + δ * ‖φ‖ ^ 2) * ‖W.mkQL ∘L T‖ ^ 2 := by
    obtain ⟨u, hu_norm, hu_min⟩ :=
      finiteDimensional_tikhomirov_step T₀ hV₀_dim hWU_dim φ eU.injective hδ
    have hn : ‖u.1‖ = 1 := hu_norm
    have hr_le_Tu : (r : ℝ) ≤ ‖T u.1‖ := by simpa [hn] using hr u.1 (hV₀_sub u.2)
    have hsqrt_pos : 0 < Real.sqrt (1 + δ * ‖φ‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hr_div_le : (r : ℝ) / Real.sqrt (1 + δ * ‖φ‖ ^ 2) ≤ ‖W.mkQL (T u.1)‖ := by
      rw [W.norm_mkQL_apply, Metric.le_infDist ⟨0, W.zero_mem⟩]; intro w hw
      rw [dist_eq_norm, div_le_iff₀' hsqrt_pos]
      refine (pow_le_pow_iff_left₀ r.2 (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact (pow_le_pow_left₀ r.2 hr_le_Tu 2).trans (hu_min ⟨⟨w, Submodule.mem_sup_left hw⟩, hw⟩)
    have hr_le : (r : ℝ) ≤ Real.sqrt (1 + δ * ‖φ‖ ^ 2) * ‖W.mkQL ∘L T‖ :=
      (div_le_iff₀' hsqrt_pos).mp
        (hr_div_le.trans (by simpa [hn] using (W.mkQL ∘L T).le_opNorm u.1))
    have hsq := pow_le_pow_left₀ r.2 hr_le 2; rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hr_sq : (r : ℝ) ^ 2 ≤ ‖W.mkQL ∘L T‖ ^ 2 := by
    set C : ℝ := ‖φ‖ ^ 2 * ‖W.mkQL ∘L T‖ ^ 2
    by_cases hC0 : C = 0
    · linarith [hbound 1 zero_lt_one, show (1 + 1 * ‖φ‖ ^ 2) * ‖W.mkQL ∘L T‖ ^ 2 =
        ‖W.mkQL ∘L T‖ ^ 2 + C by dsimp [C]; ring]
    · have hC_pos : 0 < C := lt_of_le_of_ne (by dsimp [C]; positivity) (Ne.symm hC0)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have heq : (1 + (ε / C) * ‖φ‖ ^ 2) * ‖W.mkQL ∘L T‖ ^ 2 = ‖W.mkQL ∘L T‖ ^ 2 + ε := by
        rw [show (1 + (ε / C) * ‖φ‖ ^ 2) * ‖W.mkQL ∘L T‖ ^ 2 = ‖W.mkQL ∘L T‖ ^ 2 + (ε / C) * C by
          dsimp [C]; ring, div_mul_cancel₀ ε hC0]
      linarith [hbound (ε / C) (div_pos hε hC_pos)]
  exact_mod_cast (pow_le_pow_iff_left₀ r.2 (norm_nonneg _) two_ne_zero).mp hr_sq

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Tikhomirov's Borsuk–Ulam inequality**: over `ℝ` or `ℂ`, `b_n(T) ≤ d_n(T)`. -/
theorem bernsteinNumber_le_kolmogorovNumber (T : E →L[𝕜] F) (n : ℕ) :
    T.bernsteinNumber n ≤ T.kolmogorovNumber n := by
  classical
  refine bernsteinNumber_le_iff.mpr fun V hV r hr ↦ le_kolmogorovNumber_iff.mpr fun W hW ↦ ?_
  have hV' : (n : Cardinal) < Module.rank 𝕜 V := hV ▸ by exact_mod_cast Nat.lt_succ_self n
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 F := IsScalarTower.restrictScalars ℝ 𝕜 F
  obtain ⟨V₀, hV₀_sub, _, hV₀_dim⟩ := exists_finrank_succ_le hV'
  have : FiniteDimensional 𝕜 W := finiteDimensional_of_rank_le_nat hW
  have hW_dim : Module.finrank 𝕜 W ≤ n := by rwa [← Module.finrank_eq_rank, Nat.cast_le] at hW
  set d : ℕ := Module.finrank ℝ 𝕜; have hd_pos : 0 < d := Module.finrank_pos
  set V₀R : Submodule ℝ E := V₀.restrictScalars ℝ; set WR : Submodule ℝ F := W.restrictScalars ℝ
  have hV₀R_rank : ((d * n : ℕ) : Cardinal) < Module.rank ℝ V₀R := by
    have : FiniteDimensional ℝ V₀ := FiniteDimensional.trans ℝ 𝕜 V₀
    change ((d * n : ℕ) : Cardinal) < Module.rank ℝ V₀
    rw [← Module.finrank_eq_rank, ← Module.finrank_mul_finrank ℝ 𝕜 V₀, hV₀_dim]
    exact_mod_cast (by nlinarith : d * n < d * (n + 1))
  have hWR_rank : Module.rank ℝ WR ≤ (d * n : ℕ) := by
    have : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ 𝕜 W
    change Module.rank ℝ W ≤ (d * n : ℕ)
    rw [← Module.finrank_eq_rank, ← Module.finrank_mul_finrank ℝ 𝕜 W]
    exact_mod_cast Nat.mul_le_mul_left d hW_dim
  refine (tikhomirov_real_coercive_le (T.restrictScalars ℝ) hV₀R_rank
    (fun x hx ↦ by exact_mod_cast hr x (hV₀_sub hx)) hWR_rank).trans
    (opNNNorm_le_bound _ _ fun x ↦ ?_)
  change ‖WR.mkQL (T x)‖ ≤ ‖W.mkQL ∘L T‖ * ‖x‖
  rw [show ‖WR.mkQL (T x)‖ = ‖W.mkQL (T x)‖ by rw [WR.norm_mkQL_apply, W.norm_mkQL_apply]; rfl]
  exact (W.mkQL ∘L T).le_opNorm x

/-- Over `ℝ` or `ℂ`, `b_n(T) ≤ min (c_n(T)) (d_n(T))`. -/
theorem bernsteinNumber_le_min_gelfandNumber_kolmogorovNumber (T : E →L[𝕜] F) (n : ℕ) :
    T.bernsteinNumber n ≤ min (T.gelfandNumber n) (T.kolmogorovNumber n) :=
  le_min (T.bernsteinNumber_le_gelfandNumber n) (T.bernsteinNumber_le_kolmogorovNumber n)

end TikhomirovBorsukUlam

section AdjointDuality

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem rank_strongDual_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {n : ℕ} (hX : Module.rank 𝕜 X ≤ n) : Module.rank 𝕜 (StrongDual 𝕜 X) ≤ n := by
  have : FiniteDimensional 𝕜 X := finiteDimensional_of_rank_le_nat hX
  have h2 := (ContinuousLinearMap.coeLM 𝕜 : StrongDual 𝕜 X →ₗ[𝕜] Module.Dual 𝕜 X)
    |>.lift_rank_le_of_injective ContinuousLinearMap.coe_injective
  rw [Cardinal.lift_id, Cardinal.lift_id] at h2
  have hfn : Module.finrank 𝕜 X ≤ n := by rwa [← Module.finrank_eq_rank, Nat.cast_le] at hX
  have : FiniteDimensional 𝕜 (Module.Dual 𝕜 X) := inferInstance
  refine h2.trans ?_; rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq]; exact_mod_cast hfn

private theorem norm_mkQL_annihilator_comp_precomp (T : E →L[𝕜] F) (M : Submodule 𝕜 E) :
    let Y := StrongDual 𝕜 E
    let _ : SeminormedAddCommGroup Y := inferInstance
    let _ : NormedSpace 𝕜 Y := inferInstance
    let Z : Submodule 𝕜 Y := M.orthogonalBilin (topDualPairing 𝕜 E).flip
    ‖Z.mkQL ∘L (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] Y)‖ = ‖T ∘L M.subtypeL‖ := by
  intro Y _ _ Z; set X := StrongDual 𝕜 F
  let _ : SeminormedAddCommGroup X := inferInstance; let _ : NormedSpace 𝕜 X := inferInstance
  set S : X →L[𝕜] Y := precomp 𝕜 T
  let iso : (Y ⧸ Z) ≃ₗᵢ[𝕜] StrongDual 𝕜 M := M.quotientAnnihilatorEquivDual
  have hiso : iso.toLinearIsometry.toContinuousLinearMap ∘L (Z.mkQL ∘L S) =
      (precomp 𝕜 (T ∘L M.subtypeL) : X →L[𝕜] StrongDual 𝕜 M) := by
    ext g x; change (M.quotientAnnihilatorEquivDual (Submodule.Quotient.mk (S g))) x = g (T x.1)
    rw [M.quotientAnnihilatorEquivDual_mk]; rfl
  rw [← iso.toLinearIsometry.norm_toContinuousLinearMap_comp, hiso, norm_precomp]

/-- **Kolmogorov–Gelfand adjoint identity**: over `ℝ` or `ℂ`, `d_n(T^*) = c_n(T)`. -/
theorem kolmogorovNumber_precomp (T : E →L[𝕜] F) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).kolmogorovNumber n =
      T.gelfandNumber n := by
  set X := StrongDual 𝕜 F; set Y := StrongDual 𝕜 E
  let _ : SeminormedAddCommGroup X := inferInstance; let _ : NormedSpace 𝕜 X := inferInstance
  let _ : SeminormedAddCommGroup Y := inferInstance; let _ : NormedSpace 𝕜 Y := inferInstance
  set S : X →L[𝕜] Y := precomp 𝕜 T
  refine le_antisymm
    (le_gelfandNumber_iff.mpr fun M _ hM ↦ (S.kolmogorovNumber_le ?_).trans
      (le_of_eq (NNReal.coe_injective (norm_mkQL_annihilator_comp_precomp T M))))
    (le_kolmogorovNumber_iff.mpr fun (Z : Submodule 𝕜 Y) hZ ↦ ?_)
  · have h1 := M.quotientDualEquivAnnihilator.toLinearEquiv.lift_rank_eq
    rw [Cardinal.lift_id, Cardinal.lift_id] at h1; exact h1.symm.le.trans (rank_strongDual_le hM)
  · set M : Submodule 𝕜 E := Z.orthogonalBilin (topDualPairing 𝕜 E)
    have : FiniteDimensional 𝕜 Z := finiteDimensional_of_rank_le_nat hZ
    let ev : E →ₗ[𝕜] Module.Dual 𝕜 Z :=
      { toFun := fun x ↦ { toFun := fun f ↦ f.1 x, map_add' := fun _ _ ↦ rfl,
                           map_smul' := fun _ _ ↦ rfl }
        map_add' := fun x y ↦ by ext f; exact map_add f.1 x y
        map_smul' := fun c x ↦ by ext f; exact map_smul f.1 c x }
    have hM_codim : Module.rank 𝕜 (E ⧸ M) ≤ n := by
      have hfn : Module.finrank 𝕜 Z ≤ n := by rwa [← Module.finrank_eq_rank, Nat.cast_le] at hZ
      have : FiniteDimensional 𝕜 (Module.Dual 𝕜 Z) := inferInstance
      have hd : Module.rank 𝕜 (Module.Dual 𝕜 Z) ≤ n := by
        rw [← Module.finrank_eq_rank]
        exact_mod_cast (Subspace.dual_finrank_eq (K := 𝕜) (V := Z)).trans_le hfn
      have hle := ev.quotKerEquivRange.lift_rank_eq.le.trans
        (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans hd))
      have hker_ev : LinearMap.ker ev = M := by
        ext x; simp only [LinearMap.mem_ker, LinearMap.ext_iff, Subtype.forall]
        exact ⟨fun hx f hf ↦ hx f hf, fun hx f hf ↦ hx f hf⟩
      rwa [hker_ev, Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
    refine (T.gelfandNumber_le hM_codim).trans ?_
    set Mperp : Submodule 𝕜 Y := M.orthogonalBilin (topDualPairing 𝕜 E).flip
    have hker : Z ≤ Mperp.mkQL.ker := fun f hf ↦
      (Submodule.Quotient.mk_eq_zero Mperp).mpr fun x hx ↦ hx f hf
    let D : Y ⧸ Z →L[𝕜] Y ⧸ Mperp := Z.liftQL Mperp.mkQL hker
    have hD : ‖D‖ ≤ 1 := (Z.norm_liftQL_le Mperp.mkQL hker).trans Mperp.norm_mkQL_le
    have hfac : Mperp.mkQL ∘L S = D ∘L (Z.mkQL ∘L S) := by ext g; simp [D]
    exact_mod_cast ((norm_mkQL_annihilator_comp_precomp T M).symm.trans_le
      ((hfac ▸ opNorm_comp_le D (Z.mkQL ∘L S)).trans (mul_le_of_le_one_left (norm_nonneg _) hD)))

/-- **Gelfand–Kolmogorov adjoint inequality**: over `ℝ` or `ℂ`, `c_n(T^*) ≤ d_n(T)`. -/
theorem gelfandNumber_precomp_le_kolmogorovNumber (T : E →L[𝕜] F) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).gelfandNumber n ≤
      T.kolmogorovNumber n := by
  set X := StrongDual 𝕜 F; set Y := StrongDual 𝕜 E
  let _ : SeminormedAddCommGroup X := inferInstance; let _ : NormedSpace 𝕜 X := inferInstance
  let _ : SeminormedAddCommGroup Y := inferInstance; let _ : NormedSpace 𝕜 Y := inferInstance
  set S : X →L[𝕜] Y := precomp 𝕜 T; refine le_kolmogorovNumber_iff.mpr fun W hW ↦ ?_
  set N : Submodule 𝕜 X := W.orthogonalBilin (topDualPairing 𝕜 F).flip
  have hN_codim : Module.rank 𝕜 (X ⧸ N) ≤ n := by
    have h1 := W.quotientAnnihilatorEquivDual.toLinearEquiv.lift_rank_eq
    rw [Cardinal.lift_id, Cardinal.lift_id] at h1; exact h1.le.trans (rank_strongDual_le hW)
  refine (S.gelfandNumber_le hN_codim).trans ?_
  set QFW := StrongDual 𝕜 (F ⧸ W)
  let _ : SeminormedAddCommGroup QFW := inferInstance; let _ : NormedSpace 𝕜 QFW := inferInstance
  let iso : QFW ≃ₗᵢ[𝕜] N := W.quotientDualEquivAnnihilator
  set I : QFW →L[𝕜] N := iso.toLinearIsometry.toContinuousLinearMap
  have hiso : (S ∘L N.subtypeL) ∘L I = (precomp 𝕜 (W.mkQL ∘L T) : QFW →L[𝕜] Y) := by
    ext g x; exact W.quotientDualEquivAnnihilator_apply g (T x)
  have hnorm : ‖S ∘L N.subtypeL‖ = ‖W.mkQL ∘L T‖ := by
    refine le_antisymm ((S ∘L N.subtypeL).opNorm_le_bound (norm_nonneg _) fun f ↦ ?_) ?_
    · have hev : ((S ∘L N.subtypeL) ∘L I) (iso.symm f) = (S ∘L N.subtypeL) f := by
        rw [comp_apply, show I (iso.symm f) = f from iso.apply_symm_apply f]
      calc ‖(S ∘L N.subtypeL) f‖ = ‖((S ∘L N.subtypeL) ∘L I) (iso.symm f)‖ := by rw [hev]
        _ ≤ ‖(S ∘L N.subtypeL) ∘L I‖ * ‖iso.symm f‖ := ((S ∘L N.subtypeL) ∘L I).le_opNorm _
        _ = ‖W.mkQL ∘L T‖ * ‖f‖ := by rw [hiso, norm_precomp, iso.symm.norm_map]
    · rw [← norm_precomp (W.mkQL ∘L T), ← hiso]
      exact (opNorm_comp_le (S ∘L N.subtypeL) I).trans
        (mul_le_of_le_one_right (norm_nonneg _) iso.toLinearIsometry.norm_toContinuousLinearMap_le)
  exact le_of_eq (NNReal.coe_injective hnorm)

end AdjointDuality

section ReflexiveDuality

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Gelfand–Kolmogorov adjoint identity for reflexive codomains**: when `F` is reflexive
(`Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 F)`), `c_n(T^*) = d_n(T)`. -/
theorem gelfandNumber_precomp_eq_kolmogorovNumber (T : E →L[𝕜] F)
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 F)) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).gelfandNumber n =
      T.kolmogorovNumber n := by
  refine (T.gelfandNumber_precomp_le_kolmogorovNumber n).antisymm ?_
  rw [← kolmogorovNumber_precomp (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) n]
  set E'' := StrongDual 𝕜 (StrongDual 𝕜 E); set F'' := StrongDual 𝕜 (StrongDual 𝕜 F)
  let _ : SeminormedAddCommGroup E'' := inferInstance; let _ : NormedSpace 𝕜 E'' := inferInstance
  let _ : SeminormedAddCommGroup F'' := inferInstance; let _ : NormedSpace 𝕜 F'' := inferInstance
  set T'' : E'' →L[𝕜] F'' := precomp 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)
  refine le_kolmogorovNumber_iff.mpr fun (W' : Submodule 𝕜 F'') hW' ↦ ?_
  let eF : F ≃ₗᵢ[𝕜] F'' :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := F)) hF
  set W : Submodule 𝕜 F := W'.map eF.symm.toLinearEquiv.toLinearMap
  have hW_rank : Module.rank 𝕜 W ≤ n := by
    have hle := (Submodule.equivMapOfInjective _ eF.symm.injective W').lift_rank_eq.symm.le.trans
      (Cardinal.lift_le.mpr hW')
    rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
  refine (T.kolmogorovNumber_le hW_rank).trans ?_
  let invCLM : F'' →L[𝕜] F := eF.symm.toLinearIsometry.toContinuousLinearMap
  have hker_inv : W' ≤ (W.mkQL ∘L invCLM).ker := fun z hz ↦
    (Submodule.Quotient.mk_eq_zero W).mpr ⟨z, hz, rfl⟩
  let Q2 : F'' ⧸ W' →L[𝕜] F ⧸ W := W'.liftQL (W.mkQL ∘L invCLM) hker_inv
  have hQ2_norm : ‖Q2‖ ≤ 1 := (W'.norm_liftQL_le _ hker_inv).trans
    ((W.norm_mkQL_comp_le _).trans eF.symm.toLinearIsometry.norm_toContinuousLinearMap_le)
  let JE : E →L[𝕜] E'' := (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)).toContinuousLinearMap
  have hcomm : W.mkQL ∘L T = Q2 ∘L ((W'.mkQL ∘L T'') ∘L JE) := by
    ext x; have h1 : T'' (JE x) = eF (T x) := precomp_precomp_inclusionInDoubleDual T x
    calc (W.mkQL ∘L T) x = W.mkQL (invCLM (eF (T x))) := by
          rw [comp_apply, show invCLM (eF (T x)) = T x from eF.symm_apply_apply (T x)]
      _ = (Q2 ∘L W'.mkQL) (eF (T x)) := by simp [Q2]
      _ = (Q2 ∘L ((W'.mkQL ∘L T'') ∘L JE)) x := by simp only [comp_apply, h1]
  exact_mod_cast (hcomm ▸ (opNorm_comp_le Q2 _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hQ2_norm).trans ((opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _)
        (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)).norm_toContinuousLinearMap_le))))

end ReflexiveDuality

section HilbertCollapse
variable {𝕜 : Type*} [RCLike 𝕜]

private theorem norm_sub_starProjection_eq_mkQL {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (W : Submodule 𝕜 F) [W.HasOrthogonalProjection] (y : F) :
    ‖y - W.starProjection y‖ = ‖W.mkQL y‖ := by
  rw [W.norm_mkQL_apply, Metric.infDist_eq_iInf, W.starProjection_minimal y]; simp [dist_eq_norm]

/-- **One-sided Hilbert domain identity**: if `E` is a Hilbert space over `ℝ` or `ℂ` and `F` is any
seminormed space, then `c_n(T) = a_n(T)` for all `n : ℕ`. -/
theorem gelfandNumber_eq_singularValue {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) : T.gelfandNumber n = T.singularValue n := by
  refine (T.gelfandNumber_le_singularValue n).antisymm (le_gelfandNumber_iff.mpr fun M _ hM ↦ ?_)
  set Mbar := M.topologicalClosure
  have : CompleteSpace Mbar := M.isClosed_topologicalClosure.completeSpace_coe
  have : Mbar.HasOrthogonalProjection := inferInstance
  have hV_rank : Module.rank 𝕜 Mbarᗮ ≤ n := by
    have hker : Disjoint Mbarᗮ (LinearMap.ker Mbar.mkQ) := by
      rw [Submodule.ker_mkQ]; exact Mbar.orthogonal_disjoint.symm
    have hcodim : Module.rank 𝕜 (E ⧸ Mbar) ≤ n :=
      (LinearMap.rank_le_of_surjective _
        (Submodule.factor_surjective M.le_topologicalClosure)).trans hM
    have hle := (Submodule.lift_rank_le_of_disjoint_ker hker).trans
      (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans hcodim))
    rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
  refine (T.singularValue_le_nnnorm_comp_orthogonal hV_rank).trans
    (opNNNorm_le_bound _ _ fun x ↦ ?_)
  change ‖T x.1‖ ≤ ‖T ∘L M.subtypeL‖ * ‖x.1‖
  have hx_mem : x.1 ∈ closure (M : Set E) := by
    have hxMbar : x.1 ∈ (Mbar : Set E) := (congrArg SetLike.coe Mbar.orthogonal_orthogonal) ▸ x.2
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx_mem
  exact (isClosed_le (continuous_norm.comp T.continuous)
    (continuous_const.mul continuous_norm)).mem_of_tendsto hu_lim
    (Filter.Eventually.of_forall fun k ↦ (T ∘L M.subtypeL).le_opNorm ⟨u k, hu_mem k⟩)

/-- **One-sided inner-product codomain identity**: if `E` is any seminormed space and `F` is an
inner product space over `ℝ` or `ℂ`, then `d_n(T) = a_n(T)` for all `n : ℕ`. -/
theorem kolmogorovNumber_eq_singularValue {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) : T.kolmogorovNumber n = T.singularValue n := by
  refine (T.kolmogorovNumber_le_singularValue n).antisymm
    (le_kolmogorovNumber_iff.mpr fun W hW ↦ ?_)
  have : FiniteDimensional 𝕜 W := finiteDimensional_of_rank_le_nat hW
  have : W.HasOrthogonalProjection := inferInstance
  have hR_rank : (W.starProjection ∘L T).rank ≤ n := (LinearMap.rank_comp_le_left _ _).trans
    (by rwa [LinearMap.rank, Submodule.range_starProjection])
  refine (T.singularValue_le_nnnorm_sub hR_rank).trans (opNNNorm_le_bound _ _ fun x ↦ ?_)
  change ‖T x - W.starProjection (T x)‖ ≤ ‖W.mkQL ∘L T‖ * ‖x‖
  rw [norm_sub_starProjection_eq_mkQL]; exact (W.mkQL ∘L T).le_opNorm x

/-- **Hilbert-space Bernstein collapse**: if `E` is a Hilbert space and `F` is an inner product
space over `ℝ` or `ℂ`, then `b_n(T) = a_n(T)` for all `n : ℕ`. -/
theorem bernsteinNumber_eq_singularValue {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) : T.bernsteinNumber n = T.singularValue n := by
  refine ((T.bernsteinNumber_le_gelfandNumber n).trans
    (T.gelfandNumber_le_singularValue n)).antisymm ?_; by_contra! hlt
  obtain ⟨s, hs_gt, v, hv_li, hcoerc⟩ :=
    TauCeti.hasMinMaxLowerBound_iff.mp TauCeti.HasMinMaxLowerBound.of_completeSpace
      T n (T.bernsteinNumber n).2 (by exact_mod_cast hlt)
  have hrank : (n : Cardinal) < Module.rank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
    have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
    rw [← Module.finrank_eq_rank, finrank_span_eq_card hv_li, Fintype.card_fin]
    exact_mod_cast n.lt_succ_self
  have hs_le := T.le_bernsteinNumber hrank (r := ⟨s, (T.bernsteinNumber n).2.trans hs_gt.le⟩) hcoerc
  exact hs_gt.not_ge (by exact_mod_cast hs_le)

/-- **Full Hilbert-space `s`-number collapse**: if `E` is a Hilbert space and `F` is an inner
product space over `ℝ` or `ℂ`, then `b_n(T) = c_n(T) = d_n(T) = a_n(T)` for all `n : ℕ`. -/
theorem snumber_hilbert_collapse {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →L[𝕜] F) (n : ℕ) :
    T.bernsteinNumber n = T.singularValue n ∧
      T.gelfandNumber n = T.singularValue n ∧
      T.kolmogorovNumber n = T.singularValue n :=
  ⟨T.bernsteinNumber_eq_singularValue n, T.gelfandNumber_eq_singularValue n,
    T.kolmogorovNumber_eq_singularValue n⟩

end HilbertCollapse
end ContinuousLinearMap
