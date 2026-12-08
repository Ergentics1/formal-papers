module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Smooth Mixed-Volume Spherical Integral

This module defines the normalized spherical mixed-discriminant integral
`ConvexBody.smoothMixedIntegral` for `n`-tuples of convex bodies, expands `volume.real` of
nonnegative combinations of `C²_+` bodies in terms of `smoothMixedIntegral`, expresses
`ConvexBody.mixedVolume` on `C²_+` tuples as the permutation average of `smoothMixedIntegral`,
and establishes slot-`0` translation invariance together with the two-body collar derivative
inequality on `C²_+` bodies containing `0` in their interior.

## Main declarations

- `ConvexBody.tailIdx`: canonical index shift mapping `Fin (finrank ℝ (ℝ ∙ u)ᗮ)` onto the `n - 1`
  nonzero coordinates `{1, ..., n - 1}` of `Fin n`.
- `ConvexBody.smoothMixedIntegral`: normalized spherical integral
  `(1 / n) * ∫ h_{K₀} D(H_{K₁}, ...)` associated with an `n`-tuple of convex bodies.
- `ConvexBody.volume_sum_smul_isC2Plus_nonneg`: homogeneous polynomial expansion of `volume.real`
  on `C²_+` convex bodies in terms of `smoothMixedIntegral`.
- `ConvexBody.mixedVolume_eq_avg_smoothMixedIntegral`: expression of `mixedVolume` on `C²_+` tuples
  as the average of `smoothMixedIntegral` over all `n!` permutations.
- `ConvexBody.smoothMixedIntegral_vadd_first`: translation invariance of `smoothMixedIntegral` in
  slot `0` for `n ≥ 2` and `C²_+` tail bodies.
- `ConvexBody.smoothMixedIntegral_two_body_le_of_zero_mem_interior`: two-body collar derivative
  inequality on `C²_+` convex bodies containing `0` in their interior.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

section SmoothIntegral

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

/-- Canonical index shift mapping `Fin (finrank ℝ (ℝ ∙ u)ᗮ)` onto the `n - 1` nonzero coordinates
`{1, ..., n - 1}` of `Fin n`. -/
def tailIdx {n : ℕ} (hn : 1 ≤ n) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (j : Fin (Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ)) : Fin n :=
  ⟨(finCongr (finrank_orth_span_sphere hn u) j).1 + 1, by omega⟩

theorem tailIdx_def {n : ℕ} (hn : 1 ≤ n) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (j : Fin (Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ)) :
    tailIdx hn u j = ⟨(finCongr (finrank_orth_span_sphere hn u) j).1 + 1, by omega⟩ := (rfl)

@[simp, grind =]
theorem val_tailIdx {n : ℕ} (hn : 1 ≤ n) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (j : Fin (Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ)) :
    (tailIdx hn u j).1 = j.1 + 1 := (rfl)

private lemma isC2Plus_finset_sum_pos {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {s : Finset ι} (hs : s.Nonempty) {K : ι → ConvexBody E}
    (hK : ∀ i ∈ s, (K i).IsC2Plus) : (∑ i ∈ s, K i).IsC2Plus := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hK a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.sum_cons]
    exact (hK a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hK i (Finset.mem_cons_of_mem hi))

/-- Normalized spherical mixed-discriminant integral
`(1 / n) * ∫_{S^{n-1}} h_{K_0}(u) D(H_{K_1}(u), ..., H_{K_{n-1}}(u)) dσ(u)` associated with an
`n`-tuple of convex bodies in `EuclideanSpace ℝ (Fin n)`. -/
def smoothMixedIntegral {n : ℕ} (hn : 1 ≤ n)
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (1 / (n : ℝ)) *
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (K ⟨0, hn⟩).innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
        LinearMap.mixedDiscriminant
          (fun j ↦ tangentialHessian (K (tailIdx hn u j)).innerSupportFun
            (u : EuclideanSpace ℝ (Fin n)))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `ConvexBody.smoothMixedIntegral`. -/
theorem smoothMixedIntegral_def {n : ℕ} (hn : 1 ≤ n)
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    smoothMixedIntegral hn K =
      (1 / (n : ℝ)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (K ⟨0, hn⟩).innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
            LinearMap.mixedDiscriminant
              (fun j ↦ tangentialHessian (K (tailIdx hn u j)).innerSupportFun
                (u : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := (rfl)

/-- Integrability of the spherical integrand of `smoothMixedIntegral` whenever the tail bodies
`K i` (`i.1 ≠ 0`) are `C²_+`. -/
theorem integrable_smoothMixedIntegrand {n : ℕ} (hn : 1 ≤ n)
    {K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ i : Fin n, i.1 ≠ 0 → (K i).IsC2Plus) :
    Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (K ⟨0, hn⟩).innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
        LinearMap.mixedDiscriminant
          (fun j ↦ tangentialHessian (K (tailIdx hn u j)).innerSupportFun
            (u : EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont1 : Continuous fun u : S ↦ (K ⟨0, hn⟩).innerSupportFun (u : E) := by
    have hcont : Continuous (K ⟨0, hn⟩).innerSupportFun := by
      set L := sSup ((‖·‖) '' (K ⟨0, hn⟩ : Set E))
      exact (LipschitzWith.of_dist_le_mul (K := ⟨L, (K ⟨0, hn⟩).sSup_norm_image_nonneg⟩)
        fun x y ↦ by
          rw [Real.dist_eq, dist_eq_norm, innerSupportFun_eq_supportFun_toDual,
            innerSupportFun_eq_supportFun_toDual]
          have h1 := (K ⟨0, hn⟩).abs_supportFun_sub_le (InnerProductSpace.toDual ℝ E x)
            (InnerProductSpace.toDual ℝ E y)
          rwa [← map_sub, LinearIsometryEquiv.norm_map] at h1).continuous
    exact hcont.comp continuous_subtype_val
  have hcont2 : Continuous fun u : S ↦
      LinearMap.mixedDiscriminant
        (fun j ↦ tangentialHessian (K (tailIdx hn u j)).innerSupportFun (u : E)) :=
    continuous_mixedDiscriminant_tangentialHessian hn
      (F := fun k ↦ (K ⟨k.1 + 1, by omega⟩).innerSupportFun)
      (fun k ↦ (isC2Plus_iff.mp (hK ⟨k.1 + 1, by omega⟩ (by simp))).1)
      (fun k x c hc ↦ (K _).innerSupportFun_smul_of_nonneg x hc)
  exact (hcont1.mul hcont2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hneg : ∑ t ∈ s.powerset, (-1 : ℝ) ^ (insert a t).card =
          -(∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t ht ↦ by
          rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp ht h)), pow_succ]
          ring
      rw [hneg, add_neg_cancel, ite_eq_right_iff.mpr fun h ↦ (Finset.insert_ne_empty a s h).elim]
    · intro x hx y hy hxy
      have hx' : a ∉ x := fun h ↦ ha (Finset.mem_powerset.mp hx h)
      have hy' : a ∉ y := fun h ↦ ha (Finset.mem_powerset.mp hy h)
      simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using congrArg (·.erase a) hxy
    · rw [Finset.disjoint_left]; intro t ht ht'
      rcases Finset.mem_image.mp ht' with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))

private lemma sum_filter_subset_neg_one_pow_sub {m : ℕ} (S : Finset (Fin m)) :
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun I ↦ S ⊆ I),
        (-1 : ℝ) ^ (m - I.card) =
      if S = Finset.univ then 1 else 0 := by
  have hbij :
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun I ↦ S ⊆ I),
          (-1 : ℝ) ^ (m - I.card) =
        ∑ J ∈ Sᶜ.powerset, (-1 : ℝ) ^ J.card := by
    refine Finset.sum_bij (fun I _ ↦ Iᶜ)
      (fun I hI ↦
        Finset.mem_powerset.mpr (Finset.compl_subset_compl.mpr (Finset.mem_filter.mp hI).2))
      (fun _ _ _ _ h ↦ compl_injective h)
      (fun J hJ ↦ ⟨Jᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [compl_compl] using Finset.compl_subset_compl.mpr (Finset.mem_powerset.mp hJ)⟩,
        compl_compl J⟩)
      (fun I _ ↦ by
        simpa [Fintype.card_fin] using congrArg ((-1 : ℝ) ^ ·) (Finset.card_compl I).symm)
  rw [hbij, sum_powerset_neg_one_pow_card]
  by_cases hS : S = Finset.univ
  · simp [hS]
  · simp [hS, show Sᶜ ≠ ∅ from fun h ↦ hS (by simpa using congrArg compl h)]

private lemma volume_sum_smul_isC2Plus_pos {n m : ℕ} (hn : 1 ≤ n)
    (K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))) (hK : ∀ r, (K r).IsC2Plus)
    (t : Fin m → ℝ) (ht : ∀ r, 0 < t r) (hm : 1 ≤ m) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((∑ r : Fin m, t r • K r : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) =
      ∑ j : Fin n → Fin m, smoothMixedIntegral hn (K ∘ j) * ∏ i : Fin n, t (j i) := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have hM_c2 : (∑ r : Fin m, t r • K r).IsC2Plus :=
    isC2Plus_finset_sum_pos ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r _ ↦ (hK r).smul (ht r)
  have hK_diff (r : Fin m) : ContDiffOn ℝ 2 (K r).innerSupportFun ({0}ᶜ : Set E) :=
    (isC2Plus_iff.mp (hK r)).1
  have htK_diff (r : Fin m) : ContDiffOn ℝ 2 (t r • K r).innerSupportFun ({0}ᶜ : Set E) :=
    (isC2Plus_iff.mp ((hK r).smul (ht r))).1
  rw [hM_c2.volume_real_eq_integral hn]
  have hsupp (u : S) :
      (∑ r : Fin m, t r • K r).innerSupportFun (u : E) =
        ∑ r : Fin m, t r * (K r).innerSupportFun (u : E) := by
    rw [innerSupportFun_finset_sum]
    exact Finset.sum_congr rfl fun r _ ↦ innerSupportFun_smul (ht r).le (K r) (u : E)
  have hhess (u : S) :
      tangentialHessian (∑ r : Fin m, t r • K r).innerSupportFun (u : E) =
        ∑ r : Fin m, t r • tangentialHessian (K r).innerSupportFun (u : E) := by
    rw [show (∑ r : Fin m, t r • K r).innerSupportFun =
        fun x ↦ ∑ r : Fin m, (t r • K r).innerSupportFun x from
        funext fun x ↦ innerSupportFun_finset_sum Finset.univ (fun r ↦ t r • K r) x,
      ← tangentialHessian_finset_sum Finset.univ (fun r _ ↦ htK_diff r) (sphere_val_ne_zero u)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (t r • K r).innerSupportFun = fun x ↦ t r * (K r).innerSupportFun x from
        funext (innerSupportFun_smul (ht r).le (K r)),
      tangentialHessian_const_mul_of_contDiffOn (hK_diff r) (t r) (sphere_val_ne_zero u)]
  let splitEquiv : (Fin n → Fin m) ≃ (Fin m × (Fin (n - 1) → Fin m)) :=
    { toFun := fun j ↦ (j ⟨0, hn⟩, fun k ↦ j ⟨k.1 + 1, by omega⟩)
      invFun := fun p i ↦ if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      left_inv := fun j ↦ funext fun i ↦ by
        by_cases h : i.1 = 0
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨r, f⟩ ↦ Prod.ext (by simp) (funext fun k ↦ by simp) }
  have hprod_split (j : Fin n → Fin m) :
      (∏ i : Fin n, t (j i)) =
        t (j ⟨0, hn⟩) * ∏ k : Fin (n - 1), t (j ⟨k.1 + 1, by omega⟩) := by
    let e0 : Fin n ≃ Option (Fin (n - 1)) :=
      { toFun := fun i ↦ if h : i.1 = 0 then none else some ⟨i.1 - 1, by omega⟩
        invFun := fun o ↦ o.elim ⟨0, hn⟩ fun k ↦ ⟨k.1 + 1, by omega⟩
        left_inv := fun i ↦ by
          by_cases h : i.1 = 0
          · simp only [h, ↓reduceDIte, Option.elim_none]; exact Fin.ext h.symm
          · simp only [h, ↓reduceDIte, Option.elim_some]; exact Fin.ext (by dsimp; omega)
        right_inv := fun o ↦ by cases o <;> simp }
    have h1 := Fintype.prod_equiv e0 (fun i ↦ t (j i)) (fun o ↦ t (j (e0.symm o)))
      (fun i ↦ by simp)
    rw [h1, Fintype.prod_option]; rfl
  have hpoint (u : S) :
      (∑ r : Fin m, t r • K r).innerSupportFun (u : E) *
          LinearMap.det (tangentialHessian (∑ r : Fin m, t r • K r).innerSupportFun (u : E)) =
        ∑ j : Fin n → Fin m,
          ((K (j ⟨0, hn⟩)).innerSupportFun (u : E) *
            LinearMap.mixedDiscriminant
              (fun i ↦ tangentialHessian (K (j (tailIdx hn u i))).innerSupportFun (u : E))) *
            ∏ i : Fin n, t (j i) := by
    rw [hsupp u, hhess u,
      det_sum_smul_eq_sum_linearMap_mixedDiscriminant (finrank_orth_span_sphere hn u),
      Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_equiv splitEquiv _
      (fun p ↦ (t p.1 * (K p.1).innerSupportFun (u : E)) *
        (LinearMap.mixedDiscriminant (fun i ↦ tangentialHessian
          (K (p.2 (finCongr (finrank_orth_span_sphere hn u) i))).innerSupportFun (u : E)) *
          ∏ k : Fin (n - 1), t (p.2 k))) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hprod_split j]; dsimp only [splitEquiv, Equiv.coe_fn_mk, tailIdx]; ring
  simp_rw [hpoint]
  have hint_j (j : Fin n → Fin m) :
      Integrable (fun u : S ↦
        ((K (j ⟨0, hn⟩)).innerSupportFun (u : E) *
          LinearMap.mixedDiscriminant
            (fun i ↦ tangentialHessian (K (j (tailIdx hn u i))).innerSupportFun (u : E))) *
          ∏ i : Fin n, t (j i)) (volume : Measure E).toSphere :=
    (integrable_smoothMixedIntegrand hn (K := K ∘ j) (fun i _ ↦ hK (j i))).mul_const _
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_j j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, smoothMixedIntegral]
  simp only [Function.comp_apply]; ring

/-- Homogeneous polynomial expansion of `volume.real (∑ r, t r • K r)` on `C²_+` convex bodies in
terms of `ConvexBody.smoothMixedIntegral`. -/
theorem volume_sum_smul_isC2Plus_nonneg {n m : ℕ} (hn : 1 ≤ n)
    (K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))) (hK : ∀ r, (K r).IsC2Plus)
    (t : Fin m → ℝ) (ht : ∀ r, 0 ≤ t r) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((∑ r : Fin m, t r • K r : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) =
      ∑ j : Fin n → Fin m, smoothMixedIntegral hn (K ∘ j) * ∏ i : Fin n, t (j i) := by
  by_cases hm : m = 0
  · subst hm
    have hempty : IsEmpty (Fin n → Fin 0) := ⟨fun f ↦ Fin.elim0 (f ⟨0, hn⟩)⟩
    rw [Finset.sum_eq_zero fun j _ ↦ (hempty.false j).elim, Finset.univ_eq_empty, Finset.sum_empty]
    change (volume : Measure (EuclideanSpace ℝ (Fin n))).real
      ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) = 0
    have : NeZero n := ⟨by omega⟩
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  let tseq : ℕ → Fin m → ℝ := fun k r ↦ t r + ((k : ℝ) + 1)⁻¹
  have htseq_pos (k : ℕ) (r : Fin m) : 0 < tseq k r :=
    add_pos_of_nonneg_of_pos (ht r) (by positivity)
  have htseq_lim (r : Fin m) : Tendsto (fun k : ℕ ↦ tseq k r) atTop (𝓝 (t r)) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [tseq] using (tendsto_const_nhds (x := t r)).add hinv
  have hbody_lim : Tendsto (fun k : ℕ ↦ ∑ r : Fin m, tseq k r • K r) atTop
      (𝓝 (∑ r : Fin m, t r • K r)) := by
    have hsmul_cont (r : Fin m) : Continuous fun c : ℝ ↦ c • K r := by
      rw [Metric.continuous_iff]; intro c ε hε
      set L : ℝ := sSup ((‖·‖) '' (K r : Set (EuclideanSpace ℝ (Fin n))))
      have hL : 0 ≤ L := (K r).sSup_norm_image_nonneg
      refine ⟨ε / (L + 1), div_pos hε (by positivity), fun d hdc ↦ ?_⟩
      have hdir : ∀ (a b : ℝ), ∀ z ∈ (a • K r : ConvexBody _),
          ∃ w ∈ (b • K r : ConvexBody _), dist z w ≤ L * |a - b| := by
        rintro a b _ ⟨x, hx, rfl⟩; refine ⟨b • x, ⟨x, hx, rfl⟩, ?_⟩
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (le_csSup ((K r).isCompact.image continuous_norm).bddAbove ⟨x, hx, rfl⟩) (abs_nonneg _)
      have hhd := hausdorffDist_le_of_mem_dist (mul_nonneg hL (abs_nonneg (d - c))) (hdir d c)
        fun z hz ↦ by rw [abs_sub_comm]; exact hdir c d z hz
      have h1 : |d - c| < ε / (L + 1) := by simpa [Real.dist_eq] using hdc
      have h3 : L * (ε / (L + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      exact hhd.trans_lt ((mul_le_mul_of_nonneg_left h1.le hL).trans_lt h3)
    exact (ConvexBody.continuous_finset_sum Finset.univ
      fun r _ ↦ (hsmul_cont r).comp (continuous_apply r)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr htseq_lim)
  have hLHS := continuous_volume_real.continuousAt.tendsto.comp hbody_lim
  have hRHS : Tendsto (fun k : ℕ ↦
      ∑ j : Fin n → Fin m, smoothMixedIntegral hn (K ∘ j) * ∏ i : Fin n, tseq k (j i))
      atTop (𝓝 (∑ j : Fin n → Fin m, smoothMixedIntegral hn (K ∘ j) * ∏ i : Fin n, t (j i))) := by
    have hcont : Continuous fun s : Fin m → ℝ ↦
        ∑ j : Fin n → Fin m, smoothMixedIntegral hn (K ∘ j) * ∏ i : Fin n, s (j i) := by fun_prop
    exact hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr htseq_lim)
  exact tendsto_nhds_unique hLHS
    (hRHS.congr fun k ↦ (volume_sum_smul_isC2Plus_pos hn K hK (tseq k) (htseq_pos k) hm1).symm)

/-- On `C²_+` convex bodies, `mixedVolume` equals the average of `smoothMixedIntegral` over all `n!`
permutations of `Fin n`. -/
theorem mixedVolume_eq_avg_smoothMixedIntegral {n : ℕ} (hn : 1 ≤ n)
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (hK : ∀ i, (K i).IsC2Plus) :
    mixedVolume K =
      (1 / (n.factorial : ℝ)) *
        ∑ σ : Equiv.Perm (Fin n), smoothMixedIntegral hn (K ∘ σ) := by
  rw [mixedVolume_def]; congr 1
  have hvol (I : Finset (Fin n)) :
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
          ((∑ i ∈ I, K i : ConvexBody _) : Set _) =
        ∑ j : Fin n → Fin n, smoothMixedIntegral hn (K ∘ j) *
          ∏ i : Fin n, (if j i ∈ I then (1 : ℝ) else 0) := by
    have hsum : (∑ i ∈ I, K i : ConvexBody (EuclideanSpace ℝ (Fin n))) =
        ∑ r : Fin n, (if r ∈ I then (1 : ℝ) else 0) • K r := by
      have hite (r : Fin n) : (if r ∈ I then (1 : ℝ) else 0) • K r = if r ∈ I then K r else 0 := by
        by_cases hr : r ∈ I
        · simp only [hr, ↓reduceIte]; apply SetLike.coe_injective; simp
        · simp only [hr, ↓reduceIte]; apply SetLike.coe_injective
          rw [coe_smul, coe_zero]; exact Set.zero_smul_set (K r).nonempty
      simp_rw [hite, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    rw [hsum]
    exact volume_sum_smul_isC2Plus_nonneg hn K hK _ (fun r ↦ by split_ifs <;> norm_num)
  simp_rw [hvol, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (j : Fin n → Fin n) :
      (∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) *
        (smoothMixedIntegral hn (K ∘ j) * ∏ i : Fin n, (if j i ∈ I then (1 : ℝ) else 0))) =
      if Function.Surjective j then smoothMixedIntegral hn (K ∘ j) else 0 := by
    have hprod_ite (I : Finset (Fin n)) :
        (∏ i : Fin n, (if j i ∈ I then (1 : ℝ) else 0)) =
          if Finset.univ.image j ⊆ I then (1 : ℝ) else 0 := by
      by_cases hsub : Finset.univ.image j ⊆ I
      · simp only [hsub, ↓reduceIte]; refine Finset.prod_eq_one fun i _ ↦ ?_
        have hi : j i ∈ I := hsub (Finset.mem_image_of_mem j (Finset.mem_univ i))
        simp [hi]
      · simp only [hsub, ↓reduceIte]
        rw [Finset.subset_iff] at hsub; push Not at hsub
        rcases hsub with ⟨_, hy, hyI⟩; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hyI])
    simp_rw [hprod_ite]
    rw [show (∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) *
          (smoothMixedIntegral hn (K ∘ j) * if Finset.univ.image j ⊆ I then 1 else 0)) =
        (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ Finset.univ.image j ⊆ I),
          (-1 : ℝ) ^ (n - I.card)) * smoothMixedIntegral hn (K ∘ j) by
      rw [Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> ring,
      sum_filter_subset_neg_one_pow_sub]
    have hiff : Finset.univ.image j = Finset.univ ↔ Function.Surjective j := by
      constructor
      · intro h y
        rcases Finset.mem_image.mp (h ▸ Finset.mem_univ y) with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      · intro h; ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact h y
    by_cases hsurj : Function.Surjective j
    · simp [hiff.mpr hsurj, hsurj]
    · simp [mt hiff.mp hsurj, hsurj]
  simp_rw [hterm, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ ↦ (σ : Fin n → Fin n))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩)
    (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
    (fun j hj ↦ ⟨Equiv.ofBijective j
      (Finite.surjective_iff_bijective.mp (Finset.mem_filter.mp hj).2),
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma hasFDerivAt_norm_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  convert hcomp using 1; ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private abbrev collarMap {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient K.innerSupportFun x + (‖x‖ - 1) • gradient L.innerSupportFun x

private abbrev collarDeriv {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (gradient L.innerSupportFun (‖x‖⁻¹ • x)) +
    ‖x‖⁻¹ • (fderiv ℝ (gradient K.innerSupportFun) (‖x‖⁻¹ • x) +
      (‖x‖ - 1) • fderiv ℝ (gradient L.innerSupportFun) (‖x‖⁻¹ • x))

private lemma innerSupportFun_pos_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ConvexBody E}
    (h0 : (0 : E) ∈ interior (M : Set E)) {u : E} (hu : ‖u‖ = 1) :
    0 < M.innerSupportFun u := by
  obtain ⟨m, hm_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : (m / 2) • u ∈ (M : Set E) := hball (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hm_pos).le, hu, mul_one]
    exact half_lt_self hm_pos)
  have hle := M.inner_le_innerSupportFun u hmem
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hle
  exact lt_of_lt_of_le (half_pos hm_pos) hle

private lemma norm_inv_smul_self_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private lemma gradient_eq_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} (hd : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh : ∀ y (c : ℝ), 0 ≤ c → h (c • y) = c * h y) {x : E} (hx : x ≠ 0) :
    gradient h x = gradient h (‖x‖⁻¹ • x) := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  conv_lhs => rw [show x = ‖x‖ • (‖x‖⁻¹ • x) by rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]]
  exact gradient_smul_of_pos hd hh (smul_ne_zero (inv_ne_zero hp.ne') hx) hp

private lemma collarMap_hasFDerivAt_and_det {n : ℕ} (hn : 1 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) (hL : L.IsC2Plus)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx1 : 1 < ‖x‖) :
    HasFDerivAt (collarMap K L) (collarDeriv K L x) x ∧
      |(collarDeriv K L x).toLinearMap.det| =
        ‖x‖⁻¹ ^ (n - 1) * (L.innerSupportFun (‖x‖⁻¹ • x) *
          LinearMap.det (tangentialHessian K.innerSupportFun (‖x‖⁻¹ • x) +
            (‖x‖ - 1) • tangentialHessian L.innerSupportFun (‖x‖⁻¹ • x))) := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  let h₁ := K.innerSupportFun; let h₂ := L.innerSupportFun
  have h₁_diff : ContDiffOn ℝ 2 h₁ ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have h₂_diff : ContDiffOn ℝ 2 h₂ ({0}ᶜ : Set E) := (isC2Plus_iff.mp hL).1
  have h₁_hom (y : E) (c : ℝ) (hc : 0 ≤ c) : h₁ (c • y) = c * h₁ y :=
    K.innerSupportFun_smul_of_nonneg y hc
  have h₂_hom (y : E) (c : ℝ) (hc : 0 ≤ c) : h₂ (c • y) = c * h₂ y :=
    L.innerSupportFun_smul_of_nonneg y hc
  have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hx1
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  set u : E := ‖x‖⁻¹ • x; have hu : ‖u‖ = 1 := norm_inv_smul_self_eq_one hx_ne
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  refine ⟨?_, ?_⟩
  · have hg (h : E → ℝ) (hd : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) :
        DifferentiableAt ℝ (gradient h) x :=
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp x
        (((hd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).fderiv_right
          le_rfl).differentiableAt one_ne_zero)
    have hH (h : E → ℝ) (hd : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
        (hh : ∀ y (c : ℝ), 0 ≤ c → h (c • y) = c * h y) :
        fderiv ℝ (gradient h) x = ‖x‖⁻¹ • fderiv ℝ (gradient h) u := by
      conv_lhs => rw [show x = ‖x‖ • u by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]]
      exact fderiv_gradient_smul_of_pos hd hh hu_ne hx_pos
    have hnorm_sub : HasFDerivAt (fun y : E ↦ ‖y‖ - 1) (‖x‖⁻¹ • innerSL ℝ x) x :=
      (hasFDerivAt_norm_hilbert hx_ne).sub_const 1
    have hsmul : HasFDerivAt (fun y : E ↦ (‖y‖ - 1) • gradient h₂ y)
        ((‖x‖ - 1) • fderiv ℝ (gradient h₂) x +
          (‖x‖⁻¹ • innerSL ℝ x).smulRight (gradient h₂ x)) x :=
      hnorm_sub.smul (hg h₂ h₂_diff).hasFDerivAt
    refine ((hg h₁ h₁_diff).hasFDerivAt.add hsmul).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [collarDeriv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, gradient_eq_unit h₂_diff h₂_hom hx_ne, hH h₁ h₁_diff h₁_hom,
      hH h₂ h₂_diff h₂_hom, real_inner_smul_left, u, h₁, h₂]
    module
  · set s : ℝ := ‖x‖ - 1; have hs_pos : 0 < s := sub_pos.mpr hx1
    let T : E →L[ℝ] E := ‖x‖⁻¹ • (fderiv ℝ (gradient h₁) u + s • fderiv ℝ (gradient h₂) u)
    have hdet := det_smulRight_add_eq_inner_mul_det_orth hu (gradient h₂ u) T
      (fun a b ↦ by simp only [T, smul_apply, add_apply, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, inner_fderiv_gradient_symm h₁_diff hu_ne a b,
        inner_fderiv_gradient_symm h₂_diff hu_ne a b])
      (by simp [T, fderiv_gradient_self h₁_diff h₁_hom hu_ne,
        fderiv_gradient_self h₂_diff h₂_hom hu_ne])
    have horth : (((ℝ ∙ u)ᗮ.orthogonalProjectionOnto.comp T).comp (ℝ ∙ u)ᗮ.subtypeL).toLinearMap =
        ‖x‖⁻¹ • (tangentialHessian h₁ u + s • tangentialHessian h₂ u) := by
      ext v; simp [T, tangentialHessian_apply]
    let uS : S := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
    have hM_pos_det : 0 < LinearMap.det (tangentialHessian h₁ u + s • tangentialHessian h₂ u) := by
      have hMc2 : (K + s • L).IsC2Plus := hK.add (hL.smul hs_pos)
      have heq_hess : tangentialHessian (K + s • L).innerSupportFun u =
          tangentialHessian h₁ u + s • tangentialHessian h₂ u := by
        rw [show (K + s • L).innerSupportFun = fun y ↦ h₁ y + (s • L).innerSupportFun y from
            funext (innerSupportFun_add K (s • L)),
          tangentialHessian_add_of_contDiffOn h₁_diff (isC2Plus_iff.mp (hL.smul hs_pos)).1 hu_ne,
          show (s • L).innerSupportFun = fun y ↦ s * h₂ y from
            funext (innerSupportFun_smul hs_pos.le L),
          tangentialHessian_const_mul_of_contDiffOn h₂_diff s hu_ne]
      simpa [uS, heq_hess] using hMc2.det_tangentialHessian_pos uS
    change |((innerSL ℝ u).smulRight (gradient h₂ u) + T).toLinearMap.det| = _
    have hu_g : ⟪u, gradient h₂ u⟫ = h₂ u := by
      rw [real_inner_comm, inner_gradient_self_eq h₂_diff h₂_hom hu_ne]
    have hprod_pos : 0 < h₂ u * (‖x‖⁻¹ ^ (n - 1) *
        LinearMap.det (tangentialHessian h₁ u + s • tangentialHessian h₂ u)) :=
      mul_pos (innerSupportFun_pos_of_zero_mem_interior h0L hu)
        (mul_pos (pow_pos (inv_pos.mpr hx_pos) _) hM_pos_det)
    rw [hdet, horth, LinearMap.det_smul, finrank_orth_span_sphere hn uS, hu_g, abs_of_pos hprod_pos]
    ring

private lemma collarMap_injOn_and_mapsTo {n : ℕ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) (hL : L.IsC2Plus)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 < t) :
    let A := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 + t) \
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
    InjOn (collarMap K L) A ∧
      collarMap K L '' A ⊆
        ((K + t • L : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) \ (K : Set _) := by
  let E := EuclideanSpace ℝ (Fin n)
  let h₁ := K.innerSupportFun; let h₂ := L.innerSupportFun
  have h₁_diff : ContDiffOn ℝ 2 h₁ ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have h₂_diff : ContDiffOn ℝ 2 h₂ ({0}ᶜ : Set E) := (isC2Plus_iff.mp hL).1
  have h₁_hom (x : E) (c : ℝ) (hc : 0 ≤ c) : h₁ (c • x) = c * h₁ x :=
    K.innerSupportFun_smul_of_nonneg x hc
  have h₂_hom (x : E) (c : ℝ) (hc : 0 ≤ c) : h₂ (c • x) = c * h₂ x :=
    L.innerSupportFun_smul_of_nonneg x hc
  let A : Set E := Metric.ball (0 : E) (1 + t) \ Metric.closedBall (0 : E) 1
  have hA_norm {x : E} (hx : x ∈ A) : 1 < ‖x‖ ∧ ‖x‖ < 1 + t := by
    rcases hx with ⟨hxb, hxc⟩
    rw [mem_ball_zero_iff] at hxb; rw [mem_closedBall_zero_iff, not_le] at hxc; exact ⟨hxc, hxb⟩
  refine ⟨fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, ?_⟩
  · have h1 := hA_norm hx₁; have h2 := hA_norm hx₂
    have hx1_ne : x₁ ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one h1.1)
    have hx2_ne : x₂ ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one h2.1)
    set u₁ : E := ‖x₁‖⁻¹ • x₁; set u₂ : E := ‖x₂‖⁻¹ • x₂
    have hu1 : ‖u₁‖ = 1 := norm_inv_smul_self_eq_one hx1_ne
    have hu2 : ‖u₂‖ = 1 := norm_inv_smul_self_eq_one hx2_ne
    have hu1_ne : u₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu1; norm_num at hu1
    have hu2_ne : u₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu2; norm_num at hu2
    have hFeq : gradient h₁ u₁ + (‖x₁‖ - 1) • gradient h₂ u₁ =
        gradient h₁ u₂ + (‖x₂‖ - 1) • gradient h₂ u₂ := by
      simpa [collarMap, u₁, u₂, h₁, h₂, gradient_eq_unit h₁_diff h₁_hom hx1_ne,
        gradient_eq_unit h₁_diff h₁_hom hx2_ne, gradient_eq_unit h₂_diff h₂_hom hx1_ne,
        gradient_eq_unit h₂_diff h₂_hom hx2_ne] using heq
    have hle (s₁ s₂ : ℝ) (hs₁ : 0 < s₁) (v₁ v₂ : E) (hv1 : ‖v₁‖ = 1) (hv2 : ‖v₂‖ = 1)
        (he : gradient h₁ v₁ + s₁ • gradient h₂ v₁ = gradient h₁ v₂ + s₂ • gradient h₂ v₂) :
        s₂ ≤ s₁ := by
      have hv1_ne : v₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv1; norm_num at hv1
      have hv2_ne : v₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv2; norm_num at hv2
      have hin := congrArg (fun z ↦ ⟪z, v₂⟫) he
      simp only [inner_add_left, real_inner_smul_left,
        inner_gradient_self_eq h₁_diff h₁_hom hv2_ne,
        inner_gradient_self_eq h₂_diff h₂_hom hv2_ne] at hin
      nlinarith [inner_gradient_le_of_subadd h₁_diff h₁_hom K.innerSupportFun_add_le hv1_ne v₂,
        inner_gradient_le_of_subadd h₂_diff h₂_hom L.innerSupportFun_add_le hv1_ne v₂,
        innerSupportFun_pos_of_zero_mem_interior h0L hv2]
    have hs_eq : ‖x₁‖ - 1 = ‖x₂‖ - 1 :=
      le_antisymm (hle _ _ (sub_pos.mpr h2.1) u₂ u₁ hu2 hu1 hFeq.symm)
        (hle _ _ (sub_pos.mpr h1.1) u₁ u₂ hu1 hu2 hFeq)
    set s : ℝ := ‖x₁‖ - 1; have hs_pos : 0 < s := sub_pos.mpr h1.1
    let M : ConvexBody E := K + s • L
    have hM_c2 : M.IsC2Plus := hK.add (hL.smul hs_pos)
    have hM_grad (v : E) (hv : v ≠ 0) :
        gradient M.innerSupportFun v = gradient h₁ v + s • gradient h₂ v := by
      have hev : M.innerSupportFun =ᶠ[𝓝 v] fun y ↦ h₁ y + s * h₂ y :=
        Filter.Eventually.of_forall fun y ↦ by
          rw [innerSupportFun_add, innerSupportFun_smul hs_pos.le]
      have hd1 := (h₁_diff.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hv)).differentiableAt (by simp)
      have hd2 := (h₂_diff.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hv)).differentiableAt (by simp)
      rw [hev.gradient_eq]
      exact (hasGradientAt_iff_hasFDerivAt.mpr (by
        rw [map_add, map_smul]
        exact hd1.hasGradientAt.hasFDerivAt.add
          (hd2.hasGradientAt.hasFDerivAt.const_mul s))).gradient
    have hu_eq : u₁ = u₂ := hM_c2.gradient_injOn_sphere
      (fun v hv ↦ by
        rw [innerSupportFun_add, innerSupportFun_smul hs_pos.le]
        exact add_pos (innerSupportFun_pos_of_zero_mem_interior h0K hv)
          (mul_pos hs_pos (innerSupportFun_pos_of_zero_mem_interior h0L hv)))
      hu1 hu2 (by rw [hM_grad u₁ hu1_ne, hM_grad u₂ hu2_ne]; simpa [s, hs_eq] using hFeq)
    calc x₁ = ‖x₁‖ • u₁ := by
          dsimp only [u₁]; rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx1_ne).ne', one_smul]
      _ = ‖x₂‖ • u₂ := by rw [show ‖x₁‖ = ‖x₂‖ by linarith, hu_eq]
      _ = x₂ := by
          dsimp only [u₂]; rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx2_ne).ne', one_smul]
  · rintro _ ⟨x, hx, rfl⟩
    have hnorm := hA_norm hx; have hx_ne : x ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hnorm.1)
    set s : ℝ := ‖x‖ - 1; have hs_pos : 0 < s := sub_pos.mpr hnorm.1
    have hs_lt : s < t := by dsimp only [s]; linarith [hnorm.2]
    refine ⟨⟨gradient h₁ x, by
        rw [K.coe_eq_halfspaces]
        exact fun v ↦ inner_gradient_le_of_subadd h₁_diff h₁_hom K.innerSupportFun_add_le hx_ne v,
      s • gradient h₂ x, ?_, rfl⟩, fun hmemK ↦ ?_⟩
    · refine ⟨(s / t) • gradient h₂ x, ?_, by
        change t • ((s / t) • gradient h₂ x) = s • gradient h₂ x
        rw [smul_smul, mul_div_cancel₀ _ ht.ne']⟩
      simpa using L.convex
        (by rw [L.coe_eq_halfspaces]; exact fun v ↦
          inner_gradient_le_of_subadd h₂_diff h₂_hom L.innerSupportFun_add_le hx_ne v)
        (interior_subset h0L) (div_nonneg hs_pos.le ht.le)
        (sub_nonneg.mpr ((div_le_one ht).mpr hs_lt.le)) (add_sub_cancel _ _)
    · set u : E := ‖x‖⁻¹ • x; have hu : ‖u‖ = 1 := norm_inv_smul_self_eq_one hx_ne
      have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
      have hle := K.inner_le_innerSupportFun u hmemK
      dsimp only [collarMap] at hle
      rw [gradient_eq_unit h₁_diff h₁_hom hx_ne, gradient_eq_unit h₂_diff h₂_hom hx_ne,
        inner_add_left, real_inner_smul_left, inner_gradient_self_eq h₁_diff h₁_hom hu_ne,
        inner_gradient_self_eq h₂_diff h₂_hom hu_ne] at hle
      change h₁ u + s * h₂ u ≤ h₁ u at hle
      linarith [mul_pos hs_pos (innerSupportFun_pos_of_zero_mem_interior h0L hu)]

private lemma collar_lintegral_le_volume_sdiff {n : ℕ} (hn : 1 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) (hL : L.IsC2Plus)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 + t) \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ENNReal.ofReal
        (‖x‖⁻¹ ^ (n - 1) * (L.innerSupportFun (‖x‖⁻¹ • x) *
          LinearMap.det (tangentialHessian K.innerSupportFun (‖x‖⁻¹ • x) +
            (‖x‖ - 1) • tangentialHessian L.innerSupportFun (‖x‖⁻¹ • x)))) ≤
      volume (((K + t • L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) \ (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : Set E := Metric.ball (0 : E) (1 + t) \ Metric.closedBall (0 : E) 1
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
  have hA_gt {x : E} (hx : x ∈ A) : 1 < ‖x‖ := by
    have h := hx.2; rwa [mem_closedBall_zero_iff, not_le] at h
  obtain ⟨hF_inj, hF_sub⟩ := collarMap_injOn_and_mapsTo hK hL h0K h0L ht
  have hcov := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image (μ := (volume : Measure E))
    hA_meas (f := collarMap K L) (f' := collarDeriv K L)
    (fun x hx ↦ (collarMap_hasFDerivAt_and_det hn hK hL h0L (hA_gt hx)).1.hasFDerivWithinAt)
    hF_inj
  rw [setLIntegral_congr_fun hA_meas fun x hx ↦ by
    rw [← (collarMap_hasFDerivAt_and_det hn hK hL h0L (hA_gt hx)).2], hcov]
  exact measure_mono hF_sub

private abbrev collarIntegrand {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  ({x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖}).indicator fun x ↦
    ‖x‖⁻¹ ^ (n - 1) * (L.innerSupportFun (‖x‖⁻¹ • x) *
      LinearMap.det (tangentialHessian K.innerSupportFun (‖x‖⁻¹ • x) +
        (‖x‖ - 1) • tangentialHessian L.innerSupportFun (‖x‖⁻¹ • x)))

private lemma integrableOn_collarIntegrand {n : ℕ} (hn : 1 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) (hL : L.IsC2Plus)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 < t) :
    (∀ x, 0 ≤ collarIntegrand K L x) ∧
      IntegrableOn (collarIntegrand K L)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 + t)) volume := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  let h₁ := K.innerSupportFun; let h₂ := L.innerSupportFun
  have h₁_diff : ContDiffOn ℝ 2 h₁ ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have h₂_diff : ContDiffOn ℝ 2 h₂ ({0}ᶜ : Set E) := (isC2Plus_iff.mp hL).1
  have h₁_hom (x : E) (c : ℝ) (hc : 0 ≤ c) : h₁ (c • x) = c * h₁ x :=
    K.innerSupportFun_smul_of_nonneg x hc
  have h₂_hom (x : E) (c : ℝ) (hc : 0 ≤ c) : h₂ (c • x) = c * h₂ x :=
    L.innerSupportFun_smul_of_nonneg x hc
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hpos_L (u : E) : 0 ≤ h₂ u := by
    simpa using L.inner_le_innerSupportFun u (interior_subset h0L)
  let U : Set E := {x : E | 1 < ‖x‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  let F2 : Fin 2 → E → ℝ := fun r ↦ if r = 0 then h₁ else h₂
  let D_md (j : Fin (n - 1) → Fin 2) (u : S) : ℝ :=
    LinearMap.mixedDiscriminant
      (fun i ↦ tangentialHessian (F2 (j (finCongr (finrank_orth_span_sphere hn u) i))) (u : E))
  have hcont_md (j : Fin (n - 1) → Fin 2) : Continuous (D_md j) :=
    continuous_mixedDiscriminant_tangentialHessian hn (F := fun i ↦ F2 (j i))
      (fun i ↦ by by_cases h : j i = 0 <;> simp [F2, h, h₁_diff, h₂_diff])
      (fun i x c hc ↦ by by_cases h : j i = 0 <;> simp [F2, h, h₁_hom x c hc, h₂_hom x c hc])
  have hdet_poly (u : S) (s : ℝ) :
      LinearMap.det (tangentialHessian h₁ (u : E) + s • tangentialHessian h₂ (u : E)) =
        ∑ j : Fin (n - 1) → Fin 2,
          D_md j u * ∏ i : Fin (n - 1), (if j i = 0 then (1 : ℝ) else s) := by
    have hsum : tangentialHessian h₁ (u : E) + s • tangentialHessian h₂ (u : E) =
        ∑ r : Fin 2, (if r = 0 then (1 : ℝ) else s) • tangentialHessian (F2 r) (u : E) := by
      rw [Fin.sum_univ_two]; simp [F2]
    rw [hsum, det_sum_smul_eq_sum_linearMap_mixedDiscriminant (finrank_orth_span_sphere hn u)]
  have hcont_h2 : Continuous fun u : S ↦ h₂ (u : E) :=
    h₂_diff.continuousOn.comp_continuous continuous_subtype_val sphere_val_ne_zero
  have hdet_nonneg (x : E) (hx : x ∈ U) :
      0 ≤ LinearMap.det (tangentialHessian h₁ (‖x‖⁻¹ • x) +
        (‖x‖ - 1) • tangentialHessian h₂ (‖x‖⁻¹ • x)) := by
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hx)
    let uS : S := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self_eq_one hx_ne)⟩
    have hs_pos : 0 < ‖x‖ - 1 := sub_pos.mpr hx
    have hMc2 : (K + (‖x‖ - 1) • L).IsC2Plus := hK.add (hL.smul hs_pos)
    have heq_hess : tangentialHessian (K + (‖x‖ - 1) • L).innerSupportFun (uS : E) =
        tangentialHessian h₁ (uS : E) + (‖x‖ - 1) • tangentialHessian h₂ (uS : E) := by
      rw [show (K + (‖x‖ - 1) • L).innerSupportFun =
          fun y ↦ h₁ y + ((‖x‖ - 1) • L).innerSupportFun y from funext (innerSupportFun_add K _),
        tangentialHessian_add_of_contDiffOn h₁_diff (isC2Plus_iff.mp (hL.smul hs_pos)).1
          (sphere_val_ne_zero uS),
        show ((‖x‖ - 1) • L).innerSupportFun = fun y ↦ (‖x‖ - 1) * h₂ y from
          funext (innerSupportFun_smul hs_pos.le L),
        tangentialHessian_const_mul_of_contDiffOn h₂_diff _ (sphere_val_ne_zero uS)]
    simpa [uS, heq_hess] using (hMc2.det_tangentialHessian_pos uS).le
  have hψ_nonneg (x : E) : 0 ≤ collarIntegrand K L x := by
    unfold collarIntegrand
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (lt_trans zero_lt_one hx).le) _)
        (mul_nonneg (hpos_L _) (hdet_nonneg x hx))
    · rw [Set.indicator_of_notMem hx]
  refine ⟨hψ_nonneg, ?_⟩
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_h2.continuousOn
  obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show Continuous fun u : S ↦ ∑ j : Fin (n - 1) → Fin 2, |D_md j u| by
      have := fun j ↦ (hcont_md j).abs; fun_prop).continuousOn
  have : NeZero n := ⟨by omega⟩
  refine Integrable.mono'
    (integrableOn_const (C := max B₀ 0 * (max B₁ 0 * max t 1 ^ (n - 1))) measure_ball_lt_top.ne)
    ?_ ?_
  · let projU : U → S := fun x ↦ ⟨‖x.1‖⁻¹ • x.1, mem_sphere_zero_iff_norm.mpr
      (norm_inv_smul_self_eq_one (norm_pos_iff.mp (lt_trans zero_lt_one x.2)))⟩
    have hprojU : Continuous projU := Continuous.subtype_mk
      (((continuous_norm.comp continuous_subtype_val).inv₀ fun x ↦
        by change ‖x.1‖ ≠ 0; exact (lt_trans zero_lt_one x.2).ne').smul continuous_subtype_val) _
    let g : E → ℝ := fun x ↦ ‖x‖⁻¹ ^ (n - 1) * (h₂ (‖x‖⁻¹ • x) *
      LinearMap.det (tangentialHessian h₁ (‖x‖⁻¹ • x) +
        (‖x‖ - 1) • tangentialHessian h₂ (‖x‖⁻¹ • x)))
    have hg_cont : ContinuousOn g U := by
      rw [continuousOn_iff_continuous_domRestrict, show U.domRestrict g = fun x : U ↦
          ‖x.1‖⁻¹ ^ (n - 1) * ((fun u : S ↦ h₂ (u : E)) (projU x) *
            ∑ j : Fin (n - 1) → Fin 2, D_md j (projU x) *
              ∏ i : Fin (n - 1), (if j i = 0 then (1 : ℝ) else ‖x.1‖ - 1)) from
        funext fun x ↦ by
          simp only [Set.domRestrict_apply, g, ← hdet_poly (projU x) (‖x.1‖ - 1)]; rfl]
      have h1 : Continuous fun x : U ↦ ‖x.1‖⁻¹ ^ (n - 1) :=
        ((continuous_norm.comp continuous_subtype_val).inv₀ fun x ↦
          by change ‖x.1‖ ≠ 0; exact (lt_trans zero_lt_one x.2).ne').pow _
      have hfac (j : Fin (n - 1) → Fin 2) (i : Fin (n - 1)) :
          Continuous fun x : U ↦ if j i = 0 then (1 : ℝ) else ‖x.1‖ - 1 := by
        by_cases h : j i = 0
        · simp only [h, ↓reduceIte]; exact continuous_const
        · simp only [h, ↓reduceIte]
          exact (continuous_norm.comp continuous_subtype_val).sub continuous_const
      have hsum_c : Continuous fun x : U ↦
          ∑ j : Fin (n - 1) → Fin 2, D_md j (projU x) *
            ∏ i : Fin (n - 1), (if j i = 0 then (1 : ℝ) else ‖x.1‖ - 1) := by
        have := fun j ↦ (hcont_md j).comp hprojU; fun_prop
      exact h1.mul ((hcont_h2.comp hprojU).mul hsum_c)
    exact ((aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
      (hg_cont.aestronglyMeasurable hU_open.measurableSet)).restrict
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx_ball
    rw [Real.norm_of_nonneg (hψ_nonneg x)]; unfold collarIntegrand
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]
      have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hxU
      let uS : S := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr
        (norm_inv_smul_self_eq_one (norm_pos_iff.mp hx_pos))⟩
      have hs_nn : 0 ≤ ‖x‖ - 1 := (sub_pos.mpr hxU).le
      have hs_le : ‖x‖ - 1 ≤ max t 1 := by
        have : ‖x‖ < 1 + t := mem_ball_zero_iff.mp hx_ball
        linarith [le_max_left t 1]
      refine (mul_le_of_le_one_left (mul_nonneg (hpos_L _) (hdet_nonneg x hxU))
        (pow_le_one₀ (inv_nonneg.mpr hx_pos.le) (inv_le_one_of_one_le₀ hxU.le))).trans ?_
      refine mul_le_mul ((le_abs_self _).trans
        ((Real.norm_eq_abs _ ▸ hB₀ uS (mem_univ uS)).trans (le_max_left _ _))) ?_
        (hdet_nonneg x hxU) (by positivity)
      change LinearMap.det (tangentialHessian h₁ (uS : E) +
        (‖x‖ - 1) • tangentialHessian h₂ (uS : E)) ≤ _
      rw [hdet_poly uS (‖x‖ - 1)]
      calc ∑ j : Fin (n - 1) → Fin 2, D_md j uS *
              ∏ i : Fin (n - 1), (if j i = 0 then (1 : ℝ) else ‖x‖ - 1)
            ≤ ∑ j : Fin (n - 1) → Fin 2, |D_md j uS| * max t 1 ^ (n - 1) := by
              refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
              rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ by
                by_cases h : j i = 0 <;> simp [h, hs_nn])]
              calc (∏ i : Fin (n - 1), if j i = 0 then (1 : ℝ) else ‖x‖ - 1)
                  ≤ ∏ _i : Fin (n - 1), max t 1 := Finset.prod_le_prod₀
                      (fun i _ ↦ by by_cases h : j i = 0 <;> simp [h, hs_nn])
                      (fun i _ ↦ by
                        by_cases h : j i = 0
                        · simp only [h, ↓reduceIte]; exact le_max_right t 1
                        · simp only [h, ↓reduceIte]; exact hs_le)
                _ = max t 1 ^ (n - 1) := by simp
          _ = (∑ j : Fin (n - 1) → Fin 2, |D_md j uS|) * max t 1 ^ (n - 1) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ max B₁ 0 * max t 1 ^ (n - 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_max_of_le_right zero_le_one) _)
              have h := hB₁ uS (mem_univ uS)
              rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h
              exact h.trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hxU]; positivity

private lemma collar_integral_le_volume_diff {n : ℕ} (hn : 1 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) (hL : L.IsC2Plus)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioo (0 : ℝ) t,
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          L.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
            LinearMap.det
              (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) +
                s • tangentialHessian L.innerSupportFun (u : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (((K + t • L : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _)) -
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hψ_nonneg, hψ_int⟩ := integrableOn_collarIntegrand hn hK hL h0L ht
  let U : Set E := {x : E | 1 < ‖x‖}
  let g : E → ℝ := fun x ↦
    ‖x‖⁻¹ ^ (n - 1) * (L.innerSupportFun (‖x‖⁻¹ • x) *
      LinearMap.det (tangentialHessian K.innerSupportFun (‖x‖⁻¹ • x) +
        (‖x‖ - 1) • tangentialHessian L.innerSupportFun (‖x‖⁻¹ • x)))
  have hl_eq :
      ∫⁻ x in Metric.ball (0 : E) (1 + t), ENNReal.ofReal (collarIntegrand K L x) =
        ∫⁻ x in Metric.ball (0 : E) (1 + t) \ Metric.closedBall (0 : E) 1,
          ENNReal.ofReal (g x) := by
    let B_ann : Set E := Metric.ball (0 : E) (1 + t) \ Metric.closedBall (0 : E) 1
    have hsplit : (Metric.ball (0 : E) (1 + t)).indicator
          (fun x ↦ ENNReal.ofReal (collarIntegrand K L x)) =
        B_ann.indicator (fun x ↦ ENNReal.ofReal (g x)) := by
      ext x; unfold collarIntegrand
      by_cases hxb : x ∈ Metric.ball (0 : E) (1 + t)
      · by_cases hxU : x ∈ U
        · have hmem : x ∈ B_ann :=
            ⟨hxb, fun hcb ↦ not_le.mpr hxU (mem_closedBall_zero_iff.mp hcb)⟩
          rw [Set.indicator_of_mem hxb, Set.indicator_of_mem hmem, Set.indicator_of_mem hxU]
        · have hnmem : x ∉ B_ann := fun h ↦ h.2 (mem_closedBall_zero_iff.mpr (not_lt.mp hxU))
          rw [Set.indicator_of_mem hxb, Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hxU,
            ENNReal.ofReal_zero]
      · have hnmem : x ∉ B_ann := fun h ↦ hxb h.1
        rw [Set.indicator_of_notMem hxb, Set.indicator_of_notMem hnmem]
    rw [← lintegral_indicator measurableSet_ball,
      ← lintegral_indicator (measurableSet_ball.diff measurableSet_closedBall), hsplit]
  have hreal_le :
      ∫ x in Metric.ball (0 : E) (1 + t), collarIntegrand K L x ≤
        (volume : Measure E).real (((K + t • L : ConvexBody E) : Set E)) -
          (volume : Measure E).real (K : Set E) := by
    have hK_sub : (K : Set E) ⊆ ((K + t • L : ConvexBody E) : Set E) := fun y hy ↦
      ⟨y, hy, 0, ⟨0, interior_subset h0L, smul_zero t⟩, add_zero y⟩
    rw [← MeasureTheory.measureReal_sdiff (h₁ := (K + t • L).isCompact.measure_lt_top.ne)
      hK_sub K.isCompact.measurableSet, Measure.real]
    have hl := collar_lintegral_le_volume_sdiff hn hK hL h0K h0L ht
    rw [← hl_eq, ← ofReal_integral_eq_lintegral_ofReal hψ_int (ae_of_all _ hψ_nonneg)] at hl
    have hfin : volume (((K + t • L : ConvexBody E) : Set E) \ (K : Set E)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (K + t • L).isCompact.measure_lt_top).ne
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr hl
      |> (ENNReal.toReal_ofReal (integral_nonneg hψ_nonneg) ▸ ·)
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hψ_int, finrank_euclideanSpace_fin] at hreal_le
  let I_sph (s : ℝ) : ℝ :=
    ∫ u : S, L.innerSupportFun (u : E) *
      LinearMap.det (tangentialHessian K.innerSupportFun (u : E) +
        s • tangentialHessian L.innerSupportFun (u : E)) ∂(volume : Measure E).toSphere
  have hrad_eq :
      (∫ r in Ioo (0 : ℝ) (1 + t),
        r ^ (n - 1) • ∫ u : S, collarIntegrand K L (r • (u : E)) ∂(volume : Measure E).toSphere) =
      ∫ s in Ioo (0 : ℝ) t, I_sph s := by
    have hinner (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (1 + t)) :
        r ^ (n - 1) • (∫ u : S, collarIntegrand K L (r • (u : E)) ∂(volume : Measure E).toSphere) =
          if 1 < r then I_sph (r - 1) else 0 := by
      by_cases hr1 : 1 < r
      · simp only [hr1, ↓reduceIte]; rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have hru_norm : ‖r • (u : E)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere u, mul_one]
        have hmemU : r • (u : E) ∈ U := by change 1 < ‖r • (u : E)‖; rwa [hru_norm]
        have hunit_ru : ‖r • (u : E)‖⁻¹ • (r • (u : E)) = (u : E) := by
          rw [hru_norm, inv_smul_smul₀ hr.1.ne']
        change r ^ (n - 1) * U.indicator g (r • (u : E)) = _
        rw [Set.indicator_of_mem hmemU]
        dsimp only [g]
        rw [hunit_ru, hru_norm, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hr.1.ne', one_pow, one_mul]
      · simp only [hr1, ↓reduceIte]
        have hzero : (∫ u : S, collarIntegrand K L (r • (u : E))
            ∂(volume : Measure E).toSphere) = 0 := by
          rw [show (fun u : S ↦ collarIntegrand K L (r • (u : E))) = fun _ ↦ (0 : ℝ) from
            funext fun u ↦ by
              have hnotU : r • (u : E) ∉ U := by
                change ¬(1 < ‖r • (u : E)‖)
                rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere u, mul_one]
                exact hr1
              exact Set.indicator_of_notMem hnotU _]
          exact integral_zero _ _
        rw [hzero, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo (g := (Ioi (1 : ℝ)).indicator fun r ↦ I_sph (r - 1))
      fun r hr ↦ by rw [hinner r hr]; by_cases hr1 : 1 < r <;> simp [Set.indicator, hr1],
      setIntegral_indicator measurableSet_Ioi,
      show Ioo (0 : ℝ) (1 + t) ∩ Ioi 1 = Ioo 1 (1 + t) by
        ext r; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      show (∫ r in (1 : ℝ)..(1 + t), I_sph (r - 1)) = ∫ s in (0 : ℝ)..t, I_sph s by
        simp [sub_eq_add_neg],
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  rwa [hrad_eq] at hreal_le

private lemma continuous_det_tangentialHessian {n : ℕ} (hn : 1 ≤ n)
    {M : ConvexBody (EuclideanSpace ℝ (Fin n))} (hM : M.IsC2Plus) :
    Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      LinearMap.det (tangentialHessian M.innerSupportFun (u : EuclideanSpace ℝ (Fin n))) := by
  simpa [LinearMap.mixedDiscriminant_const] using
    continuous_mixedDiscriminant_tangentialHessian hn (F := fun _ ↦ M.innerSupportFun)
      (fun _ ↦ (isC2Plus_iff.mp hM).1)
      (fun _ x c hc ↦ M.innerSupportFun_smul_of_nonneg x hc)

private lemma inner_mixedDiscriminant_integral_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (w : EuclideanSpace ℝ (Fin n))
    {T_body : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hT : ∀ k, (T_body k).IsC2Plus) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪w, (u : EuclideanSpace ℝ (Fin n))⟫ *
        LinearMap.mixedDiscriminant
          (fun j ↦ tangentialHessian
            (T_body (finCongr (finrank_orth_span_sphere (by omega) u) j)).innerSupportFun
            (u : EuclideanSpace ℝ (Fin n)))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  let σ : Measure S := (volume : Measure E).toSphere
  have hn1 : 1 ≤ n := by omega
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hdet_zero {M : ConvexBody E} (hM : M.IsC2Plus) :
      ∫ u : S, ⟪w, (u : E)⟫ * LinearMap.det (tangentialHessian M.innerSupportFun (u : E)) ∂σ =
        0 := by
    have hM_diff : ContDiffOn ℝ 2 M.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hM).1
    have hv1 := (hM.vadd w).volume_real_eq_integral hn1
    have hv0 := hM.volume_real_eq_integral hn1
    have hvol_eq : (volume : Measure E).real ((w +ᵥ M : ConvexBody E) : Set E) =
        (volume : Measure E).real (M : Set E) := by
      rw [coe_vadd, Measure.real, Measure.real, measure_vadd]
    rw [hvol_eq, hv0] at hv1
    have heq := mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))) hv1.symm
    have hcontD := continuous_det_tangentialHessian hn1 hM
    have hint_w : Integrable (fun u : S ↦
        ⟪w, (u : E)⟫ * LinearMap.det (tangentialHessian M.innerSupportFun (u : E))) σ :=
      ((continuous_const.inner continuous_subtype_val).mul hcontD).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_M : Integrable (fun u : S ↦
        M.innerSupportFun (u : E) *
          LinearMap.det (tangentialHessian M.innerSupportFun (u : E))) σ :=
      ((hM_diff.continuousOn.comp_continuous continuous_subtype_val sphere_val_ne_zero).mul
        hcontD).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrew : (fun u : S ↦ (w +ᵥ M).innerSupportFun (u : E) *
          LinearMap.det (tangentialHessian (w +ᵥ M).innerSupportFun (u : E))) =
        fun u : S ↦ ⟪w, (u : E)⟫ * LinearMap.det (tangentialHessian M.innerSupportFun (u : E)) +
          M.innerSupportFun (u : E) *
            LinearMap.det (tangentialHessian M.innerSupportFun (u : E)) :=
      funext fun u ↦ by
        rw [innerSupportFun_vadd, tangentialHessian_vadd hM_diff w (sphere_val_ne_zero u), add_mul]
    rw [hrew, integral_add hint_w hint_M] at heq
    linarith
  have hpol (u : S) :
      LinearMap.mixedDiscriminant
          (fun j ↦ tangentialHessian
            (T_body (finCongr (finrank_orth_span_sphere hn1 u) j)).innerSupportFun (u : E)) =
        (1 / ((n - 1).factorial : ℝ)) *
          ∑ I : Finset (Fin (n - 1)), (-1 : ℝ) ^ ((n - 1) - I.card) *
            LinearMap.det (∑ k ∈ I, tangentialHessian (T_body k).innerSupportFun (u : E)) := by
    have hgen : ∀ (m : ℕ) (hm' : Module.finrank ℝ (ℝ ∙ (u : E))ᗮ = m)
        (A : Fin m → (ℝ ∙ (u : E))ᗮ →ₗ[ℝ] (ℝ ∙ (u : E))ᗮ),
        LinearMap.mixedDiscriminant (fun j ↦ A (finCongr hm' j)) =
          (1 / (m.factorial : ℝ)) *
            ∑ I : Finset (Fin m), (-1 : ℝ) ^ (m - I.card) * LinearMap.det (∑ k ∈ I, A k) := by
      rintro m rfl _; rfl
    exact hgen (n - 1) (finrank_orth_span_sphere hn1 u)
      (fun k ↦ tangentialHessian (T_body k).innerSupportFun (u : E))
  have hpoint (u : S) :
      ⟪w, (u : E)⟫ * LinearMap.mixedDiscriminant
          (fun j ↦ tangentialHessian
            (T_body (finCongr (finrank_orth_span_sphere hn1 u) j)).innerSupportFun (u : E)) =
        (1 / ((n - 1).factorial : ℝ)) *
          ∑ I : Finset (Fin (n - 1)), (-1 : ℝ) ^ ((n - 1) - I.card) *
            (⟪w, (u : E)⟫ *
              LinearMap.det (∑ k ∈ I, tangentialHessian (T_body k).innerSupportFun (u : E))) := by
    rw [hpol u, mul_left_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun I _ ↦ by ring)
  have hdet_empty (u : S) :
      LinearMap.det (∑ k ∈ (∅ : Finset (Fin (n - 1))),
        tangentialHessian (T_body k).innerSupportFun (u : E)) = 0 := by
    rw [Finset.sum_empty, show (0 : (ℝ ∙ (u : E))ᗮ →ₗ[ℝ] (ℝ ∙ (u : E))ᗮ) = (0 : ℝ) • LinearMap.id
      by simp, LinearMap.det_smul, finrank_orth_span_sphere hn1 u, zero_pow (by omega), zero_mul]
  simp_rw [hpoint]; rw [integral_const_mul]
  have hint_I (I : Finset (Fin (n - 1))) :
      Integrable (fun u : S ↦ (-1 : ℝ) ^ ((n - 1) - I.card) *
        (⟪w, (u : E)⟫ *
          LinearMap.det (∑ k ∈ I, tangentialHessian (T_body k).innerSupportFun (u : E)))) σ := by
    by_cases hI : I.Nonempty
    · have hMc2 : (∑ k ∈ I, T_body k).IsC2Plus := isC2Plus_finset_sum_pos hI fun k _ ↦ hT k
      have heq_det (u : S) :
          LinearMap.det (∑ k ∈ I, tangentialHessian (T_body k).innerSupportFun (u : E)) =
            LinearMap.det (tangentialHessian (∑ k ∈ I, T_body k).innerSupportFun (u : E)) := by
        rw [tangentialHessian_finset_sum I (fun k _ ↦ (isC2Plus_iff.mp (hT k)).1)
          (sphere_val_ne_zero u),
          show (fun x ↦ ∑ k ∈ I, (T_body k).innerSupportFun x) =
            (∑ k ∈ I, T_body k).innerSupportFun from
            (funext fun x ↦ innerSupportFun_finset_sum I T_body x).symm]
      simp_rw [heq_det]
      exact (((continuous_const.inner continuous_subtype_val).mul
        (continuous_det_tangentialHessian hn1 hMc2)).const_mul
          _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
      simp_rw [hdet_empty, mul_zero]; exact integrable_zero _ _ _
  rw [MeasureTheory.integral_finsetSum _ fun I _ ↦ hint_I I]
  have hsum_zero : ∑ I : Finset (Fin (n - 1)),
      ∫ u : S, (-1 : ℝ) ^ ((n - 1) - I.card) *
        (⟪w, (u : E)⟫ *
          LinearMap.det (∑ k ∈ I, tangentialHessian (T_body k).innerSupportFun (u : E))) ∂σ =
      0 := by
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    rw [integral_const_mul]
    by_cases hI : I.Nonempty
    · have hMc2 : (∑ k ∈ I, T_body k).IsC2Plus := isC2Plus_finset_sum_pos hI fun k _ ↦ hT k
      have heq_det (u : S) :
          LinearMap.det (∑ k ∈ I, tangentialHessian (T_body k).innerSupportFun (u : E)) =
            LinearMap.det (tangentialHessian (∑ k ∈ I, T_body k).innerSupportFun (u : E)) := by
        rw [tangentialHessian_finset_sum I (fun k _ ↦ (isC2Plus_iff.mp (hT k)).1)
          (sphere_val_ne_zero u),
          show (fun x ↦ ∑ k ∈ I, (T_body k).innerSupportFun x) =
            (∑ k ∈ I, T_body k).innerSupportFun from
            (funext fun x ↦ innerSupportFun_finset_sum I T_body x).symm]
      simp_rw [heq_det]; rw [hdet_zero hMc2, mul_zero]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
      simp_rw [hdet_empty, mul_zero]; rw [integral_zero, mul_zero]
  rw [hsum_zero, mul_zero]

private def twoBodyTail {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun i ↦ if i.1 = 0 then K else if i.1 = 1 then L else K

/-- Translation invariance of `smoothMixedIntegral` in slot `0` (`n ≥ 2`, `C²_+` tail bodies). -/
theorem smoothMixedIntegral_vadd_first {n : ℕ} (hn : 2 ≤ n)
    (w : EuclideanSpace ℝ (Fin n)) {M : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {T : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hT : ∀ i : Fin n, i.1 ≠ 0 → (T i).IsC2Plus) :
    smoothMixedIntegral (by omega) (Function.update T ⟨0, by omega⟩ (w +ᵥ M)) =
      smoothMixedIntegral (by omega) (Function.update T ⟨0, by omega⟩ M) := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have hn1 : 1 ≤ n := by omega
  let T_body : Fin (n - 1) → ConvexBody E := fun k ↦ T ⟨k.1 + 1, by omega⟩
  have hT_c2 (k : Fin (n - 1)) : (T_body k).IsC2Plus := hT ⟨k.1 + 1, by omega⟩ (by simp)
  unfold smoothMixedIntegral; congr 1
  have htail (X : ConvexBody E) (u : S) (j : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ)) :
      Function.update T ⟨0, hn1⟩ X (tailIdx hn1 u j) =
        T_body (finCongr (finrank_orth_span_sphere hn1 u) j) := by
    rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this)]
    rfl
  have hrew (u : S) :
      (Function.update T ⟨0, hn1⟩ (w +ᵥ M) ⟨0, hn1⟩).innerSupportFun (u : E) *
          LinearMap.mixedDiscriminant (fun j ↦ tangentialHessian
            (Function.update T ⟨0, hn1⟩ (w +ᵥ M) (tailIdx hn1 u j)).innerSupportFun (u : E)) =
        ⟪w, (u : E)⟫ * LinearMap.mixedDiscriminant (fun j ↦ tangentialHessian
            (T_body (finCongr (finrank_orth_span_sphere hn1 u) j)).innerSupportFun (u : E)) +
          (Function.update T ⟨0, hn1⟩ M ⟨0, hn1⟩).innerSupportFun (u : E) *
            LinearMap.mixedDiscriminant (fun j ↦ tangentialHessian
              (Function.update T ⟨0, hn1⟩ M (tailIdx hn1 u j)).innerSupportFun (u : E)) := by
    simp_rw [Function.update_self, htail]
    rw [innerSupportFun_vadd, add_mul]
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont_md := continuous_mixedDiscriminant_tangentialHessian hn1
    (fun k ↦ (isC2Plus_iff.mp (hT_c2 k)).1)
    (fun k x c hc ↦ (T_body k).innerSupportFun_smul_of_nonneg x hc)
  have hint1 : Integrable (fun u : S ↦ ⟪w, (u : E)⟫ *
      LinearMap.mixedDiscriminant (fun j ↦ tangentialHessian
        (T_body (finCongr (finrank_orth_span_sphere hn1 u) j)).innerSupportFun (u : E)))
      (volume : Measure E).toSphere :=
    ((continuous_const.inner continuous_subtype_val).mul hcont_md).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 := integrable_smoothMixedIntegrand hn1 (K := Function.update T ⟨0, hn1⟩ M)
    fun i hi ↦ by
      rw [Function.update_of_ne (fun h ↦ hi (congrArg Fin.val h))]; exact hT i hi
  simp_rw [hrew]
  rw [integral_add hint1 hint2, inner_mixedDiscriminant_integral_eq_zero hn w hT_c2, zero_add]

private lemma sum_card_eq_one_fin_two {n : ℕ} (φ : (Fin n → Fin 2) → ℝ) :
    (∑ j ∈ (Finset.univ : Finset (Fin n → Fin 2)).filter
        (fun j ↦ (Finset.univ.filter (fun i ↦ j i = 1)).card = 1), φ j) =
      ∑ r : Fin n, φ (fun i ↦ if i = r then 1 else 0) := by
  refine (Finset.sum_bij (fun (r : Fin n) _ ↦ (fun i : Fin n ↦ if i = r then (1 : Fin 2) else 0))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    (fun r₁ _ r₂ _ h ↦ ?_)
    (fun j hj ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  · rw [show Finset.univ.filter (fun i : Fin n ↦ (if i = r then (1 : Fin 2) else 0) = 1) = {r} by
      ext i; simp]
    exact Finset.card_singleton r
  · by_contra hne
    have := congrFun h r₁; simp [hne] at this
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hj).2
    refine ⟨r, Finset.mem_univ r, funext fun i ↦ ?_⟩
    by_cases hir : i = r
    · subst hir
      have hm : i ∈ Finset.univ.filter (fun k ↦ j k = 1) := by rw [hr]; simp
      simpa using (Finset.mem_filter.mp hm).2.symm
    · simp only [hir, ↓reduceIte]
      have hnot : i ∉ Finset.univ.filter (fun k ↦ j k = 1) := by rw [hr]; simp [hir]
      have hne1 : j i ≠ 1 := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      cases hji : j i with
      | mk v hv =>
        rw [hji] at hne1
        have hv0 : v = 0 := by
          have : v ≠ 1 := fun hv1 ↦ hne1 (Fin.ext hv1)
          omega
        exact (Fin.ext hv0).symm

private lemma hasDerivAt_two_body_volume_poly {n : ℕ} (hn1 : 1 ≤ n)
    (F2 : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ j : Fin n → Fin 2,
        smoothMixedIntegral hn1 (F2 ∘ j) * ∏ i : Fin n, (if j i = 0 then (1 : ℝ) else t))
      (∑ j ∈ (Finset.univ : Finset (Fin n → Fin 2)).filter
          (fun j ↦ (Finset.univ.filter (fun i ↦ j i = 1)).card = 1),
        smoothMixedIntegral hn1 (F2 ∘ j)) 0 := by
  have hterm (j : Fin n → Fin 2) :
      HasDerivAt (fun t : ℝ ↦ smoothMixedIntegral hn1 (F2 ∘ j) *
          ∏ i : Fin n, (if j i = 0 then (1 : ℝ) else t))
        (if (Finset.univ.filter (fun i ↦ j i = 1)).card = 1 then
          smoothMixedIntegral hn1 (F2 ∘ j) else 0) 0 := by
    let c := (Finset.univ.filter (fun i : Fin n ↦ j i = 1)).card
    have hprod_eq (t : ℝ) : (∏ i : Fin n, (if j i = 0 then (1 : ℝ) else t)) = t ^ c := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ j i = 1)]
      have hp1 : (∏ i ∈ Finset.univ.filter (fun i ↦ j i = 1),
          (if j i = 0 then (1 : ℝ) else t)) = ∏ _i ∈ Finset.univ.filter (fun i ↦ j i = 1), t :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      have hp2 : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬j i = 1),
          (if j i = 0 then (1 : ℝ) else t)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hne := (Finset.mem_filter.mp hi).2
          cases hji : j i with
          | mk v hv =>
            rw [hji] at hne
            have hv0 : (⟨v, hv⟩ : Fin 2) = 0 := Fin.ext (by
              have : v ≠ 1 := fun hv1 ↦ hne (Fin.ext hv1)
              omega)
            simp [hv0]
      rw [hp1, hp2, mul_one, Finset.prod_const]
    simp_rw [hprod_eq]
    rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
    · simp only [c] at hc0 ⊢
      rw [hc0]; simp only [pow_zero, mul_one, Nat.zero_ne_one, ↓reduceIte]
      exact hasDerivAt_const 0 _
    · by_cases hc1 : c = 1
      · simp only [c] at hc1 ⊢
        rw [hc1]; simp only [pow_one, ↓reduceIte]
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (smoothMixedIntegral hn1 (F2 ∘ j))
      · have hc2 : 2 ≤ c := by omega
        simp only [c] at hc1 hc2 ⊢
        simp only [hc1, ↓reduceIte]
        have hd := (hasDerivAt_pow c (0 : ℝ)).const_mul (smoothMixedIntegral hn1 (F2 ∘ j))
        rwa [zero_pow (by omega : c - 1 ≠ 0), mul_zero, mul_zero] at hd
  rw [Finset.sum_filter]
  exact HasDerivAt.fun_sum fun j _ ↦ hterm j

/-- **Two-body collar inequality for `smoothMixedIntegral`** (`n ≥ 2`, `0 ∈ interior`):
differentiating the collar volume lower bound at `t = 0⁺` shows that replacing slot `0` of the
all-`K` tuple by `L` is bounded above by replacing slot `1` by `L`. -/
theorem smoothMixedIntegral_two_body_le_of_zero_mem_interior {n : ℕ} (hn : 2 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) (hL : L.IsC2Plus)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    smoothMixedIntegral (by omega) (Function.update (fun _ ↦ K) ⟨0, by omega⟩ L) ≤
      smoothMixedIntegral (by omega)
        (fun i ↦ if i.1 = 0 then K else if i.1 = 1 then L else K) := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have hn1 : 1 ≤ n := by omega
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let F2 : Fin 2 → ConvexBody E := fun r ↦ if r = 0 then K else L
  have hF2_c2 (r : Fin 2) : (F2 r).IsC2Plus := by dsimp [F2]; split_ifs; exacts [hK, hL]
  let I_sph (s : ℝ) : ℝ :=
    ∫ u : S, L.innerSupportFun (u : E) *
      LinearMap.det (tangentialHessian K.innerSupportFun (u : E) +
        s • tangentialHessian L.innerSupportFun (u : E)) ∂(volume : Measure E).toSphere
  have hI_poly (s : ℝ) :
      I_sph s = ∑ j : Fin (n - 1) → Fin 2,
        (∫ u : S, L.innerSupportFun (u : E) *
          LinearMap.mixedDiscriminant (fun i ↦ tangentialHessian
            (F2 (j (finCongr (finrank_orth_span_sphere hn1 u) i))).innerSupportFun (u : E))
          ∂(volume : Measure E).toSphere) *
          ∏ k : Fin (n - 1), (if j k = 0 then (1 : ℝ) else s) := by
    have hpt (u : S) : L.innerSupportFun (u : E) *
          LinearMap.det (tangentialHessian K.innerSupportFun (u : E) +
            s • tangentialHessian L.innerSupportFun (u : E)) =
        ∑ j : Fin (n - 1) → Fin 2,
          (L.innerSupportFun (u : E) *
            LinearMap.mixedDiscriminant (fun i ↦ tangentialHessian
              (F2 (j (finCongr (finrank_orth_span_sphere hn1 u) i))).innerSupportFun (u : E))) *
            ∏ k : Fin (n - 1), (if j k = 0 then (1 : ℝ) else s) := by
      have hsum : tangentialHessian K.innerSupportFun (u : E) +
            s • tangentialHessian L.innerSupportFun (u : E) =
          ∑ r : Fin 2, (if r = 0 then (1 : ℝ) else s) •
            tangentialHessian (F2 r).innerSupportFun (u : E) := by
        rw [Fin.sum_univ_two]; simp [F2]
      rw [hsum, det_sum_smul_eq_sum_linearMap_mixedDiscriminant (finrank_orth_span_sphere hn1 u),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [I_sph]; simp_rw [hpt]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ by
      refine (((isC2Plus_iff.mp hL).1.continuousOn.comp_continuous continuous_subtype_val
        sphere_val_ne_zero).mul (continuous_mixedDiscriminant_tangentialHessian hn1
          (fun k ↦ (isC2Plus_iff.mp (hF2_c2 (j k))).1)
          (fun k x c hc ↦ (F2 (j k)).innerSupportFun_smul_of_nonneg x hc))
        |>.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  have hI_cont : Continuous I_sph := by
    rw [funext hI_poly]
    have hfac (j : Fin (n - 1) → Fin 2) (k : Fin (n - 1)) :
        Continuous fun s : ℝ ↦ if j k = 0 then (1 : ℝ) else s := by
      by_cases h : j k = 0
      · simp only [h, ↓reduceIte]; exact continuous_const
      · simp only [h, ↓reduceIte]; exact continuous_id'
    fun_prop
  have hLHS_deriv : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, I_sph s) (I_sph 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 0)
      hI_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hI_cont.continuousAt
  let V_fun (t : ℝ) : ℝ :=
    ∑ j : Fin n → Fin 2, smoothMixedIntegral hn1 (F2 ∘ j) *
      ∏ i : Fin n, (if j i = 0 then (1 : ℝ) else t)
  have hle_deriv : I_sph 0 ≤
      ∑ j ∈ (Finset.univ : Finset (Fin n → Fin 2)).filter
          (fun j ↦ (Finset.univ.filter (fun i ↦ j i = 1)).card = 1),
        smoothMixedIntegral hn1 (F2 ∘ j) := by
    refine le_of_tendsto_of_tendsto hLHS_deriv.tendsto_slope_zero_right
      (hasDerivAt_two_body_volume_poly hn1 F2).tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    have hV0 : V_fun 0 = (volume : Measure E).real (K : Set E) := by
      have hvol0 := volume_sum_smul_isC2Plus_nonneg hn1 F2 hF2_c2
        (fun r ↦ if r = 0 then (1 : ℝ) else 0) (fun r ↦ by split_ifs <;> norm_num)
      have hK_eq : (∑ r : Fin 2, (if r = 0 then (1 : ℝ) else 0) • F2 r) = K := by
        rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero, F2]
        apply SetLike.coe_injective
        rw [coe_add, coe_smul, coe_smul, one_smul, Set.zero_smul_set L.nonempty, ← coe_zero,
          ← coe_add, add_zero]
      rw [hK_eq] at hvol0; exact hvol0.symm
    have hVt : V_fun t = (volume : Measure E).real (((K + t • L : ConvexBody E) : Set E)) := by
      have hvolt := volume_sum_smul_isC2Plus_nonneg hn1 F2 hF2_c2
        (fun r ↦ if r = 0 then (1 : ℝ) else t) (fun r ↦ by split_ifs <;> linarith)
      have hKL_eq : (∑ r : Fin 2, (if r = 0 then (1 : ℝ) else t) • F2 r) = K + t • L := by
        rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero, F2]
        congr 1; exact SetLike.coe_injective (by rw [coe_smul, one_smul])
      rw [hKL_eq] at hvolt; exact hvolt.symm
    change ∫ s in Ioo 0 t, I_sph s ≤ V_fun t - V_fun 0
    rw [hVt, hV0]
    exact collar_integral_le_volume_diff hn1 hK hL h0K h0L ht
  have hI0 : I_sph 0 = (n : ℝ) *
      smoothMixedIntegral hn1 (Function.update (fun _ ↦ K) ⟨0, hn1⟩ L) := by
    dsimp only [I_sph, smoothMixedIntegral]
    rw [← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have htail (j : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ)) :
        Function.update (fun _ : Fin n ↦ K) ⟨0, hn1⟩ L (tailIdx hn1 u j) = K :=
      Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this) _ _
    simp_rw [Function.update_self, htail]
    rw [zero_smul, add_zero, LinearMap.mixedDiscriminant_const]
  have hsum_eval :
      (∑ j ∈ (Finset.univ : Finset (Fin n → Fin 2)).filter
          (fun j ↦ (Finset.univ.filter (fun i ↦ j i = 1)).card = 1),
        smoothMixedIntegral hn1 (F2 ∘ j)) =
      smoothMixedIntegral hn1 (Function.update (fun _ ↦ K) ⟨0, hn1⟩ L) +
        ((n : ℝ) - 1) * smoothMixedIntegral hn1 (twoBodyTail K L) := by
    rw [sum_card_eq_one_fin_two,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))]
    refine congrArg₂ (· + ·) ?_ ?_
    · congr 1; funext i
      by_cases hi : i = ⟨0, hn1⟩
      · subst hi; simp [F2]
      · rw [Function.update_of_ne hi]; simp [F2, hi]
    · have herase_eq : ∀ r ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn1⟩,
          smoothMixedIntegral hn1 (F2 ∘ fun i ↦ if i = r then 1 else 0) =
            smoothMixedIntegral hn1 (twoBodyTail K L) := by
        intro r hr
        have hr_ne : r ≠ ⟨0, hn1⟩ := Finset.ne_of_mem_erase hr
        have hr_val_ne : r.1 ≠ 0 := fun h ↦ hr_ne (Fin.ext h)
        unfold smoothMixedIntegral; congr 1
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have h0_eq : (F2 ∘ fun i : Fin n ↦ if i = r then (1 : Fin 2) else 0) ⟨0, hn1⟩ =
            twoBodyTail K L ⟨0, hn1⟩ := by simp [F2, twoBodyTail, Ne.symm hr_ne]
        dsimp only
        rw [h0_eq]
        refine congrArg₂ (· * ·) rfl ?_
        let m_orth := Module.finrank ℝ (ℝ ∙ (u : E))ᗮ
        let e_orth := finCongr (finrank_orth_span_sphere hn1 u)
        let σ_orth : Equiv.Perm (Fin m_orth) :=
          e_orth.trans ((Equiv.swap (⟨0, by omega⟩ : Fin (n - 1)) ⟨r.1 - 1, by omega⟩).trans
            e_orth.symm)
        rw [← LinearMap.mixedDiscriminant_comp_perm _ σ_orth]
        congr 1; funext j
        rw [Function.comp_apply]
        refine congrArg (fun B : ConvexBody E ↦ tangentialHessian B.innerSupportFun (u : E)) ?_
        let sw : Equiv.Perm (Fin (n - 1)) := Equiv.swap ⟨0, by omega⟩ ⟨r.1 - 1, by omega⟩
        set k : Fin (n - 1) := e_orth j
        have he_σ : e_orth (σ_orth j) = sw k := by
          change e_orth (e_orth.symm (sw k)) = sw k
          exact e_orth.apply_symm_apply (sw k)
        have hval_σ : (tailIdx hn1 u (σ_orth j)).1 = (sw k).1 + 1 := by
          rw [val_tailIdx]; exact congrArg (· + 1) (congrArg Fin.val he_σ)
        have hval_j : (tailIdx hn1 u j).1 = k.1 + 1 := val_tailIdx hn1 u j
        by_cases hk0 : k = ⟨0, by omega⟩
        · have hsw : sw k = ⟨r.1 - 1, by omega⟩ := by rw [hk0]; exact Equiv.swap_apply_left _ _
          have h1 : tailIdx hn1 u (σ_orth j) = r := Fin.ext (by rw [hval_σ, hsw]; dsimp; omega)
          have h2 : (tailIdx hn1 u j).1 = 1 := by rw [hval_j, hk0]
          rw [Function.comp_apply, h1]
          simp only [F2, twoBodyTail, h2, ↓reduceIte, one_ne_zero]
        · by_cases hkr : k = ⟨r.1 - 1, by omega⟩
          · have hr1_ne : (⟨r.1 - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨0, by omega⟩ :=
              fun h ↦ hk0 (hkr.trans h)
            have hsw : sw k = ⟨0, by omega⟩ := by rw [hkr]; exact Equiv.swap_apply_right _ _
            have hne_r : tailIdx hn1 u (σ_orth j) ≠ r := fun h ↦ hr1_ne (Fin.ext (by
              have := congrArg Fin.val h; rw [hval_σ, hsw] at this; dsimp at this ⊢; omega))
            have h2_0 : (tailIdx hn1 u j).1 ≠ 0 := by rw [hval_j]; omega
            have h2_1 : (tailIdx hn1 u j).1 ≠ 1 := fun h ↦ hr1_ne (Fin.ext (by
              rw [hval_j, hkr] at h; dsimp at h ⊢; omega))
            rw [Function.comp_apply]
            simp only [F2, hne_r, ↓reduceIte, twoBodyTail, h2_0, h2_1]
          · have hsw : sw k = k := Equiv.swap_apply_of_ne_of_ne hk0 hkr
            have hne_r : tailIdx hn1 u (σ_orth j) ≠ r := fun h ↦ hkr (Fin.ext (by
              have := congrArg Fin.val h; rw [hval_σ, hsw] at this; dsimp at this ⊢; omega))
            have h2_0 : (tailIdx hn1 u j).1 ≠ 0 := by rw [hval_j]; omega
            have h2_1 : (tailIdx hn1 u j).1 ≠ 1 := fun h ↦ hk0 (Fin.ext (by
              rw [hval_j] at h; dsimp; omega))
            rw [Function.comp_apply]
            simp only [F2, hne_r, ↓reduceIte, twoBodyTail, h2_0, h2_1]
      rw [Finset.sum_congr rfl herase_eq, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
  rw [hI0, hsum_eval] at hle_deriv
  have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  change _ ≤ smoothMixedIntegral hn1 (twoBodyTail K L)
  nlinarith

end SmoothIntegral

end ConvexBody
