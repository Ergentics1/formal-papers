module

public import PaperLib.Analysis.FredholmDeterminant.Carleman
public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
public import PaperLib.Analysis.OperatorIdeal.WeakTraceClass

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.SingularValues.Planar
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Lidskii Singular-Value Bounds, Power Schatten Decay, and Weyl's Inequality

Building on entireness of $z \mapsto \det(I - z A)$ (re-exported from
`PaperLib.Analysis.FredholmDeterminant.Carleman`), this module establishes Lidskii's
singular-value bounds for Fredholm determinants and resolvents, Ky Fan power bounds for
singular values, counting functions, and Schatten membership, Weyl's multiplicative eigenvalue
inequality (both the upper-triangular compression form and the distinct-eigenvalue form)
with Gohberg--Krein's eigenvalue-decay corollary, and concrete non-vacuity and sharpness witnesses
on `EuclideanSpace ℂ (Fin 2)` and `ℓ²(ℕ, ℂ)`.

## Main declarations

- Re-exported from `PaperLib.Analysis.FredholmDeterminant.Carleman`:
  `ContinuousLinearMap.differentiable_fredholmDet_neg_smul`.
- `ContinuousLinearMap.multipliable_one_add_mul_singularValue`: convergence of
  $\prod_{n=0}^{\infty} (1 + r\, a_n(A))$ for $r \in \mathbb{R}$ and trace-class `A`.
- `ContinuousLinearMap.norm_fredholmDet_neg_smul_le_tprod`: Lidskii's determinant bound
  $\|\det(I - z A)\| \le \prod_{n=0}^{\infty} (1 + \|z\|\, a_n(A))$.
- `ContinuousLinearMap.norm_fredholmDet_mul_inv_le_tprod`: Lidskii's resolvent bound
  $\|\det(I - z A)\|\, \|(I - z A)^{-1}\| \le \prod_{n=0}^{\infty} (1 + \|z\|\, a_n(A))$.
- `ContinuousLinearMap.singularValue_pow_mul_le`,
  `ContinuousLinearMap.singularValueCount_pow_le`,
  `ContinuousLinearMap.memSchatten_pow_of_memSchatten`,
  `ContinuousLinearMap.nuclearENorm_pow_lt_top_of_memSchatten`: Ky Fan power bounds for
  approximation numbers, counting functions, and quasi-Schatten ideals.
- `ContinuousLinearMap.prod_norm_diag_le_prod_singularValue`,
  `ContinuousLinearMap.prod_eigenvalue_le_prod_singularValue`,
  `ContinuousLinearMap.isLittleO_eigenvalue_of_isLittleO_singularValue`: Weyl's multiplicative
  inequality and algebraic eigenvalue decay from singular-value decay.
- `ContinuousLinearMap.exists_fin2_eigenvalue_eq_singularValue_fredholmDet_bound`,
  `ContinuousLinearMap.exists_infiniteRank_schatten_two_pow_nuclear_and_fredholmDet_bound`:
  concrete witnesses on `EuclideanSpace ℂ (Fin 2)` and `ℓ²(ℕ, ℂ)`.
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix ComplexOrder lp

namespace ContinuousLinearMap

/-! ### Singular-value infinite products -/

section InfiniteProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_det_linearMap_eq_prod_singularValue {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (M : W →L[ℂ] W) :
    ‖LinearMap.det M.toLinearMap‖ =
      ∏ i : Fin (Module.finrank ℂ W), (M.singularValue i : ℝ) := by
  have h1 : (M.toLinearMap).normDet = ‖LinearMap.det M.toLinearMap‖ :=
    LinearMap.normDet_eq_norm_det M.toLinearMap
  have h2 : (M.toLinearMap).normDet =
      ∏ i ∈ Finset.range (Module.finrank ℂ W), M.toLinearMap.singularValues i :=
    LinearMap.normDet_eq_prod_singularValues M.toLinearMap
  rw [← h1, h2, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ (M.singularValue_eq_linearMap_singularValues i).symm

private lemma prod_one_add_mul_singularValue_le_tprod {A : H →L[ℂ] H} {r : ℝ}
    (hmult : Multipliable (fun n : ℕ ↦ (1 : ℝ) + r * (A.singularValue n : ℝ)))
    (hr : 0 ≤ r) (d : ℕ) :
    ∏ i ∈ Finset.range d, (1 + r * (A.singularValue i : ℝ)) ≤
      ∏' n : ℕ, (1 + r * (A.singularValue n : ℝ)) :=
  hmult.prod_le_tprod_of_nonneg
    (fun n _ ↦ by linarith [mul_nonneg hr (A.singularValue n).coe_nonneg])
    (fun n _ ↦ by linarith [mul_nonneg hr (A.singularValue n).coe_nonneg])

/-- **Convergence of the singular-value Weierstrass product.** If `A : H →L[ℂ] H` is trace-class
and `r : ℝ`, then `fun n ↦ 1 + r * (A.singularValue n : ℝ)` is multipliable. -/
theorem multipliable_one_add_mul_singularValue {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (r : ℝ) :
    Multipliable (fun n : ℕ ↦ (1 : ℝ) + r * (A.singularValue n : ℝ)) := by
  have hs : Summable A.singularValue := A.nuclearENorm_ne_top_iff_summable.1 hA.ne
  exact Real.multipliable_one_add_of_summable ((NNReal.summable_coe.2 hs).const_smul r)

private lemma singularValue_one_sub_smul_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (z : ℂ) (F : W →L[ℂ] W) (i : ℕ) :
    ((1 - z • F).singularValue i : ℝ) ≤ 1 + ‖z‖ * (F.singularValue i : ℝ) := by
  have h1 : (1 - z • F).singularValue i ≤ ((-z) • F).singularValue i + ‖(1 : W →L[ℂ] W)‖₊ := by
    rw [show 1 - z • F = (-z) • F + 1 by ext x; simp [sub_eq_add_neg, add_comm]]
    exact ((-z) • F).singularValue_add_le 1 i
  have h1_coe : ((1 - z • F).singularValue i : ℝ) ≤
      ((-z) • F).singularValue i + ‖(1 : W →L[ℂ] W)‖ := by
    exact_mod_cast h1
  have hnorm1 : ‖(1 : W →L[ℂ] W)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hsmul : (((-z) • F).singularValue i : ℝ) = ‖z‖ * (F.singularValue i : ℝ) := by
    rw [singularValue_smul, NNReal.coe_mul, coe_nnNorm, norm_neg]
  linarith

/-- **Lidskii's determinant singular-value bound.** For every trace-class operator `A : H →L[ℂ] H`
on a complex Hilbert space and every `z : ℂ`,
`‖((-z) • A).hilbertFredholmDet‖ ≤ ∏' n : ℕ, (1 + ‖z‖ * (A.singularValue n : ℝ))`. -/
theorem norm_fredholmDet_neg_smul_le_tprod [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (z : ℂ) :
    ‖((-z) • A).hilbertFredholmDet‖ ≤ ∏' n : ℕ, (1 + ‖z‖ * (A.singularValue n : ℝ)) := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  let W : Finset ι → Submodule ℂ H := fun S ↦ Submodule.span ℂ (b '' (S : Set ι))
  let P : Finset ι → (H →L[ℂ] H) := fun S ↦ (W S).starProjection
  have hneg_tc : ((-z) • A).nuclearENorm < ∞ := by
    rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA
  have hPS_tc (S : Finset ι) : (P S ∘L ((-z) • A) ∘L P S).nuclearENorm < ∞ :=
    (nuclearENorm_comp_comp_le (P S) ((-z) • A) (P S)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hneg_tc) eNorm_lt_top)
  have hlim_toReal :
      Tendsto (fun S : Finset ι ↦ (P S ∘L ((-z) • A) ∘L P S - (-z) • A).nuclearENorm.toReal)
        atTop (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_nuclearENorm_starProjection_comp_starProjection_sub b hneg_tc)
    rwa [ENNReal.toReal_zero] at hc
  have hdet_lim := (tendsto_fredholmDet_of_tendsto_nuclearENorm hneg_tc
    (Eventually.of_forall hPS_tc) hlim_toReal).norm
  have hmult := multipliable_one_add_mul_singularValue hA ‖z‖
  refine le_of_tendsto hdet_lim (Eventually.of_forall fun S ↦ ?_)
  have : FiniteDimensional ℂ (W S) := FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image b)
  let F_W : W S →L[ℂ] W S := (W S).orthogonalProjectionOnto ∘L A ∘L (W S).subtypeL
  have hrange : LinearMap.range (P S ∘L ((-z) • A) ∘L P S).toLinearMap ≤ W S := by
    rintro _ ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem (W S) _
  have hdet_eq : (P S ∘L ((-z) • A) ∘L P S).hilbertFredholmDet =
      LinearMap.det (1 - (z • F_W).toLinearMap) := by
    rw [fredholmDet_eq_det_restrict hrange]
    congr 1; apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    have hPx : P S x = x := Submodule.starProjection_eq_self_iff.2 hx
    change x + P S (((-z) • A) (P S x)) = x - z • (W S).starProjection (A x)
    rw [hPx, smul_apply, neg_smul, map_neg, map_smul, sub_eq_add_neg]
  rw [hdet_eq, show (1 - (z • F_W).toLinearMap) = (1 - z • F_W).toLinearMap from rfl,
    norm_det_linearMap_eq_prod_singularValue (1 - z • F_W)]
  have hprod_le : ∏ i : Fin (Module.finrank ℂ (W S)), ((1 - z • F_W).singularValue i : ℝ) ≤
      ∏ i ∈ Finset.range (Module.finrank ℂ (W S)), (1 + ‖z‖ * (A.singularValue i : ℝ)) := by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ ((1 - z • F_W).singularValue i : ℝ))]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ NNReal.coe_nonneg _) fun i _ ↦ ?_
    have h1 := singularValue_one_sub_smul_le z F_W i
    have h2 : (F_W.singularValue i : ℝ) ≤ (A.singularValue i : ℝ) := by
      exact_mod_cast singularValue_orthogonalProjectionOnto_comp_comp_subtypeL_le
        (W S) (W S) A i
    nlinarith [norm_nonneg z]
  exact hprod_le.trans (prod_one_add_mul_singularValue_le_tprod hmult (norm_nonneg z) _)

end InfiniteProduct

/-! ### Lidskii's resolvent singular-value bound -/

section ResolventBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_ringInverse_eq_max_finSubmodule {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] [W.HasOrthogonalProjection] [CompleteSpace H]
    (M : W →L[ℂ] W) (T : H →L[ℂ] H)
    (hTW : ∀ x : W, T x.1 = (M x : H))
    (hTWperp : ∀ y : H, y ∈ Wᗮ → T y = y)
    (huT : IsUnit T) :
    IsUnit M ∧ ‖Ring.inverse T‖ ≤ max ‖Ring.inverse M‖ 1 := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have hbijT := ContinuousLinearMap.isUnit_iff_bijective.1 huT
  have hM_inj : Function.Injective M := fun x y hxy ↦ Subtype.ext <|
    hbijT.1 (by rw [hTW x, hTW y, hxy])
  have hM_mem_range (y : W) : ∃ x : W, M x = y := by
    obtain ⟨v, hv⟩ := hbijT.2 y.1
    let xW : W := W.orthogonalProjectionOnto v
    let xP : H := Wᗮ.starProjection v
    have hv_split : v = (xW : H) + xP := by
      change v = W.starProjection v + Wᗮ.starProjection v
      exact (W.starProjection_add_starProjection_orthogonal v).symm
    have hxP_mem : xP ∈ Wᗮ := Submodule.starProjection_apply_mem Wᗮ v
    have hTv : T v = (M xW : H) + xP := by
      rw [hv_split, map_add, hTW xW, hTWperp xP hxP_mem]
    have hy_sub : (y : H) - (M xW : H) = xP := by rw [← hv, hTv]; abel
    have hxP_in_W : xP ∈ W := hy_sub ▸ W.sub_mem y.2 (M xW).2
    have hxP0 : xP = 0 := (Submodule.disjoint_def.1 W.orthogonal_disjoint) xP hxP_in_W hxP_mem
    refine ⟨xW, Subtype.ext ?_⟩
    have : (M xW : H) - (y : H) = -xP := by rw [← hy_sub]; abel
    rw [← sub_eq_zero, this, hxP0, neg_zero]
  have huM : IsUnit M := ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hM_inj, hM_mem_range⟩
  have hTinv_W (y : W) : Ring.inverse T (y : H) = (Ring.inverse M y : H) := by
    have h1 : T ((Ring.inverse M y : H)) = (y : H) := by
      rw [hTW, ContinuousLinearMap.apply_ringInverse_apply huM]
    calc Ring.inverse T (y : H)
        = Ring.inverse T (T (Ring.inverse M y : H)) := by rw [h1]
      _ = (Ring.inverse M y : H) := ContinuousLinearMap.ringInverse_apply_apply huT _
  have hTinv_Wperp {z : H} (hz : z ∈ Wᗮ) : Ring.inverse T z = z := by
    calc Ring.inverse T z = Ring.inverse T (T z) := by rw [hTWperp z hz]
      _ = z := ContinuousLinearMap.ringInverse_apply_apply huT z
  refine ⟨huM, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  let vW : W := W.orthogonalProjectionOnto v
  let vP : H := Wᗮ.starProjection v
  have hv_split : v = (vW : H) + vP := by
    change v = W.starProjection v + Wᗮ.starProjection v
    exact (W.starProjection_add_starProjection_orthogonal v).symm
  have hvP_mem : vP ∈ Wᗮ := Submodule.starProjection_apply_mem Wᗮ v
  have hv_sq : ‖v‖ ^ 2 = ‖vW‖ ^ 2 + ‖vP‖ ^ 2 := W.norm_sq_eq_add_norm_sq_starProjection v
  have hTinv_v : Ring.inverse T v = (Ring.inverse M vW : H) + vP := by
    rw [hv_split, map_add, hTinv_W vW, hTinv_Wperp hvP_mem]
  have horth : ⟪(Ring.inverse M vW : H), vP⟫_ℂ = 0 :=
    (W.mem_orthogonal vP).1 hvP_mem _ (Ring.inverse M vW).2
  have hsq_out : ‖Ring.inverse T v‖ ^ 2 = ‖Ring.inverse M vW‖ ^ 2 + ‖vP‖ ^ 2 := by
    rw [hTinv_v]
    have hsum : ‖(Ring.inverse M vW : H) + vP‖ ^ 2 =
        ‖(Ring.inverse M vW : H)‖ ^ 2 + ‖vP‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simpa using hsum
  have hbound_sq : ‖Ring.inverse T v‖ ^ 2 ≤ (max ‖Ring.inverse M‖ 1 * ‖v‖) ^ 2 := by
    rw [hsq_out, mul_pow, hv_sq, mul_add]
    have hmax_sq : ‖Ring.inverse M‖ ^ 2 ≤ max ‖Ring.inverse M‖ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (Ring.inverse M)) (le_max_left ‖Ring.inverse M‖ (1 : ℝ)) 2
    have h1 : ‖Ring.inverse M vW‖ ^ 2 ≤ max ‖Ring.inverse M‖ 1 ^ 2 * ‖vW‖ ^ 2 := by
      calc ‖Ring.inverse M vW‖ ^ 2 ≤ (‖Ring.inverse M‖ * ‖vW‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((Ring.inverse M).le_opNorm vW) 2
        _ = ‖Ring.inverse M‖ ^ 2 * ‖vW‖ ^ 2 := by ring
        _ ≤ max ‖Ring.inverse M‖ 1 ^ 2 * ‖vW‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmax_sq (sq_nonneg _)
    have h2 : ‖vP‖ ^ 2 ≤ max ‖Ring.inverse M‖ 1 ^ 2 * ‖vP‖ ^ 2 := by
      have hm1 : (1 : ℝ) ≤ max ‖Ring.inverse M‖ 1 ^ 2 := by
        nlinarith [le_max_right ‖Ring.inverse M‖ (1 : ℝ)]
      nlinarith [sq_nonneg ‖vP‖]
    exact add_le_add h1 h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hbound_sq

private lemma norm_det_mul_max_norm_ringInverse_le_prod_singularValue {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M : W →L[ℂ] W} (huM : IsUnit M) :
    ‖LinearMap.det M.toLinearMap‖ * max ‖Ring.inverse M‖ 1 ≤
      ∏ i : Fin (Module.finrank ℂ W), max (M.singularValue i : ℝ) 1 := by
  let d := Module.finrank ℂ W
  have hdet : ‖LinearMap.det M.toLinearMap‖ = ∏ i : Fin d, (M.singularValue i : ℝ) :=
    norm_det_linearMap_eq_prod_singularValue M
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hsub : Subsingleton W := Module.finrank_zero_iff.1 hd0
    have hR0 : Ring.inverse M = 0 := Subsingleton.elim _ _
    rw [hdet, hR0, norm_zero, max_eq_right zero_le_one, mul_one]
    simp [d, hd0]
  · let kLast : Fin d := ⟨d - 1, Nat.sub_lt hdpos zero_lt_one⟩
    have hsv_pos (i : Fin d) : 0 < (M.singularValue i : ℝ) := by
      rw [M.singularValue_eq_linearMap_singularValues]
      have hinj : Function.Injective M.toLinearMap := (isUnit_iff_bijective.1 huM).1
      exact M.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.1 hinj i.1 i.2
    have hcoercive (x : W) : (M.singularValue kLast : ℝ) * ‖x‖ ≤ ‖M x‖ := by
      let A := M.toLinearMap
      let v := A.rightSingularBasis
      have hx : x ∈ v.spanIndices {i | (i : ℕ) ≤ d - 1} := by
        rw [OrthonormalBasis.mem_spanIndices_iff]
        intro i hi
        exfalso
        apply hi
        change i.1 ≤ d - 1
        omega
      have hmin := A.singularValues_mul_norm_le_norm_apply (n := d - 1) hx
      rwa [← M.singularValue_eq_linearMap_singularValues] at hmin
    have hR_le : ‖Ring.inverse M‖ ≤ (M.singularValue kLast : ℝ)⁻¹ := by
      have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
      refine ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le
        (inv_nonneg.2 (hsv_pos kLast).le) fun x ↦ ?_
      have hpos := hsv_pos kLast
      have hc := hcoercive x
      rw [← mul_le_mul_iff_left₀ hpos]
      calc ‖x‖ * (M.singularValue kLast : ℝ)
          = (M.singularValue kLast : ℝ) * ‖x‖ := mul_comm _ _
        _ ≤ ‖M x‖ := hc
        _ = ((M.singularValue kLast : ℝ)⁻¹ * ‖M x‖) * (M.singularValue kLast : ℝ) := by
          rw [mul_assoc, mul_comm ‖M x‖, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have hprod_erase : ‖LinearMap.det M.toLinearMap‖ * (M.singularValue kLast : ℝ)⁻¹ =
        ∏ i ∈ Finset.univ.erase kLast, (M.singularValue i : ℝ) := by
      rw [hdet, ← Finset.prod_erase_mul Finset.univ (fun i : Fin d ↦ (M.singularValue i : ℝ))
        (Finset.mem_univ kLast), mul_assoc, mul_inv_cancel₀ (hsv_pos kLast).ne', mul_one]
    have hprod_le : ∏ i ∈ Finset.univ.erase kLast, (M.singularValue i : ℝ) ≤
        ∏ i : Fin d, max (M.singularValue i : ℝ) 1 := by
      calc ∏ i ∈ Finset.univ.erase kLast, (M.singularValue i : ℝ)
          ≤ ∏ i ∈ Finset.univ.erase kLast, max (M.singularValue i : ℝ) 1 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ NNReal.coe_nonneg _) fun i _ ↦ le_max_left _ _
        _ ≤ ∏ i : Fin d, max (M.singularValue i : ℝ) 1 :=
            Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
              (fun _ _ ↦ le_trans zero_le_one (le_max_right _ _)) fun _ _ _ ↦ le_max_right _ _
    have hdet_le : ‖LinearMap.det M.toLinearMap‖ ≤ ∏ i : Fin d, max (M.singularValue i : ℝ) 1 := by
      rw [hdet]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ NNReal.coe_nonneg _) fun i _ ↦ le_max_left _ _
    calc ‖LinearMap.det M.toLinearMap‖ * max ‖Ring.inverse M‖ 1
        ≤ ‖LinearMap.det M.toLinearMap‖ * max (M.singularValue kLast : ℝ)⁻¹ 1 :=
          mul_le_mul_of_nonneg_left (max_le_max hR_le le_rfl) (norm_nonneg _)
      _ ≤ ∏ i : Fin d, max (M.singularValue i : ℝ) 1 := by
          rcases le_total ((M.singularValue kLast : ℝ)⁻¹) 1 with hle1 | hle1
          · rw [max_eq_right hle1, mul_one]; exact hdet_le
          · rw [max_eq_left hle1, hprod_erase]; exact hprod_le

/-- **Lidskii's resolvent singular-value bound.** If `A : H →L[ℂ] H` is trace-class on a complex
Hilbert space and `u : (H →L[ℂ] H)ˣ` satisfies `(u : H →L[ℂ] H) = 1 - z • A`, then
`‖((-z) • A).hilbertFredholmDet‖ * ‖(u⁻¹ : H →L[ℂ] H)‖` is bounded by
`∏' n : ℕ, (1 + ‖z‖ * (A.singularValue n : ℝ))`. -/
theorem norm_fredholmDet_mul_inv_le_tprod [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (z : ℂ) (u : (H →L[ℂ] H)ˣ)
    (hu : (u : H →L[ℂ] H) = 1 - z • A) :
    ‖((-z) • A).hilbertFredholmDet‖ * ‖((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤
      ∏' n : ℕ, (1 + ‖z‖ * (A.singularValue n : ℝ)) := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  let W : Finset ι → Submodule ℂ H := fun S ↦ Submodule.span ℂ (b '' (S : Set ι))
  let P : Finset ι → (H →L[ℂ] H) := fun S ↦ (W S).starProjection
  have hneg_tc : ((-z) • A).nuclearENorm < ∞ := by
    rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA
  have hPS_tc (S : Finset ι) : (P S ∘L ((-z) • A) ∘L P S).nuclearENorm < ∞ :=
    (nuclearENorm_comp_comp_le (P S) ((-z) • A) (P S)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hneg_tc) eNorm_lt_top)
  have hlim_toReal :
      Tendsto (fun S : Finset ι ↦ (P S ∘L ((-z) • A) ∘L P S - (-z) • A).nuclearENorm.toReal)
        atTop (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_nuclearENorm_starProjection_comp_starProjection_sub b hneg_tc)
    rwa [ENNReal.toReal_zero] at hc
  have hdet_lim := (tendsto_fredholmDet_of_tendsto_nuclearENorm hneg_tc
    (Eventually.of_forall hPS_tc) hlim_toReal).norm
  have hT_tendsto :
      Tendsto (fun S : Finset ι ↦ 1 + P S ∘L ((-z) • A) ∘L P S) atTop (𝓝 (u : H →L[ℂ] H)) := by
    rw [hu, show (1 - z • A : H →L[ℂ] H) = 1 + (-z) • A by ext x; simp [sub_eq_add_neg]]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ ?_) hlim_toReal
    rw [show (1 + P S ∘L ((-z) • A) ∘L P S) - (1 + (-z) • A) =
      P S ∘L ((-z) • A) ∘L P S - (-z) • A by abel]
    have hfin : (P S ∘L ((-z) • A) ∘L P S - (-z) • A).nuclearENorm < ∞ := by
      rw [sub_eq_add_neg]
      exact (nuclearENorm_add_le _ _).trans_lt
        (ENNReal.add_lt_top.2 ⟨hPS_tc S, by simpa [nuclearENorm_neg] using hneg_tc⟩)
    have hle := ENNReal.toReal_mono hfin.ne
      (enorm_le_nuclearENorm (P S ∘L ((-z) • A) ∘L P S - (-z) • A))
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle
  have hunit_ev : ∀ᶠ S : Finset ι in atTop, IsUnit (1 + P S ∘L ((-z) • A) ∘L P S) :=
    hT_tendsto.eventually (Units.nhds u)
  have hinv_lim : Tendsto (fun S : Finset ι ↦ ‖Ring.inverse (1 + P S ∘L ((-z) • A) ∘L P S)‖)
      atTop (𝓝 ‖((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖) := by
    have hcont := (NormedRing.inverse_continuousAt u).tendsto.comp hT_tendsto
    rw [Ring.inverse_unit u] at hcont
    exact hcont.norm
  have hmult := multipliable_one_add_mul_singularValue hA ‖z‖
  refine le_of_tendsto (hdet_lim.mul hinv_lim) ?_
  filter_upwards [hunit_ev] with S hS_unit
  have : FiniteDimensional ℂ (W S) := FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image b)
  let F_W : W S →L[ℂ] W S := (W S).orthogonalProjectionOnto ∘L A ∘L (W S).subtypeL
  let M : W S →L[ℂ] W S := 1 - z • F_W
  let T : H →L[ℂ] H := 1 + P S ∘L ((-z) • A) ∘L P S
  have hTW (x : W S) : T x.1 = (M x : H) := by
    have hPx : P S x.1 = x.1 := Submodule.starProjection_eq_self_iff.2 x.2
    change x.1 + P S (((-z) • A) (P S x.1)) = x.1 - z • (W S).starProjection (A x.1)
    rw [hPx, smul_apply, neg_smul, map_neg, map_smul, sub_eq_add_neg]
  have hTWperp (y : H) (hy : y ∈ (W S)ᗮ) : T y = y := by
    have hPy : P S y = 0 := by
      change (W S).starProjection y = 0
      rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
      exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hy
    change y + P S (((-z) • A) (P S y)) = y
    rw [hPy, map_zero, map_zero, add_zero]
  obtain ⟨huM, hTinv_le⟩ := norm_ringInverse_eq_max_finSubmodule M T hTW hTWperp hS_unit
  have hrange : LinearMap.range (P S ∘L ((-z) • A) ∘L P S).toLinearMap ≤ W S := by
    rintro _ ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem (W S) _
  have hdet_eq : (P S ∘L ((-z) • A) ∘L P S).hilbertFredholmDet = LinearMap.det M.toLinearMap := by
    rw [fredholmDet_eq_det_restrict hrange]
    congr 1; apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    exact hTW ⟨x, hx⟩
  calc ‖(P S ∘L ((-z) • A) ∘L P S).hilbertFredholmDet‖ * ‖Ring.inverse T‖
      ≤ ‖LinearMap.det M.toLinearMap‖ * max ‖Ring.inverse M‖ 1 := by
        rw [hdet_eq]
        exact mul_le_mul_of_nonneg_left hTinv_le (norm_nonneg _)
    _ ≤ ∏ i : Fin (Module.finrank ℂ (W S)), max (M.singularValue i : ℝ) 1 :=
        norm_det_mul_max_norm_ringInverse_le_prod_singularValue huM
    _ ≤ ∏ i ∈ Finset.range (Module.finrank ℂ (W S)), (1 + ‖z‖ * (A.singularValue i : ℝ)) := by
        rw [Fin.prod_univ_eq_prod_range (fun i ↦ max (M.singularValue i : ℝ) 1)]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ le_trans zero_le_one (le_max_right _ _)) fun i _ ↦ ?_
        have h1 := singularValue_one_sub_smul_le z F_W i
        have h2 : (F_W.singularValue i : ℝ) ≤ (A.singularValue i : ℝ) := by
          exact_mod_cast singularValue_orthogonalProjectionOnto_comp_comp_subtypeL_le
            (W S) (W S) A i
        refine max_le (by dsimp only [M]; nlinarith [norm_nonneg z]) ?_
        linarith [mul_nonneg (norm_nonneg z) (A.singularValue i).coe_nonneg]
    _ ≤ ∏' n : ℕ, (1 + ‖z‖ * (A.singularValue n : ℝ)) :=
        prod_one_add_mul_singularValue_le_tprod hmult (norm_nonneg z) _

end ResolventBound

/-! ### Ky Fan power bounds for singular values, counting functions, and Schatten ideals -/

section PowerBounds

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Ky Fan power bound for approximation numbers.** For any `T : E →L[𝕜] E` and `m k : ℕ`,
`(T ^ (m + 1)).singularValue ((m + 1) * k) ≤ T.singularValue k ^ (m + 1)`. -/
theorem singularValue_pow_mul_le (T : E →L[𝕜] E) (m k : ℕ) :
    (T ^ (m + 1)).singularValue ((m + 1) * k) ≤ T.singularValue k ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_def, Nat.add_mul, one_mul, pow_succ]
    calc ((T ^ (m + 1)).comp T).singularValue ((m + 1) * k + k)
        ≤ (T ^ (m + 1)).singularValue ((m + 1) * k) * T.singularValue k :=
          singularValue_comp_add_le_mul (T ^ (m + 1)) T ((m + 1) * k) k
      _ ≤ T.singularValue k ^ (m + 1) * T.singularValue k :=
          mul_le_mul_of_nonneg_right ih (T.singularValue k).coe_nonneg

/-- **Ky Fan power bound for singular-value counting functions.** For any `T : E →L[𝕜] E`,
`m : ℕ`, and `r : ℝ`,
`(T ^ (m + 1)).singularValueCount (r ^ (m + 1))⁻¹ ≤ ((m + 1 : ℕ) : ℕ∞) * T.singularValueCount r⁻¹`.
-/
theorem singularValueCount_pow_le (T : E →L[𝕜] E) (m : ℕ) (r : ℝ) :
    (T ^ (m + 1)).singularValueCount (r ^ (m + 1))⁻¹ ≤
      ((m + 1 : ℕ) : ℕ∞) * T.singularValueCount r⁻¹ := by
  rcases eq_or_ne (T.singularValueCount r⁻¹) ⊤ with htop | hfin
  · rw [htop, ENat.mul_top (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))]
    exact le_top
  · lift T.singularValueCount r⁻¹ to ℕ using hfin with k hk
    have hk_sv : (T.singularValue k : ℝ) ≤ r⁻¹ :=
      singularValueCount_le_iff.1 hk.symm.le
    have hpow_sv : ((T ^ (m + 1)).singularValue ((m + 1) * k) : ℝ) ≤ (r ^ (m + 1))⁻¹ := by
      have h1 : ((T ^ (m + 1)).singularValue ((m + 1) * k) : ℝ) ≤
          (T.singularValue k : ℝ) ^ (m + 1) := by
        exact_mod_cast singularValue_pow_mul_le T m k
      have h2 : (T.singularValue k : ℝ) ^ (m + 1) ≤ (r⁻¹) ^ (m + 1) :=
        pow_le_pow_left₀ (T.singularValue k).coe_nonneg hk_sv (m + 1)
      rw [inv_pow] at h2
      exact h1.trans h2
    rw [← Nat.cast_mul, singularValueCount_le_iff]
    exact hpow_sv

/-- **Quasi-Schatten power membership.** If `T : E →L[𝕜] E` belongs to `MemSchatten p`, then
`T ^ (m + 1)` belongs to `MemSchatten (p / (m + 1))`. -/
theorem memSchatten_pow_of_memSchatten {T : E →L[𝕜] E} {p : ℝ} (hT : T.MemSchatten p) (m : ℕ) :
    (T ^ (m + 1)).MemSchatten (p / (m + 1)) := by
  have hp : 0 < p := hT.pos
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpm_pos : 0 < p / ((m : ℝ) + 1) := div_pos hp hm_pos
  rw [memSchatten_iff_tsum_ne_top]
  refine ⟨hpm_pos, ?_⟩
  let q : ℝ := p / ((m : ℝ) + 1)
  have hq_pos : 0 < q := hpm_pos
  have hq_mul : ((m : ℝ) + 1) * q = p := by
    dsimp only [q]; exact mul_div_cancel₀ _ hm_pos.ne'
  have hterm (k : ℕ) (r : Fin (m + 1)) :
      ((T ^ (m + 1)).singularValue ((m + 1) * k + r.1) : ℝ≥0∞) ^ q ≤
        (T.singularValue k : ℝ≥0∞) ^ p := by
    have h1 : (T ^ (m + 1)).singularValue ((m + 1) * k + r.1) ≤
        (T ^ (m + 1)).singularValue ((m + 1) * k) :=
      (T ^ (m + 1)).antitone_singularValue (Nat.le_add_right _ _)
    have h2 : (T ^ (m + 1)).singularValue ((m + 1) * k) ≤ T.singularValue k ^ (m + 1) :=
      singularValue_pow_mul_le T m k
    calc ((T ^ (m + 1)).singularValue ((m + 1) * k + r.1) : ℝ≥0∞) ^ q
        ≤ (T.singularValue k ^ (m + 1) : ℝ≥0∞) ^ q := by
          exact ENNReal.rpow_le_rpow (by exact_mod_cast h1.trans h2) hq_pos.le
      _ = (((T.singularValue k : ℝ≥0∞) ^ ((m + 1 : ℕ) : ℝ)) ^ q) := by
          rw [ENNReal.rpow_natCast]
      _ = (T.singularValue k : ℝ≥0∞) ^ p := by
          rw [← ENNReal.rpow_mul]; push_cast; rw [hq_mul]
  let block : ℕ → ℝ≥0∞ := fun k ↦
    ∑ r : Fin (m + 1), ((T ^ (m + 1)).singularValue ((m + 1) * k + r.1) : ℝ≥0∞) ^ q
  let e : ℕ × Fin (m + 1) ≃ ℕ :=
    { toFun := fun ⟨k, r⟩ ↦ (m + 1) * k + r.1
      invFun := fun n ↦ ⟨n / (m + 1), ⟨n % (m + 1), Nat.mod_lt n (Nat.succ_pos m)⟩⟩
      left_inv := fun ⟨k, r⟩ ↦ by
        ext
        · simp only
          rw [Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt r.isLt, add_zero]
        · simp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun n ↦ Nat.div_add_mod n (m + 1) }
  have htsum_eq : ∑' n : ℕ, ((T ^ (m + 1)).singularValue n : ℝ≥0∞) ^ q = ∑' k : ℕ, block k := by
    rw [← e.tsum_eq (fun n ↦ ((T ^ (m + 1)).singularValue n : ℝ≥0∞) ^ q)]
    change ∑' p : ℕ × Fin (m + 1),
      ((T ^ (m + 1)).singularValue ((m + 1) * p.1 + p.2.1) : ℝ≥0∞) ^ q = ∑' k : ℕ, block k
    rw [tsum_prod']
    refine tsum_congr fun k ↦ ?_
    exact tsum_fintype _
  have hblock_le (k : ℕ) : block k ≤ ((m + 1 : ℕ) : ℝ≥0∞) * (T.singularValue k : ℝ≥0∞) ^ p := by
    calc block k ≤ ∑ _r : Fin (m + 1), (T.singularValue k : ℝ≥0∞) ^ p :=
          Finset.sum_le_sum fun r _ ↦ hterm k r
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * (T.singularValue k : ℝ≥0∞) ^ p := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have htsum_le : ∑' n : ℕ, ((T ^ (m + 1)).singularValue n : ℝ≥0∞) ^ q ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * ∑' k : ℕ, (T.singularValue k : ℝ≥0∞) ^ p := by
    rw [htsum_eq, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hblock_le
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (m + 1)) hT.tsum_ne_top) htsum_le

/-- **Trace-class power threshold for quasi-Schatten operators.** If `T : E →L[𝕜] E` belongs to
`MemSchatten p` with `p ≤ m + 1`, then `(T ^ (m + 1)).nuclearENorm < ∞`. -/
theorem nuclearENorm_pow_lt_top_of_memSchatten {T : E →L[𝕜] E} {p : ℝ}
    (hT : T.MemSchatten p) {m : ℕ} (hpm : p ≤ m + 1) :
    (T ^ (m + 1)).nuclearENorm < ∞ := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hpow : (T ^ (m + 1)).MemSchatten (p / (m + 1)) := memSchatten_pow_of_memSchatten hT m
  have h1 : (T ^ (m + 1)).MemSchatten 1 :=
    hpow.mono_exponent ((div_le_one (by exact_mod_cast hm_pos)).2 (by exact_mod_cast hpm))
  rw [lt_top_iff_ne_top, nuclearENorm_ne_top_iff_summable, ← NNReal.summable_coe]
  simpa using h1.summable

end PowerBounds

/-! ### Weyl's multiplicative eigenvalue inequality and Gohberg--Krein decay corollary -/

section WeylInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Weyl's multiplicative inequality (upper-triangular compression form).** For any
`T : H →L[ℂ] H`, any `n`-dimensional subspace `U : Submodule ℂ H`, and any orthonormal basis
`u : OrthonormalBasis (Fin n) ℂ U` in which the compression of `T` to `U` is upper triangular
(with diagonal entries `d i = ⟪(u i : H), T (u i : H)⟫_ℂ`),
`∏ i : Fin n, ‖d i‖ ≤ ∏ i : Fin n, (T.singularValue i : ℝ)`. -/
theorem prod_norm_diag_le_prod_singularValue (T : H →L[ℂ] H) {n : ℕ}
    (U : Submodule ℂ H) [FiniteDimensional ℂ U] (hn : Module.finrank ℂ U = n)
    (u : OrthonormalBasis (Fin n) ℂ U)
    (hut : ∀ i j : Fin n, i < j → ⟪(u j : H), T (u i : H)⟫_ℂ = 0) :
    ∏ i : Fin n, ‖⟪(u i : H), T (u i : H)⟫_ℂ‖ ≤
      ∏ i : Fin n, (T.singularValue i : ℝ) := by
  have : U.HasOrthogonalProjection := by
    have := FiniteDimensional.completeSpace ℂ U
    infer_instance
  let T_U : U →L[ℂ] U := U.orthogonalProjectionOnto ∘L T ∘L U.subtypeL
  let M : Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toMatrix u.toBasis u.toBasis T_U.toLinearMap
  have hM_tri : M.IsUpperTriangular := by
    intro j i hij
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, u.coe_toBasis, u.coe_toBasis_repr_apply, u.repr_apply_apply]
    change ⟪u j, U.orthogonalProjectionOnto (T (u i : H))⟫_ℂ = 0
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hut i j hij
  have hM_diag (i : Fin n) : M i i = ⟪(u i : H), T (u i : H)⟫_ℂ := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, u.coe_toBasis, u.coe_toBasis_repr_apply, u.repr_apply_apply]
    change ⟪u i, U.orthogonalProjectionOnto (T (u i : H))⟫_ℂ = _
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u i) (T (u i : H))
  have hdet_eq : LinearMap.det T_U.toLinearMap = ∏ i : Fin n, ⟪(u i : H), T (u i : H)⟫_ℂ := by
    rw [← LinearMap.det_toMatrix u.toBasis, Matrix.det_of_isUpperTriangular hM_tri]
    exact Finset.prod_congr rfl fun i _ ↦ hM_diag i
  have hnorm_det : ∏ i : Fin n, ‖⟪(u i : H), T (u i : H)⟫_ℂ‖ =
      ‖LinearMap.det T_U.toLinearMap‖ := by
    rw [hdet_eq, norm_prod]
  rw [hnorm_det, norm_det_linearMap_eq_prod_singularValue T_U]
  have hrew : (∏ i : Fin (Module.finrank ℂ U), (T_U.singularValue i : ℝ)) =
      ∏ i : Fin n, (T_U.singularValue i : ℝ) := by
    subst hn; rfl
  rw [hrew]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ NNReal.coe_nonneg _) fun i _ ↦ ?_
  exact_mod_cast singularValue_orthogonalProjectionOnto_comp_comp_subtypeL_le U U T i

private lemma eigenvector_span_invariant_subset {T : H →L[ℂ] H} {n : ℕ} {μ : Fin n → ℂ}
    {v : Fin n → H} (hv_eq : ∀ i, T (v i) = μ i • v i)
    (U : Submodule ℂ H) (hU : ∀ i, v i ∈ U)
    (hinv : ∀ x ∈ U, T x ∈ U) (s : Set (Fin n)) (w : U)
    (hw : w ∈ Submodule.span ℂ ((fun i ↦ (⟨v i, hU i⟩ : U)) '' s)) :
    (⟨T (w : H), hinv (w : H) w.2⟩ : U) ∈
      Submodule.span ℂ ((fun i ↦ (⟨v i, hU i⟩ : U)) '' s) := by
  let vU : Fin n → U := fun i ↦ ⟨v i, hU i⟩
  refine Submodule.span_induction
    (p := fun (y : U) _ ↦ (⟨T (y : H), hinv (y : H) y.2⟩ : U) ∈ Submodule.span ℂ (vU '' s))
    (by
      rintro _ ⟨k, hk, rfl⟩
      have hTk : (⟨T (vU k : H), hinv (vU k : H) (vU k).2⟩ : U) = μ k • vU k :=
        Subtype.ext (hv_eq k)
      rw [hTk]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩))
    (by
      have h0 : (⟨T ((0 : U) : H), hinv _ (0 : U).2⟩ : U) = 0 := Subtype.ext (map_zero T)
      rw [h0]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy ↦ by
      have hadd : (⟨T ((x + y : U) : H), hinv _ (x + y).2⟩ : U) =
          ⟨T (x : H), hinv (x : H) x.2⟩ + ⟨T (y : H), hinv (y : H) y.2⟩ :=
        Subtype.ext (map_add T (x : H) (y : H))
      rw [hadd]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by
      have hsmul : (⟨T ((c • x : U) : H), hinv _ (c • x).2⟩ : U) =
          c • ⟨T (x : H), hinv (x : H) x.2⟩ := Subtype.ext (map_smul T c (x : H))
      rw [hsmul]; exact Submodule.smul_mem _ _ hx)
    hw

private lemma inner_gramSchmidt_eq_zero_of_mem_span {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] {n : ℕ}
    (hcard : Module.finrank ℂ U = Fintype.card (Fin n))
    (vU : Fin n → U) {j : Fin n} (s : Set (Fin n)) (hs : ∀ k ∈ s, k < j)
    {w : U} (hw : w ∈ Submodule.span ℂ (vU '' s)) :
    ⟪InnerProductSpace.gramSchmidtOrthonormalBasis hcard vU j, w⟫_ℂ = 0 := by
  refine Submodule.span_induction (p := fun y _ ↦
      ⟪InnerProductSpace.gramSchmidtOrthonormalBasis hcard vU j, y⟫_ℂ = 0)
    (by
      rintro _ ⟨k, hk, rfl⟩
      exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hcard vU (hs k hk))
    (inner_zero_right _)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero])
    hw

/-- **Weyl's multiplicative eigenvalue inequality.** For any `T : H →L[ℂ] H`, any `n : ℕ`, and any
injective family `μ : Fin n → ℂ` of distinct eigenvalues of `T`,
`∏ i : Fin n, ‖μ i‖ ≤ ∏ i : Fin n, (T.singularValue i : ℝ)`. -/
theorem prod_eigenvalue_le_prod_singularValue (T : H →L[ℂ] H) {n : ℕ} (μ : Fin n → ℂ)
    (hμ : Function.Injective μ) (heig : ∀ i, ∃ v : H, v ≠ 0 ∧ T v = μ i • v) :
    ∏ i : Fin n, ‖μ i‖ ≤ ∏ i : Fin n, (T.singularValue i : ℝ) := by
  choose v hv_ne hv_eq using heig
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (T.toLinearMap : Module.End ℂ H) μ hμ v
      fun i ↦ ⟨Module.End.mem_eigenspace_iff.2 (hv_eq i), hv_ne i⟩
  let U : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hn : Module.finrank ℂ U = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hcard : Module.finrank ℂ U = Fintype.card (Fin n) := by
    rw [hn, Fintype.card_fin]
  have hinv : ∀ x ∈ U, T x ∈ U := fun x hx ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ T y ∈ U)
      (by rintro _ ⟨i, rfl⟩; rw [hv_eq i]; exact U.smul_mem (μ i) (Submodule.subset_span ⟨i, rfl⟩))
      (by simp)
      (fun _ _ _ _ hy hz ↦ by rw [map_add]; exact U.add_mem hy hz)
      (fun c _ _ hy ↦ by rw [map_smul]; exact U.smul_mem c hy) hx
  have hv_mem (i : Fin n) : v i ∈ U := Submodule.subset_span ⟨i, rfl⟩
  let vU : Fin n → U := fun i ↦ ⟨v i, hv_mem i⟩
  have hvU_li : LinearIndependent ℂ vU := LinearIndependent.of_comp U.subtype hli
  let u : OrthonormalBasis (Fin n) ℂ U :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hcard vU
  have hgs_ne0 (i : Fin n) : InnerProductSpace.gramSchmidtNormed ℂ vU i ≠ 0 := by
    simp only [InnerProductSpace.gramSchmidtNormed, ne_eq, smul_eq_zero, inv_eq_zero,
      RCLike.ofReal_eq_zero, norm_eq_zero]
    rintro (h | h) <;> exact InnerProductSpace.gramSchmidt_ne_zero i hvU_li h
  have hut : ∀ i j : Fin n, i < j → ⟪(u j : H), T (u i : H)⟫_ℂ = 0 := by
    intro i j hij
    have hui_mem : (u i : U) ∈ Submodule.span ℂ (vU '' Set.Iic i) := by
      have happ := InnerProductSpace.gramSchmidtOrthonormalBasis_apply hcard (hgs_ne0 i)
      rw [show u i = InnerProductSpace.gramSchmidtOrthonormalBasis hcard vU i from rfl, happ,
        InnerProductSpace.gramSchmidtNormed]
      exact Submodule.smul_mem _ _
        (InnerProductSpace.span_gramSchmidt_Iic ℂ vU i ▸
          InnerProductSpace.gramSchmidt_mem_span ℂ vU (le_refl i))
    have hTui_mem :=
      eigenvector_span_invariant_subset hv_eq U hv_mem hinv (Set.Iic i) (u i) hui_mem
    exact inner_gramSchmidt_eq_zero_of_mem_span hcard vU (Set.Iic i)
      (fun k hk ↦ lt_of_le_of_lt hk hij) hTui_mem
  have hdiag (i : Fin n) : ⟪(u i : H), T (u i : H)⟫_ℂ = μ i := by
    let v' : U := vU i
    have hgs_eq : (u i : U) = ((‖InnerProductSpace.gramSchmidt ℂ vU i‖⁻¹ : ℝ) : ℂ) •
        InnerProductSpace.gramSchmidt ℂ vU i := by
      have h1 : (u i : U) = InnerProductSpace.gramSchmidtNormed ℂ vU i := by
        rw [show u i = InnerProductSpace.gramSchmidtOrthonormalBasis hcard vU i from rfl,
          InnerProductSpace.gramSchmidtOrthonormalBasis_apply hcard (hgs_ne0 i)]
      rw [h1, InnerProductSpace.gramSchmidtNormed, Complex.ofReal_inv]
      rfl
    have hgs_sub : v' - InnerProductSpace.gramSchmidt ℂ vU i ∈
        Submodule.span ℂ (vU '' Set.Iio i) := by
      rw [InnerProductSpace.gramSchmidt_def ℂ vU i, sub_sub_cancel]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      rw [Submodule.starProjection_singleton]
      refine Submodule.smul_mem _ _ ?_
      rw [← InnerProductSpace.span_gramSchmidt_Iio ℂ vU i]
      exact Submodule.subset_span ⟨k, Finset.mem_Iio.1 hk, rfl⟩
    let c : ℂ := ((‖InnerProductSpace.gramSchmidt ℂ vU i‖ : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.2
      (norm_ne_zero_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i hvU_li))
    have hdiff_Iio : v' - c • u i ∈ Submodule.span ℂ (vU '' Set.Iio i) := by
      rwa [hgs_eq, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀
        (norm_ne_zero_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i hvU_li)),
        Complex.ofReal_one, one_smul]
    let rU : U := v' - c • u i
    have hr_orth : ⟪u i, rU⟫_ℂ = 0 :=
      inner_gramSchmidt_eq_zero_of_mem_span hcard vU (Set.Iio i) (fun _ hk ↦ hk) hdiff_Iio
    have hTr_orth : ⟪u i, (⟨T (rU : H), hinv (rU : H) rU.2⟩ : U)⟫_ℂ = 0 :=
      inner_gramSchmidt_eq_zero_of_mem_span hcard vU (Set.Iio i) (fun _ hk ↦ hk)
        (eigenvector_span_invariant_subset hv_eq U hv_mem hinv (Set.Iio i) rU hdiff_Iio)
    have hvu : (v i : H) = c • (u i : H) + (rU : H) := by
      change (v' : H) = c • (u i : H) + (v' - c • u i : U)
      simp
    have hu_inner_v : ⟪(u i : H), v i⟫_ℂ = c := by
      have hsub : ⟪(u i : H), (rU : H)⟫_ℂ = 0 := hr_orth
      have hself : ⟪u i, u i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]; norm_num
      rw [hvu, inner_add_right, inner_smul_right, hsub, add_zero, ← Submodule.coe_inner,
        hself, mul_one]
    have hu_inner_Tv : ⟪(u i : H), T (v i)⟫_ℂ = c * ⟪(u i : H), T (u i : H)⟫_ℂ := by
      rw [hvu, map_add, map_smul, inner_add_right, inner_smul_right]
      have h0 : ⟪(u i : H), T (rU : H)⟫_ℂ = 0 := hTr_orth
      rw [h0, add_zero]
    have heq_mul : μ i * c = c * ⟪(u i : H), T (u i : H)⟫_ℂ := by
      rw [← hu_inner_Tv, hv_eq i, inner_smul_right, hu_inner_v]
    exact mul_left_cancel₀ hc_ne (by linear_combination -heq_mul)
  have hweyl := prod_norm_diag_le_prod_singularValue T U hn u hut
  simpa only [hdiag] using hweyl

/-- **Gohberg--Krein eigenvalue decay from singular-value decay.** If `α > 0`, `T : H →L[ℂ] H`
satisfies `(fun n : ℕ ↦ (T.singularValue n : ℝ)) =o[atTop] (fun n ↦ (n + 1 : ℝ) ^ (-1 / α))`,
and `μ : ℕ → ℂ` is an injective sequence of eigenvalues of `T` with `Antitone (fun n ↦ ‖μ n‖)`,
then `(fun n : ℕ ↦ ‖μ n‖) =o[atTop] (fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 / α))`. -/
theorem isLittleO_eigenvalue_of_isLittleO_singularValue (T : H →L[ℂ] H) {α : ℝ} (hα : 0 < α)
    (hsv : (fun n : ℕ ↦ (T.singularValue n : ℝ)) =o[atTop]
      (fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 / α)))
    (μ : ℕ → ℂ) (hμ_inj : Function.Injective μ) (hμ_anti : Antitone (fun n ↦ ‖μ n‖))
    (heig : ∀ n, ∃ v : H, v ≠ 0 ∧ T v = μ n • v) :
    (fun n : ℕ ↦ ‖μ n‖) =o[atTop] (fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 / α)) := by
  rw [Asymptotics.isLittleO_iff] at hsv ⊢
  intro ε hε
  let E : ℝ := Real.exp (1 / α)
  have hE_pos : 0 < E := Real.exp_pos _
  let δ : ℝ := ε / (2 * E)
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hsv hδ)
  let C : ℝ := ∏ k ∈ Finset.range K, (T.singularValue k : ℝ)
  have hC_nn : 0 ≤ C := Finset.prod_nonneg fun k _ ↦ (T.singularValue k).coe_nonneg
  let A : ℝ := C * ∏ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ (1 / α)
  have hA_nn : 0 ≤ A :=
    mul_nonneg hC_nn (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (by positivity) _)
  have hA_max : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htend : Tendsto (fun m : ℕ ↦ (max A 1) ^ ((m : ℝ)⁻¹) * δ ^ (1 - (K : ℝ) / m))
      atTop (𝓝 (1 * δ)) := by
    have h1 : Tendsto (fun m : ℕ ↦ (max A 1) ^ ((m : ℝ)⁻¹)) atTop (𝓝 ((max A 1) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hA_max.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [Real.rpow_zero] at h1
    have h2 : Tendsto (fun m : ℕ ↦ δ ^ (1 - (K : ℝ) / m)) atTop (𝓝 (δ ^ (1 - (0 : ℝ)))) := by
      refine (Real.continuousAt_const_rpow hδ.ne').tendsto.comp ?_
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero, Real.rpow_one] at h2
    exact h1.mul h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (htend.eventually (gt_mem_nhds (by linarith : 1 * δ < 2 * δ)))
  refine eventually_atTop.2 ⟨max K (max N₀ 1), fun n hn ↦ ?_⟩
  have hnK : K ≤ n := le_trans (le_max_left _ _) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  let m := n + 1
  have hm_pos : 0 < m := Nat.succ_pos n
  have hm_ge : K ≤ m := le_trans hnK (Nat.le_succ n)
  have hm_ge_N₀ : N₀ ≤ m := le_trans hnN₀ (Nat.le_succ n)
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  have hweyl : ∏ i ∈ Finset.range m, ‖μ i‖ ≤ ∏ i ∈ Finset.range m, (T.singularValue i : ℝ) := by
    have hinj_fin : Function.Injective (fun i : Fin m ↦ μ i.1) := fun i j hij ↦
      Fin.ext (hμ_inj hij)
    have hfin := prod_eigenvalue_le_prod_singularValue T (fun i : Fin m ↦ μ i.1)
      hinj_fin (fun i ↦ heig i.1)
    rwa [Fin.prod_univ_eq_prod_range (fun i ↦ ‖μ i‖),
      Fin.prod_univ_eq_prod_range (fun i ↦ (T.singularValue i : ℝ))] at hfin
  have hμ_pow : ‖μ n‖ ^ m ≤ ∏ i ∈ Finset.range m, ‖μ i‖ := by
    have hle_const : ∏ _i ∈ Finset.range m, ‖μ n‖ ≤ ∏ i ∈ Finset.range m, ‖μ i‖ :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
        hμ_anti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    simpa [Finset.prod_const, Finset.card_range] using hle_const
  have hprod_split : ∏ i ∈ Finset.range m, (T.singularValue i : ℝ) =
      C * ∏ i ∈ Finset.Ico K m, (T.singularValue i : ℝ) :=
    (Finset.prod_range_mul_prod_Ico (fun i ↦ (T.singularValue i : ℝ)) hm_ge).symm
  have hIco_bound : ∏ i ∈ Finset.Ico K m, (T.singularValue i : ℝ) ≤
      δ ^ (m - K) * ∏ i ∈ Finset.Ico K m, ((i + 1 : ℕ) : ℝ) ^ (-1 / α) := by
    have h1 : ∏ i ∈ Finset.Ico K m, (T.singularValue i : ℝ) ≤
        ∏ i ∈ Finset.Ico K m, (δ * ((i + 1 : ℕ) : ℝ) ^ (-1 / α)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ NNReal.coe_nonneg _) fun i hi ↦ ?_
      have hiK : K ≤ i := (Finset.mem_Ico.1 hi).1
      have hk_i := hK i hiK
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hk_i
      exact hk_i
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico] at h1
    exact h1
  have hIco_eq_fact :
      ∏ i ∈ Finset.Ico K m, ((i + 1 : ℕ) : ℝ) ^ (-1 / α) =
        (∏ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ (1 / α)) *
          ∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ (-1 / α) := by
    have hsplit_r : ∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ (-1 / α) =
        (∏ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ (-1 / α)) *
          (∏ i ∈ Finset.Ico K m, ((i + 1 : ℕ) : ℝ) ^ (-1 / α)) :=
      (Finset.prod_range_mul_prod_Ico _ hm_ge).symm
    have hcancel_K : (∏ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ (1 / α)) *
        (∏ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ (-1 / α)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.rpow_add hk_pos, show (1 / α + -1 / α : ℝ) = 0 by ring, Real.rpow_zero]
    rw [hsplit_r, ← mul_assoc, hcancel_K, one_mul]
  have hfact_prod : ∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ (-1 / α) =
      ((Nat.factorial m : ℕ) : ℝ) ^ (-1 / α) := by
    have heq : (∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ)) = (Nat.factorial m : ℝ) := by
      exact_mod_cast Finset.prod_range_add_one_eq_factorial m
    rw [← heq, Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
  have hfact_lower : (m : ℝ) ^ m * Real.exp (-(m : ℝ)) ≤ (Nat.factorial m : ℝ) := by
    have hle := Real.pow_div_factorial_le_exp (x := (m : ℝ)) (Nat.cast_nonneg m) m
    have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
    have hmul : (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (Nat.factorial m : ℝ) :=
      (div_le_iff₀ hfact_pos).1 hle
    calc (m : ℝ) ^ m * Real.exp (-(m : ℝ))
        ≤ (Real.exp (m : ℝ) * (Nat.factorial m : ℝ)) * Real.exp (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (Real.exp (m : ℝ) * Real.exp (-(m : ℝ))) * (Nat.factorial m : ℝ) := by ring
      _ = (Nat.factorial m : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hfact_rpow : ((Nat.factorial m : ℕ) : ℝ) ^ (-1 / α) ≤
      (((m : ℝ) ^ (-1 / α) * E) ^ m) := by
    have hbase_pos : 0 < (m : ℝ) ^ m * Real.exp (-(m : ℝ)) := by positivity
    have h1 : ((Nat.factorial m : ℕ) : ℝ) ^ (-1 / α) ≤
        ((m : ℝ) ^ m * Real.exp (-(m : ℝ))) ^ (-1 / α) := by
      refine Real.rpow_le_rpow_of_nonpos hbase_pos hfact_lower ?_
      rw [neg_div, neg_nonpos]; positivity
    have h2 : ((m : ℝ) ^ m * Real.exp (-(m : ℝ))) ^ (-1 / α) = ((m : ℝ) ^ (-1 / α) * E) ^ m := by
      rw [Real.mul_rpow (pow_nonneg hm_r.le m) (Real.exp_pos _).le, ← Real.rpow_natCast (m : ℝ) m,
        ← Real.rpow_mul hm_r.le, mul_comm (m : ℝ) (-1 / α), Real.rpow_mul hm_r.le,
        Real.rpow_natCast]
      have hexp : Real.exp (-(m : ℝ)) ^ (-1 / α) = E ^ m := by
        rw [← Real.rpow_natCast E m, show E = Real.exp (1 / α) from rfl,
          ← Real.exp_one_rpow (-(m : ℝ)), ← Real.rpow_mul (Real.exp_pos 1).le,
          ← Real.exp_one_rpow (1 / α), ← Real.rpow_mul (Real.exp_pos 1).le]
        congr 1; ring
      rw [hexp, mul_pow]
    exact h1.trans_eq h2
  have hpow_le : ‖μ n‖ ^ m ≤
      max A 1 * δ ^ (m - K) * (((m : ℝ) ^ (-1 / α) * E) ^ m) := by
    calc ‖μ n‖ ^ m ≤ ∏ i ∈ Finset.range m, ‖μ i‖ := hμ_pow
      _ ≤ ∏ i ∈ Finset.range m, (T.singularValue i : ℝ) := hweyl
      _ = C * ∏ i ∈ Finset.Ico K m, (T.singularValue i : ℝ) := hprod_split
      _ ≤ C * (δ ^ (m - K) * ∏ i ∈ Finset.Ico K m, ((i + 1 : ℕ) : ℝ) ^ (-1 / α)) :=
          mul_le_mul_of_nonneg_left hIco_bound hC_nn
      _ = A * δ ^ (m - K) * ∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ (-1 / α) := by
          rw [hIco_eq_fact]; dsimp only [A]; ring
      _ ≤ max A 1 * δ ^ (m - K) * ((Nat.factorial m : ℕ) : ℝ) ^ (-1 / α) := by
          rw [hfact_prod]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left A 1) (pow_nonneg hδ.le _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ max A 1 * δ ^ (m - K) * (((m : ℝ) ^ (-1 / α) * E) ^ m) :=
          mul_le_mul_of_nonneg_left hfact_rpow (by positivity)
  have hroot : ‖μ n‖ ≤
      ((max A 1) ^ ((m : ℝ)⁻¹) * δ ^ (1 - (K : ℝ) / m)) * ((m : ℝ) ^ (-1 / α) * E) := by
    have hpow_rpow : (‖μ n‖ ^ m) ^ ((m : ℝ)⁻¹) ≤
        (max A 1 * δ ^ (m - K) * (((m : ℝ) ^ (-1 / α) * E) ^ m)) ^ ((m : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_le (inv_nonneg.2 hm_r.le)
    have hlhs : (‖μ n‖ ^ m) ^ ((m : ℝ)⁻¹) = ‖μ n‖ := by
      rw [← Real.rpow_natCast ‖μ n‖ m, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hm_r.ne',
        Real.rpow_one]
    have hrhs_pow : (δ ^ (m - K)) ^ ((m : ℝ)⁻¹) = δ ^ (1 - (K : ℝ) / m) := by
      rw [← Real.rpow_natCast δ (m - K), ← Real.rpow_mul hδ.le, Nat.cast_sub hm_ge]
      congr 1; field_simp [hm_r.ne']
    have hrhs_tail : (((m : ℝ) ^ (-1 / α) * E) ^ m) ^ ((m : ℝ)⁻¹) = (m : ℝ) ^ (-1 / α) * E := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (-1 / α) * E) m, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ hm_r.ne', Real.rpow_one]
    rw [hlhs, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hA_max.le (pow_nonneg hδ.le _), hrhs_pow, hrhs_tail] at hpow_rpow
    exact hpow_rpow
  have hN₀_m := hN₀ m hm_ge_N₀
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc ‖μ n‖ ≤ ((max A 1) ^ ((m : ℝ)⁻¹) * δ ^ (1 - (K : ℝ) / m)) * ((m : ℝ) ^ (-1 / α) * E) :=
        hroot
    _ ≤ (2 * δ) * ((m : ℝ) ^ (-1 / α) * E) :=
        mul_le_mul_of_nonneg_right hN₀_m.le (by positivity)
    _ = ε * ((n + 1 : ℕ) : ℝ) ^ (-1 / α) := by
        dsimp only [δ, m]; push_cast; field_simp [hE_pos.ne']

end WeylInequality

/-! ### Concrete finite- and infinite-dimensional witnesses -/

section Witnesses

private theorem harmonicInvNN_antitone : Antitone (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) :=
  fun _ _ h ↦ inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 h) 1)

/-- **Finite-dimensional witness on `EuclideanSpace ℂ (Fin 2)`.** The diagonal operator
`diag(2, 1/2)` on `EuclideanSpace ℂ (Fin 2)` has distinct eigenvalues `μ 0 = 2`, `μ 1 = 1/2`
achieving equality in Weyl's multiplicative inequality, and satisfies the exact Lidskii
determinant and resolvent singular-value bounds at `z = 1`. -/
theorem exists_fin2_eigenvalue_eq_singularValue_fredholmDet_bound :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (μ : Fin 2 → ℂ)
      (u : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ),
      Function.Injective μ ∧
      (∀ i, ∃ v : EuclideanSpace ℂ (Fin 2), v ≠ 0 ∧ T v = μ i • v) ∧
      ∏ i : Fin 2, ‖μ i‖ = ∏ i : Fin 2, (T.singularValue i : ℝ) ∧
      (u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 - T ∧
      ‖(-T).hilbertFredholmDet‖ * ‖((u⁻¹ : _ˣ) : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))‖ ≤
        ∏' n : ℕ, (1 + (T.singularValue n : ℝ)) ∧
      ‖(-T).hilbertFredholmDet‖ ≤ ∏' n : ℕ, (1 + (T.singularValue n : ℝ)) := by
  let e : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) := EuclideanSpace.basisFun (Fin 2) ℂ
  let d : Fin 2 → ℂ := ![2, 2⁻¹]
  let M_lin : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d)
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := M_lin.toContinuousLinearMap
  have hT_tc : T.nuclearENorm < ∞ := by
    rw [lt_top_iff_ne_top]
    exact T.nuclearENorm_ne_top_of_rank_le (k := 2) (by
      calc (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).rank
          ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) := LinearMap.rank_le_domain _
        _ = 2 := by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.cast_ofNat])
  have hμ_inj : Function.Injective d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [d] at hij ⊢ <;> norm_num at hij
  have heig (i : Fin 2) : ∃ v : EuclideanSpace ℂ (Fin 2), v ≠ 0 ∧ T v = d i • v := by
    refine ⟨e i, e.orthonormal.ne_zero i, ?_⟩
    exact Matrix.toLin_diagonal_apply_self e d i
  have hanti : Antitone fun k : Fin 2 ↦ ‖d (Equiv.refl (Fin 2) k)‖ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num
  have hsv (k : Fin 2) : (T.singularValue k : ℝ) = ‖d k‖ := by
    rw [T.singularValue_eq_linearMap_singularValues]
    exact Matrix.singularValues_toLin_diagonal e d (Equiv.refl _) hanti k
  have hprod_eq : ∏ i : Fin 2, ‖d i‖ = ∏ i : Fin 2, (T.singularValue i : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ (hsv i).symm
  let d_inv : Fin 2 → ℂ := ![-1, 2]
  let U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d_inv)).toContinuousLinearMap
  have hU_apply (i : Fin 2) : U (e i) = d_inv i • e i :=
    Matrix.toLin_diagonal_apply_self e d_inv i
  have hT_apply (i : Fin 2) : T (e i) = d i • e i :=
    Matrix.toLin_diagonal_apply_self e d i
  have hTU_basis (i : Fin 2) : ((1 - T) * U) (e i) = e i := by
    change (1 - T) (U (e i)) = e i
    rw [hU_apply, map_smul, sub_apply, one_apply_eq_self, hT_apply,
      show e i - d i • e i = (1 - d i) • e i by rw [sub_smul, one_smul], smul_smul]
    fin_cases i <;> simp [d, d_inv] <;> norm_num
  have hUT_basis (i : Fin 2) : (U * (1 - T)) (e i) = e i := by
    change U ((1 - T) (e i)) = e i
    rw [sub_apply, one_apply_eq_self, hT_apply, map_sub, hU_apply, map_smul, hU_apply,
      smul_smul, ← sub_smul]
    fin_cases i <;> simp [d, d_inv] <;> norm_num
  have hTU : (1 - T) * U = 1 := by
    apply ContinuousLinearMap.coe_injective
    refine e.toBasis.ext fun i ↦ ?_
    exact hTU_basis i
  have hUT : U * (1 - T) = 1 := by
    apply ContinuousLinearMap.coe_injective
    refine e.toBasis.ext fun i ↦ ?_
    exact hUT_basis i
  let u : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ := ⟨1 - T, U, hTU, hUT⟩
  have hu_eq : (u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 - (1 : ℂ) • T := by
    simp [u]
  have hres := norm_fredholmDet_mul_inv_le_tprod hT_tc (1 : ℂ) u hu_eq
  have hdet := norm_fredholmDet_neg_smul_le_tprod hT_tc (1 : ℂ)
  simp only [neg_smul, one_smul, norm_one, one_mul] at hres hdet
  exact ⟨T, d, u, hμ_inj, heig, hprod_eq, by simp [u], hres, hdet⟩

/-- **Infinite-dimensional witness on `ℓ²(ℕ, ℂ)` (quasi-Schatten power regularization).** The
harmonic diagonal operator `T = diag((n + 1)⁻¹)` on `ℓ²(ℕ, ℂ)` has infinite-dimensional range,
belongs to `MemSchatten 2`, fails `MemSchatten 1` (hence `T.nuclearENorm = ⊤`), yet its square
`T ^ 2` is trace-class (`(T ^ 2).nuclearENorm < ∞`), so `z ↦ ((-z) • T ^ 2).hilbertFredholmDet` is
entire and satisfies Lidskii's singular-value determinant bound. -/
theorem exists_infiniteRank_schatten_two_pow_nuclear_and_fredholmDet_bound :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
      ¬ FiniteDimensional ℂ (LinearMap.range T.toLinearMap) ∧
      T.MemSchatten 2 ∧
      ¬ T.MemSchatten 1 ∧
      T.nuclearENorm = ⊤ ∧
      (T ^ 2).nuclearENorm < ∞ ∧
      Differentiable ℂ (fun z : ℂ ↦ ((-z) • (T ^ 2)).hilbertFredholmDet) ∧
      ∀ z : ℂ, ‖((-z) • (T ^ 2)).hilbertFredholmDet‖ ≤
        ∏' n : ℕ, (1 + ‖z‖ * ((T ^ 2).singularValue n : ℝ)) := by
  let d := lp.ofAntitone ℂ harmonicInvNN_antitone
  let T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := (b.repr_symm_single n).symm
  have hd_eq (n : ℕ) : (d n : ℂ) = (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) := by
    simp only [d, lp.ofAntitone_apply]
    push_cast; rfl
  have hT_diag (n : ℕ) : T (b n) = (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) • b n := by
    rw [hb]; dsimp only [T]
    rw [lp.diagonalCLM_single, hd_eq, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hinf_rank : ¬ FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := fun _ ↦ by
    have hmem (n : ℕ) : b n ∈ LinearMap.range T.toLinearMap :=
      ⟨(((n + 1 : ℕ) : ℝ) : ℂ) • b n, by
        rw [coe_coe, map_smul, hT_diag, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)), one_smul]⟩
    have hli : LinearIndependent ℂ (fun n : ℕ ↦ (⟨b n, hmem n⟩ : LinearMap.range T.toLinearMap)) :=
      LinearIndependent.of_comp (LinearMap.range T.toLinearMap).subtype
        b.orthonormal.linearIndependent
    exact not_finite_iff_infinite.2 inferInstance hli.finite
  have hmem2 : T.MemSchatten 2 := by
    rw [lp.memSchatten_diagonalCLM_ofAntitone_iff harmonicInvNN_antitone 2]
    refine ⟨zero_lt_two, ?_⟩
    have heq : (fun n : ℕ ↦ ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) ^ (2 : ℝ)) =
        fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := funext fun n ↦ by
      rw [Real.rpow_two, Real.rpow_two]; push_cast; rw [inv_pow]
    rw [heq, summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) 1,
      Real.summable_nat_rpow_inv]
    norm_num
  have hnot1 : ¬ T.MemSchatten 1 := by
    rw [lp.memSchatten_diagonalCLM_ofAntitone_iff harmonicInvNN_antitone 1]
    rintro ⟨_, hs⟩
    have hs' : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := hs.congr fun n ↦ by
      push_cast; simp [one_div]
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) 1).1 hs')
  have htop : T.nuclearENorm = ⊤ := by
    by_contra hne
    have h1 : T.MemSchatten 1 := by
      rw [memSchatten_iff]
      refine ⟨zero_lt_one, (NNReal.summable_coe.2 (T.nuclearENorm_ne_top_iff_summable.1 hne)).congr
        fun n ↦ by simp⟩
    exact hnot1 h1
  have hpow_tc : (T ^ 2).nuclearENorm < ∞ :=
    nuclearENorm_pow_lt_top_of_memSchatten (m := 1) hmem2 (by norm_num)
  exact ⟨T, hinf_rank, hmem2, hnot1, htop, hpow_tc,
    differentiable_fredholmDet_neg_smul hpow_tc,
    norm_fredholmDet_neg_smul_le_tprod hpow_tc⟩

end Witnesses

end ContinuousLinearMap
