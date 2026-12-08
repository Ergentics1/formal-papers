module

public import PaperLib.Analysis.FredholmDeterminant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Spectral, Perturbation, and Variational Theory of the Fredholm Determinant

This module develops finite-basis Galerkin approximation, diagonal infinite products, the
invertibility criterion, rank-one perturbations, Jacobi's variational derivative formula,
positive-contraction bounds, and infinite-dimensional `ℓ²(ℕ, ℂ)` witnesses for
`ContinuousLinearMap.hilbertFredholmDet`.

## Main declarations

- `Submodule.instHasOrthogonalProjectionSpanImageFinset`: orthogonal-projection instance for the
  span of the image of a finite index set in an inner product space.
- `ContinuousLinearMap.fredholmDet_starProjection_comp_starProjection`,
  `ContinuousLinearMap.tendsto_nuclearENorm_starProjection_comp_starProjection_sub`,
  `ContinuousLinearMap.tendsto_det_one_add_matrix_hilbertBasis`,
  `ContinuousLinearMap.fredholmDet_eq_tprod_of_hilbertBasis_diagonal`: finite-basis orthogonal
  compression, matrix-determinant approximation along `Finset ι`, and infinite-product formula
  `∏' i, (1 + c i)` for diagonal trace-class operators.
- `ContinuousLinearMap.isUnit_one_add_iff_fredholmDet_ne_zero`,
  `ContinuousLinearMap.fredholmDet_add_rankOne`,
  `ContinuousLinearMap.fredholmDet_sub_rankOne`: the Fredholm determinant invertibility criterion
  `IsUnit (1 + A) ↔ A.hilbertFredholmDet ≠ 0` and rank-one perturbation formulas.
- `ContinuousLinearMap.norm_fredholmDet_smul_sub_one_add_mul_operatorTrace_le`,
  `ContinuousLinearMap.hasDerivAt_fredholmDet_smul_zero`,
  `ContinuousLinearMap.hasDerivAt_fredholmDet_of_tendsto_nuclearENorm`,
  `ContinuousLinearMap.hasDerivAt_fredholmDet_real_of_tendsto_nuclearENorm`,
  `ContinuousLinearMap.hasDerivAt_fredholmDet_neg_real_of_tendsto_nuclearENorm`: quadratic
  first-order trace remainder, derivative at `0`, and complex/real Jacobi variational formulas.
- `ContinuousLinearMap.im_fredholmDet_of_isSelfAdjoint`,
  `ContinuousLinearMap.fredholmDet_neg_eq_re_of_isPositive`,
  `ContinuousLinearMap.re_fredholmDet_neg_nonneg_of_isPositive`,
  `ContinuousLinearMap.re_fredholmDet_neg_le_one_of_isPositive`,
  `ContinuousLinearMap.re_fredholmDet_neg_pos_iff_isUnit_one_sub`,
  `ContinuousLinearMap.re_fredholmDet_neg_antitone_of_isPositive`: self-adjoint reality and
  positive-contraction bounds $\det(I - K) \in [0, 1]$ with Loewner-order antitonicity.
- `ContinuousLinearMap.exists_infiniteRank_traceClass_fredholmDet_ne_zero`,
  `ContinuousLinearMap.exists_infiniteRank_traceClass_not_isUnit_fredholmDet_eq_zero`:
  infinite-dimensional `ℓ²(ℕ, ℂ)` non-vacuity and sharpness witnesses.
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix ComplexOrder lp

namespace Submodule

/-- The span of the image `v '' S` of a finite index set `S : Finset ι` in an inner product space
over `𝕜` (`[RCLike 𝕜]`) is finite-dimensional and complete, hence admits an orthogonal projection
(`Submodule.starProjection`). -/
instance instHasOrthogonalProjectionSpanImageFinset {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (v : ι → H) (S : Finset ι) :
    (Submodule.span 𝕜 (v '' (S : Set ι))).HasOrthogonalProjection := by
  have := FiniteDimensional.span_of_finite 𝕜 (S.finite_toSet.image v)
  have := FiniteDimensional.completeSpace 𝕜 (Submodule.span 𝕜 (v '' (S : Set ι)))
  infer_instance

end Submodule

namespace ContinuousLinearMap

/-! ### Private nuclear-norm and finite-dimensional helpers -/

section PrivateHelpers

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma fdRange_of_le {F : H₁ →L[ℂ] H₂} {W : Submodule ℂ H₂}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    FiniteDimensional ℂ (LinearMap.range F.toLinearMap) :=
  FiniteDimensional.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)

private lemma nuc_lt_of_fd {F : H₁ →L[ℂ] H₂}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) : F.nuclearENorm < ∞ := by
  rw [lt_top_iff_ne_top]
  refine F.nuclearENorm_ne_top_of_rank_le (k := Module.finrank ℂ (LinearMap.range F.toLinearMap)) ?_
  change Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ _
  rw [Module.finrank_eq_rank]

private lemma nuc_add_lt [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A + B).nuclearENorm < ∞ :=
  (nuclearENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)

private lemma nuc_sub_lt [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A - B).nuclearENorm < ∞ := by
  rw [sub_eq_add_neg]; exact nuc_add_lt hA (by simpa [nuclearENorm_neg] using hB)

private lemma nuc_add_toReal_le [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    (A + B).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + B.nuclearENorm.toReal := by
  rw [← ENNReal.toReal_add hA.ne hB.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA.ne, hB.ne⟩) (nuclearENorm_add_le A B)

private lemma nuc_sub_toReal_le [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    (A - B).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + B.nuclearENorm.toReal := by
  have hBn : (-B).nuclearENorm < ∞ := by simpa [nuclearENorm_neg] using hB
  rw [sub_eq_add_neg]; simpa [nuclearENorm_neg] using nuc_add_toReal_le hA hBn

private lemma nuc_comp_left_le (B : H₂ →L[ℂ] H) (A : H₁ →L[ℂ] H₂) :
    (B ∘L A).nuclearENorm ≤ ‖B‖ₑ * A.nuclearENorm := by
  have hid : ‖ContinuousLinearMap.id ℂ H₁‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq ENNReal.ofReal_one
  calc (B ∘L A).nuclearENorm = (B ∘L A ∘L ContinuousLinearMap.id ℂ H₁).nuclearENorm := rfl
    _ ≤ ‖B‖ₑ * A.nuclearENorm * ‖ContinuousLinearMap.id ℂ H₁‖ₑ :=
      nuclearENorm_comp_comp_le B A (ContinuousLinearMap.id ℂ H₁)
    _ ≤ ‖B‖ₑ * A.nuclearENorm * 1 := mul_le_mul' le_rfl hid
    _ = ‖B‖ₑ * A.nuclearENorm := mul_one _

private lemma mem_traceClass_of_lt [CompleteSpace H₁] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) :
    A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H₁ H₂).finiteSubmodule := by
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

private lemma tendsto_sum_zero {α β : Type*} {l : Filter α} {f : β → α → ℝ} (s : Finset β)
    (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ k ∈ s, f k x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds (x := (0 : ℝ))
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    simpa using (hf a (Finset.mem_insert_self a t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

end PrivateHelpers

/-! ### Finite-basis Galerkin approximation and diagonal infinite products -/

section BasisAndDiagonal

variable {H ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Fredholm determinant of an orthogonal finite-basis compression.** Let `b` be a Hilbert basis
of `H` and `P_S = (Submodule.span ℂ (b '' S)).starProjection`. Then
`(P_S ∘L A ∘L P_S).hilbertFredholmDet` equals the matrix determinant
`((1 : Matrix S S ℂ) + Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).det`. -/
theorem fredholmDet_starProjection_comp_starProjection [DecidableEq ι] (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (S : Finset ι) :
    ((Submodule.span ℂ (b '' (S : Set ι))).starProjection ∘L A ∘L
        (Submodule.span ℂ (b '' (S : Set ι))).starProjection).hilbertFredholmDet =
      ((1 : Matrix S S ℂ) + Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).det := by
  let W := Submodule.span ℂ (b '' (S : Set ι))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image b)
  let P_S := W.starProjection
  have hrange : LinearMap.range (P_S ∘L A ∘L P_S).toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem W _
  rw [fredholmDet_eq_det_restrict hrange]
  let v : S → W := fun i ↦ ⟨b i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩
  have hv_on : Orthonormal ℂ v :=
    ⟨fun i ↦ b.orthonormal.1 i.1, fun i j hij ↦ b.orthonormal.2 fun h ↦ hij (Subtype.ext h)⟩
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := fun ⟨x, hx⟩ _ ↦
    Submodule.span_induction (p := fun x hx ↦ (⟨x, hx⟩ : W) ∈ Submodule.span ℂ (Set.range v))
      (by rintro _ ⟨i, hi, rfl⟩; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun c _ _ ↦ Submodule.smul_mem _ c) hx
  let bS : OrthonormalBasis S ℂ W := OrthonormalBasis.mk hv_on hspan
  have hbS_apply (i : S) : (bS i : H) = b i.1 := by simp [bS, v]
  rw [← LinearMap.det_toMatrix bS.toBasis]
  congr 1; ext i j
  rw [LinearMap.toMatrix_apply, bS.coe_toBasis, bS.coe_toBasis_repr_apply, bS.repr_apply_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  change ⟪bS i, ⟨(bS j : H) + P_S (A (P_S (bS j : H))), _⟩⟫_ℂ =
    (if i = j then 1 else 0) + ⟪b i.1, A (b j.1)⟫_ℂ
  have hP_bj : P_S (b j.1) = b j.1 :=
    (Submodule.starProjection_eq_self_iff (K := W)).2 (Submodule.subset_span ⟨j.1, j.2, rfl⟩)
  rw [Submodule.coe_inner, inner_add_right, hbS_apply, hbS_apply, hP_bj]
  have hPi_inner (y : H) : ⟪b i.1, P_S y⟫_ℂ = ⟪b i.1, y⟫_ℂ := by
    have horth := Submodule.starProjection_inner_eq_zero (K := W) y (b i.1)
      (Submodule.subset_span ⟨i.1, i.2, rfl⟩)
    rw [← inner_conj_symm (y - P_S y) (b i.1), map_eq_zero, inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  rw [hPi_inner]; congr 1
  by_cases hij : i = j
  · subst hij; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i.1]
  · rw [ite_eq_right hij]; exact b.orthonormal.2 fun h ↦ hij (Subtype.ext h)

/-- **Trace-norm convergence of finite-basis orthogonal compressions.** For any Hilbert basis `b`
of `H` and any trace-class operator `A : H →L[ℂ] H`, let
`P_S = (Submodule.span ℂ (b '' S)).starProjection`. Then
`(P_S ∘L A ∘L P_S - A).nuclearENorm → 0` along `Filter.atTop` on `Finset ι`. -/
theorem tendsto_nuclearENorm_starProjection_comp_starProjection_sub (b : HilbertBasis ι ℂ H)
    {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    Tendsto (fun S : Finset ι ↦
        ((Submodule.span ℂ (b '' (S : Set ι))).starProjection ∘L A ∘L
          (Submodule.span ℂ (b '' (S : Set ι))).starProjection - A).nuclearENorm)
      atTop (𝓝 0) := by
  classical
  let P : Finset ι → (H →L[ℂ] H) := fun S ↦ (Submodule.span ℂ (b '' (S : Set ι))).starProjection
  have hP_norm (S : Finset ι) : ‖P S‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa using Submodule.norm_starProjection_apply_le _ x
  have hP_enorm (S : Finset ι) : ‖P S‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal (hP_norm S)).trans_eq ENNReal.ofReal_one
  have hP_pt (v : H) : Tendsto (fun S : Finset ι ↦ ‖P S v - v‖) atTop (𝓝 0) := by
    have hmono : Monotone (fun S : Finset ι ↦ Submodule.span ℂ (b '' (S : Set ι))) :=
      fun _ _ hST ↦ Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 hST))
    have htop : ⊤ ≤ (⨆ S : Finset ι, Submodule.span ℂ (b '' (S : Set ι))).topologicalClosure := by
      refine b.dense_span.ge.trans (Submodule.topologicalClosure_mono ?_)
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem {i}
        (Submodule.subset_span ⟨i, Finset.mem_singleton_self i, rfl⟩)
    simpa [tendsto_iff_norm_sub_tendsto_zero] using
      Submodule.starProjection_tendsto_self _ hmono v htop
  suffices htoReal : Tendsto (fun S : Finset ι ↦ (P S ∘L A ∘L P S - A).nuclearENorm.toReal)
      atTop (𝓝 0) by
    have hfin (S : Finset ι) : (P S ∘L A ∘L P S - A).nuclearENorm ≠ ∞ :=
      (nuc_sub_lt ((nuclearENorm_comp_comp_le (P S) A (P S)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hA) eNorm_lt_top)) hA).ne
    have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htoReal
    rw [ENNReal.ofReal_zero] at hof
    exact hof.congr fun S ↦ ENNReal.ofReal_toReal (hfin S)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨Fseq, hFseq_fd, hFseq_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  obtain ⟨N, hN⟩ := (hFseq_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  let F₀ := Fseq N
  have hF₀_fd := hFseq_fd N
  have hF₀_lt : F₀.nuclearENorm < ∞ := nuc_lt_of_fd hF₀_fd
  have hAF₀_lt : (A - F₀).nuclearENorm < ∞ := nuc_sub_lt hA hF₀_lt
  have hAF₀_le : (A - F₀).nuclearENorm.toReal < ε / 4 := by rwa [← neg_sub, nuclearENorm_neg]
  let W₀ := LinearMap.range F₀.toLinearMap
  have : CompleteSpace W₀ := FiniteDimensional.completeSpace ℂ W₀
  let b₀ := stdOrthonormalBasis ℂ W₀
  have hF₀_eq : F₀ = ∑ k, rankOne ℂ (b₀ k : H) (adjoint F₀ (b₀ k : H)) := by
    ext x
    have hval := congrArg W₀.subtype (b₀.sum_repr ⟨F₀ x, ⟨x, rfl⟩⟩)
    simp only [map_sum, map_smul, Submodule.coe_subtype, b₀.repr_apply_apply,
      Submodule.coe_inner, FunLike.coe_sum, Finset.sum_apply, rankOne_apply] at hval ⊢
    rw [← hval]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [adjoint_inner_left]
  let yk := fun k ↦ adjoint F₀ (b₀ k : H)
  have hF₀_lim : Tendsto (fun S : Finset ι ↦ (P S ∘L F₀ ∘L P S - F₀).nuclearENorm.toReal)
      atTop (𝓝 0) := by
    have hterm_lim : Tendsto (fun S : Finset ι ↦
        ∑ k, (‖P S (b₀ k : H) - (b₀ k : H)‖ * ‖yk k‖ + ‖P S (yk k) - yk k‖)) atTop (𝓝 0) :=
      tendsto_sum_zero Finset.univ fun k _ ↦ by
        simpa using ((hP_pt (b₀ k : H)).mul_const ‖yk k‖).add (hP_pt (yk k))
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_) hterm_lim
    have hsum_eq : P S ∘L F₀ ∘L P S - F₀ = ∑ k,
        (rankOne ℂ (P S (b₀ k : H) - (b₀ k : H)) (P S (yk k)) +
          rankOne ℂ (b₀ k : H) (P S (yk k) - yk k)) := by
      conv_lhs => rw [hF₀_eq]
      ext x
      simp only [sub_apply, comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum, rankOne_apply,
        add_apply, map_smul, smul_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hinner : ⟪yk k, P S x⟫_ℂ = ⟪P S (yk k), x⟫_ℂ :=
        (Submodule.inner_starProjection_left_eq_right _ (yk k) x).symm
      dsimp only [yk] at hinner
      rw [hinner, inner_sub_left, sub_smul]; abel
    rw [hsum_eq]
    have hle1 := nuclearENorm_sum_le Finset.univ fun k ↦
      rankOne ℂ (P S (b₀ k : H) - (b₀ k : H)) (P S (yk k)) +
        rankOne ℂ (b₀ k : H) (P S (yk k) - yk k)
    have hle2 : (∑ k, (rankOne ℂ (P S (b₀ k : H) - (b₀ k : H)) (P S (yk k)) +
          rankOne ℂ (b₀ k : H) (P S (yk k) - yk k)).nuclearENorm) ≤
        ∑ k, ENNReal.ofReal (‖P S (b₀ k : H) - (b₀ k : H)‖ * ‖yk k‖ + ‖P S (yk k) - yk k‖) := by
      refine Finset.sum_le_sum fun k _ ↦ (nuclearENorm_add_le _ _).trans ?_
      have hb₀_norm : ‖(b₀ k : H)‖ = 1 := b₀.orthonormal.1 k
      rw [nuclearENorm_rankOne, nuclearENorm_rankOne, ← ofReal_norm, ← ofReal_norm,
        ← ofReal_norm, ← ofReal_norm, hb₀_norm, ENNReal.ofReal_one, one_mul]
      have hPy : ‖P S (yk k)‖ ≤ ‖yk k‖ :=
        (le_opNorm (P S) (yk k)).trans
          ((mul_le_mul_of_nonneg_right (hP_norm S) (norm_nonneg _)).trans_eq (one_mul _))
      calc ENNReal.ofReal ‖P S (b₀ k : H) - (b₀ k : H)‖ * ENNReal.ofReal ‖P S (yk k)‖ +
            ENNReal.ofReal ‖P S (yk k) - yk k‖
          ≤ ENNReal.ofReal ‖P S (b₀ k : H) - (b₀ k : H)‖ * ENNReal.ofReal ‖yk k‖ +
              ENNReal.ofReal ‖P S (yk k) - yk k‖ :=
            add_le_add_left (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hPy)) _
        _ = ENNReal.ofReal (‖P S (b₀ k : H) - (b₀ k : H)‖ * ‖yk k‖ + ‖P S (yk k) - yk k‖) := by
            rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (by positivity)
              (norm_nonneg _)]
    have htot := (hle1.trans hle2).trans_eq
      (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity).symm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
      (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity))
  filter_upwards [hF₀_lim.eventually (gt_mem_nhds (half_pos hε))] with S hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hPAF₀ : (P S ∘L (A - F₀) ∘L P S).nuclearENorm ≤ (A - F₀).nuclearENorm := by
    calc (P S ∘L (A - F₀) ∘L P S).nuclearENorm
        ≤ ‖P S‖ₑ * (A - F₀).nuclearENorm * ‖P S‖ₑ := nuclearENorm_comp_comp_le _ _ _
      _ ≤ 1 * (A - F₀).nuclearENorm * 1 :=
        mul_le_mul' (mul_le_mul' (hP_enorm S) le_rfl) (hP_enorm S)
      _ = (A - F₀).nuclearENorm := by rw [one_mul, mul_one]
  have hPAF₀_lt := hPAF₀.trans_lt hAF₀_lt
  have h1_lt := nuc_sub_lt hPAF₀_lt hAF₀_lt
  have h2_lt := nuc_sub_lt ((nuclearENorm_comp_comp_le (P S) F₀ (P S)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hF₀_lt) eNorm_lt_top)) hF₀_lt
  rw [show P S ∘L A ∘L P S - A =
    (P S ∘L (A - F₀) ∘L P S - (A - F₀)) + (P S ∘L F₀ ∘L P S - F₀) by ext x; simp; abel]
  linarith [nuc_add_toReal_le h1_lt h2_lt, nuc_sub_toReal_le hPAF₀_lt hAF₀_lt,
    ENNReal.toReal_mono hAF₀_lt.ne hPAF₀]

/-- **Finite-basis matrix-determinant limit for the Fredholm determinant.** For every Hilbert basis
`b : HilbertBasis ι ℂ H` and every trace-class operator `A : H →L[ℂ] H`, the finite principal
minor determinants `det(I_S + (⟪b i, A (b j)⟫)_{i, j ∈ S})` converge to `A.hilbertFredholmDet` along
`Filter.atTop` on `Finset ι`. -/
theorem tendsto_det_one_add_matrix_hilbertBasis [DecidableEq ι] (b : HilbertBasis ι ℂ H)
    {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    Tendsto (fun S : Finset ι ↦ ((1 : Matrix S S ℂ) + Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).det)
      atTop (𝓝 A.hilbertFredholmDet) := by
  let P : Finset ι → (H →L[ℂ] H) := fun S ↦ (Submodule.span ℂ (b '' (S : Set ι))).starProjection
  have hPS_lt (S : Finset ι) : (P S ∘L A ∘L P S).nuclearENorm < ∞ :=
    (nuclearENorm_comp_comp_le (P S) A (P S)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hA) eNorm_lt_top)
  have hlim_toReal : Tendsto (fun S : Finset ι ↦ (P S ∘L A ∘L P S - A).nuclearENorm.toReal)
      atTop (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_nuclearENorm_starProjection_comp_starProjection_sub b hA)
    rwa [ENNReal.toReal_zero] at hc
  exact (tendsto_fredholmDet_of_tendsto_nuclearENorm hA (Eventually.of_forall hPS_lt)
    hlim_toReal).congr fun S ↦ fredholmDet_starProjection_comp_starProjection b A S

/-- **Infinite-product formula for diagonal trace-class operators.** If `A : H →L[ℂ] H` is diagonal
in a Hilbert basis `b : HilbertBasis ι ℂ H` with summable eigenvalues `c : ι → ℂ`, then `A` is
trace-class, `fun i ↦ 1 + c i` is multipliable, and `A.hilbertFredholmDet = ∏' i, (1 + c i)`. -/
theorem fredholmDet_eq_tprod_of_hilbertBasis_diagonal (b : HilbertBasis ι ℂ H)
    {A : H →L[ℂ] H} {c : ι → ℂ} (hc : Summable fun i ↦ ‖c i‖)
    (hA_diag : ∀ i, A (b i) = c i • b i) :
    A.nuclearENorm < ∞ ∧ Multipliable (fun i ↦ 1 + c i) ∧
      A.hilbertFredholmDet = ∏' i, (1 + c i) := by
  classical
  have hsm : Summable (fun i ↦ c i • rankOne ℂ (b i) (b i)) :=
    .of_norm_bounded (g := fun i ↦ ‖c i‖) hc fun i ↦ by
      rw [norm_smul]
      calc ‖c i‖ * ‖rankOne ℂ (b i) (b i)‖
          ≤ ‖c i‖ * (‖b i‖ * ‖b i‖) := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
              rw [rankOne_apply, norm_smul]
              calc ‖⟪b i, x⟫_ℂ‖ * ‖b i‖ ≤ (‖b i‖ * ‖x‖) * ‖b i‖ :=
                  mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
                _ = ‖b i‖ * ‖b i‖ * ‖x‖ := by ring) (norm_nonneg _)
        _ = ‖c i‖ := by rw [b.orthonormal.1 i, mul_one, mul_one]
  have hsum_op : HasSum (fun i ↦ c i • rankOne ℂ (b i) (b i)) A := by
    suffices heq : (∑' i, c i • rankOne ℂ (b i) (b i)) = A from heq ▸ hsm.hasSum
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have h_on_b (j : ι) : (∑' i, c i • rankOne ℂ (b i) (b i)) (b j) = A (b j) := by
      rw [hA_diag j]
      have happ := (hsm.hasSum.mapL (ContinuousLinearMap.apply ℂ H (b j))).tsum_eq.symm
      change (∑' i, c i • rankOne ℂ (b i) (b i)) (b j) =
        ∑' i, (c i • rankOne ℂ (b i) (b i)) (b j) at happ
      rw [happ, tsum_eq_single j]
      · simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
      · intro i hij; simp [b.orthonormal.2 hij]
    let D_op : H →L[ℂ] H := (∑' i, c i • rankOne ℂ (b i) (b i)) - A
    have hker : (Submodule.span ℂ (Set.range b) : Set H) ⊆ LinearMap.ker D_op.toLinearMap := by
      change Submodule.span ℂ (Set.range b) ≤ LinearMap.ker D_op.toLinearMap
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [D_op, LinearMap.mem_ker, h_on_b j]
    have hclosed : IsClosed (LinearMap.ker D_op.toLinearMap : Set H) :=
      isClosed_singleton.preimage D_op.continuous
    have hcl : (Submodule.span ℂ (Set.range b)).topologicalClosure ≤
        LinearMap.ker D_op.toLinearMap :=
      closure_minimal hker hclosed
    have htop : (⊤ : Submodule ℂ H) ≤ LinearMap.ker D_op.toLinearMap := b.dense_span.ge.trans hcl
    exact sub_eq_zero.1 (htop trivial)
  have hA_lt : A.nuclearENorm < ∞ := by
    refine (nuclearENorm_le_tsum_of_hasSum hsum_op).trans_lt ?_
    have heq : (fun i ↦ (c i • rankOne ℂ (b i) (b i)).nuclearENorm) =
        fun i ↦ ENNReal.ofReal ‖c i‖ := by
      ext i; rw [nuclearENorm_smul, nuclearENorm_rankOne, ← ofReal_norm, ← ofReal_norm,
        b.orthonormal.1 i, ENNReal.ofReal_one, mul_one, mul_one]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hc]
    exact ENNReal.ofReal_lt_top
  have hmult : Multipliable (fun i ↦ 1 + c i) := multipliable_one_add_of_summable hc
  refine ⟨hA_lt, hmult, ?_⟩
  refine tendsto_nhds_unique ((tendsto_det_one_add_matrix_hilbertBasis b hA_lt).congr fun S ↦ ?_)
    hmult.hasProd
  have hdiag : ((1 : Matrix S S ℂ) + Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ) =
      Matrix.diagonal (fun i : S ↦ 1 + c i.1) := by
    ext i j
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply, hA_diag j.1,
      inner_smul_right]
    by_cases hij : i = j
    · subst hij; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i.1]
    · rw [ite_eq_right hij, ite_eq_right hij, b.orthonormal.2 (fun h ↦ hij (Subtype.ext h)),
        mul_zero, add_zero]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_coe_sort S (fun i ↦ 1 + c i)

end BasisAndDiagonal

/-! ### Invertibility criterion and rank-one perturbation formulas -/

section InvertibilityAndRankOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Invertibility criterion for the Fredholm determinant.** For every trace-class operator
`A : H →L[ℂ] H`, `1 + A` is invertible in `H →L[ℂ] H` if and only if `A.hilbertFredholmDet ≠ 0`. -/
theorem isUnit_one_add_iff_fredholmDet_ne_zero {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    IsUnit (1 + A) ↔ A.hilbertFredholmDet ≠ 0 := by
  refine ⟨fun ⟨u, hu_eq⟩ ↦ ?_, fun hne ↦ ?_⟩
  · let B : H →L[ℂ] H := -(u.inv ∘L A)
    have hB : B.nuclearENorm < ∞ := by
      dsimp only [B]; rw [nuclearENorm_neg]
      exact (nuc_comp_left_le u.inv A).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hA)
    have hAB : A + B + A ∘L B = 0 := by
      have huv (y : H) : (u : H →L[ℂ] H) (u.inv y) = y :=
        congrArg (fun T : H →L[ℂ] H ↦ T y) u.val_inv
      have hmul : (1 + A) ∘L (1 + B) = 1 := by
        ext x
        have hux : (1 + A) (u.inv (A x)) = A x := hu_eq ▸ huv (A x)
        change (1 + A) (x + B x) = x
        dsimp only [B]
        rw [map_add, neg_apply, comp_apply, map_neg, hux]
        change x + A x + -A x = x; abel
      have hexp : (1 + A) ∘L (1 + B) = 1 + (A + B + A ∘L B) := by ext x; simp; abel
      exact add_left_cancel ((hmul ▸ hexp).symm.trans (add_zero 1).symm)
    exact left_ne_zero_of_mul_eq_one
      (by rw [← fredholmDet_mul_formula hA hB, hAB, hilbertFredholmDet_zero])
  · by_contra hnot
    have hcomp : IsCompactOperator A := A.isCompactOperator_of_nuclearENorm_ne_top hA.ne
    have hnot_res : (-1 : ℂ) ∉ resolventSet ℂ A := fun hu ↦ by
      apply hnot
      have heq : 1 + A = -((algebraMap ℂ (H →L[ℂ] H) (-1)) - A) := by
        ext x; change x + A x = -((-1 : ℂ) • x - A x); simp [sub_eq_add_neg, add_comm]
      rw [heq]
      exact (spectrum.mem_resolventSet_iff.1 hu).neg
    obtain ⟨w, hw_mem, hw_ne⟩ :=
      ((hcomp.hasEigenvalue_or_mem_resolventSet (by norm_num : (-1 : ℂ) ≠ 0)).resolve_right
        hnot_res).exists_hasEigenvector
    have hAw : A w = -w := by simpa [Module.End.mem_eigenspace_iff] using hw_mem
    have h1Aw : (1 + A) w = 0 := by simp [add_apply, hAw]
    let v : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw_ne)]
    have h1Av : (1 + A) v = 0 := by rw [map_smul, h1Aw, smul_zero]
    let B : H →L[ℂ] H := -rankOne ℂ v v
    have hB : B.nuclearENorm < ∞ := by
      dsimp only [B]; rw [nuclearENorm_neg, nuclearENorm_rankOne]
      exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top
    have hAB : A + B + A ∘L B = A := by
      ext x
      have hvx : B x + A (B x) = -((1 + A) (rankOne ℂ v v x)) := by
        change -rankOne ℂ v v x + A (-rankOne ℂ v v x) =
          -(rankOne ℂ v v x + A (rankOne ℂ v v x))
        rw [map_neg]; abel
      simp only [add_apply, comp_apply]
      rw [show A x + B x + A (B x) = A x + (B x + A (B x)) by abel, hvx, rankOne_apply, map_smul,
        h1Av, smul_zero, neg_zero, add_zero]
    have hB_det : B.hilbertFredholmDet = 0 := by
      rw [← show rankOne ℂ v (-v) = B by ext x; simp [B, rankOne_apply], fredholmDet_rankOne,
        inner_neg_left, inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
    exact hne (by rw [← hAB, fredholmDet_mul_formula hA hB, hB_det, mul_zero])

/-- **Rank-one perturbation formula for the Fredholm determinant (addition).** If `A : H →L[ℂ] H`
is trace-class and `u : (H →L[ℂ] H)ˣ` satisfies `↑u = 1 + A`, then
`(A + rankOne ℂ x y).hilbertFredholmDet = A.hilbertFredholmDet * (1 + ⟪y, u.inv x⟫_ℂ)`. -/
theorem fredholmDet_add_rankOne {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {u : (H →L[ℂ] H)ˣ} (hu : (u : H →L[ℂ] H) = 1 + A) (x y : H) :
    (A + rankOne ℂ x y).hilbertFredholmDet = A.hilbertFredholmDet * (1 + ⟪y, u.inv x⟫_ℂ) := by
  let B : H →L[ℂ] H := rankOne ℂ (u.inv x) y
  have hB : B.nuclearENorm < ∞ := by
    dsimp only [B]; rw [nuclearENorm_rankOne]; exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top
  have hAB : A + B + A ∘L B = A + rankOne ℂ x y := by
    have huv : (1 + A) (u.inv x) = x := hu ▸ congrArg (fun T : H →L[ℂ] H ↦ T x) u.val_inv
    ext z
    have h1 : B z + A (B z) = rankOne ℂ x y z := by
      change (1 + A) (B z) = rankOne ℂ x y z
      rw [rankOne_apply, map_smul, huv, rankOne_apply]
    change A z + B z + A (B z) = A z + rankOne ℂ x y z
    rw [add_assoc, h1]
  rw [← hAB, fredholmDet_mul_formula hA hB, fredholmDet_rankOne]

/-- **Rank-one perturbation formula for the Fredholm determinant (subtraction).** If `A : H →L[ℂ] H`
is trace-class and `u : (H →L[ℂ] H)ˣ` satisfies `↑u = 1 + A`, then
`(A - rankOne ℂ x y).hilbertFredholmDet = A.hilbertFredholmDet * (1 - ⟪y, u.inv x⟫_ℂ)`. -/
theorem fredholmDet_sub_rankOne {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {u : (H →L[ℂ] H)ˣ} (hu : (u : H →L[ℂ] H) = 1 + A) (x y : H) :
    (A - rankOne ℂ x y).hilbertFredholmDet = A.hilbertFredholmDet * (1 - ⟪y, u.inv x⟫_ℂ) := by
  rw [show A - rankOne ℂ x y = A + rankOne ℂ x (-y) by ext z; simp [sub_eq_add_neg, rankOne_apply],
    fredholmDet_add_rankOne hA hu x (-y), inner_neg_left, sub_eq_add_neg]

end InvertibilityAndRankOne

/-! ### First-order trace remainder and Jacobi's variational derivative formula -/

section JacobiFormula

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma hasDerivAt_det_one_add_smul_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    HasDerivAt (fun z : ℂ ↦ ((1 : Matrix (Fin m) (Fin m) ℂ) + z • M).det) M.trace 0 := by
  let a : Equiv.Perm (Fin m) → Fin m → ℂ := fun σ i ↦ (1 : Matrix (Fin m) (Fin m) ℂ) (σ i) i
  have hdet (z : ℂ) : ((1 : Matrix (Fin m) (Fin m) ℂ) + z • M).det =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, (a σ i + z * M (σ i) i) := by
    rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; rfl
  have hterm_deriv (σ : Equiv.Perm (Fin m)) (i : Fin m) :
      HasDerivAt (fun z : ℂ ↦ a σ i + z * M (σ i) i) (M (σ i) i) 0 := by
    have hd := (hasDerivAt_const (0 : ℂ) (a σ i)).add
      ((hasDerivAt_id (0 : ℂ)).mul_const (M (σ i) i))
    rw [zero_add, one_mul] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hstep : HasDerivAt
      (fun z : ℂ ↦ ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, (a σ i + z * M (σ i) i))
      (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
        ∑ i ∈ Finset.univ,
          (∏ j ∈ Finset.univ.erase i, (a σ j + 0 * M (σ j) j)) * M (σ i) i) 0 := by
    refine HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.const_mul _ ?_
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ hterm_deriv σ i)
  have hval : (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
      ∑ i ∈ Finset.univ, (∏ j ∈ Finset.univ.erase i, (a σ j + 0 * M (σ j) j)) * M (σ i) i) =
      M.trace := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, zero_mul, add_zero,
        Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hprod1 : (∏ j ∈ Finset.univ.erase i, a 1 j) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by
          change (1 : Matrix (Fin m) (Fin m) ℂ) j j = 1
          exact Matrix.one_apply_eq j
      rw [hprod1, one_mul]; rfl
    · intro σ _ hσ1
      obtain ⟨k, hk⟩ : ∃ k : Fin m, σ k ≠ k := by
        by_contra hall; push Not at hall; exact hσ1 (Equiv.ext hall)
      suffices hzero : (∑ i ∈ Finset.univ,
          (∏ j ∈ Finset.univ.erase i, (a σ j + 0 * M (σ j) j)) * M (σ i) i) = 0 by
        rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hik : i = k
      · subst hik
        have hssk : σ (σ i) ≠ σ i := fun h ↦ hk (σ.injective h)
        have h0_sk : a σ (σ i) + 0 * M (σ (σ i)) (σ i) = 0 := by
          dsimp only [a]; rw [zero_mul, add_zero, Matrix.one_apply_ne hssk]
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) h0_sk, zero_mul]
      · have h0_k : a σ k + 0 * M (σ k) k = 0 := by
          dsimp only [a]; rw [zero_mul, add_zero, Matrix.one_apply_ne hk]
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ _⟩) h0_k,
          zero_mul]
    · simp
  exact hval ▸ hstep.congr_of_eventuallyEq (Eventually.of_forall hdet)

private lemma norm_fredholmDet_smul_sub_one_add_trace_le_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) (z : ℂ) :
    ‖(z • F).hilbertFredholmDet - (1 + z * F.operatorTrace)‖ ≤
      ‖z‖ ^ 2 * F.nuclearENorm.toReal ^ 2 * Real.exp (‖z‖ * F.nuclearENorm.toReal + 2) := by
  classical
  by_cases hF0 : F = 0
  · subst hF0; simp
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hF_fin : F.nuclearENorm < ∞ := nuc_lt_of_fd hF
  have hd_pos : 0 < F.nuclearENorm.toReal :=
    ENNReal.toReal_pos (mt (nuclearENorm_eq_zero F).1 hF0) hF_fin.ne
  let W := LinearMap.range F.toLinearMap
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let bW := stdOrthonormalBasis ℂ W
  let T₁ : W →ₗ[ℂ] W := F.toLinearMap.restrict (p := W) fun x _ ↦ ⟨x, rfl⟩
  let M : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    LinearMap.toMatrix bW.toBasis bW.toBasis T₁
  have hp_eq (w : ℂ) : (w • F).hilbertFredholmDet = ((1 : Matrix _ _ ℂ) + w • M).det := by
    have hwW : LinearMap.range (w • F).toLinearMap ≤ W := by
      rintro _ ⟨x, rfl⟩; exact W.smul_mem w ⟨x, rfl⟩
    rw [fredholmDet_eq_det_restrict hwW, ← LinearMap.det_toMatrix bW.toBasis]
    congr 1; ext i j
    rw [LinearMap.toMatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
    dsimp only [M]; rw [LinearMap.toMatrix_apply]
    have hval : ((1 + w • F).toLinearMap.restrict (p := W)
        (fun x hx ↦ by simpa using W.add_mem hx (hwW ⟨x, rfl⟩))) (bW.toBasis j) =
        bW.toBasis j + w • T₁ (bW.toBasis j) := Subtype.ext rfl
    rw [hval, map_add, map_smul, bW.toBasis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hM_trace : M.trace = F.operatorTrace := by
    have hF_sum : F = ∑ i, rankOne ℂ (bW i : H) (adjoint F (bW i : H)) := by
      ext x
      have hFPW : W.starProjection (F x) = F x :=
        Submodule.starProjection_eq_self_iff.2 ⟨x, rfl⟩
      rw [← hFPW, bW.starProjection_eq_sum_rankOne]
      simp only [FunLike.coe_sum, Finset.sum_apply, rankOne_apply, adjoint_inner_left]
    have htrF : F.operatorTrace = ∑ i, ⟪(bW i : H), F (bW i : H)⟫_ℂ := by
      conv_lhs => rw [hF_sum]
      have hmem (i : Fin (Module.finrank ℂ W)) :=
        rankOne_mem_traceClass (𝕜 := ℂ) (bW i : H) (adjoint F (bW i : H))
      have hsum_tr : ∀ s : Finset (Fin (Module.finrank ℂ W)),
          (∑ i ∈ s, rankOne ℂ (bW i : H) (adjoint F (bW i : H))).operatorTrace =
            ∑ i ∈ s, ⟪(bW i : H), F (bW i : H)⟫_ℂ ∧
          (∑ i ∈ s, rankOne ℂ (bW i : H) (adjoint F (bW i : H))) ∈
            ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
        intro s; induction s using Finset.induction_on with
        | empty => exact ⟨by simp [operatorTrace_def], Submodule.zero_mem _⟩
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact ⟨by rw [operatorTrace_add_of_mem_traceClass (hmem a) ih.2, ih.1,
            operatorTrace_rankOne, adjoint_inner_left], Submodule.add_mem _ (hmem a) ih.2⟩
      exact (hsum_tr Finset.univ).1
    rw [htrF, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [Matrix.diag, M]
    rw [LinearMap.toMatrix_apply, bW.coe_toBasis, bW.coe_toBasis_repr_apply, bW.repr_apply_apply]
    rfl
  let p : ℂ → ℂ := fun w ↦ ((1 : Matrix _ _ ℂ) + w • M).det
  let h : ℂ → ℂ := fun w ↦ p w - (1 + w * M.trace)
  have hp_diff : Differentiable ℂ p := by
    have hdet (w : ℂ) : p w = ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ W)),
        (Equiv.Perm.sign σ : ℂ) * ∏ i, ((1 : Matrix _ _ ℂ) (σ i) i + w * M (σ i) i) := by
      dsimp only [p]; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]; rfl
    rw [funext hdet]
    exact Differentiable.fun_sum fun _ _ ↦ Differentiable.const_mul
      (Differentiable.fun_finsetProd fun _ _ ↦
        (differentiable_const _).add (differentiable_id.mul_const _)) _
  have hh_diff : Differentiable ℂ h :=
    hp_diff.sub ((differentiable_const 1).add (differentiable_id.mul_const M.trace))
  have hh0 : h 0 = 0 := by simp [h, p]
  have hh'0 : deriv h 0 = 0 := by
    have hd : HasDerivAt h (M.trace - (0 + 1 * M.trace)) 0 :=
      (hasDerivAt_det_one_add_smul_zero M).sub
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add ((hasDerivAt_id (0 : ℂ)).mul_const M.trace))
    rw [hd.deriv]; ring
  have hderiv_h (w : ℂ) : deriv h w = deriv p w - M.trace := by
    have hd : HasDerivAt (fun ζ : ℂ ↦ 1 + ζ * M.trace) (0 + 1 * M.trace) w :=
      (hasDerivAt_const w (1 : ℂ)).add ((hasDerivAt_id w).mul_const M.trace)
    rw [zero_add, one_mul] at hd
    exact ((hp_diff w).hasDerivAt.sub hd).deriv
  have hderiv2_h (w : ℂ) : deriv (deriv h) w = iteratedDeriv 2 p w := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hderiv_h, deriv_sub_const]
  let d := F.nuclearENorm.toReal
  let R := d⁻¹
  have hp2_bound (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) ‖z‖) :
      ‖deriv (deriv h) w‖ ≤ 2 * d ^ 2 * Real.exp (‖z‖ * d + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [hderiv2_h]
    refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (inv_pos.2 hd_pos : 0 < R)
      hp_diff.diffContOnCl (c := w) (C := Real.exp (‖z‖ * d + 1)) fun ζ hζ ↦ ?_).trans_eq ?_
    · change ‖((1 : Matrix _ _ ℂ) + ζ • M).det‖ ≤ _
      rw [← hp_eq ζ]
      have hζ_lt : (ζ • F).nuclearENorm < ∞ := by
        rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hF_fin
      refine (norm_fredholmDet_le_exp hζ_lt).trans (Real.exp_le_exp.2 ?_)
      have hdist : ‖ζ - w‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
      have hζ_norm : ‖ζ‖ ≤ ‖z‖ + R := by
        calc ‖ζ‖ = ‖(ζ - w) + w‖ := by ring_nf
          _ ≤ ‖ζ - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ ‖z‖ + R := by linarith
      rw [nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg _)]
      exact (mul_le_mul_of_nonneg_right hζ_norm hd_pos.le).trans_eq
        (by rw [add_mul, inv_mul_cancel₀ hd_pos.ne'])
    · change (Nat.factorial 2 : ℝ) * Real.exp (‖z‖ * d + 1) / d⁻¹ ^ 2 = _
      rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num, inv_pow, div_inv_eq_mul]; ring
  have hh'_diff : Differentiable ℂ (deriv h) := hh_diff.contDiff.differentiable_deriv_two
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ‖z‖ :=
    Metric.mem_closedBall_self (norm_nonneg z)
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) ‖z‖ := by simp [Metric.mem_closedBall]
  have hh'_le (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) ‖z‖) :
      ‖deriv h w‖ ≤ (2 * d ^ 2 * Real.exp (‖z‖ * d + 1)) * ‖z‖ := by
    have hm1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (s := Metric.closedBall (0 : ℂ) ‖z‖) (fun ζ _ ↦ hh'_diff ζ) hp2_bound
      (convex_closedBall 0 ‖z‖) h0_mem hw
    rw [hh'0, sub_zero, sub_zero] at hm1
    have hw_le : ‖w‖ ≤ ‖z‖ := by simpa [Metric.mem_closedBall] using hw
    exact hm1.trans (mul_le_mul_of_nonneg_left hw_le (by positivity))
  have hh_le := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (s := Metric.closedBall (0 : ℂ) ‖z‖) (fun w _ ↦ hh_diff w) hh'_le
    (convex_closedBall 0 ‖z‖) h0_mem hz_mem
  rw [hh0, sub_zero, sub_zero] at hh_le
  rw [hp_eq z, ← hM_trace]
  calc ‖h z‖ ≤ (2 * d ^ 2 * Real.exp (‖z‖ * d + 1)) * ‖z‖ * ‖z‖ := hh_le
    _ = ‖z‖ ^ 2 * d ^ 2 * (2 * Real.exp (‖z‖ * d + 1)) := by ring
    _ ≤ ‖z‖ ^ 2 * d ^ 2 * Real.exp (‖z‖ * d + 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc 2 * Real.exp (‖z‖ * d + 1)
          ≤ Real.exp 1 * Real.exp (‖z‖ * d + 1) :=
            mul_le_mul_of_nonneg_right h2exp (Real.exp_nonneg _)
        _ = Real.exp (‖z‖ * d + 2) := by rw [← Real.exp_add]; ring_nf

/-- **Quadratic first-order trace expansion of the Fredholm determinant.** For every trace-class
operator `A : H →L[ℂ] H` and `z : ℂ`, `‖(z • A).hilbertFredholmDet - (1 + z * A.operatorTrace)‖` is
bounded by `‖z‖ ^ 2 * A.nuclearENorm.toReal ^ 2 * Real.exp (‖z‖ * A.nuclearENorm.toReal + 2)`. -/
theorem norm_fredholmDet_smul_sub_one_add_mul_operatorTrace_le
    {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) (z : ℂ) :
    ‖(z • A).hilbertFredholmDet - (1 + z * A.operatorTrace)‖ ≤
      ‖z‖ ^ 2 * A.nuclearENorm.toReal ^ 2 * Real.exp (‖z‖ * A.nuclearENorm.toReal + 2) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  have hF_fin (n : ℕ) := nuc_lt_of_fd (hF_fd n)
  have hzA : (z • A).nuclearENorm < ∞ := by
    rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA
  have hzF (n : ℕ) : (z • F n).nuclearENorm < ∞ := by
    rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top (hF_fin n)
  have hzF_lim : Tendsto (fun n ↦ (z • F n - z • A).nuclearENorm.toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ by rw [← smul_sub, nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg _)]) (by simpa using hF_lim.const_mul ‖z‖)
  have hdet_lim := tendsto_fredholmDet_of_tendsto_nuclearENorm hzA
    (Eventually.of_forall hzF) hzF_lim
  have htr_lim : Tendsto (fun n ↦ (F n).operatorTrace) atTop (𝓝 A.operatorTrace) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hF_lim
    have hadd := operatorTrace_add_of_mem_traceClass
      (mem_traceClass_of_lt (nuc_sub_lt (hF_fin n) hA)) (mem_traceClass_of_lt hA)
    rw [sub_add_cancel] at hadd
    have hsub_tr : (F n).operatorTrace - A.operatorTrace = (F n - A).operatorTrace := by
      linear_combination hadd
    rw [hsub_tr]
    exact norm_operatorTrace_le_nuclearENorm (mem_traceClass_of_lt (nuc_sub_lt (hF_fin n) hA))
  have hFn_nlim : Tendsto (fun n ↦ (F n).nuclearENorm.toReal) atTop (𝓝 A.nuclearENorm.toReal) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hF_lim.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq, abs_lt]
    have h1 : (F n).nuclearENorm.toReal ≤
        (F n - A).nuclearENorm.toReal + A.nuclearENorm.toReal := by
      simpa using nuc_add_toReal_le (nuc_sub_lt (hF_fin n) hA) hA
    have h2 : A.nuclearENorm.toReal ≤
        (F n - A).nuclearENorm.toReal + (F n).nuclearENorm.toReal := by
      conv_lhs => rw [show A = F n - (F n - A) by abel]
      linarith [nuc_sub_toReal_le (hF_fin n) (nuc_sub_lt (hF_fin n) hA)]
    constructor <;> linarith
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp
    ((hFn_nlim.const_mul ‖z‖).add (tendsto_const_nhds (x := (2 : ℝ))))
  exact le_of_tendsto_of_tendsto
    (hdet_lim.sub ((tendsto_const_nhds (x := (1 : ℂ))).add (htr_lim.const_mul z))).norm
    (((hFn_nlim.pow 2).const_mul (‖z‖ ^ 2)).mul hexp_lim)
    (Eventually.of_forall fun n ↦ norm_fredholmDet_smul_sub_one_add_trace_le_of_fd (hF_fd n) z)

/-- **Derivative of `z ↦ (z • A).hilbertFredholmDet` at `z = 0`.** For every trace-class operator
`A : H →L[ℂ] H`, `HasDerivAt (fun z : ℂ ↦ (z • A).hilbertFredholmDet) A.operatorTrace 0`. -/
theorem hasDerivAt_fredholmDet_smul_zero {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    HasDerivAt (fun z : ℂ ↦ (z • A).hilbertFredholmDet) A.operatorTrace 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let d := A.nuclearENorm.toReal
  let K := d ^ 2 * Real.exp (d + 2) + 1
  have hK : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min zero_lt_one (div_pos hε hK))] with z hz
  have hz_lt : ‖z‖ < min 1 (ε / K) := by simpa [Metric.mem_ball] using hz
  have hz1 : ‖z‖ ≤ 1 := hz_lt.le.trans (min_le_left _ _)
  have hzε : ‖z‖ ≤ ε / K := hz_lt.le.trans (min_le_right _ _)
  rw [zero_add, zero_smul, hilbertFredholmDet_zero, smul_eq_mul, sub_sub]
  calc ‖(z • A).hilbertFredholmDet - (1 + z * A.operatorTrace)‖
      ≤ ‖z‖ ^ 2 * d ^ 2 * Real.exp (‖z‖ * d + 2) :=
        norm_fredholmDet_smul_sub_one_add_mul_operatorTrace_le hA z
    _ ≤ ‖z‖ ^ 2 * d ^ 2 * Real.exp (d + 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          nlinarith [ENNReal.toReal_nonneg (a := A.nuclearENorm)])) (by positivity)
    _ ≤ ‖z‖ * ((ε / K) * K) := by
        rw [show ‖z‖ ^ 2 * d ^ 2 * Real.exp (d + 2) = ‖z‖ * (‖z‖ * (d ^ 2 * Real.exp (d + 2))) by
          ring]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
        calc ‖z‖ * (d ^ 2 * Real.exp (d + 2)) ≤ ‖z‖ * K :=
            mul_le_mul_of_nonneg_left (by dsimp [K]; linarith) (norm_nonneg z)
          _ ≤ (ε / K) * K := mul_le_mul_of_nonneg_right hzε hK.le
    _ = ε * ‖z‖ := by rw [div_mul_cancel₀ _ hK.ne', mul_comm]

private lemma hasDerivAt_fredholmDet_scalar {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 (H →L[ℂ] H)] [IsScalarTower 𝕜 ℂ (H →L[ℂ] H)]
    (hnorm_alg : ∀ x : 𝕜, ‖algebraMap 𝕜 ℂ x‖ = ‖x‖)
    {A : 𝕜 → (H →L[ℂ] H)} {A' : H →L[ℂ] H} {x₀ : 𝕜}
    (hAx₀ : (A x₀).nuclearENorm < ∞) (hA' : A'.nuclearENorm < ∞)
    (hA_near : ∀ᶠ x in 𝓝 (0 : 𝕜), (A (x₀ + x)).nuclearENorm < ∞)
    (hdiff : Tendsto (fun x : 𝕜 ↦ (x⁻¹ • (A (x₀ + x) - A x₀) - A').nuclearENorm.toReal)
      (𝓝[≠] (0 : 𝕜)) (𝓝 0))
    {u : (H →L[ℂ] H)ˣ} (hu : (u : H →L[ℂ] H) = 1 + A x₀) :
    HasDerivAt (fun x : 𝕜 ↦ (A x).hilbertFredholmDet)
      ((A x₀).hilbertFredholmDet * (u.inv ∘L A').operatorTrace) x₀ := by
  let B : 𝕜 → (H →L[ℂ] H) := fun x ↦ u.inv ∘L (A (x₀ + x) - A x₀)
  let B' : H →L[ℂ] H := u.inv ∘L A'
  have huv (y : H) : (u : H →L[ℂ] H) (u.inv y) = y :=
    congrArg (fun T : H →L[ℂ] H ↦ T y) u.val_inv
  have hB' : B'.nuclearENorm < ∞ :=
    (nuc_comp_left_le u.inv A').trans_lt (ENNReal.mul_lt_top eNorm_lt_top hA')
  have hB_near : ∀ᶠ x in 𝓝 (0 : 𝕜), (B x).nuclearENorm < ∞ :=
    hA_near.mono fun _ hx ↦
      (nuc_comp_left_le u.inv _).trans_lt (ENNReal.mul_lt_top eNorm_lt_top (nuc_sub_lt hx hAx₀))
  have hsmul_alg (c : 𝕜) (L : H →L[ℂ] H) : c • L = (algebraMap 𝕜 ℂ c) • L :=
    algebra_compatible_smul ℂ c L
  have hB_diff : Tendsto (fun x : 𝕜 ↦ (x⁻¹ • B x - B').nuclearENorm.toReal)
      (𝓝[≠] (0 : 𝕜)) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun x ↦ ?_)
      (by simpa using hdiff.const_mul ‖u.inv‖)
    have hrew : x⁻¹ • B x - B' = u.inv ∘L (x⁻¹ • (A (x₀ + x) - A x₀) - A') := by
      ext y; rw [hsmul_alg, hsmul_alg]; simp [B, B']
    by_cases hx_lt : (x⁻¹ • (A (x₀ + x) - A x₀) - A').nuclearENorm < ∞
    · rw [hrew]
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hx_lt.ne)
        (nuc_comp_left_le u.inv _)
      rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hto
    · have htop : (x⁻¹ • (A (x₀ + x) - A x₀) - A').nuclearENorm = ∞ := top_unique (not_lt.1 hx_lt)
      have htop_B : (x⁻¹ • B x - B').nuclearENorm = ∞ := by
        by_contra hne; apply hx_lt
        have hback : x⁻¹ • (A (x₀ + x) - A x₀) - A' =
            (u : H →L[ℂ] H) ∘L (x⁻¹ • B x - B') := by
          ext y
          rw [hrew, comp_apply, comp_apply, huv]
        rw [hback]
        exact (nuc_comp_left_le (u : H →L[ℂ] H) _).trans_lt
          (ENNReal.mul_lt_top eNorm_lt_top (lt_top_iff_ne_top.2 hne))
      simp [htop, htop_B]
  have hB0 : B 0 = 0 := by simp [B]
  have ho : (fun x : 𝕜 ↦ (B x).hilbertFredholmDet - (x • B').hilbertFredholmDet) =o[𝓝 0]
      (fun x : 𝕜 ↦ x) := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    let C := Real.exp (B'.nuclearENorm.toReal + 2)
    have hC : 0 < C := Real.exp_pos _
    have hev_punc : ∀ᶠ x in 𝓝[≠] (0 : 𝕜),
        (x⁻¹ • B x - B').nuclearENorm.toReal < min 1 (ε / C) :=
      hB_diff.eventually (gt_mem_nhds (lt_min zero_lt_one (div_pos hε hC)))
    rw [eventually_nhdsWithin_iff] at hev_punc
    filter_upwards [hB_near, hev_punc,
      Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one] with x hx_lt hx_p hx_b
    by_cases hx0 : x = 0
    · subst hx0; simp [hB0]
    · specialize hx_p hx0
      have hx_norm1 : ‖x‖ ≤ 1 := (by simpa [Metric.mem_ball] using hx_b : ‖x‖ < 1).le
      have hxB' : (x • B').nuclearENorm < ∞ := by
        rw [hsmul_alg, nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hB'
      have hsub_eq : B x - x • B' = (algebraMap 𝕜 ℂ x) • (x⁻¹ • B x - B') := by
        rw [← hsmul_alg, smul_sub, smul_smul, mul_inv_cancel₀ hx0, one_smul]
      have hsub_to : (B x - x • B').nuclearENorm.toReal =
          ‖x‖ * (x⁻¹ • B x - B').nuclearENorm.toReal := by
        rw [hsub_eq, nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
          ENNReal.toReal_ofReal (norm_nonneg _), hnorm_alg]
      have hxB'_le : (x • B').nuclearENorm.toReal ≤ B'.nuclearENorm.toReal := by
        rw [hsmul_alg, nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
          ENNReal.toReal_ofReal (norm_nonneg _), hnorm_alg]
        exact mul_le_of_le_one_left ENNReal.toReal_nonneg hx_norm1
      have hBx_le : (B x).nuclearENorm.toReal ≤ B'.nuclearENorm.toReal + 1 := by
        have h1 : (B x).nuclearENorm.toReal ≤
            (B x - x • B').nuclearENorm.toReal + (x • B').nuclearENorm.toReal := by
          simpa using nuc_add_toReal_le (nuc_sub_lt hx_lt hxB') hxB'
        have h2 : (x⁻¹ • B x - B').nuclearENorm.toReal < 1 := lt_of_lt_of_le hx_p (min_le_left _ _)
        linarith [show ‖x‖ * (x⁻¹ • B x - B').nuclearENorm.toReal ≤ 1 by
          nlinarith [norm_nonneg x, ENNReal.toReal_nonneg (a := (x⁻¹ • B x - B').nuclearENorm)]]
      have hmax : max (B x).nuclearENorm.toReal (x • B').nuclearENorm.toReal + 1 ≤
          B'.nuclearENorm.toReal + 2 := by linarith [max_le hBx_le (hxB'_le.trans (by linarith))]
      have h2 : (x⁻¹ • B x - B').nuclearENorm.toReal ≤ ε / C := hx_p.le.trans (min_le_right _ _)
      calc ‖(B x).hilbertFredholmDet - (x • B').hilbertFredholmDet‖
          ≤ (‖x‖ * (ε / C)) * C :=
            (norm_fredholmDet_sub_le hx_lt hxB').trans <| by
              rw [hsub_to]
              exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg x))
                (Real.exp_le_exp.2 hmax) (Real.exp_nonneg _) (by positivity)
        _ = ε * ‖x‖ := by rw [mul_assoc, div_mul_cancel₀ _ hC.ne', mul_comm]
  have hB_deriv : HasDerivAt (fun x : 𝕜 ↦ (B x).hilbertFredholmDet) B'.operatorTrace 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hlin_d : HasDerivAt (fun x : 𝕜 ↦ (x • B').hilbertFredholmDet) B'.operatorTrace 0 := by
      let hclm : 𝕜 →L[𝕜] ℂ := (ContinuousLinearMap.id 𝕜 𝕜).smulRight (1 : ℂ)
      have heq : (hclm : 𝕜 → ℂ) = fun x : 𝕜 ↦ algebraMap 𝕜 ℂ x := by
        ext x; change x • (1 : ℂ) = algebraMap 𝕜 ℂ x; rw [Algebra.smul_def, mul_one]
      have halg : HasDerivAt (fun x : 𝕜 ↦ algebraMap 𝕜 ℂ x) 1 (0 : 𝕜) := by
        have hd := hclm.hasDerivAt (x := (0 : 𝕜))
        have h1 : hclm 1 = 1 := one_smul 𝕜 (1 : ℂ)
        rwa [h1, heq] at hd
      have h0 : algebraMap 𝕜 ℂ (0 : 𝕜) = 0 := map_zero _
      have hsc := HasDerivAt.scomp (0 : 𝕜) (h0 ▸ hasDerivAt_fredholmDet_smul_zero hB') halg
      rw [one_smul] at hsc
      exact hsc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp; rw [hsmul_alg])
    have hlin := hasDerivAt_iff_isLittleO_nhds_zero.1 hlin_d
    refine (ho.add hlin).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    simp only [zero_add, zero_smul, hilbertFredholmDet_zero, hB0]
    abel
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hmul := hasDerivAt_iff_isLittleO_nhds_zero.1 (hB_deriv.const_mul (A x₀).hilbertFredholmDet)
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [hB_near] with x hx
  have hid : A x₀ + B x + A x₀ ∘L B x = A (x₀ + x) := by
    ext y
    have h1 : B x y + A x₀ (B x y) = A (x₀ + x) y - A x₀ y := by
      change (1 + A x₀) (B x y) = (A (x₀ + x) - A x₀) y
      rw [← hu]; exact huv _
    change A x₀ y + B x y + A x₀ (B x y) = A (x₀ + x) y
    rw [add_assoc, h1]; abel
  simp only [zero_add, hB0, hilbertFredholmDet_zero, mul_one]
  rw [← hid, fredholmDet_mul_formula hAx₀ hx]

/-- **Complex Jacobi variational formula for the Fredholm determinant.** Let `A : ℂ → (H →L[ℂ] H)`
be a family of operators such that `A z₀` and `A'` are trace-class, `A (z₀ + w)` is trace-class for
`w` near `0`, `(w⁻¹ • (A (z₀ + w) - A z₀) - A').nuclearENorm.toReal → 0` as `w → 0` in `𝓝[≠] 0`,
and `u : (H →L[ℂ] H)ˣ` satisfies `↑u = 1 + A z₀`. Then `z ↦ (A z).hilbertFredholmDet` has derivative
`(A z₀).hilbertFredholmDet * (u.inv ∘L A').operatorTrace` at `z₀`. -/
theorem hasDerivAt_fredholmDet_of_tendsto_nuclearENorm
    {A : ℂ → (H →L[ℂ] H)} {A' : H →L[ℂ] H} {z₀ : ℂ}
    (hAz₀ : (A z₀).nuclearENorm < ∞) (hA' : A'.nuclearENorm < ∞)
    (hA_near : ∀ᶠ w in 𝓝 (0 : ℂ), (A (z₀ + w)).nuclearENorm < ∞)
    (hdiff : Tendsto (fun w : ℂ ↦ (w⁻¹ • (A (z₀ + w) - A z₀) - A').nuclearENorm.toReal)
      (𝓝[≠] (0 : ℂ)) (𝓝 0))
    {u : (H →L[ℂ] H)ˣ} (hu : (u : H →L[ℂ] H) = 1 + A z₀) :
    HasDerivAt (fun z : ℂ ↦ (A z).hilbertFredholmDet)
      ((A z₀).hilbertFredholmDet * (u.inv ∘L A').operatorTrace) z₀ :=
  hasDerivAt_fredholmDet_scalar (fun _ ↦ rfl) hAz₀ hA' hA_near hdiff hu

/-- **Real Jacobi variational formula for the Fredholm determinant.** Let `A : ℝ → (H →L[ℂ] H)`
be a real-parameter family such that `A t₀` and `A'` are trace-class, `A (t₀ + h)` is trace-class
for `h : ℝ` near `0`, `(h⁻¹ • (A (t₀ + h) - A t₀) - A').nuclearENorm.toReal → 0` as `h → 0` in
`𝓝[≠] 0`, and `u : (H →L[ℂ] H)ˣ` satisfies `↑u = 1 + A t₀`. Then `t ↦ (A t).hilbertFredholmDet` has
derivative `(A t₀).hilbertFredholmDet * (u.inv ∘L A').operatorTrace` at `t₀`. -/
theorem hasDerivAt_fredholmDet_real_of_tendsto_nuclearENorm
    {A : ℝ → (H →L[ℂ] H)} {A' : H →L[ℂ] H} {t₀ : ℝ}
    (hAt₀ : (A t₀).nuclearENorm < ∞) (hA' : A'.nuclearENorm < ∞)
    (hA_near : ∀ᶠ h in 𝓝 (0 : ℝ), (A (t₀ + h)).nuclearENorm < ∞)
    (hdiff : Tendsto (fun h : ℝ ↦ (h⁻¹ • (A (t₀ + h) - A t₀) - A').nuclearENorm.toReal)
      (𝓝[≠] (0 : ℝ)) (𝓝 0))
    {u : (H →L[ℂ] H)ˣ} (hu : (u : H →L[ℂ] H) = 1 + A t₀) :
    HasDerivAt (fun t : ℝ ↦ (A t).hilbertFredholmDet)
      ((A t₀).hilbertFredholmDet * (u.inv ∘L A').operatorTrace) t₀ :=
  hasDerivAt_fredholmDet_scalar Complex.norm_real hAt₀ hA' hA_near hdiff hu

/-- **Negated real Jacobi variational formula (`det(I - K(t))` form).** If `K : ℝ → (H →L[ℂ] H)`
satisfies `(K t₀).nuclearENorm < ∞`, `K'.nuclearENorm < ∞`, `(K (t₀ + h)).nuclearENorm < ∞` near
`0`, `(h⁻¹ • (K (t₀ + h) - K t₀) - K').nuclearENorm.toReal → 0` as `h → 0` in `𝓝[≠] 0`, and
`u : (H →L[ℂ] H)ˣ` satisfies `↑u = 1 - K t₀`, then `t ↦ (-K t).hilbertFredholmDet` has derivative
`-((-K t₀).hilbertFredholmDet * (u.inv ∘L K').operatorTrace)` at `t₀`. -/
theorem hasDerivAt_fredholmDet_neg_real_of_tendsto_nuclearENorm
    {K : ℝ → (H →L[ℂ] H)} {K' : H →L[ℂ] H} {t₀ : ℝ}
    (hKt₀ : (K t₀).nuclearENorm < ∞) (hK' : K'.nuclearENorm < ∞)
    (hK_near : ∀ᶠ h in 𝓝 (0 : ℝ), (K (t₀ + h)).nuclearENorm < ∞)
    (hdiff : Tendsto (fun h : ℝ ↦ (h⁻¹ • (K (t₀ + h) - K t₀) - K').nuclearENorm.toReal)
      (𝓝[≠] (0 : ℝ)) (𝓝 0))
    {u : (H →L[ℂ] H)ˣ} (hu : (u : H →L[ℂ] H) = 1 - K t₀) :
    HasDerivAt (fun t : ℝ ↦ (-K t).hilbertFredholmDet)
      (-((-K t₀).hilbertFredholmDet * (u.inv ∘L K').operatorTrace)) t₀ := by
  have hd := hasDerivAt_fredholmDet_real_of_tendsto_nuclearENorm (A := fun t ↦ -K t) (A' := -K')
    (by rwa [nuclearENorm_neg]) (by rwa [nuclearENorm_neg])
    (hK_near.mono fun _ hh ↦ by rwa [nuclearENorm_neg])
    (hdiff.congr fun h ↦ by
      rw [show h⁻¹ • (-K (t₀ + h) - -K t₀) - -K' = -(h⁻¹ • (K (t₀ + h) - K t₀) - K') by
        ext x; simp [smul_sub]; abel, nuclearENorm_neg])
    (u := u) (by rwa [← sub_eq_add_neg])
  have htr : (u.inv ∘L (-K')).operatorTrace = -(u.inv ∘L K').operatorTrace := by
    rw [ContinuousLinearMap.comp_neg, operatorTrace_def, operatorTrace_def, ← tsum_neg]
    exact tsum_congr fun i ↦ by simp
  simpa [htr] using hd

end JacobiFormula

/-! ### Self-adjoint reality and positive-contraction bounds (`det(I - K) ∈ [0, 1]`) -/

section PositiveContractions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Self-adjoint reality of the Fredholm determinant.** If `A : H →L[ℂ] H` is self-adjoint, then
`A.hilbertFredholmDet` has zero imaginary part (`(A.hilbertFredholmDet).im = 0`). -/
theorem im_fredholmDet_of_isSelfAdjoint {A : H →L[ℂ] H} (hA_sa : IsSelfAdjoint A) :
    (A.hilbertFredholmDet).im = 0 :=
  Complex.conj_eq_iff_im.1 (by rw [← fredholmDet_adjoint, isSelfAdjoint_iff'.1 hA_sa])

/-- If `K : H →L[ℂ] H` is positive (`K.IsPositive`), then `(-K).hilbertFredholmDet` is real:
`(-K).hilbertFredholmDet = (((-K).hilbertFredholmDet).re : ℂ)`. -/
theorem fredholmDet_neg_eq_re_of_isPositive {K : H →L[ℂ] H} (hK_pos : K.IsPositive) :
    (-K).hilbertFredholmDet = (((-K).hilbertFredholmDet).re : ℂ) :=
  (Complex.conj_eq_iff_re.1
    (by rw [← fredholmDet_adjoint, isSelfAdjoint_iff'.1 hK_pos.isSelfAdjoint.neg])).symm

private lemma det_one_sub_positive_contraction_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T : E →L[ℂ] E}
    (hT_pos : T.IsPositive) (hT_norm : ‖T‖ ≤ 1) :
    (LinearMap.det (1 - T.toLinearMap)).re ∈ Set.Icc (0 : ℝ) 1 := by
  let n := Module.finrank ℂ E
  have hn : Module.finrank ℂ E = n := rfl
  have hsymm : T.toLinearMap.IsSymmetric := hT_pos.isSymmetric
  let b := (hsymm.eigenvectorBasis hn).toBasis
  have hmat : LinearMap.toMatrix b b (1 - T.toLinearMap) =
      Matrix.diagonal (fun i : Fin n ↦ (1 - hsymm.eigenvalues hn i : ℂ)) := by
    rw [map_sub, LinearMap.toMatrix_one, hsymm.toMatrix_eigenvectorBasis hn]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ hij, sub_zero]
  have hdet : LinearMap.det (1 - T.toLinearMap) =
      ((∏ i : Fin n, (1 - hsymm.eigenvalues hn i) : ℝ) : ℂ) := by
    rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]; push_cast
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [hdet, Complex.ofReal_re]
  have heig_bounds (i : Fin n) : 0 ≤ hsymm.eigenvalues hn i ∧ hsymm.eigenvalues hn i ≤ 1 := by
    have hnn : 0 ≤ hsymm.eigenvalues hn i := hT_pos.toLinearMap.nonneg_eigenvalues hn i
    refine ⟨hnn, ?_⟩
    let v := hsymm.eigenvectorBasis hn i
    have hv : ‖v‖ = 1 := (hsymm.eigenvectorBasis hn).orthonormal.1 i
    have hTv : T v = (hsymm.eigenvalues hn i : ℂ) • v := hsymm.apply_eigenvectorBasis hn i
    have hnorm_Tv : ‖T v‖ = hsymm.eigenvalues hn i := by
      rw [hTv, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn, hv, mul_one]
    calc hsymm.eigenvalues hn i = ‖T v‖ := hnorm_Tv.symm
      _ ≤ ‖T‖ * ‖v‖ := le_opNorm T v
      _ ≤ 1 := by rw [hv, mul_one]; exact hT_norm
  exact ⟨Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (heig_bounds i).2,
    Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.2 (heig_bounds i).2)
      (fun i _ ↦ sub_le_self 1 (heig_bounds i).1)⟩

omit [CompleteSpace H] in
private lemma compress_isPositive (W : Submodule ℂ H) [W.HasOrthogonalProjection]
    {K : H →L[ℂ] H} (hK_pos : K.IsPositive) :
    (W.orthogonalProjectionOnto ∘L K ∘L W.subtypeL).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪W.starProjection (K x.1), y.1⟫_ℂ = ⟪x.1, W.starProjection (K y.1)⟫_ℂ
    have hx_orth := Submodule.starProjection_inner_eq_zero (K x.1) y.1 y.2
    rw [inner_sub_left, sub_eq_zero] at hx_orth
    have hy_orth := Submodule.starProjection_inner_eq_zero (K y.1) x.1 x.2
    rw [← inner_conj_symm (K y.1 - W.starProjection (K y.1)) x.1, map_eq_zero,
      inner_sub_right, sub_eq_zero] at hy_orth
    rw [← hx_orth, ← hy_orth]
    exact hK_pos.1 x.1 y.1
  · rw [reApplyInnerSelf]
    change 0 ≤ RCLike.re ⟪W.starProjection (K x.1), x.1⟫_ℂ
    have hx_orth := Submodule.starProjection_inner_eq_zero (K x.1) x.1 x.2
    rw [inner_sub_left, sub_eq_zero] at hx_orth
    rw [← hx_orth]; exact hK_pos.2 x.1

omit [CompleteSpace H] in
private lemma compress_norm_le_one (W : Submodule ℂ H) [W.HasOrthogonalProjection]
    {K : H →L[ℂ] H} (hK_norm : ‖K‖ ≤ 1) :
    ‖W.orthogonalProjectionOnto ∘L K ∘L W.subtypeL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    calc ‖(W.orthogonalProjectionOnto ∘L K ∘L W.subtypeL) x‖
        = ‖W.starProjection (K x.1)‖ := rfl
      _ ≤ ‖K x.1‖ := Submodule.norm_starProjection_apply_le _ _
      _ ≤ ‖K‖ * ‖x.1‖ := le_opNorm K x.1
      _ ≤ 1 * ‖x.1‖ := mul_le_mul hK_norm le_rfl (norm_nonneg _) zero_le_one
      _ = 1 * ‖x‖ := rfl

private lemma fredholmDet_compress_neg_eq (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    [W.HasOrthogonalProjection] (K : H →L[ℂ] H) :
    (W.starProjection ∘L (-K) ∘L W.starProjection).hilbertFredholmDet =
      LinearMap.det (1 - (W.orthogonalProjectionOnto ∘L K ∘L W.subtypeL).toLinearMap) := by
  have hrange : LinearMap.range (W.starProjection ∘L (-K) ∘L W.starProjection).toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem W _
  rw [fredholmDet_eq_det_restrict hrange]
  congr 1; ext ⟨x, hx⟩
  change x + W.starProjection ((-K) (W.starProjection x)) = x - W.starProjection (K x)
  rw [Submodule.starProjection_eq_self_iff.2 hx, neg_apply, map_neg, sub_eq_add_neg]

private lemma re_fredholmDet_neg_mem_Icc_of_isPositive {K : H →L[ℂ] H}
    (hK_pos : K.IsPositive) (hK_norm : ‖K‖ ≤ 1) (hK_tc : K.nuclearENorm < ∞) :
    ((-K).hilbertFredholmDet).re ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  let ι := (exists_hilbertBasis ℂ H).choose
  have hneg_tc : (-K).nuclearENorm < ∞ := by rwa [nuclearENorm_neg]
  let W : Finset ι → Submodule ℂ H := fun S ↦ Submodule.span ℂ (b '' (S : Set ι))
  let P : Finset ι → (H →L[ℂ] H) := fun S ↦ (W S).starProjection
  have hlim_toReal : Tendsto (fun S : Finset ι ↦ (P S ∘L (-K) ∘L P S - (-K)).nuclearENorm.toReal)
      atTop (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_nuclearENorm_starProjection_comp_starProjection_sub b hneg_tc)
    rwa [ENNReal.toReal_zero] at hc
  have hPS_tc (S : Finset ι) : (P S ∘L (-K) ∘L P S).nuclearENorm < ∞ :=
    (nuclearENorm_comp_comp_le (P S) (-K) (P S)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hneg_tc) eNorm_lt_top)
  have hdet_lim := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_fredholmDet_of_tendsto_nuclearENorm hneg_tc (Eventually.of_forall hPS_tc) hlim_toReal)
  have hmem (S : Finset ι) : ((P S ∘L (-K) ∘L P S).hilbertFredholmDet).re ∈ Set.Icc (0 : ℝ) 1 := by
    have : FiniteDimensional ℂ (W S) := FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image b)
    change (((W S).starProjection ∘L (-K) ∘L (W S).starProjection).hilbertFredholmDet).re ∈
      Set.Icc 0 1
    rw [fredholmDet_compress_neg_eq (W S) K]
    exact det_one_sub_positive_contraction_mem_Icc (compress_isPositive (W S) hK_pos)
      (compress_norm_le_one (W S) hK_norm)
  exact ⟨ge_of_tendsto' hdet_lim fun S ↦ (hmem S).1, le_of_tendsto' hdet_lim fun S ↦ (hmem S).2⟩

/-- **Nonnegativity of `det(I - K)` for positive trace-class contractions.** If `K : H →L[ℂ] H`
satisfies `K.IsPositive`, `‖K‖ ≤ 1`, and `K.nuclearENorm < ∞`, then
`0 ≤ ((-K).hilbertFredholmDet).re`. -/
theorem re_fredholmDet_neg_nonneg_of_isPositive {K : H →L[ℂ] H}
    (hK_pos : K.IsPositive) (hK_norm : ‖K‖ ≤ 1) (hK_tc : K.nuclearENorm < ∞) :
    0 ≤ ((-K).hilbertFredholmDet).re :=
  (re_fredholmDet_neg_mem_Icc_of_isPositive hK_pos hK_norm hK_tc).1

/-- **Upper bound `det(I - K) ≤ 1` for positive trace-class contractions.** If `K : H →L[ℂ] H`
satisfies `K.IsPositive`, `‖K‖ ≤ 1`, and `K.nuclearENorm < ∞`, then
`((-K).hilbertFredholmDet).re ≤ 1`. -/
theorem re_fredholmDet_neg_le_one_of_isPositive {K : H →L[ℂ] H}
    (hK_pos : K.IsPositive) (hK_norm : ‖K‖ ≤ 1) (hK_tc : K.nuclearENorm < ∞) :
    ((-K).hilbertFredholmDet).re ≤ 1 :=
  (re_fredholmDet_neg_mem_Icc_of_isPositive hK_pos hK_norm hK_tc).2

/-- **Strict positivity criterion for positive trace-class contractions.** For a positive
trace-class contraction `K : H →L[ℂ] H`, `0 < ((-K).hilbertFredholmDet).re ↔ IsUnit (1 - K)`. -/
theorem re_fredholmDet_neg_pos_iff_isUnit_one_sub {K : H →L[ℂ] H}
    (hK_pos : K.IsPositive) (hK_norm : ‖K‖ ≤ 1) (hK_tc : K.nuclearENorm < ∞) :
    0 < ((-K).hilbertFredholmDet).re ↔ IsUnit (1 - K) := by
  have hneg_tc : (-K).nuclearENorm < ∞ := by rwa [nuclearENorm_neg]
  have hreal := fredholmDet_neg_eq_re_of_isPositive hK_pos
  have hnn := re_fredholmDet_neg_nonneg_of_isPositive hK_pos hK_norm hK_tc
  rw [sub_eq_add_neg, isUnit_one_add_iff_fredholmDet_ne_zero hneg_tc]
  exact ⟨fun hpos hzero ↦ by rw [hzero, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos,
    fun hne ↦ lt_of_le_of_ne hnn fun hz ↦ hne (by rw [hreal, ← hz, Complex.ofReal_zero])⟩

private lemma det_one_sub_antitone_finDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T₁ T₂ : E →L[ℂ] E}
    (hT₁_pos : T₁.IsPositive) (hdiff_pos : (T₂ - T₁).IsPositive) (hT₂_norm : ‖T₂‖ ≤ 1) :
    (LinearMap.det (1 - T₂.toLinearMap)).re ≤ (LinearMap.det (1 - T₁.toLinearMap)).re := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hfd_top (L : E →L[ℂ] E) : L.nuclearENorm < ∞ := nuc_lt_of_fd (fdRange_of_le (W := ⊤) le_top)
  have hfdet_eq (L : E →L[ℂ] E) : L.hilbertFredholmDet = LinearMap.det (1 + L.toLinearMap) := by
    rw [fredholmDet_eq_det_restrict (le_top : LinearMap.range L.toLinearMap ≤ ⊤),
      ← LinearMap.det_conj _ Submodule.topEquiv]
    congr 1
  suffices hstrict : ∀ (r : ℝ), 0 ≤ r → r < 1 →
      ((-(r • T₂)).hilbertFredholmDet).re ≤ ((-(r • T₁)).hilbertFredholmDet).re by
    have hlim (L : E →L[ℂ] E) :
        Tendsto (fun n : ℕ ↦ ((-((1 - ((n : ℝ) + 2)⁻¹) • L)).hilbertFredholmDet).re)
          atTop (𝓝 ((-L).hilbertFredholmDet).re) := by
      refine Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_fredholmDet_of_tendsto_nuclearENorm (hfd_top (-L))
          (Eventually.of_forall fun _ ↦ hfd_top _) ?_)
      have hscalar : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          dsimp only [Function.comp_def]; rw [one_div]; push_cast; ring_nf
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
        (by simpa using hscalar.mul_const L.nuclearENorm.toReal)
      have hrew : -((1 - ((n : ℝ) + 2)⁻¹) • L) - -L = ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) • L := by
        have halg : ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) • L = ((n : ℝ) + 2)⁻¹ • L :=
          (algebra_compatible_smul ℂ (((n : ℝ) + 2)⁻¹) L).symm
        rw [halg, sub_smul, one_smul]
        abel
      rw [hrew, nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg _), Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hle := le_of_tendsto_of_tendsto (hlim T₂) (hlim T₁)
      (Eventually.of_forall fun n ↦ hstrict (1 - ((n : ℝ) + 2)⁻¹)
        (by
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          linarith [inv_le_one_of_one_le₀ h1])
        (by linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]))
    simpa [hfdet_eq (-T₁), hfdet_eq (-T₂), sub_eq_add_neg] using hle
  intro r hr0 hr1
  let S₁ : E →L[ℂ] E := (r : ℂ) • T₁; let S₂ : E →L[ℂ] E := (r : ℂ) • T₂
  let Δ : E →L[ℂ] E := S₂ - S₁
  have hS₁_eq : (r • T₁ : E →L[ℂ] E) = S₁ := algebra_compatible_smul ℂ r T₁
  have hS₂_eq : (r • T₂ : E →L[ℂ] E) = S₂ := algebra_compatible_smul ℂ r T₂
  rw [hS₁_eq, hS₂_eq]
  have hS₁_pos : S₁.IsPositive := hT₁_pos.smul_of_nonneg (by simpa using hr0)
  have hΔ_pos : Δ.IsPositive := by
    rw [show Δ = (r : ℂ) • (T₂ - T₁) by ext x; simp [Δ, S₁, S₂, smul_sub]]
    exact hdiff_pos.smul_of_nonneg (by simpa using hr0)
  let S : ℝ → (E →L[ℂ] E) := fun t ↦ S₁ + (t : ℂ) • Δ
  have hS_pos (t : ℝ) (ht0 : 0 ≤ t) : (S t).IsPositive :=
    hS₁_pos.add (hΔ_pos.smul_of_nonneg (by simpa using ht0))
  have hS_norm_lt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖S t‖ < 1 := by
    have hT₁_norm : ‖T₁‖ ≤ 1 := by
      let n := Module.finrank ℂ E
      have hn : Module.finrank ℂ E = n := rfl
      let b := hT₁_pos.isSymmetric.eigenvectorBasis hn
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← b.sum_sq_norm_inner_right (T₁ x), ← b.sum_sq_norm_inner_right x]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      let ev := hT₁_pos.isSymmetric.eigenvalues hn i
      have heig : T₁ (b i) = (ev : ℂ) • b i := hT₁_pos.isSymmetric.apply_eigenvectorBasis hn i
      have hconj_ev : (starRingEnd ℂ) (ev : ℂ) = (ev : ℂ) := Complex.conj_ofReal ev
      have hsymm1 : ⟪T₁ (b i), x⟫_ℂ = ⟪b i, T₁ x⟫_ℂ := hT₁_pos.1 (b i) x
      have hinner : ⟪b i, T₁ x⟫_ℂ = (ev : ℂ) * ⟪b i, x⟫_ℂ := by
        rw [← hsymm1, heig, inner_smul_left, hconj_ev]
      have heig_nn : 0 ≤ ev := hT₁_pos.toLinearMap.nonneg_eigenvalues hn i
      rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg heig_nn, mul_pow]
      have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
      have h1 : ev = RCLike.re ⟪T₁ (b i), b i⟫_ℂ := by
        rw [heig, inner_smul_left, hconj_ev, inner_self_eq_norm_sq_to_K, hbi]; simp
      have h2 : 0 ≤ RCLike.re ⟪(T₂ - T₁) (b i), b i⟫_ℂ := hdiff_pos.2 (b i)
      rw [sub_apply, inner_sub_left, map_sub, sub_nonneg] at h2
      have h3 : RCLike.re ⟪T₂ (b i), b i⟫_ℂ ≤ 1 :=
        (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans <| by
          rw [hbi, mul_one]
          exact (le_opNorm T₂ (b i)).trans (by rw [hbi, mul_one]; exact hT₂_norm))
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have hS₁_norm : ‖S₁‖ ≤ r := by
      dsimp only [S₁]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact mul_le_of_le_one_right hr0 hT₁_norm
    have hS₂_norm : ‖S₂‖ ≤ r := by
      dsimp only [S₂]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact mul_le_of_le_one_right hr0 hT₂_norm
    rw [show S t = ((1 - t : ℝ) : ℂ) • S₁ + (t : ℂ) • S₂ by
      ext x; simp [S, Δ, smul_sub, sub_smul]; module]
    have ht1 : ‖((1 - t : ℝ) : ℂ) • S₁‖ ≤ (1 - t) * r := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
      exact mul_le_mul_of_nonneg_left hS₁_norm (sub_nonneg.2 ht.2)
    have ht2 : ‖(t : ℂ) • S₂‖ ≤ t * r := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left hS₂_norm ht.1
    calc ‖((1 - t : ℝ) : ℂ) • S₁ + (t : ℂ) • S₂‖
        ≤ ‖((1 - t : ℝ) : ℂ) • S₁‖ + ‖(t : ℂ) • S₂‖ := norm_add_le _ _
      _ ≤ (1 - t) * r + t * r := add_le_add ht1 ht2
      _ = r := by ring
      _ < 1 := hr1
  let φ : ℝ → ℝ := fun t ↦ ((-S t).hilbertFredholmDet).re
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]; intro t; rw [ContinuousAt]
    refine Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_fredholmDet_of_tendsto_nuclearENorm (hfd_top (-S t))
        (Eventually.of_forall fun s ↦ hfd_top (-S s)) ?_)
    have hc_ts : ContinuousAt (fun s : ℝ ↦ ‖t - s‖ * Δ.nuclearENorm.toReal) t :=
      (((continuous_const : Continuous fun _ : ℝ ↦ t).sub continuous_id).norm.mul
        continuous_const).continuousAt
    have hlim_ts : Tendsto (fun s : ℝ ↦ ‖t - s‖ * Δ.nuclearENorm.toReal) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_mul] using hc_ts.tendsto
    exact hlim_ts.congr fun s ↦ by
      rw [show -S s - -S t = ((t - s : ℝ) : ℂ) • Δ by ext x; simp [S, sub_smul]; abel,
        nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg _), Complex.norm_real]
  have hφ_deriv_nonpos (t : ℝ) (ht : t ∈ interior (Set.Icc (0 : ℝ) 1)) :
      DifferentiableAt ℝ φ t ∧ deriv φ t ≤ 0 := by
    rw [interior_Icc] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hnorm_lt : ‖S t‖ < 1 := hS_norm_lt t ht_icc
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hnorm_lt
    have hjac := hasDerivAt_fredholmDet_neg_real_of_tendsto_nuclearENorm
      (K := S) (K' := Δ) (t₀ := t)
      (hfd_top (S t)) (hfd_top Δ) (Eventually.of_forall fun _ ↦ hfd_top _)
      (tendsto_const_nhds.congr' <| eventually_nhdsWithin_iff.2 <| Eventually.of_forall
        fun h hh0 ↦ by
          have hh_ne : h ≠ 0 := hh0
          have hsub_S : S (t + h) - S t = h • Δ := by
            rw [algebra_compatible_smul ℂ h]
            ext x; dsimp only [S]
            rw [sub_apply, add_apply, add_apply, add_sub_add_left_eq_sub, smul_apply, smul_apply,
              smul_apply, ← sub_smul, Complex.ofReal_add, add_sub_cancel_left]
            rfl
          have hq : h⁻¹ • (S (t + h) - S t) - Δ = 0 := by
            rw [hsub_S, smul_smul, inv_mul_cancel₀ hh_ne, one_smul, sub_self]
          simp [hq])
      hu
    have hd_re : HasDerivAt φ (-((-S t).hilbertFredholmDet * (u.inv ∘L Δ).operatorTrace)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hjac
    refine ⟨hd_re.differentiableAt, ?_⟩
    rw [hd_re.deriv, Complex.neg_re, fredholmDet_neg_eq_re_of_isPositive (hS_pos t ht_icc.1),
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hdet_nn := re_fredholmDet_neg_nonneg_of_isPositive (hS_pos t ht_icc.1) hnorm_lt.le
      (hfd_top (S t))
    have hu_inv_pos : u.inv.IsPositive := by
      have h1S_pos : (1 - S t).IsPositive :=
        ⟨isPositive_one.1.sub (hS_pos t ht_icc.1).1, fun y ↦ by
          rw [reApplyInnerSelf]
          change 0 ≤ RCLike.re ⟪y - S t y, y⟫_ℂ
          rw [inner_sub_left, map_sub, sub_nonneg, inner_self_eq_norm_sq]
          exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)).trans <| by
              nlinarith [norm_nonneg y])⟩
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · have hx : x = (1 - S t) (u.inv x) :=
          hu ▸ (congrArg (fun L : E →L[ℂ] E ↦ L x) u.val_inv).symm
        have hy : y = (1 - S t) (u.inv y) :=
          hu ▸ (congrArg (fun L : E →L[ℂ] E ↦ L y) u.val_inv).symm
        conv_lhs => rw [hy]
        conv_rhs => rw [hx]
        exact (h1S_pos.1 (u.inv x) (u.inv y)).symm
      · have hx : x = (1 - S t) (u.inv x) :=
          hu ▸ (congrArg (fun L : E →L[ℂ] E ↦ L x) u.val_inv).symm
        rw [reApplyInnerSelf]
        have hpos_y := h1S_pos.2 (u.inv x)
        rw [reApplyInnerSelf, ← hx] at hpos_y
        rw [← inner_conj_symm x (u.inv x), RCLike.conj_re] at hpos_y
        exact hpos_y
    let n := Module.finrank ℂ E
    have hn : Module.finrank ℂ E = n := rfl
    let bΔ := (hΔ_pos.isSymmetric.eigenvectorBasis hn).toHilbertBasis
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (mem_traceClass_of_lt (hfd_top (u.inv ∘L Δ))) bΔ, tsum_fintype, Complex.re_sum]
    have htr_nn : 0 ≤ ∑ i : Fin n, (⟪bΔ i, (u.inv ∘L Δ) (bΔ i)⟫_ℂ).re := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hbΔ_coe : bΔ i = hΔ_pos.isSymmetric.eigenvectorBasis hn i := by simp [bΔ]
      have hΔ_app : Δ (hΔ_pos.isSymmetric.eigenvectorBasis hn i) =
          (hΔ_pos.isSymmetric.eigenvalues hn i : ℂ) •
            hΔ_pos.isSymmetric.eigenvectorBasis hn i :=
        hΔ_pos.isSymmetric.apply_eigenvectorBasis hn i
      rw [comp_apply, hbΔ_coe, hΔ_app, map_smul, inner_smul_right, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      refine mul_nonneg (hΔ_pos.toLinearMap.nonneg_eigenvalues hn i) ?_
      let v := hΔ_pos.isSymmetric.eigenvectorBasis hn i
      have hsymm_v : ⟪v, u.inv v⟫_ℂ = ⟪u.inv v, v⟫_ℂ := (hu_inv_pos.1 v v).symm
      rw [hsymm_v]
      simpa [reApplyInnerSelf] using hu_inv_pos.2 v
    linarith [mul_nonneg hdet_nn htr_nn]
  have h01 := antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hφ_cont.continuousOn
    (fun t ht ↦ (hφ_deriv_nonpos t ht).1.differentiableWithinAt)
    (fun t ht ↦ (hφ_deriv_nonpos t ht).2)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simpa [φ, show S 0 = S₁ by ext x; simp [S], show S 1 = S₂ by ext x; simp [S, Δ]] using h01

/-- **Loewner-order antitonicity of `det(I - K)` on positive trace-class contractions.** If
`K₁, K₂ : H →L[ℂ] H` are trace-class operators such that `K₁.IsPositive`, `(K₂ - K₁).IsPositive`,
and `‖K₂‖ ≤ 1`, then `((-K₂).hilbertFredholmDet).re ≤ ((-K₁).hilbertFredholmDet).re`. -/
theorem re_fredholmDet_neg_antitone_of_isPositive {K₁ K₂ : H →L[ℂ] H}
    (hK₁_pos : K₁.IsPositive) (hdiff_pos : (K₂ - K₁).IsPositive) (hK₂_norm : ‖K₂‖ ≤ 1)
    (hK₁_tc : K₁.nuclearENorm < ∞) (hK₂_tc : K₂.nuclearENorm < ∞) :
    ((-K₂).hilbertFredholmDet).re ≤ ((-K₁).hilbertFredholmDet).re := by
  classical
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  let ι := (exists_hilbertBasis ℂ H).choose
  let W : Finset ι → Submodule ℂ H := fun S ↦ Submodule.span ℂ (b '' (S : Set ι))
  let P : Finset ι → (H →L[ℂ] H) := fun S ↦ (W S).starProjection
  have hlim (K : H →L[ℂ] H) (hneg : (-K).nuclearENorm < ∞) :
      Tendsto (fun S : Finset ι ↦ ((P S ∘L (-K) ∘L P S).hilbertFredholmDet).re)
        atTop (𝓝 ((-K).hilbertFredholmDet).re) := by
    have hto : Tendsto (fun S : Finset ι ↦ (P S ∘L (-K) ∘L P S - (-K)).nuclearENorm.toReal)
        atTop (𝓝 0) := by
      have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_nuclearENorm_starProjection_comp_starProjection_sub b hneg)
      rwa [ENNReal.toReal_zero] at hc
    have htc (S : Finset ι) : (P S ∘L (-K) ∘L P S).nuclearENorm < ∞ :=
      (nuclearENorm_comp_comp_le (P S) (-K) (P S)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hneg) eNorm_lt_top)
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_fredholmDet_of_tendsto_nuclearENorm hneg (Eventually.of_forall htc) hto)
  refine le_of_tendsto_of_tendsto (hlim K₂ (by rwa [nuclearENorm_neg]))
    (hlim K₁ (by rwa [nuclearENorm_neg])) (Eventually.of_forall fun S ↦ ?_)
  have : FiniteDimensional ℂ (W S) := FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image b)
  change (((W S).starProjection ∘L (-K₂) ∘L (W S).starProjection).hilbertFredholmDet).re ≤
    (((W S).starProjection ∘L (-K₁) ∘L (W S).starProjection).hilbertFredholmDet).re
  rw [fredholmDet_compress_neg_eq (W S) K₂, fredholmDet_compress_neg_eq (W S) K₁]
  refine det_one_sub_antitone_finDim (compress_isPositive (W S) hK₁_pos) ?_
    (compress_norm_le_one (W S) hK₂_norm)
  rw [show (W S).orthogonalProjectionOnto ∘L K₂ ∘L (W S).subtypeL -
      (W S).orthogonalProjectionOnto ∘L K₁ ∘L (W S).subtypeL =
    (W S).orthogonalProjectionOnto ∘L (K₂ - K₁) ∘L (W S).subtypeL by ext x; simp]
  exact compress_isPositive (W S) hdiff_pos

end PositiveContractions

/-! ### Infinite-dimensional non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

private theorem geomTwoInv_antitone : Antitone (fun n : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ (n + 1)) :=
  fun _ _ hij ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hij 1)

private theorem geomOneStart_antitone : Antitone (fun n : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ n) :=
  fun _ _ hij ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) hij

/-- **Infinite-dimensional non-vacuity witness on `ℓ²(ℕ, ℂ)` (nonzero Fredholm determinant).**
There exists an infinite-rank trace-class operator `A` on `ℓ²(ℕ, ℂ)` such that `1 + A` is
invertible and `A.hilbertFredholmDet` equals the explicit nonzero convergent infinite product
`∏' n : ℕ, (1 + ((2 : ℂ)⁻¹) ^ (n + 1)) ≠ 0`. -/
theorem exists_infiniteRank_traceClass_fredholmDet_ne_zero :
    ∃ A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
      A.nuclearENorm < ∞ ∧
      IsUnit (1 + A) ∧
      A.hilbertFredholmDet = ∏' n : ℕ, (1 + ((2 : ℂ)⁻¹) ^ (n + 1)) ∧
      A.hilbertFredholmDet ≠ 0 := by
  let d := lp.ofAntitone ℂ geomTwoInv_antitone
  let A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := (b.repr_symm_single n).symm
  have hc_eq (n : ℕ) : d n = ((2 : ℂ)⁻¹) ^ (n + 1) := by simp [d, lp.ofAntitone_apply]
  have hA_diag (n : ℕ) : A (b n) = (((2 : ℂ)⁻¹) ^ (n + 1)) • b n := by
    rw [hb]; dsimp only [A]
    rw [lp.diagonalCLM_single, hc_eq, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hc_sum : Summable (fun n : ℕ ↦ ‖((2 : ℂ)⁻¹) ^ (n + 1)‖) := by
    have hs : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) (by norm_num))
    exact hs.congr fun n ↦ by simp
  obtain ⟨hA_tc, _, hA_prod⟩ := fredholmDet_eq_tprod_of_hilbertBasis_diagonal b hc_sum hA_diag
  have hne0 : (∏' n : ℕ, (1 + ((2 : ℂ)⁻¹) ^ (n + 1))) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (fun n h0 ↦ by
      have hre := congrArg Complex.re h0
      have hpow_re : (((2 : ℂ)⁻¹) ^ (n + 1)).re = ((2 : ℝ)⁻¹) ^ (n + 1) := by
        rw [show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hpow_re] at hre
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (n + 1)]) hc_sum
  have hinf_rank : ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) := fun _ ↦ by
    have hmem (n : ℕ) : b n ∈ LinearMap.range A.toLinearMap :=
      ⟨((2 : ℂ) ^ (n + 1)) • b n, by
        rw [coe_coe, map_smul, hA_diag, smul_smul, ← mul_pow]; norm_num⟩
    have hli : LinearIndependent ℂ (fun n : ℕ ↦ (⟨b n, hmem n⟩ : LinearMap.range A.toLinearMap)) :=
      LinearIndependent.of_comp (LinearMap.range A.toLinearMap).subtype
        b.orthonormal.linearIndependent
    exact not_finite_iff_infinite.2 inferInstance hli.finite
  exact ⟨A, hinf_rank, hA_tc,
    (isUnit_one_add_iff_fredholmDet_ne_zero hA_tc).2 (hA_prod ▸ hne0), hA_prod, hA_prod ▸ hne0⟩

/-- **Infinite-dimensional sharpness witness on `ℓ²(ℕ, ℂ)` (zero Fredholm determinant at `-1`).**
There exists an infinite-rank trace-class operator `A` on `ℓ²(ℕ, ℂ)` such that `1 + A` is not
invertible and `A.hilbertFredholmDet = 0`. -/
theorem exists_infiniteRank_traceClass_not_isUnit_fredholmDet_eq_zero :
    ∃ A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
      A.nuclearENorm < ∞ ∧
      ¬ IsUnit (1 + A) ∧
      A.hilbertFredholmDet = 0 := by
  let d := lp.ofAntitone ℂ geomOneStart_antitone
  let A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := -lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := (b.repr_symm_single n).symm
  have hc_eq (n : ℕ) : d n = ((2 : ℂ)⁻¹) ^ n := by simp [d, lp.ofAntitone_apply]
  have hA_diag (n : ℕ) : A (b n) = (-(((2 : ℂ)⁻¹) ^ n)) • b n := by
    rw [hb]; dsimp only [A]
    rw [neg_apply, lp.diagonalCLM_single, hc_eq, mul_one, neg_smul, ← lp.single_smul,
      smul_eq_mul, mul_one, ← lp.single_neg]
  have hc_sum : Summable (fun n : ℕ ↦ ‖-(((2 : ℂ)⁻¹) ^ n)‖) :=
    (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).congr
      fun n ↦ by simp
  obtain ⟨hA_tc, _, _⟩ := fredholmDet_eq_tprod_of_hilbertBasis_diagonal b hc_sum hA_diag
  have hnot_unit : ¬ IsUnit (1 + A) := fun ⟨u, hu_eq⟩ ↦ by
    have hzero_b0 : (1 + A) (b 0) = 0 := by change b 0 + A (b 0) = 0; rw [hA_diag 0]; simp
    have hb0_eq : b 0 = 0 := by
      calc b 0 = u.inv ((u : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) (b 0)) :=
            (congrArg (fun L : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) ↦ L (b 0)) u.inv_val).symm
        _ = u.inv ((1 + A) (b 0)) := by rw [hu_eq]
        _ = 0 := by rw [hzero_b0, map_zero]
    have hb0_norm : ‖b 0‖ = 1 := b.orthonormal.1 0
    rw [hb0_eq, norm_zero] at hb0_norm; norm_num at hb0_norm
  have hdet0 : A.hilbertFredholmDet = 0 := by
    by_contra hne; exact hnot_unit ((isUnit_one_add_iff_fredholmDet_ne_zero hA_tc).2 hne)
  have hinf_rank : ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) := fun _ ↦ by
    have hmem (n : ℕ) : b n ∈ LinearMap.range A.toLinearMap :=
      ⟨(-((2 : ℂ) ^ n)) • b n, by
        rw [coe_coe, map_smul, hA_diag, smul_smul, neg_mul_neg, ← mul_pow]; norm_num⟩
    have hli : LinearIndependent ℂ (fun n : ℕ ↦ (⟨b n, hmem n⟩ : LinearMap.range A.toLinearMap)) :=
      LinearIndependent.of_comp (LinearMap.range A.toLinearMap).subtype
        b.orthonormal.linearIndependent
    exact not_finite_iff_infinite.2 inferInstance hli.finite
  exact ⟨A, hinf_rank, hA_tc, hnot_unit, hdet0⟩

end Witnesses

end ContinuousLinearMap
