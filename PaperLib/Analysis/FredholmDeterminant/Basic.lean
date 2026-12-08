module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Trace-Class Fredholm Determinant on Complex Hilbert Spaces

This module constructs the canonical Fredholm determinant $\det(I + A)$ for trace-class operators
on a complex Hilbert space `H` by trace-norm continuous extension from finite-rank operators,
without exterior-power machinery, and establishes its fundamental analytic, algebraic, and
symmetry laws.

## Main declarations

- `ContinuousLinearMap.exists_finiteRank_tendsto_nuclearENorm`: density of finite-rank operators
  in the trace-class ideal between complex Hilbert spaces.
- `ContinuousLinearMap.hilbertFredholmDet`, `ContinuousLinearMap.hilbertFredholmDet_def`,
  `ContinuousLinearMap.fredholmDet_of_nuclearENorm_eq_top`: the Fredholm determinant $\det(I + A)$
  for trace-class operators (`A.nuclearENorm < ∞`), totalized to `0` when `A.nuclearENorm = ∞`.
- `TauCeti.traceClassFredholmDet`, `TauCeti.traceClassFredholmDet_def`,
  `TauCeti.traceClassFredholmDet_apply`: bundled continuous map on the trace-class Banach carrier.
- `ContinuousLinearMap.hilbertFredholmDet_zero`, `ContinuousLinearMap.fredholmDet_eq_det_restrict`,
  `ContinuousLinearMap.fredholmDet_rankOne`, `ContinuousLinearMap.fredholmDet_mul_formula`:
  evaluation on zero, finite-rank, and rank-one operators, and multiplicativity.
- `ContinuousLinearMap.fredholmDet_comp_comm_of_left`,
  `ContinuousLinearMap.fredholmDet_comp_comm_of_right`,
  `ContinuousLinearMap.fredholmDet_comp_comm_of_isHilbertSchmidt`,
  `ContinuousLinearMap.fredholmDet_adjoint`,
  `ContinuousLinearMap.fredholmDet_conj_linearIsometryEquiv`: rectangular Sylvester–Weinstein–
  Aronszajn identities (trace-class and Hilbert–Schmidt pairs), adjoint conjugation, and unitary
  invariance.
- `ContinuousLinearMap.norm_fredholmDet_le_exp`, `ContinuousLinearMap.norm_fredholmDet_sub_le`,
  `ContinuousLinearMap.tendsto_fredholmDet_of_tendsto_nuclearENorm`: Hadamard exponential growth
  bound, local Lipschitz perturbation estimate, and trace-norm continuity.

Finite-basis/diagonal evaluations, the invertibility criterion, rank-one perturbations, Jacobi's
variational formula, positive-contraction bounds, and `ℓ²(ℕ, ℂ)` witnesses are established in
`PaperLib.Analysis.FredholmDeterminant.Perturbation`.
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix ComplexOrder

/-! ### Private analytic helper for affine matrix determinants -/

private lemma differentiable_det_add_smul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ (A + z • B).det) := by
  have hdet (z : ℂ) : (A + z • B).det = ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, (A (σ i) i + z * B (σ i) i) := by
    rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [funext hdet]
  exact Differentiable.fun_sum fun _ _ ↦ Differentiable.const_mul
    (Differentiable.fun_finsetProd fun _ _ ↦
      (differentiable_const _).add (differentiable_id.mul_const _)) _

/-! ### Nuclear-norm arithmetic helpers and finite-rank density -/

namespace ContinuousLinearMap

section NuclearHelpers

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma nuclearENorm_lt_top_of_finiteDimensional {F : H₁ →L[ℂ] H₂}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) : F.nuclearENorm < ∞ := by
  rw [lt_top_iff_ne_top]
  refine F.nuclearENorm_ne_top_of_rank_le (k := Module.finrank ℂ (LinearMap.range F.toLinearMap)) ?_
  change Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ _
  rw [Module.finrank_eq_rank]

private lemma nuclearENorm_add_lt_top [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A + B).nuclearENorm < ∞ :=
  (nuclearENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)

private lemma nuclearENorm_sub_lt_top [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A - B).nuclearENorm < ∞ := by
  rw [sub_eq_add_neg]; exact nuclearENorm_add_lt_top hA (by simpa [nuclearENorm_neg] using hB)

private lemma nuclearENorm_add_toReal_le [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    (A + B).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + B.nuclearENorm.toReal := by
  rw [← ENNReal.toReal_add hA.ne hB.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA.ne, hB.ne⟩) (nuclearENorm_add_le A B)

private lemma nuclearENorm_sub_toReal_le [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    (A - B).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + B.nuclearENorm.toReal := by
  have hBneg : (-B).nuclearENorm < ∞ := by simpa [nuclearENorm_neg] using hB
  rw [sub_eq_add_neg]; simpa [nuclearENorm_neg] using nuclearENorm_add_toReal_le hA hBneg

private lemma nuclearENorm_comp_left_le (B : H₂ →L[ℂ] H) (A : H₁ →L[ℂ] H₂) :
    (B ∘L A).nuclearENorm ≤ ‖B‖ₑ * A.nuclearENorm := by
  have hid : ‖ContinuousLinearMap.id ℂ H₁‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq ENNReal.ofReal_one
  calc (B ∘L A).nuclearENorm = (B ∘L A ∘L ContinuousLinearMap.id ℂ H₁).nuclearENorm := rfl
    _ ≤ ‖B‖ₑ * A.nuclearENorm * ‖ContinuousLinearMap.id ℂ H₁‖ₑ :=
      nuclearENorm_comp_comp_le B A (ContinuousLinearMap.id ℂ H₁)
    _ ≤ ‖B‖ₑ * A.nuclearENorm * 1 := mul_le_mul' le_rfl hid
    _ = ‖B‖ₑ * A.nuclearENorm := mul_one _

private lemma nuclearENorm_comp_right_le (A : H₁ →L[ℂ] H₂) (B : H →L[ℂ] H₁) :
    (A ∘L B).nuclearENorm ≤ A.nuclearENorm * ‖B‖ₑ := by
  have hid : ‖ContinuousLinearMap.id ℂ H₂‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq ENNReal.ofReal_one
  calc (A ∘L B).nuclearENorm = (ContinuousLinearMap.id ℂ H₂ ∘L A ∘L B).nuclearENorm := rfl
    _ ≤ ‖ContinuousLinearMap.id ℂ H₂‖ₑ * A.nuclearENorm * ‖B‖ₑ :=
      nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ H₂) A B
    _ ≤ 1 * A.nuclearENorm * ‖B‖ₑ := mul_le_mul' (mul_le_mul' hid le_rfl) le_rfl
    _ = A.nuclearENorm * ‖B‖ₑ := by rw [one_mul]

private lemma finiteDimensional_range_of_le {F : H₁ →L[ℂ] H₂} {W : Submodule ℂ H₂}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    FiniteDimensional ℂ (LinearMap.range F.toLinearMap) :=
  FiniteDimensional.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)

private lemma tendsto_nuclearENorm_toReal_of_sub [CompleteSpace H] {α : Type*} {l : Filter α}
    {S : α → H →L[ℂ] H} {X : H →L[ℂ] H} (hX : X.nuclearENorm < ∞)
    (hS : ∀ᶠ n in l, (S n).nuclearENorm < ∞)
    (hlim : Tendsto (fun n ↦ (S n - X).nuclearENorm.toReal) l (𝓝 0)) :
    Tendsto (fun n ↦ (S n).nuclearENorm.toReal) l (𝓝 X.nuclearENorm.toReal) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hS, hlim.eventually (gt_mem_nhds hε)] with n hSn hn
  rw [Real.dist_eq, abs_lt]
  have h1 : (S n).nuclearENorm.toReal ≤ (S n - X).nuclearENorm.toReal + X.nuclearENorm.toReal := by
    simpa using nuclearENorm_add_toReal_le (nuclearENorm_sub_lt_top hSn hX) hX
  have h2 : X.nuclearENorm.toReal ≤ (S n - X).nuclearENorm.toReal + (S n).nuclearENorm.toReal := by
    conv_lhs => rw [show X = S n - (S n - X) by abel]
    linarith [nuclearENorm_sub_toReal_le hSn (nuclearENorm_sub_lt_top hSn hX)]
  constructor <;> linarith

/-- **Density of finite-rank operators in the trace-class ideal.** Every trace-class operator
`A : H₁ →L[ℂ] H₂` between complete complex Hilbert spaces is the trace-norm limit of a sequence
of finite-rank operators `F n`. -/
theorem exists_finiteRank_tendsto_nuclearENorm [CompleteSpace H₁] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) :
    ∃ F : ℕ → (H₁ →L[ℂ] H₂),
      (∀ n, FiniteDimensional ℂ (LinearMap.range (F n).toLinearMap)) ∧
      Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal) atTop (𝓝 0) := by
  classical
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hsum, hsing⟩ :=
    (A.isCompactOperator_of_nuclearENorm_ne_top hA.ne).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum : Summable σ :=
    (TauCeti.summable_decreasingRearrangement_iff hσ₀ hσ_null).1 <| by
      simpa only [hsing] using NNReal.summable_coe.2 ((A.nuclearENorm_ne_top_iff_summable).1 hA.ne)
  have hex_finset (n : ℕ) : ∃ s : Finset ι, (∑' i, σ i) - (∑ i ∈ s, σ i) < ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.1 hσ_sum.hasSum) (((n : ℝ) + 1)⁻¹) (by positivity)
    exact ⟨s, by have := hs s le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith⟩
  choose s hs using hex_finset
  let F : ℕ → (H₁ →L[ℂ] H₂) := fun n ↦ ∑ i ∈ s n, (σ i : ℂ) • rankOne ℂ (f i) (e i)
  refine ⟨F, fun n ↦ ?_, ?_⟩
  · have : FiniteDimensional ℂ (Submodule.span ℂ (f '' (s n : Set ι))) :=
      FiniteDimensional.span_of_finite ℂ ((s n).finite_toSet.image f)
    refine finiteDimensional_range_of_le (W := Submodule.span ℂ (f '' (s n : Set ι))) ?_
    rintro _ ⟨x, rfl⟩
    simp only [F, FunLike.coe_sum, Finset.sum_apply, coe_coe, smul_apply, rankOne_apply]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
  · refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by rw [one_div])
    let g : ι → H₁ →L[ℂ] H₂ := fun i ↦ if i ∈ s n then 0 else (σ i : ℂ) • rankOne ℂ (f i) (e i)
    have hF_sum : HasSum (fun i ↦ if i ∈ s n then (σ i : ℂ) • rankOne ℂ (f i) (e i) else 0)
        (F n) := by
      have hhs : HasSum (fun i ↦ if i ∈ s n then (σ i : ℂ) • rankOne ℂ (f i) (e i) else 0)
          (∑ i ∈ s n, if i ∈ s n then (σ i : ℂ) • rankOne ℂ (f i) (e i) else 0) :=
        hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
      rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi] at hhs
    have hhasSum_diff : HasSum g (A - F n) :=
      (hsum.sub hF_sum).congr_fun fun i ↦ by by_cases hi : i ∈ s n <;> simp [g, hi]
    have hg_enorm (i : ι) : (g i).nuclearENorm = ENNReal.ofReal (if i ∈ s n then 0 else σ i) := by
      by_cases hi : i ∈ s n
      · simp [g, hi]
      · simp only [g, ite_eq_right hi, nuclearENorm_smul, nuclearENorm_rankOne, ← ofReal_norm,
          Complex.norm_real, Real.norm_of_nonneg (hσ₀ i), hf.1 i, he.1 i, ENNReal.ofReal_one,
          mul_one]
    have hdiff_le : (F n - A).nuclearENorm ≤
        ∑' i : ι, ENNReal.ofReal (if i ∈ s n then 0 else σ i) := by
      rw [← neg_sub, nuclearENorm_neg]
      simpa only [hg_enorm] using nuclearENorm_le_tsum_of_hasSum hhasSum_diff
    have hsum_ite : Summable (fun i : ι ↦ if i ∈ s n then (0 : ℝ) else σ i) :=
      hσ_sum.of_nonneg_of_le (fun i ↦ by split_ifs <;> linarith [hσ₀ i])
        (fun i ↦ by split_ifs <;> linarith [hσ₀ i])
    have htsum_eq : (∑' i : ι, if i ∈ s n then (0 : ℝ) else σ i) =
        (∑' i : ι, σ i) - ∑ i ∈ s n, σ i := by
      have hhs_fin : HasSum (fun i : ι ↦ if i ∈ s n then σ i else 0) (∑ i ∈ s n, σ i) := by
        have hhs : HasSum (fun i : ι ↦ if i ∈ s n then σ i else 0)
            (∑ i ∈ s n, if i ∈ s n then σ i else 0) :=
          hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
        rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi] at hhs
      have h1 : HasSum σ ((∑' i : ι, if i ∈ s n then (0 : ℝ) else σ i) + ∑ i ∈ s n, σ i) :=
        (hsum_ite.hasSum.add hhs_fin).congr_fun fun i ↦ by by_cases hi : i ∈ s n <;> simp [hi]
      linarith [h1.unique hσ_sum.hasSum]
    have hofReal : ∑' i : ι, ENNReal.ofReal (if i ∈ s n then 0 else σ i) =
        ENNReal.ofReal ((∑' i, σ i) - ∑ i ∈ s n, σ i) := by
      rw [← htsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by split_ifs <;> linarith [hσ₀ i])
        hsum_ite]
    rw [hofReal] at hdiff_le
    have hsub_nn : 0 ≤ (∑' i, σ i) - ∑ i ∈ s n, σ i := by
      rw [← htsum_eq]; exact tsum_nonneg fun i ↦ by split_ifs <;> linarith [hσ₀ i]
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff_le).trans_eq
      (ENNReal.toReal_ofReal hsub_nn)).trans (hs n).le

end NuclearHelpers

/-! ### Finite-rank determinant and Hadamard/Lipschitz estimates -/

section FiniteRankDet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma mapsTo_one_add_of_range_le {F : H →L[ℂ] H} {W : Submodule ℂ H}
    (hW : LinearMap.range F.toLinearMap ≤ W) :
    ∀ x ∈ W, (1 + F).toLinearMap x ∈ W := fun x hx ↦ by simpa using W.add_mem hx (hW ⟨x, rfl⟩)

private noncomputable def finRankDetOn (F : H →L[ℂ] H) (W : Submodule ℂ H)
    (hW : LinearMap.range F.toLinearMap ≤ W) : ℂ :=
  LinearMap.det ((1 + F).toLinearMap.restrict (mapsTo_one_add_of_range_le hW))

private lemma finRankDetOn_eq_of_le {F : H →L[ℂ] H} {W₁ W₂ : Submodule ℂ H}
    [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (h₁ : LinearMap.range F.toLinearMap ≤ W₁) (hle : W₁ ≤ W₂) :
    finRankDetOn F W₁ h₁ = finRankDetOn F W₂ (h₁.trans hle) := by
  let W₁' : Submodule ℂ W₂ := W₁.comap W₂.subtype
  let T₂ := (1 + F).toLinearMap.restrict (mapsTo_one_add_of_range_le (h₁.trans hle))
  have hinv : W₁' ≤ W₁'.comap T₂ := fun ⟨x, hx₂⟩ hx₁ ↦ by
    change x + F x ∈ W₁; exact W₁.add_mem hx₁ (h₁ ⟨x, rfl⟩)
  have hQ : W₁'.mapQ W₁' T₂ hinv = 1 := by
    ext ⟨x, hx₂⟩; apply (Submodule.Quotient.eq W₁').2
    change (x + F x) - x ∈ W₁; simpa using h₁ ⟨x, rfl⟩
  let hW₁_equiv : W₁ ≃ₗ[ℂ] W₁' :=
    { toFun x := ⟨⟨x.1, hle x.2⟩, x.2⟩, invFun y := ⟨y.1.1, y.2⟩,
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  change LinearMap.det _ = LinearMap.det T₂
  rw [LinearMap.det_eq_det_mul_det W₁' T₂ hinv, hQ, map_one, mul_one,
    ← LinearMap.det_conj _ hW₁_equiv.symm]
  rfl

private lemma finRankDetOn_eq_of_range_le {F : H →L[ℂ] H} {W₁ W₂ : Submodule ℂ H}
    [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (h₁ : LinearMap.range F.toLinearMap ≤ W₁) (h₂ : LinearMap.range F.toLinearMap ≤ W₂) :
    finRankDetOn F W₁ h₁ = finRankDetOn F W₂ h₂ := by
  have : FiniteDimensional ℂ (W₁ ⊔ W₂ : Submodule ℂ H) := Submodule.finiteDimensional_sup W₁ W₂
  exact (finRankDetOn_eq_of_le h₁ le_sup_left).trans (finRankDetOn_eq_of_le h₂ le_sup_right).symm

private noncomputable def finRankDet (F : H →L[ℂ] H) : ℂ := by
  classical
  exact if _ : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) then
    finRankDetOn F (LinearMap.range F.toLinearMap) le_rfl else 0

private lemma finRankDet_eq_finRankDetOn {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    finRankDet F = finRankDetOn F W hW := by
  classical
  have hfd : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := finiteDimensional_range_of_le hW
  rw [finRankDet, dite_eq_left hfd]
  exact finRankDetOn_eq_of_range_le le_rfl hW

private lemma finRankDet_zero : finRankDet (0 : H →L[ℂ] H) = 1 := by
  have hle : LinearMap.range (0 : H →L[ℂ] H).toLinearMap ≤ (⊥ : Submodule ℂ H) := by simp
  rw [finRankDet_eq_finRankDetOn hle, finRankDetOn]
  have h1 : ((1 + (0 : H →L[ℂ] H)).toLinearMap.restrict (mapsTo_one_add_of_range_le hle)) = 1 := by
    ext ⟨x, hx⟩
  rw [h1, map_one]

private lemma finRankDet_rankOne (x y : H) : finRankDet (rankOne ℂ x y) = 1 + ⟪y, x⟫_ℂ := by
  by_cases hx : x = 0
  · subst hx
    rw [show rankOne ℂ (0 : H) y = 0 by ext v; simp, finRankDet_zero, inner_zero_right, add_zero]
  · let W := Submodule.span ℂ {x}
    have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
    have hW : LinearMap.range (rankOne ℂ x y).toLinearMap ≤ W := by
      rintro _ ⟨v, rfl⟩; exact Submodule.smul_mem W ⟪y, v⟫_ℂ (Submodule.subset_span rfl)
    rw [finRankDet_eq_finRankDetOn hW, finRankDetOn]
    let bx : Module.Basis (Fin 1) ℂ W :=
      (Module.Basis.span (linearIndependent_unique_iff.2 hx :
        LinearIndependent ℂ (fun _ : Fin 1 ↦ x))).map <|
        LinearEquiv.ofEq _ _ (by simp [W, Set.range_const])
    let T := (1 + rankOne ℂ x y).toLinearMap.restrict (mapsTo_one_add_of_range_le hW)
    change LinearMap.det T = 1 + ⟪y, x⟫_ℂ
    rw [← LinearMap.det_toMatrix bx, Matrix.det_unique, LinearMap.toMatrix_apply,
      show (default : Fin 1) = 0 from rfl]
    have hbx0 : (bx 0 : H) = x := by simp [bx]
    have hT0 : T (bx 0) = (1 + ⟪y, x⟫_ℂ) • bx 0 := Subtype.ext <| by
      change (bx 0 : H) + ⟪y, (bx 0 : H)⟫_ℂ • x = (1 + ⟪y, x⟫_ℂ) • (bx 0 : H)
      rw [hbx0, add_smul, one_smul]
    rw [hT0, map_smul, bx.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]

private lemma norm_det_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ E) (U : E ≃ₗᵢ[ℂ] E) :
    ‖LinearMap.det U.toLinearEquiv.toLinearMap‖ = 1 := by
  let MU := LinearMap.toMatrix b.toBasis b.toBasis U.toLinearEquiv.toLinearMap
  have hMU_unitary : MUᴴ * MU = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm (r : Fin m) : (MUᴴ i r) * (MU r j) = ⟪U (b i), b r⟫_ℂ * ⟪b r, U (b j)⟫_ℂ := by
      rw [Matrix.conjTranspose_apply, Complex.star_def]; dsimp only [MU]
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
        b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply,
        b.repr_apply_apply, b.repr_apply_apply, inner_conj_symm]
      rfl
    simp_rw [hterm]
    rw [b.sum_inner_mul_inner (U (b i)) (U (b j)), U.inner_map_map]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
    · rw [ite_eq_right hij, b.orthonormal.2 hij]
  have h1 : (MUᴴ * MU).det = 1 := by rw [hMU_unitary, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow] at h1
  have hdet_sq : ‖MU.det‖ ^ 2 = 1 := by
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h1
  have hnorm1 : ‖MU.det‖ = 1 := by nlinarith [norm_nonneg MU.det, sq_nonneg (‖MU.det‖ - 1)]
  rwa [LinearMap.det_toMatrix] at hnorm1

private lemma norm_finRankDet_le_exp [CompleteSpace H] {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
    ‖finRankDet F‖ ≤ Real.exp F.nuclearENorm.toReal := by
  classical
  have hF_fin : F.nuclearENorm ≠ ∞ := (nuclearENorm_lt_top_of_finiteDimensional hF).ne
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hsum, hsing⟩ :=
    (F.isCompactOperator_of_nuclearENorm_ne_top hF_fin).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hf_mem (i : ι) : f i ∈ LinearMap.range F.toLinearMap := by
    have hFe : F (e i) = (σ i : ℂ) • f i := by
      refine (hsum.mapL (ContinuousLinearMap.apply ℂ H (e i))).unique ?_
      convert hasSum_ite_eq i ((σ i : ℂ) • f i) with j
      by_cases hji : j = i
      · subst hji; simp [inner_self_eq_norm_sq_to_K, he.1 j]
      · simp [hji, he.2 hji]
    refine ⟨((σ i)⁻¹ : ℂ) • e i, ?_⟩
    simp only [coe_coe, map_smul, hFe, smul_smul]
    rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hσ_pos i).ne'), one_smul]
  have hι_fin : Finite ι :=
    (LinearIndependent.of_comp (LinearMap.range F.toLinearMap).subtype
      (by simpa [Function.comp_def] using hf.linearIndependent) :
      LinearIndependent ℂ (fun i : ι ↦ (⟨f i, hf_mem i⟩ : LinearMap.range F.toLinearMap))).finite
  cases nonempty_fintype ι
  let k := Fintype.card ι; let eqv : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range e ∪ Set.range f)
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range e).union (Set.finite_range f))
  have hF_apply (x : H) : F x = ∑ i : ι, ((σ i : ℂ) * ⟪e i, x⟫_ℂ) • f i := by
    have hx : F x = ∑ i : ι, ((σ i : ℂ) • rankOne ℂ (f i) (e i)) x :=
      (hsum.mapL (ContinuousLinearMap.apply ℂ H x)).unique (hasSum_fintype _)
    rw [hx]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, rankOne_apply, smul_smul]
  have hFW : LinearMap.range F.toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩; rw [coe_coe, hF_apply]
    exact Submodule.sum_mem W fun i _ ↦
      Submodule.smul_mem W _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
  let m := Module.finrank ℂ W
  have hkm : k ≤ m := by
    have hli : LinearIndependent ℂ
        (fun i : ι ↦ (⟨e i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩ : W)) :=
      LinearIndependent.of_comp W.subtype he.linearIndependent
    simpa [k, m] using hli.fintype_card_le_finrank
  let s : Set (Fin m) := {j | j.1 < k}
  let v_e : Fin m → W := fun j ↦
    if hj : j.1 < k then ⟨e (eqv ⟨j.1, hj⟩), Submodule.subset_span (Or.inl ⟨_, rfl⟩)⟩ else 0
  let v_f : Fin m → W := fun j ↦
    if hj : j.1 < k then ⟨f (eqv ⟨j.1, hj⟩), Submodule.subset_span (Or.inr ⟨_, rfl⟩)⟩ else 0
  have hve_s (j : s) : s.domRestrict v_e j =
      ⟨e (eqv ⟨j.1.1, j.2⟩), Submodule.subset_span (Or.inl ⟨_, rfl⟩)⟩ := by
    change v_e j.1 = _; dsimp only [v_e]; exact dite_eq_left j.2
  have hvf_s (j : s) : s.domRestrict v_f j =
      ⟨f (eqv ⟨j.1.1, j.2⟩), Submodule.subset_span (Or.inr ⟨_, rfl⟩)⟩ := by
    change v_f j.1 = _; dsimp only [v_f]; exact dite_eq_left j.2
  have hve_on : Orthonormal ℂ (s.domRestrict v_e) :=
    ⟨fun j ↦ by rw [hve_s]; exact he.1 _, fun j₁ j₂ hj ↦ by
      change ⟪s.domRestrict v_e j₁, s.domRestrict v_e j₂⟫_ℂ = 0; rw [hve_s, hve_s]
      exact he.2 fun h ↦ hj (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin k → ℕ)
        (eqv.injective h))))⟩
  have hvf_on : Orthonormal ℂ (s.domRestrict v_f) :=
    ⟨fun j ↦ by rw [hvf_s]; exact hf.1 _, fun j₁ j₂ hj ↦ by
      change ⟪s.domRestrict v_f j₁, s.domRestrict v_f j₂⟫_ℂ = 0; rw [hvf_s, hvf_s]
      exact hf.2 fun h ↦ hj (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin k → ℕ)
        (eqv.injective h))))⟩
  obtain ⟨be, hbe⟩ := hve_on.exists_orthonormalBasis_extension_of_card_eq (by simp [m])
  obtain ⟨bf, hbf⟩ := hvf_on.exists_orthonormalBasis_extension_of_card_eq (by simp [m])
  let U : W ≃ₗᵢ[ℂ] W := be.repr.trans bf.repr.symm
  have hU_apply (j : Fin m) : U (be j) = bf j := by simp [U, be.repr_self, bf.repr_symm_single]
  let d : Fin m → ℝ := fun j ↦ if hj : j.1 < k then σ (eqv ⟨j.1, hj⟩) else 0
  have hd_nonneg (j : Fin m) : 0 ≤ d j := by by_cases hj : j.1 < k <;> simp [d, hj, hσ₀]
  let D : W →ₗ[ℂ] W := be.toBasis.constr ℂ (fun j ↦ (d j : ℂ) • be j)
  have hD_j (j : Fin m) : D (be j) = (d j : ℂ) • be j := by
    change be.toBasis.constr ℂ (fun i ↦ (d i : ℂ) • be i) (be.toBasis j) = _
    rw [Module.Basis.constr_basis]
  let T : W →ₗ[ℂ] W := (1 + F).toLinearMap.restrict (mapsTo_one_add_of_range_le hFW)
  have hT_eq : T = U.toLinearEquiv.toLinearMap.comp (U.symm.toLinearEquiv.toLinearMap + D) := by
    refine be.toBasis.ext fun j ↦ ?_
    rw [be.coe_toBasis]
    have hU_j : (U.toLinearEquiv.toLinearMap.comp (U.symm.toLinearEquiv.toLinearMap + D)) (be j) =
        be j + (d j : ℂ) • bf j := by
      rw [LinearMap.comp_apply, LinearMap.add_apply, hD_j, map_add, map_smul]
      change U (U.symm (be j)) + (d j : ℂ) • U (be j) = _; rw [U.apply_symm_apply, hU_apply]
    rw [hU_j]; apply Subtype.ext
    change (be j : H) + F (be j : H) = (be j : H) + (d j : ℂ) • (bf j : H)
    congr 1; rw [hF_apply]
    by_cases hj : j.1 < k
    · have hbej : (be j : H) = e (eqv ⟨j.1, hj⟩) := by
        simpa [v_e, hj] using congrArg Subtype.val (hbe j hj)
      have hbfj : (bf j : H) = f (eqv ⟨j.1, hj⟩) := by
        simpa [v_f, hj] using congrArg Subtype.val (hbf j hj)
      rw [Finset.sum_eq_single (eqv ⟨j.1, hj⟩)]
      · rw [hbej, hbfj, inner_self_eq_norm_sq_to_K, he.1]; simp [d, hj]
      · intro i _ hne; rw [hbej, he.2 hne, mul_zero, zero_smul]
      · simp
    · rw [Finset.sum_eq_zero]; · simp [d, hj]
      intro i _
      let j' : Fin m := ⟨(eqv.symm i).1, lt_of_lt_of_le (eqv.symm i).2 hkm⟩
      have hj' : j'.1 < k := (eqv.symm i).2
      have hbej' : (be j' : H) = e i := by
        simpa [v_e, j', hj'] using congrArg Subtype.val (hbe j' hj')
      have hne_jj' : j' ≠ j := fun h ↦ hj (h ▸ hj')
      rw [← hbej', ← Submodule.coe_inner, be.orthonormal.2 hne_jj', mul_zero, zero_smul]
  have hcol_norm (j : Fin m) :
      ‖((U.symm.toLinearEquiv.toLinearMap + D) ∘ be.toBasis) j‖ ≤ Real.exp (d j) := by
    change ‖U.symm (be j) + D (be j)‖ ≤ Real.exp (d j)
    rw [hD_j]
    calc ‖U.symm (be j) + (d j : ℂ) • be j‖
        ≤ ‖U.symm (be j)‖ + ‖(d j : ℂ) • be j‖ := norm_add_le _ _
      _ = 1 + d j := by
        rw [U.symm.norm_map, be.orthonormal.1 j, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (hd_nonneg j), be.orthonormal.1 j, mul_one]
      _ ≤ Real.exp (d j) := by linarith [Real.add_one_le_exp (d j)]
  have hsum_d : ∑ j : Fin m, d j = F.nuclearENorm.toReal := by
    have htsum_σ : ∑ i : ι, σ i = F.nuclearENorm.toReal := by
      rw [← (hasSum_fintype σ).tsum_eq, ← TauCeti.tsum_decreasingRearrangement hσ₀ hσ_null]
      simp_rw [← hsing]
      rw [ContinuousLinearMap.nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
      rfl
    rw [← htsum_σ, ← eqv.sum_comp σ, show ∑ j : Fin m, d j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), d j from (Finset.sum_subset
        (Finset.filter_subset _ _) fun j _ hj ↦ by simp [d, show ¬ j.1 < k by simpa using hj]).symm]
    exact Finset.sum_bij (fun (j : Fin m) (hj : j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k)) ↦
        (⟨j.1, (Finset.mem_filter.1 hj).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun l _ ↦ ⟨⟨l.1, lt_of_lt_of_le l.2 hkm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, l.2⟩, rfl⟩)
      (fun j hj ↦ by simp [d, (Finset.mem_filter.1 hj).2])
  rw [finRankDet_eq_finRankDetOn hFW, finRankDetOn]
  change ‖LinearMap.det T‖ ≤ Real.exp F.nuclearENorm.toReal
  rw [hT_eq, LinearMap.det_comp, norm_mul, norm_det_linearIsometryEquiv be U, one_mul]
  have hdet_eq : LinearMap.det (U.symm.toLinearEquiv.toLinearMap + D) =
      be.toBasis.det ((U.symm.toLinearEquiv.toLinearMap + D) ∘ be.toBasis) := by
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rw [hdet_eq]
  exact (be.norm_det_le_prod_norm _).trans <|
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hcol_norm j).trans_eq <| by
      rw [← Real.exp_sum, hsum_d]

private lemma differentiable_finRankDet_add_smul {F G : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap))
    (hG : FiniteDimensional ℂ (LinearMap.range G.toLinearMap)) :
    Differentiable ℂ (fun z : ℂ ↦ finRankDet (F + z • G)) := by
  classical
  let W : Submodule ℂ H := LinearMap.range F.toLinearMap ⊔ LinearMap.range G.toLinearMap
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_sup _ _
  have hFW : LinearMap.range F.toLinearMap ≤ W := le_sup_left
  have hGW : LinearMap.range G.toLinearMap ≤ W := le_sup_right
  let b := Module.finBasis ℂ W
  let T₀ := (1 + F).toLinearMap.restrict (mapsTo_one_add_of_range_le hFW)
  let T₁ := G.toLinearMap.restrict (p := W) fun x _ ↦ hGW ⟨x, rfl⟩
  have heq (z : ℂ) : finRankDet (F + z • G) =
      (LinearMap.toMatrix b b T₀ + z • LinearMap.toMatrix b b T₁).det := by
    have hFGW : LinearMap.range (F + z • G).toLinearMap ≤ W := by
      rintro _ ⟨x, rfl⟩; exact W.add_mem (hFW ⟨x, rfl⟩) (W.smul_mem z (hGW ⟨x, rfl⟩))
    rw [finRankDet_eq_finRankDetOn hFGW, finRankDetOn, ← LinearMap.det_toMatrix b,
      ← map_smul, ← map_add]
    congr 2; ext ⟨x, hx⟩; simp [T₀, T₁, add_assoc]
  simpa only [heq] using differentiable_det_add_smul (LinearMap.toMatrix b b T₀)
    (LinearMap.toMatrix b b T₁)

private lemma norm_finRankDet_sub_le [CompleteSpace H] {F G : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap))
    (hG : FiniteDimensional ℂ (LinearMap.range G.toLinearMap)) :
    ‖finRankDet F - finRankDet G‖ ≤
      (F - G).nuclearENorm.toReal *
        Real.exp (max F.nuclearENorm.toReal G.nuclearENorm.toReal + 1) := by
  let D := F - G
  let W₀ : Submodule ℂ H := LinearMap.range F.toLinearMap ⊔ LinearMap.range G.toLinearMap
  have : FiniteDimensional ℂ W₀ := Submodule.finiteDimensional_sup _ _
  have hD_fd : FiniteDimensional ℂ (LinearMap.range D.toLinearMap) :=
    finiteDimensional_range_of_le (W := W₀) (by
      rintro _ ⟨x, rfl⟩
      exact W₀.sub_mem (le_sup_left (a := LinearMap.range F.toLinearMap) ⟨x, rfl⟩)
        (le_sup_right (b := LinearMap.range G.toLinearMap) ⟨x, rfl⟩))
  by_cases hD0 : D = 0
  · rw [sub_eq_zero.1 hD0]; simp
  · have hF_fin := (nuclearENorm_lt_top_of_finiteDimensional hF).ne
    have hG_fin := (nuclearENorm_lt_top_of_finiteDimensional hG).ne
    have hD_fin := (nuclearENorm_lt_top_of_finiteDimensional hD_fd).ne
    have hd_pos : 0 < D.nuclearENorm.toReal :=
      ENNReal.toReal_pos (mt (nuclearENorm_eq_zero D).1 hD0) hD_fin
    let d := D.nuclearENorm.toReal
    let M := max F.nuclearENorm.toReal G.nuclearENorm.toReal
    let g : ℂ → ℂ := fun z ↦ finRankDet (G + z • D)
    have hg_diff : Differentiable ℂ g := differentiable_finRankDet_add_smul hG hD_fd
    have hderiv_bound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖deriv g (t : ℂ)‖ ≤ d * Real.exp (M + 1) := by
      let R := d⁻¹
      refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (inv_pos.2 hd_pos : 0 < R)
        hg_diff.diffContOnCl (C := Real.exp (M + 1)) fun z hz ↦ ?_).trans_eq
        (by rw [div_eq_mul_inv, inv_inv, mul_comm])
      have hz_dist : ‖z - (t : ℂ)‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      let w := z - (t : ℂ)
      have hdecomp : G + z • D = ((1 - t : ℝ) : ℂ) • G + (t : ℂ) • F + w • D := by
        rw [show z = (t : ℂ) + w by ring, add_smul, ← add_assoc]; congr 1; ext x
        simp only [D, add_apply, smul_apply, sub_apply, Complex.ofReal_sub, Complex.ofReal_one]
        module
      let W₁ : Submodule ℂ H := LinearMap.range G.toLinearMap ⊔ LinearMap.range D.toLinearMap
      have : FiniteDimensional ℂ W₁ := Submodule.finiteDimensional_sup _ _
      have hfd_z : FiniteDimensional ℂ (LinearMap.range (G + z • D).toLinearMap) :=
        finiteDimensional_range_of_le (W := W₁) (by
          rintro _ ⟨x, rfl⟩
          exact W₁.add_mem (le_sup_left (a := LinearMap.range G.toLinearMap) ⟨x, rfl⟩)
            (W₁.smul_mem z (le_sup_right (b := LinearMap.range D.toLinearMap) ⟨x, rfl⟩)))
      refine (norm_finRankDet_le_exp hfd_z).trans (Real.exp_le_exp.2 ?_)
      have hlt1 : (((1 - t : ℝ) : ℂ) • G).nuclearENorm < ∞ := by
        rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top (lt_top_iff_ne_top.2 hG_fin)
      have hlt2 : ((t : ℂ) • F).nuclearENorm < ∞ := by
        rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top (lt_top_iff_ne_top.2 hF_fin)
      have hlt3 : (w • D).nuclearENorm < ∞ := by
        rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top (lt_top_iff_ne_top.2 hD_fin)
      have h1 : (G + z • D).nuclearENorm.toReal ≤
          (1 - t) * G.nuclearENorm.toReal + t * F.nuclearENorm.toReal + R * d := by
        rw [hdecomp]
        have htr := (nuclearENorm_add_toReal_le (nuclearENorm_add_lt_top hlt1 hlt2) hlt3).trans
          (add_le_add_left (nuclearENorm_add_toReal_le hlt1 hlt2) _)
        have hs1 :
            (((1 - t : ℝ) : ℂ) • G).nuclearENorm.toReal = (1 - t) * G.nuclearENorm.toReal := by
          rw [nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
            ENNReal.toReal_ofReal (norm_nonneg _), Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
        have hs2 : ((t : ℂ) • F).nuclearENorm.toReal = t * F.nuclearENorm.toReal := by
          rw [nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
            ENNReal.toReal_ofReal (norm_nonneg _), Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hs3 : (w • D).nuclearENorm.toReal = R * d := by
          rw [nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
            ENNReal.toReal_ofReal (norm_nonneg _), hz_dist]
        linarith
      have hRd : R * d = 1 := inv_mul_cancel₀ hd_pos.ne'
      linarith [mul_le_mul_of_nonneg_left
          (le_max_right F.nuclearENorm.toReal G.nuclearENorm.toReal) (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left
          (le_max_left F.nuclearENorm.toReal G.nuclearENorm.toReal) ht.1]
    simpa [g, D] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (0 : ℝ) 1)
      (f := fun t : ℝ ↦ g (t : ℂ)) (f' := fun t : ℝ ↦ deriv g (t : ℂ)) (C := d * Real.exp (M + 1))
      (fun t _ ↦ ((hg_diff (t : ℂ)).hasDerivAt.comp_ofReal).hasDerivWithinAt)
      (fun t ht ↦ hderiv_bound t ht)
      (convex_Icc 0 1) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)

end FiniteRankDet

/-! ### Continuous extension to trace-class operators -/

section TraceClassExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tendsto_finRankDet_of_finiteRank_seq {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {F : ℕ → (H →L[ℂ] H)} (hF_fd : ∀ n, FiniteDimensional ℂ (LinearMap.range (F n).toLinearMap))
    (hF_lim : Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal) atTop (𝓝 0)) :
    ∃ L : ℂ, Tendsto (fun n ↦ finRankDet (F n)) atTop (𝓝 L) := by
  have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
  have hF_bdd : ∀ᶠ n in atTop, (F n).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + 1 := by
    filter_upwards [hF_lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hle : (F n).nuclearENorm.toReal ≤
        (F n - A).nuclearENorm.toReal + A.nuclearENorm.toReal := by
      simpa using nuclearENorm_add_toReal_le (nuclearENorm_sub_lt_top (hF_fin n) hA) hA
    linarith
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  let C := Real.exp (A.nuclearENorm.toReal + 2)
  have hC : 0 < C := Real.exp_pos _
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hF_bdd.and (hF_lim.eventually (gt_mem_nhds (div_pos hε (mul_pos two_pos hC)))))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hsub : (F m - F n).nuclearENorm.toReal ≤
      (F m - A).nuclearENorm.toReal + (F n - A).nuclearENorm.toReal := by
    rw [show F m - F n = (F m - A) - (F n - A) by abel]
    exact nuclearENorm_sub_toReal_le (nuclearENorm_sub_lt_top (hF_fin m) hA)
      (nuclearENorm_sub_lt_top (hF_fin n) hA)
  calc ‖finRankDet (F m) - finRankDet (F n)‖
      ≤ ((F m - A).nuclearENorm.toReal + (F n - A).nuclearENorm.toReal) * C :=
        (norm_finRankDet_sub_le (hF_fd m) (hF_fd n)).trans <|
          mul_le_mul hsub (Real.exp_le_exp.2 (by linarith [max_le (hN m hm).1 (hN n hn).1]))
            (Real.exp_nonneg _) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ < (ε / (2 * C) + ε / (2 * C)) * C :=
        mul_lt_mul_of_pos_right (add_lt_add (hN m hm).2 (hN n hn).2) hC
    _ = ε := by field_simp; ring

private lemma tendsto_finRankDet_unique {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {F G : ℕ → (H →L[ℂ] H)}
    (hF_fd : ∀ n, FiniteDimensional ℂ (LinearMap.range (F n).toLinearMap))
    (hG_fd : ∀ n, FiniteDimensional ℂ (LinearMap.range (G n).toLinearMap))
    (hF_lim : Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal) atTop (𝓝 0))
    (hG_lim : Tendsto (fun n ↦ (G n - A).nuclearENorm.toReal) atTop (𝓝 0))
    {L₁ L₂ : ℂ} (hL₁ : Tendsto (fun n ↦ finRankDet (F n)) atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun n ↦ finRankDet (G n)) atTop (𝓝 L₂)) : L₁ = L₂ := by
  have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
  have hG_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hG_fd n)
  have hdiff : Tendsto (fun n ↦ finRankDet (F n) - finRankDet (G n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun n ↦ ((F n - A).nuclearENorm.toReal +
        (G n - A).nuclearENorm.toReal) * Real.exp (A.nuclearENorm.toReal + 2)) ?_
      (by simpa using (hF_lim.add hG_lim).mul_const (Real.exp (A.nuclearENorm.toReal + 2)))
    filter_upwards [hF_lim.eventually (gt_mem_nhds zero_lt_one),
      hG_lim.eventually (gt_mem_nhds zero_lt_one)] with n hFn hGn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hFn_le : (F n).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + 1 := by
      linarith [show (F n).nuclearENorm.toReal ≤
        (F n - A).nuclearENorm.toReal + A.nuclearENorm.toReal by
        simpa using nuclearENorm_add_toReal_le (nuclearENorm_sub_lt_top (hF_fin n) hA) hA]
    have hGn_le : (G n).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + 1 := by
      linarith [show (G n).nuclearENorm.toReal ≤
        (G n - A).nuclearENorm.toReal + A.nuclearENorm.toReal by
        simpa using nuclearENorm_add_toReal_le (nuclearENorm_sub_lt_top (hG_fin n) hA) hA]
    have hFG : (F n - G n).nuclearENorm.toReal ≤
        (F n - A).nuclearENorm.toReal + (G n - A).nuclearENorm.toReal := by
      rw [show F n - G n = (F n - A) - (G n - A) by abel]
      exact nuclearENorm_sub_toReal_le (nuclearENorm_sub_lt_top (hF_fin n) hA)
        (nuclearENorm_sub_lt_top (hG_fin n) hA)
    exact (norm_finRankDet_sub_le (hF_fd n) (hG_fd n)).trans <|
      mul_le_mul hFG (Real.exp_le_exp.2 (by linarith [max_le hFn_le hGn_le]))
        (Real.exp_nonneg _) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  exact sub_eq_zero.1 (tendsto_nhds_unique (hL₁.sub hL₂) hdiff)

/-- **Fredholm determinant of a trace-class operator.** For `A : H →L[ℂ] H` with finite trace norm
(`A.nuclearENorm < ∞`), `A.hilbertFredholmDet` is the trace-norm continuous extension of
$\det(I + F)$ from finite-rank operators; for non-trace-class operators (`A.nuclearENorm = ∞`),
it takes the totalized value `0`. -/
noncomputable def hilbertFredholmDet (A : H →L[ℂ] H) : ℂ :=
  if hA : A.nuclearENorm < ∞ then
    limUnder atTop fun n ↦
      LinearMap.det ((1 + (exists_finiteRank_tendsto_nuclearENorm hA).choose n).toLinearMap.restrict
        (p := LinearMap.range ((exists_finiteRank_tendsto_nuclearENorm hA).choose n).toLinearMap)
        fun x hx ↦ by simpa using Submodule.add_mem _ hx ⟨x, rfl⟩)
  else 0

/-- Definitional unfolding of `ContinuousLinearMap.hilbertFredholmDet`. -/
theorem hilbertFredholmDet_def (A : H →L[ℂ] H) :
    A.hilbertFredholmDet =
      if hA : A.nuclearENorm < ∞ then
        limUnder atTop fun n ↦
          LinearMap.det
            ((1 + (exists_finiteRank_tendsto_nuclearENorm hA).choose n).toLinearMap.restrict
              (p := LinearMap.range
                ((exists_finiteRank_tendsto_nuclearENorm hA).choose n).toLinearMap)
              fun x hx ↦ by simpa using Submodule.add_mem _ hx ⟨x, rfl⟩)
      else 0 := (rfl)

/-- Totalized-value guard: `A.hilbertFredholmDet = 0` whenever `A.nuclearENorm = ∞`. -/
theorem fredholmDet_of_nuclearENorm_eq_top {A : H →L[ℂ] H} (hA : A.nuclearENorm = ∞) :
    A.hilbertFredholmDet = 0 := by
  rw [hilbertFredholmDet_def, dite_eq_right (by simp [hA])]

private lemma tendsto_finRankDet_eq_fredholmDet {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {F : ℕ → (H →L[ℂ] H)} (hF_fd : ∀ n, FiniteDimensional ℂ (LinearMap.range (F n).toLinearMap))
    (hF_lim : Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ finRankDet (F n)) atTop (𝓝 A.hilbertFredholmDet) := by
  obtain ⟨L, hL⟩ := tendsto_finRankDet_of_finiteRank_seq hA hF_fd hF_lim
  let G := (exists_finiteRank_tendsto_nuclearENorm hA).choose
  have hG_fd := (exists_finiteRank_tendsto_nuclearENorm hA).choose_spec.1
  have hG_lim := (exists_finiteRank_tendsto_nuclearENorm hA).choose_spec.2
  obtain ⟨L', hL'⟩ := tendsto_finRankDet_of_finiteRank_seq hA hG_fd hG_lim
  have hG_eq (n : ℕ) : finRankDet (G n) =
      LinearMap.det ((1 + G n).toLinearMap.restrict (p := LinearMap.range (G n).toLinearMap)
        fun x hx ↦ by simpa using Submodule.add_mem _ hx ⟨x, rfl⟩) := by
    have := hG_fd n; exact finRankDet_eq_finRankDetOn (le_refl (LinearMap.range (G n).toLinearMap))
  have hL'_eq : A.hilbertFredholmDet = L' := by
    rw [hilbertFredholmDet_def, dite_eq_left hA]; exact (hL'.congr hG_eq).limUnder_eq
  rwa [hL'_eq, ← tendsto_finRankDet_unique hA hF_fd hG_fd hF_lim hG_lim hL hL']

private lemma fredholmDet_eq_finRankDet {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
    F.hilbertFredholmDet = finRankDet F :=
  tendsto_nhds_unique (tendsto_finRankDet_eq_fredholmDet
    (nuclearENorm_lt_top_of_finiteDimensional hF) (F := fun _ ↦ F) (fun _ ↦ hF) (by simp))
    tendsto_const_nhds

/-- For any finite-rank operator `F : H →L[ℂ] H` and any finite-dimensional subspace
`W : Submodule ℂ H` containing `LinearMap.range F.toLinearMap`, `F.hilbertFredholmDet` equals the
finite-dimensional determinant of `(1 + F)` restricted to `W`. -/
theorem fredholmDet_eq_det_restrict {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    F.hilbertFredholmDet =
      LinearMap.det ((1 + F).toLinearMap.restrict (p := W) fun x hx ↦ by
        simpa using W.add_mem hx (hW ⟨x, rfl⟩)) := by
  rw [fredholmDet_eq_finRankDet (finiteDimensional_range_of_le hW),
    finRankDet_eq_finRankDetOn hW, finRankDetOn]

/-- The Fredholm determinant of the zero operator equals `1`. -/
@[simp]
theorem hilbertFredholmDet_zero : (0 : H →L[ℂ] H).hilbertFredholmDet = 1 := by
  have h0 : FiniteDimensional ℂ (LinearMap.range (0 : H →L[ℂ] H).toLinearMap) := by
    rw [show LinearMap.range (0 : H →L[ℂ] H).toLinearMap = ⊥ by ext x; simp]; infer_instance
  rw [fredholmDet_eq_finRankDet h0, finRankDet_zero]

/-- **Rank-one Fredholm determinant formula.** For all `x, y : H`,
`(InnerProductSpace.rankOne ℂ x y).hilbertFredholmDet = 1 + ⟪y, x⟫_ℂ`. -/
@[simp]
theorem fredholmDet_rankOne (x y : H) :
    (rankOne ℂ x y).hilbertFredholmDet = 1 + ⟪y, x⟫_ℂ := by
  have : FiniteDimensional ℂ (Submodule.span ℂ {x}) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
  have hfd : FiniteDimensional ℂ (LinearMap.range (rankOne ℂ x y).toLinearMap) :=
    finiteDimensional_range_of_le (W := Submodule.span ℂ {x}) (by
      rintro _ ⟨v, rfl⟩; exact Submodule.smul_mem _ ⟪y, v⟫_ℂ (Submodule.subset_span rfl))
  rw [fredholmDet_eq_finRankDet hfd, finRankDet_rankOne]

/-- **Hadamard exponential bound for the Fredholm determinant.** For every trace-class operator
`A : H →L[ℂ] H`, `‖A.hilbertFredholmDet‖ ≤ Real.exp A.nuclearENorm.toReal`. -/
theorem norm_fredholmDet_le_exp {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    ‖A.hilbertFredholmDet‖ ≤ Real.exp A.nuclearENorm.toReal := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  exact le_of_tendsto_of_tendsto (tendsto_finRankDet_eq_fredholmDet hA hF_fd hF_lim).norm
    (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_nuclearENorm_toReal_of_sub hA
        (Eventually.of_forall fun n ↦ nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)) hF_lim))
    (Eventually.of_forall fun n ↦ norm_finRankDet_le_exp (hF_fd n))

/-- **Trace-norm local Lipschitz perturbation bound for the Fredholm determinant.** For any two
trace-class operators `A, B : H →L[ℂ] H`, `‖A.hilbertFredholmDet - B.hilbertFredholmDet‖` is
bounded by
`(A - B).nuclearENorm.toReal * Real.exp (max A.nuclearENorm.toReal B.nuclearENorm.toReal + 1)`. -/
theorem norm_fredholmDet_sub_le {A B : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    ‖A.hilbertFredholmDet - B.hilbertFredholmDet‖ ≤
      (A - B).nuclearENorm.toReal *
        Real.exp (max A.nuclearENorm.toReal B.nuclearENorm.toReal + 1) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  obtain ⟨G, hG_fd, hG_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hB
  have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
  have hG_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hG_fd n)
  have hF_nlim := tendsto_nuclearENorm_toReal_of_sub hA (Eventually.of_forall hF_fin) hF_lim
  have hG_nlim := tendsto_nuclearENorm_toReal_of_sub hB (Eventually.of_forall hG_fin) hG_lim
  have hFG_nlim : Tendsto (fun n ↦ (F n - G n).nuclearENorm.toReal) atTop
      (𝓝 (A - B).nuclearENorm.toReal) := by
    refine tendsto_nuclearENorm_toReal_of_sub (nuclearENorm_sub_lt_top hA hB)
      (Eventually.of_forall fun n ↦ nuclearENorm_sub_lt_top (hF_fin n) (hG_fin n)) ?_
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (by simpa using hF_lim.add hG_lim)
    rw [show F n - G n - (A - B) = (F n - A) - (G n - B) by abel]
    exact nuclearENorm_sub_toReal_le (nuclearENorm_sub_lt_top (hF_fin n) hA)
      (nuclearENorm_sub_lt_top (hG_fin n) hB)
  exact le_of_tendsto_of_tendsto
    ((tendsto_finRankDet_eq_fredholmDet hA hF_fd hF_lim).sub
      (tendsto_finRankDet_eq_fredholmDet hB hG_fd hG_lim)).norm
    (hFG_nlim.mul (Real.continuous_exp.continuousAt.tendsto.comp
      ((hF_nlim.max hG_nlim).add tendsto_const_nhds)))
    (Eventually.of_forall fun n ↦ norm_finRankDet_sub_le (hF_fd n) (hG_fd n))

/-- **Trace-norm continuity of the Fredholm determinant.** If a net or sequence `A_n` of
trace-class operators converges to a trace-class operator `A` in trace norm, then
`(A_n).hilbertFredholmDet → A.hilbertFredholmDet`. -/
theorem tendsto_fredholmDet_of_tendsto_nuclearENorm {α : Type*} {l : Filter α}
    {A_n : α → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (hAn : ∀ᶠ n in l, (A_n n).nuclearENorm < ∞)
    (hlim : Tendsto (fun n ↦ (A_n n - A).nuclearENorm.toReal) l (𝓝 0)) :
    Tendsto (fun n ↦ (A_n n).hilbertFredholmDet) l (𝓝 A.hilbertFredholmDet) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun n ↦
      (A_n n - A).nuclearENorm.toReal * Real.exp (A.nuclearENorm.toReal + 2)) ?_
    (by simpa using hlim.mul_const (Real.exp (A.nuclearENorm.toReal + 2)))
  filter_upwards [hAn, hlim.eventually (gt_mem_nhds zero_lt_one)] with n hAn_lt hsmall
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hle : (A_n n).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + 1 := by
    linarith [show (A_n n).nuclearENorm.toReal ≤
      (A_n n - A).nuclearENorm.toReal + A.nuclearENorm.toReal by
      simpa using nuclearENorm_add_toReal_le (nuclearENorm_sub_lt_top hAn_lt hA) hA]
  have hmax : max (A_n n).nuclearENorm.toReal A.nuclearENorm.toReal + 1 ≤
      A.nuclearENorm.toReal + 2 := by
    linarith [max_le hle (by linarith : A.nuclearENorm.toReal ≤ A.nuclearENorm.toReal + 1)]
  exact (norm_fredholmDet_sub_le hAn_lt hA).trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmax) ENNReal.toReal_nonneg

end TraceClassExtension

/-! ### Multiplicativity, Sylvester identities, adjoint, and unitary invariance -/

section AlgebraicAndSymmetries

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Multiplicativity of the Fredholm determinant.** For any trace-class operators
`A, B : H →L[ℂ] H`,
`(A + B + A ∘L B).hilbertFredholmDet = A.hilbertFredholmDet * B.hilbertFredholmDet`. -/
theorem fredholmDet_mul_formula {A B : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    (A + B + A ∘L B).hilbertFredholmDet = A.hilbertFredholmDet * B.hilbertFredholmDet := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  obtain ⟨G, hG_fd, hG_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hB
  have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
  have hG_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hG_fd n)
  have hAB_fin : (A + B + A ∘L B).nuclearENorm < ∞ :=
    nuclearENorm_add_lt_top (nuclearENorm_add_lt_top hA hB)
      ((nuclearENorm_comp_left_le A B).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hB))
  have hFG_fin (n : ℕ) : (F n + G n + F n ∘L G n).nuclearENorm < ∞ :=
    nuclearENorm_add_lt_top (nuclearENorm_add_lt_top (hF_fin n) (hG_fin n))
      ((nuclearENorm_comp_left_le (F n) (G n)).trans_lt
        (ENNReal.mul_lt_top eNorm_lt_top (hG_fin n)))
  have hG_op_bdd : ∀ᶠ n in atTop, ‖G n‖ ≤ ‖B‖ + 1 := by
    filter_upwards [hG_lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hnorm_le : ‖G n - B‖ ≤ (G n - B).nuclearENorm.toReal := by
      have h2 := ENNReal.toReal_mono (nuclearENorm_sub_lt_top (hG_fin n) hB).ne
        (enorm_le_nuclearENorm _)
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    linarith [show ‖G n‖ ≤ ‖G n - B‖ + ‖B‖ by simpa using norm_add_le (G n - B) B]
  have hFG_lim : Tendsto (fun n ↦ (F n + G n + F n ∘L G n - (A + B + A ∘L B)).nuclearENorm.toReal)
      atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun n ↦
        ((F n - A).nuclearENorm.toReal + (G n - B).nuclearENorm.toReal) +
        ((F n - A).nuclearENorm.toReal * (‖B‖ + 1) + ‖A‖ * (G n - B).nuclearENorm.toReal))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal + (G n - B).nuclearENorm.toReal)
          atTop (𝓝 0) := by simpa using hF_lim.add hG_lim
      have h2 : Tendsto (fun n ↦ (F n - A).nuclearENorm.toReal * (‖B‖ + 1) +
          ‖A‖ * (G n - B).nuclearENorm.toReal) atTop (𝓝 0) := by
        simpa using (hF_lim.mul_const (‖B‖ + 1)).add (hG_lim.const_mul ‖A‖)
      simpa using h1.add h2
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards [hG_op_bdd] with n hGn
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, show F n + G n + F n ∘L G n - (A + B + A ∘L B) =
      ((F n - A) + (G n - B)) + ((F n - A) ∘L G n + A ∘L (G n - B)) by ext x; simp; abel]
    have h1 := nuclearENorm_comp_right_le (F n - A) (G n)
    have h2 := nuclearENorm_comp_left_le A (G n - B)
    have h1_lt : ((F n - A) ∘L G n).nuclearENorm < ∞ :=
      h1.trans_lt (ENNReal.mul_lt_top (nuclearENorm_sub_lt_top (hF_fin n) hA) eNorm_lt_top)
    have h2_lt : (A ∘L (G n - B)).nuclearENorm < ∞ :=
      h2.trans_lt (ENNReal.mul_lt_top eNorm_lt_top (nuclearENorm_sub_lt_top (hG_fin n) hB))
    have h1_to : ((F n - A) ∘L G n).nuclearENorm.toReal ≤
        (F n - A).nuclearENorm.toReal * (‖B‖ + 1) := by
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (nuclearENorm_sub_lt_top (hF_fin n) hA).ne eNorm_ne_top) h1
      rw [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hto
      exact hto.trans (mul_le_mul_of_nonneg_left hGn ENNReal.toReal_nonneg)
    have h2_to : (A ∘L (G n - B)).nuclearENorm.toReal ≤ ‖A‖ * (G n - B).nuclearENorm.toReal := by
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top eNorm_ne_top (nuclearENorm_sub_lt_top (hG_fin n) hB).ne) h2
      rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hto
    linarith [nuclearENorm_add_toReal_le
        (nuclearENorm_add_lt_top (nuclearENorm_sub_lt_top (hF_fin n) hA)
          (nuclearENorm_sub_lt_top (hG_fin n) hB)) (nuclearENorm_add_lt_top h1_lt h2_lt),
      nuclearENorm_add_toReal_le (nuclearENorm_sub_lt_top (hF_fin n) hA)
        (nuclearENorm_sub_lt_top (hG_fin n) hB), nuclearENorm_add_toReal_le h1_lt h2_lt]
  have hlim_lhs := tendsto_fredholmDet_of_tendsto_nuclearENorm hAB_fin
    (Eventually.of_forall hFG_fin) hFG_lim
  have hlim_rhs := (tendsto_fredholmDet_of_tendsto_nuclearENorm hA
      (Eventually.of_forall hF_fin) hF_lim).mul
    (tendsto_fredholmDet_of_tendsto_nuclearENorm hB (Eventually.of_forall hG_fin) hG_lim)
  refine tendsto_nhds_unique (hlim_lhs.congr fun n ↦ ?_) hlim_rhs
  let W : Submodule ℂ H := LinearMap.range (F n).toLinearMap ⊔ LinearMap.range (G n).toLinearMap
  have := hF_fd n; have := hG_fd n
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_sup _ _
  have hFW : LinearMap.range (F n).toLinearMap ≤ W := le_sup_left
  have hGW : LinearMap.range (G n).toLinearMap ≤ W := le_sup_right
  have hFGW : LinearMap.range (F n + G n + F n ∘L G n).toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact W.add_mem (W.add_mem (hFW ⟨x, rfl⟩) (hGW ⟨x, rfl⟩)) (hFW ⟨G n x, rfl⟩)
  rw [fredholmDet_eq_det_restrict hFGW, fredholmDet_eq_det_restrict hFW,
    fredholmDet_eq_det_restrict hGW, ← LinearMap.det_comp]
  congr 1; ext ⟨x, hx⟩
  change x + (F n x + G n x + F n (G n x)) = (x + G n x) + F n (x + G n x)
  rw [map_add]; abel

/-- **Rectangular Sylvester–Weinstein–Aronszajn identity (trace-class left factor).** If
`A : H₁ →L[ℂ] H₂` is trace-class and `B : H₂ →L[ℂ] H₁` is bounded, then
`(A ∘L B).hilbertFredholmDet = (B ∘L A).hilbertFredholmDet`. -/
theorem fredholmDet_comp_comm_of_left {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞)
    (B : H₂ →L[ℂ] H₁) : (A ∘L B).hilbertFredholmDet = (B ∘L A).hilbertFredholmDet := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
  have hAB := (nuclearENorm_comp_right_le A B).trans_lt (ENNReal.mul_lt_top hA eNorm_lt_top)
  have hBA := (nuclearENorm_comp_left_le B A).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hA)
  have hFB_fin (n : ℕ) :=
    (nuclearENorm_comp_right_le (F n) B).trans_lt (ENNReal.mul_lt_top (hF_fin n) eNorm_lt_top)
  have hBF_fin (n : ℕ) :=
    (nuclearENorm_comp_left_le B (F n)).trans_lt (ENNReal.mul_lt_top eNorm_lt_top (hF_fin n))
  have hFB_lim : Tendsto (fun n ↦ (F n ∘L B - A ∘L B).nuclearENorm.toReal) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (by simpa using hF_lim.mul_const ‖B‖)
    rw [show F n ∘L B - A ∘L B = (F n - A) ∘L B by ext y; simp]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (nuclearENorm_sub_lt_top (hF_fin n) hA).ne eNorm_ne_top)
      (nuclearENorm_comp_right_le (F n - A) B)
    rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hto
  have hBF_lim : Tendsto (fun n ↦ (B ∘L F n - B ∘L A).nuclearENorm.toReal) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (by simpa using hF_lim.const_mul ‖B‖)
    rw [show B ∘L F n - B ∘L A = B ∘L (F n - A) by ext x; simp]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top eNorm_ne_top (nuclearENorm_sub_lt_top (hF_fin n) hA).ne)
      (nuclearENorm_comp_left_le B (F n - A))
    rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hto
  have hlhs :=
    tendsto_fredholmDet_of_tendsto_nuclearENorm hAB (Eventually.of_forall hFB_fin) hFB_lim
  have hrhs :=
    tendsto_fredholmDet_of_tendsto_nuclearENorm hBA (Eventually.of_forall hBF_fin) hBF_lim
  refine tendsto_nhds_unique (hlhs.congr fun n ↦ ?_) hrhs
  classical
  have := hF_fd n
  let W₂ := LinearMap.range (F n).toLinearMap
  let W₁ := W₂.map B.toLinearMap
  have : FiniteDimensional ℂ W₁ := Module.Finite.map W₂ B.toLinearMap
  have hFB : LinearMap.range (F n ∘L B).toLinearMap ≤ W₂ := by rintro _ ⟨y, rfl⟩; exact ⟨B y, rfl⟩
  have hBF : LinearMap.range (B ∘L F n).toLinearMap ≤ W₁ := by
    rintro _ ⟨x, rfl⟩; exact ⟨F n x, ⟨x, rfl⟩, rfl⟩
  rw [fredholmDet_eq_det_restrict hFB, fredholmDet_eq_det_restrict hBF]
  let b₁ := Module.finBasis ℂ W₁; let b₂ := Module.finBasis ℂ W₂
  let F' : W₁ →ₗ[ℂ] W₂ :=
    { toFun x := ⟨F n x.1, ⟨x.1, rfl⟩⟩, map_add' _ _ := Subtype.ext (map_add (F n) _ _),
      map_smul' _ _ := Subtype.ext (map_smul (F n) _ _) }
  let B' : W₂ →ₗ[ℂ] W₁ :=
    { toFun y := ⟨B y.1, ⟨y.1, y.2, rfl⟩⟩, map_add' _ _ := Subtype.ext (map_add B _ _),
      map_smul' _ _ := Subtype.ext (map_smul B _ _) }
  have h1 : ((1 + F n ∘L B).toLinearMap.restrict fun x hx ↦ by
        simpa using W₂.add_mem hx (hFB ⟨x, rfl⟩)) = 1 + F'.comp B' := by ext ⟨y, hy⟩; rfl
  have h2 : ((1 + B ∘L F n).toLinearMap.restrict fun x hx ↦ by
        simpa using W₁.add_mem hx (hBF ⟨x, rfl⟩)) = 1 + B'.comp F' := by ext ⟨x, hx⟩; rfl
  rw [h1, h2, ← LinearMap.det_toMatrix b₂, ← LinearMap.det_toMatrix b₁, map_add, map_add,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one,
    LinearMap.toMatrix_comp b₂ b₁ b₂, LinearMap.toMatrix_comp b₁ b₂ b₁]
  exact Matrix.det_one_add_mul_comm _ _

/-- **Rectangular Sylvester–Weinstein–Aronszajn identity (trace-class right factor).** If
`A : H₁ →L[ℂ] H₂` is bounded and `B : H₂ →L[ℂ] H₁` is trace-class, then
`(A ∘L B).hilbertFredholmDet = (B ∘L A).hilbertFredholmDet`. -/
theorem fredholmDet_comp_comm_of_right (A : H₁ →L[ℂ] H₂) {B : H₂ →L[ℂ] H₁}
    (hB : B.nuclearENorm < ∞) : (A ∘L B).hilbertFredholmDet = (B ∘L A).hilbertFredholmDet :=
  (fredholmDet_comp_comm_of_left hB A).symm

/-- **Rectangular Sylvester–Weinstein–Aronszajn identity for Hilbert–Schmidt pairs.** For any
Hilbert–Schmidt operators `A : H₁ →L[ℂ] H₂` and `B : H₂ →L[ℂ] H₁`, both `A ∘L B` and `B ∘L A` are
trace-class and `(A ∘L B).hilbertFredholmDet = (B ∘L A).hilbertFredholmDet`. -/
theorem fredholmDet_comp_comm_of_isHilbertSchmidt {A : H₁ →L[ℂ] H₂} {B : H₂ →L[ℂ] H₁}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    (A ∘L B).hilbertFredholmDet = (B ∘L A).hilbertFredholmDet := by
  classical
  let b₁ := (exists_hilbertBasis ℂ H₁).choose_spec.choose
  let J := (exists_hilbertBasis ℂ H₁).choose
  let P : Finset J → (H₁ →L[ℂ] H₁) := fun S ↦ ∑ i ∈ S, rankOne ℂ (b₁ i) (b₁ i)
  have hAB := (hA.nuclearENorm_comp_le_ofReal hB).trans_lt ENNReal.ofReal_lt_top
  have hBA := (hB.nuclearENorm_comp_le_ofReal hA).trans_lt ENNReal.ofReal_lt_top
  have hAP_tc (S : Finset J) : (A ∘L P S).nuclearENorm < ∞ := by
    have : FiniteDimensional ℂ (Submodule.span ℂ (A '' (b₁ '' (S : Set J)))) :=
      FiniteDimensional.span_of_finite ℂ ((S.finite_toSet.image b₁).image A)
    refine nuclearENorm_lt_top_of_finiteDimensional
      (finiteDimensional_range_of_le (W := Submodule.span ℂ (A '' (b₁ '' (S : Set J)))) ?_)
    rintro _ ⟨x, rfl⟩
    simp only [P, coe_coe, comp_apply, FunLike.coe_sum, Finset.sum_apply, rankOne_apply,
      map_sum, map_smul]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b₁ i, ⟨i, hi, rfl⟩, rfl⟩)
  have hA_hs_tail : Tendsto (fun S : Finset J ↦ (A - A ∘L P S).hilbertSchmidtNorm) atTop (𝓝 0) := by
    have hsq : Summable (fun i : J ↦ ‖A (b₁ i)‖ ^ 2) := hA.summable_norm_sq_apply b₁
    have hnorm_i (S : Finset J) (i : J) :
        ‖(A - A ∘L P S) (b₁ i)‖ ^ 2 = if i ∈ S then 0 else ‖A (b₁ i)‖ ^ 2 := by
      have hPb : P S (b₁ i) = if i ∈ S then b₁ i else 0 := by
        simp only [P, FunLike.coe_sum, Finset.sum_apply, rankOne_apply]
        by_cases hi : i ∈ S
        · rw [Finset.sum_eq_single i]
          · simp [hi, inner_self_eq_norm_sq_to_K, b₁.orthonormal.1 i]
          · intro j _ hji; simp [b₁.orthonormal.2 hji]
          · intro hni; exact (hni hi).elim
        · rw [ite_eq_right hi]
          exact Finset.sum_eq_zero fun j hj ↦ by
            simp [b₁.orthonormal.2 (ne_of_mem_of_not_mem hj hi)]
      by_cases hi : i ∈ S <;> simp [sub_apply, comp_apply, hPb, hi]
    have htail_lim : Tendsto (fun S : Finset J ↦ (∑' i, ‖A (b₁ i)‖ ^ 2) - ∑ i ∈ S, ‖A (b₁ i)‖ ^ 2)
        atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' i, ‖A (b₁ i)‖ ^ 2)).sub hsq.hasSum
      rwa [sub_self] at hsub
    have hsqrt_lim := Real.continuous_sqrt.continuousAt.tendsto.comp htail_lim
    rw [Real.sqrt_zero] at hsqrt_lim
    refine hsqrt_lim.congr' (Eventually.of_forall fun S ↦ ?_)
    change √((∑' i, ‖A (b₁ i)‖ ^ 2) - ∑ i ∈ S, ‖A (b₁ i)‖ ^ 2) =
      (A - A ∘L P S).hilbertSchmidtNorm
    have hA_sub : (A - A ∘L P S).IsHilbertSchmidt := hA.sub (hA.comp_right (P S))
    have h1 := (hA_sub.tsum_norm_sq_apply b₁).symm
    simp_rw [hnorm_i S] at h1
    have hsum_ite : Summable (fun i : J ↦ if i ∈ S then (0 : ℝ) else ‖A (b₁ i)‖ ^ 2) :=
      hsq.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
        (fun i ↦ by split_ifs <;> linarith [sq_nonneg ‖A (b₁ i)‖])
    have hhs_fin : HasSum (fun i : J ↦ if i ∈ S then ‖A (b₁ i)‖ ^ 2 else 0)
        (∑ i ∈ S, ‖A (b₁ i)‖ ^ 2) := by
      have hhs : HasSum (fun i : J ↦ if i ∈ S then ‖A (b₁ i)‖ ^ 2 else 0)
          (∑ i ∈ S, if i ∈ S then ‖A (b₁ i)‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
      rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi] at hhs
    have hadd : HasSum (fun i : J ↦ ‖A (b₁ i)‖ ^ 2)
        ((∑' i : J, if i ∈ S then (0 : ℝ) else ‖A (b₁ i)‖ ^ 2) + ∑ i ∈ S, ‖A (b₁ i)‖ ^ 2) :=
      (hsum_ite.hasSum.add hhs_fin).congr_fun fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
    have hts : (∑' i : J, if i ∈ S then (0 : ℝ) else ‖A (b₁ i)‖ ^ 2) =
        (∑' i, ‖A (b₁ i)‖ ^ 2) - ∑ i ∈ S, ‖A (b₁ i)‖ ^ 2 := by linarith [hadd.unique hsq.hasSum]
    rw [hts] at h1
    rw [← h1, Real.sqrt_sq (hilbertSchmidtNorm_nonneg _)]
  have h1_lim : Tendsto (fun S : Finset J ↦ (A ∘L P S ∘L B - A ∘L B).nuclearENorm.toReal)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_)
      (by simpa using hA_hs_tail.mul_const B.hilbertSchmidtNorm)
    rw [show A ∘L P S ∘L B - A ∘L B = -((A - A ∘L P S) ∘L B) by ext y; simp, nuclearENorm_neg]
    have hA_sub : (A - A ∘L P S).IsHilbertSchmidt := hA.sub (hA.comp_right (P S))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hA_sub.nuclearENorm_comp_le_ofReal hB)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (hilbertSchmidtNorm_nonneg _)
        (hilbertSchmidtNorm_nonneg _)))
  have h2_lim : Tendsto (fun S : Finset J ↦ (B ∘L (A ∘L P S) - B ∘L A).nuclearENorm.toReal)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_)
      (by simpa using hA_hs_tail.const_mul B.hilbertSchmidtNorm)
    rw [show B ∘L (A ∘L P S) - B ∘L A = -(B ∘L (A - A ∘L P S)) by ext x; simp, nuclearENorm_neg]
    have hA_sub : (A - A ∘L P S).IsHilbertSchmidt := hA.sub (hA.comp_right (P S))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hB.nuclearENorm_comp_le_ofReal hA_sub)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (hilbertSchmidtNorm_nonneg _)
        (hilbertSchmidtNorm_nonneg _)))
  exact tendsto_nhds_unique
    ((tendsto_fredholmDet_of_tendsto_nuclearENorm hAB
      (Eventually.of_forall fun S ↦
        (nuclearENorm_comp_right_le (A ∘L P S) B).trans_lt
          (ENNReal.mul_lt_top (hAP_tc S) eNorm_lt_top))
      h1_lim).congr fun S ↦ fredholmDet_comp_comm_of_left (hAP_tc S) B)
    (tendsto_fredholmDet_of_tendsto_nuclearENorm hBA
      (Eventually.of_forall fun S ↦
        (nuclearENorm_comp_left_le B (A ∘L P S)).trans_lt
          (ENNReal.mul_lt_top eNorm_lt_top (hAP_tc S)))
      h2_lim)

/-- **Adjoint conjugation of the Fredholm determinant.** For every bounded operator
`A : H →L[ℂ] H`, `A†.hilbertFredholmDet = starRingEnd ℂ A.hilbertFredholmDet`. -/
@[simp]
theorem fredholmDet_adjoint (A : H →L[ℂ] H) :
    (adjoint A).hilbertFredholmDet = starRingEnd ℂ A.hilbertFredholmDet := by
  by_cases hA : A.nuclearENorm < ∞
  · obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
    have hF_fin (n : ℕ) := nuclearENorm_lt_top_of_finiteDimensional (hF_fd n)
    have hA_adj : (adjoint A).nuclearENorm < ∞ := by rwa [nuclearENorm_adjoint]
    have hF_adj_fin (n : ℕ) : (adjoint (F n)).nuclearENorm < ∞ := by
      rw [nuclearENorm_adjoint]; exact hF_fin n
    have hF_adj_lim : Tendsto (fun n ↦ (adjoint (F n) - adjoint A).nuclearENorm.toReal)
        atTop (𝓝 0) := hF_lim.congr fun _ ↦ by rw [← map_sub, nuclearENorm_adjoint]
    have hlhs := tendsto_fredholmDet_of_tendsto_nuclearENorm hA_adj
      (Eventually.of_forall hF_adj_fin) hF_adj_lim
    have hrhs := Complex.continuous_conj.continuousAt.tendsto.comp
      (tendsto_fredholmDet_of_tendsto_nuclearENorm hA (Eventually.of_forall hF_fin) hF_lim)
    have hstep (n : ℕ) :
        (adjoint (F n)).hilbertFredholmDet = starRingEnd ℂ (F n).hilbertFredholmDet := by
      have := hF_fd n
      let W₀ := LinearMap.range (F n).toLinearMap
      have : CompleteSpace W₀ := FiniteDimensional.completeSpace ℂ W₀
      let b₀ := stdOrthonormalBasis ℂ W₀
      have hFn_eq : F n = ∑ i, rankOne ℂ (b₀ i : H) (adjoint (F n) (b₀ i : H)) := by
        ext x
        have hval := congrArg W₀.subtype (b₀.sum_repr ⟨F n x, ⟨x, rfl⟩⟩)
        simp only [map_sum, map_smul, Submodule.coe_subtype, b₀.repr_apply_apply,
          Submodule.coe_inner, FunLike.coe_sum, Finset.sum_apply, rankOne_apply] at hval ⊢
        rw [← hval]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [adjoint_inner_left]
      have hadj_eq : adjoint (F n) = ∑ i, rankOne ℂ (adjoint (F n) (b₀ i : H)) (b₀ i : H) := by
        conv_lhs => rw [hFn_eq]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ adjoint_rankOne (b₀ i : H) _
      let W₁ : Submodule ℂ H := Submodule.span ℂ
        (Set.range (fun i ↦ (b₀ i : H)) ∪ Set.range (fun i ↦ adjoint (F n) (b₀ i : H)))
      have : FiniteDimensional ℂ W₁ :=
        FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).union (Set.finite_range _))
      have : CompleteSpace W₁ := FiniteDimensional.completeSpace ℂ W₁
      have hFW₁ : LinearMap.range (F n).toLinearMap ≤ W₁ := by
        rintro _ ⟨x, rfl⟩; rw [coe_coe, hFn_eq]
        simp only [FunLike.coe_sum, Finset.sum_apply, rankOne_apply]
        exact Submodule.sum_mem W₁ fun i _ ↦
          Submodule.smul_mem W₁ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      have hadjW₁ : LinearMap.range (adjoint (F n)).toLinearMap ≤ W₁ := by
        rintro _ ⟨x, rfl⟩; rw [coe_coe, hadj_eq]
        simp only [FunLike.coe_sum, Finset.sum_apply, rankOne_apply]
        exact Submodule.sum_mem W₁ fun i _ ↦
          Submodule.smul_mem W₁ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
      rw [fredholmDet_eq_det_restrict hadjW₁, fredholmDet_eq_det_restrict hFW₁]
      let bW := stdOrthonormalBasis ℂ W₁
      rw [← LinearMap.det_toMatrix bW.toBasis, ← LinearMap.det_toMatrix bW.toBasis,
        ← Complex.star_def, ← Matrix.det_conjTranspose]
      congr 1; ext i j
      rw [Matrix.conjTranspose_apply, Complex.star_def, LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply, bW.coe_toBasis, bW.coe_toBasis_repr_apply,
        bW.coe_toBasis_repr_apply, bW.repr_apply_apply, bW.repr_apply_apply, inner_conj_symm]
      change ⟪bW i, ⟨bW j + adjoint (F n) (bW j), _⟩⟫_ℂ = ⟪⟨bW i + F n (bW i), _⟩, bW j⟫_ℂ
      simp only [Submodule.coe_inner, inner_add_right, inner_add_left, adjoint_inner_right]
    exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hstep n).symm)
  · have htop : A.nuclearENorm = ∞ := top_unique (not_lt.1 hA)
    have htop' : (adjoint A).nuclearENorm = ∞ := by rwa [nuclearENorm_adjoint]
    rw [fredholmDet_of_nuclearENorm_eq_top htop, fredholmDet_of_nuclearENorm_eq_top htop', map_zero]

/-- **Unitary invariance of the Fredholm determinant.** For any linear isometry equivalence
`U : H ≃ₗᵢ[ℂ] H` and any bounded operator `A : H →L[ℂ] H`, conjugating `A` by `U` preserves
`A.hilbertFredholmDet`. -/
theorem fredholmDet_conj_linearIsometryEquiv (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).hilbertFredholmDet = A.hilbertFredholmDet := by
  let uL : H →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  let uR : H →L[ℂ] H := U.symm.toLinearIsometry.toContinuousLinearMap
  change (uL ∘L A ∘L uR).hilbertFredholmDet = A.hilbertFredholmDet
  by_cases hA : A.nuclearENorm < ∞
  · have huLA : (uL ∘L A).nuclearENorm < ∞ :=
      (nuclearENorm_comp_left_le uL A).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hA)
    calc (uL ∘L A ∘L uR).hilbertFredholmDet
        = ((uL ∘L A) ∘L uR).hilbertFredholmDet := by rw [comp_assoc]
      _ = (uR ∘L (uL ∘L A)).hilbertFredholmDet := fredholmDet_comp_comm_of_left huLA uR
      _ = A.hilbertFredholmDet := by rw [show uR ∘L (uL ∘L A) = A by ext x; simp [uL, uR]]
  · have htop : A.nuclearENorm = ∞ := top_unique (not_lt.1 hA)
    have htop' : (uL ∘L A ∘L uR).nuclearENorm = ∞ := by
      by_contra hne
      have hback : A = uR ∘L (uL ∘L A ∘L uR) ∘L uL := by ext x; simp [uL, uR]
      exact hA (hback ▸ (nuclearENorm_comp_comp_le uR (uL ∘L A ∘L uR) uL).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top (lt_top_iff_ne_top.2 hne))
          eNorm_lt_top))
    rw [fredholmDet_of_nuclearENorm_eq_top htop, fredholmDet_of_nuclearENorm_eq_top htop']

end AlgebraicAndSymmetries

end ContinuousLinearMap

/-! ### Bundled continuous Fredholm determinant on the trace-class Banach carrier -/

namespace TauCeti

section BundledFredholmDet

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The Fredholm determinant as a continuous map on the trace-class Banach space.**
On `((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier`,
`traceClassFredholmDet H` evaluates `ContinuousLinearMap.hilbertFredholmDet` on the underlying
trace-class endomorphism. -/
noncomputable def traceClassFredholmDet :
    C(((OperatorIdealFamily.traceClass.{0, u, u} ℂ).operatorGauge H H).Carrier, ℂ) where
  toFun T := T.toContinuousLinearMap.hilbertFredholmDet
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro T
    have hT : T.toContinuousLinearMap.nuclearENorm < ∞ := by
      simpa [OperatorGauge.mem_finiteSubmodule] using T.mem_finiteSubmodule
    refine ContinuousLinearMap.tendsto_fredholmDet_of_tendsto_nuclearENorm hT
      (Eventually.of_forall fun S ↦ by
        simpa [OperatorGauge.mem_finiteSubmodule] using S.mem_finiteSubmodule) ?_
    let X := ((OperatorIdealFamily.traceClass.{0, u, u} ℂ).operatorGauge H H).Carrier
    have hcont : Tendsto (fun S : X ↦ ‖S - T‖) (𝓝 T) (𝓝 0) := by
      have hc : ContinuousAt (fun S : X ↦ ‖S - T‖) T :=
        ((continuous_id : Continuous (fun S : X ↦ S)).sub continuous_const).norm.continuousAt
      simpa only [sub_self, norm_zero] using hc.tendsto
    exact hcont.congr fun _ ↦ by
      rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
        OperatorIdealFamily.gauge_traceClass]; rfl

variable {H}

/-- Definitional unfolding of `TauCeti.traceClassFredholmDet`. -/
theorem traceClassFredholmDet_def
    (T : ((OperatorIdealFamily.traceClass.{0, u, u} ℂ).operatorGauge H H).Carrier) :
    traceClassFredholmDet H T = T.toContinuousLinearMap.hilbertFredholmDet := (rfl)

/-- Pointwise evaluation of `TauCeti.traceClassFredholmDet`. -/
@[simp, grind =]
theorem traceClassFredholmDet_apply
    (T : ((OperatorIdealFamily.traceClass.{0, u, u} ℂ).operatorGauge H H).Carrier) :
    traceClassFredholmDet H T = T.toContinuousLinearMap.hilbertFredholmDet := (rfl)

end BundledFredholmDet

end TauCeti
