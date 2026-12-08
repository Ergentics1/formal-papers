module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import PaperLib.Analysis.OperatorIdeal.WeakSchatten.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Kolmogorov-Number Calculus, Metric-Surjection Invariance, and Hilbert–Schmidt Spectral
  Extraction

This module develops three foundational operator-ideal tools:

1. **Kolmogorov-number index subadditivity**: for bounded operators `S, T : E →L[𝕜] F` over any
   nontrivially normed field and `m, n : ℕ`,
   `(S + T).kolmogorovNumber (m + n) ≤ S.kolmogorovNumber m + T.kolmogorovNumber n`.
2. **Metric-surjection precomposition invariance**: if `Q : G →L[𝕜] E` is a contraction whose
   unit-ball image covers the open unit ball of `E` (in particular, a quotient projection
   `W.mkQL` or a contractive split surjection `Q ∘L J = id`), then precomposition with `Q`
   preserves every Kolmogorov number: `(T ∘L Q).kolmogorovNumber n = T.kolmogorovNumber n`.
3. **Hilbert–Schmidt vs. trace-class duality and compact SVD spectral extraction**:
   * Using `ContinuousLinearMap.singularValue_self_comp_adjoint` from
     `PaperLib.Analysis.OperatorIdeal.WeakSchatten.Basic`, `S` is Hilbert–Schmidt iff
     `S ∘L S†` (equivalently `S† ∘L S`) is trace class, with
     `‖S‖_{HS}² = ν(S ∘L S†) = ∑' i, ⟪bᵢ, (S ∘L S†) bᵢ⟫`.
   * For a Hilbert–Schmidt operator `S : H₁ →L[ℝ] H₂` between real Hilbert spaces,
     spectral diagonalization of `S ∘L S†` extracts a countable family of orthonormal
     eigenvectors `(fᵢ)` in `H₂` with positive eigenvalues `μᵢ`, together with orthonormal
     dual vectors `eᵢ = (√μᵢ)⁻¹ • S† fᵢ` in `H₁`, satisfying
     `S eᵢ = √μᵢ • fᵢ`, `S† fᵢ = √μᵢ • eᵢ`,
     `closure (range S) = (ker S†)ᗮ = (ker (S ∘L S†))ᗮ`,
     operator-norm `HasSum` expansions for `S ∘L S†` and `S`, and the Parseval identity
     `‖S† y‖² = ∑' i, μᵢ * ⟪fᵢ, y⟫²`.
4. **Nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)`**: sharpness of
   `kolmogorovNumber_add_index_le` and positive/negative witnesses for metric-surjection invariance.

## Main declarations

* `ContinuousLinearMap.kolmogorovNumber_add_index_le`: mixed-index subadditivity
  `d_{m+n}(S + T) ≤ d_m(S) + d_n(T)`.
* `ContinuousLinearMap.opNNNorm_comp_eq_of_ball_subset_image`,
  `ContinuousLinearMap.kolmogorovNumber_comp_of_ball_subset_image`,
  `ContinuousLinearMap.kolmogorovNumber_comp_of_ball_subset_image_closedBall`,
  `ContinuousLinearMap.kolmogorovNumber_comp_of_closedBall_subset_image`,
  `ContinuousLinearMap.kolmogorovNumber_comp_mkQL`,
  `ContinuousLinearMap.kolmogorovNumber_comp_of_comp_eq_id`: metric-surjection invariance for
  operator norms and Kolmogorov numbers.
* `ContinuousLinearMap.mem_hilbertSchmidt_iff_comp_adjoint_mem_traceClass`,
  `ContinuousLinearMap.mem_hilbertSchmidt_iff_adjoint_comp_mem_traceClass`,
  `ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_nuclearENorm_self_comp_adjoint`,
  `ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_tsum_inner_self_comp_adjoint`: Hilbert–Schmidt vs.
  trace-class equivalence and squared-norm trace identity.
* `ContinuousLinearMap.exists_countable_orthonormal_svd_of_hilbertSchmidt`: countable compact SVD
  spectral extraction and Parseval identity for Hilbert–Schmidt operators.
* `ContinuousLinearMap.exists_kolmogorovNumber_add_index_witness_euclidFinTwo`,
  `ContinuousLinearMap.exists_kolmogorovNumber_comp_surjection_witness_euclidFinTwo`:
  finite-dimensional witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Filter Topology TauCeti
open scoped ENNReal InnerProductSpace NNReal

namespace ContinuousLinearMap

section KolmogorovCalculus

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

private instance instNonemptySubmoduleRankLeDom (n : ℕ) :
    Nonempty {V : Submodule 𝕜 F // Module.rank 𝕜 V ≤ n} :=
  ⟨⟨⊥, by simp⟩⟩

private theorem nnnorm_sup_mkQL_comp_le (V₁ V₂ : Submodule 𝕜 F) (T : E →L[𝕜] F) :
    ‖(V₁ ⊔ V₂).mkQL ∘L T‖₊ ≤ ‖V₁.mkQL ∘L T‖₊ := by
  have hker : V₁ ≤ ((V₁ ⊔ V₂).mkQL).ker := fun x hx ↦
    (Submodule.Quotient.mk_eq_zero _).mpr ((le_sup_left : V₁ ≤ V₁ ⊔ V₂) hx)
  let D := V₁.liftQL (V₁ ⊔ V₂).mkQL hker
  have hD : ‖D‖₊ ≤ 1 := by
    exact_mod_cast (V₁.norm_liftQL_le _ hker).trans (V₁ ⊔ V₂).norm_mkQL_le
  have hcomp : (V₁ ⊔ V₂).mkQL ∘L T = D ∘L (V₁.mkQL ∘L T) := by
    ext x
    simp [D]
  rw [hcomp]
  exact (opNNNorm_comp_le D _).trans (mul_le_of_le_one_left' hD)

/-- **Mixed-index subadditivity for Kolmogorov numbers:**
`d_{m + n}(S + T) ≤ d_m(S) + d_n(T)` over any nontrivially normed field. -/
theorem kolmogorovNumber_add_index_le (S T : E →L[𝕜] F) (m n : ℕ) :
    (S + T).kolmogorovNumber (m + n) ≤ S.kolmogorovNumber m + T.kolmogorovNumber n := by
  rw [kolmogorovNumber_def S, kolmogorovNumber_def T]
  refine NNReal.le_iInf_add_iInf fun V₁ V₂ ↦ ?_
  have hrank : Module.rank 𝕜 (V₁.1 ⊔ V₂.1 : Submodule 𝕜 F) ≤ ↑(m + n) := by
    refine (Submodule.rank_add_le_rank_add_rank V₁.1 V₂.1).trans ?_
    rw [Nat.cast_add]
    exact add_le_add V₁.2 V₂.2
  refine ((S + T).kolmogorovNumber_le hrank).trans ?_
  rw [comp_add]
  refine (nnNorm_add_le _ _).trans (add_le_add (nnnorm_sup_mkQL_comp_le V₁.1 V₂.1 S) ?_)
  rw [sup_comm]
  exact nnnorm_sup_mkQL_comp_le V₂.1 V₁.1 T

/-- Precomposing with a contractive split surjection
(`Q ∘L J = id`, `‖Q‖₊ ≤ 1`, `‖J‖₊ ≤ 1`) preserves all Kolmogorov numbers. -/
theorem kolmogorovNumber_comp_of_comp_eq_id {Q : G →L[𝕜] E} {J : E →L[𝕜] G}
    (hQ : ‖Q‖₊ ≤ 1) (hJ : ‖J‖₊ ≤ 1) (hQJ : Q ∘L J = ContinuousLinearMap.id 𝕜 E)
    (T : E →L[𝕜] F) (n : ℕ) :
    (T ∘L Q).kolmogorovNumber n = T.kolmogorovNumber n := by
  refine le_antisymm ?_ ?_
  · exact (T.kolmogorovNumber_comp_le_right Q n).trans (mul_le_of_le_one_right' hQ)
  · have hT : T = (T ∘L Q) ∘L J := by
      rw [comp_assoc, hQJ, comp_id]
    calc T.kolmogorovNumber n = ((T ∘L Q) ∘L J).kolmogorovNumber n := by rw [← hT]
      _ ≤ (T ∘L Q).kolmogorovNumber n * ‖J‖₊ :=
          (T ∘L Q).kolmogorovNumber_comp_le_right J n
      _ ≤ (T ∘L Q).kolmogorovNumber n := mul_le_of_le_one_right' hJ

section MetricSurjection

variable {𝕜' E' F' G' : Type*} [DenselyNormedField 𝕜']
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜' E']
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜' F']
  [SeminormedAddCommGroup G'] [NormedSpace 𝕜' G']

/-- If `Q : G' →L[𝕜'] E'` is a contraction (`‖Q‖₊ ≤ 1`) such that
`Metric.ball 0 1 ⊆ Q '' Metric.closedBall 0 1`, then precomposition with `Q`
preserves operator norms: `‖A ∘L Q‖₊ = ‖A‖₊`. -/
theorem opNNNorm_comp_eq_of_ball_subset_image_closedBall {Q : G' →L[𝕜'] E'}
    (hQ : ‖Q‖₊ ≤ 1)
    (hsurj : Metric.ball (0 : E') 1 ⊆ Q '' Metric.closedBall (0 : G') 1) (A : E' →L[𝕜'] F') :
    ‖A ∘L Q‖₊ = ‖A‖₊ := by
  refine le_antisymm ((opNNNorm_comp_le A Q).trans (mul_le_of_le_one_right' hQ)) ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
  refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
  · calc ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
      _ = ‖A ∘L Q‖ * ‖x‖ := by rw [← hx0, mul_zero, mul_zero]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : ‖x‖ < ‖x‖ + ε / (‖A ∘L Q‖ + 1) :=
      lt_add_of_pos_right _ (div_pos hε (by linarith [norm_nonneg (A ∘L Q)]))
    obtain ⟨c, hc1, hc2⟩ := NormedField.exists_lt_norm_lt 𝕜' hxpos.le hlt
    have hcx : c⁻¹ • x ∈ Metric.ball (0 : E') 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, inv_mul_eq_div]
      exact (div_lt_one (hxpos.trans hc1)).mpr hc1
    obtain ⟨y, hy, hyQ⟩ := hsurj hcx
    have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    have hinv : ‖A (c⁻¹ • x)‖ ≤ ‖A ∘L Q‖ := by
      rw [← hyQ]
      exact ((A ∘L Q).le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) hy1)
    have hAx : ‖A x‖ ≤ ‖A ∘L Q‖ * ‖c‖ := by
      have hc0 : c ≠ 0 := norm_pos_iff.mp (hxpos.trans hc1)
      have hsc : A x = c • A (c⁻¹ • x) := by rw [← map_smul, smul_inv_smul₀ hc0]
      rw [hsc, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg c)
    calc ‖A x‖ ≤ ‖A ∘L Q‖ * ‖c‖ := hAx
      _ ≤ ‖A ∘L Q‖ * (‖x‖ + ε / (‖A ∘L Q‖ + 1)) :=
          mul_le_mul_of_nonneg_left hc2.le (norm_nonneg _)
      _ = ‖A ∘L Q‖ * ‖x‖ + ‖A ∘L Q‖ * (ε / (‖A ∘L Q‖ + 1)) := by ring
      _ ≤ ‖A ∘L Q‖ * ‖x‖ + ε := by
          gcongr
          rw [mul_div_assoc', div_le_iff₀ (by linarith [norm_nonneg (A ∘L Q)])]
          nlinarith [norm_nonneg (A ∘L Q)]

/-- If `Q : G' →L[𝕜'] E'` is a contraction (`‖Q‖₊ ≤ 1`) such that
`Metric.ball (0 : E') 1 ⊆ Q '' Metric.ball (0 : G') 1`, then precomposition with `Q` preserves
operator norms: `‖A ∘L Q‖₊ = ‖A‖₊`. -/
theorem opNNNorm_comp_eq_of_ball_subset_image {Q : G' →L[𝕜'] E'} (hQ : ‖Q‖₊ ≤ 1)
    (hsurj : Metric.ball (0 : E') 1 ⊆ Q '' Metric.ball (0 : G') 1) (A : E' →L[𝕜'] F') :
    ‖A ∘L Q‖₊ = ‖A‖₊ :=
  opNNNorm_comp_eq_of_ball_subset_image_closedBall hQ
    (hsurj.trans (Set.image_mono Metric.ball_subset_closedBall)) A

/-- **Metric-surjection invariance of Kolmogorov numbers (open-to-closed ball form).**
If `Q : G' →L[𝕜'] E'` satisfies `‖Q‖₊ ≤ 1` and
`Metric.ball 0 1 ⊆ Q '' Metric.closedBall 0 1`, then
`(T ∘L Q).kolmogorovNumber n = T.kolmogorovNumber n` for every `T : E' →L[𝕜'] F'`. -/
theorem kolmogorovNumber_comp_of_ball_subset_image_closedBall {Q : G' →L[𝕜'] E'}
    (hQ : ‖Q‖₊ ≤ 1)
    (hsurj : Metric.ball (0 : E') 1 ⊆ Q '' Metric.closedBall (0 : G') 1)
    (T : E' →L[𝕜'] F') (n : ℕ) :
    (T ∘L Q).kolmogorovNumber n = T.kolmogorovNumber n := by
  simp only [kolmogorovNumber_def]
  congr 1
  funext V
  rw [← comp_assoc]
  exact opNNNorm_comp_eq_of_ball_subset_image_closedBall hQ hsurj (V.1.mkQL ∘L T)

/-- **Metric-surjection invariance of Kolmogorov numbers (open-ball form).**
If `Q : G' →L[𝕜'] E'` satisfies `‖Q‖₊ ≤ 1` and
`Metric.ball 0 1 ⊆ Q '' Metric.ball 0 1`, then
`(T ∘L Q).kolmogorovNumber n = T.kolmogorovNumber n` for every `T : E' →L[𝕜'] F'`. -/
theorem kolmogorovNumber_comp_of_ball_subset_image {Q : G' →L[𝕜'] E'} (hQ : ‖Q‖₊ ≤ 1)
    (hsurj : Metric.ball (0 : E') 1 ⊆ Q '' Metric.ball (0 : G') 1)
    (T : E' →L[𝕜'] F') (n : ℕ) :
    (T ∘L Q).kolmogorovNumber n = T.kolmogorovNumber n :=
  kolmogorovNumber_comp_of_ball_subset_image_closedBall hQ
    (hsurj.trans (Set.image_mono Metric.ball_subset_closedBall)) T n

/-- **Metric-surjection invariance of Kolmogorov numbers (closed-ball form).**
If `Q : G' →L[𝕜'] E'` satisfies `‖Q‖₊ ≤ 1` and
`Metric.closedBall 0 1 ⊆ Q '' Metric.closedBall 0 1`, then
`(T ∘L Q).kolmogorovNumber n = T.kolmogorovNumber n` for every `T : E' →L[𝕜'] F'`. -/
theorem kolmogorovNumber_comp_of_closedBall_subset_image {Q : G' →L[𝕜'] E'}
    (hQ : ‖Q‖₊ ≤ 1)
    (hsurj : Metric.closedBall (0 : E') 1 ⊆ Q '' Metric.closedBall (0 : G') 1)
    (T : E' →L[𝕜'] F') (n : ℕ) :
    (T ∘L Q).kolmogorovNumber n = T.kolmogorovNumber n :=
  kolmogorovNumber_comp_of_ball_subset_image_closedBall hQ
    (Metric.ball_subset_closedBall.trans hsurj) T n

/-- Precomposing with the canonical quotient projection `W.mkQL : G' →L[𝕜'] G' ⧸ W`
preserves all Kolmogorov numbers over any densely normed field. -/
theorem kolmogorovNumber_comp_mkQL (W : Submodule 𝕜' G')
    (T : (G' ⧸ W) →L[𝕜'] F') (n : ℕ) :
    (T ∘L W.mkQL).kolmogorovNumber n = T.kolmogorovNumber n :=
  kolmogorovNumber_comp_of_ball_subset_image (by exact_mod_cast W.norm_mkQL_le)
    (W.ball_subset_image_mkQL_ball 1) T n

end MetricSurjection

end KolmogorovCalculus

section HilbertSchmidtSVD

universe v w

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H₁ : Type v} {H₂ : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- If `S ∘L S†` has finite nuclear gauge (in particular, is trace class), then `S` has finite
Hilbert–Schmidt energy. -/
private theorem hilbertSchmidtEnergy_ne_top_of_self_comp_adjoint_nuclearENorm_ne_top
    {S : H₁ →L[𝕜] H₂} {ι : Type*} (b : HilbertBasis ι 𝕜 H₁)
    (hT : (S ∘L S.adjoint).nuclearENorm ≠ ∞) : S.hilbertSchmidtEnergy b ≠ ∞ := by
  classical
  obtain ⟨κ, c, -⟩ := exists_hilbertBasis 𝕜 H₂
  rw [← S.hilbertSchmidtEnergy_adjoint b c, hilbertSchmidtEnergy_def]
  have hle (s : Finset κ) :
      ∑ i ∈ s, ‖S.adjoint (c i)‖ₑ ^ 2 ≤ (S ∘L S.adjoint).nuclearENorm := by
    have horth : Orthonormal 𝕜 (fun i : s ↦ c i) := c.orthonormal.comp _ Subtype.val_injective
    have hky : ‖∑ i : s, ⟪c i, (S ∘L S.adjoint) (c i)⟫_𝕜‖ ≤
        (S ∘L S.adjoint).kyFanGauge (Fintype.card s) :=
      (S ∘L S.adjoint).norm_sum_inner_le_kyFanGauge horth horth
    have hterm (i : κ) :
        ⟪c i, (S ∘L S.adjoint) (c i)⟫_𝕜 = (‖S.adjoint (c i)‖ ^ 2 : 𝕜) := by
      rw [comp_apply, ← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    have hsum : ∑ i : s, ⟪c i, (S ∘L S.adjoint) (c i)⟫_𝕜 =
        ((∑ i : s, ‖S.adjoint (c i)‖ ^ 2 : ℝ) : 𝕜) := by
      simp_rw [hterm, ← RCLike.ofReal_pow, RCLike.ofReal_sum]
    have hreal : ∑ i ∈ s, ‖S.adjoint (c i)‖ ^ 2 ≤
        ((S ∘L S.adjoint).kyFanGauge s.card : ℝ) := by
      have h1 := hky
      rw [hsum, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fintype.card_coe] at h1
      rwa [← Finset.sum_coe_sort s fun i ↦ ‖S.adjoint (c i)‖ ^ 2]
    calc ∑ i ∈ s, ‖S.adjoint (c i)‖ₑ ^ 2
        = ENNReal.ofReal (∑ i ∈ s, ‖S.adjoint (c i)‖ ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      _ ≤ ((S ∘L S.adjoint).kyFanGauge s.card : ℝ≥0∞) := by
          simpa using ENNReal.ofReal_le_ofReal hreal
      _ ≤ (S ∘L S.adjoint).nuclearENorm := (S ∘L S.adjoint).kyFanGauge_le_nuclearENorm s.card
  rw [tsum_eq_iSup_sum]
  exact ne_top_of_le_ne_top hT (iSup_le hle)

/-- **Hilbert–Schmidt iff `S ∘L S†` is trace class.** An operator `S : H₁ →L[𝕜] H₂`
belongs to the Hilbert–Schmidt ideal iff `S ∘L S†` belongs to the trace-class ideal. -/
theorem mem_hilbertSchmidt_iff_comp_adjoint_mem_traceClass (S : H₁ →L[𝕜] H₂) :
    S ∈ ((OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge H₁ H₂).finiteSubmodule ↔
      S ∘L S.adjoint ∈
        ((OperatorIdealFamily.traceClass 𝕜).operatorGauge H₂ H₂).finiteSubmodule := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis 𝕜 H₁
  rw [OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff S b,
    OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff]
  constructor
  · intro hfin
    have hsum : Summable fun n ↦ (S.singularValue n : ℝ) ^ 2 :=
      (S.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mp hfin
    rw [← NNReal.summable_coe]
    simpa only [singularValue_self_comp_adjoint, NNReal.coe_pow] using hsum
  · intro hsum
    have hnuc : (S ∘L S.adjoint).nuclearENorm ≠ ∞ :=
      (S ∘L S.adjoint).nuclearENorm_ne_top_iff_summable.mpr hsum
    exact hilbertSchmidtEnergy_ne_top_of_self_comp_adjoint_nuclearENorm_ne_top b hnuc

/-- **Hilbert–Schmidt iff `S† ∘L S` is trace class.** An operator `S : H₁ →L[𝕜] H₂`
belongs to the Hilbert–Schmidt ideal iff `S† ∘L S` belongs to the trace-class ideal. -/
theorem mem_hilbertSchmidt_iff_adjoint_comp_mem_traceClass (S : H₁ →L[𝕜] H₂) :
    S ∈ ((OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge H₁ H₂).finiteSubmodule ↔
      S.adjoint ∘L S ∈
        ((OperatorIdealFamily.traceClass 𝕜).operatorGauge H₁ H₁).finiteSubmodule := by
  have hadj := mem_hilbertSchmidt_iff_comp_adjoint_mem_traceClass S.adjoint
  simp only [adjoint_adjoint] at hadj
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis 𝕜 H₁
  obtain ⟨κ, c, -⟩ := exists_hilbertBasis 𝕜 H₂
  rw [OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff S b,
    ← hadj, OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff S.adjoint c,
    S.hilbertSchmidtEnergy_adjoint b c]

/-- **Nuclear norm of `S ∘L S†` equals `‖S‖_{HS}²`.** For `S : H₁ →L[𝕜] H₂`
with finite Hilbert–Schmidt energy, `‖S‖_{HS}² = ν(S ∘L S†).toReal`. -/
theorem sq_hilbertSchmidtNorm_eq_nuclearENorm_self_comp_adjoint {ι : Type*}
    (S : H₁ →L[𝕜] H₂) (b : HilbertBasis ι 𝕜 H₁)
    (hS : S.hilbertSchmidtEnergy b ≠ ∞) :
    S.hilbertSchmidtNorm ^ 2 = (S ∘L S.adjoint).nuclearENorm.toReal := by
  have _ := hS
  rw [S.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq]
  rw [nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
  simp_rw [ENNReal.coe_toReal, singularValue_self_comp_adjoint, NNReal.coe_pow]

/-- **Diagonal trace formula for `‖S‖_{HS}²`.** For any Hilbert–Schmidt operator
`S : H₁ →L[𝕜] H₂` and any Hilbert basis `(cⱼ)` of `H₂`,
`‖S‖_{HS}² = ∑' j, RCLike.re ⟪cⱼ, (S ∘L S†) cⱼ⟫_𝕜`. -/
theorem sq_hilbertSchmidtNorm_eq_tsum_inner_self_comp_adjoint {κ : Type*}
    (S : H₁ →L[𝕜] H₂) (c : HilbertBasis κ 𝕜 H₂) :
    S.hilbertSchmidtNorm ^ 2 = ∑' j, RCLike.re ⟪c j, (S ∘L S.adjoint) (c j)⟫_𝕜 := by
  have hinner (j : κ) :
      RCLike.re ⟪c j, (S ∘L S.adjoint) (c j)⟫_𝕜 = ‖S.adjoint (c j)‖ ^ 2 := by
    have h : ⟪c j, (S ∘L S.adjoint) (c j)⟫_𝕜 = (‖S.adjoint (c j)‖ ^ 2 : 𝕜) := by
      rw [comp_apply, ← adjoint_inner_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    simpa using congrArg RCLike.re h
  simp_rw [hinner, ← S.hilbertSchmidtNorm_adjoint, S.adjoint.sq_hilbertSchmidtNorm c,
    hilbertSchmidtEnergy_def]
  rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top eNorm_ne_top]
  refine tsum_congr fun j ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)]

end HilbertSchmidtSVD

section HilbertSchmidtSVDReal

universe v w

variable {H₁ : Type v} {H₂ : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Compact Hilbert–Schmidt SVD spectral extraction.** For a Hilbert–Schmidt operator
`S : H₁ →L[ℝ] H₂` between real Hilbert spaces (no separability assumed):
1. `S ∘L S†` has a countable orthonormal family `(fᵢ)` of eigenvectors in `H₂` with
   strictly positive eigenvalues `μᵢ > 0` and `S ∘L S† = ∑' i, μᵢ • |fᵢ⟩⟨fᵢ|`.
2. Defining `eᵢ = (√μᵢ)⁻¹ • S† fᵢ`, `(eᵢ)` is an orthonormal family in `H₁` with
   `S eᵢ = √μᵢ • fᵢ` and `S† fᵢ = √μᵢ • eᵢ`.
3. `Submodule.topologicalClosure (LinearMap.range S.toLinearMap) = (LinearMap.ker S†)ᗮ =
   (LinearMap.ker (S ∘L S†))ᗮ`, and `closure (Set.range S) = ↑(LinearMap.ker S†)ᗮ`.
4. `HasSum (fun i ↦ √μᵢ • InnerProductSpace.rankOne ℝ (fᵢ) (eᵢ)) S` in operator norm,
   and `HasSum (fun i ↦ (√μᵢ * ⟪eᵢ, x⟫_ℝ) • fᵢ) (S x)` for every `x : H₁`.
5. For every `y : H₂`, `HasSum (fun i ↦ μᵢ * ⟪fᵢ, y⟫_ℝ ^ 2) (‖S† y‖ ^ 2)`, and
   `HasSum (fun i ↦ μᵢ) (S.hilbertSchmidtNorm ^ 2)`. -/
theorem exists_countable_orthonormal_svd_of_hilbertSchmidt
    {S : H₁ →L[ℝ] H₂} {ι₀ : Type*} (b₀ : HilbertBasis ι₀ ℝ H₁)
    (hS : S.hilbertSchmidtEnergy b₀ ≠ ∞) :
    ∃ (κ : Type w) (f : κ → H₂) (e : κ → H₁) (μ : κ → ℝ),
      Countable κ ∧
      Orthonormal ℝ f ∧
      Orthonormal ℝ e ∧
      (∀ i, 0 < μ i) ∧
      (∀ i, (S ∘L S.adjoint) (f i) = μ i • f i) ∧
      (∀ i, e i = (Real.sqrt (μ i))⁻¹ • S.adjoint (f i)) ∧
      (∀ i, S (e i) = Real.sqrt (μ i) • f i) ∧
      (∀ i, S.adjoint (f i) = Real.sqrt (μ i) • e i) ∧
      (Submodule.topologicalClosure (LinearMap.range (S : H₁ →ₗ[ℝ] H₂)) =
        (LinearMap.ker (S.adjoint : H₂ →ₗ[ℝ] H₁))ᗮ) ∧
      ((LinearMap.ker (S.adjoint : H₂ →ₗ[ℝ] H₁))ᗮ =
        (LinearMap.ker ((S ∘L S.adjoint) : H₂ →ₗ[ℝ] H₂))ᗮ) ∧
      (closure (Set.range S) =
        ((LinearMap.ker (S.adjoint : H₂ →ₗ[ℝ] H₁))ᗮ : Set H₂)) ∧
      HasSum (fun i ↦ μ i • InnerProductSpace.rankOne ℝ (f i) (f i)) (S ∘L S.adjoint) ∧
      HasSum (fun i ↦ Real.sqrt (μ i) • InnerProductSpace.rankOne ℝ (f i) (e i)) S ∧
      (∀ x : H₁, HasSum (fun i ↦ (Real.sqrt (μ i) * ⟪e i, x⟫_ℝ) • f i) (S x)) ∧
      (∀ y : H₂, HasSum (fun i ↦ μ i * ⟪f i, y⟫_ℝ ^ 2) (‖S.adjoint y‖ ^ 2)) ∧
      HasSum μ (S.hilbertSchmidtNorm ^ 2) := by
  classical
  have hS_comp : IsCompactOperator S := isCompactOperator_of_hilbertSchmidtEnergy_ne_top hS
  have hSadj_comp : IsCompactOperator S.adjoint := isCompactOperator_adjoint_iff.mpr hS_comp
  have hT_comp : IsCompactOperator (S ∘L S.adjoint) := hS_comp.comp_clm _
  have hT_pos : (S ∘L S.adjoint).IsPositive := isPositive_self_comp_adjoint S
  obtain ⟨s, b, ν, hb, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hT_comp hT_pos.isSymmetric
  have happly (j : s) : (S ∘L S.adjoint) (b j) = ν j • b j := by
    have hbj : b j = (j : H₂) := congrFun hb j
    rw [hbj]
    exact (hev j).apply_eq_smul
  have hb_inner (j : s) : ⟪b j, b j⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  have hν_nonneg (j : s) : 0 ≤ ν j := by
    have hre : ν j = ⟪b j, (S ∘L S.adjoint) (b j)⟫_ℝ := by
      rw [happly j, real_inner_smul_right, hb_inner j, mul_one]
    rw [hre]
    exact hT_pos.re_inner_nonneg_right (b j)
  have hnorm_adj_sq (j : s) : ‖S.adjoint (b j)‖ ^ 2 = ν j := by
    rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left, adjoint_adjoint, ← comp_apply,
      happly j, real_inner_smul_left, hb_inner j, mul_one]
  -- Filter to the countable index subtype `κ` where `ν j > 0`.
  let K : Set s := {j | 0 < ν j}
  have hnull := b.orthonormal.tendsto_norm_apply_cofinite hT_comp
  have hK_count : K.Countable := by
    have h := hnull.countable_compl_preimage_ker
    rw [ker_nhds] at h
    refine h.mono fun j (hj : 0 < ν j) ↦ ?_
    have hnz : (S ∘L S.adjoint) (b j) ≠ 0 := by
      intro hz
      have h0 : ν j • b j = 0 := by rw [← happly j, hz]
      rcases smul_eq_zero.mp h0 with hν0 | hb0
      · exact hj.ne' hν0
      · have h1 := b.orthonormal.1 j
        rw [hb0, norm_zero] at h1
        exact zero_ne_one h1
    simpa using hnz
  let f : K → H₂ := fun i ↦ b i
  let μ : K → ℝ := fun i ↦ ν i
  let e : K → H₁ := fun i ↦ (Real.sqrt (μ i))⁻¹ • S.adjoint (f i)
  have hf_orth : Orthonormal ℝ f := b.orthonormal.comp _ Subtype.val_injective
  have hμ_pos (i : K) : 0 < μ i := i.2
  have hsqrt_pos (i : K) : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr (hμ_pos i)
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    have h1 : ⟪e i, e j⟫_ℝ = (Real.sqrt (μ i))⁻¹ * (Real.sqrt (μ j))⁻¹ *
        ⟪f i, (S ∘L S.adjoint) (f j)⟫_ℝ := by
      simp only [e, real_inner_smul_left, real_inner_smul_right, comp_apply,
        ← adjoint_inner_right, adjoint_adjoint]
      ring
    rw [h1]
    simp only [f, happly j.1, real_inner_smul_right]
    by_cases hij : i = j
    · subst hij
      rw [hb_inner i.1, mul_one]
      have hsq : (Real.sqrt (μ i))⁻¹ * (Real.sqrt (μ i))⁻¹ * μ i = 1 := by
        calc (Real.sqrt (μ i))⁻¹ * (Real.sqrt (μ i))⁻¹ * μ i
            = ((Real.sqrt (μ i))⁻¹ * (Real.sqrt (μ i))⁻¹) *
                (Real.sqrt (μ i) * Real.sqrt (μ i)) := by
              rw [Real.mul_self_sqrt (hμ_pos i).le]
          _ = 1 := by
              field_simp [(hsqrt_pos i).ne']
      simpa [μ] using hsq
    · have hne : (i : s) ≠ j := Subtype.coe_ne_coe.mpr hij
      rw [b.orthonormal.2 hne, mul_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  have hSe (i : K) : S (e i) = Real.sqrt (μ i) • f i := by
    simp only [e, f, map_smul, ← comp_apply, happly i.1, smul_smul]
    have hmul : (Real.sqrt (μ i))⁻¹ * μ i = Real.sqrt (μ i) := by
      calc (Real.sqrt (μ i))⁻¹ * μ i
          = (Real.sqrt (μ i))⁻¹ * (Real.sqrt (μ i) * Real.sqrt (μ i)) := by
            rw [Real.mul_self_sqrt (hμ_pos i).le]
        _ = Real.sqrt (μ i) := by
            rw [← mul_assoc, inv_mul_cancel₀ (hsqrt_pos i).ne', one_mul]
    rw [hmul]
  have hSadj_f (i : K) : S.adjoint (f i) = Real.sqrt (μ i) • e i := by
    simp only [e, smul_smul, mul_inv_cancel₀ (hsqrt_pos i).ne', one_smul]
  have hrange : Submodule.topologicalClosure (LinearMap.range (S : H₁ →ₗ[ℝ] H₂)) =
      (LinearMap.ker (S.adjoint : H₂ →ₗ[ℝ] H₁))ᗮ := by
    rw [← S.orthogonal_range]
    exact (Submodule.orthogonal_orthogonal_eq_closure _).symm
  have hker_eq : (LinearMap.ker (S.adjoint : H₂ →ₗ[ℝ] H₁))ᗮ =
      (LinearMap.ker ((S ∘L S.adjoint) : H₂ →ₗ[ℝ] H₂))ᗮ := by
    congr 1
    exact S.ker_self_comp_adjoint.symm
  have hclosure_set : closure (Set.range S) =
      ((LinearMap.ker (S.adjoint : H₂ →ₗ[ℝ] H₁))ᗮ : Set H₂) := by
    have hcoe : ((LinearMap.range (S : H₁ →ₗ[ℝ] H₂) : Submodule ℝ H₂) : Set H₂) =
        Set.range S :=
      rfl
    rw [← hcoe, ← Submodule.topologicalClosure_coe, hrange]
  have hpair_T :
      Pairwise fun j k ↦ ⟪(S ∘L S.adjoint) (b j), (S ∘L S.adjoint) (b k)⟫_ℝ = 0 := by
    intro j k hjk
    rw [happly j, happly k, real_inner_smul_left, real_inner_smul_right,
      b.orthonormal.2 hjk, mul_zero, mul_zero]
  have hsum_T_all :
      HasSum (fun j : s ↦ InnerProductSpace.rankOne ℝ ((S ∘L S.adjoint) (b j)) (b j))
        (S ∘L S.adjoint) :=
    b.hasSum_rankOne hT_comp hpair_T
  have hsupp_T : Function.support
      (fun j : s ↦ InnerProductSpace.rankOne ℝ ((S ∘L S.adjoint) (b j)) (b j)) ⊆ K := by
    intro j hj
    by_contra hnot
    have h0 : ν j = 0 := le_antisymm (not_lt.mp hnot) (hν_nonneg j)
    apply hj
    simp [happly j, h0]
  have hsum_T : HasSum (fun i : K ↦ μ i • InnerProductSpace.rankOne ℝ (f i) (f i))
      (S ∘L S.adjoint) := by
    have h := (hasSum_subtype_iff_of_support_subset hsupp_T).mpr hsum_T_all
    refine h.congr_fun fun i ↦ ?_
    ext z
    simp only [Function.comp_apply, smul_apply, InnerProductSpace.rankOne_apply, f, μ,
      happly i.1, smul_smul, mul_comm]
  have hpair_adj : Pairwise fun j k ↦ ⟪S.adjoint (b j), S.adjoint (b k)⟫_ℝ = 0 := by
    intro j k hjk
    rw [← adjoint_inner_right, adjoint_adjoint, ← comp_apply, happly k, real_inner_smul_right,
      b.orthonormal.2 hjk, mul_zero]
  have hsum_adj_all :
      HasSum (fun j : s ↦ InnerProductSpace.rankOne ℝ (S.adjoint (b j)) (b j)) S.adjoint :=
    b.hasSum_rankOne hSadj_comp hpair_adj
  have hsum_S_all :
      HasSum (fun j : s ↦ InnerProductSpace.rankOne ℝ (b j) (S.adjoint (b j))) S := by
    let adjCLM : (H₂ →L[ℝ] H₁) →L[ℝ] (H₁ →L[ℝ] H₂) :=
      { toFun := fun A ↦ A.adjoint
        map_add' := fun A B ↦ map_add ContinuousLinearMap.adjoint A B
        map_smul' := fun c A ↦ by simp
        cont := ContinuousLinearMap.adjoint.continuous }
    have h := hsum_adj_all.mapL adjCLM
    have hS' : adjCLM S.adjoint = S := adjoint_adjoint S
    rw [hS'] at h
    refine h.congr_fun fun j ↦ ?_
    ext x
    simp [adjCLM, InnerProductSpace.rankOne_apply]
  have hsupp_S : Function.support
      (fun j : s ↦ InnerProductSpace.rankOne ℝ (b j) (S.adjoint (b j))) ⊆ K := by
    intro j hj
    by_contra hnot
    have h0 : ν j = 0 := le_antisymm (not_lt.mp hnot) (hν_nonneg j)
    have hSadj0 : S.adjoint (b j) = 0 := by
      have hn := hnorm_adj_sq j
      rw [h0, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at hn
      exact hn
    apply hj
    simp [hSadj0]
  have hsum_S :
      HasSum (fun i : K ↦ Real.sqrt (μ i) • InnerProductSpace.rankOne ℝ (f i) (e i)) S := by
    have h := (hasSum_subtype_iff_of_support_subset hsupp_S).mpr hsum_S_all
    refine h.congr_fun fun i ↦ ?_
    ext x
    simp [f, hSadj_f i, smul_smul]
  have hsum_pt (x : H₁) :
      HasSum (fun i : K ↦ (Real.sqrt (μ i) * ⟪e i, x⟫_ℝ) • f i) (S x) := by
    have h := hsum_S.mapL (ContinuousLinearMap.apply ℝ H₂ x)
    simpa [smul_smul, mul_comm] using h
  have hsum_parseval (y : H₂) :
      HasSum (fun i : K ↦ μ i * ⟪f i, y⟫_ℝ ^ 2) (‖S.adjoint y‖ ^ 2) := by
    have hb_sum := b.hasSum_norm_sq_inner_mul_norm_sq_apply hpair_adj y
    have hsupp_p : Function.support
        (fun j : s ↦ ‖⟪b j, y⟫_ℝ‖ ^ 2 * ‖S.adjoint (b j)‖ ^ 2) ⊆ K := by
      intro j hj
      by_contra hnot
      have h0 : ν j = 0 := le_antisymm (not_lt.mp hnot) (hν_nonneg j)
      apply hj
      simp [hnorm_adj_sq j, h0]
    have h := (hasSum_subtype_iff_of_support_subset hsupp_p).mpr hb_sum
    refine h.congr_fun fun i ↦ ?_
    simp [f, μ, hnorm_adj_sq i.1, Real.norm_eq_abs, sq_abs, mul_comm]
  have hsum_hs : HasSum μ (S.hilbertSchmidtNorm ^ 2) := by
    have hnorm_b (j : s) : RCLike.re ⟪b j, (S ∘L S.adjoint) (b j)⟫_ℝ = ν j := by
      rw [happly j, RCLike.re_to_real, real_inner_smul_right, hb_inner j, mul_one]
    have htsum_b : ∑' j : s, ν j = S.hilbertSchmidtNorm ^ 2 := by
      rw [S.sq_hilbertSchmidtNorm_eq_tsum_inner_self_comp_adjoint b]
      refine tsum_congr fun j ↦ (hnorm_b j).symm
    have hsumm_b : Summable ν := by
      have hmem : Summable fun j : s ↦ ‖S.adjoint (b j)‖ ^ 2 := by
        have hfin_adj : S.adjoint.hilbertSchmidtEnergy b ≠ ∞ := by
          rw [S.hilbertSchmidtEnergy_adjoint b₀ b]
          exact hS
        rw [hilbertSchmidtEnergy_def] at hfin_adj
        have hs' : Summable fun j : s ↦ (‖S.adjoint (b j)‖₊ : ℝ≥0) ^ 2 := by
          rw [← ENNReal.tsum_coe_ne_top_iff_summable]
          simpa [eNorm_eq_nnNorm] using hfin_adj
        simpa [← NNReal.summable_coe] using hs'
      exact hmem.congr fun j ↦ hnorm_adj_sq j
    have hsupp_μ : Function.support ν ⊆ K := by
      intro j hj
      by_contra hnot
      exact hj (le_antisymm (not_lt.mp hnot) (hν_nonneg j))
    have h := (hasSum_subtype_iff_of_support_subset hsupp_μ).mpr hsumm_b.hasSum
    rwa [htsum_b] at h
  exact ⟨K, f, e, μ, hK_count.to_subtype, hf_orth, he_orth, hμ_pos,
    fun i ↦ happly i.1, fun _ ↦ rfl, hSe, hSadj_f, hrange, hker_eq, hclosure_set,
    hsum_T, hsum_S, hsum_pt, hsum_parseval, hsum_hs⟩

end HilbertSchmidtSVDReal

section Witnesses

private noncomputable def coordProjTwo (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

private theorem coordProjTwo_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordProjTwo i x = x i • EuclideanSpace.single i (1 : ℝ) := by
  have h : ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x i := by
    rw [EuclideanSpace.inner_single_left]
    simp
  simp [coordProjTwo, InnerProductSpace.rankOne_apply, h]

private theorem coordProjTwo_add :
    coordProjTwo 0 + coordProjTwo 1 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x j
  fin_cases j
  · simp [coordProjTwo_apply]
  · simp [coordProjTwo_apply]

private theorem rank_coordProjTwo_le_one (i : Fin 2) : (coordProjTwo i).rank ≤ 1 := by
  calc (coordProjTwo i).rank
      ≤ Module.rank ℝ (Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin 2)))) :=
        Submodule.rank_mono (by
          rintro y ⟨x, rfl⟩
          change coordProjTwo i x ∈ _
          rw [coordProjTwo_apply]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    _ ≤ 1 := by simpa using rank_span_le ({EuclideanSpace.single i (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2)))

private theorem kolmogorovNumber_coordProjTwo_zero (i : Fin 2) :
    (coordProjTwo i).kolmogorovNumber 0 = 1 := by
  rw [kolmogorovNumber_zero]
  apply NNReal.coe_injective
  rw [coe_nnNorm]
  apply le_antisymm
  · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [coordProjTwo_apply, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
      NNReal.coe_one, one_mul]
    exact abs_le_norm_piLp_two x i
  · have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    have h := (coordProjTwo i).le_opNorm (EuclideanSpace.single i 1)
    rw [coordProjTwo_apply, hnorm, mul_one, PiLp.single_eq_same, one_smul, hnorm] at h
    exact h
where
  abs_le_norm_piLp_two (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : |x j| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j

/-- **Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` for Kolmogorov index additivity.**
The two coordinate rank-one projections `P₀, P₁` satisfy
`d_{1+1}(P₀ + P₁) = 0 = d₁(P₀) + d₁(P₁)` and
`d_{0+1}(P₀ + P₁) = 1 = d₀(P₀) + d₁(P₁)` (sharpness at both zero and nonzero values),
while `d₁(P₀ + P₁) = 1 > 0 = d₁(P₀) + d₁(P₁)` (showing the index sum `m + n` cannot be
tightened to `min m n`). -/
theorem exists_kolmogorovNumber_add_index_witness_euclidFinTwo :
    ∃ P₀ P₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (P₀ + P₁).kolmogorovNumber (1 + 1) = P₀.kolmogorovNumber 1 + P₁.kolmogorovNumber 1 ∧
      (P₀ + P₁).kolmogorovNumber (0 + 1) = P₀.kolmogorovNumber 0 + P₁.kolmogorovNumber 1 ∧
      P₀.kolmogorovNumber 1 + P₁.kolmogorovNumber 1 < (P₀ + P₁).kolmogorovNumber 1 := by
  have hrank2 : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨coordProjTwo 0, coordProjTwo 1, ?_, ?_, ?_⟩
  · have hd0 : (coordProjTwo 0).kolmogorovNumber 1 = 0 :=
      kolmogorovNumber_eq_zero_of_rank_le (rank_coordProjTwo_le_one 0)
    have hd1 : (coordProjTwo 1).kolmogorovNumber 1 = 0 :=
      kolmogorovNumber_eq_zero_of_rank_le (rank_coordProjTwo_le_one 1)
    have hsum : (coordProjTwo 0 + coordProjTwo 1).kolmogorovNumber (1 + 1) = 0 := by
      rw [coordProjTwo_add, kolmogorovNumber_id]
      simp [hrank2]
    simp [hd0, hd1, hsum]
  · have hd0 : (coordProjTwo 0).kolmogorovNumber 0 = 1 := kolmogorovNumber_coordProjTwo_zero 0
    have hd1 : (coordProjTwo 1).kolmogorovNumber 1 = 0 :=
      kolmogorovNumber_eq_zero_of_rank_le (rank_coordProjTwo_le_one 1)
    have hsum : (coordProjTwo 0 + coordProjTwo 1).kolmogorovNumber (0 + 1) = 1 := by
      rw [coordProjTwo_add, kolmogorovNumber_id]
      simp [hrank2]
    simp [hd0, hd1, hsum]
  · have hd0 : (coordProjTwo 0).kolmogorovNumber 1 = 0 :=
      kolmogorovNumber_eq_zero_of_rank_le (rank_coordProjTwo_le_one 0)
    have hd1 : (coordProjTwo 1).kolmogorovNumber 1 = 0 :=
      kolmogorovNumber_eq_zero_of_rank_le (rank_coordProjTwo_le_one 1)
    have hsum : (coordProjTwo 0 + coordProjTwo 1).kolmogorovNumber 1 = 1 := by
      rw [coordProjTwo_add, kolmogorovNumber_id]
      simp [hrank2]
    simp [hd0, hd1, hsum]

/-- **Positive and negative witnesses for metric-surjection precomposition invariance.**
On `EuclideanSpace ℝ (Fin 2)`:
1. The first-coordinate projection `Q : ℝ² →L[ℝ] ℝ` has `‖Q‖₊ ≤ 1`, satisfies
   `Metric.ball 0 1 ⊆ Q '' Metric.ball 0 1`, and preserves `d₀(id ∘L Q) = d₀(id) = 1`.
2. The contraction `Q' = (1 / 2) • id : ℝ² →L[ℝ] ℝ²` satisfies `‖Q'‖₊ ≤ 1` but
   fails `Metric.ball 0 1 ⊆ Q' '' Metric.ball 0 1`, and strictly shrinks Kolmogorov
   numbers: `d₀(id ∘L Q') < d₀(id)` and `d₁(id ∘L Q') < d₁(id)`. -/
theorem exists_kolmogorovNumber_comp_surjection_witness_euclidFinTwo :
    (∃ (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (T : ℝ →L[ℝ] ℝ),
      ‖Q‖₊ ≤ 1 ∧
      Metric.ball (0 : ℝ) 1 ⊆ Q '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (T ∘L Q).kolmogorovNumber 0 = T.kolmogorovNumber 0 ∧
      T.kolmogorovNumber 0 = 1) ∧
    (∃ (Q' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
       (T' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      ‖Q'‖₊ ≤ 1 ∧ ¬ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        Q' '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (T' ∘L Q').kolmogorovNumber 0 < T'.kolmogorovNumber 0 ∧
      (T' ∘L Q').kolmogorovNumber 1 < T'.kolmogorovNumber 1) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  refine ⟨⟨innerSL ℝ u₀, ContinuousLinearMap.id ℝ ℝ, ?_, ?_, ?_, ?_⟩,
    ⟨(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)),
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)), ?_, ?_, ?_, ?_⟩⟩
  · have h : ‖innerSL ℝ u₀‖ ≤ 1 := by
      refine (innerSL ℝ u₀).opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [innerSL_apply_apply, one_mul]
      exact (norm_inner_le_norm _ _).trans (by simp [hu₀])
    exact NNReal.coe_le_coe.mp h
  · intro r hr
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hr
    refine ⟨r • u₀, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hu₀, mul_one]
      exact hr
    · simp [innerSL_apply_apply, hu₀]
  · rw [kolmogorovNumber_zero, kolmogorovNumber_zero]
    apply NNReal.coe_injective
    rw [coe_nnNorm, coe_nnNorm, id_comp, norm_id]
    apply le_antisymm
    · refine (innerSL ℝ u₀).opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [innerSL_apply_apply, one_mul]
      exact (norm_inner_le_norm _ _).trans (by simp [hu₀])
    · have h := (innerSL ℝ u₀).le_opNorm u₀
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hu₀, one_pow, norm_one, mul_one] at h
      exact h
  · simp
  · apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm, NNReal.coe_one, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      norm_id, mul_one]
    norm_num
  · intro hsub
    have hx : (3 / 4 : ℝ) • u₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hu₀, mul_one]
      norm_num
    obtain ⟨y, hy, hyQ⟩ := hsub hx
    rw [mem_ball_zero_iff] at hy
    simp only [smul_apply, id_apply] at hyQ
    have hnorm := congrArg norm hyQ
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu₀, mul_one,
      abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at hnorm
    linarith
  · rw [id_comp, kolmogorovNumber_zero, kolmogorovNumber_zero]
    apply NNReal.coe_lt_coe.mp
    rw [coe_nnNorm, coe_nnNorm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_id]
    norm_num
  · rw [id_comp]
    have hid1 :
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).kolmogorovNumber 1 = 1 := by
      rw [kolmogorovNumber_id]
      have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num
      simp [hrank]
    rw [hid1]
    have hle : (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin 2))).kolmogorovNumber 1 : ℝ) ≤ 1 / 2 := by
      calc (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ
            (EuclideanSpace ℝ (Fin 2))).kolmogorovNumber 1 : ℝ)
          ≤ ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ := by
            exact_mod_cast ContinuousLinearMap.kolmogorovNumber_le_nnnorm _ _
        _ = 1 / 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_id, mul_one]
    exact NNReal.coe_lt_coe.mp (hle.trans_lt (by norm_num))

end Witnesses

end ContinuousLinearMap
