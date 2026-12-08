module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.SchattenHolder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Schatten Banach Carriers, Trace Duality, Quartic Pairings, and Row/Column Square Functions

Hilbert-space Schatten Banach infrastructure: canonical carriers and matrix bridge, Schatten–Hölder
trace duality and finite-rank norming witnesses, Hilbert–Schmidt quartic identities and cyclic
trace pairings, discrete/integral row and column square functions, and exact finite-rank spectral
factorizations for $1 < a < 2$.

## Main declarations

- `TauCeti.SchattenSpace`, `TauCeti.SchattenEnd`, `TauCeti.IsSchatten`,
  `TauCeti.SchattenSpace.{norm_def, enorm_eq_gauge, norm_adjoint, norm_modulus, norm_le_of_le,
  norm_rankOne, exists_finiteRank_norm_sub_lt}`, `TauCeti.schatten_gauge_toEuclideanLin`,
  `TauCeti.schattenSpaceOfMatrix`.
- `TauCeti.adjoint_comp_mem_traceClass_of_holder`, `TauCeti.norm_operatorTrace_adjoint_comp_le`,
  `TauCeti.norm_operatorTrace_adjoint_comp_le_opNorm_mul`,
  `TauCeti.operatorTrace_comp_comm_of_holder`, `TauCeti.exists_finiteRank_norming_schatten`.
- `TauCeti.mem_schatten_two_iff_isHilbertSchmidt`, `TauCeti.gauge_schatten_adjoint_comp_self`,
  `TauCeti.hilbertSchmidtNorm_comp_adjoint_sq_eq_operatorTrace`,
  `TauCeti.norm_operatorTrace_quartic_le_column`, `TauCeti.norm_operatorTrace_quartic_le_row`.
- `TauCeti.colSquare`, `TauCeti.rowSquare`, `TauCeti.norm_colSquare_schatten_four_pow_four`,
  `TauCeti.norm_rowSquare_schatten_four_pow_four`, `TauCeti.integralColSquare`,
  `TauCeti.integralRowSquare`, `TauCeti.integral_colSquare_quartic_energy`,
  `TauCeti.integral_rowSquare_quartic_energy`, `TauCeti.exists_finiteRank_colSquare_factorization`,
  `TauCeti.exists_finiteRank_rowSquare_factorization`.
-/

public section
noncomputable section

universe u v w
namespace TauCeti

open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexOrder Topology
open ContinuousLinearMap (adjoint adjoint_comp adjoint_adjoint adjoint_inner_left
  adjoint_inner_right comp_assoc comp_apply operatorTrace operatorTrace_adjoint_comp
  operatorTrace_finset_sum operatorTrace_comp_comm
  norm_hilbertSchmidtInner_le nonneg_iff_isPositive)
open PaperLib.ContinuousLinearMap (hilbertSchmidtInner hilbertSchmidtInner_add_right
  hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm)
open Filter Finset InnerProductSpace MeasureTheory OperatorIdealFamily

/-! ### Section 1: Canonical Schatten Carrier API and Matrix Bridge -/

/-- The Banach space of Schatten `p`-class bounded operators from `E` to `F` (`1 ≤ p`). -/
abbrev SchattenSpace (𝕜 : Type u) [RCLike 𝕜] (E : Type v) (F : Type w)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (p : ℝ) (hp : 1 ≤ p) :=
  ((schatten 𝕜 p hp).operatorGauge E F).Carrier

/-- The Banach space of Schatten `p`-class endomorphisms of a Hilbert space `H` (`1 ≤ p`). -/
abbrev SchattenEnd (𝕜 : Type u) [RCLike 𝕜] (H : Type v)
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (p : ℝ) (hp : 1 ≤ p) :=
  SchattenSpace 𝕜 H H p hp

/-- Transparent membership predicate for the Schatten `p`-ideal (`1 ≤ p`). -/
abbrev IsSchatten {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (p : ℝ) (hp : 1 ≤ p) (T : E →L[𝕜] F) : Prop :=
  T ∈ ((schatten 𝕜 p hp).operatorGauge E F).finiteSubmodule

section GaugeBasic
variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma gauge_lt_top_of_mem {p : ℝ} {hp : 1 ≤ p} {T : E →L[𝕜] F} (hT : IsSchatten p hp T) :
    (schatten 𝕜 p hp).gauge T < ∞ := by
  simpa [operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.1 hT

/-- The Schatten `p`-gauge is invariant under taking Hilbert-space adjoints. -/
theorem gauge_schatten_adjoint (p : ℝ) (hp : 1 ≤ p) (A : E →L[𝕜] F) :
    (schatten 𝕜 p hp).gauge (adjoint A) = (schatten 𝕜 p hp).gauge A := by simp [gauge_schatten]

private lemma adjoint_mem_schatten {p : ℝ} {hp : 1 ≤ p} {T : E →L[𝕜] F} (hT : IsSchatten p hp T) :
    IsSchatten p hp (adjoint T) := by
  rw [IsSchatten, OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, gauge_schatten_adjoint]
  exact gauge_lt_top_of_mem hT

/-- The Schatten `p`-gauge is invariant under taking the operator modulus `|A| = √(A† A)`. -/
theorem gauge_schatten_modulus (p : ℝ) (hp : 1 ≤ p) (A : E →L[𝕜] F) :
    (schatten 𝕜 p hp).gauge A.modulus = (schatten 𝕜 p hp).gauge A := by simp [gauge_schatten]

/-- The Schatten `p`-gauge of a rank-one operator `x ↦ ⟪h, x⟫ • v` is `‖h‖ₑ * ‖v‖ₑ`. -/
theorem gauge_schatten_smulRight (p : ℝ) (hp : 1 ≤ p) (h : E) (v : F) :
    (schatten 𝕜 p hp).gauge ((innerSL 𝕜 h).smulRight v) = ‖h‖ₑ * ‖v‖ₑ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set T : E →L[𝕜] F := (innerSL 𝕜 h).smulRight v
  have hrank : T.rank ≤ 1 := (Submodule.rank_mono (by
    rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v)) :
      LinearMap.range (T : E →ₗ[𝕜] F) ≤ Submodule.span 𝕜 {v})).trans
    (by simpa using rank_span_le (R := 𝕜) ({v} : Set F))
  rw [gauge_schatten, tsum_eq_single 0 fun n hn ↦ by
      rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_le
        (hrank.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))]
      simp [ENNReal.zero_rpow_of_pos hp0],
    ContinuousLinearMap.singularValue_zero, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one, show (‖T‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖T‖ from (ofReal_norm T).symm,
    show ‖T‖ = ‖h‖ * ‖v‖ by simp [T, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm],
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- Every bounded operator of finite Schatten `p`-gauge is compact. -/
theorem isCompactOperator_of_gauge_schatten_lt_top {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F}
    (hT : (schatten 𝕜 p hp).gauge T < ∞) : IsCompactOperator T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmem : IsSchatten p hp T := by rwa [IsSchatten, OperatorGauge.mem_finiteSubmodule,
    operatorGauge_apply]
  have hcomp := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).tendsto 0).comp
    (NNReal.summable_coe.2 ((mem_finiteSubmodule_schatten_iff p hp T).1 hmem)).tendsto_atTop_zero
  rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hcomp
  exact ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue (NNReal.tendsto_coe.1
    (hcomp.congr fun n ↦ by
      rw [Function.comp_apply, NNReal.coe_rpow, ← Real.rpow_mul (NNReal.coe_nonneg _),
        mul_one_div_cancel hp0.ne', Real.rpow_one]))

/-- Every finite-rank operator belongs to every Schatten `p`-ideal (`1 ≤ p`). -/
theorem mem_schatten_of_finiteRank (p : ℝ) (hp : 1 ≤ p) {T : E →L[𝕜] F}
    (hT : Module.Finite 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F))) : IsSchatten p hp T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hn : (T : E →ₗ[𝕜] F).rank ≤ Module.finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) :=
    le_of_eq (Module.finrank_eq_rank 𝕜 _).symm
  rw [IsSchatten, OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, gauge_schatten]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [tsum_eq_sum (s := Finset.range (Module.finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F))))
    fun k hk ↦ by
      rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_le
        (hn.trans (by exact_mod_cast (show _ ≤ k by simpa using hk)))]
      simp [ENNReal.zero_rpow_of_pos hp0]]
  exact (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.coe_ne_top).ne

/-- **Schatten gauge of a diagonal operator in a Hilbert basis.** -/
theorem gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero {ι : Type*} (p : ℝ) (hp : 1 ≤ p)
    (b : HilbertBasis ι 𝕜 E) {T : E →L[𝕜] F} (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0)
    (hnull : Tendsto (fun i ↦ ‖T (b i)‖) cofinite (𝓝 0)) :
    (schatten 𝕜 p hp).gauge T = (∑' i, ‖T (b i)‖ₑ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [gauge_schatten]; congr 1
  simp_rw [show ∀ n, (T.singularValue n : ℝ≥0∞) ^ p =
      ENNReal.ofReal (decreasingRearrangement (fun i ↦ ‖T (b i)‖) n) ^ p from fun n ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, b.singularValue_eq_decreasingRearrangement hT n]]
  rw [tsum_ofReal_decreasingRearrangement_rpow (fun _ ↦ norm_nonneg _) hnull hp0]
  exact tsum_congr fun i ↦ by rw [ofReal_norm]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma sum_rankOne_basis_apply {ι : Type*} [DecidableEq ι] (b : HilbertBasis ι 𝕜 E)
    (J : Finset ι) (c : ι → 𝕜) (f : ι → F) (k : ι) :
    (∑ j ∈ J, c j • rankOne 𝕜 (f j) (b j)) (b k) = if k ∈ J then c k • f k else 0 := by
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply]
  by_cases hk : k ∈ J
  · rw [ite_eq_left hk, Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [b.orthonormal.2 hjk, zero_smul, smul_zero]) (fun h ↦ (h hk).elim),
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp
  · rw [ite_eq_right hk]; exact Finset.sum_eq_zero fun j hj ↦ by
      rw [b.orthonormal.2 (ne_of_mem_of_not_mem hj hk), zero_smul, smul_zero]

/-- **Schatten gauge of a finite orthonormal Schmidt sum.** -/
theorem gauge_schatten_sum_rankOne {ι : Type*} [Fintype ι] (p : ℝ) (hp : 1 ≤ p)
    {e : ι → E} (he : Orthonormal 𝕜 e) {f : ι → F} (hf : Orthonormal 𝕜 f) (c : ι → 𝕜) :
    (schatten 𝕜 p hp).gauge (∑ i, c i • rankOne 𝕜 (f i) (e i)) = (∑ i, ‖c i‖ₑ ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set T : E →L[𝕜] F := ∑ i, c i • rankOne 𝕜 (f i) (e i)
  obtain ⟨B, b, hB_sub, hb_coe⟩ := (show Orthonormal 𝕜 ((↑) : Set.range e → E) from
    ⟨by rintro ⟨_, i, rfl⟩; exact he.1 i,
     by rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ h; exact he.2 fun h' ↦ h (Subtype.ext (congrArg e h'))⟩
    ).exists_hilbertBasis_extension
  let emb : ι → B := fun i ↦ ⟨e i, hB_sub ⟨i, rfl⟩⟩
  have hb_emb (i : ι) : b (emb i) = e i := by rw [hb_coe]
  have hTe (i : ι) : T (e i) = c i • f i := by
    simp only [T, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [he.2 hji, zero_smul, smul_zero])
      (fun h ↦ (h (Finset.mem_univ i)).elim), inner_self_eq_norm_sq_to_K, he.1 i]; simp
  have hTb_off (β : B) (hβ : β ∉ Set.range emb) : T (b β) = 0 := by
    simp only [T, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← hb_emb i, b.orthonormal.2 (fun h ↦ hβ ⟨i, h⟩), zero_smul, smul_zero]
  rw [gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero p hp b (fun β₁ β₂ hne ↦ by
      dsimp only; by_cases h1 : β₁ ∈ Set.range emb
      · obtain ⟨i, rfl⟩ := h1; by_cases h2 : β₂ ∈ Set.range emb
        · obtain ⟨j, rfl⟩ := h2
          rw [hb_emb, hb_emb, hTe, hTe, inner_smul_left, inner_smul_right,
            hf.2 (fun h ↦ hne (congrArg emb h)), mul_zero, mul_zero]
        · rw [hTb_off β₂ h2, inner_zero_right]
      · rw [hTb_off β₁ h1, inner_zero_left])
    (tendsto_nhds_of_eventually_eq (Filter.eventually_cofinite.2 ((Set.finite_range emb).subset
      fun β hβ ↦ by by_contra hnot; exact hβ (by simp [hTb_off β hnot]))))]
  congr 1; rw [tsum_eq_sum (s := Finset.univ.image emb)]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ he.linearIndependent.injective (congrArg Subtype.val h)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hb_emb, hTe, eNorm_smul, ← ofReal_norm (f i), hf.1 i, ENNReal.ofReal_one, mul_one]
  · intro β hβ
    rw [hTb_off β fun ⟨i, hi⟩ ↦ hβ (hi ▸ Finset.mem_image_of_mem emb (Finset.mem_univ i)),
      eNorm_zero, ENNReal.zero_rpow_of_pos hp0]

end GaugeBasic

private lemma toReal_gauge_schatten_sum_rankOne_nonneg {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι] (p : ℝ) (hp : 1 ≤ p)
    {e f : ι → H} (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ((schatten ℂ p hp).gauge (∑ i, (c i : ℂ) • rankOne ℂ (f i) (e i))).toReal =
      (∑ i, c i ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnn : 0 ≤ ∑ i, c i ^ p := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hc i) p
  rw [gauge_schatten_sum_rankOne p hp he hf,
    show (∑ i, ‖(c i : ℂ)‖ₑ ^ p) = ENNReal.ofReal (∑ i, c i ^ p) by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hc i) p]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hc i),
          ENNReal.ofReal_rpow_of_nonneg (hc i) hp0.le],
    ENNReal.ofReal_rpow_of_nonneg hnn (one_div_nonneg.mpr hp0.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)]

namespace SchattenSpace
variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The norm on `SchattenSpace 𝕜 E F p hp` is the real value of the Schatten `p`-gauge. -/
theorem norm_def {p : ℝ} {hp : 1 ≤ p} (A : SchattenSpace 𝕜 E F p hp) :
    ‖A‖ = ((schatten 𝕜 p hp).gauge A.toContinuousLinearMap).toReal := by
  rw [OperatorGauge.Carrier.norm_def, operatorGauge_apply]

/-- The extended norm on `SchattenSpace 𝕜 E F p hp` equals the Schatten `p`-gauge. -/
theorem enorm_eq_gauge {p : ℝ} {hp : 1 ≤ p} (A : SchattenSpace 𝕜 E F p hp) :
    ‖A‖ₑ = (schatten 𝕜 p hp).gauge A.toContinuousLinearMap := by
  rw [OperatorGauge.Carrier.enorm_eq_gauge, operatorGauge_apply]

/-- The Hilbert-space adjoint on Schatten carriers. -/
def adjoint {p : ℝ} {hp : 1 ≤ p} (A : SchattenSpace 𝕜 E F p hp) : SchattenSpace 𝕜 F E p hp :=
  ⟨ContinuousLinearMap.adjoint A.toContinuousLinearMap, adjoint_mem_schatten A.mem_finiteSubmodule⟩

@[simp, grind =] theorem toContinuousLinearMap_adjoint {p : ℝ} {hp : 1 ≤ p}
    (A : SchattenSpace 𝕜 E F p hp) :
    A.adjoint.toContinuousLinearMap = ContinuousLinearMap.adjoint A.toContinuousLinearMap := (rfl)

@[simp] theorem norm_adjoint {p : ℝ} {hp : 1 ≤ p} (A : SchattenSpace 𝕜 E F p hp) :
    ‖A.adjoint‖ = ‖A‖ := by simp [norm_def]

/-- The operator modulus `|A| = √(A† A)` as an element of `SchattenEnd 𝕜 E p hp`. -/
def modulus {p : ℝ} {hp : 1 ≤ p} (A : SchattenSpace 𝕜 E F p hp) : SchattenEnd 𝕜 E p hp :=
  ⟨A.toContinuousLinearMap.modulus,
    by simpa [OperatorGauge.mem_finiteSubmodule] using A.gauge_lt_top⟩

@[simp, grind =] theorem toContinuousLinearMap_modulus {p : ℝ} {hp : 1 ≤ p}
    (A : SchattenSpace 𝕜 E F p hp) :
    A.modulus.toContinuousLinearMap = A.toContinuousLinearMap.modulus := (rfl)

@[simp] theorem norm_modulus {p : ℝ} {hp : 1 ≤ p} (A : SchattenSpace 𝕜 E F p hp) :
    ‖A.modulus‖ = ‖A‖ := by simp [norm_def]

/-- Canonical contractive inclusion `S^p(E, F) → S^q(E, F)` for `1 ≤ p ≤ q`. -/
def ofLe {p q : ℝ} {hp : 1 ≤ p} (hq : 1 ≤ q) (hpq : p ≤ q) (A : SchattenSpace 𝕜 E F p hp) :
    SchattenSpace 𝕜 E F q hq :=
  ⟨A.toContinuousLinearMap, finiteSubmodule_schatten_le_of_le E F hp hq hpq A.mem_finiteSubmodule⟩

@[simp, grind =] theorem toContinuousLinearMap_ofLe {p q : ℝ} {hp : 1 ≤ p} (hq : 1 ≤ q)
    (hpq : p ≤ q) (A : SchattenSpace 𝕜 E F p hp) :
    (A.ofLe hq hpq).toContinuousLinearMap = A.toContinuousLinearMap := (rfl)

theorem norm_le_of_le {p q : ℝ} {hp : 1 ≤ p} (hq : 1 ≤ q) (hpq : p ≤ q)
    (A : SchattenSpace 𝕜 E F p hp) : ‖A.ofLe hq hpq‖ ≤ ‖A‖ := by
  rw [norm_def, norm_def]; exact ENNReal.toReal_mono (gauge_lt_top_of_mem A.mem_finiteSubmodule).ne
    (gauge_schatten_le_of_le hp hq hpq A.toContinuousLinearMap)

/-- Rank-one operator `(innerSL 𝕜 h).smulRight v` in `SchattenSpace 𝕜 E F p hp`. -/
def rankOne (p : ℝ) (hp : 1 ≤ p) (h : E) (v : F) : SchattenSpace 𝕜 E F p hp :=
  ⟨(innerSL 𝕜 h).smulRight v, by
    rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, gauge_schatten_smulRight]
    exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top⟩

@[simp, grind =] theorem toContinuousLinearMap_rankOne (p : ℝ) (hp : 1 ≤ p) (h : E) (v : F) :
    (rankOne p hp h v).toContinuousLinearMap = (innerSL 𝕜 h).smulRight v := (rfl)

@[simp] theorem norm_rankOne (p : ℝ) (hp : 1 ≤ p) (h : E) (v : F) :
    ‖rankOne (𝕜 := 𝕜) p hp h v‖ = ‖h‖ * ‖v‖ := by
  rw [norm_def, toContinuousLinearMap_rankOne, gauge_schatten_smulRight, ENNReal.toReal_mul,
    toReal_eNorm, toReal_eNorm]

/-- **Finite-rank density in Schatten spaces** via Schmidt series truncation. -/
theorem exists_finiteRank_norm_sub_lt {p : ℝ} {hp : 1 ≤ p} (A : SchattenSpace 𝕜 E F p hp)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : SchattenSpace 𝕜 E F p hp,
      Module.Finite 𝕜 (LinearMap.range (R.toContinuousLinearMap : E →ₗ[𝕜] F)) ∧ ‖A - R‖ < ε := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set T : E →L[𝕜] F := A.toContinuousLinearMap
  have hT_lt : (schatten 𝕜 p hp).gauge T < ∞ := gauge_lt_top_of_mem A.mem_finiteSubmodule
  have hTc : IsCompactOperator T := isCompactOperator_of_gauge_schatten_lt_top hp hT_lt
  obtain ⟨s, b, -, hTpair⟩ := hTc.exists_hilbertBasis_pairwise_inner_eq_zero
  have hnull : Tendsto (fun i : s ↦ ‖T (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hTc
  have htsum_ne_top : (∑' i : s, ‖T (b i)‖ₑ ^ p) ≠ ∞ := fun htop ↦ by
    rw [gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero p hp b hTpair hnull, htop,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hT_lt; exact lt_irrefl _ hT_lt
  have hsumm : Summable (fun i : s ↦ ‖T (b i)‖ ^ p) :=
    (ENNReal.summable_toReal htsum_ne_top).congr fun i ↦ by rw [← ENNReal.toReal_rpow, toReal_eNorm]
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.1 hsumm.hasSum (ε ^ p) (Real.rpow_pos_of_pos hε p)
  let R₀ : E →L[𝕜] F := ∑ i ∈ F₀, (1 : 𝕜) • InnerProductSpace.rankOne 𝕜 (T (b i)) (b i)
  have hR₀_b (i : s) : R₀ (b i) = if i ∈ F₀ then T (b i) else 0 := by
    simpa [R₀] using sum_rankOne_basis_apply b F₀ (fun _ ↦ (1 : 𝕜)) (fun i ↦ T (b i)) i
  have hR₀_fin : Module.Finite 𝕜 (LinearMap.range (R₀ : E →ₗ[𝕜] F)) :=
    Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp
      (b.hasFiniteRange_of_apply_eq_zero R₀ F₀ fun i hi ↦ by rw [hR₀_b, ite_eq_right hi]))
  refine ⟨⟨R₀, mem_schatten_of_finiteRank p hp hR₀_fin⟩, hR₀_fin, ?_⟩
  have hdiff_b (i : s) : (T - R₀) (b i) = if i ∈ F₀ then 0 else T (b i) := by
    rw [sub_apply, hR₀_b]; split_ifs <;> simp
  let tail : s → ℝ := fun i ↦ if i ∈ F₀ then 0 else ‖T (b i)‖ ^ p
  have htail_nn : 0 ≤ ∑' i : s, tail i :=
    tsum_nonneg fun i ↦ by dsimp [tail]; split_ifs <;> positivity
  have htail_lt : (∑' i : s, tail i) < ε ^ p := by
    let U : Set ↑s := (↑F₀ : Set ↑s)ᶜ
    have h2 : (∑' i : U, ‖T (b i.1)‖ ^ p) = ∑' i : s, tail i := by
      rw [← tsum_subtype_eq_of_support_subset (s := U)]
      · exact tsum_congr fun i ↦ by simp [tail, show i.1 ∉ F₀ from i.2]
      · intro i hi hmem; exact hi (by simp [tail, show i ∈ F₀ from by simpa [U] using hmem])
    have hdist := hF₀ F₀ le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2
      (hsumm.sum_le_tsum F₀ (fun _ _ ↦ by positivity)))] at hdist
    linarith [h2 ▸ hsumm.sum_add_tsum_compl (s := F₀)]
  rw [norm_def, OperatorGauge.Carrier.toContinuousLinearMap_sub,
    gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero p hp b
      (fun i j hij ↦ by dsimp only; rw [hdiff_b i, hdiff_b j]; split_ifs <;> simp [hTpair hij])
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ by rw [hdiff_b]; split_ifs <;> simp) hnull),
    show (∑' i : s, ‖(T - R₀) (b i)‖ₑ ^ p) = ENNReal.ofReal (∑' i : s, tail i) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by dsimp [tail]; split_ifs <;> positivity)
        (hsumm.of_nonneg_of_le (fun i ↦ by dsimp [tail]; split_ifs <;> positivity)
          (fun i ↦ by dsimp [tail]; split_ifs <;> simp [Real.rpow_nonneg (norm_nonneg _)]))]
      exact tsum_congr fun i ↦ by
        rw [hdiff_b]; dsimp [tail]; split_ifs
        · simp [hp0]
        · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le],
    ENNReal.ofReal_rpow_of_nonneg htail_nn (one_div_nonneg.mpr hp0.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg htail_nn _)]
  calc (∑' i : s, tail i) ^ (1 / p) < (ε ^ p) ^ (1 / p) :=
        Real.rpow_lt_rpow htail_nn htail_lt (one_div_pos.mpr hp0)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

end SchattenSpace

section MatrixBridge
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Matrix Schatten bridge:** the Schatten `p`-gauge of `A.toEuclideanLin` equals
`ENNReal.ofReal (Matrix.schattenNorm p A)`. -/
theorem schatten_gauge_toEuclideanLin (p : ℝ) (hp : 1 ≤ p) (A : Matrix m n 𝕜) :
    (schatten 𝕜 p hp).gauge A.toEuclideanLin.toContinuousLinearMap =
      ENNReal.ofReal (Matrix.schattenNorm p A) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [gauge_schatten, Matrix.schattenNorm_def]
  have hsum_nn : 0 ≤ ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p
  rw [← ENNReal.ofReal_rpow_of_nonneg hsum_nn (one_div_nonneg.mpr hp0.le)]; congr 1
  rw [tsum_eq_sum (s := Finset.range (Fintype.card n)) fun k hk ↦ by
      have hsv0 : (A.toEuclideanLin.toContinuousLinearMap.singularValue k : ℝ) = 0 := by
        rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
        exact A.toEuclideanLin.singularValues_of_finrank_le
          (by rw [finrank_euclideanSpace]; simpa using hk)
      rw [show A.toEuclideanLin.toContinuousLinearMap.singularValue k = 0 by exact_mod_cast hsv0]
      simp [ENNReal.zero_rpow_of_pos hp0],
    ← Fin.sum_univ_eq_sum_range, ENNReal.ofReal_sum_of_nonneg fun (i : Fin (Fintype.card n)) _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
      LinearMap.coe_toContinuousLinearMap,
      ENNReal.ofReal_rpow_of_nonneg (A.toEuclideanLin.singularValues_nonneg i) hp0.le]

/-- Canonical linear embedding of matrices into the finite-dimensional Schatten carrier. -/
def schattenSpaceOfMatrix (p : ℝ) (hp : 1 ≤ p) :
    Matrix m n 𝕜 →ₗ[𝕜] SchattenSpace 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) p hp where
  toFun A := ⟨A.toEuclideanLin.toContinuousLinearMap, by
    rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, schatten_gauge_toEuclideanLin]
    exact ENNReal.ofReal_lt_top⟩
  map_add' A B := by ext x; simp [map_add]
  map_smul' c A := by ext x; simp [map_smul]

@[simp, grind =] theorem toContinuousLinearMap_schattenSpaceOfMatrix (p : ℝ) (hp : 1 ≤ p)
    (A : Matrix m n 𝕜) :
    (schattenSpaceOfMatrix p hp A).toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap := (rfl)

theorem norm_schattenSpaceOfMatrix (p : ℝ) (hp : 1 ≤ p) (A : Matrix m n 𝕜) :
    ‖schattenSpaceOfMatrix p hp A‖ = Matrix.schattenNorm p A := by
  rw [SchattenSpace.norm_def, toContinuousLinearMap_schattenSpaceOfMatrix,
    schatten_gauge_toEuclideanLin, ENNReal.toReal_ofReal (Matrix.schattenNorm_nonneg p A)]

theorem norm_schattenSpaceOfMatrix_eq_tauCeti_schatten {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A : Matrix m n 𝕜) :
    ‖schattenSpaceOfMatrix p.toReal
        (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)) A‖ =
      UnitarilyInvariantSeminorm.schatten 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) p
        A.toEuclideanLin := by
  rw [norm_schattenSpaceOfMatrix, Matrix.schattenNorm_eq_tauCeti_schatten hp A]

end MatrixBridge

/-! ### Section 2: Schatten Trace Pairing, Cyclic Traciality, and Norming Witnesses -/

section TraceDuality
variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Schatten–Hölder trace-class pairing:** `A† ∘L B` is trace-class for `A ∈ S^q`, `B ∈ S^p`. -/
theorem adjoint_comp_mem_traceClass_of_holder {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) {A B : H →L[𝕜] H} (hA : IsSchatten q hq A) (hB : IsSchatten p hp B) :
    (adjoint A).comp B ∈ ((traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  rw [← schatten_one]
  exact comp_mem_finiteSubmodule_schatten (p := q) (q := p) (r := 1) hq hp le_rfl (by linarith)
    (adjoint_mem_schatten hA) hB

/-- **Schatten–Hölder trace pairing bound:** `‖tr(A† B)‖ ≤ ‖A‖_{S^q} * ‖B‖_{S^p}`. -/
theorem norm_operatorTrace_adjoint_comp_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) {A B : H →L[𝕜] H} (hA : IsSchatten q hq A) (hB : IsSchatten p hp B) :
    ‖((adjoint A).comp B).operatorTrace‖ ≤
      ((schatten 𝕜 q hq).gauge A).toReal * ((schatten 𝕜 p hp).gauge B).toReal := by
  refine (ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm
    (adjoint_comp_mem_traceClass_of_holder hp hq hpq hA hB)).trans ?_
  rw [← gauge_traceClass, ← schatten_one, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono
    (ENNReal.mul_ne_top (gauge_lt_top_of_mem hA).ne (gauge_lt_top_of_mem hB).ne) ?_
  simpa [gauge_schatten_adjoint] using
    gauge_schatten_comp_le hq hp le_rfl (by linarith) (adjoint A) B

/-- Carrier form of the Schatten–Hölder trace pairing bound. -/
theorem SchattenEnd.norm_operatorTrace_adjoint_comp_le {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (A : SchattenEnd 𝕜 H q hq) (B : SchattenEnd 𝕜 H p hp) :
    ‖((adjoint A.toContinuousLinearMap).comp B.toContinuousLinearMap).operatorTrace‖ ≤ ‖A‖ * ‖B‖ :=
  by rw [SchattenSpace.norm_def, SchattenSpace.norm_def]
     exact TauCeti.norm_operatorTrace_adjoint_comp_le hp hq hpq
       A.mem_finiteSubmodule B.mem_finiteSubmodule

/-- **Endpoint `S^1`–`B(H)` trace pairing bound:** `‖tr(A† B)‖ ≤ ‖A‖ * ‖B‖_{S^1}`. -/
theorem norm_operatorTrace_adjoint_comp_le_opNorm_mul (A : H →L[𝕜] H) {B : H →L[𝕜] H}
    (hB : IsSchatten 1 le_rfl B) :
    ‖((adjoint A).comp B).operatorTrace‖ ≤ ‖A‖ * ((schatten 𝕜 1 le_rfl).gauge B).toReal := by
  have hB1 : B ∈ ((traceClass 𝕜).operatorGauge H H).finiteSubmodule := by rwa [← schatten_one]
  refine (ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm
    (comp_left_mem_finiteSubmodule (adjoint A) hB1)).trans ?_
  rw [← gauge_traceClass, ← toReal_eNorm, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top (gauge_lt_top_of_mem hB).ne) ?_
  calc (traceClass 𝕜).gauge ((adjoint A).comp B)
      ≤ ‖adjoint A‖ₑ * (traceClass 𝕜).gauge B := (traceClass 𝕜).gauge_comp_left_le _ _
    _ = ‖A‖ₑ * (schatten 𝕜 1 le_rfl).gauge B := by
        rw [← ofReal_norm, LinearIsometryEquiv.norm_map, ofReal_norm, ← schatten_one]

private lemma operatorTrace_sub_of_mem_traceClass {S T : H →L[𝕜] H}
    (hS : S ∈ ((traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hT : T ∈ ((traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (S - T).operatorTrace = S.operatorTrace - T.operatorTrace := by
  have h := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (Submodule.sub_mem _ hS hT) hT
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

/-- **Schatten–Hölder cyclic traciality:** `tr(S ∘L T) = tr(T ∘L S)` for `S ∈ S^p`, `T ∈ S^q`. -/
theorem operatorTrace_comp_comm_of_holder {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) {S T : H →L[𝕜] H} (hS : IsSchatten p hp S) (hT : IsSchatten q hq T) :
    (S.comp T).operatorTrace = (T.comp S).operatorTrace := by
  let S' : SchattenEnd 𝕜 H p hp := ⟨S, hS⟩; let T' : SchattenEnd 𝕜 H q hq := ⟨T, hT⟩
  have hST_tc := adjoint_adjoint S ▸
    adjoint_comp_mem_traceClass_of_holder hq hp (by linarith) (adjoint_mem_schatten hS) hT
  have hTS_tc := adjoint_adjoint T ▸
    adjoint_comp_mem_traceClass_of_holder hp hq hpq (adjoint_mem_schatten hT) hS
  have hbound : ∀ ε > 0, ‖(S.comp T).operatorTrace - (T.comp S).operatorTrace‖ ≤ ε := fun ε hε ↦ by
    set δ : ℝ := ε / (2 * (‖T'‖ + 1))
    obtain ⟨R', hR'_fin, hR'_lt⟩ := S'.exists_finiteRank_norm_sub_lt (by positivity : 0 < δ)
    set R : H →L[𝕜] H := R'.toContinuousLinearMap
    have hR_nuc : R.nuclearENorm < ∞ := by
      have h1 := gauge_lt_top_of_mem (mem_schatten_of_finiteRank 1 le_rfl hR'_fin)
      rwa [schatten_one, gauge_traceClass] at h1
    have hD : IsSchatten p hp (S - R) := Submodule.sub_mem _ hS R'.mem_finiteSubmodule
    have hsub1 := ContinuousLinearMap.sub_comp S R T ▸ operatorTrace_sub_of_mem_traceClass hST_tc
      (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hR_nuc T)
    have hsub2 := ContinuousLinearMap.comp_sub T S R ▸ operatorTrace_sub_of_mem_traceClass hTS_tc
      (ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hR_nuc T)
    have hnorm1 : ‖((S - R).comp T).operatorTrace‖ ≤ ‖S' - R'‖ * ‖T'‖ := by
      have h := norm_operatorTrace_adjoint_comp_le hq hp (by linarith) (adjoint_mem_schatten hD) hT
      rw [adjoint_adjoint, gauge_schatten_adjoint] at h
      rwa [SchattenSpace.norm_def, SchattenSpace.norm_def,
        OperatorGauge.Carrier.toContinuousLinearMap_sub]
    have hnorm2 : ‖(T.comp (S - R)).operatorTrace‖ ≤ ‖T'‖ * ‖S' - R'‖ := by
      have h := norm_operatorTrace_adjoint_comp_le hp hq hpq (adjoint_mem_schatten hT) hD
      rw [adjoint_adjoint, gauge_schatten_adjoint] at h
      rwa [SchattenSpace.norm_def, SchattenSpace.norm_def,
        OperatorGauge.Carrier.toContinuousLinearMap_sub]
    have hdiff : (S.comp T).operatorTrace - (T.comp S).operatorTrace =
        ((S - R).comp T).operatorTrace - (T.comp (S - R)).operatorTrace := by
      rw [hsub1, hsub2, (operatorTrace_comp_comm hR_nuc T).symm]; ring
    calc ‖(S.comp T).operatorTrace - (T.comp S).operatorTrace‖
        ≤ ‖((S - R).comp T).operatorTrace‖ + ‖(T.comp (S - R)).operatorTrace‖ :=
          hdiff ▸ norm_sub_le _ _
      _ ≤ 2 * (‖T'‖ + 1) * δ := by nlinarith [norm_nonneg (S' - R'), norm_nonneg T', hR'_lt.le]
      _ = ε := by dsimp only [δ]; field_simp [show (‖T'‖ + 1 : ℝ) ≠ 0 by positivity]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by linarith [hbound ε hε]) (norm_nonneg _)))

end TraceDuality

section NormingWitness
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma clm_sum_comp {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) (g : H →L[ℂ] H) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by ext x; simp

omit [CompleteSpace H] in
private lemma clm_comp_sum {ι : Type*} (s : Finset ι) (g : H →L[ℂ] H) (f : ι → H →L[ℂ] H) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := by ext x; simp

private lemma adjoint_rankOne_comp_rankOne {e₁ e₂ f₁ f₂ : H} :
    (adjoint (rankOne ℂ f₁ e₁)).comp (rankOne ℂ f₂ e₂) = ⟪f₁, f₂⟫_ℂ • rankOne ℂ e₁ e₂ := by
  ext x; simp only [comp_apply, smul_apply, rankOne_apply]; refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right, rankOne_apply, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_smul_right, ← inner_conj_symm e₁ y, Complex.conj_conj]; ring

/-- **Exact finite-rank norming witness for Schatten duality:** for `p.HolderConjugate q` and
finite-rank `B`, there exists finite-rank `A` with `‖A‖_{S^q} ≤ 1` and `tr(A† B) = ‖B‖_{S^p}`. -/
theorem exists_finiteRank_norming_schatten {p q : ℝ} (hpq : p.HolderConjugate q)
    {B : H →L[ℂ] H} (hB : Module.Finite ℂ (LinearMap.range (B : H →ₗ[ℂ] H))) :
    ∃ A : H →L[ℂ] H, Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H)) ∧
      ((schatten ℂ q hpq.symm.lt.le).gauge A).toReal ≤ 1 ∧
      ((adjoint A).comp B).operatorTrace = (((schatten ℂ p hpq.lt.le).gauge B).toReal : ℂ) := by
  classical
  have hp : 1 ≤ p := hpq.lt.le; have hq : 1 ≤ q := hpq.symm.lt.le
  rcases eq_or_ne B 0 with rfl | hB_ne
  · refine ⟨0,
      by rw [show LinearMap.range ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H) = ⊥ by simp]; infer_instance,
      by rw [← operatorGauge_apply, OperatorGauge.map_zero]; simp,
      by rw [← operatorGauge_apply, OperatorGauge.map_zero]; simp⟩
  have hBc : IsCompactOperator B :=
    LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hB)
  obtain ⟨ι, e, f, σ, -, he, hf, hσ_pos, -, hsum, -⟩ := hBc.exists_orthonormal_hasSum_rankOne
  have hfin_ι : Finite ι := by
    let f' : ι → LinearMap.range (B : H →ₗ[ℂ] H) := fun i ↦
      ⟨f i, ⟨((σ i)⁻¹ : ℂ) • e i, by
        have hBe : B (e i) = (σ i : ℂ) • f i :=
          (hsum.mapL (ContinuousLinearMap.apply ℂ H (e i))).unique
            ((hasSum_ite_eq i ((σ i : ℂ) • f i)).congr_fun fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 j]
              · simp [hji, rankOne_apply, he.2 hji])
        change B (((σ i)⁻¹ : ℂ) • e i) = f i; rw [map_smul, hBe, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ_pos i).ne'), one_smul]⟩⟩
    exact (LinearIndependent.of_comp (v := f') (LinearMap.range (B : H →ₗ[ℂ] H)).subtype
      hf.linearIndependent).finite
  cases nonempty_fintype ι
  have hB_eq : B = ∑ i : ι, (σ i : ℂ) • rankOne ℂ (f i) (e i) := hsum.unique (hasSum_fintype _)
  set S : ℝ := ∑ i : ι, σ i ^ p; set s : ℝ := S ^ (1 / p)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hσ_pos i).le p
  have hB_norm : ((schatten ℂ p hp).gauge B).toReal = s := by
    rw [hB_eq, toReal_gauge_schatten_sum_rankOne_nonneg p hp he hf (fun i ↦ (hσ_pos i).le)]
  have hs_pos : 0 < s := by
    rw [← hB_norm]; refine ENNReal.toReal_pos (fun h0 ↦ ?_)
      (gauge_lt_top_of_mem (mem_schatten_of_finiteRank p hp hB)).ne
    rw [← operatorGauge_apply] at h0
    exact hB_ne (((schatten ℂ p hp).operatorGauge H H).map_eq_zero_iff.1 h0)
  have hs_pow : s ^ p = S := by
    dsimp only [s]; rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
  set c : ι → ℝ := fun i ↦ σ i ^ (p - 1) / s ^ (p - 1)
  let A : H →L[ℂ] H := ∑ i : ι, (c i : ℂ) • rankOne ℂ (f i) (e i)
  have hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H)) := by
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range f)) ?_
    rintro _ ⟨x, rfl⟩
    simp only [A, ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      rankOne_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hA_gauge : ((schatten ℂ q hq).gauge A).toReal = 1 := by
    dsimp only [A]
    rw [toReal_gauge_schatten_sum_rankOne_nonneg q hq he hf (c := c) fun i ↦
      div_nonneg (Real.rpow_nonneg (hσ_pos i).le _) (Real.rpow_nonneg hs_pos.le _)]
    simp_rw [show ∀ i : ι, c i ^ q = σ i ^ p / s ^ p from fun i ↦ by
      dsimp only [c]
      rw [Real.div_rpow (Real.rpow_nonneg (hσ_pos i).le _) (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul (hσ_pos i).le, ← Real.rpow_mul hs_pos.le, hpq.sub_one_mul_conj]]
    rw [← Finset.sum_div, hs_pow, div_self (hs_pow ▸ Real.rpow_pos_of_pos hs_pos p).ne',
      Real.one_rpow]
  have htr : ((adjoint A).comp B).operatorTrace = (s : ℂ) := by
    have hprod : (adjoint A).comp B = ∑ i : ι, ((c i * σ i : ℝ) : ℂ) • rankOne ℂ (e i) (e i) := by
      rw [hB_eq]; dsimp only [A]; rw [map_sum, clm_sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [clm_comp_sum, Finset.sum_eq_single i]
      · rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          adjoint_rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, hf.1 i, RCLike.ofReal_one,
          one_pow, one_smul, smul_smul, Complex.ofReal_mul]
      · intro j _ hji; rw [map_smulₛₗ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          adjoint_rankOne_comp_rankOne, hf.2 hji.symm, zero_smul, smul_zero, smul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hprod, operatorTrace_finset_sum]
    · rw [show (∑ i : ι, (((c i * σ i : ℝ) : ℂ) • rankOne ℂ (e i) (e i)).operatorTrace) =
          ((∑ i : ι, c i * σ i : ℝ) : ℂ) by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne,
          inner_self_eq_norm_sq_to_K, he.1 i]; simp]
      congr 1; simp_rw [show ∀ i : ι, c i * σ i = σ i ^ p / s ^ (p - 1) from fun i ↦ by
        dsimp only [c]; rw [div_mul_eq_mul_div, ← Real.rpow_add_one (hσ_pos i).ne', sub_add_cancel]]
      rw [← Finset.sum_div]; change S / s ^ (p - 1) = s
      rw [← hs_pow, ← Real.rpow_sub hs_pos, sub_sub_cancel, Real.rpow_one]
    · intro i _; exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass (e i) (e i))) _
  exact ⟨A, hA_fin, hA_gauge.le, by rw [htr, hB_norm]⟩

end NormingWitness

/-! ### Section 3: Hilbert–Schmidt Quartic Product and Cyclic Trace Pairings -/

section HilbertSchmidtQuartic
variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- An operator belongs to the Schatten `2` ideal if and only if it is Hilbert–Schmidt. -/
theorem mem_schatten_two_iff_isHilbertSchmidt (T : E →L[𝕜] F) :
    IsSchatten 2 one_le_two T ↔ T.IsHilbertSchmidt := by
  rw [IsSchatten, schatten_two, mem_finiteSubmodule_hilbertSchmidt_iff T
    (exists_hilbertBasis 𝕜 E).choose_spec.choose, ContinuousLinearMap.isHilbertSchmidt_iff]

/-- On `SchattenSpace 𝕜 E F 2 one_le_two`, the carrier norm equals `hilbertSchmidtNorm`. -/
theorem SchattenSpace.norm_two_eq_hilbertSchmidtNorm (A : SchattenSpace 𝕜 E F 2 one_le_two) :
    ‖A‖ = A.toContinuousLinearMap.hilbertSchmidtNorm := by
  rw [SchattenSpace.norm_def]
  exact (congrArg (fun Φ : OperatorIdealFamily.{u, v, w} 𝕜 ↦
    (Φ.gauge A.toContinuousLinearMap).toReal) (schatten_two (𝕜 := 𝕜))).trans
    (toReal_gauge_hilbertSchmidt A.toContinuousLinearMap)

/-- The squared Hilbert–Schmidt norm equals the real part of `tr(A† A)`. -/
theorem SchattenEnd.norm_two_sq_eq_re_operatorTrace (A : SchattenEnd 𝕜 H 2 one_le_two) :
    ‖A‖ ^ 2 = RCLike.re ((adjoint A.toContinuousLinearMap).comp
      A.toContinuousLinearMap).operatorTrace := by
  rw [SchattenSpace.norm_two_eq_hilbertSchmidtNorm, operatorTrace_adjoint_comp,
    hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- **Unconditional Gram Schatten scaling law:** `‖A† A‖_{S^p} = ‖A‖_{S^{2p}}^2` in `ℝ≥0∞`. -/
theorem gauge_schatten_adjoint_comp_self (p : ℝ) (hp : 1 ≤ p) (A : E →L[𝕜] F) :
    (schatten 𝕜 p hp).gauge ((adjoint A).comp A) =
      ((schatten 𝕜 (2 * p) (by linarith)).gauge A) ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have h2p : 1 ≤ 2 * p := by linarith
  by_cases hcomp : IsCompactOperator ((adjoint A).comp A)
  · obtain ⟨s, b, ν, hb, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hcomp
      (fun x y ↦ by simp [adjoint_inner_left, adjoint_inner_right] :
        (((adjoint A).comp A : E →L[𝕜] E) : E →ₗ[𝕜] E).IsSymmetric)
    have hGram_b (i : s) : ((adjoint A).comp A) (b i) = ν i • b i := by
      rw [hb]; exact Module.End.mem_eigenspace_iff.mp (hev i).1
    have hnorm_eq (i : s) : ‖((adjoint A).comp A) (b i)‖ = ‖A (b i)‖ ^ 2 := by
      have hν : ν i = ((‖A (b i)‖ ^ 2 : ℝ) : 𝕜) := by
        have h1 : ⟪b i, ((adjoint A).comp A) (b i)⟫_𝕜 = ν i := by
          rw [hGram_b i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
        rw [← h1, comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      rw [hGram_b i, norm_smul, b.orthonormal.1 i, mul_one, hν, RCLike.norm_ofReal,
        abs_of_nonneg (sq_nonneg _)]
    have hG_null := b.orthonormal.tendsto_norm_apply_cofinite hcomp
    have hA_null : Tendsto (fun i : s ↦ ‖A (b i)‖) cofinite (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hG_null.congr hnorm_eq)
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun i ↦ by rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
    rw [gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero p hp b (fun i j hij ↦ by
        dsimp only; rw [hGram_b, hGram_b, inner_smul_left, inner_smul_right, b.orthonormal.2 hij,
          mul_zero, mul_zero]) hG_null,
      gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero (2 * p) h2p b (fun i j hij ↦ by
        dsimp only; rw [← adjoint_inner_right, ← comp_apply, hGram_b j, inner_smul_right,
          b.orthonormal.2 hij, mul_zero]) hA_null,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show 1 / (2 * p) * ((2 : ℕ) : ℝ) = 1 / p by push_cast; field_simp [hp0.ne']]
    congr 1; exact tsum_congr fun i ↦ by
      rw [← ofReal_norm, hnorm_eq i, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_cast
  · rw [show (schatten 𝕜 p hp).gauge ((adjoint A).comp A) = ∞ by
          by_contra h; exact hcomp (isCompactOperator_of_gauge_schatten_lt_top hp
            (lt_top_iff_ne_top.2 h)),
        show (schatten 𝕜 (2 * p) h2p).gauge A = ∞ by
          by_contra h; exact hcomp ((isCompactOperator_of_gauge_schatten_lt_top h2p
            (lt_top_iff_ne_top.2 h)).clm_comp (adjoint A)), ENNReal.top_pow two_ne_zero]

/-- `A ∈ S^4` if and only if `A† ∘L A` is Hilbert–Schmidt. -/
theorem mem_schatten_four_iff_adjoint_comp_self_hs (A : E →L[𝕜] F) :
    IsSchatten 4 (by norm_num) A ↔ ((adjoint A).comp A).IsHilbertSchmidt := by
  rw [← mem_schatten_two_iff_isHilbertSchmidt, IsSchatten, IsSchatten,
    OperatorGauge.mem_finiteSubmodule, OperatorGauge.mem_finiteSubmodule,
    operatorGauge_apply, operatorGauge_apply,
    show (schatten 𝕜 2 one_le_two).gauge ((adjoint A).comp A) =
      ((schatten 𝕜 4 (by norm_num)).gauge A) ^ 2 by
      simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
        gauge_schatten_adjoint_comp_self 2 one_le_two A]
  simp [lt_top_iff_ne_top, ENNReal.pow_eq_top_iff]

/-- For every `A : E →L[𝕜] F`, `‖A‖_{S^4}^2 = ‖A† A‖_{S^2}`. -/
theorem norm_schatten_four_sq_eq_hilbertSchmidtNorm_adjoint_comp_self (A : E →L[𝕜] F) :
    ((schatten 𝕜 4 (by norm_num)).gauge A).toReal ^ 2 =
      ((adjoint A).comp A).hilbertSchmidtNorm := by
  rw [← toReal_gauge_hilbertSchmidt, ← schatten_two, ← ENNReal.toReal_pow]; congr 1
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
    (gauge_schatten_adjoint_comp_self 2 one_le_two A).symm

/-- For every `A : E →L[𝕜] F`, `‖A‖_{S^4}^4 = ‖A† A‖_{S^2}^2`. -/
theorem norm_schatten_four_pow_four_eq_hilbertSchmidtNorm_sq (A : E →L[𝕜] F) :
    ((schatten 𝕜 4 (by norm_num)).gauge A).toReal ^ 4 =
      ((adjoint A).comp A).hilbertSchmidtNorm ^ 2 := by
  rw [← norm_schatten_four_sq_eq_hilbertSchmidtNorm_adjoint_comp_self]; ring

/-- If `A, B ∈ S^4(H)`, then `A ∘L B†` is Hilbert–Schmidt. -/
theorem comp_adjoint_isHilbertSchmidt_of_mem_schatten_four {A B : H →L[𝕜] H}
    (hA : IsSchatten 4 (by norm_num) A) (hB : IsSchatten 4 (by norm_num) B) :
    (A.comp (adjoint B)).IsHilbertSchmidt :=
  (mem_schatten_two_iff_isHilbertSchmidt _).1 <|
    comp_mem_finiteSubmodule_schatten (p := 4) (q := 4) (r := 2) (by norm_num) (by norm_num)
      one_le_two (by norm_num) hA (adjoint_mem_schatten hB)

/-- **The `S^4`–`S^2` quartic Hilbert–Schmidt product identity:**
`‖A B†‖_{S^2}^2 = tr(A† A B† B)`. -/
theorem hilbertSchmidtNorm_comp_adjoint_sq_eq_operatorTrace {A B : H →L[𝕜] H}
    (hA : IsSchatten 4 (by norm_num) A) (hB : IsSchatten 4 (by norm_num) B) :
    (((A.comp (adjoint B)).hilbertSchmidtNorm ^ 2 : ℝ) : 𝕜) =
      (((adjoint A).comp A).comp ((adjoint B).comp B)).operatorTrace := by
  have h43 : (1 : ℝ) ≤ 4 / 3 := by norm_num
  have hAAB := comp_mem_finiteSubmodule_schatten (p := 2) (q := 4) (r := 4 / 3) one_le_two
    (by norm_num) h43 (by norm_num) ((mem_schatten_two_iff_isHilbertSchmidt _).2
      ((mem_schatten_four_iff_adjoint_comp_self_hs A).1 hA)) (adjoint_mem_schatten hB)
  calc (((A.comp (adjoint B)).hilbertSchmidtNorm ^ 2 : ℝ) : 𝕜)
      = ((adjoint (A.comp (adjoint B))).comp (A.comp (adjoint B))).operatorTrace := by
        rw [RCLike.ofReal_pow, operatorTrace_adjoint_comp,
          hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
    _ = (B.comp (((adjoint A).comp A).comp (adjoint B))).operatorTrace := by
        rw [adjoint_comp, adjoint_adjoint, comp_assoc, comp_assoc]
    _ = ((((adjoint A).comp A).comp (adjoint B)).comp B).operatorTrace :=
        operatorTrace_comp_comm_of_holder (p := 4) (q := 4 / 3) (by norm_num) h43 (by norm_num)
          hB hAAB
    _ = (((adjoint A).comp A).comp ((adjoint B).comp B)).operatorTrace := by rw [comp_assoc]

/-- Real-part form of the `S^4`–`S^2` quartic Hilbert–Schmidt product identity. -/
theorem hilbertSchmidtNorm_comp_adjoint_sq_eq_re_operatorTrace {A B : H →L[𝕜] H}
    (hA : IsSchatten 4 (by norm_num) A) (hB : IsSchatten 4 (by norm_num) B) :
    (A.comp (adjoint B)).hilbertSchmidtNorm ^ 2 =
      RCLike.re ((((adjoint A).comp A).comp ((adjoint B).comp B)).operatorTrace) := by
  rw [← hilbertSchmidtNorm_comp_adjoint_sq_eq_operatorTrace hA hB, RCLike.ofReal_re]

/-- **Column quartic cyclic trace pairing:**
`‖tr(G₁† G₂ G₃† G₄)‖ ≤ ‖G₁ G₄†‖_{S^2} * ‖G₂ G₃†‖_{S^2}`. -/
theorem norm_operatorTrace_quartic_le_column {G₁ G₂ G₃ G₄ : H →L[𝕜] H}
    (h1 : IsSchatten 4 (by norm_num) G₁) (h2 : IsSchatten 4 (by norm_num) G₂)
    (h3 : IsSchatten 4 (by norm_num) G₃) (h4 : IsSchatten 4 (by norm_num) G₄) :
    ‖((((adjoint G₁).comp G₂).comp (adjoint G₃)).comp G₄).operatorTrace‖ ≤
      (G₁.comp (adjoint G₄)).hilbertSchmidtNorm * (G₂.comp (adjoint G₃)).hilbertSchmidtNorm := by
  have h43 : (1 : ℝ) ≤ 4 / 3 := by norm_num
  have h23 := comp_adjoint_isHilbertSchmidt_of_mem_schatten_four h2 h3
  have h14 := comp_adjoint_isHilbertSchmidt_of_mem_schatten_four h1 h4
  have h234 := comp_mem_finiteSubmodule_schatten (p := 2) (q := 4) (r := 4 / 3) one_le_two
    (by norm_num) h43 (by norm_num) ((mem_schatten_two_iff_isHilbertSchmidt _).2 h23) h4
  have htr : ((((adjoint G₁).comp G₂).comp (adjoint G₃)).comp G₄).operatorTrace =
      hilbertSchmidtInner (G₁.comp (adjoint G₄)) (G₂.comp (adjoint G₃)) :=
    calc ((((adjoint G₁).comp G₂).comp (adjoint G₃)).comp G₄).operatorTrace
        = ((adjoint G₁).comp ((G₂.comp (adjoint G₃)).comp G₄)).operatorTrace := by simp [comp_assoc]
      _ = (((G₂.comp (adjoint G₃)).comp G₄).comp (adjoint G₁)).operatorTrace :=
          operatorTrace_comp_comm_of_holder (p := 4) (q := 4 / 3) (by norm_num) h43 (by norm_num)
            (adjoint_mem_schatten h1) h234
      _ = ((G₂.comp (adjoint G₃)).comp (adjoint (G₁.comp (adjoint G₄)))).operatorTrace := by
          rw [adjoint_comp, adjoint_adjoint, comp_assoc]
      _ = ((adjoint (G₁.comp (adjoint G₄))).comp (G₂.comp (adjoint G₃))).operatorTrace :=
          h23.operatorTrace_comp_comm h14.adjoint
      _ = _ := operatorTrace_adjoint_comp _ _
  rw [htr]; exact norm_hilbertSchmidtInner_le h14 h23

/-- **Row quartic trace pairing:** `‖tr(G₁† G₂ G₃† G₄)‖ ≤ ‖G₁† G₂‖_{S^2} * ‖G₃† G₄‖_{S^2}`. -/
theorem norm_operatorTrace_quartic_le_row {G₁ G₂ G₃ G₄ : H →L[𝕜] H}
    (h1 : IsSchatten 4 (by norm_num) G₁) (h2 : IsSchatten 4 (by norm_num) G₂)
    (h3 : IsSchatten 4 (by norm_num) G₃) (h4 : IsSchatten 4 (by norm_num) G₄) :
    ‖((((adjoint G₁).comp G₂).comp (adjoint G₃)).comp G₄).operatorTrace‖ ≤
      ((adjoint G₁).comp G₂).hilbertSchmidtNorm * ((adjoint G₃).comp G₄).hilbertSchmidtNorm := by
  have h12 := comp_mem_finiteSubmodule_schatten (p := 4) (q := 4) (r := 2) (by norm_num)
    (by norm_num) one_le_two (by norm_num) (adjoint_mem_schatten h1) h2
  have h34 := comp_mem_finiteSubmodule_schatten (p := 4) (q := 4) (r := 2) (by norm_num)
    (by norm_num) one_le_two (by norm_num) (adjoint_mem_schatten h3) h4
  have h := norm_operatorTrace_adjoint_comp_le one_le_two one_le_two (by norm_num)
    (adjoint_mem_schatten h12) h34
  rw [adjoint_adjoint, ← comp_assoc, gauge_schatten_adjoint] at h
  simpa [schatten_two, toReal_gauge_hilbertSchmidt] using h

end HilbertSchmidtQuartic

/-! ### Section 4: Discrete & Integral Row/Column Square Functions and Spectral Factorization -/

section SquareFunctions
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The discrete **column square function** `C_A = (∑ i, (A i)† ∘L A i)^{1/2}`. -/
def colSquare {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt (∑ i, (adjoint (A i)).comp (A i))

theorem colSquare_def {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) :
    colSquare A = CFC.sqrt (∑ i, (adjoint (A i)).comp (A i)) := (rfl)

/-- The discrete **row square function** `R_A = (∑ i, A i ∘L (A i)†)^{1/2}`. -/
def rowSquare {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt (∑ i, (A i).comp (adjoint (A i)))

theorem rowSquare_def {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) :
    rowSquare A = CFC.sqrt (∑ i, (A i).comp (adjoint (A i))) := (rfl)

theorem rowSquare_eq_colSquare_adjoint {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) :
    rowSquare A = colSquare (fun i ↦ adjoint (A i)) := by simp [rowSquare_def, colSquare_def]

theorem colSquare_nonneg {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) : 0 ≤ colSquare A :=
  CFC.sqrt_nonneg _

theorem rowSquare_nonneg {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) : 0 ≤ rowSquare A :=
  CFC.sqrt_nonneg _

@[simp] theorem adjoint_colSquare {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) :
    adjoint (colSquare A) = colSquare A :=
  (nonneg_iff_isPositive.1 (colSquare_nonneg A)).isSelfAdjoint.adjoint_eq

@[simp] theorem adjoint_rowSquare {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) :
    adjoint (rowSquare A) = rowSquare A := by rw [rowSquare_eq_colSquare_adjoint, adjoint_colSquare]

/-- Squaring `colSquare A` recovers `∑ i, (A i)† ∘L A i`. -/
theorem colSquare_comp_colSquare {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) :
    (colSquare A).comp (colSquare A) = ∑ i, (adjoint (A i)).comp (A i) :=
  CFC.sqrt_mul_sqrt_self _ (Finset.sum_nonneg fun _ _ ↦
    nonneg_iff_isPositive.2 (ContinuousLinearMap.isPositive_adjoint_comp_self _))

/-- Squaring `rowSquare A` recovers `∑ i, A i ∘L (A i)†`. -/
theorem rowSquare_comp_rowSquare {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) :
    (rowSquare A).comp (rowSquare A) = ∑ i, (A i).comp (adjoint (A i)) := by
  simpa [rowSquare_eq_colSquare_adjoint] using colSquare_comp_colSquare (fun i ↦ adjoint (A i))

/-- **Discrete column quartic energy identity:**
`‖colSquare A‖_{S^4}^4 = ‖∑ i, (A i)† A i‖_{S^2}^2 = ∑ i, ∑ j, ‖A i (A j)†‖_{S^2}^2`. -/
theorem norm_colSquare_schatten_four_pow_four {ι : Type*} [Fintype ι] {A : ι → H →L[ℂ] H}
    (hA : ∀ i, IsSchatten 4 (by norm_num) (A i)) :
    ((schatten ℂ 4 (by norm_num)).gauge (colSquare A)).toReal ^ 4 =
      (∑ i, (adjoint (A i)).comp (A i)).hilbertSchmidtNorm ^ 2 ∧
    (∑ i, (adjoint (A i)).comp (A i)).hilbertSchmidtNorm ^ 2 =
      ∑ i, ∑ j, ((A i).comp (adjoint (A j))).hilbertSchmidtNorm ^ 2 := by
  set S : H →L[ℂ] H := ∑ i, (adjoint (A i)).comp (A i)
  refine ⟨by rw [norm_schatten_four_pow_four_eq_hilbertSchmidtNorm_sq, adjoint_colSquare,
      colSquare_comp_colSquare], ?_⟩
  have hS_hs (i : ι) := (mem_schatten_four_iff_adjoint_comp_self_hs (A i)).1 (hA i)
  have hC : ((S.hilbertSchmidtNorm ^ 2 : ℝ) : ℂ) =
      ((∑ i, ∑ j, ((A i).comp (adjoint (A j))).hilbertSchmidtNorm ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, show (S.hilbertSchmidtNorm : ℂ) ^ 2 = hilbertSchmidtInner S S from
        (hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm S).symm, ← operatorTrace_adjoint_comp,
      show adjoint S = S by dsimp [S]; rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp,
      show S.comp S = ∑ i : ι, ∑ j : ι, ((adjoint (A i)).comp (A i)).comp
          ((adjoint (A j)).comp (A j)) by
        dsimp [S]; rw [clm_sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ clm_comp_sum _ _ _,
      operatorTrace_finset_sum]
    · rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [operatorTrace_finset_sum, Complex.ofReal_sum]
      · exact Finset.sum_congr rfl fun j _ ↦
          (hilbertSchmidtNorm_comp_adjoint_sq_eq_operatorTrace (hA i) (hA j)).symm
      · intro j _; exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
          ((hS_hs i).comp_mem_traceClass (hS_hs j)) _
    · intro i _; exact ContinuousLinearMap.HasSummableDiagonalTrace.finset_sum fun j _ ↦
        ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
          ((hS_hs i).comp_mem_traceClass (hS_hs j)) _
  exact_mod_cast hC

/-- **Discrete row quartic energy identity:**
`‖rowSquare A‖_{S^4}^4 = ‖∑ i, A i (A i)†‖_{S^2}^2 = ∑ i, ∑ j, ‖(A i)† A j‖_{S^2}^2`. -/
theorem norm_rowSquare_schatten_four_pow_four {ι : Type*} [Fintype ι] {A : ι → H →L[ℂ] H}
    (hA : ∀ i, IsSchatten 4 (by norm_num) (A i)) :
    ((schatten ℂ 4 (by norm_num)).gauge (rowSquare A)).toReal ^ 4 =
      (∑ i, (A i).comp (adjoint (A i))).hilbertSchmidtNorm ^ 2 ∧
    (∑ i, (A i).comp (adjoint (A i))).hilbertSchmidtNorm ^ 2 =
      ∑ i, ∑ j, ((adjoint (A i)).comp (A j)).hilbertSchmidtNorm ^ 2 := by
  simpa [rowSquare_eq_colSquare_adjoint] using norm_colSquare_schatten_four_pow_four
    (A := fun i ↦ adjoint (A i)) (fun i ↦ adjoint_mem_schatten (hA i))

/-- The column Gram map `A ↦ A† ∘L A` from `S^4(H)` to `S^2(H)`. -/
def colGram (A : SchattenEnd ℂ H 4 (by norm_num)) : SchattenEnd ℂ H 2 one_le_two :=
  ⟨(adjoint A.toContinuousLinearMap).comp A.toContinuousLinearMap,
    (mem_schatten_two_iff_isHilbertSchmidt _).2
      ((mem_schatten_four_iff_adjoint_comp_self_hs _).1 A.mem_finiteSubmodule)⟩

@[simp, grind =] theorem toContinuousLinearMap_colGram (A : SchattenEnd ℂ H 4 (by norm_num)) :
    (colGram A).toContinuousLinearMap =
      (adjoint A.toContinuousLinearMap).comp A.toContinuousLinearMap := (rfl)

@[simp] theorem norm_colGram (A : SchattenEnd ℂ H 4 (by norm_num)) : ‖colGram A‖ = ‖A‖ ^ 2 := by
  rw [SchattenSpace.norm_two_eq_hilbertSchmidtNorm, toContinuousLinearMap_colGram,
    ← norm_schatten_four_sq_eq_hilbertSchmidtNorm_adjoint_comp_self, SchattenSpace.norm_def]

/-- The row Gram map `A ↦ A ∘L A†` from `S^4(H)` to `S^2(H)`. -/
def rowGram (A : SchattenEnd ℂ H 4 (by norm_num)) : SchattenEnd ℂ H 2 one_le_two :=
  colGram A.adjoint

@[simp, grind =] theorem toContinuousLinearMap_rowGram (A : SchattenEnd ℂ H 4 (by norm_num)) :
    (rowGram A).toContinuousLinearMap =
      A.toContinuousLinearMap.comp (adjoint A.toContinuousLinearMap) := by rw [rowGram]; simp

@[simp] theorem norm_rowGram (A : SchattenEnd ℂ H 4 (by norm_num)) : ‖rowGram A‖ = ‖A‖ ^ 2 := by
  rw [rowGram]; simp

/-- The integral **column square function** `C_G = (∫ G(ξ)† G(ξ) dμ(ξ))^{1/2}`. -/
def integralColSquare {α : Type*} [MeasurableSpace α] (G : α → H →L[ℂ] H) (μ : Measure α) :
    H →L[ℂ] H := CFC.sqrt (∫ ξ, (adjoint (G ξ)).comp (G ξ) ∂μ)

theorem integralColSquare_def {α : Type*} [MeasurableSpace α] (G : α → H →L[ℂ] H) (μ : Measure α) :
    integralColSquare G μ = CFC.sqrt (∫ ξ, (adjoint (G ξ)).comp (G ξ) ∂μ) := (rfl)

/-- The integral **row square function** `R_G = (∫ G(ξ) G(ξ)† dμ(ξ))^{1/2}`. -/
def integralRowSquare {α : Type*} [MeasurableSpace α] (G : α → H →L[ℂ] H) (μ : Measure α) :
    H →L[ℂ] H := CFC.sqrt (∫ ξ, (G ξ).comp (adjoint (G ξ)) ∂μ)

theorem integralRowSquare_def {α : Type*} [MeasurableSpace α] (G : α → H →L[ℂ] H) (μ : Measure α) :
    integralRowSquare G μ = CFC.sqrt (∫ ξ, (G ξ).comp (adjoint (G ξ)) ∂μ) := (rfl)

theorem integralRowSquare_eq_integralColSquare_adjoint {α : Type*} [MeasurableSpace α]
    (G : α → H →L[ℂ] H) (μ : Measure α) :
    integralRowSquare G μ = integralColSquare (fun ξ ↦ adjoint (G ξ)) μ := by
  simp [integralRowSquare_def, integralColSquare_def]

theorem integralColSquare_nonneg {α : Type*} [MeasurableSpace α] (G : α → H →L[ℂ] H)
    (μ : Measure α) : 0 ≤ integralColSquare G μ := CFC.sqrt_nonneg _

theorem integralRowSquare_nonneg {α : Type*} [MeasurableSpace α] (G : α → H →L[ℂ] H)
    (μ : Measure α) : 0 ≤ integralRowSquare G μ := CFC.sqrt_nonneg _

private def hsInnerRightCLM (S : SchattenEnd ℂ H 2 one_le_two) :
    SchattenEnd ℂ H 2 one_le_two →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun T := hilbertSchmidtInner S.toContinuousLinearMap T.toContinuousLinearMap
      map_add' T₁ T₂ := hilbertSchmidtInner_add_right
        ((mem_schatten_two_iff_isHilbertSchmidt _).1 S.mem_finiteSubmodule)
        ((mem_schatten_two_iff_isHilbertSchmidt _).1 T₁.mem_finiteSubmodule)
        ((mem_schatten_two_iff_isHilbertSchmidt _).1 T₂.mem_finiteSubmodule)
      map_smul' c T := by simp }
    ‖S‖ fun T ↦ by
      simpa [← SchattenSpace.norm_two_eq_hilbertSchmidtNorm] using norm_hilbertSchmidtInner_le
        ((mem_schatten_two_iff_isHilbertSchmidt _).1 S.mem_finiteSubmodule)
        ((mem_schatten_two_iff_isHilbertSchmidt _).1 T.mem_finiteSubmodule)

private lemma integral_adjoint_comp_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → H →L[ℂ] H} (hG : Integrable (fun ξ ↦ (adjoint (G ξ)).comp (G ξ)) μ) :
    0 ≤ ∫ ξ, (adjoint (G ξ)).comp (G ξ) ∂μ := by
  let L (u v : H) : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H u)
  rw [nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have hconj : (starRingEnd ℂ) (L x y (∫ ξ, (adjoint (G ξ)).comp (G ξ) ∂μ)) =
        L y x (∫ ξ, (adjoint (G ξ)).comp (G ξ) ∂μ) := by
      rw [← (L x y).integral_comp_comm hG, ← (L y x).integral_comp_comm hG]
      change Complex.conjCLE.toContinuousLinearMap (∫ ξ, L x y _ ∂μ) = _
      rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm ((L x y).integrable_comp hG)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
        simp [L, inner_conj_symm, adjoint_inner_right])
    change ⟪(∫ ξ, (adjoint (G ξ)).comp (G ξ) ∂μ) x, y⟫_ℂ =
      ⟪x, (∫ ξ, (adjoint (G ξ)).comp (G ξ) ∂μ) y⟫_ℂ
    rw [← inner_conj_symm]; simpa [L] using hconj
  · have hrew : ∀ ξ, L x x ((adjoint (G ξ)).comp (G ξ)) = ((‖G ξ x‖ ^ 2 : ℝ) : ℂ) := fun ξ ↦ by
      simp [L, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    have hint_re : Integrable (fun ξ ↦ ‖G ξ x‖ ^ 2) μ :=
      (Complex.reCLM.integrable_comp ((L x x).integrable_comp hG)).congr
        (Filter.Eventually.of_forall fun ξ ↦ by
          change (L x x ((adjoint (G ξ)).comp (G ξ))).re = _; rw [hrew ξ, Complex.ofReal_re])
    have hC : ⟪(∫ ξ, (adjoint (G ξ)).comp (G ξ) ∂μ) x, x⟫_ℂ = ((∫ ξ, ‖G ξ x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← inner_conj_symm, show ⟪x, (∫ ξ, (adjoint (G ξ)).comp (G ξ) ∂μ) x⟫_ℂ =
          L x x (∫ ξ, (adjoint (G ξ)).comp (G ξ) ∂μ) from rfl, ← (L x x).integral_comp_comm hG]
      simp_rw [hrew]
      rw [show (∫ ξ, ((‖G ξ x‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ ξ, ‖G ξ x‖ ^ 2 ∂μ : ℝ) : ℂ) by
        simpa using Complex.ofRealCLM.integral_comp_comm hint_re, Complex.conj_ofReal]
    rw [hC, Complex.zero_le_real]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- **Double-integral column quartic energy identity:**
`∫ ξ, ∫ η, ‖G(ξ) G(η)†‖_{S^2}^2 ∂μ ∂μ = ‖integralColSquare G μ‖_{S^4}^4`. -/
theorem integral_colSquare_quartic_energy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → SchattenEnd ℂ H 4 (by norm_num)} (hG : Integrable (fun ξ ↦ colGram (G ξ)) μ) :
    ∫ ξ, ∫ η, ((G ξ).toContinuousLinearMap.comp
        (adjoint (G η).toContinuousLinearMap)).hilbertSchmidtNorm ^ 2 ∂μ ∂μ =
      ((schatten ℂ 4 (by norm_num)).gauge
        (integralColSquare (fun ξ ↦ (G ξ).toContinuousLinearMap) μ)).toReal ^ 4 := by
  let ι₂ : SchattenEnd ℂ H 2 one_le_two →L[ℂ] H →L[ℂ] H :=
    OperatorGauge.Carrier.toContinuousLinearMapL _
  set I₂ : SchattenEnd ℂ H 2 one_le_two := ∫ ξ, colGram (G ξ) ∂μ
  let g : α → α → ℝ := fun ξ η ↦
    ((G ξ).toContinuousLinearMap.comp (adjoint (G η).toContinuousLinearMap)).hilbertSchmidtNorm ^ 2
  have hC_sq : (integralColSquare (fun ξ ↦ (G ξ).toContinuousLinearMap) μ).comp
      (integralColSquare (fun ξ ↦ (G ξ).toContinuousLinearMap) μ) = I₂.toContinuousLinearMap := by
    rw [show I₂.toContinuousLinearMap = ∫ ξ, (adjoint (G ξ).toContinuousLinearMap).comp
        (G ξ).toContinuousLinearMap ∂μ by simpa [ι₂, I₂] using (ι₂.integral_comp_comm hG).symm,
      integralColSquare_def]
    exact CFC.sqrt_mul_sqrt_self _
      (integral_adjoint_comp_nonneg (by simpa [ι₂] using ι₂.integrable_comp hG))
  have hC_adj : adjoint (integralColSquare (fun ξ ↦ (G ξ).toContinuousLinearMap) μ) =
      integralColSquare (fun ξ ↦ (G ξ).toContinuousLinearMap) μ :=
    (nonneg_iff_isPositive.1 (integralColSquare_nonneg _ _)).isSelfAdjoint.adjoint_eq
  rw [norm_schatten_four_pow_four_eq_hilbertSchmidtNorm_sq, hC_adj, hC_sq]
  have hpair (ξ η : α) : hilbertSchmidtInner (colGram (G ξ)).toContinuousLinearMap
      (colGram (G η)).toContinuousLinearMap = (g ξ η : ℂ) := by
    rw [← operatorTrace_adjoint_comp, toContinuousLinearMap_colGram, toContinuousLinearMap_colGram,
      adjoint_comp, adjoint_adjoint]
    exact (hilbertSchmidtNorm_comp_adjoint_sq_eq_operatorTrace
      (G ξ).mem_finiteSubmodule (G η).mem_finiteSubmodule).symm
  have hrow (ξ : α) : (hsInnerRightCLM (colGram (G ξ)) I₂).re = ∫ η, g ξ η ∂μ := by
    have hr := (hsInnerRightCLM (colGram (G ξ))).integral_comp_comm hG
    have hint := ((hsInnerRightCLM (colGram (G ξ))).integrable_comp hG).congr
      (Filter.Eventually.of_forall fun η ↦ hpair ξ η)
    rw [hr.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun η ↦ hpair ξ η)),
      show (∫ η, (g ξ η : ℂ) ∂μ).re = Complex.reCLM (∫ η, (g ξ η : ℂ) ∂μ) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ Complex.ofReal_re _)
  rw [show I₂.toContinuousLinearMap.hilbertSchmidtNorm ^ 2 = (hsInnerRightCLM I₂ I₂).re by
      change _ = (hilbertSchmidtInner I₂.toContinuousLinearMap I₂.toContinuousLinearMap).re
      rw [hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm, ← RCLike.ofReal_pow]
      exact (RCLike.ofReal_re (K := ℂ) _).symm,
    ← (hsInnerRightCLM I₂).integral_comp_comm hG,
    show (∫ ξ, hsInnerRightCLM I₂ (colGram (G ξ)) ∂μ).re =
      Complex.reCLM (∫ ξ, hsInnerRightCLM I₂ (colGram (G ξ)) ∂μ) from rfl,
    ← Complex.reCLM.integral_comp_comm ((hsInnerRightCLM I₂).integrable_comp hG)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  change _ = (hilbertSchmidtInner I₂.toContinuousLinearMap (colGram (G ξ)).toContinuousLinearMap).re
  rw [← ContinuousLinearMap.hilbertSchmidtInner_conj_symm, Complex.conj_re]; exact (hrow ξ).symm

/-- **Double-integral row quartic energy identity:**
`∫ ξ, ∫ η, ‖G(ξ)† G(η)‖_{S^2}^2 ∂μ ∂μ = ‖integralRowSquare G μ‖_{S^4}^4`. -/
theorem integral_rowSquare_quartic_energy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → SchattenEnd ℂ H 4 (by norm_num)} (hG : Integrable (fun ξ ↦ rowGram (G ξ)) μ) :
    ∫ ξ, ∫ η, ((adjoint (G ξ).toContinuousLinearMap).comp
        (G η).toContinuousLinearMap).hilbertSchmidtNorm ^ 2 ∂μ ∂μ =
      ((schatten ℂ 4 (by norm_num)).gauge
        (integralRowSquare (fun ξ ↦ (G ξ).toContinuousLinearMap) μ)).toReal ^ 4 := by
  simpa [integralRowSquare_eq_integralColSquare_adjoint] using
    integral_colSquare_quartic_energy (G := fun ξ ↦ (G ξ).adjoint) hG

private lemma finite_range_adjoint {T : H →L[ℂ] H}
    (hT : Module.Finite ℂ (LinearMap.range (T : H →ₗ[ℂ] H))) :
    Module.Finite ℂ (LinearMap.range ((adjoint T : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
  Module.rank_lt_aleph0_iff.1 (((ContinuousLinearMap.rank_adjoint_le_iff T).2
    (le_of_eq (Module.finrank_eq_rank ℂ (LinearMap.range (T : H →ₗ[ℂ] H))).symm)).trans_lt
      Cardinal.natCast_lt_aleph0)

omit [CompleteSpace H] in
private lemma finite_range_finset_sum {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s, Module.Finite ℂ (LinearMap.range (f i : H →ₗ[ℂ] H))) :
    Module.Finite ℂ (LinearMap.range ((∑ i ∈ s, f i : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show LinearMap.range ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H) = ⊥ by simp]
    infer_instance
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have : FiniteDimensional ℂ (LinearMap.range (f a : H →ₗ[ℂ] H)) := hf a (mem_insert_self a t)
    have : FiniteDimensional ℂ (LinearMap.range ((∑ i ∈ t, f i : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    exact Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (f a : H →ₗ[ℂ] H) ⊔
        LinearMap.range ((∑ i ∈ t, f i : H →L[ℂ] H) : H →ₗ[ℂ] H))
      (by rintro _ ⟨v, rfl⟩; exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩)

private lemma exists_finite_support_eigenbasis (S : H →L[ℂ] H)
    (hS_fin : Module.Finite ℂ (LinearMap.range (S : H →ₗ[ℂ] H)))
    (hS_symm : (S : H →ₗ[ℂ] H).IsSymmetric) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (ν : s → ℂ),
      (∀ k : s, S (b k) = ν k • b k) ∧ {k : s | ν k ≠ 0}.Finite := by
  classical
  have hS_comp : IsCompactOperator S :=
    LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hS_fin)
  obtain ⟨s, b, ν, hb, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hS_comp hS_symm
  have hSb (k : s) : S (b k) = ν k • b k := by
    rw [hb]; exact Module.End.mem_eigenspace_iff.mp (hev k).1
  refine ⟨s, b, ν, hSb, ?_⟩
  let g : {k : s | ν k ≠ 0} → LinearMap.range (S : H →ₗ[ℂ] H) := fun k ↦
    ⟨b k.1, ⟨(ν k.1)⁻¹ • b k.1, by
      change S ((ν k.1)⁻¹ • b k.1) = b k.1
      rw [map_smul, hSb k.1, smul_smul, inv_mul_cancel₀ k.2, one_smul]⟩⟩
  exact Set.finite_coe_iff.mp (LinearIndependent.of_comp (v := g)
    (LinearMap.range (S : H →ₗ[ℂ] H)).subtype
    (b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective)).finite

private lemma colSquare_factorization_of_eigenbasis {ι s : Type*} [Fintype ι]
    (x : ι → H →L[ℂ] H) (hx : ∀ i, Module.Finite ℂ (LinearMap.range (x i : H →ₗ[ℂ] H)))
    (b : HilbertBasis s ℂ H) (J : Finset s) (lam : s → ℝ) (hlam_nn : ∀ k, 0 ≤ lam k)
    (hlam_pos : ∀ k ∈ J, 0 < lam k) (hlam_zero : ∀ k, k ∉ J → lam k = 0)
    (hlam_sq : ∀ k, lam k ^ 2 = ∑ i, ‖x i (b k)‖ ^ 2)
    (hSb : ∀ k, (∑ i, (adjoint (x i)).comp (x i)) (b k) = ((lam k ^ 2 : ℝ) : ℂ) • b k)
    {a : ℝ} (ha1 : 1 < a) (ha2 : a < 2) :
    let r : ℝ := 2 * a / (2 - a)
    ∃ (y : ι → H →L[ℂ] H) (B : H →L[ℂ] H),
      (∀ i, Module.Finite ℂ (LinearMap.range (y i : H →ₗ[ℂ] H))) ∧
      Module.Finite ℂ (LinearMap.range (B : H →ₗ[ℂ] H)) ∧ (∀ i, x i = (y i).comp B) ∧
      (∑ i, (y i).hilbertSchmidtNorm ^ 2) =
        ((schatten ℂ a ha1.le).gauge (colSquare x)).toReal ^ a ∧
      ((schatten ℂ r
        (by dsimp only [r]; rw [le_div_iff₀ (by linarith)]; linarith)).gauge B).toReal =
        ((schatten ℂ a ha1.le).gauge (colSquare x)).toReal ^ (a / r) := by
  classical
  intro r
  have ha0 : 0 < a := by linarith
  have h2ma : 0 < 2 - a := by linarith
  have hr1 : 1 ≤ r := by dsimp only [r]; rw [le_div_iff₀ h2ma]; linarith
  let diagOp (d : s → ℝ) : H →L[ℂ] H := ∑ k ∈ J, (d k : ℂ) • rankOne ℂ (b k) (b k)
  have hdiag (d : s → ℝ) (k : s) : diagOp d (b k) = if k ∈ J then (d k : ℂ) • b k else 0 :=
    sum_rankOne_basis_apply b J (fun j ↦ (d j : ℂ)) b k
  have hdiag_gauge (d : s → ℝ) (p : ℝ) (hp : 1 ≤ p) (hd : ∀ k ∈ J, 0 ≤ d k) :
      ((schatten ℂ p hp).gauge (diagOp d)).toReal = (∑ k ∈ J, d k ^ p) ^ (1 / p) := by
    have hJo : Orthonormal ℂ (fun k : J ↦ b k.1) :=
      b.orthonormal.comp Subtype.val Subtype.val_injective
    rw [show diagOp d = ∑ k : J, (d k.1 : ℂ) • rankOne ℂ (b k.1) (b k.1) from
        (Finset.sum_coe_sort J (fun k ↦ (d k : ℂ) • rankOne ℂ (b k) (b k))).symm,
      toReal_gauge_schatten_sum_rankOne_nonneg p hp hJo hJo (fun k ↦ hd k.1 k.2),
      Finset.sum_coe_sort J (fun k ↦ d k ^ p)]
  let B := diagOp (fun k ↦ lam k ^ (1 - a / 2))
  let Mpinv := diagOp (fun k ↦ lam k ^ (a / 2 - 1))
  let y : ι → H →L[ℂ] H := fun i ↦ (x i).comp Mpinv
  have hM'_eq : colSquare x = diagOp lam := by
    rw [colSquare_def]
    refine CFC.sqrt_unique (b.ext_inner_apply b fun j k ↦ ?_) (Finset.sum_nonneg fun k _ ↦ ?_)
    · change ⟪b j, ((diagOp lam).comp (diagOp lam)) (b k)⟫_ℂ =
        ⟪b j, (∑ i, (adjoint (x i)).comp (x i)) (b k)⟫_ℂ
      rw [comp_apply, hdiag, hSb k]; by_cases hk : k ∈ J
      · rw [ite_eq_left hk, map_smul, hdiag, ite_eq_left hk, smul_smul, ← Complex.ofReal_mul, ← sq]
      · rw [ite_eq_right hk, map_zero, hlam_zero k hk, zero_pow two_ne_zero, Complex.ofReal_zero,
          zero_smul]
    · rw [nonneg_iff_isPositive]
      have hP : (rankOne ℂ (b k) (b k)).IsPositive := by
        rw [show rankOne ℂ (b k) (b k) =
            (adjoint (rankOne ℂ (b k) (b k))).comp (rankOne ℂ (b k) (b k)) by
          rw [adjoint_rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp]
        exact ContinuousLinearMap.isPositive_adjoint_comp_self _
      exact hP.smul_of_nonneg (Complex.zero_le_real.2 (hlam_nn k))
  have hB_fin : Module.Finite ℂ (LinearMap.range (B : H →ₗ[ℂ] H)) :=
    Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp
      (b.hasFiniteRange_of_apply_eq_zero B J fun k hk ↦ by rw [hdiag, ite_eq_right hk]))
  have hy_fin (i : ι) : Module.Finite ℂ (LinearMap.range (y i : H →ₗ[ℂ] H)) := by
    have : FiniteDimensional ℂ (LinearMap.range (x i : H →ₗ[ℂ] H)) := hx i
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  have hfac (i : ι) : x i = (y i).comp B := by
    refine b.ext_inner_apply b fun j k ↦ ?_; congr 1
    change x i (b k) = x i (Mpinv (B (b k))); rw [hdiag]; by_cases hk : k ∈ J
    · rw [ite_eq_left hk, map_smul, hdiag, ite_eq_left hk, smul_smul, ← Complex.ofReal_mul,
        ← Real.rpow_add (hlam_pos k hk), show (1 - a / 2) + (a / 2 - 1) = 0 by ring, Real.rpow_zero,
        Complex.ofReal_one, one_smul]
    · rw [ite_eq_right hk, map_zero, map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (f := fun m ↦ ‖x m (b k)‖ ^ 2) fun _ _ ↦ sq_nonneg _).1
        (by rw [← hlam_sq k, hlam_zero k hk, zero_pow two_ne_zero]) i (mem_univ i)))
  have hsum_nn : 0 ≤ ∑ k ∈ J, lam k ^ a :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hlam_nn k) a
  have hM_norm : ((schatten ℂ a ha1.le).gauge (colSquare x)).toReal =
      (∑ k ∈ J, lam k ^ a) ^ (1 / a) := hM'_eq ▸ hdiag_gauge lam a ha1.le fun k _ ↦ hlam_nn k
  have hy_norm : (∑ i, (y i).hilbertSchmidtNorm ^ 2) =
      ((schatten ℂ a ha1.le).gauge (colSquare x)).toReal ^ a := by
    rw [hM_norm, ← Real.rpow_mul hsum_nn, one_div_mul_cancel ha0.ne', Real.rpow_one]
    have hy_hs (i : ι) : (y i).IsHilbertSchmidt := by
      rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
        ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_sum (s := J) fun k hk ↦ by
          simp [y, Mpinv, comp_apply, hdiag, ite_eq_right hk]]
      exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top
    simp_rw [show ∀ i : ι, (y i).hilbertSchmidtNorm ^ 2 =
        ∑ k ∈ J, lam k ^ (a - 2) * ‖x i (b k)‖ ^ 2 from fun i ↦ by
      rw [← (hy_hs i).tsum_norm_sq_apply b, tsum_eq_sum (s := J) fun k hk ↦ by
        simp [y, Mpinv, comp_apply, hdiag, ite_eq_right hk]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show y i (b k) = ((lam k ^ (a / 2 - 1) : ℝ) : ℂ) • x i (b k) by
            simp [y, Mpinv, comp_apply, hdiag, ite_eq_left hk],
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hlam_nn k) _),
        mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hlam_nn k)]
      congr 2; push_cast; ring]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.mul_sum, ← hlam_sq k, ← Real.rpow_natCast (lam k) 2,
      ← Real.rpow_add (hlam_pos k hk)]; congr 1; push_cast; ring
  have hB_norm : ((schatten ℂ r hr1).gauge B).toReal =
      ((schatten ℂ a ha1.le).gauge (colSquare x)).toReal ^ (a / r) := by
    have hexp : (1 - a / 2) * r = a := by dsimp only [r]; field_simp [h2ma.ne']
    rw [hdiag_gauge _ r hr1 (fun k _ ↦ Real.rpow_nonneg (hlam_nn k) _), hM_norm,
      ← Real.rpow_mul hsum_nn, show (1 / a) * (a / r) = 1 / r by field_simp [ha0.ne']]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [← Real.rpow_mul (hlam_nn k), hexp]
  exact ⟨y, B, hy_fin, hB_fin, hfac, hy_norm, hB_norm⟩

/-- **Exact finite-rank column spectral factorization (`1 < a < 2`):** for finite-rank `x` and
`r = 2 * a / (2 - a)`, `x i = y i ∘L B` with `∑ ‖y i‖_{S^2}^2 = ‖colSquare x‖_{S^a}^a` and
`‖B‖_{S^r} = ‖colSquare x‖_{S^a}^{a / r}`. -/
theorem exists_finiteRank_colSquare_factorization {ι : Type*} [Fintype ι]
    {x : ι → H →L[ℂ] H} (hx : ∀ i, Module.Finite ℂ (LinearMap.range (x i : H →ₗ[ℂ] H)))
    {a : ℝ} (ha1 : 1 < a) (ha2 : a < 2) :
    let r : ℝ := 2 * a / (2 - a)
    ∃ (y : ι → H →L[ℂ] H) (B : H →L[ℂ] H),
      (∀ i, Module.Finite ℂ (LinearMap.range (y i : H →ₗ[ℂ] H))) ∧
      Module.Finite ℂ (LinearMap.range (B : H →ₗ[ℂ] H)) ∧ (∀ i, x i = (y i).comp B) ∧
      (∑ i, (y i).hilbertSchmidtNorm ^ 2) =
        ((schatten ℂ a ha1.le).gauge (colSquare x)).toReal ^ a ∧
      ((schatten ℂ r
        (by dsimp only [r]; rw [le_div_iff₀ (by linarith)]; linarith)).gauge B).toReal =
        ((schatten ℂ a ha1.le).gauge (colSquare x)).toReal ^ (a / r) := by
  classical
  set S : H →L[ℂ] H := ∑ i, (adjoint (x i)).comp (x i)
  have hS_fin : Module.Finite ℂ (LinearMap.range (S : H →ₗ[ℂ] H)) :=
    finite_range_finset_sum Finset.univ (fun i ↦ (adjoint (x i)).comp (x i)) fun i _ ↦ by
      have : FiniteDimensional ℂ (LinearMap.range ((adjoint (x i) : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
        finite_range_adjoint (hx i)
      exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  have hS_symm : (S : H →ₗ[ℂ] H).IsSymmetric := fun u v ↦ by
    simp only [S, ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
      sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [adjoint_inner_left, adjoint_inner_right]
  obtain ⟨s, b, ν, hSb, hJ_fin⟩ := exists_finite_support_eigenbasis S hS_fin hS_symm
  set μ : s → ℝ := fun k ↦ ∑ i : ι, ‖x i (b k)‖ ^ 2
  have hμ_nn (k : s) : 0 ≤ μ k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hν_eq (k : s) : ν k = (μ k : ℂ) := by
    have h1 : ⟪b k, S (b k)⟫_ℂ = ν k := by
      rw [hSb k, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp
    rw [← h1]; simp only [S, μ, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  exact colSquare_factorization_of_eigenbasis x hx b hJ_fin.toFinset (fun k ↦ √(μ k))
    (fun _ ↦ Real.sqrt_nonneg _)
    (fun k hk ↦ Real.sqrt_pos.2 (lt_of_le_of_ne (hμ_nn k) fun h0 ↦
      (hJ_fin.mem_toFinset.1 hk) (by rw [hν_eq k, ← h0, Complex.ofReal_zero])))
    (fun k hk ↦ by
      have hν0 : ν k = 0 := not_not.1 (mt hJ_fin.mem_toFinset.2 hk)
      rw [hν_eq k, Complex.ofReal_eq_zero] at hν0; rw [hν0, Real.sqrt_zero])
    (fun k ↦ Real.sq_sqrt (hμ_nn k))
    (fun k ↦ by rw [show (∑ i, (adjoint (x i)).comp (x i)) = S from rfl, hSb k, hν_eq k,
      Real.sq_sqrt (hμ_nn k)]) ha1 ha2

/-- **Exact finite-rank row spectral factorization (`1 < a < 2`):** symmetric to
`TauCeti.exists_finiteRank_colSquare_factorization`. -/
theorem exists_finiteRank_rowSquare_factorization {ι : Type*} [Fintype ι]
    {x : ι → H →L[ℂ] H} (hx : ∀ i, Module.Finite ℂ (LinearMap.range (x i : H →ₗ[ℂ] H)))
    {a : ℝ} (ha1 : 1 < a) (ha2 : a < 2) :
    let r : ℝ := 2 * a / (2 - a)
    ∃ (z : ι → H →L[ℂ] H) (B : H →L[ℂ] H),
      (∀ i, Module.Finite ℂ (LinearMap.range (z i : H →ₗ[ℂ] H))) ∧
      Module.Finite ℂ (LinearMap.range (B : H →ₗ[ℂ] H)) ∧ (∀ i, x i = B.comp (z i)) ∧
      (∑ i, (z i).hilbertSchmidtNorm ^ 2) =
        ((schatten ℂ a ha1.le).gauge (rowSquare x)).toReal ^ a ∧
      ((schatten ℂ r
        (by dsimp only [r]; rw [le_div_iff₀ (by linarith)]; linarith)).gauge B).toReal =
        ((schatten ℂ a ha1.le).gauge (rowSquare x)).toReal ^ (a / r) := by
  obtain ⟨y, B', hy_fin, hB'_fin, hfac, hy_norm, hB'_norm⟩ :=
    exists_finiteRank_colSquare_factorization (fun i ↦ finite_range_adjoint (hx i)) ha1 ha2
  refine ⟨fun i ↦ adjoint (y i), adjoint B', fun i ↦ finite_range_adjoint (hy_fin i),
    finite_range_adjoint hB'_fin, fun i ↦ ?_, ?_, ?_⟩
  · simpa [adjoint_comp] using congrArg adjoint (hfac i)
  · simp_rw [ContinuousLinearMap.hilbertSchmidtNorm_adjoint, rowSquare_eq_colSquare_adjoint]
    exact hy_norm
  · simpa [rowSquare_eq_colSquare_adjoint] using hB'_norm

end SquareFunctions
end TauCeti
