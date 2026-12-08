module

public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity

import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace

/-!
# Normal Faithful Semifinite Traces, Trace Ideal, and Range Projections

This module develops normal faithful semifinite tracial weights `τ : M → ℝ≥0∞` on a concrete von
Neumann algebra `M : VonNeumannAlgebra H`:
* `VonNeumannAlgebra.IsNormalFaithfulSemifiniteTrace` and its monotonicity, compression,
  dimension-function, complete orthogonal additivity (`map_projSupFamily_eq_tsum`), and Kaplansky
  modularity (`map_projJoin_add_projMeet`) API;
* the complex-linear trace ideal `VonNeumannAlgebra.traceIdeal`, `VonNeumannAlgebra.IsTraceClass`,
  and linear trace extension `VonNeumannAlgebra.traceLin` / `VonNeumannAlgebra.finTrace` with
  Hilbert–Schmidt traciality;
* canonical range projections `VonNeumannAlgebra.rangeProj` and Molnár's commutativity criterion
  characterizing `Commute p q` via `τ (p * q * p) = τ (rangeProj M (p * q * p))`;
* concrete `[Nontrivial]` positive and negative witnesses (`VonNeumannAlgebra.topTraceEuclidean`
  on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))` vs the zero weight).

## Main declarations

* `VonNeumannAlgebra.IsNormalFaithfulSemifiniteTrace`,
  `VonNeumannAlgebra.IsNormalFaithfulSemifiniteTrace.isDimensionFunction`,
  `VonNeumannAlgebra.IsNormalFaithfulSemifiniteTrace.map_projSupFamily_eq_tsum`,
  `VonNeumannAlgebra.IsNormalFaithfulSemifiniteTrace.map_projJoin_add_projMeet`.
* `VonNeumannAlgebra.traceIdeal`, `VonNeumannAlgebra.IsTraceClass`,
  `VonNeumannAlgebra.traceLin`, `VonNeumannAlgebra.finTrace`,
  `VonNeumannAlgebra.finTrace_mul_comm_of_hilbertSchmidt`.
* `VonNeumannAlgebra.rangeProj`, `VonNeumannAlgebra.trace_proj_mul_proj_le_rangeProj`,
  `VonNeumannAlgebra.trace_proj_mul_proj_eq_rangeProj_iff_commute`.
* `VonNeumannAlgebra.topTraceEuclidean`,
  `VonNeumannAlgebra.isNormalFaithfulSemifiniteTrace_topTraceEuclidean`,
  `VonNeumannAlgebra.not_isNormalFaithfulSemifiniteTrace_zero`.
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology
open Filter TauCeti

namespace VonNeumannAlgebra

section NormalFaithfulSemifiniteTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A weight `τ : M → ℝ≥0∞` on `M : VonNeumannAlgebra H` is a normal faithful semifinite trace if
it vanishes at `0`, is additive and `ℝ≥0`-homogeneous on `M₊`, satisfies `τ (x^* x) = τ (x x^*)`,
is faithful on `M₊`, preserves directed suprema of positive sets, and dominates every nonzero
positive element by some nonzero finite-trace positive element. -/
@[expose] def IsNormalFaithfulSemifiniteTrace (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) : Prop :=
  τ 0 = 0 ∧
  (∀ {x y : M}, 0 ≤ x → 0 ≤ y → τ (x + y) = τ x + τ y) ∧
  (∀ (r : ℝ≥0) {x : M}, 0 ≤ x → τ ((r : ℂ) • x) = (r : ℝ≥0∞) * τ x) ∧
  (∀ x : M, τ (star x * x) = τ (x * star x)) ∧
  (∀ {x : M}, 0 ≤ x → τ x = 0 → x = 0) ∧
  (∀ (S : Set M) (x : M), S.Nonempty → (∀ s ∈ S, 0 ≤ s) → DirectedOn (· ≤ ·) S → IsLUB S x →
    τ x = ⨆ s : S, τ s.1) ∧
  (∀ {x : M}, 0 ≤ x → x ≠ 0 → ∃ y : M, 0 ≤ y ∧ y ≤ x ∧ y ≠ 0 ∧ τ y < ⊤)

lemma isNormalFaithfulSemifiniteTrace_def (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) :
    IsNormalFaithfulSemifiniteTrace M τ = (
      τ 0 = 0 ∧ (∀ {x y : M}, 0 ≤ x → 0 ≤ y → τ (x + y) = τ x + τ y) ∧
      (∀ (r : ℝ≥0) {x : M}, 0 ≤ x → τ ((r : ℂ) • x) = (r : ℝ≥0∞) * τ x) ∧
      (∀ x : M, τ (star x * x) = τ (x * star x)) ∧ (∀ {x : M}, 0 ≤ x → τ x = 0 → x = 0) ∧
      (∀ (S : Set M) (x : M), S.Nonempty → (∀ s ∈ S, 0 ≤ s) → DirectedOn (· ≤ ·) S →
        IsLUB S x → τ x = ⨆ s : S, τ s.1) ∧
      (∀ {x : M}, 0 ≤ x → x ≠ 0 → ∃ y : M, 0 ≤ y ∧ y ≤ x ∧ y ≠ 0 ∧ τ y < ⊤)) := rfl

@[grind =]
lemma isNormalFaithfulSemifiniteTrace_iff {M : VonNeumannAlgebra H} {τ : M → ℝ≥0∞} :
    IsNormalFaithfulSemifiniteTrace M τ ↔
      τ 0 = 0 ∧ (∀ {x y : M}, 0 ≤ x → 0 ≤ y → τ (x + y) = τ x + τ y) ∧
      (∀ (r : ℝ≥0) {x : M}, 0 ≤ x → τ ((r : ℂ) • x) = (r : ℝ≥0∞) * τ x) ∧
      (∀ x : M, τ (star x * x) = τ (x * star x)) ∧ (∀ {x : M}, 0 ≤ x → τ x = 0 → x = 0) ∧
      (∀ (S : Set M) (x : M), S.Nonempty → (∀ s ∈ S, 0 ≤ s) → DirectedOn (· ≤ ·) S →
        IsLUB S x → τ x = ⨆ s : S, τ s.1) ∧
      (∀ {x : M}, 0 ≤ x → x ≠ 0 → ∃ y : M, 0 ≤ y ∧ y ≤ x ∧ y ≠ 0 ∧ τ y < ⊤) := Iff.rfl

private lemma coe_isStarProjection_iff {M : VonNeumannAlgebra H} {p : M} :
    IsStarProjection (p : H →L[ℂ] H) ↔ IsStarProjection p :=
  ⟨fun ⟨hid, hsa⟩ ↦ ⟨Subtype.ext hid.eq, Subtype.ext hsa.star_eq⟩,
    fun ⟨hid, hsa⟩ ↦ ⟨congrArg Subtype.val hid.eq, congrArg Subtype.val hsa.star_eq⟩⟩

private lemma isStarProjection_one {M : VonNeumannAlgebra H} : IsStarProjection (1 : M) :=
  ⟨by change (1 : M) * 1 = 1; exact one_mul 1, by change star (1 : M) = 1; exact star_one M⟩

private lemma proj_mul_proj_eq_star_mul {M : VonNeumannAlgebra H} {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p * q * p = star (q * p) * (q * p) := by
  rw [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
    mul_assoc p q (q * p), ← mul_assoc q q p, hq.isIdempotentElem.eq, mul_assoc]

private lemma proj_mul_proj_nonneg {M : VonNeumannAlgebra H} {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : 0 ≤ p * q * p :=
  proj_mul_proj_eq_star_mul hp hq ▸ star_mul_self_nonneg (q * p)

private lemma nnreal_smul_nonneg {M : VonNeumannAlgebra H} (r : ℝ≥0) {x : M} (hx : 0 ≤ x) :
    0 ≤ (r : ℂ) • x := by
  have heq : (r : ℂ) • x = (r : ℝ) • x := by apply Subtype.ext; ext ξ; simp
  rw [heq]; exact smul_nonneg r.coe_nonneg hx

private lemma coe_finset_sum_apply {M : VonNeumannAlgebra H} {ι : Type*} (F : Finset ι)
    (p : ι → M) (ξ : H) : ((∑ i ∈ F, p i : M) : H →L[ℂ] H) ξ = ∑ i ∈ F, (p i : H →L[ℂ] H) ξ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMemClass.coe_add, add_apply, ih]

namespace IsNormalFaithfulSemifiniteTrace

variable {M : VonNeumannAlgebra H} {τ : M → ℝ≥0∞}

lemma map_zero (hτ : IsNormalFaithfulSemifiniteTrace M τ) : τ 0 = 0 := hτ.1

lemma map_add (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x y : M} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    τ (x + y) = τ x + τ y := hτ.2.1 hx hy

lemma map_smul (hτ : IsNormalFaithfulSemifiniteTrace M τ) (r : ℝ≥0) {x : M} (hx : 0 ≤ x) :
    τ ((r : ℂ) • x) = (r : ℝ≥0∞) * τ x := hτ.2.2.1 r hx

lemma tracial (hτ : IsNormalFaithfulSemifiniteTrace M τ) (x : M) :
    τ (star x * x) = τ (x * star x) := hτ.2.2.2.1 x

lemma faithful (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x : M} (hx : 0 ≤ x) (h0 : τ x = 0) :
    x = 0 := hτ.2.2.2.2.1 hx h0

lemma normal (hτ : IsNormalFaithfulSemifiniteTrace M τ) (S : Set M) (x : M)
    (hne : S.Nonempty) (hpos : ∀ s ∈ S, 0 ≤ s) (hdir : DirectedOn (· ≤ ·) S) (hlub : IsLUB S x) :
    τ x = ⨆ s : S, τ s.1 := hτ.2.2.2.2.2.1 S x hne hpos hdir hlub

lemma semifinite (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x : M} (hx : 0 ≤ x) (hne : x ≠ 0) :
    ∃ y : M, 0 ≤ y ∧ y ≤ x ∧ y ≠ 0 ∧ τ y < ⊤ := hτ.2.2.2.2.2.2 hx hne

lemma map_mul_star_self_eq (hτ : IsNormalFaithfulSemifiniteTrace M τ) (x : M) :
    τ (x * star x) = τ (star x * x) := (hτ.tracial x).symm

/-- Monotonicity of a normal faithful semifinite trace on `M₊`. -/
theorem mono (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x y : M} (hx : 0 ≤ x) (hxy : x ≤ y) :
    τ x ≤ τ y := by
  rw [← add_sub_cancel x y, hτ.map_add hx (sub_nonneg.mpr hxy)]; exact le_self_add

lemma map_eq_zero_iff (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x : M} (hx : 0 ≤ x) :
    τ x = 0 ↔ x = 0 := ⟨hτ.faithful hx, fun h ↦ h ▸ hτ.map_zero⟩

lemma map_pos_of_ne_zero (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x : M} (hx : 0 ≤ x)
    (hne : x ≠ 0) : 0 < τ x := pos_iff_ne_zero.mpr fun h0 ↦ hne (hτ.faithful hx h0)

/-- Finite additivity of `τ` on positive elements. -/
theorem map_finset_sum (hτ : IsNormalFaithfulSemifiniteTrace M τ) {ι : Type*} (F : Finset ι)
    (f : ι → M) (hf : ∀ i ∈ F, 0 ≤ f i) : τ (∑ i ∈ F, f i) = ∑ i ∈ F, τ (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [hτ.map_zero]
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hτ.map_add (hf a (Finset.mem_insert_self a s)) (Finset.sum_nonneg hfs), ih hfs]

/-- Projection compression inequality `τ (p * x * p) ≤ τ x` for `p ∈ P(M)` and `0 ≤ x`. -/
theorem map_proj_mul_le (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p x : M}
    (hp : IsStarProjection p) (hx : 0 ≤ x) : τ (p * x * p) ≤ τ x := by
  let s : M := CFC.sqrt x
  have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg x).isSelfAdjoint
  have hs_mul : s * s = x := CFC.sqrt_mul_sqrt_self x hx
  have h1 : p * x * p = (p * s) * star (p * s) := by
    rw [star_mul, hs_sa.star_eq, hp.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc p s s, hs_mul]
  have h2 : star (p * s) * (p * s) = star s * p * s := by
    rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc p p s,
      hp.isIdempotentElem.eq, ← mul_assoc]
  rw [h1, hτ.map_mul_star_self_eq, h2]
  exact hτ.mono (h2 ▸ star_mul_self_nonneg _) <|
    (star_left_conjugate_le_conjugate (sub_nonneg.mp hp.one_sub.nonneg) s).trans_eq
      (by rw [mul_one, hs_sa.star_eq, hs_mul])

/-- Commutativity of two-projection compression: `τ (p * q * p) = τ (q * p * q)`. -/
theorem map_proj_mul_proj_comm (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : τ (p * q * p) = τ (q * p * q) := by
  have h1 : p * q * p = (p * q) * star (p * q) := by
    rw [star_mul, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq,
      mul_assoc p q (q * p), ← mul_assoc q q p, hq.isIdempotentElem.eq, mul_assoc]
  rw [h1, hτ.map_mul_star_self_eq, ← proj_mul_proj_eq_star_mul hq hp]


/-- Complete additivity of `τ` on arbitrary pairwise orthogonal projection families:
`τ (projSupFamily p) = ∑' i, τ (p i)`. -/
theorem map_projSupFamily_eq_tsum (hτ : IsNormalFaithfulSemifiniteTrace M τ) {ι : Type*}
    (p : ι → M) (hp : ∀ i, IsStarProjection (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    τ (projSupFamily p) = ∑' i, τ (p i) := by
  classical
  let f : Finset ι → M := fun F ↦ ∑ i ∈ F, p i
  let S : Set M := Set.range f
  have hS_pos : ∀ s ∈ S, 0 ≤ s := by
    rintro _ ⟨F, rfl⟩
    exact (isStarProjection_finset_sum_of_pairwise_mul_eq_zero p hp horth F).1.nonneg
  have hS_dir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
    have h1 : f (F₁ ∪ F₂) - f F₁ = ∑ i ∈ (F₁ ∪ F₂) \ F₁, p i :=
      sub_eq_of_eq_add (Finset.sum_sdiff Finset.subset_union_left).symm
    have h2 : f (F₁ ∪ F₂) - f F₂ = ∑ i ∈ (F₁ ∪ F₂) \ F₂, p i :=
      sub_eq_of_eq_add (Finset.sum_sdiff Finset.subset_union_right).symm
    exact ⟨f (F₁ ∪ F₂), ⟨F₁ ∪ F₂, rfl⟩,
      sub_nonneg.mp (h1 ▸ Finset.sum_nonneg fun i _ ↦ (hp i).nonneg),
      sub_nonneg.mp (h2 ▸ Finset.sum_nonneg fun i _ ↦ (hp i).nonneg)⟩
  have hS_lub : IsLUB S (projSupFamily p) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨F, rfl⟩
      obtain ⟨hsp, hle⟩ := isStarProjection_finset_sum_of_pairwise_mul_eq_zero p hp horth F
      exact sub_nonneg.mp (hle.isStarProjection_sub hsp (isStarProjection_projSupFamily p)).nonneg
    · intro b hb
      have hb0 : 0 ≤ b := hb ⟨∅, by simp [f]⟩
      have hdiff_sa : IsSelfAdjoint ((b - projSupFamily p : M) : H →L[ℂ] H) :=
        (Subtype.coe_le_coe.mpr hb0).isSelfAdjoint.sub
          (coe_isStarProjection_iff.mpr (isStarProjection_projSupFamily p)).isSelfAdjoint
      rw [← Subtype.coe_le_coe, ← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
      refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hdiff_sa, fun ξ ↦ ?_⟩
      have htend : Tendsto (fun F : Finset ι ↦ ⟪(f F : H →L[ℂ] H) ξ, ξ⟫_ℂ) atTop
          (𝓝 ⟪((projSupFamily p : M) : H →L[ℂ] H) ξ, ξ⟫_ℂ) :=
        ((continuous_id.inner continuous_const).continuousAt.tendsto.comp
          (projSupFamily_hasSum_of_pairwise_mul_eq_zero p hp horth ξ)).congr fun F ↦ by
            simp only [Function.comp_apply, id_eq, f, coe_finset_sum_apply]
      have hre_tend : Tendsto (fun F : Finset ι ↦ (⟪(b : H →L[ℂ] H) ξ, ξ⟫_ℂ -
          ⟪(f F : H →L[ℂ] H) ξ, ξ⟫_ℂ).re) atTop
          (𝓝 (⟪(b : H →L[ℂ] H) ξ, ξ⟫_ℂ - ⟪((projSupFamily p : M) : H →L[ℂ] H) ξ, ξ⟫_ℂ).re) :=
        (Complex.continuous_re.comp (continuous_const.sub continuous_id)
          ).continuousAt.tendsto.comp htend
      have hre_nonneg : ∀ F : Finset ι,
          0 ≤ (⟪(b : H →L[ℂ] H) ξ, ξ⟫_ℂ - ⟪(f F : H →L[ℂ] H) ξ, ξ⟫_ℂ).re := fun F ↦ by
        have hFb : 0 ≤ ((b - f F : M) : H →L[ℂ] H) :=
          Subtype.coe_le_coe.mpr (sub_nonneg.mpr (hb ⟨F, rfl⟩))
        simpa [ContinuousLinearMap.reApplyInnerSelf, inner_sub_left] using
          (ContinuousLinearMap.nonneg_iff_isPositive.mp hFb).2 ξ
      simpa [ContinuousLinearMap.reApplyInnerSelf, inner_sub_left] using
        ge_of_tendsto' hre_tend hre_nonneg
  rw [hτ.normal S (projSupFamily p) ⟨f ∅, ∅, rfl⟩ hS_pos hS_dir hS_lub, tsum_eq_iSup_sum]
  refine le_antisymm (iSup_le ?_) (iSup_le ?_)
  · rintro ⟨_, F, rfl⟩
    rw [hτ.map_finset_sum F p fun i _ ↦ (hp i).nonneg]
    exact le_iSup (fun F : Finset ι ↦ ∑ i ∈ F, τ (p i)) F
  · intro F
    rw [← hτ.map_finset_sum F p fun i _ ↦ (hp i).nonneg]
    exact le_iSup (fun s : S ↦ τ s.1) ⟨f F, F, rfl⟩

/-- Kaplansky modularity: `τ (projJoin p q) + τ (projMeet p q) = τ p + τ q`. -/
theorem map_projJoin_add_projMeet (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    τ (projJoin p q) + τ (projMeet p q) = τ p + τ q := by
  obtain ⟨v, hv1, hv2⟩ :=
    StarProjection.murrayVonNeumannEquiv_iff.mp (murrayVonNeumannEquiv_projJoin_sub_projMeet hp hq)
  have h1 : τ (projJoin p q) = τ (projJoin p q - q) + τ q := by
    rw [← hτ.map_add (hv1 ▸ star_mul_self_nonneg v) hq.nonneg, sub_add_cancel]
  have h2 : τ p = τ (p - projMeet p q) + τ (projMeet p q) := by
    rw [← hτ.map_add (hv2 ▸ mul_star_self_nonneg v) (isStarProjection_projMeet p q).nonneg,
      sub_add_cancel]
  rw [h1, h2, ← hv1, ← hv2, hτ.tracial]; ac_rfl

/-- Additivity of `τ` on projection complements `q - p` when `p ≤_proj q`. -/
theorem map_sub_add_of_projLe (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : StarProjection.ProjLe p q) :
    τ (q - p) + τ p = τ q := by
  rw [← hτ.map_add (hpq.isStarProjection_sub hp hq).nonneg hp.nonneg, sub_add_cancel]

/-- Strict monotonicity on finite projections: `p ≤_proj q`, `τ q < ⊤`, and `τ p = τ q` imply
`p = q`. -/
theorem eq_of_projLe_of_trace_eq (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : StarProjection.ProjLe p q)
    (hq_fin : τ q < ⊤) (heq : τ p = τ q) : p = q := by
  have hsub : τ (q - p) + τ q = 0 + τ q := by
    rw [zero_add, ← heq, hτ.map_sub_add_of_projLe hp hq hpq, heq]
  have h0 : τ (q - p) = 0 := (ENNReal.add_left_inj hq_fin.ne).mp hsub
  exact (sub_eq_zero.mp (hτ.faithful (hpq.isStarProjection_sub hp hq).nonneg h0)).symm

private lemma exists_finite_nonzero_proj_aux (hτ : IsNormalFaithfulSemifiniteTrace M τ)
    {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ q : M, IsStarProjection q ∧ q ≠ 0 ∧ τ q < ⊤ := by
  obtain ⟨y, hy, _, hy0, hy_fin⟩ := hτ.semifinite hp.nonneg hp0
  let lam : ℝ := ‖y‖ / 2
  have hlam : 0 < lam := half_pos (norm_pos_iff.mpr hy0)
  let q : M := spectralProjGt y hy lam
  have hq : IsStarProjection q := isStarProjection_spectralProjGt y hy lam
  have hq0 : q ≠ 0 := by
    intro hq0
    have hle1 : spectralProjLe y hy lam = 1 := (sub_eq_zero.mp hq0).symm
    have hyle : y ≤ (lam : ℂ) • (1 : M) := by simpa [hle1] using spectralProjLe_mul_le y hy lam
    have hnorm : ‖y‖ ≤ lam :=
      (CStarAlgebra.norm_le_iff_le_algebraMap y hlam.le hy).mpr
        (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using hyle)
    have : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    linarith [show lam = ‖y‖ / 2 from rfl]
  have hq_fin : τ q < ⊤ := by
    let r : ℝ≥0 := ⟨lam, hlam.le⟩
    have hle : (r : ℝ≥0∞) * τ q ≤ τ y := by
      rw [← hτ.map_smul r hq.nonneg]
      exact (hτ.mono (nnreal_smul_nonneg r hq.nonneg) (le_spectralProjGt_mul y hy lam)).trans
        (hτ.map_proj_mul_le hq hy)
    by_contra htop
    have hqtop : τ q = ⊤ := top_le_iff.mp (le_of_not_gt htop)
    rw [hqtop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (Subtype.coe_ne_coe.mp hlam.ne'))] at hle
    exact (not_le_of_gt hy_fin) hle
  exact ⟨q, hq, hq0, hq_fin⟩

/-- In a projection-central von Neumann algebra equipped with a normal faithful semifinite trace,
every Murray–von Neumann finite projection has finite trace. -/
theorem lt_top_of_isFiniteProjection (hτ : IsNormalFaithfulSemifiniteTrace M τ)
    (hPC : StarProjection.IsProjectionCentral M) {p : M}
    (hp : StarProjection.IsFiniteProjection p) : τ p < ⊤ := by
  by_contra hnot
  have hp_top : τ p = ⊤ := top_le_iff.mp (le_of_not_gt hnot)
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, hτ.map_zero] at hp_top; exact ENNReal.zero_ne_top hp_top
  obtain ⟨q₀, hq₀, hq₀0, hq₀_fin⟩ := hτ.exists_finite_nonzero_proj_aux hp.isStarProjection hp0
  let Inv (n : ℕ) (f : Fin n → M) : Prop :=
    (∀ i, IsStarProjection (f i)) ∧ (∀ i, StarProjection.ProjLe (f i) p) ∧
    (∀ i j, i ≠ j → f i * f j = 0) ∧ (∀ i, StarProjection.MurrayVonNeumannEquiv (f i) q₀)
  have hstep : ∀ {n : ℕ} {f : Fin n → M}, Inv n f →
      ∃ e : M, IsStarProjection e ∧ StarProjection.ProjLe e p ∧
        (∀ i : Fin n, f i * e = 0) ∧ StarProjection.MurrayVonNeumannEquiv e q₀ := by
    intro n f ⟨hf_p, hf_le, hf_orth, hf_eq⟩
    let S : M := ∑ i : Fin n, f i
    have hS : IsStarProjection S :=
      (isStarProjection_finset_sum_of_pairwise_mul_eq_zero f hf_p hf_orth Finset.univ).1
    have hSp : StarProjection.ProjLe S p := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (hf_le i).mul_eq
    have hS_fin : τ S < ⊤ := by
      rw [hτ.map_finset_sum _ _ fun i _ ↦ (hf_p i).nonneg]
      refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
      rcases hf_eq i with ⟨v, hv1, hv2⟩
      rw [← hv1, hτ.tracial, hv2]
      exact hq₀_fin
    let r : M := p - S
    have hr : IsStarProjection r := hSp.isStarProjection_sub hS hp.isStarProjection
    have hrp : StarProjection.ProjLe r p := by
      rw [StarProjection.projLe_iff, sub_mul, hp.isStarProjection.isIdempotentElem.eq, hSp.mul_eq]
    have hr_top : τ r = ⊤ := by
      by_contra hr_ne
      have hsum := hτ.map_sub_add_of_projLe hS hp.isStarProjection hSp
      rw [hp_top] at hsum
      exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hr_ne, hS_fin⟩).ne hsum
    have hnot_sub : ¬ StarProjection.MurrayVonNeumannSubequiv r q₀ := by
      rintro ⟨s, hs, hsq₀, ⟨v, hv1, hv2⟩⟩
      have hτr : τ r = τ s := by rw [← hv1, hτ.tracial, hv2]
      have hle : τ s ≤ τ q₀ :=
        hτ.mono hs.nonneg (sub_nonneg.mp (hsq₀.isStarProjection_sub hs hq₀).nonneg)
      exact (not_le_of_gt hq₀_fin) (hr_top ▸ hτr ▸ hle)
    have hsub := (murrayVonNeumannSubequiv_or_of_isProjectionCentral hPC hq₀ hr).resolve_right
      hnot_sub
    rcases StarProjection.murrayVonNeumannSubequiv_iff.mp hsub with ⟨e, he, her, hq₀e⟩
    refine ⟨e, he, her.trans hrp, fun i ↦ ?_, hq₀e.symm⟩
    have hfiS : f i * S = f i := by
      rw [Finset.mul_sum, Finset.sum_eq_single i
        (fun j _ hji ↦ hf_orth i j hji.symm) (by simp), (hf_p i).isIdempotentElem.eq]
    have hfir : f i * r = 0 := by rw [mul_sub, (hf_le i).mul_eq, hfiS, sub_self]
    rw [← her.mul_eq_right he hr, ← mul_assoc, hfir, zero_mul]
  let build : (n : ℕ) → { f : Fin n → M // Inv n f } := Nat.rec
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    fun n prev ↦
      let next := hstep prev.2
      ⟨fun i ↦ if h : i.1 < n then prev.1 ⟨i.1, h⟩ else next.choose, by
        obtain ⟨he, hep, horth, heq⟩ := next.choose_spec
        obtain ⟨hf_p, hf_le, hf_orth, hf_eq⟩ := prev.2
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · by_cases hi : i.1 < n <;> simp only [hi, ↓reduceDIte]; exacts [hf_p _, he]
        · by_cases hi : i.1 < n <;> simp only [hi, ↓reduceDIte]; exacts [hf_le _, hep]
        · by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp only [hi, hj, ↓reduceDIte]
          · exact hf_orth _ _ fun h ↦ hij (Fin.ext (Fin.mk.inj h))
          · exact horth _
          · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hf_p _) he (horth _)
          · exact absurd (Fin.ext (by omega)) hij
        · by_cases hi : i.1 < n <;> simp only [hi, ↓reduceDIte]; exacts [hf_eq _, heq]⟩
  have hbuild_eq : ∀ {n m : ℕ} (h : n < m),
      (build m).1 ⟨n, h⟩ = (build (n + 1)).1 (Fin.last n) := by
    intro n m; induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro h; by_cases hnm : n = m
      · subst hnm; rfl
      · have hlt : n < m := by omega
        change (if h' : n < m then (build m).1 ⟨n, h'⟩ else _) = _
        simp only [hlt, ↓reduceDIte, ih hlt]
  let e : ℕ → M := fun n ↦ (build (n + 1)).1 (Fin.last n)
  have he_p (n : ℕ) : IsStarProjection (e n) := (build (n + 1)).2.1 (Fin.last n)
  have he_le (n : ℕ) : StarProjection.ProjLe (e n) p := (build (n + 1)).2.2.1 (Fin.last n)
  have he_eq (n : ℕ) : StarProjection.MurrayVonNeumannEquiv (e n) q₀ :=
    (build (n + 1)).2.2.2.2 (Fin.last n)
  have he_orth : ∀ i j : ℕ, i ≠ j → e i * e j = 0 := fun i j hij ↦ by
    dsimp only [e]; rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [← hbuild_eq (Nat.lt_succ_of_lt hlt)]
      exact (build (j + 1)).2.2.2.1 ⟨i, Nat.lt_succ_of_lt hlt⟩ (Fin.last j)
        (Fin.ne_of_val_ne hlt.ne)
    · rw [← hbuild_eq (Nat.lt_succ_of_lt hgt)]
      exact (build (i + 1)).2.2.2.1 (Fin.last i) ⟨j, Nat.lt_succ_of_lt hgt⟩
        (Fin.ne_of_val_ne hgt.ne')
  have he_step (n : ℕ) : StarProjection.MurrayVonNeumannEquiv (e n) (e (n + 1)) :=
    (he_eq n).trans (he_p n) hq₀ (he_p (n + 1)) (he_eq (n + 1)).symm
  let v : ℕ → M := fun n ↦ (he_step n).normalizedWitness
  have hv_src (n : ℕ) : star (v n) * v n = e n :=
    (he_step n).star_normalizedWitness_mul_self (he_p n) (he_p (n + 1))
  have hv_rng (n : ℕ) : v n * star (v n) = e (n + 1) :=
    (he_step n).normalizedWitness_mul_star_self (he_p n) (he_p (n + 1))
  have hv_orth (i j : ℕ) (hij : i ≠ j) :
      (star (v i) * v i) * (star (v j) * v j) = 0 ∧
        (v i * star (v i)) * (v j * star (v j)) = 0 := by
    rw [hv_src i, hv_src j, hv_rng i, hv_rng j]
    exact ⟨he_orth i j hij, he_orth (i + 1) (j + 1) (Nat.succ_ne_succ_iff.mpr hij)⟩
  obtain ⟨W, _, _, hW_src, hW_rng⟩ := exists_sotSum_indexed_partialIsometry v
    (fun n ↦ (he_step n).isPartialIsometry_normalizedWitness (he_p n) (he_p (n + 1))) hv_orth
  let P : M := projSupFamily e
  let Q : M := projSupFamily (fun n ↦ e (n + 1))
  have hP : IsStarProjection P := isStarProjection_projSupFamily e
  have hQ_proj : IsStarProjection Q := isStarProjection_projSupFamily _
  have hsumP (x : H) := projSupFamily_hasSum_of_pairwise_mul_eq_zero e he_p he_orth x
  have hsumQ (x : H) := projSupFamily_hasSum_of_pairwise_mul_eq_zero (fun n ↦ e (n + 1))
    (fun n ↦ he_p (n + 1))
    (fun i j hij ↦ he_orth (i + 1) (j + 1) (Nat.succ_ne_succ_iff.mpr hij)) x
  have hPQ_eq : P = e 0 + Q := by
    apply Subtype.ext; ext x; rw [AddMemClass.coe_add, add_apply]
    have hsumP' : HasSum (fun n ↦ (e (n + 1)).1 x) (P.1 x - (e 0).1 x) := by
      simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1 (f := fun n ↦ (e n).1 x)).mpr
        (hsumP x)
    exact eq_add_of_sub_eq' (hsumP'.unique (hsumQ x))
  have hPp : StarProjection.ProjLe P p := by
    rw [StarProjection.projLe_iff_mul_eq_right hP hp.isStarProjection]; apply Subtype.ext; ext x
    rw [MulMemClass.coe_mul, mul_apply_eq_comp]
    have hsum_pP := (hsumP x).map p.1.toLinearMap p.1.continuous
    have hterm : (⇑p.1.toLinearMap ∘ fun n ↦ (e n).1 x) = fun n ↦ (e n).1 x := funext fun n ↦ by
      have h := congrArg (fun a : M ↦ a.1 x) ((he_le n).mul_eq_right (he_p n) hp.isStarProjection)
      simpa [MulMemClass.coe_mul, mul_apply_eq_comp] using h
    exact (hterm ▸ hsum_pP).unique (hsumP x)
  have he0_Q : e 0 * Q = 0 := by
    apply Subtype.ext; ext x; rw [MulMemClass.coe_mul, mul_apply_eq_comp, ZeroMemClass.coe_zero,
      zero_apply]
    have hsum_eQ := (hsumQ x).map (e 0).1.toLinearMap (e 0).1.continuous
    have hterm : (⇑(e 0).1.toLinearMap ∘ fun n ↦ (e (n + 1)).1 x) = fun _ ↦ 0 := funext fun n ↦ by
      have h := congrArg (fun a : M ↦ a.1 x) (he_orth 0 (n + 1) (Nat.succ_ne_zero n).symm)
      simpa [MulMemClass.coe_mul, mul_apply_eq_comp] using h
    exact (hterm ▸ hsum_eQ).unique hasSum_zero
  have hQ_eq : Q = P - e 0 := eq_sub_of_add_eq' hPQ_eq.symm
  have he0_le_P : StarProjection.ProjLe (e 0) P := by
    rw [StarProjection.projLe_iff, hPQ_eq, mul_add, (he_p 0).isIdempotentElem.eq, he0_Q, add_zero]
  have hQ_le_P : StarProjection.ProjLe Q P := by
    rw [hQ_eq, StarProjection.projLe_iff, sub_mul, hP.isIdempotentElem.eq, he0_le_P.mul_eq]
  have hsub_orth1 : (p - P) * P = 0 := hPp.sub_mul hP hp.isStarProjection
  have hsub_orth2 : (p - P) * Q = 0 := by
    rw [← hQ_le_P.mul_eq_right hQ_proj hP, ← mul_assoc, hsub_orth1, zero_mul]
  have hpe0_equiv : StarProjection.MurrayVonNeumannEquiv ((p - P) + P) ((p - P) + Q) :=
    (StarProjection.murrayVonNeumannEquiv_refl
      (hPp.isStarProjection_sub hP hp.isStarProjection)).add
      (hPp.isStarProjection_sub hP hp.isStarProjection) hP
      (hPp.isStarProjection_sub hP hp.isStarProjection) hQ_proj hsub_orth1 hsub_orth2
      ⟨W, hW_src.trans (congrArg projSupFamily (funext hv_src)),
        hW_rng.trans (congrArg projSupFamily (funext hv_rng))⟩
  have hp_equiv : StarProjection.MurrayVonNeumannEquiv p (p - e 0) := by
    rwa [sub_add_cancel, ← (show p - e 0 = (p - P) + Q by rw [hQ_eq]; abel)] at hpe0_equiv
  have hpe0_le : StarProjection.ProjLe (p - e 0) p := by
    rw [StarProjection.projLe_iff, sub_mul, hp.isStarProjection.isIdempotentElem.eq,
      (he_le 0).mul_eq]
  have he0_zero : e 0 = 0 := sub_eq_self.mp
    (hp.eq_of_projLe_of_equiv ((he_le 0).isStarProjection_sub (he_p 0) hp.isStarProjection)
      hpe0_le hp_equiv)
  exact hq₀0 ((StarProjection.murrayVonNeumannEquiv_zero_left_iff hq₀).mp (he0_zero ▸ he_eq 0))

/-- Every normal faithful semifinite trace on a projection-central von Neumann algebra restricts to
a Murray–von Neumann dimension function on `P(M)`. -/
theorem isDimensionFunction (hτ : IsNormalFaithfulSemifiniteTrace M τ)
    (hPC : StarProjection.IsProjectionCentral M) :
    StarProjection.IsDimensionFunction τ := by
  rw [StarProjection.isDimensionFunction_iff]
  refine ⟨hτ.map_zero, fun _ hp hne ↦ hτ.map_pos_of_ne_zero hp.nonneg hne,
    fun _ _ hp hq _ ↦ hτ.map_add hp.nonneg hq.nonneg, fun _ _ _ _ ⟨v, hv1, hv2⟩ ↦ ?_,
    fun _ hp ↦ hτ.lt_top_of_isFiniteProjection hPC hp⟩
  rw [← hv1, ← hv2, hτ.tracial]

/-- Complement trace identity `τ (1 - p) + τ p = τ 1`. -/
theorem map_one_sub_add (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p : M}
    (hp : IsStarProjection p) : τ (1 - p) + τ p = τ 1 :=
  hτ.map_sub_add_of_projLe hp isStarProjection_one (StarProjection.projLe_one_right p)

/-- Orthogonality criterion: `τ (p * q * p) = 0 ↔ p * q = 0`. -/
theorem map_proj_mul_proj_eq_zero_iff (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : τ (p * q * p) = 0 ↔ p * q = 0 := by
  rw [proj_mul_proj_eq_star_mul hp hq, hτ.map_eq_zero_iff (star_mul_self_nonneg _),
    star_mul_self_eq_zero]
  exact StarProjection.mul_eq_zero_iff_of_isStarProjection hq hp

/-- Upper bound `τ (p * q * p) ≤ τ p` for projections `p, q`. -/
theorem map_proj_mul_proj_le_left (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : τ (p * q * p) ≤ τ p := by
  have hsub : p - p * q * p = p * (1 - q) * p := by
    rw [mul_sub, mul_one, sub_mul, hp.isIdempotentElem.eq]
  exact hτ.mono (proj_mul_proj_nonneg hp hq)
    (sub_nonneg.mp (hsub ▸ proj_mul_proj_nonneg hp hq.one_sub))

/-- Upper bound `τ (p * q * p) ≤ τ q` for projections `p, q`. -/
theorem map_proj_mul_proj_le_right (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : τ (p * q * p) ≤ τ q :=
  (hτ.map_proj_mul_proj_comm hp hq).symm ▸ hτ.map_proj_mul_proj_le_left hq hp

/-- Subprojection criterion on finite projections: if `τ p < ⊤`, then
`τ (p * q * p) = τ p ↔ ProjLe p q`. -/
theorem map_proj_mul_proj_eq_self_iff (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hp_fin : τ p < ⊤) :
    τ (p * q * p) = τ p ↔ StarProjection.ProjLe p q := by
  have hsum : τ (p * q * p) + τ (p * (1 - q) * p) = τ p := by
    rw [← hτ.map_add (proj_mul_proj_nonneg hp hq) (proj_mul_proj_nonneg hp hq.one_sub)]
    congr 1; rw [mul_sub, mul_one, sub_mul, hp.isIdempotentElem.eq, add_sub_cancel]
  constructor
  · intro heq
    have h0 : τ (p * (1 - q) * p) = 0 := (ENNReal.add_right_inj hp_fin.ne).mp <|
      calc τ p + τ (p * (1 - q) * p) = τ (p * q * p) + τ (p * (1 - q) * p) := by rw [heq]
        _ = τ p + 0 := by rw [hsum, add_zero]
    have hmul0 := (hτ.map_proj_mul_proj_eq_zero_iff hp hq.one_sub).mp h0
    rw [StarProjection.projLe_iff]; rw [mul_sub, mul_one, sub_eq_zero] at hmul0; exact hmul0.symm
  · intro hpq; rw [hpq.mul_eq, hp.isIdempotentElem.eq]

end IsNormalFaithfulSemifiniteTrace

end NormalFaithfulSemifiniteTrace

/-! ### Trace Ideal and Complex-Linear Trace Extension -/

section TraceIdeal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trace ideal `𝔪_τ` of a weight `τ : M → ℝ≥0∞`: the `ℂ`-linear span of finite-trace
positive elements. -/
@[expose] noncomputable def traceIdeal (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) : Submodule ℂ M :=
  Submodule.span ℂ {x : M | 0 ≤ x ∧ τ x < ⊤}

lemma traceIdeal_def (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) :
    traceIdeal M τ = Submodule.span ℂ {x : M | 0 ≤ x ∧ τ x < ⊤} := rfl

/-- Predicate asserting that `x : M` belongs to the trace ideal `traceIdeal M τ`. -/
@[expose] def IsTraceClass (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) (x : M) : Prop :=
  x ∈ traceIdeal M τ

lemma isTraceClass_def (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) (x : M) :
    IsTraceClass M τ x = (x ∈ traceIdeal M τ) := rfl

@[simp, grind =]
lemma isTraceClass_iff {M : VonNeumannAlgebra H} {τ : M → ℝ≥0∞} {x : M} :
    IsTraceClass M τ x ↔ x ∈ traceIdeal M τ := Iff.rfl

variable {M : VonNeumannAlgebra H} {τ : M → ℝ≥0∞}

lemma isTraceClass_of_nonneg_of_lt_top {x : M} (hx : 0 ≤ x) (hfin : τ x < ⊤) :
    IsTraceClass M τ x := Submodule.subset_span ⟨hx, hfin⟩

lemma isTraceClass_zero (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) : IsTraceClass M τ 0 :=
  (traceIdeal M τ).zero_mem

lemma IsTraceClass.add {x y : M} (hx : IsTraceClass M τ x) (hy : IsTraceClass M τ y) :
    IsTraceClass M τ (x + y) := (traceIdeal M τ).add_mem hx hy

lemma IsTraceClass.sub {x y : M} (hx : IsTraceClass M τ x) (hy : IsTraceClass M τ y) :
    IsTraceClass M τ (x - y) := (traceIdeal M τ).sub_mem hx hy

lemma IsTraceClass.smul (c : ℂ) {x : M} (hx : IsTraceClass M τ x) :
    IsTraceClass M τ (c • x) := (traceIdeal M τ).smul_mem c hx

private lemma trace_add_lt_top (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x y : M}
    (hx : 0 ≤ x) (hfx : τ x < ⊤) (hy : 0 ≤ y) (hfy : τ y < ⊤) : τ (x + y) < ⊤ := by
  rw [hτ.map_add hx hy]; exact ENNReal.add_lt_top.mpr ⟨hfx, hfy⟩

private lemma trace_nnreal_smul_lt_top (hτ : IsNormalFaithfulSemifiniteTrace M τ) (r : ℝ≥0) {x : M}
    (hx : 0 ≤ x) (hfx : τ x < ⊤) : τ ((r : ℂ) • x) < ⊤ := by
  rw [hτ.map_smul r hx]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfx

private lemma complex_smul_decomp (c : ℂ) (a b : M) :
    c • (a + Complex.I • b) = ((c.re : ℂ) • a + ((-c.im : ℝ) : ℂ) • b) +
      Complex.I • ((c.im : ℂ) • a + (c.re : ℂ) • b) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_add,
    smul_smul, smul_smul, Complex.ofReal_neg,
    show (c.im : ℂ) * Complex.I * Complex.I = -((c.im : ℂ)) by
      rw [mul_assoc, Complex.I_mul_I, mul_neg_one],
    mul_comm (c.re : ℂ) Complex.I, mul_comm (c.im : ℂ) Complex.I]
  abel

private lemma realTracePart_smul (hτ : IsNormalFaithfulSemifiniteTrace M τ) (r : ℝ) {x y : M}
    (hx : 0 ≤ x) (hfx : τ x < ⊤) (hy : 0 ≤ y) (hfy : τ y < ⊤) :
    ∃ u v : M, 0 ≤ u ∧ τ u < ⊤ ∧ 0 ≤ v ∧ τ v < ⊤ ∧ (r : ℂ) • (x - y) = u - v ∧
      (τ u).toReal - (τ v).toReal = r * ((τ x).toReal - (τ y).toReal) := by
  by_cases hr : 0 ≤ r
  · let r₀ : ℝ≥0 := ⟨r, hr⟩
    refine ⟨(r₀ : ℂ) • x, (r₀ : ℂ) • y, nnreal_smul_nonneg r₀ hx,
      trace_nnreal_smul_lt_top hτ r₀ hx hfx, nnreal_smul_nonneg r₀ hy,
      trace_nnreal_smul_lt_top hτ r₀ hy hfy, by rw [smul_sub]; rfl, ?_⟩
    rw [hτ.map_smul r₀ hx, hτ.map_smul r₀ hy, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal]; change r * (τ x).toReal - r * (τ y).toReal = _; ring
  · let r₀ : ℝ≥0 := ⟨-r, by linarith⟩
    have hrc : (r : ℂ) = -((r₀ : ℂ)) := by
      change (r : ℂ) = -((-r : ℝ) : ℂ); rw [Complex.ofReal_neg, neg_neg]
    refine ⟨(r₀ : ℂ) • y, (r₀ : ℂ) • x, nnreal_smul_nonneg r₀ hy,
      trace_nnreal_smul_lt_top hτ r₀ hy hfy, nnreal_smul_nonneg r₀ hx,
      trace_nnreal_smul_lt_top hτ r₀ hx hfx, by rw [hrc, neg_smul, smul_sub, neg_sub], ?_⟩
    rw [hτ.map_smul r₀ hy, hτ.map_smul r₀ hx, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal]; change (-r) * (τ y).toReal - (-r) * (τ x).toReal = _; ring

private lemma traceIdeal_eq_decomp (hτ : IsNormalFaithfulSemifiniteTrace M τ) {z : M}
    (hz : z ∈ traceIdeal M τ) :
    ∃ x₁ y₁ x₂ y₂ : M, 0 ≤ x₁ ∧ τ x₁ < ⊤ ∧ 0 ≤ y₁ ∧ τ y₁ < ⊤ ∧
      0 ≤ x₂ ∧ τ x₂ < ⊤ ∧ 0 ≤ y₂ ∧ τ y₂ < ⊤ ∧ z = (x₁ - y₁) + Complex.I • (x₂ - y₂) := by
  let R : Set M := {a | ∃ x y : M, 0 ≤ x ∧ τ x < ⊤ ∧ 0 ≤ y ∧ τ y < ⊤ ∧ a = x - y}
  have hR0 : (0 : M) ∈ R := ⟨0, 0, le_rfl, by simp [hτ.map_zero], le_rfl, by simp [hτ.map_zero],
    by simp⟩
  have hRadd : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R := by
    rintro _ ⟨x₁, y₁, hx₁, hfx₁, hy₁, hfy₁, rfl⟩ _ ⟨x₂, y₂, hx₂, hfx₂, hy₂, hfy₂, rfl⟩
    exact ⟨x₁ + x₂, y₁ + y₂, add_nonneg hx₁ hx₂, trace_add_lt_top hτ hx₁ hfx₁ hx₂ hfx₂,
      add_nonneg hy₁ hy₂, trace_add_lt_top hτ hy₁ hfy₁ hy₂ hfy₂, by abel⟩
  have hRsmul : ∀ (r : ℝ), ∀ a ∈ R, (r : ℂ) • a ∈ R := by
    rintro r _ ⟨x, y, hx, hfx, hy, hfy, rfl⟩
    obtain ⟨u, v, hu, hfu, hv, hfv, heq, -⟩ := realTracePart_smul hτ r hx hfx hy hfy
    exact ⟨u, v, hu, hfu, hv, hfv, heq⟩
  let S : Submodule ℂ M :=
    { carrier := {w | ∃ a ∈ R, ∃ b ∈ R, w = a + Complex.I • b}
      zero_mem' := ⟨0, hR0, 0, hR0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, hRadd _ ha₁ _ ha₂, b₁ + b₂, hRadd _ hb₁ _ hb₂, by rw [smul_add]; abel⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨_, hRadd _ (hRsmul c.re a ha) _ (hRsmul (-c.im) b hb),
          _, hRadd _ (hRsmul c.im a ha) _ (hRsmul c.re b hb), complex_smul_decomp c a b⟩ }
  have hle : traceIdeal M τ ≤ S := by
    rw [traceIdeal_def, Submodule.span_le]; rintro x ⟨hx, hfx⟩
    exact ⟨x, ⟨x, 0, hx, hfx, le_rfl, by simp [hτ.map_zero], by simp⟩, 0, hR0, by simp⟩
  rcases hle hz with ⟨_, ⟨x₁, y₁, hx₁, hfx₁, hy₁, hfy₁, rfl⟩,
    _, ⟨x₂, y₂, hx₂, hfx₂, hy₂, hfy₂, rfl⟩, rfl⟩
  exact ⟨x₁, y₁, x₂, y₂, hx₁, hfx₁, hy₁, hfy₁, hx₂, hfx₂, hy₂, hfy₂, rfl⟩

private lemma realTraceVal_wellDefined (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x₁ y₁ x₂ y₂ : M}
    (hx₁ : 0 ≤ x₁) (hfx₁ : τ x₁ < ⊤) (hy₁ : 0 ≤ y₁) (hfy₁ : τ y₁ < ⊤)
    (hx₂ : 0 ≤ x₂) (hfx₂ : τ x₂ < ⊤) (hy₂ : 0 ≤ y₂) (hfy₂ : τ y₂ < ⊤) (heq : x₁ - y₁ = x₂ - y₂) :
    (τ x₁).toReal - (τ y₁).toReal = (τ x₂).toReal - (τ y₂).toReal := by
  have hadd : x₁ + y₂ = x₂ + y₁ := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using congrArg (· + (y₁ + y₂)) heq
  have hreal := congrArg ENNReal.toReal
    (show τ x₁ + τ y₂ = τ x₂ + τ y₁ by rw [← hτ.map_add hx₁ hy₂, hadd, hτ.map_add hx₂ hy₁])
  rw [ENNReal.toReal_add hfx₁.ne hfy₂.ne, ENNReal.toReal_add hfx₂.ne hfy₁.ne] at hreal; linarith

private lemma selfAdjoint_decomp_unique {a₁ b₁ a₂ b₂ : M}
    (ha₁ : IsSelfAdjoint a₁) (hb₁ : IsSelfAdjoint b₁)
    (ha₂ : IsSelfAdjoint a₂) (hb₂ : IsSelfAdjoint b₂)
    (heq : a₁ + Complex.I • b₁ = a₂ + Complex.I • b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hstar := congrArg star heq
  simp only [star_add, star_smul, Complex.star_def, Complex.conj_I,
    ha₁.star_eq, hb₁.star_eq, ha₂.star_eq, hb₂.star_eq, neg_smul] at hstar
  have ha : (2 : ℂ) • a₁ = (2 : ℂ) • a₂ := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul, add_smul, one_smul]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using congrArg₂ (· + ·) heq hstar
  have ha_eq : a₁ = a₂ := smul_right_injective M (by norm_num : (2 : ℂ) ≠ 0) ha
  rw [ha_eq, add_right_inj] at heq
  exact ⟨ha_eq, smul_right_injective M Complex.I_ne_zero heq⟩

private noncomputable def traceLinFun (hτ : IsNormalFaithfulSemifiniteTrace M τ)
    (z : traceIdeal M τ) : ℂ :=
  let h := traceIdeal_eq_decomp hτ z.2
  (((τ h.choose).toReal - (τ h.choose_spec.choose).toReal : ℝ) : ℂ) +
    Complex.I * (((τ h.choose_spec.choose_spec.choose).toReal -
      (τ h.choose_spec.choose_spec.choose_spec.choose).toReal : ℝ) : ℂ)

private lemma traceLinFun_eq (hτ : IsNormalFaithfulSemifiniteTrace M τ) (z : traceIdeal M τ)
    {x₁ y₁ x₂ y₂ : M} (hx₁ : 0 ≤ x₁) (hfx₁ : τ x₁ < ⊤) (hy₁ : 0 ≤ y₁) (hfy₁ : τ y₁ < ⊤)
    (hx₂ : 0 ≤ x₂) (hfx₂ : τ x₂ < ⊤) (hy₂ : 0 ≤ y₂) (hfy₂ : τ y₂ < ⊤)
    (hz : z.1 = (x₁ - y₁) + Complex.I • (x₂ - y₂)) :
    traceLinFun hτ z = (((τ x₁).toReal - (τ y₁).toReal : ℝ) : ℂ) +
      Complex.I * (((τ x₂).toReal - (τ y₂).toReal : ℝ) : ℂ) := by
  dsimp only [traceLinFun]
  set h := traceIdeal_eq_decomp hτ z.2
  have hs := h.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨heq1, heq2⟩ := selfAdjoint_decomp_unique
    (hs.1.isSelfAdjoint.sub hs.2.2.1.isSelfAdjoint)
    (hs.2.2.2.2.1.isSelfAdjoint.sub hs.2.2.2.2.2.2.1.isSelfAdjoint)
    (hx₁.isSelfAdjoint.sub hy₁.isSelfAdjoint) (hx₂.isSelfAdjoint.sub hy₂.isSelfAdjoint)
    (hs.2.2.2.2.2.2.2.2.symm.trans hz)
  rw [realTraceVal_wellDefined hτ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hx₁ hfx₁ hy₁ hfy₁ heq1,
    realTraceVal_wellDefined hτ hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1
      hx₂ hfx₂ hy₂ hfy₂ heq2]

/-- The unique `ℂ`-linear trace functional on `traceIdeal M τ` extending `x ↦ (τ x).toReal` on
positive elements of finite trace. -/
noncomputable def traceLin (hτ : IsNormalFaithfulSemifiniteTrace M τ) : traceIdeal M τ →ₗ[ℂ] ℂ where
  toFun := traceLinFun hτ
  map_add' z w := by
    obtain ⟨x₁, y₁, x₂, y₂, hx₁, hfx₁, hy₁, hfy₁, hx₂, hfx₂, hy₂, hfy₂, hz⟩ :=
      traceIdeal_eq_decomp hτ z.2
    obtain ⟨u₁, v₁, u₂, v₂, hu₁, hfu₁, hv₁, hfv₁, hu₂, hfu₂, hv₂, hfv₂, hw⟩ :=
      traceIdeal_eq_decomp hτ w.2
    have hzw : (z + w).1 = ((x₁ + u₁) - (y₁ + v₁)) + Complex.I • ((x₂ + u₂) - (y₂ + v₂)) := by
      change z.1 + w.1 = _
      rw [hz, hw, smul_sub, smul_sub, smul_sub, smul_add, smul_add]; abel
    rw [traceLinFun_eq hτ z hx₁ hfx₁ hy₁ hfy₁ hx₂ hfx₂ hy₂ hfy₂ hz,
      traceLinFun_eq hτ w hu₁ hfu₁ hv₁ hfv₁ hu₂ hfu₂ hv₂ hfv₂ hw,
      traceLinFun_eq hτ (z + w) (add_nonneg hx₁ hu₁) (trace_add_lt_top hτ hx₁ hfx₁ hu₁ hfu₁)
        (add_nonneg hy₁ hv₁) (trace_add_lt_top hτ hy₁ hfy₁ hv₁ hfv₁)
        (add_nonneg hx₂ hu₂) (trace_add_lt_top hτ hx₂ hfx₂ hu₂ hfu₂)
        (add_nonneg hy₂ hv₂) (trace_add_lt_top hτ hy₂ hfy₂ hv₂ hfv₂) hzw,
      hτ.map_add hx₁ hu₁, hτ.map_add hy₁ hv₁, hτ.map_add hx₂ hu₂, hτ.map_add hy₂ hv₂,
      ENNReal.toReal_add hfx₁.ne hfu₁.ne, ENNReal.toReal_add hfy₁.ne hfv₁.ne,
      ENNReal.toReal_add hfx₂.ne hfu₂.ne, ENNReal.toReal_add hfy₂.ne hfv₂.ne]
    push_cast; ring
  map_smul' c z := by
    obtain ⟨x₁, y₁, x₂, y₂, hx₁, hfx₁, hy₁, hfy₁, hx₂, hfx₂, hy₂, hfy₂, hz⟩ :=
      traceIdeal_eq_decomp hτ z.2
    obtain ⟨p₁, q₁, hp₁, hfp₁, hq₁, hfq₁, heq₁, htr₁⟩ :=
      realTracePart_smul hτ c.re hx₁ hfx₁ hy₁ hfy₁
    obtain ⟨p₂, q₂, hp₂, hfp₂, hq₂, hfq₂, heq₂, htr₂⟩ :=
      realTracePart_smul hτ (-c.im) hx₂ hfx₂ hy₂ hfy₂
    obtain ⟨p₃, q₃, hp₃, hfp₃, hq₃, hfq₃, heq₃, htr₃⟩ :=
      realTracePart_smul hτ c.im hx₁ hfx₁ hy₁ hfy₁
    obtain ⟨p₄, q₄, hp₄, hfp₄, hq₄, hfq₄, heq₄, htr₄⟩ :=
      realTracePart_smul hτ c.re hx₂ hfx₂ hy₂ hfy₂
    have hcz : (c • z).1 = ((p₁ + p₂) - (q₁ + q₂)) + Complex.I • ((p₃ + p₄) - (q₃ + q₄)) := by
      change c • z.1 = _; rw [hz, complex_smul_decomp, heq₁, heq₂, heq₃, heq₄]
      congr 1; · abel
      · congr 1; abel
    rw [traceLinFun_eq hτ z hx₁ hfx₁ hy₁ hfy₁ hx₂ hfx₂ hy₂ hfy₂ hz, RingHom.id_apply,
      traceLinFun_eq hτ (c • z) (add_nonneg hp₁ hp₂) (trace_add_lt_top hτ hp₁ hfp₁ hp₂ hfp₂)
        (add_nonneg hq₁ hq₂) (trace_add_lt_top hτ hq₁ hfq₁ hq₂ hfq₂)
        (add_nonneg hp₃ hp₄) (trace_add_lt_top hτ hp₃ hfp₃ hp₄ hfp₄)
        (add_nonneg hq₃ hq₄) (trace_add_lt_top hτ hq₃ hfq₃ hq₄ hfq₄) hcz,
      hτ.map_add hp₁ hp₂, hτ.map_add hq₁ hq₂, hτ.map_add hp₃ hp₄, hτ.map_add hq₃ hq₄,
      ENNReal.toReal_add hfp₁.ne hfp₂.ne, ENNReal.toReal_add hfq₁.ne hfq₂.ne,
      ENNReal.toReal_add hfp₃.ne hfp₄.ne, ENNReal.toReal_add hfq₃.ne hfq₄.ne]
    have hre : (τ p₁).toReal + (τ p₂).toReal - ((τ q₁).toReal + (τ q₂).toReal) =
        c.re * ((τ x₁).toReal - (τ y₁).toReal) - c.im * ((τ x₂).toReal - (τ y₂).toReal) := by
      linarith
    have him : (τ p₃).toReal + (τ p₄).toReal - ((τ q₃).toReal + (τ q₄).toReal) =
        c.im * ((τ x₁).toReal - (τ y₁).toReal) + c.re * ((τ x₂).toReal - (τ y₂).toReal) := by
      linarith
    rw [hre, him, smul_eq_mul]; conv_rhs => rw [← Complex.re_add_im c]
    push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- Evaluation of `traceLin` on a positive element of finite trace. -/
theorem traceLin_of_nonneg (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x : M}
    (hx : 0 ≤ x) (hfin : τ x < ⊤) :
    traceLin hτ ⟨x, isTraceClass_of_nonneg_of_lt_top hx hfin⟩ = ((τ x).toReal : ℂ) := by
  have hz0 : τ 0 < ⊤ := by simp [hτ.map_zero]
  let z : traceIdeal M τ := ⟨x, isTraceClass_iff.mp (isTraceClass_of_nonneg_of_lt_top hx hfin)⟩
  change traceLinFun hτ z = _
  rw [traceLinFun_eq hτ z hx hfin le_rfl hz0 le_rfl hz0 le_rfl hz0 (by simp [z]), hτ.map_zero]; simp

/-- Complex-valued trace wrapper extending `traceLin` by `0` outside `traceIdeal M τ`. All lemmas
below require explicit `IsTraceClass` or finite-trace guards. -/
noncomputable def finTrace (hτ : IsNormalFaithfulSemifiniteTrace M τ) (x : M) : ℂ := by
  classical exact if hx : x ∈ traceIdeal M τ then traceLin hτ ⟨x, hx⟩ else 0

/-- Definitional unfolding of `finTrace`. -/
lemma finTrace_def (hτ : IsNormalFaithfulSemifiniteTrace M τ) (x : M) :
    finTrace hτ x =
      @dite ℂ (x ∈ traceIdeal M τ) (Classical.propDecidable _)
        (fun hx ↦ traceLin hτ ⟨x, hx⟩) (fun _ ↦ 0) := by
  classical unfold finTrace; rfl

lemma finTrace_eq_traceLin (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x : M}
    (hx : IsTraceClass M τ x) : finTrace hτ x = traceLin hτ ⟨x, hx⟩ := by
  classical unfold finTrace; simp [isTraceClass_iff.mp hx]

@[simp]
lemma finTrace_zero (hτ : IsNormalFaithfulSemifiniteTrace M τ) : finTrace hτ 0 = 0 := by
  rw [finTrace_eq_traceLin hτ (isTraceClass_zero M τ)]; exact map_zero (traceLin hτ)

lemma finTrace_of_nonneg (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x : M}
    (hx : 0 ≤ x) (hfin : τ x < ⊤) : finTrace hτ x = ((τ x).toReal : ℂ) := by
  rw [finTrace_eq_traceLin hτ (isTraceClass_of_nonneg_of_lt_top hx hfin)]
  exact traceLin_of_nonneg hτ hx hfin

lemma finTrace_add (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x y : M}
    (hx : IsTraceClass M τ x) (hy : IsTraceClass M τ y) :
    finTrace hτ (x + y) = finTrace hτ x + finTrace hτ y := by
  rw [finTrace_eq_traceLin hτ (hx.add hy), finTrace_eq_traceLin hτ hx, finTrace_eq_traceLin hτ hy]
  exact (traceLin hτ).map_add ⟨x, isTraceClass_iff.mp hx⟩ ⟨y, isTraceClass_iff.mp hy⟩

lemma finTrace_smul (hτ : IsNormalFaithfulSemifiniteTrace M τ) (c : ℂ) {x : M}
    (hx : IsTraceClass M τ x) : finTrace hτ (c • x) = c * finTrace hτ x := by
  rw [finTrace_eq_traceLin hτ (hx.smul c), finTrace_eq_traceLin hτ hx]
  exact (traceLin hτ).map_smul c ⟨x, isTraceClass_iff.mp hx⟩

lemma finTrace_sub (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x y : M}
    (hx : IsTraceClass M τ x) (hy : IsTraceClass M τ y) :
    finTrace hτ (x - y) = finTrace hτ x - finTrace hτ y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, finTrace_add hτ hx (hy.smul (-1)),
    finTrace_smul hτ (-1) hy]; ring

lemma IsTraceClass.star (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x : M}
    (hx : IsTraceClass M τ x) : IsTraceClass M τ (star x) := by
  obtain ⟨x₁, y₁, x₂, y₂, hx₁, hfx₁, hy₁, hfy₁, hx₂, hfx₂, hy₂, hfy₂, rfl⟩ :=
    traceIdeal_eq_decomp hτ hx
  rw [star_add, star_smul, Complex.star_def, Complex.conj_I,
    (hx₁.isSelfAdjoint.sub hy₁.isSelfAdjoint).star_eq,
    (hx₂.isSelfAdjoint.sub hy₂.isSelfAdjoint).star_eq]
  exact ((isTraceClass_of_nonneg_of_lt_top hx₁ hfx₁).sub
    (isTraceClass_of_nonneg_of_lt_top hy₁ hfy₁)).add
    (((isTraceClass_of_nonneg_of_lt_top hx₂ hfx₂).sub
      (isTraceClass_of_nonneg_of_lt_top hy₂ hfy₂)).smul (-Complex.I))

lemma finTrace_star (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x : M}
    (hx : IsTraceClass M τ x) : finTrace hτ (star x) = star (finTrace hτ x) := by
  obtain ⟨x₁, y₁, x₂, y₂, hx₁, hfx₁, hy₁, hfy₁, hx₂, hfx₂, hy₂, hfy₂, rfl⟩ :=
    traceIdeal_eq_decomp hτ hx
  have ha1 := isTraceClass_of_nonneg_of_lt_top hx₁ hfx₁
  have hb1 := isTraceClass_of_nonneg_of_lt_top hy₁ hfy₁
  have ha2 := isTraceClass_of_nonneg_of_lt_top hx₂ hfx₂
  have hb2 := isTraceClass_of_nonneg_of_lt_top hy₂ hfy₂
  rw [star_add, star_smul, Complex.star_def, Complex.conj_I,
    (hx₁.isSelfAdjoint.sub hy₁.isSelfAdjoint).star_eq,
    (hx₂.isSelfAdjoint.sub hy₂.isSelfAdjoint).star_eq,
    finTrace_add hτ (ha1.sub hb1) ((ha2.sub hb2).smul (-Complex.I)),
    finTrace_add hτ (ha1.sub hb1) ((ha2.sub hb2).smul Complex.I),
    finTrace_smul hτ (-Complex.I) (ha2.sub hb2), finTrace_smul hτ Complex.I (ha2.sub hb2),
    finTrace_sub hτ ha1 hb1, finTrace_sub hτ ha2 hb2,
    finTrace_of_nonneg hτ hx₁ hfx₁, finTrace_of_nonneg hτ hy₁ hfy₁,
    finTrace_of_nonneg hτ hx₂ hfx₂, finTrace_of_nonneg hτ hy₂ hfy₂]; simp

private lemma polarization_star_mul (u v : M) :
    (4 : ℂ) • (star u * v) =
      (star (v + u) * (v + u) - star (v - u) * (v - u)) +
        Complex.I • (star (v + Complex.I • u) * (v + Complex.I • u) -
          star (v - Complex.I • u) * (v - Complex.I • u)) := by
  have h1 : star (v + u) * (v + u) - star (v - u) * (v - u) =
      (star v * u + star v * u) + (star u * v + star u * v) := by
    simp only [star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub]; abel
  have h2 : star (v + Complex.I • u) * (v + Complex.I • u) -
      star (v - Complex.I • u) * (v - Complex.I • u) =
      Complex.I • (star v * u + star v * u) - Complex.I • (star u * v + star u * v) := by
    simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I, add_mul, sub_mul,
      mul_add, mul_sub, mul_smul_comm, neg_smul, neg_mul, smul_mul_assoc, smul_add, smul_sub,
      smul_neg, smul_smul, Complex.I_mul_I, neg_neg, one_smul]; abel
  rw [h1, h2, smul_sub, smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_one_smul,
    show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]; abel

private lemma trace_star_mul_add_lt_top (hτ : IsNormalFaithfulSemifiniteTrace M τ) {u v : M}
    (hu : τ (star u * u) < ⊤) (hv : τ (star v * v) < ⊤) : τ (star (u + v) * (u + v)) < ⊤ := by
  have hpara : star (u + v) * (u + v) + star (u - v) * (u - v) =
      ((2 : ℝ≥0) : ℂ) • (star u * u) + ((2 : ℝ≥0) : ℂ) • (star v * v) := by
    simp only [star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub,
      NNReal.coe_ofNat, Complex.ofReal_ofNat, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    abel
  exact lt_of_le_of_lt (hτ.mono (star_mul_self_nonneg _)
      (hpara ▸ le_add_of_nonneg_right (star_mul_self_nonneg (u - v)))) <|
    trace_add_lt_top hτ (nnreal_smul_nonneg 2 (star_mul_self_nonneg u))
      (trace_nnreal_smul_lt_top hτ 2 (star_mul_self_nonneg u) hu)
      (nnreal_smul_nonneg 2 (star_mul_self_nonneg v))
      (trace_nnreal_smul_lt_top hτ 2 (star_mul_self_nonneg v) hv)

private lemma trace_star_mul_smul_lt_top (hτ : IsNormalFaithfulSemifiniteTrace M τ) {u : M} (c : ℂ)
    (hu : τ (star u * u) < ⊤) : τ (star (c • u) * (c • u)) < ⊤ := by
  have heq : star (c • u) * (c • u) = ((‖c‖₊ ^ 2 : ℝ≥0) : ℂ) • (star u * u) := by
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
      Complex.conj_mul', NNReal.coe_pow, Complex.ofReal_pow, coe_nnNorm]
  exact heq ▸ trace_nnreal_smul_lt_top hτ (‖c‖₊ ^ 2) (star_mul_self_nonneg u) hu

private lemma polarization_terms_lt_top (hτ : IsNormalFaithfulSemifiniteTrace M τ) {u v : M}
    (hu : τ (star u * u) < ⊤) (hv : τ (star v * v) < ⊤) :
    τ (star (v + u) * (v + u)) < ⊤ ∧ τ (star (v - u) * (v - u)) < ⊤ ∧
      τ (star (v + Complex.I • u) * (v + Complex.I • u)) < ⊤ ∧
      τ (star (v - Complex.I • u) * (v - Complex.I • u)) < ⊤ :=
  ⟨trace_star_mul_add_lt_top hτ hv hu,
   by rw [sub_eq_add_neg, ← neg_one_smul ℂ u]
      exact trace_star_mul_add_lt_top hτ hv (trace_star_mul_smul_lt_top hτ (-1) hu),
   trace_star_mul_add_lt_top hτ hv (trace_star_mul_smul_lt_top hτ Complex.I hu),
   by rw [sub_eq_add_neg, ← neg_smul]
      exact trace_star_mul_add_lt_top hτ hv (trace_star_mul_smul_lt_top hτ (-Complex.I) hu)⟩

/-- The product of two Hilbert–Schmidt elements is trace-class. -/
theorem isTraceClass_mul_of_hilbertSchmidt (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x y : M}
    (hx : τ (star x * x) < ⊤) (hy : τ (star y * y) < ⊤) : IsTraceClass M τ (x * y) := by
  have hx' : τ (star (star x) * star x) < ⊤ := by rw [star_star, hτ.map_mul_star_self_eq]; exact hx
  obtain ⟨hf1, hf2, hf3, hf4⟩ := polarization_terms_lt_top hτ hx' hy
  have ht1 := isTraceClass_of_nonneg_of_lt_top (star_mul_self_nonneg (y + star x)) hf1
  have ht2 := isTraceClass_of_nonneg_of_lt_top (star_mul_self_nonneg (y - star x)) hf2
  have ht3 := isTraceClass_of_nonneg_of_lt_top (star_mul_self_nonneg (y + Complex.I • star x)) hf3
  have ht4 := isTraceClass_of_nonneg_of_lt_top (star_mul_self_nonneg (y - Complex.I • star x)) hf4
  have h4xy : IsTraceClass M τ ((4 : ℂ) • (x * y)) := by
    have hpol := polarization_star_mul (star x) y; rw [star_star] at hpol; rw [hpol]
    exact (ht1.sub ht2).add ((ht3.sub ht4).smul Complex.I)
  rw [show x * y = (4⁻¹ : ℂ) • ((4 : ℂ) • (x * y)) by rw [smul_smul]; norm_num]
  exact h4xy.smul (4⁻¹ : ℂ)

private lemma four_mul_finTrace_star_mul (hτ : IsNormalFaithfulSemifiniteTrace M τ) {u v : M}
    (hu : τ (star u * u) < ⊤) (hv : τ (star v * v) < ⊤) :
    (4 : ℂ) * finTrace hτ (star u * v) =
      (((τ (star (v + u) * (v + u))).toReal : ℂ) -
        ((τ (star (v - u) * (v - u))).toReal : ℂ)) +
      Complex.I * (((τ (star (v + Complex.I • u) * (v + Complex.I • u))).toReal : ℂ) -
        ((τ (star (v - Complex.I • u) * (v - Complex.I • u))).toReal : ℂ)) := by
  have hu' : τ (star (star u) * star u) < ⊤ := by rw [star_star, hτ.map_mul_star_self_eq]; exact hu
  obtain ⟨hf1, hf2, hf3, hf4⟩ := polarization_terms_lt_top hτ hu hv
  have ht1 := isTraceClass_of_nonneg_of_lt_top (star_mul_self_nonneg (v + u)) hf1
  have ht2 := isTraceClass_of_nonneg_of_lt_top (star_mul_self_nonneg (v - u)) hf2
  have ht3 := isTraceClass_of_nonneg_of_lt_top (star_mul_self_nonneg (v + Complex.I • u)) hf3
  have ht4 := isTraceClass_of_nonneg_of_lt_top (star_mul_self_nonneg (v - Complex.I • u)) hf4
  rw [← finTrace_smul hτ 4 (isTraceClass_mul_of_hilbertSchmidt hτ hu' hv),
    polarization_star_mul u v, finTrace_add hτ (ht1.sub ht2) ((ht3.sub ht4).smul Complex.I),
    finTrace_sub hτ ht1 ht2, finTrace_smul hτ Complex.I (ht3.sub ht4), finTrace_sub hτ ht3 ht4,
    finTrace_of_nonneg hτ (star_mul_self_nonneg _) hf1,
    finTrace_of_nonneg hτ (star_mul_self_nonneg _) hf2,
    finTrace_of_nonneg hτ (star_mul_self_nonneg _) hf3,
    finTrace_of_nonneg hτ (star_mul_self_nonneg _) hf4]

/-- Traciality of `finTrace` on products of Hilbert–Schmidt elements. -/
theorem finTrace_mul_comm_of_hilbertSchmidt (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x y : M}
    (hx : τ (star x * x) < ⊤) (hy : τ (star y * y) < ⊤) :
    finTrace hτ (x * y) = finTrace hτ (y * x) := by
  have hx' : τ (star (star x) * star x) < ⊤ := by rw [star_star, hτ.map_mul_star_self_eq]; exact hx
  have hy' : τ (star (star y) * star y) < ⊤ := by rw [star_star, hτ.map_mul_star_self_eq]; exact hy
  have hL := four_mul_finTrace_star_mul hτ hx' hy
  have hR := four_mul_finTrace_star_mul hτ hy' hx
  rw [star_star] at hL hR
  have hunit : ∀ c : ℂ, c * star c = 1 →
      τ (star (y + c • star x) * (y + c • star x)) =
        τ (star (x + c • star y) * (x + c • star y)) := fun c hc ↦ by
    have h1 : y + c • star x = c • star (x + c • star y) := by
      rw [star_add, star_smul, star_star, smul_add, smul_smul, hc, one_smul, add_comm]
    rw [hτ.tracial, h1, star_smul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul,
      hc, one_smul]
  have ht1 : τ (star (y + star x) * (y + star x)) = τ (star (x + star y) * (x + star y)) := by
    have h := hunit 1 (by simp); rwa [one_smul, one_smul] at h
  have ht2 : τ (star (y - star x) * (y - star x)) = τ (star (x - star y) * (x - star y)) := by
    have h := hunit (-1) (by simp)
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  have ht3 := hunit Complex.I (by simp [Complex.I_mul_I])
  have ht4 : τ (star (y - Complex.I • star x) * (y - Complex.I • star x)) =
      τ (star (x - Complex.I • star y) * (x - Complex.I • star y)) := by
    have h := hunit (-Complex.I) (by simp [Complex.I_mul_I])
    rwa [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by rw [hL, hR, ht1, ht2, ht3, ht4])

private lemma trace_proj_mul_hilbertSchmidt_lt_top (hτ : IsNormalFaithfulSemifiniteTrace M τ)
    {p : M} (hp : IsStarProjection p) (hp_fin : τ p < ⊤) (a : M) :
    τ (star (p * a) * (p * a)) < ⊤ ∧ τ (star (a * p) * (a * p)) < ⊤ := by
  have hbound : ∀ {b : M}, 0 ≤ b → τ (p * b * p) < ⊤ := fun {b} hb ↦
    lt_of_le_of_lt
      (hτ.mono (by simpa [hp.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hb p)
        (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul, hp.isIdempotentElem.eq,
              coe_nnNorm] using hp.isSelfAdjoint.conjugate_le_conjugate
              hb.isSelfAdjoint.le_algebraMap_norm_self))
      (trace_nnreal_smul_lt_top hτ ‖b‖₊ hp.nonneg hp_fin)
  exact ⟨by rw [hτ.tracial, show (p * a) * star (p * a) = p * (a * star a) * p by
              rw [star_mul, hp.isSelfAdjoint.star_eq]; simp only [mul_assoc]]
            exact hbound (mul_star_self_nonneg a),
         by rw [show star (a * p) * (a * p) = p * (star a * a) * p by
              rw [star_mul, hp.isSelfAdjoint.star_eq]; simp only [mul_assoc]]
            exact hbound (star_mul_self_nonneg a)⟩

/-- Left and right multiples of any element by a finite-trace projection are trace-class. -/
theorem isTraceClass_mul_of_proj_lt_top (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p : M}
    (hp : IsStarProjection p) (hp_fin : τ p < ⊤) (a : M) :
    IsTraceClass M τ (p * a) ∧ IsTraceClass M τ (a * p) := by
  have hp_hs : τ (star p * p) < ⊤ := by
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]; exact hp_fin
  obtain ⟨hpa, hap⟩ := trace_proj_mul_hilbertSchmidt_lt_top hτ hp hp_fin a
  exact ⟨by rw [show p * a = p * (p * a) by rw [← mul_assoc, hp.isIdempotentElem.eq]]
            exact isTraceClass_mul_of_hilbertSchmidt hτ hp_hs hpa,
         by rw [show a * p = (a * p) * p by rw [mul_assoc, hp.isIdempotentElem.eq]]
            exact isTraceClass_mul_of_hilbertSchmidt hτ hap hp_hs⟩

/-- For a finite-trace projection `p` and any `a : M`, `finTrace hτ (p * a) = finTrace hτ (a * p)`
and `finTrace hτ (p * a) = finTrace hτ (p * a * p)`. -/
theorem finTrace_mul_comm_of_proj (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p : M}
    (hp : IsStarProjection p) (hp_fin : τ p < ⊤) (a : M) :
    finTrace hτ (p * a) = finTrace hτ (a * p) ∧ finTrace hτ (p * a) = finTrace hτ (p * a * p) := by
  have hp_hs : τ (star p * p) < ⊤ := by
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]; exact hp_fin
  obtain ⟨hpa, hap⟩ := trace_proj_mul_hilbertSchmidt_lt_top hτ hp hp_fin a
  have h1 : finTrace hτ (p * a) = finTrace hτ (p * a * p) := by
    conv_lhs => rw [show p * a = p * (p * a) by rw [← mul_assoc, hp.isIdempotentElem.eq]]
    exact finTrace_mul_comm_of_hilbertSchmidt hτ hp_hs hpa
  have h2 : finTrace hτ (a * p) = finTrace hτ (p * a * p) := by
    conv_lhs => rw [show a * p = (a * p) * p by rw [mul_assoc, hp.isIdempotentElem.eq]]
    rw [finTrace_mul_comm_of_hilbertSchmidt hτ hap hp_hs, mul_assoc]
  exact ⟨h1.trans h2.symm, h1⟩

/-- For projections `p, q` with `τ p < ⊤`, `finTrace hτ (p * q) = ((τ (p * q * p)).toReal : ℂ)`. -/
theorem finTrace_proj_mul_proj (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hp_fin : τ p < ⊤) :
    finTrace hτ (p * q) = ((τ (p * q * p)).toReal : ℂ) := by
  rw [(finTrace_mul_comm_of_proj hτ hp hp_fin q).2]
  exact finTrace_of_nonneg hτ (proj_mul_proj_nonneg hp hq)
    (lt_of_le_of_lt (hτ.map_proj_mul_proj_le_left hp hq) hp_fin)

/-- Faithfulness of `finTrace` on squares of Hilbert–Schmidt elements. -/
theorem finTrace_star_mul_self_eq_zero_iff (hτ : IsNormalFaithfulSemifiniteTrace M τ) {x : M}
    (hx : τ (star x * x) < ⊤) : finTrace hτ (star x * x) = 0 ↔ x = 0 := by
  rw [finTrace_of_nonneg hτ (star_mul_self_nonneg x) hx, Complex.ofReal_eq_zero,
    ENNReal.toReal_eq_zero_iff, or_iff_left hx.ne,
    hτ.map_eq_zero_iff (star_mul_self_nonneg x), star_mul_self_eq_zero]

end TraceIdeal

/-! ### Range Projections and Molnár's Commutativity Criterion -/

section RangeProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {τ : M → ℝ≥0∞}

/-- The canonical range projection `rangeProj M x ∈ P(M)` onto the closed range of `x : M`. -/
@[expose] noncomputable def rangeProj (M : VonNeumannAlgebra H) (x : M) : M :=
  ⟨(x : H →L[ℂ] H).range.topologicalClosure.starProjection,
    M.starProjection_topologicalClosure_range_mem x.2⟩

lemma rangeProj_def (M : VonNeumannAlgebra H) (x : M) :
    ((rangeProj M x : M) : H →L[ℂ] H) =
      (x : H →L[ℂ] H).range.topologicalClosure.starProjection := rfl

@[simp]
lemma isStarProjection_rangeProj (M : VonNeumannAlgebra H) (x : M) :
    IsStarProjection (rangeProj M x) :=
  coe_isStarProjection_iff.mp isStarProjection_starProjection

/-- Left absorption: `rangeProj M x * x = x`. -/
@[simp]
theorem rangeProj_mul_eq_self (M : VonNeumannAlgebra H) (x : M) : rangeProj M x * x = x := by
  apply Subtype.ext; ext ξ
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨ξ, rfl⟩)

/-- Minimality of `rangeProj M x`: `p * x = x` implies `rangeProj M x ≤_proj p`. -/
theorem rangeProj_projLe_of_mul_eq_self {p x : M} (hp : IsStarProjection p) (hpx : p * x = x) :
    StarProjection.ProjLe (rangeProj M x) p := by
  rw [StarProjection.projLe_iff]; apply Subtype.ext
  have hp' := coe_isStarProjection_iff.mpr hp
  obtain ⟨_, hp_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hp'
  have hsub : (x : H →L[ℂ] H).range.topologicalClosure ≤ (p : H →L[ℂ] H).range := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (ContinuousLinearMap.IsIdempotentElem.isClosed_range hp'.isIdempotentElem)
    rintro _ ⟨ξ, rfl⟩
    exact ⟨(x : H →L[ℂ] H) ξ, DFunLike.congr_fun (congrArg Subtype.val hpx) ξ⟩
  have hle := Submodule.projLe_starProjection_iff.mpr hsub
  rwa [StarProjection.projLe_iff, ← hp_eq] at hle

/-- The range projection of a `*`-projection `p` is `p` itself. -/
theorem rangeProj_eq_self_of_isStarProjection {p : M} (hp : IsStarProjection p) :
    rangeProj M p = p := by
  refine StarProjection.ProjLe.antisymm (isStarProjection_rangeProj M p) hp
    (rangeProj_projLe_of_mul_eq_self hp hp.isIdempotentElem.eq) ?_
  have h := congrArg star (rangeProj_mul_eq_self M p)
  rwa [star_mul, hp.isSelfAdjoint.star_eq,
    (isStarProjection_rangeProj M p).isSelfAdjoint.star_eq] at h

/-- If `x` is self-adjoint and `x * y = 0`, then `rangeProj M x * rangeProj M y = 0`. -/
theorem rangeProj_mul_eq_zero_of_mul_eq_zero {x y : M} (hxy : x * y = 0)
    (hx : IsSelfAdjoint x) : rangeProj M x * rangeProj M y = 0 := by
  have hrx_y : rangeProj M x * y = 0 := by
    apply Subtype.ext; ext η
    have hmem : (y : H →L[ℂ] H) η ∈ (x : H →L[ℂ] H).range.topologicalClosureᗮ := by
      rw [Submodule.mem_orthogonal]
      have hclosed : IsClosed {w : H | ⟪w, (y : H →L[ℂ] H) η⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : ((x : H →L[ℂ] H).range : Set H) ⊆
          {w : H | ⟪w, (y : H →L[ℂ] H) η⟫_ℂ = 0} := by
        rintro _ ⟨ξ, rfl⟩
        have hx' : IsSelfAdjoint (x : H →L[ℂ] H) := congrArg Subtype.val hx.star_eq
        calc ⟪(x : H →L[ℂ] H) ξ, (y : H →L[ℂ] H) η⟫_ℂ
            = ⟪ξ, ((x : H →L[ℂ] H) * (y : H →L[ℂ] H)) η⟫_ℂ := by
              rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
                ← ContinuousLinearMap.star_eq_adjoint, hx'.star_eq]
          _ = 0 := by
              rw [show (x : H →L[ℂ] H) * (y : H →L[ℂ] H) = 0 from congrArg Subtype.val hxy]; simp
      intro w hw; exact hclosed.closure_subset_iff.mpr hsub hw
    change (x : H →L[ℂ] H).range.topologicalClosure.starProjection ((y : H →L[ℂ] H) η) = 0
    exact LinearMap.mem_ker.mp
      ((Submodule.ker_starProjection (x : H →L[ℂ] H).range.topologicalClosure).symm ▸ hmem)
  have h2 := (rangeProj_projLe_of_mul_eq_self (isStarProjection_rangeProj M x).one_sub
    (by rw [sub_mul, one_mul, hrx_y, sub_zero])).mul_eq
  rw [mul_sub, mul_one, sub_eq_self] at h2
  have h3 := congrArg star h2
  rwa [star_mul, star_zero, (isStarProjection_rangeProj M x).isSelfAdjoint.star_eq,
    (isStarProjection_rangeProj M y).isSelfAdjoint.star_eq] at h3

private lemma isStarProjection_add_of_orth {p q : M} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p * q = 0) : IsStarProjection (p + q) :=
  ⟨by change (p + q) * (p + q) = p + q
      rw [add_mul, mul_add, mul_add, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, h,
        (StarProjection.mul_eq_zero_iff_of_isStarProjection hp hq).mp h, add_zero, zero_add],
   by change star (p + q) = p + q
      rw [star_add, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]⟩

/-- Range projection of a sum of self-adjoint elements with orthogonal range projections. -/
theorem rangeProj_add_of_orth {x y : M} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (horth : rangeProj M x * rangeProj M y = 0) :
    rangeProj M (x + y) = rangeProj M x + rangeProj M y := by
  let e := rangeProj M x; let f := rangeProj M y
  have he := isStarProjection_rangeProj M x; have hf := isStarProjection_rangeProj M y
  have hfe : f * e = 0 := (StarProjection.mul_eq_zero_iff_of_isStarProjection he hf).mp horth
  have hef := isStarProjection_add_of_orth he hf horth
  have hey : e * y = 0 := by rw [← rangeProj_mul_eq_self M y, ← mul_assoc, horth, zero_mul]
  have hfx : f * x = 0 := by rw [← rangeProj_mul_eq_self M x, ← mul_assoc, hfe, zero_mul]
  have hstar_mul : ∀ {a b : M}, IsSelfAdjoint a → IsSelfAdjoint b → a * b = b → b * a = b :=
    fun ha hb h ↦ by have := congrArg star h; rwa [star_mul, ha.star_eq, hb.star_eq] at this
  have hstar_zero : ∀ {a b : M}, IsSelfAdjoint a → IsSelfAdjoint b → a * b = 0 → b * a = 0 :=
    fun ha hb h ↦ by
      have := congrArg star h; rwa [star_mul, star_zero, ha.star_eq, hb.star_eq] at this
  have hxe := hstar_mul he.isSelfAdjoint hx (rangeProj_mul_eq_self M x)
  have hyf := hstar_mul hf.isSelfAdjoint hy (rangeProj_mul_eq_self M y)
  have hye := hstar_zero he.isSelfAdjoint hy hey
  have hxf := hstar_zero hf.isSelfAdjoint hx hfx
  have hle1 : StarProjection.ProjLe (rangeProj M (x + y)) (e + f) :=
    rangeProj_projLe_of_mul_eq_self hef (by
      rw [add_mul, mul_add, mul_add, rangeProj_mul_eq_self, rangeProj_mul_eq_self,
        hey, hfx, add_zero, zero_add])
  have hxy_e : (x + y) * e = x := by rw [add_mul, hxe, hye, add_zero]
  have hxy_f : (x + y) * f = y := by rw [add_mul, hxf, hyf, zero_add]
  have hrx : rangeProj M (x + y) * x = x := by
    have h1 := congrArg (· * e) (rangeProj_mul_eq_self M (x + y))
    rwa [mul_assoc, hxy_e] at h1
  have hry : rangeProj M (x + y) * y = y := by
    have h1 := congrArg (· * f) (rangeProj_mul_eq_self M (x + y))
    rwa [mul_assoc, hxy_f] at h1
  have hle2 : StarProjection.ProjLe (e + f) (rangeProj M (x + y)) := by
    rw [StarProjection.projLe_iff, add_mul,
      (rangeProj_projLe_of_mul_eq_self (isStarProjection_rangeProj M (x + y)) hrx).mul_eq,
      (rangeProj_projLe_of_mul_eq_self (isStarProjection_rangeProj M (x + y)) hry).mul_eq]
  exact StarProjection.ProjLe.antisymm (isStarProjection_rangeProj M (x + y)) hef hle1 hle2

/-- Range projection bound and trace inequality for two-projection compressions. -/
theorem trace_proj_mul_proj_le_rangeProj (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    StarProjection.ProjLe (rangeProj M (p * q * p)) p ∧
      p * q * p ≤ rangeProj M (p * q * p) ∧
      τ (p * q * p) ≤ τ (rangeProj M (p * q * p)) := by
  let r := rangeProj M (p * q * p)
  have hr := isStarProjection_rangeProj M (p * q * p)
  have hrp : StarProjection.ProjLe r p :=
    rangeProj_projLe_of_mul_eq_self hp (by rw [← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq])
  have hpqp_pos := proj_mul_proj_nonneg hp hq
  have hpqp_le_p : p * q * p ≤ p := sub_nonneg.mp <| by
    rw [show p - p * q * p = p * (1 - q) * p by
      rw [mul_sub, mul_one, sub_mul, hp.isIdempotentElem.eq]]
    exact proj_mul_proj_nonneg hp hq.one_sub
  have hconj_eq : r * (p * q * p) * r = p * q * p := by
    rw [rangeProj_mul_eq_self]
    have h := congrArg star (rangeProj_mul_eq_self M (p * q * p))
    rwa [star_mul, hpqp_pos.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq] at h
  have hpqp_le_r : p * q * p ≤ r := by
    calc p * q * p = r * (p * q * p) * r := hconj_eq.symm
      _ ≤ r * p * r := hr.isSelfAdjoint.conjugate_le_conjugate hpqp_le_p
      _ = r := by rw [hrp.mul_eq, hr.isIdempotentElem.eq]
  exact ⟨hrp, hpqp_le_r, hτ.mono hpqp_pos hpqp_le_r⟩

/-- **Molnár's commutativity criterion**: for projections `p, q ∈ P(M)` with `τ p < ⊤`,
`τ (p * q * p) = τ (rangeProj M (p * q * p))` if and only if `Commute p q`. -/
theorem trace_proj_mul_proj_eq_rangeProj_iff_commute (hτ : IsNormalFaithfulSemifiniteTrace M τ)
    {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q) (hp_fin : τ p < ⊤) :
    τ (p * q * p) = τ (rangeProj M (p * q * p)) ↔ Commute p q := by
  let r := rangeProj M (p * q * p)
  have hr := isStarProjection_rangeProj M (p * q * p)
  obtain ⟨hrp, hpqp_le_r, _⟩ := trace_proj_mul_proj_le_rangeProj hτ hp hq
  have hpqp_pos := proj_mul_proj_nonneg hp hq
  constructor
  · intro heq
    have hr_fin : τ r < ⊤ :=
      lt_of_le_of_lt (hτ.mono hr.nonneg (sub_nonneg.mp (hrp.isStarProjection_sub hr hp).nonneg))
        hp_fin
    have h0 : τ (r - p * q * p) = 0 := (ENNReal.add_right_inj hr_fin.ne).mp <| by
      rw [← heq, ← hτ.map_add hpqp_pos (sub_nonneg.mpr hpqp_le_r), add_sub_cancel, ← heq, add_zero]
    have hpqp_eq_r : p * q * p = r :=
      (sub_eq_zero.mp (hτ.faithful (sub_nonneg.mpr hpqp_le_r) h0)).symm
    have hidem : (p * q * p) * (p * q * p) = p * q * p := by rw [hpqp_eq_r, hr.isIdempotentElem.eq]
    have hsq0 : star (q * p - p * q * p) * (q * p - p * q * p) = 0 := by
      have hstar : star (q * p - p * q * p) = p * q - p * q * p := by
        rw [star_sub, star_mul, star_mul, star_mul, hp.isSelfAdjoint.star_eq,
          hq.isSelfAdjoint.star_eq, mul_assoc]
      have h1 : (p * q) * (q * p) = p * q * p := by
        rw [mul_assoc p q (q * p), ← mul_assoc q q p, hq.isIdempotentElem.eq, mul_assoc]
      have h2 : (p * q) * (p * q * p) = (p * q * p) * (p * q * p) := by
        calc (p * q) * (p * q * p) = p * q * (p * p) * q * p := by
              rw [hp.isIdempotentElem.eq]; simp only [mul_assoc]
          _ = (p * q * p) * (p * q * p) := by simp only [mul_assoc]
      have h3 : (p * q * p) * (q * p) = (p * q * p) * (p * q * p) := by
        calc (p * q * p) * (q * p) = p * q * (p * q * p) := by simp only [mul_assoc]
          _ = (p * q * p) * (p * q * p) := h2
      rw [hstar, sub_mul, mul_sub, mul_sub, h1, h2, h3, hidem, sub_self]
    have hqp_eq : q * p = p * q * p := sub_eq_zero.mp (star_mul_self_eq_zero.mp hsq0)
    have hpq_eq : p * q = p * q * p := by
      have h := congrArg star hqp_eq
      rwa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
        hpqp_pos.isSelfAdjoint.star_eq] at h
    exact hpq_eq.trans hqp_eq.symm
  · intro hcomm
    have hpqp_proj : IsStarProjection (p * q * p) := by
      rw [show p * q * p = p * q by rw [mul_assoc, ← hcomm.eq, ← mul_assoc, hp.isIdempotentElem.eq]]
      exact ⟨by change (p * q) * (p * q) = p * q
                rw [mul_assoc p q (p * q), ← mul_assoc q p q, ← hcomm.eq, mul_assoc p q q,
                  hq.isIdempotentElem.eq, ← mul_assoc, hp.isIdempotentElem.eq],
             by change star (p * q) = p * q
                rw [star_mul, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq, hcomm.eq]⟩
    rw [rangeProj_eq_self_of_isStarProjection hpqp_proj]

end RangeProjection

/-! ### Concrete Non-Vacuity Witnesses on `EuclideanSpace ℂ (Fin n)` -/

section ConcreteWitnesses

/-- The canonical unnormalized matrix trace on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))`,
mapping `x` to `∑ i, ENNReal.ofReal (⟪x e_i, e_i⟫_ℂ).re`. -/
@[expose] noncomputable def topTraceEuclidean (n : ℕ)
    (x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))) : ℝ≥0∞ :=
  ∑ i : Fin n, ENNReal.ofReal
    (⟪(x : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
      (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re

lemma topTraceEuclidean_def (n : ℕ)
    (x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))) :
    topTraceEuclidean n x = ∑ i : Fin n, ENNReal.ofReal
      (⟪(x : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
        (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re := rfl

private lemma topTraceEuclidean_diag_nonneg {n : ℕ}
    {x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))} (hx : 0 ≤ x) (i : Fin n) :
    0 ≤ (⟪(x : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
      (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hx)).2
    (EuclideanSpace.single i (1 : ℂ))
  simpa [ContinuousLinearMap.reApplyInnerSelf] using hpos

/-- `topTraceEuclidean n` is a normal faithful semifinite trace on
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))`. -/
theorem isNormalFaithfulSemifiniteTrace_topTraceEuclidean (n : ℕ) :
    IsNormalFaithfulSemifiniteTrace (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))
      (topTraceEuclidean n) := by
  rw [isNormalFaithfulSemifiniteTrace_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [topTraceEuclidean]
  · intro x y hx hy
    simp only [topTraceEuclidean, AddMemClass.coe_add, add_apply, inner_add_left, Complex.add_re]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ENNReal.ofReal_add (topTraceEuclidean_diag_nonneg hx i)
      (topTraceEuclidean_diag_nonneg hy i)
  · intro r x hx
    simp only [topTraceEuclidean, SetLike.val_smul, smul_apply, inner_smul_left]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : (starRingEnd ℂ (r : ℂ) *
        ⟪(x : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
          (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re =
        (r : ℝ) * (⟪(x : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
          (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re := by
      simp [Complex.mul_re]
    rw [hre, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · intro x
    let T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := x.1
    have hnorm : ∀ S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
        ∑ i : Fin n, ENNReal.ofReal
          (⟪(star S * S) (EuclideanSpace.single i (1 : ℂ)),
            EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re =
        ENNReal.ofReal (∑ i : Fin n, ∑ j : Fin n,
          ‖⟪S (EuclideanSpace.single i (1 : ℂ)),
            EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2) := fun S ↦ by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have h1 : ⟪(star S * S) (EuclideanSpace.single i (1 : ℂ)),
          EuclideanSpace.single i (1 : ℂ)⟫_ℂ =
          ⟪S (EuclideanSpace.single i (1 : ℂ)), S (EuclideanSpace.single i (1 : ℂ))⟫_ℂ := by
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      have hre_sq : (⟪S (EuclideanSpace.single i (1 : ℂ)),
          S (EuclideanSpace.single i (1 : ℂ))⟫_ℂ).re =
          ‖S (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using
          (inner_self_eq_norm_sq (𝕜 := ℂ) (S (EuclideanSpace.single i (1 : ℂ))))
      rw [h1, hre_sq]
      have hsq : ‖S (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 =
          ∑ j : Fin n, ‖(S (EuclideanSpace.single i (1 : ℂ))).ofLp j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hsq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ⟪S (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
          starRingEnd ℂ ((S (EuclideanSpace.single i (1 : ℂ))).ofLp j) := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [hj, Complex.norm_conj]
    have hL := hnorm T
    have hR := hnorm (star T)
    change ∑ i : Fin n, ENNReal.ofReal
        (⟪(star T * T) (EuclideanSpace.single i (1 : ℂ)),
          EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re =
      ∑ i : Fin n, ENNReal.ofReal
        (⟪(T * star T) (EuclideanSpace.single i (1 : ℂ)),
          EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re
    rw [hL, show T * star T = star (star T) * star T by rw [star_star], hR]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hadj : ⟪(star T) (EuclideanSpace.single j (1 : ℂ)),
        EuclideanSpace.single i (1 : ℂ)⟫_ℂ =
        starRingEnd ℂ ⟪T (EuclideanSpace.single i (1 : ℂ)),
          EuclideanSpace.single j (1 : ℂ)⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← inner_conj_symm]
    rw [hadj, Complex.norm_conj]
  · intro x hx h0
    let s := CFC.sqrt x
    have hs : s * s = x := CFC.sqrt_mul_sqrt_self x hx
    have hsa := (CFC.sqrt_nonneg x).isSelfAdjoint
    have hdiag0 : ∀ i : Fin n, (⟪(x : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
        (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re = 0 := fun i ↦ by
      have hi0 : ENNReal.ofReal (⟪(x : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
          (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re = 0 :=
        (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hi0) (topTraceEuclidean_diag_nonneg hx i)
    have hs_zero : ∀ i : Fin n,
        (s : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
          (EuclideanSpace.single i (1 : ℂ)) = 0 := fun i ↦ by
      have h1 : ⟪(s : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
          (EuclideanSpace.single i (1 : ℂ)),
          (s : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
            (EuclideanSpace.single i (1 : ℂ))⟫_ℂ =
          ⟪(x : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
            (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i (1 : ℂ)⟫_ℂ := by
        have hx' : (x : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
            star (s : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) * s.1 := by
          rw [← StarMemClass.coe_star, hsa.star_eq, ← MulMemClass.coe_mul, hs]
        rw [hx', mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      have hnorm0 : ‖(s : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
          (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 = 0 := by
        have hre_sq : (⟪(s : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
            (EuclideanSpace.single i (1 : ℂ)),
            (s : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
              (EuclideanSpace.single i (1 : ℂ))⟫_ℂ).re =
            ‖(s : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
              (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 := by
          simpa [RCLike.re_to_complex] using
            (inner_self_eq_norm_sq (𝕜 := ℂ)
              ((s : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
                (EuclideanSpace.single i (1 : ℂ))))
        rw [← hre_sq, h1, hdiag0 i]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hs0 : s = 0 := by
      apply Subtype.ext; ext v
      have hv : v = ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℂ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, hs_zero]
    rw [← hs, hs0, mul_zero]
  · intro S x hne hpos hdir hlub
    have hdiag_mono : ∀ {a b : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))},
        a ≤ b → ∀ i : Fin n,
        (⟪(a : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
          (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re ≤
        (⟪(b : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
          (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re := by
      intro a b hab i
      have hba := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (sub_nonneg.mpr hab))).2 (EuclideanSpace.single i (1 : ℂ))
      simp only [ContinuousLinearMap.reApplyInnerSelf, AddSubgroupClass.coe_sub, sub_apply,
        inner_sub_left] at hba
      exact sub_nonneg.mp hba
    have hle_sup : ⨆ s : S, topTraceEuclidean n s.1 ≤ topTraceEuclidean n x :=
      iSup_le fun s ↦ Finset.sum_le_sum fun i _ ↦
        ENNReal.ofReal_le_ofReal (hdiag_mono (hlub.1 s.2) i)
    refine le_antisymm ?_ hle_sup
    by_contra hlt
    have hstrict : ⨆ s : S, topTraceEuclidean n s.1 < topTraceEuclidean n x := lt_of_not_ge hlt
    have hge0_closed :
        IsClosed {a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) | 0 ≤ a} := by
      have heq : {a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) | 0 ≤ a} =
          {a | IsSelfAdjoint a} ∩ ⋂ v, {a | 0 ≤ (⟪a.1 v, v⟫_ℂ).re} := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero,
          ContinuousLinearMap.nonneg_iff_isPositive]
        exact ⟨fun ⟨hsym, hre⟩ ↦
            ⟨Subtype.ext (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym).star_eq,
              hre⟩,
          fun ⟨hsa, hre⟩ ↦
            ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
              (congrArg Subtype.val hsa.star_eq), hre⟩⟩
      rw [heq]
      exact (isClosed_eq continuous_star continuous_id).inter (isClosed_iInter fun v ↦
        isClosed_le continuous_const
          (Complex.continuous_re.comp
            (((ContinuousLinearMap.apply ℂ _ v).continuous.comp continuous_subtype_val).inner
              continuous_const)))
    have hclosed_ivl : IsClosed {a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) |
        0 ≤ a ∧ a ≤ x} := by
      have hlex : IsClosed {a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) | a ≤ x} := by
        have heq : {a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) | a ≤ x} =
            (fun a ↦ x - a) ⁻¹' {b | 0 ≤ b} := by ext a; simp [sub_nonneg]
        rw [heq]; exact hge0_closed.preimage (continuous_const.sub continuous_id)
      exact hge0_closed.inter hlex
    have hsub_ball : {a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) | 0 ≤ a ∧ a ≤ x} ⊆
        Metric.closedBall (0 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))) ‖x‖ := by
      intro a ⟨ha0, hax⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (CStarAlgebra.norm_le_iff_le_algebraMap a (norm_nonneg x) ha0).mpr
        (hax.trans (((hpos _ hne.some_mem).trans (hlub.1 hne.some_mem)).isSelfAdjoint
          |>.le_algebraMap_norm_self))
    have hball_compact : IsCompact
        (Metric.closedBall (0 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))) ‖x‖) := by
      let _ : ProperSpace (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
        FiniteDimensional.proper ℂ _
      let φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →
          (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) := fun T ↦ ⟨T, by simp⟩
      have hφ_cont : Continuous φ := continuous_induced_rng.mpr continuous_id
      have himg : φ '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n) →L[ℂ]
          EuclideanSpace ℂ (Fin n)) ‖x‖ =
          Metric.closedBall (0 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))) ‖x‖ := by
        ext a; constructor
        · rintro ⟨T, hT, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hT
        · intro ha; exact ⟨a.1, by simpa [Metric.mem_closedBall, dist_zero_right] using ha, rfl⟩
      rw [← himg]
      exact (isCompact_closedBall 0 ‖x‖).image hφ_cont
    have hcompact : IsCompact {a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) |
        0 ≤ a ∧ a ≤ x} :=
      hball_compact.of_isClosed_subset hclosed_ivl hsub_ball
    let tails : S → Set (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) :=
      fun s ↦ closure (S ∩ {a | s.1 ≤ a})
    have ht_closed : ∀ s : S, IsClosed (tails s) := fun _ ↦ isClosed_closure
    have ht_fin : ∀ F : Finset S,
        ({a | 0 ≤ a ∧ a ≤ x} ∩ ⋂ s ∈ F, tails s).Nonempty := fun F ↦ by
      have hbound : ∃ t ∈ S, ∀ s ∈ F, s.1 ≤ t := by
        classical
        induction F using Finset.induction_on with
        | empty => exact ⟨hne.some, hne.some_mem, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert a G _ ih =>
          obtain ⟨t, htS, hGt⟩ := ih
          obtain ⟨u, huS, hau, htu⟩ := hdir a.1 a.2 t htS
          exact ⟨u, huS, fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun h ↦ h ▸ hau)
            fun hsG ↦ (hGt s hsG).trans htu⟩
      obtain ⟨t, htS, hFt⟩ := hbound
      exact ⟨t, ⟨hpos t htS, hlub.1 htS⟩,
        Set.mem_iInter₂.mpr fun s hs ↦ subset_closure ⟨htS, hFt s hs⟩⟩
    have hnonempty : ({a | 0 ≤ a ∧ a ≤ x} ∩ ⋂ s : S, tails s).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
      obtain ⟨F, hF⟩ := (isCompact_iff_finite_subfamily_closed.mp hcompact) tails ht_closed hempty
      exact (ht_fin F).ne_empty (Set.disjoint_iff_inter_eq_empty.mp hF)
    obtain ⟨y, hy_mem, hy_all⟩ := hnonempty
    have hsy : ∀ s ∈ S, s ≤ y := fun s hs ↦ by
      have hclosed_ge : IsClosed
          {a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) | s ≤ a} := by
        have heq : {a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) | s ≤ a} =
            (fun a ↦ a - s) ⁻¹' {b | 0 ≤ b} := by ext a; simp [sub_nonneg]
        rw [heq]; exact hge0_closed.preimage (continuous_id.sub continuous_const)
      have hsub_ge : S ∩ {a | s ≤ a} ⊆ {a | s ≤ a} := Set.inter_subset_right
      exact (hclosed_ge.closure_subset_iff.mpr hsub_ge) (Set.mem_iInter.mp hy_all ⟨s, hs⟩)
    have hyx : y = x := le_antisymm hy_mem.2 (hlub.2 hsy)
    have hx_mem_cl : x ∈ closure S := by
      rw [← hyx]
      exact closure_mono Set.inter_subset_left (Set.mem_iInter.mp hy_all ⟨hne.some, hne.some_mem⟩)
    have hcont : Continuous
        (fun a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) ↦ topTraceEuclidean n a) := by
      have hterm : ∀ i : Fin n, Continuous
          (fun a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) ↦ ENNReal.ofReal
            (⟪a.1 (EuclideanSpace.single i (1 : ℂ)),
              EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re) := fun i ↦
        ENNReal.continuous_ofReal.comp <| Complex.continuous_re.comp <|
          ((ContinuousLinearMap.apply ℂ _ (EuclideanSpace.single i (1 : ℂ))).continuous.comp
            continuous_subtype_val).inner continuous_const
      have hsum : ∀ F : Finset (Fin n), Continuous
          (fun a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) ↦ ∑ i ∈ F, ENNReal.ofReal
            (⟪a.1 (EuclideanSpace.single i (1 : ℂ)),
              EuclideanSpace.single i (1 : ℂ)⟫_ℂ).re) := fun F ↦ by
        classical
        induction F using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact Continuous.add (hterm i) ih
      exact hsum Finset.univ
    have hclosed_le : IsClosed {a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) |
        topTraceEuclidean n a ≤ ⨆ s : S, topTraceEuclidean n s.1} :=
      isClosed_le hcont continuous_const
    have hx_le : topTraceEuclidean n x ≤ ⨆ s : S, topTraceEuclidean n s.1 :=
      hclosed_le.closure_subset_iff.mpr (fun a ha ↦ le_iSup (fun s : S ↦ topTraceEuclidean n s.1)
        ⟨a, ha⟩) hx_mem_cl
    exact (not_le_of_gt hstrict) hx_le
  · intro x hx hx0
    exact ⟨x, hx, le_rfl, hx0, ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩

/-- The zero weight on a nontrivial von Neumann algebra is not a normal faithful semifinite
trace. -/
theorem not_isNormalFaithfulSemifiniteTrace_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (M : VonNeumannAlgebra H) :
    ¬ IsNormalFaithfulSemifiniteTrace M (fun _ ↦ 0) := fun hτ ↦ by
  have h10 : (1 : M) = 0 := hτ.faithful isStarProjection_one.nonneg rfl
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  have := DFunLike.congr_fun (congrArg Subtype.val h10) ξ
  exact hξ (by simpa using this)

end ConcreteWitnesses

end VonNeumannAlgebra
