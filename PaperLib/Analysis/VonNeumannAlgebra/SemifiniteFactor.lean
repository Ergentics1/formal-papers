module

public import PaperLib.Analysis.VonNeumannAlgebra.SemifiniteTrace

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace

/-!
# Semifinite Factor Structure, Type I/II Dichotomy, Cutting, and Matrix Units

This module develops the structural theory of semifinite factors `(M, τ)` over a nontrivial
Hilbert space, built on `PaperLib.Analysis.VonNeumannAlgebra.SemifiniteTrace`:
* `VonNeumannAlgebra.IsSemifiniteFactor`, `VonNeumannAlgebra.IsFiniteTrace`,
  `VonNeumannAlgebra.IsTypeIFactor`, and `VonNeumannAlgebra.IsTypeIIFactor`;
* trace-ordered Murray–von Neumann comparison and equivalence for finite projections;
* existence of nonzero finite-trace subprojections under every nonzero projection;
* Type I minimal-projection decomposition (`exists_nat_mul_of_isTypeIFactor` and
  `exists_orth_minimal_projSupFamily_of_isTypeIFactor`);
* Type II projection halving (`exists_orth_equiv_add_eq_of_isTypeIIFactor`,
  `exists_half_projLe_of_isTypeIIFactor`), arbitrary trace cutting
  (`exists_projLe_of_le_of_isTypeIIFactor`), and dyadic orthogonal exhaustion
  (`exists_orth_dyadic_projSupFamily_of_isTypeIIFactor`);
* the matrix-unit dichotomy (`exists_matrixUnits_or_commutative_of_isSemifiniteFactor`);
* concrete `[Nontrivial]` positive and negative witnesses on `EuclideanSpace ℂ (Fin n)` and
  `diagVonNeumannAlgebra`.

## Main declarations

* `VonNeumannAlgebra.IsSemifiniteFactor`, `VonNeumannAlgebra.IsFiniteTrace`,
  `VonNeumannAlgebra.IsTypeIFactor`, `VonNeumannAlgebra.IsTypeIIFactor`,
  `VonNeumannAlgebra.isTypeIIFactor_iff_not_isTypeIFactor`.
* `VonNeumannAlgebra.murrayVonNeumannSubequiv_iff_trace_le_of_lt_top`,
  `VonNeumannAlgebra.murrayVonNeumannEquiv_iff_trace_eq_of_lt_top`,
  `VonNeumannAlgebra.exists_projLe_trace_eq`,
  `VonNeumannAlgebra.exists_finite_nonzero_projLe`.
* `VonNeumannAlgebra.trace_lt_top_of_isMinimalProjection`,
  `VonNeumannAlgebra.trace_eq_of_isMinimalProjection`,
  `VonNeumannAlgebra.exists_nat_mul_of_isTypeIFactor`,
  `VonNeumannAlgebra.exists_orth_minimal_projSupFamily_of_isTypeIFactor`.
* `VonNeumannAlgebra.exists_orth_equiv_add_eq_of_isTypeIIFactor`,
  `VonNeumannAlgebra.exists_half_projLe_of_isTypeIIFactor`,
  `VonNeumannAlgebra.exists_projLe_of_le_of_isTypeIIFactor`,
  `VonNeumannAlgebra.exists_orth_dyadic_projSupFamily_of_isTypeIIFactor`.
* `VonNeumannAlgebra.exists_matrixUnits_or_commutative_of_isSemifiniteFactor`.
* `VonNeumannAlgebra.isSemifiniteFactor_top_euclideanSpace`,
  `VonNeumannAlgebra.isTypeIFactor_top_euclideanSpace`,
  `VonNeumannAlgebra.not_isSemifiniteFactor_diagVonNeumannAlgebra`,
  `VonNeumannAlgebra.not_isTypeIFactor_diagVonNeumannAlgebra`,
  `VonNeumannAlgebra.not_isTypeIIFactor_diagVonNeumannAlgebra`,
  `VonNeumannAlgebra.not_isTypeIIFactor_top_euclideanSpace`.
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology
open Filter TauCeti

namespace VonNeumannAlgebra

section SemifiniteFactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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

/-- A concrete von Neumann algebra `M` equipped with `τ : M → ℝ≥0∞` is a semifinite factor if `M`
is a factor and `τ` is a normal faithful semifinite trace on `M`. -/
@[expose] def IsSemifiniteFactor (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) : Prop :=
  M.IsFactor ∧ IsNormalFaithfulSemifiniteTrace M τ

lemma isSemifiniteFactor_def (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) :
    IsSemifiniteFactor M τ = (M.IsFactor ∧ IsNormalFaithfulSemifiniteTrace M τ) := rfl

@[grind =]
lemma isSemifiniteFactor_iff {M : VonNeumannAlgebra H} {τ : M → ℝ≥0∞} :
    IsSemifiniteFactor M τ ↔ M.IsFactor ∧ IsNormalFaithfulSemifiniteTrace M τ := Iff.rfl

/-- A trace `τ : M → ℝ≥0∞` is finite if `τ 1 < ⊤`. -/
@[expose] def IsFiniteTrace (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) : Prop := τ 1 < ⊤

lemma isFiniteTrace_def (M : VonNeumannAlgebra H) (τ : M → ℝ≥0∞) :
    IsFiniteTrace M τ = (τ 1 < ⊤) := rfl

@[simp, grind =]
lemma isFiniteTrace_iff {M : VonNeumannAlgebra H} {τ : M → ℝ≥0∞} :
    IsFiniteTrace M τ ↔ τ 1 < ⊤ := Iff.rfl

/-- A concrete von Neumann algebra `M` is a Type I factor if it is a factor (`M.center = ⊥`) and
contains a minimal projection. -/
@[expose] def IsTypeIFactor (M : VonNeumannAlgebra H) : Prop :=
  M.IsFactor ∧ ∃ p : M, StarProjection.IsMinimalProjection p

lemma isTypeIFactor_def (M : VonNeumannAlgebra H) :
    IsTypeIFactor M = (M.IsFactor ∧ ∃ p : M, StarProjection.IsMinimalProjection p) := rfl

@[grind =]
lemma isTypeIFactor_iff {M : VonNeumannAlgebra H} :
    IsTypeIFactor M ↔ M.IsFactor ∧ ∃ p : M, StarProjection.IsMinimalProjection p := Iff.rfl

/-- A concrete von Neumann algebra `M` is a Type II factor if it is a nontrivial factor (`1 ≠ 0`
and `M.center = ⊥`), is semifinite (admits a normal faithful semifinite trace), and is diffuse
(contains no minimal projections). -/
@[expose] def IsTypeIIFactor (M : VonNeumannAlgebra H) : Prop :=
  M.IsFactor ∧ (1 : M) ≠ 0 ∧ (∃ τ : M → ℝ≥0∞, IsNormalFaithfulSemifiniteTrace M τ) ∧
    StarProjection.IsDiffuse M

lemma isTypeIIFactor_def (M : VonNeumannAlgebra H) :
    IsTypeIIFactor M =
      (M.IsFactor ∧ (1 : M) ≠ 0 ∧ (∃ τ : M → ℝ≥0∞, IsNormalFaithfulSemifiniteTrace M τ) ∧
        StarProjection.IsDiffuse M) := rfl

@[grind =]
lemma isTypeIIFactor_iff {M : VonNeumannAlgebra H} :
    IsTypeIIFactor M ↔
      M.IsFactor ∧ (1 : M) ≠ 0 ∧ (∃ τ : M → ℝ≥0∞, IsNormalFaithfulSemifiniteTrace M τ) ∧
        StarProjection.IsDiffuse M := Iff.rfl

/-- In a semifinite factor `(M, τ)` on a nontrivial Hilbert space, `M` is a Type II factor if and
only if `M` is not a Type I factor. -/
lemma isTypeIIFactor_iff_not_isTypeIFactor [Nontrivial H] {M : VonNeumannAlgebra H}
    {τ : M → ℝ≥0∞} (hM : IsSemifiniteFactor M τ) :
    IsTypeIIFactor M ↔ ¬ IsTypeIFactor M := by
  have h10 : (1 : M) ≠ 0 := fun h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    exact hv (by simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) (congrArg Subtype.val h))
  exact ⟨fun h ⟨_, p, hp⟩ ↦ h.2.2.2 p hp,
    fun h ↦ ⟨hM.1, h10, ⟨τ, hM.2⟩, fun p hp ↦ h ⟨hM.1, p, hp⟩⟩⟩

variable [Nontrivial H] {M : VonNeumannAlgebra H} {τ : M → ℝ≥0∞}

private lemma isProjectionCentral_of_isFactor (hM : M.IsFactor) :
    StarProjection.IsProjectionCentral M := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  rw [StarProjection.isProjectionCentral_iff]
  refine ⟨fun h10 ↦ hv ?_, fun z hz ↦ ?_⟩
  · have hval : (1 : H →L[ℂ] H) = 0 := congrArg Subtype.val h10
    simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) hval
  · have hz_center : z.1 ∈ M.center :=
      mem_center_iff.mpr ⟨z.2, mem_commutant_iff.mpr fun x hx ↦
        congrArg Subtype.val (hz.mul_comm ⟨x, hx⟩)⟩
    rw [isFactor_iff.mp hM, mem_bot] at hz_center
    obtain ⟨c, hc⟩ := hz_center
    have hz_eq : z = algebraMap ℂ M c := Subtype.ext hc.symm
    have hidem : (c * c) • v = c • v := by
      have hsq : z.1 * z.1 = z.1 := congrArg Subtype.val hz.isStarProjection.isIdempotentElem
      rw [← hc, ← map_mul, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one] at hsq
      simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) hsq
    have hmul : c * (c - 1) = 0 := by
      have hsub : (c * c - c) • v = 0 := by rw [sub_smul, hidem, sub_self]
      have hcc : c * c - c = 0 := (smul_eq_zero.mp hsub).resolve_right hv
      linear_combination hcc
    rcases mul_eq_zero.mp hmul with rfl | hc1
    · left; rw [hz_eq, map_zero]
    · right; rw [hz_eq, sub_eq_zero.mp hc1, map_one]

/-- In a semifinite factor, Murray–von Neumann subequivalence from a finite projection is
characterized by the trace inequality `τ p ≤ τ q`. -/
theorem murrayVonNeumannSubequiv_iff_trace_le_of_lt_top (hM : IsSemifiniteFactor M τ)
    {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q) (hp_fin : τ p < ⊤) :
    StarProjection.MurrayVonNeumannSubequiv p q ↔ τ p ≤ τ q := by
  have hD := hM.2.isDimensionFunction (isProjectionCentral_of_isFactor hM.1)
  constructor
  · exact hD.mono_of_murrayVonNeumannSubequiv hq hp
  · intro hle
    rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral
        (isProjectionCentral_of_isFactor hM.1) hp hq with h | h
    · exact h
    · obtain ⟨r, hr, hrp, hqr⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp h
      have hτr : τ r = τ p := le_antisymm
        (hD.mono_of_projLe hp hr hrp)
        (hle.trans_eq (hD.congr_of_murrayVonNeumannEquiv hq hr hqr))
      have hr_eq : r = p := hM.2.eq_of_projLe_of_trace_eq hr hp hrp hp_fin hτr
      exact (hr_eq ▸ hqr).symm.murrayVonNeumannSubequiv hq

/-- In a semifinite factor, Murray–von Neumann equivalence from a finite projection is
characterized by trace equality `τ p = τ q`. -/
theorem murrayVonNeumannEquiv_iff_trace_eq_of_lt_top (hM : IsSemifiniteFactor M τ)
    {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q) (hp_fin : τ p < ⊤) :
    StarProjection.MurrayVonNeumannEquiv p q ↔ τ p = τ q := by
  have hD := hM.2.isDimensionFunction (isProjectionCentral_of_isFactor hM.1)
  constructor
  · exact hD.congr_of_murrayVonNeumannEquiv hp hq
  · intro heq
    obtain ⟨r, hr, hrq, hpr⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp
      ((murrayVonNeumannSubequiv_iff_trace_le_of_lt_top hM hp hq hp_fin).mpr heq.le)
    have hr_eq : r = q := hM.2.eq_of_projLe_of_trace_eq hr hq hrq (heq ▸ hp_fin)
      ((hD.congr_of_murrayVonNeumannEquiv hp hr hpr).symm.trans heq)
    exact hr_eq ▸ hpr

/-- If `r < ⊤`, `r ≤ τ p`, and some projection attains trace `r`, then some subprojection of `p`
attains trace `r`. -/
theorem exists_projLe_trace_eq (hM : IsSemifiniteFactor M τ) {p : M} (hp : IsStarProjection p)
    {r : ℝ≥0∞} (hr_fin : r < ⊤) (hr_le : r ≤ τ p)
    (hex : ∃ q₀ : M, IsStarProjection q₀ ∧ τ q₀ = r) :
    ∃ q : M, IsStarProjection q ∧ StarProjection.ProjLe q p ∧ τ q = r := by
  obtain ⟨q₀, hq₀, hτq₀⟩ := hex
  obtain ⟨q, hq, hqp, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp
    ((murrayVonNeumannSubequiv_iff_trace_le_of_lt_top hM hq₀ hp (hτq₀ ▸ hr_fin)).mpr
      (hτq₀ ▸ hr_le))
  exact ⟨q, hq, hqp,
    ((hM.2.isDimensionFunction
      (isProjectionCentral_of_isFactor hM.1)).congr_of_murrayVonNeumannEquiv hq₀ hq heq).symm.trans
      hτq₀⟩

omit [Nontrivial H] in
/-- Every nonzero projection in a semifinite von Neumann algebra dominates a nonzero finite-trace
subprojection. -/
theorem exists_finite_nonzero_projLe {M : VonNeumannAlgebra H} {τ : M → ℝ≥0∞}
    (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ q : M, IsStarProjection q ∧ StarProjection.ProjLe q p ∧ q ≠ 0 ∧ τ q < ⊤ := by
  obtain ⟨y, hy, hyp, hy0, hy_fin⟩ := hτ.semifinite hp.nonneg hp0
  let lam : ℝ := ‖y‖ / 2
  have hlam : 0 < lam := half_pos (norm_pos_iff.mpr hy0)
  let q : M := spectralProjGt y hy lam
  have hq : IsStarProjection q := isStarProjection_spectralProjGt y hy lam
  have h1p_y : (1 - p) * y = 0 := by
    have hconj0 : (1 - p) * y * (1 - p) = 0 := by
      refine le_antisymm ?_ (by simpa [hp.one_sub.isSelfAdjoint.star_eq] using
        star_left_conjugate_nonneg hy (1 - p))
      calc (1 - p) * y * (1 - p) ≤ (1 - p) * p * (1 - p) :=
            hp.one_sub.isSelfAdjoint.conjugate_le_conjugate hyp
        _ = 0 := by rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self, zero_mul]
    let s := CFC.sqrt y
    have hs : s * s = y := CFC.sqrt_mul_sqrt_self y hy
    have hsa := (CFC.sqrt_nonneg y).isSelfAdjoint
    have hsq : star (s * (1 - p)) * (s * (1 - p)) = 0 := by
      rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq, hsa.star_eq, ← mul_assoc,
        mul_assoc (1 - p) s s, hs, hconj0]
    have hsy : s * (1 - p) = 0 := star_mul_self_eq_zero.mp hsq
    have hy1p : y * (1 - p) = 0 := by rw [← hs, mul_assoc, hsy, mul_zero]
    have h := congrArg star hy1p
    rwa [star_mul, star_zero, hp.one_sub.isSelfAdjoint.star_eq, hy.isSelfAdjoint.star_eq] at h
  have hcomm_pq : Commute (1 - p) q := by
    have hcomm_py : Commute (1 - p) y := by
      rw [commute_iff_eq, h1p_y]
      have h := congrArg star h1p_y
      rw [star_mul, star_zero, hy.isSelfAdjoint.star_eq, hp.one_sub.isSelfAdjoint.star_eq] at h
      exact h.symm
    exact (Commute.one_right (1 - p)).sub_right (commute_spectralProjLe_of_commute hy hcomm_py lam)
  have hqp : StarProjection.ProjLe q p := by
    have hle0 : (lam : ℂ) • ((1 - p) * q * (1 - p)) ≤ 0 := by
      have h1 := hp.one_sub.isSelfAdjoint.conjugate_le_conjugate (le_spectralProjGt_mul y hy lam)
      rw [mul_smul_comm, smul_mul_assoc] at h1
      refine h1.trans_eq ?_
      calc (1 - p) * (q * y * q) * (1 - p)
          = q * ((1 - p) * y) * q * (1 - p) := by
            rw [← mul_assoc, ← mul_assoc, hcomm_pq.eq]; simp only [mul_assoc]
        _ = 0 := by rw [h1p_y, mul_zero, zero_mul, zero_mul]
    have hpos : 0 ≤ (1 - p) * q * (1 - p) := proj_mul_proj_nonneg hp.one_sub hq
    have h0 : (1 - p) * q * (1 - p) = 0 := by
      have hpos' : 0 ≤ (lam : ℂ) • ((1 - p) * q * (1 - p)) :=
        nnreal_smul_nonneg ⟨lam, hlam.le⟩ hpos
      have hsm0 : (lam : ℂ) • ((1 - p) * q * (1 - p)) = 0 := le_antisymm hle0 hpos'
      exact smul_right_injective M (Complex.ofReal_ne_zero.mpr hlam.ne') (by simpa using hsm0)
    have hmul0 : (1 - p) * q = 0 := by
      rw [proj_mul_proj_eq_star_mul hp.one_sub hq, star_mul_self_eq_zero] at h0
      exact (StarProjection.mul_eq_zero_iff_of_isStarProjection hq hp.one_sub).mp h0
    have hmul0' := (StarProjection.mul_eq_zero_iff_of_isStarProjection hp.one_sub hq).mp hmul0
    rw [StarProjection.projLe_iff]; rw [mul_sub, mul_one, sub_eq_zero] at hmul0'; exact hmul0'.symm
  have hq0 : q ≠ 0 := by
    intro hq0
    have hle1 : spectralProjLe y hy lam = 1 := by
      have : 1 - spectralProjLe y hy lam = 0 := hq0; exact (sub_eq_zero.mp this).symm
    have hyle : y ≤ (lam : ℂ) • (1 : M) := by
      simpa [hle1] using spectralProjLe_mul_le y hy lam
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
  exact ⟨q, hq, hqp, hq0, hq_fin⟩

omit [Nontrivial H] in
/-- Every minimal projection in a semifinite von Neumann algebra has strictly positive finite
trace. -/
theorem trace_lt_top_of_isMinimalProjection {M : VonNeumannAlgebra H} {τ : M → ℝ≥0∞}
    (hτ : IsNormalFaithfulSemifiniteTrace M τ) {p₀ : M}
    (hp₀ : StarProjection.IsMinimalProjection p₀) : 0 < τ p₀ ∧ τ p₀ < ⊤ := by
  obtain ⟨q, hq, hqp, hq0, hq_fin⟩ :=
    exists_finite_nonzero_projLe hτ hp₀.isStarProjection hp₀.ne_zero
  have hq_eq : q = p₀ := (hp₀.eq_zero_or_eq_of_projLe hq hqp).resolve_left hq0
  exact ⟨hτ.map_pos_of_ne_zero hp₀.isStarProjection.nonneg hp₀.ne_zero, hq_eq ▸ hq_fin⟩

/-- Any two minimal projections in a semifinite factor have equal trace. -/
theorem trace_eq_of_isMinimalProjection (hM : IsSemifiniteFactor M τ) {p₀ p₁ : M}
    (hp₀ : StarProjection.IsMinimalProjection p₀) (hp₁ : StarProjection.IsMinimalProjection p₁) :
    τ p₀ = τ p₁ := by
  have hsub : ∀ {a b : M}, StarProjection.IsMinimalProjection a →
      StarProjection.IsMinimalProjection b → StarProjection.MurrayVonNeumannSubequiv a b →
      τ a = τ b := fun {a b} ha hb hab ↦ by
    obtain ⟨q, hq, hqb, haq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hab
    have hq0 : q ≠ 0 := fun h0 ↦ ha.ne_zero
      ((StarProjection.murrayVonNeumannEquiv_zero_right_iff ha.isStarProjection).mp (h0 ▸ haq))
    have hq_eq : q = b := (hb.eq_zero_or_eq_of_projLe hq hqb).resolve_left hq0
    exact (hM.2.isDimensionFunction
      (isProjectionCentral_of_isFactor hM.1)).congr_of_murrayVonNeumannEquiv ha.isStarProjection
      hb.isStarProjection (hq_eq ▸ haq)
  rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral
      (isProjectionCentral_of_isFactor hM.1) hp₀.isStarProjection hp₁.isStarProjection with h | h
  · exact hsub hp₀ hp₁ h
  · exact (hsub hp₁ hp₀ h).symm

omit [Nontrivial H] in
private lemma isMinimalProjection_of_equiv {a b : M}
    (ha : StarProjection.IsMinimalProjection a) (hb : IsStarProjection b)
    (heq : StarProjection.MurrayVonNeumannEquiv a b) : StarProjection.IsMinimalProjection b := by
  rw [StarProjection.isMinimalProjection_iff]
  refine ⟨fun h0 ↦ ha.ne_zero
    ((StarProjection.murrayVonNeumannEquiv_zero_right_iff ha.isStarProjection).mp (h0 ▸ heq)),
    hb, ?_⟩
  intro q hq hqb
  let u := heq.normalizedWitness
  have hu1 : star u * u = a := heq.star_normalizedWitness_mul_self ha.isStarProjection hb
  have hu2 : u * star u = b := heq.normalizedWitness_mul_star_self ha.isStarProjection hb
  have huL : b * u = u := heq.left_mul_normalizedWitness hb
  have huR : u * a = u := heq.normalizedWitness_mul_right ha.isStarProjection
  let q' := star u * q * u
  have hq'_proj : IsStarProjection q' := by
    refine ⟨?_, ?_⟩
    · change (star u * q * u) * (star u * q * u) = star u * q * u
      calc (star u * q * u) * (star u * q * u)
          = star u * q * ((u * star u) * q) * u := by simp only [mul_assoc]
        _ = star u * q * (b * q) * u := by rw [hu2]
        _ = star u * q * q * u := by rw [← (hqb.commute hq hb).eq, hqb.mul_eq]
        _ = star u * (q * q) * u := by simp only [mul_assoc]
        _ = star u * q * u := by rw [hq.isIdempotentElem.eq]
    · change star (star u * q * u) = star u * q * u
      rw [star_mul, star_mul, star_star, hq.isSelfAdjoint.star_eq, mul_assoc]
  have hq'_le : StarProjection.ProjLe q' a := by
    rw [StarProjection.projLe_iff]
    calc (star u * q * u) * a = star u * q * (u * a) := by simp only [mul_assoc]
      _ = star u * q * u := by rw [huR]
  have hq_eq : u * q' * star u = q := by
    calc u * (star u * q * u) * star u
        = (u * star u) * q * (u * star u) := by simp only [mul_assoc]
      _ = b * q * b := by rw [hu2]
      _ = q := by rw [← (hqb.commute hq hb).eq, hqb.mul_eq, hqb.mul_eq]
  rcases ha.eq_zero_or_eq_of_projLe hq'_proj hq'_le with h0 | h1
  · left
    have h := congrArg (fun z ↦ u * z * star u) h0
    simp only [mul_zero, zero_mul] at h
    exact hq_eq.symm.trans h
  · right
    have h := congrArg (fun z ↦ u * z * star u) h1
    have hb_eq : u * a * star u = b := by rw [huR, hu2]
    exact hq_eq.symm.trans (h.trans hb_eq)

/-- In a Type I semifinite factor, every finite-trace projection `p` is an orthogonal sum of `k`
minimal projections and satisfies `τ p = k * τ p₀`. -/
theorem exists_nat_mul_of_isTypeIFactor (hM : IsSemifiniteFactor M τ) {p₀ p : M}
    (hp₀ : StarProjection.IsMinimalProjection p₀) (hp : IsStarProjection p) (hp_fin : τ p < ⊤) :
    ∃ k : ℕ, τ p = (k : ℝ≥0∞) * τ p₀ ∧
      ∃ f : Fin k → M, (∀ i, StarProjection.IsMinimalProjection (f i)) ∧
        (∀ i j, i ≠ j → f i * f j = 0) ∧ ∑ i, f i = p := by
  obtain ⟨hpos₀, hfin₀⟩ := trace_lt_top_of_isMinimalProjection hM.2 hp₀
  have hrec : ∀ n : ℕ, ∀ q : M, IsStarProjection q → τ q < (n : ℝ≥0∞) * τ p₀ →
      ∃ k : ℕ, τ q = (k : ℝ≥0∞) * τ p₀ ∧
        ∃ f : Fin k → M, (∀ i, StarProjection.IsMinimalProjection (f i)) ∧
          (∀ i j, i ≠ j → f i * f j = 0) ∧ ∑ i, f i = q := by
    intro n; induction n with
    | zero => intro q _ hlt; simp at hlt
    | succ m ih =>
      intro q hq hlt
      by_cases hq0 : q = 0
      · exact ⟨0, by simp [hq0, hM.2.map_zero], Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
          by simp [hq0]⟩
      · rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral
            (isProjectionCentral_of_isFactor hM.1) hp₀.isStarProjection hq with h | h
        · obtain ⟨e, he, heq, hp₀e⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp h
          have he_min := isMinimalProjection_of_equiv hp₀ he hp₀e
          have hτe : τ e = τ p₀ := trace_eq_of_isMinimalProjection hM he_min hp₀
          have hrem_proj := heq.isStarProjection_sub he hq
          have hrem_lt : τ (q - e) < (m : ℝ≥0∞) * τ p₀ := by
            have hsum := hM.2.map_sub_add_of_projLe he hq heq
            rw [hτe] at hsum
            rw [← hsum, Nat.cast_succ, add_mul, one_mul] at hlt
            exact (ENNReal.add_lt_add_iff_right hfin₀.ne).mp hlt
          obtain ⟨k, hτk, f, hf_min, hf_orth, hf_sum⟩ := ih (q - e) hrem_proj hrem_lt
          refine ⟨k + 1, ?_, Fin.cons e f, ?_, ?_, ?_⟩
          · rw [← hM.2.map_sub_add_of_projLe he hq heq, hτe, hτk, Nat.cast_succ, add_mul, one_mul]
          · intro i; refine Fin.cases he_min hf_min i
          · intro i j hij
            have he_rem : e * (q - e) = 0 := by
              rw [mul_sub, heq.mul_eq, he.isIdempotentElem.eq, sub_self]
            have he_f : ∀ r : Fin k, e * f r = 0 := fun r ↦ by
              have hle : StarProjection.ProjLe (f r) (q - e) := hf_sum ▸
                projLe_finset_sum (fun a _ ↦ (hf_min a).isStarProjection)
                  (fun a _ b _ hab ↦ hf_orth a b hab) (Finset.mem_univ r)
              have h1 : (q - e) * f r = f r :=
                (hle.commute (hf_min r).isStarProjection hrem_proj).eq.symm.trans hle.mul_eq
              rw [← h1, ← mul_assoc, he_rem, zero_mul]
            refine Fin.cases ?_ (fun i' ↦ ?_) i hij
            · intro h0j
              refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ he_f j') j h0j
            · intro hsj
              refine Fin.cases (fun _ ↦ ?_) (fun j' h' ↦ ?_) j hsj
              · exact (StarProjection.mul_eq_zero_iff_of_isStarProjection he
                  (hf_min i').isStarProjection).mp (he_f i')
              · exact hf_orth i' j' fun h ↦ h' (congrArg Fin.succ h)
          · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hf_sum, add_sub_cancel]
        · obtain ⟨e, he, hep₀, hqe⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp h
          have he0 : e ≠ 0 := fun h0 ↦ hq0
            ((StarProjection.murrayVonNeumannEquiv_zero_right_iff hq).mp (h0 ▸ hqe))
          have he_eq : e = p₀ := (hp₀.eq_zero_or_eq_of_projLe he hep₀).resolve_left he0
          have hq_min := isMinimalProjection_of_equiv hp₀ hq (he_eq ▸ hqe).symm
          exact ⟨1, by rw [Nat.cast_one, one_mul, trace_eq_of_isMinimalProjection hM hq_min hp₀],
            fun _ ↦ q, fun _ ↦ hq_min, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, by simp⟩
  have hposR : 0 < (τ p₀).toReal := ENNReal.toReal_pos hpos₀.ne' hfin₀.ne
  obtain ⟨n, hn⟩ := exists_nat_gt ((τ p).toReal / (τ p₀).toReal)
  have hlt : τ p < (n : ℝ≥0∞) * τ p₀ := by
    rw [← ENNReal.ofReal_toReal hp_fin.ne, ← ENNReal.ofReal_toReal hfin₀.ne,
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (lt_of_le_of_lt (div_nonneg ENNReal.toReal_nonneg hposR.le) hn) hposR)).mpr
      ((div_lt_iff₀ hposR).mp hn)
  exact hrec n p hp hlt

/-- In a Type I semifinite factor, every projection (finite or infinite) is the supremum of a
pairwise orthogonal family of minimal projections. -/
theorem exists_orth_minimal_projSupFamily_of_isTypeIFactor (hM : IsSemifiniteFactor M τ)
    (hI : IsTypeIFactor M) {p : M} (hp : IsStarProjection p) :
    ∃ S : Set M, (∀ q ∈ S, StarProjection.IsMinimalProjection q ∧ StarProjection.ProjLe q p) ∧
      S.Pairwise (fun a b ↦ a * b = 0) ∧ projSupFamily (fun q : S ↦ q.1) = p := by
  obtain ⟨_, p₀, hp₀⟩ := hI
  let P : Set (Set M) := {S | (∀ q ∈ S, StarProjection.IsMinimalProjection q ∧
      StarProjection.ProjLe q p) ∧ S.Pairwise (fun a b ↦ a * b = 0)}
  obtain ⟨S, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun q ⟨T, hTc, hqT⟩ ↦ (hc hTc).1 q hqT,
      fun a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h ha) hb hne) (fun h ↦ (hc hT₁).2 ha (h hb) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hSP := hSmax.prop
  let r := projSupFamily (fun q : S ↦ q.1)
  have hr := isStarProjection_projSupFamily (fun q : S ↦ q.1)
  have hrp : StarProjection.ProjLe r p :=
    projSupFamily_projLe (fun q : S ↦ (hSP.1 q.1 q.2).1.isStarProjection) hp
      (fun q : S ↦ (hSP.1 q.1 q.2).2)
  refine ⟨S, hSP.1, hSP.2, ?_⟩
  by_contra hne
  have hrem0 : p - r ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
  have hrem_proj := hrp.isStarProjection_sub hr hp
  have hex_min : ∃ e : M,
      StarProjection.IsMinimalProjection e ∧ StarProjection.ProjLe e (p - r) := by
    rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral
        (isProjectionCentral_of_isFactor hM.1) hp₀.isStarProjection hrem_proj with h | h
    · obtain ⟨e, he, her, hp₀e⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp h
      exact ⟨e, isMinimalProjection_of_equiv hp₀ he hp₀e, her⟩
    · obtain ⟨e, he, hep₀, hre⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp h
      have he0 : e ≠ 0 := fun h0 ↦ hrem0
        ((StarProjection.murrayVonNeumannEquiv_zero_right_iff hrem_proj).mp (h0 ▸ hre))
      have he_eq : e = p₀ := (hp₀.eq_zero_or_eq_of_projLe he hep₀).resolve_left he0
      exact ⟨p - r, isMinimalProjection_of_equiv hp₀ hrem_proj (he_eq ▸ hre).symm,
        StarProjection.projLe_refl hrem_proj⟩
  obtain ⟨e, he_min, her⟩ := hex_min
  have hep : StarProjection.ProjLe e p := her.trans (by
    rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hrp.mul_eq])
  have he_orth : ∀ s ∈ S, s * e = 0 ∧ e * s = 0 := fun s hs ↦ by
    have hsr : StarProjection.ProjLe s r :=
      projLe_projSupFamily (fun q : S ↦ q.1)
        (fun q : S ↦ (hSP.1 q.1 q.2).1.isStarProjection) ⟨s, hs⟩
    have hre0 : r * (p - r) = 0 := by rw [mul_sub, hrp.mul_eq, hr.isIdempotentElem.eq, sub_self]
    have hse : s * e = 0 := by
      calc s * e = (s * r) * ((p - r) * e) := by
            rw [hsr.mul_eq, (her.commute he_min.isStarProjection hrem_proj).eq.symm, her.mul_eq]
        _ = s * (r * (p - r)) * e := by simp only [mul_assoc]
        _ = 0 := by rw [hre0, mul_zero, zero_mul]
    exact ⟨hse, (StarProjection.mul_eq_zero_iff_of_isStarProjection (hSP.1 s hs).1.isStarProjection
      he_min.isStarProjection).mp hse⟩
  have he_not : e ∉ S := fun hmem ↦ he_min.ne_zero
    ((he_min.isStarProjection.isIdempotentElem.eq).symm.trans (he_orth e hmem).1)
  have hins : insert e S ∈ P := ⟨by
    rintro q (rfl | hq); · exact ⟨he_min, hep⟩
    · exact hSP.1 q hq, by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact (hab rfl).elim
    · exact (he_orth b hb).2
    · exact (he_orth a ha).1
    · exact hSP.2 ha hb hab⟩
  exact he_not (hSmax.mem_of_prop_insert hins)

/-- **Type II halving**: in any diffuse semifinite factor, every projection `p` splits as a sum
of two orthogonal Murray–von Neumann equivalent projections `q₁ + q₂ = p`. -/
theorem exists_orth_equiv_add_eq_of_isTypeIIFactor (hM : IsSemifiniteFactor M τ)
    (hII : ¬ IsTypeIFactor M) {p : M} (hp : IsStarProjection p) :
    ∃ q₁ q₂ : M, IsStarProjection q₁ ∧ IsStarProjection q₂ ∧ q₁ * q₂ = 0 ∧
      q₁ + q₂ = p ∧ StarProjection.MurrayVonNeumannEquiv q₁ q₂ := by
  let P : Set (Set M) := {S | (∀ v ∈ S, IsPartialIsometry v ∧
      StarProjection.ProjLe (star v * v) p ∧ StarProjection.ProjLe (v * star v) p ∧
      (star v * v) * (v * star v) = 0) ∧
    S.Pairwise fun v w ↦ (star v * v + v * star v) * (star w * w + w * star w) = 0}
  obtain ⟨S, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun v ⟨T, hTc, hvT⟩ ↦ (hc hTc).1 v hvT,
      fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hv) hw hne) (fun h ↦ (hc hT₁).2 hv (h hw) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hSP := hSmax.prop
  have hpair : ∀ v w : S, v ≠ w →
      (star v.1 * v.1) * (star w.1 * w.1) = 0 ∧ (v.1 * star v.1) * (w.1 * star w.1) = 0 ∧
      (star v.1 * v.1) * (w.1 * star w.1) = 0 := fun v w hvw ↦ by
    have h0 := hSP.2 v.2 w.2 (Subtype.coe_ne_coe.mpr hvw)
    have hv1 := (hSP.1 v.1 v.2).1.isStarProjection_star_mul_self
    have hv2 := (hSP.1 v.1 v.2).1.isStarProjection_mul_star_self
    have hw1 := (hSP.1 w.1 w.2).1.isStarProjection_star_mul_self
    have hw2 := (hSP.1 w.1 w.2).1.isStarProjection_mul_star_self
    have hle_v1 : star v.1 * v.1 * (star v.1 * v.1 + v.1 * star v.1) = star v.1 * v.1 := by
      rw [mul_add, hv1.isIdempotentElem.eq, (hSP.1 v.1 v.2).2.2.2, add_zero]
    have hle_v2 : v.1 * star v.1 * (star v.1 * v.1 + v.1 * star v.1) = v.1 * star v.1 := by
      rw [mul_add, (StarProjection.mul_eq_zero_iff_of_isStarProjection hv1 hv2).mp
        (hSP.1 v.1 v.2).2.2.2, hv2.isIdempotentElem.eq, zero_add]
    have hle_w1 : (star w.1 * w.1 + w.1 * star w.1) * (star w.1 * w.1) = star w.1 * w.1 := by
      rw [add_mul, hw1.isIdempotentElem.eq,
        (StarProjection.mul_eq_zero_iff_of_isStarProjection hw1 hw2).mp (hSP.1 w.1 w.2).2.2.2,
        add_zero]
    have hle_w2 : (star w.1 * w.1 + w.1 * star w.1) * (w.1 * star w.1) = w.1 * star w.1 := by
      rw [add_mul, (hSP.1 w.1 w.2).2.2.2, hw2.isIdempotentElem.eq, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · calc (star v.1 * v.1) * (star w.1 * w.1)
          = (star v.1 * v.1 * (star v.1 * v.1 + v.1 * star v.1)) *
              ((star w.1 * w.1 + w.1 * star w.1) * (star w.1 * w.1)) := by rw [hle_v1, hle_w1]
        _ = star v.1 * v.1 * ((star v.1 * v.1 + v.1 * star v.1) *
              (star w.1 * w.1 + w.1 * star w.1)) * (star w.1 * w.1) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    · calc (v.1 * star v.1) * (w.1 * star w.1)
          = (v.1 * star v.1 * (star v.1 * v.1 + v.1 * star v.1)) *
              ((star w.1 * w.1 + w.1 * star w.1) * (w.1 * star w.1)) := by rw [hle_v2, hle_w2]
        _ = v.1 * star v.1 * ((star v.1 * v.1 + v.1 * star v.1) *
              (star w.1 * w.1 + w.1 * star w.1)) * (w.1 * star w.1) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    · calc (star v.1 * v.1) * (w.1 * star w.1)
          = (star v.1 * v.1 * (star v.1 * v.1 + v.1 * star v.1)) *
              ((star w.1 * w.1 + w.1 * star w.1) * (w.1 * star w.1)) := by rw [hle_v1, hle_w2]
        _ = star v.1 * v.1 * ((star v.1 * v.1 + v.1 * star v.1) *
              (star w.1 * w.1 + w.1 * star w.1)) * (w.1 * star w.1) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
  obtain ⟨W, _, _, hsrc, hrng⟩ := exists_sotSum_indexed_partialIsometry (fun v : S ↦ v.1)
    (fun v ↦ (hSP.1 v.1 v.2).1) (fun v w hvw ↦ ⟨(hpair v w hvw).1, (hpair v w hvw).2.1⟩)
  let q₁ := projSupFamily (fun v : S ↦ star v.1 * v.1)
  let q₂ := projSupFamily (fun v : S ↦ v.1 * star v.1)
  have hq₁ := isStarProjection_projSupFamily (fun v : S ↦ star v.1 * v.1)
  have hq₂ := isStarProjection_projSupFamily (fun v : S ↦ v.1 * star v.1)
  have hq₁q₂ : q₁ * q₂ = 0 := by
    refine projSupFamily_mul_eq_zero (fun v : S ↦ (hSP.1 v.1 v.2).1.isStarProjection_star_mul_self)
      hq₂ fun v ↦ (StarProjection.mul_eq_zero_iff_of_isStarProjection hq₂
        (hSP.1 v.1 v.2).1.isStarProjection_star_mul_self).mp
        (projSupFamily_mul_eq_zero (fun w : S ↦ (hSP.1 w.1 w.2).1.isStarProjection_mul_star_self)
          (hSP.1 v.1 v.2).1.isStarProjection_star_mul_self fun w ↦
            (StarProjection.mul_eq_zero_iff_of_isStarProjection
              (hSP.1 v.1 v.2).1.isStarProjection_star_mul_self
              (hSP.1 w.1 w.2).1.isStarProjection_mul_star_self).mp <| by
              by_cases hvw : v = w
              · subst hvw; exact (hSP.1 v.1 v.2).2.2.2
              · exact (hpair v w hvw).2.2)
  have hq₁₂_proj : IsStarProjection (q₁ + q₂) :=
    ⟨by change (q₁ + q₂) * (q₁ + q₂) = q₁ + q₂
        rw [add_mul, mul_add, mul_add, hq₁.isIdempotentElem.eq, hq₂.isIdempotentElem.eq, hq₁q₂,
          (StarProjection.mul_eq_zero_iff_of_isStarProjection hq₁ hq₂).mp hq₁q₂,
          add_zero, zero_add],
     by change star (q₁ + q₂) = _; rw [star_add, hq₁.isSelfAdjoint.star_eq,
          hq₂.isSelfAdjoint.star_eq]⟩
  have hq₁₂_le : StarProjection.ProjLe (q₁ + q₂) p := by
    rw [StarProjection.projLe_iff, add_mul,
      (projSupFamily_projLe (fun v : S ↦ (hSP.1 v.1 v.2).1.isStarProjection_star_mul_self) hp
        (fun v ↦ (hSP.1 v.1 v.2).2.1)).mul_eq,
      (projSupFamily_projLe (fun v : S ↦ (hSP.1 v.1 v.2).1.isStarProjection_mul_star_self) hp
        (fun v ↦ (hSP.1 v.1 v.2).2.2.1)).mul_eq]
  have hsum_eq : q₁ + q₂ = p := by
    by_contra hne
    let r := p - (q₁ + q₂)
    have hr0 : r ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
    have hr := hq₁₂_le.isStarProjection_sub hq₁₂_proj hp
    have hnot_min : ¬ StarProjection.IsMinimalProjection r := fun hm ↦ hII ⟨hM.1, r, hm⟩
    rw [StarProjection.isMinimalProjection_iff] at hnot_min
    push Not at hnot_min
    obtain ⟨a, ha, har, ha0, har_ne⟩ := hnot_min hr0 hr
    let b := r - a
    have hb := har.isStarProjection_sub ha hr
    have hb0 : b ≠ 0 := fun h0 ↦ har_ne (sub_eq_zero.mp h0).symm
    have hab : a * b = 0 := by rw [mul_sub, har.mul_eq, ha.isIdempotentElem.eq, sub_self]
    have hsub_pair : ∃ v : M, IsPartialIsometry v ∧ StarProjection.ProjLe (star v * v) r ∧
        StarProjection.ProjLe (v * star v) r ∧ (star v * v) * (v * star v) = 0 ∧ v ≠ 0 := by
      rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral
          (isProjectionCentral_of_isFactor hM.1) ha hb with h | h
      · obtain ⟨b', hb', hb'b, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp h
        let v := heq.normalizedWitness
        have hv1 : star v * v = a := heq.star_normalizedWitness_mul_self ha hb'
        have hv2 : v * star v = b' := heq.normalizedWitness_mul_star_self ha hb'
        refine ⟨v, heq.isPartialIsometry_normalizedWitness ha hb', hv1 ▸ har,
          hv2 ▸ hb'b.trans (by rw [StarProjection.projLe_iff, sub_mul, hr.isIdempotentElem.eq,
            har.mul_eq]), ?_, fun hv0 ↦ ha0 (by rw [← hv1, hv0, mul_zero])⟩
        have hbb' : b * b' = b' := (hb'b.commute hb' hb).eq.symm.trans hb'b.mul_eq
        rw [hv1, hv2, ← hbb', ← mul_assoc, hab, zero_mul]
      · obtain ⟨a', ha', ha'a, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp h
        let v := heq.normalizedWitness
        have hv1 : star v * v = b := heq.star_normalizedWitness_mul_self hb ha'
        have hv2 : v * star v = a' := heq.normalizedWitness_mul_star_self hb ha'
        have hba : b * a = 0 := (StarProjection.mul_eq_zero_iff_of_isStarProjection ha hb).mp hab
        refine ⟨v, heq.isPartialIsometry_normalizedWitness hb ha',
          hv1 ▸ (by rw [StarProjection.projLe_iff, sub_mul, hr.isIdempotentElem.eq, har.mul_eq]),
          hv2 ▸ ha'a.trans har, ?_, fun hv0 ↦ hb0 (by rw [← hv1, hv0, mul_zero])⟩
        have haa' : a * a' = a' := (ha'a.commute ha' ha).eq.symm.trans ha'a.mul_eq
        rw [hv1, hv2, ← haa', ← mul_assoc, hba, zero_mul]
    obtain ⟨v, hv_pi, hv_src, hv_rng, hv_orth, hv0⟩ := hsub_pair
    have hr_le_p : StarProjection.ProjLe r p := by
      rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hq₁₂_le.mul_eq]
    have hv_orth_S : ∀ w ∈ S, (star v * v + v * star v) * (star w * w + w * star w) = 0 ∧
        (star w * w + w * star w) * (star v * v + v * star v) = 0 := fun w hw ↦ by
      have hw_le : StarProjection.ProjLe (star w * w + w * star w) (q₁ + q₂) := by
        rw [StarProjection.projLe_iff, add_mul, mul_add, mul_add,
          (projLe_projSupFamily (fun x : S ↦ star x.1 * x.1)
            (fun x ↦ (hSP.1 x.1 x.2).1.isStarProjection_star_mul_self) ⟨w, hw⟩).mul_eq,
          (projLe_projSupFamily (fun x : S ↦ x.1 * star x.1)
            (fun x ↦ (hSP.1 x.1 x.2).1.isStarProjection_mul_star_self) ⟨w, hw⟩).mul_eq]
        have h1 : (star w * w) * q₂ = 0 := by
          have hle1 := projLe_projSupFamily (fun x : S ↦ star x.1 * x.1)
            (fun x ↦ (hSP.1 x.1 x.2).1.isStarProjection_star_mul_self) ⟨w, hw⟩
          rw [← hle1.mul_eq, mul_assoc, hq₁q₂, mul_zero]
        have h2 : (w * star w) * q₁ = 0 := by
          have hle2 := projLe_projSupFamily (fun x : S ↦ x.1 * star x.1)
            (fun x ↦ (hSP.1 x.1 x.2).1.isStarProjection_mul_star_self) ⟨w, hw⟩
          rw [← hle2.mul_eq, mul_assoc,
            (StarProjection.mul_eq_zero_iff_of_isStarProjection hq₁ hq₂).mp hq₁q₂, mul_zero]
        rw [h1, h2, add_zero, zero_add]
      have hrv_le : StarProjection.ProjLe (star v * v + v * star v) r := by
        rw [StarProjection.projLe_iff, add_mul, hv_src.mul_eq, hv_rng.mul_eq]
      have hrq0 : r * (q₁ + q₂) = 0 := by
        rw [sub_mul, (hq₁₂_le.commute hq₁₂_proj hp).eq.symm, hq₁₂_le.mul_eq,
          hq₁₂_proj.isIdempotentElem.eq, sub_self]
      have hvw0 : (star v * v + v * star v) * (star w * w + w * star w) = 0 := by
        have hw_sa : IsSelfAdjoint (star w * w + w * star w) :=
          (hSP.1 w hw).1.isStarProjection_star_mul_self.isSelfAdjoint.add
            (hSP.1 w hw).1.isStarProjection_mul_star_self.isSelfAdjoint
        have hw_right : (q₁ + q₂) * (star w * w + w * star w) = star w * w + w * star w := by
          have h := congrArg star hw_le.mul_eq
          rwa [star_mul, hw_sa.star_eq, hq₁₂_proj.isSelfAdjoint.star_eq] at h
        calc (star v * v + v * star v) * (star w * w + w * star w)
            = ((star v * v + v * star v) * r) * ((q₁ + q₂) * (star w * w + w * star w)) := by
              rw [hrv_le.mul_eq, hw_right]
          _ = (star v * v + v * star v) * (r * (q₁ + q₂)) * (star w * w + w * star w) := by
              simp only [mul_assoc]
          _ = 0 := by rw [hrq0, mul_zero, zero_mul]
      have hwv0 : (star w * w + w * star w) * (star v * v + v * star v) = 0 := by
        have h := congrArg star hvw0
        rw [star_mul, star_zero,
          (hv_pi.isStarProjection_star_mul_self.isSelfAdjoint.add
            hv_pi.isStarProjection_mul_star_self.isSelfAdjoint).star_eq,
          ((hSP.1 w hw).1.isStarProjection_star_mul_self.isSelfAdjoint.add
            (hSP.1 w hw).1.isStarProjection_mul_star_self.isSelfAdjoint).star_eq] at h
        exact h
      exact ⟨hvw0, hwv0⟩
    have hv_not : v ∉ S := fun hmem ↦ by
      have h0 := (hv_orth_S v hmem).1
      have hsq : (star v * v + v * star v) * (star v * v + v * star v) =
          star v * v + v * star v := by
        have hv1 := hv_pi.isStarProjection_star_mul_self
        have hv2 := hv_pi.isStarProjection_mul_star_self
        rw [add_mul, mul_add, mul_add, hv1.isIdempotentElem.eq, hv2.isIdempotentElem.eq, hv_orth,
          (StarProjection.mul_eq_zero_iff_of_isStarProjection hv1 hv2).mp hv_orth,
          add_zero, zero_add]
      rw [hsq] at h0
      have hsrc0 : star v * v = 0 := le_antisymm
        (by rw [← h0]; exact le_add_of_nonneg_right (mul_star_self_nonneg v))
        (star_mul_self_nonneg v)
      exact hv0 (star_mul_self_eq_zero.mp hsrc0)
    have hins : insert v S ∈ P := ⟨by
      rintro w (rfl | hw)
      · exact ⟨hv_pi, hv_src.trans hr_le_p, hv_rng.trans hr_le_p, hv_orth⟩
      · exact hSP.1 w hw, by
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact (hab rfl).elim
      · exact (hv_orth_S b hb).1
      · exact (hv_orth_S a ha).2
      · exact hSP.2 ha hb hab⟩
    exact hv_not (hSmax.mem_of_prop_insert hins)
  exact ⟨q₁, q₂, hq₁, hq₂, hq₁q₂, hsum_eq, ⟨W, hsrc, hrng⟩⟩

/-- In a Type II semifinite factor, every finite-trace projection `p` has a subprojection of trace
`τ p / 2`. -/
theorem exists_half_projLe_of_isTypeIIFactor (hM : IsSemifiniteFactor M τ)
    (hII : ¬ IsTypeIFactor M) {p : M} (hp : IsStarProjection p) :
    ∃ q : M, IsStarProjection q ∧ StarProjection.ProjLe q p ∧ τ q = τ p / 2 := by
  obtain ⟨q₁, q₂, hq₁, hq₂, h12, hadd, heq⟩ :=
    exists_orth_equiv_add_eq_of_isTypeIIFactor hM hII hp
  have hτeq : τ q₁ = τ q₂ := (hM.2.isDimensionFunction
    (isProjectionCentral_of_isFactor hM.1)).congr_of_murrayVonNeumannEquiv hq₁ hq₂ heq
  have hτsum : τ p = 2 * τ q₁ := by
    rw [← hadd, hM.2.map_add hq₁.nonneg hq₂.nonneg, ← hτeq, two_mul]
  have hle : StarProjection.ProjLe q₁ p := by
    rw [StarProjection.projLe_iff, ← hadd, mul_add, hq₁.isIdempotentElem.eq, h12, add_zero]
  refine ⟨q₁, hq₁, hle, ?_⟩
  rw [hτsum, ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- In a Type II semifinite factor, for every projection `p` and every `r ≤ τ p` with `r < ⊤`,
there exists a subprojection `q ≤_proj p` of trace `r`. -/
theorem exists_projLe_of_le_of_isTypeIIFactor (hM : IsSemifiniteFactor M τ)
    (hII : ¬ IsTypeIFactor M) {p : M} (hp : IsStarProjection p) {r : ℝ≥0∞}
    (hr_le : r ≤ τ p) (hr_fin : r < ⊤) :
    ∃ q : M, IsStarProjection q ∧ StarProjection.ProjLe q p ∧ τ q = r := by
  classical
  let P : Set (Set M) := {S | (∀ q ∈ S, IsStarProjection q ∧ StarProjection.ProjLe q p ∧ q ≠ 0) ∧
    S.Pairwise (fun a b ↦ a * b = 0) ∧ (∑' q : S, τ q.1) ≤ r}
  obtain ⟨S, hSmax⟩ := zorn_subset P fun c hc hch ↦ by
    refine ⟨⋃₀ c, ⟨fun q ⟨T, hTc, hqT⟩ ↦ (hc hTc).1 q hqT,
      fun a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2.1 (h ha) hb hne) (fun h ↦ (hc hT₁).2.1 ha (h hb) hne), ?_⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    have hex_T : ∀ G : Finset (⋃₀ c : Set M),
        G = ∅ ∨ ∃ T ∈ c, ∀ q ∈ G, q.1 ∈ T := fun G ↦ by
      induction G using Finset.induction_on with
      | empty => exact Or.inl rfl
      | @insert a s ha ih =>
        obtain ⟨Ta, hTa, haTa⟩ := a.2
        rcases ih with rfl | ⟨Ts, hTs, hsTs⟩
        · exact Or.inr ⟨Ta, hTa, by rintro q hq; rw [Finset.mem_singleton.mp hq]; exact haTa⟩
        · rcases hch.total hTa hTs with h | h
          · exact Or.inr ⟨Ts, hTs, fun q hq ↦ (Finset.mem_insert.mp hq).elim
              (fun hqa ↦ hqa ▸ h haTa) (hsTs q)⟩
          · exact Or.inr ⟨Ta, hTa, fun q hq ↦ (Finset.mem_insert.mp hq).elim
              (fun hqa ↦ hqa ▸ haTa) (fun hqs ↦ h (hsTs q hqs))⟩
    rcases hex_T F with rfl | ⟨T, hTc, hFT⟩
    · simp
    · let emb : {x // x ∈ F} → T := fun x ↦ ⟨x.1.1, hFT x.1 x.2⟩
      have hemb : Function.Injective emb := fun x y hxy ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : T ↦ z.1) hxy))
      have hsum_eq : ∑ q ∈ F, τ q.1 = ∑ x ∈ Finset.univ.image emb, τ x.1 := by
        rw [Finset.sum_image (fun x _ y _ h ↦ hemb h)]
        exact (Finset.sum_attach F (fun q ↦ τ q.1)).symm
      rw [hsum_eq]
      exact (sum_le_tsum _).trans (hc hTc).2.2
  have hSP := hSmax.prop
  let q := projSupFamily (fun s : S ↦ s.1)
  have hq := isStarProjection_projSupFamily (fun s : S ↦ s.1)
  have hqp : StarProjection.ProjLe q p :=
    projSupFamily_projLe (fun s : S ↦ (hSP.1 s.1 s.2).1) hp (fun s : S ↦ (hSP.1 s.1 s.2).2.1)
  have hτq_eq : τ q = ∑' s : S, τ s.1 :=
    hM.2.map_projSupFamily_eq_tsum (fun s : S ↦ s.1) (fun s ↦ (hSP.1 s.1 s.2).1)
      (fun a b hab ↦ hSP.2.1 a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
  have hτq_le : τ q ≤ r := hτq_eq ▸ hSP.2.2
  refine ⟨q, hq, hqp, le_antisymm hτq_le ?_⟩
  by_contra hlt
  have hτq_lt : τ q < r := lt_of_not_ge hlt
  have hrem0 : p - q ≠ 0 := fun h0 ↦ ne_of_lt (lt_of_lt_of_le hτq_lt hr_le)
    (congrArg τ (sub_eq_zero.mp h0).symm)
  have hrem_proj := hqp.isStarProjection_sub hq hp
  obtain ⟨e₀, he₀, he₀_le, he₀_ne, he₀_fin⟩ := exists_finite_nonzero_projLe hM.2 hrem_proj hrem0
  have hhalf_pow : ∀ n : ℕ, ∃ e : M, IsStarProjection e ∧ StarProjection.ProjLe e e₀ ∧
      τ e = τ e₀ / 2 ^ n := fun n ↦ by
    induction n with
    | zero => exact ⟨e₀, he₀, StarProjection.projLe_refl he₀, by simp⟩
    | succ m ih =>
      obtain ⟨e, he, hee₀, hτe⟩ := ih
      obtain ⟨e', he', he'e, hτe'⟩ := exists_half_projLe_of_isTypeIIFactor hM hII he
      refine ⟨e', he', he'e.trans hee₀, ?_⟩
      rw [hτe', hτe, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
        pow_succ', ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have hδ_pos : 0 < (r - τ q).toReal :=
    ENNReal.toReal_pos (tsub_pos_of_lt hτq_lt).ne' (lt_of_le_of_lt tsub_le_self hr_fin).ne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos
    (ENNReal.toReal_pos (hM.2.map_pos_of_ne_zero he₀.nonneg he₀_ne).ne' he₀_fin.ne))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨e, he, hee₀, hτe⟩ := hhalf_pow n
  have hτe_le : τ e ≤ r - τ q := by
    have h2n : (2 : ℝ≥0∞) ^ n ≠ 0 ∧ (2 : ℝ≥0∞) ^ n ≠ ⊤ :=
      ⟨pow_ne_zero n (by norm_num), ENNReal.pow_ne_top (by norm_num)⟩
    have hreal_le : (τ e).toReal ≤ (r - τ q).toReal := by
      rw [hτe, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
      have h1 := (lt_div_iff₀ (ENNReal.toReal_pos
        (hM.2.map_pos_of_ne_zero he₀.nonneg he₀_ne).ne' he₀_fin.ne)).mp hn
      rw [one_div, inv_pow, ← div_eq_inv_mul] at h1; exact h1.le
    have hτe_ne_top : τ e ≠ ⊤ := (hτe ▸ ENNReal.div_lt_top he₀_fin.ne h2n.1).ne
    have hsub_ne_top : r - τ q ≠ ⊤ := (lt_of_le_of_lt tsub_le_self hr_fin).ne
    rw [← ENNReal.ofReal_toReal hτe_ne_top, ← ENNReal.ofReal_toReal hsub_ne_top]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have he0 : e ≠ 0 := fun h0 ↦ by
    have h1 := hτe; rw [h0, hM.2.map_zero] at h1
    have h2 : τ e₀ / 2 ^ n ≠ 0 := (ENNReal.div_pos
      (hM.2.map_pos_of_ne_zero he₀.nonneg he₀_ne).ne' (ENNReal.pow_ne_top (by norm_num))).ne'
    exact h2 h1.symm
  have he_rem : StarProjection.ProjLe e (p - q) := hee₀.trans he₀_le
  have hep : StarProjection.ProjLe e p := he_rem.trans
    (by rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hqp.mul_eq])
  have he_orth : ∀ s ∈ S, s * e = 0 ∧ e * s = 0 := fun s hs ↦ by
    have hsq := projLe_projSupFamily (fun x : S ↦ x.1) (fun x ↦ (hSP.1 x.1 x.2).1) ⟨s, hs⟩
    have hq_rem : q * (p - q) = 0 := by rw [mul_sub, hqp.mul_eq, hq.isIdempotentElem.eq, sub_self]
    have hse : s * e = 0 := by
      calc s * e = (s * q) * ((p - q) * e) := by
            rw [hsq.mul_eq, (he_rem.commute he hrem_proj).eq.symm, he_rem.mul_eq]
        _ = s * (q * (p - q)) * e := by simp only [mul_assoc]
        _ = 0 := by rw [hq_rem, mul_zero, zero_mul]
    exact ⟨hse, (StarProjection.mul_eq_zero_iff_of_isStarProjection (hSP.1 s hs).1 he).mp hse⟩
  have he_not : e ∉ S := fun hmem ↦ he0 ((he.isIdempotentElem.eq).symm.trans (he_orth e hmem).1)
  have hsum_ins : (∑' s : (insert e S : Set M), τ s.1) ≤ r := by
    rw [tsum_insert (f := τ) he_not, ← hτq_eq]
    exact (add_le_add hτe_le le_rfl).trans_eq (tsub_add_cancel_of_le hτq_le)
  have hins : insert e S ∈ P := ⟨by
    rintro x (rfl | hx); · exact ⟨he, hep, he0⟩
    · exact hSP.1 x hx, by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact (hab rfl).elim
    · exact (he_orth b hb).2
    · exact (he_orth a ha).1
    · exact hSP.2.1 ha hb hab, hsum_ins⟩
  exact he_not (hSmax.mem_of_prop_insert hins)

/-- In a Type II semifinite factor, for any `0 < c < ⊤`, every projection `p` is the supremum of a
pairwise orthogonal family of projections with traces in `{0} ∪ {c / 2^n | n : ℕ}`. -/
theorem exists_orth_dyadic_projSupFamily_of_isTypeIIFactor (hM : IsSemifiniteFactor M τ)
    (hII : ¬ IsTypeIFactor M) {p : M} (hp : IsStarProjection p) {c : ℝ≥0∞}
    (hc0 : 0 < c) (hc_fin : c < ⊤) :
    ∃ S : Set M, (∀ q ∈ S, IsStarProjection q ∧ StarProjection.ProjLe q p ∧
        (τ q = 0 ∨ ∃ n : ℕ, τ q = c / 2 ^ n)) ∧
      S.Pairwise (fun a b ↦ a * b = 0) ∧ projSupFamily (fun q : S ↦ q.1) = p := by
  let P : Set (Set M) := {S | (∀ q ∈ S, IsStarProjection q ∧ StarProjection.ProjLe q p ∧ q ≠ 0 ∧
      ∃ n : ℕ, τ q = c / 2 ^ n) ∧ S.Pairwise (fun a b ↦ a * b = 0)}
  obtain ⟨S, hSmax⟩ := zorn_subset P fun C hC hch ↦
    ⟨⋃₀ C, ⟨fun q ⟨T, hTC, hqT⟩ ↦ (hC hTC).1 q hqT,
      fun a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hC hT₂).2 (h ha) hb hne) (fun h ↦ (hC hT₁).2 ha (h hb) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hSP := hSmax.prop
  let r := projSupFamily (fun q : S ↦ q.1)
  have hr := isStarProjection_projSupFamily (fun q : S ↦ q.1)
  have hrp : StarProjection.ProjLe r p :=
    projSupFamily_projLe (fun q : S ↦ (hSP.1 q.1 q.2).1) hp (fun q : S ↦ (hSP.1 q.1 q.2).2.1)
  refine ⟨S, fun q hq ↦ ⟨(hSP.1 q hq).1, (hSP.1 q hq).2.1, Or.inr (hSP.1 q hq).2.2.2⟩, hSP.2, ?_⟩
  by_contra hne
  have hrem0 : p - r ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
  have hrem_proj := hrp.isStarProjection_sub hr hp
  obtain ⟨e₀, he₀, he₀_le, he₀_ne, he₀_fin⟩ := exists_finite_nonzero_projLe hM.2 hrem_proj hrem0
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hc_fin.ne
  have heR : 0 < (τ e₀).toReal :=
    ENNReal.toReal_pos (hM.2.map_pos_of_ne_zero he₀.nonneg he₀_ne).ne' he₀_fin.ne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos heR hcR) (by norm_num : (1 / 2 : ℝ) < 1)
  have hcn_le : c / 2 ^ n ≤ τ e₀ := by
    have h2n : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [← ENNReal.ofReal_toReal (ENNReal.div_lt_top hc_fin.ne h2n).ne,
      ← ENNReal.ofReal_toReal he₀_fin.ne, ENNReal.toReal_div, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (lt_div_iff₀ hcR).mp hn
    rw [one_div, inv_pow, ← div_eq_inv_mul] at h1; exact h1.le
  have hcn_fin : c / 2 ^ n < ⊤ := ENNReal.div_lt_top hc_fin.ne (pow_ne_zero n (by norm_num))
  obtain ⟨e, he, hee₀, hτe⟩ :=
    exists_projLe_of_le_of_isTypeIIFactor hM hII he₀ hcn_le hcn_fin
  have he0 : e ≠ 0 := fun h0 ↦ by
    rw [h0, hM.2.map_zero] at hτe
    exact (ENNReal.div_pos hc0.ne' (ENNReal.pow_ne_top (by norm_num))).ne' hτe.symm
  have he_rem := hee₀.trans he₀_le
  have hep := he_rem.trans
    (by rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hrp.mul_eq])
  have he_orth : ∀ s ∈ S, s * e = 0 ∧ e * s = 0 := fun s hs ↦ by
    have hsr := projLe_projSupFamily (fun x : S ↦ x.1) (fun x ↦ (hSP.1 x.1 x.2).1) ⟨s, hs⟩
    have hr_rem : r * (p - r) = 0 := by rw [mul_sub, hrp.mul_eq, hr.isIdempotentElem.eq, sub_self]
    have hse : s * e = 0 := by
      calc s * e = (s * r) * ((p - r) * e) := by
            rw [hsr.mul_eq, (he_rem.commute he hrem_proj).eq.symm, he_rem.mul_eq]
        _ = s * (r * (p - r)) * e := by simp only [mul_assoc]
        _ = 0 := by rw [hr_rem, mul_zero, zero_mul]
    exact ⟨hse, (StarProjection.mul_eq_zero_iff_of_isStarProjection (hSP.1 s hs).1 he).mp hse⟩
  have he_not : e ∉ S := fun hmem ↦ he0 ((he.isIdempotentElem.eq).symm.trans (he_orth e hmem).1)
  exact he_not (hSmax.mem_of_prop_insert ⟨by
    rintro q (rfl | hq); · exact ⟨he, hep, he0, n, hτe⟩
    · exact hSP.1 q hq, by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact (hab rfl).elim
    · exact (he_orth b hb).2
    · exact (he_orth a ha).1
    · exact hSP.2 ha hb hab⟩)

omit [Nontrivial H] in
private lemma exists_matrixUnits_of_orth_equiv {n : ℕ} (hn : 2 ≤ n) {f : Fin n → M}
    (hf : ∀ i, IsStarProjection (f i)) (horth : ∀ i j, i ≠ j → f i * f j = 0)
    (hsum : ∑ i, f i = 1)
    (heq : ∀ i, StarProjection.MurrayVonNeumannEquiv (f ⟨0, by omega⟩) (f i)) :
    ∃ e : Fin n → Fin n → M, (∀ i j, star (e i j) = e j i) ∧
      (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ ∑ i, e i i = 1 := by
  classical
  let z0 : Fin n := ⟨0, by omega⟩
  let w : Fin n → M := fun i ↦ (heq i).normalizedWitness
  have hw1 : ∀ i, star (w i) * w i = f z0 := fun i ↦
    (heq i).star_normalizedWitness_mul_self (hf z0) (hf i)
  have hw2 : ∀ i, w i * star (w i) = f i := fun i ↦
    (heq i).normalizedWitness_mul_star_self (hf z0) (hf i)
  have hwR : ∀ i, w i * f z0 = w i := fun i ↦
    (heq i).normalizedWitness_mul_right (hf z0)
  have hwL : ∀ i, f i * w i = w i := fun i ↦
    (heq i).left_mul_normalizedWitness (hf i)
  refine ⟨fun i j ↦ w i * star (w j), fun i j ↦ by rw [star_mul, star_star],
    fun i j k l ↦ ?_, by simp only [hw2, hsum]⟩
  split_ifs with hjk
  · subst hjk
    rw [mul_assoc (w i) (star (w j)) (w j * star (w l)),
      ← mul_assoc (star (w j)) (w j) (star (w l)), hw1, ← mul_assoc (w i) (f z0), hwR]
  · have hstar_fj : star (w j) * f j = star (w j) := by
      have h := congrArg star (hwL j); rwa [star_mul, (hf j).isSelfAdjoint.star_eq] at h
    calc (w i * star (w j)) * (w k * star (w l))
        = w i * ((star (w j) * f j) * (f k * w k)) * star (w l) := by
          rw [hstar_fj, hwL k]; simp only [mul_assoc]
      _ = w i * (star (w j) * (f j * f k) * w k) * star (w l) := by simp only [mul_assoc]
      _ = 0 := by rw [horth j k hjk, mul_zero, zero_mul, mul_zero, zero_mul]

private lemma eq_scalar_of_isMinimalProjection_one (h1 : StarProjection.IsMinimalProjection (1 : M))
    {x : M} (hx : 0 ≤ x) : ∃ c : ℝ, x = (c : ℂ) • (1 : M) := by
  let S : Set ℝ := {t : ℝ | spectralProjLe x hx t = 1}
  have hS_ne : S.Nonempty := ⟨‖x‖, spectralProjLe_eq_one_of_le hx
    (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
      hx.isSelfAdjoint.le_algebraMap_norm_self)⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, fun t ht ↦ ?_⟩
    by_contra hlt
    have ht0 : t < 0 := lt_of_not_ge hlt
    have hle : x ≤ (t : ℂ) • (1 : M) := by
      simpa [show spectralProjLe x hx t = 1 from ht] using spectralProjLe_mul_le x hx t
    have h0le : (0 : M) ≤ (t : ℂ) • (1 : M) := hx.trans hle
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
    have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr h0le)).2 ξ
    have heval : (((t : ℂ) • (1 : M) : M) : H →L[ℂ] H).reApplyInnerSelf ξ = t * ‖ξ‖ ^ 2 := by
      have hre_sq : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) ξ)
      simp only [ContinuousLinearMap.reApplyInnerSelf, SetLike.val_smul, smul_apply,
        OneMemClass.coe_one, one_apply_eq_self, inner_smul_left, RCLike.re_to_complex,
        Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hre_sq]
    rw [heval] at hpos
    have : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    nlinarith
  let c := sInf S
  refine ⟨c, ?_⟩
  apply Subtype.ext; refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hdiff_sa : IsSelfAdjoint ((x - (c : ℂ) • (1 : M) : M) : H →L[ℂ] H) :=
    (Subtype.coe_le_coe.mpr hx).isSelfAdjoint.sub (by
      rw [IsSelfAdjoint, SetLike.val_smul, star_smul, OneMemClass.coe_one, star_one,
        Complex.star_def, Complex.conj_ofReal])
  have hinner0 : ∀ v : H, ⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ = 0 := fun v ↦ by
    have hre_abs : ∀ ε > 0, |(⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ).re| ≤ ε * ‖v‖ ^ 2 := by
      intro ε hε
      obtain ⟨t, htS, htc⟩ := Real.lt_sInf_add_pos hS_ne hε
      have hup : x ≤ ((c + ε : ℝ) : ℂ) • (1 : M) := by
        have h1' : x ≤ (t : ℂ) • (1 : M) := by
          simpa [show spectralProjLe x hx t = 1 from htS] using spectralProjLe_mul_le x hx t
        have hdiff_nn : 0 ≤ (c + ε - t : ℝ) := by linarith
        have h2 : (0 : M) ≤ ((c + ε - t : ℝ) : ℂ) • (1 : M) :=
          nnreal_smul_nonneg ⟨c + ε - t, hdiff_nn⟩ isStarProjection_one.nonneg
        have hsub : ((c + ε : ℝ) : ℂ) • (1 : M) - (t : ℂ) • (1 : M) =
            ((c + ε - t : ℝ) : ℂ) • (1 : M) := by
          rw [← sub_smul]; congr 1; push_cast; ring
        exact h1'.trans (sub_nonneg.mp (hsub ▸ h2))
      have hgt1 : spectralProjGt x hx (c - ε) = 1 := by
        have hne1 : spectralProjLe x hx (c - ε) ≠ 1 := fun h1' ↦ by
          have : c ≤ c - ε := csInf_le hS_bdd h1'; linarith
        have h0 : spectralProjLe x hx (c - ε) = 0 :=
          (h1.eq_zero_or_eq_of_projLe (isStarProjection_spectralProjLe x hx (c - ε))
            (StarProjection.projLe_one_right _)).resolve_right hne1
        change 1 - spectralProjLe x hx (c - ε) = 1
        rw [h0, sub_zero]
      have hlo : ((c - ε : ℝ) : ℂ) • (1 : M) ≤ x := by
        have h := le_spectralProjGt_mul x hx (c - ε)
        rwa [hgt1, one_mul, mul_one] at h
      have hpos1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (sub_nonneg.mpr hup))).2 v
      have hpos2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (sub_nonneg.mpr hlo))).2 v
      have hre_sq : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) v)
      have hsmul_re : ∀ r : ℝ, (⟪(((r : ℂ) • (1 : M) : M) : H →L[ℂ] H) v, v⟫_ℂ).re =
          r * ‖v‖ ^ 2 := fun r ↦ by
        simp only [SetLike.val_smul, smul_apply, OneMemClass.coe_one, one_apply_eq_self,
          inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hre_sq]
      have hle1 : (⟪x.1 v, v⟫_ℂ).re ≤ (c + ε) * ‖v‖ ^ 2 := by
        simp only [ContinuousLinearMap.reApplyInnerSelf, AddSubgroupClass.coe_sub, sub_apply,
          inner_sub_left, RCLike.re_to_complex, Complex.sub_re] at hpos1
        rw [hsmul_re (c + ε)] at hpos1
        linarith
      have hle2 : (c - ε) * ‖v‖ ^ 2 ≤ (⟪x.1 v, v⟫_ℂ).re := by
        simp only [ContinuousLinearMap.reApplyInnerSelf, AddSubgroupClass.coe_sub, sub_apply,
          inner_sub_left, RCLike.re_to_complex, Complex.sub_re] at hpos2
        rw [hsmul_re (c - ε)] at hpos2
        linarith
      have hdiff_re : (⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ).re =
          (⟪x.1 v, v⟫_ℂ).re - c * ‖v‖ ^ 2 := by
        simp only [AddSubgroupClass.coe_sub, sub_apply, inner_sub_left, Complex.sub_re, hsmul_re]
      rw [hdiff_re, abs_le]; constructor <;> nlinarith
    have hre0 : (⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ).re = 0 := by
      by_contra hne
      have hpos : 0 < |(⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ).re| := abs_pos.mpr hne
      by_cases hv0 : v = 0
      · simp [hv0] at hne
      · have hvn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
        have h := hre_abs (|(⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ).re| / (2 * ‖v‖ ^ 2))
          (div_pos hpos (by positivity))
        have hmul : |(⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ).re| / (2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 =
            |(⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ).re| / 2 := by
          field_simp [hvn.ne']
        rw [hmul] at h; linarith
    have him0 : (⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ).im = 0 := by
      let z : ℂ := ⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ
      have hs : ⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ =
          ⟪v, (x - (c : ℂ) • (1 : M) : M).1 v⟫_ℂ :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hdiff_sa v v
      have hsym : z = starRingEnd ℂ z := by
        change ⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ =
          starRingEnd ℂ ⟪(x - (c : ℂ) • (1 : M) : M).1 v, v⟫_ℂ
        rw [inner_conj_symm]; exact hs
      have him := congrArg Complex.im hsym
      rw [Complex.conj_im] at him
      change z.im = 0; linarith
    exact Complex.ext hre0 him0
  have hzero : (((x - (c : ℂ) • (1 : M) : M) : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0 :=
    (inner_map_self_eq_zero _).mp hinner0
  have hzero_ξ : ((x - (c : ℂ) • (1 : M) : M) : H →L[ℂ] H) ξ = 0 :=
    LinearMap.congr_fun hzero ξ
  simpa [sub_eq_zero] using hzero_ξ

/-- **Matrix-unit dichotomy for semifinite factors**: every semifinite factor `(M, τ)` on a
nontrivial Hilbert space is either commutative (Type $\mathrm{I}_1$) or admits an $n \times n$
system of matrix units for some `n ≥ 2`. -/
theorem exists_matrixUnits_or_commutative_of_isSemifiniteFactor (hM : IsSemifiniteFactor M τ) :
    (∀ a b : M, a * b = b * a) ∨
      ∃ n : ℕ, 2 ≤ n ∧ ∃ e : Fin n → Fin n → M,
        (∀ i j, star (e i j) = e j i) ∧
        (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧
        ∑ i, e i i = 1 := by
  by_cases hI : IsTypeIFactor M
  · by_cases hfin : τ 1 < ⊤
    · obtain ⟨_, p₀, hp₀⟩ := hI
      obtain ⟨n, hτ1, f, hf_min, hf_orth, hf_sum⟩ :=
        exists_nat_mul_of_isTypeIFactor hM hp₀ isStarProjection_one hfin
      by_cases hn0 : n = 0
      · subst hn0; exfalso
        have h01 : (0 : M) = 1 := by rw [← hf_sum]; simp
        exact (isProjectionCentral_of_isFactor hM.1).one_ne_zero h01.symm
      · by_cases hn1 : n = 1
        · subst hn1; left
          have h1_min : StarProjection.IsMinimalProjection (1 : M) := by
            have h1eq : f 0 = 1 := by simpa using hf_sum
            exact h1eq ▸ hf_min 0
          have hall : ∀ a : M, ∃ z : ℂ, a = z • (1 : M) := fun a ↦ by
            have hdecomp_sa : ∀ b : M, IsSelfAdjoint b → ∃ r : ℝ, b = (r : ℂ) • (1 : M) :=
              fun b hb ↦ by
                have hb_pos : 0 ≤ ((‖b‖ : ℝ) : ℂ) • (1 : M) + b := by
                  have h1 := (hb.neg).le_algebraMap_norm_self
                  rw [norm_neg, Algebra.algebraMap_eq_smul_one] at h1
                  have h2 := sub_nonneg.mpr h1
                  simpa [Complex.real_smul, sub_neg_eq_add, add_comm] using h2
                obtain ⟨c, hc⟩ := eq_scalar_of_isMinimalProjection_one h1_min hb_pos
                refine ⟨c - ‖b‖, ?_⟩
                have hbeq : b = ((c : ℂ) • (1 : M)) - ((‖b‖ : ℝ) : ℂ) • (1 : M) :=
                  eq_sub_of_add_eq' hc
                calc b = ((c : ℂ) • (1 : M)) - ((‖b‖ : ℝ) : ℂ) • (1 : M) := hbeq
                  _ = ((c - ‖b‖ : ℝ) : ℂ) • (1 : M) := by rw [← sub_smul]; push_cast; rfl
            let b₁ : M := (2⁻¹ : ℂ) • (a + star a)
            let b₂ : M := (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
            have hb₁ : IsSelfAdjoint b₁ := by
              rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
              simp [b₁]
            have hb₂ : IsSelfAdjoint b₂ := by
              rw [IsSelfAdjoint, star_smul, star_sub, star_star]
              have hsc : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by simp
              rw [hsc]
              change ((2⁻¹ : ℂ) * Complex.I) • (star a - a) =
                (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
              rw [← neg_sub a (star a), smul_neg, ← neg_smul, neg_mul]
            obtain ⟨r₁, hr₁⟩ := hdecomp_sa b₁ hb₁
            obtain ⟨r₂, hr₂⟩ := hdecomp_sa b₂ hb₂
            refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
            have ha_eq : a = b₁ + Complex.I • b₂ := by
              simp only [b₁, b₂, smul_smul, smul_add, smul_sub]
              have hci : Complex.I * (-2⁻¹ * Complex.I) = 2⁻¹ := by
                calc Complex.I * (-2⁻¹ * Complex.I) = -2⁻¹ * (Complex.I * Complex.I) := by ring
                  _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring
              rw [hci]
              have hhalf : (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • a = a := by
                rw [← add_smul]; norm_num
              calc a = ((2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • a) +
                    ((2⁻¹ : ℂ) • star a - (2⁻¹ : ℂ) • star a) := by
                      rw [hhalf, sub_self, add_zero]
                _ = (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • star a +
                    ((2⁻¹ : ℂ) • a - (2⁻¹ : ℂ) • star a) := by abel
            rw [ha_eq, hr₁, hr₂, smul_smul, add_smul]
          intro a b; obtain ⟨z₁, rfl⟩ := hall a; obtain ⟨z₂, rfl⟩ := hall b
          rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
            mul_comm z₁ z₂]
        · right
          have hn2 : 2 ≤ n := by omega
          refine ⟨n, hn2, exists_matrixUnits_of_orth_equiv hn2
            (fun i ↦ (hf_min i).isStarProjection) hf_orth hf_sum fun i ↦ ?_⟩
          have hfin0 := (trace_lt_top_of_isMinimalProjection hM.2 (hf_min ⟨0, by omega⟩)).2
          exact (murrayVonNeumannEquiv_iff_trace_eq_of_lt_top hM
            (hf_min ⟨0, by omega⟩).isStarProjection (hf_min i).isStarProjection hfin0).mpr
            (trace_eq_of_isMinimalProjection hM (hf_min ⟨0, by omega⟩) (hf_min i))
    · right
      obtain ⟨S, hS_prop, hS_orth, hS_sup⟩ :=
        exists_orth_minimal_projSupFamily_of_isTypeIFactor hM hI isStarProjection_one
      have hS_inf : Infinite S := by
        by_contra hfinS
        have hfinS' : Finite S := not_infinite_iff_finite.mp hfinS
        let _ : Fintype S := Fintype.ofFinite S
        have hτ1 : τ 1 = ∑' q : S, τ q.1 := by
          rw [← hS_sup]
          exact hM.2.map_projSupFamily_eq_tsum (fun q : S ↦ q.1)
            (fun q ↦ (hS_prop q.1 q.2).1.isStarProjection)
            (fun a b hab ↦ hS_orth a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
        have hlt : τ 1 < ⊤ := by
          rw [hτ1, tsum_fintype]
          exact ENNReal.sum_lt_top.mpr fun q _ ↦
            (trace_lt_top_of_isMinimalProjection hM.2 (hS_prop q.1 q.2).1).2
        exact hfin hlt
      have hcard : Cardinal.mk (S ⊕ S) = Cardinal.mk S := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk S)]
      obtain ⟨eS⟩ := Cardinal.eq.mp hcard
      let p₁ := projSupFamily (fun s : S ↦ (eS (Sum.inl s)).1)
      let p₂ := projSupFamily (fun s : S ↦ (eS (Sum.inr s)).1)
      have hp₁ := isStarProjection_projSupFamily (fun s : S ↦ (eS (Sum.inl s)).1)
      have hp₂ := isStarProjection_projSupFamily (fun s : S ↦ (eS (Sum.inr s)).1)
      have h12 : p₁ * p₂ = 0 :=
        projSupFamily_mul_eq_zero (fun s ↦ (hS_prop _ (eS (Sum.inl s)).2).1.isStarProjection) hp₂
          fun s ↦ (StarProjection.mul_eq_zero_iff_of_isStarProjection hp₂
            (hS_prop _ (eS (Sum.inl s)).2).1.isStarProjection).mp
            (projSupFamily_mul_eq_zero (fun t ↦ (hS_prop _ (eS (Sum.inr t)).2).1.isStarProjection)
              (hS_prop _ (eS (Sum.inl s)).2).1.isStarProjection fun t ↦
                hS_orth (eS (Sum.inr t)).2 (eS (Sum.inl s)).2
                  (Subtype.coe_ne_coe.mpr (eS.injective.ne Sum.inr_ne_inl)))
      have hp₁₂ : IsStarProjection (p₁ + p₂) :=
        ⟨by change (p₁ + p₂) * (p₁ + p₂) = p₁ + p₂
            rw [add_mul, mul_add, mul_add, hp₁.isIdempotentElem.eq, hp₂.isIdempotentElem.eq, h12,
              (StarProjection.mul_eq_zero_iff_of_isStarProjection hp₁ hp₂).mp h12,
              add_zero, zero_add],
         by change star (p₁ + p₂) = _; rw [star_add, hp₁.isSelfAdjoint.star_eq,
              hp₂.isSelfAdjoint.star_eq]⟩
      have hadd1 : p₁ + p₂ = 1 := by
        refine StarProjection.ProjLe.antisymm hp₁₂ isStarProjection_one
          (StarProjection.projLe_one_right _) ?_
        rw [← hS_sup]
        refine projSupFamily_projLe (fun q : S ↦ (hS_prop q.1 q.2).1.isStarProjection) hp₁₂
          fun q ↦ ?_
        rcases hq_eq : eS.symm q with s | s
        · have hqs : q = eS (Sum.inl s) := (eS.symm_apply_eq.mp hq_eq)
          rw [hqs, StarProjection.projLe_iff, mul_add]
          have hle := projLe_projSupFamily (fun t : S ↦ (eS (Sum.inl t)).1)
            (fun t ↦ (hS_prop _ (eS (Sum.inl t)).2).1.isStarProjection) s
          have h0 : (eS (Sum.inl s)).1 * p₂ = 0 := by rw [← hle.mul_eq, mul_assoc, h12, mul_zero]
          rw [hle.mul_eq, h0, add_zero]
        · have hqs : q = eS (Sum.inr s) := (eS.symm_apply_eq.mp hq_eq)
          rw [hqs, StarProjection.projLe_iff, mul_add]
          have hle := projLe_projSupFamily (fun t : S ↦ (eS (Sum.inr t)).1)
            (fun t ↦ (hS_prop _ (eS (Sum.inr t)).2).1.isStarProjection) s
          have h0 : (eS (Sum.inr s)).1 * p₁ = 0 := by
            rw [← hle.mul_eq, mul_assoc,
              (StarProjection.mul_eq_zero_iff_of_isStarProjection hp₁ hp₂).mp h12, mul_zero]
          rw [hle.mul_eq, h0, zero_add]
      have heqv_elem : ∀ s : S,
          StarProjection.MurrayVonNeumannEquiv (eS (Sum.inl s)).1 (eS (Sum.inr s)).1 := fun s ↦
        (murrayVonNeumannEquiv_iff_trace_eq_of_lt_top hM
          (hS_prop _ (eS (Sum.inl s)).2).1.isStarProjection
          (hS_prop _ (eS (Sum.inr s)).2).1.isStarProjection
          (trace_lt_top_of_isMinimalProjection hM.2 (hS_prop _ (eS (Sum.inl s)).2).1).2).mpr
          (trace_eq_of_isMinimalProjection hM (hS_prop _ (eS (Sum.inl s)).2).1
            (hS_prop _ (eS (Sum.inr s)).2).1)
      let v : S → M := fun s ↦ (heqv_elem s).normalizedWitness
      have hv1 : ∀ s, star (v s) * v s = (eS (Sum.inl s)).1 := fun s ↦
        (heqv_elem s).star_normalizedWitness_mul_self
          (hS_prop _ (eS (Sum.inl s)).2).1.isStarProjection
          (hS_prop _ (eS (Sum.inr s)).2).1.isStarProjection
      have hv2 : ∀ s, v s * star (v s) = (eS (Sum.inr s)).1 := fun s ↦
        (heqv_elem s).normalizedWitness_mul_star_self
          (hS_prop _ (eS (Sum.inl s)).2).1.isStarProjection
          (hS_prop _ (eS (Sum.inr s)).2).1.isStarProjection
      obtain ⟨W, _, _, hW1, hW2⟩ := exists_sotSum_indexed_partialIsometry v
        (fun s ↦ (heqv_elem s).isPartialIsometry_normalizedWitness
          (hS_prop _ (eS (Sum.inl s)).2).1.isStarProjection
          (hS_prop _ (eS (Sum.inr s)).2).1.isStarProjection)
        (fun s t hst ↦ by
          rw [hv1, hv1, hv2, hv2]
          exact ⟨hS_orth (eS (Sum.inl s)).2 (eS (Sum.inl t)).2
              (Subtype.coe_ne_coe.mpr (eS.injective.ne (by simp [hst]))),
            hS_orth (eS (Sum.inr s)).2 (eS (Sum.inr t)).2
              (Subtype.coe_ne_coe.mpr (eS.injective.ne (by simp [hst])))⟩)
      have heq12 : StarProjection.MurrayVonNeumannEquiv p₁ p₂ := by
        refine ⟨W, hW1.trans (congrArg projSupFamily (funext hv1)),
          hW2.trans (congrArg projSupFamily (funext hv2))⟩
      refine ⟨2, le_rfl, exists_matrixUnits_of_orth_equiv le_rfl
        (f := ![p₁, p₂]) (fun i ↦ by fin_cases i <;> assumption)
        (fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact h12
          · exact (StarProjection.mul_eq_zero_iff_of_isStarProjection hp₁ hp₂).mp h12
          · exact (hij rfl).elim)
        (by simp [Fin.sum_univ_two, hadd1])
        (fun i ↦ by
          fin_cases i
          · exact StarProjection.murrayVonNeumannEquiv_refl hp₁
          · exact heq12)⟩
  · right
    obtain ⟨q₁, q₂, hq₁, hq₂, h12, hadd, heq12⟩ :=
      exists_orth_equiv_add_eq_of_isTypeIIFactor hM hI isStarProjection_one
    refine ⟨2, le_rfl, exists_matrixUnits_of_orth_equiv le_rfl
      (f := ![q₁, q₂]) (fun i ↦ by fin_cases i <;> assumption)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact h12
        · exact (StarProjection.mul_eq_zero_iff_of_isStarProjection hq₁ hq₂).mp h12
        · exact (hij rfl).elim)
      (by simp [Fin.sum_univ_two, hadd])
      (fun i ↦ by
        fin_cases i
        · exact StarProjection.murrayVonNeumannEquiv_refl hq₁
        · exact heq12)⟩

end SemifiniteFactor

/-! ### Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- `⊤` on `EuclideanSpace ℂ (Fin n)` equipped with `topTraceEuclidean n` is a semifinite
factor. -/
theorem isSemifiniteFactor_top_euclideanSpace (n : ℕ) :
    IsSemifiniteFactor (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))
      (topTraceEuclidean n) :=
  ⟨isFactor_top, isNormalFaithfulSemifiniteTrace_topTraceEuclidean n⟩

/-- `⊤` on `EuclideanSpace ℂ (Fin (n + 1))` is a Type I factor, witnessed by the rank-one
orthogonal projection onto the first coordinate line. -/
theorem isTypeIFactor_top_euclideanSpace (n : ℕ) :
    IsTypeIFactor (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin (n + 1)))) := by
  let e0 : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℂ)
  let L : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1))) := Submodule.span ℂ {e0}
  let p : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin (n + 1)))) := ⟨L.starProjection, by simp⟩
  have hp : IsStarProjection p :=
    ⟨Subtype.ext isStarProjection_starProjection.isIdempotentElem.eq,
      Subtype.ext isStarProjection_starProjection.isSelfAdjoint.star_eq⟩
  have hp_ne : p ≠ 0 := by
    intro h0
    have he0 : e0 ∈ L := Submodule.subset_span (Set.mem_singleton e0)
    have h1 := Submodule.starProjection_eq_self_iff.mpr he0
    have h2 : L.starProjection e0 = 0 := by
      have := DFunLike.congr_fun (congrArg Subtype.val h0) e0
      simpa [p] using this
    have hne : e0 ≠ 0 := by
      intro hz
      have := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ v.ofLp 0) hz
      simp [e0] at this
    exact hne (h1.symm.trans h2)
  refine ⟨isFactor_top, p, ?_⟩
  rw [StarProjection.isMinimalProjection_iff]
  refine ⟨hp_ne, hp, fun q hq hqp ↦ ?_⟩
  have hq_sub : (q.1 : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))).range ≤
      L := by
    rintro _ ⟨v, rfl⟩
    have hmul : q.1 v = L.starProjection (q.1 v) := by
      have hcomm := (hqp.commute hq hp).eq.symm.trans hqp.mul_eq
      exact (DFunLike.congr_fun (congrArg Subtype.val hcomm) v).symm
    exact Submodule.starProjection_eq_self_iff.mp hmul.symm
  have hfin_L : Module.finrank ℂ L = 1 := by
    refine finrank_span_singleton ?_
    intro hz
    have := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ v.ofLp 0) hz
    simp [e0] at this
  have hle_rank : Module.finrank ℂ (q.1.range) ≤ 1 :=
    (Submodule.finrank_mono hq_sub).trans_eq hfin_L
  have hq_proj : IsStarProjection q.1 :=
    ⟨congrArg Subtype.val hq.isIdempotentElem.eq, congrArg Subtype.val hq.isSelfAdjoint.star_eq⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle_rank with h0 | h1
  · left
    have hbot : q.1.range = ⊥ := Submodule.finrank_eq_zero.mp h0
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro v
    have hv : q.1 v ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1)))) := hbot ▸ ⟨v, rfl⟩
    simpa using hv
  · right
    have hrange_eq : q.1.range = L :=
      Submodule.eq_of_le_of_finrank_eq hq_sub (h1.trans hfin_L.symm)
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro v
    have hq_mem : q.1 v ∈ L := hrange_eq ▸ ⟨v, rfl⟩
    have hv_orth : ∀ w ∈ L, ⟪v - q.1 v, w⟫_ℂ = 0 := fun w hw ↦ by
      rcases hrange_eq.symm ▸ hw with ⟨u, rfl⟩
      have hqu : q.1 (q.1 u) = q.1 u := DFunLike.congr_fun hq_proj.isIdempotentElem.eq u
      have hsym : ⟪q.1 v, q.1 u⟫_ℂ = ⟪v, q.1 (q.1 u)⟫_ℂ :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hq_proj.isSelfAdjoint v (q.1 u)
      have hdiff : ⟪v - q.1 v, q.1 u⟫_ℂ = 0 := by
        rw [inner_sub_left, hsym, hqu, sub_self]
      exact hdiff
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hq_mem hv_orth).symm

/-- On `EuclideanSpace ℂ (Fin 2)`, the diagonal von Neumann algebra is not a semifinite factor
for any weight `τ`. -/
theorem not_isSemifiniteFactor_diagVonNeumannAlgebra
    (τ : diagVonNeumannAlgebra → ℝ≥0∞) :
    ¬ IsSemifiniteFactor diagVonNeumannAlgebra τ := fun h ↦
  not_isFactor_diagVonNeumannAlgebra h.1

/-- On `EuclideanSpace ℂ (Fin 2)`, the diagonal von Neumann algebra is not a Type I factor
(despite containing minimal projections), because it is not a factor. -/
theorem not_isTypeIFactor_diagVonNeumannAlgebra :
    ¬ IsTypeIFactor diagVonNeumannAlgebra := fun h ↦
  not_isFactor_diagVonNeumannAlgebra h.1

/-- On `EuclideanSpace ℂ (Fin 2)`, the diagonal von Neumann algebra is not a Type II factor. -/
theorem not_isTypeIIFactor_diagVonNeumannAlgebra :
    ¬ IsTypeIIFactor diagVonNeumannAlgebra := fun h ↦
  not_isFactor_diagVonNeumannAlgebra h.1

/-- `⊤` on `EuclideanSpace ℂ (Fin n)` is never a Type II factor: for `n = 0` it is trivial
(`1 = 0`), and for `n ≥ 1` it is a Type I factor containing a minimal projection. -/
theorem not_isTypeIIFactor_top_euclideanSpace (n : ℕ) :
    ¬ IsTypeIIFactor (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) := by
  cases n with
  | zero =>
    intro h
    exact h.2.1 (Subtype.ext (ContinuousLinearMap.ext fun v ↦ by ext i; exact Fin.elim0 i))
  | succ m =>
    intro h
    obtain ⟨_, p, hp⟩ := isTypeIFactor_top_euclideanSpace m
    exact h.2.2.2 p hp

end ConcreteWitnesses

end VonNeumannAlgebra
