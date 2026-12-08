/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import PaperLib.Analysis.UnboundedOperator.Sectorial
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Negative-Spectrum Bounds for Lower-Semibounded Symmetric Extensions

This module develops spectral finiteness, discreteness, and multiplicity bounds below a
lower bound `m` for self-adjoint extensions `B` of a densely defined, lower-semibounded
symmetric operator `A` (`A ≥ m I`) with finite deficiency index `n_+(A) ≤ k`:

1. **Closure invariance of deficiency subspaces**: `deficiencySubspace_closure_eq`,
   `IsFormalAdjoint.deficiencyPlus_closure_eq`, `IsFormalAdjoint.deficiencyMinus_closure_eq`,
   `IsFormalAdjoint.deficiencyIndexPlus_closure_eq`.
2. **Sub-semibounded rank and spectral projection bounds**:
   `finrank_le_of_isSelfAdjoint_extension_lt_lowerBound` and
   `finrank_range_proj_Iio_le_of_hasLowerBound`, proving `dim ran(E_B((-∞, m))) ≤ k`.
3. **Discreteness and total multiplicity below `m`**:
   `finite_spectrum_inter_Iio_of_hasLowerBound` (`#(σ(B) ∩ (-∞, m)) ≤ k`),
   `realNonDiscreteSpectrum_inter_Iio_eq_empty_of_hasLowerBound` (`σ_ess(B) ∩ (-∞, m) = ∅`), and
   `sum_finrank_ker_smulSub_le_of_hasLowerBound` (`∑_{r < m} dim ker(B - r I) ≤ k`).
4. **Infinite-dimensional `ℓ²(ℕ, ℂ)` witness**: `exists_deficiencyIndex_one_one_l2`.

## Main declarations

* `LinearPMap.deficiencySubspace_closure_eq`,
  `LinearPMap.IsFormalAdjoint.deficiencyPlus_closure_eq`,
  `LinearPMap.IsFormalAdjoint.deficiencyMinus_closure_eq`,
  `LinearPMap.IsFormalAdjoint.deficiencyIndexPlus_closure_eq`
* `LinearPMap.finrank_le_of_isSelfAdjoint_extension_lt_lowerBound`,
  `LinearPMap.finrank_range_proj_Iio_le_of_hasLowerBound`
* `LinearPMap.finite_spectrum_inter_Iio_of_hasLowerBound`,
  `LinearPMap.realNonDiscreteSpectrum_inter_Iio_eq_empty_of_hasLowerBound`,
  `LinearPMap.sum_finrank_ker_smulSub_le_of_hasLowerBound`
* `LinearPMap.exists_deficiencyIndex_one_one_l2`

## References

* M. A. Naimark, *Linear Differential Operators, Part II*, Ungar (1968).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Section X.1.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 13.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace LinearPMap ComplexConjugate Topology

namespace LinearPMap

/-! ### Negative-spectrum bound for lower-semibounded symmetric operators -/

section SemiboundedFiniteDeficiency

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closure preserves every deficiency subspace `K_z(A)` of a closable densely defined operator. -/
theorem deficiencySubspace_closure_eq {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hcl : A.IsClosable) (z : ℂ) :
    A.closure.deficiencySubspace z = A.deficiencySubspace z := by
  ext u
  rw [mem_deficiencySubspace_iff, mem_deficiencySubspace_iff]
  have hadj := hcl.adjoint_closure hd
  have hle₁ : A.closure† ≤ A† := hadj.le
  have hle₂ : A† ≤ A.closure† := hadj.symm.le
  constructor
  · rintro ⟨hu, hact⟩
    exact ⟨hle₁.1 hu, (hle₁.2 (x := ⟨u, hu⟩) (y := ⟨u, hle₁.1 hu⟩) rfl).symm.trans hact⟩
  · rintro ⟨hu, hact⟩
    exact ⟨hle₂.1 hu, (hle₂.2 (x := ⟨u, hu⟩) (y := ⟨u, hle₂.1 hu⟩) rfl).symm.trans hact⟩

/-- Closure preserves `K_+(A)` for a densely defined symmetric operator. -/
theorem IsFormalAdjoint.deficiencyPlus_closure_eq {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) :
    A.closure.deficiencyPlus = A.deficiencyPlus :=
  deficiencySubspace_closure_eq hd (hsym.isClosable hd) I

/-- Closure preserves `K_-(A)` for a densely defined symmetric operator. -/
theorem IsFormalAdjoint.deficiencyMinus_closure_eq {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) :
    A.closure.deficiencyMinus = A.deficiencyMinus :=
  deficiencySubspace_closure_eq hd (hsym.isClosable hd) (-I)

/-- Closure preserves `n_+(A)` for a densely defined symmetric operator. -/
theorem IsFormalAdjoint.deficiencyIndexPlus_closure_eq {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) :
    A.closure.deficiencyIndexPlus = A.deficiencyIndexPlus :=
  (LinearIsometryEquiv.ofEq _ _ (hsym.deficiencyPlus_closure_eq hd)).hilbertDim_eq

private lemma projPlus_aux_exists {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {B : H →ₗ.[ℂ] H} (hle : A ≤ B) (hB : IsSelfAdjoint B) :
    ∃ π : B.domain →ₗ[ℂ] A.deficiencyPlus,
      LinearMap.ker π ≤ (A.closure.domain).comap B.domain.subtype := by
  have hcl : A.IsClosable := hsym.isClosable hd
  have hd_cl : Dense (A.closure.domain : Set H) := dense_closure_domain hd
  have hsym_cl : A.closure.IsFormalAdjoint A.closure := hsym.closure
  have hcl_cl : A.closure.IsClosed := hcl.closure_isClosed
  have hcl_le_B : A.closure ≤ B := by
    simpa only [hB.isClosed.closure_eq] using hB.isClosed.isClosable.closure_mono hle
  have hB_le_adj : B ≤ A.closure† := by
    rw [hcl.adjoint_closure hd]
    exact (isSelfAdjoint_def.mp hB).symm.le.trans (adjoint_antitone hd hle)
  have hdecomp := fun u : B.domain ↦
    A.closure.existsUnique_decomp_adjoint_domain hd_cl hsym_cl hcl_cl ⟨(u : H), hB_le_adj.1 u.2⟩
  let toFun : B.domain → A.deficiencyPlus := fun u ↦
    ⟨((Classical.choose (hdecomp u)).2.1 : H),
      hsym.deficiencyPlus_closure_eq hd ▸ (Classical.choose (hdecomp u)).2.1.2⟩
  have hspec : ∀ u : B.domain,
      (u : H) = ((Classical.choose (hdecomp u)).1 : H) + (toFun u : H) +
        ((Classical.choose (hdecomp u)).2.2 : H) := fun u ↦
    (Classical.choose_spec (hdecomp u)).1
  have hadd : ∀ u v : B.domain, toFun (u + v) = toFun u + toFun v := fun u v ↦ by
    let pu := Classical.choose (hdecomp u)
    let pv := Classical.choose (hdecomp v)
    let puv : A.closure.domain × A.closure.deficiencyPlus × A.closure.deficiencyMinus :=
      (pu.1 + pv.1, pu.2.1 + pv.2.1, pu.2.2 + pv.2.2)
    have hpuv_eq : ((u + v : B.domain) : H) = (puv.1 : H) + (puv.2.1 : H) + (puv.2.2 : H) := by
      simp only [puv, Submodule.coe_add]
      calc (u : H) + (v : H) = ((pu.1 : H) + (pu.2.1 : H) + (pu.2.2 : H)) +
              ((pv.1 : H) + (pv.2.1 : H) + (pv.2.2 : H)) := by
            rw [← (Classical.choose_spec (hdecomp u)).1, ← (Classical.choose_spec (hdecomp v)).1]
        _ = (pu.1 : H) + (pv.1 : H) + ((pu.2.1 : H) + (pv.2.1 : H)) +
              ((pu.2.2 : H) + (pv.2.2 : H)) := by abel
    have huniq := (Classical.choose_spec (hdecomp (u + v))).2 puv hpuv_eq
    apply Subtype.ext
    have h2 := congrArg (fun q : A.closure.domain × A.closure.deficiencyPlus ×
        A.closure.deficiencyMinus ↦ (q.2.1 : H)) huniq
    exact h2.symm
  have hsmul : ∀ (c : ℂ) (u : B.domain), toFun (c • u) = c • toFun u := fun c u ↦ by
    let pu := Classical.choose (hdecomp u)
    let pcu : A.closure.domain × A.closure.deficiencyPlus × A.closure.deficiencyMinus :=
      (c • pu.1, c • pu.2.1, c • pu.2.2)
    have hpcu_eq : ((c • u : B.domain) : H) = (pcu.1 : H) + (pcu.2.1 : H) + (pcu.2.2 : H) := by
      simp only [pcu, Submodule.coe_smul]
      calc c • (u : H) = c • ((pu.1 : H) + (pu.2.1 : H) + (pu.2.2 : H)) := by
            rw [← (Classical.choose_spec (hdecomp u)).1]
        _ = c • (pu.1 : H) + c • (pu.2.1 : H) + c • (pu.2.2 : H) := by
            rw [smul_add, smul_add]
    have huniq := (Classical.choose_spec (hdecomp (c • u))).2 pcu hpcu_eq
    apply Subtype.ext
    have h2 := congrArg (fun q : A.closure.domain × A.closure.deficiencyPlus ×
        A.closure.deficiencyMinus ↦ (q.2.1 : H)) huniq
    exact h2.symm
  let π : B.domain →ₗ[ℂ] A.deficiencyPlus :=
    { toFun := toFun
      map_add' := hadd
      map_smul' := hsmul }
  refine ⟨π, fun u hu ↦ ?_⟩
  rw [LinearMap.mem_ker] at hu
  have hu0 : (toFun u : H) = 0 := congrArg Subtype.val hu
  let u₀ := (Classical.choose (hdecomp u)).1
  let uM := (Classical.choose (hdecomp u)).2.2
  have hdecomp_u : (u : H) = (u₀ : H) + (uM : H) := by
    have hs := hspec u
    rw [hu0, add_zero] at hs
    exact hs
  have huM_B : (uM : H) ∈ B.domain := by
    have heq : (uM : H) = (u : H) - (u₀ : H) := eq_sub_of_add_eq' hdecomp_u.symm
    rw [heq]
    exact B.domain.sub_mem u.2 (hcl_le_B.1 u₀.2)
  have hBuM : B ⟨(uM : H), huM_B⟩ = (-I) • (uM : H) := by
    have h1 : B ⟨(uM : H), huM_B⟩ =
        A.closure† ⟨(uM : H), A.closure.deficiencyMinus_le_adjoint_domain uM.2⟩ :=
      hB_le_adj.2 (x := ⟨(uM : H), huM_B⟩) (y := ⟨(uM : H), _⟩) rfl
    obtain ⟨_, h2⟩ := (mem_deficiencyMinus_iff A.closure _).mp uM.2
    exact h1.trans h2
  have him_zero : (⟪(uM : H), B ⟨(uM : H), huM_B⟩⟫_ℂ).im = 0 :=
    hB.isFormalAdjoint.im_inner_self_apply ⟨(uM : H), huM_B⟩
  have him_neg : (⟪(uM : H), (-I) • (uM : H)⟫_ℂ).im = -‖(uM : H)‖ ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_re]
  rw [hBuM, him_neg, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at him_zero
  rw [Submodule.mem_comap, Submodule.coe_subtype, hdecomp_u, him_zero, add_zero]
  exact u₀.2

/-- **Dimension bound on sub-semibounded subspaces of a self-adjoint extension**: if `A` is
densely defined, symmetric, lower-semibounded by `m`, and `n_+(A) ≤ k`, then any subspace
`W ≤ B.domain` of a self-adjoint extension `B` on which `Re ⟪w, B w⟫ < m ‖w‖²` for `w ≠ 0` has
`finrank ℂ W ≤ k`. -/
theorem finrank_le_of_isSelfAdjoint_extension_lt_lowerBound {A B : H →ₗ.[ℂ] H} {m : ℝ} {k : ℕ}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hbound : A.HasLowerBound m)
    (hdef : A.deficiencyIndexPlus ≤ (k : Cardinal))
    (hle : A ≤ B) (hB : IsSelfAdjoint B)
    (W : Submodule ℂ B.domain)
    (hW : ∀ w ∈ W, w ≠ 0 → (⟪(w : H), B w⟫_ℂ).re < m * ‖(w : H)‖ ^ 2) :
    FiniteDimensional ℂ W ∧ Module.finrank ℂ W ≤ k := by
  obtain ⟨π, hker⟩ := projPlus_aux_exists hd hsym hle hB
  have hcl_bound : A.closure.HasLowerBound m := hbound.closure
  have hcl_le_B : A.closure ≤ B := by
    simpa only [hB.isClosed.closure_eq] using hB.isClosed.isClosable.closure_mono hle
  have hinj : Function.Injective (π.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨w, hwW⟩ hwker
    have hwk : w ∈ LinearMap.ker π := hwker
    have hw_cl : (w : H) ∈ A.closure.domain := hker hwk
    by_contra hne
    have hw0 : w ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
    have hlt := hW w hwW hw0
    have hge := hcl_bound.le_re_inner ⟨(w : H), hw_cl⟩
    have hBw : B w = A.closure ⟨(w : H), hw_cl⟩ :=
      (hcl_le_B.2 (x := ⟨(w : H), hw_cl⟩) (y := w) rfl).symm
    rw [hBw] at hlt
    change m * ‖(w : H)‖ ^ 2 ≤ (⟪(w : H), A.closure ⟨(w : H), hw_cl⟩⟫_ℂ).re at hge
    linarith
  have hfin_plus : FiniteDimensional ℂ A.deficiencyPlus :=
    (deficiencyIndexPlus_lt_aleph0_iff A).mp (hdef.trans_lt Cardinal.natCast_lt_aleph0)
  have hfin_W : FiniteDimensional ℂ W := Module.Finite.of_injective (π.domRestrict W) hinj
  have hrank : Module.finrank ℂ W ≤ Module.finrank ℂ A.deficiencyPlus :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hplus_le : Module.finrank ℂ A.deficiencyPlus ≤ k := by
    rw [← Nat.cast_le (α := Cardinal), ← deficiencyIndexPlus_eq_finrank A]
    exact hdef
  exact ⟨hfin_W, hrank.trans hplus_le⟩

private lemma diag_proj {X : Type*} [MeasurableSpace X] (P : TauCeti.ProjValMeasure X H)
    {B : Set X} (hB : MeasurableSet B) (x : H) :
    P.diag (P.proj B hB x) = (P.diag x).restrict B := by
  refine Measure.ext fun S hS ↦ ?_
  have hC : (((P.diag (P.proj B hB x)) S).toReal : ℂ) =
      ((((P.diag x).restrict B) S).toReal : ℂ) := by
    rw [← P.inner_proj S hS (P.proj B hB x), Measure.restrict_apply hS,
      ← P.inner_proj (S ∩ B) (hS.inter hB) x, ← P.proj_inter S B hS hB,
      mul_apply_eq_comp]
    calc ⟪P.proj B hB x, P.proj S hS (P.proj B hB x)⟫_ℂ
        = ⟪x, P.proj B hB (P.proj S hS (P.proj B hB x))⟫_ℂ :=
          (P.isSelfAdjoint_proj B hB).isSymmetric _ _
      _ = ⟪x, ((P.proj B hB * P.proj S hS) * P.proj B hB) x⟫_ℂ := by
          simp only [mul_apply_eq_comp]
      _ = ⟪x, (P.proj S hS * P.proj B hB) x⟫_ℂ := by
          rw [P.proj_mul_comm B S hB hS, mul_assoc, P.proj_idem]
  have h1 : P.diag (P.proj B hB x) S ≠ ⊤ := measure_ne_top _ _
  have h2 : (P.diag x).restrict B S ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp (by exact_mod_cast hC)

private lemma range_proj_Ico_le_domain {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (a b : ℝ) :
    ((B.realSpectralPVM hB).proj (Set.Ico a b) measurableSet_Ico).range ≤ B.domain := by
  rintro _ ⟨x, rfl⟩
  rw [mem_domain_iff_integrable_sq_realSpectralPVM hB]
  change Integrable (fun t : ℝ ↦ t ^ 2) ((B.realSpectralPVM hB).diag
    ((B.realSpectralPVM hB).proj (Set.Ico a b) measurableSet_Ico x))
  rw [diag_proj (B.realSpectralPVM hB) measurableSet_Ico x]
  refine IntegrableOn.integrable ?_
  have hbdd : ∀ t ∈ Set.Ico a b, ‖t ^ 2‖ ≤ max a b ^ 2 + max (-a) (-b) ^ 2 := fun t ht ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg t)]
    have habs : |t| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, ht.1, le_max_left |a| |b|],
       by linarith [le_abs_self b, ht.2, le_max_right |a| |b|]⟩
    have hsq : t ^ 2 ≤ (max |a| |b|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have ha : |a| ^ 2 ≤ max a b ^ 2 + max (-a) (-b) ^ 2 := by
      rw [sq_abs]
      rcases le_total a 0 with h | h
      · have : a ^ 2 ≤ (max (-a) (-b)) ^ 2 := by
          rw [← neg_sq]; exact pow_le_pow_left₀ (by linarith) (le_max_left _ _) 2
        linarith [sq_nonneg (max a b)]
      · have : a ^ 2 ≤ (max a b) ^ 2 := pow_le_pow_left₀ h (le_max_left _ _) 2
        linarith [sq_nonneg (max (-a) (-b))]
    have hb : |b| ^ 2 ≤ max a b ^ 2 + max (-a) (-b) ^ 2 := by
      rw [sq_abs]
      rcases le_total b 0 with h | h
      · have : b ^ 2 ≤ (max (-a) (-b)) ^ 2 := by
          rw [← neg_sq]; exact pow_le_pow_left₀ (by linarith) (le_max_right _ _) 2
        linarith [sq_nonneg (max a b)]
      · have : b ^ 2 ≤ (max a b) ^ 2 := pow_le_pow_left₀ h (le_max_right _ _) 2
        linarith [sq_nonneg (max (-a) (-b))]
    have hmax_sq : (max |a| |b|) ^ 2 = max (|a| ^ 2) (|b| ^ 2) := by
      rcases le_total |a| |b| with h | h
      · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (abs_nonneg _) h 2)]
      · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (abs_nonneg _) h 2)]
    exact hsq.trans (hmax_sq ▸ max_le ha hb)
  exact IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop)
    (max a b ^ 2 + max (-a) (-b) ^ 2) (ae_restrict_mem measurableSet_Ico |>.mono hbdd)

private lemma re_inner_apply_lt_of_mem_range_proj_Ico {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (a m : ℝ) {w : H} (hw_mem : w ∈ ((B.realSpectralPVM hB).proj (Set.Ico a m)
      measurableSet_Ico).range) (hw_ne : w ≠ 0) :
    (⟪w, B ⟨w, range_proj_Ico_le_domain hB a m hw_mem⟩⟫_ℂ).re < m * ‖w‖ ^ 2 := by
  set P := B.realSpectralPVM hB
  obtain ⟨x, rfl⟩ := hw_mem
  have hw_dom : P.proj (Set.Ico a m) measurableSet_Ico x ∈ B.domain :=
    range_proj_Ico_le_domain hB a m ⟨x, rfl⟩
  let wDom : B.domain := ⟨P.proj (Set.Ico a m) measurableSet_Ico x, hw_dom⟩
  change (⟪(wDom : H), B wDom⟫_ℂ).re < m * ‖(wDom : H)‖ ^ 2
  rw [inner_self_apply_eq_integral_realSpectralPVM hB wDom]
  have hint_id : Integrable (fun t : ℝ ↦ t)
      (P.diag (P.proj (Set.Ico a m) measurableSet_Ico x)) := by
    rw [diag_proj P measurableSet_Ico x]
    refine IntegrableOn.integrable (IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop)
      (max |a| |m|) (ae_restrict_mem measurableSet_Ico |>.mono fun t ht ↦ ?_))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_abs_le a, ht.1, le_max_left |a| |m|],
      by linarith [le_abs_self m, ht.2, le_max_right |a| |m|]⟩
  have hre : (∫ t : ℝ, (t : ℂ) ∂(P.diag (P.proj (Set.Ico a m) measurableSet_Ico x))).re =
      ∫ t : ℝ, t ∂(P.diag (P.proj (Set.Ico a m) measurableSet_Ico x)) := by
    change RCLike.re (∫ t : ℝ, (t : ℂ) ∂(P.diag (P.proj (Set.Ico a m) measurableSet_Ico x))) = _
    rw [← integral_re (f := fun t : ℝ ↦ (t : ℂ)) hint_id.ofReal]
    rfl
  change (∫ t : ℝ, (t : ℂ) ∂(P.diag (P.proj (Set.Ico a m) measurableSet_Ico x))).re <
    m * ‖P.proj (Set.Ico a m) measurableSet_Ico x‖ ^ 2
  rw [hre]
  set μ := P.diag (P.proj (Set.Ico a m) measurableSet_Ico x)
  have hsupp : μ (Set.Ico a m)ᶜ = 0 := by
    dsimp [μ]; rw [diag_proj P measurableSet_Ico x, Measure.restrict_apply measurableSet_Ico.compl]
    simp
  have hae_lt : ∀ᵐ t ∂μ, t < m := by
    rw [ae_iff]
    exact measure_mono_null (fun t (ht : ¬ t < m) ↦ show t ∈ (Set.Ico a m)ᶜ from
      fun hmem ↦ ht hmem.2) hsupp
  have hpos_int : 0 < ∫ t : ℝ, m - t ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
    · have hsupp_sub : Set.Ico a m ⊆ Function.support (fun t : ℝ ↦ m - t) := fun t ht ↦ by
        simp [sub_ne_zero, ht.2.ne.symm]
      have hμ_univ : 0 < μ Set.univ := by
        rw [P.diag_univ]
        exact pos_iff_ne_zero.mpr (pow_ne_zero 2 (eNorm_ne_zero.mpr hw_ne))
      have hμ_Ico : μ (Set.Ico a m) = μ Set.univ := by
        have hdiff := measure_add_measure_compl (measurableSet_Ico (a := a) (b := m)) (μ := μ)
        change μ (Set.Ico a m) + μ (Set.Ico a m)ᶜ = μ Set.univ at hdiff
        rw [hsupp, add_zero] at hdiff
        exact hdiff
      rw [← hμ_Ico] at hμ_univ
      exact lt_of_lt_of_le hμ_univ (measure_mono hsupp_sub)
    · exact hae_lt.mono fun t ht ↦ sub_nonneg.mpr ht.le
    · exact (integrable_const m).sub hint_id
  rw [MeasureTheory.integral_sub (integrable_const m) hint_id, integral_const, smul_eq_mul,
    P.diag_real_univ] at hpos_int
  linarith

private lemma linearIndependent_near {k : ℕ} {v : Fin (k + 1) → H}
    (hv : LinearIndependent ℂ v) :
    ∃ δ > 0, ∀ w : Fin (k + 1) → H, (∀ i, ‖w i - v i‖ < δ) → LinearIndependent ℂ w := by
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hcl_S : _root_.IsClosed (S : Set H) := Submodule.isClosed_of_finiteDimensional S
  let _ : CompleteSpace S := hcl_S.completeSpace_coe
  let _ : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let b : Module.Basis (Fin (k + 1)) ℂ S :=
    Module.Basis.span hv
  let f : Fin (k + 1) → H →L[ℂ] ℂ := fun i ↦
    ((b.coord i).toContinuousLinearMap).comp S.orthogonalProjectionOnto
  have hf : ∀ i j : Fin (k + 1), f i (v j) = if i = j then 1 else 0 := fun i j ↦ by
    have hvj : v j ∈ S := Submodule.subset_span (Set.mem_range_self j)
    have hbv : b j = ⟨v j, hvj⟩ := Module.Basis.span_apply hv j
    have hbj : (⟨v j, hvj⟩ : S) = b j := hbv.symm
    change b.coord i (S.orthogonalProjectionOnto (v j)) = if i = j then 1 else 0
    rw [S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v j, hvj⟩, hbj,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  let detFn : (Fin (k + 1) → H) → ℂ := fun w ↦ Matrix.det (fun i j ↦ f i (w j))
  have hdet_cont : Continuous detFn :=
    Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦
      (f i).continuous.comp (continuous_apply j))
  have hdet_v : detFn v = 1 := by
    have hm : (fun i j : Fin (k + 1) ↦ f i (v j)) = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
      ext i j; simp [hf i j, Matrix.one_apply]
    simp [detFn, hm]
  have hopen : IsOpen {w : Fin (k + 1) → H | detFn w ≠ 0} :=
    isOpen_ne.preimage hdet_cont
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen v (by simp [hdet_v])
  refine ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
  have hw_ball : w ∈ Metric.ball v δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i; simpa only [dist_eq_norm] using hw i
  have hdet_ne : detFn w ≠ 0 := hball hw_ball
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hMc : Matrix.mulVec (fun i j ↦ f i (w j)) c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hfc := congrArg (f i) hc
    have h0 : (f i) 0 = 0 := _root_.map_zero (f i)
    rw [map_sum, h0] at hfc
    rw [← hfc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : (f i) (c j • w j) = c j * (f i) (w j) := by
      rw [_root_.map_smul, smul_eq_mul]
    rw [hs, mul_comm]
  have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hMc
  exact fun i ↦ congrFun hc0 i

/-- **Finite-rank bound on the negative spectral subspace `(−∞, m)`** of any self-adjoint extension
`B` of a lower-semibounded symmetric operator `A` (`A ≥ m I`) with `n_+(A) ≤ k`. -/
theorem finrank_range_proj_Iio_le_of_hasLowerBound {A B : H →ₗ.[ℂ] H} {m : ℝ} {k : ℕ}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hbound : A.HasLowerBound m)
    (hdef : A.deficiencyIndexPlus ≤ (k : Cardinal))
    (hle : A ≤ B) (hB : IsSelfAdjoint B) :
    FiniteDimensional ℂ ((B.realSpectralPVM hB).proj (Set.Iio m) measurableSet_Iio).range ∧
      Module.finrank ℂ ((B.realSpectralPVM hB).proj (Set.Iio m) measurableSet_Iio).range ≤ k := by
  set P := B.realSpectralPVM hB
  set E := P.proj (Set.Iio m) measurableSet_Iio
  have hW_n : ∀ a : ℝ, FiniteDimensional ℂ (P.proj (Set.Ico a m) measurableSet_Ico).range ∧
      Module.finrank ℂ (P.proj (Set.Ico a m) measurableSet_Ico).range ≤ k := fun a ↦ by
    let Wa : Submodule ℂ B.domain :=
      (P.proj (Set.Ico a m) measurableSet_Ico).range.comap B.domain.subtype
    have hWa_le : (P.proj (Set.Ico a m) measurableSet_Ico).range ≤ B.domain :=
      range_proj_Ico_le_domain hB a m
    have hres := finrank_le_of_isSelfAdjoint_extension_lt_lowerBound hd hsym hbound hdef hle hB Wa
      (fun w hw hw0 ↦
        re_inner_apply_lt_of_mem_range_proj_Ico hB a m hw (fun h ↦ hw0 (Subtype.ext h)))
    let e : Wa ≃ₗ[ℂ] (P.proj (Set.Ico a m) measurableSet_Ico).range :=
      { toFun := fun w ↦ ⟨(w.1 : H), w.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hWa_le y.2⟩, y.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfin_Wa : FiniteDimensional ℂ Wa := hres.1
    exact ⟨e.finiteDimensional (K := ℂ), e.finrank_eq ▸ hres.2⟩
  have hIio_eq : Set.Iio m = ⋃ n : ℕ, Set.Ico (-(n : ℝ)) m := by
    ext t; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro htm
      obtain ⟨n, hn⟩ := exists_nat_gt (-t)
      exact ⟨n, by linarith, htm⟩
    · rintro ⟨n, _, htm⟩; exact htm
  have htend_E : ∀ v : H, Tendsto (fun n : ℕ ↦ P.proj (Set.Ico (-(n : ℝ)) m) measurableSet_Ico v)
      atTop (𝓝 (E v)) := fun v ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hsub : ∀ n : ℕ, Set.Ico (-(n : ℝ)) m ⊆ Set.Iio m := fun n t ht ↦ ht.2
    have hnorm : ∀ n : ℕ, ‖P.proj (Set.Ico (-(n : ℝ)) m) measurableSet_Ico v - E v‖ ^ 2 =
        (P.diag v (Set.Iio m \ Set.Ico (-(n : ℝ)) m)).toReal := fun n ↦ by
      have hsub' := hsub n
      have hdiff : E - P.proj (Set.Ico (-(n : ℝ)) m) measurableSet_Ico =
          P.proj (Set.Iio m \ Set.Ico (-(n : ℝ)) m) (measurableSet_Iio.diff measurableSet_Ico) := by
        have hun : Set.Iio m = Set.Ico (-(n : ℝ)) m ∪ (Set.Iio m \ Set.Ico (-(n : ℝ)) m) :=
          (Set.union_sdiff_cancel hsub').symm
        have hdisj : Disjoint (Set.Ico (-(n : ℝ)) m) (Set.Iio m \ Set.Ico (-(n : ℝ)) m) :=
          disjoint_sdiff_self_right
        have hu := P.proj_union measurableSet_Ico (measurableSet_Iio.diff measurableSet_Ico) hdisj
        have hcongr := P.proj_congr hun measurableSet_Iio
          (measurableSet_Ico.union (measurableSet_Iio.diff measurableSet_Ico))
        change P.proj (Set.Iio m) measurableSet_Iio -
            P.proj (Set.Ico (-(n : ℝ)) m) measurableSet_Ico =
          P.proj (Set.Iio m \ Set.Ico (-(n : ℝ)) m) (measurableSet_Iio.diff measurableSet_Ico)
        rw [hcongr, hu]; abel
      rw [norm_sub_rev, ← _root_.sub_apply, hdiff, P.norm_sq_proj_apply]
    have hmeas : Tendsto (fun n : ℕ ↦ P.diag v (Set.Ico (-(n : ℝ)) m)) atTop
        (𝓝 (P.diag v (Set.Iio m))) := by
      rw [hIio_eq]
      refine tendsto_measure_iUnion_atTop fun m₁ m₂ h₁₂ t ht ↦
        ⟨by linarith [show (m₁ : ℝ) ≤ m₂ by exact_mod_cast h₁₂, ht.1], ht.2⟩
    have hdiff_tend : Tendsto (fun n : ℕ ↦ (P.diag v (Set.Iio m \ Set.Ico (-(n : ℝ)) m)).toReal)
        atTop (𝓝 0) := by
      have htop : P.diag v (Set.Iio m) ≠ ⊤ := measure_ne_top _ _
      have heq : ∀ n : ℕ, (P.diag v (Set.Iio m \ Set.Ico (-(n : ℝ)) m)).toReal =
          (P.diag v (Set.Iio m)).toReal - (P.diag v (Set.Ico (-(n : ℝ)) m)).toReal := fun n ↦ by
        rw [measure_sdiff (hsub n) measurableSet_Ico.nullMeasurableSet (measure_ne_top _ _),
          ENNReal.toReal_sub_of_le (measure_mono (hsub n)) htop]
      simp_rw [heq]
      have htoReal : Tendsto (fun n : ℕ ↦ (P.diag v (Set.Ico (-(n : ℝ)) m)).toReal) atTop
          (𝓝 (P.diag v (Set.Iio m)).toReal) := (ENNReal.tendsto_toReal htop).comp hmeas
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (P.diag v (Set.Iio m)).toReal)).sub htoReal
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hdiff_tend
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ by
      simp only [Function.comp_apply, ← hnorm n, Real.sqrt_sq (norm_nonneg _)]
  have hno_kp1 : ∀ v : Fin (k + 1) → E.range, ¬ LinearIndependent ℂ v := by
    intro v hv
    have hv_H : LinearIndependent ℂ (fun i ↦ (v i : H)) :=
      hv.map' E.range.subtype (Submodule.ker_subtype _)
    obtain ⟨δ, hδ, hnear⟩ := linearIndependent_near hv_H
    have hev : ∀ i : Fin (k + 1), ∀ᶠ n : ℕ in atTop,
        ‖P.proj (Set.Ico (-(n : ℝ)) m) measurableSet_Ico (v i : H) - (v i : H)‖ < δ := fun i ↦ by
      have hvi_fix : E (v i : H) = (v i : H) := by
        obtain ⟨y, hy⟩ := (v i).2
        change P.proj (Set.Iio m) measurableSet_Iio (v i : H) = (v i : H)
        rw [← hy]
        exact P.proj_apply_proj (Set.Iio m) measurableSet_Iio y
      have ht := htend_E (v i : H)
      rw [hvi_fix, tendsto_iff_norm_sub_tendsto_zero] at ht
      exact ht.eventually (Iio_mem_nhds hδ)
    obtain ⟨n, hn⟩ := (eventually_all.mpr hev).exists
    have hw_ind := hnear (fun i ↦ P.proj (Set.Ico (-(n : ℝ)) m) measurableSet_Ico (v i : H)) hn
    let w : Fin (k + 1) → (P.proj (Set.Ico (-(n : ℝ)) m) measurableSet_Ico).range :=
      fun i ↦ ⟨P.proj (Set.Ico (-(n : ℝ)) m) measurableSet_Ico (v i : H), ⟨(v i : H), rfl⟩⟩
    have hw_sub : LinearIndependent ℂ w := by
      refine hw_ind.of_comp (P.proj (Set.Ico (-(n : ℝ)) m) measurableSet_Ico).range.subtype
    obtain ⟨hfin_n, hrank_n⟩ := hW_n (-(n : ℝ))
    have hle_rank := hw_sub.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle_rank
    omega
  have hfin_E : FiniteDimensional ℂ E.range := by
    by_contra hinf
    have hlt : ((k + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ E.range := by
      by_contra hlt'
      push Not at hlt'
      exact hinf (Module.rank_lt_aleph0_iff.mp (hlt'.trans Cardinal.natCast_lt_aleph0))
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hlt
    exact hno_kp1 v hv
  refine ⟨hfin_E, ?_⟩
  by_contra hgt
  push Not at hgt
  have hle_rank : ((k + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ E.range := by
    rw [← Module.finrank_eq_rank]; exact_mod_cast hgt
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hle_rank
  exact hno_kp1 v hv

private lemma ker_smulSub_le_range_proj_singleton {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (r : ℝ) :
    (LinearMap.ker (B.smulSub (r : ℂ))).map B.domain.subtype ≤
      ((B.realSpectralPVM hB).proj {r} (MeasurableSet.singleton r)).range := by
  set P := B.realSpectralPVM hB
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ LinearMap.ker (B.smulSub (r : ℂ)) := hx
  rw [LinearMap.mem_ker, smulSub_apply, sub_eq_zero] at hx'
  have hBx : B x = (r : ℂ) • (x : H) := hx'.symm
  have hP0 : (P.diag (x : H)) ({r}ᶜ) = 0 := by
    have hint_diff : Integrable (fun t : ℝ ↦ (t - r) ^ 2) (P.diag (x : H)) := by
      have hint_sq := (mem_domain_iff_integrable_sq_realSpectralPVM hB (x : H)).mp x.2
      have heq : (fun t : ℝ ↦ (t - r) ^ 2) = fun t : ℝ ↦ t ^ 2 + (-2 * r) * t + r ^ 2 := by
        ext t; ring
      rw [heq]
      have hint_t : Integrable (fun t : ℝ ↦ t) (P.diag (x : H)) := by
        refine Integrable.mono' (hint_sq.add (integrable_const 1)) (by fun_prop)
          (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [abs_nonneg t, sq_abs t]
      exact (hint_sq.add (hint_t.const_mul (-2 * r))).add (integrable_const (r ^ 2))
    have hint0 : ∫ t : ℝ, (t - r) ^ 2 ∂(P.diag (x : H)) = 0 := by
      have hinner : ⟪(x : H), B x⟫_ℂ = (r : ℂ) * (‖(x : H)‖ ^ 2 : ℂ) := by
        rw [hBx, inner_smul_right, inner_self_eq_norm_sq_to_K]; rfl
      have hre_inner : (∫ t : ℝ, (t : ℂ) ∂(P.diag (x : H))).re = r * ‖(x : H)‖ ^ 2 := by
        rw [← inner_self_apply_eq_integral_realSpectralPVM hB x, hinner, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      have hint_t : Integrable (fun t : ℝ ↦ t) (P.diag (x : H)) := by
        refine Integrable.mono' ((mem_domain_iff_integrable_sq_realSpectralPVM hB _).mp x.2 |>.add
          (integrable_const 1)) (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [abs_nonneg t, sq_abs t]
      have hre_t : ∫ t : ℝ, t ∂(P.diag (x : H)) = r * ‖(x : H)‖ ^ 2 := by
        have hre : (∫ t : ℝ, (t : ℂ) ∂(P.diag (x : H))).re = ∫ t : ℝ, t ∂(P.diag (x : H)) := by
          change RCLike.re (∫ t : ℝ, (t : ℂ) ∂(P.diag (x : H))) = _
          rw [← integral_re (f := fun t : ℝ ↦ (t : ℂ)) hint_t.ofReal]
          rfl
        exact hre.symm.trans hre_inner
      have heq : (fun t : ℝ ↦ (t - r) ^ 2) =
          (fun t : ℝ ↦ (t ^ 2 + (-2 * r) * t) + r ^ 2) := by
        ext t; ring
      have hint1 := ((mem_domain_iff_integrable_sq_realSpectralPVM hB (x : H)).mp x.2)
      have hint2 := hint_t.const_mul (-2 * r)
      rw [heq, integral_add (f := fun t ↦ t ^ 2 + (-2 * r) * t) (g := fun _ ↦ r ^ 2)
        (hint1.add hint2) (integrable_const (r ^ 2)), integral_add hint1 hint2,
        integral_const_mul, integral_const, smul_eq_mul,
        P.diag_real_univ, hre_t, ← norm_sq_apply_eq_integral_realSpectralPVM hB x, hBx, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg (t - r))
      hint_diff).mp hint0
    rw [EventuallyEq, ae_iff] at hae0
    have hsub : ({r} : Set ℝ)ᶜ = {t : ℝ | ¬ (t - r) ^ 2 = 0} := by
      ext t; simp [sub_eq_zero]
    rwa [hsub]
  have hPc : P.proj ({r}ᶜ) (MeasurableSet.singleton r).compl (x : H) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, P.norm_sq_proj_apply, hP0, ENNReal.toReal_zero]
  rw [P.proj_compl {r} (MeasurableSet.singleton r), _root_.sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero] at hPc
  exact ⟨(x : H), hPc.symm⟩

/-- **Finiteness and cardinality bound on eigenvalues below `m`** for any self-adjoint extension
`B` of a lower-semibounded symmetric operator `A` (`A ≥ m I`) with `n_+(A) ≤ k`. -/
theorem finite_spectrum_inter_Iio_of_hasLowerBound {A B : H →ₗ.[ℂ] H} {m : ℝ} {k : ℕ}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hbound : A.HasLowerBound m)
    (hdef : A.deficiencyIndexPlus ≤ (k : Cardinal))
    (hle : A ≤ B) (hB : IsSelfAdjoint B) :
    (Complex.ofReal ⁻¹' B.spectrum ∩ Set.Iio m).Finite ∧
      (Complex.ofReal ⁻¹' B.spectrum ∩ Set.Iio m).ncard ≤ k := by
  set P := B.realSpectralPVM hB
  set E := P.proj (Set.Iio m) measurableSet_Iio
  set S : Set ℝ := Complex.ofReal ⁻¹' B.spectrum ∩ Set.Iio m
  obtain ⟨hfin_E, hrank_E⟩ := finrank_range_proj_Iio_le_of_hasLowerBound hd hsym hbound hdef hle hB
  have hcard_le : ∀ (s : Finset ℝ), (↑s : Set ℝ) ⊆ S → s.card ≤ k := by
    intro s hs_sub
    have hpair : ∀ x ∈ s, ∃ r > 0, Set.Ioo (x - r) (x + r) ⊆ Set.Iio m ∧
        ∀ y ∈ s, y ≠ x → Disjoint (Set.Ioo (x - r) (x + r)) (Set.Ioo (y - r) (y + r)) := by
      intro x hx
      let r1 : ℝ := (m - x) / 2
      have hr1 : 0 < r1 := div_pos (sub_pos.mpr (hs_sub hx).2) zero_lt_two
      by_cases hne : (s.erase x).Nonempty
      · let d : ℝ := ((s.erase x).image fun y ↦ |x - y|).min' (hne.image _)
        have hd_pos : 0 < d := by
          dsimp only [d]
          rw [Finset.lt_min'_iff]
          intro z hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm)
        refine ⟨min r1 (d / 3), lt_min hr1 (by positivity), ?_, fun y hy hyx ↦ ?_⟩
        · intro t ht
          rw [Set.mem_Iio]
          have hxm : x < m := (hs_sub hx).2
          have hle1 : min r1 (d / 3) ≤ (m - x) / 2 := min_le_left _ _
          have ht2 : t < x + min r1 (d / 3) := ht.2
          linarith
        · rw [Set.disjoint_left]
          intro t htx hty
          have hxy_ge : d ≤ |x - y| := Finset.min'_le _ _ (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hyx, hy⟩))
          have hle_d3 : min r1 (d / 3) ≤ d / 3 := min_le_right _ _
          have hdx : |t - x| < d / 3 := abs_lt.mpr
            ⟨by linarith [htx.1, hle_d3], by linarith [htx.2, hle_d3]⟩
          have hdy : |t - y| < d / 3 := abs_lt.mpr
            ⟨by linarith [hty.1, hle_d3], by linarith [hty.2, hle_d3]⟩
          have htri := abs_sub_le x t y
          rw [abs_sub_comm x t] at htri
          linarith
      · refine ⟨r1, hr1, fun t ht ↦ ?_, fun y hy hyx ↦ ?_⟩
        · rw [Set.mem_Iio]
          have hxm : x < m := (hs_sub hx).2
          have ht2 : t < x + r1 := ht.2
          have hr1_eq : r1 = (m - x) / 2 := rfl
          linarith
        · exfalso; exact hne ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩⟩
    choose r hr_pos hr_sub hr_disj using hpair
    by_cases hs0 : s = ∅
    · simp [hs0]
    let r₀ : ℝ := (s.attach.image fun x : s ↦ r x.1 x.2).min' (Finset.Nonempty.image
      (Finset.nonempty_iff_ne_empty.mpr hs0).attach _)
    have hr₀_pos : 0 < r₀ := by
      dsimp only [r₀]
      rw [Finset.lt_min'_iff]
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact hr_pos x.1 x.2
    have hvec : ∀ x ∈ s, ∃ v : E.range, v ≠ 0 ∧
        (v : H) ∈ (P.proj (Set.Ioo (x - r₀) (x + r₀)) isOpen_Ioo.measurableSet).range := by
      intro x hx
      have hne_proj : P.proj (Set.Ioo (x - r₀) (x + r₀)) isOpen_Ioo.measurableSet ≠ 0 := by
        refine realSpectralPVM_proj_ne_zero_of_isOpen hB isOpen_Ioo ⟨x, ?_, (hs_sub hx).1⟩
        exact ⟨by linarith, by linarith⟩
      obtain ⟨u, hu⟩ :
          ∃ u : H, P.proj (Set.Ioo (x - r₀) (x + r₀)) isOpen_Ioo.measurableSet u ≠ 0 :=
        by_contra fun h ↦ hne_proj (ContinuousLinearMap.ext fun y ↦ not_not.mp (not_exists.mp h y))
      have hr₀_le : r₀ ≤ r x hx := by
        dsimp only [r₀]
        exact Finset.min'_le _ ((fun x : s ↦ r x.1 x.2) ⟨x, hx⟩)
          (Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨x, hx⟩))
      have hsub_Iio : Set.Ioo (x - r₀) (x + r₀) ⊆ Set.Iio m := fun t ht ↦
        (hr_sub x hx) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmem_E : P.proj (Set.Ioo (x - r₀) (x + r₀)) isOpen_Ioo.measurableSet u ∈ E.range :=
        P.range_proj_mono hsub_Iio isOpen_Ioo.measurableSet measurableSet_Iio ⟨u, rfl⟩
      exact ⟨⟨_, hmem_E⟩, fun h0 ↦ hu (congrArg Subtype.val h0), ⟨u, rfl⟩⟩
    choose v hv_ne hv_rng using hvec
    have horth : Pairwise fun a b : s ↦ ⟪(v a.1 a.2 : H), (v b.1 b.2 : H)⟫_ℂ = 0 := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hne_xy : x ≠ y := fun h ↦ hxy (Subtype.ext h)
      obtain ⟨ux, hux⟩ := hv_rng x hx
      obtain ⟨uy, huy⟩ := hv_rng y hy
      rw [← hux, ← huy]
      have hdisj_xy : Disjoint (Set.Ioo (x - r₀) (x + r₀)) (Set.Ioo (y - r₀) (y + r₀)) := by
        have hrx : r₀ ≤ r x hx := by
          dsimp only [r₀]
          exact Finset.min'_le _ ((fun z : s ↦ r z.1 z.2) ⟨x, hx⟩)
            (Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨x, hx⟩))
        have hry : r₀ ≤ r y hy := by
          dsimp only [r₀]
          exact Finset.min'_le _ ((fun z : s ↦ r z.1 z.2) ⟨y, hy⟩)
            (Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨y, hy⟩))
        have hdisj1 := hr_disj x hx y hy hne_xy.symm
        have hdisj2 := hr_disj y hy x hx hne_xy
        rw [Set.disjoint_left]
        intro t htx hty
        have htx1 : x - r₀ < t := htx.1
        have htx2 : t < x + r₀ := htx.2
        have hty1 : y - r₀ < t := hty.1
        have hty2 : t < y + r₀ := hty.2
        rcases le_total (r x hx) (r y hy) with hle_r | hle_r
        · exact Set.disjoint_left.mp hdisj2
            (show t ∈ Set.Ioo (y - r y hy) (y + r y hy) from ⟨by linarith, by linarith⟩)
            (show t ∈ Set.Ioo (x - r y hy) (x + r y hy) from ⟨by linarith, by linarith⟩)
        · exact Set.disjoint_left.mp hdisj1
            (show t ∈ Set.Ioo (x - r x hx) (x + r x hx) from ⟨by linarith, by linarith⟩)
            (show t ∈ Set.Ioo (y - r x hx) (y + r x hx) from ⟨by linarith, by linarith⟩)
      calc ⟪P.proj (Set.Ioo (x - r₀) (x + r₀)) isOpen_Ioo.measurableSet ux,
              P.proj (Set.Ioo (y - r₀) (y + r₀)) isOpen_Ioo.measurableSet uy⟫_ℂ
          = ⟪ux, (P.proj (Set.Ioo (x - r₀) (x + r₀)) isOpen_Ioo.measurableSet *
              P.proj (Set.Ioo (y - r₀) (y + r₀)) isOpen_Ioo.measurableSet) uy⟫_ℂ := by
            rw [mul_apply_eq_comp]
            exact (P.isSelfAdjoint_proj (Set.Ioo (x - r₀) (x + r₀))
              isOpen_Ioo.measurableSet).isSymmetric ux _
        _ = 0 := by rw [P.proj_mul_eq_zero_of_disjoint _ _ hdisj_xy]; simp
    have hind : LinearIndependent ℂ (fun a : s ↦ v a.1 a.2) := by
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun a ↦ hv_ne a.1 a.2) fun a b hab ↦ ?_
      exact horth hab
    have hcard := hind.fintype_card_le_finrank
    rw [Fintype.card_coe] at hcard
    exact hcard.trans hrank_E
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
    have := hcard_le s hs_sub
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hcard_le hfin.toFinset (by simp)

/-- **Discreteness of the spectrum below `m`**: under the hypotheses of
`finrank_range_proj_Iio_le_of_hasLowerBound`, `B.realNonDiscreteSpectrum ∩ Set.Iio m = ∅`, and
every `r ∈ B.spectrum ∩ (-∞, m)` lies in `B.realDiscreteSpectrum`. -/
theorem realNonDiscreteSpectrum_inter_Iio_eq_empty_of_hasLowerBound
    {A B : H →ₗ.[ℂ] H} {m : ℝ} {k : ℕ}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hbound : A.HasLowerBound m)
    (hdef : A.deficiencyIndexPlus ≤ (k : Cardinal))
    (hle : A ≤ B) (hB : IsSelfAdjoint B) :
    B.realNonDiscreteSpectrum ∩ Set.Iio m = ∅ := by
  obtain ⟨hfin, _⟩ := finite_spectrum_inter_Iio_of_hasLowerBound hd hsym hbound hdef hle hB
  obtain ⟨hfin_E, _⟩ := finrank_range_proj_Iio_le_of_hasLowerBound hd hsym hbound hdef hle hB
  rw [Set.eq_empty_iff_forall_notMem]
  rintro r ⟨hr_nd, hr_lt⟩
  rw [mem_realNonDiscreteSpectrum_iff, mem_nonDiscreteSpectrum_iff] at hr_nd
  have hr_spec : (r : ℂ) ∈ B.spectrum := hr_nd.1
  have hr_iso : ∃ δ > 0, Metric.ball (r : ℂ) δ ∩ B.spectrum = {(r : ℂ)} := by
    let T := hfin.toFinset.erase r
    have hr1 : 0 < m - r := sub_pos.mpr hr_lt
    let δ1 : ℝ := if hT : T.Nonempty then
        (T.image fun y ↦ |r - y|).min' (hT.image _)
      else m - r
    have hδ1 : 0 < δ1 := by
      dsimp only [δ1]; split_ifs with hT
      · rw [Finset.lt_min'_iff]; intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm)
      · exact hr1
    let δ : ℝ := min (m - r) δ1
    refine ⟨δ, lt_min hr1 hδ1, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨Metric.mem_ball_self (lt_min hr1 hδ1), hr_spec⟩, ?_⟩⟩
    rintro z ⟨hz_ball, hz_spec⟩
    have hz_real : z.im = 0 := hB.spectrum_subset_im_eq_zero hz_spec
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hz_real
    have hz_dist : |z.re - r| < δ := by
      rw [hz_eq, Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] at hz_ball
      exact hz_ball
    have hz_lt_m : z.re < m := by linarith [abs_lt.mp hz_dist, min_le_left (m - r) δ1]
    have hz_in : z.re ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]; exact ⟨hz_eq ▸ hz_spec, hz_lt_m⟩
    by_contra hne
    have hne_re : z.re ≠ r := fun h ↦ hne (hz_eq.trans (congrArg Complex.ofReal h))
    have hmem_T : z.re ∈ T := Finset.mem_erase.mpr ⟨hne_re, hz_in⟩
    have hTne : T.Nonempty := ⟨z.re, hmem_T⟩
    have hle_min : δ1 ≤ |r - z.re| := by
      dsimp only [δ1]; rw [dite_eq_left hTne]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem_T)
    rw [abs_sub_comm] at hle_min
    linarith [hz_dist.trans_le (min_le_right (m - r) δ1)]
  have hfin_ker : FiniteDimensional ℂ (LinearMap.ker (B.smulSub (r : ℂ))) := by
    let P := B.realSpectralPVM hB
    let E := P.proj (Set.Iio m) measurableSet_Iio
    have hsub_E : (LinearMap.ker (B.smulSub (r : ℂ))).map B.domain.subtype ≤ E.range :=
      (ker_smulSub_le_range_proj_singleton hB r).trans
        (P.range_proj_mono (Set.singleton_subset_iff.mpr hr_lt)
          (MeasurableSet.singleton r) measurableSet_Iio)
    have _ : FiniteDimensional ℂ ((LinearMap.ker (B.smulSub (r : ℂ))).map B.domain.subtype) :=
      Submodule.finiteDimensional_of_le hsub_E
    exact ((LinearMap.ker (B.smulSub (r : ℂ))).equivMapOfInjective B.domain.subtype
      (Submodule.injective_subtype _)).symm.finiteDimensional
  have hr_pt : (r : ℂ) ∈ B.pointSpectrum := by
    by_contra hnot_pt
    obtain ⟨δ, hδ, hball⟩ := hr_iso
    let P := B.realSpectralPVM hB
    have hP0 : P.proj {r} (MeasurableSet.singleton r) = 0 := by
      rw [P.proj_eq_zero_iff_forall_diag_apply_eq_zero]
      intro ξ
      by_contra hne0
      let u := P.proj {r} (MeasurableSet.singleton r) ξ
      have hu_ne : u ≠ 0 := by
        intro h0
        have hsq := congrArg (fun x : H ↦ ‖x‖ ^ 2) h0
        rw [P.norm_sq_proj_apply, norm_zero, zero_pow two_ne_zero,
          ENNReal.toReal_eq_zero_iff] at hsq
        exact hne0 (hsq.resolve_right (measure_ne_top _ _))
      have hu_dom : u ∈ B.domain := by
        rw [mem_domain_iff_integrable_sq_realSpectralPVM hB,
          diag_proj P (MeasurableSet.singleton r) ξ]
        exact IntegrableOn.integrable (IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop)
          (r ^ 2) (ae_restrict_mem (MeasurableSet.singleton r) |>.mono fun t ht ↦ by
            rw [Set.mem_singleton_iff.mp ht, Real.norm_of_nonneg (sq_nonneg _)]))
      have hu_eig : B ⟨u, hu_dom⟩ = (r : ℂ) • u := by
        have hsub : ‖B ⟨u, hu_dom⟩ - (r : ℂ) • u‖ ^ 2 = 0 := by
          have hu_diag : P.diag u = (P.diag ξ).restrict {r} :=
            diag_proj P (MeasurableSet.singleton r) ξ
          have hsupp : (P.diag u) ({r}ᶜ) = 0 := by
            rw [hu_diag, Measure.restrict_apply (MeasurableSet.singleton r).compl]; simp
          have hBsq := norm_sq_apply_eq_integral_realSpectralPVM hB ⟨u, hu_dom⟩
          have hBint := inner_self_apply_eq_integral_realSpectralPVM hB ⟨u, hu_dom⟩
          have hint_const : ∀ (f : ℝ → ℝ), Continuous f →
              ∫ t : ℝ, f t ∂(P.diag u) = f r * ‖u‖ ^ 2 := fun f _ ↦ by
            have hae : f =ᵐ[P.diag u] fun _ ↦ f r := by
              rw [EventuallyEq, ae_iff]
              exact measure_mono_null (fun t (ht : ¬ f t = f r) ↦
                show t ∈ ({r} : Set ℝ)ᶜ from
                  fun hmem ↦ ht (congrArg f (Set.mem_singleton_iff.mp hmem))) hsupp
            rw [integral_congr_ae hae, integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]
          have hBsq_val : ‖B ⟨u, hu_dom⟩‖ ^ 2 = r ^ 2 * ‖u‖ ^ 2 := by
            rw [hBsq]; exact hint_const (fun t ↦ t ^ 2) (by fun_prop)
          have hBint_val : ⟪u, B ⟨u, hu_dom⟩⟫_ℂ = (r : ℂ) * (‖u‖ ^ 2 : ℂ) := by
            rw [hBint]
            have hae : (fun t : ℝ ↦ (t : ℂ)) =ᵐ[P.diag u] fun _ ↦ (r : ℂ) := by
              rw [EventuallyEq, ae_iff]
              exact measure_mono_null (fun t (ht : ¬ (t : ℂ) = (r : ℂ)) ↦
                show t ∈ ({r} : Set ℝ)ᶜ from
                  fun hmem ↦ ht (congrArg Complex.ofReal (Set.mem_singleton_iff.mp hmem))) hsupp
            rw [integral_congr_ae hae, integral_const, Complex.real_smul, P.diag_real_univ,
              Complex.ofReal_pow, mul_comm]
          have hsym_inner : ⟪B ⟨u, hu_dom⟩, (r : ℂ) • u⟫_ℂ = (r : ℂ) * ⟪B ⟨u, hu_dom⟩, u⟫_ℂ :=
            inner_smul_right _ _ _
          have hconj_inner : ⟪B ⟨u, hu_dom⟩, u⟫_ℂ = conj ⟪u, B ⟨u, hu_dom⟩⟫_ℂ :=
            (inner_conj_symm _ _).symm
          have hre_term : RCLike.re ⟪B ⟨u, hu_dom⟩, (r : ℂ) • u⟫_ℂ = r ^ 2 * ‖u‖ ^ 2 := by
            have hval : ⟪B ⟨u, hu_dom⟩, (r : ℂ) • u⟫_ℂ = ((r * (r * ‖u‖ ^ 2) : ℝ) : ℂ) := by
              rw [hsym_inner, hconj_inner, hBint_val]
              simp only [map_mul, map_pow, Complex.conj_ofReal]
              push_cast
              ring
            rw [hval]
            change ((r * (r * ‖u‖ ^ 2) : ℝ) : ℂ).re = r ^ 2 * ‖u‖ ^ 2
            rw [Complex.ofReal_re]; ring
          rw [@norm_sub_sq ℂ, hBsq_val, hre_term, norm_smul, Complex.norm_real,
            Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
      exact hnot_pt (mem_pointSpectrum_iff.mpr ⟨⟨u, hu_dom⟩, hu_ne, hu_eig⟩)
    have hIio_disj : Disjoint (Metric.ball r δ \ {r}) (Complex.ofReal ⁻¹' B.spectrum) := by
      rw [Set.disjoint_left]
      rintro y ⟨hy_ball, hy_ne⟩ hy_spec
      have hy_c : (y : ℂ) ∈ Metric.ball (r : ℂ) δ ∩ B.spectrum := by
        refine ⟨?_, hy_spec⟩
        rw [Metric.mem_ball, Real.dist_eq] at hy_ball
        simpa only [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] using hy_ball
      rw [hball] at hy_c
      exact hy_ne (Complex.ofReal_injective (Set.mem_singleton_iff.mp hy_c))
    have hball_proj0 : P.proj (Metric.ball r δ) Metric.isOpen_ball.measurableSet = 0 := by
      have hun : Metric.ball r δ = {r} ∪ (Metric.ball r δ \ {r}) :=
        (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hδ))).symm
      have hdisj : Disjoint ({r} : Set ℝ) (Metric.ball r δ \ {r}) := disjoint_sdiff_self_right
      have hm1 : MeasurableSet ({r} : Set ℝ) := MeasurableSet.singleton r
      have hm2 : MeasurableSet (Metric.ball r δ \ {r}) := Metric.isOpen_ball.measurableSet.diff hm1
      have hP2 : P.proj (Metric.ball r δ \ {r}) hm2 = 0 :=
        realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hB hm2 hIio_disj
      rw [P.proj_congr hun Metric.isOpen_ball.measurableSet (hm1.union hm2),
        P.proj_union hm1 hm2 hdisj, hP0, hP2, add_zero]
    have hball_ne0 : P.proj (Metric.ball r δ) Metric.isOpen_ball.measurableSet ≠ 0 :=
      realSpectralPVM_proj_ne_zero_of_isOpen hB Metric.isOpen_ball
        ⟨r, Metric.mem_ball_self hδ, hr_spec⟩
    exact hball_ne0 hball_proj0
  exact hr_nd.2 (mem_discreteSpectrum_iff.mpr ⟨hr_spec, hr_iso, hr_pt, hfin_ker⟩)

/-- **Multiplicity bound below `m`**: under the hypotheses of
`finrank_range_proj_Iio_le_of_hasLowerBound`, every `r < m` has finite-dimensional eigenspace
`ker(B - r I)` and the sum of eigenspace dimensions over `σ(B) ∩ (-∞, m)` is at most `k`. -/
theorem sum_finrank_ker_smulSub_le_of_hasLowerBound
    {A B : H →ₗ.[ℂ] H} {m : ℝ} {k : ℕ}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hbound : A.HasLowerBound m)
    (hdef : A.deficiencyIndexPlus ≤ (k : Cardinal))
    (hle : A ≤ B) (hB : IsSelfAdjoint B) :
    (∀ r < m, FiniteDimensional ℂ (LinearMap.ker (B.smulSub (r : ℂ)))) ∧
      ∑ r ∈ (finite_spectrum_inter_Iio_of_hasLowerBound hd hsym hbound hdef hle hB).1.toFinset,
        Module.finrank ℂ (LinearMap.ker (B.smulSub (r : ℂ))) ≤ k := by
  classical
  set P := B.realSpectralPVM hB
  set E := P.proj (Set.Iio m) measurableSet_Iio
  obtain ⟨hfin_E, hrank_E⟩ := finrank_range_proj_Iio_le_of_hasLowerBound hd hsym hbound hdef hle hB
  have hfin_ker : ∀ r < m, FiniteDimensional ℂ (LinearMap.ker (B.smulSub (r : ℂ))) := fun r hr ↦ by
    have hsub : (LinearMap.ker (B.smulSub (r : ℂ))).map B.domain.subtype ≤ E.range :=
      (ker_smulSub_le_range_proj_singleton hB r).trans
        (P.range_proj_mono (Set.singleton_subset_iff.mpr hr)
          (MeasurableSet.singleton r) measurableSet_Iio)
    have _ : FiniteDimensional ℂ ((LinearMap.ker (B.smulSub (r : ℂ))).map B.domain.subtype) :=
      Submodule.finiteDimensional_of_le hsub
    exact ((LinearMap.ker (B.smulSub (r : ℂ))).equivMapOfInjective B.domain.subtype
      (Submodule.injective_subtype _)).symm.finiteDimensional
  refine ⟨hfin_ker, ?_⟩
  let s := (finite_spectrum_inter_Iio_of_hasLowerBound hd hsym hbound hdef hle hB).1.toFinset
  let V : s → Submodule ℂ E.range := fun r ↦
    ((LinearMap.ker (B.smulSub (r.1 : ℂ))).map B.domain.subtype).comap E.range.subtype
  have hdim_eq : ∀ r : s, Module.finrank ℂ (V r) =
      Module.finrank ℂ (LinearMap.ker (B.smulSub (r.1 : ℂ))) := fun r ↦ by
    have hr_lt : r.1 < m := by
      have hr := (Set.Finite.mem_toFinset _).mp r.2
      exact hr.2
    have hsub : (LinearMap.ker (B.smulSub (r.1 : ℂ))).map B.domain.subtype ≤ E.range :=
      (ker_smulSub_le_range_proj_singleton hB r.1).trans
        (P.range_proj_mono (Set.singleton_subset_iff.mpr hr_lt)
          (MeasurableSet.singleton r.1) measurableSet_Iio)
    have h1 : (V r).map E.range.subtype =
        (LinearMap.ker (B.smulSub (r.1 : ℂ))).map B.domain.subtype :=
      Submodule.map_comap_eq_self (by simpa only [Submodule.range_subtype] using hsub)
    have hf1 :=
      ((V r).equivMapOfInjective E.range.subtype (Submodule.injective_subtype _)).finrank_eq
    have hf2 := ((LinearMap.ker (B.smulSub (r.1 : ℂ))).equivMapOfInjective B.domain.subtype
      (Submodule.injective_subtype _)).finrank_eq
    rw [hf1, h1, ← hf2]
  have horth : Pairwise fun r₁ r₂ : s ↦ ∀ u ∈ V r₁, ∀ v ∈ V r₂, ⟪(u : H), (v : H)⟫_ℂ = 0 := by
    intro r₁ r₂ hne u hu v hv
    have hne_val : r₁.1 ≠ r₂.1 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨x₁, hx₁, hxu⟩ := hu
    obtain ⟨x₂, hx₂, hxv⟩ := hv
    have hx₁_eig : B x₁ = (r₁.1 : ℂ) • (x₁ : H) := by
      have hx₁' : x₁ ∈ LinearMap.ker (B.smulSub (r₁.1 : ℂ)) := hx₁
      rw [LinearMap.mem_ker, smulSub_apply, sub_eq_zero] at hx₁'; exact hx₁'.symm
    have hx₂_eig : B x₂ = (r₂.1 : ℂ) • (x₂ : H) := by
      have hx₂' : x₂ ∈ LinearMap.ker (B.smulSub (r₂.1 : ℂ)) := hx₂
      rw [LinearMap.mem_ker, smulSub_apply, sub_eq_zero] at hx₂'; exact hx₂'.symm
    rw [show (u : H) = (x₁ : H) from hxu.symm, show (v : H) = (x₂ : H) from hxv.symm]
    have hsym_x := hB.isFormalAdjoint x₁ x₂
    rw [hx₁_eig, hx₂_eig, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym_x
    have hdiff : ((r₁.1 : ℂ) - (r₂.1 : ℂ)) * ⟪(x₁ : H), (x₂ : H)⟫_ℂ = 0 := by
      linear_combination hsym_x
    have hneC : ((r₁.1 : ℂ) - (r₂.1 : ℂ)) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hne_val)
    exact (mul_eq_zero.mp hdiff).resolve_left hneC
  have hindep : iSupIndep V := by
    refine iSupIndep_of_dfinsupp_lsum_injective V ?_
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker, DFinsupp.lsum_apply_apply] at hf
    ext r
    have hzero : ⟪(f r : E.range), (0 : E.range)⟫_ℂ = 0 := inner_zero_right _
    rw [← hf] at hzero
    have hsum : ⟪(f r : E.range),
          (DFinsupp.sumAddHom fun i ↦ (V i).subtype.toAddMonoidHom) f⟫_ℂ =
        ∑ j ∈ f.support, ⟪(f r : E.range), (f j : E.range)⟫_ℂ := by
      rw [DFinsupp.sumAddHom_apply, DFinsupp.sum, inner_sum]
      rfl
    rw [hsum] at hzero
    have hterm : ∑ j ∈ f.support, ⟪(f r : E.range), (f j : E.range)⟫_ℂ =
        ((‖(f r : E.range)‖ ^ 2 : ℝ) : ℂ) := by
      have hsingle : ∀ j ∈ f.support, ⟪(f r : E.range), (f j : E.range)⟫_ℂ =
          if j = r then ((‖(f r : E.range)‖ ^ 2 : ℝ) : ℂ) else 0 := fun j _ ↦ by
        split_ifs with hjr
        · subst hjr
          rw [inner_self_eq_norm_sq_to_K]
          push_cast; rfl
        · have h0 := horth (Ne.symm hjr) (f r : E.range) (f r).2 (f j : E.range) (f j).2
          simpa [Submodule.coe_inner] using h0
      rw [Finset.sum_congr rfl hsingle]
      by_cases hr_supp : r ∈ f.support
      · simp [hr_supp]
      · have hfr0 : f r = 0 := DFinsupp.notMem_support_iff.mp hr_supp
        simp [hfr0]
    rw [hterm] at hzero
    have hfr_norm : ‖(f r : E.range)‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hzero
    have hfr_zero : (f r : E.range) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hfr_norm)
    change ((f r : E.range) : H) = (((0 : Π₀ i : s, V i) r : V r) : E.range)
    rw [hfr_zero]; rfl
  have hfin_V : ∀ r : s, FiniteDimensional ℂ (V r) := fun r ↦ by
    have : Module.finrank ℂ (V r) = Module.finrank ℂ (LinearMap.ker (B.smulSub (r.1 : ℂ))) :=
      hdim_eq r
    have hr_lt : r.1 < m := ((Set.Finite.mem_toFinset _).mp r.2).2
    have := hfin_ker r.1 hr_lt
    have hsub : (LinearMap.ker (B.smulSub (r.1 : ℂ))).map B.domain.subtype ≤ E.range :=
      (ker_smulSub_le_range_proj_singleton hB r.1).trans
        (P.range_proj_mono (Set.singleton_subset_iff.mpr hr_lt)
          (MeasurableSet.singleton r.1) measurableSet_Iio)
    have h1 : (V r).map E.range.subtype =
        (LinearMap.ker (B.smulSub (r.1 : ℂ))).map B.domain.subtype :=
      Submodule.map_comap_eq_self (by simpa only [Submodule.range_subtype] using hsub)
    have _ : FiniteDimensional ℂ ((V r).map E.range.subtype) := by
      rw [h1]; exact Submodule.finiteDimensional_of_le hsub
    exact ((V r).equivMapOfInjective E.range.subtype
      (Submodule.injective_subtype _)).symm.finiteDimensional
  have hsum_fin : ∑ r : s, Module.finrank ℂ (V r) = Module.finrank ℂ ↥(⨆ r : s, V r) := by
    let Ssup : Submodule ℂ E.range := ⨆ r : s, V r
    let V' : s → Submodule ℂ Ssup := fun r ↦ (V r).comap Ssup.subtype
    have hV'_eq : ∀ r : s, (V' r).map Ssup.subtype = V r := fun r ↦
      Submodule.map_comap_eq_self (by simpa only [Submodule.range_subtype] using le_iSup V r)
    have hind' : iSupIndep V' := by
      rw [iSupIndep_iff_dfinsupp_lsum_injective]
      intro f₁ f₂ hfeq
      let inc : ∀ r : s, V' r →+ V r := fun r ↦
        { toFun := fun x ↦ ⟨(x.1 : E.range), x.2⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have hmap_eq : DFinsupp.lsum ℕ (fun r : s ↦ (V r).subtype)
          (f₁.mapRange (fun r ↦ inc r) (fun _ ↦ rfl)) =
          DFinsupp.lsum ℕ (fun r : s ↦ (V r).subtype)
          (f₂.mapRange (fun r ↦ inc r) (fun _ ↦ rfl)) := by
        have hlsum_eq : ∀ f : Π₀ r : s, V' r,
            DFinsupp.lsum ℕ (fun r : s ↦ (V r).subtype)
              (f.mapRange (fun r ↦ inc r) (fun _ ↦ rfl)) =
            Ssup.subtype (DFinsupp.lsum ℕ (fun r : s ↦ (V' r).subtype) f) := fun f ↦ by
          simp only [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply,
            LinearMap.toAddMonoidHom_coe]
          rw [DFinsupp.sum_mapRange_index]
          · rw [DFinsupp.sum, DFinsupp.sum, _root_.map_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ rfl
          · intro _; rfl
        rw [hlsum_eq f₁, hlsum_eq f₂, hfeq]
      have hmf := hindep.dfinsupp_lsum_injective hmap_eq
      ext r
      have hcongr := DFunLike.congr_fun hmf r
      have hv := congrArg (fun z : V r ↦ ((z : E.range) : H)) hcongr
      simpa [inc, DFinsupp.mapRange_apply] using hv
    have htop' : ⨆ r : s, V' r = ⊤ := by
      apply Submodule.map_injective_of_injective (Submodule.injective_subtype Ssup)
      rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
      simp only [hV'_eq]; rfl
    let eDS : DirectSum s (fun r ↦ V' r) ≃ₗ[ℂ] Ssup := hind'.linearEquiv htop'
    have hfin_V' : ∀ r : s, FiniteDimensional ℂ (V' r) := fun r ↦
      ((V' r).equivMapOfInjective Ssup.subtype
        (Submodule.injective_subtype _)).symm.finiteDimensional
    have hfr_V' : ∀ r : s, Module.finrank ℂ (V r) = Module.finrank ℂ (V' r) := fun r ↦ by
      rw [((V' r).equivMapOfInjective Ssup.subtype (Submodule.injective_subtype _)).finrank_eq,
        hV'_eq r]
    rw [← eDS.finrank_eq, Module.finrank_directSum]
    exact Finset.sum_congr rfl fun r _ ↦ hfr_V' r
  have hsup_le : Module.finrank ℂ ↥(⨆ r : s, V r) ≤ Module.finrank ℂ E.range :=
    Submodule.finrank_le _
  have hcoe_sum : ∑ r ∈ s, Module.finrank ℂ (LinearMap.ker (B.smulSub (r : ℂ))) =
      ∑ r : s, Module.finrank ℂ (V r) := by
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun r _ ↦ (hdim_eq r).symm
  rw [hcoe_sum, hsum_fin]
  exact hsup_le.trans hrank_E

end SemiboundedFiniteDeficiency

/-! ### Infinite-dimensional lower-semibounded `(1, 1)` witness on `ℓ²(ℕ, ℂ)` -/

section Witness

private abbrev WitnessSeq : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma summable_inv_succ_sq : Summable (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h1).congr
    fun _ ↦ by simp

private def baseDiagDom : Submodule ℂ WitnessSeq where
  carrier := {x : WitnessSeq | Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) 2}
  zero_mem' := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (0 : WitnessSeq) n) 2
    simpa only [lp.coeFn_zero, Pi.zero_apply, mul_zero] using
      (zero_mem_ℓp' (E := fun _ : ℕ ↦ ℂ) (p := 2))
  add_mem' := fun {x y} hx hy ↦ by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x + y) n) 2
    convert hx.add hy using 1; ext n; simp [mul_add]
  smul_mem' := fun c {x} hx ↦ by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (c • x) n) 2
    convert hx.const_smul c using 1
    ext n; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

private def baseDiagOp : WitnessSeq →ₗ.[ℂ] WitnessSeq where
  domain := baseDiagDom
  toFun :=
    { toFun := fun x ↦ ⟨fun n ↦ ((n + 1 : ℕ) : ℂ) * x.1 n, x.2⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) * (x.1 + y.1) n =
          ((n + 1 : ℕ) : ℂ) * x.1 n + ((n + 1 : ℕ) : ℂ) * y.1 n
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) * (c • x.1) n = c * (((n + 1 : ℕ) : ℂ) * x.1 n)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }

private lemma baseDiagOp_apply_coord (x : baseDiagOp.domain) (n : ℕ) :
    baseDiagOp x n = ((n + 1 : ℕ) : ℂ) * (x : WitnessSeq) n := rfl

private lemma baseDiagOp_isFormalAdjoint : baseDiagOp.IsFormalAdjoint baseDiagOp := fun x y ↦ by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [baseDiagOp_apply_coord, RCLike.inner_apply, map_mul, Complex.conj_natCast]; ring

private lemma baseDiagOp_inv_exists (v : WitnessSeq) :
    ∃ x : baseDiagOp.domain, baseDiagOp x = v := by
  have hmem : Memℓp (fun n : ℕ ↦ v n / ((n + 1 : ℕ) : ℂ)) 2 :=
    Memℓp.mono' (g := ⇑v) v.2 fun n ↦ by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  let x : WitnessSeq := ⟨fun n ↦ v n / ((n + 1 : ℕ) : ℂ), hmem⟩
  have hx_dom : x ∈ baseDiagOp.domain := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (v n / ((n + 1 : ℕ) : ℂ))) 2
    have hEq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (v n / ((n + 1 : ℕ) : ℂ))) = ⇑v :=
      funext fun n ↦ mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    rw [hEq]; exact v.2
  exact ⟨⟨x, hx_dom⟩, lp.ext <| funext fun n ↦
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩

private lemma baseDiagOp_isSelfAdjoint : IsSelfAdjoint baseDiagOp :=
  isSelfAdjoint_of_surjective_sub_smul baseDiagOp_isFormalAdjoint (μ := 0) fun y ↦ by
    obtain ⟨x, hx⟩ := baseDiagOp_inv_exists y
    exact ⟨x, by simpa only [RCLike.ofReal_zero, zero_smul, sub_zero] using hx⟩

private lemma baseDiagOp_hasLowerBound : baseDiagOp.HasLowerBound (1 : ℝ) := fun x ↦ by
  have hsum : Summable fun n : ℕ ↦ ‖(x : WitnessSeq) n‖ ^ 2 := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).1 (lp.memℓp x.1)
  have hinner : (⟪(x : WitnessSeq), baseDiagOp x⟫_ℂ).re =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖(x : WitnessSeq) n‖ ^ 2 := by
    rw [lp.inner_eq_tsum, Complex.re_tsum]
    · refine tsum_congr fun n ↦ ?_
      have hre : (x.1 n * (starRingEnd ℂ) (x.1 n)).re = ‖x.1 n‖ ^ 2 := by
        rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have him : (x.1 n * (starRingEnd ℂ) (x.1 n)).im = 0 := by
        rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
      rw [RCLike.inner_apply, baseDiagOp_apply_coord,
        show (((n + 1 : ℕ) : ℂ) * x.1 n) * (starRingEnd ℂ) (x.1 n) =
          ((n + 1 : ℕ) : ℂ) * (x.1 n * (starRingEnd ℂ) (x.1 n)) by ring]
      simp [hre, him]
    · exact lp.summable_inner (x : WitnessSeq) (baseDiagOp x)
  have hnorm_sq : ‖(x : WitnessSeq)‖ ^ 2 = ∑' n : ℕ, ‖(x : WitnessSeq) n‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_tsum]
    have hl := lp.inner_eq_tsum (𝕜 := ℂ) (x : WitnessSeq) (x : WitnessSeq)
    rw [inner_self_eq_norm_sq_to_K] at hl
    refine hl.trans (tsum_congr fun n ↦ ?_)
    rw [RCLike.inner_apply, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
  have hsum_inner : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖(x : WitnessSeq) n‖ ^ 2 := by
    have hs := lp.summable_inner (𝕜 := ℂ) (x : WitnessSeq) (baseDiagOp x)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs.norm
    have hnorm_n : ‖inner ℂ ((x : WitnessSeq) n) ((baseDiagOp x) n)‖ =
        ((n + 1 : ℕ) : ℝ) * ‖(x : WitnessSeq) n‖ ^ 2 := by
      rw [RCLike.inner_apply, baseDiagOp_apply_coord, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_conj]
      ring
    exact hnorm_n.ge
  change 1 * ‖(x : WitnessSeq)‖ ^ 2 ≤ (⟪(x : WitnessSeq), baseDiagOp x⟫_ℂ).re
  rw [one_mul, hnorm_sq, hinner]
  refine hsum.tsum_le_tsum (fun n ↦ ?_) hsum_inner
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))

private def wStar : WitnessSeq :=
  ⟨fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ), by
    change Memℓp (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact summable_inv_succ_sq.congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_one, Complex.norm_natCast]⟩

private lemma smul_wStar_not_mem_baseDiagDom {a : ℂ} (ha : a ≠ 0) :
    a • wStar ∉ baseDiagOp.domain := by
  intro hmem
  have htend : Tendsto (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ) * (a • wStar) n‖ ^ 2) atTop (𝓝 0) :=
    (by simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp hmem :
      Summable _).tendsto_atTop_zero
  have hconst : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℂ) * (a • wStar) n‖ ^ 2 = ‖a‖ ^ 2 := fun n ↦ by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h1 : (a • wStar) n = a * (1 / ((n + 1 : ℕ) : ℂ)) := rfl
    congr 1; congr 1; rw [h1]; field_simp [hne]
  have ht : Tendsto (fun _ : ℕ ↦ ‖a‖ ^ 2) atTop (𝓝 0) :=
    htend.congr (fun n ↦ hconst n)
  exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds ht)))

private def restrOneDom : Submodule ℂ WitnessSeq where
  carrier := {x : WitnessSeq | ∃ hx : x ∈ baseDiagOp.domain, ⟪wStar, baseDiagOp ⟨x, hx⟩⟫_ℂ = 0}
  zero_mem' := ⟨baseDiagOp.domain.zero_mem, by
    change ⟪wStar, baseDiagOp (0 : baseDiagOp.domain)⟫_ℂ = 0
    rw [map_zero, inner_zero_right]⟩
  add_mem' := fun {x y} ⟨hx, hx0⟩ ⟨hy, hy0⟩ ↦
    ⟨baseDiagOp.domain.add_mem hx hy,
      by change ⟪wStar, baseDiagOp (⟨x, hx⟩ + ⟨y, hy⟩)⟫_ℂ = 0
         rw [map_add, inner_add_right, hx0, hy0, add_zero]⟩
  smul_mem' := fun c {x} ⟨hx, hx0⟩ ↦
    ⟨baseDiagOp.domain.smul_mem c hx,
      by change ⟪wStar, baseDiagOp (c • ⟨x, hx⟩)⟫_ℂ = 0
         rw [map_smul, inner_smul_right, hx0, mul_zero]⟩

private def restrOneOp : WitnessSeq →ₗ.[ℂ] WitnessSeq where
  domain := restrOneDom
  toFun :=
    { toFun := fun x ↦ baseDiagOp ⟨(x : WitnessSeq), x.2.1⟩
      map_add' := fun x y ↦ by
        change baseDiagOp (⟨(x : WitnessSeq), x.2.1⟩ + ⟨(y : WitnessSeq), y.2.1⟩) = _; rw [map_add]
      map_smul' := fun c x ↦ by
        change baseDiagOp (c • ⟨(x : WitnessSeq), x.2.1⟩) = _; rw [map_smul, RingHom.id_apply] }

private lemma restrOneOp_le : restrOneOp ≤ baseDiagOp :=
  ⟨fun _ hx ↦ hx.1, fun _ _ hxy ↦ congrArg baseDiagOp (Subtype.ext hxy)⟩

private lemma restrOneOp_isFormalAdjoint : restrOneOp.IsFormalAdjoint restrOneOp :=
  baseDiagOp_isFormalAdjoint.mono restrOneOp_le restrOneOp_le

private lemma restrOneOp_hasLowerBound : restrOneOp.HasLowerBound (1 : ℝ) :=
  baseDiagOp_hasLowerBound.of_le restrOneOp_le

private lemma restrOneOp_isClosed : restrOneOp.IsClosed := by
  have hgraph : (restrOneOp.graph : Set (WitnessSeq × WitnessSeq)) =
      (baseDiagOp.graph : Set (WitnessSeq × WitnessSeq)) ∩
        ((fun p : WitnessSeq × WitnessSeq ↦ ⟪wStar, p.2⟫_ℂ) ⁻¹' {0}) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, mem_graph_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hux, huy⟩ ↦ ⟨⟨⟨(u : WitnessSeq), u.2.1⟩, hux, huy⟩, huy ▸ u.2.2⟩,
      fun ⟨⟨u, hux, huy⟩, h0⟩ ↦ ⟨⟨(u : WitnessSeq), u.2, huy.symm ▸ h0⟩, hux, huy⟩⟩
  rw [IsClosed, hgraph]
  exact baseDiagOp_isSelfAdjoint.isClosed.inter
    (isClosed_singleton.preimage (continuous_const.inner continuous_snd))

private lemma span_wStar_hasOrthogonalProjection :
    (Submodule.span ℂ ({wStar} : Set WitnessSeq)).HasOrthogonalProjection := by
  have _ : FiniteDimensional ℂ (Submodule.span ℂ ({wStar} : Set WitnessSeq)) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have hcl : _root_.IsClosed ((Submodule.span ℂ ({wStar} : Set WitnessSeq)) : Set WitnessSeq) :=
    Submodule.isClosed_of_finiteDimensional _
  let _ : CompleteSpace (Submodule.span ℂ ({wStar} : Set WitnessSeq)) := hcl.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

private lemma restrOneOp_dense : Dense (restrOneOp.domain : Set WitnessSeq) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨z, hz⟩ := baseDiagOp_inv_exists y
  have hzw : (z : WitnessSeq) ∈ (Submodule.span ℂ ({wStar} : Set WitnessSeq))ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨x, hx⟩ := baseDiagOp_inv_exists v
    have hv0 : ⟪wStar, baseDiagOp x⟫_ℂ = 0 :=
      hx ▸ (Submodule.mem_orthogonal _ v).mp hv wStar (Submodule.subset_span rfl)
    have hyx : ⟪y, (x : WitnessSeq)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ y).mp hy (x : WitnessSeq) ⟨x.2, hv0⟩
    calc ⟪v, (z : WitnessSeq)⟫_ℂ = ⟪baseDiagOp x, (z : WitnessSeq)⟫_ℂ := by rw [hx]
      _ = ⟪(x : WitnessSeq), baseDiagOp z⟫_ℂ := baseDiagOp_isFormalAdjoint x z
      _ = conj ⟪y, (x : WitnessSeq)⟫_ℂ := by rw [hz, ← inner_conj_symm]
      _ = 0 := by rw [hyx, _root_.map_zero]
  let _ := span_wStar_hasOrthogonalProjection
  rw [Submodule.orthogonal_orthogonal] at hzw
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hzw
  have ha0 : a = 0 := by
    by_contra hne
    exact smul_wStar_not_mem_baseDiagDom hne (ha.symm ▸ z.2)
  have hz0 : z = 0 := Subtype.ext (show (z : WitnessSeq) = 0 by rw [← ha, ha0, zero_smul])
  rw [← hz, hz0, map_zero]

private lemma succ_add_im_ne_zero (t : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.zero_re] at hre
  exact Nat.succ_ne_zero n (by exact_mod_cast hre)

private def defVecOne (t : ℝ) : WitnessSeq :=
  ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * wStar n,
    Memℓp.mono' (g := ⇑wStar) wStar.2 fun n ↦ by
      rw [norm_mul, norm_div]
      have hre : (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I).re = ((n + 1 : ℕ) : ℝ) := by simp
      have hle : ‖((n + 1 : ℕ) : ℂ)‖ ≤ ‖((n + 1 : ℕ) : ℂ) - (t : ℂ) * I‖ := by
        rw [Complex.norm_natCast]
        exact (abs_of_nonneg (Nat.cast_nonneg _)).symm.trans_le (hre ▸ Complex.abs_re_le_norm _)
      have hpos : 0 < ‖((n + 1 : ℕ) : ℂ) - (t : ℂ) * I‖ :=
        lt_of_lt_of_le (by rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n) hle
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr hle) (norm_nonneg _)⟩

private lemma defVecOne_apply (t : ℝ) (n : ℕ) :
    defVecOne t n = ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * wStar n := rfl

private lemma defVecOne_ne_zero (t : ℝ) : defVecOne t ≠ 0 := fun h ↦ by
  have h0 : defVecOne t 0 = 0 := by
    have := congrArg (fun f : WitnessSeq ↦ f 0) h
    simpa only [lp.coeFn_zero, Pi.zero_apply] using this
  have h1 : (1 : ℂ) - (t : ℂ) * I ≠ 0 := by
    have h' := succ_add_im_ne_zero (-t) 0
    push_cast at h'
    simpa [sub_eq_add_neg] using h'
  have hw0 : wStar 0 = 1 := by
    change (1 : ℂ) / (((0 + 1 : ℕ) : ℂ)) = 1
    simp
  have hval : defVecOne t 0 = 1 / ((1 : ℂ) - (t : ℂ) * I) := by
    rw [defVecOne_apply, hw0, mul_one]
    norm_num
  rcases div_eq_zero_iff.mp (hval.symm.trans h0) with h10 | h10
  · exact one_ne_zero h10
  · exact h1 h10

private lemma inner_defVecOne_smul_sub (t : ℝ) (x : baseDiagOp.domain) :
    ⟪defVecOne t, conj ((t : ℂ) * I) • (x : WitnessSeq) - baseDiagOp x⟫_ℂ =
      -⟪wStar, baseDiagOp x⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have h1 : (conj ((t : ℂ) * I) • (x : WitnessSeq) - baseDiagOp x) n =
      -(((n + 1 : ℕ) : ℂ) + (t : ℂ) * I) * (x : WitnessSeq) n := by
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      baseDiagOp_apply_coord, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have h2 : (starRingEnd ℂ) (defVecOne t n) =
      ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + (t : ℂ) * I) * (starRingEnd ℂ) (wStar n) := by
    have hconj_den : (starRingEnd ℂ) (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) =
        ((n + 1 : ℕ) : ℂ) + (t : ℂ) * I := by
      rw [_root_.map_sub, _root_.map_mul, Complex.conj_natCast, Complex.conj_ofReal,
        Complex.conj_I]; ring
    rw [defVecOne_apply, _root_.map_mul, _root_.map_div₀, Complex.conj_natCast, hconj_den]
  simp only [RCLike.inner_apply, h1, h2, baseDiagOp_apply_coord]
  have hne := succ_add_im_ne_zero t n
  field_simp [hne]

private lemma defVecOne_span_deficiency (t : ℝ) :
    restrOneOp.deficiencySubspace ((t : ℂ) * I) = Submodule.span ℂ {defVecOne t} := by
  ext u
  rw [deficiencySubspace_eq_range_orthogonal restrOneOp_dense, Submodule.mem_orthogonal']
  constructor
  · intro hu
    have hw_mem : Memℓp (fun n : ℕ ↦ (1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n) 2 :=
      Memℓp.mono' (g := fun n ↦ ((1 + |t| : ℝ) : ℂ) * u n)
        (u.2.const_smul ((1 + |t| : ℝ) : ℂ)) fun n ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : 0 ≤ 1 + |t|)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
          calc ‖(1 : ℂ) - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)‖
              ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * I / ((n + 1 : ℕ) : ℂ)‖ := norm_sub_le _ _
            _ = 1 + |t| / ((n + 1 : ℕ) : ℝ) := by
                rw [norm_one, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_I, mul_one, Complex.norm_natCast]
            _ ≤ 1 + |t| := add_le_add_right (div_le_self (abs_nonneg t) hge) 1
    let w : WitnessSeq := ⟨fun n ↦ (1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n, hw_mem⟩
    have hmul_w : ∀ v : WitnessSeq,
        (fun n ↦ (((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) *
          ((1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * v n))) = ⇑v := fun v ↦ funext fun n ↦ by
      have hnum : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hdn : ((n + 1 : ℕ) : ℂ) - (t : ℂ) * I ≠ 0 := by
        have h := succ_add_im_ne_zero (-t) n; push_cast at h; simpa [sub_eq_add_neg] using h
      field_simp [hnum, hdn]
    have hw_orth : w ∈ (Submodule.span ℂ ({wStar} : Set WitnessSeq))ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      obtain ⟨x, hx⟩ := baseDiagOp_inv_exists v
      have hx0 : ⟪wStar, baseDiagOp x⟫_ℂ = 0 :=
        hx ▸ (Submodule.mem_orthogonal _ v).mp hv wStar (Submodule.subset_span rfl)
      let xr : restrOneOp.domain := ⟨(x : WitnessSeq), x.2, hx0⟩
      have h0 : ⟪u, conj ((t : ℂ) * I) • (x : WitnessSeq) - baseDiagOp x⟫_ℂ = 0 :=
        hu _ (LinearMap.mem_range.mpr ⟨xr, restrOneOp.smulSub_apply (conj ((t : ℂ) * I)) xr⟩)
      have hsub_u : ⟪u, conj ((t : ℂ) * I) • (x : WitnessSeq) - baseDiagOp x⟫_ℂ =
          -⟪w, baseDiagOp x⟫_ℂ := by
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
        refine tsum_congr fun n ↦ ?_
        have h1 : (conj ((t : ℂ) * I) • (x : WitnessSeq) - baseDiagOp x) n =
            -(((n + 1 : ℕ) : ℂ) + (t : ℂ) * I) * (x : WitnessSeq) n := by
          simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            baseDiagOp_apply_coord, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
        have hw_n : w n = (1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n := rfl
        have hconj_wn : (starRingEnd ℂ) (w n) =
            (1 + (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * (starRingEnd ℂ) (u n) := by
          rw [hw_n, _root_.map_mul, _root_.map_sub, _root_.map_one, _root_.map_div₀, _root_.map_mul,
            Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]; ring
        simp only [RCLike.inner_apply, h1, hconj_wn, baseDiagOp_apply_coord]
        have hnum : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hnum]
      rw [hsub_u, neg_eq_zero] at h0
      rw [← hx, ← inner_conj_symm, h0, _root_.map_zero]
    let _ := span_wStar_hasOrthogonalProjection
    rw [Submodule.orthogonal_orthogonal] at hw_orth
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_orth
    refine Submodule.mem_span_singleton.mpr ⟨c, lp.ext <| funext fun n ↦ ?_⟩
    have hcn : c * wStar n = w n := congrArg (fun f : WitnessSeq ↦ f n) hc
    have hcw := congrArg
      (fun z : ℂ ↦ ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * z) hcn
    dsimp only at hcw
    calc (c • defVecOne t) n
        = c * (((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * wStar n) := by
            rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, defVecOne_apply]
      _ = ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * (c * wStar n) := by ring
      _ = ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * w n := hcw
      _ = u n := by simpa [w] using congrFun (hmul_w u) n
  · intro hu y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, smulSub_apply]
    have hx' : restrOneOp x = baseDiagOp ⟨(x : WitnessSeq), x.2.1⟩ := rfl
    rw [hx', inner_defVecOne_smul_sub t ⟨(x : WitnessSeq), x.2.1⟩, x.2.2]
    simp

/-- Infinite-dimensional nontrivial `(1, 1)` lower-semibounded witness on `ℓ²(ℕ, ℂ)` with
a self-adjoint extension having at most one eigenvalue below `1`. -/
theorem exists_deficiencyIndex_one_one_l2 :
    ∃ (A B : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      Dense (A.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      A.IsFormalAdjoint A ∧
      A.IsClosed ∧
      A.HasLowerBound (1 : ℝ) ∧
      A.deficiencyIndexPlus = 1 ∧
      A.deficiencyIndexMinus = 1 ∧
      A ≤ B ∧
      IsSelfAdjoint B ∧
      ((Complex.ofReal ⁻¹' B.spectrum ∩ Set.Iio (1 : ℝ)).ncard ≤ 1) ∧
      ∀ (hd : Dense (A.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)))
        (hsym : A.IsFormalAdjoint A) (hbound : A.HasLowerBound (1 : ℝ))
        (hdef : A.deficiencyIndexPlus ≤ ((1 : ℕ) : Cardinal))
        (hle : A ≤ B) (hB : IsSelfAdjoint B),
        ∑ r ∈ (finite_spectrum_inter_Iio_of_hasLowerBound
            hd hsym hbound hdef hle hB).1.toFinset,
          Module.finrank ℂ (LinearMap.ker (B.smulSub (r : ℂ))) ≤ 1 := by
  have hplus_span : restrOneOp.deficiencyPlus = Submodule.span ℂ {defVecOne 1} := by
    rw [deficiencyPlus_def, ← (by simp : ((1 : ℝ) : ℂ) * I = I), defVecOne_span_deficiency 1]
  have hminus_span : restrOneOp.deficiencyMinus = Submodule.span ℂ {defVecOne (-1)} := by
    rw [deficiencyMinus_def, ← (by simp : ((-1 : ℝ) : ℂ) * I = -I), defVecOne_span_deficiency (-1)]
  have hp_rank : restrOneOp.deficiencyIndexPlus = 1 := by
    have _ : FiniteDimensional ℂ restrOneOp.deficiencyPlus := by
      rw [hplus_span]; exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    rw [deficiencyIndexPlus_eq_finrank, hplus_span,
      finrank_span_singleton (defVecOne_ne_zero 1)]
    simp
  have hm_rank : restrOneOp.deficiencyIndexMinus = 1 := by
    have _ : FiniteDimensional ℂ restrOneOp.deficiencyMinus := by
      rw [hminus_span]; exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    rw [deficiencyIndexMinus_eq_finrank, hminus_span,
      finrank_span_singleton (defVecOne_ne_zero (-1))]
    simp
  have hle1 : restrOneOp.deficiencyIndexPlus ≤ ((1 : ℕ) : Cardinal) := by
    rw [hp_rank]; norm_num
  have hfin := finite_spectrum_inter_Iio_of_hasLowerBound
    restrOneOp_dense restrOneOp_isFormalAdjoint restrOneOp_hasLowerBound hle1 restrOneOp_le
    baseDiagOp_isSelfAdjoint
  exact ⟨restrOneOp, baseDiagOp, restrOneOp_dense, restrOneOp_isFormalAdjoint, restrOneOp_isClosed,
    restrOneOp_hasLowerBound, hp_rank, hm_rank, restrOneOp_le, baseDiagOp_isSelfAdjoint, hfin.2,
    fun hd hsym hbound hdef hle hB ↦
      (sum_finrank_ker_smulSub_le_of_hasLowerBound hd hsym hbound hdef hle hB).2⟩

end Witness

end LinearPMap

end
