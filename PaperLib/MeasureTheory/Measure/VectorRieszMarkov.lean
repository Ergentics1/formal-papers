module

public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import PaperLib.Topology.ContinuousMap.Cocompact.Density
public import PaperLib.Topology.ContinuousMap.LatticeIsomorphism.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Analysis.Normed.Module.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.WeakDual.Metric
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Vector Riesz–Markov–Kakutani Representation and Weak-* Sequential Compactness

Develops the vector-valued Riesz–Markov–Kakutani representation theorem identifying the continuous
dual of $C_0(X, E)$ with the total-variation Banach space $\mathcal{M}_{\mathrm{bv}}(X, E)$
of bounded-variation Borel vector measures, together with Banach–Alaoglu weak-$*$ sequential
compactness, weak-$*$ lower semicontinuity of total variation, extremal Dirac support/alignment,
and concrete non-vacuity and sharpness witnesses on $(0, 1) \times \mathbb{R}^2$.

## Main declarations

- `CompactlySupportedContinuousMap.instSeminormedAddCommGroup`,
  `CompactlySupportedContinuousMap.instNormedAddCommGroup`,
  `CompactlySupportedContinuousMap.instNormedSpace`, `CompactlySupportedContinuousMap.toC0`,
  `CompactlySupportedContinuousMap.denseRange_toC0` (reusing
  `ZeroAtInftyContinuousMap.instSeparableSpace` from `LatticeIsomorphism.Basic`)
- `MeasureTheory.VectorMeasure.bvDirac`,
  `MeasureTheory.VectorMeasure.norm_finset_sum_bvDirac_eq_sum_image`,
  `MeasureTheory.VectorMeasure.norm_finset_sum_bvDirac`
- `MeasureTheory.VectorMeasure.toC0Dual`, `MeasureTheory.VectorMeasure.norm_toC0Dual`,
  `MeasureTheory.VectorMeasure.toC0Dual_surjective`,
  `MeasureTheory.VectorMeasure.vectorRieszMarkovEquiv`
- `MeasureTheory.VectorMeasure.TendstoWeakStarFilter`,
  `MeasureTheory.VectorMeasure.TendstoWeakStar`,
  `MeasureTheory.VectorMeasure.norm_le_liminf_of_tendstoWeakStar`,
  `MeasureTheory.VectorMeasure.exists_subseq_tendstoWeakStar_of_bounded`
- `MeasureTheory.VectorMeasure.eq_sum_bvDirac_of_toC0Dual_eq_norm`
- `MeasureTheory.VectorMeasure.exists_bvDirac_sum_extremal_witness_Ioo`,
  `MeasureTheory.VectorMeasure.tendstoWeakStar_bvDirac_inv_add_two_zero_Ioo`
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported ZeroAtInfty
  InnerProductSpace

/-! ### 1. Sup-norm embedding of `C_c(X, E)` and separability of `C₀(X, E)` -/

namespace CompactlySupportedContinuousMap

section NormedSpace

variable {X E : Type*} [TopologicalSpace X]

/-- Seminormed additive commutative group structure on `C_c(X, E)` induced by `C₀(X, E)`. -/
noncomputable scoped instance instSeminormedAddCommGroup [SeminormedAddCommGroup E] :
    SeminormedAddCommGroup C_c(X, E) :=
  SeminormedAddCommGroup.induced _ _
    (⟨⟨toZeroAtInfty, toZeroAtInfty_zero⟩, toZeroAtInfty_add⟩ : C_c(X, E) →+ C₀(X, E))

/-- Normed additive commutative group structure on `C_c(X, E)` induced by `C₀(X, E)`. -/
noncomputable scoped instance instNormedAddCommGroup [NormedAddCommGroup E] :
    NormedAddCommGroup C_c(X, E) :=
  NormedAddCommGroup.induced _ _
    (⟨⟨toZeroAtInfty, toZeroAtInfty_zero⟩, toZeroAtInfty_add⟩ : C_c(X, E) →+ C₀(X, E))
    toZeroAtInfty_injective

/-- Normed space structure on `C_c(X, E)` over any normed field `𝕜` acting on `E`. -/
noncomputable scoped instance instNormedSpace [SeminormedAddCommGroup E] {𝕜 : Type*}
    [NormedField 𝕜] [NormedSpace 𝕜 E] : NormedSpace 𝕜 C_c(X, E) where
  norm_smul_le c f := by
    change ‖(c • f).toZeroAtInfty‖ ≤ ‖c‖ * ‖f.toZeroAtInfty‖
    rw [toZeroAtInfty_smul]; exact norm_smul_le c f.toZeroAtInfty

section ToC0

open scoped CompactlySupportedContinuousMap

/-- The uniform norm of `f.toZeroAtInfty` equals the norm of `f` in `C_c(X, E)`. -/
@[scoped simp] theorem norm_toZeroAtInfty [SeminormedAddCommGroup E] (f : C_c(X, E)) :
    ‖f.toZeroAtInfty‖ = ‖f‖ := by rfl

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical linear isometric embedding `C_c(X, E) →ₗᵢ[ℝ] C₀(X, E)`. -/
noncomputable def toC0 : C_c(X, E) →ₗᵢ[ℝ] C₀(X, E) where
  toFun := toZeroAtInfty
  map_add' := toZeroAtInfty_add
  map_smul' := toZeroAtInfty_smul
  norm_map' _ := rfl

/-- Definitional expansion of `CompactlySupportedContinuousMap.toC0`. -/
theorem toC0_def : (toC0 : C_c(X, E) → C₀(X, E)) = toZeroAtInfty := by rfl

/-- Applying `toC0` equals `toZeroAtInfty`. -/
theorem toC0_eq_toZeroAtInfty (f : C_c(X, E)) : toC0 f = f.toZeroAtInfty := by rfl

/-- Pointwise evaluation of `toC0 f`. -/
@[simp, grind =] theorem toC0_apply (f : C_c(X, E)) (x : X) : toC0 f x = f x :=
  toZeroAtInfty_apply f x

/-- On a locally compact regular space `X`, `C_c(X, E)` embeds with dense range in `C₀(X, E)`. -/
theorem denseRange_toC0 [LocallyCompactSpace X] [RegularSpace X] :
    DenseRange (toC0 : C_c(X, E) → C₀(X, E)) := denseRange_toZeroAtInfty

end ToC0

end NormedSpace

end CompactlySupportedContinuousMap

private noncomputable def smulVecC0 {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : C₀(X, ℝ) →L[ℝ] C₀(X, E) :=
  ZeroAtInftyContinuousMap.compLeft ((ContinuousLinearMap.id ℝ ℝ).smulRight v)
    ⟨‖v‖, fun r ↦ by simp [norm_smul, mul_comm]⟩

private lemma smulVecC0_apply {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (g : C₀(X, ℝ)) (x : X) :
    smulVecC0 v g x = g x • v := by rw [smulVecC0, ZeroAtInftyContinuousMap.compLeft_apply]; rfl

private noncomputable def coordCc {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) (f : C_c(X, E)) : C_c(X, ℝ) where
  toFun x := ⟪f x, v⟫_ℝ
  continuous_toFun := (map_continuous f).inner continuous_const
  hasCompactSupport' := f.hasCompactSupport.comp_left (g := fun y ↦ ⟪y, v⟫_ℝ) (inner_zero_left v)

/-! ### 2. Bounded-variation Dirac measures and exact finite-sum total variation -/

namespace MeasureTheory.VectorMeasure

section BVDirac

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

private lemma dirac_add (x : X) (v w : E) :
    VectorMeasure.dirac x (v + w) = VectorMeasure.dirac x v + VectorMeasure.dirac x w := by
  ext s hs; by_cases hx : x ∈ s <;> simp [hs, hx]

variable [NormedSpace ℝ E]

private lemma dirac_smul (x : X) (c : ℝ) (v : E) :
    VectorMeasure.dirac x (c • v) = c • VectorMeasure.dirac x v := by
  ext s hs; by_cases hx : x ∈ s <;> simp [hs, hx]

/-- The Dirac vector measure at `x` with mass `v`, bundled in `boundedVariationSubmodule X E`. -/
noncomputable def bvDirac (x : X) (v : E) : boundedVariationSubmodule X E :=
  ⟨VectorMeasure.dirac x v, mem_boundedVariationSubmodule.mpr inferInstance⟩

/-- Definitional expansion of `bvDirac`. -/
theorem bvDirac_def (x : X) (v : E) :
    bvDirac x v = ⟨VectorMeasure.dirac x v, mem_boundedVariationSubmodule.mpr inferInstance⟩ := by
  rfl

/-- Underlying `VectorMeasure X E` coercion of `bvDirac x v`. -/
@[simp, grind =] theorem coe_bvDirac (x : X) (v : E) :
    ((bvDirac x v : boundedVariationSubmodule X E) : VectorMeasure X E) =
      VectorMeasure.dirac x v := by rfl

/-- The total-variation norm of `bvDirac x v` equals `‖v‖`. -/
@[simp] theorem norm_bvDirac (x : X) (v : E) : ‖bvDirac x v‖ = ‖v‖ := by
  rw [boundedVariationSubmodule.norm_def, coe_bvDirac, variation_dirac, measureReal_def,
    _root_.smul_apply, Measure.dirac_apply_of_mem (mem_univ x), smul_eq_mul, mul_one, toReal_eNorm]

/-- A Dirac mass of vector `0` is the zero element of `boundedVariationSubmodule X E`. -/
@[simp] theorem bvDirac_zero (x : X) : bvDirac x (0 : E) = 0 :=
  Subtype.ext VectorMeasure.dirac_zero

/-- Additivity of `bvDirac x` in the vector mass. -/
theorem bvDirac_add (x : X) (v w : E) : bvDirac x (v + w) = bvDirac x v + bvDirac x w :=
  Subtype.ext (dirac_add x v w)

/-- Real scalar homogeneity of `bvDirac x` in the vector mass. -/
theorem bvDirac_smul (x : X) (c : ℝ) (v : E) : bvDirac x (c • v) = c • bvDirac x v :=
  Subtype.ext (dirac_smul x c v)

private lemma bvDirac_finset_sum {ι : Type*} (x : X) (s : Finset ι) (v : ι → E) :
    bvDirac x (∑ i ∈ s, v i) = ∑ i ∈ s, bvDirac x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, bvDirac_add, ih]

private lemma norm_finset_sum_bvDirac_finset [MeasurableSingletonClass X]
    (S : Finset X) (w : X → E) : ‖∑ x ∈ S, bvDirac x (w x)‖ = ∑ x ∈ S, ‖w x‖ := by
  classical
  refine le_antisymm
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ ↦ norm_bvDirac x (w x))) ?_
  let μ : boundedVariationSubmodule X E := ∑ x ∈ S, bvDirac x (w x)
  let P : Finset (Set X) := S.image (fun x ↦ ({x} : Set X))
  have hP_disj : (P : Set (Set X)).PairwiseDisjoint id := fun A hA B hB hAB ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hB
    exact disjoint_singleton.mpr fun hxy ↦ hAB (congrArg singleton hxy)
  have h_eval : ∀ x ∈ S, ((μ : VectorMeasure X E) {x}) = w x := fun x hx ↦ by
    simp only [μ, Submodule.coe_sum, coe_bvDirac, FunLike.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single x]
    · exact dirac_apply_of_mem (measurableSet_singleton x) (mem_singleton x)
    · exact fun y _ hyx ↦ dirac_apply_of_notMem fun h ↦ hyx (mem_singleton_iff.mp h)
    · exact fun hnot ↦ (hnot hx).elim
  have h_sum_enorm : ∑ x ∈ S, ‖w x‖ₑ = ∑ p ∈ P, ‖(μ : VectorMeasure X E) p‖ₑ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ singleton_injective h)]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [h_eval x hx]
  have h_le_enorm : ∑ x ∈ S, ‖w x‖ₑ ≤ ‖μ‖ₑ := by
    rw [h_sum_enorm, boundedVariationSubmodule.enorm_eq]
    exact le_variation (μ : VectorMeasure X E) MeasurableSet.univ (fun _ _ ↦ subset_univ _) hP_disj
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg μ), ofReal_norm,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simpa only [ofReal_norm] using h_le_enorm

/-- Exact total-variation norm of any finite sum of Dirac measures, obtained by summing the vector
masses over each distinct support point in `s.image t`. -/
theorem norm_finset_sum_bvDirac_eq_sum_image [MeasurableSingletonClass X] [DecidableEq X]
    {ι : Type*} (s : Finset ι) (t : ι → X) (v : ι → E) :
    ‖∑ i ∈ s, bvDirac (t i) (v i)‖ = ∑ x ∈ s.image t, ‖∑ i ∈ s with t i = x, v i‖ := by
  have h_eq : ∑ i ∈ s, bvDirac (t i) (v i) =
      ∑ x ∈ s.image t, bvDirac x (∑ i ∈ s with t i = x, v i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (f := fun i ↦ bvDirac (t i) (v i))
      (g := t) (s := s) (t := s.image t) (fun i hi ↦ Finset.mem_image_of_mem t hi)]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [bvDirac_finset_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [h_eq, norm_finset_sum_bvDirac_finset]

/-- Exact total-variation norm of a finite sum of Dirac measures at distinct points `t i`. -/
theorem norm_finset_sum_bvDirac [MeasurableSingletonClass X]
    {ι : Type*} {s : Finset ι} {t : ι → X} (ht : Set.InjOn t (s : Set ι)) (v : ι → E) :
    ‖∑ i ∈ s, bvDirac (t i) (v i)‖ = ∑ i ∈ s, ‖v i‖ := by
  classical
  rw [norm_finset_sum_bvDirac_eq_sum_image, Finset.sum_image (fun i hi j hj hij ↦ ht hi hj hij)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h_filt : s.filter (fun j ↦ t j = t i) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hj, htj⟩ ↦ ht hj hi htj, fun hji ↦ ⟨hji ▸ hi, congrArg t hji⟩⟩
  rw [h_filt, Finset.sum_singleton]

end BVDirac

/-! ### 3. Vector Riesz–Markov–Kakutani representation -/

section RieszMarkovIsometry

private lemma exists_pairwiseDisjoint_isOpen_of_isCompact {X ι : Type*} [TopologicalSpace X]
    [T2Space X] (I : Finset ι) (K : ι → Set X) (hKc : ∀ i ∈ I, IsCompact (K i))
    (hKd : (I : Set ι).PairwiseDisjoint K) :
    ∃ V : ι → Set X, (∀ i ∈ I, IsOpen (V i) ∧ K i ⊆ V i) ∧ (I : Set ι).PairwiseDisjoint V := by
  classical
  have h_sep : ∀ i j : ι, ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧
      (i ∈ I ∧ j ∈ I ∧ i ≠ j → K i ⊆ A ∧ K j ⊆ B ∧ Disjoint A B) := fun i j ↦ by
    by_cases h : i ∈ I ∧ j ∈ I ∧ i ≠ j
    · obtain ⟨A, B, hAo, hBo, hKA, hKB, hAB⟩ := by
        simpa only [SeparatedNhds] using
          SeparatedNhds.of_isCompact_isCompact (hKc i h.1) (hKc j h.2.1) (hKd h.1 h.2.1 h.2.2)
      exact ⟨A, B, hAo, hBo, fun _ ↦ ⟨hKA, hKB, hAB⟩⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun h' ↦ (h h').elim⟩
  choose A B hAo hBo hAB using h_sep
  refine ⟨fun i ↦ (⋂ j ∈ I.erase i, A i j) ∩ (⋂ j ∈ I.erase i, B j i), fun i hi ↦
    ⟨(isOpen_biInter_finset fun j _ ↦ hAo i j).inter (isOpen_biInter_finset fun j _ ↦ hBo j i),
      subset_inter (subset_iInter₂ fun j hj ↦
        (hAB i j ⟨hi, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm⟩).1)
        (subset_iInter₂ fun j hj ↦
          (hAB j i ⟨Finset.mem_of_mem_erase hj, hi, Finset.ne_of_mem_erase hj⟩).2.1)⟩,
    fun i hi j hj hij ↦ (hAB i j ⟨hi, hj, hij⟩).2.2.mono
      (inter_subset_left.trans (biInter_subset_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)))
      (inter_subset_right.trans (biInter_subset_of_mem (Finset.mem_erase.mpr ⟨hij, hi⟩)))⟩

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [T2Space X] [LocallyCompactSpace X] in
private lemma integrable_c0_variation (μ : boundedVariationSubmodule X E) (φ : C₀(X, E)) :
    (μ : VectorMeasure X E).Integrable φ :=
  Integrable.of_bound (map_continuous φ).aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x)

private noncomputable def toC0DualLinearMap (μ : boundedVariationSubmodule X E) :
    StrongDual ℝ C₀(X, E) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); (μ : VectorMeasure X E)]
      map_add' := fun φ ψ ↦ by
        simpa only [FunLike.coe_add, Pi.add_apply] using
          VectorMeasure.integral_fun_add (integrable_c0_variation μ φ)
            (integrable_c0_variation μ ψ)
      map_smul' := fun c φ ↦ by
        simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] using
          VectorMeasure.integral_fun_smul (μ : VectorMeasure X E) (innerSL ℝ (E := E)) c φ }
    ‖μ‖
    fun φ ↦ by
      have h_bd := norm_integral_le_of_norm_le_const (μ := (μ : VectorMeasure X E))
        (B := innerSL ℝ (E := E)) (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x)
      rw [← boundedVariationSubmodule.norm_def μ] at h_bd
      exact h_bd.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg φ)
        (norm_innerSL_le ℝ)) (norm_nonneg μ)).trans_eq (mul_comm _ _))

omit [T2Space X] [LocallyCompactSpace X] in
private lemma norm_toC0DualLinearMap_le (μ : boundedVariationSubmodule X E) :
    ‖toC0DualLinearMap μ‖ ≤ ‖μ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg μ) _

private lemma norm_le_norm_toC0DualLinearMap (μ : boundedVariationSubmodule X E) :
    ‖μ‖ ≤ ‖toC0DualLinearMap μ‖ := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let m : VectorMeasure X E := (μ : VectorMeasure X E)
  let ν : Measure X := m.variation
  have hν_reg : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  let ε₀ : ℝ≥0 := (ε / 4).toNNReal
  have hε₀ : 0 < ε₀ := Real.toNNReal_pos.mpr (by linarith)
  obtain ⟨P, -, hP_disj, hP_meas, hP_sum⟩ :=
    exists_variation_le_add m MeasurableSet.univ hε₀ (measure_ne_top ν Set.univ)
  let η : ℝ := ε / (8 * ((P.card : ℝ) + 1))
  have hη : 0 < η := by positivity
  let ηₑ : ℝ≥0∞ := ENNReal.ofReal η
  have hηₑ : ηₑ ≠ 0 := (ENNReal.ofReal_pos.mpr hη).ne'
  choose K hKp hKc hKν using fun p : P ↦
    (hP_meas p.1 p.2).exists_isCompact_sdiff_lt (measure_ne_top ν p.1) hηₑ
  obtain ⟨V, hV_open_sub, hV_disj⟩ := exists_pairwiseDisjoint_isOpen_of_isCompact P.attach K
    (fun p _ ↦ hKc p) fun p _ q _ hpq ↦
      (hP_disj p.2 q.2 (Subtype.coe_ne_coe.mpr hpq)).mono (hKp p) (hKp q)
  choose O hKO hOo hOν using fun p : P ↦ (hKc p).exists_isOpen_lt_add (μ := ν) hηₑ
  let U : P → Set X := fun p ↦ V p ∩ O p
  have hU_open : ∀ p : P, IsOpen (U p) := fun p ↦
    (hV_open_sub p (Finset.mem_attach _ p)).1.inter (hOo p)
  have hKU : ∀ p : P, K p ⊆ U p := fun p ↦
    subset_inter (hV_open_sub p (Finset.mem_attach _ p)).2 (hKO p)
  have hU_disj : (P.attach : Set P).PairwiseDisjoint U := fun p hp q hq hpq ↦
    (hV_disj hp hq hpq).mono inter_subset_left inter_subset_left
  have hU_sdiff : ∀ p : P, ν (U p \ K p) < ηₑ := fun p ↦
    (measure_mono (sdiff_subset_sdiff_left inter_subset_right)).trans_lt
      (measure_sdiff_lt_of_lt_add (hKc p).isClosed.nullMeasurableSet (hKO p)
        (hKc p).measure_lt_top.ne (hOν p))
  choose χ hχK hχ_supp hχ_Icc using fun p : P ↦
    ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen (hKc p) (hU_open p) (hKU p)
  let u : P → E := fun p ↦ if m p.1 = 0 then 0 else ‖m p.1‖⁻¹ • m p.1
  have hu_norm : ∀ p : P, ‖u p‖ ≤ 1 := fun p ↦ by
    by_cases h0 : m p.1 = 0 <;> simp [u, h0, norm_smul]
  have hu_inner : ∀ p : P, ⟪u p, m p.1⟫_ℝ = ‖m p.1‖ := fun p ↦ by
    by_cases h0 : m p.1 = 0
    · simp [u, h0]
    · dsimp only [u]; rw [ite_eq_right (fun h ↦ (h0 h).elim), inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]; field_simp [norm_ne_zero_iff.mpr h0]
  let φ : C₀(X, E) := ∑ p ∈ P.attach, smulVecC0 (u p) (χ p)
  have hφ_norm : ‖φ‖ ≤ 1 := (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun x ↦ by
    by_cases hex : ∃ p : P, x ∈ U p
    · obtain ⟨p₀, hp₀⟩ := hex
      have hφx : φ x = χ p₀ x • u p₀ := by
        simp only [φ, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, smulVecC0_apply]
        rw [Finset.sum_eq_single p₀]
        · exact fun q _ hqp₀ ↦ by
            have hq_not : x ∉ U q := Disjoint.notMem_of_mem_right
              (hU_disj (Finset.mem_attach _ q) (Finset.mem_attach _ p₀) hqp₀) hp₀
            rw [Function.notMem_support.mp fun hm ↦ hq_not (hχ_supp q hm), zero_smul]
        · exact fun hnot ↦ (hnot (Finset.mem_attach _ p₀)).elim
      rw [hφx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_Icc p₀ x).1]
      exact (mul_le_mul (hχ_Icc p₀ x).2 (hu_norm p₀) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    · push Not at hex
      have hφx : φ x = 0 := by
        simp only [φ, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, smulVecC0_apply]
        exact Finset.sum_eq_zero fun q _ ↦ by
          rw [Function.notMem_support.mp fun hm ↦ hex q (hχ_supp q hm), zero_smul]
      rw [hφx, norm_zero]; exact zero_le_one
  have h_term : ∀ p : P, ‖m p.1‖ - 2 * η ≤ toC0DualLinearMap μ (smulVecC0 (u p) (χ p)) :=
      fun p ↦ by
    have hKm : MeasurableSet (K p) := (hKc p).isClosed.measurableSet
    have hUm : MeasurableSet (U p) := (hU_open p).measurableSet
    have h_eq_U : toC0DualLinearMap μ (smulVecC0 (u p) (χ p)) =
        ∫ᵛ x in U p, smulVecC0 (u p) (χ p) x ∂[innerSL ℝ (E := E); m] := by
      change ∫ᵛ x, smulVecC0 (u p) (χ p) x ∂[innerSL ℝ (E := E); m] = _
      exact (VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hUm fun x hxU ↦ by
        rw [smulVecC0_apply, Function.notMem_support.mp fun hm ↦ hxU (hχ_supp p hm),
          zero_smul]).symm
    have h_on_K :
        ∫ᵛ x in K p, smulVecC0 (u p) (χ p) x ∂[innerSL ℝ (E := E); m] = ⟪u p, m (K p)⟫_ℝ := by
      rw [VectorMeasure.setIntegral_congr_fun (g := fun _ ↦ u p) fun x hx ↦ by
        rw [smulVecC0_apply, hχK p hx, Pi.one_apply, one_smul], VectorMeasure.setIntegral_const]
      rfl
    have h_split : ∫ᵛ x in U p, smulVecC0 (u p) (χ p) x ∂[innerSL ℝ (E := E); m] =
        ⟪u p, m (K p)⟫_ℝ +
          ∫ᵛ x in U p \ K p, smulVecC0 (u p) (χ p) x ∂[innerSL ℝ (E := E); m] := by
      rw [VectorMeasure.setIntegral_sdiff hUm hKm
        (integrable_c0_variation μ (smulVecC0 (u p) (χ p))).integrableOn (hKU p)]
      dsimp only [m] at h_on_K ⊢; rw [h_on_K]; ring
    have h_err1 :
        ‖∫ᵛ x in U p \ K p, smulVecC0 (u p) (χ p) x ∂[innerSL ℝ (E := E); m]‖ ≤ η := by
      have h_le := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := m)
        (B := innerSL ℝ (E := E)) (s := U p \ K p) (f := smulVecC0 (u p) (χ p)) (C := 1)
        fun x _ ↦ by
          rw [smulVecC0_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_Icc p x).1]
          exact (mul_le_mul (hχ_Icc p x).2 (hu_norm p) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
      have h_nu : ν.real (U p \ K p) ≤ η := by
        rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hη.le (hU_sdiff p).le
      exact h_le.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_one
        (norm_innerSL_le ℝ)) measureReal_nonneg).trans (by simpa using h_nu))
    have h_err2 : ‖m p.1‖ - ⟪u p, m (K p)⟫_ℝ ≤ η := by
      rw [← hu_inner p, ← inner_sub_right, ← VectorMeasure.of_sdiff hKm (hP_meas p.1 p.2) (hKp p)]
      have h_nu : ν.real (p.1 \ K p) ≤ η := by
        rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hη.le (hKν p).le
      exact (real_inner_le_norm _ _).trans ((mul_le_mul (hu_norm p)
        (VectorMeasure.norm_measure_le_variation (measure_ne_top ν _)) (norm_nonneg _)
        zero_le_one).trans (by simpa using h_nu))
    rw [h_eq_U, h_split]
    linarith [(abs_le.mp (Real.norm_eq_abs _ ▸ h_err1)).1]
  have h_sum_real : ‖μ‖ ≤ (∑ p ∈ P.attach, ‖m p.1‖) + ε / 4 := by
    have h_toReal : (ν Set.univ).toReal ≤ (∑ p ∈ P, ‖m p‖ₑ + (ε₀ : ℝ≥0∞)).toReal :=
      ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr (fun _ _ ↦ eNorm_lt_top),
        ENNReal.coe_lt_top⟩).ne hP_sum
    rw [ENNReal.toReal_add (ENNReal.sum_lt_top.mpr (fun _ _ ↦ eNorm_lt_top)).ne ENNReal.coe_ne_top,
      ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top), ENNReal.coe_toReal,
      Real.coe_toNNReal (ε / 4) (by positivity)] at h_toReal
    rw [boundedVariationSubmodule.norm_def, measureReal_def, Finset.sum_attach P (fun p ↦ ‖m p‖)]
    simpa only [toReal_eNorm] using h_toReal
  have h_dual_ge : (∑ p ∈ P.attach, ‖m p.1‖) - ε / 4 ≤ toC0DualLinearMap μ φ := by
    have h_sum_ge : ∑ p ∈ P.attach, (‖m p.1‖ - 2 * η) ≤
        ∑ p ∈ P.attach, toC0DualLinearMap μ (smulVecC0 (u p) (χ p)) :=
      Finset.sum_le_sum fun p _ ↦ h_term p
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
      ← _root_.map_sum] at h_sum_ge
    have h_err_bd : (P.card : ℝ) * (2 * η) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
        (by dsimp only [η]; field_simp; ring)
    linarith
  have h_dual_le : toC0DualLinearMap μ φ ≤ ‖toC0DualLinearMap μ‖ :=
    (le_abs_self _).trans ((toC0DualLinearMap μ).le_opNorm φ |>.trans
      (mul_le_of_le_one_right (norm_nonneg _) hφ_norm))
  linarith

/-- Canonical isometric dual pairing `μ ↦ (φ ↦ ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); μ])` from
`boundedVariationSubmodule X E` into `StrongDual ℝ C₀(X, E)`. -/
noncomputable def toC0Dual : boundedVariationSubmodule X E →ₗᵢ[ℝ] StrongDual ℝ C₀(X, E) where
  toFun := toC0DualLinearMap
  map_add' μ₁ μ₂ := by
    ext φ
    change ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); ((μ₁ + μ₂ : boundedVariationSubmodule X E) :
        VectorMeasure X E)] =
      ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); (μ₁ : VectorMeasure X E)] +
        ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); (μ₂ : VectorMeasure X E)]
    rw [Submodule.coe_add, VectorMeasure.integral_add_vectorMeasure
      (integrable_c0_variation μ₁ φ) (integrable_c0_variation μ₂ φ)]
  map_smul' c μ := by
    ext φ
    change ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); ((c • μ : boundedVariationSubmodule X E) :
        VectorMeasure X E)] =
      c * ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); (μ : VectorMeasure X E)]
    rw [Submodule.coe_smul, VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
  norm_map' μ := le_antisymm (norm_toC0DualLinearMap_le μ) (norm_le_norm_toC0DualLinearMap μ)

/-- Evaluation formula for `toC0Dual μ` on `φ : C₀(X, E)`. -/
theorem toC0Dual_apply (μ : boundedVariationSubmodule X E) (φ : C₀(X, E)) :
    toC0Dual μ φ = ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); (μ : VectorMeasure X E)] := by rfl

/-- Evaluation of `toC0Dual (bvDirac x v)` on `φ : C₀(X, E)` equals `⟪φ x, v⟫_ℝ`. -/
@[simp] theorem toC0Dual_bvDirac_apply (x : X) (v : E) (φ : C₀(X, E)) :
    toC0Dual (bvDirac x v) φ = ⟪φ x, v⟫_ℝ := by
  rw [toC0Dual_apply, coe_bvDirac,
    VectorMeasure.integral_dirac' (map_continuous φ).stronglyMeasurable, innerSL_apply_apply]

/-- `toC0Dual` maps `0` to `0`. -/
theorem toC0Dual_zero : toC0Dual (0 : boundedVariationSubmodule X E) = 0 := _root_.map_zero toC0Dual

/-- `toC0Dual` preserves addition. -/
theorem toC0Dual_add (μ ν : boundedVariationSubmodule X E) :
    toC0Dual (μ + ν) = toC0Dual μ + toC0Dual ν := _root_.map_add toC0Dual μ ν

/-- `toC0Dual` preserves subtraction. -/
theorem toC0Dual_sub (μ ν : boundedVariationSubmodule X E) :
    toC0Dual (μ - ν) = toC0Dual μ - toC0Dual ν := _root_.map_sub toC0Dual μ ν

/-- `toC0Dual` preserves negation. -/
theorem toC0Dual_neg (μ : boundedVariationSubmodule X E) :
    toC0Dual (-μ) = -toC0Dual μ := _root_.map_neg toC0Dual μ

/-- `toC0Dual` preserves real scalar multiplication. -/
theorem toC0Dual_smul (c : ℝ) (μ : boundedVariationSubmodule X E) :
    toC0Dual (c • μ) = c • toC0Dual μ := _root_.map_smul toC0Dual c μ

/-- `toC0Dual` preserves finite sums. -/
theorem toC0Dual_sum {ι : Type*} (s : Finset ι) (μ : ι → boundedVariationSubmodule X E) :
    toC0Dual (∑ i ∈ s, μ i) = ∑ i ∈ s, toC0Dual (μ i) := _root_.map_sum toC0Dual μ s

/-- `toC0Dual` is an exact norm isometry: `‖toC0Dual μ‖ = ‖μ‖`. -/
theorem norm_toC0Dual (μ : boundedVariationSubmodule X E) : ‖toC0Dual μ‖ = ‖μ‖ :=
  toC0Dual.norm_map μ

end RieszMarkovIsometry

section RieszMarkovSurjective

open scoped CompactlySupportedContinuousMap

private lemma rieszMeasure_univ_le_of_bound {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {C : ℝ} {P : C_c(X, ℝ) →ₚ[ℝ] ℝ}
    (hP : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → P f ≤ C) :
    IsFiniteMeasure (RealRMK.rieszMeasure P) := ⟨by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hχ : ∀ j : ℕ, ∃ χ : C_c(X, ℝ),
      (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ ∀ x ∈ K j, χ x = 1 := fun j ↦ by
    obtain ⟨g, hg1, hg2, _, hg4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (K.isCompact j) isOpen_univ (subset_univ (K j))
    exact ⟨⟨g, hasCompactSupport_def.mpr hg2⟩, fun x ↦ (hg4 x).1, fun x ↦ (hg4 x).2, hg1⟩
  choose χ hχ_nn hχ_le hχ_one using hχ
  have hK_le : ∀ j : ℕ, RealRMK.rieszMeasure P (K j) ≤ ENNReal.ofReal C := fun j ↦
    (RealRMK.rieszMeasure_le_of_eq_one P (hχ_nn j) (K.isCompact j) (hχ_one j)).trans
      (ENNReal.ofReal_le_ofReal (hP (χ j) (hχ_nn j) (hχ_le j)))
  have hlim : Tendsto (fun j ↦ RealRMK.rieszMeasure P (K j)) atTop
      (𝓝 (RealRMK.rieszMeasure P (⋃ j, K j))) :=
    tendsto_measure_iUnion_atTop (fun _ _ h ↦ K.subset h)
  rw [K.iUnion_eq] at hlim
  exact (le_of_tendsto' hlim hK_le).trans_lt ENNReal.ofReal_lt_top⟩

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Surjectivity of the vector Riesz pairing**: every `Φ ∈ StrongDual ℝ C₀(X, E)` is represented
by some `μ ∈ boundedVariationSubmodule X E` via `toC0Dual μ = Φ`. -/
theorem toC0Dual_surjective : Function.Surjective (toC0Dual (X := X) (E := E)) := by
  classical
  intro Φ
  let d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let Λ : Fin d → C_c(X, ℝ) →ₗ[ℝ] ℝ := fun i ↦
    { toFun := fun f ↦ Φ (smulVecC0 (b i) f.toC0)
      map_add' := fun f g ↦ by rw [_root_.map_add, _root_.map_add, _root_.map_add]
      map_smul' := fun c f ↦ by simp only [_root_.map_smul, RingHom.id_apply] }
  have hΛ_bound : ∀ (i : Fin d) (g : C_c(X, ℝ)), |Λ i g| ≤ ‖Φ‖ * ‖g.toC0‖ := fun i g ↦ by
    have hsmul_norm : ‖smulVecC0 (b i) g.toC0‖ ≤ ‖g.toC0‖ :=
      (ZeroAtInftyContinuousMap.norm_le (norm_nonneg g.toC0)).mpr fun x ↦ by
        rw [smulVecC0_apply, norm_smul, b.orthonormal.1 i, mul_one]
        exact g.toC0.norm_coe_le_norm x
    exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hsmul_norm (norm_nonneg Φ))
  have hΛ_bdd : ∀ (i : Fin d) (f : C_c(X, ℝ)), BddAbove (Λ i '' Icc 0 f) := fun i f ↦ by
    refine ⟨‖Φ‖ * ‖f.toC0‖, ?_⟩
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    have hg_norm : ‖g.toC0‖ ≤ ‖f.toC0‖ :=
      (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f.toC0)).mpr fun x ↦ by
        rw [CompactlySupportedContinuousMap.toC0_apply, Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
        exact (hgf x).trans ((le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using f.toC0.norm_coe_le_norm x))
    exact (le_abs_self _).trans ((hΛ_bound i g).trans
      (mul_le_mul_of_nonneg_left hg_norm (norm_nonneg Φ)))
  let μ₁ : Fin d → Measure X := fun i ↦
    RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (Λ i) (hΛ_bdd i))
  let μ₂ : Fin d → Measure X := fun i ↦
    RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (Λ i) (hΛ_bdd i))
  have h_norm_le1 : ∀ {f g : C_c(X, ℝ)}, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ f x) →
      (∀ x, f x ≤ 1) → ‖g.toC0‖ ≤ 1 := fun hg0 hgf hf1 ↦
    (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun x ↦ by
      rw [CompactlySupportedContinuousMap.toC0_apply, Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
      exact (hgf x).trans (hf1 x)
  have h_pos_fin : ∀ i : Fin d, IsFiniteMeasure (μ₁ i) := fun i ↦
    rieszMeasure_univ_le_of_bound fun f hf0 hf1 ↦
      TauCeti.RealRMK.posPart_apply_le (hΛ_bdd i) hf0 fun g hg0 hgf ↦
        (le_abs_self _).trans ((hΛ_bound i g).trans
          (mul_le_of_le_one_right (norm_nonneg Φ) (h_norm_le1 hg0 hgf hf1)))
  have h_neg_fin : ∀ i : Fin d, IsFiniteMeasure (μ₂ i) := fun i ↦
    rieszMeasure_univ_le_of_bound fun f hf0 hf1 ↦
      TauCeti.RealRMK.negPart_apply_le (hΛ_bdd i) hf0 fun g hg0 hgf ↦
        (neg_le_abs _).trans ((hΛ_bound i g).trans
          (mul_le_of_le_one_right (norm_nonneg Φ) (h_norm_le1 hg0 hgf hf1)))
  let σ : Fin d → SignedMeasure X := fun i ↦ (μ₁ i).toSignedMeasure - (μ₂ i).toSignedMeasure
  let emb : Fin d → ℝ →L[ℝ] E := fun i ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  let μvec : VectorMeasure X E := ∑ i : Fin d, VectorMeasure.mapRangeL (emb i) (σ i)
  let μ : boundedVariationSubmodule X E :=
    ⟨μvec, mem_boundedVariationSubmodule.mpr (hasBoundedVariation_finset_sum Finset.univ _
      fun i _ ↦ instHasBoundedVariationMapRangeL (emb i) (σ i))⟩
  refine ⟨μ, ContinuousLinearMap.ext fun φ ↦ congrFun
    ((CompactlySupportedContinuousMap.denseRange_toC0 (X := X) (E := E)).equalizer
      (toC0Dual μ).continuous Φ.continuous (funext fun f ↦ ?_)) φ⟩
  dsimp only [Function.comp_apply]
  let fc : Fin d → C_c(X, ℝ) := fun i ↦ coordCc (b i) f
  have hf_decomp : f.toC0 = ∑ i : Fin d, smulVecC0 (b i) (fc i).toC0 := by
    ext x
    rw [CompactlySupportedContinuousMap.toC0_apply, ZeroAtInftyContinuousMap.coe_sum,
      Finset.sum_apply]
    have h_rhs : ∑ i : Fin d, smulVecC0 (b i) (fc i).toC0 x = ∑ i : Fin d, ⟪f x, b i⟫_ℝ • b i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [smulVecC0_apply, CompactlySupportedContinuousMap.toC0_apply]; rfl
    rw [h_rhs]; simpa [b.repr_apply_apply, real_inner_comm] using (b.sum_repr' (f x)).symm
  rw [hf_decomp, _root_.map_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toC0Dual_apply]
  have h_int_fc : ∀ j : Fin d,
      (VectorMeasure.mapRangeL (emb j) (σ j)).Integrable (fun x ↦ emb i ((fc i) x)) := fun j ↦
    Integrable.of_bound ((map_continuous (fc i)).smul continuous_const).aestronglyMeasurable
      ‖smulVecC0 (b i) (fc i).toC0‖ (ae_of_all _ fun x ↦ by
        dsimp only [emb, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq]
        simpa only [smulVecC0_apply, CompactlySupportedContinuousMap.toC0_apply] using
          (smulVecC0 (b i) (fc i).toC0).norm_coe_le_norm x)
  have h_congr :
      ∫ᵛ x, smulVecC0 (b i) (fc i).toC0 x ∂[innerSL ℝ (E := E); (μ : VectorMeasure X E)] =
        ∫ᵛ x, emb i ((fc i) x) ∂[innerSL ℝ (E := E); μvec] :=
    VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ by
      rw [smulVecC0_apply, CompactlySupportedContinuousMap.toC0_apply]; rfl)
  rw [h_congr, VectorMeasure.integral_finsetSum_vectorMeasure (fun j _ ↦ h_int_fc j)]
  have h_comp : ∀ j : Fin d,
      ∫ᵛ x, (emb i) ((fc i) x) ∂[innerSL ℝ (E := E); VectorMeasure.mapRangeL (emb j) (σ j)] =
        if j = i then Λ i (fc i) else 0 := fun j ↦ by
    have hfc_int : (σ j).Integrable (fun x ↦ (fc i) x) :=
      Integrable.of_bound (map_continuous (fc i)).aestronglyMeasurable ‖(fc i).toC0‖
        (ae_of_all _ fun x ↦ by
          simpa only [CompactlySupportedContinuousMap.toC0_apply] using
            (fc i).toC0.norm_coe_le_norm x)
    have hfc_int_map :
        (VectorMeasure.mapRangeL (emb j) (σ j)).Integrable (fun x ↦ (fc i) x) :=
      Integrable.of_bound (map_continuous (fc i)).aestronglyMeasurable ‖(fc i).toC0‖
        (ae_of_all _ fun x ↦ by
          simpa only [CompactlySupportedContinuousMap.toC0_apply] using
            (fc i).toC0.norm_coe_le_norm x)
    have h_nat :
        ∫ᵛ x, (emb i) ((fc i) x) ∂[innerSL ℝ (E := E); VectorMeasure.mapRangeL (emb j) (σ j)] =
          ∫ᵛ x, (fc i) x ∂[⟪b i, b j⟫_ℝ • ContinuousLinearMap.mul ℝ ℝ; σ j] := by
      rw [VectorMeasure.integral_continuousLinearMap_comp hfc_int_map]
      exact (VectorMeasure.map_integral_comp_eq_integral_mapRangeL (σ j) hfc_int
        (ContinuousLinearMap.id ℝ ℝ) (emb j) (ContinuousLinearMap.id ℝ ℝ)
        (B := ⟪b i, b j⟫_ℝ • ContinuousLinearMap.mul ℝ ℝ)
        (B' := (innerSL ℝ (E := E)).comp (emb i)) fun r y ↦ by
          simp only [ContinuousLinearMap.coe_id', id_eq, smul_apply,
            ContinuousLinearMap.mul_apply', smul_eq_mul, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.smulRight_apply, emb, innerSL_apply_apply,
            real_inner_smul_left, real_inner_smul_right]; ring).symm
    rw [h_nat]
    by_cases hji : j = i
    · subst hji
      rw [show ⟪b j, b j⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow],
        one_smul, VectorMeasure.integral_mul_toSignedMeasure_sub (fc j).integrable
        (fc j).integrable,
        TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart]
      simp
    · simp [b.orthonormal.2 (Ne.symm hji), hji]
  simp [h_comp, Λ]

/-- **Vector Riesz–Markov–Kakutani Representation Theorem**: on a locally compact,
second-countable Hausdorff space `X` with Borel σ-algebra and a finite-dimensional real inner
product space `E`, `StrongDual ℝ C₀(X, E)` is linearly isometric to `boundedVariationSubmodule X E`.
-/
noncomputable def vectorRieszMarkovEquiv :
    StrongDual ℝ C₀(X, E) ≃ₗᵢ[ℝ] boundedVariationSubmodule X E :=
  (LinearIsometryEquiv.ofSurjective (toC0Dual (X := X) (E := E)) toC0Dual_surjective).symm

/-- Applying the inverse of `vectorRieszMarkovEquiv` recovers `toC0Dual`. -/
@[simp] theorem vectorRieszMarkovEquiv_symm_apply (μ : boundedVariationSubmodule X E) :
    (vectorRieszMarkovEquiv (X := X) (E := E)).symm μ = toC0Dual μ := by rfl

/-- Applying `toC0Dual` to `vectorRieszMarkovEquiv Φ` recovers `Φ`. -/
@[simp] theorem toC0Dual_vectorRieszMarkovEquiv (Φ : StrongDual ℝ C₀(X, E)) :
    toC0Dual (vectorRieszMarkovEquiv Φ) = Φ := by
  rw [← vectorRieszMarkovEquiv_symm_apply]
  exact (vectorRieszMarkovEquiv (X := X) (E := E)).symm_apply_apply Φ

/-- Pairing representation formula for `vectorRieszMarkovEquiv Φ`. -/
theorem vectorRieszMarkovEquiv_apply_pairing (Φ : StrongDual ℝ C₀(X, E)) (φ : C₀(X, E)) :
    ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); ((vectorRieszMarkovEquiv Φ : boundedVariationSubmodule X E) :
      VectorMeasure X E)] = Φ φ := by
  rw [← toC0Dual_apply, toC0Dual_vectorRieszMarkovEquiv]

end RieszMarkovSurjective

/-! ### 4. Weak-$*$ convergence and sequential compactness -/

section WeakStar

open scoped ZeroAtInftyContinuousMap

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak-$*$ convergence of bounded-variation vector measures along a filter `l`: `toC0Dual (q k) φ`
converges to `toC0Dual q₀ φ` for every test function `φ : C₀(X, E)`. -/
def TendstoWeakStarFilter {ι : Type*} (l : Filter ι)
    (q : ι → boundedVariationSubmodule X E) (q₀ : boundedVariationSubmodule X E) : Prop :=
  ∀ φ : C₀(X, E), Tendsto (fun k ↦ toC0Dual (q k) φ) l (𝓝 (toC0Dual q₀ φ))

/-- Definitional expansion of `TendstoWeakStarFilter`. -/
theorem tendstoWeakStarFilter_def {ι : Type*} (l : Filter ι)
    (q : ι → boundedVariationSubmodule X E) (q₀ : boundedVariationSubmodule X E) :
    TendstoWeakStarFilter l q q₀ =
      ∀ φ : C₀(X, E), Tendsto (fun k ↦ toC0Dual (q k) φ) l (𝓝 (toC0Dual q₀ φ)) := by rfl

/-- Characterization of `TendstoWeakStarFilter` by pointwise convergence on `C₀(X, E)`. -/
theorem tendstoWeakStarFilter_iff {ι : Type*} {l : Filter ι}
    {q : ι → boundedVariationSubmodule X E} {q₀ : boundedVariationSubmodule X E} :
    TendstoWeakStarFilter l q q₀ ↔
      ∀ φ : C₀(X, E), Tendsto (fun k ↦ toC0Dual (q k) φ) l (𝓝 (toC0Dual q₀ φ)) := by rfl

/-- Sequential weak-$*$ convergence `q k ⇀* q₀` in `boundedVariationSubmodule X E`. -/
def TendstoWeakStar (q : ℕ → boundedVariationSubmodule X E)
    (q₀ : boundedVariationSubmodule X E) : Prop :=
  TendstoWeakStarFilter atTop q q₀

/-- Definitional expansion of `TendstoWeakStar`. -/
theorem tendstoWeakStar_def (q : ℕ → boundedVariationSubmodule X E)
    (q₀ : boundedVariationSubmodule X E) :
    TendstoWeakStar q q₀ =
      ∀ φ : C₀(X, E), Tendsto (fun k ↦ toC0Dual (q k) φ) atTop (𝓝 (toC0Dual q₀ φ)) := by rfl

/-- Characterization of `TendstoWeakStar` by pointwise convergence on `C₀(X, E)`. -/
theorem tendstoWeakStar_iff {q : ℕ → boundedVariationSubmodule X E}
    {q₀ : boundedVariationSubmodule X E} :
    TendstoWeakStar q q₀ ↔
      ∀ φ : C₀(X, E), Tendsto (fun k ↦ toC0Dual (q k) φ) atTop (𝓝 (toC0Dual q₀ φ)) := by rfl

/-- Passing to a finer filter preserves weak-$*$ convergence. -/
theorem TendstoWeakStarFilter.mono_left {ι : Type*} {l₁ l₂ : Filter ι}
    {q : ι → boundedVariationSubmodule X E} {q₀ : boundedVariationSubmodule X E}
    (h : TendstoWeakStarFilter l₂ q q₀) (hl : l₁ ≤ l₂) :
    TendstoWeakStarFilter l₁ q q₀ := fun φ ↦ (h φ).mono_left hl

/-- Passing along a map tending to `atTop` preserves sequential weak-$*$ convergence. -/
theorem TendstoWeakStar.comp {q : ℕ → boundedVariationSubmodule X E}
    {q₀ : boundedVariationSubmodule X E} (h : TendstoWeakStar q q₀)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoWeakStar (q ∘ φ) q₀ := fun ψ ↦ (h ψ).comp hφ

/-- Weak-$*$ lower semicontinuity of total-variation norm along any `NeBot` filter `l` whose norm
sequence is eventually bounded above. -/
theorem norm_le_liminf_of_tendstoWeakStarFilter {ι : Type*} {l : Filter ι} [l.NeBot]
    {q : ι → boundedVariationSubmodule X E} {q₀ : boundedVariationSubmodule X E}
    (h : TendstoWeakStarFilter l q q₀) (hbdd : IsBoundedUnder (· ≤ ·) l (fun k ↦ ‖q k‖)) :
    ‖q₀‖ ≤ liminf (fun k ↦ ‖q k‖) l := by
  rw [← norm_toC0Dual q₀]
  have h0_le : 0 ≤ liminf (fun k ↦ ‖q k‖) l :=
    le_liminf_of_le hbdd.isCoboundedUnder_ge (Eventually.of_forall fun k ↦ norm_nonneg (q k))
  refine ContinuousLinearMap.opNorm_le_bound (toC0Dual q₀) h0_le fun φ ↦ ?_
  rcases eq_or_ne φ 0 with rfl | hφ0
  · simp
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  let ψ : C₀(X, E) := ‖φ‖⁻¹ • φ
  have hψ_norm : ‖ψ‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hφ_pos.ne']
  have h_lim_abs : Tendsto (fun k ↦ |toC0Dual (q k) ψ|) l (𝓝 |toC0Dual q₀ ψ|) :=
    (tendstoWeakStarFilter_iff.mp h ψ).abs
  have h_step : ∀ k, |toC0Dual (q k) ψ| ≤ ‖q k‖ := fun k ↦
    ((toC0Dual (q k)).le_opNorm ψ).trans
      (by rw [norm_toC0Dual]; exact mul_le_of_le_one_right (norm_nonneg _) hψ_norm)
  have h_ψ_le : |toC0Dual q₀ ψ| ≤ liminf (fun k ↦ ‖q k‖) l :=
    h_lim_abs.liminf_eq ▸ liminf_le_liminf (Eventually.of_forall h_step)
      h_lim_abs.isBoundedUnder_ge hbdd.isCoboundedUnder_ge
  have h_scale : ‖toC0Dual q₀ φ‖ = ‖φ‖ * |toC0Dual q₀ ψ| := by
    rw [Real.norm_eq_abs, show ψ = ‖φ‖⁻¹ • φ from rfl, _root_.map_smul, smul_eq_mul, abs_mul,
      abs_inv, abs_of_pos hφ_pos, mul_inv_cancel_left₀ hφ_pos.ne']
  rw [h_scale, mul_comm]; exact mul_le_mul_of_nonneg_right h_ψ_le hφ_pos.le

/-- **Weak-$*$ lower semicontinuity of total variation**: if `q k ⇀* q₀` and `‖q k‖` is bounded
above, then `‖q₀‖ ≤ liminf (fun k ↦ ‖q k‖) atTop`. -/
theorem norm_le_liminf_of_tendstoWeakStar {q : ℕ → boundedVariationSubmodule X E}
    {q₀ : boundedVariationSubmodule X E} (h : TendstoWeakStar q q₀)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖q k‖)) :
    ‖q₀‖ ≤ liminf (fun k ↦ ‖q k‖) atTop :=
  norm_le_liminf_of_tendstoWeakStarFilter h hbdd

/-- **Banach–Alaoglu Weak-$*$ Sequential Compactness**: every uniformly total-variation-bounded
sequence `q : ℕ → boundedVariationSubmodule X E` (`∀ k, ‖q k‖ ≤ M`) admits a strictly increasing
subsequence `q ∘ φ` converging weak-$*$ to some `q₀` with `‖q₀‖ ≤ M`. -/
theorem exists_subseq_tendstoWeakStar_of_bounded [FiniteDimensional ℝ E]
    (q : ℕ → boundedVariationSubmodule X E) {M : ℝ} (hq : ∀ k, ‖q k‖ ≤ M) :
    ∃ (q₀ : boundedVariationSubmodule X E) (φ : ℕ → ℕ),
      StrictMono φ ∧ ‖q₀‖ ≤ M ∧ TendstoWeakStar (q ∘ φ) q₀ := by
  let B : Set (WeakDual ℝ C₀(X, E)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C₀(X, E)) M
  have hB_ne : Nonempty (Metric.closedBall (0 : C₀(X, E)) 1) := ⟨⟨0, by simp⟩⟩
  let mB : MetricSpace B := WeakDual.metricSpaceOfDenseSeq
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C₀(X, E)) M)
    (denseRange_denseSeq (Metric.closedBall (0 : C₀(X, E)) 1))
  have h_top : mB.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace B) :=
    WeakDual.metricSpaceOfDenseSeq_toTopologicalSpace
      (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C₀(X, E)) M)
      (denseRange_denseSeq (Metric.closedBall (0 : C₀(X, E)) 1))
  have hfc : FirstCountableTopology B :=
    @Eq.subst (TopologicalSpace B) (fun t ↦ @FirstCountableTopology B t) _ _ h_top
      (@UniformSpace.firstCountableTopology B mB.toUniformSpace
        (@EMetric.instIsCountablyGeneratedUniformity B mB.toPseudoEMetricSpace))
  let b : ℕ → B := fun k ↦
    ⟨WeakDual.toStrongDual.symm (toC0Dual (q k)), by
      change WeakDual.toStrongDual (WeakDual.toStrongDual.symm (toC0Dual (q k))) ∈
        Metric.closedBall (0 : StrongDual ℝ C₀(X, E)) M
      rw [WeakDual.toStrongDual.apply_symm_apply, Metric.mem_closedBall, dist_zero_right,
        norm_toC0Dual]; exact hq k⟩
  obtain ⟨Λ₀, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (b k))
  let q₀ : boundedVariationSubmodule X E :=
    vectorRieszMarkovEquiv (WeakDual.toStrongDual (Λ₀ : WeakDual ℝ C₀(X, E)))
  have hq₀_norm : ‖q₀‖ ≤ M := by
    rw [← norm_toC0Dual q₀, toC0Dual_vectorRieszMarkovEquiv]
    have hmem : (Λ₀ : WeakDual ℝ C₀(X, E)) ∈ B := Λ₀.2
    simpa only [B, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hmem
  refine ⟨q₀, φ, hφ_mono, hq₀_norm, fun ψ ↦ ?_⟩
  have h_eval : Tendsto (fun k ↦ (b (φ k) : WeakDual ℝ C₀(X, E)) ψ) atTop
      (𝓝 ((Λ₀ : WeakDual ℝ C₀(X, E)) ψ)) :=
    ((WeakDual.eval_continuous ψ).tendsto (Λ₀ : WeakDual ℝ C₀(X, E))).comp
      ((continuous_subtype_val.tendsto Λ₀).comp hφ_lim)
  have h_eq1 : (fun k ↦ (b (φ k) : WeakDual ℝ C₀(X, E)) ψ) = fun k ↦ toC0Dual (q (φ k)) ψ := rfl
  have h_eq2 : (Λ₀ : WeakDual ℝ C₀(X, E)) ψ = toC0Dual q₀ ψ := by
    change (WeakDual.toStrongDual (Λ₀ : WeakDual ℝ C₀(X, E))) ψ = toC0Dual q₀ ψ
    rw [show q₀ = vectorRieszMarkovEquiv (WeakDual.toStrongDual (Λ₀ : WeakDual ℝ C₀(X, E))) from
      rfl, toC0Dual_vectorRieszMarkovEquiv]
  rwa [h_eq1, h_eq2] at h_eval

end WeakStar

/-! ### 5. Extremal support and alignment theorem -/

section ExtremalSupport

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSingletonClass X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
/-- If `(q : VectorMeasure X E).variation (S : Set X)ᶜ = 0` for a finite set `S : Finset X`, then
`q` is the finite sum of Dirac masses `∑ t ∈ S, bvDirac t ((q : VectorMeasure X E) {t})`. -/
theorem eq_sum_bvDirac_of_variation_compl_eq_zero {q : boundedVariationSubmodule X E}
    {S : Finset X} (h_compl : (q : VectorMeasure X E).variation (S : Set X)ᶜ = 0) :
    q = ∑ t ∈ S, bvDirac t ((q : VectorMeasure X E) {t}) := by
  classical
  refine Subtype.ext (VectorMeasure.ext fun A hA ↦ ?_)
  let μ : VectorMeasure X E := (q : VectorMeasure X E)
  have h_diff0 : μ (A \ (S : Set X)) = 0 := by
    rw [← eNorm_eq_zero, ← le_zero_iff, ← h_compl]
    exact (VectorMeasure.eNorm_measure_le_variation μ _).trans (measure_mono fun _ hx ↦ hx.2)
  have h_split : μ A = μ (A ∩ (S : Set X)) := by
    have h_eq := μ.of_add_of_sdiff (hA.inter S.finite_toSet.measurableSet) hA inter_subset_left
    have hsdiff : A \ (A ∩ (S : Set X)) = A \ (S : Set X) := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rw [hsdiff, h_diff0, add_zero] at h_eq; exact h_eq.symm
  have h_inter : A ∩ (S : Set X) = ⋃ t ∈ S.filter (· ∈ A), ({t} : Set X) := by
    ext x; simp only [mem_inter_iff, Finset.mem_coe, mem_iUnion, Finset.mem_filter,
      mem_singleton_iff, exists_prop]
    exact ⟨fun ⟨hxA, hxS⟩ ↦ ⟨x, ⟨hxS, hxA⟩, rfl⟩,
      fun ⟨t, ⟨htS, htA⟩, hxt⟩ ↦ ⟨hxt ▸ htA, hxt ▸ htS⟩⟩
  have h_sum_A : μ (A ∩ (S : Set X)) = ∑ t ∈ S.filter (· ∈ A), μ {t} := by
    rw [h_inter]
    exact μ.of_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
      (fun t _ ↦ measurableSet_singleton t)
  have h_rhs :
      ((∑ t ∈ S, bvDirac t (μ {t}) : boundedVariationSubmodule X E) : VectorMeasure X E) A =
        ∑ t ∈ S.filter (· ∈ A), μ {t} := by
    simp only [Submodule.coe_sum, coe_bvDirac, FunLike.coe_sum, Finset.sum_apply]
    have h_term : ∀ c ∈ S, (VectorMeasure.dirac c (μ {c})) A = if c ∈ A then μ {c} else 0 :=
      fun c _ ↦ by
        by_cases hc : c ∈ A
        · simp [VectorMeasure.dirac_apply_of_mem hA hc, hc]
        · simp [VectorMeasure.dirac_apply_of_notMem hc, hc]
    rw [Finset.sum_congr rfl h_term, ← Finset.sum_filter]
  rw [h_split, h_sum_A, h_rhs]

/-- **Extremal support and alignment theorem**: if `φ : C₀(X, E)` satisfies `‖φ‖ ≤ 1`,
`∫ᵛ x, φ x ∂[innerSL ℝ (E := E); (q : VectorMeasure X E)] = ‖q‖`, and `‖φ x‖ < 1` outside a
finite set `S : Finset X`, then `q` is supported on `S`, decomposes as
`∑ t ∈ S, bvDirac t ((q : VectorMeasure X E) {t})`, aligns with `φ` at every atom, and satisfies
`‖q‖ = ∑ t ∈ S, ‖(q : VectorMeasure X E) {t}‖`. -/
theorem eq_sum_bvDirac_of_toC0Dual_eq_norm {q : boundedVariationSubmodule X E}
    {φ : C₀(X, E)} (hφ : ‖φ‖ ≤ 1)
    (heq : ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); (q : VectorMeasure X E)] = ‖q‖)
    {S : Finset X} (hS : ∀ x ∉ (S : Set X), ‖φ x‖ < 1) :
    (q : VectorMeasure X E).variation (S : Set X)ᶜ = 0 ∧
      q = ∑ t ∈ S, bvDirac t ((q : VectorMeasure X E) {t}) ∧
      (∀ t ∈ S, (q : VectorMeasure X E) {t} = ‖(q : VectorMeasure X E) {t}‖ • φ t) ∧
      ‖q‖ = ∑ t ∈ S, ‖(q : VectorMeasure X E) {t}‖ := by
  let μ : VectorMeasure X E := (q : VectorMeasure X E)
  have hφ_pt : ∀ x : X, ‖φ x‖ ≤ 1 := fun x ↦ (φ.norm_coe_le_norm x).trans hφ
  have hφ_int : Integrable (fun x ↦ ‖φ x‖) μ.variation :=
    Integrable.of_bound (map_continuous φ).norm.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa using hφ_pt x)
  have h_chain : ‖q‖ ≤ ∫ x, ‖φ x‖ ∂μ.variation := by
    calc ‖q‖ = ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); μ] := heq.symm
      _ ≤ ‖∫ᵛ x, φ x ∂[innerSL ℝ (E := E); μ]‖ := le_abs_self _
      _ ≤ ‖innerSL ℝ (E := E)‖ * ∫ x, ‖φ x‖ ∂μ.variation :=
          VectorMeasure.norm_integral_le_integral_norm
      _ ≤ 1 * ∫ x, ‖φ x‖ ∂μ.variation :=
          mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (integral_nonneg fun _ ↦ norm_nonneg _)
      _ = ∫ x, ‖φ x‖ ∂μ.variation := one_mul _
  have h_upper : ∫ x, ‖φ x‖ ∂μ.variation ≤ ‖q‖ := by
    calc ∫ x, ‖φ x‖ ∂μ.variation
      _ ≤ ∫ _x, (1 : ℝ) ∂μ.variation := integral_mono hφ_int (integrable_const 1) hφ_pt
      _ = μ.variation.real Set.univ := by simp
      _ = ‖q‖ := (boundedVariationSubmodule.norm_def q).symm
  have h_int_zero : ∫ x, (1 - ‖φ x‖) ∂μ.variation = 0 := by
    rw [MeasureTheory.integral_sub (integrable_const 1) hφ_int, MeasureTheory.integral_const,
      smul_eq_mul, mul_one, ← boundedVariationSubmodule.norm_def q]
    linarith
  have h_ae_eq : ∀ᵐ x ∂μ.variation, ‖φ x‖ = 1 :=
    ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ sub_nonneg.mpr (hφ_pt x))
      ((integrable_const 1).sub hφ_int)).mp h_int_zero).mono fun x hx ↦ by
        rw [Pi.zero_apply] at hx; linarith
  have h_compl : μ.variation (S : Set X)ᶜ = 0 := by
    rw [← nonpos_iff_eq_zero]
    have h_sub : (S : Set X)ᶜ ⊆ {x : X | ¬ ‖φ x‖ = 1} := fun x hx h1 ↦ ne_of_lt (hS x hx) h1
    exact (measure_mono h_sub).trans (le_of_eq (ae_iff.mp h_ae_eq))
  have h_decomp : q = ∑ t ∈ S, bvDirac t (μ {t}) :=
    eq_sum_bvDirac_of_variation_compl_eq_zero h_compl
  have h_norm : ‖q‖ = ∑ t ∈ S, ‖μ {t}‖ := by
    conv_lhs => rw [h_decomp]
    exact norm_finset_sum_bvDirac (t := id) (Set.injOn_id (S : Set X)) (fun t ↦ μ {t})
  have h_inner_sum : ∑ t ∈ S, ⟪φ t, μ {t}⟫_ℝ = ∑ t ∈ S, ‖μ {t}‖ := by
    have h_lhs : ∑ t ∈ S, ⟪φ t, μ {t}⟫_ℝ = ∫ᵛ x, φ x ∂[innerSL ℝ (E := E); μ] := by
      have h_eq :
          ((∑ t ∈ S, bvDirac t (μ {t}) : boundedVariationSubmodule X E) : VectorMeasure X E) =
            μ := by rw [← h_decomp]
      rw [← h_eq, Submodule.coe_sum]
      have h_int_dirac : ∀ t ∈ S,
          ((bvDirac t (μ {t}) : boundedVariationSubmodule X E) : VectorMeasure X E).Integrable φ :=
        fun t _ ↦ by
          rw [VectorMeasure.Integrable, coe_bvDirac, VectorMeasure.variation_dirac]
          exact (integrable_dirac eNorm_lt_top).smul_measure eNorm_ne_top
      rw [VectorMeasure.integral_finsetSum_vectorMeasure h_int_dirac]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [coe_bvDirac, VectorMeasure.integral_dirac, innerSL_apply_apply]
      classical
      simp only [FunLike.coe_sum, Finset.sum_apply, coe_bvDirac]
      rw [Finset.sum_eq_single t]
      · rw [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton t) (mem_singleton t)]
      · exact fun y _ hyt ↦
          VectorMeasure.dirac_apply_of_notMem fun h ↦ hyt (mem_singleton_iff.mp h)
      · exact fun hnot ↦ (hnot ht).elim
    linarith
  have h_align : ∀ t ∈ S, μ {t} = ‖μ {t}‖ • φ t := by
    have h_diff_sum : ∑ t ∈ S, (‖μ {t}‖ - ⟪φ t, μ {t}⟫_ℝ) = 0 := by
      rw [Finset.sum_sub_distrib, h_inner_sum, sub_self]
    have h_diff_nn : ∀ t ∈ S, 0 ≤ ‖μ {t}‖ - ⟪φ t, μ {t}⟫_ℝ := fun t _ ↦ by
      linarith [real_inner_le_norm (φ t) (μ {t}),
        mul_le_mul_of_nonneg_right (hφ_pt t) (norm_nonneg (μ {t}))]
    have h_each : ∀ t ∈ S, ⟪φ t, μ {t}⟫_ℝ = ‖μ {t}‖ := fun t ht ↦ by
      linarith [(Finset.sum_eq_zero_iff_of_nonneg h_diff_nn).mp h_diff_sum t ht]
    intro t ht
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    have h_sq_le : ‖μ {t} - ‖μ {t}‖ • φ t‖ ^ 2 ≤ 0 := by
      have h_comm : ⟪μ {t}, φ t⟫_ℝ = ‖μ {t}‖ := (real_inner_comm _ _).trans (h_each t ht)
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        real_inner_smul_right, h_comm]
      have hφt_sq : ‖φ t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (φ t), hφ_pt t]
      nlinarith [sq_nonneg ‖μ {t}‖]
    exact le_antisymm h_sq_le (sq_nonneg _)
  exact ⟨h_compl, h_decomp, h_align, h_norm⟩

end ExtremalSupport

/-! ### 6. Non-vacuity and sharpness witnesses on `(0, 1)` and `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

local instance instLocallyCompactSpaceIoo01 : LocallyCompactSpace (Set.Ioo (0 : ℝ) 1) :=
  isOpen_Ioo.locallyCompactSpace

private noncomputable def hatBumpIoo (c : ℝ) (hc_lo : 1 / 6 < c) (hc_hi : c < 5 / 6) :
    C₀(Set.Ioo (0 : ℝ) 1, ℝ) where
  toFun x := max (1 - 6 * |(x : ℝ) - c|) 0
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    refine HasCompactSupport.is_zero_at_infty ?_
    let K : Set (Set.Ioo (0 : ℝ) 1) := {x | (x : ℝ) ∈ Icc (c - 1 / 6) (c + 1 / 6)}
    have h_sub : Icc (c - 1 / 6) (c + 1 / 6) ⊆ Set.Ioo (0 : ℝ) 1 := fun y hy ↦
      ⟨by linarith [hy.1, hc_lo], by linarith [hy.2, hc_hi]⟩
    have hK_img : Subtype.val '' K = Icc (c - 1 / 6) (c + 1 / 6) := by
      ext y; simp only [K, mem_image, mem_Icc, Subtype.exists, mem_Ioo, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h_sub h, h⟩⟩
    refine HasCompactSupport.of_support_subset_isCompact
      (Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hK_img ▸ isCompact_Icc)) fun x hx ↦ ?_
    rw [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hx
    obtain ⟨h1, h2⟩ := abs_lt.mp (by linarith : |(x : ℝ) - c| < 1 / 6)
    exact ⟨by linarith, by linarith⟩

@[simp] private theorem hatBumpIoo_apply (c : ℝ) (hc_lo : 1 / 6 < c) (hc_hi : c < 5 / 6)
    (x : Set.Ioo (0 : ℝ) 1) :
    hatBumpIoo c hc_lo hc_hi x = max (1 - 6 * |(x : ℝ) - c|) 0 := rfl

private lemma hatBumpIoo_props (c : ℝ) (hc_lo : 1 / 6 < c) (hc_hi : c < 5 / 6)
    (hc_mem : c ∈ Set.Ioo (0 : ℝ) 1) (x : Set.Ioo (0 : ℝ) 1) :
    hatBumpIoo c hc_lo hc_hi x ∈ Icc (0 : ℝ) 1 ∧
      (hatBumpIoo c hc_lo hc_hi x = 1 ↔ x = ⟨c, hc_mem⟩) := by
  refine ⟨⟨le_max_right _ _, max_le (by linarith [abs_nonneg ((x : ℝ) - c)]) zero_le_one⟩,
    ⟨fun h1 ↦ Subtype.ext ?_, fun h_eq ↦ by rw [h_eq]; simp⟩⟩
  rcases max_choice (1 - 6 * |(x : ℝ) - c|) 0 with h | h
  · rw [hatBumpIoo_apply, h] at h1
    linarith [abs_eq_zero.mp (by linarith : |(x : ℝ) - c| = 0)]
  · rw [hatBumpIoo_apply, h] at h1; norm_num at h1

/-- **Non-vacuity extremal witness on `(0, 1) × ℝ²`**: for the Dirac sum
`q₀ = bvDirac (1/3) e₀ + bvDirac (2/3) (2 • e₁)` in `boundedVariationSubmodule (Ioo 0 1) ℝ²`
and the test function `φ(x) = η_{1/3}(x) e₀ + η_{2/3}(x) e₁`, we have `‖φ‖ ≤ 1`,
`vectorRieszMarkovEquiv (toC0Dual q₀) = q₀`, `toC0Dual q₀ φ = ‖q₀‖ = 3`, and
`eq_sum_bvDirac_of_toC0Dual_eq_norm` recovers the exact Dirac support `{1/3, 2/3}` and atom
alignments. -/
theorem exists_bvDirac_sum_extremal_witness_Ioo :
    ∃ (q₀ : boundedVariationSubmodule (Set.Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
      (φ : C₀(Set.Ioo (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)))
      (S : Finset (Set.Ioo (0 : ℝ) 1)),
      vectorRieszMarkovEquiv (toC0Dual q₀) = q₀ ∧ ‖q₀‖ = 3 ∧ ‖φ‖ ≤ 1 ∧ toC0Dual q₀ φ = ‖q₀‖ ∧
      (∀ x ∉ (S : Set (Set.Ioo (0 : ℝ) 1)), ‖φ x‖ < 1) ∧
      (q₀ : VectorMeasure (Set.Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))).variation (S : Set _)ᶜ =
        0 ∧
      q₀ = ∑ t ∈ S, bvDirac t ((q₀ : VectorMeasure (Set.Ioo (0 : ℝ) 1)
        (EuclideanSpace ℝ (Fin 2))) {t}) ∧
      (∀ t ∈ S, (q₀ : VectorMeasure (Set.Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) {t} =
        ‖(q₀ : VectorMeasure (Set.Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) {t}‖ • φ t) ∧
      ‖q₀‖ = ∑ t ∈ S, ‖(q₀ : VectorMeasure (Set.Ioo (0 : ℝ) 1)
        (EuclideanSpace ℝ (Fin 2))) {t}‖ := by
  let x₁ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 3, by norm_num⟩
  let x₂ : Set.Ioo (0 : ℝ) 1 := ⟨2 / 3, by norm_num⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁]
  let q₀ : boundedVariationSubmodule (Set.Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) :=
    bvDirac x₁ e₀ + bvDirac x₂ ((2 : ℝ) • e₁)
  let η₁ := hatBumpIoo (1 / 3) (by norm_num) (by norm_num)
  let η₂ := hatBumpIoo (2 / 3) (by norm_num) (by norm_num)
  let φ : C₀(Set.Ioo (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) := smulVecC0 e₀ η₁ + smulVecC0 e₁ η₂
  let S : Finset (Set.Ioo (0 : ℝ) 1) := {x₁, x₂}
  have h_norm_q₀ : ‖q₀‖ = 3 := by
    have h_sum : q₀ = ∑ i ∈ ({0, 1} : Finset (Fin 2)),
        bvDirac (if i = 0 then x₁ else x₂) (if i = 0 then e₀ else (2 : ℝ) • e₁) := by
      rw [Finset.sum_pair (by decide)]; rfl
    have h_inj : Set.InjOn (fun i : Fin 2 ↦ if i = 0 then x₁ else x₂)
        (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) := fun i _ j _ hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [x₁, x₂, Subtype.ext_iff] <;> norm_num at hij
    rw [h_sum, norm_finset_sum_bvDirac h_inj, Finset.sum_pair (by decide)]
    simp [norm_smul, he₀, he₁]; norm_num
  have hη₁_0 : ∀ x : Set.Ioo (0 : ℝ) 1, 1 / 2 ≤ (x : ℝ) → η₁ x = 0 := fun x hx ↦ by
    simp only [η₁, hatBumpIoo_apply, max_eq_right_iff]; rw [abs_of_nonneg (by linarith)]; linarith
  have hη₂_0 : ∀ x : Set.Ioo (0 : ℝ) 1, (x : ℝ) ≤ 1 / 2 → η₂ x = 0 := fun x hx ↦ by
    simp only [η₂, hatBumpIoo_apply, max_eq_right_iff]; rw [abs_of_nonpos (by linarith)]; linarith
  have hη₁_p := hatBumpIoo_props (1 / 3) (by norm_num) (by norm_num) x₁.2
  have hη₂_p := hatBumpIoo_props (2 / 3) (by norm_num) (by norm_num) x₂.2
  have hφ_norm : ‖φ‖ ≤ 1 := (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun x ↦ by
    change ‖smulVecC0 e₀ η₁ x + smulVecC0 e₁ η₂ x‖ ≤ 1; rw [smulVecC0_apply, smulVecC0_apply]
    rcases le_total (x : ℝ) (1 / 2) with hx | hx
    · rw [hη₂_0 x hx, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg (hη₁_p x).1.1, he₀,
        mul_one]; exact (hη₁_p x).1.2
    · rw [hη₁_0 x hx, zero_smul, zero_add, norm_smul, Real.norm_of_nonneg (hη₂_p x).1.1, he₁,
        mul_one]; exact (hη₂_p x).1.2
  have hS : ∀ x ∉ (S : Set (Set.Ioo (0 : ℝ) 1)), ‖φ x‖ < 1 := fun x hx ↦ by
    simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      not_or] at hx
    change ‖smulVecC0 e₀ η₁ x + smulVecC0 e₁ η₂ x‖ < 1; rw [smulVecC0_apply, smulVecC0_apply]
    rcases le_total (x : ℝ) (1 / 2) with h_le | h_le
    · rw [hη₂_0 x h_le, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg (hη₁_p x).1.1, he₀,
        mul_one]
      exact lt_of_le_of_ne (hη₁_p x).1.2 (fun h1 ↦ hx.1 ((hη₁_p x).2.mp h1))
    · rw [hη₁_0 x h_le, zero_smul, zero_add, norm_smul, Real.norm_of_nonneg (hη₂_p x).1.1, he₁,
        mul_one]
      exact lt_of_le_of_ne (hη₂_p x).1.2 (fun h1 ↦ hx.2 ((hη₂_p x).2.mp h1))
  have h_pair : toC0Dual q₀ φ = ‖q₀‖ := by
    have hφ1 : φ x₁ = e₀ := by
      change smulVecC0 e₀ η₁ x₁ + smulVecC0 e₁ η₂ x₁ = e₀
      rw [smulVecC0_apply, smulVecC0_apply, (hη₁_p x₁).2.mpr rfl, hη₂_0 x₁ (by norm_num [x₁]),
        one_smul, zero_smul, add_zero]
    have hφ2 : φ x₂ = e₁ := by
      change smulVecC0 e₀ η₁ x₂ + smulVecC0 e₁ η₂ x₂ = e₁
      rw [smulVecC0_apply, smulVecC0_apply, hη₁_0 x₂ (by norm_num [x₂]), (hη₂_p x₂).2.mpr rfl,
        zero_smul, one_smul, zero_add]
    rw [toC0Dual_add, add_apply, toC0Dual_bvDirac_apply, toC0Dual_bvDirac_apply, hφ1, hφ2,
      h_norm_q₀]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, he₀, he₁]; norm_num
  have h_ext := eq_sum_bvDirac_of_toC0Dual_eq_norm hφ_norm
    (by simpa [toC0Dual_apply] using h_pair) hS
  exact ⟨q₀, φ, S, vectorRieszMarkovEquiv.apply_symm_apply q₀, h_norm_q₀, hφ_norm, h_pair, hS,
    h_ext.1, h_ext.2.1, h_ext.2.2.1, h_ext.2.2.2⟩

/-- **Sharpness witness on `(0, 1)`**: the sequence `q k := bvDirac ⟨1 / (k + 2), ...⟩ v` (with
`‖v‖ = 1`) satisfies `‖q k‖ = 1` for every `k`, yet converges weak-$*$ to `0` (`‖0‖ = 0`), showing
that `TendstoWeakStar` does not preserve total-variation norm and inequality in
`norm_le_liminf_of_tendstoWeakStar` can be strict. -/
theorem tendstoWeakStar_bvDirac_inv_add_two_zero_Ioo :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let x : ℕ → Set.Ioo (0 : ℝ) 1 := fun k ↦
      ⟨1 / ((k : ℝ) + 2), by positivity, by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    let q : ℕ → boundedVariationSubmodule (Set.Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) :=
      fun k ↦ bvDirac (x k) v
    (∀ k : ℕ, ‖q k‖ = 1) ∧
    ‖(0 : boundedVariationSubmodule (Set.Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))‖ = 0 ∧
    TendstoWeakStar q 0 ∧
    ¬ Tendsto (fun k ↦ ‖q k‖) atTop
      (𝓝 ‖(0 : boundedVariationSubmodule (Set.Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))‖) := by
  intro v x q
  have hv_norm : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v]
  have hq_norm : ∀ k : ℕ, ‖q k‖ = 1 := fun k ↦ by rw [norm_bvDirac, hv_norm]
  have hx_cocomp : Tendsto x atTop (cocompact (Set.Ioo (0 : ℝ) 1)) := by
    rw [tendsto_def]; intro s hs
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall fun k ↦ hKs (by simp)
    obtain ⟨a, ha_mem, ha_min⟩ :=
      (hK.image continuous_subtype_val).exists_isMinOn (hKne.image Subtype.val) continuousOn_id
    obtain ⟨x₀, _, rfl⟩ := ha_mem
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt x₀.2.1
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ hKs fun hkK ↦ ?_⟩
    have hle : (x₀ : ℝ) ≤ 1 / ((k : ℝ) + 2) := ha_min (Set.mem_image_of_mem Subtype.val hkK)
    have h_lt : 1 / ((k : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hk])
    linarith
  have h_weak : TendstoWeakStar q 0 := by
    rw [tendstoWeakStar_iff]; intro φ; rw [toC0Dual_zero, zero_apply]
    have h_inn : Tendsto (fun k ↦ ⟪φ (x k), v⟫_ℝ) atTop
        (𝓝 ⟪(0 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ) :=
      ((zero_at_infty φ).comp hx_cocomp).inner tendsto_const_nhds
    simpa [q, inner_zero_left] using h_inn
  refine ⟨hq_norm, norm_zero, h_weak, fun h_lim ↦ ?_⟩
  have h1 : Tendsto (fun k ↦ ‖q k‖) atTop (𝓝 (1 : ℝ)) := by simp [hq_norm]
  have h01 := tendsto_nhds_unique h_lim h1
  norm_num at h01

end Witnesses

end MeasureTheory.VectorMeasure
