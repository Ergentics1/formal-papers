module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.LocallyConvex.BanachDisk
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.LocallyConvex.CompactInductiveLimit
import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

/-!
# Fundamental Seminorm Systems, Countable Final Topologies, and Baernstein's Lemma

This module develops reusable functional-analytic infrastructure for fundamental systems of
seminorms, topological homomorphisms, countable locally convex final topologies, and Baernstein's
Lemma:

1. **Fundamental systems of seminorms and topological homomorphisms**:
   `IsFundamentalSeminormSystem`, `LinearMap.IsTopologicalHomomorphism`,
   `LinearMap.IsInjectiveTopologicalHomomorphism`, sublevel characterization, `WithSeminorms`
   bridges, pullbacks, and `EuclideanSpace ℝ (Fin 2)` witnesses.
2. **Countable `TauCeti.FinalLocallyConvexTopology` extensions and step-ball decomposition**:
   `ContinuousSMul`, `LocallyConvexSpace`, `PolynormableSpace`, continuous-seminorm criteria,
   step-ball boundedness, and the step-ball decomposition criterion with pullbacks.
3. **Semi-Montel compact inductive limits and Baernstein's Lemma**: semi-Montel compactness of
   compact inductive limits, injectivity from bounded preimages, real/complex bornological transfer,
   Baernstein's Lemma (over `ℝ`, `[RCLike 𝕜]`, and compact inductive limits), and the sharpness
   counterexample on `toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`.

## Main declarations

- `IsFundamentalSeminormSystem`, `IsFundamentalSeminormSystem.of_sublevel_le_one`,
  `WithSeminorms.isFundamentalSeminormSystem`, `IsFundamentalSeminormSystem.withSeminorms`,
  `LinearMap.IsTopologicalHomomorphism`, `LinearMap.IsInjectiveTopologicalHomomorphism`,
  `LinearMap.isTopologicalHomomorphism_iff_liftQ`,
  `LinearMap.isInducing_iff_withSeminorms_comp`,
  `LinearMap.IsTopologicalHomomorphism.isFundamentalSeminormSystem_comp_liftQ`,
  `LinearMap.IsInjectiveTopologicalHomomorphism.isFundamentalSeminormSystem_comp`
- `TauCeti.FinalLocallyConvexTopology.continuousSMul`,
  `TauCeti.FinalLocallyConvexTopology.locallyConvexSpace`,
  `TauCeti.FinalLocallyConvexTopology.polynormableSpace`,
  `TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff`,
  `TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff_bddAbove_image`,
  `isFundamentalSeminormSystem_of_stepBall_decomp`, `withSeminorms_of_stepBall_decomp`
- `TauCeti.isCompact_closure_of_isVonNBounded_of_compact`,
  `LinearMap.injective_of_isVonNBounded_preimage`, `Bornology.isVonNBounded_rclike_iff_real`,
  `BornologicalSpace.to_real`,
  `LinearMap.isInjectiveTopologicalHomomorphism_of_semiMontel_of_bornological`,
  `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_of_semiMontel_of_bornological`,
  `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_of_semiMontel_of_bornological_rclike`,
  `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_of_compactInductiveLimit_of_finalTopology`
  (plus `separation_baernstein_toWeakSpaceCLM_lp_two`)
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder NNReal Pointwise

section FundamentalSystemAndHomomorphism

section FundamentalSystemDef

variable {𝕜 E ι : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A family of seminorms $p = (p_i)_{i \in \iota}$ on a topological $\mathbb{K}$-module $E$
is a *fundamental system of seminorms* if each $p_i$ is continuous and every continuous
$\mathbb{K}$-seminorm $q$ on $E$ satisfies $q \le C \cdot p_i$ for some $i \in \iota$ and
$C > 0$. -/
def IsFundamentalSeminormSystem (p : SeminormFamily 𝕜 E ι) : Prop :=
  (∀ i, Continuous (p i)) ∧
    ∀ q : Seminorm 𝕜 E, Continuous q → ∃ i, ∃ C : ℝ≥0, 0 < C ∧ q ≤ C • p i

/-- Definitional unfolding of `IsFundamentalSeminormSystem`. -/
theorem isFundamentalSeminormSystem_def (p : SeminormFamily 𝕜 E ι) :
    IsFundamentalSeminormSystem p =
      ((∀ i, Continuous (p i)) ∧
        ∀ q : Seminorm 𝕜 E, Continuous q → ∃ i, ∃ C : ℝ≥0, 0 < C ∧ q ≤ C • p i) := rfl

/-- Characterization of `IsFundamentalSeminormSystem`. -/
@[simp, grind =]
theorem isFundamentalSeminormSystem_iff {p : SeminormFamily 𝕜 E ι} :
    IsFundamentalSeminormSystem p ↔
      (∀ i, Continuous (p i)) ∧
        ∀ q : Seminorm 𝕜 E, Continuous q → ∃ i, ∃ C : ℝ≥0, 0 < C ∧ q ≤ C • p i := Iff.rfl

/-- Every seminorm in a fundamental system of seminorms is continuous. -/
protected theorem IsFundamentalSeminormSystem.continuous {p : SeminormFamily 𝕜 E ι}
    (hp : IsFundamentalSeminormSystem p) (i : ι) : Continuous (p i) := hp.1 i

/-- Every continuous seminorm on $E$ is dominated by a positive scalar multiple of some seminorm in
a fundamental system of seminorms. -/
protected theorem IsFundamentalSeminormSystem.exists_le_smul {p : SeminormFamily 𝕜 E ι}
    (hp : IsFundamentalSeminormSystem p) {q : Seminorm 𝕜 E} (hq : Continuous q) :
    ∃ i, ∃ C : ℝ≥0, 0 < C ∧ q ≤ C • p i := hp.2 q hq

end FundamentalSystemDef

/-- Sharp sublevel scaling inequality over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$: if
$p_0(x) \le r \implies q(x) \le 1$ ($r > 0$), then $q \le r^{-1} \cdot p_0$. -/
theorem Seminorm.le_inv_smul_of_le_one_of_le {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] {p₀ q : Seminorm 𝕜 E} {r : ℝ} (hr : 0 < r)
    (h : ∀ x : E, p₀ x ≤ r → q x ≤ 1) : q ≤ r⁻¹.toNNReal • p₀ := by
  intro x
  change q x ≤ (r⁻¹.toNNReal : ℝ) * p₀ x
  rw [Real.coe_toNNReal _ (inv_pos.mpr hr).le]
  rcases eq_or_lt_of_le (apply_nonneg p₀ x) with hp0 | hp_pos
  · by_contra! hgt
    rw [← hp0, mul_zero] at hgt
    obtain ⟨n, hn⟩ := exists_nat_gt (q x)⁻¹
    have hq_le := h ((((n : ℝ) + 1 : ℝ) : 𝕜) • x)
      (by rw [map_smul_eq_mul, ← hp0, mul_zero]; exact hr.le)
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)] at hq_le
    nlinarith [(inv_lt_iff_one_lt_mul₀ hgt).mp hn, apply_nonneg q x]
  · have hc_pos : 0 < r / p₀ x := div_pos hr hp_pos
    have hq_le := h (((r / p₀ x : ℝ) : 𝕜) • x) (by
      rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hc_pos, div_mul_cancel₀ _ hp_pos.ne'])
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hc_pos, div_mul_eq_mul_div,
      div_le_one hp_pos] at hq_le
    calc q x = r⁻¹ * (r * q x) := by field_simp [hr.ne']
      _ ≤ r⁻¹ * p₀ x := mul_le_mul_of_nonneg_left hq_le (inv_pos.mpr hr).le

/-- Criterion for `IsFundamentalSeminormSystem` via unit-sublevel inclusions: if every $p_i$ is
continuous and every continuous seminorm $q$ satisfies $p_i(x) \le r \implies q(x) \le 1$ for some
$i \in \iota$ and $r > 0$, then $(p_i)_{i \in \iota}$ is a fundamental system of seminorms. -/
theorem IsFundamentalSeminormSystem.of_sublevel_le_one {𝕜 E ι : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {p : SeminormFamily 𝕜 E ι}
    (hp_cont : ∀ i, Continuous (p i))
    (hsub : ∀ q : Seminorm 𝕜 E, Continuous q →
      ∃ i, ∃ r : ℝ, 0 < r ∧ ∀ x : E, p i x ≤ r → q x ≤ 1) :
    IsFundamentalSeminormSystem p := by
  refine ⟨hp_cont, fun q hq ↦ ?_⟩
  obtain ⟨i, r, hr, hri⟩ := hsub q hq
  exact ⟨i, r⁻¹.toNNReal, Real.toNNReal_pos.mpr (inv_pos.mpr hr),
    Seminorm.le_inv_smul_of_le_one_of_le hr hri⟩

/-- Any directed nonempty family of seminorms generating the topology of $E$ is a fundamental system
of seminorms. -/
theorem WithSeminorms.isFundamentalSeminormSystem {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [Nonempty ι]
    {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) (hdir : Directed (· ≤ ·) p) :
    IsFundamentalSeminormSystem p := by
  refine ⟨hp.continuous_seminorm, fun q hq ↦ ?_⟩
  obtain ⟨s, C, hC_ne, hq_le⟩ := Seminorm.bound_of_continuous hp q hq
  obtain ⟨i, hi⟩ := hdir.finset_le s
  refine ⟨i, C, pos_iff_ne_zero.mpr hC_ne, hq_le.trans ?_⟩
  gcongr; exact Finset.sup_le fun j hj ↦ hi j hj

/-- On a polynormable space, every fundamental system of seminorms generates the topology. -/
theorem IsFundamentalSeminormSystem.withSeminorms {𝕜 E ι : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
    {p : SeminormFamily 𝕜 E ι} (hp : IsFundamentalSeminormSystem p) : WithSeminorms p := by
  refine (PolynormableSpace.withSeminorms 𝕜 E).congr ?_ ?_
  · exact fun i ↦ ⟨{⟨p i, hp.continuous i⟩}, 1, by simp [Seminorm.comp_id]⟩
  · rintro ⟨q, hq⟩
    obtain ⟨i, C, _, hC⟩ := hp.exists_le_smul hq
    exact ⟨{i}, C, by simpa [Seminorm.comp_id] using hC⟩

/-- On a locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every fundamental
system of seminorms generates the topology. -/
theorem IsFundamentalSeminormSystem.withSeminorms_of_locallyConvex {𝕜 E ι : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    {p : SeminormFamily 𝕜 E ι} (hp : IsFundamentalSeminormSystem p) : WithSeminorms p := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  exact hp.withSeminorms

/-- Positive witness: the singleton norm seminorm on `EuclideanSpace ℝ (Fin 2)` is a fundamental
system of seminorms. -/
theorem isFundamentalSeminormSystem_normSeminorm_euclideanSpace :
    IsFundamentalSeminormSystem (fun _ : Unit ↦ normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) :=
  (norm_withSeminorms ℝ (EuclideanSpace ℝ (Fin 2))).isFundamentalSeminormSystem
    fun _ _ ↦ ⟨(), le_rfl, le_rfl⟩

/-- Negative witness: the zero seminorm on `EuclideanSpace ℝ (Fin 2)` is not a fundamental system
of seminorms. -/
theorem not_isFundamentalSeminormSystem_zero_euclideanSpace :
    ¬ IsFundamentalSeminormSystem (fun _ : Unit ↦ (0 : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))) := by
  intro hp
  obtain ⟨_, C, _, hC⟩ :=
    hp.exists_le_smul (q := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) continuous_norm
  have hle := hC (EuclideanSpace.single 0 1)
  simp only [coe_normSeminorm, zero_apply, smul_zero] at hle
  have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  linarith

/-- Negative witness: the continuous first-coordinate seminorm on `EuclideanSpace ℝ (Fin 2)` is not
a fundamental system of seminorms. -/
theorem not_isFundamentalSeminormSystem_coord_euclideanSpace :
    ¬ IsFundamentalSeminormSystem
        (fun _ : Unit ↦ (normSeminorm ℝ ℝ).comp (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2))) := by
  intro hp
  obtain ⟨_, C, _, hC⟩ :=
    hp.exists_le_smul (q := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) continuous_norm
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hpv : ((normSeminorm ℝ ℝ).comp (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2))) v = 0 := by
    simp [v]
  have hle' : (1 : ℝ) ≤ (C : ℝ) * 0 := by simpa [hv_norm, hpv] using hC v
  linarith

namespace LinearMap

section HomomorphismDefs

variable {𝕜 E F : Type*} [SeminormedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- A $\mathbb{K}$-linear map $A \colon E \to F$ is a *topological homomorphism* (a strict morphism
of topological modules) if $A$ is continuous and open onto its range equipped with the subspace
topology from $F$, i.e., `IsOpenMap (Set.rangeFactorization A)`. -/
def IsTopologicalHomomorphism (A : E →ₗ[𝕜] F) : Prop :=
  Continuous A ∧ IsOpenMap (Set.rangeFactorization A)

/-- A $\mathbb{K}$-linear map $A \colon E \to F$ is an *injective topological homomorphism*
(a linear topological embedding) if $A$ is a continuous topological embedding. -/
def IsInjectiveTopologicalHomomorphism (A : E →ₗ[𝕜] F) : Prop :=
  Continuous A ∧ Topology.IsEmbedding A

/-- Definitional unfolding of `LinearMap.IsTopologicalHomomorphism`. -/
theorem isTopologicalHomomorphism_def (A : E →ₗ[𝕜] F) :
    A.IsTopologicalHomomorphism = (Continuous A ∧ IsOpenMap (Set.rangeFactorization A)) := rfl

/-- Characterization of `LinearMap.IsTopologicalHomomorphism`. -/
@[simp, grind =]
theorem isTopologicalHomomorphism_iff {A : E →ₗ[𝕜] F} :
    A.IsTopologicalHomomorphism ↔ Continuous A ∧ IsOpenMap (Set.rangeFactorization A) := Iff.rfl

/-- Explicit openness characterization of `LinearMap.IsTopologicalHomomorphism`: a continuous linear
map $A \colon E \to F$ is a topological homomorphism if and only if for every open $U \subseteq E$
there exists an open $V \subseteq F$ with $A(U) = V \cap \operatorname{range}(A)$. -/
theorem isTopologicalHomomorphism_iff_forall_isOpen {A : E →ₗ[𝕜] F} :
    A.IsTopologicalHomomorphism ↔
      Continuous A ∧
        ∀ U : Set E, IsOpen U → ∃ V : Set F, IsOpen V ∧ A '' U = V ∩ Set.range A := by
  refine and_congr_right fun _ ↦ ⟨fun hopen U hU ↦ ?_, fun hopen U hU ↦ ?_⟩
  · obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp (hopen U hU)
    refine ⟨V, hV, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : Set.rangeFactorization A x ∈ Subtype.val ⁻¹' V :=
        hpre.symm ▸ Set.mem_image_of_mem _ hx
      exact ⟨hmem, Set.mem_range_self x⟩
    · rintro ⟨hyV, hyR⟩
      have hmem : (⟨y, hyR⟩ : Set.range A) ∈ Set.rangeFactorization A '' U :=
        hpre ▸ hyV
      rcases hmem with ⟨x, hx, hxy⟩
      exact ⟨x, hx, congr_arg Subtype.val hxy⟩
  · obtain ⟨V, hV, hAV⟩ := hopen U hU
    refine isOpen_induced_iff.mpr ⟨V, hV, ?_⟩
    ext ⟨y, hy⟩
    change y ∈ V ↔ ⟨y, hy⟩ ∈ Set.rangeFactorization A '' U
    constructor
    · intro hyV
      have hyU : y ∈ A '' U := hAV.symm ▸ ⟨hyV, hy⟩
      rcases hyU with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      have hyU : y ∈ A '' U := ⟨x, hx, congr_arg Subtype.val hxy⟩
      exact (hAV ▸ hyU).1

/-- Definitional unfolding of `LinearMap.IsInjectiveTopologicalHomomorphism`. -/
theorem isInjectiveTopologicalHomomorphism_def (A : E →ₗ[𝕜] F) :
    A.IsInjectiveTopologicalHomomorphism = (Continuous A ∧ Topology.IsEmbedding A) := rfl

/-- Characterization of `LinearMap.IsInjectiveTopologicalHomomorphism`. -/
@[simp, grind =]
theorem isInjectiveTopologicalHomomorphism_iff {A : E →ₗ[𝕜] F} :
    A.IsInjectiveTopologicalHomomorphism ↔ Continuous A ∧ Topology.IsEmbedding A := Iff.rfl

/-- A topological homomorphism is continuous. -/
protected theorem IsTopologicalHomomorphism.continuous {A : E →ₗ[𝕜] F}
    (hA : A.IsTopologicalHomomorphism) : Continuous A := hA.1

/-- A topological homomorphism is an open map onto its range equipped with the subspace topology. -/
protected theorem IsTopologicalHomomorphism.isOpenMap_rangeFactorization {A : E →ₗ[𝕜] F}
    (hA : A.IsTopologicalHomomorphism) : IsOpenMap (Set.rangeFactorization A) := hA.2

/-- Any continuous open linear map is a topological homomorphism. -/
protected theorem IsTopologicalHomomorphism.of_isOpenMap {A : E →ₗ[𝕜] F}
    (hcont : Continuous A) (hopen : IsOpenMap A) : A.IsTopologicalHomomorphism :=
  isTopologicalHomomorphism_iff_forall_isOpen.mpr
    ⟨hcont, fun U hU ↦
      ⟨A '' U, hopen U hU, (Set.inter_eq_left.mpr (Set.image_subset_range A U)).symm⟩⟩

/-- A surjective topological homomorphism is an open map onto its codomain. -/
protected theorem IsTopologicalHomomorphism.isOpenMap_of_surjective {A : E →ₗ[𝕜] F}
    (hA : A.IsTopologicalHomomorphism) (hsurj : Surjective A) : IsOpenMap A := by
  intro U hU
  obtain ⟨V, hV, hAV⟩ := (isTopologicalHomomorphism_iff_forall_isOpen.mp hA).2 U hU
  rw [hsurj.range_eq, Set.inter_univ] at hAV
  exact hAV ▸ hV

/-- Every topology-inducing linear map is a topological homomorphism. -/
protected theorem IsTopologicalHomomorphism.of_isInducing {A : E →ₗ[𝕜] F}
    (hA : Topology.IsInducing A) : A.IsTopologicalHomomorphism :=
  isTopologicalHomomorphism_iff_forall_isOpen.mpr ⟨hA.continuous, fun U hU ↦ by
    obtain ⟨V, hV, rfl⟩ := hA.isOpen_iff.mp hU
    exact ⟨V, hV, Set.image_preimage_eq_inter_range⟩⟩

/-- An injective topological homomorphism is topology-inducing. -/
protected theorem IsTopologicalHomomorphism.isInducing_of_injective {A : E →ₗ[𝕜] F}
    (hA : A.IsTopologicalHomomorphism) (hinj : Injective A) : Topology.IsInducing A := by
  refine Topology.IsInducing.mk (TopologicalSpace.ext_iff.mpr fun U ↦ ?_)
  rw [isOpen_induced_iff]
  refine ⟨fun hU ↦ ?_, ?_⟩
  · obtain ⟨V, hV, hAV⟩ := (isTopologicalHomomorphism_iff_forall_isOpen.mp hA).2 U hU
    refine ⟨V, hV, ?_⟩
    calc A ⁻¹' V = A ⁻¹' (V ∩ Set.range A) := by
          ext x; simp
      _ = A ⁻¹' (A '' U) := by rw [← hAV]
      _ = U := hinj.preimage_image U
  · rintro ⟨V, hV, rfl⟩
    exact hA.continuous.isOpen_preimage V hV

/-- An injective topological homomorphism is continuous. -/
protected theorem IsInjectiveTopologicalHomomorphism.continuous {A : E →ₗ[𝕜] F}
    (hA : A.IsInjectiveTopologicalHomomorphism) : Continuous A := hA.1

/-- An injective topological homomorphism is a topological embedding. -/
protected theorem IsInjectiveTopologicalHomomorphism.isEmbedding {A : E →ₗ[𝕜] F}
    (hA : A.IsInjectiveTopologicalHomomorphism) : Topology.IsEmbedding A := hA.2

/-- An injective topological homomorphism is topology-inducing. -/
protected theorem IsInjectiveTopologicalHomomorphism.isInducing {A : E →ₗ[𝕜] F}
    (hA : A.IsInjectiveTopologicalHomomorphism) : Topology.IsInducing A := hA.2.isInducing

/-- An injective topological homomorphism is injective. -/
protected theorem IsInjectiveTopologicalHomomorphism.injective {A : E →ₗ[𝕜] F}
    (hA : A.IsInjectiveTopologicalHomomorphism) : Injective A := hA.2.injective

/-- Every injective topological homomorphism is a topological homomorphism. -/
protected theorem IsInjectiveTopologicalHomomorphism.isTopologicalHomomorphism {A : E →ₗ[𝕜] F}
    (hA : A.IsInjectiveTopologicalHomomorphism) : A.IsTopologicalHomomorphism :=
  IsTopologicalHomomorphism.of_isInducing hA.isInducing

/-- A topological homomorphism that is injective is an injective topological homomorphism. -/
protected theorem IsTopologicalHomomorphism.isInjectiveTopologicalHomomorphism {A : E →ₗ[𝕜] F}
    (hA : A.IsTopologicalHomomorphism) (hinj : Injective A) :
    A.IsInjectiveTopologicalHomomorphism :=
  ⟨hA.continuous, ⟨hA.isInducing_of_injective hinj, hinj⟩⟩

/-- A linear map is an injective topological homomorphism if and only if it is both a topological
homomorphism and injective. -/
theorem isInjectiveTopologicalHomomorphism_iff_isTopologicalHomomorphism_and_injective
    {A : E →ₗ[𝕜] F} :
    A.IsInjectiveTopologicalHomomorphism ↔ A.IsTopologicalHomomorphism ∧ Injective A :=
  ⟨fun h ↦ ⟨h.isTopologicalHomomorphism, h.injective⟩,
    fun ⟨h, hinj⟩ ↦ h.isInjectiveTopologicalHomomorphism hinj⟩

/-- The identity linear map is an injective topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_id :
    (LinearMap.id : E →ₗ[𝕜] E).IsInjectiveTopologicalHomomorphism :=
  ⟨continuous_id, IsEmbedding.id⟩

/-- The identity linear map is a topological homomorphism. -/
theorem isTopologicalHomomorphism_id :
    (LinearMap.id : E →ₗ[𝕜] E).IsTopologicalHomomorphism :=
  isInjectiveTopologicalHomomorphism_id.isTopologicalHomomorphism

/-- The zero linear map between any topological modules is a topological homomorphism. -/
theorem isTopologicalHomomorphism_zero :
    (0 : E →ₗ[𝕜] F).IsTopologicalHomomorphism := by
  refine isTopologicalHomomorphism_iff_forall_isOpen.mpr ⟨continuous_const, fun U _ ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, isOpen_empty, by simp⟩
  · refine ⟨Set.univ, isOpen_univ, ?_⟩
    ext y
    simp only [Set.mem_image, LinearMap.zero_apply, Set.univ_inter, Set.mem_range]
    exact ⟨fun ⟨x', _, hy⟩ ↦ ⟨x', hy⟩, fun ⟨_, hy⟩ ↦ ⟨x, hx, hy⟩⟩

/-- A continuous linear map admitting a continuous linear right inverse is an open map and hence a
topological homomorphism. -/
protected theorem IsTopologicalHomomorphism.of_rightInverse [ContinuousAdd E] [ContinuousSub F]
    {A : E →ₗ[𝕜] F} (hA : Continuous A) (s : F →ₗ[𝕜] E) (hs : Continuous s)
    (hsec : ∀ y : F, A (s y) = y) : A.IsTopologicalHomomorphism := by
  refine IsTopologicalHomomorphism.of_isOpenMap hA fun U hU ↦ isOpen_iff_mem_nhds.mpr ?_
  rintro y ⟨x, hx, rfl⟩
  let g : F → E := fun z ↦ x + s (z - A x)
  have hg : Continuous g := continuous_const.add (hs.comp (continuous_id.sub continuous_const))
  have hmem : g ⁻¹' U ∈ 𝓝 (A x) :=
    (hg.isOpen_preimage U hU).mem_nhds (by simp [g, hx])
  refine Filter.mem_of_superset hmem fun z hz ↦ ⟨g z, hz, ?_⟩
  simp [g, hsec]

/-- Composition of topological homomorphisms when the first map is surjective. -/
theorem IsTopologicalHomomorphism.comp_of_surjective {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] {B : F →ₗ[𝕜] G} {A : E →ₗ[𝕜] F}
    (hB : B.IsTopologicalHomomorphism) (hA : A.IsTopologicalHomomorphism)
    (hsurj : Surjective A) : (B.comp A).IsTopologicalHomomorphism := by
  refine isTopologicalHomomorphism_iff_forall_isOpen.mpr
    ⟨hB.continuous.comp hA.continuous, fun U hU ↦ ?_⟩
  have hAU : IsOpen (A '' U) := hA.isOpenMap_of_surjective hsurj U hU
  obtain ⟨W, hW, hBAU⟩ := (isTopologicalHomomorphism_iff_forall_isOpen.mp hB).2 (A '' U) hAU
  refine ⟨W, hW, ?_⟩
  have hrange : Set.range (B.comp A) = Set.range B := by
    ext z; simp only [Set.mem_range, LinearMap.comp_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨A x, hx⟩, fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := hsurj y; ⟨x, hx.symm ▸ hy⟩⟩
  rw [hrange, ← hBAU, LinearMap.coe_comp, Set.image_comp]

/-- Composition of a topological homomorphism with a topology-inducing linear map on the left. -/
theorem IsTopologicalHomomorphism.comp_of_isInducing {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] {B : F →ₗ[𝕜] G} {A : E →ₗ[𝕜] F}
    (hB : Topology.IsInducing B) (hA : A.IsTopologicalHomomorphism) :
    (B.comp A).IsTopologicalHomomorphism := by
  refine isTopologicalHomomorphism_iff_forall_isOpen.mpr
    ⟨hB.continuous.comp hA.continuous, fun U hU ↦ ?_⟩
  obtain ⟨V, hV, hAU⟩ := (isTopologicalHomomorphism_iff_forall_isOpen.mp hA).2 U hU
  obtain ⟨W, hW, rfl⟩ := hB.isOpen_iff.mp hV
  refine ⟨W, hW, ?_⟩
  rw [LinearMap.coe_comp, Set.image_comp, hAU]
  ext z
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_range,
    Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨hyW, ⟨x, rfl⟩⟩, rfl⟩
    exact ⟨hyW, x, rfl⟩
  · rintro ⟨hzW, x, rfl⟩
    exact ⟨A x, ⟨hzW, x, rfl⟩, rfl⟩

/-- Composition of injective topological homomorphisms is an injective topological homomorphism. -/
theorem IsInjectiveTopologicalHomomorphism.comp {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] {B : F →ₗ[𝕜] G} {A : E →ₗ[𝕜] F}
    (hB : B.IsInjectiveTopologicalHomomorphism) (hA : A.IsInjectiveTopologicalHomomorphism) :
    (B.comp A).IsInjectiveTopologicalHomomorphism :=
  ⟨hB.continuous.comp hA.continuous, hB.isEmbedding.comp hA.isEmbedding⟩

/-- Neighbourhood-of-zero characterization of topological homomorphisms between topological additive
groups: a continuous linear map $A \colon E \to F$ is a topological homomorphism if and only if for
every neighbourhood $U$ of $0$ in $E$ there is a neighbourhood $V$ of $0$ in $F$ with
$V \cap \operatorname{range}(A) \subseteq A(U)$. -/
theorem isTopologicalHomomorphism_iff_nhds_zero [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    {A : E →ₗ[𝕜] F} :
    A.IsTopologicalHomomorphism ↔
      Continuous A ∧
        ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : F), V ∩ Set.range A ⊆ A '' U := by
  rw [isTopologicalHomomorphism_iff_forall_isOpen]
  refine and_congr_right fun _ ↦ ⟨fun hopen U hU ↦ ?_, fun h0 U hU ↦ ?_⟩
  · obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := mem_nhds_iff.mp hU
    obtain ⟨V, hV_open, hAV⟩ := hopen U₀ hU₀_open
    have h0V : (0 : F) ∈ V := by
      have h0img : (0 : F) ∈ A '' U₀ := ⟨0, h0U₀, map_zero A⟩
      exact (hAV ▸ h0img).1
    exact ⟨V, hV_open.mem_nhds h0V, hAV ▸ Set.image_mono hU₀_sub⟩
  · have hopen_rf : IsOpen (Set.rangeFactorization A '' U) := by
      refine isOpen_iff_mem_nhds.mpr ?_
      rintro ⟨y, hy⟩ ⟨x, hx, hxy⟩
      have hAx : A x = y := congr_arg Subtype.val hxy
      have hU₀ : (fun u : E ↦ x + u) ⁻¹' U ∈ 𝓝 (0 : E) :=
        (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
      obtain ⟨V, hV, hVsub⟩ := h0 _ hU₀
      have hW : (fun z : F ↦ z - y) ⁻¹' V ∈ 𝓝 y :=
        (continuous_sub_right y).continuousAt.preimage_mem_nhds (by simpa using hV)
      have hW_sub : Subtype.val ⁻¹' ((fun z : F ↦ z - y) ⁻¹' V) ∈ 𝓝 (⟨y, hy⟩ : Set.range A) :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds hW
      refine Filter.mem_of_superset hW_sub ?_
      rintro ⟨z, hz⟩ hzV
      rcases hz with ⟨x', rfl⟩
      have hdiff_range : A x' - y ∈ Set.range A := ⟨x' - x, by simp [map_sub, hAx]⟩
      obtain ⟨u, hu, hAu⟩ := hVsub ⟨hzV, hdiff_range⟩
      refine ⟨x + u, hu, Subtype.ext ?_⟩
      change A (x + u) = A x'
      rw [map_add, hAx, hAu, add_sub_cancel]
    obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp hopen_rf
    refine ⟨V, hV, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : Set.rangeFactorization A x ∈ Subtype.val ⁻¹' V :=
        hpre.symm ▸ Set.mem_image_of_mem _ hx
      exact ⟨hmem, Set.mem_range_self x⟩
    · rintro ⟨hyV, hyR⟩
      rcases (hpre ▸ hyV : (⟨y, hyR⟩ : Set.range A) ∈ Set.rangeFactorization A '' U) with
        ⟨x, hx, hxy⟩
      exact ⟨x, hx, congr_arg Subtype.val hxy⟩

/-- Quotient characterization of topological homomorphisms (Bourbaki / Köthe): when addition on $E$
is continuous, $A \colon E \to F$ is a topological homomorphism if and only if the induced linear
injection `(LinearMap.ker A).liftQ A le_rfl : E ⧸ LinearMap.ker A →ₗ[𝕜] F` is an injective
topological homomorphism. -/
theorem isTopologicalHomomorphism_iff_liftQ [ContinuousAdd E] {A : E →ₗ[𝕜] F} :
    A.IsTopologicalHomomorphism ↔
      ((LinearMap.ker A).liftQ A le_rfl).IsInjectiveTopologicalHomomorphism := by
  let Abar : (E ⧸ LinearMap.ker A) →ₗ[𝕜] F := (LinearMap.ker A).liftQ A le_rfl
  have hq : IsOpenQuotientMap (LinearMap.ker A).mkQ := Submodule.isOpenQuotientMap_mkQ _
  have hinj : Injective Abar :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ le_rfl le_rfl)
  have hcomp_fun : (A : E → F) = Abar ∘ (LinearMap.ker A).mkQ := by ext x; rfl
  have hrange : Set.range Abar = Set.range A := by
    ext y; simp only [Set.mem_range]
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := hq.surjective q
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(LinearMap.ker A).mkQ x, rfl⟩
  change A.IsTopologicalHomomorphism ↔ Abar.IsInjectiveTopologicalHomomorphism
  rw [isInjectiveTopologicalHomomorphism_iff_isTopologicalHomomorphism_and_injective,
    and_iff_left hinj,
    isTopologicalHomomorphism_iff_forall_isOpen, isTopologicalHomomorphism_iff_forall_isOpen]
  have hcont : Continuous A ↔ Continuous Abar := by
    rw [← hq.continuous_comp_iff, ← hcomp_fun]
  refine and_congr hcont ⟨fun hopen W hW ↦ ?_, fun hopen U hU ↦ ?_⟩
  · obtain ⟨V, hV, hAV⟩ := hopen ((LinearMap.ker A).mkQ ⁻¹' W) (hq.continuous.isOpen_preimage W hW)
    refine ⟨V, hV, ?_⟩
    have himg : Abar '' W = A '' ((LinearMap.ker A).mkQ ⁻¹' W) := by
      rw [hcomp_fun, Set.image_comp, Set.image_preimage_eq W hq.surjective]
    rw [himg, hAV, hrange]
  · obtain ⟨V, hV, hAV⟩ := hopen ((LinearMap.ker A).mkQ '' U) (hq.isOpenMap U hU)
    refine ⟨V, hV, ?_⟩
    have himg : A '' U = Abar '' ((LinearMap.ker A).mkQ '' U) := by
      rw [hcomp_fun, Set.image_comp]
    rw [himg, hAV, hrange]

end HomomorphismDefs

section HomomorphismPullbacks

variable {𝕜 E F ι : Type*} [AddCommGroup E] [AddCommGroup F]
  [TopologicalSpace E] [TopologicalSpace F]

/-- When `WithSeminorms p` holds on $F$, a linear map $A \colon E \to F$ is topology-inducing if
and only if the pullback seminorm family `p.comp A` generates the topology of $E$. -/
theorem isInducing_iff_withSeminorms_comp [NormedField 𝕜] [Module 𝕜 E] [Module 𝕜 F]
    {p : SeminormFamily 𝕜 F ι} (hp : WithSeminorms p) (A : E →ₗ[𝕜] F) :
    Topology.IsInducing A ↔ WithSeminorms (p.comp A) := by
  refine ⟨fun hA ↦ hA.withSeminorms hp, fun hcomp ↦ ?_⟩
  have hind : WithSeminorms (topology := TopologicalSpace.induced A inferInstance) (p.comp A) :=
    A.withSeminorms_induced hp
  exact ⟨hcomp.withSeminorms_eq.trans
    (WithSeminorms.withSeminorms_eq (t := TopologicalSpace.induced A inferInstance) hind).symm⟩

/-- Pullback of a fundamental seminorm system along a topology-inducing linear map into a
polynormable space. -/
theorem isFundamentalSeminormSystem_comp_of_isInducing [NontriviallyNormedField 𝕜]
    [Module 𝕜 E] [Module 𝕜 F] [PolynormableSpace 𝕜 F]
    {p : SeminormFamily 𝕜 F ι} {A : E →ₗ[𝕜] F}
    (hA : Topology.IsInducing A) (hp : IsFundamentalSeminormSystem p) :
    IsFundamentalSeminormSystem (p.comp A) := by
  refine ⟨fun i ↦ (hp.continuous i).comp hA.continuous, fun q hq ↦ ?_⟩
  obtain ⟨q₂, hq₂, hq_le⟩ := Seminorm.exists_le_comp_of_isInducing hq hA
  obtain ⟨i, C, hC, hq₂_le⟩ := hp.exists_le_smul hq₂
  exact ⟨i, C, hC, hq_le.trans fun x ↦ by
    simpa [Seminorm.comp_apply, SeminormFamily.comp_apply] using hq₂_le (A x)⟩

namespace IsInjectiveTopologicalHomomorphism

/-- Pullback of `WithSeminorms` along an injective topological homomorphism. -/
theorem withSeminorms_comp [NormedField 𝕜] [Module 𝕜 E]
    [Module 𝕜 F] {p : SeminormFamily 𝕜 F ι} {A : E →ₗ[𝕜] F}
    (hA : A.IsInjectiveTopologicalHomomorphism) (hp : WithSeminorms p) : WithSeminorms (p.comp A) :=
  hA.isInducing.withSeminorms hp

/-- Pullback of a fundamental seminorm system along an injective topological homomorphism into a
polynormable space. -/
theorem isFundamentalSeminormSystem_comp
    [NontriviallyNormedField 𝕜] [Module 𝕜 E] [Module 𝕜 F] [PolynormableSpace 𝕜 F]
    {p : SeminormFamily 𝕜 F ι} {A : E →ₗ[𝕜] F}
    (hA : A.IsInjectiveTopologicalHomomorphism) (hp : IsFundamentalSeminormSystem p) :
    IsFundamentalSeminormSystem (p.comp A) :=
  isFundamentalSeminormSystem_comp_of_isInducing hA.isInducing hp

/-- Pullback of a fundamental seminorm system along an injective topological homomorphism into a
locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem isFundamentalSeminormSystem_comp_of_locallyConvex
    [RCLike 𝕜] [Module 𝕜 E] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]
    {p : SeminormFamily 𝕜 F ι} {A : E →ₗ[𝕜] F}
    (hA : A.IsInjectiveTopologicalHomomorphism) (hp : IsFundamentalSeminormSystem p) :
    IsFundamentalSeminormSystem (p.comp A) := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 F := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 F := LocallyConvexSpace.toPolynormableSpace
  exact hA.isFundamentalSeminormSystem_comp hp

end IsInjectiveTopologicalHomomorphism

namespace IsTopologicalHomomorphism

/-- Pullback of `WithSeminorms` along a topological homomorphism to the quotient `E ⧸ ker A`. -/
theorem withSeminorms_comp_liftQ [NormedField 𝕜] [Module 𝕜 E] [Module 𝕜 F] [ContinuousAdd E]
    {p : SeminormFamily 𝕜 F ι} {A : E →ₗ[𝕜] F}
    (hA : A.IsTopologicalHomomorphism) (hp : WithSeminorms p) :
    WithSeminorms (p.comp ((LinearMap.ker A).liftQ A le_rfl)) :=
  (isTopologicalHomomorphism_iff_liftQ.mp hA).withSeminorms_comp hp

/-- Pullback of a fundamental seminorm system along a topological homomorphism into a polynormable
space, yielding a fundamental seminorm system on the quotient `E ⧸ ker A`. -/
theorem isFundamentalSeminormSystem_comp_liftQ [NontriviallyNormedField 𝕜]
    [Module 𝕜 E] [Module 𝕜 F] [ContinuousAdd E] [PolynormableSpace 𝕜 F]
    {p : SeminormFamily 𝕜 F ι} {A : E →ₗ[𝕜] F}
    (hA : A.IsTopologicalHomomorphism) (hp : IsFundamentalSeminormSystem p) :
    IsFundamentalSeminormSystem (p.comp ((LinearMap.ker A).liftQ A le_rfl)) :=
  (isTopologicalHomomorphism_iff_liftQ.mp hA).isFundamentalSeminormSystem_comp hp

/-- Pullback of a fundamental seminorm system along a topological homomorphism into a locally
convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, yielding a fundamental seminorm
system on the quotient `E ⧸ ker A`. -/
theorem isFundamentalSeminormSystem_comp_liftQ_of_locallyConvex [RCLike 𝕜]
    [Module 𝕜 E] [Module 𝕜 F] [ContinuousAdd E] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]
    {p : SeminormFamily 𝕜 F ι} {A : E →ₗ[𝕜] F}
    (hA : A.IsTopologicalHomomorphism) (hp : IsFundamentalSeminormSystem p) :
    IsFundamentalSeminormSystem (p.comp ((LinearMap.ker A).liftQ A le_rfl)) :=
  (isTopologicalHomomorphism_iff_liftQ.mp hA).isFundamentalSeminormSystem_comp_of_locallyConvex hp

end IsTopologicalHomomorphism

end HomomorphismPullbacks

end LinearMap

/-- Positive witness: the identity map on `EuclideanSpace ℝ (Fin 2)` is an injective topological
homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_id_euclideanSpace :
    (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)).IsInjectiveTopologicalHomomorphism :=
  LinearMap.isInjectiveTopologicalHomomorphism_id

/-- Positive witness: the zero map on `EuclideanSpace ℝ (Fin 2)` is a topological homomorphism
(open onto its trivial range `{0}`). -/
theorem isTopologicalHomomorphism_zero_euclideanSpace :
    (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)).IsTopologicalHomomorphism :=
  LinearMap.isTopologicalHomomorphism_zero

/-- Negative witness: the zero map on `EuclideanSpace ℝ (Fin 2)` is not an injective topological
homomorphism. -/
theorem not_isInjectiveTopologicalHomomorphism_zero_euclideanSpace :
    ¬ (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)).IsInjectiveTopologicalHomomorphism := by
  intro h
  have h0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 :=
    h.injective rfl
  simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0

/-- Positive witness: the first coordinate projection `EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ` is a
topological homomorphism (continuous and open onto `ℝ`). -/
theorem isTopologicalHomomorphism_proj_euclideanSpace :
    (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)).IsTopologicalHomomorphism := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let s : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e₀
  refine LinearMap.IsTopologicalHomomorphism.of_rightInverse
    (EuclideanSpace.proj (0 : Fin 2)).continuous s
    (by
      change Continuous (fun r : ℝ ↦ r • e₀)
      exact continuous_id.smul continuous_const)
    fun y ↦ by simp [s, e₀]

/-- Negative witness: the first coordinate projection `EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ` is not an
injective topological homomorphism. -/
theorem not_isInjectiveTopologicalHomomorphism_proj_euclideanSpace :
    ¬ (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)).IsInjectiveTopologicalHomomorphism := by
  intro h
  have h0 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 :=
    h.injective (by simp)
  simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0

end FundamentalSystemAndHomomorphism

section CountableFinalAndStepBall

namespace TauCeti.FinalLocallyConvexTopology

section RCLikeLocallyConvex

variable {ι : Type*} {E : ι → Type*} {F : Type*} {𝕜 : Type*} [RCLike 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  (f : ∀ i, E i →ₗ[𝕜] F)

/-- The final locally convex topology generated by $\mathbb{K}$-linear maps over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is locally convex over $\mathbb{K}$. -/
theorem locallyConvexSpace :
    @LocallyConvexSpace 𝕜 F _ _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  exact LocallyConvexSpace.of_real

end RCLikeLocallyConvex

section RCLikeExtensions

variable {ι : Type*} {E : ι → Type*} {F : Type*} {𝕜 : Type*} [RCLike 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, ContinuousSMul 𝕜 (E i)]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  (f : ∀ i, E i →ₗ[𝕜] F)

/-- Scalar multiplication by $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is jointly continuous
for the final locally convex topology generated by $\mathbb{K}$-linear maps `f i`. -/
theorem continuousSMul :
    @ContinuousSMul 𝕜 F _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  let mulI : F →ₗ[ℝ] F :=
    { toFun x := (RCLike.I : 𝕜) • x
      map_add' x y := smul_add _ x y
      map_smul' r x := by
        simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, mul_comm] }
  have hmulI : Continuous mulI := by
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun i ↦ (f i).restrictScalars ℝ) mulI]
    intro i
    have hi : Continuous (fun y : E i ↦ (RCLike.I : 𝕜) • y) := continuous_const_smul (RCLike.I : 𝕜)
    simpa [mulI, Function.comp_def, (f i).map_smul] using
      (TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (f j).restrictScalars ℝ) i).comp hi
  refine ⟨?_⟩
  have hdecomp : (fun p : 𝕜 × F ↦ p.1 • p.2) =
      fun p : 𝕜 × F ↦ (RCLike.re p.1 : ℝ) • p.2 + (RCLike.im p.1 : ℝ) • mulI p.2 := by
    ext ⟨c, x⟩
    dsimp only [mulI, LinearMap.coe_mk, AddHom.coe_mk]
    calc c • x = ((RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * RCLike.I) • x := by
          rw [RCLike.re_add_im c]
      _ = (RCLike.re c : 𝕜) • x + ((RCLike.im c : 𝕜) * RCLike.I) • x := add_smul _ _ x
      _ = (RCLike.re c : ℝ) • x + (RCLike.im c : ℝ) • ((RCLike.I : 𝕜) • x) := by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ← smul_smul,
            RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [hdecomp]
  exact ((RCLike.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((RCLike.continuous_im.comp continuous_fst).smul (hmulI.comp continuous_snd))

/-- The final locally convex topology generated by $\mathbb{K}$-linear maps over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is polynormable over $\mathbb{K}$. -/
theorem polynormableSpace :
    @PolynormableSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  let _ : ContinuousSMul 𝕜 F := continuousSMul f
  let _ : LocallyConvexSpace 𝕜 F := locallyConvexSpace f
  exact LocallyConvexSpace.toPolynormableSpace

end RCLikeExtensions

section RCLikeContinuousSeminorm

variable {ι : Type*} {E : ι → Type*} {F : Type*} {𝕜 : Type*} [RCLike 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  (f : ∀ i, E i →ₗ[𝕜] F)

/-- Universal continuity criterion for $\mathbb{K}$-seminorms on a final locally convex topology:
a seminorm $q$ on $F$ is continuous if and only if each pullback $q \circ f_i$ is continuous on
$E_i$. -/
theorem continuous_seminorm_iff [∀ i, IsTopologicalAddGroup (E i)] (q : Seminorm 𝕜 F) :
    @Continuous F ℝ
        (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) _ q ↔
      ∀ i, Continuous (q.comp (f i)) := by
  let tF := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  refine ⟨fun hq i ↦ hq.comp
      (TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (f j).restrictScalars ℝ) i),
    fun hq ↦ ?_⟩
  let qFam : SeminormFamily 𝕜 F Unit := fun _ ↦ q
  let tq : TopologicalSpace F := qFam.moduleFilterBasis.topology
  have hle : tF ≤ tq := by
    let _ : TopologicalSpace F := tq
    have hw : WithSeminorms qFam := ⟨rfl⟩
    have : IsTopologicalAddGroup F := hw.isTopologicalAddGroup
    have : ContinuousSMul 𝕜 F := hw.continuousSMul
    have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
    have : LocallyConvexSpace ℝ F := hw.toLocallyConvexSpace
    rw [TauCeti.FinalLocallyConvexTopology.le_iff _ tq]
    intro i
    refine continuous_of_continuousAt_zero (f i) ?_
    rw [ContinuousAt, map_zero, hw.hasBasis_zero_ball.tendsto_right_iff]
    rintro ⟨s, r⟩ (hr : 0 < r)
    refine Filter.mem_of_superset (Seminorm.ball_mem_nhds (hq i) hr) fun x hx ↦ ?_
    have hsup_le : s.sup qFam ≤ q := Finset.sup_le fun _ _ ↦ le_rfl
    exact (s.sup qFam).mem_ball_zero.mpr
      ((hsup_le (f i x)).trans_lt ((q.comp (f i)).mem_ball_zero.mp hx))
  have hq_cont_tq : @Continuous F ℝ tq _ q := by
    let _ : TopologicalSpace F := tq
    have hw : WithSeminorms qFam := ⟨rfl⟩
    exact hw.continuous_seminorm ()
  exact continuous_le_dom hle hq_cont_tq

end RCLikeContinuousSeminorm

section RCLikeNormedExtensions

variable {ι : Type*} {E : ι → Type*} {F : Type*} {𝕜 : Type*} [RCLike 𝕜]
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, Module ℝ (E i)] [∀ i, IsScalarTower ℝ 𝕜 (E i)]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  (f : ∀ i, E i →ₗ[𝕜] F)

/-- Normed-step characterization of continuous $\mathbb{K}$-seminorms on a final locally convex
topology of normed spaces: $q$ is continuous if and only if $q$ is bounded on each step image
$f_i(\overline{B}(0, 1))$. -/
theorem continuous_seminorm_iff_bddAbove_image (q : Seminorm 𝕜 F) :
    @Continuous F ℝ
        (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) _ q ↔
      ∀ i, BddAbove (q '' (f i '' Metric.closedBall 0 1)) := by
  rw [continuous_seminorm_iff]
  refine forall_congr' fun i ↦ ⟨fun hq ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · obtain ⟨C, _, hC⟩ := Seminorm.bound_of_continuous_normedSpace (q.comp (f i)) hq
    refine ⟨C, forall_mem_image.mpr ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (hC x).trans (mul_le_of_le_one_right (by positivity) hx)
  · refine Seminorm.continuous' (r := max M 1)
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun x hx ↦ ?_)
    rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply]
    exact (hM (mem_image_of_mem q (mem_image_of_mem (f i) hx))).trans (le_max_left M 1)

/-- Every image $f_i(\overline{B}(0, r))$ of a normed-space closed ball is von Neumann bounded in
`TauCeti.finalLocallyConvexTopology`. -/
theorem isVonNBounded_image_closedBall (i : ι) (r : ℝ) :
    @Bornology.IsVonNBounded 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun j ↦ (f j).restrictScalars ℝ)
      (f i '' Metric.closedBall 0 r) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun j ↦ (f j).restrictScalars ℝ
  let fi : E i →L[𝕜] F :=
    ⟨f i, TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (f j).restrictScalars ℝ) i⟩
  exact (NormedSpace.isVonNBounded_closedBall 𝕜 (E i) r).image fi

end RCLikeNormedExtensions

section RealExtensions

/-- Universal continuity criterion for real seminorms on `TauCeti.finalLocallyConvexTopology`. -/
theorem continuous_seminorm_iff_real {ι : Type*} {E : ι → Type*} {F : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)]
    [AddCommGroup F] [Module ℝ F] (f : ∀ i, E i →ₗ[ℝ] F) (q : Seminorm ℝ F) :
    @Continuous F ℝ (TauCeti.finalLocallyConvexTopology f) _ q ↔
      ∀ i, Continuous (q.comp (f i)) := by
  have hf : f = fun i ↦ (f i).restrictScalars ℝ := funext fun i ↦ rfl
  rw [hf]
  exact continuous_seminorm_iff f q

/-- Real normed-step characterization of continuous seminorms on
`TauCeti.finalLocallyConvexTopology`. -/
theorem continuous_seminorm_iff_bddAbove_image_real {ι : Type*} {E : ι → Type*} {F : Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [AddCommGroup F] [Module ℝ F] (f : ∀ i, E i →ₗ[ℝ] F) (q : Seminorm ℝ F) :
    @Continuous F ℝ (TauCeti.finalLocallyConvexTopology f) _ q ↔
      ∀ i, BddAbove (q '' (f i '' Metric.closedBall 0 1)) := by
  have hf : f = fun i ↦ (f i).restrictScalars ℝ := funext fun i ↦ rfl
  rw [hf]
  exact continuous_seminorm_iff_bddAbove_image f q

end RealExtensions

end TauCeti.FinalLocallyConvexTopology

section StepBallCriterion

section StepBallBase

variable {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]

/-- **Step-ball decomposition fundamental seminorm criterion**: if every $p_i$ is continuous,
every continuous seminorm $q$ is bounded above on every `stepSet k`, and for every scale
$\varepsilon_k \in (0, 1]$ some sublevel $\{p_i \le r\}$ ($r > 0$) lies in the closure of finite
sums $\sum_{k < K} \varepsilon_k b_k$ ($b_k \in \mathrm{stepSet}_k$), then $(p_i)_{i \in \iota}$
is a fundamental system of seminorms. -/
theorem isFundamentalSeminormSystem_of_stepBall_decomp (stepSet : ℕ → Set E)
    {p : SeminormFamily 𝕜 E ι} (hp_cont : ∀ i, Continuous (p i))
    (h_bdd : ∀ q : Seminorm 𝕜 E, Continuous q → ∀ k : ℕ, BddAbove (q '' stepSet k))
    (hdecomp : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k ∧ ε k ≤ 1) →
      ∃ i : ι, ∃ r : ℝ, 0 < r ∧ ∀ x : E, p i x ≤ r →
        x ∈ closure { y : E | ∃ K : ℕ, ∃ b : ℕ → E,
          (∀ k < K, b k ∈ stepSet k) ∧ y = ∑ k ∈ Finset.range K, ε k • b k }) :
    IsFundamentalSeminormSystem p := by
  refine IsFundamentalSeminormSystem.of_sublevel_le_one hp_cont fun q hq ↦ ?_
  classical
  have hM : ∀ k, ∃ M : ℝ, ∀ b ∈ stepSet k, q b ≤ M := fun k ↦
    let ⟨M, hM⟩ := h_bdd q hq k; ⟨M, fun b hb ↦ hM (mem_image_of_mem q hb)⟩
  let M : ℕ → ℝ := fun k ↦ Classical.choose (hM k)
  let ε : ℕ → ℝ := fun k ↦ min 1 ((1 / 2 : ℝ) ^ (k + 1) / (max (M k) 0 + 1))
  have hε : ∀ k, 0 < ε k ∧ ε k ≤ 1 := fun k ↦
    ⟨lt_min one_pos (div_pos (by positivity) (by positivity)), min_le_left _ _⟩
  obtain ⟨i, r, hr, hsub⟩ := hdecomp ε hε
  refine ⟨i, r, hr, fun x hx ↦ ?_⟩
  have hgeom : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ K := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  have hS_sub : { y : E | ∃ K : ℕ, ∃ b : ℕ → E,
      (∀ k < K, b k ∈ stepSet k) ∧ y = ∑ k ∈ Finset.range K, ε k • b k } ⊆ {y : E | q y ≤ 1} := by
    rintro y ⟨K, b, hb, rfl⟩
    calc q (∑ k ∈ Finset.range K, ε k • b k)
        ≤ ∑ k ∈ Finset.range K, q (ε k • b k) :=
          Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _
      _ ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) := Finset.sum_le_sum fun k hk ↦ by
          have hqb_le : q (b k) ≤ max (M k) 0 + 1 :=
            (Classical.choose_spec (hM k) (b k) (hb k (Finset.mem_range.mp hk))).trans
              ((le_max_left _ _).trans (lt_add_one _).le)
          have hden_pos : 0 < max (M k) 0 + 1 := by positivity
          calc q (ε k • b k) = ε k * q (b k) := by
                rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
                  abs_of_pos (hε k).1]
            _ ≤ ((1 / 2 : ℝ) ^ (k + 1) / (max (M k) 0 + 1)) * (max (M k) 0 + 1) :=
                mul_le_mul (min_le_right _ _) hqb_le (apply_nonneg q _) (by positivity)
            _ = (1 / 2 : ℝ) ^ (k + 1) := div_mul_cancel₀ _ hden_pos.ne'
      _ ≤ 1 := by rw [hgeom K]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
  exact closure_minimal hS_sub (isClosed_le hq continuous_const) (hsub x hx)

/-- Step-ball decomposition implies `WithSeminorms p` on any locally convex space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem withSeminorms_of_stepBall_decomp [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] (stepSet : ℕ → Set E) {p : SeminormFamily 𝕜 E ι}
    (hp_cont : ∀ i, Continuous (p i))
    (h_bdd : ∀ q : Seminorm 𝕜 E, Continuous q → ∀ k : ℕ, BddAbove (q '' stepSet k))
    (hdecomp : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k ∧ ε k ≤ 1) →
      ∃ i : ι, ∃ r : ℝ, 0 < r ∧ ∀ x : E, p i x ≤ r →
        x ∈ closure { y : E | ∃ K : ℕ, ∃ b : ℕ → E,
          (∀ k < K, b k ∈ stepSet k) ∧ y = ∑ k ∈ Finset.range K, ε k • b k }) :
    WithSeminorms p :=
  (isFundamentalSeminormSystem_of_stepBall_decomp stepSet hp_cont h_bdd
    hdecomp).withSeminorms_of_locallyConvex

end StepBallBase

section StepBallPullback

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]

/-- Pullback of the step-ball decomposition criterion along an injective topological homomorphism
$A \colon E \to F$ into a locally convex space $F$. -/
theorem isFundamentalSeminormSystem_comp_of_stepBall_decomp
    (A : E →L[𝕜] F) (hA : A.toLinearMap.IsInjectiveTopologicalHomomorphism)
    (stepSet : ℕ → Set F) {p : SeminormFamily 𝕜 F ι} (hp_cont : ∀ i, Continuous (p i))
    (h_bdd : ∀ q : Seminorm 𝕜 F, Continuous q → ∀ k : ℕ, BddAbove (q '' stepSet k))
    (hdecomp : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k ∧ ε k ≤ 1) →
      ∃ i : ι, ∃ r : ℝ, 0 < r ∧ ∀ y : F, p i y ≤ r →
        y ∈ closure { z : F | ∃ K : ℕ, ∃ b : ℕ → F,
          (∀ k < K, b k ∈ stepSet k) ∧ z = ∑ k ∈ Finset.range K, ε k • b k }) :
    IsFundamentalSeminormSystem (p.comp A.toLinearMap) :=
  hA.isFundamentalSeminormSystem_comp_of_locallyConvex
    (isFundamentalSeminormSystem_of_stepBall_decomp stepSet hp_cont h_bdd hdecomp)

/-- Pullback of `WithSeminorms` from the step-ball decomposition criterion along an injective
topological homomorphism $A \colon E \to F$. -/
theorem withSeminorms_comp_of_stepBall_decomp
    (A : E →L[𝕜] F) (hA : A.toLinearMap.IsInjectiveTopologicalHomomorphism)
    (stepSet : ℕ → Set F) {p : SeminormFamily 𝕜 F ι} (hp_cont : ∀ i, Continuous (p i))
    (h_bdd : ∀ q : Seminorm 𝕜 F, Continuous q → ∀ k : ℕ, BddAbove (q '' stepSet k))
    (hdecomp : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k ∧ ε k ≤ 1) →
      ∃ i : ι, ∃ r : ℝ, 0 < r ∧ ∀ y : F, p i y ≤ r →
        y ∈ closure { z : F | ∃ K : ℕ, ∃ b : ℕ → F,
          (∀ k < K, b k ∈ stepSet k) ∧ z = ∑ k ∈ Finset.range K, ε k • b k }) :
    WithSeminorms (p.comp A.toLinearMap) :=
  hA.withSeminorms_comp (withSeminorms_of_stepBall_decomp stepSet hp_cont h_bdd hdecomp)

end StepBallPullback

section StepBallFinal

variable {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*} {F ι : Type*}
  [∀ k, SeminormedAddCommGroup (B k)] [∀ k, NormedSpace 𝕜 (B k)]
  [∀ k, Module ℝ (B k)] [∀ k, IsScalarTower ℝ 𝕜 (B k)]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- Specialization of the step-ball decomposition criterion directly to a countable
`TauCeti.finalLocallyConvexTopology` of normed spaces $(B_k)_{k \in \mathbb{N}}$. -/
theorem TauCeti.FinalLocallyConvexTopology.isFundamentalSeminormSystem_of_stepBall_decomp
    (f : ∀ k, B k →ₗ[𝕜] F) {p : SeminormFamily 𝕜 F ι}
    (hp_cont : ∀ i,
      @Continuous F ℝ (TauCeti.finalLocallyConvexTopology fun k ↦ (f k).restrictScalars ℝ) _
        (p i))
    (hdecomp : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k ∧ ε k ≤ 1) →
      ∃ i : ι, ∃ r : ℝ, 0 < r ∧ ∀ x : F, p i x ≤ r →
        x ∈ @closure F (TauCeti.finalLocallyConvexTopology fun k ↦ (f k).restrictScalars ℝ)
          { y : F | ∃ K : ℕ, ∃ b : ℕ → F,
            (∀ k < K, b k ∈ f k '' Metric.closedBall 0 1) ∧
              y = ∑ k ∈ Finset.range K, ε k • b k }) :
    @IsFundamentalSeminormSystem 𝕜 F ι _ _ _
      (TauCeti.finalLocallyConvexTopology fun k ↦ (f k).restrictScalars ℝ) p := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (f k).restrictScalars ℝ
  exact _root_.isFundamentalSeminormSystem_of_stepBall_decomp
    (fun k ↦ f k '' Metric.closedBall 0 1) hp_cont
    (fun q hq ↦ (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff_bddAbove_image f q).mp
      hq)
    hdecomp

/-- `WithSeminorms` specialization of the step-ball decomposition criterion for a countable
`TauCeti.finalLocallyConvexTopology` of normed spaces $(B_k)_{k \in \mathbb{N}}$. -/
theorem TauCeti.FinalLocallyConvexTopology.withSeminorms_of_stepBall_decomp
    (f : ∀ k, B k →ₗ[𝕜] F) {p : SeminormFamily 𝕜 F ι}
    (hp_cont : ∀ i,
      @Continuous F ℝ (TauCeti.finalLocallyConvexTopology fun k ↦ (f k).restrictScalars ℝ) _
        (p i))
    (hdecomp : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k ∧ ε k ≤ 1) →
      ∃ i : ι, ∃ r : ℝ, 0 < r ∧ ∀ x : F, p i x ≤ r →
        x ∈ @closure F (TauCeti.finalLocallyConvexTopology fun k ↦ (f k).restrictScalars ℝ)
          { y : F | ∃ K : ℕ, ∃ b : ℕ → F,
            (∀ k < K, b k ∈ f k '' Metric.closedBall 0 1) ∧
              y = ∑ k ∈ Finset.range K, ε k • b k }) :
    WithSeminorms (topology := TauCeti.finalLocallyConvexTopology fun k ↦ (f k).restrictScalars ℝ)
      p := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (f k).restrictScalars ℝ
  let _ : ContinuousSMul 𝕜 F := TauCeti.FinalLocallyConvexTopology.continuousSMul f
  let _ : LocallyConvexSpace 𝕜 F := TauCeti.FinalLocallyConvexTopology.locallyConvexSpace f
  exact (TauCeti.FinalLocallyConvexTopology.isFundamentalSeminormSystem_of_stepBall_decomp f
    hp_cont hdecomp).withSeminorms_of_locallyConvex

end StepBallFinal

end StepBallCriterion

end CountableFinalAndStepBall

section SemiMontelAndBaernstein

/-- **Semi-Montel compactness of compact inductive limits**: on an inductive limit $L$ of normed
spaces $B_n$ with compact bonding operators $T_n \colon B_n \to B_{n+1}$ and separating continuous
dual, the closure of every von Neumann bounded subset $S \subseteq L$ is compact. -/
theorem TauCeti.isCompact_closure_of_isVonNBounded_of_compact
    {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*}
    [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
    {T : ∀ n, B n →L[𝕜] B (n + 1)}
    {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] [SeparatingDual 𝕜 L]
    {ι : ∀ n, B n →L[𝕜] L} (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : L →ₗ[𝕜] 𝕜, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {S : Set L} (hS : Bornology.IsVonNBounded 𝕜 S) : IsCompact (closure S) := by
  have : T2Space L := SeparatingDual.t2Space (R := 𝕜)
  obtain ⟨j, R, hSR⟩ :=
    (TauCeti.isVonNBounded_iff_exists_subset_image_closedBall
      (fun n ↦ (hT n).isWeaklyCompact) hι hinj hcover hfinal).mp hS
  obtain ⟨K, hK_comp, hTK⟩ := (hT j).image_closedBall_subset_compact R
  refine (hK_comp.image (ι (j + 1)).continuous).closure_of_subset fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hSR hx
  exact ⟨T j y, hTK (mem_image_of_mem (T j) hy),
    congr_arg (fun f : B j →L[𝕜] L ↦ f y) (hι j)⟩

/-- A $\mathbb{K}$-linear map $A \colon E \to F$ into any module $F$ whose kernel $A^{-1}(\{0\})$
is von Neumann bounded in a $T_1$ topological vector space $E$ is injective. -/
theorem LinearMap.injective_of_isVonNBounded_preimage
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T1Space E]
    [AddCommGroup F] [Module 𝕜 F]
    (A : E →ₗ[𝕜] F) (h0 : Bornology.IsVonNBounded 𝕜 (A ⁻¹' ({0} : Set F))) : Injective A := by
  intro x y hxy
  by_contra hne
  have hmem : ({x - y}ᶜ : Set E) ∈ 𝓝 (0 : E) :=
    isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hne).symm
  obtain ⟨r, hr_pos, hr⟩ := (h0 hmem).exists_pos
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 r
  have hsub := hr c hc.le (show c • (x - y) ∈ A ⁻¹' ({0} : Set F) by
    simp [Set.mem_preimage, map_smul, map_sub, hxy])
  rw [Set.smul_mem_smul_set_iff₀ (norm_pos_iff.mp (hr_pos.trans hc)),
    Set.mem_compl_iff, Set.mem_singleton_iff] at hsub
  exact hsub rfl

/-- A $\mathbb{K}$-linear map $A \colon E \to F$ out of a $T_1$ topological vector space $E$ whose
preimages of von Neumann bounded sets are von Neumann bounded is injective. -/
theorem LinearMap.injective_of_forall_isVonNBounded_preimage
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T1Space E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (A : E →ₗ[𝕜] F)
    (hpre : ∀ B : Set F, Bornology.IsVonNBounded 𝕜 B → Bornology.IsVonNBounded 𝕜 (A ⁻¹' B)) :
    Injective A :=
  A.injective_of_isVonNBounded_preimage (hpre ({0} : Set F) fun _ hV ↦
    Filter.Eventually.of_forall fun c ↦
      singleton_subset_iff.mpr ⟨0, mem_of_mem_nhds hV, smul_zero c⟩)

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, von Neumann boundedness over $\mathbb{K}$
and over $\mathbb{R}$ coincide. -/
theorem Bornology.isVonNBounded_rclike_iff_real {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] {S : Set E} :
    Bornology.IsVonNBounded 𝕜 S ↔ Bornology.IsVonNBounded ℝ S :=
  ⟨fun h ↦ h.restrict_scalars ℝ, fun h ↦ h.extend_scalars 𝕜⟩

/-- Every bornological topological vector space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is
bornological over $\mathbb{R}$. -/
theorem BornologicalSpace.to_real {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [BornologicalSpace 𝕜 E] :
    BornologicalSpace ℝ E := by
  refine ⟨fun p hp ↦ ?_⟩
  let q : E → ℝ := fun x ↦ sSup ((fun c : 𝕜 ↦ p (c • x)) '' Metric.closedBall 0 1)
  have himg_eq (x : E) :
      (fun c : 𝕜 ↦ p (c • x)) '' Metric.closedBall 0 1 = p '' balancedHull 𝕜 {x} := by
    ext r; simp only [mem_image, Metric.mem_closedBall, dist_zero_right, mem_balancedHull_iff,
      mem_smul_set, mem_singleton_iff]
    exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c • x, ⟨c, hc, x, rfl, rfl⟩, h⟩,
      fun ⟨_, ⟨c, hc, _, rfl, rfl⟩, h⟩ ↦ ⟨c, hc, h⟩⟩
  have hbdd_pt (x : E) : BddAbove ((fun c : 𝕜 ↦ p (c • x)) '' Metric.closedBall 0 1) := by
    rw [himg_eq x]
    exact hp _ ((Bornology.isVonNBounded_singleton (𝕜 := 𝕜) x).balancedHull.restrict_scalars ℝ)
  have hne_pt (x : E) : ((fun c : 𝕜 ↦ p (c • x)) '' Metric.closedBall 0 1).Nonempty :=
    ⟨p ((0 : 𝕜) • x), 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hq0 : q 0 = 0 := by
    have h0 : (fun c : 𝕜 ↦ p (c • (0 : E))) '' Metric.closedBall 0 1 = {0} := by
      ext r; simp only [smul_zero, map_zero, mem_image, Metric.mem_closedBall, dist_zero_right,
        mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, by simp, h.symm⟩⟩
    change sSup ((fun c : 𝕜 ↦ p (c • (0 : E))) '' Metric.closedBall 0 1) = 0
    rw [h0, csSup_singleton]
  have hq_add (x y : E) : q (x + y) ≤ q x + q y := by
    refine csSup_le (hne_pt _) ?_
    rintro _ ⟨c, hc, rfl⟩; dsimp only; rw [smul_add]
    exact (map_add_le_add p _ _).trans (add_le_add
      (le_csSup (hbdd_pt x) (mem_image_of_mem _ hc))
      (le_csSup (hbdd_pt y) (mem_image_of_mem _ hc)))
  have hq_smul (r : 𝕜) (x : E) : q (r • x) ≤ ‖r‖ * q x := by
    rcases eq_or_ne r 0 with rfl | hr_ne
    · simp only [zero_smul, norm_zero, zero_mul, hq0, le_rfl]
    refine csSup_le (hne_pt _) ?_
    rintro _ ⟨c, hc, rfl⟩
    have hnr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
    let c₀ : 𝕜 := c * r * (‖r‖ : 𝕜)⁻¹
    have hc₀_ball : c₀ ∈ Metric.closedBall (0 : 𝕜) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hc ⊢
      have : ‖c₀‖ = ‖c‖ := by
        simp only [c₀, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnr_pos]
        field_simp [hnr_pos.ne']
      exact this.symm ▸ hc
    have hsmul_eq : c • (r • x) = (‖r‖ : ℝ) • (c₀ • x) := by
      have hcoe_ne : ((‖r‖ : ℝ) : 𝕜) ≠ 0 := by simpa [RCLike.ofReal_eq_zero] using hnr_pos.ne'
      rw [smul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]; congr 1
      dsimp only [c₀]; field_simp [hcoe_ne]
    dsimp only; rw [hsmul_eq, map_smul_eq_mul, Real.norm_of_nonneg hnr_pos.le]
    exact mul_le_mul_of_nonneg_left (le_csSup (hbdd_pt x) (mem_image_of_mem _ hc₀_ball)) hnr_pos.le
  let qSem : Seminorm 𝕜 E := Seminorm.ofSMulLE q hq0 hq_add hq_smul
  have hq_born : qSem.IsBornivorous := fun B hB ↦ by
    obtain ⟨M, hM⟩ := hp _ (hB.balancedHull.restrict_scalars ℝ)
    refine ⟨max M 0, forall_mem_image.mpr fun x hx ↦ csSup_le (hne_pt x) ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hc
    exact (hM (mem_image_of_mem p (mem_balancedHull_iff.mpr
      ⟨c, hc, mem_smul_set.mpr ⟨x, hx, rfl⟩⟩))).trans (le_max_left M 0)
  have hq_cont : Continuous qSem := BornologicalSpace.continuous_of_isBornivorous qSem hq_born
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine Seminorm.continuous' (r := 1) (Filter.mem_of_superset (qSem.ball_mem_nhds hq_cont one_pos)
    fun x hx ↦ p.mem_closedBall_zero.mpr ?_)
  have h1 : p ((1 : 𝕜) • x) ≤ qSem x :=
    le_csSup (hbdd_pt x) (mem_image_of_mem _ (by simp [Metric.mem_closedBall]))
  rw [one_smul] at h1
  exact h1.trans (qSem.mem_ball_zero.mp hx).le

/-- Closure preserves von Neumann boundedness in any topological additive group with continuous
constant scalar multiplication (without requiring `T1Space`, unlike Mathlib's
`Bornology.IsVonNBounded.closure`). -/
private lemma isVonNBounded_closure {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] {a : Set E} (ha : Bornology.IsVonNBounded 𝕜 a) :
    Bornology.IsVonNBounded 𝕜 (closure a) := by
  intro V hV
  obtain ⟨W, hW₁, hW₂, hW₃⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨r, hr_pos, hr⟩ := (ha hW₁).exists_pos
  refine Absorbs.of_norm ⟨r, fun c hc ↦ ?_⟩
  exact (closure_minimal (hr c hc)
    (isClosedMap_smul_of_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le hr_pos hc)) W hW₂)).trans
    (smul_set_mono hW₃)

private lemma baernstein_step_exists {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {A : E →ₗ[ℝ] F} (hA : Continuous A)
    (hpre : ∀ B : Set F, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (A ⁻¹' B))
    (hE_sm : ∀ B : Set E, Bornology.IsVonNBounded ℝ B → IsCompact (closure B))
    {p : Seminorm ℝ E} (hp : Continuous p) {D : Set F} (hD_bal : Balanced ℝ D)
    (hD_bdd : Bornology.IsVonNBounded ℝ D) {S : Set F} (hS_cl : IsClosed S)
    (hS_bdd : Bornology.IsVonNBounded ℝ S)
    {k : ℕ} (hS_le : ∀ x : E, A x ∈ S → p x ≤ 1 - (1 / 2 : ℝ) ^ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : E, A x ∈ closure (S + ε • D) → p x ≤ 1 - (1 / 2 : ℝ) ^ (k + 1) := by
  by_contra! hnot
  choose x hx_mem hpx using fun n : ℕ ↦ hnot ((n : ℝ) + 1)⁻¹ (by positivity)
  have hx_range_bdd : Bornology.IsVonNBounded ℝ (range x) := by
    refine (hpre _ (isVonNBounded_closure (hS_bdd.add hD_bdd))).subset ?_
    rintro _ ⟨n, rfl⟩
    refine closure_mono (add_subset_add_left (hD_bal _ ?_)) (hx_mem n)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨x₀, _, hx₀_cl⟩ := (hE_sm (range x) hx_range_bdd).exists_mapClusterPt (f := atTop) (u := x)
    (tendsto_principal.mpr (Eventually.of_forall fun n ↦ subset_closure (mem_range_self n)))
  have hp_ge : 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ p x₀ :=
    isClosed_Ici.mem_of_mapClusterPt (hx₀_cl.continuousAt_comp hp.continuousAt)
      (Eventually.of_forall fun n ↦ (hpx n).le)
  have hAx₀_S : A x₀ ∈ S := by
    rw [← hS_cl.closure_eq, mem_closure_iff_nhds]; intro V hV
    have hW : (fun w : F ↦ A x₀ + w) ⁻¹' V ∈ 𝓝 (0 : F) :=
      (continuous_const_add (A x₀)).continuousAt.preimage_mem_nhds (by simpa using hV)
    have hcont3 : ContinuousAt (fun q : F × F × F ↦ q.1 + q.2.1 - q.2.2) (0, 0, 0) :=
      ((continuous_fst.add (continuous_fst.comp continuous_snd)).sub
        (continuous_snd.comp continuous_snd)).continuousAt
    have hpre3 : (fun q : F × F × F ↦ q.1 + q.2.1 - q.2.2) ⁻¹' ((fun w : F ↦ A x₀ + w) ⁻¹' V) ∈
        𝓝 ((0 : F), ((0 : F), (0 : F))) := hcont3.preimage_mem_nhds (by simpa using hW)
    rw [nhds_prod_eq, nhds_prod_eq] at hpre3
    rcases Filter.mem_prod_iff.mp hpre3 with ⟨U₁, hU₁, U₂₃, hU₂₃, hsub1⟩
    rcases Filter.mem_prod_iff.mp hU₂₃ with ⟨U₂, hU₂, U₃, hU₃, hsub23⟩
    let U₀ : Set F := U₁ ∩ (U₂ ∩ U₃)
    have hU₀ : U₀ ∈ 𝓝 (0 : F) := inter_mem hU₁ (inter_mem hU₂ hU₃)
    obtain ⟨R, _, hR⟩ := (hD_bdd hU₀).exists_pos
    obtain ⟨N, hNR⟩ := exists_nat_ge R
    have hAx_nhds : ∀ᶠ y in 𝓝 (A x₀), y - A x₀ ∈ U₀ :=
      (continuous_sub_right (A x₀)).continuousAt.preimage_mem_nhds (by simpa using hU₀)
    obtain ⟨n, hn_nhds, hnN⟩ :=
      (((hx₀_cl.continuousAt_comp hA.continuousAt).frequently hAx_nhds).and_eventually
        (eventually_ge_atTop N)).exists
    have hDn : ((n : ℝ) + 1)⁻¹ • D ⊆ U₀ :=
      (Set.subset_smul_set_iff₀ (by positivity : (n : ℝ) + 1 ≠ 0)).mp (hR ((n : ℝ) + 1) (by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hNR.trans (by exact_mod_cast Nat.le_succ_of_le hnN)))
    have hz_nhds : {z : F | z - A (x n) ∈ U₀} ∈ 𝓝 (A (x n)) :=
      (continuous_sub_right (A (x n))).continuousAt.preimage_mem_nhds (by simpa using hU₀)
    obtain ⟨z, hz_mem, hz_sum⟩ := mem_closure_iff_nhds.mp (hx_mem n) _ hz_nhds
    rcases Set.mem_add.mp hz_sum with ⟨s, hs, d, hd, rfl⟩
    refine ⟨s, ?_, hs⟩
    rw [show s = A x₀ + ((A (x n) - A x₀) + (s + d - A (x n)) - d) by abel]
    exact hsub1 (mk_mem_prod hn_nhds.1 (hsub23 (mk_mem_prod hz_mem.2.1 (hDn hd).2.2)))
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  have hpow_eq : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  linarith [hS_le x₀ hAx₀_S]

private lemma baernstein_seq {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {A : E →ₗ[ℝ] F} (hA : Continuous A)
    (hpre : ∀ B : Set F, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (A ⁻¹' B))
    (hE_sm : ∀ B : Set E, Bornology.IsVonNBounded ℝ B → IsCompact (closure B))
    {p : Seminorm ℝ E} (hp : Continuous p) {D : ℕ → Set F} (hD_zero : ∀ k, (0 : F) ∈ D k)
    (hD_bal : ∀ k, Balanced ℝ (D k)) (hD_conv : ∀ k, Convex ℝ (D k))
    (hD_bdd : ∀ k, Bornology.IsVonNBounded ℝ (D k)) :
    ∃ (S : ℕ → Set F) (ε : ℕ → ℝ), (∀ k, (0 : F) ∈ S k) ∧ (∀ k, Balanced ℝ (S k)) ∧
      (∀ k, Convex ℝ (S k)) ∧ (∀ ⦃j k⦄, j ≤ k → S j ⊆ S k) ∧ (∀ k, 0 < ε k) ∧
      (∀ k, ε k • D k ⊆ S (k + 1)) ∧ (∀ k, ∀ x : E, A x ∈ S k → p x ≤ 1 - (1 / 2 : ℝ) ^ k) := by
  classical
  let Inv (k : ℕ) (P : Set F × ℝ) : Prop :=
    IsClosed P.1 ∧ Balanced ℝ P.1 ∧ Convex ℝ P.1 ∧ Bornology.IsVonNBounded ℝ P.1 ∧
      (0 : F) ∈ P.1 ∧ 0 < P.2 ∧ (∀ x : E, A x ∈ P.1 → p x ≤ 1 - (1 / 2 : ℝ) ^ k) ∧
      (∀ x : E, A x ∈ closure (P.1 + P.2 • D k) → p x ≤ 1 - (1 / 2 : ℝ) ^ (k + 1))
  let S₀ : Set F := closure ({0} : Set F)
  have hS₀_bdd : Bornology.IsVonNBounded ℝ S₀ := isVonNBounded_closure fun _ hV ↦
    Filter.Eventually.of_forall fun c ↦
      singleton_subset_iff.mpr ⟨0, mem_of_mem_nhds hV, smul_zero c⟩
  have hS₀_le : ∀ x : E, A x ∈ S₀ → p x ≤ 1 - (1 / 2 : ℝ) ^ 0 := fun x hx ↦ by
    rw [pow_zero, sub_self]; by_contra! hpx
    obtain ⟨M, hM⟩ := p.isBornivorous_of_continuous hp _ (hpre S₀ hS₀_bdd)
    obtain ⟨n, hn⟩ := exists_nat_gt (M / p x)
    have hnx : A ((n : ℝ) • x) ∈ S₀ := by
      rw [map_smul]
      have hsub := image_closure_subset_closure_image (continuous_const_smul (n : ℝ))
        (s := ({0} : Set F))
      simpa [Set.image_smul, Set.smul_set_singleton, smul_zero] using
        hsub (Set.smul_mem_smul_set hx)
    have hle : (n : ℝ) * p x ≤ M := by
      simpa [map_smul_eq_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)] using
        hM (mem_image_of_mem p hnx)
    linarith [(div_lt_iff₀ hpx).mp hn]
  have hε₀ := baernstein_step_exists hA hpre hE_sm hp (hD_bal 0) (hD_bdd 0) isClosed_closure hS₀_bdd
    hS₀_le
  let base : { P : Set F × ℝ // Inv 0 P } :=
    ⟨(S₀, Classical.choose hε₀), isClosed_closure, balanced_zero.closure,
      (convex_singleton (0 : F)).closure, hS₀_bdd, subset_closure rfl,
      (Classical.choose_spec hε₀).1, hS₀_le, (Classical.choose_spec hε₀).2⟩
  let next : ∀ k, { P : Set F × ℝ // Inv k P } → { P : Set F × ℝ // Inv (k + 1) P } :=
    fun k h ↦
      have hε_bdd : Bornology.IsVonNBounded ℝ (h.1.2 • D k) := by
        simpa [Set.image_smul] using (hD_bdd k).image (h.1.2 • ContinuousLinearMap.id ℝ F)
      have hS₁_bdd := isVonNBounded_closure (h.2.2.2.2.1.add hε_bdd)
      have hε₁ := baernstein_step_exists hA hpre hE_sm hp (hD_bal (k + 1)) (hD_bdd (k + 1))
        isClosed_closure hS₁_bdd h.2.2.2.2.2.2.2.2
      have h0_mem : (0 : F) ∈ h.1.1 + h.1.2 • D k := by
        rw [← add_zero (0 : F)]
        exact Set.add_mem_add h.2.2.2.2.2.1 ⟨0, hD_zero k, smul_zero h.1.2⟩
      ⟨(closure (h.1.1 + h.1.2 • D k), Classical.choose hε₁), isClosed_closure,
        (h.2.2.1.add ((hD_bal k).smul h.1.2)).closure,
        (h.2.2.2.1.add ((hD_conv k).smul h.1.2)).closure, hS₁_bdd, subset_closure h0_mem,
        (Classical.choose_spec hε₁).1, h.2.2.2.2.2.2.2.2, (Classical.choose_spec hε₁).2⟩
  let step : ∀ k : ℕ, { P : Set F × ℝ // Inv k P } := Nat.rec base next
  exact ⟨fun k ↦ (step k).1.1, fun k ↦ (step k).1.2, fun k ↦ (step k).2.2.2.2.2.1,
    fun k ↦ (step k).2.2.1, fun k ↦ (step k).2.2.2.1,
    monotone_nat_of_le_succ fun k x hx ↦ subset_closure ⟨x, hx, 0, ⟨0, hD_zero k, smul_zero _⟩,
      add_zero x⟩,
    fun k ↦ (step k).2.2.2.2.2.2.1,
    fun k y hy ↦ subset_closure ⟨0, (step k).2.2.2.2.2.1, y, hy, zero_add y⟩,
    fun k ↦ (step k).2.2.2.2.2.2.2.1⟩

/-- **Baernstein's Lemma** (unbundled linear map form): let $A \colon E \to F$ be a continuous
$\mathbb{R}$-linear map from a $T_1$ locally convex semi-Montel space $E$ into a bornological space
$F$ possessing a fundamental sequence of bounded disks $(D_k)_{k \in \mathbb{N}}$. If $A^{-1}(B)$
is bounded in $E$ whenever $B$ is bounded in $F$, then $A$ is an injective topological
homomorphism. -/
theorem LinearMap.isInjectiveTopologicalHomomorphism_of_semiMontel_of_bornological
    {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T1Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [BornologicalSpace ℝ F] (A : E →ₗ[ℝ] F) (hA : Continuous A)
    (hpre : ∀ B : Set F, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (A ⁻¹' B))
    (hE_sm : ∀ B : Set E, Bornology.IsVonNBounded ℝ B → IsCompact (closure B))
    (D : ℕ → Set F) (hD_zero : ∀ k, (0 : F) ∈ D k) (hD_bal : ∀ k, Balanced ℝ (D k))
    (hD_conv : ∀ k, Convex ℝ (D k)) (hD_bdd : ∀ k, Bornology.IsVonNBounded ℝ (D k))
    (hD_fund : ∀ B : Set F, Bornology.IsVonNBounded ℝ B → ∃ k : ℕ, ∃ R : ℝ, B ⊆ R • D k) :
    A.IsInjectiveTopologicalHomomorphism := by
  refine ⟨hA, ⟨?_, A.injective_of_forall_isVonNBounded_preimage hpre⟩⟩
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm (hA.tendsto' 0 0 (map_zero A)).le_comap fun U hU ↦ ?_
  let _ : PolynormableSpace ℝ E := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨p, hp, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ E).mem_iff.mp hU
  obtain ⟨S, ε, _, hS_bal, hS_conv, hS_mono, hε_pos, hS_step, hS_le⟩ :=
    baernstein_seq hA hpre hE_sm hp hD_zero hD_bal hD_conv hD_bdd
  let V : Set F := ⋃ k : ℕ, S k
  have hV_abs : AbsConvex ℝ V := ⟨balanced_iUnion hS_bal, fun x hx y hy a b ha hb hab ↦ by
    rcases mem_iUnion.mp hx with ⟨i, hi⟩; rcases mem_iUnion.mp hy with ⟨j, hj⟩
    exact mem_iUnion.mpr ⟨max i j, (hS_conv (max i j)) (hS_mono (le_max_left i j) hi)
      (hS_mono (le_max_right i j) hj) ha hb hab⟩⟩
  have hV_born : Bornology.IsBornivorous ℝ V := fun B hB ↦ by
    obtain ⟨k, R, hBR⟩ := hD_fund B hB
    refine Absorbs.of_norm ⟨(|R| + 1) / ε k, fun c hc b hb ↦ ?_⟩
    have hc_abs : (|R| + 1) / ε k ≤ |c| := by rwa [Real.norm_eq_abs] at hc
    have hεk : 0 < ε k := hε_pos k
    have hc_pos : 0 < |c| := lt_of_lt_of_le (div_pos (by positivity) hεk) hc_abs
    rw [mem_smul_set_iff_inv_smul_mem₀ (abs_pos.mp hc_pos)]
    obtain ⟨d, hd, rfl⟩ := hBR hb
    have hscale : ‖c⁻¹ * R * (ε k)⁻¹‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_inv, abs_of_pos hεk]
      have hmul : |R| + 1 ≤ |c| * ε k := (div_le_iff₀ hεk).mp hc_abs
      have hmul2 : |c|⁻¹ * |R| * (ε k)⁻¹ ≤ (|c|⁻¹ * (|c| * ε k)) * (ε k)⁻¹ := by
        gcongr; linarith [abs_nonneg R]
      simpa [mul_assoc, hc_pos.ne', hεk.ne'] using hmul2
    have hrewrite : c⁻¹ • (R • d) = ε k • ((c⁻¹ * R * (ε k)⁻¹) • d) := by
      rw [smul_smul, smul_smul]; congr 1; field_simp [hεk.ne']
    exact mem_iUnion.mpr ⟨k + 1, hrewrite ▸ hS_step k
      (mem_smul_set.mpr ⟨_, (hD_bal k).smul_mem hscale hd, rfl⟩)⟩
  refine Filter.mem_comap.mpr
    ⟨V, BornologicalSpace.mem_nhds_of_absConvex_isBornivorous hV_abs hV_born, fun x hx ↦ hpU ?_⟩
  rcases mem_iUnion.mp hx with ⟨k, hk⟩
  rw [Seminorm.mem_ball_zero]
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  linarith [hS_le k x hk]

namespace ContinuousLinearMap

/-- **Baernstein's Lemma** (real continuous linear map form): if $A \colon E \to F$ is a
continuous $\mathbb{R}$-linear map from a $T_1$ locally convex semi-Montel space $E$ into a
bornological space $F$ with a fundamental sequence of bounded disks $(D_k)_{k \in \mathbb{N}}$, and
$A^{-1}(B)$ is bounded in $E$ for every bounded $B \subseteq F$, then $A$ is an injective
topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_of_semiMontel_of_bornological
    {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T1Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [BornologicalSpace ℝ F] (A : E →L[ℝ] F)
    (hpre : ∀ B : Set F, Bornology.IsVonNBounded ℝ B → Bornology.IsVonNBounded ℝ (A ⁻¹' B))
    (hE_sm : ∀ B : Set E, Bornology.IsVonNBounded ℝ B → IsCompact (closure B))
    (D : ℕ → Set F) (hD_zero : ∀ k, (0 : F) ∈ D k) (hD_bal : ∀ k, Balanced ℝ (D k))
    (hD_conv : ∀ k, Convex ℝ (D k)) (hD_bdd : ∀ k, Bornology.IsVonNBounded ℝ (D k))
    (hD_fund : ∀ B : Set F, Bornology.IsVonNBounded ℝ B → ∃ k : ℕ, ∃ R : ℝ, B ⊆ R • D k) :
    A.toLinearMap.IsInjectiveTopologicalHomomorphism :=
  A.toLinearMap.isInjectiveTopologicalHomomorphism_of_semiMontel_of_bornological
    A.continuous hpre hE_sm D hD_zero hD_bal hD_conv hD_bdd hD_fund

/-- **Baernstein's Lemma** over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem isInjectiveTopologicalHomomorphism_of_semiMontel_of_bornological_rclike
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [BornologicalSpace 𝕜 F]
    (A : E →L[𝕜] F)
    (hpre : ∀ B : Set F, Bornology.IsVonNBounded 𝕜 B → Bornology.IsVonNBounded 𝕜 (A ⁻¹' B))
    (hE_sm : ∀ B : Set E, Bornology.IsVonNBounded 𝕜 B → IsCompact (closure B))
    (D : ℕ → Set F) (hD_zero : ∀ k, (0 : F) ∈ D k) (hD_bal : ∀ k, Balanced 𝕜 (D k))
    (hD_conv : ∀ k, Convex ℝ (D k)) (hD_bdd : ∀ k, Bornology.IsVonNBounded 𝕜 (D k))
    (hD_fund : ∀ B : Set F, Bornology.IsVonNBounded 𝕜 B → ∃ k : ℕ, ∃ R : ℝ, B ⊆ R • D k) :
    A.toLinearMap.IsInjectiveTopologicalHomomorphism := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have : BornologicalSpace ℝ F := BornologicalSpace.to_real (𝕜 := 𝕜)
  exact LinearMap.isInjectiveTopologicalHomomorphism_of_semiMontel_of_bornological
    (A.restrictScalars ℝ).toLinearMap A.continuous
    (fun B hB ↦ Bornology.isVonNBounded_rclike_iff_real.mp
      (hpre B (Bornology.isVonNBounded_rclike_iff_real.mpr hB)))
    (fun B hB ↦ hE_sm B (Bornology.isVonNBounded_rclike_iff_real.mpr hB)) D hD_zero
    (fun k r hr ↦ by
      rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact (hD_bal k).smul_mem (by simpa using hr) hx)
    hD_conv (fun k ↦ (hD_bdd k).restrict_scalars ℝ)
    (fun B hB ↦ hD_fund B (Bornology.isVonNBounded_rclike_iff_real.mpr hB))

/-- **Baernstein's Lemma** specialized to a compact inductive limit domain $E$ and a countable
regular `TauCeti.finalLocallyConvexTopology` codomain $F$. -/
theorem isInjectiveTopologicalHomomorphism_of_compactInductiveLimit_of_finalTopology
    {B : ℕ → Type*} [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace ℝ (B n)]
    {T : ∀ n, B n →L[ℝ] B (n + 1)}
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [SeparatingDual ℝ E]
    {ι : ∀ n, B n →L[ℝ] E} (hT : ∀ n, IsCompactOperator (T n))
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : E, ∃ n, ∃ y, ι n y = x)
    (hfinal : ∀ ψ : E →ₗ[ℝ] ℝ, (∀ n, Continuous (ψ ∘ ι n)) → Continuous ψ)
    {G : ℕ → Type*} [∀ k, SeminormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
    {F : Type*} [AddCommGroup F] [Module ℝ F] (f : ∀ k, G k →ₗ[ℝ] F)
    [tF : TopologicalSpace F] (htF : tF = TauCeti.finalLocallyConvexTopology f)
    (hreg : ∀ S : Set F, Bornology.IsVonNBounded ℝ S → ∃ k R, S ⊆ f k '' Metric.closedBall 0 R)
    (A : E →L[ℝ] F)
    (hpre : ∀ S : Set F, Bornology.IsVonNBounded ℝ S → Bornology.IsVonNBounded ℝ (A ⁻¹' S)) :
    A.toLinearMap.IsInjectiveTopologicalHomomorphism := by
  subst htF
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology f
  have : T1Space E := SeparatingDual.t1Space (R := ℝ)
  have : BornologicalSpace ℝ F := TauCeti.FinalLocallyConvexTopology.bornologicalSpace f
  refine A.isInjectiveTopologicalHomomorphism_of_semiMontel_of_bornological hpre
    (fun S hS ↦ TauCeti.isCompact_closure_of_isVonNBounded_of_compact hT hι hinj hcover hfinal hS)
    (fun k ↦ f k '' Metric.closedBall 0 1)
    (fun k ↦ ⟨0, Metric.mem_closedBall_self zero_le_one, (f k).map_zero⟩)
    (fun k c hc ↦ by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨c • x, ?_, (f k).map_smul c x⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢; rw [norm_smul]
      exact (mul_le_mul hc hx (norm_nonneg x) zero_le_one).trans_eq (mul_one 1))
    (fun k ↦ (convex_closedBall (0 : G k) 1).linear_image (f k))
    (fun k ↦ TauCeti.FinalLocallyConvexTopology.isVonNBounded_image_closedBall f k 1)
    (fun S hS ↦ by
      obtain ⟨k, R, hSR⟩ := hreg S hS
      let R' : ℝ := max R 1
      have hR'_pos : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
      refine ⟨k, R', fun y hy ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := hSR hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      refine ⟨f k (R'⁻¹ • x), ⟨R'⁻¹ • x, ?_, rfl⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr
          hR'_pos).le, ← div_eq_inv_mul, div_le_one hR'_pos]
        exact hx.trans (le_max_left R 1)
      · dsimp only; rw [← (f k).map_smul, smul_smul, mul_inv_cancel₀ hR'_pos.ne', one_smul])

end ContinuousLinearMap

/-- Sharpness witness for Baernstein's Lemma: the weak topology embedding
`toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` is a continuous linear bijection whose preimages of
bounded sets are bounded, yet fails to be a topological homomorphism because the codomain is not
bornological. -/
theorem not_isTopologicalHomomorphism_toWeakSpaceCLM_lp_two :
    ¬ (toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).toLinearMap.IsTopologicalHomomorphism := by
  let L := lp (fun _ : ℕ ↦ ℝ) 2
  intro hhom
  apply not_bornologicalSpace_weakSpace_lp_two
  have hbij := toWeakSpaceCLM_bijective (𝕜 := ℝ) (E := L)
  exact BornologicalSpace.of_isOpenMap_surjective (toWeakSpaceCLM ℝ L).toLinearMap
    (toWeakSpaceCLM ℝ L).continuous (hhom.isOpenMap_of_surjective hbij.2) hbij.2

/-- Full sharpness separation witness on `lp (fun _ : ℕ ↦ ℝ) 2`: `toWeakSpaceCLM` is bijective and
reflects von Neumann boundedness (by Mackey's theorem), yet fails `IsTopologicalHomomorphism`. -/
theorem separation_baernstein_toWeakSpaceCLM_lp_two :
    Bijective (toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      (∀ B : Set (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
        Bornology.IsVonNBounded ℝ B →
          Bornology.IsVonNBounded ℝ (toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ⁻¹' B)) ∧
      ¬ (toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).toLinearMap.IsTopologicalHomomorphism := by
  let L := lp (fun _ : ℕ ↦ ℝ) 2
  refine ⟨toWeakSpaceCLM_bijective (𝕜 := ℝ) (E := L), fun B hB ↦ ?_,
    not_isTopologicalHomomorphism_toWeakSpaceCLM_lp_two⟩
  refine Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace.mpr ?_
  have himg : toWeakSpace ℝ L '' (toWeakSpaceCLM ℝ L ⁻¹' B) = B := by
    change toWeakSpaceCLM ℝ L '' (toWeakSpaceCLM ℝ L ⁻¹' B) = B
    exact Set.image_preimage_eq _ (toWeakSpaceCLM_bijective (𝕜 := ℝ) (E := L)).2
  rwa [himg]

end SemiMontelAndBaernstein
