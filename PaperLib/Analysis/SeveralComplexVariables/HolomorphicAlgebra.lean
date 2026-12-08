/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Multivariate Holomorphic Banach Algebras $H^\infty(G)$, $A(G)$, and Bergman Space $B(G)$

Develops `Complex.HInftyAlg` ($H^\infty(G)$), `Complex.DomainAlg` ($A(G)$), and the multivariate
Bergman space `Complex.domainBergmanSpace` ($B(G) = \mathrm{Hol}(G) \cap L^2(G)$): closedness and
completeness, point-evaluation characters and adjoint spectral map, radial dilations, polynomial
density and Gelfand spectrum homeomorphisms on unit polydiscs and unit Euclidean balls, continuous
injective embeddings $A(G) \hookrightarrow H^\infty(G) \hookrightarrow B(G)$ with Bergman density,
and nontrivial positive and negative witnesses.
-/

@[expose] public section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology WeakDual
open scoped ENNReal

namespace Complex

/-! ### Bounded Holomorphic Banach Algebra `HInftyAlg` -/

section HInftyAlg

section ZeroExtend
variable {V : Type*} [TopologicalSpace V]

/-- Extension by zero outside `G` of a bounded continuous function `f : G →ᵇ ℂ`. -/
noncomputable def bcfZeroExtendOn (G : Set V) (f : G →ᵇ ℂ) (z : V) : ℂ :=
  by classical exact if hz : z ∈ G then f ⟨z, hz⟩ else 0

/-- Explicit formula for `Complex.bcfZeroExtendOn`. -/
lemma bcfZeroExtendOn_def (G : Set V) (f : G →ᵇ ℂ) (z : V) :
    bcfZeroExtendOn G f z = by classical exact if hz : z ∈ G then f ⟨z, hz⟩ else 0 := rfl

@[simp, grind =] lemma bcfZeroExtendOn_of_mem (G : Set V) (f : G →ᵇ ℂ) {z : V} (hz : z ∈ G) :
    bcfZeroExtendOn G f z = f ⟨z, hz⟩ := by classical simp [bcfZeroExtendOn, hz]

@[simp, grind =] lemma bcfZeroExtendOn_of_notMem (G : Set V) (f : G →ᵇ ℂ) {z : V} (hz : z ∉ G) :
    bcfZeroExtendOn G f z = 0 := by classical simp [bcfZeroExtendOn, hz]

/-- Pointwise norm bound `‖bcfZeroExtendOn G f z‖ ≤ ‖f‖`. -/
lemma norm_bcfZeroExtendOn_le (G : Set V) (f : G →ᵇ ℂ) (z : V) :
    ‖bcfZeroExtendOn G f z‖ ≤ ‖f‖ := by
  by_cases hz : z ∈ G
  · rw [bcfZeroExtendOn_of_mem G f hz]; exact norm_coe_le_norm f ⟨z, hz⟩
  · rw [bcfZeroExtendOn_of_notMem G f hz, norm_zero]; exact norm_nonneg f

end ZeroExtend

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} [Fintype ι]

private lemma isClosed_differentiableOn_bcfZeroExtendOn {G S : Set V} (hG : IsOpen G)
    (hGS : G ⊆ S) : IsClosed {f : S →ᵇ ℂ | DifferentiableOn ℂ (bcfZeroExtendOn S f) G} := by
  rw [← isSeqClosed_iff_isClosed]; intro F f hF hlim
  have hunif :
      TendstoUniformlyOn (fun n ↦ bcfZeroExtendOn S (F n)) (bcfZeroExtendOn S f) atTop G := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn z hz
    rw [bcfZeroExtendOn_of_mem S f (hGS hz), bcfZeroExtendOn_of_mem S (F n) (hGS hz), dist_comm]
    exact (dist_coe_le_dist ⟨z, hGS hz⟩).trans_lt hn
  exact hunif.differentiableOn (Eventually.of_forall hF) hG

/-- The commutative Banach subalgebra $H^\infty(G) \subseteq C_b(G, \mathbb{C})$. -/
noncomputable def HInftyAlg (G : Set V) : Subalgebra ℂ (G →ᵇ ℂ) where
  carrier := {f : G →ᵇ ℂ | DifferentiableOn ℂ (bcfZeroExtendOn G f) G}
  mul_mem' {f g} hf hg := (hf.mul hg).congr fun _ hz ↦ by simp [hz]
  one_mem' := (differentiableOn_const 1).congr fun _ hz ↦ by simp [hz]
  add_mem' {f g} hf hg := (hf.add hg).congr fun _ hz ↦ by simp [hz]
  zero_mem' := (differentiableOn_const 0).congr fun _ hz ↦ by simp [hz]
  algebraMap_mem' c := (differentiableOn_const c).congr fun _ hz ↦ by
    simp [hz, Algebra.algebraMap_eq_smul_one]

/-- Explicit carrier formula for `Complex.HInftyAlg`. -/
lemma hInftyAlg_def (G : Set V) :
    (HInftyAlg G : Set (G →ᵇ ℂ)) = {f : G →ᵇ ℂ | DifferentiableOn ℂ (bcfZeroExtendOn G f) G} := rfl

@[simp, grind =] lemma mem_hInftyAlg_iff {G : Set V} {f : G →ᵇ ℂ} :
    f ∈ HInftyAlg G ↔ DifferentiableOn ℂ (bcfZeroExtendOn G f) G := Iff.rfl

/-- For any open set `G ⊆ V`, `Complex.HInftyAlg G` is norm-closed in `G →ᵇ ℂ`. -/
theorem isClosed_hInftyAlg {G : Set V} (hG : IsOpen G) : IsClosed (HInftyAlg G : Set (G →ᵇ ℂ)) :=
  isClosed_differentiableOn_bcfZeroExtendOn hG Subset.rfl

/-- For any open set `G ⊆ V`, `Complex.HInftyAlg G` is a complete Banach algebra. -/
theorem completeSpace_hInftyAlg {G : Set V} (hG : IsOpen G) : CompleteSpace (HInftyAlg G) :=
  (isClosed_hInftyAlg hG).completeSpace_coe

/-- Construct an element of `Complex.HInftyAlg G` from an ambient bounded holomorphic function. -/
noncomputable def HInftyAlg.of (G : Set V) {g : V → ℂ} (hg : DifferentiableOn ℂ g G) {C : ℝ}
    (hC : ∀ z ∈ G, ‖g z‖ ≤ C) : HInftyAlg G :=
  ⟨ofNormedAddCommGroup (fun z : G ↦ g z.1)
    (hg.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2) C (fun z ↦ hC z.1 z.2),
    hg.congr fun z hz ↦ by rw [bcfZeroExtendOn_of_mem G _ hz]; rfl⟩

@[simp, grind =] lemma HInftyAlg.of_apply (G : Set V) {g : V → ℂ} (hg : DifferentiableOn ℂ g G)
    {C : ℝ} (hC : ∀ z ∈ G, ‖g z‖ ≤ C) (z : G) : (HInftyAlg.of G hg hC).1 z = g z.1 := rfl

/-- Point-evaluation Gelfand character $\delta_z \in \mathfrak{M}(H^\infty(G))$ at `z : G`. -/
noncomputable def HInftyAlg.evalCharacter {G : Set V} (z : G) :
    characterSpace ℂ (HInftyAlg G) where
  val := ⟨⟨⟨fun f ↦ f.1 z, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    (evalCLM ℂ z).continuous.comp continuous_subtype_val⟩
  property := by rw [CharacterSpace.eq_set_map_one_map_mul]; exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Explicit formula for `Complex.HInftyAlg.evalCharacter`. -/
lemma HInftyAlg.evalCharacter_def {G : Set V} (z : G) :
    (HInftyAlg.evalCharacter z : HInftyAlg G → ℂ) = fun f ↦ f.1 z := rfl

@[simp, grind =] lemma HInftyAlg.evalCharacter_apply {G : Set V} (z : G) (f : HInftyAlg G) :
    HInftyAlg.evalCharacter z f = f.1 z := rfl

/-- The `j`-th coordinate function $z \mapsto z_j$ in `Complex.HInftyAlg G` on bounded `G`. -/
noncomputable def HInftyAlg.coord {G : Set (ι → ℂ)} (hG : Bornology.IsBounded G) (j : ι) :
    HInftyAlg G :=
  HInftyAlg.of G
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j).differentiable.differentiableOn
    (C := (isBounded_iff_forall_norm_le.mp hG).choose) fun z hz ↦
      (norm_le_pi_norm z j).trans ((isBounded_iff_forall_norm_le.mp hG).choose_spec z hz)

@[simp, grind =] lemma HInftyAlg.coord_apply {G : Set (ι → ℂ)} (hG : Bornology.IsBounded G) (j : ι)
    (z : G) : (HInftyAlg.coord hG j).1 z = z.1 j := rfl

/-- Point-evaluation Gelfand characters on `HInftyAlg G` separate points of bounded `G ⊆ ι → ℂ`. -/
theorem HInftyAlg.evalCharacter_injective {G : Set (ι → ℂ)} (hG : Bornology.IsBounded G) :
    Function.Injective (HInftyAlg.evalCharacter (G := G)) := fun _ _ hzw ↦
  Subtype.ext (funext fun j ↦
    congrArg (fun φ : characterSpace ℂ (HInftyAlg G) ↦ φ (HInftyAlg.coord hG j)) hzw)

/-- Canonical isometric $\mathbb{C}$-algebra equivalence `HInftyAlg Ω ≃ₐ[ℂ] HInftyBanachAlg Ω`. -/
noncomputable def hInftyAlgEquivHInftyBanachAlg (Ω : Set ℂ) :
    HInftyAlg Ω ≃ₐ[ℂ] HInftyBanachAlg Ω where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =] lemma hInftyAlgEquivHInftyBanachAlg_apply (Ω : Set ℂ) (f : HInftyAlg Ω) :
    (hInftyAlgEquivHInftyBanachAlg Ω f).1 = f.1 := rfl

@[simp, grind =] lemma hInftyAlgEquivHInftyBanachAlg_symm_apply (Ω : Set ℂ)
    (f : HInftyBanachAlg Ω) : ((hInftyAlgEquivHInftyBanachAlg Ω).symm f).1 = f.1 := rfl

/-- `Complex.hInftyAlgEquivHInftyBanachAlg` preserves the supremum norm. -/
theorem norm_hInftyAlgEquivHInftyBanachAlg (Ω : Set ℂ) (f : HInftyAlg Ω) :
    ‖hInftyAlgEquivHInftyBanachAlg Ω f‖ = ‖f‖ := rfl

end HInftyAlg

/-! ### Boundary-Continuous Holomorphic Algebra `DomainAlg` ($A(G)$) -/

section DomainAlg

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The commutative Banach subalgebra $A(G) \subseteq C_b(\overline{G}, \mathbb{C})$. -/
noncomputable def DomainAlg (G : Set V) : Subalgebra ℂ (closure G →ᵇ ℂ) where
  carrier := {f : closure G →ᵇ ℂ | DifferentiableOn ℂ (bcfZeroExtendOn (closure G) f) G}
  mul_mem' {f g} hf hg := (hf.mul hg).congr fun _ hz ↦ by simp [subset_closure hz]
  one_mem' := (differentiableOn_const 1).congr fun _ hz ↦ by simp [subset_closure hz]
  add_mem' {f g} hf hg := (hf.add hg).congr fun _ hz ↦ by simp [subset_closure hz]
  zero_mem' := (differentiableOn_const 0).congr fun _ hz ↦ by simp [subset_closure hz]
  algebraMap_mem' c := (differentiableOn_const c).congr fun _ hz ↦ by
    simp [subset_closure hz, Algebra.algebraMap_eq_smul_one]

/-- Explicit carrier formula for `Complex.DomainAlg`. -/
lemma domainAlg_def (G : Set V) :
    (DomainAlg G : Set (closure G →ᵇ ℂ)) =
      {f : closure G →ᵇ ℂ | DifferentiableOn ℂ (bcfZeroExtendOn (closure G) f) G} := rfl

@[simp, grind =] lemma mem_domainAlg_iff {G : Set V} {f : closure G →ᵇ ℂ} :
    f ∈ DomainAlg G ↔ DifferentiableOn ℂ (bcfZeroExtendOn (closure G) f) G := Iff.rfl

/-- For any open set `G ⊆ V`, `Complex.DomainAlg G` is norm-closed in `closure G →ᵇ ℂ`. -/
theorem isClosed_domainAlg {G : Set V} (hG : IsOpen G) :
    IsClosed (DomainAlg G : Set (closure G →ᵇ ℂ)) :=
  isClosed_differentiableOn_bcfZeroExtendOn hG subset_closure

/-- For any open set `G ⊆ V`, `Complex.DomainAlg G` is a complete Banach algebra. -/
theorem completeSpace_domainAlg {G : Set V} (hG : IsOpen G) : CompleteSpace (DomainAlg G) :=
  (isClosed_domainAlg hG).completeSpace_coe

/-- Construct an element of `Complex.DomainAlg G` from an ambient bounded continuous function on
`closure G` that is holomorphic on `G`. -/
noncomputable def DomainAlg.of (G : Set V) {g : V → ℂ} (hgc : ContinuousOn g (closure G))
    (hgd : DifferentiableOn ℂ g G) {C : ℝ} (hC : ∀ z ∈ closure G, ‖g z‖ ≤ C) : DomainAlg G :=
  ⟨ofNormedAddCommGroup (fun z : closure G ↦ g z.1)
    (hgc.comp_continuous continuous_subtype_val fun z ↦ z.2) C (fun z ↦ hC z.1 z.2),
    hgd.congr fun z hz ↦ by rw [bcfZeroExtendOn_of_mem (closure G) _ (subset_closure hz)]; rfl⟩

@[simp, grind =] lemma DomainAlg.of_apply (G : Set V) {g : V → ℂ} (hgc : ContinuousOn g (closure G))
    (hgd : DifferentiableOn ℂ g G) {C : ℝ} (hC : ∀ z ∈ closure G, ‖g z‖ ≤ C) (z : closure G) :
    (DomainAlg.of G hgc hgd hC).1 z = g z.1 := rfl

/-- Canonical restriction homomorphism $A(G) \hookrightarrow H^\infty(G)$. -/
noncomputable def DomainAlg.toHInftyAlg (G : Set V) : DomainAlg G →ₐ[ℂ] HInftyAlg G where
  toFun f :=
    ⟨ofNormedAddCommGroup (fun z : G ↦ f.1 ⟨z.1, subset_closure z.2⟩)
      (f.1.continuous.comp (continuous_subtype_val.subtype_mk fun z : G ↦ subset_closure z.2))
      ‖f‖ (fun _ ↦ norm_coe_le_norm f.1 _),
      f.2.congr fun z hz ↦ by
        rw [bcfZeroExtendOn_of_mem G _ hz, bcfZeroExtendOn_of_mem (closure G) f.1
          (subset_closure hz)]; rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by apply Subtype.ext; ext z; simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =] lemma DomainAlg.toHInftyAlg_apply (G : Set V) (f : DomainAlg G) (z : G) :
    (DomainAlg.toHInftyAlg G f).1 z = f.1 ⟨z.1, subset_closure z.2⟩ := rfl

/-- Restriction `Complex.DomainAlg.toHInftyAlg` preserves the supremum norm. -/
theorem DomainAlg.norm_toHInftyAlg_eq (G : Set V) (f : DomainAlg G) :
    ‖DomainAlg.toHInftyAlg G f‖ = ‖f‖ :=
  le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦
      norm_coe_le_norm f.1 ⟨z.1, subset_closure z.2⟩)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z ↦ by
      obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp z.2
      exact le_of_tendsto ((continuous_norm.comp f.1.continuous).continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr hu_lim)) (Eventually.of_forall fun k ↦
          norm_coe_le_norm (DomainAlg.toHInftyAlg G f).1 ⟨u k, hu_mem k⟩))

/-- The canonical restriction $A(G) \hookrightarrow H^\infty(G)$ is an isometry. -/
theorem DomainAlg.isometry_toHInftyAlg (G : Set V) : Isometry (DomainAlg.toHInftyAlg G) :=
  AddMonoidHomClass.isometry_of_norm (DomainAlg.toHInftyAlg G).toAddMonoidHom
    (DomainAlg.norm_toHInftyAlg_eq G)

/-- The canonical restriction $A(G) \hookrightarrow H^\infty(G)$ is injective. -/
theorem DomainAlg.toHInftyAlg_injective (G : Set V) :
    Function.Injective (DomainAlg.toHInftyAlg G) := (DomainAlg.isometry_toHInftyAlg G).injective

/-- For any open `G ⊆ V`, the image of `DomainAlg G` inside `HInftyAlg G` is norm-closed. -/
theorem DomainAlg.isClosed_range_toHInftyAlg {G : Set V} (hG : IsOpen G) :
    IsClosed (Set.range (DomainAlg.toHInftyAlg G)) :=
  have := completeSpace_domainAlg hG
  (DomainAlg.isometry_toHInftyAlg G).isClosedEmbedding.isClosed_range

/-- The `j`-th coordinate function $z \mapsto z_j$ in `Complex.DomainAlg G` on bounded `G`. -/
noncomputable def DomainAlg.coord {G : Set (ι → ℂ)} (hG : Bornology.IsBounded G) (j : ι) :
    DomainAlg G :=
  DomainAlg.of G
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j).continuous.continuousOn
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j).differentiable.differentiableOn
    (C := (isBounded_iff_forall_norm_le.mp hG.closure).choose) fun z hz ↦
      (norm_le_pi_norm z j).trans ((isBounded_iff_forall_norm_le.mp hG.closure).choose_spec z hz)

@[simp, grind =] lemma DomainAlg.coord_apply {G : Set (ι → ℂ)} (hG : Bornology.IsBounded G) (j : ι)
    (z : closure G) : (DomainAlg.coord hG j).1 z = z.1 j := rfl

@[simp, grind =] lemma DomainAlg.toHInftyAlg_coord {G : Set (ι → ℂ)} (hG : Bornology.IsBounded G)
    (j : ι) : DomainAlg.toHInftyAlg G (DomainAlg.coord hG j) = HInftyAlg.coord hG j := rfl

/-- Point-evaluation Gelfand character $\delta_z \in \mathfrak{M}(A(G))$ at `z : closure G`. -/
noncomputable def DomainAlg.evalCharacter {G : Set V} (z : closure G) :
    characterSpace ℂ (DomainAlg G) where
  val := ⟨⟨⟨fun f ↦ f.1 z, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    (evalCLM ℂ z).continuous.comp continuous_subtype_val⟩
  property := by rw [CharacterSpace.eq_set_map_one_map_mul]; exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Explicit formula for `Complex.DomainAlg.evalCharacter`. -/
lemma DomainAlg.evalCharacter_def {G : Set V} (z : closure G) :
    (DomainAlg.evalCharacter z : DomainAlg G → ℂ) = fun f ↦ f.1 z := rfl

@[simp, grind =] lemma DomainAlg.evalCharacter_apply {G : Set V} (z : closure G) (f : DomainAlg G) :
    DomainAlg.evalCharacter z f = f.1 z := rfl

/-- Point-evaluation characters on `DomainAlg G` separate points of `closure G` for bounded `G`. -/
theorem DomainAlg.evalCharacter_injective {G : Set (ι → ℂ)} (hG : Bornology.IsBounded G) :
    Function.Injective (DomainAlg.evalCharacter (G := G)) := fun _ _ hzw ↦
  Subtype.ext (funext fun j ↦
    congrArg (fun φ : characterSpace ℂ (DomainAlg G) ↦ φ (DomainAlg.coord hG j)) hzw)

/-- Point evaluation `z ↦ DomainAlg.evalCharacter z` is weak-$*$ continuous on `closure G`. -/
theorem DomainAlg.continuous_evalCharacter {G : Set V} :
    Continuous (DomainAlg.evalCharacter (G := G)) :=
  Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun f ↦ f.1.continuous) _

/-- Adjoint spectral map $\mathfrak{M}(H^\infty(G)) \to \mathfrak{M}(A(G))$. -/
noncomputable def DomainAlg.adjointSpectralMap (G : Set V)
    (φ : characterSpace ℂ (HInftyAlg G)) : characterSpace ℂ (DomainAlg G) where
  val := ⟨⟨⟨fun f ↦ φ (DomainAlg.toHInftyAlg G f), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩,
    φ.1.continuous.comp (DomainAlg.isometry_toHInftyAlg G).continuous⟩
  property := by
    rw [CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨by change φ (DomainAlg.toHInftyAlg G 1) = 1; rw [map_one, map_one], fun f g ↦ by
      change φ (DomainAlg.toHInftyAlg G (f * g)) =
        φ (DomainAlg.toHInftyAlg G f) * φ (DomainAlg.toHInftyAlg G g)
      rw [map_mul, map_mul]⟩

@[simp, grind =] lemma DomainAlg.adjointSpectralMap_apply (G : Set V)
    (φ : characterSpace ℂ (HInftyAlg G)) (f : DomainAlg G) :
    DomainAlg.adjointSpectralMap G φ f = φ (DomainAlg.toHInftyAlg G f) := rfl

/-- The adjoint spectral map $\mathfrak{M}(H^\infty(G)) \to \mathfrak{M}(A(G))$ is continuous. -/
theorem DomainAlg.continuous_adjointSpectralMap (G : Set V) :
    Continuous (DomainAlg.adjointSpectralMap G) :=
  Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun f ↦
    (WeakDual.eval_continuous (DomainAlg.toHInftyAlg G f)).comp continuous_subtype_val) _

@[simp, grind =] lemma DomainAlg.adjointSpectralMap_evalCharacter {G : Set V} (z : G) :
    DomainAlg.adjointSpectralMap G (HInftyAlg.evalCharacter z) =
      DomainAlg.evalCharacter ⟨z.1, subset_closure z.2⟩ :=
  Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)

end DomainAlg

/-! ### Radial Dilations, Polynomial Density, and Gelfand Spectrum Identification -/

section PolynomialDensityAndGelfandSpectrum

variable {n : ℕ} {G : Set (Fin n → ℂ)}

private lemma dist_real_smul_self_lt {z : Fin n → ℂ} {r δ M' : ℝ} (hr1 : r < 1) (hM' : 0 < M')
    (hz : ‖z‖ ≤ M') (h1r : 1 - r < δ / M') : dist ((r : ℂ) • z) z < δ := by
  rw [dist_eq_norm, show (r : ℂ) • z - z = (((r - 1 : ℝ) : ℂ)) • z by ext j; simp; ring,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr1),
    show -(r - 1) = 1 - r by ring]
  exact ((mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hr1.le)).trans_lt
    (mul_lt_mul_of_pos_right h1r hM')).trans_eq (div_mul_cancel₀ δ hM'.ne')

/-- Radial dilation $f_r(z) = f(r z)$ on `Complex.DomainAlg G` for `r ∈ [0, 1)`. -/
noncomputable def DomainAlg.dilate
    (hrad : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ closure G, (r : ℂ) • z ∈ G)
    (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : DomainAlg G →ₐ[ℂ] DomainAlg G where
  toFun f :=
    ⟨ofNormedAddCommGroup
      (fun z : closure G ↦ f.1 ⟨(r : ℂ) • z.1, subset_closure (hrad r hr z.1 z.2)⟩)
      (f.1.continuous.comp (((continuous_const (y := (r : ℂ))).smul
        continuous_subtype_val).subtype_mk fun z : closure G ↦ subset_closure (hrad r hr z.1 z.2)))
      ‖f‖ (fun _ ↦ norm_coe_le_norm f.1 _),
      (f.2.comp (differentiableOn_id.const_smul (r : ℂ)) fun z hz ↦
        hrad r hr z (subset_closure hz)).congr fun z hz ↦ by
        rw [bcfZeroExtendOn_of_mem (closure G) _ (subset_closure hz)]
        exact (bcfZeroExtendOn_of_mem (closure G) f.1
          (subset_closure (hrad r hr z (subset_closure hz)))).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by apply Subtype.ext; ext z; simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =] lemma DomainAlg.dilate_apply
    (hrad : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ closure G, (r : ℂ) • z ∈ G)
    (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) (f : DomainAlg G) (z : closure G) :
    (DomainAlg.dilate hrad r hr f).1 z =
      f.1 ⟨(r : ℂ) • z.1, subset_closure (hrad r hr z.1 z.2)⟩ := rfl

/-- Uniform convergence of radial dilations in `DomainAlg G`: $f_r \to f$ in norm as $r \to 1^-$. -/
theorem DomainAlg.tendsto_dilate (hGb : Bornology.IsBounded G)
    (hrad : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ closure G, (r : ℂ) • z ∈ G) (f : DomainAlg G) :
    Tendsto (fun r : ℝ ↦ if hr : r ∈ Ico (0 : ℝ) 1 then DomainAlg.dilate hrad r hr f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hcont : ContinuousOn (bcfZeroExtendOn (closure G) f.1) (closure G) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (f.1.continuous.congr fun z ↦ (bcfZeroExtendOn_of_mem (closure G) f.1 z.2).symm)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_of_isClosed_isBounded isClosed_closure
      hGb.closure).uniformContinuousOn_of_continuous hcont) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hGb.closure
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 (div_pos hδ_pos hM'_pos)))]
    with r ⟨hr_lo, hr_hi⟩
  have hr_mem : r ∈ Ico (0 : ℝ) 1 := ⟨(le_max_left _ _).trans hr_lo.le, hr_hi⟩
  simp only [hr_mem, ↓reduceDIte, dist_eq_norm]
  refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun z ↦ ?_).trans_lt
    (half_lt_self hε)
  have hrz : (r : ℂ) • z.1 ∈ closure G := subset_closure (hrad r hr_mem z.1 z.2)
  have hb := hδ ((r : ℂ) • z.1) hrz z.1 z.2 (dist_real_smul_self_lt hr_hi hM'_pos
    ((hM z.1 z.2).trans (le_max_left M 1))
    (sub_lt_comm.mp ((le_max_right (0 : ℝ) (1 - δ / M')).trans_lt hr_lo)))
  rw [bcfZeroExtendOn_of_mem (closure G) f.1 hrz, bcfZeroExtendOn_of_mem (closure G) f.1 z.2,
    dist_eq_norm] at hb
  exact hb.le

private lemma aeval_coord_apply (hGb : Bornology.IsBounded G) (p : MvPolynomial (Fin n) ℂ)
    (z : closure G) :
    (MvPolynomial.aeval (R := ℂ) (DomainAlg.coord hGb) p).1 z = MvPolynomial.eval z.1 p := by
  let ev : DomainAlg G →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f.1 z, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  change ev (MvPolynomial.aeval (R := ℂ) (DomainAlg.coord hGb) p) = MvPolynomial.eval z.1 p
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]; rfl

private lemma exists_mvPolynomial_norm_sub_dilate_lt (hG : IsOpen G) (hGb : Bornology.IsBounded G)
    (hGc : IsCompleteReinhardt G)
    (hrad : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ closure G, (r : ℂ) • z ∈ G)
    (f : DomainAlg G) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℂ,
      ‖MvPolynomial.aeval (R := ℂ) (DomainAlg.coord hGb) p - DomainAlg.dilate hrad r hr f‖ < ε := by
  classical
  let c := holomorphicTaylorCoeff (bcfZeroExtendOn (closure G) f.1) 0
  let K : Set (Fin n → ℂ) := (fun z : Fin n → ℂ ↦ (r : ℂ) • z) '' closure G
  have hK_sub : K ⊆ G := by rintro _ ⟨z, hz, rfl⟩; exact hrad r hr z hz
  choose ρ hρ_mem hρ_unif using fun w (hwK : w ∈ K) ↦
    show ∃ ρ : Fin n → ℝ, w ∈ (univ.pi fun j ↦ ball 0 (ρ j)) ∧
      TendstoUniformlyOn
        (fun A : Finset (Fin n → ℕ) ↦ fun y : Fin n → ℂ ↦ ∑ α ∈ A, (∏ j, y j ^ α j) • c α)
        (fun y : Fin n → ℂ ↦ ∑' α : Fin n → ℕ, (∏ j, y j ^ α j) • c α) atTop
        (univ.pi fun j ↦ ball 0 (ρ j)) from by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w
      (monomialConvDomain_eq_interior_monomialBoundedSet c ▸
        logReinhardtHull_subset_monomialConvDomain hG hGc f.2
          (subset_logReinhardtHull hG hGc.isReinhardt (hK_sub hwK)))
    let u : Fin n → ℂ := fun j ↦
      if w j = 0 then ((δ / 2 : ℝ) : ℂ) else (((‖w j‖ + δ / 2) / ‖w j‖ : ℝ) : ℂ) * w j
    have hu_mem : u ∈ monomialBoundedSet c := interior_subset (hball ((ball_pi w hδ).symm ▸ by
      intro j _; rw [mem_ball, dist_eq_norm]; dsimp [u]; split_ifs with hwj
      · rw [hwj, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
      · have hp : 0 < ‖w j‖ := norm_pos_iff.mpr hwj
        rw [show (((‖w j‖ + δ / 2) / ‖w j‖ : ℝ) : ℂ) * w j - w j =
          ((δ / 2 / ‖w j‖ : ℝ) : ℂ) * w j by rw [add_div, div_self hp.ne']; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hp.ne']; linarith))
    have hu_norm (j : Fin n) : ‖u j‖ = ‖w j‖ + δ / 2 := by
      dsimp [u]; split_ifs with hwj
      · rw [hwj, norm_zero, zero_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_pos_iff.mpr hwj).ne']
    obtain ⟨M, hM⟩ := mem_monomialBoundedSet_iff.mp hu_mem
    exact ⟨fun j ↦ ‖w j‖ + δ / 4, fun j _ ↦ mem_ball_zero_iff.mpr (by linarith),
      (tendstoUniformlyOn_monomial_of_norm_smul_le hM
        (fun j ↦ add_nonneg (norm_nonneg _) (by positivity))
        (fun j ↦ by rw [hu_norm j]; linarith)).mono (pi_mono fun _ _ ↦ ball_subset_closedBall)⟩
  obtain ⟨T, hT⟩ := ((isCompact_of_isClosed_isBounded isClosed_closure hGb.closure).image
      ((continuous_const (y := (r : ℂ))).smul continuous_id)).elim_finite_subcover
    (fun w : K ↦ univ.pi fun j ↦ ball (0 : ℂ) (ρ w.1 w.2 j))
    (fun _ ↦ isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball)
    fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, hρ_mem w hw⟩
  choose A₀ hA₀ using fun w : K ↦ show ∃ A₀ : Finset (Fin n → ℕ), ∀ A, A₀ ⊆ A →
      ∀ y ∈ univ.pi (fun j ↦ ball (0 : ℂ) (ρ w.1 w.2 j)),
        dist (∑ α ∈ A, (∏ j, y j ^ α j) • c α)
          (∑' α : Fin n → ℕ, (∏ j, y j ^ α j) • c α) < ε / 2 from by
    obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hρ_unif w.1 w.2) (ε / 2) (half_pos hε))
    exact ⟨A₀, fun A hAA y hy ↦ by rw [dist_comm]; exact hA₀ A hAA y hy⟩
  let A : Finset (Fin n → ℕ) := T.biUnion A₀
  let p : MvPolynomial (Fin n) ℂ :=
    ∑ α ∈ A, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (c α * (r : ℂ) ^ (∑ j, α j))
  refine ⟨p, ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun z ↦ ?_).trans_lt
    (half_lt_self hε)⟩
  have hzK : (r : ℂ) • z.1 ∈ K := ⟨z.1, z.2, rfl⟩
  obtain ⟨w, hwT, hzw⟩ := mem_iUnion₂.mp (hT hzK)
  have htsum : (∑' α : Fin n → ℕ, (∏ j, ((r : ℂ) • z.1) j ^ α j) • c α) =
      (DomainAlg.dilate hrad r hr f).1 z :=
    (eqOn_tsum_holomorphicTaylorCoeff_of_isCompleteReinhardt hG hGc f.2 (hK_sub hzK)).trans
      (bcfZeroExtendOn_of_mem (closure G) f.1 (subset_closure (hK_sub hzK)))
  have hp_eval : (MvPolynomial.aeval (R := ℂ) (DomainAlg.coord hGb) p).1 z =
      ∑ α ∈ A, (∏ j, ((r : ℂ) • z.1) j ^ α j) • c α := by
    rw [aeval_coord_apply]; simp only [p, map_sum, MvPolynomial.eval_monomial, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    change (c α * (r : ℂ) ^ ∑ j, α j) * ∏ x, z.1 x ^ α x = _; ring
  change ‖(MvPolynomial.aeval (R := ℂ) (DomainAlg.coord hGb) p).1 z -
    (DomainAlg.dilate hrad r hr f).1 z‖ ≤ ε / 2
  rw [hp_eval, ← htsum, ← dist_eq_norm]
  exact (hA₀ w A (Finset.subset_biUnion_of_mem A₀ hwT) ((r : ℂ) • z.1) hzw).le

/-- **Multivariate polynomial density on complete Reinhardt domains** with radial contraction. -/
theorem DomainAlg.denseRange_mvPolynomial_of_isCompleteReinhardt (hG : IsOpen G)
    (hGb : Bornology.IsBounded G) (hGc : IsCompleteReinhardt G)
    (hrad : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ closure G, (r : ℂ) • z ∈ G) :
    DenseRange (MvPolynomial.aeval (R := ℂ) (DomainAlg.coord hGb)) := by
  rw [Metric.denseRange_iff]; intro f ε hε
  have hIoo : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r, hr, hr_dist⟩ := (hIoo.and (Metric.tendsto_nhds.mp
    (DomainAlg.tendsto_dilate hGb hrad f) (ε / 2) (half_pos hε))).exists
  have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  simp only [hr_ico, ↓reduceDIte, dist_eq_norm] at hr_dist
  obtain ⟨p, hp⟩ := exists_mvPolynomial_norm_sub_dilate_lt hG hGb hGc hrad f hr_ico (half_pos hε)
  refine ⟨p, (dist_triangle f (DomainAlg.dilate hrad r hr_ico f) _).trans_lt
    ((add_lt_add ?_ ?_).trans_eq (add_halves ε))⟩
  · rwa [dist_comm, dist_eq_norm]
  · rwa [dist_comm, dist_eq_norm]

private lemma isCompleteReinhardt_polydisc (n : ℕ) :
    IsCompleteReinhardt (ball (0 : Fin n → ℂ) 1) := by
  rw [isCompleteReinhardt_iff]; intro z w hz hw
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hz ⊢
  exact fun j ↦ (hw j).trans_lt (hz j)

private lemma rad_polydisc (n : ℕ) :
    ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ closure (ball (0 : Fin n → ℂ) 1),
      (r : ℂ) • z ∈ ball (0 : Fin n → ℂ) 1 := fun r hr z hz ↦ by
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp
    (closure_minimal ball_subset_closedBall isClosed_closedBall hz)
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  nlinarith [hr.1, hr.2, norm_nonneg z]

private lemma closure_euclideanBall_zero_one (n : ℕ) :
    closure (euclideanBall (0 : Fin n → ℂ) 1) = {z : Fin n → ℂ | ∑ j : Fin n, ‖z j‖ ^ 2 ≤ 1} := by
  apply Subset.antisymm
  · refine closure_minimal (fun z hz ↦ ?_) (isClosed_le (by fun_prop) continuous_const)
    rw [mem_euclideanBall_iff] at hz; change ∑ j : Fin n, ‖z j‖ ^ 2 ≤ 1
    simpa only [Pi.zero_apply, sub_zero, one_pow] using hz.le
  · intro z hz
    have hlim : Tendsto (fun r : ℝ ↦ (r : ℂ) • z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
      simpa only [Complex.ofReal_one, one_smul] using
        ((Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).smul_const z
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    simp only [mem_euclideanBall_iff, Pi.zero_apply, sub_zero, one_pow, Pi.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow, ← Finset.mul_sum]
    exact (mul_le_of_le_one_right (sq_nonneg r) hz).trans_lt (by nlinarith)

private lemma isCompleteReinhardt_euclideanBall_zero_one (n : ℕ) :
    IsCompleteReinhardt (euclideanBall (0 : Fin n → ℂ) 1) := by
  rw [isCompleteReinhardt_iff]; intro z w hz hw
  simp only [mem_euclideanBall_iff, Pi.zero_apply, sub_zero, one_pow] at hz ⊢
  exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw j) 2).trans_lt hz

private lemma rad_euclideanBall (n : ℕ) :
    ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ closure (euclideanBall (0 : Fin n → ℂ) 1),
      (r : ℂ) • z ∈ euclideanBall (0 : Fin n → ℂ) 1 := fun r hr z hz ↦ by
  rw [closure_euclideanBall_zero_one] at hz
  simp only [mem_euclideanBall_iff, Pi.zero_apply, sub_zero, one_pow, Pi.smul_apply, smul_eq_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_pow, ← Finset.mul_sum]
  exact (mul_le_of_le_one_right (sq_nonneg r) hz).trans_lt (by nlinarith [hr.1, hr.2])

/-- **Polynomial norm-density in $A(\mathbb{D}^n)$**: multivariate polynomials are dense. -/
theorem denseRange_mvPolynomial_domainAlg_polydisc (n : ℕ) :
    DenseRange (MvPolynomial.aeval (R := ℂ)
      (DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1)))) :=
  DomainAlg.denseRange_mvPolynomial_of_isCompleteReinhardt isOpen_ball isBounded_ball
    (isCompleteReinhardt_polydisc n) (rad_polydisc n)

/-- **Polynomial norm-density in $A(\mathbb{B}_n)$**: multivariate polynomials are dense. -/
theorem denseRange_mvPolynomial_domainAlg_euclideanBall (n : ℕ) :
    DenseRange (MvPolynomial.aeval (R := ℂ)
      (DomainAlg.coord (isBounded_euclideanBall (0 : Fin n → ℂ) 1))) :=
  DomainAlg.denseRange_mvPolynomial_of_isCompleteReinhardt (isOpen_euclideanBall 0 1)
    (isBounded_euclideanBall 0 1) (isCompleteReinhardt_euclideanBall_zero_one n)
    (rad_euclideanBall n)

private lemma norm_character_apply_le_domainAlg (hG : IsOpen G) (hne : (closure G).Nonempty)
    (φ : characterSpace ℂ (DomainAlg G)) (f : DomainAlg G) : ‖φ f‖ ≤ ‖f‖ := by
  have := completeSpace_domainAlg hG
  have h1 : ‖(1 : DomainAlg G)‖ = 1 := le_antisymm
    ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp)
    (let ⟨z₀, hz₀⟩ := hne; calc (1 : ℝ) = ‖(1 : DomainAlg G).1 ⟨z₀, hz₀⟩‖ := by simp
      _ ≤ ‖(1 : DomainAlg G)‖ := norm_coe_le_norm _ _)
  have h := spectrum.norm_le_norm_mul_of_mem (CharacterSpace.apply_mem_spectrum φ f)
  rwa [h1, mul_one] at h

private lemma evalCharacter_eq_of_denseRange_mvPolynomial (hGb : Bornology.IsBounded G)
    (hdense : DenseRange (MvPolynomial.aeval (R := ℂ) (DomainAlg.coord hGb)))
    (φ : characterSpace ℂ (DomainAlg G))
    (hz : (fun j ↦ φ (DomainAlg.coord hGb j)) ∈ closure G) :
    DomainAlg.evalCharacter ⟨fun j ↦ φ (DomainAlg.coord hGb j), hz⟩ = φ := by
  apply Subtype.ext; apply ContinuousLinearMap.ext
  refine congrFun (hdense.equalizer (DomainAlg.evalCharacter ⟨_, hz⟩).1.continuous φ.1.continuous
    (funext fun p ↦ ?_))
  change (MvPolynomial.aeval (R := ℂ) (DomainAlg.coord hGb) p).1 ⟨_, hz⟩ =
    φ (MvPolynomial.aeval (R := ℂ) (DomainAlg.coord hGb) p)
  rw [aeval_coord_apply]
  let φ_alg : DomainAlg G →ₐ[ℂ] ℂ := CharacterSpace.toAlgHom φ
  change MvPolynomial.eval (fun j ↦ φ_alg (DomainAlg.coord hGb j)) p =
    φ_alg (MvPolynomial.aeval (R := ℂ) (DomainAlg.coord hGb) p)
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]

/-- Surjectivity of `DomainAlg.evalCharacter` onto the Gelfand spectrum of $A(\mathbb{D}^n)$. -/
theorem DomainAlg.evalCharacter_surjective_polydisc (n : ℕ) :
    Function.Surjective (DomainAlg.evalCharacter (G := ball (0 : Fin n → ℂ) 1)) := fun φ ↦ by
  let hGb : Bornology.IsBounded (ball (0 : Fin n → ℂ) 1) := isBounded_ball
  let z : Fin n → ℂ := fun j ↦ φ (DomainAlg.coord hGb j)
  have hz : z ∈ closure (ball (0 : Fin n → ℂ) 1) := by
    rw [closure_ball (0 : Fin n → ℂ) one_ne_zero, mem_closedBall_zero_iff,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j ↦ (norm_character_apply_le_domainAlg isOpen_ball
      ⟨0, subset_closure (mem_ball_self zero_lt_one)⟩ φ _).trans
      ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun w ↦
        (norm_le_pi_norm w.1 j).trans (mem_closedBall_zero_iff.mp
          (closure_minimal ball_subset_closedBall isClosed_closedBall w.2)))
  exact ⟨⟨z, hz⟩, evalCharacter_eq_of_denseRange_mvPolynomial hGb
    (denseRange_mvPolynomial_domainAlg_polydisc n) φ hz⟩

/-- Bijectivity of `DomainAlg.evalCharacter` onto the Gelfand spectrum of $A(\mathbb{D}^n)$. -/
theorem DomainAlg.evalCharacter_bijective_polydisc (n : ℕ) :
    Function.Bijective (DomainAlg.evalCharacter (G := ball (0 : Fin n → ℂ) 1)) :=
  ⟨DomainAlg.evalCharacter_injective isBounded_ball, DomainAlg.evalCharacter_surjective_polydisc n⟩

/-- Gelfand spectrum homeomorphism $\overline{\mathbb{D}^n} \simeq_t \mathfrak{M}(A(\mathbb{D}^n))$
for the polydisc algebra. -/
noncomputable def DomainAlg.evalCharacterHomeomorphPolydisc (n : ℕ) :
    closure (ball (0 : Fin n → ℂ) 1) ≃ₜ characterSpace ℂ (DomainAlg (ball (0 : Fin n → ℂ) 1)) :=
  have : CompactSpace (closure (ball (0 : Fin n → ℂ) 1)) := isCompact_iff_compactSpace.mp
    (isCompact_of_isClosed_isBounded isClosed_closure isBounded_ball.closure)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (DomainAlg.evalCharacter_bijective_polydisc n))
    DomainAlg.continuous_evalCharacter

@[simp, grind =] lemma DomainAlg.evalCharacterHomeomorphPolydisc_apply (n : ℕ)
    (z : closure (ball (0 : Fin n → ℂ) 1)) :
    DomainAlg.evalCharacterHomeomorphPolydisc n z = DomainAlg.evalCharacter z := rfl

/-- Surjectivity of `DomainAlg.evalCharacter` onto the Gelfand spectrum of $A(\mathbb{B}_n)$. -/
theorem DomainAlg.evalCharacter_surjective_euclideanBall (n : ℕ) :
    Function.Surjective (DomainAlg.evalCharacter (G := euclideanBall (0 : Fin n → ℂ) 1)) :=
  fun φ ↦ by
    let hGb : Bornology.IsBounded (euclideanBall (0 : Fin n → ℂ) 1) := isBounded_euclideanBall 0 1
    let z : Fin n → ℂ := fun j ↦ φ (DomainAlg.coord hGb j)
    have hz : z ∈ closure (euclideanBall (0 : Fin n → ℂ) 1) := by
      rw [closure_euclideanBall_zero_one]
      let L := ∑ j : Fin n, (star (z j)) • DomainAlg.coord hGb j
      let S : ℝ := ∑ j : Fin n, ‖z j‖ ^ 2
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hφL : φ L = (S : ℂ) := by
        dsimp [L, S]; rw [map_sum]; push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]; change star (z j) * z j = (‖z j‖ ^ 2 : ℂ)
        rw [Complex.star_def, Complex.conj_mul']
      have hL_le : ‖L‖ ≤ Real.sqrt S :=
        (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg S)).mpr fun w ↦ by
          have hw : ∑ j : Fin n, ‖w.1 j‖ ^ 2 ≤ 1 := by
            simpa only [closure_euclideanBall_zero_one, mem_ofPred_eq] using w.2
          have hsq : (∑ j : Fin n, ‖z j‖ * ‖w.1 j‖) ^ 2 ≤ Real.sqrt S ^ 2 := by
            rw [Real.sq_sqrt hS0]
            exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖z j‖)
              (fun j ↦ ‖w.1 j‖)).trans (mul_le_of_le_one_right hS0 hw)
          calc ‖L.1 w‖ = ‖∑ j : Fin n, star (z j) * w.1 j‖ := by simp [L, smul_eq_mul]
            _ ≤ ∑ j : Fin n, ‖star (z j) * w.1 j‖ := norm_sum_le _ _
            _ = ∑ j : Fin n, ‖z j‖ * ‖w.1 j‖ := by simp only [norm_mul, norm_star]
            _ ≤ Real.sqrt S := le_of_sq_le_sq hsq (Real.sqrt_nonneg S)
      have hS_le : S ≤ Real.sqrt S :=
        ((Complex.norm_of_nonneg hS0).symm.trans (congrArg norm hφL.symm)).le.trans
          ((norm_character_apply_le_domainAlg (isOpen_euclideanBall 0 1)
            ⟨0, subset_closure (by simp [euclideanBall_def])⟩ φ L).trans hL_le)
      have hS2 : S * S ≤ Real.sqrt S * Real.sqrt S :=
        mul_le_mul hS_le hS_le hS0 (Real.sqrt_nonneg S)
      change S ≤ 1; nlinarith [Real.mul_self_sqrt hS0]
    exact ⟨⟨z, hz⟩, evalCharacter_eq_of_denseRange_mvPolynomial hGb
      (denseRange_mvPolynomial_domainAlg_euclideanBall n) φ hz⟩

/-- Bijectivity of `DomainAlg.evalCharacter` onto the Gelfand spectrum of $A(\mathbb{B}_n)$. -/
theorem DomainAlg.evalCharacter_bijective_euclideanBall (n : ℕ) :
    Function.Bijective (DomainAlg.evalCharacter (G := euclideanBall (0 : Fin n → ℂ) 1)) :=
  ⟨DomainAlg.evalCharacter_injective (isBounded_euclideanBall 0 1),
    DomainAlg.evalCharacter_surjective_euclideanBall n⟩

/-- Gelfand spectrum homeomorphism $\overline{\mathbb{B}_n} \simeq_t \mathfrak{M}(A(\mathbb{B}_n))$
for the Euclidean ball algebra. -/
noncomputable def DomainAlg.evalCharacterHomeomorphEuclideanBall (n : ℕ) :
    closure (euclideanBall (0 : Fin n → ℂ) 1) ≃ₜ
      characterSpace ℂ (DomainAlg (euclideanBall (0 : Fin n → ℂ) 1)) :=
  have : CompactSpace (closure (euclideanBall (0 : Fin n → ℂ) 1)) := isCompact_iff_compactSpace.mp
    (isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_euclideanBall (0 : Fin n → ℂ) 1).closure)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (DomainAlg.evalCharacter_bijective_euclideanBall n))
    DomainAlg.continuous_evalCharacter

@[simp, grind =] lemma DomainAlg.evalCharacterHomeomorphEuclideanBall_apply (n : ℕ)
    (z : closure (euclideanBall (0 : Fin n → ℂ) 1)) :
    DomainAlg.evalCharacterHomeomorphEuclideanBall n z = DomainAlg.evalCharacter z := rfl

end PolynomialDensityAndGelfandSpectrum

/-! ### Multivariate Bergman Space $B(G)$ and $A(G) \hookrightarrow H^\infty(G)$ -/

section BergmanSpace

variable {n : ℕ} {G : Set (Fin n → ℂ)}

/-- The multivariate Bergman space $B(G) = \mathrm{Hol}(G) \cap L^2(G) \subseteq L^2(G)$. -/
noncomputable def domainBergmanSpace (G : Set (Fin n → ℂ)) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict G)) where
  carrier := {u | ∃ f : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ f G ∧ u =ᵐ[volume.restrict G] f}
  zero_mem' := ⟨0, differentiableOn_const 0, by simpa using Lp.coeFn_zero ℂ 2 (volume.restrict G)⟩
  add_mem' := by rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩; exact ⟨f + g, hf.add hg,
    (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := by rintro c u ⟨f, hf, hu⟩; exact ⟨c • f, hf.const_smul c,
    (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- Explicit carrier formula for `Complex.domainBergmanSpace`. -/
lemma domainBergmanSpace_def (G : Set (Fin n → ℂ)) :
    (domainBergmanSpace G : Set (Lp ℂ 2 (volume.restrict G))) =
      {u : Lp ℂ 2 (volume.restrict G) |
        ∃ f : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ f G ∧ u =ᵐ[volume.restrict G] f} := rfl

@[simp, grind =] lemma mem_domainBergmanSpace_iff {u : Lp ℂ 2 (volume.restrict G)} :
    u ∈ domainBergmanSpace G ↔
      ∃ f : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ f G ∧ u =ᵐ[volume.restrict G] f := Iff.rfl

/-- Every bounded holomorphic function on a bounded open set `G ⊆ Fin n → ℂ` lies in $L^2(G)$. -/
theorem HInftyAlg.memLp_bcfZeroExtendOn (hG : IsOpen G) (hGb : Bornology.IsBounded G)
    (f : HInftyAlg G) : MemLp (bcfZeroExtendOn G f.1) 2 (volume.restrict G) :=
  have : IsFiniteMeasure (volume.restrict G) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hGb.measure_lt_top⟩
  MemLp.of_bound (f.2.continuousOn.aestronglyMeasurable hG.measurableSet) ‖f‖
    (Eventually.of_forall (norm_bcfZeroExtendOn_le G f.1))

/-- Continuous linear embedding $H^\infty(G) \hookrightarrow B(G)$ on bounded open `G`. -/
noncomputable def HInftyAlg.toBergman (hG : IsOpen G) (hGb : Bornology.IsBounded G) :
    HInftyAlg G →L[ℂ] domainBergmanSpace G := by
  let m (f : HInftyAlg G) := HInftyAlg.memLp_bcfZeroExtendOn hG hGb f
  let T : HInftyAlg G →ₗ[ℂ] domainBergmanSpace G :=
    { toFun := fun f ↦ ⟨(m f).toLp (bcfZeroExtendOn G f.1),
        ⟨bcfZeroExtendOn G f.1, f.2, (m f).coeFn_toLp⟩⟩
      map_add' := fun f g ↦ by
        apply Subtype.ext; rw [Submodule.coe_add]; apply Lp.ext
        filter_upwards [(m (f + g)).coeFn_toLp, Lp.coeFn_add ((m f).toLp _) ((m g).toLp _),
          (m f).coeFn_toLp, (m g).coeFn_toLp, ae_restrict_mem hG.measurableSet]
          with z hfg ha hf hg hz
        rw [hfg, ha, Pi.add_apply, hf, hg]; simp [hz]
      map_smul' := fun c f ↦ by
        apply Subtype.ext; rw [Submodule.coe_smul, RingHom.id_apply]; apply Lp.ext
        filter_upwards [(m (c • f)).coeFn_toLp, Lp.coeFn_smul c ((m f).toLp _), (m f).coeFn_toLp,
          ae_restrict_mem hG.measurableSet] with z hcf hs hf hz
        rw [hcf, hs, Pi.smul_apply, hf]; simp [hz] }
  refine T.mkContinuous ((volume G) ^ (1 / 2 : ℝ)).toReal fun f ↦ ?_
  have hbound : eLpNorm (bcfZeroExtendOn G f.1) 2 (volume.restrict G) ≤
      (volume G) ^ (1 / 2 : ℝ) * ENNReal.ofReal ‖f.1‖ := by
    simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div] using
      eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict G)
        (f.2.continuousOn.aestronglyMeasurable hG.measurableSet)
        (Eventually.of_forall (norm_bcfZeroExtendOn_le G f.1))
  change ‖(m f).toLp (bcfZeroExtendOn G f.1)‖ ≤ _; rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    hGb.measure_lt_top.ne) ENNReal.ofReal_ne_top) hbound).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg f.1)]; rfl)

/-- `HInftyAlg.toBergman f` equals `bcfZeroExtendOn G f.1` almost everywhere on `G`. -/
theorem HInftyAlg.coeFn_toBergman (hG : IsOpen G) (hGb : Bornology.IsBounded G) (f : HInftyAlg G) :
    ((HInftyAlg.toBergman hG hGb f : domainBergmanSpace G) : Lp ℂ 2 (volume.restrict G))
      =ᵐ[volume.restrict G] bcfZeroExtendOn G f.1 :=
  (HInftyAlg.memLp_bcfZeroExtendOn hG hGb f).coeFn_toLp

/-- `HInftyAlg.toBergman` is injective on any bounded open set `G ⊆ Fin n → ℂ`. -/
theorem HInftyAlg.toBergman_injective (hG : IsOpen G) (hGb : Bornology.IsBounded G) :
    Function.Injective (HInftyAlg.toBergman hG hGb) := fun f g hfg ↦ by
  have hae : bcfZeroExtendOn G f.1 =ᵐ[volume.restrict G] bcfZeroExtendOn G g.1 :=
    (HInftyAlg.coeFn_toBergman hG hGb f).symm.trans
      ((congrArg (fun u : domainBergmanSpace G ↦ (u : Lp ℂ 2 (volume.restrict G))) hfg) ▸
        HInftyAlg.coeFn_toBergman hG hGb g)
  apply Subtype.ext; ext z
  simpa only [bcfZeroExtendOn_of_mem G _ z.2] using
    Measure.eqOn_open_of_ae_eq hae hG f.2.continuousOn g.2.continuousOn z.2

/-- Continuous linear embedding $A(G) \hookrightarrow B(G)$ factoring through $H^\infty(G)$. -/
noncomputable def DomainAlg.toBergman (hG : IsOpen G) (hGb : Bornology.IsBounded G) :
    DomainAlg G →L[ℂ] domainBergmanSpace G :=
  (HInftyAlg.toBergman hG hGb).comp ((DomainAlg.toHInftyAlg G).toLinearMap.mkContinuous 1 fun f ↦
    by rw [one_mul]; exact (DomainAlg.norm_toHInftyAlg_eq G f).le)

/-- `DomainAlg.toBergman` factors as `HInftyAlg.toBergman ∘ DomainAlg.toHInftyAlg`. -/
@[simp, grind =] theorem DomainAlg.toBergman_eq_comp (hG : IsOpen G) (hGb : Bornology.IsBounded G)
    (f : DomainAlg G) :
    DomainAlg.toBergman hG hGb f = HInftyAlg.toBergman hG hGb (DomainAlg.toHInftyAlg G f) := rfl

/-- `DomainAlg.toBergman` is injective on any bounded open set `G ⊆ Fin n → ℂ`. -/
theorem DomainAlg.toBergman_injective (hG : IsOpen G) (hGb : Bornology.IsBounded G) :
    Function.Injective (DomainAlg.toBergman hG hGb) :=
  (HInftyAlg.toBergman_injective hG hGb).comp (DomainAlg.toHInftyAlg_injective G)

private lemma eLpNorm_comp_smul_le (hG : IsOpen G) {r : ℝ} (hr : 0 < r)
    (hsub : ∀ z ∈ G, (r : ℂ) • z ∈ G) {h : (Fin n → ℂ) → ℂ}
    (hh : AEStronglyMeasurable h (volume.restrict G))
    (hhr : AEStronglyMeasurable (fun z ↦ h ((r : ℂ) • z)) (volume.restrict G)) :
    eLpNorm (fun z ↦ h ((r : ℂ) • z)) 2 (volume.restrict G) ≤
      (ENNReal.ofReal ((r ^ Module.finrank ℝ (Fin n → ℂ))⁻¹)) ^ (1 / 2 : ℝ) *
        eLpNorm h 2 (volume.restrict G) := by
  have hsmul (z : Fin n → ℂ) : (r : ℂ) • z = r • z := by ext j; simp [Complex.real_smul]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hhr,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hh,
    ENNReal.toReal_ofNat, one_div]
  have hlint : ∫⁻ z in G, ‖h ((r : ℂ) • z)‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal ((r ^ Module.finrank ℝ (Fin n → ℂ))⁻¹) *
        ∫⁻ w in G, ‖h w‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_indicator hG.measurableSet, ← lintegral_indicator hG.measurableSet]
    have hle : ∫⁻ z, G.indicator (fun z ↦ ‖h ((r : ℂ) • z)‖ₑ ^ (2 : ℝ)) z ∂volume ≤
        ∫⁻ z, G.indicator (fun w ↦ ‖h w‖ₑ ^ (2 : ℝ)) (r • z) ∂volume :=
      lintegral_mono fun z ↦ by
        by_cases hz : z ∈ G
        · rw [indicator_of_mem hz, indicator_of_mem (hsmul z ▸ hsub z hz), hsmul]
        · rw [indicator_of_notMem hz]; exact zero_le
    refine hle.trans_eq ?_
    let e := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit
      (α := Fin n → ℂ)).toMeasurableEquiv
    have hmap : Measure.map e volume =
        ENNReal.ofReal ((r ^ Module.finrank ℝ (Fin n → ℂ))⁻¹) • volume := by
      change Measure.map (fun z : Fin n → ℂ ↦ r • z) volume = _
      rw [Measure.map_addHaar_smul volume hr.ne',
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
    change ∫⁻ z, G.indicator (fun w ↦ ‖h w‖ₑ ^ (2 : ℝ)) (e z) ∂volume = _
    rw [← lintegral_map_equiv (μ := volume) (G.indicator fun w ↦ ‖h w‖ₑ ^ (2 : ℝ)) e, hmap,
      lintegral_smul_measure, smul_eq_mul]
  exact (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))

/-- **Density of $A(G)$ in $B(G)$** on any bounded open `G ⊆ Fin n → ℂ` with radial contraction. -/
theorem DomainAlg.denseRange_toBergman (hG : IsOpen G) (hGb : Bornology.IsBounded G)
    (hrad : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ closure G, (r : ℂ) • z ∈ G) :
    DenseRange (DomainAlg.toBergman hG hGb) := by
  rw [Metric.denseRange_iff]; intro u ε hε
  obtain ⟨f, hf_hol, hu_ae⟩ := mem_domainBergmanSpace_iff.mp u.2
  have hf_memLp : MemLp f 2 (volume.restrict G) := (Lp.memLp u.1).ae_eq hu_ae
  obtain ⟨φ, hφ_supp, hφ_close, hφ_cont, _⟩ :=
    ((memLp_indicator_iff_restrict hG.measurableSet.nullMeasurableSet).mpr
      hf_memLp).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
        (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ε / 6)).ne'
  have hφ_sub : eLpNorm (f - φ) 2 (volume.restrict G) ≤ ENNReal.ofReal (ε / 6) := by
    have hc : eLpNorm (f - φ) 2 (volume.restrict G) =
        eLpNorm (G.indicator f - φ) 2 (volume.restrict G) :=
      eLpNorm_congr_ae (by filter_upwards [ae_restrict_mem hG.measurableSet] with z hz; simp [hz])
    rw [hc]; exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hφ_close
  let Cvol : ℝ := ((volume G) ^ (1 / 2 : ℝ)).toReal + 1
  have hCvol_pos : 0 < Cvol := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (hφ_supp.uniformContinuous_of_continuous hφ_cont) (ε / (3 * Cvol)) (by positivity)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hGb
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hpow_lim : Tendsto (fun r : ℝ ↦ ((r ^ Module.finrank ℝ (Fin n → ℂ))⁻¹) ^ (1 / 2 : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ ↦ (r ^ Module.finrank ℝ (Fin n → ℂ))⁻¹) (𝓝 (1 : ℝ)) (𝓝 1) := by
      simpa only [one_pow, inv_one] using
        ((continuous_pow (M := ℝ) (Module.finrank ℝ (Fin n → ℂ))).tendsto 1).inv₀ (by norm_num)
    simpa only [Real.one_rpow, Function.comp_def] using
      ((Real.continuousAt_rpow_const (1 : ℝ) (1 / 2 : ℝ) (Or.inl one_ne_zero)).tendsto.comp
        h1).mono_left nhdsWithin_le_nhds
  have hev_r : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Ioo (max (0 : ℝ) (1 - δ / M')) 1 :=
    Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 (div_pos hδ_pos hM'_pos)))
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr_pow⟩ :=
    (hev_r.and (hpow_lim.eventually (gt_mem_nhds one_lt_two))).exists
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr_lo
  have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr_hi⟩
  have hfr_cont : ContinuousOn (fun z : Fin n → ℂ ↦ f ((r : ℂ) • z)) (closure G) :=
    hf_hol.continuousOn.comp ((continuous_const (y := (r : ℂ))).smul continuous_id).continuousOn
      fun z hz ↦ hrad r hr_ico z hz
  obtain ⟨C, hC⟩ := (isCompact_of_isClosed_isBounded isClosed_closure
    hGb.closure).exists_bound_of_continuousOn hfr_cont
  let g_r : DomainAlg G := DomainAlg.of G hfr_cont
    (hf_hol.comp (differentiableOn_id.const_smul (r : ℂ)) fun z hz ↦
      hrad r hr_ico z (subset_closure hz)) hC
  refine ⟨g_r, ?_⟩
  have hae_diff :
      ((u.1 - (DomainAlg.toBergman hG hGb g_r).1 : Lp ℂ 2 (volume.restrict G)) : (Fin n → ℂ) → ℂ)
        =ᵐ[volume.restrict G] fun z ↦ f z - f ((r : ℂ) • z) := by
    filter_upwards [Lp.coeFn_sub u.1 (DomainAlg.toBergman hG hGb g_r).1, hu_ae,
      HInftyAlg.coeFn_toBergman hG hGb (DomainAlg.toHInftyAlg G g_r),
      ae_restrict_mem hG.measurableSet] with z hsub h1 h2 hz
    rw [hsub, Pi.sub_apply, h1, DomainAlg.toBergman_eq_comp, h2, bcfZeroExtendOn_of_mem G _ hz]; rfl
  have hm2 : AEStronglyMeasurable (fun z ↦ φ z - φ ((r : ℂ) • z)) (volume.restrict G) :=
    (hφ_cont.sub (hφ_cont.comp ((continuous_const (y := (r : ℂ))).smul
      continuous_id))).aestronglyMeasurable
  have hterm2 : eLpNorm (fun z ↦ φ z - φ ((r : ℂ) • z)) 2 (volume.restrict G) ≤
      ENNReal.ofReal (ε / 3) := by
    have hpt : ∀ᵐ z ∂volume.restrict G, ‖φ z - φ ((r : ℂ) • z)‖ ≤ ε / (3 * Cvol) := by
      filter_upwards [ae_restrict_mem hG.measurableSet] with z hz
      exact (dist_eq_norm (φ z) (φ ((r : ℂ) • z)) ▸ hδ (dist_comm ((r : ℂ) • z) z ▸
        dist_real_smul_self_lt hr_hi hM'_pos ((hM z hz).trans (le_max_left M 1))
          (sub_lt_comm.mp ((le_max_right (0 : ℝ) (1 - δ / M')).trans_lt hr_lo)))).le
    have hle : eLpNorm (fun z ↦ φ z - φ ((r : ℂ) • z)) 2 (volume.restrict G) ≤
        (volume G) ^ (1 / 2 : ℝ) * ENNReal.ofReal (ε / (3 * Cvol)) := by
      simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div] using
        eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict G) hm2 hpt
    refine hle.trans ?_
    rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      hGb.measure_lt_top.ne), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one : ((volume G) ^ (1 / 2 : ℝ)).toReal ≤ Cvol)
      (by positivity)).trans_eq (by field_simp [hCvol_pos.ne']; rfl))
  have hterm3 : eLpNorm (fun z ↦ -((f - φ) ((r : ℂ) • z))) 2 (volume.restrict G) ≤
      ENNReal.ofReal (ε / 3) := by
    change eLpNorm (-(fun z ↦ (f - φ) ((r : ℂ) • z))) 2 (volume.restrict G) ≤ _
    rw [eLpNorm_neg]
    have hpow_le : ENNReal.ofReal ((r ^ Module.finrank ℝ (Fin n → ℂ))⁻¹) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal 2 := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hr_pow.le
    refine ((eLpNorm_comp_smul_le hG hr_pos (fun z hz ↦ hrad r hr_ico z (subset_closure hz))
      (hf_memLp.aestronglyMeasurable.sub hφ_cont.aestronglyMeasurable)
      (((hfr_cont.mono subset_closure).aestronglyMeasurable hG.measurableSet).sub
        (hφ_cont.comp ((continuous_const (y := (r : ℂ))).smul
          continuous_id)).aestronglyMeasurable)).trans (mul_le_mul' hpow_le hφ_sub)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have htot : eLpNorm (fun z ↦ f z - f ((r : ℂ) • z)) 2 (volume.restrict G) ≤
      ENNReal.ofReal (5 * ε / 6) := by
    let a : (Fin n → ℂ) → ℂ := f - φ
    let b : (Fin n → ℂ) → ℂ := fun z ↦ φ z - φ ((r : ℂ) • z)
    let c : (Fin n → ℂ) → ℂ := fun z ↦ -((f - φ) ((r : ℂ) • z))
    rw [show (fun z ↦ f z - f ((r : ℂ) • z)) = (a + b) + c by ext z; simp [a, b, c, Pi.sub_apply]]
    exact ((eLpNorm_add_le (f := a + b) (g := c) (p := 2) (μ := volume.restrict G)
      one_le_two).trans (add_le_add (eLpNorm_add_le (f := a) (g := b) (p := 2)
      (μ := volume.restrict G) one_le_two) le_rfl)).trans ((add_le_add (add_le_add hφ_sub hterm2)
      hterm3).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))
  change dist u.1 (DomainAlg.toBergman hG hGb g_r).1 < ε
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae_diff]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_lt (by linarith)

/-- Density of $A(\mathbb{D}^n)$ in the Bergman space $B(\mathbb{D}^n)$. -/
theorem DomainAlg.denseRange_toBergman_polydisc (n : ℕ) :
    DenseRange (DomainAlg.toBergman (G := ball (0 : Fin n → ℂ) 1) isOpen_ball isBounded_ball) :=
  DomainAlg.denseRange_toBergman isOpen_ball isBounded_ball (rad_polydisc n)

/-- Density of $A(\mathbb{B}_n)$ in the Bergman space $B(\mathbb{B}_n)$. -/
theorem DomainAlg.denseRange_toBergman_euclideanBall (n : ℕ) :
    DenseRange (DomainAlg.toBergman (G := euclideanBall (0 : Fin n → ℂ) 1)
      (isOpen_euclideanBall 0 1) (isBounded_euclideanBall 0 1)) :=
  DomainAlg.denseRange_toBergman (isOpen_euclideanBall 0 1) (isBounded_euclideanBall 0 1)
    (rad_euclideanBall n)

/-- Density of multivariate polynomials in the Bergman space $B(\mathbb{D}^n)$. -/
theorem denseRange_mvPolynomial_bergmanSpace_polydisc (n : ℕ) :
    DenseRange ((DomainAlg.toBergman (G := ball (0 : Fin n → ℂ) 1) isOpen_ball isBounded_ball) ∘
      MvPolynomial.aeval (R := ℂ)
        (DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1)))) :=
  (DomainAlg.denseRange_toBergman_polydisc n).comp (denseRange_mvPolynomial_domainAlg_polydisc n)
    (DomainAlg.toBergman isOpen_ball isBounded_ball).continuous

/-- Density of multivariate polynomials in the Bergman space $B(\mathbb{B}_n)$. -/
theorem denseRange_mvPolynomial_bergmanSpace_euclideanBall (n : ℕ) :
    DenseRange ((DomainAlg.toBergman (G := euclideanBall (0 : Fin n → ℂ) 1)
        (isOpen_euclideanBall 0 1) (isBounded_euclideanBall 0 1)) ∘
      MvPolynomial.aeval (R := ℂ)
        (DomainAlg.coord (isBounded_euclideanBall (0 : Fin n → ℂ) 1))) :=
  (DomainAlg.denseRange_toBergman_euclideanBall n).comp
    (denseRange_mvPolynomial_domainAlg_euclideanBall n)
    (DomainAlg.toBergman (isOpen_euclideanBall 0 1) (isBounded_euclideanBall 0 1)).continuous

end BergmanSpace

/-! ### Non-Vacuity Positive and Negative Witnesses -/

section Witnesses

private lemma not_differentiableOn_conj_coord (n : ℕ) :
    ¬ DifferentiableOn ℂ (fun z : Fin (n + 1) → ℂ ↦ star (z 0))
      (ball (0 : Fin (n + 1) → ℂ) 1) := fun hdiff ↦ by
  have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ star w) 0 :=
    DifferentiableAt.comp (g := fun z : Fin (n + 1) → ℂ ↦ star (z 0))
      (f := fun w : ℂ ↦ fun _ : Fin (n + 1) ↦ w) 0
      (hdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
      (differentiableAt_pi.mpr fun _ ↦ differentiableAt_id)
  have huniq := (hcomp.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have h1 : fderiv ℂ (fun w : ℂ ↦ star w) 0 1 = 1 := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) huniq
  have hI : fderiv ℂ (fun w : ℂ ↦ star w) 0 Complex.I = -Complex.I := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) huniq
  have hlin : fderiv ℂ (fun w : ℂ ↦ star w) 0 Complex.I = Complex.I := by
    rw [← mul_one Complex.I, ← smul_eq_mul, map_smul, h1, smul_eq_mul, mul_one]
  exact Complex.I_ne_zero (by linear_combination (hlin.symm.trans hI) / 2)

/-- Positive witness: `coord 0` is nonzero in `DomainAlg` and `domainBergmanSpace`. -/
theorem exists_nonzero_domainAlg_and_bergman_polydisc (n : ℕ) :
    let hGb : Bornology.IsBounded (ball (0 : Fin (n + 1) → ℂ) 1) := isBounded_ball
    DomainAlg.coord hGb 0 ≠ 0 ∧
      DomainAlg.toBergman isOpen_ball hGb (DomainAlg.coord hGb 0) ≠ 0 := by
  intro hGb
  have hne : DomainAlg.coord hGb 0 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f : DomainAlg (ball (0 : Fin (n + 1) → ℂ) 1) ↦
      f.1 ⟨fun _ ↦ (1 / 2 : ℂ), subset_closure (by
        rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; intro _; norm_num)⟩) h0
    norm_num at hval
  exact ⟨hne, fun h0 ↦ hne (DomainAlg.toBergman_injective isOpen_ball hGb
    (by simpa only [map_zero] using h0))⟩

/-- Negative witness: $z \mapsto \overline{z_0}$ is bounded continuous on
$\overline{\mathbb{D}^{n+1}}$ but not in `DomainAlg`. -/
theorem exists_notMem_domainAlg_polydisc (n : ℕ) :
    ∃ f : closure (ball (0 : Fin (n + 1) → ℂ) 1) →ᵇ ℂ,
      f ∉ DomainAlg (ball (0 : Fin (n + 1) → ℂ) 1) :=
  let f : closure (ball (0 : Fin (n + 1) → ℂ) 1) →ᵇ ℂ :=
    ofNormedAddCommGroup (fun z ↦ star (z.1 0))
      (continuous_star.comp ((continuous_apply 0).comp continuous_subtype_val)) 1 fun z ↦ by
        rw [norm_star]; exact (norm_le_pi_norm z.1 0).trans (mem_closedBall_zero_iff.mp
          (closure_minimal ball_subset_closedBall isClosed_closedBall z.2))
  ⟨f, fun hf ↦ not_differentiableOn_conj_coord n
    (hf.congr fun z hz ↦ (bcfZeroExtendOn_of_mem _ f (subset_closure hz)).symm)⟩

/-- Negative witness: the $L^2$-class of $z \mapsto \overline{z_0}$ on $\mathbb{D}^{n+1}$ is not
in `domainBergmanSpace`. -/
theorem exists_notMem_bergmanSpace_polydisc (n : ℕ) :
    ∃ u : Lp ℂ 2 (volume.restrict (ball (0 : Fin (n + 1) → ℂ) 1)),
      u ∉ domainBergmanSpace (ball (0 : Fin (n + 1) → ℂ) 1) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Fin (n + 1) → ℂ) 1)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using isBounded_ball.measure_lt_top⟩
  have hmem : MemLp (fun z : Fin (n + 1) → ℂ ↦ star (z 0)) 2
      (volume.restrict (ball (0 : Fin (n + 1) → ℂ) 1)) :=
    MemLp.of_bound (continuous_star.comp (continuous_apply 0)).aestronglyMeasurable 1 (by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      rw [norm_star]; exact (norm_le_pi_norm z 0).trans (mem_ball_zero_iff.mp hz).le)
  refine ⟨hmem.toLp _, fun hu ↦ ?_⟩
  obtain ⟨g, hg_hol, hgu⟩ := mem_domainBergmanSpace_iff.mp hu
  exact not_differentiableOn_conj_coord n (hg_hol.congr (Measure.eqOn_open_of_ae_eq
    (hmem.coeFn_toLp.symm.trans hgu) isOpen_ball
    (continuous_star.comp (continuous_apply 0)).continuousOn hg_hol.continuousOn))

end Witnesses

end Complex
