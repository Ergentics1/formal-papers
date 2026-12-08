module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.MFDeriv.Opens
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.PiecewiseCurves
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.ParametricFlow

import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Foliated Horizontal Charts and Local Horizontal Submanifolds

Foliated slice charts and local embedded horizontal submanifolds for smooth vector fields and
tangent distributions on finite-dimensional real normed spaces:

- `Manifold.FoliatedHorizontalChart`: `C^(n+1)` foliated horizontal slice charts of dimension `k`
  on `U ⊆ E`, with leaf embeddings `leafEmbeddingAt` / `leafEmbedding`, invertible Fréchet
  derivatives, and the canonical `0`-dimensional chart `zeroDim`.
- `Manifold.exists_foliatedHorizontalChart`: construction of a `C^(n+1)` foliated horizontal
  chart centered at `p ∈ U` for `m` vector fields linearly independent at `p`.
- `Manifold.exists_submanifold_horizontalConnected` and
  `Manifold.exists_submanifold_carnotCaratheodoryEDist_lt_top`: local `m`-dimensional `C^(n+1)`
  embedded submanifold `V_p^m ⊆ U` containing `p` on which any two points are piecewise-`C¹`
  horizontally joined in `U` (and at finite Carnot–Carathéodory distance).
- `Manifold.heisenbergFrame`, `Manifold.heisenbergDistribution`, and
  `Manifold.heisenbergFoliatedChart_witness`: concrete 3D Heisenberg / contact distribution witness.

## Main declarations

- `Manifold.FoliatedHorizontalChart`, `Manifold.FoliatedHorizontalChart.basePoint`,
  `Manifold.FoliatedHorizontalChart.toOpenPartialHomeomorph`,
  `Manifold.FoliatedHorizontalChart.fderiv_toFun_isInvertible`,
  `Manifold.FoliatedHorizontalChart.leafEmbeddingAt`,
  `Manifold.FoliatedHorizontalChart.leafEmbedding`,
  `Manifold.FoliatedHorizontalChart.range_leafEmbeddingAt_subset_and_joined`,
  `Manifold.FoliatedHorizontalChart.zeroDim`.
- `Manifold.exists_foliatedHorizontalChart`, `Manifold.exists_submanifold_horizontalConnected`,
  `Manifold.exists_submanifold_carnotCaratheodoryEDist_lt_top`.
- `Manifold.heisenbergFrame`, `Manifold.heisenbergDistribution`,
  `Manifold.heisenbergFrame_contDiff`, `Manifold.heisenbergFrame_linearIndependent`,
  `Manifold.heisenbergFoliatedChart_witness`.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped Bundle ContDiff ENNReal Manifold TauCeti

namespace Manifold

section FoliatedHorizontalChart

/-- A `C^(n+1)` foliated horizontal chart of slice dimension `k` on `U ⊆ E` for a distribution `D`:
an open product box `paramOpen ×ˢ leafOpen` in `ℝ^(dim E - k) × ℝ^k` mapped diffeomorphically onto
an open subset `targetOpen ⊆ U` such that every `c`-slice `ξ ↦ toFun (c, ξ)` is piecewise-`C¹`
horizontally joined in `U` for `D`. -/
@[ext]
structure FoliatedHorizontalChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ∞) (U : Set E) (D : E → Submodule ℝ E) (k : ℕ) where
  /-- Open parameter domain in `Fin (Module.finrank ℝ E - k) → ℝ`. -/
  paramOpen : Set (Fin (Module.finrank ℝ E - k) → ℝ)
  /-- Open leaf domain in `Fin k → ℝ`. -/
  leafOpen : Set (Fin k → ℝ)
  /-- Base parameter coordinate. -/
  baseParam : Fin (Module.finrank ℝ E - k) → ℝ
  /-- Base leaf coordinate. -/
  baseLeaf : Fin k → ℝ
  /-- Open target neighborhood in `E`. -/
  targetOpen : Set E
  /-- Forward chart map `paramOpen ×ˢ leafOpen → targetOpen`. -/
  toFun : (Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ) → E
  /-- Inverse chart map `targetOpen → paramOpen ×ˢ leafOpen`. -/
  invFun : E → (Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ)
  /-- `paramOpen` is open. -/
  isOpen_paramOpen : IsOpen paramOpen
  /-- `leafOpen` is open. -/
  isOpen_leafOpen : IsOpen leafOpen
  /-- `targetOpen` is open. -/
  isOpen_targetOpen : IsOpen targetOpen
  /-- `baseParam` lies in `paramOpen`. -/
  baseParam_mem : baseParam ∈ paramOpen
  /-- `baseLeaf` lies in `leafOpen`. -/
  baseLeaf_mem : baseLeaf ∈ leafOpen
  /-- `toFun` is `C^(n+1)` on `paramOpen ×ˢ leafOpen`. -/
  contDiffOn_toFun : ContDiffOn ℝ (n + 1) toFun (paramOpen ×ˢ leafOpen)
  /-- `invFun` is `C^(n+1)` on `targetOpen`. -/
  contDiffOn_invFun : ContDiffOn ℝ (n + 1) invFun targetOpen
  /-- `toFun` maps `paramOpen ×ˢ leafOpen` into `targetOpen`. -/
  mapsTo_toFun_target : MapsTo toFun (paramOpen ×ˢ leafOpen) targetOpen
  /-- `invFun` maps `targetOpen` into `paramOpen ×ˢ leafOpen`. -/
  mapsTo_invFun : MapsTo invFun targetOpen (paramOpen ×ˢ leafOpen)
  /-- Left inverse identity on `paramOpen ×ˢ leafOpen`. -/
  left_inv' : ∀ ⦃x⦄, x ∈ paramOpen ×ˢ leafOpen → invFun (toFun x) = x
  /-- Right inverse identity on `targetOpen`. -/
  right_inv' : ∀ ⦃y⦄, y ∈ targetOpen → toFun (invFun y) = y
  /-- `toFun` maps `paramOpen ×ˢ leafOpen` into `U`. -/
  mapsTo_toFun : MapsTo toFun (paramOpen ×ˢ leafOpen) U
  /-- Slice dimension bound `k ≤ Module.finrank ℝ E`. -/
  hk_le : k ≤ Module.finrank ℝ E
  /-- Any two points in the same `c`-slice are piecewise-`C¹` horizontally joined in `U`. -/
  horizontalJoined : ∀ c ∈ paramOpen, ∀ ξ₁ ∈ leafOpen, ∀ ξ₂ ∈ leafOpen,
    PiecewiseHorizontalJoinedIn U D (toFun (c, ξ₁)) (toFun (c, ξ₂))

namespace FoliatedHorizontalChart

section API

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ∞} {U : Set E} {D : E → Submodule ℝ E} {k : ℕ}

/-- The base point `Φ.toFun (Φ.baseParam, Φ.baseLeaf)` of a foliated horizontal chart. -/
def basePoint (Φ : FoliatedHorizontalChart E n U D k) : E :=
  Φ.toFun (Φ.baseParam, Φ.baseLeaf)

/-- Definitional unfolding of `FoliatedHorizontalChart.basePoint`. -/
lemma basePoint_def (Φ : FoliatedHorizontalChart E n U D k) :
    Φ.basePoint = Φ.toFun (Φ.baseParam, Φ.baseLeaf) :=
  rfl

/-- The base point of a foliated horizontal chart belongs to `targetOpen`. -/
@[simp]
theorem basePoint_mem_targetOpen (Φ : FoliatedHorizontalChart E n U D k) :
    Φ.basePoint ∈ Φ.targetOpen :=
  Φ.mapsTo_toFun_target ⟨Φ.baseParam_mem, Φ.baseLeaf_mem⟩

/-- The base point of a foliated horizontal chart belongs to `U`. -/
@[simp]
theorem basePoint_mem_U (Φ : FoliatedHorizontalChart E n U D k) :
    Φ.basePoint ∈ U :=
  Φ.mapsTo_toFun ⟨Φ.baseParam_mem, Φ.baseLeaf_mem⟩

/-- Left inverse identity for `FoliatedHorizontalChart`. -/
@[simp]
theorem left_inv (Φ : FoliatedHorizontalChart E n U D k)
    {x : (Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ)}
    (hx : x ∈ Φ.paramOpen ×ˢ Φ.leafOpen) :
    Φ.invFun (Φ.toFun x) = x :=
  Φ.left_inv' hx

/-- Right inverse identity for `FoliatedHorizontalChart`. -/
@[simp]
theorem right_inv (Φ : FoliatedHorizontalChart E n U D k)
    {y : E} (hy : y ∈ Φ.targetOpen) :
    Φ.toFun (Φ.invFun y) = y :=
  Φ.right_inv' hy

/-- Evaluating `invFun` at `basePoint` recovers `(baseParam, baseLeaf)`. -/
@[simp]
theorem invFun_basePoint (Φ : FoliatedHorizontalChart E n U D k) :
    Φ.invFun Φ.basePoint = (Φ.baseParam, Φ.baseLeaf) :=
  Φ.left_inv ⟨Φ.baseParam_mem, Φ.baseLeaf_mem⟩

/-- Package a `FoliatedHorizontalChart` as an `OpenPartialHomeomorph`. -/
def toOpenPartialHomeomorph (Φ : FoliatedHorizontalChart E n U D k) :
    OpenPartialHomeomorph ((Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ)) E where
  toFun := Φ.toFun
  invFun := Φ.invFun
  source := Φ.paramOpen ×ˢ Φ.leafOpen
  target := Φ.targetOpen
  map_source' _ hx := Φ.mapsTo_toFun_target hx
  map_target' _ hy := Φ.mapsTo_invFun hy
  left_inv' _ hx := Φ.left_inv' hx
  right_inv' _ hy := Φ.right_inv' hy
  open_source := Φ.isOpen_paramOpen.prod Φ.isOpen_leafOpen
  open_target := Φ.isOpen_targetOpen
  continuousOn_toFun := Φ.contDiffOn_toFun.continuousOn
  continuousOn_invFun := Φ.contDiffOn_invFun.continuousOn

/-- The Fréchet derivative of `Φ.toFun` is invertible at every point of `paramOpen ×ˢ leafOpen`. -/
theorem fderiv_toFun_isInvertible (Φ : FoliatedHorizontalChart E n U D k)
    {x : (Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ)}
    (hx : x ∈ Φ.paramOpen ×ˢ Φ.leafOpen) :
    (fderiv ℝ Φ.toFun x).IsInvertible := by
  have hy : Φ.toFun x ∈ Φ.targetOpen := Φ.mapsTo_toFun_target hx
  have hfx : DifferentiableAt ℝ Φ.toFun x :=
    (Φ.contDiffOn_toFun.differentiableOn (by simp)).differentiableAt
      ((Φ.isOpen_paramOpen.prod Φ.isOpen_leafOpen).mem_nhds hx)
  have hfy : DifferentiableAt ℝ Φ.invFun (Φ.toFun x) :=
    (Φ.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
      (Φ.isOpen_targetOpen.mem_nhds hy)
  have hleft_id : Φ.invFun ∘ Φ.toFun =ᶠ[𝓝 x] id :=
    eventually_of_mem ((Φ.isOpen_paramOpen.prod Φ.isOpen_leafOpen).mem_nhds hx)
      fun z hz ↦ Φ.left_inv hz
  have hright_id : Φ.toFun ∘ Φ.invFun =ᶠ[𝓝 (Φ.toFun x)] id :=
    eventually_of_mem (Φ.isOpen_targetOpen.mem_nhds hy) fun w hw ↦ Φ.right_inv hw
  have h1 := (hfy.hasFDerivAt.comp x hfx.hasFDerivAt).congr_of_eventuallyEq hleft_id.symm
    |>.unique (hasFDerivAt_id x)
  have hfx' : HasFDerivAt Φ.toFun (fderiv ℝ Φ.toFun x) (Φ.invFun (Φ.toFun x)) := by
    rw [Φ.left_inv hx]
    exact hfx.hasFDerivAt
  have h2 := (hfx'.comp (Φ.toFun x) hfy.hasFDerivAt).congr_of_eventuallyEq hright_id.symm
    |>.unique (hasFDerivAt_id (Φ.toFun x))
  exact ⟨{
    toFun := fderiv ℝ Φ.toFun x
    invFun := fderiv ℝ Φ.invFun (Φ.toFun x)
    map_add' := map_add _
    map_smul' := map_smul _
    left_inv := DFunLike.congr_fun h1
    right_inv := DFunLike.congr_fun h2
    continuous_toFun := (fderiv ℝ Φ.toFun x).continuous
    continuous_invFun := (fderiv ℝ Φ.invFun (Φ.toFun x)).continuous }, rfl⟩

/-- The Fréchet derivative of `Φ.toFun` at `(Φ.baseParam, Φ.baseLeaf)` is invertible. -/
theorem fderiv_toFun_base_isInvertible (Φ : FoliatedHorizontalChart E n U D k) :
    (fderiv ℝ Φ.toFun (Φ.baseParam, Φ.baseLeaf)).IsInvertible :=
  Φ.fderiv_toFun_isInvertible ⟨Φ.baseParam_mem, Φ.baseLeaf_mem⟩

/-- The `C^(n+1)` smooth embedding of the leaf `Opens.mk Φ.leafOpen Φ.isOpen_leafOpen` into `E`
at a parameter `c ∈ Φ.paramOpen`. -/
noncomputable def leafEmbeddingAt (Φ : FoliatedHorizontalChart E n U D k)
    {c : Fin (Module.finrank ℝ E - k) → ℝ} (hc : c ∈ Φ.paramOpen) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (n + 1)
      (TopologicalSpace.Opens.mk Φ.leafOpen Φ.isOpen_leafOpen) E := by
  classical
  let Ω := TopologicalSpace.Opens.mk Φ.leafOpen Φ.isOpen_leafOpen
  let ψ : Ω → E := fun ξ ↦ Φ.toFun (c, ξ.1)
  have hψ_smooth : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (n + 1) ψ := by
    have hslice : ContDiffOn ℝ (n + 1) (fun ξ : Fin k → ℝ ↦ Φ.toFun (c, ξ)) Φ.leafOpen :=
      Φ.contDiffOn_toFun.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun ξ hξ ↦ ⟨hc, hξ⟩
    exact (contMDiffOn_iff_contDiffOn.mpr hslice).comp_contMDiff
      contMDiff_subtype_val fun ξ ↦ ξ.2
  let g : E → Ω := fun y ↦
    if hy : (Φ.invFun y).2 ∈ Φ.leafOpen then ⟨(Φ.invFun y).2, hy⟩
    else ⟨Φ.baseLeaf, Φ.baseLeaf_mem⟩
  have hg_left : Function.LeftInverse g ψ := fun ξ ↦ by
    have hinv : Φ.invFun (ψ ξ) = (c, ξ.1) := Φ.left_inv ⟨hc, ξ.2⟩
    have hmem : (Φ.invFun (ψ ξ)).2 ∈ Φ.leafOpen := by rw [hinv]; exact ξ.2
    simp only [g, hmem, ↓reduceDIte]
    exact Subtype.ext (show (Φ.invFun (ψ ξ)).2 = ξ.1 by rw [hinv])
  have hg_diff : ∀ ξ : Ω, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) g (ψ ξ) := by
    intro ξ
    have hmem : ψ ξ ∈ Φ.targetOpen := Φ.mapsTo_toFun_target ⟨hc, ξ.2⟩
    rw [← TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff]
    have heq : (Subtype.val : Ω → Fin k → ℝ) ∘ g =ᶠ[𝓝 (ψ ξ)]
        fun y ↦ (Φ.invFun y).2 := by
      filter_upwards [Φ.isOpen_targetOpen.mem_nhds hmem] with y hy
      have hy2 : (Φ.invFun y).2 ∈ Φ.leafOpen := (Φ.mapsTo_invFun hy).2
      simp [g, hy2]
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ heq
    have hinv_diff : DifferentiableAt ℝ Φ.invFun (ψ ξ) :=
      (Φ.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
        (Φ.isOpen_targetOpen.mem_nhds hmem)
    exact (differentiableAt_snd.comp (ψ ξ) hinv_diff).mdifferentiableAt
  have himm : Manifold.IsImmersion 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (n + 1) ψ :=
    ContMDiff.isImmersion_of_leftInverse hψ_smooth (by simp) hg_diff hg_left
  have hemb : IsEmbedding ψ := by
    let ι : Ω → Φ.paramOpen ×ˢ Φ.leafOpen := fun ξ ↦ ⟨(c, ξ.1), ⟨hc, ξ.2⟩⟩
    let p : Φ.paramOpen ×ˢ Φ.leafOpen → Ω := fun z ↦ ⟨z.1.2, z.2.2⟩
    have hι_cont : Continuous ι :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    have hp_cont : Continuous p := continuous_subtype_val.snd.subtype_mk _
    have hpι : p ∘ ι = id := funext fun _ ↦ rfl
    have hι_ind : IsInducing ι := IsInducing.of_comp hι_cont hp_cont (hpι ▸ IsInducing.id)
    have hι : IsEmbedding ι := ⟨hι_ind, fun a b hab ↦ Subtype.ext (congrArg (fun z ↦ z.1.2) hab)⟩
    exact (IsEmbedding.subtypeVal.comp
      Φ.toOpenPartialHomeomorph.toHomeomorphSourceTarget.isEmbedding).comp hι
  exact TauCeti.SmoothEmbedding.ofIsSmoothEmbedding ψ ⟨himm, hemb⟩

/-- Evaluation of `FoliatedHorizontalChart.leafEmbeddingAt`. -/
@[simp]
theorem leafEmbeddingAt_apply (Φ : FoliatedHorizontalChart E n U D k)
    {c : Fin (Module.finrank ℝ E - k) → ℝ} (hc : c ∈ Φ.paramOpen)
    (ξ : TopologicalSpace.Opens.mk Φ.leafOpen Φ.isOpen_leafOpen) :
    Φ.leafEmbeddingAt hc ξ = Φ.toFun (c, ξ.1) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ ξ

/-- The `C^(n+1)` smooth embedding of the base leaf `Opens.mk Φ.leafOpen Φ.isOpen_leafOpen`
into `E`. -/
noncomputable def leafEmbedding (Φ : FoliatedHorizontalChart E n U D k) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (n + 1)
      (TopologicalSpace.Opens.mk Φ.leafOpen Φ.isOpen_leafOpen) E :=
  Φ.leafEmbeddingAt Φ.baseParam_mem

/-- Evaluation of `FoliatedHorizontalChart.leafEmbedding`. -/
@[simp]
theorem leafEmbedding_apply (Φ : FoliatedHorizontalChart E n U D k)
    (ξ : TopologicalSpace.Opens.mk Φ.leafOpen Φ.isOpen_leafOpen) :
    Φ.leafEmbedding ξ = Φ.toFun (Φ.baseParam, ξ.1) :=
  Φ.leafEmbeddingAt_apply Φ.baseParam_mem ξ

/-- The image of any leaf embedding lies in `U`, and any two points in it are piecewise-`C¹`
horizontally joined in `U`. -/
theorem range_leafEmbeddingAt_subset_and_joined (Φ : FoliatedHorizontalChart E n U D k)
    {c : Fin (Module.finrank ℝ E - k) → ℝ} (hc : c ∈ Φ.paramOpen) :
    Set.range (Φ.leafEmbeddingAt hc) ⊆ U ∧
      ∀ x ∈ Set.range (Φ.leafEmbeddingAt hc), ∀ y ∈ Set.range (Φ.leafEmbeddingAt hc),
        PiecewiseHorizontalJoinedIn U D x y := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨ξ, rfl⟩
    rw [leafEmbeddingAt_apply]
    exact Φ.mapsTo_toFun ⟨hc, ξ.2⟩
  · rintro _ ⟨ξ₁, rfl⟩ _ ⟨ξ₂, rfl⟩
    rw [leafEmbeddingAt_apply, leafEmbeddingAt_apply]
    exact Φ.horizontalJoined c hc ξ₁ ξ₁.2 ξ₂ ξ₂.2

/-- Canonical `0`-dimensional foliated horizontal chart on an open set `U ⊆ E` centered at
`p ∈ U`, whose `0`-dimensional slices are singletons. -/
noncomputable def zeroDim (n : ℕ∞) {U : Set E} (hU : IsOpen U) (D : E → Submodule ℝ E)
    {p : E} (hp : p ∈ U) : FoliatedHorizontalChart E n U D 0 :=
  let e : (Fin (Module.finrank ℝ E - 0) → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  { paramOpen := e ⁻¹' U
    leafOpen := Set.univ
    baseParam := e.symm p
    baseLeaf := 0
    targetOpen := U
    toFun := fun x ↦ e x.1
    invFun := fun y ↦ (e.symm y, 0)
    isOpen_paramOpen := hU.preimage e.continuous
    isOpen_leafOpen := isOpen_univ
    isOpen_targetOpen := hU
    baseParam_mem := by simpa using hp
    baseLeaf_mem := Set.mem_univ 0
    contDiffOn_toFun := (e.contDiff.comp contDiff_fst).contDiffOn
    contDiffOn_invFun := (e.symm.contDiff.prodMk contDiff_const).contDiffOn
    mapsTo_toFun_target := fun _ hx ↦ hx.1
    mapsTo_invFun := fun _ hy ↦ ⟨by simpa using hy, Set.mem_univ 0⟩
    left_inv' := fun x _ ↦ Prod.ext (e.symm_apply_apply x.1) (Subsingleton.elim 0 x.2)
    right_inv' := fun y _ ↦ e.apply_symm_apply y
    mapsTo_toFun := fun _ hx ↦ hx.1
    hk_le := Nat.zero_le _
    horizontalJoined := fun c hc ξ₁ _ ξ₂ _ ↦ by
      rw [Subsingleton.elim ξ₁ ξ₂]
      exact PiecewiseHorizontalJoinedIn.refl hc }

/-- The base point of `FoliatedHorizontalChart.zeroDim` is `p`. -/
@[simp]
theorem zeroDim_basePoint (n : ℕ∞) {U : Set E} (hU : IsOpen U) (D : E → Submodule ℝ E)
    {p : E} (hp : p ∈ U) : (zeroDim n hU D hp).basePoint = p :=
  ContinuousLinearEquiv.apply_symm_apply _ p

end API

end FoliatedHorizontalChart

/-- Existence of a `C^(n+1)` foliated horizontal chart centered at `p ∈ U` for `m` vector fields
`X : Fin m → E → E` of class `C^(n+1)` on open `U ⊆ E` that are linearly independent at `p`. -/
theorem exists_foliatedHorizontalChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ∞) {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    {m : ℕ} (X : Fin m → E → E) (hX : ∀ j, ContDiffOn ℝ (n + 1) (X j) U)
    (hlin : LinearIndependent ℝ (fun j ↦ X j p)) :
    ∃ Φ : FoliatedHorizontalChart E n U
        (fun x ↦ Submodule.span ℝ (Set.range (X · x))) m,
      Φ.basePoint = p := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let D : E → Submodule ℝ E := fun x ↦ Submodule.span ℝ (Set.range (X · x))
  let S : Submodule ℝ E := D p
  have hS_dim : Module.finrank ℝ S = m := (finrank_span_eq_card hlin).trans (Fintype.card_fin m)
  have hm_le : m ≤ Module.finrank ℝ E := hS_dim ▸ Submodule.finrank_le S
  obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S
  have hW_dim : Module.finrank ℝ W = Module.finrank ℝ E - m := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hSW
    omega
  let A : (Fin (Module.finrank ℝ E - m) → ℝ) ≃L[ℝ] W :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun, hW_dim])
  let g : (Fin (Module.finrank ℝ E - m) → ℝ) → E := fun c ↦ p + (A c : E)
  have hg : ContDiffOn ℝ (n + 1) g univ :=
    (contDiff_const.add (W.subtypeL.comp A.toContinuousLinearMap).contDiff).contDiffOn
  have hg0 : g 0 = p := by simp [g]
  obtain ⟨Ψ, _, B_par, B_leaf, hB_par, h0_par, _, hB_leaf, h0_leaf,
      hΨ_smooth, hΨ_maps, hΨ_zero, hΨ_step, hΨ_fderiv⟩ :=
    ODE.exists_contDiffOn_paramFlow_of_vectorFields (n := n) hU isOpen_univ
      (mem_univ (0 : Fin (Module.finrank ℝ E - m) → ℝ)) hg (hg0 ▸ hp) hX
  let L : ((Fin (Module.finrank ℝ E - m) → ℝ) × (Fin m → ℝ)) →L[ℝ] E :=
    (fderiv ℝ g 0).comp (ContinuousLinearMap.fst ℝ _ _) +
      ∑ j : Fin m,
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ _ _)).smulRight (X j (g 0))
  have hg_fderiv : fderiv ℝ g 0 = W.subtypeL.comp A.toContinuousLinearMap :=
    ((W.subtypeL.comp A.toContinuousLinearMap).hasFDerivAt.const_add p).fderiv
  have hL_apply : ∀ w μ, L (w, μ) = (A w : E) + ∑ j : Fin m, μ j • X j p := fun w μ ↦ by
    simp [L, hg_fderiv, hg0]
  have hL_bij : Function.Bijective L := by
    refine ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩
    · rw [← sub_eq_zero, ← map_sub] at hxy
      rcases hxy_d : x - y with ⟨w, μ⟩
      rw [hxy_d, hL_apply] at hxy
      have hmemS : (A w : E) ∈ S := by
        have heq : (A w : E) = - ∑ j : Fin m, μ j • X j p := eq_neg_of_add_eq_zero_left hxy
        rw [heq]
        exact S.neg_mem (S.sum_mem fun j _ ↦ S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
      have hAw0 : (A w : E) = 0 :=
        (Submodule.mem_bot ℝ).mp (hSW.disjoint.le_bot ⟨hmemS, (A w).2⟩)
      have hw0 : w = 0 := A.injective (Subtype.ext (by simpa using hAw0))
      rw [hw0, map_zero, Submodule.coe_zero, zero_add] at hxy
      have hμ0 : μ = 0 := funext (Fintype.linearIndependent_iff.mp hlin μ hxy)
      have hd0 : (w, μ) = 0 := Prod.ext hw0 hμ0
      exact sub_eq_zero.mp (hxy_d.trans hd0)
    · have hv_mem : v ∈ S ⊔ W := hSW.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨s, hs, w', hw', rfl⟩ := Submodule.mem_sup.mp hv_mem
      obtain ⟨μ, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hs
      refine ⟨(A.symm ⟨w', hw'⟩, μ), ?_⟩
      rw [hL_apply, A.apply_symm_apply, add_comm]
  let eL : ((Fin (Module.finrank ℝ E - m) → ℝ) × (Fin m → ℝ)) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have heL : (eL : _ →L[ℝ] E) = L := ContinuousLinearMap.ext fun _ ↦ rfl
  obtain ⟨Θ, hΘ, h0Θ, hΘsub, hΘinv⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨ_smooth (hB_par.prod hB_leaf)
      ⟨h0_par, h0_leaf⟩ (by simp) (heL.trans hΨ_fderiv.fderiv.symm)
  have h0Θ_nhds : Θ.source ∈ 𝓝 ((0 : Fin (Module.finrank ℝ E - m) → ℝ), (0 : Fin m → ℝ)) :=
    Θ.open_source.mem_nhds h0Θ
  rw [nhds_prod_eq] at h0Θ_nhds
  obtain ⟨paramOpen, hpar_mem, leafOpen, hleaf_mem, hbox_sub⟩ :=
    Filter.mem_prod_iff.mp h0Θ_nhds
  obtain ⟨paramOpen', hpar'sub, hparamOpen, h0par⟩ := mem_nhds_iff.mp hpar_mem
  obtain ⟨leafOpen', hleaf'sub, hleafOpen, h0leaf⟩ := mem_nhds_iff.mp hleaf_mem
  have hbox_sub' : paramOpen' ×ˢ leafOpen' ⊆ Θ.source :=
    (Set.prod_mono hpar'sub hleaf'sub).trans hbox_sub
  let Θ' := Θ.restrOpen (paramOpen' ×ˢ leafOpen') (hparamOpen.prod hleafOpen)
  have hΘ'_source : Θ'.source = paramOpen' ×ˢ leafOpen' :=
    inter_eq_right.mpr hbox_sub'
  have hΘ'_target : Θ'.target ⊆ Θ.target := inter_subset_left
  refine ⟨{
    paramOpen := paramOpen'
    leafOpen := leafOpen'
    baseParam := 0
    baseLeaf := 0
    targetOpen := Θ'.target
    toFun := Ψ
    invFun := Θ'.symm
    isOpen_paramOpen := hparamOpen
    isOpen_leafOpen := hleafOpen
    isOpen_targetOpen := Θ'.open_target
    baseParam_mem := h0par
    baseLeaf_mem := h0leaf
    contDiffOn_toFun := hΨ_smooth.mono (hbox_sub'.trans hΘsub)
    contDiffOn_invFun := hΘinv.mono hΘ'_target
    mapsTo_toFun_target := fun x hx ↦ hΘ ▸ Θ'.map_source (hΘ'_source ▸ hx)
    mapsTo_invFun := fun y hy ↦ hΘ'_source ▸ Θ'.map_target hy
    left_inv' := fun x hx ↦ hΘ ▸ Θ'.left_inv (hΘ'_source ▸ hx)
    right_inv' := fun y hy ↦ hΘ ▸ Θ'.right_inv hy
    mapsTo_toFun := fun x hx ↦ hΨ_maps (hΘsub (hbox_sub' hx))
    hk_le := hm_le
    horizontalJoined := fun c hc ξ₁ hξ₁ ξ₂ hξ₂ ↦ by
      have hc' : c ∈ B_par :=
        (hΘsub (hbox_sub' (show (c, (0 : Fin m → ℝ)) ∈ paramOpen' ×ˢ leafOpen' from
          ⟨hc, h0leaf⟩))).1
      have hξ₁' : ξ₁ ∈ B_leaf :=
        (hΘsub (hbox_sub' (show ((0 : Fin (Module.finrank ℝ E - m) → ℝ), ξ₁) ∈
          paramOpen' ×ˢ leafOpen' from ⟨h0par, hξ₁⟩))).2
      have hξ₂' : ξ₂ ∈ B_leaf :=
        (hΘsub (hbox_sub' (show ((0 : Fin (Module.finrank ℝ E - m) → ℝ), ξ₂) ∈
          paramOpen' ×ˢ leafOpen' from ⟨h0par, hξ₂⟩))).2
      exact (hΨ_step c hc' ξ₁ hξ₁').2.2.2.2.piecewiseHorizontalJoinedIn.symm.trans
        (hΨ_step c hc' ξ₂ hξ₂').2.2.2.2.piecewiseHorizontalJoinedIn }, ?_⟩
  simp [FoliatedHorizontalChart.basePoint, hΨ_zero 0 h0_par, hg0]

/-- Local `m`-dimensional `C^(n+1)` embedded submanifold `V_p^m ⊆ U` containing `p` on which any
two points are piecewise-`C¹` horizontally joined in `U` for the distribution spanned by `X`. -/
theorem exists_submanifold_horizontalConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ∞) {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    {m : ℕ} (X : Fin m → E → E) (hX : ∀ j, ContDiffOn ℝ (n + 1) (X j) U)
    (hlin : LinearIndependent ℝ (fun j ↦ X j p)) :
    ∃ r > 0, ∃ φ : TauCeti.SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) (n + 1)
        (TopologicalSpace.Opens.mk
          (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) Metric.isOpen_ball) E,
      p ∈ Set.range φ ∧
      Set.range φ ⊆ U ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m ∧
      ∀ x ∈ Set.range φ, ∀ y ∈ Set.range φ,
        PiecewiseHorizontalJoinedIn U
          (fun z ↦ Submodule.span ℝ (Set.range (X · z))) x y := by
  classical
  obtain ⟨Φ, hbase⟩ := exists_foliatedHorizontalChart n hU hp X hX hlin
  let T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  let shift : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) := fun v ↦ Φ.baseLeaf + T v
  have hshift_cont : Continuous shift := continuous_const.add T.continuous
  have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ shift ⁻¹' Φ.leafOpen := by
    simpa [shift] using Φ.baseLeaf_mem
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (Φ.isOpen_leafOpen.preimage hshift_cont) 0 h0_mem
  let B := TopologicalSpace.Opens.mk
    (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) Metric.isOpen_ball
  let φFun : B → E := fun v ↦ Φ.toFun (Φ.baseParam, shift v.1)
  have hφ_smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) (n + 1) φFun := by
    have hslice : ContDiffOn ℝ (n + 1)
        (fun v : EuclideanSpace ℝ (Fin m) ↦ Φ.toFun (Φ.baseParam, shift v))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) :=
      Φ.contDiffOn_toFun.comp (contDiffOn_const.prodMk (contDiff_const.add T.contDiff).contDiffOn)
        fun v hv ↦ ⟨Φ.baseParam_mem, hball hv⟩
    exact (contMDiffOn_iff_contDiffOn.mpr hslice).comp_contMDiff
      contMDiff_subtype_val fun v ↦ v.2
  let g : E → B := fun y ↦
    if hy : T.symm ((Φ.invFun y).2 - Φ.baseLeaf) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r
    then ⟨T.symm ((Φ.invFun y).2 - Φ.baseLeaf), hy⟩
    else ⟨0, Metric.mem_ball_self hr⟩
  have hg_left : Function.LeftInverse g φFun := fun v ↦ by
    have hinv : Φ.invFun (φFun v) = (Φ.baseParam, shift v.1) :=
      Φ.left_inv ⟨Φ.baseParam_mem, hball v.2⟩
    have hv_eq : T.symm ((Φ.invFun (φFun v)).2 - Φ.baseLeaf) = v.1 := by
      rw [hinv]
      simp [shift]
    have hv_ball : T.symm ((Φ.invFun (φFun v)).2 - Φ.baseLeaf) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r := hv_eq ▸ v.2
    simp only [g, hv_ball, ↓reduceDIte]
    exact Subtype.ext hv_eq
  have hg_diff : ∀ v : B, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) g (φFun v) := by
    intro v
    have hmem : φFun v ∈ Φ.targetOpen := Φ.mapsTo_toFun_target ⟨Φ.baseParam_mem, hball v.2⟩
    rw [← TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff]
    have heq : (Subtype.val : B → EuclideanSpace ℝ (Fin m)) ∘ g =ᶠ[𝓝 (φFun v)]
        fun y ↦ T.symm ((Φ.invFun y).2 - Φ.baseLeaf) := by
      have hinv : Φ.invFun (φFun v) = (Φ.baseParam, shift v.1) :=
        Φ.left_inv ⟨Φ.baseParam_mem, hball v.2⟩
      have hv_eq : T.symm ((Φ.invFun (φFun v)).2 - Φ.baseLeaf) = v.1 := by
        rw [hinv]
        simp [shift]
      have hcont_inv : ContinuousAt (fun y ↦ T.symm ((Φ.invFun y).2 - Φ.baseLeaf)) (φFun v) :=
        T.symm.continuous.continuousAt.comp
          (((Φ.contDiffOn_invFun.continuousOn.continuousAt
            (Φ.isOpen_targetOpen.mem_nhds hmem)).snd).sub continuousAt_const)
      filter_upwards [hcont_inv.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hv_eq ▸ v.2))]
        with y (hy : T.symm ((Φ.invFun y).2 - Φ.baseLeaf) ∈ Metric.ball 0 r)
      simp only [Function.comp_apply, g, hy, ↓reduceDIte]
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ heq
    have hinv_diff : DifferentiableAt ℝ Φ.invFun (φFun v) :=
      (Φ.contDiffOn_invFun.differentiableOn (by simp)).differentiableAt
        (Φ.isOpen_targetOpen.mem_nhds hmem)
    exact (T.symm.differentiableAt.comp (φFun v)
      (hinv_diff.snd.sub_const Φ.baseLeaf)).mdifferentiableAt
  have himm : Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) (n + 1) φFun :=
    ContMDiff.isImmersion_of_leftInverse hφ_smooth (by simp) hg_diff hg_left
  have hemb : IsEmbedding φFun := by
    let ι : B → Φ.paramOpen ×ˢ Φ.leafOpen :=
      fun v ↦ ⟨(Φ.baseParam, shift v.1), ⟨Φ.baseParam_mem, hball v.2⟩⟩
    let q : Φ.paramOpen ×ˢ Φ.leafOpen → EuclideanSpace ℝ (Fin m) :=
      fun z ↦ T.symm (z.1.2 - Φ.baseLeaf)
    have hι_cont : Continuous ι :=
      (continuous_const.prodMk (hshift_cont.comp continuous_subtype_val)).subtype_mk _
    have hq_cont : Continuous q :=
      T.symm.continuous.comp (continuous_subtype_val.snd.sub continuous_const)
    have hqι : q ∘ ι = Subtype.val := funext fun v ↦ by simp [q, ι, shift]
    have hι_ind : IsInducing ι := IsInducing.of_comp hι_cont hq_cont (hqι ▸ IsInducing.subtypeVal)
    have hι : IsEmbedding ι := ⟨hι_ind, fun a b hab ↦ Subtype.ext <| by
      have hq_eq := congrArg q hab
      simpa [q, ι, shift] using hq_eq⟩
    exact (IsEmbedding.subtypeVal.comp
      Φ.toOpenPartialHomeomorph.toHomeomorphSourceTarget.isEmbedding).comp hι
  let φ : TauCeti.SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) (n + 1) B E :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding φFun ⟨himm, hemb⟩
  refine ⟨r, hr, φ, ⟨⟨0, Metric.mem_ball_self hr⟩, ?_⟩, ?_, finrank_euclideanSpace_fin,
    fun x hx y hy ↦ ?_⟩
  · rw [TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]
    simpa [φFun, shift, FoliatedHorizontalChart.basePoint] using hbase
  · rintro _ ⟨v, rfl⟩
    rw [TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]
    exact Φ.mapsTo_toFun ⟨Φ.baseParam_mem, hball v.2⟩
  · obtain ⟨v₁, rfl⟩ := hx
    obtain ⟨v₂, rfl⟩ := hy
    rw [TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply,
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]
    exact Φ.horizontalJoined Φ.baseParam Φ.baseParam_mem
      (shift v₁.1) (hball v₁.2) (shift v₂.1) (hball v₂.2)

/-- Inner-product companion to `Manifold.exists_submanifold_horizontalConnected`: any two points
on the constructed `m`-dimensional submanifold `V_p^m ⊆ U` also have finite Carnot–Carathéodory
extended distance on the open Riemannian submanifold `TopologicalSpace.Opens.mk U hU`. -/
theorem exists_submanifold_carnotCaratheodoryEDist_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ∞) {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    {m : ℕ} (X : Fin m → E → E) (hX : ∀ j, ContDiffOn ℝ (n + 1) (X j) U)
    (hlin : LinearIndependent ℝ (fun j ↦ X j p)) :
    ∃ r > 0, ∃ φ : TauCeti.SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) (n + 1)
        (TopologicalSpace.Opens.mk
          (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) Metric.isOpen_ball) E,
      p ∈ Set.range φ ∧
      Set.range φ ⊆ U ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m ∧
      (∀ x ∈ Set.range φ, ∀ y ∈ Set.range φ,
        PiecewiseHorizontalJoinedIn U
          (fun z ↦ Submodule.span ℝ (Set.range (X · z))) x y) ∧
      ∀ x y : TopologicalSpace.Opens.mk U hU,
        (x : E) ∈ Set.range φ → (y : E) ∈ Set.range φ →
          (let _ : Bundle.RiemannianBundle
              (fun z : TopologicalSpace.Opens.mk U hU ↦ TangentSpace 𝓘(ℝ, E) z) :=
            TauCeti.Manifold.instRiemannianBundleOpen ⟨U, hU⟩;
          carnotCaratheodoryEDist 𝓘(ℝ, E)
            (openSubmanifoldDistribution hU
              (fun z ↦ Submodule.span ℝ (Set.range (X · z)))) x y) < ⊤ := by
  obtain ⟨r, hr, φ, hp_mem, hU_sub, hdim, hjoined⟩ :=
    exists_submanifold_horizontalConnected n hU hp X hX hlin
  exact ⟨r, hr, φ, hp_mem, hU_sub, hdim, hjoined, fun x y hx hy ↦
    carnotCaratheodoryEDist_lt_top_of_piecewiseHorizontalJoinedIn hU (hjoined x hx y hy)⟩

end FoliatedHorizontalChart

section HeisenbergWitness

/-- The standard 3D Heisenberg / contact frame on `EuclideanSpace ℝ (Fin 3)`:
`X₀ = ∂_x` and `X₁ = ∂_y + x ∂_z`. -/
noncomputable def heisenbergFrame :
    Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | 0 => fun _ ↦ EuclideanSpace.single 0 1
  | 1 => fun p ↦ EuclideanSpace.single 1 1 + p 0 • EuclideanSpace.single 2 1

/-- The rank-2 Heisenberg / contact distribution `span {∂_x, ∂_y + x ∂_z}` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def heisenbergDistribution (p : EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ (Set.range (heisenbergFrame · p))

/-- Definitional unfolding of `Manifold.heisenbergDistribution`. -/
lemma heisenbergDistribution_def (p : EuclideanSpace ℝ (Fin 3)) :
    heisenbergDistribution p = Submodule.span ℝ (Set.range (heisenbergFrame · p)) :=
  rfl

/-- Both members of `Manifold.heisenbergFrame` are globally smooth (`C^∞`). -/
theorem heisenbergFrame_contDiff (j : Fin 2) :
    ContDiff ℝ ⊤ (heisenbergFrame j) := by
  fin_cases j
  · exact contDiff_const
  · have hcoord0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff
    exact contDiff_const.add (hcoord0.smul contDiff_const)

/-- At every point `p` of `EuclideanSpace ℝ (Fin 3)`, the Heisenberg frame vectors are linearly
independent. -/
theorem heisenbergFrame_linearIndependent (p : EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ (fun j ↦ heisenbergFrame j p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  simp [Fin.sum_univ_two, heisenbergFrame] at h0 h1
  intro j
  fin_cases j <;> assumption

/-- Concrete 3D Heisenberg / contact foliated horizontal chart at the origin, witnessing both
`FoliatedHorizontalChart` (slice dimension `2`, transverse parameter dimension `1`) and
`exists_submanifold_horizontalConnected` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem heisenbergFoliatedChart_witness :
    ∃ (Φ : FoliatedHorizontalChart (EuclideanSpace ℝ (Fin 3)) (⊤ : ℕ∞) Set.univ
        heisenbergDistribution 2),
      Φ.basePoint = 0 ∧
      Module.finrank ℝ (heisenbergDistribution 0) = 2 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 2 = 1 ∧
      ∃ r > 0, ∃ φ : TauCeti.SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((⊤ : ℕ∞) + 1)
          (TopologicalSpace.Opens.mk
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) Metric.isOpen_ball)
          (EuclideanSpace ℝ (Fin 3)),
        (0 : EuclideanSpace ℝ (Fin 3)) ∈ Set.range φ ∧
        (∀ x ∈ Set.range φ, ∀ y ∈ Set.range φ,
          PiecewiseHorizontalJoinedIn Set.univ heisenbergDistribution x y) ∧
        ∀ x y : TopologicalSpace.Opens.mk (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) isOpen_univ,
          (x : EuclideanSpace ℝ (Fin 3)) ∈ Set.range φ →
          (y : EuclideanSpace ℝ (Fin 3)) ∈ Set.range φ →
            (let _ : Bundle.RiemannianBundle
                (fun z : TopologicalSpace.Opens.mk
                  (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) isOpen_univ ↦
                  TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z) :=
              TauCeti.Manifold.instRiemannianBundleOpen ⟨Set.univ, isOpen_univ⟩;
            carnotCaratheodoryEDist 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (openSubmanifoldDistribution isOpen_univ heisenbergDistribution) x y) < ⊤ := by
  have hframe_smooth : ∀ j : Fin 2,
      ContDiffOn ℝ (((⊤ : ℕ∞) : ℕ∞ω) + 1) (heisenbergFrame j) Set.univ :=
    fun j ↦ (heisenbergFrame_contDiff j).of_le le_top |>.contDiffOn
  obtain ⟨Φ, hΦ⟩ := exists_foliatedHorizontalChart (⊤ : ℕ∞) isOpen_univ
    (mem_univ (0 : EuclideanSpace ℝ (Fin 3))) heisenbergFrame hframe_smooth
    (heisenbergFrame_linearIndependent 0)
  obtain ⟨r, hr, φ, h0φ, -, -, hjoined, hcc⟩ :=
    exists_submanifold_carnotCaratheodoryEDist_lt_top (⊤ : ℕ∞) isOpen_univ
      (mem_univ (0 : EuclideanSpace ℝ (Fin 3))) heisenbergFrame hframe_smooth
      (heisenbergFrame_linearIndependent 0)
  have hdim_dist : Module.finrank ℝ (heisenbergDistribution 0) = 2 :=
    (finrank_span_eq_card (heisenbergFrame_linearIndependent 0)).trans (Fintype.card_fin 2)
  have hdim_codim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 2 = 1 := by
    rw [finrank_euclideanSpace_fin]
  exact ⟨Φ, hΦ, hdim_dist, hdim_codim, r, hr, φ, h0φ, hjoined, hcc⟩

end HeisenbergWitness

end Manifold

end
