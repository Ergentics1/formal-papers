module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Singular Foliations, Transverse Arcs, Leaf Isotopy, and the Euler–Poincaré Formula

This module develops topological singular foliations on arbitrary topological spaces, local plaque
components and local plaque separatrices, topological and transverse arc parametrizations, affine
arc splitting, leaf-preserving isotopies, functorial pushforward under homeomorphisms, and cellular
foliated rectangular complexes with the combinatorial Euler–Poincaré index formula and its genus
consequences on the sphere, torus, and higher-genus closed surfaces. Concrete planar coordinate,
one-prong spine, and four-prong hyperbolic saddle models on `ℝ × ℝ` are formalized in
`PaperLib.Dynamics.Surface.PlanarFoliation`.

## Main declarations

- `Dynamics.SingularFoliation`: bundled singular foliation on a topological space `S` with
  path-connected leaves partitioning `S`, finite singular set, and prong-multiplicity law.
- `Dynamics.SingularFoliation.eulerPoincareSum`: Euler–Poincaré singular index sum
  `∑ s ∈ Sing(F), (2 - P_F(s))`.
- `Dynamics.SingularFoliation.plaqueComponent`, `Dynamics.SingularFoliation.plaqueSeparatrices`:
  connected local leaf plaque `C_U(x)` in `U ⊆ S` and connected components of `C_U(x) \ {x}`.
- `Dynamics.IsTopologicalArc`, `Dynamics.splitArcLeft`, `Dynamics.splitArcRight`: topological arc
  parametrizations and affine left/right arc splittings at `t ∈ (0, 1)`.
- `Dynamics.SingularFoliation.IsTransverseArc`, `Dynamics.SingularFoliation.IsLeafIsotopy`,
  `Dynamics.SingularFoliation.AreLeafIsotopic`: transverse arcs and the leaf-isotopy equivalence
  relation on transverse arcs.
- `Dynamics.SingularFoliation.map`: functorial pushforward of singular foliations along
  homeomorphisms `S ≃ₜ S'`.
- `Dynamics.RectSide`, `Dynamics.orientUnit`, `Dynamics.FoliatedRectComplex`,
  `Dynamics.FoliatedRectComplex.eulerChar`, `Dynamics.FoliatedRectComplex.map`,
  `Dynamics.FoliatedRectComplex.two_mul_eulerChar_eq_eulerPoincareSum`: rectangular cell complexes
  with genuine edge and face maps, closed-surface side gluing, leaf/transverse adaptation, and
  local plaque-separatrix matching at vertices, together with compactness, homeomorphism
  pushforward, the Euler–Poincaré formula `2 χ = I(F)`, and Euler-characteristic corollaries.
-/

@[expose] public section

namespace Dynamics

section SingularFoliationBasic

/-- A singular foliation on a topological space `S` assigns to each `x ∈ S` a path-connected leaf
`L_x ⊆ S` partitioning `S`, together with a finite singular set `Sing(F) ⊆ S` and a
prong-multiplicity function `P_F : S → ℕ` taking value `2` off `Sing(F)` and values in
`{1} ∪ {k ∈ ℕ | 3 ≤ k}` on `Sing(F)`. -/
@[ext]
structure SingularFoliation (S : Type*) [TopologicalSpace S] where
  /-- The leaf `L_x ⊆ S` passing through `x`. -/
  leaf : S → Set S
  /-- The finite singular set `Sing(F) ⊆ S`. -/
  singularities : Set S
  /-- The prong-multiplicity function `P_F : S → ℕ`. -/
  prongs : S → ℕ
  /-- Every point belongs to its own leaf. -/
  mem_leaf_self : ∀ x : S, x ∈ leaf x
  /-- Leaves partition `S`: if `y ∈ L_x`, then `L_y = L_x`. -/
  leaf_eq_of_mem : ∀ {x y : S}, y ∈ leaf x → leaf y = leaf x
  /-- Every leaf is path-connected. -/
  isPathConnected_leaf : ∀ x : S, IsPathConnected (leaf x)
  /-- The singular set `Sing(F)` is finite. -/
  finite_singularities : singularities.Finite
  /-- Regular points have prong multiplicity `2`. -/
  prongs_of_notMem : ∀ {x : S}, x ∉ singularities → prongs x = 2
  /-- Singular points have prong multiplicity `1` or at least `3`. -/
  prongs_of_mem : ∀ {s : S}, s ∈ singularities → prongs s = 1 ∨ 3 ≤ prongs s

namespace SingularFoliation

variable {S : Type*} [TopologicalSpace S] (F : SingularFoliation S)

/-- Two leaves `L_x` and `L_y` coincide if and only if `x ∈ L_y`. -/
@[grind =] theorem leaf_eq_iff_mem {x y : S} : F.leaf x = F.leaf y ↔ x ∈ F.leaf y :=
  ⟨fun h ↦ h ▸ F.mem_leaf_self x, F.leaf_eq_of_mem⟩

/-- Leaf membership is symmetric: `y ∈ L_x ↔ x ∈ L_y`. -/
theorem mem_leaf_comm {x y : S} : y ∈ F.leaf x ↔ x ∈ F.leaf y := by
  rw [← F.leaf_eq_iff_mem, ← F.leaf_eq_iff_mem, eq_comm]

/-- Every leaf of `F` is connected. -/
theorem isConnected_leaf (x : S) : IsConnected (F.leaf x) := (F.isPathConnected_leaf x).isConnected

/-- A point belongs to `Sing(F)` if and only if its prong multiplicity differs from `2`. -/
theorem mem_singularities_iff_prongs_ne_two {x : S} :
    x ∈ F.singularities ↔ F.prongs x ≠ 2 := by
  refine ⟨fun hx ↦ ?_, fun hne ↦ by_contra fun hx ↦ hne (F.prongs_of_notMem hx)⟩
  rcases F.prongs_of_mem hx with h1 | h3 <;> omega

/-- Every point has strictly positive prong multiplicity `0 < P_F(x)`. -/
theorem prongs_pos (x : S) : 0 < F.prongs x := by
  by_cases hx : x ∈ F.singularities
  · rcases F.prongs_of_mem hx with h1 | h3 <;> omega
  · rw [F.prongs_of_notMem hx]; exact Nat.zero_lt_two

/-- Two singular foliations with equal leaves and prong counts coincide. -/
theorem ext_of_leaf_prongs {F₁ F₂ : SingularFoliation S}
    (hleaf : ∀ x : S, F₁.leaf x = F₂.leaf x) (hprongs : ∀ x : S, F₁.prongs x = F₂.prongs x) :
    F₁ = F₂ := by
  ext x
  · exact Set.ext_iff.mp (hleaf x) _
  · rw [F₁.mem_singularities_iff_prongs_ne_two, F₂.mem_singularities_iff_prongs_ne_two, hprongs x]
  · exact hprongs x

/-- The Euler–Poincaré singular index sum `I(F) := ∑ s ∈ Sing(F), (2 - P_F(s)) ∈ ℤ`. -/
noncomputable def eulerPoincareSum (F : SingularFoliation S) : ℤ :=
  ∑ s ∈ F.finite_singularities.toFinset, (2 - (F.prongs s : ℤ))

/-- Definitional equation for `SingularFoliation.eulerPoincareSum`. -/
theorem eulerPoincareSum_def (F : SingularFoliation S) :
    F.eulerPoincareSum = ∑ s ∈ F.finite_singularities.toFinset, (2 - (F.prongs s : ℤ)) := rfl

/-- If `F` has empty singular set, its Euler–Poincaré singular index sum vanishes. -/
theorem eulerPoincareSum_of_singularities_eq_empty {F : SingularFoliation S}
    (h : F.singularities = ∅) : F.eulerPoincareSum = 0 := by
  have hfin : F.finite_singularities.toFinset = ∅ := by ext s; simp [h]
  simp [eulerPoincareSum_def, hfin]

/-- If `Sing(F) = {s}` is a singleton, `I(F) = 2 - P_F(s)`. -/
theorem eulerPoincareSum_of_singularities_eq_singleton {F : SingularFoliation S} {s : S}
    (h : F.singularities = {s}) : F.eulerPoincareSum = 2 - (F.prongs s : ℤ) := by
  have hfin : F.finite_singularities.toFinset = {s} := by ext x; simp [h]
  simp [eulerPoincareSum_def, hfin]

/-- Extending the index sum from `Sing(F)` to any finite superset `V ⊇ Sing(F)` preserves it. -/
theorem eulerPoincareSum_eq_sum_of_subset {F : SingularFoliation S} {V : Finset S}
    (hV : F.singularities ⊆ (V : Set S)) :
    F.eulerPoincareSum = ∑ v ∈ V, (2 - (F.prongs v : ℤ)) := by
  rw [eulerPoincareSum_def]
  refine Finset.sum_subset (fun s hs ↦ hV (F.finite_singularities.mem_toFinset.mp hs))
    fun v _ hv ↦ ?_
  have hnot : v ∉ F.singularities := fun hm ↦ hv (F.finite_singularities.mem_toFinset.mpr hm)
  simp [F.prongs_of_notMem hnot]

/-- The local leaf plaque `C_U(x)` of `F` at `x` inside `U ⊆ S`, defined as the connected component
of `L_x ∩ U` containing `x`. -/
noncomputable def plaqueComponent (U : Set S) (x : S) : Set S :=
  connectedComponentIn (F.leaf x ∩ U) x

/-- Definitional equation for `SingularFoliation.plaqueComponent`. -/
theorem plaqueComponent_def (U : Set S) (x : S) :
    F.plaqueComponent U x = connectedComponentIn (F.leaf x ∩ U) x := rfl

/-- The local plaque component of `F` in the empty set is empty. -/
@[simp, grind =] theorem plaqueComponent_empty (x : S) : F.plaqueComponent ∅ x = ∅ := by
  rw [plaqueComponent_def, Set.inter_empty, connectedComponentIn_eq_empty (Set.notMem_empty x)]

/-- The global plaque component of `F` in `Set.univ` at `x` is the whole leaf `F.leaf x`. -/
@[simp, grind =]
theorem plaqueComponent_univ (x : S) : F.plaqueComponent Set.univ x = F.leaf x := by
  rw [plaqueComponent_def, Set.inter_univ]
  exact (F.isConnected_leaf x).isPreconnected.connectedComponentIn (F.mem_leaf_self x)

/-- The local plaque separatrices of `F` at `x` in `U ⊆ S`, defined as the connected components of
the punctured plaque `C_U(x) \ {x}`. -/
def plaqueSeparatrices (U : Set S) (x : S) : Set (Set S) :=
  {C : Set S | ∃ y ∈ F.plaqueComponent U x \ {x},
    C = connectedComponentIn (F.plaqueComponent U x \ {x}) y}

/-- Definitional equation for `SingularFoliation.plaqueSeparatrices`. -/
theorem plaqueSeparatrices_def (U : Set S) (x : S) :
    F.plaqueSeparatrices U x = {C : Set S | ∃ y ∈ F.plaqueComponent U x \ {x},
      C = connectedComponentIn (F.plaqueComponent U x \ {x}) y} := rfl

/-- Membership characterization for `SingularFoliation.plaqueSeparatrices`. -/
@[simp, grind =] theorem mem_plaqueSeparatrices_iff {U : Set S} {x : S} {C : Set S} :
    C ∈ F.plaqueSeparatrices U x ↔ ∃ y ∈ F.plaqueComponent U x \ {x},
      C = connectedComponentIn (F.plaqueComponent U x \ {x}) y := Iff.rfl

/-- The set of local plaque separatrices of `F` in the empty set is empty. -/
@[simp, grind =] theorem plaqueSeparatrices_empty (x : S) : F.plaqueSeparatrices ∅ x = ∅ := by
  ext; simp

end SingularFoliation
end SingularFoliationBasic

section ArcsAndIsotopy

private lemma image_Icc_eq_uIcc_of_continuousOn_injOn {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hinj : Set.InjOn g (Set.Icc 0 1)) :
    g '' Set.Icc 0 1 = Set.uIcc (g 0) (g 1) := by
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  rcases hcont.strictMonoOn_of_injOn_Icc' zero_le_one hinj with hmono | hanti
  · exact hu ▸ (hu.symm ▸ hcont).image_uIcc_of_monotoneOn (hu.symm ▸ hmono.monotoneOn)
  · exact hu ▸ (hu.symm ▸ hcont).image_uIcc_of_antitoneOn (hu.symm ▸ hanti.antitoneOn)

private lemma not_locally_injOn_of_interior_isMaxOn {a b c : ℝ} {g : ℝ → ℝ}
    (hac : a < c) (hcb : c < b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hmax : IsMaxOn g (Set.Icc a b) c)
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
      Set.InjOn g (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ))) : False := by
  obtain ⟨δ, hδ, hinj⟩ := hloc c ⟨by linarith, by linarith⟩
  set r := min (δ / 2) (min (c - a) (b - c))
  have hr : 0 < r := lt_min (half_pos hδ) (lt_min (sub_pos.mpr hac) (sub_pos.mpr hcb))
  have hrac : r ≤ c - a := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrbc : r ≤ b - c := le_trans (min_le_right _ _) (min_le_right _ _)
  have hrd : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hsub : Set.Icc (c - r) (c + r) ⊆ Set.Icc 0 1 ∩ Set.Ioo (c - δ) (c + δ) :=
    fun u ⟨hu1, hu2⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rcases (hcont.mono (hsub.trans Set.inter_subset_left)).strictMonoOn_of_injOn_Icc'
      (by linarith) (hinj.mono hsub) with hmono | hanti
  · exact not_lt_of_ge (hmax ⟨by linarith, by linarith⟩)
      (hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
  · exact not_lt_of_ge (hmax ⟨by linarith, by linarith⟩)
      (hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))

/-- A real-valued function `g : ℝ → ℝ` that is continuous and locally injective on `[0, 1]` is
globally injective on `[0, 1]`. -/
theorem injOn_Icc_of_locally_injOn {g : ℝ → ℝ} (hcont : ContinuousOn g (Set.Icc 0 1))
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
      Set.InjOn g (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ))) :
    Set.InjOn g (Set.Icc 0 1) := by
  intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb0 hb1 ha0 ha1 hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun u ⟨hu1, hu2⟩ ↦ ⟨ha0.trans hu1, hu2.trans hb1⟩
  obtain ⟨c₁, hc₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hlt.le⟩ (hcont.mono hsub)
  obtain ⟨c₂, hc₂, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hlt.le⟩ (hcont.mono hsub)
  by_cases hgt : g a < g c₁
  · exact not_locally_injOn_of_interior_isMaxOn
      (lt_of_le_of_ne hc₁.1 fun h ↦ hgt.ne (congr_arg g h))
      (lt_of_le_of_ne hc₁.2 fun h ↦ hgt.ne (hab.trans (congr_arg g h.symm))) ha0 hb1 hcont hmax hloc
  · by_cases hlt' : g c₂ < g a
    · exact not_locally_injOn_of_interior_isMaxOn (g := -g)
        (lt_of_le_of_ne hc₂.1 fun h ↦ hlt'.ne' (congr_arg g h))
        (lt_of_le_of_ne hc₂.2 fun h ↦ hlt'.ne' (hab.trans (congr_arg g h.symm))) ha0 hb1 hcont.neg
        (fun u hu ↦ neg_le_neg (hmin hu)) fun t ht ↦
          let ⟨δ, hδ, hi⟩ := hloc t ht; ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ h ↦ hi hs₁ hs₂ (neg_inj.mp h)⟩
    · obtain ⟨δ, hδ, hi⟩ := hloc a ⟨ha0, ha1⟩
      set d := min (δ / 2) (b - a)
      have hd : 0 < d := lt_min (half_pos hδ) (sub_pos.mpr hlt)
      have hu_ab : a + d ∈ Set.Icc a b := ⟨by linarith, by linarith [min_le_right (δ / 2) (b - a)]⟩
      exact (lt_add_of_pos_right a hd).ne' (hi
        ⟨hsub hu_ab, ⟨by linarith [min_le_left (δ / 2) (b - a)],
          by linarith [min_le_left (δ / 2) (b - a)]⟩⟩
        ⟨⟨ha0, ha1⟩, ⟨by linarith, by linarith⟩⟩
        (le_antisymm ((hmax hu_ab).trans (not_lt.mp hgt)) ((not_lt.mp hlt').trans (hmin hu_ab))))

/-- A curve `γ : ℝ → S` is a topological arc parametrization of `J ⊆ S` if `γ` is continuous and
injective on `[0, 1]` with `γ([0, 1]) = J`. -/
def IsTopologicalArc {S : Type*} [TopologicalSpace S] (γ : ℝ → S) (J : Set S) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧ γ '' Set.Icc 0 1 = J

/-- Definitional equation for `IsTopologicalArc`. -/
theorem isTopologicalArc_def {S : Type*} [TopologicalSpace S] (γ : ℝ → S) (J : Set S) :
    IsTopologicalArc γ J =
      (ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧ γ '' Set.Icc 0 1 = J) := rfl

/-- Characterization of `IsTopologicalArc` in terms of continuity, injectivity, and image on
`[0, 1]`. -/
@[grind =] theorem isTopologicalArc_iff {S : Type*} [TopologicalSpace S] {γ : ℝ → S} {J : Set S} :
    IsTopologicalArc γ J ↔
      ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧ γ '' Set.Icc 0 1 = J := Iff.rfl

namespace IsTopologicalArc

section TopologicalSpace

variable {S : Type*} [TopologicalSpace S] {γ : ℝ → S} {J : Set S}

/-- A topological arc parametrization `γ` is continuous on `[0, 1]`. -/
theorem continuousOn (h : IsTopologicalArc γ J) : ContinuousOn γ (Set.Icc 0 1) := h.1

/-- A topological arc parametrization `γ` is injective on `[0, 1]`. -/
theorem injOn (h : IsTopologicalArc γ J) : Set.InjOn γ (Set.Icc 0 1) := h.2.1

/-- The image of `[0, 1]` under a topological arc parametrization of `J` equals `J`. -/
theorem image_eq (h : IsTopologicalArc γ J) : γ '' Set.Icc 0 1 = J := h.2.2

/-- The endpoints `γ(0)` and `γ(1)` of a topological arc parametrization are distinct. -/
theorem apply_zero_ne_apply_one (h : IsTopologicalArc γ J) : γ 0 ≠ γ 1 :=
  fun heq ↦ zero_ne_one (h.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ heq)

/-- Congruence of `IsTopologicalArc` under equality on `[0, 1]`. -/
theorem congr {γ' : ℝ → S} (h : IsTopologicalArc γ J) (hfg : Set.EqOn γ γ' (Set.Icc 0 1)) :
    IsTopologicalArc γ' J :=
  ⟨h.continuousOn.congr hfg.symm, h.injOn.congr hfg,
    (Set.image_congr hfg.symm).trans h.image_eq⟩

end TopologicalSpace

/-- Every topological arc in `ℝ` has image `uIcc (γ 0) (γ 1)`. -/
theorem real_image_eq_uIcc {γ : ℝ → ℝ} {J : Set ℝ} (h : IsTopologicalArc γ J) :
    J = Set.uIcc (γ 0) (γ 1) :=
  h.image_eq.symm.trans (image_Icc_eq_uIcc_of_continuousOn_injOn h.continuousOn h.injOn)

end IsTopologicalArc

/-- Left affine sub-arc `γ_{≤ t}(s) := γ(t s)` restricting `γ : ℝ → S` to `[0, t]`. -/
def splitArcLeft {S : Type*} (t : ℝ) (γ : ℝ → S) : ℝ → S := fun s ↦ γ (t * s)

/-- Definitional equation for `splitArcLeft`. -/
theorem splitArcLeft_def {S : Type*} (t : ℝ) (γ : ℝ → S) :
    splitArcLeft t γ = fun s ↦ γ (t * s) := rfl

/-- Pointwise evaluation of `splitArcLeft`. -/
@[simp, grind =] theorem splitArcLeft_apply {S : Type*} (t : ℝ) (γ : ℝ → S) (s : ℝ) :
    splitArcLeft t γ s = γ (t * s) := rfl

/-- Post-composition commutes with `splitArcLeft`. -/
@[simp, grind =] theorem comp_splitArcLeft {S S' : Type*} (f : S → S') (t : ℝ) (γ : ℝ → S) :
    f ∘ splitArcLeft t γ = splitArcLeft t (f ∘ γ) := rfl

/-- Right affine sub-arc `γ_{≥ t}(s) := γ(t + (1 - t) s)` restricting `γ : ℝ → S` to `[t, 1]`. -/
def splitArcRight {S : Type*} (t : ℝ) (γ : ℝ → S) : ℝ → S := fun s ↦ γ (t + (1 - t) * s)

/-- Definitional equation for `splitArcRight`. -/
theorem splitArcRight_def {S : Type*} (t : ℝ) (γ : ℝ → S) :
    splitArcRight t γ = fun s ↦ γ (t + (1 - t) * s) := rfl

/-- Pointwise evaluation of `splitArcRight`. -/
@[simp, grind =] theorem splitArcRight_apply {S : Type*} (t : ℝ) (γ : ℝ → S) (s : ℝ) :
    splitArcRight t γ s = γ (t + (1 - t) * s) := rfl

/-- Post-composition commutes with `splitArcRight`. -/
@[simp, grind =] theorem comp_splitArcRight {S S' : Type*} (f : S → S') (t : ℝ) (γ : ℝ → S) :
    f ∘ splitArcRight t γ = splitArcRight t (f ∘ γ) := rfl

/-- For every curve `γ : ℝ → S` and `t ∈ [0, 1]`, the images of `splitArcLeft t γ` and
`splitArcRight t γ` on `[0, 1]` cover `γ([0, 1])`. -/
theorem image_union_splitArc {S : Type*} (γ : ℝ → S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    γ '' Set.Icc 0 1 = splitArcLeft t γ '' Set.Icc 0 1 ∪ splitArcRight t γ '' Set.Icc 0 1 := by
  rcases ht with ⟨ht0, ht1⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
    by_cases hut : u ≤ t
    · by_cases ht0' : t = 0
      · exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [le_antisymm (hut.trans_eq ht0') hu0]⟩
      · refine Or.inl ⟨u / t, ⟨div_nonneg hu0 ht0, (div_le_one (lt_of_le_of_ne ht0
          (Ne.symm ht0'))).mpr hut⟩, by simp [mul_div_cancel₀ u ht0']⟩
    · have h1t : 0 < 1 - t := by linarith
      refine Or.inr ⟨(u - t) / (1 - t), ⟨div_nonneg (by linarith) h1t.le,
        (div_le_one h1t).mpr (by linarith)⟩, by simp [mul_div_cancel₀ (u - t) h1t.ne']⟩
  · rintro x (⟨s, ⟨hs0, hs1⟩, rfl⟩ | ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    · exact ⟨t * s, ⟨mul_nonneg ht0 hs0, by nlinarith⟩, rfl⟩
    · exact ⟨t + (1 - t) * s, ⟨by nlinarith, by nlinarith⟩, rfl⟩

/-- If `γ : ℝ → S` is injective on `[0, 1]` and `t ∈ [0, 1]`, the images of `splitArcLeft t γ` and
`splitArcRight t γ` on `[0, 1]` intersect solely at `{γ t}`. -/
theorem image_inter_splitArc {S : Type*} {γ : ℝ → S} (hγ : Set.InjOn γ (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    splitArcLeft t γ '' Set.Icc 0 1 ∩ splitArcRight t γ '' Set.Icc 0 1 = {γ t} := by
  rcases ht with ⟨ht0, ht1⟩
  refine Set.Subset.antisymm ?_ fun _ hx ↦ hx ▸
    ⟨⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
  rintro x ⟨⟨s₁, ⟨hs₁0, hs₁1⟩, rfl⟩, ⟨s₂, ⟨hs₂0, hs₂1⟩, heq⟩⟩
  have hp := hγ ⟨by nlinarith, by nlinarith⟩ ⟨mul_nonneg ht0 hs₁0, by nlinarith⟩ heq
  simp [splitArcLeft_apply, (by nlinarith : t * s₁ = t)]

private noncomputable def concatIsotopy {S : Type*} (H₁ H₂ : ℝ × ℝ → S) (p : ℝ × ℝ) : S :=
  if p.2 ≤ 1 / 2 then H₁ (p.1, 2 * p.2) else H₂ (p.1, 2 * p.2 - 1)

private lemma concatIsotopy_of_le {S : Type*} (H₁ H₂ : ℝ × ℝ → S) {s t : ℝ} (ht : t ≤ 1 / 2) :
    concatIsotopy H₁ H₂ (s, t) = H₁ (s, 2 * t) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

private lemma concatIsotopy_of_gt {S : Type*} (H₁ H₂ : ℝ × ℝ → S) {s t : ℝ} (ht : 1 / 2 < t) :
    concatIsotopy H₁ H₂ (s, t) = H₂ (s, 2 * t - 1) :=
  ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr ht) h)

namespace SingularFoliation

variable {S : Type*} [TopologicalSpace S]

/-- A curve `γ : ℝ → S` is a transverse arc of `F` if `γ` is continuous and injective on `[0, 1]`,
`γ((0, 1))` is disjoint from `Sing(F)`, and for every `t ∈ [0, 1]` there exist an open set `U ⊆ S`
and `δ > 0` such that `γ([0, 1] ∩ (t - δ, t + δ)) ⊆ U` and `s ↦ C_U(γ(s))` is injective on
`[0, 1] ∩ (t - δ, t + δ)`. -/
def IsTransverseArc (F : SingularFoliation S) (γ : ℝ → S) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
    Disjoint (γ '' Set.Ioo 0 1) F.singularities ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ U : Set S, IsOpen U ∧ ∃ δ > 0,
      γ '' (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ)) ⊆ U ∧
      Set.InjOn (fun s ↦ F.plaqueComponent U (γ s)) (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ))

/-- Definitional equation for `SingularFoliation.IsTransverseArc`. -/
theorem isTransverseArc_def (F : SingularFoliation S) (γ : ℝ → S) :
    F.IsTransverseArc γ =
      (ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
        Disjoint (γ '' Set.Ioo 0 1) F.singularities ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ U : Set S, IsOpen U ∧ ∃ δ > 0,
          γ '' (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ)) ⊆ U ∧
          Set.InjOn (fun s ↦ F.plaqueComponent U (γ s))
            (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ))) := rfl

/-- Characterization of `SingularFoliation.IsTransverseArc`. -/
@[grind =] theorem isTransverseArc_iff {F : SingularFoliation S} {γ : ℝ → S} :
    F.IsTransverseArc γ ↔
      ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
        Disjoint (γ '' Set.Ioo 0 1) F.singularities ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ U : Set S, IsOpen U ∧ ∃ δ > 0,
          γ '' (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ)) ⊆ U ∧
          Set.InjOn (fun s ↦ F.plaqueComponent U (γ s))
            (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ)) := Iff.rfl

/-- Constructor for `IsTransverseArc` when `s ↦ L_{γ(s)}` is globally injective on `[0, 1]`. -/
theorem IsTransverseArc.of_leaf_injOn {F : SingularFoliation S} {γ : ℝ → S}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Icc 0 1))
    (hdisj : Disjoint (γ '' Set.Ioo 0 1) F.singularities)
    (hleaf : Set.InjOn (fun s ↦ F.leaf (γ s)) (Set.Icc 0 1)) :
    F.IsTransverseArc γ :=
  ⟨hcont, hinj, hdisj, fun _ _ ↦ ⟨Set.univ, isOpen_univ, 1, zero_lt_one, Set.subset_univ _,
    fun _ hs₁ _ hs₂ heq ↦ hleaf hs₁.1 hs₂.1
      (by simpa only [plaqueComponent_univ] using heq)⟩⟩

namespace IsTransverseArc

variable {F : SingularFoliation S} {γ : ℝ → S}

/-- Every transverse arc of `F` is continuous on `[0, 1]`. -/
theorem continuousOn (h : F.IsTransverseArc γ) : ContinuousOn γ (Set.Icc 0 1) := h.1

/-- Every transverse arc of `F` is injective on `[0, 1]`. -/
theorem injOn (h : F.IsTransverseArc γ) : Set.InjOn γ (Set.Icc 0 1) := h.2.1

/-- The open interior `γ((0, 1))` of a transverse arc of `F` is disjoint from `Sing(F)`. -/
theorem disjoint_singularities (h : F.IsTransverseArc γ) :
    Disjoint (γ '' Set.Ioo 0 1) F.singularities := h.2.2.1

/-- Around every `t ∈ [0, 1]`, a transverse arc of `F` maps a neighborhood into an open set `U`
on which `s ↦ F.plaqueComponent U (γ s)` is injective. -/
theorem local_plaque_injOn (h : F.IsTransverseArc γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ U : Set S, IsOpen U ∧ ∃ δ > 0,
      γ '' (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ)) ⊆ U ∧
      Set.InjOn (fun s ↦ F.plaqueComponent U (γ s))
        (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ)) := h.2.2.2 t ht

/-- Every transverse arc of `F` is a topological arc parametrization of `γ([0, 1])`. -/
theorem isTopologicalArc (h : F.IsTransverseArc γ) : IsTopologicalArc γ (γ '' Set.Icc 0 1) :=
  ⟨h.continuousOn, h.injOn, rfl⟩

/-- Congruence of `IsTransverseArc` under equality on `[0, 1]`. -/
theorem congr {γ' : ℝ → S} (h : F.IsTransverseArc γ) (hfg : Set.EqOn γ γ' (Set.Icc 0 1)) :
    F.IsTransverseArc γ' := by
  refine ⟨h.continuousOn.congr hfg.symm, h.injOn.congr hfg,
    Set.image_congr (hfg.mono Set.Ioo_subset_Icc_self) ▸ h.disjoint_singularities,
    fun t ht ↦ ?_⟩
  obtain ⟨U, hU, δ, hδ, hsub, hinj⟩ := h.local_plaque_injOn ht
  have heq : Set.EqOn γ γ' (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ)) :=
    hfg.mono Set.inter_subset_left
  exact ⟨U, hU, δ, hδ, Set.image_congr heq.symm ▸ hsub,
    hinj.congr fun _ hs ↦ congr_arg (F.plaqueComponent U) (heq hs)⟩

private lemma comp_affine (hγ : F.IsTransverseArc γ) {a b : ℝ} (ha : 0 < a)
    (hIcc : Set.MapsTo (fun s ↦ b + a * s) (Set.Icc 0 1) (Set.Icc 0 1))
    (hIoo : Set.MapsTo (fun s ↦ b + a * s) (Set.Ioo 0 1) (Set.Ioo 0 1)) :
    F.IsTransverseArc (fun s ↦ γ (b + a * s)) := by
  have hcont : Continuous (fun s : ℝ ↦ b + a * s) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hinj : Function.Injective (fun s : ℝ ↦ b + a * s) :=
    (add_right_injective b).comp (mul_right_injective₀ ha.ne')
  refine ⟨hγ.continuousOn.comp hcont.continuousOn hIcc, hγ.injOn.comp hinj.injOn hIcc,
    hγ.disjoint_singularities.mono_left
      (Set.image_comp γ (fun s ↦ b + a * s) _ ▸ Set.image_mono hIoo.image_subset),
    fun t ht ↦ ?_⟩
  obtain ⟨U, hU, δ, hδ, hsub, hloc⟩ := hγ.local_plaque_injOn (hIcc ht)
  have hmaps : Set.MapsTo (fun s ↦ b + a * s)
      (Set.Icc 0 1 ∩ Set.Ioo (t - δ / a) (t + δ / a))
      (Set.Icc 0 1 ∩ Set.Ioo ((b + a * t) - δ) ((b + a * t) + δ)) := by
    rintro s ⟨hsI, hs1, hs2⟩
    have hmul1 : a * (t - δ / a) < a * s := mul_lt_mul_of_pos_left hs1 ha
    have hmul2 : a * s < a * (t + δ / a) := mul_lt_mul_of_pos_left hs2 ha
    have hd : a * (δ / a) = δ := mul_div_cancel₀ δ ha.ne'
    exact ⟨hIcc hsI, by linarith, by linarith⟩
  refine ⟨U, hU, δ / a, div_pos hδ ha, ?_, hloc.comp hinj.injOn hmaps⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hsub ⟨b + a * s, hmaps hs, rfl⟩

/-- Splitting a transverse arc `γ` at `t ∈ (0, 1)` produces a transverse left sub-arc. -/
theorem splitArcLeft (hγ : F.IsTransverseArc γ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    F.IsTransverseArc (Dynamics.splitArcLeft t γ) :=
  (hγ.comp_affine ht.1 (b := 0)
    (fun _ ⟨hs0, hs1⟩ ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
    (fun _ ⟨hs0, hs1⟩ ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)).congr
    fun _ _ ↦ by simp

/-- Splitting a transverse arc `γ` at `t ∈ (0, 1)` produces a transverse right sub-arc. -/
theorem splitArcRight (hγ : F.IsTransverseArc γ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    F.IsTransverseArc (Dynamics.splitArcRight t γ) :=
  hγ.comp_affine (sub_pos.mpr ht.2) (b := t)
    (fun _ ⟨hs0, hs1⟩ ↦ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩)
    (fun _ ⟨hs0, hs1⟩ ↦ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩)

/-- If a continuous real-valued coordinate `π : S → ℝ` makes `s ↦ π(γ(s))` locally injective on
`[0, 1]`, then `π` maps `γ([0, 1])` onto `uIcc (π (γ 0)) (π (γ 1))` and `s ↦ π(γ(s))` is globally
injective on `[0, 1]`. -/
theorem image_eq_uIcc_of_locally_injOn (hγ : F.IsTransverseArc γ) {π : S → ℝ}
    (hπ : Continuous π)
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
      Set.InjOn (π ∘ γ) (Set.Icc 0 1 ∩ Set.Ioo (t - δ) (t + δ))) :
    π '' (γ '' Set.Icc 0 1) = Set.uIcc (π (γ 0)) (π (γ 1)) := by
  rw [← Set.image_comp]
  have hcont : ContinuousOn (π ∘ γ) (Set.Icc 0 1) := hπ.comp_continuousOn hγ.continuousOn
  exact image_Icc_eq_uIcc_of_continuousOn_injOn hcont (injOn_Icc_of_locally_injOn hcont hloc)

end IsTransverseArc

private lemma continuousOn_concatIsotopy {H₁ H₂ : ℝ × ℝ → S}
    (hcont₁ : ContinuousOn H₁ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hcont₂ : ContinuousOn H₂ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hglue : ∀ s ∈ Set.Icc (0 : ℝ) 1, H₁ (s, 1) = H₂ (s, 0)) :
    ContinuousOn (concatIsotopy H₁ H₂) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  refine ContinuousOn.if (fun a ha ↦ ?_) ?_ ?_
  · have ha2 : a.2 = (1 / 2 : ℝ) := frontier_le_subset_eq continuous_snd continuous_const ha.2
    rw [(by linarith : (2 : ℝ) * a.2 = 1), sub_self, hglue a.1 ha.1.1]
  · rw [(isClosed_le continuous_snd continuous_const).closure_eq]
    exact hcont₁.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
      fun p ⟨⟨hs, ht0, _⟩, (htle : p.2 ≤ 1 / 2)⟩ ↦ ⟨hs, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  · refine ContinuousOn.mono ?_ (Set.inter_subset_inter_right _
      (by simpa only [not_le] using closure_lt_subset_le continuous_const continuous_snd))
    exact hcont₂.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub
      continuous_const)).continuousOn fun p ⟨⟨hs, _, ht1⟩, (htge : 1 / 2 ≤ p.2)⟩ ↦
        ⟨hs, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

/-- A map `H : ℝ × ℝ → S` is a leaf isotopy from `α` to `β` for `F` if `H` is continuous on
`[0, 1]²`, starts at `α` and ends at `β` on `[0, 1]`, has transverse slices `s ↦ H(s, t)` for all
`t ∈ [0, 1]`, and keeps `H(0, t)` in `L_{H(0, 0)}` and `H(1, t)` in `L_{H(1, 0)}`. -/
def IsLeafIsotopy (F : SingularFoliation S) (α β : ℝ → S) (H : ℝ × ℝ → S) : Prop :=
  ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = α s) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = β s) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, F.IsTransverseArc (fun s ↦ H (s, t))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) ∈ F.leaf (H (0, 0))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, H (1, t) ∈ F.leaf (H (1, 0)))

/-- Definitional equation for `SingularFoliation.IsLeafIsotopy`. -/
theorem isLeafIsotopy_def (F : SingularFoliation S) (α β : ℝ → S) (H : ℝ × ℝ → S) :
    F.IsLeafIsotopy α β H =
      (ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = α s) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = β s) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, F.IsTransverseArc (fun s ↦ H (s, t))) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) ∈ F.leaf (H (0, 0))) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H (1, t) ∈ F.leaf (H (1, 0)))) := rfl

/-- Characterization of `SingularFoliation.IsLeafIsotopy`. -/
@[grind =] theorem isLeafIsotopy_iff {F : SingularFoliation S} {α β : ℝ → S} {H : ℝ × ℝ → S} :
    F.IsLeafIsotopy α β H ↔
      ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = α s) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = β s) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, F.IsTransverseArc (fun s ↦ H (s, t))) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) ∈ F.leaf (H (0, 0))) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H (1, t) ∈ F.leaf (H (1, 0))) := Iff.rfl

/-- Two curves `α, β : ℝ → S` are leaf-isotopic for `F` if there exists a leaf isotopy `H` from `α`
to `β`. -/
def AreLeafIsotopic (F : SingularFoliation S) (α β : ℝ → S) : Prop := ∃ H, F.IsLeafIsotopy α β H

/-- Definitional equation for `SingularFoliation.AreLeafIsotopic`. -/
theorem areLeafIsotopic_def (F : SingularFoliation S) (α β : ℝ → S) :
    F.AreLeafIsotopic α β = ∃ H, F.IsLeafIsotopy α β H := rfl

/-- Characterization of `SingularFoliation.AreLeafIsotopic` by existence of a leaf isotopy. -/
@[grind =] theorem areLeafIsotopic_iff {F : SingularFoliation S} {α β : ℝ → S} :
    F.AreLeafIsotopic α β ↔ ∃ H, F.IsLeafIsotopy α β H := Iff.rfl

namespace IsLeafIsotopy

variable {F : SingularFoliation S} {α β : ℝ → S} {H : ℝ × ℝ → S}

/-- Every leaf isotopy `H` is continuous on `[0, 1] × [0, 1]`. -/
theorem continuousOn (h : F.IsLeafIsotopy α β H) :
    ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := h.1

/-- At time `t = 0`, a leaf isotopy from `α` to `β` agrees with `α` on `[0, 1]`. -/
theorem apply_zero (h : F.IsLeafIsotopy α β H) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    H (s, 0) = α s := h.2.1 s hs

/-- At time `t = 1`, a leaf isotopy from `α` to `β` agrees with `β` on `[0, 1]`. -/
theorem apply_one (h : F.IsLeafIsotopy α β H) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    H (s, 1) = β s := h.2.2.1 s hs

/-- Every time slice `s ↦ H (s, t)` (`t ∈ [0, 1]`) of a leaf isotopy is a transverse arc of `F`. -/
theorem isTransverseArc_slice (h : F.IsLeafIsotopy α β H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : F.IsTransverseArc (fun s ↦ H (s, t)) := h.2.2.2.1 t ht

/-- Along a leaf isotopy, the `0`-endpoint stays in the leaf `F.leaf (H (0, 0))`. -/
theorem zero_mem_leaf (h : F.IsLeafIsotopy α β H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    H (0, t) ∈ F.leaf (H (0, 0)) := h.2.2.2.2.1 t ht

/-- Along a leaf isotopy, the `1`-endpoint stays in the leaf `F.leaf (H (1, 0))`. -/
theorem one_mem_leaf (h : F.IsLeafIsotopy α β H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    H (1, t) ∈ F.leaf (H (1, 0)) := h.2.2.2.2.2 t ht

/-- The initial curve `α` of a leaf isotopy is a transverse arc of `F`. -/
theorem isTransverseArc_left (h : F.IsLeafIsotopy α β H) : F.IsTransverseArc α :=
  (h.isTransverseArc_slice ⟨le_rfl, zero_le_one⟩).congr fun _ hs ↦ h.apply_zero hs

/-- The terminal curve `β` of a leaf isotopy is a transverse arc of `F`. -/
theorem isTransverseArc_right (h : F.IsLeafIsotopy α β H) : F.IsTransverseArc β :=
  (h.isTransverseArc_slice ⟨zero_le_one, le_rfl⟩).congr fun _ hs ↦ h.apply_one hs

/-- Congruence of `IsLeafIsotopy` under equality of `α`, `β` on `[0, 1]` and `H` on `[0, 1]²`. -/
theorem congr {α' β' : ℝ → S} {H' : ℝ × ℝ → S} (h : F.IsLeafIsotopy α β H)
    (hα : Set.EqOn α α' (Set.Icc 0 1)) (hβ : Set.EqOn β β' (Set.Icc 0 1))
    (hH : Set.EqOn H H' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    F.IsLeafIsotopy α' β' H' := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨h.continuousOn.congr hH.symm,
    fun s hs ↦ (hH ⟨hs, h0⟩).symm.trans ((h.apply_zero hs).trans (hα hs)),
    fun s hs ↦ (hH ⟨hs, h1⟩).symm.trans ((h.apply_one hs).trans (hβ hs)),
    fun t ht ↦ (h.isTransverseArc_slice ht).congr (fun s hs ↦ hH ⟨hs, ht⟩),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← @hH (0, t) ⟨h0, ht⟩, ← @hH (0, 0) ⟨h0, h0⟩]; exact h.zero_mem_leaf ht
  · rw [← @hH (1, t) ⟨h1, ht⟩, ← @hH (1, 0) ⟨h1, h0⟩]; exact h.one_mem_leaf ht

end IsLeafIsotopy

/-- Leaf isotopy is reflexive on transverse arcs of `F`. -/
theorem IsTransverseArc.areLeafIsotopic_refl {F : SingularFoliation S} {α : ℝ → S}
    (hα : F.IsTransverseArc α) : F.AreLeafIsotopic α α :=
  ⟨fun p ↦ α p.1, hα.continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ hα,
    fun _ _ ↦ F.mem_leaf_self (α 0), fun _ _ ↦ F.mem_leaf_self (α 1)⟩

namespace AreLeafIsotopic

variable {F : SingularFoliation S} {α β γ : ℝ → S}

/-- The left curve of a leaf-isotopic pair is a transverse arc of `F`. -/
theorem isTransverseArc_left (h : F.AreLeafIsotopic α β) : F.IsTransverseArc α :=
  h.choose_spec.isTransverseArc_left

/-- The right curve of a leaf-isotopic pair is a transverse arc of `F`. -/
theorem isTransverseArc_right (h : F.AreLeafIsotopic α β) : F.IsTransverseArc β :=
  h.choose_spec.isTransverseArc_right

/-- Leaf-isotopic curves have `0`-endpoints in the same leaf. -/
theorem apply_zero_mem_leaf (h : F.AreLeafIsotopic α β) : β 0 ∈ F.leaf (α 0) := by
  rcases h with ⟨H, hH⟩
  rw [← hH.apply_zero ⟨le_rfl, zero_le_one⟩, ← hH.apply_one ⟨le_rfl, zero_le_one⟩]
  exact hH.zero_mem_leaf ⟨zero_le_one, le_rfl⟩

/-- Leaf-isotopic curves have `1`-endpoints in the same leaf. -/
theorem apply_one_mem_leaf (h : F.AreLeafIsotopic α β) : β 1 ∈ F.leaf (α 1) := by
  rcases h with ⟨H, hH⟩
  rw [← hH.apply_zero ⟨zero_le_one, le_rfl⟩, ← hH.apply_one ⟨zero_le_one, le_rfl⟩]
  exact hH.one_mem_leaf ⟨zero_le_one, le_rfl⟩

/-- Congruence of `AreLeafIsotopic` under curve equality on `[0, 1]`. -/
theorem congr {α' β' : ℝ → S} (h : F.AreLeafIsotopic α β)
    (hα : Set.EqOn α α' (Set.Icc 0 1)) (hβ : Set.EqOn β β' (Set.Icc 0 1)) :
    F.AreLeafIsotopic α' β' :=
  let ⟨H, hH⟩ := h; ⟨H, hH.congr hα hβ fun _ _ ↦ rfl⟩

/-- Leaf isotopy is symmetric via time reversal `H(s, 1 - t)`. -/
theorem symm (h : F.AreLeafIsotopic α β) : F.AreLeafIsotopic β α := by
  rcases h with ⟨H, hH⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun p ↦ H (p.1, 1 - p.2), hH.continuousOn.comp
    (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
    (fun _ ⟨hs, ht0, ht1⟩ ↦ ⟨hs, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩),
    fun s hs ↦ by simpa using hH.apply_one hs, fun s hs ↦ by simpa using hH.apply_zero hs,
    fun t ⟨ht0, ht1⟩ ↦ hH.isTransverseArc_slice (t := 1 - t) ⟨by linarith, by linarith⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht with ⟨ht0, ht1⟩
    simpa [F.leaf_eq_of_mem (hH.zero_mem_leaf h1)] using
      hH.zero_mem_leaf (t := 1 - t) ⟨by linarith, by linarith⟩
  · rcases ht with ⟨ht0, ht1⟩
    simpa [F.leaf_eq_of_mem (hH.one_mem_leaf h1)] using
      hH.one_mem_leaf (t := 1 - t) ⟨by linarith, by linarith⟩

/-- Leaf isotopy is transitive via homotopy concatenation at `t = 1 / 2`. -/
theorem trans (h₁ : F.AreLeafIsotopic α β) (h₂ : F.AreLeafIsotopic β γ) :
    F.AreLeafIsotopic α γ := by
  rcases h₁, h₂ with ⟨⟨H₁, h1⟩, ⟨H₂, h2⟩⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : ∀ s, concatIsotopy H₁ H₂ (s, 0) = H₁ (s, 0) := fun s ↦ by
    rw [concatIsotopy_of_le H₁ H₂ (by norm_num), mul_zero]
  refine ⟨concatIsotopy H₁ H₂, continuousOn_concatIsotopy h1.continuousOn h2.continuousOn
    (fun s hs ↦ (h1.apply_one hs).trans (h2.apply_zero hs).symm),
    fun s hs ↦ (hz s).trans (h1.apply_zero hs),
    fun s hs ↦ by
      rw [concatIsotopy_of_gt H₁ H₂ (by norm_num), (by norm_num : (2 : ℝ) * 1 - 1 = 1)]
      exact h2.apply_one hs,
    fun t ⟨ht0, ht1⟩ ↦ ?_, fun t ⟨ht0, ht1⟩ ↦ ?_, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  · by_cases ht : t ≤ 1 / 2
    · exact (h1.isTransverseArc_slice (t := 2 * t) ⟨by linarith, by linarith⟩).congr
        fun s _ ↦ (concatIsotopy_of_le H₁ H₂ ht).symm
    · exact (h2.isTransverseArc_slice (t := 2 * t - 1) ⟨by linarith, by linarith⟩).congr
        fun s _ ↦ (concatIsotopy_of_gt H₁ H₂ (not_le.mp ht)).symm
  · rw [hz 0]; by_cases ht : t ≤ 1 / 2
    · exact concatIsotopy_of_le H₁ H₂ ht ▸ h1.zero_mem_leaf ⟨by linarith, by linarith⟩
    · rw [concatIsotopy_of_gt H₁ H₂ (not_le.mp ht), ← F.leaf_eq_of_mem (h1.zero_mem_leaf h1m),
        h1.apply_one h0, ← h2.apply_zero h0]
      exact h2.zero_mem_leaf ⟨by linarith, by linarith⟩
  · rw [hz 1]; by_cases ht : t ≤ 1 / 2
    · exact concatIsotopy_of_le H₁ H₂ ht ▸ h1.one_mem_leaf ⟨by linarith, by linarith⟩
    · rw [concatIsotopy_of_gt H₁ H₂ (not_le.mp ht), ← F.leaf_eq_of_mem (h1.one_mem_leaf h1m),
        h1.apply_one h1m, ← h2.apply_zero h1m]
      exact h2.one_mem_leaf ⟨by linarith, by linarith⟩

end AreLeafIsotopic
end SingularFoliation
end ArcsAndIsotopy

section Pushforward

/-- Composing a topological arc parametrization with a homeomorphism `e : S ≃ₜ S'` yields a
topological arc parametrization of `e '' J`. -/
theorem IsTopologicalArc.comp_homeomorph {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    {γ : ℝ → S} {J : Set S} (h : IsTopologicalArc γ J) (e : S ≃ₜ S') :
    IsTopologicalArc (e ∘ γ) (e '' J) :=
  ⟨e.continuous.comp_continuousOn h.continuousOn, e.injective.comp_injOn h.injOn,
    by rw [Set.image_comp, h.image_eq]⟩

/-- Homeomorphism invariance of `IsTopologicalArc`. -/
@[simp, grind =] theorem isTopologicalArc_comp_homeomorph_iff {S S' : Type*}
    [TopologicalSpace S] [TopologicalSpace S'] (e : S ≃ₜ S') (γ : ℝ → S) (J : Set S) :
    IsTopologicalArc (e ∘ γ) (e '' J) ↔ IsTopologicalArc γ J :=
  ⟨fun h ↦ (e.symm_image_image J ▸ h.comp_homeomorph e.symm).congr
    fun s _ ↦ e.symm_apply_apply (γ s), fun h ↦ h.comp_homeomorph e⟩

namespace SingularFoliation

variable {S S' S'' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace S'']

/-- Pushforward of a singular foliation `F` on `S` along a homeomorphism `e : S ≃ₜ S'`. -/
def map (F : SingularFoliation S) (e : S ≃ₜ S') : SingularFoliation S' where
  leaf y := e '' F.leaf (e.symm y)
  singularities := e '' F.singularities
  prongs y := F.prongs (e.symm y)
  mem_leaf_self y := ⟨e.symm y, F.mem_leaf_self (e.symm y), e.apply_symm_apply y⟩
  leaf_eq_of_mem {y z} hz := by rcases hz with ⟨x, hx, rfl⟩; simp [F.leaf_eq_of_mem hx]
  isPathConnected_leaf y := (F.isPathConnected_leaf (e.symm y)).image e.continuous
  finite_singularities := F.finite_singularities.image e
  prongs_of_notMem {y} hy := F.prongs_of_notMem fun hx ↦ hy ⟨e.symm y, hx, e.apply_symm_apply y⟩
  prongs_of_mem {y} hy := by rcases hy with ⟨s, hs, rfl⟩; simpa using F.prongs_of_mem hs

/-- Leaves of the pushforward singular foliation `F.map e`. -/
@[simp, grind =] theorem map_leaf (F : SingularFoliation S) (e : S ≃ₜ S') (y : S') :
    (F.map e).leaf y = e '' F.leaf (e.symm y) := rfl

/-- Singular set of the pushforward singular foliation `F.map e`. -/
@[simp, grind =] theorem map_singularities (F : SingularFoliation S) (e : S ≃ₜ S') :
    (F.map e).singularities = e '' F.singularities := rfl

/-- Prong multiplicities of the pushforward singular foliation `F.map e`. -/
@[simp, grind =] theorem map_prongs (F : SingularFoliation S) (e : S ≃ₜ S') (y : S') :
    (F.map e).prongs y = F.prongs (e.symm y) := rfl

/-- Pushing a singular foliation forward along the identity homeomorphism leaves it unchanged. -/
@[simp, grind =] theorem map_refl (F : SingularFoliation S) : F.map (Homeomorph.refl S) = F := by
  ext <;> simp

/-- Pushforward of singular foliations respects composition of homeomorphisms. -/
@[simp, grind =] theorem map_trans (F : SingularFoliation S) (e₁ : S ≃ₜ S') (e₂ : S' ≃ₜ S'') :
    F.map (e₁.trans e₂) = (F.map e₁).map e₂ := by ext <;> simp [Set.image_image]

/-- Pushing forward along `e` and then `e.symm` recovers `F`. -/
@[simp, grind =] theorem map_symm_map (F : SingularFoliation S) (e : S ≃ₜ S') :
    (F.map e).map e.symm = F := by rw [← map_trans, Homeomorph.self_trans_symm, map_refl]

/-- Pushing forward along `e.symm` and then `e` recovers `F`. -/
@[simp, grind =] theorem map_map_symm (F : SingularFoliation S') (e : S ≃ₜ S') :
    (F.map e.symm).map e = F := by rw [← map_trans, Homeomorph.symm_trans_self, map_refl]

/-- Homeomorphism pushforward preserves the Euler–Poincaré singular index sum `I(F)`. -/
@[simp, grind =]
theorem eulerPoincareSum_map (F : SingularFoliation S) (e : S ≃ₜ S') :
    (F.map e).eulerPoincareSum = F.eulerPoincareSum := by
  have hfin : (F.map e).finite_singularities.toFinset =
      F.finite_singularities.toFinset.map e.toEmbedding := by
    ext y
    simp only [Set.Finite.mem_toFinset, map_singularities, Set.mem_image, Finset.mem_map,
      Equiv.coe_toEmbedding, Homeomorph.coe_toEquiv]
  rw [eulerPoincareSum_def, eulerPoincareSum_def, hfin, Finset.sum_map]; simp

/-- Homeomorphisms transport local plaque components: `C_{e(U)}(e(x)) = e(C_U(x))`. -/
@[simp, grind =]
theorem plaqueComponent_map (F : SingularFoliation S) (e : S ≃ₜ S') (U : Set S) (x : S) :
    (F.map e).plaqueComponent (e '' U) (e x) = e '' F.plaqueComponent U x := by
  rw [plaqueComponent_def, plaqueComponent_def, map_leaf, e.symm_apply_apply,
    ← Set.image_inter e.injective]
  by_cases hx : x ∈ U
  · exact (e.image_connectedComponentIn (s := F.leaf x ∩ U) ⟨F.mem_leaf_self x, hx⟩).symm
  · have h1 : e x ∉ e '' (F.leaf x ∩ U) :=
      fun h ↦ hx (e.injective.mem_set_image.mp (Set.image_inter_subset e _ _ h).2)
    have h2 : x ∉ F.leaf x ∩ U := fun h ↦ hx h.2
    rw [connectedComponentIn_eq_empty h1, connectedComponentIn_eq_empty h2, Set.image_empty]

/-- Homeomorphisms transport local plaque separatrices by set image. -/
@[grind =]
theorem plaqueSeparatrices_map (F : SingularFoliation S) (e : S ≃ₜ S') (U : Set S) (x : S) :
    (F.map e).plaqueSeparatrices (e '' U) (e x) = Set.image e '' F.plaqueSeparatrices U x := by
  have hdiff : (e '' F.plaqueComponent U x) \ {e x} = e '' (F.plaqueComponent U x \ {x}) := by
    rw [Set.image_sdiff e.injective, Set.image_singleton]
  ext C'
  simp only [mem_plaqueSeparatrices_iff, plaqueComponent_map, hdiff, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨connectedComponentIn (F.plaqueComponent U x \ {x}) y, ⟨y, hy, rfl⟩,
      e.image_connectedComponentIn hy⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨e y, ⟨y, hy, rfl⟩, e.image_connectedComponentIn hy⟩

/-- Canonical bijection between local plaque separatrices of `F` and `F.map e`. -/
def plaqueSeparatricesMapEquiv (F : SingularFoliation S) (e : S ≃ₜ S') (U : Set S) (x : S) :
    F.plaqueSeparatrices U x ≃ (F.map e).plaqueSeparatrices (e '' U) (e x) where
  toFun C := ⟨e '' C.1, by rw [plaqueSeparatrices_map]; exact ⟨C.1, C.2, rfl⟩⟩
  invFun C' := ⟨e.symm '' C'.1, by
    have hm : C'.1 ∈ Set.image e '' F.plaqueSeparatrices U x := by
      rw [← plaqueSeparatrices_map]; exact C'.2
    rcases hm with ⟨C, hC, hCe⟩
    simpa [← hCe, Set.image_image] using hC⟩
  left_inv C := Subtype.ext (by simp [Set.image_image])
  right_inv C' := Subtype.ext (by simp [Set.image_image])

/-- Forward evaluation of `SingularFoliation.plaqueSeparatricesMapEquiv` on underlying sets. -/
@[simp, grind =] theorem plaqueSeparatricesMapEquiv_coe (F : SingularFoliation S) (e : S ≃ₜ S')
    (U : Set S) (x : S) (C : F.plaqueSeparatrices U x) :
    (F.plaqueSeparatricesMapEquiv e U x C).val = e '' C.val := rfl

/-- Inverse evaluation of `SingularFoliation.plaqueSeparatricesMapEquiv` on underlying sets. -/
@[simp, grind =] theorem plaqueSeparatricesMapEquiv_symm_coe (F : SingularFoliation S)
    (e : S ≃ₜ S') (U : Set S) (x : S) (C' : (F.map e).plaqueSeparatrices (e '' U) (e x)) :
    ((F.plaqueSeparatricesMapEquiv e U x).symm C').val = e.symm '' C'.val := rfl

/-- Homeomorphism pushforward preserves the cardinality of local plaque separatrices. -/
@[simp, grind =]
theorem ncard_plaqueSeparatrices_map (F : SingularFoliation S) (e : S ≃ₜ S') (U : Set S) (x : S) :
    ((F.map e).plaqueSeparatrices (e '' U) (e x)).ncard = (F.plaqueSeparatrices U x).ncard := by
  rw [plaqueSeparatrices_map]
  exact Set.ncard_image_of_injective _ e.injective.image_injective

/-- Pushing a transverse arc forward along `e : S ≃ₜ S'` gives a transverse arc of `F.map e`. -/
theorem IsTransverseArc.map {F : SingularFoliation S} {γ : ℝ → S} (hγ : F.IsTransverseArc γ)
    (e : S ≃ₜ S') : (F.map e).IsTransverseArc (e ∘ γ) := by
  refine ⟨e.continuous.comp_continuousOn hγ.continuousOn, e.injective.comp_injOn hγ.injOn, ?_,
    fun t ht ↦ ?_⟩
  · rw [Set.image_comp, map_singularities, Set.disjoint_image_iff e.injective]
    exact hγ.disjoint_singularities
  · obtain ⟨U, hU, δ, hδ, hsub, hinj⟩ := hγ.local_plaque_injOn ht
    refine ⟨e '' U, e.isOpenMap U hU, δ, hδ, ?_, fun s₁ hs₁ s₂ hs₂ heq ↦ ?_⟩
    · rw [Set.image_comp]; exact Set.image_mono hsub
    · simp only [Function.comp_apply, plaqueComponent_map] at heq
      exact hinj hs₁ hs₂ (e.injective.image_injective heq)

/-- Homeomorphism invariance of `IsTransverseArc`. -/
@[simp, grind =] theorem isTransverseArc_map_iff (F : SingularFoliation S) (e : S ≃ₜ S')
    (γ : ℝ → S) :
    (F.map e).IsTransverseArc (e ∘ γ) ↔ F.IsTransverseArc γ :=
  ⟨fun h ↦ ((map_symm_map F e ▸ h.map e.symm : F.IsTransverseArc _)).congr
    fun s _ ↦ e.symm_apply_apply (γ s), fun h ↦ h.map e⟩

/-- Pushing a leaf isotopy forward along `e : S ≃ₜ S'` gives a leaf isotopy for `F.map e`. -/
theorem IsLeafIsotopy.map {F : SingularFoliation S} {α β : ℝ → S} {H : ℝ × ℝ → S}
    (h : F.IsLeafIsotopy α β H) (e : S ≃ₜ S') :
    (F.map e).IsLeafIsotopy (e ∘ α) (e ∘ β) (e ∘ H) := by
  refine ⟨e.continuous.comp_continuousOn h.continuousOn,
    fun s hs ↦ by simp [h.apply_zero hs], fun s hs ↦ by simp [h.apply_one hs],
    fun t ht ↦ (h.isTransverseArc_slice ht).map e, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [map_leaf, Function.comp_apply, Homeomorph.symm_apply_apply]
    exact ⟨H (0, t), h.zero_mem_leaf ht, rfl⟩
  · simp only [map_leaf, Function.comp_apply, Homeomorph.symm_apply_apply]
    exact ⟨H (1, t), h.one_mem_leaf ht, rfl⟩

/-- Pushing leaf-isotopic curves forward along `e : S ≃ₜ S'` preserves leaf isotopy. -/
theorem AreLeafIsotopic.map {F : SingularFoliation S} {α β : ℝ → S} (h : F.AreLeafIsotopic α β)
    (e : S ≃ₜ S') : (F.map e).AreLeafIsotopic (e ∘ α) (e ∘ β) :=
  let ⟨H, hH⟩ := h; ⟨e ∘ H, hH.map e⟩

/-- Homeomorphism invariance of `AreLeafIsotopic`. -/
@[simp, grind =] theorem areLeafIsotopic_map_iff (F : SingularFoliation S) (e : S ≃ₜ S')
    (α β : ℝ → S) :
    (F.map e).AreLeafIsotopic (e ∘ α) (e ∘ β) ↔ F.AreLeafIsotopic α β :=
  ⟨fun h ↦ ((map_symm_map F e ▸ h.map e.symm : F.AreLeafIsotopic _ _)).congr
    (fun s _ ↦ e.symm_apply_apply (α s)) fun s _ ↦ e.symm_apply_apply (β s), fun h ↦ h.map e⟩

end SingularFoliation
end Pushforward

section FoliatedRectComplex

/-- The four boundary sides of the unit rectangle `[0, 1] × [0, 1]`: two horizontal (leaf) sides
and two vertical (transverse) sides. -/
inductive RectSide where
  /-- Bottom horizontal side `t ↦ (t, 0)`. -/
  | bottom
  /-- Top horizontal side `t ↦ (t, 1)`. -/
  | top
  /-- Left vertical side `t ↦ (0, t)`. -/
  | left
  /-- Right vertical side `t ↦ (1, t)`. -/
  | right
  deriving DecidableEq

instance : Fintype RectSide where
  elems := {.bottom, .top, .left, .right}
  complete := by rintro (_ | _ | _ | _) <;> simp

/-- `true` for the two horizontal (leaf) sides (`bottom`, `top`) and `false` for the two vertical
(transverse) sides (`left`, `right`). -/
def RectSide.isHoriz : RectSide → Bool
  | .bottom | .top => true
  | .left | .right => false

/-- Parametrization of side `s` of the unit rectangle `[0, 1] × [0, 1]` for `t ∈ [0, 1]`. -/
def RectSide.point : RectSide → ℝ → ℝ × ℝ
  | .bottom, t => (t, 0)
  | .top, t => (t, 1)
  | .left, t => (0, t)
  | .right, t => (1, t)

/-- Orientation-preserving (`false`) or orientation-reversing (`true`) affine reparametrization of
the unit interval `[0, 1]`. -/
def orientUnit (rev : Bool) (t : ℝ) : ℝ :=
  if rev then 1 - t else t

/-- Pointwise evaluation of `orientUnit` for `rev = false`. -/
@[simp, grind =] theorem orientUnit_false (t : ℝ) : orientUnit false t = t := rfl

/-- Pointwise evaluation of `orientUnit` for `rev = true`. -/
@[simp, grind =] theorem orientUnit_true (t : ℝ) : orientUnit true t = 1 - t := rfl

/-- `orientUnit rev` is an involution on `ℝ`. -/
@[simp, grind =] theorem orientUnit_involutive (rev : Bool) (t : ℝ) :
    orientUnit rev (orientUnit rev t) = t := by
  cases rev <;> simp [orientUnit]

/-- `orientUnit rev` maps `[0, 1]` into `[0, 1]`. -/
theorem orientUnit_mem_Icc (rev : Bool) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    orientUnit rev t ∈ Set.Icc (0 : ℝ) 1 := by
  cases rev
  · exact ht
  · exact ⟨by simp only [orientUnit_true]; linarith [ht.2],
      by simp only [orientUnit_true]; linarith [ht.1]⟩

/-- `orientUnit rev` maps `(0, 1)` into `(0, 1)`. -/
theorem orientUnit_mem_Ioo (rev : Bool) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    orientUnit rev t ∈ Set.Ioo (0 : ℝ) 1 := by
  cases rev
  · exact ht
  · exact ⟨by simp only [orientUnit_true]; linarith [ht.2],
      by simp only [orientUnit_true]; linarith [ht.1]⟩

/-- A foliated rectangular complex adapted to a singular foliation `F` on `S` is a finite closed
rectangular cell decomposition of `S` whose `0`-cells contain `Sing(F)`, whose `1`-cells partition
into horizontal (leaf) and vertical (transverse) open arcs, whose rectangular `2`-cells cover `S`
and glue in pairs along their four boundary sides preserving horizontal/vertical type, and whose
horizontal `1`-skeleton realizes the local plaque separatrices of `F` at every vertex. -/
structure FoliatedRectComplex {S : Type*} [TopologicalSpace S] (F : SingularFoliation S) where
  /-- The finite set `V ⊆ S` of `0`-cells (vertices) of the complex. -/
  vertices : Finset S
  /-- The vertex set `V` is nonempty. -/
  vertices_nonempty : vertices.Nonempty
  /-- Every singularity of `F` is a vertex of the complex. -/
  singularities_subset : F.singularities ⊆ (vertices : Set S)
  /-- Number `E` of `1`-dimensional edges. -/
  numEdges : ℕ
  /-- Classification of edges into horizontal (`true`, leaf) and vertical (`false`, transverse). -/
  isHoriz : Fin numEdges → Bool
  /-- Characteristic map `[0, 1] → S` of each edge. -/
  edgeMap : Fin numEdges → ℝ → S
  /-- Each edge characteristic map is continuous on `[0, 1]`. -/
  edgeMap_continuousOn : ∀ e, ContinuousOn (edgeMap e) (Set.Icc 0 1)
  /-- Each edge characteristic map is injective on the open interval `(0, 1)`. -/
  edgeMap_injOn_Ioo : ∀ e, Set.InjOn (edgeMap e) (Set.Ioo 0 1)
  /-- The initial endpoint of each edge lies in `vertices`. -/
  edgeMap_zero_mem : ∀ e, edgeMap e 0 ∈ vertices
  /-- The terminal endpoint of each edge lies in `vertices`. -/
  edgeMap_one_mem : ∀ e, edgeMap e 1 ∈ vertices
  /-- Open edge interiors are disjoint from `vertices`. -/
  edgeMap_Ioo_disjoint_vertices : ∀ e, Disjoint (edgeMap e '' Set.Ioo 0 1) (vertices : Set S)
  /-- Distinct edges have disjoint open interiors. -/
  edgeMap_Ioo_pairwiseDisjoint :
    Pairwise fun e₁ e₂ ↦ Disjoint (edgeMap e₁ '' Set.Ioo 0 1) (edgeMap e₂ '' Set.Ioo 0 1)
  /-- Number `F` of `2`-dimensional rectangular faces. -/
  numFaces : ℕ
  /-- The complex has at least one rectangular face (`1 ≤ F`). -/
  numFaces_pos : 1 ≤ numFaces
  /-- Characteristic map `[0, 1] × [0, 1] → S` of each rectangular face. -/
  faceMap : Fin numFaces → ℝ × ℝ → S
  /-- Each face characteristic map is continuous on `[0, 1] × [0, 1]`. -/
  faceMap_continuousOn : ∀ f, ContinuousOn (faceMap f) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  /-- Each face characteristic map is injective on the open square `(0, 1) × (0, 1)`. -/
  faceMap_injOn_Ioo : ∀ f, Set.InjOn (faceMap f) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)
  /-- Distinct faces have disjoint open interiors. -/
  faceMap_Ioo_pairwiseDisjoint :
    Pairwise fun f₁ f₂ ↦
      Disjoint (faceMap f₁ '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1))
        (faceMap f₂ '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1))
  /-- Open face interiors are disjoint from the closed `1`-skeleton. -/
  faceMap_Ioo_disjoint_edges : ∀ f e,
    Disjoint (faceMap f '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)) (edgeMap e '' Set.Icc 0 1)
  /-- The closed rectangular faces cover the entire space `S`. -/
  cover : ⋃ f : Fin numFaces, faceMap f '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) = Set.univ
  /-- Edge to which side `s` of face `f` attaches. -/
  sideEdge : Fin numFaces → RectSide → Fin numEdges
  /-- Whether side `s` of face `f` attaches to `sideEdge f s` with reversed orientation. -/
  sideRev : Fin numFaces → RectSide → Bool
  /-- Boundary attachment law: face `f` restricts along side `s` to `edgeMap (sideEdge f s)`. -/
  faceMap_side : ∀ f s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    faceMap f (s.point t) = edgeMap (sideEdge f s) (orientUnit (sideRev f s) t)
  /-- Horizontal sides attach to horizontal edges and vertical sides attach to vertical edges. -/
  isHoriz_sideEdge : ∀ f s, isHoriz (sideEdge f s) = s.isHoriz
  /-- Closed-surface gluing law: every edge is incident to exactly two rectangle sides. -/
  card_incident_sides : ∀ e : Fin numEdges,
    (Finset.univ.filter fun p : Fin numFaces × RectSide ↦ sideEdge p.1 p.2 = e).card = 2
  /-- Foliation leaf alignment: horizontal segments in every rectangle lie in leaves of `F`. -/
  faceMap_horiz_mem_leaf : ∀ f, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    faceMap f (x, y) ∈ F.leaf (faceMap f (0, y))
  /-- Foliation transversality: interior vertical sub-segments in every rectangle are transverse
  arcs of `F`. -/
  faceMap_vert_isTransverseArc : ∀ f, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ a b : ℝ,
    0 < a → a < b → b < 1 → F.IsTransverseArc (fun t ↦ faceMap f (x, a + (b - a) * t))
  /-- Local separatrix matching at every vertex `v ∈ V`: there exist an open neighborhood `U` of
  `v` and a radius `δ ∈ (0, 1 / 2)` such that `F.prongs v` counts the local plaque separatrices of
  `F` at `v` in `U`, and those separatrices are precisely the radius-`δ` germs of horizontal
  half-edges incident to `v`. -/
  local_separatrices : ∀ v ∈ vertices,
    ∃ U : Set S, IsOpen U ∧ v ∈ U ∧ (F.plaqueSeparatrices U v).ncard = F.prongs v ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
        F.plaqueSeparatrices U v =
          (fun p : Fin numEdges × Bool ↦ edgeMap p.1 '' (orientUnit p.2 '' Set.Ioo 0 δ)) ''
            {p : Fin numEdges × Bool |
              isHoriz p.1 = true ∧ edgeMap p.1 (orientUnit p.2 0) = v}

namespace FoliatedRectComplex

variable {S : Type*} [TopologicalSpace S] {F : SingularFoliation S} (C : FoliatedRectComplex F)

/-- Combinatorial Euler characteristic `χ := |V| - E + F ∈ ℤ` of a foliated rectangular complex. -/
def eulerChar : ℤ := (C.vertices.card : ℤ) - (C.numEdges : ℤ) + (C.numFaces : ℤ)

/-- Definitional equation for `FoliatedRectComplex.eulerChar`. -/
theorem eulerChar_def :
    C.eulerChar = (C.vertices.card : ℤ) - (C.numEdges : ℤ) + (C.numFaces : ℤ) := rfl

/-- The finset of horizontal (leaf) edges of `C`. -/
def horizEdges : Finset (Fin C.numEdges) :=
  Finset.univ.filter fun e ↦ C.isHoriz e = true

/-- The finset of vertical (transverse) edges of `C`. -/
def vertEdges : Finset (Fin C.numEdges) :=
  Finset.univ.filter fun e ↦ C.isHoriz e = false

/-- The finset of horizontal half-edges `(e, isEnd)` incident to a vertex `v ∈ S`. -/
noncomputable def horizHalfEdgesAt (v : S) : Finset (Fin C.numEdges × Bool) := by
  classical
  exact Finset.univ.filter fun p ↦
    C.isHoriz p.1 = true ∧ C.edgeMap p.1 (orientUnit p.2 0) = v

/-- Any topological space admitting a `FoliatedRectComplex` is compact, since it is covered by
finitely many continuous images of the compact unit square `[0, 1] × [0, 1]`. -/
theorem compactSpace (C : FoliatedRectComplex F) : CompactSpace S := by
  refine ⟨?_⟩
  rw [← C.cover]
  exact isCompact_iUnion fun f ↦
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (C.faceMap_continuousOn f)

/-- Every horizontal edge of `C` lies inside a single leaf of `F`. -/
theorem edgeMap_horiz_mem_leaf {e : Fin C.numEdges} (he : C.isHoriz e = true)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    C.edgeMap e t ∈ F.leaf (C.edgeMap e 0) := by
  have hne : (Finset.univ.filter
      fun p : Fin C.numFaces × RectSide ↦ C.sideEdge p.1 p.2 = e).Nonempty :=
    Finset.card_pos.mp (by rw [C.card_incident_sides e]; omega)
  obtain ⟨⟨f, s⟩, hfs⟩ := hne
  have hs_eq : C.sideEdge f s = e := (Finset.mem_filter.mp hfs).2
  have hs_horiz : s.isHoriz = true := by rw [← C.isHoriz_sideEdge f s, hs_eq, he]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hside : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      C.edgeMap e u = C.faceMap f (s.point (orientUnit (C.sideRev f s) u)) := fun u hu ↦ by
    rw [C.faceMap_side f s _ (orientUnit_mem_Icc _ hu), hs_eq, orientUnit_involutive]
  rw [hside t ht, hside 0 h0]
  cases s with
  | bottom =>
    have h0_mem := C.faceMap_horiz_mem_leaf f 0 h0 (orientUnit (C.sideRev f .bottom) 0)
      (orientUnit_mem_Icc _ h0)
    have ht_mem := C.faceMap_horiz_mem_leaf f 0 h0 (orientUnit (C.sideRev f .bottom) t)
      (orientUnit_mem_Icc _ ht)
    simpa [RectSide.point, F.leaf_eq_of_mem h0_mem] using ht_mem
  | top =>
    have h0_mem := C.faceMap_horiz_mem_leaf f 1 h1 (orientUnit (C.sideRev f .top) 0)
      (orientUnit_mem_Icc _ h0)
    have ht_mem := C.faceMap_horiz_mem_leaf f 1 h1 (orientUnit (C.sideRev f .top) t)
      (orientUnit_mem_Icc _ ht)
    simpa [RectSide.point, F.leaf_eq_of_mem h0_mem] using ht_mem
  | left => simp [RectSide.isHoriz] at hs_horiz
  | right => simp [RectSide.isHoriz] at hs_horiz

/-- Double-counting horizontal rectangle sides against horizontal edges yields `|E_H| = F`. -/
theorem card_horizEdges_eq_numFaces : C.horizEdges.card = C.numFaces := by
  let H : Finset (Fin C.numFaces × RectSide) :=
    Finset.univ.filter fun p ↦ p.2.isHoriz = true
  have hH_card : H.card = 2 * C.numFaces := by
    have hH_eq : H = Finset.univ ×ˢ ({RectSide.bottom, RectSide.top} : Finset RectSide) := by
      ext ⟨f, s⟩
      dsimp only [H]
      rw [Finset.mem_filter, Finset.mem_product]
      cases s <;> simp [RectSide.isHoriz]
    rw [hH_eq, Finset.card_product, Finset.card_fin]
    have h2 : ({RectSide.bottom, RectSide.top} : Finset RectSide).card = 2 := by decide
    rw [h2, mul_comm]
  have hfib : H.card = ∑ e ∈ C.horizEdges, 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p ↦ C.sideEdge p.1 p.2)
      (t := C.horizEdges) (fun p hp ↦ by
        rw [Finset.mem_coe, horizEdges, Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          by rw [C.isHoriz_sideEdge, (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2]⟩)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_h : C.isHoriz e = true := (Finset.mem_filter.mp he).2
    have hfilt : H.filter (fun p ↦ C.sideEdge p.1 p.2 = e) =
        Finset.univ.filter (fun p ↦ C.sideEdge p.1 p.2 = e) := by
      ext p
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hpe
      rw [← C.isHoriz_sideEdge p.1 p.2, hpe, he_h]
    rw [hfilt, C.card_incident_sides e]
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hfib
  omega

/-- Double-counting vertical rectangle sides against vertical edges yields `|E_V| = F`. -/
theorem card_vertEdges_eq_numFaces : C.vertEdges.card = C.numFaces := by
  let V : Finset (Fin C.numFaces × RectSide) :=
    Finset.univ.filter fun p ↦ p.2.isHoriz = false
  have hV_card : V.card = 2 * C.numFaces := by
    have hV_eq : V = Finset.univ ×ˢ ({RectSide.left, RectSide.right} : Finset RectSide) := by
      ext ⟨f, s⟩
      dsimp only [V]
      rw [Finset.mem_filter, Finset.mem_product]
      cases s <;> simp [RectSide.isHoriz]
    rw [hV_eq, Finset.card_product, Finset.card_fin]
    have h2 : ({RectSide.left, RectSide.right} : Finset RectSide).card = 2 := by decide
    rw [h2, mul_comm]
  have hfib : V.card = ∑ e ∈ C.vertEdges, 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p ↦ C.sideEdge p.1 p.2)
      (t := C.vertEdges) (fun p hp ↦ by
        rw [Finset.mem_coe, vertEdges, Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          by rw [C.isHoriz_sideEdge, (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2]⟩)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_v : C.isHoriz e = false := (Finset.mem_filter.mp he).2
    have hfilt : V.filter (fun p ↦ C.sideEdge p.1 p.2 = e) =
        Finset.univ.filter (fun p ↦ C.sideEdge p.1 p.2 = e) := by
      ext p
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hpe
      rw [← C.isHoriz_sideEdge p.1 p.2, hpe, he_v]
    rw [hfilt, C.card_incident_sides e]
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hfib
  omega

/-- Double-counting rectangle sides and edge incidences gives `2 E = 4 F`. -/
theorem two_mul_numEdges_eq_four_mul_numFaces : 2 * C.numEdges = 4 * C.numFaces := by
  have hunion : C.horizEdges ∪ C.vertEdges = Finset.univ := by
    ext e
    simp only [horizEdges, vertEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    cases C.isHoriz e <;> simp
  have hdisj : Disjoint C.horizEdges C.vertEdges := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [horizEdges, vertEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    rw [he₁] at he₂
    exact Bool.noConfusion he₂
  have hcard : C.numEdges = C.horizEdges.card + C.vertEdges.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  rw [hcard, C.card_horizEdges_eq_numFaces, C.card_vertEdges_eq_numFaces]
  omega

/-- At every vertex `v ∈ V`, the number of incident horizontal half-edges equals `P_F(v)`,
derived from local plaque-separatrix matching and open-edge disjointness. -/
theorem card_horizHalfEdgesAt_eq_prongs {v : S} (hv : v ∈ C.vertices) :
    (C.horizHalfEdgesAt v).card = F.prongs v := by
  classical
  obtain ⟨U, _, _, hprongs, δ, hδ0, hδ1, hsep⟩ := C.local_separatrices v hv
  let g : Fin C.numEdges × Bool → Set S :=
    fun p ↦ C.edgeMap p.1 '' (orientUnit p.2 '' Set.Ioo 0 δ)
  have hset_eq : ({p : Fin C.numEdges × Bool |
      C.isHoriz p.1 = true ∧ C.edgeMap p.1 (orientUnit p.2 0) = v}) =
      (C.horizHalfEdgesAt v : Set (Fin C.numEdges × Bool)) := by
    ext p
    simp [horizHalfEdgesAt]
  have hinj : Set.InjOn g (C.horizHalfEdgesAt v : Set (Fin C.numEdges × Bool)) := by
    intro ⟨e₁, b₁⟩ _ ⟨e₂, b₂⟩ _ hEq
    have ht : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
    have ht_Ioo : orientUnit b₁ (δ / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
      orientUnit_mem_Ioo b₁ ⟨ht.1, by linarith⟩
    have hmem : C.edgeMap e₁ (orientUnit b₁ (δ / 2)) ∈ g (e₂, b₂) := by
      rw [← hEq]
      exact ⟨orientUnit b₁ (δ / 2), ⟨δ / 2, ht, rfl⟩, rfl⟩
    rcases hmem with ⟨u, ⟨t', ht', rfl⟩, hpt⟩
    have ht'_Ioo : orientUnit b₂ t' ∈ Set.Ioo (0 : ℝ) 1 :=
      orientUnit_mem_Ioo b₂ ⟨ht'.1, by linarith [ht'.2]⟩
    have he : e₁ = e₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (C.edgeMap_Ioo_pairwiseDisjoint hne)
        ⟨orientUnit b₁ (δ / 2), ht_Ioo, rfl⟩ ⟨orientUnit b₂ t', ht'_Ioo, hpt⟩
    subst he
    have hu : orientUnit b₁ (δ / 2) = orientUnit b₂ t' :=
      C.edgeMap_injOn_Ioo e₁ ht_Ioo ht'_Ioo hpt.symm
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> simp only [orientUnit_false, orientUnit_true] at hu
      · rfl
      · linarith [ht'.2]
      · linarith [ht'.2]
      · rfl
    subst hb
    rfl
  rw [← hprongs, hsep, hset_eq,
    (Set.ncard_image_iff (C.horizHalfEdgesAt v).finite_toSet).mpr hinj, Set.ncard_coe_finset]

/-- Double-counting horizontal half-edges against vertices and horizontal edges gives
`∑ v ∈ V, 2 P_F(v) = 4 F`. -/
theorem sum_two_mul_prongs_eq_four_mul_numFaces :
    ∑ v ∈ C.vertices, 2 * F.prongs v = 4 * C.numFaces := by
  classical
  let Hhalf : Finset (Fin C.numEdges × Bool) := C.horizEdges ×ˢ (Finset.univ : Finset Bool)
  have hHhalf_card : Hhalf.card = 2 * C.numFaces := by
    rw [Finset.card_product, C.card_horizEdges_eq_numFaces, Finset.card_univ, Fintype.card_bool,
      mul_comm]
  have hfib : Hhalf.card = ∑ v ∈ C.vertices, F.prongs v := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin C.numEdges × Bool ↦ C.edgeMap p.1 (orientUnit p.2 0))
      (t := C.vertices) (fun ⟨e, b⟩ _ ↦ by
        cases b
        · simpa using C.edgeMap_zero_mem e
        · simpa using C.edgeMap_one_mem e)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hfilt : Hhalf.filter (fun p ↦ C.edgeMap p.1 (orientUnit p.2 0) = v) =
        C.horizHalfEdgesAt v := by
      ext ⟨e, b⟩
      simp [Hhalf, horizEdges, horizHalfEdgesAt]
    rw [hfilt, C.card_horizHalfEdgesAt_eq_prongs hv]
  rw [← Finset.mul_sum, ← hfib, hHhalf_card]
  omega

/-- Cellular Euler–Poincaré formula: for every foliated rectangular complex `C` adapted to `F`,
`2 χ(C) = I(F)`. -/
theorem two_mul_eulerChar_eq_eulerPoincareSum :
    2 * C.eulerChar = F.eulerPoincareSum := by
  rw [F.eulerPoincareSum_eq_sum_of_subset C.singularities_subset, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, eulerChar_def]
  have h1 := C.two_mul_numEdges_eq_four_mul_numFaces
  have h2 : 2 * ∑ v ∈ C.vertices, F.prongs v = 4 * C.numFaces := by
    rw [Finset.mul_sum, C.sum_two_mul_prongs_eq_four_mul_numFaces]
  have hprong_nat : ∑ v ∈ C.vertices, F.prongs v = 2 * C.numFaces := by omega
  have hprong : (∑ v ∈ C.vertices, (F.prongs v : ℤ)) = 2 * C.numFaces := by
    rw [← Nat.cast_sum, hprong_nat, Nat.cast_mul, Nat.cast_ofNat]
  omega

/-- For a foliated rectangular complex `C` with Euler characteristic `χ(C) = 2 - 2 g` (as on a
closed orientable surface of genus `g ∈ ℕ`), `I(F) = 4 - 4 g`. -/
theorem eulerPoincareSum_eq_four_sub_four_mul_genus {g : ℕ}
    (hχ : C.eulerChar = 2 - 2 * (g : ℤ)) :
    F.eulerPoincareSum = 4 - 4 * (g : ℤ) := by
  rw [← C.two_mul_eulerChar_eq_eulerPoincareSum, hχ]; ring

/-- If `F` admits an adapted foliated rectangular complex `C` with `χ(C) = 2` (as on the sphere),
then its singular set `Sing(F)` is nonempty. -/
theorem singularities_nonempty_of_eulerChar_eq_two (hχ : C.eulerChar = 2) :
    F.singularities.Nonempty := by
  refine Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_
  have hsum := C.two_mul_eulerChar_eq_eulerPoincareSum
  rw [hχ, F.eulerPoincareSum_of_singularities_eq_empty hemp] at hsum; omega

/-- If `F` admits an adapted foliated rectangular complex `C` with `χ(C) = 2` (as on the sphere)
and every singularity is a `1`-prong spine, then `F` has exactly `4` singularities. -/
theorem card_singularities_eq_four_of_eulerChar_eq_two (hχ : C.eulerChar = 2)
    (hsp : ∀ s ∈ F.singularities, F.prongs s = 1) :
    F.finite_singularities.toFinset.card = 4 := by
  have hsum := C.two_mul_eulerChar_eq_eulerPoincareSum
  rw [hχ, F.eulerPoincareSum_def, Finset.sum_congr (g := fun _ ↦ (1 : ℤ)) rfl fun s hs ↦ by
    simp [hsp s (F.finite_singularities.mem_toFinset.mp hs)]] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum; omega

/-- If `F` admits an adapted foliated rectangular complex `C` with `χ(C) = 0` (as on the torus)
and has no `1`-prong singularities, then `F` is nonsingular (`Sing(F) = ∅`). -/
theorem singularities_eq_empty_of_eulerChar_eq_zero (hχ : C.eulerChar = 0)
    (hno : ∀ s ∈ F.singularities, F.prongs s ≠ 1) :
    F.singularities = ∅ := by
  classical
  by_contra hne
  obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hs₀_fin := F.finite_singularities.mem_toFinset.mpr hs₀
  have hsum := C.two_mul_eulerChar_eq_eulerPoincareSum
  rw [hχ, F.eulerPoincareSum_def, ← Finset.add_sum_erase _ _ hs₀_fin] at hsum
  have hneg : 2 - (F.prongs s₀ : ℤ) < 0 := by
    have h3 := (F.prongs_of_mem hs₀).resolve_left (hno s₀ hs₀); omega
  have hrest : ∑ s ∈ F.finite_singularities.toFinset.erase s₀, (2 - (F.prongs s : ℤ)) ≤ 0 :=
    Finset.sum_nonpos fun s hs ↦ by
      have hm := F.finite_singularities.mem_toFinset.mp (Finset.mem_of_mem_erase hs)
      have h3 := (F.prongs_of_mem hm).resolve_left (hno s hm); omega
  omega

/-- If `F` admits an adapted foliated rectangular complex `C` with `χ(C) = 2 - 2 g` for `g ≥ 2`
(as on a closed orientable surface of genus `g`), then `F` has at least one singularity with
`P_F(s) ≥ 3`. -/
theorem exists_three_le_prongs_of_two_le_genus {g : ℕ} (hg : 2 ≤ g)
    (hχ : C.eulerChar = 2 - 2 * (g : ℤ)) :
    ∃ s ∈ F.singularities, 3 ≤ F.prongs s := by
  by_contra! hall
  have hnonneg : 0 ≤ F.eulerPoincareSum := by
    rw [F.eulerPoincareSum_def]
    exact Finset.sum_nonneg fun s hs ↦ by
      have hm := F.finite_singularities.mem_toFinset.mp hs
      have h1 := (F.prongs_of_mem hm).resolve_right (not_le.mpr (hall s hm)); omega
  have hsum := C.eulerPoincareSum_eq_four_sub_four_mul_genus hχ
  omega

/-- Pushforward of a foliated rectangular complex `C` adapted to `F` along a homeomorphism
`h : S ≃ₜ S'`. -/
def map {S' : Type*} [TopologicalSpace S'] (C : FoliatedRectComplex F) (h : S ≃ₜ S') :
    FoliatedRectComplex (F.map h) where
  vertices := C.vertices.map h.toEmbedding
  vertices_nonempty := C.vertices_nonempty.map
  singularities_subset := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, C.singularities_subset hx, rfl⟩)
  numEdges := C.numEdges
  isHoriz := C.isHoriz
  edgeMap e := h ∘ C.edgeMap e
  edgeMap_continuousOn e := h.continuous.comp_continuousOn (C.edgeMap_continuousOn e)
  edgeMap_injOn_Ioo e := h.injective.comp_injOn (C.edgeMap_injOn_Ioo e)
  edgeMap_zero_mem e := Finset.mem_map.mpr ⟨C.edgeMap e 0, C.edgeMap_zero_mem e, rfl⟩
  edgeMap_one_mem e := Finset.mem_map.mpr ⟨C.edgeMap e 1, C.edgeMap_one_mem e, rfl⟩
  edgeMap_Ioo_disjoint_vertices e := by
    rw [Set.image_comp, Finset.coe_map]
    change Disjoint (h '' _) (h '' _)
    rw [Set.disjoint_image_iff h.injective]
    exact C.edgeMap_Ioo_disjoint_vertices e
  edgeMap_Ioo_pairwiseDisjoint _ _ hne := by
    dsimp only
    rw [Set.image_comp, Set.image_comp, Set.disjoint_image_iff h.injective]
    exact C.edgeMap_Ioo_pairwiseDisjoint hne
  numFaces := C.numFaces
  numFaces_pos := C.numFaces_pos
  faceMap f := h ∘ C.faceMap f
  faceMap_continuousOn f := h.continuous.comp_continuousOn (C.faceMap_continuousOn f)
  faceMap_injOn_Ioo f := h.injective.comp_injOn (C.faceMap_injOn_Ioo f)
  faceMap_Ioo_pairwiseDisjoint _ _ hne := by
    dsimp only
    rw [Set.image_comp, Set.image_comp, Set.disjoint_image_iff h.injective]
    exact C.faceMap_Ioo_pairwiseDisjoint hne
  faceMap_Ioo_disjoint_edges f e := by
    rw [Set.image_comp, Set.image_comp, Set.disjoint_image_iff h.injective]
    exact C.faceMap_Ioo_disjoint_edges f e
  cover := by
    have hcov : (⋃ f : Fin C.numFaces, (h ∘ C.faceMap f) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) =
        h '' (⋃ f : Fin C.numFaces, C.faceMap f '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) := by
      rw [Set.image_iUnion]
      exact Set.iUnion_congr fun f ↦ Set.image_comp h (C.faceMap f) _
    rw [hcov, C.cover, Set.image_univ, h.surjective.range_eq]
  sideEdge := C.sideEdge
  sideRev := C.sideRev
  faceMap_side f s t ht := congr_arg h (C.faceMap_side f s t ht)
  isHoriz_sideEdge := C.isHoriz_sideEdge
  card_incident_sides := C.card_incident_sides
  faceMap_horiz_mem_leaf f y hy x hx := by
    simp only [Function.comp_apply, SingularFoliation.map_leaf, h.symm_apply_apply]
    exact ⟨C.faceMap f (x, y), C.faceMap_horiz_mem_leaf f y hy x hx, rfl⟩
  faceMap_vert_isTransverseArc f x hx a b ha hab hb :=
    (C.faceMap_vert_isTransverseArc f x hx a b ha hab hb).map h
  local_separatrices w hw := by
    rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    obtain ⟨U, hU, hvU, hcard, δ, hδ0, hδ1, hsep⟩ := C.local_separatrices v hv
    refine ⟨h '' U, h.isOpenMap U hU, ⟨v, hvU, rfl⟩, ?_, δ, hδ0, hδ1, ?_⟩
    · change ((F.map h).plaqueSeparatrices (h '' U) (h v)).ncard = (F.map h).prongs (h v)
      simp [F.ncard_plaqueSeparatrices_map h U v, hcard]
    · change (F.map h).plaqueSeparatrices (h '' U) (h v) = _
      rw [F.plaqueSeparatrices_map h U v, hsep, Set.image_image]
      ext D
      simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Equiv.coe_toEmbedding,
        Homeomorph.coe_toEquiv, h.injective.eq_iff]
      simp_rw [Set.image_image]

/-- Pushing a foliated rectangular complex forward along a homeomorphism preserves `numFaces`. -/
@[simp, grind =] theorem map_numFaces {S' : Type*} [TopologicalSpace S']
    (C : FoliatedRectComplex F) (h : S ≃ₜ S') :
    (C.map h).numFaces = C.numFaces := rfl

/-- Pushing a foliated rectangular complex forward along a homeomorphism preserves `eulerChar`. -/
@[simp, grind =] theorem map_eulerChar {S' : Type*} [TopologicalSpace S']
    (C : FoliatedRectComplex F) (h : S ≃ₜ S') :
    (C.map h).eulerChar = C.eulerChar := by
  simp [eulerChar_def, map]

end FoliatedRectComplex
end FoliatedRectComplex

section NonVacuity

private def discreteLineFoliation (a b : ℝ) : SingularFoliation (ℝ × ℝ) where
  leaf p := {q : ℝ × ℝ | a * (q.1 - p.1) + b * (q.2 - p.2) = 0}
  singularities := ∅
  prongs _ := 2
  mem_leaf_self _ := by simp
  leaf_eq_of_mem {_ _} hy := Set.ext fun _ ↦
    ⟨fun h ↦ by dsimp at h hy ⊢; linarith, fun h ↦ by dsimp at h hy ⊢; linarith⟩
  isPathConnected_leaf p := ⟨p, by simp, fun {q} (hq : a * (q.1 - p.1) + b * (q.2 - p.2) = 0) ↦
    ⟨{ toFun := fun t ↦ (p.1 + (t : ℝ) * (q.1 - p.1), p.2 + (t : ℝ) * (q.2 - p.2))
       continuous_toFun := (continuous_const.add (continuous_subtype_val.mul
         continuous_const)).prodMk (continuous_const.add (continuous_subtype_val.mul
           continuous_const))
       source' := by simp
       target' := by simp }, fun t ↦ by
      dsimp; calc a * (p.1 + (t : ℝ) * (q.1 - p.1) - p.1) + b * (p.2 + (t : ℝ) * (q.2 - p.2) - p.2)
          = (t : ℝ) * (a * (q.1 - p.1) + b * (q.2 - p.2)) := by ring
        _ = 0 := by rw [hq, mul_zero]⟩⟩
  finite_singularities := Set.finite_empty
  prongs_of_notMem _ := rfl
  prongs_of_mem hs := False.elim hs

/-- `SingularFoliation (ℝ × ℝ)` is nontrivial because distinct line slopes produce distinct leaves
through `(0, 0)`. -/
scoped instance instNontrivialSingularFoliationRealProd :
    Nontrivial (SingularFoliation (ℝ × ℝ)) := by
  refine ⟨discreteLineFoliation 0 1, discreteLineFoliation 1 0, fun h ↦ ?_⟩
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ (discreteLineFoliation 0 1).leaf (0, 0) := by
    simp [discreteLineFoliation]
  rw [h] at hmem
  norm_num [discreteLineFoliation] at hmem

/-- Positive and negative witnesses for `IsTopologicalArc` on `ℝ`. -/
theorem exists_and_exists_not_isTopologicalArc_real :
    (∃ γ : ℝ → ℝ, IsTopologicalArc γ (γ '' Set.Icc 0 1)) ∧
      ∃ γ : ℝ → ℝ, ¬ IsTopologicalArc γ (γ '' Set.Icc 0 1) :=
  ⟨⟨id, continuousOn_id, Function.injective_id.injOn, rfl⟩,
    ⟨fun _ ↦ 0, fun h ↦ h.apply_zero_ne_apply_one rfl⟩⟩

end NonVacuity

end Dynamics
