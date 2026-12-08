module

public import PaperLib.Dynamics.Surface.SingularFoliation
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Planar Models and Closed-Surface Foliated Rectangle Complexes

This module constructs concrete singular foliations accompanying
`PaperLib.Dynamics.Surface.SingularFoliation`:

1. `Dynamics.planarHorizontalFoliation` / `Dynamics.planarVerticalFoliation`: regular coordinate
   foliations on `ℝ × ℝ` (`Sing = ∅`, `P ≡ 2`, `I = 0`, `2` global separatrices), intertwined by
   `Homeomorph.prodComm ℝ ℝ`.
2. `Dynamics.planarOneProngFoliation`: planar `1`-prong spine (`φ(x, y) = √(x² + y²) - x`,
   `Sing = {(0, 0)}`, `P(0, 0) = 1`, `I = 1`, `1` global and local separatrix).
3. `Dynamics.planarFourProngFoliation`: planar `4`-prong saddle (`x y = const`, `Sing = {(0, 0)}`,
   `P(0, 0) = 4`, `I = -2`, `4` global and local separatrices).
4. Transverse/leaf-isotopy witnesses and genuine compact closed-surface realizations of
   `Dynamics.FoliatedRectComplex` on the flat torus (`torusSurface`, `torusHorizontalFoliation`,
   `instNontrivialFoliatedRectComplexTorus`, `χ = 0`), pillowcase sphere (`χ = 2`), and L-shaped
   genus-`2` surface (`χ = -2`, `exists_foliatedRectComplex_sphere_torus_genusTwo`).
-/

public section

namespace Dynamics

section ClopenPartitionHelpers

private lemma isPathConnected_Ioi_zero : IsPathConnected (Set.Ioi (0 : ℝ)) :=
  ⟨1, zero_lt_one, fun {x} hx ↦ ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) + (t : ℝ) * x,
    (continuous_const.sub continuous_subtype_val).add
      (continuous_subtype_val.mul continuous_const)⟩, by simp, by simp⟩, fun t ↦ by
    change 0 < (1 - (t : ℝ)) + (t : ℝ) * x
    rcases eq_or_lt_of_le t.2.1 with h | h <;> nlinarith [t.2.2, show (0 : ℝ) < x from hx]⟩⟩

private lemma components_eq_range_of_clopen_partition {S ι : Type*} [TopologicalSpace S]
    {X : Set S} {C V : ι → Set S}
    (hunion : X = ⋃ i : ι, C i) (hne : ∀ i : ι, (C i).Nonempty)
    (hpre : ∀ i : ι, IsPreconnected (C i)) (hopen : ∀ i : ι, IsOpen (V i))
    (hinter : ∀ i : ι, X ∩ V i = C i) (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j)) :
    {D : Set S | ∃ y ∈ X, D = connectedComponentIn X y} = Set.range C := by
  classical
  have hcomp : ∀ i : ι, ∀ y ∈ C i, connectedComponentIn X y = C i := fun i y hy ↦ by
    refine Set.Subset.antisymm (fun z hz ↦ by_contra fun hzC ↦ ?_)
      ((hpre i).subset_connectedComponentIn hy (hinter i ▸ Set.inter_subset_left))
    let W : Set S := ⋃ j ∈ ({i}ᶜ : Set ι), V j
    rcases Set.mem_iUnion.mp (hunion ▸ connectedComponentIn_subset X y hz) with ⟨j₀, hzj₀⟩
    have hj₀ : j₀ ≠ i := fun heq ↦ hzC (heq ▸ hzj₀)
    have hcover : connectedComponentIn X y ⊆ V i ∪ W := fun w hw ↦ by
      rcases Set.mem_iUnion.mp (hunion ▸ connectedComponentIn_subset X y hw) with ⟨j, hwj⟩
      exact if hij : j = i then Or.inl (hinter i ▸ hij ▸ hwj).2
        else Or.inr (Set.mem_biUnion hij (hinter j ▸ hwj).2)
    rcases isPreconnected_connectedComponentIn (V i) W (hopen i) (isOpen_biUnion fun j _ ↦ hopen j)
      hcover ⟨y, mem_connectedComponentIn (hinter i ▸ hy).1, (hinter i ▸ hy).2⟩
      ⟨z, hz, Set.mem_biUnion hj₀ (hinter j₀ ▸ hzj₀).2⟩ with ⟨w, hwcc, hwVi, hwW⟩
    rcases Set.mem_iUnion₂.mp hwW with ⟨j, hj, hwVj⟩
    have hwX : w ∈ X := connectedComponentIn_subset X y hwcc
    have hd : Disjoint (C i) (C j) := hdisj (Ne.symm hj)
    rw [← hinter i, ← hinter j] at hd; exact Set.disjoint_left.mp hd ⟨hwX, hwVi⟩ ⟨hwX, hwVj⟩
  ext D; simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨y, hyX, hD⟩ ↦ let ⟨i, hyi⟩ := Set.mem_iUnion.mp (hunion ▸ hyX)
      ⟨i, (hcomp i y hyi).symm.trans hD.symm⟩,
    fun ⟨i, hD⟩ ↦ let ⟨y, hyi⟩ := hne i
      ⟨y, (hinter i ▸ hyi).1, hD.symm.trans (hcomp i y hyi).symm⟩⟩

private lemma ncard_components_of_clopen_partition {S : Type*} [TopologicalSpace S]
    {X : Set S} {k : ℕ} {C V : Fin k → Set S}
    (hunion : X = ⋃ i : Fin k, C i) (hne : ∀ i : Fin k, (C i).Nonempty)
    (hpre : ∀ i : Fin k, IsPreconnected (C i)) (hopen : ∀ i : Fin k, IsOpen (V i))
    (hinter : ∀ i : Fin k, X ∩ V i = C i) (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j)) :
    {D : Set S | ∃ y ∈ X, D = connectedComponentIn X y}.ncard = k := by
  have hset := components_eq_range_of_clopen_partition hunion hne hpre hopen hinter hdisj
  have hinj : Function.Injective C := fun i j hij ↦ by_contra fun hne_ij ↦
    let ⟨y, hyi⟩ := hne i; Set.disjoint_left.mp (hdisj hne_ij) hyi (hij ▸ hyi)
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma ncard_components_of_isPreconnected {S : Type*} [TopologicalSpace S] {X : Set S}
    (hne : X.Nonempty) (hpre : IsPreconnected X) :
    {D : Set S | ∃ y ∈ X, D = connectedComponentIn X y}.ncard = 1 :=
  ncard_components_of_clopen_partition (k := 1) (C := fun _ ↦ X) (V := fun _ ↦ Set.univ)
    (Set.iUnion_const X).symm (fun _ ↦ hne) (fun _ ↦ hpre) (fun _ ↦ isOpen_univ)
    (fun _ ↦ Set.inter_univ _) fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))

/-- If a subset `P` of a topological space admits a continuous coordinate projection `π : S → ℝ`
with a continuous section `ι : ℝ → S` on `I ⊆ ℝ` forming a mutual inverse between `I` and `P`, and
puncturing `I` at `π x` (`x ∈ P`) leaves two nonempty preconnected sides `I ∩ (-∞, π x)` and
`I ∩ (π x, ∞)`, then `P \ {x}` has exactly two connected components. -/
theorem ncard_punctured_eq_two_of_retraction {S : Type*} [TopologicalSpace S]
    {P : Set S} {I : Set ℝ} {π : S → ℝ} {ι : ℝ → S} {x : S}
    (hπ : Continuous π) (hι : ContinuousOn ι I) (hιP : ∀ t ∈ I, ι t ∈ P) (hπI : ∀ p ∈ P, π p ∈ I)
    (hleft : ∀ t ∈ I, π (ι t) = t) (hright : ∀ p ∈ P, ι (π p) = p)
    (hpreL : IsPreconnected (I ∩ Set.Iio (π x))) (hpreR : IsPreconnected (I ∩ Set.Ioi (π x)))
    (hneL : (I ∩ Set.Iio (π x)).Nonempty) (hneR : (I ∩ Set.Ioi (π x)).Nonempty) (hx : x ∈ P) :
    {D : Set S | ∃ y ∈ P \ {x}, D = connectedComponentIn (P \ {x}) y}.ncard = 2 := by
  let C : Fin 2 → Set S := fun i ↦ if i.1 = 0 then {p ∈ P | π p < π x} else {p ∈ P | π x < π p}
  let V : Fin 2 → Set S := fun i ↦ if i.1 = 0 then {p | π p < π x} else {p | π x < π p}
  have himgL : ι '' (I ∩ Set.Iio (π x)) = C 0 := Set.ext fun p ↦
    ⟨fun ⟨t, ⟨htI, htx⟩, htp⟩ ↦ ⟨htp ▸ hιP t htI, htp ▸ (hleft t htI).symm ▸ htx⟩,
      fun ⟨hpP, hpx⟩ ↦ ⟨π p, ⟨hπI p hpP, hpx⟩, hright p hpP⟩⟩
  have himgR : ι '' (I ∩ Set.Ioi (π x)) = C 1 := Set.ext fun p ↦
    ⟨fun ⟨t, ⟨htI, htx⟩, htp⟩ ↦ ⟨htp ▸ hιP t htI, htp ▸ (hleft t htI).symm ▸ htx⟩,
      fun ⟨hpP, hpx⟩ ↦ ⟨π p, ⟨hπI p hpP, hpx⟩, hright p hpP⟩⟩
  refine ncard_components_of_clopen_partition (C := C) (V := V) ?_
    (Fin.forall_fin_two.mpr ⟨himgL ▸ hneL.image ι, himgR ▸ hneR.image ι⟩)
    (Fin.forall_fin_two.mpr ⟨himgL ▸ hpreL.image ι (hι.mono Set.inter_subset_left),
      himgR ▸ hpreR.image ι (hι.mono Set.inter_subset_left)⟩)
    (Fin.forall_fin_two.mpr ⟨isOpen_lt hπ continuous_const, isOpen_lt continuous_const hπ⟩)
    (Fin.forall_fin_two.mpr ⟨Set.ext fun p ↦ ⟨fun ⟨⟨hpP, _⟩, h⟩ ↦ ⟨hpP, h⟩,
        fun ⟨hpP, h⟩ ↦ ⟨⟨hpP, fun heq ↦ h.ne (congr_arg π heq)⟩, h⟩⟩,
      Set.ext fun p ↦ ⟨fun ⟨⟨hpP, _⟩, h⟩ ↦ ⟨hpP, h⟩,
        fun ⟨hpP, h⟩ ↦ ⟨⟨hpP, fun heq ↦ h.ne' (congr_arg π heq)⟩, h⟩⟩⟩)
    (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ (h rfl).elim,
        fun _ ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (lt_trans h₁.2 h₂.2).false.elim⟩,
      Fin.forall_fin_two.mpr ⟨fun _ ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
          (lt_trans h₁.2 h₂.2).false.elim, fun h ↦ (h rfl).elim⟩⟩)
  ext p; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion, Fin.exists_fin_two, C]
  exact ⟨fun ⟨hpP, hne⟩ ↦ (lt_or_gt_of_ne fun heq ↦ hne
      ((hright p hpP).symm.trans ((congr_arg ι heq).trans (hright x hx)))).imp
      (fun h ↦ ⟨hpP, h⟩) fun h ↦ ⟨hpP, h⟩,
    fun h ↦ h.elim (fun ⟨hpP, h⟩ ↦ ⟨hpP, fun heq ↦ h.ne (congr_arg π heq)⟩)
      fun ⟨hpP, h⟩ ↦ ⟨hpP, fun heq ↦ h.ne' (congr_arg π heq)⟩⟩

end ClopenPartitionHelpers

section PlanarCoordinateModels

/-- Standard nonsingular horizontal coordinate foliation on `ℝ × ℝ` with leaves `{q | q.2 = p.2}`,
empty singular set, and constant prong multiplicity `2`. -/
@[expose]
def planarHorizontalFoliation : SingularFoliation (ℝ × ℝ) where
  leaf p := {q : ℝ × ℝ | q.2 = p.2}
  singularities := ∅
  prongs _ := 2
  mem_leaf_self _ := rfl
  leaf_eq_of_mem {_ _} hy := Set.ext fun _ ↦ ⟨fun h ↦ h.trans hy, fun h ↦ h.trans hy.symm⟩
  isPathConnected_leaf p :=
    (Set.ext fun ⟨a, _⟩ ↦ ⟨fun ⟨_, _, h⟩ ↦ (Prod.ext_iff.mp h).2.symm,
      fun hb ↦ ⟨a, trivial, Prod.ext rfl hb.symm⟩⟩ :
      (fun t : ℝ ↦ (t, p.2)) '' Set.univ = {q : ℝ × ℝ | q.2 = p.2}) ▸
    isPathConnected_univ.image (Continuous.prodMk_left p.2)
  finite_singularities := Set.finite_empty
  prongs_of_notMem _ := rfl
  prongs_of_mem hs := False.elim hs

/-- The leaf of `planarHorizontalFoliation` through `p` is the horizontal line `{q | q.2 = p.2}`.
-/
@[simp, grind =]
theorem planarHorizontalFoliation_leaf (p : ℝ × ℝ) :
    planarHorizontalFoliation.leaf p = {q : ℝ × ℝ | q.2 = p.2} := rfl

/-- `planarHorizontalFoliation` has empty singular set. -/
@[simp, grind =]
theorem planarHorizontalFoliation_singularities :
    planarHorizontalFoliation.singularities = ∅ := rfl

/-- Every point of `ℝ × ℝ` has prong multiplicity `2` in `planarHorizontalFoliation`. -/
@[simp, grind =]
theorem planarHorizontalFoliation_prongs (p : ℝ × ℝ) :
    planarHorizontalFoliation.prongs p = 2 := rfl

/-- The Euler–Poincaré singular index sum of `planarHorizontalFoliation` is `0`. -/
@[simp, grind =]
theorem eulerPoincareSum_planarHorizontalFoliation :
    planarHorizontalFoliation.eulerPoincareSum = 0 :=
  planarHorizontalFoliation.eulerPoincareSum_of_singularities_eq_empty rfl

/-- Every point of `ℝ × ℝ` has `2` global plaque separatrices in `planarHorizontalFoliation`. -/
theorem ncard_plaqueSeparatrices_planarHorizontalFoliation (p : ℝ × ℝ) :
    (planarHorizontalFoliation.plaqueSeparatrices Set.univ p).ncard = 2 := by
  rw [planarHorizontalFoliation.plaqueSeparatrices_def,
    planarHorizontalFoliation.plaqueComponent_univ]
  exact ncard_punctured_eq_two_of_retraction (I := Set.univ) continuous_fst
    (Continuous.prodMk_left p.2).continuousOn (fun _ _ ↦ rfl) (fun _ _ ↦ trivial)
    (fun _ _ ↦ rfl) (fun _ hq ↦ Prod.ext rfl hq.symm)
    (Set.univ_inter _ ▸ isPreconnected_Iio) (Set.univ_inter _ ▸ isPreconnected_Ioi)
    ⟨p.1 - 1, trivial, Set.mem_Iio.mpr (by linarith)⟩
    ⟨p.1 + 1, trivial, Set.mem_Ioi.mpr (by linarith)⟩ rfl

/-- Standard nonsingular vertical coordinate foliation on `ℝ × ℝ` with leaves `{q | q.1 = p.1}`,
empty singular set, and constant prong multiplicity `2`. -/
@[expose]
def planarVerticalFoliation : SingularFoliation (ℝ × ℝ) where
  leaf p := {q : ℝ × ℝ | q.1 = p.1}
  singularities := ∅
  prongs _ := 2
  mem_leaf_self _ := rfl
  leaf_eq_of_mem {_ _} hy := Set.ext fun _ ↦ ⟨fun h ↦ h.trans hy, fun h ↦ h.trans hy.symm⟩
  isPathConnected_leaf p :=
    (Set.ext fun ⟨_, b⟩ ↦ ⟨fun ⟨_, _, h⟩ ↦ (Prod.ext_iff.mp h).1.symm,
      fun ha ↦ ⟨b, trivial, Prod.ext ha.symm rfl⟩⟩ :
      (fun t : ℝ ↦ (p.1, t)) '' Set.univ = {q : ℝ × ℝ | q.1 = p.1}) ▸
    isPathConnected_univ.image (Continuous.prodMk_right p.1)
  finite_singularities := Set.finite_empty
  prongs_of_notMem _ := rfl
  prongs_of_mem hs := False.elim hs

/-- The leaf of `planarVerticalFoliation` through `p` is the vertical line `{q | q.1 = p.1}`. -/
@[simp, grind =]
theorem planarVerticalFoliation_leaf (p : ℝ × ℝ) :
    planarVerticalFoliation.leaf p = {q : ℝ × ℝ | q.1 = p.1} := rfl

/-- `planarVerticalFoliation` has empty singular set. -/
@[simp, grind =]
theorem planarVerticalFoliation_singularities :
    planarVerticalFoliation.singularities = ∅ := rfl

/-- Every point of `ℝ × ℝ` has prong multiplicity `2` in `planarVerticalFoliation`. -/
@[simp, grind =]
theorem planarVerticalFoliation_prongs (p : ℝ × ℝ) :
    planarVerticalFoliation.prongs p = 2 := rfl

/-- The Euler–Poincaré singular index sum of `planarVerticalFoliation` is `0`. -/
@[simp, grind =]
theorem eulerPoincareSum_planarVerticalFoliation :
    planarVerticalFoliation.eulerPoincareSum = 0 :=
  planarVerticalFoliation.eulerPoincareSum_of_singularities_eq_empty rfl

/-- Coordinate swap `(x, y) ↦ (y, x)` pushes `planarHorizontalFoliation` forward to
`planarVerticalFoliation`. -/
theorem map_prodComm_planarHorizontalFoliation :
    planarHorizontalFoliation.map (Homeomorph.prodComm ℝ ℝ) = planarVerticalFoliation := by
  refine SingularFoliation.ext_of_leaf_prongs (fun ⟨x, y⟩ ↦ Set.ext fun ⟨a, b⟩ ↦ ?_) fun _ ↦ rfl
  simp only [SingularFoliation.map_leaf, Homeomorph.prodComm_symm, Homeomorph.coe_prodComm,
    Prod.swap_prod_mk, planarHorizontalFoliation_leaf, planarVerticalFoliation_leaf,
    Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  exact ⟨fun ⟨u, v, hv, heq⟩ ↦ (Prod.mk.inj heq).1.symm.trans hv, fun ha ↦ ⟨b, a, ha, rfl⟩⟩

/-- Every point of `ℝ × ℝ` has `2` global plaque separatrices in `planarVerticalFoliation`. -/
theorem ncard_plaqueSeparatrices_planarVerticalFoliation (p : ℝ × ℝ) :
    (planarVerticalFoliation.plaqueSeparatrices Set.univ p).ncard = 2 := by
  have hswap := planarHorizontalFoliation.ncard_plaqueSeparatrices_map
    (Homeomorph.prodComm ℝ ℝ) Set.univ p.swap
  rw [map_prodComm_planarHorizontalFoliation, Set.image_univ,
    (Homeomorph.prodComm ℝ ℝ).surjective.range_eq,
    show (Homeomorph.prodComm ℝ ℝ) p.swap = p from Prod.swap_swap p] at hswap
  exact hswap.trans (ncard_plaqueSeparatrices_planarHorizontalFoliation p.swap)

end PlanarCoordinateModels

section PlanarOneProngSpine

/-- Spine level-set potential `φ(x, y) := √(x² + y²) - x` on `ℝ × ℝ`. -/
@[expose]
noncomputable def planarSpinePotential (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.1

/-- Definitional equation for `planarSpinePotential`. -/
theorem planarSpinePotential_def (p : ℝ × ℝ) :
    planarSpinePotential p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.1 := rfl

/-- The spine potential vanishes at the origin `(0, 0)`. -/
@[simp, grind =]
theorem planarSpinePotential_zero : planarSpinePotential (0, 0) = 0 := by
  simp [planarSpinePotential_def]

/-- The spine potential `φ(x, y) = √(x² + y²) - x` is nonnegative everywhere on `ℝ × ℝ`. -/
theorem planarSpinePotential_nonneg (p : ℝ × ℝ) : 0 ≤ planarSpinePotential p := by
  rw [planarSpinePotential_def]
  have hle : p.1 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
    (le_abs_self p.1).trans (Real.sqrt_sq_eq_abs p.1 ▸ Real.sqrt_le_sqrt (by nlinarith))
  linarith

private lemma planarSpinePotential_eq_zero_iff {p : ℝ × ℝ} :
    planarSpinePotential p = 0 ↔ 0 ≤ p.1 ∧ p.2 = 0 := by
  rw [planarSpinePotential_def, sub_eq_zero]
  refine ⟨fun h ↦ ⟨h ▸ Real.sqrt_nonneg _, sq_eq_zero_iff.mp ?_⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hy, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hx]⟩
  linarith [(Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)).symm.trans (by rw [h])]

private lemma planarSpinePotential_level_of_pos {p₀ p : ℝ × ℝ}
    (hc : 0 < planarSpinePotential p₀) :
    planarSpinePotential p = planarSpinePotential p₀ ↔
      p.1 = (p.2 ^ 2 - planarSpinePotential p₀ ^ 2) / (2 * planarSpinePotential p₀) := by
  set c := planarSpinePotential p₀
  have hc2 : 2 * c ≠ 0 := by positivity
  rw [planarSpinePotential_def, sub_eq_iff_eq_add]
  refine ⟨fun h ↦ (eq_div_iff hc2).mpr ?_, fun h ↦ ?_⟩
  · linarith [(Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)).symm.trans (by rw [h])]
  · have hsq : p.1 ^ 2 + p.2 ^ 2 = (c + p.1) ^ 2 := by rw [h]; field_simp; ring
    have hpos : 0 ≤ c + p.1 := by
      have hsum : c + (p.2 ^ 2 - c ^ 2) / (2 * c) = (p.2 ^ 2 + c ^ 2) / (2 * c) := by
        field_simp; ring
      rw [h]; linarith [div_pos (by positivity : 0 < p.2 ^ 2 + c ^ 2) (by positivity : 0 < 2 * c)]
    rw [hsq, Real.sqrt_sq hpos]

/-- Planar `1`-prong spine singular foliation on `ℝ × ℝ` whose leaves are the level sets of
`φ(x, y) = √(x² + y²) - x`, with singular set `{(0, 0)}` and prong count `1` at `(0, 0)`. -/
@[expose]
noncomputable def planarOneProngFoliation : SingularFoliation (ℝ × ℝ) where
  leaf p := {q : ℝ × ℝ | planarSpinePotential q = planarSpinePotential p}
  singularities := {(0, 0)}
  prongs p := by classical exact if p = (0, 0) then 1 else 2
  mem_leaf_self _ := rfl
  leaf_eq_of_mem {_ _} hy := Set.ext fun _ ↦ ⟨fun h ↦ h.trans hy, fun h ↦ h.trans hy.symm⟩
  isPathConnected_leaf p := by
    rcases eq_or_lt_of_le (planarSpinePotential_nonneg p) with hc | hc
    · have hl : {q : ℝ × ℝ | planarSpinePotential q = planarSpinePotential p} =
          (fun t : ℝ ↦ (t ^ 2, (0 : ℝ))) '' Set.univ := by
        ext ⟨a, b⟩
        simp only [Set.mem_ofPred_eq, ← hc, planarSpinePotential_eq_zero_iff, Set.mem_image,
          Set.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ⟨ha, hb⟩ ↦ ⟨Real.sqrt a, Real.sq_sqrt ha, hb.symm⟩,
          fun ⟨t, ha, hb⟩ ↦ ⟨ha ▸ sq_nonneg t, hb.symm⟩⟩
      exact hl ▸ isPathConnected_univ.image ((continuous_pow 2).prodMk continuous_const)
    · have hl : {q : ℝ × ℝ | planarSpinePotential q = planarSpinePotential p} =
          (fun y : ℝ ↦ ((y ^ 2 - planarSpinePotential p ^ 2) /
            (2 * planarSpinePotential p), y)) '' Set.univ := by
        ext ⟨a, b⟩; rw [Set.mem_ofPred_eq, planarSpinePotential_level_of_pos hc]
        simp only [Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ha ↦ ⟨b, ha.symm, rfl⟩, fun ⟨_, ha, hb⟩ ↦ hb ▸ ha.symm⟩
      exact hl ▸ isPathConnected_univ.image ((((continuous_pow 2).sub continuous_const).div_const
        (2 * planarSpinePotential p)).prodMk continuous_id)
  finite_singularities := Set.finite_singleton (0, 0)
  prongs_of_notMem {p} hp := by
    classical exact ite_eq_right_iff.mpr fun h ↦ False.elim (hp (Set.mem_singleton_iff.mpr h))
  prongs_of_mem {p} hp := by
    classical
    exact Or.inl (ite_eq_left_iff.mpr fun h ↦ False.elim (h (Set.mem_singleton_iff.mp hp)))

/-- Leaves of `planarOneProngFoliation` are level sets of `planarSpinePotential`. -/
@[simp, grind =]
theorem planarOneProngFoliation_leaf (p : ℝ × ℝ) :
    planarOneProngFoliation.leaf p =
      {q : ℝ × ℝ | planarSpinePotential q = planarSpinePotential p} := rfl

/-- The singular set of `planarOneProngFoliation` is `{(0, 0)}`. -/
@[simp, grind =]
theorem planarOneProngFoliation_singularities :
    planarOneProngFoliation.singularities = {(0, 0)} := rfl

/-- The origin `(0, 0)` has prong count `1` in `planarOneProngFoliation`. -/
@[simp, grind =]
theorem planarOneProngFoliation_prongs_zero : planarOneProngFoliation.prongs (0, 0) = 1 := by
  classical simp [planarOneProngFoliation]

/-- Every regular point `p ≠ (0, 0)` of `planarOneProngFoliation` has prong count `2`. -/
theorem planarOneProngFoliation_prongs_of_ne {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    planarOneProngFoliation.prongs p = 2 := by
  classical simp [planarOneProngFoliation, hp]

/-- The Euler–Poincaré singular index sum of `planarOneProngFoliation` is `1`. -/
@[simp, grind =]
theorem eulerPoincareSum_planarOneProngFoliation :
    planarOneProngFoliation.eulerPoincareSum = 1 := by
  rw [planarOneProngFoliation.eulerPoincareSum_of_singularities_eq_singleton
    planarOneProngFoliation_singularities, planarOneProngFoliation_prongs_zero]; norm_num

/-- At `(0, 0)`, `planarOneProngFoliation` has `1` global plaque separatrix. -/
theorem ncard_plaqueSeparatrices_planarOneProngFoliation_zero :
    (planarOneProngFoliation.plaqueSeparatrices Set.univ (0, 0)).ncard = 1 := by
  rw [planarOneProngFoliation.plaqueSeparatrices_def, planarOneProngFoliation.plaqueComponent_univ]
  have hX : planarOneProngFoliation.leaf (0, 0) \ {(0, 0)} =
      (fun t : ℝ ↦ (t, (0 : ℝ))) '' Set.Ioi 0 := Set.ext fun ⟨a, b⟩ ↦ by
    simp only [Set.mem_sdiff, planarOneProngFoliation_leaf, planarSpinePotential_zero,
      Set.mem_ofPred_eq, planarSpinePotential_eq_zero_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      not_and, Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨⟨ha, hb⟩, hne⟩ ↦ ⟨a, lt_of_le_of_ne ha fun h0 ↦ hne h0.symm hb, rfl, hb.symm⟩,
      fun ⟨t, ht, h1, h2⟩ ↦ by subst h1 h2; exact ⟨⟨ht.le, rfl⟩, fun h0 _ ↦ ht.ne' h0⟩⟩
  rw [hX]
  exact ncard_components_of_isPreconnected ⟨(1, 0), 1, zero_lt_one, rfl⟩
    (isPreconnected_Ioi.image _ (Continuous.prodMk_left 0).continuousOn)

/-- On every open square `(-r, r) × (-r, r)` (`r > 0`) around `(0, 0)`, `planarOneProngFoliation`
realizes its prong count `P(0, 0) = 1` locally via `1` plaque separatrix. -/
theorem planarOneProngFoliation_local_prongs_zero {r : ℝ} (hr : 0 < r) :
    (planarOneProngFoliation.plaqueSeparatrices
      (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r) (0, 0)).ncard =
      planarOneProngFoliation.prongs (0, 0) := by
  rw [planarOneProngFoliation_prongs_zero, planarOneProngFoliation.plaqueSeparatrices_def,
    planarOneProngFoliation.plaqueComponent_def]
  have hinter : planarOneProngFoliation.leaf (0, 0) ∩ (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r) =
      (fun t : ℝ ↦ (t, (0 : ℝ))) '' Set.Ico 0 r := Set.ext fun ⟨a, b⟩ ↦ by
    simp only [Set.mem_inter_iff, planarOneProngFoliation_leaf, planarSpinePotential_zero,
      Set.mem_ofPred_eq, planarSpinePotential_eq_zero_iff, Set.mem_prod, Set.mem_Ioo,
      Set.mem_image, Set.mem_Ico, Prod.mk.injEq]
    exact ⟨fun ⟨⟨ha, hb⟩, ⟨_, har⟩, _⟩ ↦ ⟨a, ⟨ha, har⟩, rfl, hb.symm⟩,
      fun ⟨t, ⟨ht0, htr⟩, h1, h2⟩ ↦ by
        subst h1 h2; exact ⟨⟨ht0, rfl⟩, ⟨by linarith, htr⟩, ⟨by linarith, hr⟩⟩⟩
  have hcomp : connectedComponentIn
      (planarOneProngFoliation.leaf (0, 0) ∩ (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r)) (0, 0) =
      (fun t : ℝ ↦ (t, (0 : ℝ))) '' Set.Ico 0 r := by
    rw [hinter]
    exact (isPreconnected_Ico.image _ (Continuous.prodMk_left 0).continuousOn).connectedComponentIn
      ⟨0, ⟨le_rfl, hr⟩, rfl⟩
  have hpunc : ((fun t : ℝ ↦ (t, (0 : ℝ))) '' Set.Ico 0 r) \ {(0, 0)} =
      (fun t : ℝ ↦ (t, (0 : ℝ))) '' Set.Ioo 0 r := Set.ext fun ⟨a, b⟩ ↦ by
    simp only [Set.mem_sdiff, Set.mem_image, Set.mem_Ico, Set.mem_Ioo, Set.mem_singleton_iff,
      Prod.mk.injEq, not_and]
    exact ⟨fun ⟨⟨t, ⟨ht0, htr⟩, h1, h2⟩, hne⟩ ↦ by
        subst h1 h2; exact ⟨t, ⟨lt_of_le_of_ne ht0 fun h0 ↦ hne h0.symm rfl, htr⟩, rfl, rfl⟩,
      fun ⟨t, ⟨ht0, htr⟩, h1, h2⟩ ↦ by
        subst h1 h2; exact ⟨⟨t, ⟨ht0.le, htr⟩, rfl, rfl⟩, fun h0 _ ↦ ht0.ne' h0⟩⟩
  rw [hcomp, hpunc]
  exact ncard_components_of_isPreconnected ⟨(r / 2, 0), r / 2, ⟨by linarith, by linarith⟩, rfl⟩
    (isPreconnected_Ioo.image _ (Continuous.prodMk_left 0).continuousOn)

end PlanarOneProngSpine

section PlanarFourProngSaddle

/-- Leaf of the planar `4`-prong hyperbolic saddle foliation (`x y = const` with coordinate axes
merged at `(0, 0)`). -/
@[expose]
def planarFourProngLeaf (p₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p₀.1 * p₀.2 = 0 ∧ p.1 * p.2 = 0 ∨
    p₀.1 * p₀.2 ≠ 0 ∧ p.1 * p.2 = p₀.1 * p₀.2 ∧ 0 < p.1 * p₀.1}

/-- Definitional equation for `planarFourProngLeaf`. -/
theorem planarFourProngLeaf_def (p₀ : ℝ × ℝ) :
    planarFourProngLeaf p₀ =
      {p : ℝ × ℝ | p₀.1 * p₀.2 = 0 ∧ p.1 * p.2 = 0 ∨
        p₀.1 * p₀.2 ≠ 0 ∧ p.1 * p.2 = p₀.1 * p₀.2 ∧ 0 < p.1 * p₀.1} := rfl

/-- When `p₀` lies on the coordinate cross `x y = 0`, its saddle leaf is the entire cross. -/
theorem planarFourProngLeaf_of_mul_eq_zero {p₀ : ℝ × ℝ} (hp₀ : p₀.1 * p₀.2 = 0) :
    planarFourProngLeaf p₀ = {p : ℝ × ℝ | p.1 * p.2 = 0} := by
  ext p; simp [planarFourProngLeaf_def, hp₀]

/-- Off the coordinate cross (`x₀ y₀ ≠ 0`), the saddle leaf is the hyperbola branch in `p₀`'s
quadrant. -/
theorem planarFourProngLeaf_of_mul_ne_zero {p₀ : ℝ × ℝ} (hp₀ : p₀.1 * p₀.2 ≠ 0) :
    planarFourProngLeaf p₀ = {p : ℝ × ℝ | p.1 * p.2 = p₀.1 * p₀.2 ∧ 0 < p.1 * p₀.1} := by
  ext p; simp [planarFourProngLeaf_def, hp₀]

private lemma planarFourProngLeaf_div_pos {p₀ p : ℝ × ℝ} (hp₀ : p₀.1 * p₀.2 ≠ 0)
    (hp : p ∈ planarFourProngLeaf p₀) : 0 < p.1 / p₀.1 := by
  rw [planarFourProngLeaf_of_mul_ne_zero hp₀] at hp
  have hdiv : p.1 / p₀.1 = (p.1 * p₀.1) / p₀.1 ^ 2 := by
    rw [sq, mul_div_mul_right _ _ (left_ne_zero_of_mul hp₀)]
  exact hdiv ▸ div_pos hp.2 (sq_pos_of_ne_zero (left_ne_zero_of_mul hp₀))

private lemma planarFourProngLeaf_retract {p₀ p : ℝ × ℝ} (hp₀ : p₀.1 * p₀.2 ≠ 0)
    (hp : p ∈ planarFourProngLeaf p₀) : (p₀.1 * (p.1 / p₀.1), p₀.2 / (p.1 / p₀.1)) = p := by
  rw [planarFourProngLeaf_of_mul_ne_zero hp₀] at hp
  refine Prod.ext (mul_div_cancel₀ p.1 (left_ne_zero_of_mul hp₀)) ?_
  rw [div_div_eq_mul_div, div_eq_iff (left_ne_zero_of_mul (hp.1.trans_ne hp₀)),
    mul_comm p₀.2, ← hp.1, mul_comm]

/-- Planar `4`-prong hyperbolic saddle singular foliation on `ℝ × ℝ` given by the level curves of
`x y` with the coordinate axes merged at `(0, 0)`, singular set `{(0, 0)}`, and prong count `4` at
`(0, 0)`. -/
@[expose]
noncomputable def planarFourProngFoliation : SingularFoliation (ℝ × ℝ) where
  leaf := planarFourProngLeaf
  singularities := {(0, 0)}
  prongs p := by classical exact if p = (0, 0) then 4 else 2
  mem_leaf_self p₀ :=
    if hp₀ : p₀.1 * p₀.2 = 0 then Or.inl ⟨hp₀, hp₀⟩
    else Or.inr ⟨hp₀, rfl, mul_self_pos.mpr (left_ne_zero_of_mul hp₀)⟩
  leaf_eq_of_mem {p₀ q} hq := by
    by_cases hp₀ : p₀.1 * p₀.2 = 0
    · rw [planarFourProngLeaf_of_mul_eq_zero hp₀] at hq ⊢
      exact planarFourProngLeaf_of_mul_eq_zero hq
    · rw [planarFourProngLeaf_of_mul_ne_zero hp₀] at hq ⊢
      have hq_ne : q.1 * q.2 ≠ 0 := hq.1.trans_ne hp₀
      rw [planarFourProngLeaf_of_mul_ne_zero hq_ne]
      have := mul_self_pos.mpr (left_ne_zero_of_mul hq_ne)
      have := mul_self_pos.mpr (left_ne_zero_of_mul hp₀)
      exact Set.ext fun r ↦ ⟨fun ⟨hr, hrq⟩ ↦ ⟨hr.trans hq.1, by nlinarith [hq.2]⟩,
        fun ⟨hr, hrp⟩ ↦ ⟨hr.trans hq.1.symm, by nlinarith [hq.2]⟩⟩
  isPathConnected_leaf p₀ := by
    by_cases hp₀ : p₀.1 * p₀.2 = 0
    · rw [planarFourProngLeaf_of_mul_eq_zero hp₀]
      exact ⟨(0, 0), by simp, fun {p} (hp : p.1 * p.2 = 0) ↦
        ⟨⟨⟨fun t ↦ ((t : ℝ) * p.1, (t : ℝ) * p.2),
          (continuous_subtype_val.mul continuous_const).prodMk
            (continuous_subtype_val.mul continuous_const)⟩, by simp, by simp⟩,
          fun t ↦ mul_eq_zero.mpr (by rcases mul_eq_zero.mp hp with h | h <;> simp [h])⟩⟩
    · have himg : (fun t : ℝ ↦ (p₀.1 * t, p₀.2 / t)) '' Set.Ioi 0 = planarFourProngLeaf p₀ :=
        Set.ext fun p ↦ ⟨fun ⟨t, (ht : 0 < t), htp⟩ ↦ htp ▸
          (planarFourProngLeaf_of_mul_ne_zero hp₀).symm ▸
            ⟨by dsimp; field_simp, by
              dsimp; nlinarith [mul_self_pos.mpr (left_ne_zero_of_mul hp₀)]⟩,
          fun hp ↦ ⟨p.1 / p₀.1, planarFourProngLeaf_div_pos hp₀ hp,
            planarFourProngLeaf_retract hp₀ hp⟩⟩
      exact himg ▸ isPathConnected_Ioi_zero.image'
        ((continuous_const.mul continuous_id).continuousOn.prodMk
          (continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht))
  finite_singularities := Set.finite_singleton (0, 0)
  prongs_of_notMem {p} hp := by
    classical exact ite_eq_right_iff.mpr fun h ↦ False.elim (hp (Set.mem_singleton_iff.mpr h))
  prongs_of_mem {p} hp := by
    classical
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Set.mem_singleton_iff.mp hp))]
    exact Or.inr (by decide)

/-- The leaf of `planarFourProngFoliation` through `p` is `planarFourProngLeaf p`. -/
@[simp, grind =]
theorem planarFourProngFoliation_leaf (p : ℝ × ℝ) :
    planarFourProngFoliation.leaf p = planarFourProngLeaf p := rfl

/-- The singular set of `planarFourProngFoliation` is `{(0, 0)}`. -/
@[simp, grind =]
theorem planarFourProngFoliation_singularities :
    planarFourProngFoliation.singularities = {(0, 0)} := rfl

/-- The origin `(0, 0)` has prong count `4` in `planarFourProngFoliation`. -/
@[simp, grind =]
theorem planarFourProngFoliation_prongs_zero : planarFourProngFoliation.prongs (0, 0) = 4 := by
  classical simp [planarFourProngFoliation]

/-- Every regular point `p ≠ (0, 0)` of `planarFourProngFoliation` has prong count `2`. -/
theorem planarFourProngFoliation_prongs_of_ne {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    planarFourProngFoliation.prongs p = 2 := by
  classical simp [planarFourProngFoliation, hp]

/-- The Euler–Poincaré singular index sum of `planarFourProngFoliation` is `-2`. -/
@[simp, grind =]
theorem eulerPoincareSum_planarFourProngFoliation :
    planarFourProngFoliation.eulerPoincareSum = -2 := by
  rw [planarFourProngFoliation.eulerPoincareSum_of_singularities_eq_singleton
    planarFourProngFoliation_singularities, planarFourProngFoliation_prongs_zero]; norm_num

private lemma ncard_four_axis_rays {I : Set ℝ} (hpre : IsPreconnected I)
    (hpos : ∀ t ∈ I, 0 < t) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    {D : Set (ℝ × ℝ) | ∃ y ∈ {p : ℝ × ℝ | p.1 * p.2 = 0 ∧ (|p.1| ∈ I ∨ |p.2| ∈ I)},
      D = connectedComponentIn {p : ℝ × ℝ | p.1 * p.2 = 0 ∧ (|p.1| ∈ I ∨ |p.2| ∈ I)} y}.ncard
      = 4 := by
  set X := {p : ℝ × ℝ | p.1 * p.2 = 0 ∧ (|p.1| ∈ I ∨ |p.2| ∈ I)}
  let ray : Fin 4 → ℝ → ℝ × ℝ
    | 0, t => (t, 0) | 1, t => (-t, 0) | 2, t => (0, t) | 3, t => (0, -t)
  let V : Fin 4 → Set (ℝ × ℝ)
    | 0 => {p | 0 < p.1} | 1 => {p | p.1 < 0} | 2 => {p | 0 < p.2} | 3 => {p | p.2 < 0}
  have h0not : (0 : ℝ) ∉ I := fun h0 ↦ lt_irrefl 0 (hpos 0 h0)
  have hV_open : ∀ i : Fin 4, IsOpen (V i)
    | 0 => isOpen_lt continuous_const continuous_fst
    | 1 => isOpen_lt continuous_fst continuous_const
    | 2 => isOpen_lt continuous_const continuous_snd
    | 3 => isOpen_lt continuous_snd continuous_const
  have hray_cont : ∀ i : Fin 4, Continuous (ray i)
    | 0 => Continuous.prodMk_left 0 | 1 => continuous_neg.prodMk continuous_const
    | 2 => Continuous.prodMk_right 0 | 3 => continuous_const.prodMk continuous_neg
  have hXV : ∀ i : Fin 4, X ∩ V i = ray i '' I := fun i ↦ Set.ext fun ⟨a, b⟩ ↦ by
    fin_cases i <;> simp only [X, V, ray, Set.mem_inter_iff, Set.mem_ofPred_eq, mul_eq_zero,
      Set.mem_image, Prod.mk.injEq]
    · refine ⟨fun ⟨⟨hab, hI⟩, ha⟩ ↦ ?_, fun ⟨t, ht, h1, h2⟩ ↦ by subst h1 h2; exact
        ⟨⟨Or.inr rfl, Or.inl (by simpa [abs_of_pos (hpos t ht)] using ht)⟩, hpos t ht⟩⟩
      have hb : b = 0 := hab.resolve_left ha.ne'
      exact ⟨a, by simpa [abs_of_pos ha] using hI.resolve_right (by simp [hb, h0not]), rfl, hb.symm⟩
    · refine ⟨fun ⟨⟨hab, hI⟩, ha⟩ ↦ ?_, fun ⟨t, ht, h1, h2⟩ ↦ by subst h1 h2; exact
        ⟨⟨Or.inr rfl, Or.inl (by simpa [abs_of_pos (hpos t ht)] using ht)⟩,
          neg_lt_zero.mpr (hpos t ht)⟩⟩
      have hb : b = 0 := hab.resolve_left ha.ne
      exact ⟨-a, by simpa [abs_of_neg ha] using hI.resolve_right (by simp [hb, h0not]),
        neg_neg a, hb.symm⟩
    · refine ⟨fun ⟨⟨hab, hI⟩, hb⟩ ↦ ?_, fun ⟨t, ht, h1, h2⟩ ↦ by subst h1 h2; exact
        ⟨⟨Or.inl rfl, Or.inr (by simpa [abs_of_pos (hpos t ht)] using ht)⟩, hpos t ht⟩⟩
      have ha : a = 0 := hab.resolve_right hb.ne'
      exact ⟨b, by simpa [abs_of_pos hb] using hI.resolve_left (by simp [ha, h0not]), ha.symm, rfl⟩
    · refine ⟨fun ⟨⟨hab, hI⟩, hb⟩ ↦ ?_, fun ⟨t, ht, h1, h2⟩ ↦ by subst h1 h2; exact
        ⟨⟨Or.inl rfl, Or.inr (by simpa [abs_of_pos (hpos t ht)] using ht)⟩,
          neg_lt_zero.mpr (hpos t ht)⟩⟩
      have ha : a = 0 := hab.resolve_right hb.ne
      exact ⟨-b, by simpa [abs_of_neg hb] using hI.resolve_left (by simp [ha, h0not]),
        ha.symm, neg_neg b⟩
  refine ncard_components_of_clopen_partition (C := fun i ↦ ray i '' I) (V := V) ?_
    (fun i ↦ ⟨ray i t₀, t₀, ht₀, rfl⟩) (fun i ↦ hpre.image _ (hray_cont i).continuousOn)
    hV_open hXV fun i j hij ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      rcases hp₁ with ⟨t₁, ht₁, rfl⟩; rcases hp₂ with ⟨t₂, ht₂, hEq⟩
      have h1 := hpos t₁ ht₁; have h2 := hpos t₂ ht₂
      fin_cases i <;> fin_cases j <;> simp only [ray, Prod.mk.injEq] at hEq hij <;>
        first | exact hij rfl | linarith
  ext ⟨a, b⟩; simp only [Set.mem_iUnion, ← hXV, Set.mem_inter_iff]
  refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
  have h00 : a = 0 → b = 0 → False := fun ha hb ↦
    hp.2.elim (fun h ↦ h0not (by simpa [ha] using h)) (fun h ↦ h0not (by simpa [hb] using h))
  rcases mul_eq_zero.mp hp.1 with rfl | rfl
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact ⟨3, hp, hb⟩
    · exact (h00 rfl rfl).elim
    · exact ⟨2, hp, hb⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact ⟨1, hp, ha⟩
    · exact (h00 rfl rfl).elim
    · exact ⟨0, hp, ha⟩

/-- At `(0, 0)`, `planarFourProngFoliation` has `4` global plaque separatrices (the four open
coordinate half-axes). -/
theorem ncard_plaqueSeparatrices_planarFourProngFoliation_zero :
    (planarFourProngFoliation.plaqueSeparatrices Set.univ (0, 0)).ncard = 4 := by
  rw [planarFourProngFoliation.plaqueSeparatrices_def,
    planarFourProngFoliation.plaqueComponent_univ, planarFourProngFoliation_leaf,
    planarFourProngLeaf_of_mul_eq_zero (by simp)]
  have hpunc : {p : ℝ × ℝ | p.1 * p.2 = 0} \ {(0, 0)} =
      {p : ℝ × ℝ | p.1 * p.2 = 0 ∧ (|p.1| ∈ Set.Ioi (0 : ℝ) ∨ |p.2| ∈ Set.Ioi (0 : ℝ))} := by
    ext ⟨a, b⟩
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, not_and,
      Set.mem_Ioi, abs_pos]
    exact ⟨fun ⟨hab, hne⟩ ↦ ⟨hab, by by_contra! h; exact hne h.1 h.2⟩,
      fun ⟨hab, hor⟩ ↦ ⟨hab, fun ha hb ↦ hor.elim (fun h ↦ h ha) fun h ↦ h hb⟩⟩
  rw [hpunc]
  exact ncard_four_axis_rays isPreconnected_Ioi (fun _ ht ↦ ht) zero_lt_one

/-- On every open square `(-r, r) × (-r, r)` (`r > 0`) around `(0, 0)`, `planarFourProngFoliation`
realizes its prong count `P(0, 0) = 4` locally via `4` plaque separatrices. -/
theorem planarFourProngFoliation_local_prongs_zero {r : ℝ} (hr : 0 < r) :
    (planarFourProngFoliation.plaqueSeparatrices
      (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r) (0, 0)).ncard =
      planarFourProngFoliation.prongs (0, 0) := by
  rw [planarFourProngFoliation_prongs_zero, planarFourProngFoliation.plaqueSeparatrices_def,
    planarFourProngFoliation.plaqueComponent_def, planarFourProngFoliation_leaf,
    planarFourProngLeaf_of_mul_eq_zero (by simp)]
  let cross : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 * p.2 = 0} ∩ (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r)
  have hpc : IsPathConnected cross :=
    ⟨(0, 0), ⟨by simp, ⟨by linarith, hr⟩, ⟨by linarith, hr⟩⟩,
      fun {p} ⟨hp0, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ↦
        ⟨⟨⟨fun t ↦ ((t : ℝ) * p.1, (t : ℝ) * p.2),
          (continuous_subtype_val.mul continuous_const).prodMk
            (continuous_subtype_val.mul continuous_const)⟩, by simp, by simp⟩, fun t ↦
          ⟨mul_eq_zero.mpr (by rcases mul_eq_zero.mp hp0 with h | h <;> simp [h]),
            ⟨by dsimp; nlinarith [t.2.1, t.2.2], by dsimp; nlinarith [t.2.1, t.2.2]⟩,
            ⟨by dsimp; nlinarith [t.2.1, t.2.2], by dsimp; nlinarith [t.2.1, t.2.2]⟩⟩⟩⟩
  have hcomp : connectedComponentIn cross (0, 0) = cross :=
    hpc.isConnected.isPreconnected.connectedComponentIn
      ⟨by simp, ⟨by linarith, hr⟩, ⟨by linarith, hr⟩⟩
  have hpunc : cross \ {(0, 0)} =
      {p : ℝ × ℝ | p.1 * p.2 = 0 ∧ (|p.1| ∈ Set.Ioo 0 r ∨ |p.2| ∈ Set.Ioo 0 r)} := by
    ext ⟨a, b⟩
    simp only [cross, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Ioo, Set.mem_singleton_iff, Prod.mk.injEq, not_and, abs_pos, abs_lt]
    refine ⟨fun ⟨⟨hab, ha, hb⟩, hne⟩ ↦ ⟨hab, if h0 : a = 0 then Or.inr ⟨hne h0, hb⟩
        else Or.inl ⟨h0, ha⟩⟩,
      fun ⟨hab, hor⟩ ↦ ⟨⟨hab, hor.elim
        (fun ⟨ha0, ha⟩ ↦ ⟨ha, (mul_eq_zero.mp hab).resolve_left ha0 ▸ ⟨by linarith, hr⟩⟩)
        (fun ⟨hb0, hb⟩ ↦ ⟨(mul_eq_zero.mp hab).resolve_right hb0 ▸ ⟨by linarith, hr⟩, hb⟩)⟩,
        fun ha0 hb0 ↦ hor.elim (fun h ↦ h.1 ha0) fun h ↦ h.1 hb0⟩⟩
  change {C : Set (ℝ × ℝ) | ∃ y ∈ connectedComponentIn cross (0, 0) \ {(0, 0)},
    C = connectedComponentIn (connectedComponentIn cross (0, 0) \ {(0, 0)}) y}.ncard = 4
  rw [hcomp, hpunc]
  exact ncard_four_axis_rays isPreconnected_Ioo (fun _ ht ↦ ht.1) (t₀ := r / 2)
    ⟨by linarith, by linarith⟩

end PlanarFourProngSaddle

section WitnessesAndComplexes

/-- Vertical unit segment `s ↦ (x₀, s)` on `ℝ × ℝ` is transverse to `planarHorizontalFoliation`. -/
theorem isTransverseArc_planarHorizontalFoliation_verticalSeg (x₀ : ℝ) :
    planarHorizontalFoliation.IsTransverseArc (fun s : ℝ ↦ (x₀, s)) := by
  refine SingularFoliation.IsTransverseArc.of_leaf_injOn
    (Continuous.prodMk_right x₀).continuousOn (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2)
    (by simp) fun s₁ _ s₂ _ hleaf ↦ ?_
  have hmem : (x₀, s₁) ∈ planarHorizontalFoliation.leaf (x₀, s₁) := rfl
  rw [show planarHorizontalFoliation.leaf (x₀, s₁) = planarHorizontalFoliation.leaf (x₀, s₂) from
    hleaf] at hmem
  exact hmem

/-- Horizontal unit segment `s ↦ (s, y₀)` is not transverse to `planarHorizontalFoliation`. -/
theorem not_isTransverseArc_planarHorizontalFoliation_horizontalSeg (y₀ : ℝ) :
    ¬ planarHorizontalFoliation.IsTransverseArc (fun s : ℝ ↦ (s, y₀)) := by
  intro h
  obtain ⟨U, _, δ, hδ, hsub, hinj⟩ := h.local_plaque_injOn (t := 0) ⟨le_rfl, zero_le_one⟩
  set s := min (δ / 2) (1 / 2)
  have hs0 : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs1 : s ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hsd : s < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hmem : (s, y₀) ∈ planarHorizontalFoliation.plaqueComponent U (0, y₀) := by
    refine (isPreconnected_Icc.image _
      (Continuous.prodMk_left y₀).continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, hs0.le⟩, rfl⟩ ?_ ⟨s, ⟨hs0.le, le_rfl⟩, rfl⟩
    rintro _ ⟨u, ⟨hu0, hus⟩, rfl⟩
    exact ⟨rfl, hsub ⟨u, ⟨⟨hu0, hus.trans hs1⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩⟩
  have heq : planarHorizontalFoliation.plaqueComponent U (s, y₀) =
      planarHorizontalFoliation.plaqueComponent U (0, y₀) := by
    simp only [planarHorizontalFoliation.plaqueComponent_def] at hmem ⊢
    rw [show planarHorizontalFoliation.leaf (s, y₀) = planarHorizontalFoliation.leaf (0, y₀) from
      rfl]
    exact (connectedComponentIn_eq hmem).symm
  exact hs0.ne' (hinj ⟨⟨hs0.le, hs1⟩, ⟨by linarith, by linarith⟩⟩
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩ heq)

/-- Any two vertical unit segments `s ↦ (x₀, s)` and `s ↦ (x₁, s)` are leaf-isotopic for
`planarHorizontalFoliation`. -/
theorem areLeafIsotopic_planarHorizontalFoliation_verticalSeg (x₀ x₁ : ℝ) :
    planarHorizontalFoliation.AreLeafIsotopic (fun s ↦ (x₀, s)) (fun s ↦ (x₁, s)) := by
  rw [planarHorizontalFoliation.areLeafIsotopic_iff]
  refine ⟨fun p ↦ ((1 - p.2) * x₀ + p.2 * x₁, p.1), ?_⟩
  rw [planarHorizontalFoliation.isLeafIsotopy_iff]
  exact ⟨((((continuous_const.sub continuous_snd).mul continuous_const).add
      (continuous_snd.mul continuous_const)).prodMk continuous_fst).continuousOn,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun t _ ↦ isTransverseArc_planarHorizontalFoliation_verticalSeg ((1 - t) * x₀ + t * x₁),
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Vertically shifting `s ↦ (0, s)` to `s ↦ (0, s + 1)` leaves the initial horizontal leaf, so the
two transverse arcs are not leaf-isotopic for `planarHorizontalFoliation`. -/
theorem not_areLeafIsotopic_planarHorizontalFoliation_shifted :
    ¬ planarHorizontalFoliation.AreLeafIsotopic (fun s ↦ (0, s)) (fun s ↦ (0, s + 1)) :=
  fun h ↦ by have hm := h.apply_zero_mem_leaf; simp at hm

private abbrev UnitI := Set.Icc (0 : ℝ) 1
private def clampUnit (t : ℝ) : UnitI :=
  ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
private lemma continuous_clampUnit : Continuous clampUnit :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
private lemma clampUnit_val_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (clampUnit t).1 = t := by
  simp [clampUnit, min_eq_right ht.2, max_eq_right ht.1]
private lemma clampUnit_eq_self (x : UnitI) : clampUnit x.1 = x :=
  Subtype.ext (clampUnit_val_of_mem x.2)

private structure RectGlueData where
  numVertices : ℕ
  numEdges : ℕ
  numFaces : ℕ
  numCritComps : ℕ
  numCyls : ℕ
  numVertices_pos : 1 ≤ numVertices
  numFaces_pos : 1 ≤ numFaces
  isHoriz : Fin numEdges → Bool
  edgeStart : Fin numEdges → Fin numVertices
  edgeEnd : Fin numEdges → Fin numVertices
  sideEdge : Fin numFaces → RectSide → Fin numEdges
  isHoriz_sideEdge : ∀ f s, isHoriz (sideEdge f s) = s.isHoriz
  card_incident_sides : ∀ e : Fin numEdges,
    (Finset.univ.filter fun p : Fin numFaces × RectSide ↦ sideEdge p.1 p.2 = e).card = 2
  corner_bl : ∀ f, edgeStart (sideEdge f .left) = edgeStart (sideEdge f .bottom)
  corner_br : ∀ f, edgeStart (sideEdge f .right) = edgeEnd (sideEdge f .bottom)
  corner_tl : ∀ f, edgeEnd (sideEdge f .left) = edgeStart (sideEdge f .top)
  corner_tr : ∀ f, edgeEnd (sideEdge f .right) = edgeEnd (sideEdge f .top)
  vertex_surj : ∀ v : Fin numVertices, ∃ e, isHoriz e = true ∧ (edgeStart e = v ∨ edgeEnd e = v)
  critComp : Fin numVertices → Fin numCritComps
  horizCyl : Fin numFaces → Fin numCyls
  critComp_horiz : ∀ e, isHoriz e = true → critComp (edgeStart e) = critComp (edgeEnd e)
  horizCyl_vert : ∀ f₁ f₂ s₁ s₂, s₁.isHoriz = false → s₂.isHoriz = false →
    sideEdge f₁ s₁ = sideEdge f₂ s₂ → horizCyl f₁ = horizCyl f₂
  crit_adj : ∀ v₁ v₂, critComp v₁ = critComp v₂ →
    v₁ = v₂ ∨ ∃ e, isHoriz e = true ∧
      ((edgeStart e = v₁ ∧ edgeEnd e = v₂) ∨ (edgeStart e = v₂ ∧ edgeEnd e = v₁))
  cyl_adj : ∀ f₁ f₂, horizCyl f₁ = horizCyl f₂ →
    f₁ = f₂ ∨ ∃ s₁ s₂ : RectSide, s₁.isHoriz = false ∧ s₂.isHoriz = false ∧
      sideEdge f₁ s₁ = sideEdge f₂ s₂

namespace RectGlueData

private def cornerVertex (G : RectGlueData) (f : Fin G.numFaces) : Bool → Bool → Fin G.numVertices
  | false, false => G.edgeStart (G.sideEdge f .bottom)
  | true, false => G.edgeEnd (G.sideEdge f .bottom)
  | false, true => G.edgeStart (G.sideEdge f .top)
  | true, true => G.edgeEnd (G.sideEdge f .top)

private inductive CellKey (G : RectGlueData) where
  | face (f : Fin G.numFaces) (x y : ℝ) | edge (e : Fin G.numEdges) (t : ℝ)
  | vertex (v : Fin G.numVertices)

private abbrev Raw (G : RectGlueData) := Fin G.numFaces × (UnitI × UnitI)

private noncomputable def cellKey (G : RectGlueData) (p : Raw G) : CellKey G := by
  classical
  let f := p.1; let x := p.2.1.1; let y := p.2.2.1
  exact if x = 0 then
    if y = 0 then .vertex (G.cornerVertex f false false)
    else if y = 1 then .vertex (G.cornerVertex f false true) else .edge (G.sideEdge f .left) y
  else if x = 1 then
    if y = 0 then .vertex (G.cornerVertex f true false)
    else if y = 1 then .vertex (G.cornerVertex f true true) else .edge (G.sideEdge f .right) y
  else if y = 0 then .edge (G.sideEdge f .bottom) x
  else if y = 1 then .edge (G.sideEdge f .top) x else .face f x y

private noncomputable def rectSetoid (G : RectGlueData) : Setoid (Raw G) := Setoid.ker G.cellKey
private abbrev Surface (G : RectGlueData) : Type := Quotient G.rectSetoid
private noncomputable def keyOf (G : RectGlueData) (q : G.Surface) : CellKey G :=
  Quotient.liftOn q G.cellKey fun _ _ h ↦ h
private lemma keyOf_mk (G : RectGlueData) (p : Raw G) :
    G.keyOf (Quotient.mk G.rectSetoid p) = G.cellKey p := rfl
private lemma eq_iff_keyOf (G : RectGlueData) {q₁ q₂ : G.Surface} :
    q₁ = q₂ ↔ G.keyOf q₁ = G.keyOf q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ Quotient.eq

private noncomputable def faceMap (G : RectGlueData) (f : Fin G.numFaces) (p : ℝ × ℝ) :
    G.Surface := Quotient.mk G.rectSetoid (f, clampUnit p.1, clampUnit p.2)

private lemma continuous_faceMap (G : RectGlueData) (f : Fin G.numFaces) :
    Continuous (G.faceMap f) :=
  continuous_quotient_mk'.comp <| continuous_const.prodMk <|
    (continuous_clampUnit.comp continuous_fst).prodMk (continuous_clampUnit.comp continuous_snd)

private lemma keyOf_faceMap_Ioo (G : RectGlueData) (f : Fin G.numFaces) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    G.keyOf (G.faceMap f (x, y)) = .face f x y := by
  simp only [faceMap, keyOf_mk, cellKey, clampUnit_val_of_mem ⟨hx.1.le, hx.2.le⟩,
    clampUnit_val_of_mem ⟨hy.1.le, hy.2.le⟩, hx.1.ne', hx.2.ne, hy.1.ne', hy.2.ne, ↓reduceIte]

private lemma keyOf_faceMap_side (G : RectGlueData) (f : Fin G.numFaces) (s : RectSide)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G.keyOf (G.faceMap f (s.point t)) = if t = 0 then .vertex (G.edgeStart (G.sideEdge f s))
      else if t = 1 then .vertex (G.edgeEnd (G.sideEdge f s)) else .edge (G.sideEdge f s) t := by
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  cases s <;>
    simp only [RectSide.point, faceMap, keyOf_mk, cellKey, clampUnit_val_of_mem ht,
      clampUnit_val_of_mem h0m, clampUnit_val_of_mem h1m, one_ne_zero, ↓reduceIte] <;>
    split_ifs <;> simp [cornerVertex, G.corner_bl, G.corner_br, G.corner_tl, G.corner_tr]

private lemma exists_side_of_edge (G : RectGlueData) (e : Fin G.numEdges) :
    ∃ p : Fin G.numFaces × RectSide, G.sideEdge p.1 p.2 = e := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [G.card_incident_sides e]; omega)
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

private noncomputable def edgeFaceSide (G : RectGlueData) (e : Fin G.numEdges) :
    Fin G.numFaces × RectSide := Classical.choose (G.exists_side_of_edge e)
private lemma sideEdge_edgeFaceSide (G : RectGlueData) (e : Fin G.numEdges) :
    G.sideEdge (G.edgeFaceSide e).1 (G.edgeFaceSide e).2 = e :=
  Classical.choose_spec (G.exists_side_of_edge e)
private noncomputable def edgeMap (G : RectGlueData) (e : Fin G.numEdges) (t : ℝ) : G.Surface :=
  G.faceMap (G.edgeFaceSide e).1 ((G.edgeFaceSide e).2.point t)

private lemma continuous_edgeMap (G : RectGlueData) (e : Fin G.numEdges) :
    Continuous (G.edgeMap e) := by
  refine (G.continuous_faceMap _).comp ?_
  cases (G.edgeFaceSide e).2 <;>
    first | exact Continuous.prodMk_left _ | exact Continuous.prodMk_right _

private lemma keyOf_edgeMap (G : RectGlueData) (e : Fin G.numEdges) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G.keyOf (G.edgeMap e t) = if t = 0 then .vertex (G.edgeStart e)
      else if t = 1 then .vertex (G.edgeEnd e) else .edge e t := by
  rw [edgeMap, G.keyOf_faceMap_side _ _ ht, G.sideEdge_edgeFaceSide]
private lemma faceMap_side (G : RectGlueData) (f : Fin G.numFaces) (s : RectSide)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G.faceMap f (s.point t) = G.edgeMap (G.sideEdge f s) t := by
  rw [G.eq_iff_keyOf, G.keyOf_faceMap_side f s ht, G.keyOf_edgeMap _ ht]
private noncomputable def vertexPt (G : RectGlueData) (v : Fin G.numVertices) : G.Surface :=
  let e := Classical.choose (G.vertex_surj v)
  G.edgeMap e (if G.edgeStart e = v then 0 else 1)
private lemma keyOf_vertexPt (G : RectGlueData) (v : Fin G.numVertices) :
    G.keyOf (G.vertexPt v) = .vertex v := by
  dsimp only [vertexPt]
  by_cases hs : G.edgeStart (Classical.choose (G.vertex_surj v)) = v
  · simp [hs, G.keyOf_edgeMap _ ⟨le_rfl, zero_le_one⟩]
  · have he := (Classical.choose_spec (G.vertex_surj v)).2.resolve_left hs
    simp [hs, he, G.keyOf_edgeMap _ ⟨zero_le_one, le_rfl⟩]
private lemma vertexPt_injective (G : RectGlueData) : Function.Injective G.vertexPt := fun _ _ h ↦
  CellKey.vertex.inj (by simpa [G.keyOf_vertexPt] using congr_arg G.keyOf h)
private lemma edgeMap_zero (G : RectGlueData) (e : Fin G.numEdges) :
    G.edgeMap e 0 = G.vertexPt (G.edgeStart e) := by
  rw [G.eq_iff_keyOf, G.keyOf_edgeMap e ⟨le_rfl, zero_le_one⟩, G.keyOf_vertexPt]; simp
private lemma edgeMap_one (G : RectGlueData) (e : Fin G.numEdges) :
    G.edgeMap e 1 = G.vertexPt (G.edgeEnd e) := by
  rw [G.eq_iff_keyOf, G.keyOf_edgeMap e ⟨zero_le_one, le_rfl⟩, G.keyOf_vertexPt]; simp
private lemma keyOf_edgeMap_Ioo (G : RectGlueData) (e : Fin G.numEdges) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : G.keyOf (G.edgeMap e t) = .edge e t := by
  rw [G.keyOf_edgeMap e ⟨ht.1.le, ht.2.le⟩]; simp [ht.1.ne', ht.2.ne]

private def horizDeg (G : RectGlueData) (v : Fin G.numVertices) : ℕ :=
  (Finset.univ.filter fun p : Fin G.numEdges × Bool ↦
    G.isHoriz p.1 = true ∧ (if p.2 then G.edgeEnd p.1 else G.edgeStart p.1) = v).card
private lemma horizDeg_pos (G : RectGlueData) (v : Fin G.numVertices) : 0 < G.horizDeg v := by
  obtain ⟨e, he, hs | hs⟩ := G.vertex_surj v
  · exact Finset.card_pos.mpr ⟨(e, false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, by simpa⟩⟩
  · exact Finset.card_pos.mpr ⟨(e, true), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, by simpa⟩⟩
private def prongsOfKey (G : RectGlueData) : CellKey G → ℕ
  | .vertex v => G.horizDeg v | .edge _ _ => 2 | .face _ _ _ => 2
private noncomputable def leafKeyOfKey (G : RectGlueData) :
    CellKey G → Fin G.numCritComps ⊕ (Fin G.numCyls × ℝ)
  | .vertex v => Sum.inl (G.critComp v)
  | .edge e t => if G.isHoriz e then Sum.inl (G.critComp (G.edgeStart e))
    else Sum.inr (G.horizCyl (G.edgeFaceSide e).1, t)
  | .face f _ y => Sum.inr (G.horizCyl f, y)
private noncomputable def leafKey (G : RectGlueData) (q : G.Surface) :
    Fin G.numCritComps ⊕ (Fin G.numCyls × ℝ) := G.leafKeyOfKey (G.keyOf q)

private lemma leafKey_faceMap (G : RectGlueData) (f : Fin G.numFaces) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    G.leafKey (G.faceMap f (x, y)) =
      if y = 0 then Sum.inl (G.critComp (G.cornerVertex f false false))
      else if y = 1 then Sum.inl (G.critComp (G.cornerVertex f false true))
      else Sum.inr (G.horizCyl f, y) := by
  have hvCyl : ∀ s : RectSide, s.isHoriz = false →
      G.horizCyl (G.edgeFaceSide (G.sideEdge f s)).1 = G.horizCyl f := fun s hs ↦ by
    have heq := G.sideEdge_edgeFaceSide (G.sideEdge f s)
    exact G.horizCyl_vert _ f _ s
      (by rw [← G.isHoriz_sideEdge, heq, G.isHoriz_sideEdge, hs]) hs heq
  simp only [leafKey, faceMap, keyOf_mk, cellKey, clampUnit_val_of_mem hx, clampUnit_val_of_mem hy]
  split_ifs <;>
    simp [leafKeyOfKey, cornerVertex, G.isHoriz_sideEdge, RectSide.isHoriz,
      hvCyl .left rfl, hvCyl .right rfl,
      ← G.critComp_horiz _ (G.isHoriz_sideEdge f .bottom),
      ← G.critComp_horiz _ (G.isHoriz_sideEdge f .top)]

private lemma joinedIn_faceMap_horiz (G : RectGlueData) (f : Fin G.numFaces) {x₁ x₂ y : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    JoinedIn {r : G.Surface | G.leafKey r = G.leafKey (G.faceMap f (x₁, y))}
      (G.faceMap f (x₁, y)) (G.faceMap f (x₂, y)) := by
  refine ⟨{
    toFun := fun t ↦ G.faceMap f ((1 - (t : ℝ)) * x₁ + (t : ℝ) * x₂, y)
    continuous_toFun := (G.continuous_faceMap f).comp <|
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).prodMk continuous_const
    source' := by simp
    target' := by simp }, fun t ↦ ?_⟩
  have hxt : (1 - (t : ℝ)) * x₁ + (t : ℝ) * x₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [t.2.1, t.2.2, hx₁.1, hx₂.1], by nlinarith [t.2.1, t.2.2, hx₁.2, hx₂.2]⟩
  dsimp only [Set.mem_ofPred_eq, Path.coe_mk_mk, Function.comp_apply]
  rw [G.leafKey_faceMap f hxt hy, G.leafKey_faceMap f hx₁ hy]

private lemma joinedIn_edgeMap_horiz (G : RectGlueData) {e : Fin G.numEdges}
    (he : G.isHoriz e = true) :
    JoinedIn {r : G.Surface | G.leafKey r = Sum.inl (G.critComp (G.edgeStart e))}
      (G.vertexPt (G.edgeStart e)) (G.vertexPt (G.edgeEnd e)) := by
  refine ⟨{
    toFun := fun t ↦ G.edgeMap e (t : ℝ)
    continuous_toFun := (G.continuous_edgeMap e).comp continuous_subtype_val
    source' := G.edgeMap_zero e
    target' := G.edgeMap_one e }, fun t ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq, Path.coe_mk_mk, Function.comp_apply, leafKey]
  rw [G.keyOf_edgeMap e t.2]; split_ifs <;> simp [leafKeyOfKey, he, G.critComp_horiz e he]

private lemma joinedIn_faceMap_crit (G : RectGlueData) (f : Fin G.numFaces) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy01 : y = 0 ∨ y = 1) :
    ∃ v : Fin G.numVertices, G.leafKey (G.faceMap f (x, y)) = Sum.inl (G.critComp v) ∧
      JoinedIn {r : G.Surface | G.leafKey r = Sum.inl (G.critComp v)}
        (G.faceMap f (x, y)) (G.vertexPt v) := by
  have step : ∀ b : Bool, (if b then (1 : ℝ) else 0) = y →
      G.leafKey (G.faceMap f (x, y)) = Sum.inl (G.critComp (G.cornerVertex f false b)) ∧
      JoinedIn {r : G.Surface | G.leafKey r = Sum.inl (G.critComp (G.cornerVertex f false b))}
        (G.faceMap f (x, y)) (G.vertexPt (G.cornerVertex f false b)) := fun b hb ↦ by
    subst hb
    have hlk : G.leafKey (G.faceMap f (x, if b then 1 else 0)) =
        Sum.inl (G.critComp (G.cornerVertex f false b)) := by
      rw [G.leafKey_faceMap f hx hy]; cases b <;> simp
    have hv : G.faceMap f (0, if b then 1 else 0) = G.vertexPt (G.cornerVertex f false b) := by
      rw [G.eq_iff_keyOf, G.keyOf_vertexPt]
      cases b <;> simp [faceMap, keyOf_mk, cellKey, clampUnit_val_of_mem ⟨le_rfl, zero_le_one⟩,
        clampUnit_val_of_mem ⟨zero_le_one, le_rfl⟩]
    have hL : {r : G.Surface | G.leafKey r = G.leafKey (G.faceMap f (x, if b then 1 else 0))} =
        {r | G.leafKey r = Sum.inl (G.critComp (G.cornerVertex f false b))} := by ext r; simp [hlk]
    exact ⟨hlk, hL ▸ hv ▸ G.joinedIn_faceMap_horiz f hx ⟨le_rfl, zero_le_one⟩ hy⟩
  rcases hy01 with rfl | rfl
  · exact ⟨_, step false rfl⟩
  · exact ⟨_, step true rfl⟩

private lemma isPathConnected_leaf (G : RectGlueData) (q₀ : G.Surface) :
    IsPathConnected {r : G.Surface | G.leafKey r = G.leafKey q₀} := by
  refine ⟨q₀, rfl, fun {q} hq ↦ ?_⟩
  obtain ⟨⟨f₀, x₀, y₀⟩, rfl⟩ := Quotient.exists_rep q₀
  obtain ⟨⟨f, x, y⟩, rfl⟩ := Quotient.exists_rep q
  have hmk : ∀ (f' : Fin G.numFaces) (a b : UnitI),
      Quotient.mk G.rectSetoid (f', a, b) = G.faceMap f' (a.1, b.1) :=
    fun _ _ _ ↦ by simp only [faceMap, clampUnit_eq_self]
  rw [hmk, hmk] at hq ⊢
  set L := {r : G.Surface | G.leafKey r = G.leafKey (G.faceMap f₀ (x₀.1, y₀.1))}
  have hq' : G.leafKey (G.faceMap f (x.1, y.1)) = G.leafKey (G.faceMap f₀ (x₀.1, y₀.1)) := hq
  have hL_f : {r : G.Surface | G.leafKey r = G.leafKey (G.faceMap f (x.1, y.1))} = L := by
    ext r; simp [L, hq']
  by_cases hy₀ : y₀.1 = 0 ∨ y₀.1 = 1
  · obtain ⟨v₀, hv₀_key, hjoin₀⟩ := G.joinedIn_faceMap_crit f₀ x₀.2 y₀.2 hy₀
    have hL : {r : G.Surface | G.leafKey r = Sum.inl (G.critComp v₀)} = L := by
      ext r; simp [L, hv₀_key]
    have hy : y.1 = 0 ∨ y.1 = 1 := by
      by_contra hne; rcases not_or.mp hne with ⟨h0, h1⟩
      have hk := G.leafKey_faceMap f x.2 y.2; simp only [h0, h1, ↓reduceIte] at hk
      rw [hk, hv₀_key] at hq'; cases hq'
    obtain ⟨v, hv_key, hjoin⟩ := G.joinedIn_faceMap_crit f x.2 y.2 hy
    have hcomp : G.critComp v₀ = G.critComp v :=
      Sum.inl.inj (hv₀_key.symm.trans (hq'.symm.trans hv_key))
    rw [hL] at hjoin₀; rw [← hcomp, hL] at hjoin
    rcases G.crit_adj v₀ v hcomp with rfl | ⟨e, he, ⟨hs, he'⟩ | ⟨hs, he'⟩⟩
    · exact hjoin₀.trans hjoin.symm
    · have hje := G.joinedIn_edgeMap_horiz he; rw [hs, he', hL] at hje
      exact (hjoin₀.trans hje).trans hjoin.symm
    · have hje := (G.joinedIn_edgeMap_horiz he).symm; rw [hs, he', ← hcomp, hL] at hje
      exact (hjoin₀.trans hje).trans hjoin.symm
  · rcases not_or.mp hy₀ with ⟨hy₀0, hy₀1⟩
    have hk₀ := G.leafKey_faceMap f₀ x₀.2 y₀.2; simp only [hy₀0, hy₀1, ↓reduceIte] at hk₀
    have hk := G.leafKey_faceMap f x.2 y.2
    have hy : y.1 ≠ 0 ∧ y.1 ≠ 1 := by
      constructor <;> intro h <;> rw [hk, hk₀] at hq' <;> simp [h] at hq'
    simp only [hy.1, hy.2, ↓reduceIte] at hk
    have hpair := Sum.inr.inj (hk.symm.trans (hq'.trans hk₀))
    rcases G.cyl_adj f₀ f (Prod.mk.inj hpair).1.symm with rfl | ⟨s₁, s₂, hs₁, hs₂, hside⟩
    · rw [(Prod.mk.inj hpair).2]; exact G.joinedIn_faceMap_horiz f₀ x₀.2 x.2 y₀.2
    · have hpt : G.faceMap f₀ (s₁.point y₀.1) = G.faceMap f (s₂.point y.1) := by
        rw [(Prod.mk.inj hpair).2, G.faceMap_side f₀ s₁ y₀.2, G.faceMap_side f s₂ y₀.2, hside]
      have h1 : JoinedIn L (G.faceMap f₀ (x₀.1, y₀.1)) (G.faceMap f₀ (s₁.point y₀.1)) := by
        cases s₁ with
        | bottom | top => cases hs₁
        | left => exact G.joinedIn_faceMap_horiz f₀ x₀.2 ⟨le_rfl, zero_le_one⟩ y₀.2
        | right => exact G.joinedIn_faceMap_horiz f₀ x₀.2 ⟨zero_le_one, le_rfl⟩ y₀.2
      have h2 : JoinedIn L (G.faceMap f (s₂.point y.1)) (G.faceMap f (x.1, y.1)) := by
        cases s₂ with
        | bottom | top => cases hs₂
        | left => exact (hL_f ▸ G.joinedIn_faceMap_horiz f x.2 ⟨le_rfl, zero_le_one⟩ y.2).symm
        | right => exact (hL_f ▸ G.joinedIn_faceMap_horiz f x.2 ⟨zero_le_one, le_rfl⟩ y.2).symm
      exact h1.trans (hpt ▸ h2)

private noncomputable def foliation (G : RectGlueData) : SingularFoliation G.Surface where
  leaf q := {r : G.Surface | G.leafKey r = G.leafKey q}
  singularities := {q : G.Surface | G.prongsOfKey (G.keyOf q) ≠ 2}
  prongs q := G.prongsOfKey (G.keyOf q)
  mem_leaf_self _ := rfl
  leaf_eq_of_mem {_ _} hy := Set.ext fun _ ↦ ⟨fun h ↦ h.trans hy, fun h ↦ h.trans hy.symm⟩
  isPathConnected_leaf := G.isPathConnected_leaf
  finite_singularities := (Set.finite_range G.vertexPt).subset fun q hq ↦ by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q; simp only [Set.mem_ofPred_eq, keyOf_mk] at hq
    cases hk : G.cellKey p with
    | vertex v => exact ⟨v, by rw [G.eq_iff_keyOf, G.keyOf_vertexPt, keyOf_mk, hk]⟩
    | edge _ _ | face _ _ _ => simp [hk, prongsOfKey] at hq
  prongs_of_notMem {q} hq := by simpa only [Set.mem_ofPred_eq, not_not] using hq
  prongs_of_mem {q} hq := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q; simp only [Set.mem_ofPred_eq, keyOf_mk] at hq ⊢
    cases hk : G.cellKey p with
    | vertex v => rw [hk] at hq; have := G.horizDeg_pos v; simp only [prongsOfKey] at hq ⊢; omega
    | edge _ _ | face _ _ _ => simp [hk, prongsOfKey] at hq

private lemma isOpen_raw_of_fiber {G : RectGlueData} {W : Set (Raw G)}
    (h : ∀ f : Fin G.numFaces, IsOpen {q : UnitI × UnitI | (f, q) ∈ W}) : IsOpen W := by
  have hW : W = ⋃ f : Fin G.numFaces, ({f} : Set (Fin G.numFaces)) ×ˢ
      {q : UnitI × UnitI | (f, q) ∈ W} := by ext ⟨f, q⟩; simp
  rw [hW]; exact isOpen_iUnion fun f ↦ (isOpen_discrete _).prod (h f)
private lemma isOpen_and_prop {α : Type*} [TopologicalSpace α] {P : α → Prop} {Q : Prop}
    (hP : IsOpen {x | P x}) : IsOpen {x | P x ∧ Q} := by by_cases hQ : Q <;> simp [hQ, hP]

private def vertexOpenPred (G : RectGlueData) (v : Fin G.numVertices) : CellKey G → Prop
  | .vertex w => w = v
  | .edge e t => (t < 1 / 3 ∧ G.edgeStart e = v) ∨ (2 / 3 < t ∧ G.edgeEnd e = v)
  | .face f x y =>
    (x < 1 / 3 ∧ y < 1 / 3 ∧ G.cornerVertex f false false = v) ∨
    (2 / 3 < x ∧ y < 1 / 3 ∧ G.cornerVertex f true false = v) ∨
    (x < 1 / 3 ∧ 2 / 3 < y ∧ G.cornerVertex f false true = v) ∨
    (2 / 3 < x ∧ 2 / 3 < y ∧ G.cornerVertex f true true = v)
private noncomputable def vertexOpen (G : RectGlueData) (v : Fin G.numVertices) : Set G.Surface :=
  {q : G.Surface | G.vertexOpenPred v (G.keyOf q)}

private lemma isOpen_vertexOpen (G : RectGlueData) (v : Fin G.numVertices) :
    IsOpen (G.vertexOpen v) := by
  rw [isOpen_coinduced]
  have hpre : Quotient.mk G.rectSetoid ⁻¹' G.vertexOpen v =
      {p : Raw G |
        (p.2.1.1 < 1 / 3 ∧ p.2.2.1 < 1 / 3 ∧ G.cornerVertex p.1 false false = v) ∨
        (2 / 3 < p.2.1.1 ∧ p.2.2.1 < 1 / 3 ∧ G.cornerVertex p.1 true false = v) ∨
        (p.2.1.1 < 1 / 3 ∧ 2 / 3 < p.2.2.1 ∧ G.cornerVertex p.1 false true = v) ∨
        (2 / 3 < p.2.1.1 ∧ 2 / 3 < p.2.2.1 ∧ G.cornerVertex p.1 true true = v)} := by
    ext ⟨f, ⟨x, _, _⟩, ⟨y, _, _⟩⟩
    simp only [Set.mem_preimage, vertexOpen, Set.mem_ofPred_eq, keyOf_mk, cellKey]
    split_ifs <;>
      simp only [vertexOpenPred, cornerVertex, G.corner_bl, G.corner_br, G.corner_tl,
        G.corner_tr] <;> constructor <;> intro h
    all_goals first
      | exact Or.inl ⟨by linarith, by linarith, h⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith, h⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, h⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, h⟩))
      | (rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first
          | exact Or.inl ⟨by linarith, by linarith, h2⟩
          | exact Or.inr (Or.inl ⟨by linarith, by linarith, h2⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, h2⟩))
          | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, h2⟩)))
      | (rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
          (first
            | exact h | exact Or.inl ⟨by linarith, h⟩
            | exact Or.inr ⟨by linarith, h⟩ | linarith))
  change IsOpen (Quotient.mk G.rectSetoid ⁻¹' G.vertexOpen v)
  rw [hpre]; refine isOpen_raw_of_fiber fun f ↦ ?_; dsimp only [Set.mem_ofPred_eq]
  have hx : Continuous (fun q : UnitI × UnitI ↦ q.1.1) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun q : UnitI × UnitI ↦ q.2.1) := continuous_subtype_val.comp continuous_snd
  have mk {P Q : UnitI × UnitI → Prop} {R : Prop} (hP : IsOpen {q | P q}) (hQ : IsOpen {q | Q q}) :
      IsOpen {q | P q ∧ Q q ∧ R} := by simpa [and_assoc] using isOpen_and_prop (hP.inter hQ)
  exact (mk (isOpen_lt hx continuous_const) (isOpen_lt hy continuous_const)).union
    ((mk (isOpen_lt continuous_const hx) (isOpen_lt hy continuous_const)).union
    ((mk (isOpen_lt hx continuous_const) (isOpen_lt continuous_const hy)).union
      (mk (isOpen_lt continuous_const hx) (isOpen_lt continuous_const hy))))

private def halfEdgeOpenPred (G : RectGlueData) (e : Fin G.numEdges) (isEnd : Bool) :
    CellKey G → Prop
  | .vertex _ => False
  | .edge e' t => e' = e ∧ (if isEnd then 2 / 3 < t ∧ t < 1 else 0 < t ∧ t < 1 / 3)
  | .face f x y =>
    (if isEnd then 2 / 3 < x ∧ x < 1 else 0 < x ∧ x < 1 / 3) ∧
    ((y < 1 / 3 ∧ G.sideEdge f .bottom = e) ∨ (2 / 3 < y ∧ G.sideEdge f .top = e))
private noncomputable def halfEdgeOpen (G : RectGlueData) (e : Fin G.numEdges) (isEnd : Bool) :
    Set G.Surface := {q : G.Surface | G.halfEdgeOpenPred e isEnd (G.keyOf q)}

private lemma isOpen_halfEdgeOpen (G : RectGlueData) {e : Fin G.numEdges}
    (he : G.isHoriz e = true) (isEnd : Bool) : IsOpen (G.halfEdgeOpen e isEnd) := by
  rw [isOpen_coinduced]
  let P : ℝ → Prop := fun t ↦ if isEnd then 2 / 3 < t ∧ t < 1 else 0 < t ∧ t < 1 / 3
  have hP : ¬ P 0 ∧ ¬ P 1 :=
    ⟨by cases isEnd <;> simp [P]; norm_num, by cases isEnd <;> simp [P]; norm_num⟩
  have hpre : Quotient.mk G.rectSetoid ⁻¹' G.halfEdgeOpen e isEnd =
      {p : Raw G | P p.2.1.1 ∧
        ((p.2.2.1 < 1 / 3 ∧ G.sideEdge p.1 .bottom = e) ∨
          (2 / 3 < p.2.2.1 ∧ G.sideEdge p.1 .top = e))} := by
    ext ⟨f, ⟨x, _, _⟩, ⟨y, _, _⟩⟩
    have hneL : G.sideEdge f .left ≠ e := fun h ↦ by
      have := G.isHoriz_sideEdge f .left; rw [h, he] at this; cases this
    have hneR : G.sideEdge f .right ≠ e := fun h ↦ by
      have := G.isHoriz_sideEdge f .right; rw [h, he] at this; cases this
    simp only [Set.mem_preimage, halfEdgeOpen, Set.mem_ofPred_eq, keyOf_mk, cellKey]
    split_ifs <;> simp only [halfEdgeOpenPred] <;> constructor <;> intro h
    all_goals first
      | exact h | exact h.elim | exact absurd h.1 hneL | exact absurd h.1 hneR
      | exact (by rcases h with ⟨hx, _⟩; simp [*, hP.1, hP.2] at hx)
      | exact ⟨h.2, Or.inl ⟨by linarith, h.1⟩⟩ | exact ⟨h.2, Or.inr ⟨by linarith, h.1⟩⟩
      | (rcases h with ⟨hx, ⟨_, hs⟩ | ⟨_, hs⟩⟩ <;> first | exact ⟨hs, hx⟩ | linarith)
  change IsOpen (Quotient.mk G.rectSetoid ⁻¹' G.halfEdgeOpen e isEnd)
  rw [hpre]; refine isOpen_raw_of_fiber fun f ↦ ?_; dsimp only [Set.mem_ofPred_eq]
  have hx : Continuous (fun q : UnitI × UnitI ↦ q.1.1) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun q : UnitI × UnitI ↦ q.2.1) := continuous_subtype_val.comp continuous_snd
  have hx_open : IsOpen {q : UnitI × UnitI | P q.1.1} := by
    cases isEnd <;> exact (isOpen_lt continuous_const hx).inter (isOpen_lt hx continuous_const)
  exact hx_open.inter ((isOpen_and_prop (isOpen_lt hy continuous_const)).union
    (isOpen_and_prop (isOpen_lt continuous_const hy)))

private lemma mem_Ioo_of_cellKey_edge (G : RectGlueData) {p : Raw G} {e : Fin G.numEdges} {t : ℝ}
    (hk : G.cellKey p = .edge e t) : t ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨_, ⟨x, hx0, hx1⟩, ⟨y, hy0, hy1⟩⟩ := p; simp only [cellKey] at hk
  split_ifs at hk <;> cases hk <;>
    exact ⟨lt_of_le_of_ne (by assumption) (Ne.symm (by assumption)),
      lt_of_le_of_ne (by assumption) (by assumption)⟩

private lemma local_separatrices_vertex (G : RectGlueData) (v : Fin G.numVertices) :
    (G.foliation.plaqueSeparatrices (G.vertexOpen v) (G.vertexPt v)).ncard =
      G.foliation.prongs (G.vertexPt v) ∧
    G.foliation.plaqueSeparatrices (G.vertexOpen v) (G.vertexPt v) =
      (fun p : Fin G.numEdges × Bool ↦ G.edgeMap p.1 '' (orientUnit p.2 '' Set.Ioo 0 (1 / 3))) ''
        {p : Fin G.numEdges × Bool |
          G.isHoriz p.1 = true ∧ G.edgeMap p.1 (orientUnit p.2 0) = G.vertexPt v} := by
  let ι := {p : Fin G.numEdges × Bool //
    G.isHoriz p.1 = true ∧ (if p.2 then G.edgeEnd p.1 else G.edgeStart p.1) = v}
  let C : ι → Set G.Surface := fun p ↦ G.edgeMap p.1.1 '' (orientUnit p.1.2 '' Set.Ioo 0 (1 / 3))
  have hEndEq : ∀ p : Fin G.numEdges × Bool, G.edgeMap p.1 (orientUnit p.2 0) = G.vertexPt v ↔
      (if p.2 then G.edgeEnd p.1 else G.edgeStart p.1) = v := fun ⟨e, b⟩ ↦ by
    cases b <;> simp [G.edgeMap_zero, G.edgeMap_one, G.vertexPt_injective.eq_iff]
  have hcont_or : ∀ b : Bool, Continuous (orientUnit b) := fun b ↦ by
    cases b with | false => exact continuous_id | true => exact continuous_const.sub continuous_id
  have hmem_leaf_U : ∀ p : ι, G.edgeMap p.1.1 '' (orientUnit p.1.2 '' Set.Ico 0 (1 / 3)) ⊆
      G.foliation.leaf (G.vertexPt v) ∩ G.vertexOpen v := by
    rintro ⟨⟨e, b⟩, he, hve⟩ _ ⟨_, ⟨t, ⟨ht0, ht3⟩, rfl⟩, rfl⟩
    have hu_Icc := orientUnit_mem_Icc b ⟨ht0, by linarith⟩
    refine ⟨?_, ?_⟩
    · change G.leafKey (G.edgeMap e (orientUnit b t)) = G.leafKey (G.vertexPt v)
      rw [leafKey, leafKey, G.keyOf_edgeMap e hu_Icc, G.keyOf_vertexPt]
      have hcr : G.critComp (G.edgeStart e) = G.critComp v ∧
          G.critComp (G.edgeEnd e) = G.critComp v := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hve
        · exact ⟨by rw [hve], by rw [← G.critComp_horiz e he, hve]⟩
        · exact ⟨by rw [G.critComp_horiz e he, hve], by rw [hve]⟩
      split_ifs <;> simp [leafKeyOfKey, he, hcr.1, hcr.2]
    · rcases eq_or_ne t 0 with rfl | h0
      · rw [show G.edgeMap e (orientUnit b 0) = G.vertexPt v from (hEndEq (e, b)).mpr hve]
        simp [vertexOpen, G.keyOf_vertexPt, vertexOpenPred]
      · have hIoo := orientUnit_mem_Ioo b ⟨lt_of_le_of_ne ht0 h0.symm, by linarith⟩
        simp only [vertexOpen, Set.mem_ofPred_eq, G.keyOf_edgeMap_Ioo e hIoo, vertexOpenPred]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hve <;>
          simp only [orientUnit_false, orientUnit_true]
        · exact Or.inl ⟨ht3, hve⟩
        · exact Or.inr ⟨by linarith, hve⟩
  have hleaf_U_eq : G.foliation.leaf (G.vertexPt v) ∩ G.vertexOpen v =
      ⋃ p : ι, G.edgeMap p.1.1 '' (orientUnit p.1.2 '' Set.Ico 0 (1 / 3)) := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset hmem_leaf_U)
    intro q ⟨hql, hqU⟩; obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    simp only [foliation, Set.mem_ofPred_eq, leafKey, keyOf_mk, G.keyOf_vertexPt,
      leafKeyOfKey, vertexOpen] at hql hqU
    cases hk : G.cellKey p with
    | vertex w =>
      rw [hk] at hqU; obtain rfl : w = v := hqU
      obtain ⟨⟨e, b⟩, hmem⟩ := Finset.card_pos.mp (G.horizDeg_pos w)
      have ⟨he, hve⟩ := (Finset.mem_filter.mp hmem).2
      refine Set.mem_iUnion.mpr ⟨⟨(e, b), he, hve⟩, orientUnit b 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩,
        by rw [G.eq_iff_keyOf, keyOf_mk, hk, ← G.keyOf_vertexPt w]
           exact congr_arg G.keyOf ((hEndEq (e, b)).mpr hve)⟩
    | edge e t =>
      rw [hk] at hql hqU
      have he : G.isHoriz e = true := by
        cases h : G.isHoriz e with | false => simp [h] at hql | true => rfl
      have ht_Ioo := G.mem_Ioo_of_cellKey_edge hk
      rcases hqU with ⟨ht3, hvs⟩ | ⟨ht3, hve⟩
      · exact Set.mem_iUnion.mpr ⟨⟨(e, false), he, hvs⟩, t, ⟨t, ⟨ht_Ioo.1.le, ht3⟩, rfl⟩,
          by rw [G.eq_iff_keyOf, G.keyOf_edgeMap_Ioo e ht_Ioo, keyOf_mk, hk]⟩
      · exact Set.mem_iUnion.mpr ⟨⟨(e, true), he, hve⟩, t,
          ⟨1 - t, ⟨by linarith [ht_Ioo.2], by linarith⟩, by simp⟩,
          by rw [G.eq_iff_keyOf, G.keyOf_edgeMap_Ioo e ht_Ioo, keyOf_mk, hk]⟩
    | face _ _ _ => simp [hk] at hql
  have hplaque : G.foliation.plaqueComponent (G.vertexOpen v) (G.vertexPt v) =
      G.foliation.leaf (G.vertexPt v) ∩ G.vertexOpen v := by
    rw [SingularFoliation.plaqueComponent_def]
    refine IsPreconnected.connectedComponentIn ?_
      ⟨rfl, by simp [vertexOpen, G.keyOf_vertexPt, vertexOpenPred]⟩
    rw [hleaf_U_eq]
    exact isPreconnected_iUnion ⟨G.vertexPt v, Set.mem_iInter.mpr fun p ↦
      ⟨orientUnit p.1.2 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, (hEndEq p.1).mpr p.2.2⟩⟩ fun p ↦
      (isPreconnected_Ico.image _ (hcont_or p.1.2).continuousOn).image _
        (G.continuous_edgeMap p.1.1).continuousOn
  have hpunc_eq : (G.foliation.plaqueComponent (G.vertexOpen v) (G.vertexPt v)) \
      {G.vertexPt v} = ⋃ p : ι, C p := by
    rw [hplaque, hleaf_U_eq]; ext q
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_singleton_iff, C]
    constructor
    · rintro ⟨⟨p, _, ⟨t, ⟨ht0, ht3⟩, rfl⟩, rfl⟩, hne⟩
      exact ⟨p, orientUnit p.1.2 t, ⟨t, ⟨lt_of_le_of_ne ht0 fun h0 ↦
        hne (by rw [← h0]; exact (hEndEq p.1).mpr p.2.2), ht3⟩, rfl⟩, rfl⟩
    · rintro ⟨p, _, ⟨t, ⟨ht0, ht3⟩, rfl⟩, rfl⟩
      refine ⟨⟨p, orientUnit p.1.2 t, ⟨t, ⟨ht0.le, ht3⟩, rfl⟩, rfl⟩, fun hEq ↦ ?_⟩
      have hk := congr_arg G.keyOf hEq
      rw [G.keyOf_edgeMap_Ioo p.1.1 (orientUnit_mem_Ioo p.1.2 ⟨ht0, by linarith⟩),
        G.keyOf_vertexPt] at hk; cases hk
  have hC_ne : ∀ p : ι, (C p).Nonempty := fun p ↦
    ⟨_, orientUnit p.1.2 (1 / 6), ⟨1 / 6, ⟨by norm_num, by norm_num⟩, rfl⟩, rfl⟩
  have hC_disj : Pairwise fun p₁ p₂ : ι ↦ Disjoint (C p₁) (C p₂) := fun p₁ p₂ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases h₁ with ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩; rcases h₂ with ⟨_, ⟨t₂, ht₂, hEq⟩, hpt⟩
      have hk := congr_arg G.keyOf hpt
      rw [G.keyOf_edgeMap_Ioo _ (orientUnit_mem_Ioo _ ⟨ht₁.1, by linarith [ht₁.2]⟩),
        G.keyOf_edgeMap_Ioo _ (hEq ▸ orientUnit_mem_Ioo _ ⟨ht₂.1, by linarith [ht₂.2]⟩)] at hk
      rcases CellKey.edge.inj hk with ⟨heq_e, heq_u⟩; rw [← hEq] at heq_u
      have heq_b : p₂.1.2 = p₁.1.2 := by
        cases h1b : p₁.1.2 <;> cases h2b : p₂.1.2 <;>
          simp only [h1b, h2b, orientUnit_false, orientUnit_true] at heq_u <;>
          first | rfl | linarith [ht₁.2, ht₂.2]
      exact hne (Subtype.ext (Prod.ext heq_e.symm heq_b.symm))
  have hV_inter : ∀ p : ι,
      ((G.foliation.plaqueComponent (G.vertexOpen v) (G.vertexPt v)) \ {G.vertexPt v}) ∩
        G.halfEdgeOpen p.1.1 p.1.2 = C p := fun p ↦ by
    rw [hpunc_eq]; ext q
    simp only [Set.mem_inter_iff, Set.mem_iUnion, halfEdgeOpen, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨p', _, ⟨t, ht, rfl⟩, rfl⟩, hqV⟩
      rw [G.keyOf_edgeMap_Ioo _ (orientUnit_mem_Ioo _ ⟨ht.1, by linarith [ht.2]⟩)] at hqV
      have heq_b : p'.1.2 = p.1.2 := by
        cases h1b : p'.1.2 <;> cases h2b : p.1.2 <;>
          simp only [h1b, h2b, orientUnit_false, orientUnit_true] at hqV <;>
          first | rfl | linarith [ht.2, hqV.2.1, hqV.2.2]
      obtain rfl : p' = p := Subtype.ext (Prod.ext hqV.1 heq_b)
      exact ⟨orientUnit p'.1.2 t, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨⟨p, orientUnit p.1.2 t, ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
      rw [G.keyOf_edgeMap_Ioo _ (orientUnit_mem_Ioo _ ⟨ht.1, by linarith [ht.2]⟩)]
      refine ⟨rfl, ?_⟩
      cases p.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte, orientUnit_false, orientUnit_true]
      · exact ⟨ht.1, ht.2⟩
      · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsep_eq := components_eq_range_of_clopen_partition hpunc_eq hC_ne
    (fun p ↦ (isPreconnected_Ioo.image _ (hcont_or p.1.2).continuousOn).image _
      (G.continuous_edgeMap p.1.1).continuousOn)
    (fun p ↦ G.isOpen_halfEdgeOpen p.2.1 p.1.2) hV_inter hC_disj
  have hC_inj : Function.Injective C := fun p₁ p₂ hEq ↦ by_contra fun hne ↦
    let ⟨y, hy⟩ := hC_ne p₁; Set.disjoint_left.mp (hC_disj hne) hy (hEq ▸ hy)
  refine ⟨?_, ?_⟩
  · rw [SingularFoliation.plaqueSeparatrices_def, hsep_eq, Set.ncard_range_of_injective hC_inj,
      Nat.card_eq_fintype_card]
    simp only [foliation, G.keyOf_vertexPt, prongsOfKey, horizDeg, ι]; exact Fintype.card_subtype _
  · rw [SingularFoliation.plaqueSeparatrices_def, hsep_eq]; ext D
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, C, ι, Subtype.exists]
    exact ⟨fun ⟨p, ⟨he, hve⟩, h⟩ ↦ ⟨p, ⟨he, (hEndEq p).mpr hve⟩, h⟩,
      fun ⟨p, ⟨he, hve⟩, h⟩ ↦ ⟨p, ⟨he, (hEndEq p).mp hve⟩, h⟩⟩

open Classical in
private noncomputable def complex (G : RectGlueData) : FoliatedRectComplex G.foliation where
  vertices := Finset.univ.image G.vertexPt
  vertices_nonempty :=
    ⟨G.vertexPt ⟨0, G.numVertices_pos⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  singularities_subset := fun q hq ↦ by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    simp only [foliation, Set.mem_ofPred_eq, keyOf_mk] at hq
    cases hk : G.cellKey p with
    | vertex v => exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨v, Finset.mem_univ _, by rw [G.eq_iff_keyOf, G.keyOf_vertexPt]; exact hk.symm⟩)
    | edge _ _ | face _ _ _ => simp [hk, prongsOfKey] at hq
  numEdges := G.numEdges
  isHoriz := G.isHoriz
  edgeMap := G.edgeMap
  edgeMap_continuousOn e := (G.continuous_edgeMap e).continuousOn
  edgeMap_injOn_Ioo e t₁ ht₁ t₂ ht₂ hEq := by
    have hk := congr_arg G.keyOf hEq
    rw [G.keyOf_edgeMap_Ioo e ht₁, G.keyOf_edgeMap_Ioo e ht₂] at hk; exact (CellKey.edge.inj hk).2
  edgeMap_zero_mem e := by
    rw [G.edgeMap_zero]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  edgeMap_one_mem e := by
    rw [G.edgeMap_one]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  edgeMap_Ioo_disjoint_vertices e := Set.disjoint_left.mpr fun _ ⟨t, ht, h1⟩ hq₂ ↦ by
    subst h1; rcases Finset.mem_image.mp (Finset.mem_coe.mp hq₂) with ⟨v, _, hv⟩
    have hk := congr_arg G.keyOf hv; rw [G.keyOf_vertexPt, G.keyOf_edgeMap_Ioo e ht] at hk; cases hk
  edgeMap_Ioo_pairwiseDisjoint e₁ e₂ hne :=
    Set.disjoint_left.mpr fun _ ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩ ↦ hne <| (CellKey.edge.inj <| by
      simpa [G.keyOf_edgeMap_Ioo e₁ ht₁, G.keyOf_edgeMap_Ioo e₂ ht₂] using
        congr_arg G.keyOf (h1.trans h2.symm)).1
  numFaces := G.numFaces
  numFaces_pos := G.numFaces_pos
  faceMap := G.faceMap
  faceMap_continuousOn f := (G.continuous_faceMap f).continuousOn
  faceMap_injOn_Ioo f p₁ hp₁ p₂ hp₂ hEq := by
    have hk := congr_arg G.keyOf hEq
    rw [G.keyOf_faceMap_Ioo f hp₁.1 hp₁.2, G.keyOf_faceMap_Ioo f hp₂.1 hp₂.2] at hk
    rcases CellKey.face.inj hk with ⟨_, hx, hy⟩; exact Prod.ext hx hy
  faceMap_Ioo_pairwiseDisjoint f₁ f₂ hne :=
    Set.disjoint_left.mpr fun _ ⟨p₁, hp₁, h1⟩ ⟨p₂, hp₂, h2⟩ ↦ hne <| (CellKey.face.inj <| by
      simpa [G.keyOf_faceMap_Ioo f₁ hp₁.1 hp₁.2, G.keyOf_faceMap_Ioo f₂ hp₂.1 hp₂.2] using
        congr_arg G.keyOf (h1.trans h2.symm)).1
  faceMap_Ioo_disjoint_edges f e := Set.disjoint_left.mpr fun _ ⟨p, hp, h1⟩ ⟨t, ht, h2⟩ ↦ by
    have hk := congr_arg G.keyOf (h1.trans h2.symm)
    rw [G.keyOf_faceMap_Ioo f hp.1 hp.2, G.keyOf_edgeMap e ht] at hk; split_ifs at hk
  cover := Set.eq_univ_of_forall fun q ↦ by
    obtain ⟨⟨f, x, y⟩, rfl⟩ := Quotient.exists_rep q
    exact Set.mem_iUnion.mpr ⟨f, (x.1, y.1), ⟨x.2, y.2⟩, by simp only [faceMap, clampUnit_eq_self]⟩
  sideEdge := G.sideEdge
  sideRev _ _ := false
  faceMap_side f s t ht := by simpa using G.faceMap_side f s ht
  isHoriz_sideEdge := G.isHoriz_sideEdge
  card_incident_sides := G.card_incident_sides
  faceMap_horiz_mem_leaf f y hy x hx := by
    change G.leafKey (G.faceMap f (x, y)) = G.leafKey (G.faceMap f (0, y))
    rw [G.leafKey_faceMap f hx hy, G.leafKey_faceMap f ⟨le_rfl, zero_le_one⟩ hy]
  faceMap_vert_isTransverseArc f x hx a b ha hab hb := by
    have hIoo : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → a + (b - a) * t ∈ Set.Ioo (0 : ℝ) 1 :=
      fun ht ↦ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have hlinj : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
        G.leafKey (G.faceMap f (x, a + (b - a) * t₁)) =
          G.leafKey (G.faceMap f (x, a + (b - a) * t₂)) → t₁ = t₂ := fun ht₁ ht₂ hlk ↦ by
      have hy₁ := hIoo ht₁; have hy₂ := hIoo ht₂
      rw [G.leafKey_faceMap f hx ⟨hy₁.1.le, hy₁.2.le⟩,
        G.leafKey_faceMap f hx ⟨hy₂.1.le, hy₂.2.le⟩] at hlk
      simp only [hy₁.1.ne', hy₁.2.ne, hy₂.1.ne', hy₂.2.ne, ↓reduceIte, Sum.inr.injEq,
        Prod.mk.injEq] at hlk
      exact mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') (by linarith [hlk.2])
    refine SingularFoliation.IsTransverseArc.of_leaf_injOn
      ((G.continuous_faceMap f).comp (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
      (fun _ ht₁ _ ht₂ hEq ↦ hlinj ht₁ ht₂ (congr_arg G.leafKey hEq))
      (Set.disjoint_left.mpr fun _ ⟨t, ht, h1⟩ hq₂ ↦ by
        subst h1; have hyt := hIoo ⟨ht.1.le, ht.2.le⟩
        have hlk := G.leafKey_faceMap f hx ⟨hyt.1.le, hyt.2.le⟩
        simp only [hyt.1.ne', hyt.2.ne, ↓reduceIte] at hlk
        simp only [foliation, Set.mem_ofPred_eq] at hq₂
        cases hk : G.keyOf (G.faceMap f (x, a + (b - a) * t)) with
        | vertex _ => simp only [leafKey, hk, leafKeyOfKey] at hlk; cases hlk
        | edge _ _ | face _ _ _ => simp [hk, prongsOfKey] at hq₂)
      fun _ ht₁ _ ht₂ hleaf ↦ hlinj ht₁ ht₂ (show G.faceMap f _ ∈ G.foliation.leaf _ by
        dsimp only at hleaf; rw [← hleaf]; exact G.foliation.mem_leaf_self _)
  local_separatrices w hw := by
    rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
    obtain ⟨hcard, hsep⟩ := G.local_separatrices_vertex v
    exact ⟨G.vertexOpen v, G.isOpen_vertexOpen v,
      by simp [vertexOpen, G.keyOf_vertexPt, vertexOpenPred], hcard,
      1 / 3, by norm_num, by norm_num, hsep⟩

open Classical in
private lemma eulerChar_complex (G : RectGlueData) :
    G.complex.eulerChar = (G.numVertices : ℤ) - (G.numEdges : ℤ) + (G.numFaces : ℤ) := by
  simp only [FoliatedRectComplex.eulerChar_def, complex,
    Finset.card_image_of_injective _ G.vertexPt_injective, Finset.card_fin]
private lemma prongs_of_mem_singularities (G : RectGlueData) {k : ℕ}
    (hk : ∀ v : Fin G.numVertices, G.horizDeg v = k) {s : G.Surface}
    (hs : s ∈ G.foliation.singularities) : G.foliation.prongs s = k := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep s
  simp only [foliation, Set.mem_ofPred_eq, keyOf_mk] at hs ⊢
  cases h : G.cellKey p with
  | vertex v => exact hk v | edge _ _ | face _ _ _ => simp [h, prongsOfKey] at hs

end RectGlueData

private def torusOneGlue : RectGlueData := {
  numVertices := 1, numEdges := 2, numFaces := 1, numCritComps := 1, numCyls := 1
  numVertices_pos := le_rfl, numFaces_pos := le_rfl, isHoriz e := e.1 == 0
  edgeStart _ := 0, edgeEnd _ := 0, sideEdge _ s := if s.isHoriz then 0 else 1
  isHoriz_sideEdge := by decide, card_incident_sides := by decide, corner_bl := by decide
  corner_br := by decide, corner_tl := by decide, corner_tr := by decide, vertex_surj := by decide
  critComp _ := 0, horizCyl _ := 0, critComp_horiz := by decide, horizCyl_vert := by decide
  crit_adj := by decide, cyl_adj := by decide }
private def pillowcaseGlue : RectGlueData := {
  numVertices := 4, numEdges := 4, numFaces := 2, numCritComps := 2, numCyls := 1
  numVertices_pos := by decide, numFaces_pos := by decide, isHoriz e := e.1 < 2
  edgeStart e := match e.1 with | 0 => 0 | 1 => 2 | 2 => 0 | _ => 1
  edgeEnd e := match e.1 with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 3
  sideEdge _ s := match s with | .bottom => 0 | .top => 1 | .left => 2 | .right => 3
  isHoriz_sideEdge := by decide, card_incident_sides := by decide, corner_bl := by decide
  corner_br := by decide, corner_tl := by decide, corner_tr := by decide, vertex_surj := by decide
  critComp v := if v.1 < 2 then 0 else 1, horizCyl _ := 0, critComp_horiz := by decide
  horizCyl_vert := by decide, crit_adj := by decide, cyl_adj := by decide }
private def genusTwoGlue : RectGlueData := {
  numVertices := 1, numEdges := 6, numFaces := 3, numCritComps := 1, numCyls := 2
  numVertices_pos := le_rfl, numFaces_pos := by decide, isHoriz e := e.1 < 3
  edgeStart _ := 0, edgeEnd _ := 0
  sideEdge f s := match f.1, s with
    | 0, .bottom => 1 | 0, .top => 0 | 0, .left => 4 | 0, .right => 3
    | 1, .bottom | 1, .top => 2 | 1, .left => 3 | 1, .right => 4
    | _, .bottom => 0 | _, .top => 1 | _, .left | _, .right => 5
  isHoriz_sideEdge := by decide, card_incident_sides := by decide, corner_bl := by decide
  corner_br := by decide, corner_tl := by decide, corner_tr := by decide, vertex_surj := by decide
  critComp _ := 0, horizCyl f := if f.1 < 2 then 0 else 1, critComp_horiz := by decide
  horizCyl_vert := by decide, crit_adj := by decide, cyl_adj := by decide }

/-- The compact flat torus `T²` obtained from `[0, 1] × [0, 1]` by opposite-side gluing. -/
def torusSurface : Type := torusOneGlue.Surface

/-- The quotient topology on the compact flat torus `torusSurface`. -/
@[instance_reducible]
noncomputable def torusSurfaceTopology : TopologicalSpace torusSurface :=
  inferInstanceAs (TopologicalSpace torusOneGlue.Surface)
noncomputable instance instTopologicalSpaceTorusSurface : TopologicalSpace torusSurface :=
  torusSurfaceTopology

/-- The standard nonsingular horizontal foliation on the compact flat torus `torusSurface`. -/
noncomputable def torusHorizontalFoliation : SingularFoliation torusSurface :=
  torusOneGlue.foliation

/-- `Nontrivial` witness for `FoliatedRectComplex torusHorizontalFoliation` obtained by reversing
the parametrization of the horizontal edge on the `1`-square flat torus. -/
scoped instance instNontrivialFoliatedRectComplexTorus :
    Nontrivial (FoliatedRectComplex torusHorizontalFoliation) := by
  let C₁ : FoliatedRectComplex torusHorizontalFoliation := torusOneGlue.complex
  let e₀ : Fin C₁.numEdges := ⟨0, by change 0 < torusOneGlue.numEdges; decide⟩
  let em : Fin C₁.numEdges → ℝ → torusSurface := fun e t ↦
    if e = e₀ then C₁.edgeMap e (1 - t) else C₁.edgeMap e t
  have himg : ∀ {S : Set ℝ}, (∀ t ∈ S, 1 - t ∈ S) → ∀ e, em e '' S = C₁.edgeMap e '' S :=
    fun hS e ↦ Set.ext fun x ↦ by
      dsimp only [em]; split_ifs
      · exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨1 - t, hS t ht, h⟩,
          fun ⟨t, ht, h⟩ ↦ ⟨1 - t, hS t ht, by simpa using h⟩⟩
      · rfl
  have hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 - t ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let C₂ : FoliatedRectComplex torusHorizontalFoliation := { C₁ with
    edgeMap := em
    edgeMap_continuousOn := fun e ↦ by
      dsimp only [em]; split_ifs
      · exact (C₁.edgeMap_continuousOn e).comp
          (continuous_const.sub continuous_id).continuousOn hIcc
      · exact C₁.edgeMap_continuousOn e
    edgeMap_injOn_Ioo := fun e t₁ ht₁ t₂ ht₂ h ↦ by
      dsimp only [em] at h; split_ifs at h
      · have := C₁.edgeMap_injOn_Ioo e (hIoo _ ht₁) (hIoo _ ht₂) h; linarith
      · exact C₁.edgeMap_injOn_Ioo e ht₁ ht₂ h
    edgeMap_zero_mem := fun e ↦ by
      dsimp only [em]; split_ifs
      · simpa using C₁.edgeMap_one_mem e
      · exact C₁.edgeMap_zero_mem e
    edgeMap_one_mem := fun e ↦ by
      dsimp only [em]; split_ifs
      · simpa using C₁.edgeMap_zero_mem e
      · exact C₁.edgeMap_one_mem e
    edgeMap_Ioo_disjoint_vertices := fun e ↦ himg hIoo e ▸ C₁.edgeMap_Ioo_disjoint_vertices e
    edgeMap_Ioo_pairwiseDisjoint := fun e₁ e₂ hne ↦ by
      change Disjoint (em e₁ '' Set.Ioo 0 1) (em e₂ '' Set.Ioo 0 1)
      rw [himg hIoo, himg hIoo]; exact C₁.edgeMap_Ioo_pairwiseDisjoint hne
    faceMap_Ioo_disjoint_edges := fun f e ↦ himg hIcc e ▸ C₁.faceMap_Ioo_disjoint_edges f e
    sideRev := fun f s ↦ if C₁.sideEdge f s = e₀ then !C₁.sideRev f s else C₁.sideRev f s
    faceMap_side := fun f s t ht ↦ by
      rw [C₁.faceMap_side f s t ht]; dsimp only [em]
      by_cases h : C₁.sideEdge f s = e₀
      · simp only [h, ↓reduceIte]; cases C₁.sideRev f s <;> simp [orientUnit]
      · simp [h]
    local_separatrices := fun v hv ↦ by
      obtain ⟨U, hU, hvU, hcard, ε, hε0, hε1, hsep⟩ := C₁.local_separatrices v hv
      refine ⟨U, hU, hvU, hcard, ε, hε0, hε1, hsep.trans ?_⟩
      let φ : Fin C₁.numEdges × Bool → Fin C₁.numEdges × Bool :=
        fun p ↦ (p.1, if p.1 = e₀ then !p.2 else p.2)
      have hφ_inv : ∀ p, φ (φ p) = p := fun ⟨e, b⟩ ↦ by dsimp [φ]; split_ifs <;> simp
      have hφ : ∀ p t, em p.1 (orientUnit p.2 t) = C₁.edgeMap (φ p).1 (orientUnit (φ p).2 t) :=
        fun ⟨e, b⟩ t ↦ by dsimp only [em, φ]; split_ifs <;> cases b <;> simp [orientUnit]
      have hray : ∀ p, em p.1 '' (orientUnit p.2 '' Set.Ioo 0 ε) =
          C₁.edgeMap (φ p).1 '' (orientUnit (φ p).2 '' Set.Ioo 0 ε) := fun p ↦ by
        simp only [← Set.image_comp]; exact Set.image_congr fun t _ ↦ hφ p t
      ext D; simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨p, ⟨hp1, hp2⟩, hD⟩ ↦ ⟨φ p, ⟨hp1, by rw [hφ, hφ_inv]; exact hp2⟩,
          by rw [hray, hφ_inv]; exact hD⟩,
        fun ⟨p, ⟨hp1, hp2⟩, hD⟩ ↦ ⟨φ p, ⟨hp1, (hφ p 0).symm.trans hp2⟩, (hray p).symm.trans hD⟩⟩ }
  refine ⟨C₁, C₂, fun h ↦ ?_⟩
  have hpt : C₁.edgeMap e₀ (1 / 4) = C₂.edgeMap e₀ (1 / 4) :=
    (show ∀ {C : FoliatedRectComplex torusHorizontalFoliation} (hC : C₁ = C),
      C₁.edgeMap e₀ (1 / 4) = C.edgeMap ⟨0, hC ▸ e₀.2⟩ (1 / 4) by rintro _ rfl; rfl) h
  have hk := congr_arg torusOneGlue.keyOf hpt
  have h1 : C₁.edgeMap e₀ (1 / 4) = torusOneGlue.edgeMap ⟨0, by decide⟩ (1 / 4) := rfl
  have h2 : C₂.edgeMap e₀ (1 / 4) = torusOneGlue.edgeMap ⟨0, by decide⟩ (1 - 1 / 4) := by
    simp [C₂, em]; rfl
  rw [h1, h2, torusOneGlue.keyOf_edgeMap_Ioo _ ⟨by norm_num, by norm_num⟩,
    torusOneGlue.keyOf_edgeMap_Ioo _ ⟨by norm_num, by norm_num⟩] at hk
  have := (RectGlueData.CellKey.edge.inj hk).2; norm_num at this

/-- Concrete compact closed-surface realizations of `FoliatedRectComplex`: the `2`-square pillowcase
sphere (`χ = 2`, four `1`-prong spines), the `1`-square flat torus (`χ = 0`, nonsingular), and the
`3`-square L-shaped genus-`2` surface (`χ = -2`, one `6`-prong singularity). -/
theorem exists_foliatedRectComplex_sphere_torus_genusTwo :
    (∃ (S : Type) (_ : TopologicalSpace S) (F : SingularFoliation S) (C : FoliatedRectComplex F),
      C.eulerChar = 2 ∧ ∀ s ∈ F.singularities, F.prongs s = 1) ∧
    (∃ (S : Type) (_ : TopologicalSpace S) (F : SingularFoliation S) (C : FoliatedRectComplex F),
      C.eulerChar = 0 ∧ ∀ s ∈ F.singularities, F.prongs s ≠ 1) ∧
    (∃ (S : Type) (_ : TopologicalSpace S) (F : SingularFoliation S) (C : FoliatedRectComplex F),
      C.eulerChar = 2 - 2 * (2 : ℤ)) :=
  ⟨⟨pillowcaseGlue.Surface, inferInstance, pillowcaseGlue.foliation, pillowcaseGlue.complex,
      by rw [pillowcaseGlue.eulerChar_complex]; norm_num [pillowcaseGlue],
      fun _ hs ↦ pillowcaseGlue.prongs_of_mem_singularities (by decide) hs⟩,
    ⟨torusOneGlue.Surface, inferInstance, torusOneGlue.foliation, torusOneGlue.complex,
      by rw [torusOneGlue.eulerChar_complex]; norm_num [torusOneGlue],
      fun _ hs ↦ by
        rw [torusOneGlue.prongs_of_mem_singularities (k := 2) (by decide) hs]; omega⟩,
    ⟨genusTwoGlue.Surface, inferInstance, genusTwoGlue.foliation, genusTwoGlue.complex,
      by rw [genusTwoGlue.eulerChar_complex]; norm_num [genusTwoGlue]⟩⟩

end WitnessesAndComplexes

end Dynamics
