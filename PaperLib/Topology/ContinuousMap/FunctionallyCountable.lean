module

public import PaperLib.Topology.Cardinal.Defs
public import PaperLib.Topology.Compactness.Pseudocompact
public import PaperLib.Topology.InfiniteDimensionalManifolds.DiscreteCells
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Topology.TietzeExtension

/-!
# Functionally Countable Spaces, Discrete Countable Chain Condition, and Countable Extent

This module develops functionally countable topological spaces
(`TopologicalSpace.IsFunctionallyCountable`), limit points of indexed families of subsets
(`TopologicalSpace.IsFamilyLimitPoint`) extending `TopologicalSpace.IsDiscreteFamily` from
`PaperLib.Topology.InfiniteDimensionalManifolds.DiscreteCells`, the discrete countable chain
condition DCCC (`TopologicalSpace.HasDiscreteCCC`), and countable extent
(`TopologicalSpace.HasCountableExtent`).

All results are proved in ZFC (formalized under standard Lean axioms) without the Continuum
Hypothesis or unnecessary separation
axioms:
- `IsFunctionallyCountable.of_compl_diagonal` proves that functional countability of the
  complement of the diagonal $(X \times X) \setminus \Delta_X$ implies functional countability of
  $X$ for *every* topological space $X$.
- `isDiscreteFamily_iff_pairwise_disjoint_closure_and_no_limitPoint` characterizes
  `TopologicalSpace.IsDiscreteFamily` via pairwise disjointness of closures and absence of family
  limit points in arbitrary topological spaces.
- `IsFunctionallyCountable.hasDiscreteCCC` proves Tkachuk's theorem that every completely regular
  functionally countable space satisfies DCCC (`HasDiscreteCCC`), using cardinal trichotomy
  against $|\mathbb{R}| = \mathfrak{c}$ to avoid any dependence on CH or universe restrictions.
- `IsFunctionallyCountable.hasCountableExtent` proves via the Tietze extension theorem that every
  normal functionally countable space has countable extent (`HasCountableExtent`).

## Main declarations

- `TopologicalSpace.IsFunctionallyCountable`, `TopologicalSpace.isFunctionallyCountable_def`,
  `TopologicalSpace.isFunctionallyCountable_iff`,
  `TopologicalSpace.IsFunctionallyCountable.countable_range`,
  `TopologicalSpace.IsFunctionallyCountable.countable_image`,
  `TopologicalSpace.IsFunctionallyCountable.of_continuous_surjective`,
  `Homeomorph.isFunctionallyCountable_iff`,
  `TopologicalSpace.IsFunctionallyCountable.of_countable`,
  `TopologicalSpace.IsFunctionallyCountable.of_compl_diagonal`,
  `TopologicalSpace.isFunctionallyCountable_nat`,
  `TopologicalSpace.isFunctionallyCountable_rat`,
  `TopologicalSpace.not_isFunctionallyCountable_real`,
  `TopologicalSpace.not_isFunctionallyCountable_of_preconnectedSpace_of_exists_continuous_ne`,
  `TopologicalSpace.not_isFunctionallyCountable_of_connectedSpace_normalSpace`: functionally
  countable spaces, permanence properties, connected obstructions, and witnesses.
- `TopologicalSpace.IsFamilyLimitPoint`, `TopologicalSpace.isFamilyLimitPoint_def`,
  `TopologicalSpace.isFamilyLimitPoint_iff`,
  `TopologicalSpace.IsFamilyLimitPoint.mono`,
  `TopologicalSpace.IsFamilyLimitPoint.of_homeomorph`,
  `Homeomorph.isFamilyLimitPoint_iff`,
  `TopologicalSpace.IsDiscreteFamily.pairwise_disjoint_closure`,
  `TopologicalSpace.IsDiscreteFamily.not_isFamilyLimitPoint`,
  `TopologicalSpace.exists_open_nhd_subsingleton_of_not_isFamilyLimitPoint`,
  `TopologicalSpace.isDiscreteFamily_iff_pairwise_disjoint_closure_and_no_limitPoint`,
  `TopologicalSpace.isDiscreteFamily_preimage_of_nhds`,
  `TopologicalSpace.isDiscreteFamily_preimage_of_pairwise_disjoint_closure`,
  `TopologicalSpace.isFamilyLimitPoint_inv_nat_zero_real`,
  `TopologicalSpace.not_isFamilyLimitPoint_nat_real`: limit points of set families,
  characterization and preimage criteria for discrete families, and witnesses on $\mathbb{R}$.
- `TopologicalSpace.HasDiscreteCCC`, `TopologicalSpace.hasDiscreteCCC_def`,
  `TopologicalSpace.hasDiscreteCCC_iff`,
  `TopologicalSpace.HasDiscreteCCC.countable_index`,
  `TopologicalSpace.hasDiscreteCCC_iff_forall_indexed`,
  `TopologicalSpace.not_hasDiscreteCCC_of_uncountable_discreteFamily`,
  `TopologicalSpace.HasDiscreteCCC.of_hasSuslinProperty`,
  `TopologicalSpace.HasDiscreteCCC.of_secondCountableTopology`,
  `Homeomorph.hasDiscreteCCC_iff`,
  `TopologicalSpace.IsFunctionallyCountable.hasDiscreteCCC`,
  `TopologicalSpace.not_isFunctionallyCountable_of_uncountable_discreteFamily`,
  `TopologicalSpace.hasDiscreteCCC_real`,
  `TopologicalSpace.not_hasDiscreteCCC_discrete_real`: the discrete countable chain condition,
  universe-polymorphic indexed formulations, comparison with the Suslin property, Tkachuk's
  implication for completely regular spaces, and witnesses.
- `TopologicalSpace.HasCountableExtent`, `TopologicalSpace.hasCountableExtent_def`,
  `TopologicalSpace.hasCountableExtent_iff`,
  `TopologicalSpace.HasCountableExtent.of_countable`,
  `TopologicalSpace.HasCountableExtent.of_secondCountableTopology`,
  `TopologicalSpace.HasCountableExtent.isClosed_subtype`,
  `Homeomorph.hasCountableExtent_iff`,
  `TopologicalSpace.IsFunctionallyCountable.hasCountableExtent`,
  `TopologicalSpace.hasCountableExtent_real`,
  `TopologicalSpace.not_hasCountableExtent_discrete_real`: countable extent, closed-subspace
  heredity, homeomorphism invariance, Tietze-extension implication for normal functionally
  countable spaces, and witnesses.
-/

@[expose] public section

namespace TopologicalSpace

open Cardinal Function Set Topology

universe u v

private lemma exists_uncountable_range_real {α : Type u} (h : ¬ Countable α) :
    ∃ r : α → ℝ, ¬ (Set.range r).Countable := by
  classical
  rcases le_total (Cardinal.lift.{0, u} #α) (Cardinal.lift.{u, 0} #ℝ) with hle | hle
  · obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp hle
    refine ⟨f, fun hcnt ↦ h ?_⟩
    have : Countable (Set.range f) := hcnt.to_subtype
    exact Function.Injective.countable
      (f := fun a ↦ (⟨f a, Set.mem_range_self a⟩ : Set.range f))
      fun a b hab ↦ f.injective (congrArg Subtype.val hab)
  · obtain ⟨g⟩ := Cardinal.lift_mk_le'.mp hle
    refine ⟨Function.invFun g, fun hcnt ↦ ?_⟩
    have hsurj : Function.Surjective (Function.invFun g) := fun t ↦
      ⟨g t, Function.leftInverse_invFun g.injective t⟩
    have huniv : (Set.univ : Set ℝ).Countable := by
      rwa [← hsurj.range_eq]
    exact not_countable_iff.mpr inferInstance (Set.countable_univ_iff.mp huniv)

/-! ### Functionally countable spaces -/

section FunctionallyCountable

/-- A topological space $X$ is *functionally countable* if every continuous real-valued function
$f : X \to \mathbb{R}$ has countable range. -/
def IsFunctionallyCountable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → (Set.range f).Countable

/-- Definitional unfolding of `TopologicalSpace.IsFunctionallyCountable`. -/
lemma isFunctionallyCountable_def (X : Type*) [TopologicalSpace X] :
    IsFunctionallyCountable X = ∀ f : X → ℝ, Continuous f → (Set.range f).Countable :=
  rfl

@[simp, grind =]
lemma isFunctionallyCountable_iff {X : Type*} [TopologicalSpace X] :
    IsFunctionallyCountable X ↔ ∀ f : X → ℝ, Continuous f → (Set.range f).Countable :=
  Iff.rfl

/-- Every continuous real-valued function on a functionally countable space has countable range. -/
lemma IsFunctionallyCountable.countable_range {X : Type*} [TopologicalSpace X]
    (hX : IsFunctionallyCountable X) {f : X → ℝ} (hf : Continuous f) :
    (Set.range f).Countable :=
  hX f hf

/-- Every continuous real-valued function on a functionally countable space maps every subset
$s \subseteq X$ to a countable set of reals. -/
theorem IsFunctionallyCountable.countable_image {X : Type*} [TopologicalSpace X]
    (hX : IsFunctionallyCountable X) {f : X → ℝ} (hf : Continuous f) (s : Set X) :
    (f '' s).Countable :=
  (hX f hf).mono (Set.image_subset_range f s)

/-- Continuous surjections preserve `TopologicalSpace.IsFunctionallyCountable`. -/
theorem IsFunctionallyCountable.of_continuous_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsFunctionallyCountable X)
    {g : X → Y} (hg_cont : Continuous g) (hg_surj : Function.Surjective g) :
    IsFunctionallyCountable Y := fun f hf ↦ by
  have hcomp : (Set.range (f ∘ g)).Countable := hX (f ∘ g) (hf.comp hg_cont)
  rwa [Set.range_comp, hg_surj.range_eq, Set.image_univ] at hcomp

/-- Homeomorphic topological spaces simultaneously satisfy or fail
`TopologicalSpace.IsFunctionallyCountable`. -/
theorem _root_.Homeomorph.isFunctionallyCountable_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsFunctionallyCountable X ↔ IsFunctionallyCountable Y :=
  ⟨fun hX ↦ hX.of_continuous_surjective e.continuous e.surjective,
    fun hY ↦ hY.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Every countable topological space is functionally countable. -/
theorem IsFunctionallyCountable.of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    IsFunctionallyCountable X :=
  fun f _ ↦ Set.countable_range f

/-- For any topological space $X$ (without separation axioms), if the complement of the diagonal
$(X \times X) \setminus \Delta_X$ is functionally countable, then $X$ is functionally countable. -/
theorem IsFunctionallyCountable.of_compl_diagonal {X : Type*} [TopologicalSpace X]
    (h : IsFunctionallyCountable ↥(Set.diagonal X)ᶜ) : IsFunctionallyCountable X := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · exact IsFunctionallyCountable.of_countable X
  · obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
    intro f hf
    let g : ↥(Set.diagonal X)ᶜ → ℝ := fun p ↦ f p.1.1
    have hg : Continuous g := hf.comp (continuous_fst.comp continuous_subtype_val)
    refine (h g hg).mono ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = x₀
    · exact ⟨⟨(x₀, x₁), hne⟩, by simp only [g, hx]⟩
    · exact ⟨⟨(x, x₀), hx⟩, rfl⟩

/-- Non-vacuity witness: $\mathbb{N}$ is functionally countable. -/
theorem isFunctionallyCountable_nat : IsFunctionallyCountable ℕ :=
  IsFunctionallyCountable.of_countable ℕ

/-- Non-vacuity witness: $\mathbb{Q}$ is functionally countable. -/
theorem isFunctionallyCountable_rat : IsFunctionallyCountable ℚ :=
  IsFunctionallyCountable.of_countable ℚ

/-- Non-tautology witness: $\mathbb{R}$ is not functionally countable. -/
theorem not_isFunctionallyCountable_real : ¬ IsFunctionallyCountable ℝ := by
  intro h
  have huniv : (Set.univ : Set ℝ).Countable := by
    simpa only [Set.range_id] using h id continuous_id
  exact not_countable_iff.mpr inferInstance (Set.countable_univ_iff.mp huniv)

/-- A preconnected space admitting a nonconstant continuous real-valued function is not
functionally countable, by the intermediate value theorem. -/
theorem not_isFunctionallyCountable_of_preconnectedSpace_of_exists_continuous_ne
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (hf : ∃ f : X → ℝ, Continuous f ∧ ∃ a b : X, f a ≠ f b) :
    ¬ IsFunctionallyCountable X := by
  intro hX
  obtain ⟨f, hf_cont, a, b, hne⟩ := hf
  have hcnt : (Set.range f).Countable := hX f hf_cont
  have hpre : IsPreconnected (Set.range f) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image f hf_cont.continuousOn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Set.Icc (f a) (f b) ⊆ Set.range f :=
      hpre.Icc_subset ⟨a, rfl⟩ ⟨b, rfl⟩
    exact (not_le_of_gt hlt) (Cardinal.Real.Icc_countable_iff.mp (hcnt.mono hsub))
  · have hsub : Set.Icc (f b) (f a) ⊆ Set.range f :=
      hpre.Icc_subset ⟨b, rfl⟩ ⟨a, rfl⟩
    exact (not_le_of_gt hgt) (Cardinal.Real.Icc_countable_iff.mp (hcnt.mono hsub))

/-- Every nontrivial connected normal $T_1$ space fails to be functionally countable. -/
theorem not_isFunctionallyCountable_of_connectedSpace_normalSpace
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [Nontrivial X]
    [NormalSpace X] [T1Space X] : ¬ IsFunctionallyCountable X := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨f, hfa, hfb, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := a)) (isClosed_singleton (x := b))
    (Set.disjoint_singleton.mpr hab)
  refine not_isFunctionallyCountable_of_preconnectedSpace_of_exists_continuous_ne
    ⟨f, f.continuous, a, b, ?_⟩
  rw [hfa (Set.mem_singleton a), hfb (Set.mem_singleton b)]
  exact zero_ne_one

end FunctionallyCountable

/-! ### Limit points and discrete families -/

section LimitPointsAndDiscreteFamilies

/-- A point $x \in X$ is a *limit point* (accumulation point) of a family of subsets
`A : ι → Set X` if every open neighborhood of $x$ meets `A i` for infinitely many indices
$i \in \iota$. -/
def IsFamilyLimitPoint {X ι : Type*} [TopologicalSpace X] (A : ι → Set X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → {i : ι | (U ∩ A i).Nonempty}.Infinite

/-- Definitional unfolding of `TopologicalSpace.IsFamilyLimitPoint`. -/
lemma isFamilyLimitPoint_def {X ι : Type*} [TopologicalSpace X] (A : ι → Set X) (x : X) :
    IsFamilyLimitPoint A x =
      ∀ U : Set X, IsOpen U → x ∈ U → {i : ι | (U ∩ A i).Nonempty}.Infinite :=
  rfl

@[simp, grind =]
lemma isFamilyLimitPoint_iff {X ι : Type*} [TopologicalSpace X] (A : ι → Set X) (x : X) :
    IsFamilyLimitPoint A x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → {i : ι | (U ∩ A i).Nonempty}.Infinite :=
  Iff.rfl

/-- Passing to larger subsets preserves `TopologicalSpace.IsFamilyLimitPoint`. -/
theorem IsFamilyLimitPoint.mono {X ι : Type*} [TopologicalSpace X] {A B : ι → Set X} {x : X}
    (hAB : ∀ i, A i ⊆ B i) (h : IsFamilyLimitPoint A x) : IsFamilyLimitPoint B x := by
  intro U hU hxU
  refine (h U hU hxU).mono fun i hi ↦ ?_
  obtain ⟨y, hyU, hyA⟩ := hi
  exact ⟨y, hyU, hAB i hyA⟩

/-- Pushing a family forward along a homeomorphism preserves
`TopologicalSpace.IsFamilyLimitPoint`. -/
theorem IsFamilyLimitPoint.of_homeomorph {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : ι → Set X} {x : X} (h : IsFamilyLimitPoint A x) (e : X ≃ₜ Y) :
    IsFamilyLimitPoint (fun i ↦ e '' A i) (e x) := by
  intro V hV hxV
  have hinf := h (e ⁻¹' V) (hV.preimage e.continuous) hxV
  refine hinf.mono fun i hi ↦ ?_
  obtain ⟨a, haV, haA⟩ := hi
  exact ⟨e a, haV, a, haA, rfl⟩

/-- Homeomorphism invariance of `TopologicalSpace.IsFamilyLimitPoint`. -/
theorem _root_.Homeomorph.isFamilyLimitPoint_iff {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (A : ι → Set X) (x : X) :
    IsFamilyLimitPoint (fun i ↦ e '' A i) (e x) ↔ IsFamilyLimitPoint A x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_homeomorph e⟩
  simpa only [Set.image_image, Homeomorph.symm_apply_apply, Set.image_id'] using
    h.of_homeomorph e.symm

/-- Every discrete family of subsets has pairwise disjoint closures. -/
theorem IsDiscreteFamily.pairwise_disjoint_closure {X ι : Type*} [TopologicalSpace X]
    {A : ι → Set X} (hA : IsDiscreteFamily A) :
    Pairwise (Disjoint on fun i ↦ _root_.closure (A i)) :=
  hA.closure.pairwise_disjoint

/-- A discrete family of subsets has no family limit point. -/
theorem IsDiscreteFamily.not_isFamilyLimitPoint {X ι : Type*} [TopologicalSpace X]
    {A : ι → Set X} (hA : IsDiscreteFamily A) (x : X) : ¬ IsFamilyLimitPoint A x := by
  intro hlim
  obtain ⟨V, hV, hxV, hsub⟩ := (isDiscreteFamily_iff A).mp hA x
  exact hlim V hV hxV hsub.finite

/-- If a family `A : ι → Set X` has pairwise disjoint closures and $x \in X$ is not a family limit
point of `A`, then $x$ has an open neighborhood meeting at most one member of `A`. -/
theorem exists_open_nhd_subsingleton_of_not_isFamilyLimitPoint {X ι : Type*} [TopologicalSpace X]
    {A : ι → Set X} (hdisj : Pairwise (Disjoint on fun i ↦ closure (A i))) {x : X}
    (hlim : ¬ IsFamilyLimitPoint A x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Set.Subsingleton {i : ι | (V ∩ A i).Nonempty} := by
  rw [isFamilyLimitPoint_iff] at hlim
  push Not at hlim
  obtain ⟨U, hU, hxU, hfin⟩ := hlim
  let T : Set ι := {i : ι | (U ∩ A i).Nonempty ∧ x ∉ closure (A i)}
  have hTfin : T.Finite := hfin.subset fun i hi ↦ hi.1
  let K : Set X := ⋃ i ∈ T, closure (A i)
  have hKclosed : IsClosed K := hTfin.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hxK : x ∉ K := by
    simp only [K, Set.mem_iUnion, exists_prop, not_exists, not_and]
    exact fun i hi ↦ hi.2
  refine ⟨U ∩ Kᶜ, hU.inter hKclosed.isOpen_compl, ⟨hxU, hxK⟩, fun i hi j hj ↦ ?_⟩
  have hmem : ∀ k, ((U ∩ Kᶜ) ∩ A k).Nonempty → x ∈ closure (A k) := by
    intro k hk
    by_contra hxk
    obtain ⟨y, ⟨hyU, hyKc⟩, hyAk⟩ := hk
    exact hyKc (Set.mem_biUnion (⟨⟨y, hyU, hyAk⟩, hxk⟩ : k ∈ T) (subset_closure hyAk))
  by_contra hij
  exact Set.disjoint_left.mp (hdisj hij) (hmem i hi) (hmem j hj)

/-- A family of subsets `A : ι → Set X` is discrete if and only if the closures `closure (A i)`
are pairwise disjoint and `A` has no family limit point in $X$. -/
theorem isDiscreteFamily_iff_pairwise_disjoint_closure_and_no_limitPoint
    {X ι : Type*} [TopologicalSpace X] {A : ι → Set X} :
    IsDiscreteFamily A ↔
      Pairwise (Disjoint on fun i ↦ closure (A i)) ∧ ∀ x : X, ¬ IsFamilyLimitPoint A x :=
  ⟨fun hA ↦ ⟨hA.pairwise_disjoint_closure, hA.not_isFamilyLimitPoint⟩,
    fun ⟨hdisj, hnolim⟩ ↦ (isDiscreteFamily_iff A).mpr fun x ↦
      exists_open_nhd_subsingleton_of_not_isFamilyLimitPoint hdisj (hnolim x)⟩

/-- If $f : X \to Y$ is continuous and every $f(x)$ has a neighborhood meeting at most one member
of `A`, then the preimage family `fun i ↦ f ⁻¹' A i` is discrete in $X$. -/
theorem isDiscreteFamily_preimage_of_nhds {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {A : ι → Set Y}
    (h : ∀ x : X, ∃ W ∈ 𝓝 (f x), Set.Subsingleton {i : ι | (W ∩ A i).Nonempty}) :
    IsDiscreteFamily (fun i ↦ f ⁻¹' A i) :=
  (isDiscreteFamily_iff _).mpr fun x ↦ by
    obtain ⟨W, hW, hsub⟩ := h x
    obtain ⟨U, hUW, hUopen, hfxU⟩ := mem_nhds_iff.mp hW
    refine ⟨f ⁻¹' U, hUopen.preimage hf, hfxU, hsub.anti fun i hi ↦ ?_⟩
    obtain ⟨y, hyU, hyA⟩ := hi
    exact ⟨f y, hUW hyU, hyA⟩

/-- If `A : ι → Set Y` has pairwise disjoint closures, $g : X \to Y$ is continuous, and no point
of the range of $g$ is a family limit point of `A`, then `fun i ↦ g ⁻¹' A i` is a discrete family
in $X$. -/
theorem isDiscreteFamily_preimage_of_pairwise_disjoint_closure {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A : ι → Set Y}
    (hdisj : Pairwise (Disjoint on fun i ↦ closure (A i)))
    {g : X → Y} (hg : Continuous g) (hnolim : ∀ x : X, ¬ IsFamilyLimitPoint A (g x)) :
    IsDiscreteFamily (fun i ↦ g ⁻¹' A i) :=
  isDiscreteFamily_preimage_of_nhds hg fun x ↦ by
    obtain ⟨V, hVopen, hgxV, hsub⟩ :=
      exists_open_nhd_subsingleton_of_not_isFamilyLimitPoint hdisj (hnolim x)
    exact ⟨V, hVopen.mem_nhds hgxV, hsub⟩

/-- Non-vacuity witness: $0 \in \mathbb{R}$ is a family limit point of the singleton family
$\{\{1 / (n + 1)\} \mid n \in \mathbb{N}\}$. -/
theorem isFamilyLimitPoint_inv_nat_zero_real :
    IsFamilyLimitPoint (fun n : ℕ ↦ ({1 / ((n : ℝ) + 1)} : Set ℝ)) 0 := by
  intro U hU h0U
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  have hsub : Set.Ici N ⊆ {n : ℕ | (U ∩ ({1 / ((n : ℝ) + 1)} : Set ℝ)).Nonempty} := by
    intro n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      rw [one_div, inv_lt_comm₀ hpos hε]
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmem : 1 / ((n : ℝ) + 1) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact hlt
    exact ⟨1 / ((n : ℝ) + 1), hball hmem, rfl⟩
  exact (Set.Ici_infinite N).mono hsub

/-- Non-tautology witness: no point $x \in \mathbb{R}$ is a family limit point of the discrete
singleton family $\{\{n\} \mid n \in \mathbb{N}\}$. -/
theorem not_isFamilyLimitPoint_nat_real (x : ℝ) :
    ¬ IsFamilyLimitPoint (fun n : ℕ ↦ ({(n : ℝ)} : Set ℝ)) x := by
  have hdisc : IsDiscreteFamily (fun n : ℕ ↦ ({(n : ℝ)} : Set ℝ)) :=
    (isDiscreteFamily_iff _).mpr fun y ↦ by
      refine ⟨Set.Ioo (y - 1 / 2) (y + 1 / 2), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
      intro m hm n hn
      obtain ⟨_, ⟨hmy1, hmy2⟩, rfl⟩ := hm
      obtain ⟨_, ⟨hnz1, hnz2⟩, rfl⟩ := hn
      have h1 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ) + 1)
      have h2 : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ) + 1)
      omega
  exact hdisc.not_isFamilyLimitPoint x

end LimitPointsAndDiscreteFamilies

/-! ### Discrete countable chain condition (DCCC) -/

section DiscreteCCC

/-- A topological space $X$ satisfies the *discrete countable chain condition* (DCCC) if every
discrete family of nonempty open subsets of $X$ is countable. -/
def HasDiscreteCCC (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), IsDiscreteFamily (Subtype.val : 𝒰 → Set X) →
    (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.Countable

/-- Definitional unfolding of `TopologicalSpace.HasDiscreteCCC`. -/
lemma hasDiscreteCCC_def (X : Type u) [TopologicalSpace X] :
    HasDiscreteCCC X =
      ∀ 𝒰 : Set (Set X), IsDiscreteFamily (Subtype.val : 𝒰 → Set X) →
        (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.Countable :=
  rfl

@[simp, grind =]
lemma hasDiscreteCCC_iff {X : Type u} [TopologicalSpace X] :
    HasDiscreteCCC X ↔
      ∀ 𝒰 : Set (Set X), IsDiscreteFamily (Subtype.val : 𝒰 → Set X) →
        (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.Countable :=
  Iff.rfl

/-- In a space satisfying `TopologicalSpace.HasDiscreteCCC`, every discrete family of nonempty
open sets indexed by an arbitrary type `ι : Type v` (in any universe) has countable index set. -/
theorem HasDiscreteCCC.countable_index {X : Type u} [TopologicalSpace X]
    (hX : HasDiscreteCCC X) {ι : Type v} {U : ι → Set X}
    (hdisc : IsDiscreteFamily U) (hopen : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty) : Countable ι := by
  have hinj : Function.Injective U := by
    intro i j hij
    by_contra hne_ij
    obtain ⟨x, hx⟩ := hne i
    exact Set.disjoint_left.mp (hdisc.pairwise_disjoint hne_ij) hx (hij ▸ hx)
  let 𝒰 : Set (Set X) := Set.range U
  have h𝒰_disc : IsDiscreteFamily (Subtype.val : 𝒰 → Set X) :=
    (isDiscreteFamily_iff _).mpr fun x ↦ by
      obtain ⟨V, hV, hxV, hsub⟩ := (isDiscreteFamily_iff U).mp hdisc x
      refine ⟨V, hV, hxV, fun A hA B hB ↦ ?_⟩
      rcases A with ⟨_, i, rfl⟩
      rcases B with ⟨_, j, rfl⟩
      exact Subtype.ext (congrArg U (hsub hA hB))
  have h𝒰_open : ∀ W ∈ 𝒰, IsOpen W ∧ W.Nonempty := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hopen i, hne i⟩
  have : Countable 𝒰 := (hX 𝒰 h𝒰_disc h𝒰_open).to_subtype
  exact Function.Injective.countable (f := fun i ↦ (⟨U i, Set.mem_range_self i⟩ : 𝒰))
    fun i j hij ↦ hinj (congrArg Subtype.val hij)

/-- Indexed characterization of `TopologicalSpace.HasDiscreteCCC`. -/
theorem hasDiscreteCCC_iff_forall_indexed {X : Type u} [TopologicalSpace X] :
    HasDiscreteCCC X ↔
      ∀ (ι : Type u) (U : ι → Set X), IsDiscreteFamily U →
        (∀ i, IsOpen (U i) ∧ (U i).Nonempty) → Countable ι :=
  ⟨fun hX _ _ hdisc hne ↦ hX.countable_index hdisc (fun i ↦ (hne i).1) (fun i ↦ (hne i).2),
    fun h 𝒰 hdisc hne ↦
      Set.countable_coe_iff.mp (h ↥𝒰 Subtype.val hdisc fun ⟨U, hU⟩ ↦ hne U hU)⟩

/-- A space admitting a discrete family of nonempty open sets indexed by an uncountable type
`ι : Type v` (in any universe) fails `TopologicalSpace.HasDiscreteCCC`. -/
theorem not_hasDiscreteCCC_of_uncountable_discreteFamily {X : Type u} [TopologicalSpace X]
    {ι : Type v} [Uncountable ι] {U : ι → Set X} (hdisc : IsDiscreteFamily U)
    (hopen : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) : ¬ HasDiscreteCCC X :=
  fun hX ↦ not_countable_iff.mpr inferInstance (hX.countable_index hdisc hopen hne)

/-- Every space with the Suslin property (`TopologicalSpace.HasSuslinProperty`) satisfies
`TopologicalSpace.HasDiscreteCCC`. -/
theorem HasDiscreteCCC.of_hasSuslinProperty {X : Type u} [TopologicalSpace X]
    (hX : HasSuslinProperty X) : HasDiscreteCCC X := by
  intro 𝒰 hdisc hopen
  have hcell : IsCellularFamily 𝒰 := by
    refine isCellularFamily_iff.mpr ⟨hopen, fun U hU V hV hne ↦ ?_⟩
    exact hdisc.pairwise_disjoint (show (⟨U, hU⟩ : 𝒰) ≠ ⟨V, hV⟩ from fun h ↦
      hne (congrArg Subtype.val h))
  exact Set.countable_coe_iff.mp <| Cardinal.mk_le_aleph0_iff.mp <|
    (card_le_cellularity_of_isCellularFamily hcell).trans (hasSuslinProperty_iff.mp hX)

/-- Every second-countable topological space satisfies `TopologicalSpace.HasDiscreteCCC`. -/
theorem HasDiscreteCCC.of_secondCountableTopology (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] : HasDiscreteCCC X :=
  HasDiscreteCCC.of_hasSuslinProperty (HasSuslinProperty.of_secondCountableTopology X)

/-- Homeomorphic topological spaces (possibly in different universes) simultaneously satisfy or
fail `TopologicalSpace.HasDiscreteCCC`. -/
theorem _root_.Homeomorph.hasDiscreteCCC_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasDiscreteCCC X ↔ HasDiscreteCCC Y := by
  have hfwd : ∀ {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B],
      (A ≃ₜ B) → HasDiscreteCCC A → HasDiscreteCCC B := by
    intro A B _ _ φ hA 𝒱 hdisc hopen
    have hdisc' : IsDiscreteFamily (fun V : 𝒱 ↦ φ.symm '' V.1) := hdisc.of_homeomorph φ.symm
    exact Set.countable_coe_iff.mp <| hA.countable_index hdisc'
      (fun V ↦ φ.symm.isOpenMap _ (hopen V.1 V.2).1)
      (fun V ↦ (hopen V.1 V.2).2.image _)
  exact ⟨hfwd e, fun hY ↦ by
    intro 𝒰 hdisc hopen
    have hdisc' : IsDiscreteFamily (fun U : 𝒰 ↦ e '' U.1) := hdisc.of_homeomorph e
    exact Set.countable_coe_iff.mp <| hY.countable_index hdisc'
      (fun U ↦ e.isOpenMap _ (hopen U.1 U.2).1)
      (fun U ↦ (hopen U.1 U.2).2.image _)⟩

/-- Every completely regular functionally countable space satisfies the discrete countable chain
condition (`TopologicalSpace.HasDiscreteCCC`). -/
theorem IsFunctionallyCountable.hasDiscreteCCC {X : Type u} [TopologicalSpace X]
    [CompletelyRegularSpace X] (hX : IsFunctionallyCountable X) : HasDiscreteCCC X := by
  classical
  intro 𝒰 hdisc hopen
  by_contra hncnt
  have hncnt_sub : ¬ Countable ↥𝒰 := mt Set.countable_coe_iff.mpr hncnt
  obtain ⟨r, hr⟩ := exists_uncountable_range_real hncnt_sub
  choose x₀ hx₀ using fun U : 𝒰 ↦ (hopen U.1 U.2).2
  have hbump : ∀ U : 𝒰, ∃ ψ : X → ℝ, Continuous ψ ∧ ψ (x₀ U) = 1 ∧
      ∀ y : X, y ∉ U.1 → ψ y = 0 := fun U ↦ by
    obtain ⟨g, hg_cont, hgx, hgU⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen (x₀ U) U.1 (hopen U.1 U.2).1 (hx₀ U)
    refine ⟨fun y ↦ 1 - (g y : ℝ),
      continuous_const.sub (continuous_subtype_val.comp hg_cont), ?_, fun y hy ↦ ?_⟩
    · dsimp only; rw [hgx]; norm_num
    · dsimp only; have h1 : g y = 1 := hgU hy; rw [h1]; norm_num
  choose ψ hψ_cont hψ_one hψ_zero using hbump
  let F : X → ℝ := fun y ↦
    if h : ∃ U : 𝒰, y ∈ U.1 then r (Classical.choose h) * ψ (Classical.choose h) y else 0
  have hF_unique : ∀ {U : 𝒰} {y : X}, y ∈ U.1 → F y = r U * ψ U y := by
    intro U y hy
    have hex : ∃ W : 𝒰, y ∈ W.1 := ⟨U, hy⟩
    dsimp only [F]
    rw [dite_eq_left hex]
    have heq : Classical.choose hex = U := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisc.pairwise_disjoint hne) (Classical.choose_spec hex) hy
    rw [heq]
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨V, hV_open, hxV, hV_sub⟩ := (isDiscreteFamily_iff _).mp hdisc x
    by_cases hhit : ∃ U : 𝒰, (V ∩ U.1).Nonempty
    · obtain ⟨U₀, hU₀⟩ := hhit
      have hEq : Set.EqOn F (fun y ↦ r U₀ * ψ U₀ y) V := by
        intro y hyV
        by_cases hyU₀ : y ∈ U₀.1
        · exact hF_unique hyU₀
        · have hnone : ¬ ∃ U : 𝒰, y ∈ U.1 := by
            rintro ⟨U, hyU⟩
            have hUU₀ : U = U₀ := hV_sub ⟨y, hyV, hyU⟩ hU₀
            exact hyU₀ (hUU₀ ▸ hyU)
          dsimp only [F]
          rw [dite_eq_right hnone, hψ_zero U₀ y hyU₀, mul_zero]
      exact (continuous_const.mul (hψ_cont U₀)).continuousAt.congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hxV, hEq.symm⟩)
    · have hEq : Set.EqOn F (fun _ ↦ 0) V := by
        intro y hyV
        have hnone : ¬ ∃ U : 𝒰, y ∈ U.1 := fun ⟨U, hyU⟩ ↦ hhit ⟨U, y, hyV, hyU⟩
        dsimp only [F]
        exact dite_eq_right hnone
      exact continuousAt_const.congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hxV, hEq.symm⟩)
  have hsub : Set.range r ⊆ Set.range F := by
    rintro _ ⟨U, rfl⟩
    refine ⟨x₀ U, ?_⟩
    rw [hF_unique (hx₀ U), hψ_one U, mul_one]
  exact hr ((hX F hF_cont).mono hsub)

/-- A completely regular space admitting a discrete family of nonempty open sets indexed by an
uncountable type `ι : Type v` (in any universe) is not functionally countable. -/
theorem not_isFunctionallyCountable_of_uncountable_discreteFamily {X : Type u}
    [TopologicalSpace X] [CompletelyRegularSpace X] {ι : Type v} [Uncountable ι]
    {U : ι → Set X} (hdisc : IsDiscreteFamily U) (hopen : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty) : ¬ IsFunctionallyCountable X :=
  fun hX ↦ not_hasDiscreteCCC_of_uncountable_discreteFamily hdisc hopen hne hX.hasDiscreteCCC

/-- Non-vacuity witness: $\mathbb{R}$ satisfies `TopologicalSpace.HasDiscreteCCC`. -/
theorem hasDiscreteCCC_real : HasDiscreteCCC ℝ :=
  HasDiscreteCCC.of_hasSuslinProperty hasSuslinProperty_real

/-- Non-tautology witness: $\mathbb{R}$ equipped with the discrete topology fails
`TopologicalSpace.HasDiscreteCCC`. -/
theorem not_hasDiscreteCCC_discrete_real : ¬ @HasDiscreteCCC ℝ ⊥ := by
  let : TopologicalSpace ℝ := ⊥
  refine not_hasDiscreteCCC_of_uncountable_discreteFamily (U := fun x : ℝ ↦ ({x} : Set ℝ))
    ?_ (fun _ ↦ trivial) (fun x ↦ ⟨x, rfl⟩)
  refine (isDiscreteFamily_iff _).mpr fun x ↦ ?_
  refine ⟨{x}, trivial, rfl, fun y hy z hz ↦ ?_⟩
  obtain ⟨_, rfl, rfl⟩ := hy
  obtain ⟨_, rfl, rfl⟩ := hz
  rfl

end DiscreteCCC

/-! ### Countable extent -/

section CountableExtent

/-- A topological space $X$ has *countable extent* if every closed discrete subspace of $X$ is
countable. -/
def HasCountableExtent (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, IsClosed D → DiscreteTopology ↥D → D.Countable

/-- Definitional unfolding of `TopologicalSpace.HasCountableExtent`. -/
lemma hasCountableExtent_def (X : Type*) [TopologicalSpace X] :
    HasCountableExtent X = ∀ D : Set X, IsClosed D → DiscreteTopology ↥D → D.Countable :=
  rfl

@[simp, grind =]
lemma hasCountableExtent_iff {X : Type*} [TopologicalSpace X] :
    HasCountableExtent X ↔ ∀ D : Set X, IsClosed D → DiscreteTopology ↥D → D.Countable :=
  Iff.rfl

/-- Every countable topological space has countable extent. -/
theorem HasCountableExtent.of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    HasCountableExtent X :=
  fun D _ _ ↦ Set.to_countable D

/-- Every second-countable topological space has countable extent. -/
theorem HasCountableExtent.of_secondCountableTopology (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] : HasCountableExtent X := fun D _ _ ↦ by
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense ↥D
  have hs_univ : s = Set.univ := by
    rw [← (isClosed_discrete s).closure_eq]
    exact hs_dense.closure_eq
  exact Set.countable_coe_iff.mp (Set.countable_univ_iff.mp (hs_univ ▸ hs_cnt))

/-- Countable extent is hereditary to closed subspaces. -/
theorem HasCountableExtent.isClosed_subtype {X : Type*} [TopologicalSpace X]
    (hX : HasCountableExtent X) {F : Set X} (hF : IsClosed F) :
    HasCountableExtent ↥F := by
  intro D hD_closed hD_disc
  have himg_closed : IsClosed (Subtype.val '' D : Set X) :=
    hF.isClosedEmbedding_subtypeVal.isClosedMap _ hD_closed
  have himg_disc : DiscreteTopology ↥(Subtype.val '' D : Set X) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, ⟨x, hxD, rfl⟩⟩
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
      (discreteTopology_iff_isOpen_singleton.mp hD_disc ⟨x, hxD⟩)
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU_open
    refine isOpen_induced_iff.mpr ⟨V, hV_open, ?_⟩
    ext ⟨y, ⟨z, hzD, rfl⟩⟩
    have hmem : (z : X) ∈ V ↔ z = x := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] using
        Set.ext_iff.mp hU_eq ⟨z, hzD⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hmem.trans ⟨fun h ↦ by subst h; rfl,
      fun h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hcnt : (Subtype.val '' D : Set X).Countable := hX _ himg_closed himg_disc
  have : Countable ↥(Subtype.val '' D : Set X) := hcnt.to_subtype
  exact Set.countable_coe_iff.mp <| Function.Injective.countable
    (f := fun d : ↥D ↦ (⟨d.1.1, d.1, d.2, rfl⟩ : ↥(Subtype.val '' D : Set X)))
    fun a b hab ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj hab))

private lemma hasCountableExtent_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : HasCountableExtent X) (e : X ≃ₜ Y) :
    HasCountableExtent Y := by
  intro D hD_closed hD_disc
  have hpre_closed : IsClosed (e ⁻¹' D) := hD_closed.preimage e.continuous
  have hpre_disc : DiscreteTopology ↥(e ⁻¹' D) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, hx⟩
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
      (discreteTopology_iff_isOpen_singleton.mp hD_disc ⟨e x, hx⟩)
    refine isOpen_induced_iff.mpr ⟨e ⁻¹' U, hU_open.preimage e.continuous, ?_⟩
    ext ⟨y, hy⟩
    have hmem : e y ∈ U ↔ e y = e x := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] using
        Set.ext_iff.mp hU_eq ⟨e y, hy⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
    exact hmem.trans e.injective.eq_iff
  have hpre_cnt : (e ⁻¹' D).Countable := hX (e ⁻¹' D) hpre_closed hpre_disc
  simpa only [Set.image_preimage_eq _ e.surjective] using hpre_cnt.image e

/-- Homeomorphic topological spaces simultaneously satisfy or fail
`TopologicalSpace.HasCountableExtent`. -/
theorem _root_.Homeomorph.hasCountableExtent_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasCountableExtent X ↔ HasCountableExtent Y :=
  ⟨fun hX ↦ hasCountableExtent_of_homeomorph hX e,
    fun hY ↦ hasCountableExtent_of_homeomorph hY e.symm⟩

/-- Every normal functionally countable space has countable extent, by the Tietze extension
theorem. -/
theorem IsFunctionallyCountable.hasCountableExtent {X : Type*} [TopologicalSpace X]
    [NormalSpace X] (hX : IsFunctionallyCountable X) : HasCountableExtent X := by
  intro D hD_closed hD_disc
  by_contra hncnt
  have hncnt_sub : ¬ Countable ↥D := mt Set.countable_coe_iff.mpr hncnt
  obtain ⟨r, hr⟩ := exists_uncountable_range_real hncnt_sub
  let f : C(↥D, ℝ) := ⟨r, continuous_of_discreteTopology⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hD_closed f
  have hsub : Set.range r ⊆ Set.range g := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x.1, ?_⟩
    exact congrArg (fun h : C(↥D, ℝ) ↦ h x) hg
  exact hr ((hX g g.continuous).mono hsub)

/-- Non-vacuity witness: $\mathbb{R}$ has countable extent. -/
theorem hasCountableExtent_real : HasCountableExtent ℝ :=
  HasCountableExtent.of_secondCountableTopology ℝ

/-- Non-tautology witness: $\mathbb{R}$ equipped with the discrete topology does not have
countable extent. -/
theorem not_hasCountableExtent_discrete_real : ¬ @HasCountableExtent ℝ ⊥ := by
  let : TopologicalSpace ℝ := ⊥
  intro h
  have hdisc : DiscreteTopology ↥(Set.univ : Set ℝ) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨a, ha⟩
    refine isOpen_induced_iff.mpr ⟨{a}, trivial, ?_⟩
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
  have huniv : (Set.univ : Set ℝ).Countable := h Set.univ isClosed_univ hdisc
  exact not_countable_iff.mpr inferInstance (Set.countable_univ_iff.mp huniv)

end CountableExtent

end TopologicalSpace
