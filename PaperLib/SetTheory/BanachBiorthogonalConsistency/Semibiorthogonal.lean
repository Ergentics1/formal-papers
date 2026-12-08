module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Compactum
public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Topology.Connected.Lindenstrauss
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.UrysohnsLemma

/-!
# Scattered Spaces, Semibiorthogonal Systems, and Kunen Compacta

This module develops the topological, functional-analytic, and cardinal-invariant (in Lean with
standard axioms) infrastructure bridging scattered compacta, semibiorthogonal and
almost-biorthogonal systems, and Kunen compacta:

1. **Scattered topological spaces**: we define `TopologicalSpace.IsScatteredSpace` (every nonempty
   subset has an isolated point in its subspace topology), prove stability under discrete
   topologies, topological embeddings, homeomorphisms, and one-point compactifications of discrete
   spaces, show that nonempty spaces without isolated points are non-scattered, and exhibit
   concrete positive (`Fin 2`, `OnePoint ℕ`) and negative (`[0, 1]`) witnesses.
2. **Semibiorthogonal and almost-biorthogonal systems**: we define
   `NormedSpace.IsSemibiorthogonal` (half-biorthogonal real systems with $f_i(x_j) \ge 0$ for
   $i < j$) and `NormedSpace.IsAlmostBiorthogonal` ($f_i(x_i) = 1$ and $\|f_i(x_j)\| < \varepsilon$
   for $i \ne j$), prove that linearly ordered half-biorthogonal and semibiorthogonal systems as
   well as $\varepsilon$-almost-biorthogonal systems with $\varepsilon < 1$ are countable in every
   separable normed space, and provide concrete separation witnesses on $\mathbb{R}^2$.
3. **Cardinal-invariant bridges and scattered dual/semibiorthogonal theorems**: we connect
   `SeparableSpace`, `IsHereditarilySeparable`, `SecondCountableTopology`, and `MetrizableSpace`
   to `topologicalDensity`, `hereditaryDensity`, and `topologicalWeight`, prove
   $d(C(K, \mathbb{R})^*) = \#K$ for every infinite compact Hausdorff space $K$ whose Dirac
   functionals have norm-dense real linear span, prove Rudin's atomic dual theorem (every compact
   Hausdorff scattered space has norm-dense Dirac span in $C(K, \mathbb{R})^*$, hence
   $d(C(K, \mathbb{R})^*) = \#K$ when infinite), and prove that every uncountable compact Hausdorff
   scattered space $K$ admits an $\omega_1$-indexed semibiorthogonal Dirac system in
   $C(K, \mathbb{R})$ via transfinite isolated-point peeling and Urysohn's lemma.
4. **Kunen compactum predicate and structural consequences (under standard Lean axioms)**: we
   define `ContinuousMap.IsKunenCompactum` purely topologically (compact Hausdorff scattered space
   of weight and cardinality $\aleph_1$ whose finite powers $K^n$ are hereditarily separable) and
   derive its functional-analytic consequences under standard Lean axioms (norm-dense Dirac span,
   $d(C(K, \mathbb{R})) = d(C(K, \mathbb{R})^*) = \aleph_1$, nonseparability of
   $C(K, \mathbb{R})$, non-metrizability of $K$, $hd(K^n) \le \aleph_0$, countability of every
   continuous biorthogonal system in $C(K, \mathbb{R})$, and existence of an $\omega_1$-indexed
   semibiorthogonal Dirac system) along with negative witnesses on second-countable spaces,
   $[0, 1]$, and `Fin 2`.
5. **Base-case and sharpness witnesses for $d(C(K, \mathbb{R})) > \aleph_1$**: on the one-point
   compactification $K = \mathrm{OnePoint}(\omega_2)$ of the discrete space $\omega_2$ we prove
   $\aleph_1 < d(C(K, \mathbb{R}))$ and construct an explicit $\omega_1$-indexed semibiorthogonal
   Dirac system in ZFC, contrasted with $d(C([0, 1], \mathbb{R})) \le \aleph_0$ and the absence of
   any $\omega_1$-indexed semibiorthogonal system in $C([0, 1], \mathbb{R})$.

## Main declarations

- `TopologicalSpace.IsScatteredSpace`, `TopologicalSpace.IsScatteredSpace.of_discreteTopology`,
  `Topology.IsEmbedding.isScatteredSpace`, `Homeomorph.isScatteredSpace_iff`,
  `TopologicalSpace.isScatteredSpace_onePoint_of_discreteTopology`,
  `TopologicalSpace.not_isScatteredSpace_of_perfect_nonempty`,
  `TopologicalSpace.not_isScatteredSpace_unitInterval`
- `NormedSpace.IsSemibiorthogonal`, `NormedSpace.IsBiorthogonal.isSemibiorthogonal`,
  `NormedSpace.IsSemibiorthogonal.comp_strictMono`,
  `NormedSpace.IsHalfBiorthogonal.countable_of_separableSpace`,
  `NormedSpace.IsSemibiorthogonal.countable_of_separableSpace`
- `NormedSpace.IsAlmostBiorthogonal`, `NormedSpace.IsBiorthogonal.isAlmostBiorthogonal`,
  `NormedSpace.IsAlmostBiorthogonal.countable_of_separableSpace`
- `TopologicalSpace.separableSpace_iff_topologicalDensity_le_aleph0`,
  `TopologicalSpace.aleph_one_le_topologicalDensity_iff_not_separableSpace`,
  `TopologicalSpace.isHereditarilySeparable_iff_hereditaryDensity_le_aleph0`,
  `TopologicalSpace.not_secondCountableTopology_of_aleph0_lt_topologicalWeight`,
  `TopologicalSpace.not_metrizableSpace_of_compact_aleph0_lt_topologicalWeight`,
  `ContinuousMap.topologicalDensity_strongDual_eq_mk_of_diracSpan_dense`,
  `TopologicalSpace.IsScatteredSpace.topologicalClosure_span_range_evalCLM`,
  `ContinuousMap.topologicalDensity_strongDual_eq_mk_of_isScatteredSpace`,
  `ContinuousMap.exists_omega_one_isSemibiorthogonal_of_isScatteredSpace`
- `ContinuousMap.IsKunenCompactum`,
  `ContinuousMap.IsKunenCompactum.topologicalClosure_span_range_evalCLM`,
  `ContinuousMap.IsKunenCompactum.topologicalDensity_continuousMap`,
  `ContinuousMap.IsKunenCompactum.topologicalDensity_strongDual`,
  `ContinuousMap.IsKunenCompactum.not_separableSpace_continuousMap`,
  `ContinuousMap.IsKunenCompactum.not_metrizableSpace`,
  `ContinuousMap.IsKunenCompactum.hereditaryDensity_pi_le_aleph0`,
  `ContinuousMap.IsKunenCompactum.countable_of_isBiorthogonal`,
  `ContinuousMap.IsKunenCompactum.exists_omega_one_isSemibiorthogonal`,
  `ContinuousMap.not_isKunenCompactum_of_secondCountable`
- `ContinuousMap.aleph_one_lt_topologicalDensity_onePoint_omega_two`,
  `ContinuousMap.exists_omega_one_isSemibiorthogonal_onePoint_omega_two`,
  `ContinuousMap.topologicalDensity_continuousMap_unitInterval_le_aleph0`,
  `ContinuousMap.not_exists_omega_one_isSemibiorthogonal_unitInterval`
-/

@[expose] public section

open Cardinal Filter Set Topology

universe u v

/-! ### Scattered topological spaces -/

namespace TopologicalSpace

section Scattered

/-- A topological space `X` is **scattered** if every nonempty subset `s : Set X` contains a point
that is isolated in the subspace topology on `s`. -/
def IsScatteredSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, s.Nonempty → ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ U ∩ s = {x}

/-- Definitional unfolding of `TopologicalSpace.IsScatteredSpace`. -/
theorem isScatteredSpace_def (X : Type*) [TopologicalSpace X] :
    IsScatteredSpace X =
      ∀ s : Set X, s.Nonempty → ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ U ∩ s = {x} := rfl

/-- Characterization of `TopologicalSpace.IsScatteredSpace`. -/
@[simp, grind =]
theorem isScatteredSpace_iff {X : Type*} [TopologicalSpace X] :
    IsScatteredSpace X ↔
      ∀ s : Set X, s.Nonempty → ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ U ∩ s = {x} := Iff.rfl

/-- Every discrete topological space is scattered. -/
theorem IsScatteredSpace.of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : IsScatteredSpace X := by
  intro s ⟨x, hxs⟩
  refine ⟨x, hxs, {x}, isOpen_discrete {x}, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro rfl
  exact hxs

end Scattered

end TopologicalSpace

/-- Scatteredness pulls back along any topological embedding `f : X → Y`. -/
theorem Topology.IsEmbedding.isScatteredSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsEmbedding f)
    (hY : TopologicalSpace.IsScatteredSpace Y) : TopologicalSpace.IsScatteredSpace X := by
  intro s hs
  obtain ⟨y, hy, V, hV_open, hV_inter⟩ := hY (f '' s) (hs.image f)
  obtain ⟨x, hxs, rfl⟩ := hy
  refine ⟨x, hxs, f ⁻¹' V, hV_open.preimage hf.continuous, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun ⟨hzV, hzs⟩ ↦ ?_, fun hzx ↦ ?_⟩
  · have hfz : f z ∈ V ∩ f '' s := ⟨hzV, z, hzs, rfl⟩
    rw [hV_inter, Set.mem_singleton_iff] at hfz
    exact hf.injective hfz
  · rw [hzx]
    exact ⟨(hV_inter.symm ▸ Set.mem_singleton (f x)).1, hxs⟩

/-- Scatteredness is invariant under homeomorphisms. -/
theorem Homeomorph.isScatteredSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopologicalSpace.IsScatteredSpace X ↔ TopologicalSpace.IsScatteredSpace Y :=
  ⟨fun h ↦ e.symm.isEmbedding.isScatteredSpace h, fun h ↦ e.isEmbedding.isScatteredSpace h⟩

namespace TopologicalSpace

/-- The one-point compactification `OnePoint α` of any discrete space `α` is scattered. -/
theorem isScatteredSpace_onePoint_of_discreteTopology {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] : IsScatteredSpace (OnePoint α) := by
  intro s hs
  by_cases hfin : ∃ a : α, (a : OnePoint α) ∈ s
  · obtain ⟨a, has⟩ := hfin
    have hopen : IsOpen ({(a : OnePoint α)} : Set (OnePoint α)) := by
      rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
      exact isOpen_discrete _
    refine ⟨(a : OnePoint α), has, {(a : OnePoint α)}, hopen, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    exact has
  · push Not at hfin
    have hs_eq : s = {(OnePoint.infty : OnePoint α)} := by
      ext y
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hys ↦ ?_, fun hy ↦ ?_⟩
      · cases y with
        | infty => rfl
        | coe a => exact absurd hys (hfin a)
      · obtain ⟨z, hzs⟩ := hs
        cases z with
        | infty => exact hy ▸ hzs
        | coe a => exact absurd hzs (hfin a)
    exact ⟨OnePoint.infty, hs_eq.symm ▸ Set.mem_singleton _, Set.univ, isOpen_univ,
      by rw [Set.univ_inter, hs_eq]⟩

/-- A nonempty topological space with no isolated points is not scattered. -/
theorem not_isScatteredSpace_of_perfect_nonempty {X : Type*} [TopologicalSpace X] [Nonempty X]
    (h : ∀ x : X, ¬ IsOpen ({x} : Set X)) : ¬ IsScatteredSpace X := by
  intro hS
  obtain ⟨x, -, U, hU_open, hU_eq⟩ := hS Set.univ Set.univ_nonempty
  rw [Set.inter_univ] at hU_eq
  exact h x (hU_eq ▸ hU_open)

/-- Positive `[Nontrivial]` witness: the finite discrete space `Fin 2` is scattered. -/
theorem isScatteredSpace_fin_two : IsScatteredSpace (Fin 2) :=
  IsScatteredSpace.of_discreteTopology (Fin 2)

/-- Positive `[Nontrivial]` infinite witness: the one-point compactification `OnePoint ℕ` of the
discrete space `ℕ` is scattered. -/
theorem isScatteredSpace_onePoint_discrete : IsScatteredSpace (OnePoint ℕ) :=
  isScatteredSpace_onePoint_of_discreteTopology

/-- Negative sharpness witness: the closed unit interval `[0, 1] ⊆ ℝ` has no isolated points and
is therefore not scattered. -/
theorem not_isScatteredSpace_unitInterval : ¬ IsScatteredSpace (Set.Icc (0 : ℝ) 1) := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  refine not_isScatteredSpace_of_perfect_nonempty fun x hopen ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x (Set.mem_singleton x)
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hstep : ∀ y : Set.Icc (0 : ℝ) 1, |y.1 - x.1| = δ → False := fun y hy ↦ by
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hy]; exact hδ_lt
    have hy_eq : y = x := Set.mem_singleton_iff.mp (hball hy_ball)
    subst hy_eq
    simp at hy
    linarith
  by_cases hx : x.1 ≤ 1 / 2
  · exact hstep ⟨x.1 + δ, by linarith [x.2.1], by linarith⟩
      (by rw [add_sub_cancel_left, abs_of_pos hδ_pos])
  · push Not at hx
    exact hstep ⟨x.1 - δ, by linarith, by linarith [x.2.2]⟩
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos])

end TopologicalSpace

/-! ### Semibiorthogonal and almost-biorthogonal systems -/

namespace NormedSpace

private lemma countable_of_norm_layered_sep {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace.SeparableSpace E]
    {x : ι → E} {f : ι → StrongDual 𝕜 E} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ i j : ι, i ≠ j → c ≤ ‖f i‖ * ‖x i - x j‖ ∨ c ≤ ‖f j‖ * ‖x i - x j‖) :
    Countable ι := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hD_cnt.to_subtype
  let B : ℕ → Set ι := fun n ↦ {i : ι | ‖f i‖ ≤ (n + 1 : ℝ)}
  have hcover : (⋃ n : ℕ, B n) = Set.univ := by
    ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖f i‖
    exact ⟨n, hn.trans (by linarith)⟩
  have hB_cnt : ∀ n : ℕ, (B n).Countable := fun n ↦ by
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    let δ : ℝ := c / (n + 1 : ℝ)
    have hδ : 0 < δ := div_pos hc hpos
    have hpick : ∀ i : B n, ∃ d : D, dist d.1 (x i.1) < δ / 2 := fun i ↦ by
      obtain ⟨d, hd_ball, hdD⟩ :=
        hD_dense.inter_open_nonempty (Metric.ball (x i.1) (δ / 2)) Metric.isOpen_ball
          ⟨x i.1, Metric.mem_ball_self (half_pos hδ)⟩
      exact ⟨⟨d, hdD⟩, Metric.mem_ball.mp hd_ball⟩
    choose φ hφ using hpick
    have hinj : Function.Injective φ := fun i j hij ↦ by
      by_contra hne
      have hdist : δ ≤ dist (x i.1) (x j.1) := by
        rw [dist_eq_norm, div_le_iff₀' hpos]
        rcases hsep i.1 j.1 (Subtype.coe_ne_coe.mpr hne) with h1 | h2
        · exact h1.trans (mul_le_mul_of_nonneg_right i.2 (norm_nonneg _))
        · exact h2.trans (mul_le_mul_of_nonneg_right j.2 (norm_nonneg _))
      have htri := dist_triangle (x i.1) (φ i).1 (x j.1)
      have h1 : dist (x i.1) (φ i).1 < δ / 2 := dist_comm (φ i).1 (x i.1) ▸ hφ i
      have h2 : dist (φ i).1 (x j.1) < δ / 2 := hij ▸ hφ j
      linarith
    have : Countable (B n) := hinj.countable
    exact Set.countable_coe_iff.mp inferInstance
  exact Set.countable_univ_iff.mp (hcover ▸ Set.countable_iUnion hB_cnt)

section Semibiorthogonal

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LT ι]

/-- An indexed pair `(x, f)` in `E × StrongDual ℝ E` over a type equipped with `<` is
**semibiorthogonal** if it is half-biorthogonal (`f i (x i) = 1` and `f i (x j) = 0` for `j < i`)
and satisfies `0 ≤ f i (x j)` whenever `i < j`. -/
def IsSemibiorthogonal (x : ι → E) (f : ι → StrongDual ℝ E) : Prop :=
  IsHalfBiorthogonal x f ∧ ∀ i j : ι, i < j → 0 ≤ f i (x j)

/-- Definitional unfolding of `NormedSpace.IsSemibiorthogonal`. -/
theorem isSemibiorthogonal_def (x : ι → E) (f : ι → StrongDual ℝ E) :
    IsSemibiorthogonal x f = (IsHalfBiorthogonal x f ∧ ∀ i j : ι, i < j → 0 ≤ f i (x j)) := rfl

/-- Characterization of `NormedSpace.IsSemibiorthogonal`. -/
@[simp, grind =]
theorem isSemibiorthogonal_iff {x : ι → E} {f : ι → StrongDual ℝ E} :
    IsSemibiorthogonal x f ↔ IsHalfBiorthogonal x f ∧ ∀ i j : ι, i < j → 0 ≤ f i (x j) := Iff.rfl

/-- Underlying half-biorthogonality of a semibiorthogonal system. -/
theorem IsSemibiorthogonal.isHalfBiorthogonal {x : ι → E} {f : ι → StrongDual ℝ E}
    (h : IsSemibiorthogonal x f) : IsHalfBiorthogonal x f := h.1

end Semibiorthogonal

/-- Pulling back a semibiorthogonal system along a strictly monotone map preserves
semibiorthogonality. -/
theorem IsSemibiorthogonal.comp_strictMono {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder ι] [Preorder κ] {x : ι → E} {f : ι → StrongDual ℝ E} (h : IsSemibiorthogonal x f)
    {g : κ → ι} (hg : StrictMono g) : IsSemibiorthogonal (x ∘ g) (f ∘ g) :=
  ⟨isHalfBiorthogonal_iff.mpr
    ⟨fun k ↦ (isHalfBiorthogonal_iff.mp h.1).1 (g k),
      fun _ _ hji ↦ (isHalfBiorthogonal_iff.mp h.1).2 _ _ (hg hji)⟩,
    fun _ _ hij ↦ h.2 _ _ (hg hij)⟩

/-- Every continuous real biorthogonal system over a preordered index type is semibiorthogonal. -/
theorem IsBiorthogonal.isSemibiorthogonal {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder ι] {x : ι → E} {f : ι → StrongDual ℝ E} (h : IsBiorthogonal x f) :
    IsSemibiorthogonal x f :=
  ⟨h.isHalfBiorthogonal, fun _ _ hij ↦ by rw [h.apply_ne hij.ne]⟩

/-- In any separable normed space over an `RCLike` field, every linearly ordered continuous
half-biorthogonal system has a countable index type. -/
theorem IsHalfBiorthogonal.countable_of_separableSpace {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LinearOrder ι] [TopologicalSpace.SeparableSpace E]
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsHalfBiorthogonal x f) : Countable ι :=
  countable_of_norm_layered_sep (x := x) (f := f) zero_lt_one fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inr (norm_sub_rev (x j) (x i) ▸ h.one_le_norm_mul_norm_sub_of_lt hlt)
    · exact Or.inl (h.one_le_norm_mul_norm_sub_of_lt hgt)

/-- In any separable real normed space, every linearly ordered continuous semibiorthogonal system
has a countable index type. -/
theorem IsSemibiorthogonal.countable_of_separableSpace {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LinearOrder ι] [TopologicalSpace.SeparableSpace E] {x : ι → E}
    {f : ι → StrongDual ℝ E} (h : IsSemibiorthogonal x f) : Countable ι :=
  h.isHalfBiorthogonal.countable_of_separableSpace

section AlmostBiorthogonal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An indexed pair `(x, f)` in `E × StrongDual 𝕜 E` is **`ε`-almost-biorthogonal** if
`f i (x i) = 1` for every `i` and `‖f i (x j)‖ < ε` whenever `i ≠ j`. -/
def IsAlmostBiorthogonal (ε : ℝ) (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  (∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → ‖f i (x j)‖ < ε

/-- Definitional unfolding of `NormedSpace.IsAlmostBiorthogonal`. -/
theorem isAlmostBiorthogonal_def (ε : ℝ) (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    IsAlmostBiorthogonal ε x f = ((∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → ‖f i (x j)‖ < ε) := rfl

/-- Characterization of `NormedSpace.IsAlmostBiorthogonal`. -/
@[simp, grind =]
theorem isAlmostBiorthogonal_iff {ε : ℝ} {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsAlmostBiorthogonal ε x f ↔ (∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → ‖f i (x j)‖ < ε := Iff.rfl

/-- Every continuous biorthogonal system is `ε`-almost-biorthogonal for every `0 < ε`. -/
theorem IsBiorthogonal.isAlmostBiorthogonal {ε : ℝ} (hε : 0 < ε) {x : ι → E}
    {f : ι → StrongDual 𝕜 E} (h : IsBiorthogonal x f) : IsAlmostBiorthogonal ε x f :=
  ⟨h.apply_same, fun _ _ hij ↦ by rw [h.apply_ne hij, norm_zero]; exact hε⟩

/-- In any separable normed space over an `RCLike` field, every `ε`-almost-biorthogonal system
with `ε < 1` has a countable index type. -/
theorem IsAlmostBiorthogonal.countable_of_separableSpace [TopologicalSpace.SeparableSpace E]
    {ε : ℝ} (hε : ε < 1) {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsAlmostBiorthogonal ε x f) : Countable ι :=
  countable_of_norm_layered_sep (x := x) (f := f) (sub_pos.mpr hε) fun i j hne ↦ by
    refine Or.inl <| le_trans ?_ ((f i).le_opNorm (x i - x j))
    rw [map_sub, h.1 i]
    have htri : ‖(1 : 𝕜)‖ - ‖f i (x j)‖ ≤ ‖(1 : 𝕜) - f i (x j)‖ := norm_sub_norm_le _ _
    rw [norm_one] at htri
    linarith [h.2 i j hne]

end AlmostBiorthogonal

section EuclideanWitnesses

private lemma inner_single_fin_two (i j : Fin 2) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  have horth := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have h : inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ j) = if i = j then 1 else 0 := by
    split_ifs with hij
    · subst hij
      rw [real_inner_self_eq_norm_sq, horth.1 i, one_pow]
    · exact horth.2 hij
  simpa only [EuclideanSpace.basisFun_apply] using h

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: there exists a semibiorthogonal system that is
not biorthogonal. -/
theorem exists_isSemibiorthogonal_not_isBiorthogonal_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      IsSemibiorthogonal x f ∧ ¬ IsBiorthogonal x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then b 0 else b 0 + b 1
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦ innerSL ℝ (b i)
  refine ⟨x, f, ⟨isHalfBiorthogonal_iff.mpr ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩, fun i j hij ↦ ?_⟩,
    fun hbi ↦ ?_⟩
  · fin_cases i <;> simp [x, f, b, inner_add_right, inner_single_fin_two]
  · fin_cases i <;> fin_cases j <;> simp_all [x, f, b, inner_single_fin_two]
  · fin_cases i <;> fin_cases j <;> simp_all [x, f, b, inner_add_right, inner_single_fin_two]
  · have h01 : f 0 (x 1) = 0 := hbi.apply_ne (by decide : (0 : Fin 2) ≠ 1)
    simp [x, f, b, inner_add_right, inner_single_fin_two] at h01

/-- Separation witness on `EuclideanSpace ℝ (Fin 2)`: there exists a half-biorthogonal system that
fails semibiorthogonality. -/
theorem exists_isHalfBiorthogonal_not_isSemibiorthogonal_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      IsHalfBiorthogonal x f ∧ ¬ IsSemibiorthogonal x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then b 0 else -b 0 + b 1
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦ innerSL ℝ (b i)
  refine ⟨x, f, isHalfBiorthogonal_iff.mpr ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩, fun hsemi ↦ ?_⟩
  · fin_cases i <;> simp [x, f, b, inner_add_right, inner_single_fin_two]
  · fin_cases i <;> fin_cases j <;> simp_all [x, f, b, inner_single_fin_two]
  · have h01 : 0 ≤ f 0 (x 1) := hsemi.2 0 1 (by decide : (0 : Fin 2) < 1)
    simp [x, f, b, inner_add_right, inner_single_fin_two] at h01
    norm_num at h01

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: there exists a `(1 / 2)`-almost-biorthogonal
system that is not biorthogonal. -/
theorem exists_isAlmostBiorthogonal_not_isBiorthogonal_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      IsAlmostBiorthogonal (1 / 2) x f ∧ ¬ IsBiorthogonal x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then b 0 else (1 / 4 : ℝ) • b 0 + b 1
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦ innerSL ℝ (b i)
  refine ⟨x, f, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun hbi ↦ ?_⟩
  · fin_cases i <;> simp [x, f, b, inner_add_right, inner_smul_right, inner_single_fin_two]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte,
        innerSL_apply_apply, inner_add_right, inner_smul_right, Real.norm_eq_abs, x, f, b,
        EuclideanSpace.basisFun_apply, inner_single_fin_two]
      norm_num
    · simp [x, f, b, inner_single_fin_two]
    · exact absurd rfl hij
  · have h01 : f 0 (x 1) = 0 := hbi.apply_ne (by decide : (0 : Fin 2) ≠ 1)
    simp [x, f, b, inner_add_right, inner_smul_right, inner_single_fin_two] at h01

/-- Sharpness witness for `ε < 1` in `IsAlmostBiorthogonal.countable_of_separableSpace`: at
`ε = 2`, the separable space `EuclideanSpace ℝ (Fin 2)` admits an uncountable `ℝ`-indexed
`2`-almost-biorthogonal system. -/
theorem exists_uncountable_isAlmostBiorthogonal_two_euclideanSpace_fin_two :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (f : ℝ → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      ¬ Countable ℝ ∧ IsAlmostBiorthogonal 2 x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨fun _ ↦ b 0, fun _ ↦ innerSL ℝ (b 0),
    fun hcnt ↦ Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcnt),
    fun _ ↦ by simp [b], fun _ _ _ ↦ by simp [b]⟩

end EuclideanWitnesses

end NormedSpace

/-! ### Cardinal-invariant bridges -/

namespace TopologicalSpace

section CardinalBridges

variable {X : Type u} [TopologicalSpace X]

/-- A topological space `X` is separable if and only if its topological density satisfies
`topologicalDensity X ≤ ℵ₀`. -/
theorem separableSpace_iff_topologicalDensity_le_aleph0 :
    SeparableSpace X ↔ topologicalDensity X ≤ Cardinal.aleph0 := by
  refine ⟨fun hsep ↦ ?_, fun hd ↦ ?_⟩
  · have : SeparableSpace X := hsep
    obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense X
    exact (topologicalDensity_le_card_of_dense hD_dense).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hD_cnt)
  · obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity X
    exact ⟨⟨D, Cardinal.le_aleph0_iff_set_countable.mp (hD_card.trans_le hd), hD_dense⟩⟩

/-- A topological space `X` has density at least `ℵ₁` if and only if `X` is nonseparable. -/
theorem aleph_one_le_topologicalDensity_iff_not_separableSpace :
    Cardinal.aleph 1 ≤ topologicalDensity X ↔ ¬ SeparableSpace X := by
  rw [Cardinal.aleph_one_le_iff, ← not_le, separableSpace_iff_topologicalDensity_le_aleph0]

/-- A topological space `X` is hereditarily separable if and only if its hereditary density is at
most `ℵ₀`. -/
theorem isHereditarilySeparable_iff_hereditaryDensity_le_aleph0 :
    IsHereditarilySeparable X ↔ hereditaryDensity X ≤ Cardinal.aleph0 := by
  rw [isHereditarilySeparable_iff, hereditaryDensity_def,
    csSup_le_iff (bddAbove_hereditaryDensity_range X) (Set.range_nonempty _)]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    separableSpace_iff_topologicalDensity_le_aleph0]

/-- Any topological space with weight strictly greater than `ℵ₀` is not second-countable. -/
theorem not_secondCountableTopology_of_aleph0_lt_topologicalWeight
    (h : Cardinal.aleph0 < topologicalWeight X) : ¬ SecondCountableTopology X := by
  intro hsc
  have : SecondCountableTopology X := hsc
  obtain ⟨B, hB_cnt, -, hB_basis⟩ := exists_countable_basis X
  have hle : topologicalWeight X ≤ Cardinal.aleph0 :=
    (topologicalWeight_le_card_of_isTopologicalBasis hB_basis).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt)
  exact not_le_of_gt h hle

/-- Any compact topological space with weight strictly greater than `ℵ₀` is not metrizable. -/
theorem not_metrizableSpace_of_compact_aleph0_lt_topologicalWeight [CompactSpace X]
    (h : Cardinal.aleph0 < topologicalWeight X) : ¬ MetrizableSpace X := by
  intro hmet
  have : MetrizableSpace X := hmet
  exact not_secondCountableTopology_of_aleph0_lt_topologicalWeight h inferInstance

end CardinalBridges

end TopologicalSpace

namespace ContinuousMap

section DensityBridges

/-- For every infinite compact Hausdorff space `K` whose Dirac evaluations have norm-dense real
linear span in `StrongDual ℝ C(K, ℝ)`, the topological density of `StrongDual ℝ C(K, ℝ)` equals
the cardinality `#K`. -/
theorem topologicalDensity_strongDual_eq_mk_of_diracSpan_dense {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K]
    (hspan : (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure = ⊤) :
    TopologicalSpace.topologicalDensity (StrongDual ℝ C(K, ℝ)) = #K := by
  let δ : K → StrongDual ℝ C(K, ℝ) := ContinuousMap.evalCLM ℝ
  have hδ_le : ∀ x : K, ‖δ x‖ ≤ 1 := fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul]; exact f.norm_coe_le_norm x
  refine le_antisymm ?_ ?_
  · let Φ : List (ℚ × K) → StrongDual ℝ C(K, ℝ) := fun L ↦ (L.map fun p ↦ (p.1 : ℝ) • δ p.2).sum
    have hΦ_dense : Dense (Set.range Φ) := by
      rw [Metric.dense_iff]
      intro ψ ε hε
      have hmem_cl : ψ ∈ closure (Submodule.span ℝ (Set.range δ) : Set (StrongDual ℝ C(K, ℝ))) := by
        rw [← Submodule.topologicalClosure_coe, hspan]; trivial
      obtain ⟨g, hg_span, hg_dist⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / 2) (half_pos hε)
      rw [dist_eq_norm] at hg_dist
      obtain ⟨n, c, w, hw_sum⟩ := Submodule.mem_span_set'.mp hg_span
      choose k hk using fun m : Fin n ↦ (w m).2
      have hη_pos : 0 < ε / (2 * (n + 1 : ℝ)) := by positivity
      have hrat : ∀ m : Fin n, ∃ qm : ℚ, |c m - (qm : ℝ)| < ε / (2 * (n + 1 : ℝ)) := fun m ↦ by
        obtain ⟨qm, hqm₁, hqm₂⟩ :=
          exists_rat_btwn (show c m - ε / (2 * (n + 1 : ℝ)) < c m by linarith)
        exact ⟨qm, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose q hq using hrat
      let L : List (ℚ × K) := List.ofFn fun m : Fin n ↦ (q m, k m)
      have hΦL : Φ L = ∑ m : Fin n, (q m : ℝ) • δ (k m) := by
        simp [Φ, L, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
      have hg_sub : g - Φ L = ∑ m : Fin n, (c m - (q m : ℝ)) • δ (k m) := by
        have hg_eq : g = ∑ m : Fin n, c m • δ (k m) :=
          hw_sum.symm.trans (Finset.sum_congr rfl fun m _ ↦ by rw [hk m])
        rw [hg_eq, hΦL, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [sub_smul]
      have hsum_le : ‖g - Φ L‖ < ε / 2 := calc
        ‖g - Φ L‖ = ‖∑ m : Fin n, (c m - (q m : ℝ)) • δ (k m)‖ := by rw [hg_sub]
        _ ≤ ∑ m : Fin n, ‖(c m - (q m : ℝ)) • δ (k m)‖ := norm_sum_le _ _
        _ = ∑ m : Fin n, |c m - (q m : ℝ)| * ‖δ (k m)‖ :=
          Finset.sum_congr rfl fun m _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ _m : Fin n, (ε / (2 * (n + 1 : ℝ))) := Finset.sum_le_sum fun m _ ↦ by
          simpa only [mul_one] using
            mul_le_mul (hq m).le (hδ_le (k m)) (norm_nonneg _) hη_pos.le
        _ = (n : ℝ) * (ε / (2 * (n + 1 : ℝ))) := by simp
        _ < ε / 2 := by
          have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith
      refine ⟨Φ L, ?_, Set.mem_range_self L⟩
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      calc
        ‖ψ - Φ L‖ = ‖(ψ - g) + (g - Φ L)‖ := by abel_nf
        _ ≤ ‖ψ - g‖ + ‖g - Φ L‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hg_dist hsum_le
        _ = ε := add_halves ε
    have hinfK : Cardinal.aleph0 ≤ #K := Cardinal.aleph0_le_mk K
    have hQ : Cardinal.lift.{u} #ℚ ≤ Cardinal.aleph0 :=
      Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0
    have hprod : #(ℚ × K) ≤ #K := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero]
      exact (mul_le_mul' hQ le_rfl).trans (Cardinal.aleph0_mul_eq hinfK).le
    exact (TopologicalSpace.topologicalDensity_le_card_of_dense hΦ_dense).trans
      (Cardinal.mk_range_le.trans ((Cardinal.mk_list_le_max (ℚ × K)).trans (max_le hinfK hprod)))
  · obtain ⟨D, hD_dense, hD_card⟩ :=
      TopologicalSpace.exists_dense_card_eq_topologicalDensity (StrongDual ℝ C(K, ℝ))
    rw [← hD_card]
    have hsep : ∀ x y : K, x ≠ y → 1 ≤ dist (δ x) (δ y) := fun x y hxy ↦ by
      obtain ⟨f, hfx, hfy, hfIcc⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton : IsClosed ({x} : Set K))
        (isClosed_singleton : IsClosed ({y} : Set K)) (Set.disjoint_singleton.mpr hxy)
      have hfnorm : ‖f‖ ≤ 1 := (f.norm_le zero_le_one).mpr fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfIcc z).1]; exact (hfIcc z).2
      rw [dist_eq_norm]
      calc
        (1 : ℝ) = |(0 : ℝ) - 1| := by norm_num
        _ = ‖(δ x - δ y) f‖ := by
          rw [Real.norm_eq_abs, _root_.sub_apply]
          simp [δ, hfx (Set.mem_singleton x), hfy (Set.mem_singleton y)]
        _ ≤ ‖δ x - δ y‖ * ‖f‖ := (δ x - δ y).le_opNorm f
        _ ≤ ‖δ x - δ y‖ * 1 := mul_le_mul_of_nonneg_left hfnorm (norm_nonneg _)
        _ = ‖δ x - δ y‖ := mul_one _
    have hpick : ∀ x : K, ∃ d : D, dist d.1 (δ x) < 1 / 2 := fun x ↦ by
      obtain ⟨d, hd_ball, hdD⟩ :=
        hD_dense.inter_open_nonempty (Metric.ball (δ x) (1 / 2)) Metric.isOpen_ball
          ⟨δ x, Metric.mem_ball_self (by norm_num)⟩
      exact ⟨⟨d, hdD⟩, Metric.mem_ball.mp hd_ball⟩
    choose φ hφ using hpick
    refine Cardinal.mk_le_of_injective (f := φ) fun x y hxy ↦ ?_
    by_contra hne
    have h1 := hsep x y hne
    have h2 := dist_triangle (δ x) (φ x).1 (δ y)
    have h3 : dist (δ x) (φ x).1 < 1 / 2 := dist_comm (φ x).1 (δ x) ▸ hφ x
    have h4 : dist (φ x).1 (δ y) < 1 / 2 := hxy ▸ hφ y
    linarith

end DensityBridges

/-! ### Rudin's atomic dual theorem and `ω₁`-semibiorthogonal systems on scattered compacta -/

section ScatteredDualAndSemibiorthogonal

variable {K : Type u} [TopologicalSpace K]

private def IsPositiveFunctional (ψ : StrongDual ℝ C(K, ℝ)) : Prop :=
  ∀ f : C(K, ℝ), (∀ x : K, 0 ≤ f x) → 0 ≤ ψ f

private lemma isPositiveFunctional_mono {ψ : StrongDual ℝ C(K, ℝ)}
    (hψ : IsPositiveFunctional ψ) {f g : C(K, ℝ)} (hfg : ∀ x : K, f x ≤ g x) :
    ψ f ≤ ψ g := by
  have hsub : 0 ≤ ψ (g - f) := hψ (g - f) fun x ↦ sub_nonneg.mpr (hfg x)
  rw [map_sub] at hsub; linarith

private def posPartC (f : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun x ↦ max (f x) 0, f.continuous.max continuous_const⟩

private def negPartC (f : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun x ↦ max (-f x) 0, f.continuous.neg.max continuous_const⟩

private lemma posPartC_nonneg (f : C(K, ℝ)) (x : K) : 0 ≤ posPartC f x := le_max_right _ _
private lemma negPartC_nonneg (f : C(K, ℝ)) (x : K) : 0 ≤ negPartC f x := le_max_right _ _

private lemma posPartC_sub_negPartC (f : C(K, ℝ)) : posPartC f - negPartC f = f := by
  ext x; change max (f x) 0 - max (-f x) 0 = f x
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

private noncomputable def jordanVal (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) : ℝ :=
  sSup { r : ℝ | ∃ g : C(K, ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ f x) ∧ φ g = r }

private lemma jordanVal_nonempty (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    { r : ℝ | ∃ g : C(K, ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ f x) ∧ φ g = r }.Nonempty :=
  ⟨0, 0, fun x ↦ ⟨le_rfl, hf x⟩, map_zero φ⟩

private noncomputable def atomicMass (ψ : StrongDual ℝ C(K, ℝ)) (x : K) : ℝ :=
  sInf { r : ℝ | ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ψ f = r }

private lemma atomicMass_bddBelow {ψ : StrongDual ℝ C(K, ℝ)} (hψ : IsPositiveFunctional ψ) (x : K) :
    BddBelow { r : ℝ | ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ψ f = r } :=
  ⟨0, fun _ ⟨f, hf, _, hr⟩ ↦ hr ▸ hψ f hf⟩

private lemma atomicMass_nonempty (ψ : StrongDual ℝ C(K, ℝ)) (x : K) :
    { r : ℝ | ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ψ f = r }.Nonempty :=
  ⟨ψ (ContinuousMap.const K 1), ContinuousMap.const K 1, fun _ ↦ zero_le_one, rfl, rfl⟩

private lemma atomicMass_nonneg {ψ : StrongDual ℝ C(K, ℝ)} (hψ : IsPositiveFunctional ψ) (x : K) :
    0 ≤ atomicMass ψ x :=
  le_csInf (atomicMass_nonempty ψ x) fun _ ⟨f, hf, _, hr⟩ ↦ hr ▸ hψ f hf

private lemma atomicMass_le_apply {ψ : StrongDual ℝ C(K, ℝ)} (hψ : IsPositiveFunctional ψ) {x : K}
    {f : C(K, ℝ)} (hf : ∀ y, 0 ≤ f y) (hfx : f x = 1) : atomicMass ψ x ≤ ψ f :=
  csInf_le (atomicMass_bddBelow hψ x) ⟨f, hf, hfx, rfl⟩

section JordanDecomp

variable [CompactSpace K]

private lemma isPositiveFunctional_eq_zero_of_apply_one {ψ : StrongDual ℝ C(K, ℝ)}
    (hψ : IsPositiveFunctional ψ) (h1 : ψ (ContinuousMap.const K 1) = 0) : ψ = 0 := by
  ext f
  have hle : ψ f ≤ ψ (‖f‖ • ContinuousMap.const K 1) := isPositiveFunctional_mono hψ fun x ↦ by
    simpa [Real.norm_eq_abs] using (le_abs_self (f x)).trans (f.norm_coe_le_norm x)
  have hge : ψ ((-‖f‖) • ContinuousMap.const K 1) ≤ ψ f := isPositiveFunctional_mono hψ fun x ↦ by
    have habs : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    simpa using (abs_le.mp habs).1
  rw [map_smul, h1, smul_zero] at hle hge
  exact le_antisymm hle hge

private lemma norm_posPartC_add_negPartC (f : C(K, ℝ)) : ‖posPartC f + negPartC f‖ ≤ ‖f‖ := by
  refine ((posPartC f + negPartC f).norm_le (norm_nonneg f)).mpr fun x ↦ ?_
  have hval : (posPartC f + negPartC f) x = |f x| := by
    change max (f x) 0 + max (-f x) 0 = |f x|
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
  rw [hval, Real.norm_eq_abs, abs_abs]
  simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x

private lemma apply_le_opNorm_mul_of_between (φ : StrongDual ℝ C(K, ℝ)) {f g : C(K, ℝ)}
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ f x) : φ g ≤ ‖φ‖ * ‖f‖ := by
  have hgnorm : ‖g‖ ≤ ‖f‖ := (g.norm_le (norm_nonneg f)).mpr fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg x).1]
    exact (hg x).2.trans
      ((le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x))
  calc φ g ≤ |φ g| := le_abs_self _
    _ = ‖φ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
    _ ≤ ‖φ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hgnorm (norm_nonneg φ)

private lemma jordanVal_bddAbove (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) :
    BddAbove { r : ℝ | ∃ g : C(K, ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ f x) ∧ φ g = r } :=
  ⟨‖φ‖ * ‖f‖, fun _ ⟨_, hg, hr⟩ ↦ hr ▸ apply_le_opNorm_mul_of_between φ hg⟩

private lemma jordanVal_nonneg (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ jordanVal φ f :=
  le_csSup (jordanVal_bddAbove φ f) ⟨0, fun x ↦ ⟨le_rfl, hf x⟩, map_zero φ⟩

private lemma jordanVal_le_norm (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    jordanVal φ f ≤ ‖φ‖ * ‖f‖ :=
  csSup_le (jordanVal_nonempty φ hf) fun _ ⟨_, hg, hr⟩ ↦ hr ▸ apply_le_opNorm_mul_of_between φ hg

private lemma le_jordanVal (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    φ f ≤ jordanVal φ f :=
  le_csSup (jordanVal_bddAbove φ f) ⟨f, fun x ↦ ⟨hf x, le_rfl⟩, rfl⟩

private lemma jordanVal_add (φ : StrongDual ℝ C(K, ℝ)) {f₁ f₂ : C(K, ℝ)}
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x) :
    jordanVal φ (f₁ + f₂) = jordanVal φ f₁ + jordanVal φ f₂ := by
  have hf12 : ∀ x, 0 ≤ (f₁ + f₂) x := fun x ↦ add_nonneg (hf₁ x) (hf₂ x)
  refine le_antisymm ?_ ?_
  · refine csSup_le (jordanVal_nonempty φ hf12) ?_
    rintro _ ⟨h, hh, rfl⟩
    let g₁ : C(K, ℝ) := ⟨fun x ↦ min (h x) (f₁ x), h.continuous.min f₁.continuous⟩
    let g₂ : C(K, ℝ) := h - g₁
    have hg₁ : ∀ x, 0 ≤ g₁ x ∧ g₁ x ≤ f₁ x := fun x ↦ ⟨le_min (hh x).1 (hf₁ x), min_le_right _ _⟩
    have hg₂ : ∀ x, 0 ≤ g₂ x ∧ g₂ x ≤ f₂ x := fun x ↦ by
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      change h x - min (h x) (f₁ x) ≤ f₂ x
      rcases le_total (h x) (f₁ x) with hle | hge
      · rw [min_eq_left hle, sub_self]; exact hf₂ x
      · rw [min_eq_right hge]; linarith [show h x ≤ f₁ x + f₂ x from (hh x).2]
    calc φ h = φ (g₁ + g₂) := by rw [add_sub_cancel]
      _ = φ g₁ + φ g₂ := map_add φ g₁ g₂
      _ ≤ jordanVal φ f₁ + jordanVal φ f₂ :=
        add_le_add (le_csSup (jordanVal_bddAbove φ f₁) ⟨g₁, hg₁, rfl⟩)
          (le_csSup (jordanVal_bddAbove φ f₂) ⟨g₂, hg₂, rfl⟩)
  · suffices hle : jordanVal φ f₂ ≤ jordanVal φ (f₁ + f₂) - jordanVal φ f₁ by linarith
    refine csSup_le (jordanVal_nonempty φ hf₂) ?_
    rintro _ ⟨g₂, hg₂, rfl⟩
    suffices hle₁ : jordanVal φ f₁ ≤ jordanVal φ (f₁ + f₂) - φ g₂ by linarith
    refine csSup_le (jordanVal_nonempty φ hf₁) ?_
    rintro _ ⟨g₁, hg₁, rfl⟩
    have hmem : φ (g₁ + g₂) ≤ jordanVal φ (f₁ + f₂) :=
      le_csSup (jordanVal_bddAbove φ (f₁ + f₂))
        ⟨g₁ + g₂, fun x ↦ ⟨add_nonneg (hg₁ x).1 (hg₂ x).1, add_le_add (hg₁ x).2 (hg₂ x).2⟩, rfl⟩
    rw [map_add] at hmem; linarith

private lemma jordanVal_smul (φ : StrongDual ℝ C(K, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    {f : C(K, ℝ)} (hf : ∀ x, 0 ≤ f x) : jordanVal φ (c • f) = c * jordanVal φ f := by
  rcases hc.eq_or_lt with rfl | hpos
  · rw [zero_smul, zero_mul]
    refine le_antisymm ?_ (jordanVal_nonneg φ fun _ ↦ le_rfl)
    refine csSup_le (jordanVal_nonempty φ fun _ ↦ le_rfl) ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg0 : g = 0 := by ext x; exact le_antisymm (hg x).2 (hg x).1
    rw [hg0, map_zero]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (jordanVal_nonempty φ fun x ↦ mul_nonneg hpos.le (hf x)) ?_
      rintro _ ⟨g, hg, rfl⟩
      have hmem : φ (c⁻¹ • g) ≤ jordanVal φ f := le_csSup (jordanVal_bddAbove φ f)
        ⟨c⁻¹ • g, fun x ↦ ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (hg x).1, by
          change c⁻¹ * g x ≤ f x; rw [inv_mul_le_iff₀ hpos]; exact (hg x).2⟩, rfl⟩
      rw [map_smul, smul_eq_mul] at hmem
      have hmul := mul_le_mul_of_nonneg_left hmem hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    · rw [← le_div_iff₀' hpos]
      refine csSup_le (jordanVal_nonempty φ hf) ?_
      rintro _ ⟨g, hg, rfl⟩
      rw [le_div_iff₀' hpos]
      have hmem : φ (c • g) ≤ jordanVal φ (c • f) := le_csSup (jordanVal_bddAbove φ (c • f))
        ⟨c • g, fun x ↦ ⟨mul_nonneg hpos.le (hg x).1,
          mul_le_mul_of_nonneg_left (hg x).2 hpos.le⟩, rfl⟩
      rwa [map_smul, smul_eq_mul] at hmem

private lemma exists_jordan_decomp (φ : StrongDual ℝ C(K, ℝ)) :
    ∃ ψ₁ ψ₂ : StrongDual ℝ C(K, ℝ),
      IsPositiveFunctional ψ₁ ∧ IsPositiveFunctional ψ₂ ∧ φ = ψ₁ - ψ₂ := by
  let F : C(K, ℝ) → ℝ := fun f ↦ jordanVal φ (posPartC f) - jordanVal φ (negPartC f)
  have hF_sub : ∀ a b : C(K, ℝ), (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) →
      F (a - b) = jordanVal φ a - jordanVal φ b := fun a b ha hb ↦ by
    have heq : posPartC (a - b) + b = a + negPartC (a - b) := by
      have h1 := posPartC_sub_negPartC (a - b)
      ext x
      have hx : posPartC (a - b) x - negPartC (a - b) x = a x - b x :=
        congrArg (fun u : C(K, ℝ) ↦ u x) h1
      change posPartC (a - b) x + b x = a x + negPartC (a - b) x; linarith
    have hval := congrArg (jordanVal φ) heq
    rw [jordanVal_add φ (posPartC_nonneg _) hb, jordanVal_add φ ha (negPartC_nonneg _)] at hval
    change jordanVal φ (posPartC (a - b)) - jordanVal φ (negPartC (a - b)) = _
    linarith
  have hF_add : ∀ f g : C(K, ℝ), F (f + g) = F f + F g := fun f g ↦ by
    have heq : f + g = (posPartC f + posPartC g) - (negPartC f + negPartC g) := by
      calc f + g = (posPartC f - negPartC f) + (posPartC g - negPartC g) := by
            rw [posPartC_sub_negPartC, posPartC_sub_negPartC]
        _ = (posPartC f + posPartC g) - (negPartC f + negPartC g) := by abel
    rw [heq, hF_sub _ _ (fun x ↦ add_nonneg (posPartC_nonneg f x) (posPartC_nonneg g x))
      (fun x ↦ add_nonneg (negPartC_nonneg f x) (negPartC_nonneg g x)),
      jordanVal_add φ (posPartC_nonneg f) (posPartC_nonneg g),
      jordanVal_add φ (negPartC_nonneg f) (negPartC_nonneg g)]
    dsimp only [F]; ring
  have hF_smul : ∀ (c : ℝ) (f : C(K, ℝ)), F (c • f) = c * F f := fun c f ↦ by
    rcases le_total 0 c with hc | hc
    · have heq : c • f = c • posPartC f - c • negPartC f := by
        rw [← smul_sub, posPartC_sub_negPartC]
      rw [heq, hF_sub _ _ (fun x ↦ mul_nonneg hc (posPartC_nonneg f x))
        (fun x ↦ mul_nonneg hc (negPartC_nonneg f x)),
        jordanVal_smul φ hc (posPartC_nonneg f), jordanVal_smul φ hc (negPartC_nonneg f)]
      dsimp only [F]; ring
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      have heq : c • f = (-c) • negPartC f - (-c) • posPartC f := by
        rw [← smul_sub, neg_smul, ← smul_neg, neg_sub, posPartC_sub_negPartC]
      rw [heq, hF_sub _ _ (fun x ↦ mul_nonneg hnc (negPartC_nonneg f x))
        (fun x ↦ mul_nonneg hnc (posPartC_nonneg f x)),
        jordanVal_smul φ hnc (negPartC_nonneg f), jordanVal_smul φ hnc (posPartC_nonneg f)]
      dsimp only [F]; ring
  have hF_bdd : ∀ f : C(K, ℝ), ‖F f‖ ≤ ‖φ‖ * ‖f‖ := fun f ↦ by
    have hp := jordanVal_nonneg φ (posPartC_nonneg f)
    have hn := jordanVal_nonneg φ (negPartC_nonneg f)
    have hsum : jordanVal φ (posPartC f) + jordanVal φ (negPartC f) ≤ ‖φ‖ * ‖f‖ := by
      rw [← jordanVal_add φ (posPartC_nonneg f) (negPartC_nonneg f)]
      exact (jordanVal_le_norm φ fun x ↦
          add_nonneg (posPartC_nonneg f x) (negPartC_nonneg f x)).trans
        (mul_le_mul_of_nonneg_left (norm_posPartC_add_negPartC f) (norm_nonneg φ))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp only [F]; linarith, by dsimp only [F]; linarith⟩
  let ψ₁ : StrongDual ℝ C(K, ℝ) :=
    LinearMap.mkContinuous { toFun := F, map_add' := hF_add, map_smul' := hF_smul } ‖φ‖ hF_bdd
  have hψ₁_nonneg : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ψ₁ f = jordanVal φ f := fun f hf ↦ by
    have h0 : jordanVal φ (0 : C(K, ℝ)) = 0 := by
      simpa using jordanVal_smul φ (c := 0) le_rfl (f := (0 : C(K, ℝ))) (fun _ ↦ le_rfl)
    calc ψ₁ f = F (f - 0) := by change F f = F (f - 0); rw [sub_zero]
      _ = jordanVal φ f - jordanVal φ 0 := hF_sub f 0 hf (fun _ ↦ le_rfl)
      _ = jordanVal φ f := by rw [h0, sub_zero]
  refine ⟨ψ₁, ψ₁ - φ, fun f hf ↦ ?_, fun f hf ↦ ?_, by abel⟩
  · rw [hψ₁_nonneg f hf]; exact jordanVal_nonneg φ hf
  · change ψ₁ f - φ f ≥ 0; rw [hψ₁_nonneg f hf]; linarith [le_jordanVal φ hf]

end JordanDecomp

section AtomicAndScattered

variable [CompactSpace K] [T2Space K]

omit [CompactSpace K] in
private lemma exists_pairwise_disjoint_open_nhds (F : Finset K) :
    ∃ V : K → Set K, (∀ x ∈ F, IsOpen (V x) ∧ x ∈ V x) ∧
      (F : Set K).Pairwise fun x y ↦ Disjoint (V x) (V y) := by
  classical
  have hsep : ∀ p : { q : K × K // q.1 ≠ q.2 },
      ∃ UV : Set K × Set K, IsOpen UV.1 ∧ IsOpen UV.2 ∧
        p.1.1 ∈ UV.1 ∧ p.1.2 ∈ UV.2 ∧ Disjoint UV.1 UV.2 := fun p ↦ by
    obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation p.2
    exact ⟨(U, V), hU, hV, hxU, hyV, hdisj⟩
  choose sep hsep_spec using hsep
  let V : K → Set K := fun x ↦
    (⋂ (y ∈ F) (hxy : x ≠ y), (sep ⟨(x, y), hxy⟩).1) ∩
    (⋂ (y ∈ F) (hyx : y ≠ x), (sep ⟨(y, x), hyx⟩).2)
  refine ⟨V, fun x _ ↦ ⟨?_, ?_⟩, fun x hx y hy hxy ↦ ?_⟩
  · refine IsOpen.inter (isOpen_biInter_finset fun y _ ↦ ?_) (isOpen_biInter_finset fun y _ ↦ ?_)
    · by_cases h : x ≠ y
      · simpa [h] using (hsep_spec ⟨(x, y), h⟩).1
      · simp [h]
    · by_cases h : y ≠ x
      · simpa [h] using (hsep_spec ⟨(y, x), h⟩).2.1
      · simp [h]
  · refine ⟨by simp only [Set.mem_iInter]; exact fun y _ hxy ↦ (hsep_spec ⟨(x, y), hxy⟩).2.2.1,
      by simp only [Set.mem_iInter]; exact fun y _ hyx ↦ (hsep_spec ⟨(y, x), hyx⟩).2.2.2.1⟩
  · dsimp only; rw [Set.disjoint_left]
    intro z hzx hzy
    have h1 : z ∈ (sep ⟨(x, y), hxy⟩).1 := by
      have := hzx.1; simp only [Set.mem_iInter] at this; exact this y hy hxy
    have h2 : z ∈ (sep ⟨(x, y), hxy⟩).2 := by
      have := hzy.2; simp only [Set.mem_iInter] at this; exact this x hx hxy
    exact Set.disjoint_left.mp (hsep_spec ⟨(x, y), hxy⟩).2.2.2.2 h1 h2

private lemma sum_atomicMass_mul_le {ψ : StrongDual ℝ C(K, ℝ)}
    (hψ : IsPositiveFunctional ψ) (F : Finset K) {h : C(K, ℝ)} (hh : ∀ y, 0 ≤ h y) :
    ∑ x ∈ F, atomicMass ψ x * h x ≤ ψ h := by
  classical
  let F' : Finset K := F.filter fun x ↦ 0 < h x
  have hsum_eq : ∑ x ∈ F, atomicMass ψ x * h x = ∑ x ∈ F', atomicMass ψ x * h x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpos : 0 < h x
    · simp [hpos]
    · have h0 : h x = 0 := le_antisymm (not_lt.mp hpos) (hh x); simp [h0]
  rw [hsum_eq]
  obtain ⟨V, hV_open, hV_disj⟩ := exists_pairwise_disjoint_open_nhds F'
  have htheta : ∀ θ : ℝ, 0 < θ → θ < 1 → θ * ∑ x ∈ F', atomicMass ψ x * h x ≤ ψ h := by
    intro θ hθ0 hθ1
    have hu_ex : ∀ x ∈ F', ∃ u : C(K, ℝ), (∀ y, u y ∈ Set.Icc (0 : ℝ) 1) ∧ u x = 1 ∧
        ∀ y, y ∉ V x ∩ { z : K | θ * h x < h z } → u y = 0 := fun x hxF ↦ by
      let W : Set K := V x ∩ { z : K | θ * h x < h z }
      have hW_open : IsOpen W :=
        (hV_open x hxF).1.inter (isOpen_lt continuous_const h.continuous)
      have hx_pos : 0 < h x := (Finset.mem_filter.mp hxF).2
      have hxW : x ∈ W := ⟨(hV_open x hxF).2, show θ * h x < h x by nlinarith⟩
      obtain ⟨u, hu0, hu1, huIcc⟩ := exists_continuous_zero_one_of_isClosed
        hW_open.isClosed_compl isClosed_singleton
        (Set.disjoint_singleton_right.mpr (Set.notMem_compl_iff.mpr hxW))
      exact ⟨u, huIcc, hu1 (Set.mem_singleton x), fun y hy ↦ hu0 hy⟩
    choose u hu_spec using fun x : F' ↦ hu_ex x.1 x.2
    let Sfun : C(K, ℝ) := ∑ x ∈ F'.attach, (θ * h x.1) • u x
    have hSfun_le : ∀ y : K, Sfun y ≤ h y := fun y ↦ by
      have hSval : Sfun y = ∑ x ∈ F'.attach, (θ * h x.1) * u x y := by
        simp [Sfun, ContinuousMap.coe_sum, Finset.sum_apply]
      rw [hSval]
      by_cases hex : ∃ x ∈ F'.attach, y ∈ V x.1 ∩ { z : K | θ * h x.1 < h z }
      · obtain ⟨x₀, hx₀, hyW₀⟩ := hex
        have hsingle : ∑ x ∈ F'.attach, (θ * h x.1) * u x y = (θ * h x₀.1) * u x₀ y := by
          refine Finset.sum_eq_single x₀ (fun x _ hne ↦ ?_) (fun h ↦ absurd hx₀ h)
          have hnotV : y ∉ V x.1 := fun hyVx ↦
            Set.disjoint_left.mp (hV_disj x.2 x₀.2 (Subtype.coe_ne_coe.mpr hne)) hyVx hyW₀.1
          rw [(hu_spec x).2.2 y fun hyW ↦ hnotV hyW.1, mul_zero]
        rw [hsingle]
        have hx₀_pos : 0 < h x₀.1 := (Finset.mem_filter.mp x₀.2).2
        calc θ * h x₀.1 * u x₀ y ≤ θ * h x₀.1 * 1 :=
              mul_le_mul_of_nonneg_left ((hu_spec x₀).1 y).2 (mul_nonneg hθ0.le hx₀_pos.le)
          _ = θ * h x₀.1 := mul_one _
          _ ≤ h y := hyW₀.2.le
      · push Not at hex
        rw [Finset.sum_eq_zero fun x hx ↦ by rw [(hu_spec x).2.2 y (hex x hx), mul_zero]]
        exact hh y
    refine le_trans ?_ (isPositiveFunctional_mono hψ hSfun_le)
    have h1 : ψ Sfun = ∑ x ∈ F'.attach, (θ * h x.1) * ψ (u x) := by
      simp [Sfun, map_sum, map_smul, smul_eq_mul]
    rw [h1, Finset.mul_sum, ← Finset.sum_attach F']
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hx_pos : 0 < h x.1 := (Finset.mem_filter.mp x.2).2
    have hmass : atomicMass ψ x.1 ≤ ψ (u x) :=
      atomicMass_le_apply hψ (fun y ↦ ((hu_spec x).1 y).1) (hu_spec x).2.1
    calc θ * (atomicMass ψ x.1 * h x.1) = (θ * h x.1) * atomicMass ψ x.1 := by ring
      _ ≤ (θ * h x.1) * ψ (u x) := mul_le_mul_of_nonneg_left hmass (mul_nonneg hθ0.le hx_pos.le)
  by_contra hgt; push Not at hgt
  let S : ℝ := ∑ x ∈ F', atomicMass ψ x * h x
  have hS_pos : 0 < S := lt_of_le_of_lt (hψ h hh) hgt
  have hθ_lt : ψ h / S < 1 := (div_lt_one hS_pos).mpr hgt
  let θ : ℝ := max (1 / 2) ((1 + ψ h / S) / 2)
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ1 : θ < 1 := max_lt (by norm_num) (by linarith)
  have hmul : ψ h < θ * S :=
    (div_lt_iff₀ hS_pos).mp (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  linarith [htheta θ hθ0 hθ1]

private lemma exists_atomless_decomp {ψ : StrongDual ℝ C(K, ℝ)} (hψ : IsPositiveFunctional ψ) :
    ∃ (ψ_at ν : StrongDual ℝ C(K, ℝ)), ψ = ψ_at + ν ∧
      ψ_at ∈ (Submodule.span ℝ
        (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure ∧
      IsPositiveFunctional ν ∧
      ∀ (x : K) (ε : ℝ), 0 < ε → ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ν f < ε := by
  have hm_sum : Summable (atomicMass ψ) :=
    summable_of_sum_le (fun x ↦ atomicMass_nonneg hψ x) fun F ↦ by
      simpa using sum_atomicMass_mul_le hψ F (h := ContinuousMap.const K 1) fun _ ↦ zero_le_one
  have hterm_sum : Summable (fun x : K ↦
      atomicMass ψ x • (ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ))) := by
    refine Summable.of_norm_bounded hm_sum fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (atomicMass_nonneg hψ x)]
    have hev : ‖(ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
        rw [one_mul]; exact f.norm_coe_le_norm x
    exact (mul_le_mul_of_nonneg_left hev (atomicMass_nonneg hψ x)).trans_eq (mul_one _)
  let ψ_at : StrongDual ℝ C(K, ℝ) :=
    ∑' x : K, atomicMass ψ x • (ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ))
  let ν : StrongDual ℝ C(K, ℝ) := ψ - ψ_at
  have hmem_cl : ψ_at ∈ (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto hterm_sum.hasSum (Eventually.of_forall fun F ↦ ?_)
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))
  have hψ_at_apply : ∀ f : C(K, ℝ), HasSum (fun x : K ↦ atomicMass ψ x * f x) (ψ_at f) := fun f ↦ by
    let ev : StrongDual ℝ C(K, ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ f
    simpa [ev, ψ_at, Function.comp_def, smul_eq_mul] using hterm_sum.hasSum.map ev ev.continuous
  have hν_pos : IsPositiveFunctional ν := fun f hf ↦ by
    have hle : ψ_at f ≤ ψ f :=
      le_of_tendsto (hψ_at_apply f) (Eventually.of_forall fun F ↦ sum_atomicMass_mul_le hψ F hf)
    change 0 ≤ ψ f - ψ_at f; linarith
  have hν_atomless : ∀ (x : K) (ε : ℝ), 0 < ε →
      ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ν f < ε := fun x ε hε ↦ by
    obtain ⟨r, ⟨f, hf, hfx, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (atomicMass_nonempty ψ x) (lt_add_of_pos_right (atomicMass ψ x) hε)
    have hge : atomicMass ψ x ≤ ψ_at f := by
      have hterm := (hψ_at_apply f).summable.le_tsum x fun y _ ↦
        mul_nonneg (atomicMass_nonneg hψ y) (hf y)
      rwa [(hψ_at_apply f).tsum_eq, hfx, mul_one] at hterm
    exact ⟨f, hf, hfx, show ψ f - ψ_at f < ε by linarith⟩
  exact ⟨ψ_at, ν, by dsimp only [ν]; abel, hmem_cl, hν_pos, hν_atomless⟩

private lemma eq_zero_of_atomless_of_isScatteredSpace
    (hK : TopologicalSpace.IsScatteredSpace K) {ν : StrongDual ℝ C(K, ℝ)}
    (hν_pos : IsPositiveFunctional ν)
    (hν_atomless : ∀ (x : K) (ε : ℝ), 0 < ε →
      ∃ f : C(K, ℝ), (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ν f < ε) : ν = 0 := by
  let IsNullOpen : Set K → Prop := fun U ↦
    IsOpen U ∧ ∀ f : C(K, ℝ), (∀ y, 0 ≤ f y) → (∀ y, y ∉ U → f y = 0) → ν f = 0
  let U₀ : Set K := ⋃ (U : Set K) (_ : IsNullOpen U), U
  let Z : Set K := U₀ᶜ
  have hcompact_dom : ∀ E : Set K, IsCompact E → E ⊆ U₀ →
      ∃ g : C(K, ℝ), (∀ y, 0 ≤ g y) ∧ ν g = 0 ∧ ∀ y ∈ E, 1 ≤ g y := fun E hE_cpt hEU₀ ↦ by
    have hloc : ∀ y : E, ∃ g : C(K, ℝ), (∀ z, 0 ≤ g z) ∧ ν g = 0 ∧ 1 / 2 < g y.1 := fun y ↦ by
      have hyU₀ : y.1 ∈ U₀ := hEU₀ y.2
      simp only [U₀, Set.mem_iUnion, exists_prop] at hyU₀
      obtain ⟨U, hU_null, hyU⟩ := hyU₀
      obtain ⟨u, hu0, hu1, huIcc⟩ := exists_continuous_zero_one_of_isClosed
        hU_null.1.isClosed_compl isClosed_singleton
        (Set.disjoint_singleton_right.mpr (Set.notMem_compl_iff.mpr hyU))
      refine ⟨u, fun z ↦ (huIcc z).1, hU_null.2 u (fun z ↦ (huIcc z).1) (fun z hz ↦ hu0 hz), ?_⟩
      rw [hu1 (Set.mem_singleton y.1)]; norm_num
    choose gy hgy_nonneg hgy_zero hgy_gt using hloc
    let V : E → Set K := fun y ↦ { z : K | 1 / 2 < gy y z }
    obtain ⟨s, hs⟩ := hE_cpt.elim_finite_subcover V
      (fun y ↦ isOpen_lt continuous_const (gy y).continuous)
      (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hgy_gt ⟨z, hz⟩⟩)
    let g : C(K, ℝ) := (2 : ℝ) • ∑ y ∈ s, gy y
    refine ⟨g, fun z ↦ ?_, ?_, fun z hzE ↦ ?_⟩
    · simp only [g, coe_smul, Pi.smul_apply, smul_eq_mul, coe_sum, Finset.sum_apply]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ ↦ hgy_nonneg y z)
    · simp only [g, map_smul, map_sum, smul_eq_mul]
      rw [Finset.sum_eq_zero fun y _ ↦ hgy_zero y, mul_zero]
    · have hzU := hs hzE; simp only [Set.mem_iUnion, exists_prop] at hzU
      obtain ⟨y₀, hy₀s, hy₀V⟩ := hzU
      have hle_sum : gy y₀ z ≤ ∑ y ∈ s, gy y z :=
        Finset.single_le_sum (f := fun y ↦ gy y z) (fun y _ ↦ hgy_nonneg y z) hy₀s
      simp only [g, coe_smul, Pi.smul_apply, smul_eq_mul, coe_sum, Finset.sum_apply]
      linarith [show (1 / 2 : ℝ) < gy y₀ z from hy₀V]
  have hZ_empty : Z = ∅ := by
    by_contra hne
    obtain ⟨x₀, hx₀Z, W, hW_open, hWZ⟩ := hK Z (Set.nonempty_iff_ne_empty.mpr hne)
    have hW_null : IsNullOpen W := by
      refine ⟨hW_open, fun f hf_nonneg hf_supp ↦ le_antisymm ?_ (hν_pos f hf_nonneg)⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let M : ℝ := ‖f‖ + 1
      have hM_pos : 0 < M := by positivity
      have hν1_nonneg : 0 ≤ ν (ContinuousMap.const K 1) := hν_pos _ fun _ ↦ zero_le_one
      let η : ℝ := ε / (2 * (ν (ContinuousMap.const K 1) + 1))
      have hη_pos : 0 < η := by positivity
      obtain ⟨u, hu_nonneg, hux₀, hu_lt⟩ := hν_atomless x₀ (ε / (4 * M)) (by positivity)
      let E : Set K := { y : K | η ≤ f y } ∩ { y : K | u y ≤ 1 / 2 }
      have hE_closed : IsClosed E :=
        (isClosed_le continuous_const f.continuous).inter
          (isClosed_le u.continuous continuous_const)
      have hEU₀ : E ⊆ U₀ := fun y hyE ↦ by
        by_contra hyZ
        have hyW : y ∈ W := by
          by_contra hnotW; have h0 := hf_supp y hnotW; linarith [show η ≤ f y from hyE.1]
        have hy_eq : y = x₀ := by
          have : y ∈ W ∩ Z := ⟨hyW, hyZ⟩; rwa [hWZ, Set.mem_singleton_iff] at this
        subst hy_eq; linarith [show u y ≤ 1 / 2 from hyE.2]
      obtain ⟨g, hg_nonneg, hg_zero, hg_ge⟩ := hcompact_dom E hE_closed.isCompact hEU₀
      let H : C(K, ℝ) := η • ContinuousMap.const K 1 + (2 * M) • u + M • g
      have hfH : ∀ y : K, f y ≤ H y := fun y ↦ by
        have hfy_le : f y ≤ ‖f‖ :=
          (le_abs_self (f y)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y)
        change f y ≤ η * 1 + (2 * M) * u y + M * g y
        have ht2 : 0 ≤ (2 * M) * u y := mul_nonneg (by positivity) (hu_nonneg y)
        have ht3 : 0 ≤ M * g y := mul_nonneg hM_pos.le (hg_nonneg y)
        by_cases h1 : f y < η
        · linarith
        · push Not at h1
          by_cases h2 : u y ≤ 1 / 2
          · have : M ≤ M * g y := by nlinarith [hg_ge y ⟨h1, h2⟩]
            linarith
          · push Not at h2; nlinarith
      have hνf_le : ν f ≤ ν H := isPositiveFunctional_mono hν_pos hfH
      have hνH : ν H = η * ν (ContinuousMap.const K 1) + (2 * M) * ν u + M * ν g := by
        simp [H, map_add, map_smul, smul_eq_mul]
      rw [hνH, hg_zero, mul_zero, add_zero] at hνf_le
      have hterm1 : η * ν (ContinuousMap.const K 1) ≤ ε / 2 := by
        dsimp only [η]
        have hden : 0 < 2 * (ν (ContinuousMap.const K 1) + 1) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
      have hterm2 : (2 * M) * ν u < ε / 2 := calc
        (2 * M) * ν u < (2 * M) * (ε / (4 * M)) := mul_lt_mul_of_pos_left hu_lt (by positivity)
        _ = ε / 2 := by field_simp; ring
      linarith
    exact hx₀Z <| Set.mem_iUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨hW_null,
      (hWZ.symm ▸ Set.mem_singleton x₀).1⟩⟩
  have huniv_sub : (Set.univ : Set K) ⊆ U₀ := fun x _ ↦ by
    by_contra hxZ; have : x ∈ Z := hxZ; rw [hZ_empty] at this; exact this
  obtain ⟨g, -, hg_zero, hg_ge⟩ := hcompact_dom Set.univ isCompact_univ huniv_sub
  have h1_le : ν (ContinuousMap.const K 1) ≤ ν g :=
    isPositiveFunctional_mono hν_pos fun x ↦ hg_ge x (Set.mem_univ x)
  rw [hg_zero] at h1_le
  exact isPositiveFunctional_eq_zero_of_apply_one hν_pos
    (le_antisymm h1_le (hν_pos _ fun _ ↦ zero_le_one))

/-- **Rudin's Atomic Dual Theorem for Scattered Compacta**: for every compact Hausdorff scattered
space `K : Type u`, the real linear span of the Dirac evaluation functionals `evalCLM ℝ x`
(`x : K`) is norm-dense in `StrongDual ℝ C(K, ℝ)`. -/
theorem _root_.TopologicalSpace.IsScatteredSpace.topologicalClosure_span_range_evalCLM
    (hK : TopologicalSpace.IsScatteredSpace K) :
    (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure =
        ⊤ := by
  let S := (Submodule.span ℝ
    (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure
  refine eq_top_iff.mpr fun φ _ ↦ ?_
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, rfl⟩ := exists_jordan_decomp φ
  obtain ⟨ψ₁_at, ν₁, h₁_eq, h₁_mem, hν₁_pos, hν₁_atom⟩ := exists_atomless_decomp hψ₁
  obtain ⟨ψ₂_at, ν₂, h₂_eq, h₂_mem, hν₂_pos, hν₂_atom⟩ := exists_atomless_decomp hψ₂
  have hν₁_zero : ν₁ = 0 := eq_zero_of_atomless_of_isScatteredSpace hK hν₁_pos hν₁_atom
  have hν₂_zero : ν₂ = 0 := eq_zero_of_atomless_of_isScatteredSpace hK hν₂_pos hν₂_atom
  rw [h₁_eq, h₂_eq, hν₁_zero, hν₂_zero, add_zero, add_zero]
  exact S.sub_mem h₁_mem h₂_mem

/-- For every infinite compact Hausdorff scattered space `K`, the topological density of
`StrongDual ℝ C(K, ℝ)` equals the cardinality `#K`. -/
theorem topologicalDensity_strongDual_eq_mk_of_isScatteredSpace [Infinite K]
    (hK : TopologicalSpace.IsScatteredSpace K) :
    TopologicalSpace.topologicalDensity (StrongDual ℝ C(K, ℝ)) = #K :=
  topologicalDensity_strongDual_eq_mk_of_diracSpan_dense hK.topologicalClosure_span_range_evalCLM

/-- Every uncountable compact Hausdorff scattered space `K : Type u` admits an `ω₁`-indexed
semibiorthogonal system in `C(K, ℝ)` paired with Dirac evaluation functionals, constructed via
transfinite peeling of isolated points and Urysohn's lemma. -/
theorem exists_omega_one_isSemibiorthogonal_of_isScatteredSpace [Uncountable K]
    (hK : TopologicalSpace.IsScatteredSpace K) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K),
      NormedSpace.IsSemibiorthogonal x (fun α ↦ ContinuousMap.evalCLM ℝ (t α)) := by
  classical
  let Ω := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
  have hprev_cnt : ∀ α : Ω, Countable { β : Ω // β < α } := fun α ↦ by
    have hlt : α.1.card < Cardinal.aleph 1 := by
      rw [← Cardinal.lt_ord, Cardinal.ord_aleph]
      exact α.2
    have hle : #(Set.Iio α.1) ≤ Cardinal.aleph0 := by
      rw [Ordinal.cardinalMk_Iio]
      exact Cardinal.lift_le_aleph0.mpr
        (Order.le_of_lt_succ (by simpa [Cardinal.succ_aleph0] using hlt))
    have : Countable (Set.Iio α.1) := Cardinal.mk_le_aleph0_iff.mp hle
    exact Function.Injective.countable
      (f := fun p : { β : Ω // β < α } ↦ (⟨p.1.1, p.2⟩ : Set.Iio α.1))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Set.Iio α.1 → Ordinal.{u}) h))
  let step : ∀ α : Ω, (∀ β : Ω, β < α → K × Set K) → K × Set K := fun α rec ↦
    let P : Set K := Set.range fun p : { β : Ω // β < α } ↦ (rec p.1 p.2).1
    have hP_cnt : P.Countable := have := hprev_cnt α; Set.countable_range _
    have hne : (Pᶜ : Set K).Nonempty := Set.nonempty_compl.mpr fun huniv ↦
      not_countable (Set.countable_univ_iff.mp (huniv ▸ hP_cnt))
    let h := hK Pᶜ hne
    (h.choose, h.choose_spec.2.choose)
  let seq : Ω → K × Set K := wellFounded_lt.fix step
  let t : Ω → K := fun α ↦ (seq α).1
  let U : Ω → Set K := fun α ↦ (seq α).2
  let prev : Ω → Set K := fun α ↦ Set.range fun p : { β : Ω // β < α } ↦ t p.1
  have hseq_eq : ∀ α : Ω, seq α = step α (fun β _ ↦ seq β) :=
    fun α ↦ WellFounded.fix_eq wellFounded_lt step α
  have hprop : ∀ α : Ω, t α ∈ (prev α)ᶜ ∧ IsOpen (U α) ∧ U α ∩ (prev α)ᶜ = {t α} := fun α ↦ by
    have hP_cnt : (prev α).Countable := have := hprev_cnt α; Set.countable_range _
    have hne : ((prev α)ᶜ : Set K).Nonempty := Set.nonempty_compl.mpr fun huniv ↦
      not_countable (Set.countable_univ_iff.mp (huniv ▸ hP_cnt))
    have ht_eq : t α = (hK (prev α)ᶜ hne).choose := congrArg Prod.fst (hseq_eq α)
    have hU_eq : U α = (hK (prev α)ᶜ hne).choose_spec.2.choose := congrArg Prod.snd (hseq_eq α)
    rw [ht_eq, hU_eq]
    exact ⟨(hK (prev α)ᶜ hne).choose_spec.1,
      (hK (prev α)ᶜ hne).choose_spec.2.choose_spec.1,
      (hK (prev α)ᶜ hne).choose_spec.2.choose_spec.2⟩
  have hx_ex : ∀ β : Ω, ∃ f : C(K, ℝ),
      (∀ y ∈ (U β)ᶜ, f y = 0) ∧ f (t β) = 1 ∧ ∀ y : K, f y ∈ Set.Icc (0 : ℝ) 1 := fun β ↦ by
    have hp := hprop β
    have htU : t β ∈ U β := (hp.2.2.symm ▸ Set.mem_singleton (t β)).1
    obtain ⟨f, hf0, hf1, hfIcc⟩ := exists_continuous_zero_one_of_isClosed
      hp.2.1.isClosed_compl isClosed_singleton
      (Set.disjoint_singleton_right.mpr (Set.notMem_compl_iff.mpr htU))
    exact ⟨f, hf0, hf1 (Set.mem_singleton (t β)), hfIcc⟩
  choose x hx0 hx1 hxIcc using hx_ex
  refine ⟨x, t, NormedSpace.isSemibiorthogonal_iff.mpr
    ⟨NormedSpace.isHalfBiorthogonal_iff.mpr ⟨fun α ↦ hx1 α, fun α β hβα ↦ ?_⟩,
      fun α β _ ↦ (hxIcc β (t α)).1⟩⟩
  refine hx0 β (t α) fun hmem ↦ ?_
  have hpα := hprop α
  have hpβ := hprop β
  have hsub : (prev α)ᶜ ⊆ (prev β)ᶜ := fun _ hz ⟨p, hp⟩ ↦
    hz ⟨⟨p.1, p.2.trans hβα⟩, hp⟩
  have ht_in : t α ∈ U β ∩ (prev β)ᶜ := ⟨hmem, hsub hpα.1⟩
  rw [hpβ.2.2, Set.mem_singleton_iff] at ht_in
  exact hpα.1 ⟨⟨β, hβα⟩, ht_in.symm⟩

end AtomicAndScattered

end ScatteredDualAndSemibiorthogonal

/-! ### Kunen compactum predicate and structural consequences (under standard Lean axioms) -/

section KunenCompactum

/-- A **Kunen compactum** is a compact Hausdorff scattered space `K` of weight and cardinality
`ℵ₁` all of whose finite powers `Fin n → K` are hereditarily separable. -/
def IsKunenCompactum (K : Type u) [TopologicalSpace K] : Prop :=
  ∃ (_ : CompactSpace K),
    T2Space K ∧ TopologicalSpace.IsScatteredSpace K ∧
    TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 ∧
    #K = Cardinal.aleph 1 ∧
    (∀ n : ℕ, TopologicalSpace.IsHereditarilySeparable (Fin n → K))

/-- Definitional unfolding of `ContinuousMap.IsKunenCompactum`. -/
theorem isKunenCompactum_def (K : Type u) [TopologicalSpace K] :
    IsKunenCompactum K =
      (∃ (_ : CompactSpace K),
        T2Space K ∧ TopologicalSpace.IsScatteredSpace K ∧
        TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 ∧ #K = Cardinal.aleph 1 ∧
        (∀ n : ℕ, TopologicalSpace.IsHereditarilySeparable (Fin n → K))) := rfl

/-- Characterization of `ContinuousMap.IsKunenCompactum`. -/
@[simp, grind =]
theorem isKunenCompactum_iff {K : Type u} [TopologicalSpace K] :
    IsKunenCompactum K ↔
      ∃ (_ : CompactSpace K),
        T2Space K ∧ TopologicalSpace.IsScatteredSpace K ∧
        TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 ∧ #K = Cardinal.aleph 1 ∧
        (∀ n : ℕ, TopologicalSpace.IsHereditarilySeparable (Fin n → K)) := Iff.rfl

section KunenCompactumProjections

variable {K : Type u} [TopologicalSpace K]

/-- Every Kunen compactum is compact. -/
theorem IsKunenCompactum.compactSpace (hK : IsKunenCompactum K) : CompactSpace K := hK.1

/-- Every Kunen compactum is Hausdorff. -/
theorem IsKunenCompactum.t2Space (hK : IsKunenCompactum K) : T2Space K :=
  let ⟨_, h⟩ := hK; h.1

/-- Every Kunen compactum is scattered. -/
theorem IsKunenCompactum.isScatteredSpace (hK : IsKunenCompactum K) :
    TopologicalSpace.IsScatteredSpace K :=
  let ⟨_, h⟩ := hK; h.2.1

/-- Every Kunen compactum has topological weight `ℵ₁`. -/
theorem IsKunenCompactum.topologicalWeight_eq (hK : IsKunenCompactum K) :
    TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 :=
  let ⟨_, h⟩ := hK; h.2.2.1

/-- Every Kunen compactum has cardinality `ℵ₁`. -/
theorem IsKunenCompactum.mk_eq (hK : IsKunenCompactum K) : #K = Cardinal.aleph 1 :=
  let ⟨_, h⟩ := hK; h.2.2.2.1

/-- Every finite power `Fin n → K` of a Kunen compactum is hereditarily separable. -/
theorem IsKunenCompactum.isHereditarilySeparable_pi (hK : IsKunenCompactum K) (n : ℕ) :
    TopologicalSpace.IsHereditarilySeparable (Fin n → K) :=
  let ⟨_, h⟩ := hK; h.2.2.2.2 n

/-- Every Kunen compactum is infinite. -/
theorem IsKunenCompactum.infinite (hK : IsKunenCompactum K) : Infinite K :=
  Cardinal.infinite_iff.mpr <| (Cardinal.aleph0_le_aleph 1).trans_eq hK.mk_eq.symm

/-- For every Kunen compactum `K`, the Dirac evaluation functionals have norm-dense real linear
span in `StrongDual ℝ C(K, ℝ)`. -/
theorem IsKunenCompactum.topologicalClosure_span_range_evalCLM [CompactSpace K]
    (hK : IsKunenCompactum K) :
    (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure =
        ⊤ := by
  have : T2Space K := hK.t2Space
  exact hK.isScatteredSpace.topologicalClosure_span_range_evalCLM

/-- For every Kunen compactum `K`, the function space `C(K, ℝ)` has topological density `ℵ₁`. -/
theorem IsKunenCompactum.topologicalDensity_continuousMap (hK : IsKunenCompactum K) :
    TopologicalSpace.topologicalDensity C(K, ℝ) = Cardinal.aleph 1 := by
  have : CompactSpace K := hK.compactSpace
  have : T2Space K := hK.t2Space
  have : Infinite K := hK.infinite
  rw [topologicalDensity_eq_topologicalWeight K, hK.topologicalWeight_eq]

/-- For every Kunen compactum `K`, the strong dual `StrongDual ℝ C(K, ℝ)` has topological density
`ℵ₁`. -/
theorem IsKunenCompactum.topologicalDensity_strongDual (hK : IsKunenCompactum K) :
    TopologicalSpace.topologicalDensity (StrongDual ℝ C(K, ℝ)) = Cardinal.aleph 1 := by
  have : CompactSpace K := hK.compactSpace
  have : T2Space K := hK.t2Space
  have : Infinite K := hK.infinite
  rw [topologicalDensity_strongDual_eq_mk_of_isScatteredSpace hK.isScatteredSpace, hK.mk_eq]

/-- For every Kunen compactum `K`, the function space `C(K, ℝ)` is nonseparable. -/
theorem IsKunenCompactum.not_separableSpace_continuousMap (hK : IsKunenCompactum K) :
    ¬ TopologicalSpace.SeparableSpace C(K, ℝ) := by
  rw [← TopologicalSpace.aleph_one_le_topologicalDensity_iff_not_separableSpace,
    hK.topologicalDensity_continuousMap]

/-- No Kunen compactum is metrizable. -/
theorem IsKunenCompactum.not_metrizableSpace (hK : IsKunenCompactum K) :
    ¬ TopologicalSpace.MetrizableSpace K := by
  have : CompactSpace K := hK.compactSpace
  exact TopologicalSpace.not_metrizableSpace_of_compact_aleph0_lt_topologicalWeight
    (hK.topologicalWeight_eq.symm ▸ Cardinal.aleph0_lt_aleph_one)

/-- Every finite power `Fin n → K` of a Kunen compactum has hereditary density at most `ℵ₀`. -/
theorem IsKunenCompactum.hereditaryDensity_pi_le_aleph0 (hK : IsKunenCompactum K) (n : ℕ) :
    TopologicalSpace.hereditaryDensity (Fin n → K) ≤ Cardinal.aleph0 :=
  TopologicalSpace.isHereditarilySeparable_iff_hereditaryDensity_le_aleph0.mp
    (hK.isHereditarilySeparable_pi n)

/-- Every continuous biorthogonal system in `C(K, ℝ)` over a Kunen compactum `K` is countable. -/
theorem IsKunenCompactum.countable_of_isBiorthogonal [CompactSpace K] (hK : IsKunenCompactum K)
    {ι : Type*} {g : ι → C(K, ℝ)} {φ : ι → StrongDual ℝ C(K, ℝ)}
    (hbi : NormedSpace.IsBiorthogonal g φ) : Countable ι := by
  have : T2Space K := hK.t2Space
  exact countable_of_isBiorthogonal_of_forall_isHereditarilySeparable_pi
    hK.topologicalClosure_span_range_evalCLM
    (fun n _ ↦ hK.isHereditarilySeparable_pi n) hbi

/-- Every Kunen compactum `K` admits an `ω₁`-indexed semibiorthogonal system in `C(K, ℝ)` paired
with Dirac evaluation functionals. -/
theorem IsKunenCompactum.exists_omega_one_isSemibiorthogonal [CompactSpace K]
    (hK : IsKunenCompactum K) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K),
      NormedSpace.IsSemibiorthogonal x (fun α ↦ ContinuousMap.evalCLM ℝ (t α)) := by
  have : T2Space K := hK.t2Space
  have : Uncountable K := not_countable_iff.mp fun hcnt ↦
    not_le_of_gt Cardinal.aleph0_lt_aleph_one <|
      hK.mk_eq.symm.trans_le (Cardinal.mk_le_aleph0_iff.mpr hcnt)
  exact exists_omega_one_isSemibiorthogonal_of_isScatteredSpace hK.isScatteredSpace

/-- Negative sharpness witness: no second-countable topological space is a Kunen compactum. -/
theorem not_isKunenCompactum_of_secondCountable [SecondCountableTopology K] :
    ¬ IsKunenCompactum K := fun hK ↦
  TopologicalSpace.not_secondCountableTopology_of_aleph0_lt_topologicalWeight
    (hK.topologicalWeight_eq.symm ▸ Cardinal.aleph0_lt_aleph_one) inferInstance

end KunenCompactumProjections

/-- Negative sharpness witness: the closed unit interval `[0, 1] ⊆ ℝ` is not a Kunen compactum. -/
theorem not_isKunenCompactum_unitInterval : ¬ IsKunenCompactum (Set.Icc (0 : ℝ) 1) :=
  not_isKunenCompactum_of_secondCountable

/-- Negative sharpness witness: the finite discrete space `Fin 2` is not a Kunen compactum. -/
theorem not_isKunenCompactum_fin_two : ¬ IsKunenCompactum (Fin 2) :=
  not_isKunenCompactum_of_secondCountable

end KunenCompactum

/-! ### Base-case and sharpness witnesses for `d(C(K, ℝ)) > ℵ₁` semibiorthogonal systems -/

section TodorcevicWitnesses

/-- Base-case density witness: for the discrete space `Set.Iio (Ordinal.omega 2 : Ordinal.{u})`,
its one-point compactification `K` satisfies `ℵ₁ < d(C(K, ℝ))`. -/
theorem aleph_one_lt_topologicalDensity_onePoint_omega_two
    [TopologicalSpace (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))]
    [DiscreteTopology (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))] :
    Cardinal.aleph 1 <
      TopologicalSpace.topologicalDensity
        C(OnePoint (Set.Iio (Ordinal.omega 2 : Ordinal.{u})), ℝ) := by
  let α := Set.Iio (Ordinal.omega 2 : Ordinal.{u})
  have hcard : #α = Cardinal.aleph 2 := by
    change #(Set.Iio (Ordinal.omega 2 : Ordinal.{u})) = Cardinal.aleph 2
    rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega, Cardinal.lift_aleph, Ordinal.lift_ofNat]
  have hinf_α : Infinite α :=
    Cardinal.infinite_iff.mpr ((Cardinal.aleph0_le_aleph 2).trans_eq hcard.symm)
  have hinf_K : Infinite (OnePoint α) := OnePoint.infinite
  rw [topologicalDensity_eq_topologicalWeight (OnePoint α)]
  obtain ⟨B, hB_basis, hB_card⟩ :=
    TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight (OnePoint α)
  rw [← hB_card]
  have hsing_mem : ∀ a : α, ({(a : OnePoint α)} : Set (OnePoint α)) ∈ B := fun a ↦ by
    have hopen : IsOpen ({(a : OnePoint α)} : Set (OnePoint α)) := by
      rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
      exact isOpen_discrete _
    obtain ⟨U, hUB, haU, hUsub⟩ :=
      hB_basis.exists_subset_of_mem_open (Set.mem_singleton (a : OnePoint α)) hopen
    have hUeq : U = {(a : OnePoint α)} :=
      Set.Subset.antisymm hUsub (Set.singleton_subset_iff.mpr haU)
    exact hUeq ▸ hUB
  have hα_le : #α ≤ #B := by
    refine Cardinal.mk_le_of_injective
      (f := fun a : α ↦ (⟨{(a : OnePoint α)}, hsing_mem a⟩ : B)) fun a₁ a₂ h ↦ ?_
    have hset : ({(a₁ : OnePoint α)} : Set (OnePoint α)) = {(a₂ : OnePoint α)} :=
      congrArg Subtype.val h
    exact OnePoint.coe_injective (Set.singleton_injective hset)
  have hlt : Cardinal.aleph 1 < Cardinal.aleph 2 :=
    Cardinal.aleph_lt_aleph.mpr (by norm_num)
  exact hlt.trans_le (hcard ▸ hα_le)

/-- Base-case semibiorthogonal witness: for the discrete space
`Set.Iio (Ordinal.omega 2 : Ordinal.{u})`, `C(OnePoint (Set.Iio ω₂), ℝ)` admits an explicit
`ω₁`-indexed semibiorthogonal (in fact biorthogonal) system with Dirac functionals in ZFC. -/
theorem exists_omega_one_isSemibiorthogonal_onePoint_omega_two
    [TopologicalSpace (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))]
    [DiscreteTopology (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))] :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) →
        C(OnePoint (Set.Iio (Ordinal.omega 2 : Ordinal.{u})), ℝ))
      (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) →
        OnePoint (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))),
      NormedSpace.IsSemibiorthogonal x (fun α ↦ ContinuousMap.evalCLM ℝ (t α)) := by
  let α₂ := Set.Iio (Ordinal.omega 2 : Ordinal.{u})
  let K := OnePoint α₂
  have hω12 : (Ordinal.omega 1 : Ordinal.{u}) < Ordinal.omega 2 :=
    Ordinal.omega_lt_omega.mpr (by norm_num)
  let t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K := fun γ ↦
    ((⟨γ.1, γ.2.trans hω12⟩ : α₂) : K)
  have ht_inj : Function.Injective t := fun γ₁ γ₂ h ↦ by
    have h1 : (⟨γ₁.1, γ₁.2.trans hω12⟩ : α₂) = ⟨γ₂.1, γ₂.2.trans hω12⟩ :=
      OnePoint.coe_injective h
    exact Subtype.ext (congrArg (Subtype.val : α₂ → Ordinal.{u}) h1)
  have hclopen : ∀ γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), IsClopen ({t γ} : Set K) := by
    intro γ
    refine ⟨isClosed_singleton, ?_⟩
    rw [OnePoint.isOpen_iff_of_notMem (by simp [t, OnePoint.infty_ne_coe])]
    exact isOpen_discrete _
  let x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ) := fun γ ↦
    ⟨Set.indicator ({t γ} : Set K) (fun _ ↦ (1 : ℝ)),
      (hclopen γ).continuous_indicator continuous_const⟩
  have hbi : NormedSpace.IsBiorthogonal x (fun γ ↦ ContinuousMap.evalCLM ℝ (t γ)) :=
    NormedSpace.isBiorthogonal_iff.mpr ⟨fun γ ↦ by simp [x], fun γ₁ γ₂ hne ↦ by
      simp [x, ht_inj.ne hne]⟩
  exact ⟨x, t, hbi.isSemibiorthogonal⟩

/-- Sharpness witness: the function space `C([0, 1], ℝ)` has topological density at most `ℵ₀`. -/
theorem topologicalDensity_continuousMap_unitInterval_le_aleph0 :
    TopologicalSpace.topologicalDensity C(Set.Icc (0 : ℝ) 1, ℝ) ≤ Cardinal.aleph0 := by
  have hinf : Infinite (Set.Icc (0 : ℝ) 1) :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨1 / (n + 1 : ℝ), by positivity, by
      rw [div_le_one (by positivity)]
      linarith⟩ : Set.Icc (0 : ℝ) 1)) fun m n h ↦ by
      have hval : (1 : ℝ) / (m + 1 : ℝ) = 1 / (n + 1 : ℝ) := congrArg Subtype.val h
      have hmn : (m : ℝ) + 1 = (n : ℝ) + 1 := by
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp at hval
        exact hval.symm
      exact Nat.cast_injective (show (m : ℝ) = n by linarith)
  rw [topologicalDensity_eq_topologicalWeight (Set.Icc (0 : ℝ) 1)]
  obtain ⟨B, hB_cnt, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis (Set.Icc (0 : ℝ) 1)
  exact (TopologicalSpace.topologicalWeight_le_card_of_isTopologicalBasis hB_basis).trans
    (Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt)

/-- Sharpness witness: `C([0, 1], ℝ)` admits no `ω₁`-indexed semibiorthogonal system. -/
theorem not_exists_omega_one_isSemibiorthogonal_unitInterval :
    ¬ ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(Set.Icc (0 : ℝ) 1, ℝ))
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)),
      NormedSpace.IsSemibiorthogonal x f := by
  rintro ⟨x, f, hsemi⟩
  have : TopologicalSpace.SeparableSpace C(Set.Icc (0 : ℝ) 1, ℝ) :=
    TopologicalSpace.separableSpace_iff_topologicalDensity_le_aleph0.mpr
      topologicalDensity_continuousMap_unitInterval_le_aleph0
  have hcnt : Countable (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :=
    hsemi.countable_of_separableSpace
  have hle : #(Set.Iio (Ordinal.omega 1 : Ordinal.{u})) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hcnt
  rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega, Cardinal.lift_aleph, Ordinal.lift_one] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_aleph_one hle

end TodorcevicWitnesses

end ContinuousMap

end
