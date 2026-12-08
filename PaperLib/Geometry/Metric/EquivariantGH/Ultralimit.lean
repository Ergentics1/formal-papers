module

public import PaperLib.Geometry.Metric.CatZeroIsometry
public import PaperLib.Geometry.Metric.GeodesicConvexHull
public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.Topology.MetricSpace.BoundedLipschitz
public import TauCeti.Topology.MetricSpace.Isometry.Group

import TauCeti.Topology.MetricSpace.Length.Lipschitz

/-!
# Pointed Metric Ultralimits and Geometric Permanence

This module develops closedness of orbits and compactness of orbit-return subsets under the
canonical isometric continuous action of `X ≃ᵢ X`, uniform $D_0$-cocompactness, pointed metric
ultralimits $(X_\omega, d_\omega, x_\omega)$ along arbitrary and free ultrafilters, completeness
along free ultrafilters on $\mathbb{N}$, and geometric permanence of length-to-geodesic, geodesic,
$\mathrm{CAT}(0)$, and geodesic ray extension structures.

## Main declarations

* `IsometryEquiv.subgroup_smul_def`, `IsometryEquiv.isCompact_closedBall_smul_of_isClosed`,
  `IsometryEquiv.isClosed_orbit_of_isClosed`: subgroup action unfolding, compactness of closed
  orbit-return subsets, and closedness of orbits of closed subgroups on proper metric spaces.
* `MulAction.IsCocompactWith`, `MulAction.isCocompactWith_def`, `MulAction.isCocompactWith_iff`,
  `MulAction.IsCocompactWith.compactSpace_orbitRelQuotient`: uniform $D_0$-cocompactness predicate
  $\forall x\, y,\, \exists g,\, d(g \cdot x, y) \le D_0$ and compactness of the orbit quotient.
* `Metric.UltralimitBoundedSeq`, `Metric.MetricUltralimit`, `Metric.ultralimitMk`,
  `Metric.ultralimitBasepoint`, `Metric.instMetricSpaceMetricUltralimit`,
  `Metric.completeSpace_metricUltralimit`, `Metric.instCompleteSpaceMetricUltralimit`:
  pointed metric ultralimit carrier, basepoint, canonical `MetricSpace`, and completeness along free
  ultrafilters on $\mathbb{N}$.
* `Metric.isGeodesicSpace_metricUltralimit_of_eventually`,
  `Metric.instIsGeodesicSpaceMetricUltralimit`,
  `Metric.isGeodesicSpace_metricUltralimit_of_eventually_isLengthSpace`,
  `Metric.isCATZeroSpace_metricUltralimit_of_eventually`,
  `Metric.instIsCATZeroSpaceMetricUltralimit`,
  `Metric.hasGeodesicRayExtension_metricUltralimit_of_eventually`,
  `Metric.hasGeodesicRayExtension_metricUltralimit`: geometric permanence under ultralimits.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology

/-! ### Canonical Isometric Action of `X ≃ᵢ X` and Uniform Cocompactness -/

namespace IsometryEquiv

section EMetricAction

variable {X : Type*} [PseudoEMetricSpace X]

@[simp, grind =]
theorem subgroup_smul_def {Γ : Subgroup (X ≃ᵢ X)} (g : Γ) (x : X) :
    g • x = (g : X ≃ᵢ X) x :=
  rfl

end EMetricAction

section ProperClosedSubgroup

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- In a proper metric space `X`, for any closed subgroup `Γ ≤ (X ≃ᵢ X)`, `x ∈ X`, and `R : ℝ`,
the closed orbit-return subset `{g : Γ | dist (g • x) x ≤ R}` is compact in the subtype topology. -/
theorem isCompact_closedBall_smul_of_isClosed {Γ : Subgroup (X ≃ᵢ X)}
    (hΓ : IsClosed (Γ : Set (X ≃ᵢ X))) (x : X) (R : ℝ) :
    IsCompact {g : Γ | dist (g • x) x ≤ R} := by
  set S : Set (X ≃ᵢ X) := (Γ : Set (X ≃ᵢ X)) ∩ {g : X ≃ᵢ X | dist (g x) x ≤ R}
  suffices hS : IsCompact S by
    have heq : {g : Γ | dist (g • x) x ≤ R} = Subtype.val ⁻¹' S := by
      ext g
      simp [S]
    rw [heq]
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' hS fun g hg ↦ ⟨⟨g, hg.1⟩, rfl⟩
  have hS_closed : IsClosed S :=
    hΓ.inter (isClosed_le ((continuous_id.eval continuous_const).dist continuous_const)
      continuous_const)
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro U hUS
  have hfwd : ∀ z : X, ∃ w ∈ closedBall x (dist z x + max R 0),
      Tendsto (fun g : X ≃ᵢ X ↦ g z) (U : Filter (X ≃ᵢ X)) (𝓝 w) := fun z ↦ by
    have hmem : closedBall x (dist z x + max R 0) ∈ U.map (fun g : X ≃ᵢ X ↦ g z) := by
      refine Filter.mem_map.mpr ?_
      filter_upwards [hUS] with g hg
      rw [mem_preimage, mem_closedBall]
      calc dist (g z) x ≤ dist (g z) (g x) + dist (g x) x := dist_triangle _ _ _
        _ = dist z x + dist (g x) x := by rw [g.dist_eq]
        _ ≤ dist z x + max R 0 := add_le_add le_rfl (hg.2.trans (le_max_left R 0))
    exact (isCompact_closedBall x (dist z x + max R 0)).ultrafilter_le_nhds' _ hmem
  have hinv : ∀ z : X, ∃ w ∈ closedBall x (dist z x + max R 0),
      Tendsto (fun g : X ≃ᵢ X ↦ g.symm z) (U : Filter (X ≃ᵢ X)) (𝓝 w) := fun z ↦ by
    have hmem : closedBall x (dist z x + max R 0) ∈ U.map (fun g : X ≃ᵢ X ↦ g.symm z) := by
      refine Filter.mem_map.mpr ?_
      filter_upwards [hUS] with g hg
      rw [mem_preimage, mem_closedBall]
      calc dist (g.symm z) x ≤ dist (g.symm z) (g.symm x) + dist (g.symm x) x := dist_triangle _ _ _
        _ = dist z x + dist x (g x) := by
          rw [g.symm.dist_eq, ← g.dist_eq (g.symm x) x, g.apply_symm_apply]
        _ ≤ dist z x + max R 0 := by
          rw [dist_comm x (g x)]
          exact add_le_add le_rfl (hg.2.trans (le_max_left R 0))
    exact (isCompact_closedBall x (dist z x + max R 0)).ultrafilter_le_nhds' _ hmem
  choose e _ he_lim using hfwd
  choose e' _ he'_lim using hinv
  have he_isom : Isometry e := Isometry.of_dist_eq fun z₁ z₂ ↦
    tendsto_nhds_unique ((he_lim z₁).dist (he_lim z₂))
      (by simpa only [IsometryEquiv.dist_eq] using tendsto_const_nhds)
  have hleft : ∀ z : X, e' (e z) = z := fun z ↦ by
    have hd : Tendsto (fun g : X ≃ᵢ X ↦ dist (g.symm (e z)) z) (U : Filter (X ≃ᵢ X)) (𝓝 0) := by
      have hcongr : (fun g : X ≃ᵢ X ↦ dist (g.symm (e z)) z) =
          (fun g : X ≃ᵢ X ↦ dist (e z) (g z)) := by
        ext g; rw [← g.dist_eq (g.symm (e z)) z, g.apply_symm_apply]
      rw [hcongr]
      simpa using (tendsto_const_nhds (x := e z)).dist (he_lim z)
    exact dist_eq_zero.mp (tendsto_nhds_unique ((he'_lim (e z)).dist tendsto_const_nhds) hd)
  have hright : ∀ z : X, e (e' z) = z := fun z ↦ by
    have hd : Tendsto (fun g : X ≃ᵢ X ↦ dist (g (e' z)) z) (U : Filter (X ≃ᵢ X)) (𝓝 0) := by
      have hcongr : (fun g : X ≃ᵢ X ↦ dist (g (e' z)) z) =
          (fun g : X ≃ᵢ X ↦ dist (e' z) (g.symm z)) := by
        ext g; rw [← g.symm.dist_eq (g (e' z)) z, g.symm_apply_apply]
      rw [hcongr]
      simpa using (tendsto_const_nhds (x := e' z)).dist (he'_lim z)
    exact dist_eq_zero.mp (tendsto_nhds_unique ((he_lim (e' z)).dist tendsto_const_nhds) hd)
  let E : X ≃ᵢ X :=
    { toFun := e
      invFun := e'
      left_inv := hleft
      right_inv := hright
      isometry_toFun := he_isom }
  have hUE : (U : Filter (X ≃ᵢ X)) ≤ 𝓝 E :=
    IsometryEquiv.tendsto_nhds_iff.mpr fun z ↦ he_lim z
  exact ⟨E, hS_closed.mem_of_tendsto hUE hUS, hUE⟩

/-- Every orbit of a closed subgroup `Γ ≤ (X ≃ᵢ X)` on a proper metric space `X` is closed. -/
theorem isClosed_orbit_of_isClosed {Γ : Subgroup (X ≃ᵢ X)} (hΓ : IsClosed (Γ : Set (X ≃ᵢ X)))
    (x : X) : IsClosed (MulAction.orbit Γ x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u w hu hw
  obtain ⟨R, hR⟩ := hw.isCompact_insert_range.bddAbove_image
    (f := fun z : X ↦ dist z x) (continuous_id.dist continuous_const).continuousOn
  choose g hg_eq using fun n ↦ MulAction.mem_orbit_iff.mp (hu n)
  have hg_mem : ∀ n : ℕ, g n ∈ {γ : Γ | dist (γ • x) x ≤ R} := fun n ↦ by
    change dist (g n • x) x ≤ R
    rw [hg_eq n]
    exact hR ⟨u n, mem_insert_of_mem _ ⟨n, rfl⟩, rfl⟩
  obtain ⟨γ, -, hcl⟩ := (isCompact_closedBall_smul_of_isClosed hΓ x R).exists_mapClusterPt
    (f := atTop) (u := g) (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hg_mem)))
  obtain ⟨U, hU, hγ_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hx_lim : Tendsto (fun n ↦ g n • x) (U : Filter ℕ) (𝓝 (γ • x)) :=
    ((continuous_id.smul continuous_const).tendsto γ).comp hγ_lim
  exact ⟨γ, tendsto_nhds_unique (hx_lim.congr hg_eq) (hw.mono_left hU)⟩

end ProperClosedSubgroup

end IsometryEquiv

namespace MulAction

/-- A scalar action of `G` on a pseudometric space `X` is **$D_0$-cocompact**
(`IsCocompactWith D₀ G X`) if for every `x y : X` there exists `g : G` with `dist (g • x) y ≤ D₀`.
-/
def IsCocompactWith (D₀ : ℝ) (G X : Type*) [PseudoMetricSpace X] [SMul G X] : Prop :=
  ∀ x y : X, ∃ g : G, dist (g • x) y ≤ D₀

/-- Definitional equality for `MulAction.IsCocompactWith`. -/
theorem isCocompactWith_def (D₀ : ℝ) (G X : Type*) [PseudoMetricSpace X] [SMul G X] :
    IsCocompactWith D₀ G X = ∀ x y : X, ∃ g : G, dist (g • x) y ≤ D₀ :=
  rfl

@[simp, grind =]
theorem isCocompactWith_iff {D₀ : ℝ} {G X : Type*} [PseudoMetricSpace X] [SMul G X] :
    IsCocompactWith D₀ G X ↔ ∀ x y : X, ∃ g : G, dist (g • x) y ≤ D₀ :=
  Iff.rfl

theorem IsCocompactWith.mono {D₀ D₁ : ℝ} {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    (h : IsCocompactWith D₀ G X) (hD : D₀ ≤ D₁) : IsCocompactWith D₁ G X :=
  fun x y ↦ let ⟨g, hg⟩ := h x y; ⟨g, hg.trans hD⟩

theorem IsCocompactWith.nonneg {D₀ : ℝ} {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    [Nonempty X] (h : IsCocompactWith D₀ G X) : 0 ≤ D₀ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨g, hg⟩ := h x x
  exact dist_nonneg.trans hg

/-- Under `IsCocompactWith D₀ G X`, the orbit quotient is covered by the image of any closed ball
`closedBall x₀ D₀`. -/
theorem IsCocompactWith.surjective_quotientMk_closedBall {D₀ : ℝ} {G X : Type*} [Group G]
    [PseudoMetricSpace X] [MulAction G X] (h : IsCocompactWith D₀ G X)
    (x₀ : X) (q : orbitRel.Quotient G X) :
    ∃ u ∈ closedBall x₀ D₀, Quotient.mk (orbitRel G X) u = q := by
  refine Quotient.inductionOn q fun y ↦ ?_
  obtain ⟨g, hg⟩ := h y x₀
  exact ⟨g • y, mem_closedBall.mpr hg, orbitRel.Quotient.quotient_smul_eq⟩

/-- For a $D_0$-cocompact group action on a proper pseudometric space `X`, the orbit
quotient `MulAction.orbitRel.Quotient G X` is compact. -/
theorem IsCocompactWith.compactSpace_orbitRelQuotient {D₀ : ℝ} {G X : Type*} [Group G]
    [PseudoMetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X]
    (h : IsCocompactWith D₀ G X) : CompactSpace (orbitRel.Quotient G X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨?_⟩
  have huniv : (univ : Set (orbitRel.Quotient G X)) =
      Quotient.mk (orbitRel G X) '' closedBall x₀ D₀ := by
    ext q
    simp only [mem_univ, mem_image, true_iff]
    exact h.surjective_quotientMk_closedBall x₀ q
  rw [huniv]
  exact (isCompact_closedBall x₀ D₀).image continuous_quotient_mk'

end MulAction

/-! ### Pointed Metric Ultralimits and Geometric Permanence -/

namespace Metric

section UltralimitDefs

variable {ι : Type*} {X : ι → Type*} [∀ j, PseudoMetricSpace (X j)]
variable (X) (x : ∀ j, X j) (ω : Ultrafilter ι)

/-- The type of $\omega$-bounded point selections `y : ∀ j, X j` relative to basepoints `x`,
defined by the existence of `M : ℝ` with `dist (y j) (x j) ≤ M` eventually along `ω`. -/
def UltralimitBoundedSeq : Type _ :=
  {y : ∀ j, X j // ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M}

variable {X x ω}

private lemma exists_eventually_dist_le (y z : UltralimitBoundedSeq X x ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in (ω : Filter ι), dist (y.1 j) (z.1 j) ≤ M := by
  obtain ⟨M₁, hM₁⟩ := y.2
  obtain ⟨M₂, hM₂⟩ := z.2
  refine ⟨max M₁ 0 + max M₂ 0, by positivity, ?_⟩
  filter_upwards [hM₁, hM₂] with j hj₁ hj₂
  calc dist (y.1 j) (z.1 j) ≤ dist (y.1 j) (x j) + dist (x j) (z.1 j) := dist_triangle _ _ _
    _ = dist (y.1 j) (x j) + dist (z.1 j) (x j) := by rw [dist_comm (x j)]
    _ ≤ max M₁ 0 + max M₂ 0 :=
      add_le_add (hj₁.trans (le_max_left _ _)) (hj₂.trans (le_max_left _ _))

/-- Pairwise coordinate distances between $\omega$-bounded selections converge along `ω` to their
`Filter.limUnder`. -/
theorem tendsto_dist_ultralimitBoundedSeq (y z : UltralimitBoundedSeq X x ω) :
    Tendsto (fun j ↦ dist (y.1 j) (z.1 j)) (ω : Filter ι)
      (𝓝 ((ω : Filter ι).limUnder fun j ↦ dist (y.1 j) (z.1 j))) := by
  obtain ⟨M, _, hM⟩ := exists_eventually_dist_le y z
  have hmem : closedBall (0 : ℝ) M ∈ ω.map (fun j ↦ dist (y.1 j) (z.1 j)) := by
    refine mem_map.mpr ?_
    filter_upwards [hM] with j hj
    rw [mem_preimage, mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hj
  obtain ⟨r, -, hr⟩ := (isCompact_closedBall (0 : ℝ) M).ultrafilter_le_nhds' _ hmem
  have ht : Tendsto (fun j ↦ dist (y.1 j) (z.1 j)) (ω : Filter ι) (𝓝 r) := hr
  rwa [ht.limUnder_eq]

lemma limUnder_dist_ultralimitBoundedSeq_nonneg (y z : UltralimitBoundedSeq X x ω) :
    0 ≤ (ω : Filter ι).limUnder fun j ↦ dist (y.1 j) (z.1 j) :=
  ge_of_tendsto (tendsto_dist_ultralimitBoundedSeq y z) (Eventually.of_forall fun _ ↦ dist_nonneg)

lemma limUnder_dist_ultralimitBoundedSeq_comm (y z : UltralimitBoundedSeq X x ω) :
    ((ω : Filter ι).limUnder fun j ↦ dist (y.1 j) (z.1 j)) =
      (ω : Filter ι).limUnder fun j ↦ dist (z.1 j) (y.1 j) := by
  simp_rw [dist_comm]

lemma limUnder_dist_ultralimitBoundedSeq_triangle (y w z : UltralimitBoundedSeq X x ω) :
    ((ω : Filter ι).limUnder fun j ↦ dist (y.1 j) (z.1 j)) ≤
      ((ω : Filter ι).limUnder fun j ↦ dist (y.1 j) (w.1 j)) +
        (ω : Filter ι).limUnder fun j ↦ dist (w.1 j) (z.1 j) :=
  le_of_tendsto_of_tendsto (tendsto_dist_ultralimitBoundedSeq y z)
    ((tendsto_dist_ultralimitBoundedSeq y w).add (tendsto_dist_ultralimitBoundedSeq w z))
    (Eventually.of_forall fun j ↦ dist_triangle (y.1 j) (w.1 j) (z.1 j))

variable (X x ω) in
/-- Equivalence relation on `Metric.UltralimitBoundedSeq X x ω` identifying two $\omega$-bounded
selections whose coordinate distance has $\omega$-limit zero. -/
instance ultralimitSetoid : Setoid (UltralimitBoundedSeq X x ω) where
  r y z := ((ω : Filter ι).limUnder fun j ↦ dist (y.1 j) (z.1 j)) = 0
  iseqv :=
    { refl := fun _ ↦ by
        simpa only [dist_self] using (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq
      symm := fun {y z} h ↦ by rwa [limUnder_dist_ultralimitBoundedSeq_comm]
      trans := fun {y w z} hyw hwz ↦ le_antisymm
        ((limUnder_dist_ultralimitBoundedSeq_triangle y w z).trans (by linarith))
        (limUnder_dist_ultralimitBoundedSeq_nonneg y z) }

variable (X x ω) in
/-- The **pointed metric ultralimit** $X_\omega = \omega\text{-}\lim (X_j, x_j)$ of a family of
pointed pseudometric spaces `(X j, x j)` along an ultrafilter `ω`. -/
def MetricUltralimit : Type _ :=
  Quotient (ultralimitSetoid X x ω)

/-- Quotient constructor projecting an $\omega$-bounded family `y` with witness `hy` to its point in
`Metric.MetricUltralimit X x ω`. -/
def ultralimitMk (y : ∀ j, X j) (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M) :
    MetricUltralimit X x ω :=
  Quotient.mk (ultralimitSetoid X x ω) ⟨y, hy⟩

variable (X x ω) in
/-- Canonical basepoint $x_\omega = [(x_j)_{j \in \iota}]$ of `Metric.MetricUltralimit X x ω`. -/
def ultralimitBasepoint : MetricUltralimit X x ω :=
  ultralimitMk x ⟨0, Eventually.of_forall fun _ ↦ by simp⟩

instance instNonemptyMetricUltralimit : Nonempty (MetricUltralimit X x ω) :=
  ⟨ultralimitBasepoint X x ω⟩

lemma limUnder_dist_ultralimitBoundedSeq_congr {y₁ y₂ z₁ z₂ : UltralimitBoundedSeq X x ω}
    (hy : y₁ ≈ y₂) (hz : z₁ ≈ z₂) :
    ((ω : Filter ι).limUnder fun j ↦ dist (y₁.1 j) (z₁.1 j)) =
      (ω : Filter ι).limUnder fun j ↦ dist (y₂.1 j) (z₂.1 j) := by
  have haux {a₁ a₂ b₁ b₂ : UltralimitBoundedSeq X x ω} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
      ((ω : Filter ι).limUnder fun j ↦ dist (a₁.1 j) (b₁.1 j)) ≤
        (ω : Filter ι).limUnder fun j ↦ dist (a₂.1 j) (b₂.1 j) := by
    have ha0 : ((ω : Filter ι).limUnder fun j ↦ dist (a₁.1 j) (a₂.1 j)) = 0 := ha
    have hb0 : ((ω : Filter ι).limUnder fun j ↦ dist (b₂.1 j) (b₁.1 j)) = 0 := Setoid.symm hb
    calc ((ω : Filter ι).limUnder fun j ↦ dist (a₁.1 j) (b₁.1 j))
        ≤ ((ω : Filter ι).limUnder fun j ↦ dist (a₁.1 j) (a₂.1 j)) +
            (((ω : Filter ι).limUnder fun j ↦ dist (a₂.1 j) (b₂.1 j)) +
              (ω : Filter ι).limUnder fun j ↦ dist (b₂.1 j) (b₁.1 j)) :=
          (limUnder_dist_ultralimitBoundedSeq_triangle a₁ a₂ b₁).trans
            (add_le_add le_rfl (limUnder_dist_ultralimitBoundedSeq_triangle a₂ b₂ b₁))
      _ = (ω : Filter ι).limUnder fun j ↦ dist (a₂.1 j) (b₂.1 j) := by linarith
  exact le_antisymm (haux hy hz) (haux (Setoid.symm hy) (Setoid.symm hz))

/-- Canonical `MetricSpace` structure on `Metric.MetricUltralimit X x ω` with distance
$d_\omega([y], [z]) = \omega\text{-}\lim_j d_j(y_j, z_j)$. -/
noncomputable instance instMetricSpaceMetricUltralimit : MetricSpace (MetricUltralimit X x ω) where
  dist := Quotient.lift₂ (fun y z ↦ (ω : Filter ι).limUnder fun j ↦ dist (y.1 j) (z.1 j))
    fun _ _ _ _ hy hz ↦ limUnder_dist_ultralimitBoundedSeq_congr hy hz
  dist_self u := Quotient.inductionOn u fun y ↦ (ultralimitSetoid X x ω).iseqv.refl y
  dist_comm u v := Quotient.inductionOn₂ u v fun y z ↦ limUnder_dist_ultralimitBoundedSeq_comm y z
  dist_triangle u w v := Quotient.inductionOn₃ u w v fun y q z ↦
    limUnder_dist_ultralimitBoundedSeq_triangle y q z
  edist_dist _ _ := by exact ENNReal.coe_nnreal_eq _
  eq_of_dist_eq_zero {u v} := Quotient.inductionOn₂ u v fun _ _ h ↦ Quotient.sound h

@[simp, grind =]
theorem dist_ultralimitMk (y z : ∀ j, X j)
    (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M)
    (hz : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (z j) (x j) ≤ M) :
    dist (ultralimitMk y hy) (ultralimitMk z hz) =
      (ω : Filter ι).limUnder fun j ↦ dist (y j) (z j) :=
  rfl

/-- Coordinate distances between representatives converge along `ω` to `dist` in
`Metric.MetricUltralimit X x ω`. -/
theorem tendsto_dist_ultralimitMk (y z : ∀ j, X j)
    (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M)
    (hz : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (z j) (x j) ≤ M) :
    Tendsto (fun j ↦ dist (y j) (z j)) (ω : Filter ι)
      (𝓝 (dist (ultralimitMk y hy) (ultralimitMk z hz))) :=
  tendsto_dist_ultralimitBoundedSeq ⟨y, hy⟩ ⟨z, hz⟩

/-- Equality criterion in `Metric.MetricUltralimit X x ω` via vanishing $\omega$-limit of coordinate
distances. -/
theorem ultralimitMk_eq_iff (y z : ∀ j, X j)
    (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M)
    (hz : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (z j) (x j) ≤ M) :
    ultralimitMk y hy = ultralimitMk z hz ↔
      Tendsto (fun j ↦ dist (y j) (z j)) (ω : Filter ι) (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h ↦ h ▸ tendsto_dist_ultralimitMk y z hy hz,
    fun h ↦ tendsto_nhds_unique (tendsto_dist_ultralimitMk y z hy hz) h⟩

/-- If two $\omega$-bounded selections agree eventually along `ω`, they define the same point of
`Metric.MetricUltralimit X x ω`. -/
theorem ultralimitMk_congr {y z : ∀ j, X j}
    (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M)
    (hz : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (z j) (x j) ≤ M)
    (h : ∀ᶠ j in (ω : Filter ι), y j = z j) :
    ultralimitMk y hy = ultralimitMk z hz := by
  rw [ultralimitMk_eq_iff]
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
  filter_upwards [h] with j hj
  simp [hj]

/-- Eventual upper bound on coordinate distances passes to `dist` in `Metric.MetricUltralimit`. -/
theorem dist_ultralimitMk_le_of_eventually {y z : ∀ j, X j}
    (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M)
    (hz : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (z j) (x j) ≤ M) {C : ℝ}
    (hC : ∀ᶠ j in (ω : Filter ι), dist (y j) (z j) ≤ C) :
    dist (ultralimitMk y hy) (ultralimitMk z hz) ≤ C :=
  le_of_tendsto (tendsto_dist_ultralimitMk y z hy hz) hC

/-- Every point `u : MetricUltralimit X x ω` admits a representative selection `y` satisfying the
uniform bound `dist (y j) (x j) ≤ dist u (ultralimitBasepoint X x ω) + 1` for **all** `j : ι`. -/
theorem exists_rep_forall_dist_le (u : MetricUltralimit X x ω) :
    ∃ (y : ∀ j, X j) (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M),
      ultralimitMk y hy = u ∧
        ∀ j : ι, dist (y j) (x j) ≤ dist u (ultralimitBasepoint X x ω) + 1 := by
  classical
  refine Quotient.inductionOn u fun y₀ ↦ ?_
  let u₀ : MetricUltralimit X x ω := ultralimitMk y₀.1 y₀.2
  change ∃ (y : ∀ j, X j) (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M),
    ultralimitMk y hy = u₀ ∧ ∀ j : ι, dist (y j) (x j) ≤ dist u₀ (ultralimitBasepoint X x ω) + 1
  set R := dist u₀ (ultralimitBasepoint X x ω)
  have hlt : ∀ᶠ j in (ω : Filter ι), dist (y₀.1 j) (x j) < R + 1 :=
    (tendsto_dist_ultralimitMk y₀.1 x y₀.2
      ⟨0, Eventually.of_forall fun _ ↦ by simp⟩).eventually
      (gt_mem_nhds (lt_add_of_pos_right R one_pos))
  let y : ∀ j, X j := fun j ↦ if dist (y₀.1 j) (x j) ≤ R + 1 then y₀.1 j else x j
  have hall : ∀ j : ι, dist (y j) (x j) ≤ R + 1 := fun j ↦ by
    dsimp only [y]
    split_ifs with hj
    · exact hj
    · rw [dist_self]
      linarith [dist_nonneg (x := u₀) (y := ultralimitBasepoint X x ω)]
  have hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M :=
    ⟨R + 1, Eventually.of_forall hall⟩
  refine ⟨y, hy, ultralimitMk_congr hy y₀.2 ?_, hall⟩
  filter_upwards [hlt] with j hj
  exact ite_eq_left hj.le

end UltralimitDefs

section UltralimitCompleteness

variable {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] (x : ∀ j, X j) (ω : Ultrafilter ℕ)

private lemma dist_fin_chain_le {Z : Type*} [PseudoMetricSpace Z] (v : ℕ → Z) :
    ∀ a b : ℕ, a ≤ b → dist (v a) (v b) ≤ ∑ k ∈ Finset.Ico a b, dist (v k) (v (k + 1)) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    exact (dist_triangle (v a) (v b) (v (b + 1))).trans (add_le_add ih le_rfl)

private lemma sum_half_pow_Ico_le (a b : ℕ) :
    (∑ k ∈ Finset.Ico a b, ((1 / 2 : ℝ) ^ (k + 1))) ≤ (1 / 2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · induction b, hab using Nat.le_induction with
    | base =>
      rw [Finset.Ico_self, Finset.sum_empty]
      positivity
    | succ b hab ih =>
      -- Sum identity: (1/2)^a - (1/2)^b + (1/2)^(b+1) = (1/2)^a - (1/2)^(b+1)
      suffices h : (∑ k ∈ Finset.Ico a b, ((1 / 2 : ℝ) ^ (k + 1))) =
          (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b by
        rw [Finset.sum_Ico_succ_top hab, h, pow_succ]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) b]
      clear ih
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ m ham ihm =>
        rw [Finset.sum_Ico_succ_top ham, ihm, pow_succ]
        ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Every pointed metric ultralimit along a free ultrafilter on `ℕ` is complete (`CompleteSpace`),
without assuming completeness of the individual spaces `X j`. -/
theorem completeSpace_metricUltralimit {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    CompleteSpace (MetricUltralimit X x ω) := by
  classical
  refine Metric.complete_of_convergent_controlled_sequences (fun k ↦ (1 / 2 : ℝ) ^ (k + 1))
    (fun k ↦ by positivity) fun u hu ↦ ?_
  choose y hy hu_eq hall using fun k ↦ exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) (u k)
  set M₀ : ℝ := dist (u 0) (ultralimitBasepoint X x ω) + 1
  have hstep : ∀ k : ℕ, ∀ᶠ j in (ω : Filter ℕ),
      dist (y k j) (y (k + 1) j) < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have hd : dist (ultralimitMk (y k) (hy k)) (ultralimitMk (y (k + 1)) (hy (k + 1))) <
        (1 / 2 : ℝ) ^ (k + 1) := by
      rw [hu_eq k, hu_eq (k + 1)]
      exact hu k k (k + 1) le_rfl (Nat.le_succ k)
    exact (tendsto_dist_ultralimitMk (y k) (y (k + 1)) (hy k) (hy (k + 1))).eventually
      (gt_mem_nhds hd)
  let A : ℕ → Set ℕ := fun n ↦
    {j : ℕ | n ≤ j ∧ ∀ k < n, dist (y k j) (y (k + 1) j) < (1 / 2 : ℝ) ^ (k + 1)}
  have hA_mem : ∀ n : ℕ, A n ∈ (ω : Filter ℕ) := fun n ↦ by
    have hge : {j : ℕ | n ≤ j} ∈ (ω : Filter ℕ) :=
      hω.le_atTop (eventually_ge_atTop n)
    have hall_lt : (∀ᶠ j in (ω : Filter ℕ),
        ∀ k ∈ Finset.range n, dist (y k j) (y (k + 1) j) < (1 / 2 : ℝ) ^ (k + 1)) :=
      (Finset.range n).finite_toSet.eventually_all.mpr fun k _ ↦ hstep k
    filter_upwards [hge, hall_lt] with j hj₁ hj₂
    exact ⟨hj₁, fun k hk ↦ hj₂ k (Finset.mem_range.mpr hk)⟩
  have hA_anti : ∀ {m n : ℕ}, m ≤ n → A n ⊆ A m := fun hmn j hj ↦
    ⟨hmn.trans hj.1, fun k hk ↦ hj.2 k (hk.trans_le hmn)⟩
  let S : ℕ → Finset ℕ := fun j ↦ (Finset.Icc 1 j).filter (fun n ↦ j ∈ A n)
  have hS_ne : ∀ {j : ℕ}, j ∈ A 1 → (S j).Nonempty := fun {j} hj ↦
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hj.1⟩, hj⟩⟩
  let nIdx : ℕ → ℕ := fun j ↦ if hj : j ∈ A 1 then (S j).max' (hS_ne hj) else 0
  have hnIdx_mem : ∀ {j : ℕ}, j ∈ A 1 → j ∈ A (nIdx j) := fun {j} hj ↦ by
    have hmax := Finset.max'_mem (S j) (hS_ne hj)
    simpa only [nIdx, dite_eq_left hj] using (Finset.mem_filter.mp hmax).2
  have hnIdx_ge : ∀ {m j : ℕ}, 1 ≤ m → j ∈ A m → m ≤ nIdx j := fun {m j} hm hj ↦ by
    have hj1 : j ∈ A 1 := hA_anti hm hj
    have hmem : m ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hj.1⟩, hj⟩
    simpa only [nIdx, dite_eq_left hj1] using Finset.le_max' (S j) m hmem
  let zSeq : ∀ j, X j := fun j ↦ y (nIdx j) j
  have hz_bdd : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ), dist (zSeq j) (x j) ≤ M := by
    refine ⟨M₀ + 1, ?_⟩
    filter_upwards [hA_mem 1] with j hj
    have hjA := hnIdx_mem hj
    calc dist (y (nIdx j) j) (x j)
        ≤ dist (y 0 j) (y (nIdx j) j) + dist (y 0 j) (x j) := by
          rw [dist_comm (y 0 j) (y (nIdx j) j)]; exact dist_triangle _ _ _
      _ ≤ (∑ k ∈ Finset.Ico 0 (nIdx j), dist (y k j) (y (k + 1) j)) + M₀ :=
          add_le_add (dist_fin_chain_le (fun k ↦ y k j) 0 (nIdx j) (Nat.zero_le _)) (hall 0 j)
      _ ≤ (∑ k ∈ Finset.Ico 0 (nIdx j), (1 / 2 : ℝ) ^ (k + 1)) + M₀ := by
          refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) le_rfl
          exact (hjA.2 k (Finset.mem_Ico.mp hk).2).le
      _ ≤ 1 + M₀ := by
          have hpow := sum_half_pow_Ico_le 0 (nIdx j)
          rw [pow_zero] at hpow
          linarith
      _ = M₀ + 1 := add_comm _ _
  have hu_dist : ∀ m : ℕ, 1 ≤ m →
      dist (u m) (ultralimitMk zSeq hz_bdd) ≤ (1 / 2 : ℝ) ^ m := fun m hm ↦ by
    rw [← hu_eq m]
    refine dist_ultralimitMk_le_of_eventually (hy m) hz_bdd ?_
    filter_upwards [hA_mem m] with j hj
    have hj1 : j ∈ A 1 := hA_anti hm hj
    have hjA := hnIdx_mem hj1
    have hmn : m ≤ nIdx j := hnIdx_ge hm hj
    calc dist (y m j) (y (nIdx j) j)
        ≤ ∑ k ∈ Finset.Ico m (nIdx j), dist (y k j) (y (k + 1) j) :=
          dist_fin_chain_le (fun k ↦ y k j) m (nIdx j) hmn
      _ ≤ ∑ k ∈ Finset.Ico m (nIdx j), (1 / 2 : ℝ) ^ (k + 1) :=
          Finset.sum_le_sum fun k hk ↦ (hjA.2 k (Finset.mem_Ico.mp hk).2).le
      _ ≤ (1 / 2 : ℝ) ^ m := sum_half_pow_Ico_le m (nIdx j)
  refine ⟨ultralimitMk zSeq hz_bdd, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hzero : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := (hzero.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  exact (hu_dist m ((le_max_right N 1).trans hm)).trans_lt (hN m ((le_max_left N 1).trans hm))

/-- Typeclass `CompleteSpace` instance on `Metric.MetricUltralimit X x ω` when `[Fact ω.IsFree]`. -/
instance instCompleteSpaceMetricUltralimit [Fact ω.IsFree] :
    CompleteSpace (MetricUltralimit X x ω) :=
  completeSpace_metricUltralimit x Fact.out

/-- Typeclass `CompleteSpace` instance on `Metric.MetricUltralimit X x (Filter.hyperfilter ℕ)`. -/
instance instCompleteSpaceMetricUltralimitHyperfilter :
    CompleteSpace (MetricUltralimit X x (Filter.hyperfilter ℕ)) :=
  completeSpace_metricUltralimit x (Ultrafilter.isFree_hyperfilter ℕ)

end UltralimitCompleteness

section UltralimitStability

variable {ι : Type*} {X : ι → Type*} [∀ j, PseudoMetricSpace (X j)]
variable {x : ∀ j, X j} {ω : Ultrafilter ι}

/-- Permanence of geodesic spaces under ultralimits: if `TauCeti.IsGeodesicSpace (X j)` holds
eventually along `ω`, then `Metric.MetricUltralimit X x ω` is a geodesic space. -/
theorem isGeodesicSpace_metricUltralimit_of_eventually
    (hgeo : ∀ᶠ j in (ω : Filter ι), TauCeti.IsGeodesicSpace (X j)) :
    TauCeti.IsGeodesicSpace (MetricUltralimit X x ω) where
  exists_isGeodesicSegment u v := by
    classical
    obtain ⟨y, hy, rfl, hy_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) u
    obtain ⟨z, hz, rfl, hz_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) v
    let S : Set ι := {j : ι | TauCeti.IsGeodesicSpace (X j)}
    have hS : S ∈ (ω : Filter ι) := hgeo
    have hex : ∀ j : ι, ∃ γ : ℝ → X j,
        j ∈ S → TauCeti.IsGeodesicSegment γ (y j) (z j) := fun j ↦ by
      by_cases hj : j ∈ S
      · have : TauCeti.IsGeodesicSpace (X j) := hj
        obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (y j) (z j)
        exact ⟨γ, fun _ ↦ hγ⟩
      · exact ⟨fun _ ↦ x j, fun h ↦ False.elim (hj h)⟩
    choose γ hγ using hex
    let clamp : ℝ → ℝ := fun t ↦ min 1 (max 0 t)
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_min zero_le_one (le_max_left 0 t), min_le_left 1 (max 0 t)⟩
    have hclamp_eq : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → clamp t = t := fun {t} ht ↦ by
      simp only [clamp, max_eq_right ht.1, min_eq_right ht.2]
    set My : ℝ := dist (ultralimitMk y hy) (ultralimitBasepoint X x ω) + 1
    set Mz : ℝ := dist (ultralimitMk z hz) (ultralimitBasepoint X x ω) + 1
    have hγ_bdd : ∀ t : ℝ, ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι),
        dist (γ j (clamp t)) (x j) ≤ M := fun t ↦ by
      refine ⟨2 * My + Mz, ?_⟩
      filter_upwards [hS] with j hj
      have hseg := hγ j hj
      have hct := hclamp_mem t
      have hd1 : dist (y j) (γ j (clamp t)) = clamp t * dist (y j) (z j) :=
        hseg.dist_source_apply hct
      calc dist (γ j (clamp t)) (x j)
          ≤ dist (γ j (clamp t)) (y j) + dist (y j) (x j) := dist_triangle _ _ _
        _ = clamp t * dist (y j) (z j) + dist (y j) (x j) := by rw [dist_comm _ (y j), hd1]
        _ ≤ 1 * (dist (y j) (x j) + dist (z j) (x j)) + dist (y j) (x j) := by
            refine add_le_add (mul_le_mul hct.2 ?_ dist_nonneg zero_le_one) le_rfl
            rw [dist_comm (z j) (x j)]
            exact dist_triangle (y j) (x j) (z j)
        _ ≤ 2 * My + Mz := by linarith [hy_bdd j, hz_bdd j]
    refine ⟨fun t ↦ ultralimitMk (fun j ↦ γ j (clamp t)) (hγ_bdd t), ?_, ?_, fun s hs t ht ↦ ?_⟩
    · refine ultralimitMk_congr (hγ_bdd 0) hy ?_
      filter_upwards [hS] with j hj
      rw [hclamp_eq (left_mem_Icc.mpr zero_le_one), (hγ j hj).source]
    · refine ultralimitMk_congr (hγ_bdd 1) hz ?_
      filter_upwards [hS] with j hj
      rw [hclamp_eq (right_mem_Icc.mpr zero_le_one), (hγ j hj).target]
    · have hlim_lhs := tendsto_dist_ultralimitMk (fun j ↦ γ j (clamp s)) (fun j ↦ γ j (clamp t))
        (hγ_bdd s) (hγ_bdd t)
      have hlim_rhs : Tendsto (fun j ↦ |s - t| * dist (y j) (z j)) (ω : Filter ι)
          (𝓝 (|s - t| * dist (ultralimitMk y hy) (ultralimitMk z hz))) :=
        tendsto_const_nhds.mul (tendsto_dist_ultralimitMk y z hy hz)
      refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
      filter_upwards [hS] with j hj
      rw [hclamp_eq hs, hclamp_eq ht, (hγ j hj).dist_eq s hs t ht]

/-- If every `X j` is a geodesic space, then `Metric.MetricUltralimit X x ω` is a geodesic space. -/
instance instIsGeodesicSpaceMetricUltralimit [∀ j, TauCeti.IsGeodesicSpace (X j)] :
    TauCeti.IsGeodesicSpace (MetricUltralimit X x ω) :=
  isGeodesicSpace_metricUltralimit_of_eventually (Eventually.of_forall fun _ ↦ inferInstance)

/-- Permanence of geodesic spaces from length spaces along a free ultrafilter on `ℕ`: if
`TauCeti.IsLengthSpace (X j)` holds eventually along `ω`, then `MetricUltralimit X x ω` is a
geodesic space. -/
theorem isGeodesicSpace_metricUltralimit_of_eventually_isLengthSpace
    {X : ℕ → Type*} [∀ j, MetricSpace (X j)] {x : ∀ j, X j} {ω : Ultrafilter ℕ}
    (hω : ω.IsFree) (hlen : ∀ᶠ j in (ω : Filter ℕ), TauCeti.IsLengthSpace (X j)) :
    TauCeti.IsGeodesicSpace (MetricUltralimit X x ω) where
  exists_isGeodesicSegment u v := by
    classical
    obtain ⟨y, hy, rfl, hy_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) u
    obtain ⟨z, hz, rfl, hz_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) v
    let S : Set ℕ := {j : ℕ | TauCeti.IsLengthSpace (X j)}
    have hS : S ∈ (ω : Filter ℕ) := hlen
    let δ : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
    have hδ_pos : ∀ j : ℕ, 0 < δ j := fun j ↦ by dsimp only [δ]; positivity
    have hδ_le : ∀ j : ℕ, δ j ≤ 1 := fun j ↦ div_le_one_of_le₀ (by linarith) (by positivity)
    have hδ_zero : Tendsto δ (ω : Filter ℕ) (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hω.le_atTop
    have hex : ∀ j : ℕ, ∃ γ : unitInterval → X j, j ∈ S →
        γ 0 = y j ∧ γ 1 = z j ∧
          LipschitzWith (Real.toNNReal (dist (y j) (z j) + δ j)) γ := fun j ↦ by
      by_cases hj : j ∈ S
      · have : TauCeti.IsLengthSpace (X j) := hj
        obtain ⟨γ, h0, h1, hlip⟩ := TauCeti.IsLengthSpace.exists_lipschitz_path (x := y j)
          (y := z j) (lt_add_of_pos_right _ (hδ_pos j))
        exact ⟨γ, fun _ ↦ ⟨h0, h1, hlip⟩⟩
      · exact ⟨fun _ ↦ x j, fun h ↦ False.elim (hj h)⟩
    choose γ hγ using hex
    set My : ℝ := dist (ultralimitMk y hy) (ultralimitBasepoint X x ω) + 1
    set Mz : ℝ := dist (ultralimitMk z hz) (ultralimitBasepoint X x ω) + 1
    have hγ_bdd : ∀ t : ℝ, ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ),
        dist (γ j (projIcc 0 1 zero_le_one t)) (x j) ≤ M := fun t ↦ by
      refine ⟨2 * My + Mz + 1, ?_⟩
      filter_upwards [hS] with j hj
      obtain ⟨h0, -, hlip⟩ := hγ j hj
      set τ : unitInterval := projIcc 0 1 zero_le_one t
      have hdτ : dist τ (0 : unitInterval) ≤ 1 := by
        change |(τ : ℝ) - 0| ≤ 1
        rw [sub_zero, abs_of_nonneg τ.2.1]
        exact τ.2.2
      have hstep := hlip.dist_le_mul τ 0
      rw [h0, Real.coe_toNNReal _ (by positivity)] at hstep
      have hd0 := hstep.trans (mul_le_of_le_one_right (by positivity) hdτ)
      have hdyz : dist (y j) (z j) ≤ My + Mz := by
        calc dist (y j) (z j) ≤ dist (y j) (x j) + dist (x j) (z j) := dist_triangle _ _ _
          _ ≤ My + Mz := by rw [dist_comm (x j)]; exact add_le_add (hy_bdd j) (hz_bdd j)
      calc dist (γ j τ) (x j) ≤ dist (γ j τ) (y j) + dist (y j) (x j) := dist_triangle _ _ _
        _ ≤ 2 * My + Mz + 1 := by linarith [hy_bdd j, hδ_le j]
    refine ⟨fun t ↦ ultralimitMk (fun j ↦ γ j (projIcc 0 1 zero_le_one t)) (hγ_bdd t),
      TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ fun s hs t ht hst ↦ ?_⟩
    · refine ultralimitMk_congr (hγ_bdd 0) hy ?_
      filter_upwards [hS] with j hj
      have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : unitInterval) :=
        projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [h0, (hγ j hj).1]
    · refine ultralimitMk_congr (hγ_bdd 1) hz ?_
      filter_upwards [hS] with j hj
      have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : unitInterval) :=
        projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)
      rw [h1, (hγ j hj).2.1]
    · have hdστ : dist (projIcc 0 1 zero_le_one s) (projIcc 0 1 zero_le_one t) = t - s := by
        rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
        change |s - t| = t - s
        rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      have hlim_rhs : Tendsto (fun j ↦ (dist (y j) (z j) + δ j) * (t - s)) (ω : Filter ℕ)
          (𝓝 ((t - s) * dist (ultralimitMk y hy) (ultralimitMk z hz))) := by
        have h1 := ((tendsto_dist_ultralimitMk y z hy hz).add hδ_zero).mul
          (tendsto_const_nhds (x := t - s))
        simpa [add_zero, mul_comm] using h1
      refine le_of_tendsto_of_tendsto
        (tendsto_dist_ultralimitMk _ _ (hγ_bdd s) (hγ_bdd t)) hlim_rhs ?_
      filter_upwards [hS] with j hj
      have hstep :=
        (hγ j hj).2.2.dist_le_mul (projIcc 0 1 zero_le_one s) (projIcc 0 1 zero_le_one t)
      rw [Real.coe_toNNReal _ (by positivity), hdστ] at hstep
      exact hstep

/-- Permanence of `TauCeti.IsCATZeroSpace` under ultralimits: if `TauCeti.IsCATZeroSpace (X j)`
holds eventually along `ω`, then `Metric.MetricUltralimit X x ω` is a $\mathrm{CAT}(0)$ space. -/
theorem isCATZeroSpace_metricUltralimit_of_eventually
    (hcat : ∀ᶠ j in (ω : Filter ι), TauCeti.IsCATZeroSpace (X j)) :
    TauCeti.IsCATZeroSpace (MetricUltralimit X x ω) where
  toIsGeodesicSpace := isGeodesicSpace_metricUltralimit_of_eventually
    (hcat.mono fun _ hj ↦ hj.toIsGeodesicSpace)
  dist_sq_le_of_dist_eq_half {u v m} hum hmv p := by
    classical
    obtain ⟨y, hy, rfl, hy_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) u
    obtain ⟨z, hz, rfl, hz_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) v
    obtain ⟨w, hw, hw_eq, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) m
    obtain ⟨q, hq, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) p
    let S : Set ι := {j : ι | TauCeti.IsCATZeroSpace (X j)}
    have hS : S ∈ (ω : Filter ι) := hcat
    have hex : ∀ j : ι, ∃ mj : X j, j ∈ S →
        dist (y j) mj = dist (y j) (z j) / 2 ∧ dist mj (z j) = dist (y j) (z j) / 2 := fun j ↦ by
      by_cases hj : j ∈ S
      · have : TauCeti.IsCATZeroSpace (X j) := hj
        obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (y j) (z j)
        have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        exact ⟨γ (1 / 2), fun _ ↦ ⟨by linarith [hγ.dist_source_apply hhalf],
          by linarith [hγ.dist_apply_target hhalf]⟩⟩
      · exact ⟨x j, fun h ↦ False.elim (hj h)⟩
    choose mj hmj using hex
    set My : ℝ := dist (ultralimitMk y hy) (ultralimitBasepoint X x ω) + 1
    set Mz : ℝ := dist (ultralimitMk z hz) (ultralimitBasepoint X x ω) + 1
    have hmj_bdd : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (mj j) (x j) ≤ M := by
      refine ⟨2 * My + Mz, ?_⟩
      filter_upwards [hS] with j hj
      have h1 := (hmj j hj).1
      have hMy : 0 ≤ My := dist_nonneg.trans (hy_bdd j)
      have hMz : 0 ≤ Mz := dist_nonneg.trans (hz_bdd j)
      calc dist (mj j) (x j) ≤ dist (mj j) (y j) + dist (y j) (x j) := dist_triangle _ _ _
        _ = dist (y j) (z j) / 2 + dist (y j) (x j) := by rw [dist_comm (mj j) (y j), h1]
        _ ≤ (dist (y j) (x j) + dist (z j) (x j)) / 2 + dist (y j) (x j) := by
            have ht := dist_triangle (y j) (x j) (z j)
            rw [dist_comm (x j) (z j)] at ht
            linarith
        _ ≤ (My + Mz) / 2 + My := by linarith [hy_bdd j, hz_bdd j]
        _ ≤ 2 * My + Mz := by linarith
    set m' : MetricUltralimit X x ω := ultralimitMk mj hmj_bdd
    have hcn : ∀ (r : ∀ j, X j) (hr : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (r j) (x j) ≤ M),
        dist (ultralimitMk r hr) m' ^ 2 ≤
          (dist (ultralimitMk r hr) (ultralimitMk y hy) ^ 2 +
            dist (ultralimitMk r hr) (ultralimitMk z hz) ^ 2) / 2 -
            dist (ultralimitMk y hy) (ultralimitMk z hz) ^ 2 / 4 := fun r hr ↦ by
      refine le_of_tendsto_of_tendsto
        ((tendsto_dist_ultralimitMk r mj hr hmj_bdd).pow 2)
        (((((tendsto_dist_ultralimitMk r y hr hy).pow 2).add
          ((tendsto_dist_ultralimitMk r z hr hz).pow 2)).div_const 2).sub
          (((tendsto_dist_ultralimitMk y z hy hz).pow 2).div_const 4)) ?_
      filter_upwards [hS] with j hj
      have : TauCeti.IsCATZeroSpace (X j) := hj
      exact TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half (hmj j hj).1 (hmj j hj).2 (r j)
    have hm_eq : m' = m := by
      have h_w := hcn w hw
      rw [hw_eq, dist_comm m (ultralimitMk y hy), hum, hmv] at h_w
      have h0 : dist m m' ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact (dist_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm
    exact hm_eq ▸ hcn q hq

/-- If every `X j` is a $\mathrm{CAT}(0)$ space, then `Metric.MetricUltralimit X x ω` is a
$\mathrm{CAT}(0)$ space. -/
instance instIsCATZeroSpaceMetricUltralimit [∀ j, TauCeti.IsCATZeroSpace (X j)] :
    TauCeti.IsCATZeroSpace (MetricUltralimit X x ω) :=
  isCATZeroSpace_metricUltralimit_of_eventually (Eventually.of_forall fun _ ↦ inferInstance)

/-- Permanence of `Metric.HasGeodesicRayExtension` under ultralimits: if
`Metric.HasGeodesicRayExtension (X j)` holds eventually along `ω`, then
`Metric.MetricUltralimit X x ω` satisfies `Metric.HasGeodesicRayExtension`. -/
theorem hasGeodesicRayExtension_metricUltralimit_of_eventually
    (hray : ∀ᶠ j in (ω : Filter ι), HasGeodesicRayExtension (X j)) :
    HasGeodesicRayExtension (MetricUltralimit X x ω) := by
  classical
  rw [hasGeodesicRayExtension_iff]
  intro u v huv
  obtain ⟨y, hy, rfl, hy_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) u
  obtain ⟨z, hz, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) v
  set L : ℝ := dist (ultralimitMk y hy) (ultralimitMk z hz)
  have hL_pos : 0 < L := dist_pos.mpr huv
  have hdist_pos : ∀ᶠ j in (ω : Filter ι), L / 2 < dist (y j) (z j) :=
    (tendsto_dist_ultralimitMk y z hy hz).eventually (lt_mem_nhds (half_lt_self hL_pos))
  let E : Set ι := {j : ι | HasGeodesicRayExtension (X j) ∧ y j ≠ z j}
  have hE : E ∈ (ω : Filter ι) := by
    filter_upwards [hray, hdist_pos] with j hj₁ hj₂
    refine ⟨hj₁, fun heq ↦ ?_⟩
    rw [heq, dist_self] at hj₂
    linarith
  have hex : ∀ j : ι, ∃ η : ℝ → X j, j ∈ E →
      (∀ s t, 0 ≤ s → 0 ≤ t → dist (η s) (η t) = |s - t|) ∧
        η 0 = y j ∧ η (dist (y j) (z j)) = z j := fun j ↦ by
    by_cases hj : j ∈ E
    · obtain ⟨η, hη⟩ := hasGeodesicRayExtension_iff.mp hj.1 hj.2
      exact ⟨η, fun _ ↦ hη⟩
    · exact ⟨fun _ ↦ x j, fun h ↦ False.elim (hj h)⟩
  choose η hη using hex
  set My : ℝ := dist (ultralimitMk y hy) (ultralimitBasepoint X x ω) + 1
  have hη_bdd : ∀ t : ℝ, ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι),
      dist (η j (max 0 t)) (x j) ≤ M := fun t ↦ by
    refine ⟨max 0 t + My, ?_⟩
    filter_upwards [hE] with j hj
    obtain ⟨hiso, h0, -⟩ := hη j hj
    have hd0 : dist (η j (max 0 t)) (y j) = max 0 t := by
      rw [← h0, hiso (max 0 t) 0 (le_max_left 0 t) le_rfl, sub_zero,
        abs_of_nonneg (le_max_left 0 t)]
    calc dist (η j (max 0 t)) (x j)
        ≤ dist (η j (max 0 t)) (y j) + dist (y j) (x j) := dist_triangle _ _ _
      _ ≤ max 0 t + My := by rw [hd0]; exact add_le_add le_rfl (hy_bdd j)
  refine ⟨fun t ↦ ultralimitMk (fun j ↦ η j (max 0 t)) (hη_bdd t), fun s t hs ht ↦ ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique
      (tendsto_dist_ultralimitMk _ _ (hη_bdd s) (hη_bdd t))
      ((tendsto_const_nhds (x := |s - t|)).congr' ?_)
    filter_upwards [hE] with j hj
    rw [(hη j hj).1 (max 0 s) (max 0 t) (le_max_left 0 s) (le_max_left 0 t),
      max_eq_right hs, max_eq_right ht]
  · refine ultralimitMk_congr (hη_bdd 0) hy ?_
    filter_upwards [hE] with j hj
    rw [max_self, (hη j hj).2.1]
  · rw [ultralimitMk_eq_iff]
    have hlim : Tendsto (fun j ↦ |L - dist (y j) (z j)|) (ω : Filter ι) (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := L)).sub (tendsto_dist_ultralimitMk y z hy hz)).abs
      simpa only [show L = dist (ultralimitMk y hy) (ultralimitMk z hz) from rfl, sub_self,
        abs_zero] using h1
    refine hlim.congr' ?_
    filter_upwards [hE] with j hj
    obtain ⟨hiso, -, htarget⟩ := hη j hj
    have htarget' : z j = η j (dist (y j) (z j)) := htarget.symm
    calc |L - dist (y j) (z j)|
        = dist (η j L) (η j (dist (y j) (z j))) :=
          (hiso L (dist (y j) (z j)) hL_pos.le dist_nonneg).symm
      _ = dist (η j (max 0 L)) (z j) := by rw [max_eq_right hL_pos.le, ← htarget']

/-- If every `X j` satisfies `Metric.HasGeodesicRayExtension`, then `Metric.MetricUltralimit X x ω`
satisfies `Metric.HasGeodesicRayExtension`. -/
theorem hasGeodesicRayExtension_metricUltralimit
    (hray : ∀ j, HasGeodesicRayExtension (X j)) :
    HasGeodesicRayExtension (MetricUltralimit X x ω) :=
  hasGeodesicRayExtension_metricUltralimit_of_eventually (Eventually.of_forall hray)

end UltralimitStability

end Metric

