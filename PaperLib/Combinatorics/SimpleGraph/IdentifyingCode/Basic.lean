module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall

/-!
# Identifying Codes, Metric-Ball Density, and Slow Growth on Simple Graphs

Reusable foundations for identifying codes, closed-twin obstructions, asymptotic metric-ball
densities, and the slow growth property on canonical Mathlib `SimpleGraph` carriers:

1. **Identifying sets and identifying codes**: `SimpleGraph.identifyingSet` and
   `SimpleGraph.IsIdentifyingCode`, with set-membership simp rules, domination,
   symmetric-difference characterization, graph-isomorphism invariance, and local radius-`2`
   verification (`edist ≤ 2` and connected `dist ≤ 2`).
2. **Closed-twin-free graphs**: `SimpleGraph.IsClosedTwinFree`
   (`Function.Injective G.closedNeighborSet`), proving that `G` admits an identifying code if and
   only if `G` is closed-twin-free, isomorphism invariance, and an adjacent private-neighbor
   criterion (`SimpleGraph.isClosedTwinFree_of_exists_adj_not_adj`).
3. **Metric-ball densities and minimum identifying-code density**: `SimpleGraph.ballDensityRatio`,
   `SimpleGraph.vertexDensity` (`limsup`), `SimpleGraph.codeDensity` (`sInf`), and
   `SimpleGraph.minIdCodeDensity`, with `[0, 1]` bounds, subset monotonicity, finite connected
   exact evaluation (`|C| / |V|`), and graph-isomorphism invariance.
4. **Slow growth and basepoint invariance**: `SimpleGraph.HasSlowGrowth`, proving automatic local
   finiteness (`SimpleGraph.HasSlowGrowth.isLocallyFinite`), positive finite ball cardinalities,
   `ℕ`-addition, `ℕ`-subtraction, and `ℤ`-shifted ball-volume ratio limits equal to `1`, and
   basepoint invariance `G.vertexDensity C u = G.vertexDensity C v` and
   `G.codeDensity C = G.vertexDensity C w`.
5. **Concrete finite witnesses**: positive and negative witnesses on `pathGraph 4`
   (closed-twin-free, explicit identifying code `{0, 1, 2}` of exact density `3 / 4`, and optimal
   density `minIdCodeDensity = 3 / 4`) and `completeGraph (Fin 3)` (not closed-twin-free, admits no
   identifying code).

## Main declarations

* `SimpleGraph.identifyingSet`, `SimpleGraph.IsIdentifyingCode`, `SimpleGraph.IsClosedTwinFree`.
* `SimpleGraph.IsIdentifyingCode.isDominatingSet`, `SimpleGraph.isIdentifyingCode_iff_symmDiff`,
  `SimpleGraph.isIdentifyingCode_of_edist_le_two`,
  `SimpleGraph.Connected.isIdentifyingCode_of_dist_le_two`,
  `SimpleGraph.exists_isIdentifyingCode_iff_isClosedTwinFree`,
  `SimpleGraph.isClosedTwinFree_of_exists_adj_not_adj`.
* `SimpleGraph.ballDensityRatio`, `SimpleGraph.vertexDensity`, `SimpleGraph.codeDensity`,
  `SimpleGraph.minIdCodeDensity`.
* `SimpleGraph.HasSlowGrowth`, `SimpleGraph.HasSlowGrowth.isLocallyFinite`,
  `SimpleGraph.Connected.hasSlowGrowth_of_finite`,
  `SimpleGraph.HasSlowGrowth.tendsto_closedBallSet_add_nat`,
  `SimpleGraph.HasSlowGrowth.tendsto_closedBallSet_sub_nat`,
  `SimpleGraph.HasSlowGrowth.tendsto_closedBallSet_add_int`,
  `SimpleGraph.HasSlowGrowth.vertexDensity_eq`,
  `SimpleGraph.HasSlowGrowth.codeDensity_eq_vertexDensity`.
-/

@[expose] public section

open scoped symmDiff

namespace SimpleGraph

/-! ### 1. Identifying Sets, Identifying Codes, and Twin-Free Graphs -/

section IdentifyingCodes

variable {V W : Type*}

/-- The **identifying set** $I_C(v) = N[v] \cap C$ of a vertex `v` with respect to `C` in `G`. -/
def identifyingSet (G : SimpleGraph V) (C : Set V) (v : V) : Set V :=
  G.closedNeighborSet v ∩ C

/-- Definitional expansion of `SimpleGraph.identifyingSet`. -/
theorem identifyingSet_def (G : SimpleGraph V) (C : Set V) (v : V) :
    G.identifyingSet C v = G.closedNeighborSet v ∩ C := rfl

/-- Membership in `G.identifyingSet C v` holds iff the vertex equals or is adjacent to `v` and
belongs to `C`. -/
@[simp, grind =]
theorem mem_identifyingSet (G : SimpleGraph V) (C : Set V) (v w : V) :
    w ∈ G.identifyingSet C v ↔ (w = v ∨ G.Adj v w) ∧ w ∈ C := by
  rw [identifyingSet_def, Set.mem_inter_iff, mem_closedNeighborSet]

/-- The identifying set with respect to the empty code is empty. -/
@[simp]
theorem identifyingSet_empty (G : SimpleGraph V) (v : V) : G.identifyingSet ∅ v = ∅ := by
  ext w; simp

/-- The identifying set with respect to `Set.univ` is the closed neighborhood. -/
@[simp]
theorem identifyingSet_univ (G : SimpleGraph V) (v : V) :
    G.identifyingSet Set.univ v = G.closedNeighborSet v := by
  rw [identifyingSet_def, Set.inter_univ]

/-- Monotonicity of `SimpleGraph.identifyingSet` in the code subset `C`. -/
@[gcongr]
theorem identifyingSet_mono {G : SimpleGraph V} {C₁ C₂ : Set V} (h : C₁ ⊆ C₂) (v : V) :
    G.identifyingSet C₁ v ⊆ G.identifyingSet C₂ v :=
  Set.inter_subset_inter_right _ h

/-- Graph isomorphisms commute with `SimpleGraph.identifyingSet`. -/
theorem Iso.image_identifyingSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : Set V) (v : V) : e '' G.identifyingSet C v = H.identifyingSet (e '' C) (e v) := by
  rw [identifyingSet_def, Set.image_inter e.injective, e.image_closedNeighborSet,
    ← identifyingSet_def]

/-- A subset `C : Set V` is an **identifying code** of `G` if every vertex has a nonempty
identifying set `I_C(v)` and the map `v ↦ I_C(v)` is injective on `V`. -/
def IsIdentifyingCode (G : SimpleGraph V) (C : Set V) : Prop :=
  (∀ v : V, (G.identifyingSet C v).Nonempty) ∧ Function.Injective (G.identifyingSet C)

/-- Definitional expansion of `SimpleGraph.IsIdentifyingCode`. -/
theorem isIdentifyingCode_def (G : SimpleGraph V) (C : Set V) :
    G.IsIdentifyingCode C =
      ((∀ v : V, (G.identifyingSet C v).Nonempty) ∧ Function.Injective (G.identifyingSet C)) := rfl

/-- Logical characterization of `SimpleGraph.IsIdentifyingCode`. -/
@[simp, grind =]
theorem isIdentifyingCode_iff {G : SimpleGraph V} {C : Set V} :
    G.IsIdentifyingCode C ↔
      (∀ v : V, (G.identifyingSet C v).Nonempty) ∧ Function.Injective (G.identifyingSet C) :=
  Iff.rfl

/-- Every vertex has a nonempty identifying set under an identifying code. -/
theorem IsIdentifyingCode.identifyingSet_nonempty {G : SimpleGraph V} {C : Set V}
    (h : G.IsIdentifyingCode C) (v : V) : (G.identifyingSet C v).Nonempty := h.1 v

/-- An identifying code induces an injective `identifyingSet` map on vertices. -/
theorem IsIdentifyingCode.injective_identifyingSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsIdentifyingCode C) : Function.Injective (G.identifyingSet C) := h.2

/-- Every identifying code of `G` is a dominating set of `G`. -/
theorem IsIdentifyingCode.isDominatingSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsIdentifyingCode C) : G.IsDominatingSet C := by
  rw [isDominatingSet_iff]
  intro u
  obtain ⟨v, hv⟩ := h.identifyingSet_nonempty u
  rw [mem_identifyingSet] at hv
  rcases hv with ⟨rfl | hadj, hvC⟩
  · exact Or.inl hvC
  · exact Or.inr ⟨v, hvC, hadj⟩

/-- Symmetric-difference characterization of identifying codes: `C` is an identifying code of `G`
iff every `I_C(v)` is nonempty and `(N[u] ∆ N[v]) ∩ C` is nonempty whenever `u ≠ v`. -/
theorem isIdentifyingCode_iff_symmDiff {G : SimpleGraph V} {C : Set V} :
    G.IsIdentifyingCode C ↔
      (∀ v : V, (G.identifyingSet C v).Nonempty) ∧
        ∀ ⦃u v : V⦄, u ≠ v → ((G.closedNeighborSet u ∆ G.closedNeighborSet v) ∩ C).Nonempty := by
  rw [isIdentifyingCode_iff]
  refine and_congr_right' ?_
  have hdist : ∀ u v : V,
      (G.closedNeighborSet u ∆ G.closedNeighborSet v) ∩ C =
        G.identifyingSet C u ∆ G.identifyingSet C v := fun u v ↦ by
    ext x
    simp only [identifyingSet_def, Set.mem_inter_iff, Set.mem_symmDiff]
    tauto
  refine ⟨fun hinj u v huv ↦ ?_, fun hsep u v heq ↦ ?_⟩
  · rw [hdist]
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply huv (hinj (Set.ext fun x ↦ ?_))
    have hx : x ∉ G.identifyingSet C u ∆ G.identifyingSet C v := by simp [hempty]
    rw [Set.mem_symmDiff] at hx
    tauto
  · by_contra huv
    obtain ⟨x, hx⟩ := hsep huv
    rw [hdist, heq, symmDiff_self, Set.bot_eq_empty] at hx
    exact Set.notMem_empty x hx

/-- Graph isomorphisms preserve identifying codes. -/
theorem Iso.isIdentifyingCode_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : Set V) : H.IsIdentifyingCode (e '' C) ↔ G.IsIdentifyingCode C := by
  rw [isIdentifyingCode_iff, isIdentifyingCode_iff]
  refine ⟨fun ⟨hdom, hinj⟩ ↦ ⟨fun v ↦ ?_, fun u v heq ↦ ?_⟩,
    fun ⟨hdom, hinj⟩ ↦ ⟨fun w ↦ ?_, fun w₁ w₂ heq ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := hdom (e v)
    rw [← e.image_identifyingSet] at hw
    rcases hw with ⟨u, hu, rfl⟩
    exact ⟨u, hu⟩
  · apply e.injective
    apply hinj
    rw [← e.image_identifyingSet, ← e.image_identifyingSet, heq]
  · obtain ⟨v, rfl⟩ := e.surjective w
    rw [← e.image_identifyingSet]
    exact (hdom v).image e
  · obtain ⟨u, rfl⟩ := e.surjective w₁
    obtain ⟨v, rfl⟩ := e.surjective w₂
    rw [← e.image_identifyingSet, ← e.image_identifyingSet] at heq
    exact congrArg e (hinj (Set.image_injective.mpr e.injective heq))

/-- Local radius-`2` criterion for identifying codes: if every vertex has a nonempty identifying
set and distinct vertices at extended distance at most `2` have distinct identifying sets, then `C`
is an identifying code of `G`. -/
theorem isIdentifyingCode_of_edist_le_two {G : SimpleGraph V} {C : Set V}
    (hdom : ∀ u, (G.identifyingSet C u).Nonempty)
    (hsep : ∀ ⦃u v⦄, u ≠ v → G.edist u v ≤ 2 → G.identifyingSet C u ≠ G.identifyingSet C v) :
    G.IsIdentifyingCode C := by
  refine ⟨hdom, fun u v heq ↦ ?_⟩
  by_contra huv
  obtain ⟨z, hzu⟩ := hdom u
  have hzv : z ∈ G.identifyingSet C v := heq ▸ hzu
  rw [mem_identifyingSet] at hzu hzv
  have huz : G.edist u z ≤ 1 := by
    rcases hzu.1 with rfl | hadj
    · simp
    · exact (edist_eq_one_iff_adj.mpr hadj).le
  have hzv' : G.edist z v ≤ 1 := by
    rcases hzv.1 with rfl | hadj
    · simp
    · exact (edist_eq_one_iff_adj.mpr hadj.symm).le
  have huv_le : G.edist u v ≤ 2 :=
    calc G.edist u v ≤ G.edist u z + G.edist z v := G.edist_triangle
      _ ≤ 1 + 1 := add_le_add huz hzv'
      _ = 2 := one_add_one_eq_two
  exact hsep huv huv_le heq

/-- On a connected graph, `C` is an identifying code whenever every `I_C(u)` is nonempty and
distinct vertices at `ℕ`-valued shortest-path distance `G.dist u v ≤ 2` have distinct identifying
sets. -/
theorem Connected.isIdentifyingCode_of_dist_le_two {G : SimpleGraph V} (hconn : G.Connected)
    {C : Set V} (hdom : ∀ u, (G.identifyingSet C u).Nonempty)
    (hsep : ∀ ⦃u v⦄, u ≠ v → G.dist u v ≤ 2 → G.identifyingSet C u ≠ G.identifyingSet C v) :
    G.IsIdentifyingCode C :=
  isIdentifyingCode_of_edist_le_two hdom fun u v huv hed ↦
    hsep huv (Nat.cast_le.mp (show (G.dist u v : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) by
      simpa [(hconn u v).coe_dist_eq_edist] using hed))

/-- A simple graph `G` is **closed-twin-free** (twin-free in the identifying-code sense) if no two
distinct vertices have identical closed neighborhoods, i.e., `G.closedNeighborSet` is injective. -/
def IsClosedTwinFree (G : SimpleGraph V) : Prop := Function.Injective G.closedNeighborSet

/-- Definitional expansion of `SimpleGraph.IsClosedTwinFree`. -/
theorem isClosedTwinFree_def (G : SimpleGraph V) :
    G.IsClosedTwinFree = Function.Injective G.closedNeighborSet := rfl

/-- Logical characterization of `SimpleGraph.IsClosedTwinFree`. -/
@[simp, grind =]
theorem isClosedTwinFree_iff {G : SimpleGraph V} :
    G.IsClosedTwinFree ↔ Function.Injective G.closedNeighborSet := Iff.rfl

/-- Any graph admitting an identifying code is closed-twin-free. -/
theorem IsIdentifyingCode.isClosedTwinFree {G : SimpleGraph V} {C : Set V}
    (h : G.IsIdentifyingCode C) : G.IsClosedTwinFree :=
  fun _ _ huv ↦ h.injective_identifyingSet (by rw [identifyingSet_def, identifyingSet_def, huv])

/-- The full vertex set `Set.univ` is an identifying code of `G` if and only if `G` is
closed-twin-free. -/
theorem isIdentifyingCode_univ_iff {G : SimpleGraph V} :
    G.IsIdentifyingCode Set.univ ↔ G.IsClosedTwinFree :=
  ⟨fun h ↦ h.isClosedTwinFree, fun h ↦
    ⟨fun v ↦ ⟨v, by simp⟩, fun u v heq ↦ h (by simpa [identifyingSet_univ] using heq)⟩⟩

/-- A simple graph `G` admits an identifying code if and only if `G` is closed-twin-free. -/
theorem exists_isIdentifyingCode_iff_isClosedTwinFree {G : SimpleGraph V} :
    (∃ C : Set V, G.IsIdentifyingCode C) ↔ G.IsClosedTwinFree :=
  ⟨fun ⟨_, hC⟩ ↦ hC.isClosedTwinFree, fun h ↦ ⟨Set.univ, isIdentifyingCode_univ_iff.mpr h⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsClosedTwinFree`. -/
theorem Iso.isClosedTwinFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsClosedTwinFree ↔ H.IsClosedTwinFree := by
  rw [← isIdentifyingCode_univ_iff, ← isIdentifyingCode_univ_iff,
    ← e.isIdentifyingCode_image_iff Set.univ, Set.image_univ_of_surjective e.surjective]

/-- Private-neighbor criterion for closed-twin-freeness: if for every ordered adjacent pair
`G.Adj u v` there exists `w ≠ v` adjacent to `u` and not adjacent to `v`, then `G` is
closed-twin-free. -/
theorem isClosedTwinFree_of_exists_adj_not_adj {G : SimpleGraph V}
    (h : ∀ ⦃u v⦄, G.Adj u v → ∃ w, G.Adj u w ∧ w ≠ v ∧ ¬G.Adj v w) : G.IsClosedTwinFree := by
  intro u v huv
  by_contra hne
  have hu_mem : u ∈ G.closedNeighborSet v := huv ▸ G.self_mem_closedNeighborSet u
  rw [mem_closedNeighborSet] at hu_mem
  have hadj : G.Adj u v := (hu_mem.resolve_left hne).symm
  obtain ⟨w, huw, hwv, hnvw⟩ := h hadj
  have hw_mem : w ∈ G.closedNeighborSet v :=
    huv ▸ (G.mem_closedNeighborSet u w).mpr (Or.inr huw)
  rw [mem_closedNeighborSet] at hw_mem
  exact hw_mem.elim hwv hnvw

end IdentifyingCodes

/-! ### 2. Metric-Ball Density, Code Density, and Minimum Identifying-Code Density -/

section BallDensity

variable {V W : Type*}

/-- The finite-ball density ratio `|C ∩ N_r[w]| / |N_r[w]|` of `C` around `w` at radius `r`. -/
noncomputable def ballDensityRatio (G : SimpleGraph V) (C : Set V) (w : V) (r : ℕ) : ℝ :=
  ((C ∩ G.closedBallSet w r).ncard : ℝ) / ((G.closedBallSet w r).ncard : ℝ)

/-- Definitional expansion of `SimpleGraph.ballDensityRatio`. -/
theorem ballDensityRatio_def (G : SimpleGraph V) (C : Set V) (w : V) (r : ℕ) :
    G.ballDensityRatio C w r =
      ((C ∩ G.closedBallSet w r).ncard : ℝ) / ((G.closedBallSet w r).ncard : ℝ) := rfl

/-- Every finite-ball density ratio is nonnegative. -/
theorem ballDensityRatio_nonneg (G : SimpleGraph V) (C : Set V) (w : V) (r : ℕ) :
    0 ≤ G.ballDensityRatio C w r := by
  rw [ballDensityRatio_def]
  positivity

/-- Every finite-ball density ratio is at most `1`. -/
theorem ballDensityRatio_le_one (G : SimpleGraph V) (C : Set V) (w : V) (r : ℕ) :
    G.ballDensityRatio C w r ≤ 1 := by
  rw [ballDensityRatio_def]
  by_cases hfin : (G.closedBallSet w r).Finite
  · exact div_le_one_of_le₀
      (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_right hfin)) (Nat.cast_nonneg _)
  · have hzero : (G.closedBallSet w r).ncard = 0 := Set.Infinite.ncard hfin
    simp [hzero]

/-- Monotonicity of `SimpleGraph.ballDensityRatio` in the subset `C`. -/
@[gcongr]
theorem ballDensityRatio_mono {G : SimpleGraph V} {C₁ C₂ : Set V} (h : C₁ ⊆ C₂) (w : V) (r : ℕ) :
    G.ballDensityRatio C₁ w r ≤ G.ballDensityRatio C₂ w r := by
  rw [ballDensityRatio_def, ballDensityRatio_def]
  by_cases hfin : (G.closedBallSet w r).Finite
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
        (hfin.subset Set.inter_subset_right)))
      (Nat.cast_nonneg _)
  · have hzero : (G.closedBallSet w r).ncard = 0 := Set.Infinite.ncard hfin
    simp [hzero]

/-- `G.ballDensityRatio C w` is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_ballDensityRatio (G : SimpleGraph V) (C : Set V) (w : V) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (G.ballDensityRatio C w) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (G.ballDensityRatio_le_one C w))⟩

/-- `G.ballDensityRatio C w` is cobounded under `(· ≤ ·)` along `Filter.atTop`. -/
theorem isCoboundedUnder_ballDensityRatio (G : SimpleGraph V) (C : Set V) (w : V) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (G.ballDensityRatio C w) :=
  ⟨0, fun _ ha ↦ let ⟨r, hr⟩ := (Filter.eventually_map.mp ha).exists
    (G.ballDensityRatio_nonneg C w r).trans hr⟩

/-- The **vertex density** $\mathrm{d}_w(C) = \limsup_{r \to \infty} |C \cap N_r[w]| / |N_r[w]|$
of a subset `C : Set V` at vertex `w : V`. -/
noncomputable def vertexDensity (G : SimpleGraph V) (C : Set V) (w : V) : ℝ :=
  Filter.limsup (G.ballDensityRatio C w) Filter.atTop

/-- Definitional expansion of `SimpleGraph.vertexDensity`. -/
theorem vertexDensity_def (G : SimpleGraph V) (C : Set V) (w : V) :
    G.vertexDensity C w = Filter.limsup (G.ballDensityRatio C w) Filter.atTop := rfl

/-- The vertex density `G.vertexDensity C w` is nonnegative. -/
theorem vertexDensity_nonneg (G : SimpleGraph V) (C : Set V) (w : V) :
    0 ≤ G.vertexDensity C w :=
  Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall (G.ballDensityRatio_nonneg C w)).frequently
    (G.isBoundedUnder_ballDensityRatio C w)

/-- The vertex density `G.vertexDensity C w` is at most `1`. -/
theorem vertexDensity_le_one (G : SimpleGraph V) (C : Set V) (w : V) :
    G.vertexDensity C w ≤ 1 :=
  Filter.limsup_le_of_le (G.isCoboundedUnder_ballDensityRatio C w)
    (Filter.Eventually.of_forall (G.ballDensityRatio_le_one C w))

/-- Monotonicity of `SimpleGraph.vertexDensity` in the subset `C`. -/
@[gcongr]
theorem vertexDensity_mono {G : SimpleGraph V} {C₁ C₂ : Set V} (h : C₁ ⊆ C₂) (w : V) :
    G.vertexDensity C₁ w ≤ G.vertexDensity C₂ w :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall (G.ballDensityRatio_mono h w))
    (G.isCoboundedUnder_ballDensityRatio C₁ w) (G.isBoundedUnder_ballDensityRatio C₂ w)

/-- The **code density** $\mathrm{d}(C) = \inf_{w \in V} \mathrm{d}_w(C)$ of `C : Set V` in `G`. -/
noncomputable def codeDensity (G : SimpleGraph V) (C : Set V) : ℝ :=
  sInf (Set.range (G.vertexDensity C))

/-- Definitional expansion of `SimpleGraph.codeDensity`. -/
theorem codeDensity_def (G : SimpleGraph V) (C : Set V) :
    G.codeDensity C = sInf (Set.range (G.vertexDensity C)) := rfl

/-- The code density `G.codeDensity C` is nonnegative. -/
theorem codeDensity_nonneg (G : SimpleGraph V) (C : Set V) : 0 ≤ G.codeDensity C :=
  Real.sInf_nonneg fun _ ⟨w, hw⟩ ↦ hw ▸ G.vertexDensity_nonneg C w

/-- The code density `G.codeDensity C` is bounded above by the vertex density at every vertex. -/
theorem codeDensity_le_vertexDensity (G : SimpleGraph V) (C : Set V) (w : V) :
    G.codeDensity C ≤ G.vertexDensity C w :=
  csInf_le ⟨0, fun _ ⟨u, hu⟩ ↦ hu ▸ G.vertexDensity_nonneg C u⟩ ⟨w, rfl⟩

/-- On a nonempty vertex set, `G.codeDensity C ≤ 1`. -/
theorem codeDensity_le_one [Nonempty V] (G : SimpleGraph V) (C : Set V) :
    G.codeDensity C ≤ 1 :=
  let ⟨w⟩ := ‹Nonempty V›
  (G.codeDensity_le_vertexDensity C w).trans (G.vertexDensity_le_one C w)

/-- Monotonicity of `SimpleGraph.codeDensity` in the subset `C`. -/
@[gcongr]
theorem codeDensity_mono {G : SimpleGraph V} {C₁ C₂ : Set V} (h : C₁ ⊆ C₂) :
    G.codeDensity C₁ ≤ G.codeDensity C₂ := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [codeDensity_def, codeDensity_def, Set.range_eq_empty, Set.range_eq_empty]
  · obtain ⟨w₀⟩ := hNE
    refine le_csInf ⟨G.vertexDensity C₂ w₀, ⟨w₀, rfl⟩⟩ ?_
    rintro x ⟨w, rfl⟩
    exact (G.codeDensity_le_vertexDensity C₁ w).trans (G.vertexDensity_mono h w)

/-- The **minimum identifying-code density**
$\mathrm{d}^*(G) = \inf\{\mathrm{d}(C) \mid C \text{ is an identifying code of } G\}$. -/
noncomputable def minIdCodeDensity (G : SimpleGraph V) : ℝ :=
  sInf (G.codeDensity '' {C : Set V | G.IsIdentifyingCode C})

/-- Definitional expansion of `SimpleGraph.minIdCodeDensity`. -/
theorem minIdCodeDensity_def (G : SimpleGraph V) :
    G.minIdCodeDensity = sInf (G.codeDensity '' {C : Set V | G.IsIdentifyingCode C}) := rfl

/-- `G.minIdCodeDensity` is nonnegative. -/
theorem minIdCodeDensity_nonneg (G : SimpleGraph V) : 0 ≤ G.minIdCodeDensity :=
  Real.sInf_nonneg fun _ ⟨C, _, hC⟩ ↦ hC ▸ G.codeDensity_nonneg C

/-- Every identifying code `C` of `G` satisfies `G.minIdCodeDensity ≤ G.codeDensity C`. -/
theorem minIdCodeDensity_le_of_isIdentifyingCode {G : SimpleGraph V} {C : Set V}
    (hC : G.IsIdentifyingCode C) : G.minIdCodeDensity ≤ G.codeDensity C :=
  csInf_le ⟨0, fun _ ⟨D, _, hD⟩ ↦ hD ▸ G.codeDensity_nonneg D⟩ ⟨C, hC, rfl⟩

/-- On a closed-twin-free graph, a uniform lower bound across all identifying codes bounds
`G.minIdCodeDensity` from below. -/
theorem le_minIdCodeDensity_of_forall {G : SimpleGraph V} (htf : G.IsClosedTwinFree) {q : ℝ}
    (h : ∀ C : Set V, G.IsIdentifyingCode C → q ≤ G.codeDensity C) :
    q ≤ G.minIdCodeDensity :=
  le_csInf ⟨G.codeDensity Set.univ, ⟨Set.univ, isIdentifyingCode_univ_iff.mpr htf, rfl⟩⟩
    fun _ ⟨C, hC, hEq⟩ ↦ hEq ▸ h C hC

/-- On a nonempty closed-twin-free graph, `G.minIdCodeDensity ≤ 1`. -/
theorem minIdCodeDensity_le_one [Nonempty V] {G : SimpleGraph V} (htf : G.IsClosedTwinFree) :
    G.minIdCodeDensity ≤ 1 :=
  (G.minIdCodeDensity_le_of_isIdentifyingCode (isIdentifyingCode_univ_iff.mpr htf)).trans
    (G.codeDensity_le_one Set.univ)

/-- Graph isomorphisms map closed metric balls to closed metric balls. -/
theorem Iso.image_closedBallSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (w : V) (r : ℕ) : e '' G.closedBallSet w r = H.closedBallSet (e w) r := by
  ext y
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · subst hy
    rw [mem_closedBallSet] at hx ⊢
    simpa [e.edist_eq] using hx
  · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_closedBallSet] at hy ⊢
    have heq : H.edist (e w) (e (e.symm y)) = G.edist w (e.symm y) := e.edist_eq w (e.symm y)
    rw [e.apply_symm_apply] at heq
    exact heq ▸ hy

/-- Graph isomorphisms preserve finite-ball density ratios. -/
theorem Iso.ballDensityRatio_image_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : Set V) (w : V) (r : ℕ) :
    H.ballDensityRatio (e '' C) (e w) r = G.ballDensityRatio C w r := by
  rw [ballDensityRatio_def, ballDensityRatio_def, ← e.image_closedBallSet,
    ← Set.image_inter e.injective, Set.ncard_image_of_injective _ e.injective,
    Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve vertex density. -/
theorem Iso.vertexDensity_image_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : Set V) (w : V) : H.vertexDensity (e '' C) (e w) = G.vertexDensity C w := by
  rw [vertexDensity_def, vertexDensity_def]
  congr 1
  ext r
  exact e.ballDensityRatio_image_eq C w r

/-- Graph isomorphisms preserve code density. -/
theorem Iso.codeDensity_image_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : Set V) : H.codeDensity (e '' C) = G.codeDensity C := by
  rw [codeDensity_def, codeDensity_def]
  congr 1
  ext x
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨e v, by rw [e.vertexDensity_image_eq, hv]⟩⟩
  obtain ⟨v, rfl⟩ := e.surjective y
  exact ⟨v, by rwa [e.vertexDensity_image_eq] at hy⟩

/-- Graph isomorphisms preserve minimum identifying-code density. -/
theorem Iso.minIdCodeDensity_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.minIdCodeDensity = H.minIdCodeDensity := by
  rw [minIdCodeDensity_def, minIdCodeDensity_def]
  congr 1
  ext x
  refine ⟨fun ⟨C, hC, hx⟩ ↦ ⟨e '' C, (e.isIdentifyingCode_image_iff C).mpr hC,
      by rw [e.codeDensity_image_eq, hx]⟩,
    fun ⟨D, hD, hx⟩ ↦ ⟨e.symm '' D, (e.symm.isIdentifyingCode_image_iff D).mpr hD,
      by rw [e.symm.codeDensity_image_eq, hx]⟩⟩

end BallDensity

/-! ### 3. The Slow Growth Property and Basepoint Invariance -/

section SlowGrowth

variable {V W : Type*}

/-- A simple graph `G` has the **slow growth property** if `G` is connected and there exists a
vertex `s : V` such that `|N_{r+1}[s]| / |N_r[s]| → 1` as `r → ∞`. -/
def HasSlowGrowth (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ s : V,
    Filter.Tendsto
      (fun r : ℕ ↦ ((G.closedBallSet s (r + 1)).ncard : ℝ) / ((G.closedBallSet s r).ncard : ℝ))
      Filter.atTop (nhds 1)

/-- Definitional expansion of `SimpleGraph.HasSlowGrowth`. -/
theorem hasSlowGrowth_def (G : SimpleGraph V) :
    G.HasSlowGrowth =
      (G.Connected ∧ ∃ s : V,
        Filter.Tendsto
          (fun r : ℕ ↦ ((G.closedBallSet s (r + 1)).ncard : ℝ) / ((G.closedBallSet s r).ncard : ℝ))
          Filter.atTop (nhds 1)) := rfl

/-- Logical characterization of `SimpleGraph.HasSlowGrowth`. -/
@[simp, grind =]
theorem hasSlowGrowth_iff {G : SimpleGraph V} :
    G.HasSlowGrowth ↔
      G.Connected ∧ ∃ s : V,
        Filter.Tendsto
          (fun r : ℕ ↦ ((G.closedBallSet s (r + 1)).ncard : ℝ) / ((G.closedBallSet s r).ncard : ℝ))
          Filter.atTop (nhds 1) := Iff.rfl

/-- Every graph with slow growth is connected. -/
theorem HasSlowGrowth.connected {G : SimpleGraph V} (h : G.HasSlowGrowth) : G.Connected := h.1

/-- Slow growth implies local finiteness (`SimpleGraph.IsLocallyFinite`). -/
theorem HasSlowGrowth.isLocallyFinite {G : SimpleGraph V} (h : G.HasSlowGrowth) :
    G.IsLocallyFinite := by
  rw [isLocallyFinite_iff]
  obtain ⟨hconn, s, htend⟩ := h
  have hev : ∀ᶠ r in Filter.atTop, (0 : ℝ) <
      ((G.closedBallSet s (r + 1)).ncard : ℝ) / ((G.closedBallSet s r).ncard : ℝ) :=
    htend.eventually (lt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨r₀, hr₀⟩ := hev
  intro v
  let r := max r₀ (G.dist s v + 1)
  have hpos : (0 : ℝ) <
      ((G.closedBallSet s (r + 1)).ncard : ℝ) / ((G.closedBallSet s r).ncard : ℝ) :=
    hr₀ r (le_max_left _ _)
  have hne : (G.closedBallSet s r).ncard ≠ 0 := fun hzero ↦ by simp [hzero] at hpos
  have hfin : (G.closedBallSet s r).Finite := by
    by_contra hinf
    exact hne (Set.Infinite.ncard hinf)
  refine hfin.subset fun u hu ↦ ?_
  rw [mem_closedBallSet]
  have hsv : G.edist s v = G.dist s v := (hconn s v).coe_dist_eq_edist.symm
  have hvu : G.edist v u ≤ 1 := (edist_eq_one_iff_adj.mpr hu).le
  calc G.edist s u ≤ G.edist s v + G.edist v u := G.edist_triangle
    _ ≤ G.dist s v + 1 := by rw [hsv]; exact add_le_add le_rfl hvu
    _ = ((G.dist s v + 1 : ℕ) : ℕ∞) := by norm_cast
    _ ≤ r := Nat.cast_le.mpr (le_max_right _ _)

/-- Every closed metric ball in a slow-growth graph is finite. -/
theorem HasSlowGrowth.finite_closedBallSet {G : SimpleGraph V} (h : G.HasSlowGrowth)
    (w : V) (r : ℕ) : (G.closedBallSet w r).Finite :=
  h.isLocallyFinite.finite_closedBallSet w r

/-- Every closed metric ball in a slow-growth graph has strictly positive `ncard`. -/
theorem HasSlowGrowth.ncard_closedBallSet_pos {G : SimpleGraph V} (h : G.HasSlowGrowth)
    (w : V) (r : ℕ) : 0 < (G.closedBallSet w r).ncard :=
  (Set.ncard_pos (h.finite_closedBallSet w r)).mpr ⟨w, by simp⟩

private lemma hasSlowGrowth_imp_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : G.HasSlowGrowth) : H.HasSlowGrowth := by
  obtain ⟨hconn, s, htend⟩ := h
  refine ⟨hconn.map e.toHom e.surjective, e s, htend.congr fun r ↦ ?_⟩
  rw [← e.image_closedBallSet, ← e.image_closedBallSet,
    Set.ncard_image_of_injective _ e.injective, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve `SimpleGraph.HasSlowGrowth`. -/
theorem Iso.hasSlowGrowth_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasSlowGrowth ↔ H.HasSlowGrowth :=
  ⟨hasSlowGrowth_imp_of_iso e, hasSlowGrowth_imp_of_iso e.symm⟩

private lemma eventually_closedBallSet_eq_univ_of_finite [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (w : V) : ∀ᶠ r in Filter.atTop, G.closedBallSet w r = Set.univ := by
  cases nonempty_fintype V
  let R := Finset.univ.sup fun v : V ↦ G.dist w v
  rw [Filter.eventually_atTop]
  refine ⟨R, fun r hr ↦ Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
  rw [mem_closedBallSet, ← (hconn w v).coe_dist_eq_edist]
  exact Nat.cast_le.mpr ((Finset.le_sup (f := fun u : V ↦ G.dist w u) (Finset.mem_univ v)).trans hr)

/-- Every connected simple graph on a finite vertex type has slow growth. -/
theorem Connected.hasSlowGrowth_of_finite [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.HasSlowGrowth := by
  obtain ⟨s⟩ := hconn.nonempty
  refine ⟨hconn, s, ?_⟩
  have hev := eventually_closedBallSet_eq_univ_of_finite hconn s
  have hev' := (Filter.tendsto_add_atTop_nat 1).eventually hev
  have hpos : 0 < (Set.univ : Set V).ncard :=
    (Set.ncard_pos (Set.toFinite Set.univ)).mpr ⟨s, trivial⟩
  have hne : ((Set.univ : Set V).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev, hev'] with r hr hrs
  rw [hr, hrs, div_self hne]

/-- On a finite connected graph, the vertex density of `C` at every vertex equals
`|C| / |V|`. -/
theorem Connected.vertexDensity_of_finite [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (C : Set V) (w : V) :
    G.vertexDensity C w = (C.ncard : ℝ) / ((Set.univ : Set V).ncard : ℝ) := by
  have hev : ∀ᶠ r in Filter.atTop,
      G.ballDensityRatio C w r = (C.ncard : ℝ) / ((Set.univ : Set V).ncard : ℝ) := by
    filter_upwards [eventually_closedBallSet_eq_univ_of_finite hconn w] with r hr
    rw [ballDensityRatio_def, hr, Set.inter_univ]
  rw [vertexDensity_def, Filter.limsup_congr hev, Filter.limsup_const]

/-- On a finite connected graph, the code density of `C` equals `|C| / |V|`. -/
theorem Connected.codeDensity_of_finite [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (C : Set V) :
    G.codeDensity C = (C.ncard : ℝ) / ((Set.univ : Set V).ncard : ℝ) := by
  obtain ⟨w⟩ := hconn.nonempty
  have hrange : Set.range (G.vertexDensity C) =
      {(C.ncard : ℝ) / ((Set.univ : Set V).ncard : ℝ)} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff, hconn.vertexDensity_of_finite C]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨w, h.symm⟩⟩
  rw [codeDensity_def, hrange, csInf_singleton]

private lemma closedBallSet_subset_add_dist {G : SimpleGraph V} (hconn : G.Connected)
    (u v : V) (r : ℕ) : G.closedBallSet u r ⊆ G.closedBallSet v (r + G.dist v u) := by
  intro z hz
  rw [mem_closedBallSet] at hz ⊢
  calc G.edist v z ≤ G.edist v u + G.edist u z := G.edist_triangle
    _ ≤ G.dist v u + r := by
      rw [← (hconn v u).coe_dist_eq_edist]
      exact add_le_add le_rfl hz
    _ = ((r + G.dist v u : ℕ) : ℕ∞) := by rw [Nat.add_comm]; norm_cast

private lemma tendsto_closedBallSet_add_nat_of_step {G : SimpleGraph V} (hlf : G.IsLocallyFinite)
    {x : V}
    (hx : Filter.Tendsto
      (fun r : ℕ ↦ ((G.closedBallSet x (r + 1)).ncard : ℝ) / ((G.closedBallSet x r).ncard : ℝ))
      Filter.atTop (nhds 1))
    (t : ℕ) :
    Filter.Tendsto
      (fun r : ℕ ↦ ((G.closedBallSet x (r + t)).ncard : ℝ) / ((G.closedBallSet x r).ncard : ℝ))
      Filter.atTop (nhds 1) := by
  have hpos : ∀ r : ℕ, ((G.closedBallSet x r).ncard : ℝ) ≠ 0 := fun r ↦
    Nat.cast_ne_zero.mpr ((Set.ncard_pos (hlf.finite_closedBallSet x r)).mpr ⟨x, by simp⟩).ne'
  induction t with
  | zero =>
    refine tendsto_const_nhds.congr fun r ↦ ?_
    simp [div_self (hpos r)]
  | succ t ih =>
    have hmul := (hx.comp (Filter.tendsto_add_atTop_nat t)).mul ih
    rw [mul_one] at hmul
    refine hmul.congr fun r ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Nat.add_assoc, div_mul_div_cancel₀ (hpos (r + t))]

private lemma tendsto_sub_atTop_nat (d : ℕ) :
    Filter.Tendsto (fun r : ℕ ↦ r - d) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + d, fun _ hr ↦ by omega⟩

/-- Under slow growth, `|N_{r+t}[w]| / |N_r[w]| → 1` as `r → ∞` for every vertex `w : V` and every
`t : ℕ`. -/
theorem HasSlowGrowth.tendsto_closedBallSet_add_nat {G : SimpleGraph V} (h : G.HasSlowGrowth)
    (w : V) (t : ℕ) :
    Filter.Tendsto
      (fun r : ℕ ↦ ((G.closedBallSet w (r + t)).ncard : ℝ) / ((G.closedBallSet w r).ncard : ℝ))
      Filter.atTop (nhds 1) := by
  have hlf := h.isLocallyFinite
  have ⟨hconn, s, hs⟩ := h
  let d := G.dist s w
  have hupper : Filter.Tendsto
      (fun r : ℕ ↦ ((G.closedBallSet s ((r - d) + (2 * d + 1))).ncard : ℝ) /
        ((G.closedBallSet s (r - d)).ncard : ℝ))
      Filter.atTop (nhds 1) :=
    (tendsto_closedBallSet_add_nat_of_step hlf hs (2 * d + 1)).comp (tendsto_sub_atTop_nat d)
  have hw1 : Filter.Tendsto
      (fun r : ℕ ↦ ((G.closedBallSet w (r + 1)).ncard : ℝ) / ((G.closedBallSet w r).ncard : ℝ))
      Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · refine Filter.Eventually.of_forall fun r ↦ ?_
      have hpos : (0 : ℝ) < ((G.closedBallSet w r).ncard : ℝ) :=
        Nat.cast_pos.mpr (h.ncard_closedBallSet_pos w r)
      exact (one_le_div hpos).mpr (Nat.cast_le.mpr
        (Set.ncard_le_ncard (G.closedBallSet_mono w (Nat.le_succ r))
          (h.finite_closedBallSet w (r + 1))))
    · rw [Filter.eventually_atTop]
      refine ⟨d, fun r hr ↦ ?_⟩
      have hsub₁ : G.closedBallSet s (r - d) ⊆ G.closedBallSet w r := by
        have h1 := closedBallSet_subset_add_dist hconn s w (r - d)
        rwa [G.dist_comm, show r - d + d = r by omega] at h1
      have hsub₂ : G.closedBallSet w (r + 1) ⊆ G.closedBallSet s ((r - d) + (2 * d + 1)) := by
        have h2 := closedBallSet_subset_add_dist hconn w s (r + 1)
        rwa [show r + 1 + d = (r - d) + (2 * d + 1) by omega] at h2
      have hle₁ : ((G.closedBallSet s (r - d)).ncard : ℝ) ≤ ((G.closedBallSet w r).ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard hsub₁ (h.finite_closedBallSet w r))
      have hle₂ : ((G.closedBallSet w (r + 1)).ncard : ℝ) ≤
          ((G.closedBallSet s ((r - d) + (2 * d + 1))).ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard hsub₂
          (h.finite_closedBallSet s ((r - d) + (2 * d + 1))))
      have hpos : (0 : ℝ) < ((G.closedBallSet s (r - d)).ncard : ℝ) :=
        Nat.cast_pos.mpr (h.ncard_closedBallSet_pos s (r - d))
      exact div_le_div₀ (Nat.cast_nonneg _) hle₂ hpos hle₁
  exact tendsto_closedBallSet_add_nat_of_step hlf hw1 t

/-- Under slow growth, `|N_{r-d}[w]| / |N_r[w]| → 1` as `r → ∞` for every vertex `w : V` and every
`d : ℕ`. -/
theorem HasSlowGrowth.tendsto_closedBallSet_sub_nat {G : SimpleGraph V} (h : G.HasSlowGrowth)
    (w : V) (d : ℕ) :
    Filter.Tendsto
      (fun r : ℕ ↦ ((G.closedBallSet w (r - d)).ncard : ℝ) / ((G.closedBallSet w r).ncard : ℝ))
      Filter.atTop (nhds 1) := by
  have hinv := ((h.tendsto_closedBallSet_add_nat w d).comp
    (tendsto_sub_atTop_nat d)).inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' (Filter.eventually_atTop.mpr ⟨d, fun r hr ↦ ?_⟩)
  dsimp only [Function.comp_def]
  rw [inv_div, show r - d + d = r by omega]

/-- Under slow growth, `|N_{((r : ℤ) + t).toNat}[w]| / |N_r[w]| → 1` as `r → ∞` for every vertex
`w : V` and every integer shift `t : ℤ`. -/
theorem HasSlowGrowth.tendsto_closedBallSet_add_int {G : SimpleGraph V} (h : G.HasSlowGrowth)
    (w : V) (t : ℤ) :
    Filter.Tendsto
      (fun r : ℕ ↦ ((G.closedBallSet w ((r : ℤ) + t).toNat).ncard : ℝ) /
        ((G.closedBallSet w r).ncard : ℝ))
      Filter.atTop (nhds 1) := by
  rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
  · refine (h.tendsto_closedBallSet_add_nat w n).congr fun r ↦ ?_
    rw [show ((r : ℤ) + (n : ℤ)).toNat = r + n by omega]
  · refine (h.tendsto_closedBallSet_sub_nat w n).congr'
      (Filter.eventually_atTop.mpr ⟨n, fun r hr ↦ ?_⟩)
    dsimp only
    rw [show ((r : ℤ) + -(n : ℤ)).toNat = r - n by omega]

private lemma vertexDensity_le_of_hasSlowGrowth {G : SimpleGraph V} (h : G.HasSlowGrowth)
    (C : Set V) (u v : V) : G.vertexDensity C u ≤ G.vertexDensity C v := by
  let d := G.dist v u
  let α : ℕ → ℝ := fun r ↦
    ((G.closedBallSet v (r + d)).ncard : ℝ) / ((G.closedBallSet u r).ncard : ℝ)
  have hα_ge : ∀ r : ℕ, 1 ≤ α r := fun r ↦ by
    have hpos : (0 : ℝ) < ((G.closedBallSet u r).ncard : ℝ) :=
      Nat.cast_pos.mpr (h.ncard_closedBallSet_pos u r)
    exact (one_le_div hpos).mpr (Nat.cast_le.mpr
      (Set.ncard_le_ncard (closedBallSet_subset_add_dist h.connected u v r)
        (h.finite_closedBallSet v (r + d))))
  have hα_tendsto : Filter.Tendsto α Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h.tendsto_closedBallSet_add_nat u (2 * d)) (Filter.Eventually.of_forall hα_ge) ?_
    refine Filter.Eventually.of_forall fun r ↦ ?_
    have hsub : G.closedBallSet v (r + d) ⊆ G.closedBallSet u (r + 2 * d) := by
      have h1 := closedBallSet_subset_add_dist h.connected v u (r + d)
      rwa [G.dist_comm, show r + d + d = r + 2 * d by omega] at h1
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (h.finite_closedBallSet u (r + 2 * d))))
      (Nat.cast_nonneg _)
  have hstep : ∀ r : ℕ, G.ballDensityRatio C u r ≤ G.ballDensityRatio C v (r + d) + (α r - 1) := by
    intro r
    have hsub : C ∩ G.closedBallSet u r ⊆ C ∩ G.closedBallSet v (r + d) :=
      Set.inter_subset_inter_right C (closedBallSet_subset_add_dist h.connected u v r)
    have hnc : ((C ∩ G.closedBallSet u r).ncard : ℝ) ≤
        ((C ∩ G.closedBallSet v (r + d)).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hsub
        ((h.finite_closedBallSet v (r + d)).subset Set.inter_subset_right))
    have hpos_v : ((G.closedBallSet v (r + d)).ncard : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (h.ncard_closedBallSet_pos v (r + d)).ne'
    have hρ_le : G.ballDensityRatio C v (r + d) ≤ 1 := G.ballDensityRatio_le_one C v (r + d)
    have hα_sub : 0 ≤ α r - 1 := sub_nonneg.mpr (hα_ge r)
    calc G.ballDensityRatio C u r
        ≤ ((C ∩ G.closedBallSet v (r + d)).ncard : ℝ) / ((G.closedBallSet u r).ncard : ℝ) :=
          div_le_div_of_nonneg_right hnc (Nat.cast_nonneg _)
      _ = G.ballDensityRatio C v (r + d) * α r := by
          simp only [ballDensityRatio_def, α]
          exact (div_mul_div_cancel₀ hpos_v).symm
      _ = G.ballDensityRatio C v (r + d) + G.ballDensityRatio C v (r + d) * (α r - 1) := by ring
      _ ≤ G.ballDensityRatio C v (r + d) + 1 * (α r - 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hρ_le hα_sub)
      _ = G.ballDensityRatio C v (r + d) + (α r - 1) := by ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have hlim_shift : Filter.limsup (fun r ↦ G.ballDensityRatio C v (r + d)) Filter.atTop <
      G.vertexDensity C v + ε / 2 := by
    rw [Filter.limsup_nat_add, ← vertexDensity_def]
    linarith
  have hev₁ : ∀ᶠ r in Filter.atTop,
      G.ballDensityRatio C v (r + d) < G.vertexDensity C v + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt hlim_shift
      ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun r ↦
        G.ballDensityRatio_le_one C v (r + d))⟩
  have hev₂ : ∀ᶠ r in Filter.atTop, α r < 1 + ε / 2 :=
    hα_tendsto.eventually (Iio_mem_nhds (by linarith))
  refine Filter.limsup_le_of_le (G.isCoboundedUnder_ballDensityRatio C u) ?_
  filter_upwards [hev₁, hev₂] with r hr₁ hr₂
  linarith [hstep r]

/-- Under slow growth, vertex density is independent of the chosen base vertex:
`G.vertexDensity C u = G.vertexDensity C v` for all `u, v : V`. -/
theorem HasSlowGrowth.vertexDensity_eq {G : SimpleGraph V} (h : G.HasSlowGrowth)
    (C : Set V) (u v : V) : G.vertexDensity C u = G.vertexDensity C v :=
  le_antisymm (vertexDensity_le_of_hasSlowGrowth h C u v)
    (vertexDensity_le_of_hasSlowGrowth h C v u)

/-- Under slow growth, the code density `G.codeDensity C` coincides with the vertex density
`G.vertexDensity C w` at every vertex `w : V`. -/
theorem HasSlowGrowth.codeDensity_eq_vertexDensity {G : SimpleGraph V} (h : G.HasSlowGrowth)
    (C : Set V) (w : V) : G.codeDensity C = G.vertexDensity C w := by
  have hrange : Set.range (G.vertexDensity C) = {G.vertexDensity C w} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ h.vertexDensity_eq C u w, fun hx ↦ ⟨w, hx.symm⟩⟩
  rw [codeDensity_def, hrange, csInf_singleton]

end SlowGrowth

/-! ### 4. Concrete Finite Witnesses on $P_4$ and $K_3$ -/

section Witnesses

/-- `{0, 1, 2}` is an identifying code of the `4`-vertex path graph `pathGraph 4`. -/
theorem isIdentifyingCode_pathGraph_four :
    (pathGraph 4).IsIdentifyingCode ({0, 1, 2} : Set (Fin 4)) := by
  refine ⟨fun v ↦ ?_, fun u v heq ↦ ?_⟩
  · fin_cases v
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨2, by simp [pathGraph_adj]⟩
  · have hmem : ∀ w : Fin 4,
        ((w = u ∨ (pathGraph 4).Adj u w) ∧ w ∈ ({0, 1, 2} : Set (Fin 4))) ↔
          ((w = v ∨ (pathGraph 4).Adj v w) ∧ w ∈ ({0, 1, 2} : Set (Fin 4))) := fun w ↦ by
      simpa only [mem_identifyingSet] using Set.ext_iff.mp heq w
    have h0 := hmem 0
    have h1 := hmem 1
    have h2 := hmem 2
    fin_cases u <;> fin_cases v <;> simp [pathGraph_adj, Fin.ext_iff] at h0 h1 h2 ⊢

/-- The `4`-vertex path graph `pathGraph 4` is closed-twin-free. -/
theorem isClosedTwinFree_pathGraph_four : (pathGraph 4).IsClosedTwinFree :=
  isIdentifyingCode_pathGraph_four.isClosedTwinFree

/-- The `4`-vertex path graph `pathGraph 4` has slow growth. -/
theorem hasSlowGrowth_pathGraph_four : (pathGraph 4).HasSlowGrowth :=
  (connected_pathGraph_add_one 3).hasSlowGrowth_of_finite

/-- Negative witness on `pathGraph 4`: the dominating endpoint pair `{0, 3}` fails to be an
identifying code because `I_{\{0, 3\}}(0) = \{0\} = I_{\{0, 3\}}(1)`. -/
theorem not_isIdentifyingCode_pathGraph_four_endpoints :
    ¬ (pathGraph 4).IsIdentifyingCode ({0, 3} : Set (Fin 4)) := by
  intro h
  have heq : (pathGraph 4).identifyingSet ({0, 3} : Set (Fin 4)) 0 =
      (pathGraph 4).identifyingSet ({0, 3} : Set (Fin 4)) 1 := by
    ext w
    fin_cases w <;> simp [pathGraph_adj]
  have h01 : (0 : Fin 4) = 1 := h.injective_identifyingSet heq
  exact absurd h01 (by decide)

/-- The identifying code `{0, 1, 2}` on `pathGraph 4` has exact code density `3 / 4`. -/
theorem codeDensity_pathGraph_four :
    (pathGraph 4).codeDensity ({0, 1, 2} : Set (Fin 4)) = 3 / 4 := by
  rw [(connected_pathGraph_add_one 3).codeDensity_of_finite]
  have hC : (({0, 1, 2} : Set (Fin 4))).ncard = 3 := by
    have hcoe : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = {0, 1, 2} := by simp
    rw [← hcoe, Set.ncard_coe_finset]
    decide
  have hU : (Set.univ : Set (Fin 4)).ncard = 4 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hC, hU]
  norm_num

/-- The `4`-vertex path graph `pathGraph 4` has minimum identifying-code density `3 / 4`. -/
theorem minIdCodeDensity_pathGraph_four : (pathGraph 4).minIdCodeDensity = 3 / 4 := by
  refine le_antisymm ?_ ?_
  · exact ((pathGraph 4).minIdCodeDensity_le_of_isIdentifyingCode
      isIdentifyingCode_pathGraph_four).trans_eq codeDensity_pathGraph_four
  · refine le_minIdCodeDensity_of_forall isClosedTwinFree_pathGraph_four fun C hC ↦ ?_
    rw [(connected_pathGraph_add_one 3).codeDensity_of_finite]
    have hU : (Set.univ : Set (Fin 4)).ncard = 4 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h3 : 3 ≤ C.ncard := by
      classical
      have hcard : C.toFinset.card = C.ncard := by
        simpa only [Set.coe_toFinset] using (Set.ncard_coe_finset C.toFinset).symm
      rw [← hcard]
      by_contra! hlt
      have hfmem : ∀ v : Fin 4,
          ((pathGraph 4).identifyingSet C v).toFinset ∈ C.toFinset.powerset.erase ∅ := fun v ↦ by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr fun w hw ↦ ?_⟩
        · intro hempty
          obtain ⟨x, hx⟩ := hC.identifyingSet_nonempty v
          have hx' : x ∈ ((pathGraph 4).identifyingSet C v).toFinset := Set.mem_toFinset.mpr hx
          rw [hempty] at hx'
          exact Finset.notMem_empty x hx'
        · have hw' : w ∈ (pathGraph 4).identifyingSet C v := Set.mem_toFinset.mp hw
          exact Set.mem_toFinset.mpr ((mem_identifyingSet _ _ _ _).mp hw').2
      have hle_card := Fintype.card_le_of_injective
        (fun v : Fin 4 ↦ (⟨((pathGraph 4).identifyingSet C v).toFinset, hfmem v⟩ :
          {T : Finset (Fin 4) // T ∈ C.toFinset.powerset.erase ∅}))
        (fun u v huv ↦ hC.injective_identifyingSet (by
          have hcoe := congrArg (fun T : Finset (Fin 4) ↦ (T : Set (Fin 4)))
            (congrArg Subtype.val huv)
          simpa only [Set.coe_toFinset] using hcoe))
      rw [Fintype.card_fin, Fintype.card_coe] at hle_card
      have hemp : (∅ : Finset (Fin 4)) ∈ C.toFinset.powerset :=
        Finset.empty_mem_powerset C.toFinset
      rw [Finset.card_erase_of_mem hemp, Finset.card_powerset] at hle_card
      rcases h012 : C.toFinset.card with _ | _ | _ | n
      · rw [h012] at hle_card; omega
      · rw [h012] at hle_card; omega
      · rw [h012] at hle_card; omega
      · omega
    rw [hU]
    have h3' : (3 : ℝ) ≤ (C.ncard : ℝ) := Nat.cast_le.mpr h3
    linarith

/-- Negative witness on `completeGraph (Fin 3)`: $K_3$ is not closed-twin-free. -/
theorem not_isClosedTwinFree_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3)).IsClosedTwinFree := by
  intro h
  have heq : (completeGraph (Fin 3)).closedNeighborSet 0 =
      (completeGraph (Fin 3)).closedNeighborSet 1 := by
    change (⊤ : SimpleGraph (Fin 3)).closedNeighborSet 0 =
      (⊤ : SimpleGraph (Fin 3)).closedNeighborSet 1
    rw [closedNeighborSet_top, closedNeighborSet_top]
  exact absurd (h heq) (by decide)

/-- Negative witness on `completeGraph (Fin 3)`: $K_3$ admits no identifying code. -/
theorem not_exists_isIdentifyingCode_completeGraph_fin_three :
    ¬ ∃ C : Set (Fin 3), (completeGraph (Fin 3)).IsIdentifyingCode C := by
  rw [exists_isIdentifyingCode_iff_isClosedTwinFree]
  exact not_isClosedTwinFree_completeGraph_fin_three

end Witnesses

end SimpleGraph
