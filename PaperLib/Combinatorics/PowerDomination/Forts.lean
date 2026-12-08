module

public import PaperLib.Combinatorics.PowerDomination.MaxObservance
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Power-Domination Forts, Twin Characterizations, and the Smith–Hicks Theorem

Foundational simple-graph theory for forts, fort entrances and closures, minimal forts, the
Smith–Hicks fort-cover characterization of power dominating sets, the minimum fort number
$\underline{f}(G)$, twin characterizations of $\underline{f}(G) \ge 2$ and $\underline{f}(G) \ge 3$,
the marginal-observance lower bound at $\gamma_P(G)$, the open marginal-observance conjecture for
$\underline{f}(G) \ge 4$, and concrete graph-family evaluations.

## Main declarations

- **Forts, entrances, closures & minimum fort number**: `SimpleGraph.IsFort`,
  `SimpleGraph.isFort_iff_ncard_ne_one`, `SimpleGraph.fortEntrance`, `SimpleGraph.fortClosure`,
  `SimpleGraph.IsMinimalFort`, `SimpleGraph.minFortNumber`, and `SimpleGraph.Iso` invariance.
- **Smith–Hicks fort cover & marginal observability**:
  `SimpleGraph.IsFort.compl_powerDomClosure`,
  `SimpleGraph.IsPowerDominatingSet.inter_fortClosure_nonempty`,
  `SimpleGraph.isPowerDominatingSet_iff_forall_isFort_inter_fortClosure`,
  `SimpleGraph.isPowerDominatingSet_iff_forall_isMinimalFort_inter_fortClosure`,
  `SimpleGraph.minFortNumber_le_marginalObs_powerDomNumber`.
- **Twins & minimum fort number ≥ 3**: `SimpleGraph.AreTwinVertices`,
  `SimpleGraph.minFortNumber_eq_one_iff_exists_isIsolated`,
  `SimpleGraph.two_le_minFortNumber_iff_forall_not_isIsolated`,
  `SimpleGraph.isFort_pair_iff_areTwinVertices`, `SimpleGraph.three_le_minFortNumber_iff`,
  `SimpleGraph.exists_areTwinVertices_of_minFortNumber_eq_two`.
- **Open conjecture & witnesses**: `SimpleGraph.LargeMinFortMarginalObsConjecture` (plus
  universe-polymorphic equivalences) and witnesses on `pathGraph 2`, `starGraph`, `cycleGraph 5`.
-/

public section

namespace SimpleGraph

/-! ### 1. Forts, Entrances, Closures, and Minimum Fort Number -/

section Forts

variable {V W : Type*}

/-- A nonempty vertex set `F` is a **fort** of `G` if no vertex outside `F` has a unique
neighbor in `F` (equivalently, every neighbor `y ∈ F` of `x ∉ F` is accompanied by another
neighbor `z ∈ F`, `z ≠ y`, of `x`). -/
def IsFort (G : SimpleGraph V) (F : Set V) : Prop :=
  F.Nonempty ∧ ∀ x, x ∉ F → ∀ y ∈ F, G.Adj x y → ∃ z ∈ F, z ≠ y ∧ G.Adj x z

/-- Definitional expansion of `SimpleGraph.IsFort`. -/
theorem isFort_def (G : SimpleGraph V) (F : Set V) :
    G.IsFort F = (F.Nonempty ∧ ∀ x, x ∉ F → ∀ y ∈ F, G.Adj x y → ∃ z ∈ F, z ≠ y ∧ G.Adj x z) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsFort`. -/
@[simp, grind =]
theorem isFort_iff (G : SimpleGraph V) (F : Set V) :
    G.IsFort F ↔ F.Nonempty ∧ ∀ x, x ∉ F → ∀ y ∈ F, G.Adj x y → ∃ z ∈ F, z ≠ y ∧ G.Adj x z := by
  rfl

lemma IsFort.nonempty {G : SimpleGraph V} {F : Set V} (hF : G.IsFort F) : F.Nonempty :=
  ((G.isFort_iff F).mp hF).1

lemma IsFort.exists_ne_adj {G : SimpleGraph V} {F : Set V} (hF : G.IsFort F) {x y : V}
    (hx : x ∉ F) (hy : y ∈ F) (hxy : G.Adj x y) : ∃ z ∈ F, z ≠ y ∧ G.Adj x z :=
  ((G.isFort_iff F).mp hF).2 x hx y hy hxy

/-- Characterization of forts via absence of unique neighbors in `F` for vertices outside `F`. -/
theorem isFort_iff_not_existsUnique (G : SimpleGraph V) (F : Set V) :
    G.IsFort F ↔ F.Nonempty ∧ ∀ x, x ∉ F → ¬ ∃! y, y ∈ F ∧ G.Adj x y := by
  rw [isFort_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨fun h ⟨y, ⟨hyF, hxy⟩, huniq⟩ ↦ ?_, ?_⟩
  · obtain ⟨z, hzF, hzy, hxz⟩ := h y hyF hxy; exact hzy (huniq z ⟨hzF, hxz⟩)
  · intro h y hyF hxy; by_contra hnone; push Not at hnone
    exact h ⟨y, ⟨hyF, hxy⟩, fun z ⟨hzF, hxz⟩ ↦ by_contra fun hne ↦ hnone z hzF hne hxz⟩

/-- On finite graphs, a nonempty vertex set `F` is a fort iff no vertex outside `F` has
exactly one neighbor in `F`. -/
theorem isFort_iff_ncard_ne_one [Finite V] (G : SimpleGraph V) (F : Set V) :
    G.IsFort F ↔ F.Nonempty ∧ ∀ x, x ∉ F → (G.neighborSet x ∩ F).ncard ≠ 1 := by
  rw [isFort_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨fun h hone ↦ ?_, fun hne y hyF hxy ↦ ?_⟩
  · obtain ⟨y, heq⟩ := Set.ncard_eq_one.mp hone
    have hy : y ∈ G.neighborSet x ∩ F := heq ▸ Set.mem_singleton y
    obtain ⟨z, hzF, hzy, hxz⟩ := h y hy.2 hy.1
    exact hzy (Set.mem_singleton_iff.mp (heq ▸ (⟨hxz, hzF⟩ : z ∈ G.neighborSet x ∩ F)))
  · have hpos : 0 < (G.neighborSet x ∩ F).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hxy, hyF⟩
    have hlt : 1 < (G.neighborSet x ∩ F).ncard := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hlt
    exact (eq_or_ne a y).elim (fun h ↦ ⟨b, hb.2, h ▸ hab.symm, hb.1⟩) fun h ↦ ⟨a, ha.2, h, ha.1⟩

lemma isFort_univ [Nonempty V] (G : SimpleGraph V) : G.IsFort Set.univ :=
  (G.isFort_iff Set.univ).mpr ⟨Set.univ_nonempty, fun x hx ↦ absurd (Set.mem_univ x) hx⟩

lemma not_isFort_empty (G : SimpleGraph V) : ¬ G.IsFort ∅ := by simp

/-- A singleton `{v}` is a fort of `G` iff `v` is an isolated vertex. -/
theorem isFort_singleton_iff (G : SimpleGraph V) (v : V) : G.IsFort {v} ↔ G.IsIsolated v := by
  refine ⟨fun h u huv ↦ ?_, fun hv ↦ (G.isFort_iff {v}).mpr
    ⟨Set.singleton_nonempty v, fun x _ y hy hxy ↦ absurd (Set.mem_singleton_iff.mp hy ▸ hxy)
      fun h ↦ hv x h.symm⟩⟩
  obtain ⟨z, hz, hzv, _⟩ := h.exists_ne_adj (G.ne_of_adj huv).symm (Set.mem_singleton v) huv.symm
  exact hzv (Set.mem_singleton_iff.mp hz)

/-- The union of two forts is a fort. -/
theorem IsFort.union {G : SimpleGraph V} {F₁ F₂ : Set V} (h₁ : G.IsFort F₁) (h₂ : G.IsFort F₂) :
    G.IsFort (F₁ ∪ F₂) := by
  refine (G.isFort_iff (F₁ ∪ F₂)).mpr
    ⟨h₁.nonempty.mono Set.subset_union_left, fun x hx y hy hxy ↦ ?_⟩
  rw [Set.mem_union, not_or] at hx
  rcases hy with hy₁ | hy₂
  · obtain ⟨z, hz, hzy, hxz⟩ := h₁.exists_ne_adj hx.1 hy₁ hxy; exact ⟨z, Or.inl hz, hzy, hxz⟩
  · obtain ⟨z, hz, hzy, hxz⟩ := h₂.exists_ne_adj hx.2 hy₂ hxy; exact ⟨z, Or.inr hz, hzy, hxz⟩

/-- Any nonempty union of forts is a fort. -/
theorem IsFort.sUnion {G : SimpleGraph V} {ℱ : Set (Set V)} (hℱ : ℱ.Nonempty)
    (hfort : ∀ F ∈ ℱ, G.IsFort F) : G.IsFort (⋃₀ ℱ) := by
  obtain ⟨F₀, hF₀⟩ := hℱ
  refine (G.isFort_iff (⋃₀ ℱ)).mpr
    ⟨(hfort F₀ hF₀).nonempty.mono (Set.subset_sUnion_of_mem hF₀), fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨F, hF, hyF⟩ := Set.mem_sUnion.mp hy
  obtain ⟨z, hzF, hzy, hxz⟩ :=
    (hfort F hF).exists_ne_adj (fun h ↦ hx (Set.mem_sUnion.mpr ⟨F, hF, h⟩)) hyF hxy
  exact ⟨z, Set.mem_sUnion.mpr ⟨F, hF, hzF⟩, hzy, hxz⟩

/-- Graph isomorphisms preserve and reflect forts. -/
theorem Iso.isFort_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (F : Set V) :
    H.IsFort (e '' F) ↔ G.IsFort F := by
  simp only [isFort_iff, Set.image_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy hxy ↦ ?_, fun h x' hx' y' hy' hx'y' ↦ ?_⟩
  · obtain ⟨w, ⟨z, hzF, rfl⟩, hne, hadj⟩ := h (e x)
      (by simpa [e.injective.mem_set_image] using hx) (e y) ⟨y, hy, rfl⟩ (e.map_adj_iff.mpr hxy)
    exact ⟨z, hzF, fun hzy ↦ hne (congrArg e hzy), e.map_adj_iff.mp hadj⟩
  · obtain ⟨x, rfl⟩ := e.surjective x'; obtain ⟨y, hyF, rfl⟩ := hy'
    obtain ⟨z, hzF, hzy, hadj⟩ := h x
      (by simpa [e.injective.mem_set_image] using hx') y hyF (e.map_adj_iff.mp hx'y')
    exact ⟨e z, ⟨z, hzF, rfl⟩, e.injective.ne hzy, e.map_adj_iff.mpr hadj⟩

/-- The **entrance** `e(F)` of a vertex set `F` in `G`: all vertices outside `F` having at least
one neighbor in `F`. -/
def fortEntrance (G : SimpleGraph V) (F : Set V) : Set V := {x | x ∉ F ∧ ∃ y ∈ F, G.Adj x y}

/-- Definitional expansion of `SimpleGraph.fortEntrance`. -/
theorem fortEntrance_def (G : SimpleGraph V) (F : Set V) :
    G.fortEntrance F = {x | x ∉ F ∧ ∃ y ∈ F, G.Adj x y} := by rfl

/-- Membership characterization of `SimpleGraph.fortEntrance`. -/
@[simp, grind =]
theorem mem_fortEntrance (G : SimpleGraph V) (F : Set V) (x : V) :
    x ∈ G.fortEntrance F ↔ x ∉ F ∧ ∃ y ∈ F, G.Adj x y := by rfl

lemma fortEntrance_disjoint (G : SimpleGraph V) (F : Set V) : Disjoint F (G.fortEntrance F) :=
  Set.disjoint_left.mpr fun _ hxF hxe ↦ ((G.mem_fortEntrance F _).mp hxe).1 hxF

@[simp] lemma fortEntrance_empty (G : SimpleGraph V) : G.fortEntrance ∅ = ∅ := by ext; simp

@[simp] lemma fortEntrance_univ (G : SimpleGraph V) : G.fortEntrance Set.univ = ∅ := by ext; simp

lemma fortEntrance_eq_setNeighborSet_sdiff (G : SimpleGraph V) (F : Set V) :
    G.fortEntrance F = G.setNeighborSet F \ F := by
  ext x; simp [mem_setNeighborSet, adj_comm, and_comm]

lemma Iso.image_fortEntrance {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (F : Set V) :
    e '' G.fortEntrance F = H.fortEntrance (e '' F) := by
  ext w; obtain ⟨x, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_fortEntrance]
  exact and_congr Iff.rfl ⟨fun ⟨y, hyF, h⟩ ↦ ⟨e y, ⟨y, hyF, rfl⟩, e.map_adj_iff.mpr h⟩,
    fun ⟨_, ⟨y, hyF, rfl⟩, h⟩ ↦ ⟨y, hyF, e.map_adj_iff.mp h⟩⟩

/-- The **fort closure** `t(F) = F ∪ e(F)` of a vertex set `F` in `G`. -/
def fortClosure (G : SimpleGraph V) (F : Set V) : Set V := F ∪ G.fortEntrance F

/-- Definitional expansion of `SimpleGraph.fortClosure`. -/
theorem fortClosure_def (G : SimpleGraph V) (F : Set V) :
    G.fortClosure F = F ∪ G.fortEntrance F := by rfl

/-- Membership characterization of `SimpleGraph.fortClosure`. -/
@[simp, grind =]
theorem mem_fortClosure (G : SimpleGraph V) (F : Set V) (x : V) :
    x ∈ G.fortClosure F ↔ x ∈ F ∨ ∃ y ∈ F, G.Adj x y := by
  rw [fortClosure_def, Set.mem_union, mem_fortEntrance]; tauto

lemma subset_fortClosure (G : SimpleGraph V) (F : Set V) : F ⊆ G.fortClosure F :=
  fun _ hx ↦ (G.mem_fortClosure F _).mpr (Or.inl hx)

lemma fortEntrance_subset_fortClosure (G : SimpleGraph V) (F : Set V) :
    G.fortEntrance F ⊆ G.fortClosure F :=
  fun _ hx ↦ (G.mem_fortClosure F _).mpr (Or.inr ((G.mem_fortEntrance F _).mp hx).2)

@[simp] lemma fortClosure_empty (G : SimpleGraph V) : G.fortClosure ∅ = ∅ := by ext; simp

@[simp] lemma fortClosure_univ (G : SimpleGraph V) : G.fortClosure Set.univ = Set.univ := by
  ext; simp

lemma fortClosure_mono {G : SimpleGraph V} {F₁ F₂ : Set V} (hF : F₁ ⊆ F₂) :
    G.fortClosure F₁ ⊆ G.fortClosure F₂ := fun x hx ↦ by
  rcases (G.mem_fortClosure F₁ x).mp hx with hxF | ⟨y, hyF, hadj⟩
  · exact (G.mem_fortClosure F₂ x).mpr (Or.inl (hF hxF))
  · exact (G.mem_fortClosure F₂ x).mpr (Or.inr ⟨y, hF hyF, hadj⟩)

lemma Iso.image_fortClosure {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (F : Set V) :
    e '' G.fortClosure F = H.fortClosure (e '' F) := by
  rw [fortClosure_def, fortClosure_def, Set.image_union, e.image_fortEntrance]

private lemma zeroForcingStep_compl_of_isFort {G : SimpleGraph V} {F : Set V} (hF : G.IsFort F) :
    G.zeroForcingStep Fᶜ = Fᶜ := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (G.subset_zeroForcingStep Fᶜ)
  rcases (G.mem_zeroForcingStep Fᶜ v).mp hv with hvF | ⟨u, hu⟩
  · exact hvF
  · by_contra hvmem
    obtain ⟨z, hzF, hzv, huz⟩ :=
      hF.exists_ne_adj hu.1 (Set.notMem_compl_iff.mp hvmem) hu.2.2.1
    exact hzv (hu.2.2.2 z huz (fun hz ↦ hz hzF))

/-- In any finite graph, if `S` is not a power dominating set, then the complement of its closure
is a fort. -/
theorem IsFort.compl_powerDomClosure [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : ¬ G.IsPowerDominatingSet S) : G.IsFort (G.powerDomClosure S)ᶜ := by
  refine (G.isFort_iff _).mpr ⟨Set.nonempty_compl.mpr ((G.isPowerDominatingSet_iff S).not.mp hS),
    fun x hx y hy hxy ↦ ?_⟩
  have hxobs : x ∈ G.powerDomClosure S := Set.notMem_compl_iff.mp hx
  have hyobs : y ∉ G.powerDomClosure S := (Set.mem_compl_iff _ _).mp hy
  by_contra hnone; push Not at hnone
  have hy' : y ∈ G.zeroForcingStep (G.powerDomClosure S) := (G.mem_zeroForcingStep _ y).mpr
    (Or.inr ⟨x, hxobs, hyobs, hxy, fun w hxw hwobs ↦ by_contra fun hwy ↦ hnone w hwobs hwy hxw⟩)
  rw [G.zeroForcingStep_powerDomClosure S] at hy'; exact hyobs hy'

lemma disjoint_fortClosure_compl_powerDomClosure (G : SimpleGraph V) (S : Set V) :
    Disjoint S (G.fortClosure (G.powerDomClosure S)ᶜ) := by
  refine Set.disjoint_left.mpr fun x hxS hxc ↦ ?_
  rcases (G.mem_fortClosure _ x).mp hxc with h | ⟨y, hy, hxy⟩
  · exact h (G.subset_powerDomClosure S hxS)
  · exact hy (G.setClosedNeighborSet_subset_powerDomClosure S
      ((G.mem_setClosedNeighborSet S y).mpr (Or.inr ⟨x, hxS, hxy⟩)))

/-- **Smith–Hicks Fort Cover (forward direction)**: every power dominating set intersects the fort
closure `G.fortClosure F` of every fort `F`. -/
theorem IsPowerDominatingSet.inter_fortClosure_nonempty {G : SimpleGraph V} {S F : Set V}
    (hS : G.IsPowerDominatingSet S) (hF : G.IsFort F) : (S ∩ G.fortClosure F).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hemp
  have hsub : G.setClosedNeighborSet S ⊆ Fᶜ := fun u hu ↦ by
    rcases (G.mem_setClosedNeighborSet S u).mp hu with huS | ⟨v, hvS, hvu⟩
    · exact fun huF ↦ Set.disjoint_left.mp hemp huS (G.subset_fortClosure F huF)
    · exact fun huF ↦
        Set.disjoint_left.mp hemp hvS ((G.mem_fortClosure F v).mpr (Or.inr ⟨u, huF, hvu⟩))
  obtain ⟨y, hyF⟩ := hF.nonempty
  exact G.powerDomClosure_subset_of_zeroForcingStep_eq hsub
    (zeroForcingStep_compl_of_isFort hF) (((G.isPowerDominatingSet_iff S).mp hS) ▸ trivial) hyF

/-- **Smith–Hicks Fort Cover Theorem**: on a finite graph, a set `S` is power dominating iff it
meets `G.fortClosure F` for every fort `F` of `G`. -/
theorem isPowerDominatingSet_iff_forall_isFort_inter_fortClosure [Finite V] (G : SimpleGraph V)
    (S : Set V) :
    G.IsPowerDominatingSet S ↔ ∀ F : Set V, G.IsFort F → (S ∩ G.fortClosure F).Nonempty := by
  refine ⟨fun hS _ hF ↦ hS.inter_fortClosure_nonempty hF, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨x, hxS, hxc⟩ := h _ (IsFort.compl_powerDomClosure hnot)
  exact Set.disjoint_left.mp (G.disjoint_fortClosure_compl_powerDomClosure S) hxS hxc

/-- A fort `F` is **minimal** in `G` if no proper subset of `F` is a fort. -/
def IsMinimalFort (G : SimpleGraph V) (F : Set V) : Prop :=
  G.IsFort F ∧ ∀ F', G.IsFort F' → F' ⊆ F → F' = F

/-- Definitional expansion of `SimpleGraph.IsMinimalFort`. -/
theorem isMinimalFort_def (G : SimpleGraph V) (F : Set V) :
    G.IsMinimalFort F = (G.IsFort F ∧ ∀ F', G.IsFort F' → F' ⊆ F → F' = F) := by rfl

-- `@[simp]` omitted so `G.IsFort` remains unexpanded in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsMinimalFort`. -/
@[grind =]
theorem isMinimalFort_iff (G : SimpleGraph V) (F : Set V) :
    G.IsMinimalFort F ↔ G.IsFort F ∧ ∀ F', G.IsFort F' → F' ⊆ F → F' = F := by rfl

lemma IsMinimalFort.isFort {G : SimpleGraph V} {F : Set V} (hF : G.IsMinimalFort F) :
    G.IsFort F :=
  ((G.isMinimalFort_iff F).mp hF).1

/-- Every finite fort contains a minimal fort. -/
theorem exists_isMinimalFort_subset_of_finite {G : SimpleGraph V} {F : Set V} (hF : G.IsFort F)
    (hfin : F.Finite) : ∃ F' ⊆ F, G.IsMinimalFort F' := by
  induction hn : F.ncard using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hmin : ∀ F₁, G.IsFort F₁ → F₁ ⊆ F → F₁ = F
    · exact ⟨F, Set.Subset.rfl, (G.isMinimalFort_iff F).mpr ⟨hF, hmin⟩⟩
    · push Not at hmin; obtain ⟨F₁, hF₁, hF₁sub, hF₁ne⟩ := hmin
      obtain ⟨F', hF'sub, hF'min⟩ := ih F₁.ncard
        (hn ▸ Set.ncard_lt_ncard (hF₁sub.ssubset_of_ne hF₁ne) hfin) hF₁ (hfin.subset hF₁sub) rfl
      exact ⟨F', hF'sub.trans hF₁sub, hF'min⟩

/-- In a finite graph, every fort contains a minimal fort. -/
theorem exists_isMinimalFort_subset [Finite V] {G : SimpleGraph V} {F : Set V} (hF : G.IsFort F) :
    ∃ F' ⊆ F, G.IsMinimalFort F' :=
  exists_isMinimalFort_subset_of_finite hF (Set.toFinite F)

/-- **Minimal-Fort Smith–Hicks Theorem**: on a finite graph, `S` is power dominating iff it meets
`G.fortClosure F` for every minimal fort `F`. -/
theorem isPowerDominatingSet_iff_forall_isMinimalFort_inter_fortClosure [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    G.IsPowerDominatingSet S ↔
      ∀ F : Set V, G.IsMinimalFort F → (S ∩ G.fortClosure F).Nonempty := by
  rw [isPowerDominatingSet_iff_forall_isFort_inter_fortClosure]
  refine ⟨fun h F hF ↦ h F hF.isFort, fun h F hF ↦ ?_⟩
  obtain ⟨F', hF'sub, hF'min⟩ := exists_isMinimalFort_subset hF
  exact (h F' hF'min).mono (Set.inter_subset_inter_right S (G.fortClosure_mono hF'sub))

/-- The **minimum fort number** $\underline{f}(G)$ of `G`: the minimum cardinality of a fort
in `G`. -/
noncomputable def minFortNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Set V, G.IsFort F ∧ F.ncard = k}

/-- Definitional expansion of `SimpleGraph.minFortNumber`. -/
theorem minFortNumber_def (G : SimpleGraph V) :
    G.minFortNumber = sInf {k : ℕ | ∃ F : Set V, G.IsFort F ∧ F.ncard = k} := by rfl

lemma exists_isFort_of_nonempty [Nonempty V] (G : SimpleGraph V) : ∃ F : Set V, G.IsFort F :=
  ⟨Set.univ, G.isFort_univ⟩

/-- Every graph on a nonempty vertex type admits a fort attaining `SimpleGraph.minFortNumber`. -/
theorem exists_isFort_ncard_eq [Nonempty V] (G : SimpleGraph V) :
    ∃ F : Set V, G.IsFort F ∧ F.ncard = G.minFortNumber := by
  rw [minFortNumber_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ F : Set V, G.IsFort F ∧ F.ncard = k})
    ⟨Nat.card V, Set.univ, G.isFort_univ, Set.ncard_univ V⟩

lemma minFortNumber_le_of_isFort {G : SimpleGraph V} {F : Set V} (hF : G.IsFort F) :
    G.minFortNumber ≤ F.ncard := by
  rw [minFortNumber_def]; exact Nat.sInf_le ⟨F, hF, rfl⟩

lemma le_minFortNumber_iff [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.minFortNumber ↔ ∀ F : Set V, G.IsFort F → k ≤ F.ncard :=
  ⟨fun hk F hF ↦ hk.trans (G.minFortNumber_le_of_isFort hF), fun h ↦ by
    obtain ⟨F, hF, hcard⟩ := G.exists_isFort_ncard_eq; exact hcard ▸ h F hF⟩

lemma minFortNumber_le_natCard [Nonempty V] (G : SimpleGraph V) :
    G.minFortNumber ≤ Nat.card V :=
  (G.minFortNumber_le_of_isFort G.isFort_univ).trans_eq (Set.ncard_univ V)

lemma minFortNumber_le_card [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.minFortNumber ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.minFortNumber_le_natCard

lemma one_le_minFortNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.minFortNumber := by
  obtain ⟨F, hF, hcard⟩ := G.exists_isFort_ncard_eq
  exact hcard ▸ (Set.ncard_pos (Set.toFinite F)).mpr hF.nonempty

lemma minFortNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.minFortNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
      have := G.one_le_minFortNumber; omega, fun _ ↦ ?_⟩
  have hemp : {k : ℕ | ∃ F : Set V, G.IsFort F ∧ F.ncard = k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hF, _⟩ ↦
      let ⟨v, _⟩ := hF.nonempty; isEmptyElim v
  rw [minFortNumber_def, hemp, Nat.sInf_empty]

/-- Graph isomorphisms preserve the minimum fort number. -/
theorem Iso.minFortNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.minFortNumber = H.minFortNumber := by
  rw [minFortNumber_def, minFortNumber_def]; congr 1; ext k
  exact ⟨fun ⟨F, hF, hk⟩ ↦ ⟨e '' F, (e.isFort_image_iff F).mpr hF,
      by rw [Set.ncard_image_of_injective F e.injective, hk]⟩,
    fun ⟨F', hF', hk⟩ ↦ ⟨e.symm '' F', (e.symm.isFort_image_iff F').mpr hF',
      by rw [Set.ncard_image_of_injective F' e.symm.injective, hk]⟩⟩

lemma powerDomMaxObs_pred_powerDomNumber_le [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.powerDomMaxObs (G.powerDomNumber - 1) ≤ Nat.card V - G.minFortNumber := by
  have h1 : 1 ≤ G.powerDomNumber := G.one_le_powerDomNumber
  obtain ⟨S, hScard, hSobs⟩ := G.exists_finset_card_eq_powerDomMaxObs
    ((Nat.sub_le G.powerDomNumber 1).trans G.powerDomNumber_le_natCard)
  have hnot : ¬ G.IsPowerDominatingSet (S : Set V) := fun hpds ↦
    Nat.not_lt_of_ge (G.powerDomNumber_le_card_of_isPowerDominatingSet hpds) (by omega)
  have hle := G.minFortNumber_le_of_isFort (IsFort.compl_powerDomClosure hnot)
  have hsum : (G.powerDomClosure (S : Set V)).ncard +
      (G.powerDomClosure (S : Set V))ᶜ.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  omega

/-- The final marginal observance step at `γ_P(G)` is at least the minimum fort number. -/
theorem minFortNumber_le_marginalObs_powerDomNumber [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    G.minFortNumber ≤ G.powerDomMaxObs G.powerDomNumber -
      G.powerDomMaxObs (G.powerDomNumber - 1) := by
  have hfull := G.powerDomMaxObs_eq_natCard_of_powerDomNumber_le le_rfl
    G.powerDomNumber_le_natCard
  have hpred := G.powerDomMaxObs_pred_powerDomNumber_le
  have hf := G.minFortNumber_le_natCard
  omega

/-- A finite graph has minimum fort number `1` iff it contains an isolated vertex. -/
theorem minFortNumber_eq_one_iff_exists_isIsolated [Finite V] (G : SimpleGraph V) :
    G.minFortNumber = 1 ↔ ∃ v : V, G.IsIsolated v := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
      have h0 := (G.minFortNumber_eq_zero_iff).mpr inferInstance; omega
    obtain ⟨F, hF, hcard⟩ := G.exists_isFort_ncard_eq
    obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp (hcard.trans h)
    exact ⟨v, (G.isFort_singleton_iff v).mp hF⟩
  · have : Nonempty V := ⟨v⟩
    exact le_antisymm ((G.minFortNumber_le_of_isFort
      ((G.isFort_singleton_iff v).mpr hv)).trans_eq (Set.ncard_singleton v)) G.one_le_minFortNumber

/-- A nonempty finite graph has minimum fort number at least `2` iff it has no isolated vertices. -/
theorem two_le_minFortNumber_iff_forall_not_isIsolated [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 2 ≤ G.minFortNumber ↔ ∀ v : V, ¬ G.IsIsolated v := by
  have h1 : 1 ≤ G.minFortNumber := G.one_le_minFortNumber
  rw [show (2 ≤ G.minFortNumber ↔ G.minFortNumber ≠ 1) by omega]
  simp only [ne_eq, G.minFortNumber_eq_one_iff_exists_isIsolated, not_exists]

end Forts

/-! ### 2. Twin Vertices and Minimum Fort Number at Least Three -/

section Twins

variable {V W : Type*}

/-- Distinct vertices `x` and `y` are **twins** in `G` if they are either open twins
(`G.neighborSet x = G.neighborSet y`) or closed twins
(`G.closedNeighborSet x = G.closedNeighborSet y`). -/
def AreTwinVertices (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ (G.neighborSet x = G.neighborSet y ∨ G.closedNeighborSet x = G.closedNeighborSet y)

/-- Definitional expansion of `SimpleGraph.AreTwinVertices`. -/
theorem areTwinVertices_def (G : SimpleGraph V) (x y : V) :
    G.AreTwinVertices x y = (x ≠ y ∧
      (G.neighborSet x = G.neighborSet y ∨ G.closedNeighborSet x = G.closedNeighborSet y)) := by
  rfl

/-- Logical characterization of `SimpleGraph.AreTwinVertices`. -/
@[simp, grind =]
theorem areTwinVertices_iff (G : SimpleGraph V) (x y : V) :
    G.AreTwinVertices x y ↔ x ≠ y ∧
      (G.neighborSet x = G.neighborSet y ∨ G.closedNeighborSet x = G.closedNeighborSet y) := by
  rfl

lemma AreTwinVertices.ne {G : SimpleGraph V} {x y : V} (h : G.AreTwinVertices x y) : x ≠ y :=
  ((G.areTwinVertices_iff x y).mp h).1

lemma AreTwinVertices.symm {G : SimpleGraph V} {x y : V} (h : G.AreTwinVertices x y) :
    G.AreTwinVertices y x :=
  (G.areTwinVertices_iff y x).mpr
    ⟨h.ne.symm, ((G.areTwinVertices_iff x y).mp h).2.imp Eq.symm Eq.symm⟩

lemma areTwinVertices_comm {G : SimpleGraph V} {x y : V} :
    G.AreTwinVertices x y ↔ G.AreTwinVertices y x :=
  ⟨AreTwinVertices.symm, AreTwinVertices.symm⟩

/-- Graph isomorphisms preserve and reflect twin pairs. -/
theorem Iso.areTwinVertices_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x y : V) :
    H.AreTwinVertices (e x) (e y) ↔ G.AreTwinVertices x y := by
  simp only [SimpleGraph.areTwinVertices_iff, e.injective.ne_iff]
  refine and_congr_right fun _ ↦ or_congr ?_ ?_
  · rw [← e.image_neighborSet, ← e.image_neighborSet, Set.image_eq_image e.injective]
  · rw [← e.image_closedNeighborSet, ← e.image_closedNeighborSet, Set.image_eq_image e.injective]

/-- A pair `{x, y}` of distinct vertices is a fort of `G` iff `x` and `y` are twins. -/
theorem isFort_pair_iff_areTwinVertices (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    G.IsFort {x, y} ↔ G.AreTwinVertices x y := by
  refine ⟨fun h ↦ (G.areTwinVertices_iff x y).mpr ⟨hxy, ?_⟩, fun h ↦ ?_⟩
  · have hagree : ∀ u : V, u ≠ x → u ≠ y → (G.Adj x u ↔ G.Adj y u) := fun u hux huy ↦ by
      have hu : u ∉ ({x, y} : Set V) := by simp [hux, huy]
      refine ⟨fun hxu ↦ ?_, fun hyu ↦ ?_⟩
      · obtain ⟨z, hz, hzx, huz⟩ := h.exists_ne_adj hu (by simp) hxu.symm
        rcases hz with rfl | rfl
        · exact absurd rfl hzx
        · exact huz.symm
      · obtain ⟨z, hz, hzy, huz⟩ := h.exists_ne_adj hu (by simp) hyu.symm
        rcases hz with rfl | rfl
        · exact huz.symm
        · exact absurd rfl hzy
    by_cases hadj : G.Adj x y
    · refine Or.inr (Set.ext fun u ↦ ?_)
      rcases eq_or_ne u x with rfl | hux
      · simp [hadj.symm]
      · rcases eq_or_ne u y with rfl | huy
        · simp [hadj]
        · simp only [mem_closedNeighborSet, hux, huy, false_or]; exact hagree u hux huy
    · refine Or.inl (Set.ext fun u ↦ ?_)
      rcases eq_or_ne u x with rfl | hux
      · simp only [mem_neighborSet]
        exact ⟨fun hx' ↦ absurd hx' (G.loopless.irrefl u), fun hy' ↦ absurd hy'.symm hadj⟩
      · rcases eq_or_ne u y with rfl | huy
        · simp [hadj]
        · simp only [mem_neighborSet]; exact hagree u hux huy
  · refine (G.isFort_iff {x, y}).mpr ⟨Set.insert_nonempty x {y}, fun u hu v hv huv ↦ ?_⟩
    have hstep : ∀ {a b : V}, (G.neighborSet a = G.neighborSet b ∨
        G.closedNeighborSet a = G.closedNeighborSet b) → u ≠ b → G.Adj u a → G.Adj u b := by
      rintro a b (ho | hc) hub hua
      · exact (ho ▸ (by simpa using hua.symm) : u ∈ G.neighborSet b).symm
      · exact ((G.mem_closedNeighborSet b u).mp (hc ▸ Or.inr hua.symm) |>.resolve_left hub).symm
    have hux : u ≠ x := fun h' ↦ hu (by simp [h'])
    have huy : u ≠ y := fun h' ↦ hu (by simp [h'])
    rcases hv with hvx | hvy
    · exact ⟨y, by simp, hvx ▸ hxy.symm,
        hstep ((G.areTwinVertices_iff x y).mp h).2 huy (hvx ▸ huv)⟩
    · exact ⟨x, by simp, hvy ▸ hxy,
        hstep (((G.areTwinVertices_iff x y).mp h).2.imp Eq.symm Eq.symm) hux (hvy ▸ huv)⟩

/-- A nonempty finite graph has minimum fort number at least `3` iff it has neither isolated
vertices nor twin vertices. -/
theorem three_le_minFortNumber_iff [Finite V] [Nonempty V] (G : SimpleGraph V) :
    3 ≤ G.minFortNumber ↔
      (∀ v : V, ¬ G.IsIsolated v) ∧ (∀ x y : V, ¬ G.AreTwinVertices x y) := by
  refine ⟨fun h ↦ ⟨(G.two_le_minFortNumber_iff_forall_not_isIsolated).mp (by omega),
      fun x y htw ↦ ?_⟩, fun ⟨hiso, htw⟩ ↦ ?_⟩
  · have hle := G.minFortNumber_le_of_isFort ((G.isFort_pair_iff_areTwinVertices htw.ne).mpr htw)
    have hcard : ({x, y} : Set V).ncard = 2 := Set.ncard_pair htw.ne
    omega
  · have h2 : 2 ≤ G.minFortNumber := (G.two_le_minFortNumber_iff_forall_not_isIsolated).mpr hiso
    obtain ⟨F, hF, hcard⟩ := G.exists_isFort_ncard_eq
    have hne2 : F.ncard ≠ 2 := fun h2' ↦ by
      obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp h2'
      exact htw x y ((G.isFort_pair_iff_areTwinVertices hxy).mp hF)
    omega

/-- Any finite graph with minimum fort number `2` contains a pair of twin vertices. -/
theorem exists_areTwinVertices_of_minFortNumber_eq_two [Finite V] (G : SimpleGraph V)
    (h : G.minFortNumber = 2) : ∃ x y : V, G.AreTwinVertices x y := by
  have : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
    have h0 := (G.minFortNumber_eq_zero_iff).mpr inferInstance; omega
  obtain ⟨F, hF, hcard⟩ := G.exists_isFort_ncard_eq
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp (hcard.trans h)
  exact ⟨x, y, (G.isFort_pair_iff_areTwinVertices hxy).mp hF⟩

end Twins

/-! ### 3. Marginal Observance Conjecture for Large Minimum Fort Number -/

section Conjectures

variable {V : Type*}

/-- **Large-Minimum-Fort Marginal Observance Conjecture**: for every finite graph `G` with
minimum fort number at least `4`, every marginal observance step `1 ≤ i ≤ γ_P(G)` increases the
maximum observance by at least `4`. -/
def LargeMinFortMarginalObsConjecture : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    4 ≤ G.minFortNumber → ∀ i : ℕ, 1 ≤ i → i ≤ G.powerDomNumber →
      4 ≤ G.powerDomMaxObs i - G.powerDomMaxObs (i - 1)

/-- Definitional expansion of `SimpleGraph.LargeMinFortMarginalObsConjecture`. -/
theorem largeMinFortMarginalObsConjecture_def :
    LargeMinFortMarginalObsConjecture =
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
        4 ≤ G.minFortNumber → ∀ i : ℕ, 1 ≤ i → i ≤ G.powerDomNumber →
          4 ≤ G.powerDomMaxObs i - G.powerDomMaxObs (i - 1) := by rfl

/-- Logical characterization of `SimpleGraph.LargeMinFortMarginalObsConjecture`. -/
@[simp, grind =]
theorem largeMinFortMarginalObsConjecture_iff :
    LargeMinFortMarginalObsConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
        4 ≤ G.minFortNumber → ∀ i : ℕ, 1 ≤ i → i ≤ G.powerDomNumber →
          4 ≤ G.powerDomMaxObs i - G.powerDomMaxObs (i - 1) := by rfl

/-- Universe-polymorphic characterization of `SimpleGraph.LargeMinFortMarginalObsConjecture`
over arbitrary finite vertex types. -/
theorem largeMinFortMarginalObsConjecture_iff_forall.{u} :
    LargeMinFortMarginalObsConjecture ↔
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        4 ≤ G.minFortNumber → ∀ i : ℕ, 1 ≤ i → i ≤ G.powerDomNumber →
          4 ≤ G.powerDomMaxObs i - G.powerDomMaxObs (i - 1) := by
  refine ⟨fun h V _ G hfort i hi₁ hi₂ ↦ ?_, fun h n G hfort i hi₁ hi₂ ↦ ?_⟩
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let iso : G ≃g G.comap e.symm := ⟨e, by simp⟩
    rw [iso.minFortNumber_eq] at hfort; rw [iso.powerDomNumber_eq] at hi₂
    rw [iso.powerDomMaxObs_eq i, iso.powerDomMaxObs_eq (i - 1)]
    exact (largeMinFortMarginalObsConjecture_iff.mp h) (G.comap e.symm) hfort i hi₁ hi₂
  · let iso : G.comap Equiv.ulift.{u} ≃g G := ⟨Equiv.ulift.{u}, Iff.rfl⟩
    rw [← iso.minFortNumber_eq] at hfort; rw [← iso.powerDomNumber_eq] at hi₂
    rw [← iso.powerDomMaxObs_eq i, ← iso.powerDomMaxObs_eq (i - 1)]
    exact h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) hfort i hi₁ hi₂

/-- Universe-polymorphic instantiation of `SimpleGraph.LargeMinFortMarginalObsConjecture`. -/
theorem LargeMinFortMarginalObsConjecture.four_le_sub (h : LargeMinFortMarginalObsConjecture)
    [Finite V] (G : SimpleGraph V) (hfort : 4 ≤ G.minFortNumber) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ G.powerDomNumber) :
    4 ≤ G.powerDomMaxObs i - G.powerDomMaxObs (i - 1) :=
  largeMinFortMarginalObsConjecture_iff_forall.mp h V G hfort i hi₁ hi₂

end Conjectures

/-! ### 4. Nontrivial Witnesses and Graph-Family Evaluations -/

section Witnesses

open scoped SimpleGraph.PowerDomination

variable {V : Type*}

/-- Positive witness for `SimpleGraph.IsPowerDominatingSet` on `pathGraph 2`. -/
theorem isPowerDominatingSet_pathGraph_two :
    (pathGraph 2).IsPowerDominatingSet ({0} : Set (Fin 2)) :=
  IsDominatingSet.isPowerDominatingSet <| isDominatingSet_iff.mpr fun x ↦
    if hx : x = 0 then Or.inl hx
    else Or.inr ⟨0, Set.mem_singleton 0, by rw [pathGraph_two_eq_top]; exact hx⟩

/-- Negative witness for `SimpleGraph.IsPowerDominatingSet` on `pathGraph 2`. -/
theorem not_isPowerDominatingSet_pathGraph_two_empty :
    ¬ (pathGraph 2).IsPowerDominatingSet (∅ : Set (Fin 2)) := by
  rw [isPowerDominatingSet_empty_iff]; exact not_isEmpty_of_nonempty (Fin 2)

/-- The `2`-vertex path `pathGraph 2` has power domination number `1`. -/
theorem powerDomNumber_pathGraph_two : (pathGraph 2).powerDomNumber = 1 :=
  le_antisymm ((pathGraph 2).powerDomNumber_le_of_isPowerDominatingSet
    isPowerDominatingSet_pathGraph_two |>.trans_eq (Set.ncard_singleton _))
    (pathGraph 2).one_le_powerDomNumber

/-- Positive witness for `SimpleGraph.IsFort` on `pathGraph 2`. -/
theorem isFort_pathGraph_two_univ : (pathGraph 2).IsFort (Set.univ : Set (Fin 2)) :=
  (pathGraph 2).isFort_univ

/-- Negative witness for `SimpleGraph.IsFort` on `pathGraph 2`. -/
theorem not_isFort_pathGraph_two_singleton : ¬ (pathGraph 2).IsFort ({0} : Set (Fin 2)) := by
  rw [isFort_singleton_iff]; intro h; exact h 1 (by simp [pathGraph_adj])

/-- Positive witness for `SimpleGraph.AreTwinVertices` on `pathGraph 2`. -/
theorem areTwinVertices_pathGraph_two : (pathGraph 2).AreTwinVertices 0 1 := by
  refine (areTwinVertices_iff _ _ _).mpr ⟨by decide, Or.inr (Set.ext fun w ↦ ?_)⟩
  fin_cases w <;> simp [pathGraph_two_eq_top]

/-- Negative witness for `SimpleGraph.AreTwinVertices` on `pathGraph 2`. -/
theorem not_areTwinVertices_pathGraph_two_self : ¬ (pathGraph 2).AreTwinVertices 0 0 := by simp

/-- The `2`-vertex path `pathGraph 2` has minimum fort number `2`. -/
theorem minFortNumber_pathGraph_two : (pathGraph 2).minFortNumber = 2 := by
  refine le_antisymm (by simpa using (pathGraph 2).minFortNumber_le_natCard) ?_
  rw [two_le_minFortNumber_iff_forall_not_isIsolated]
  intro v hv; fin_cases v
  · exact hv 1 (by simp [pathGraph_adj])
  · exact hv 0 (by simp [pathGraph_adj])

/-- In any star graph `starGraph r`, `{r}` is a power dominating set. -/
theorem isPowerDominatingSet_starGraph_singleton (r : V) :
    (starGraph r).IsPowerDominatingSet ({r} : Set V) :=
  IsDominatingSet.isPowerDominatingSet <| isDominatingSet_iff.mpr fun x ↦ by
    by_cases hx : x = r
    · exact Or.inl hx
    · exact Or.inr ⟨r, Set.mem_singleton r, (starGraph_adj_center_iff.mpr (Ne.symm hx)).symm⟩

/-- Every finite star graph has power domination number `1`. -/
theorem powerDomNumber_starGraph [Finite V] (r : V) :
    (starGraph r).powerDomNumber = 1 := by
  have : Nonempty V := ⟨r⟩
  exact le_antisymm (((starGraph r).powerDomNumber_le_of_isPowerDominatingSet
    (isPowerDominatingSet_starGraph_singleton r)).trans_eq (Set.ncard_singleton r))
    (starGraph r).one_le_powerDomNumber

/-- Any two distinct leaves of `starGraph r` are open twins. -/
theorem areTwinVertices_starGraph_of_ne {r a b : V} (har : a ≠ r) (hbr : b ≠ r) (hab : a ≠ b) :
    (starGraph r).AreTwinVertices a b := by
  refine ((starGraph r).areTwinVertices_iff a b).mpr ⟨hab, Or.inl (Set.ext fun w ↦ ?_)⟩
  simp only [mem_neighborSet, starGraph_adj, har, hbr, false_or]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨h ▸ hbr, h⟩, fun ⟨_, h⟩ ↦ ⟨h ▸ har, h⟩⟩

/-- Every finite star graph on at least `3` vertices has minimum fort number `2`. -/
theorem minFortNumber_starGraph [Finite V] (r : V) (hcard : 3 ≤ Nat.card V) :
    (starGraph r).minFortNumber = 2 := by
  have : Nonempty V := ⟨r⟩
  have hc := Set.ncard_union_eq (s := ({r} : Set V)) (t := {r}ᶜ) disjoint_compl_right
    (Set.toFinite _) (Set.toFinite _)
  rw [Set.union_compl_self, Set.ncard_univ, Set.ncard_singleton] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite ({r}ᶜ : Set V))).mp (by omega)
  have har : a ≠ r := Set.mem_compl_singleton_iff.mp ha
  refine le_antisymm ?_ ?_
  · have htw := areTwinVertices_starGraph_of_ne har (Set.mem_compl_singleton_iff.mp hb) hab
    exact ((starGraph r).minFortNumber_le_of_isFort
      (((starGraph r).isFort_pair_iff_areTwinVertices hab).mpr htw)).trans_eq (Set.ncard_pair hab)
  · rw [two_le_minFortNumber_iff_forall_not_isIsolated]
    intro v hv; by_cases hvr : v = r
    · subst hvr; exact hv a (starGraph_adj_center_iff.mpr har.symm)
    · exact hv r (starGraph_adj_center_iff.mpr (Ne.symm hvr)).symm

/-- Positive witness for `SimpleGraph.IsPowerDominatingSet` on `cycleGraph 5`. -/
theorem isPowerDominatingSet_cycleGraph_five :
    (cycleGraph 5).IsPowerDominatingSet ({0} : Set (Fin 5)) := by
  rw [← Finset.coe_singleton]; decide

/-- Negative witness for `SimpleGraph.IsPowerDominatingSet` on `cycleGraph 5`. -/
theorem not_isPowerDominatingSet_cycleGraph_five_empty :
    ¬ (cycleGraph 5).IsPowerDominatingSet (∅ : Set (Fin 5)) := by
  rw [isPowerDominatingSet_empty_iff]; exact not_isEmpty_of_nonempty (Fin 5)

/-- The `5`-cycle `cycleGraph 5` has power domination number `1`. -/
theorem powerDomNumber_cycleGraph_five : (cycleGraph 5).powerDomNumber = 1 :=
  le_antisymm (((cycleGraph 5).powerDomNumber_le_of_isPowerDominatingSet
    isPowerDominatingSet_cycleGraph_five).trans_eq (Set.ncard_singleton _))
    (cycleGraph 5).one_le_powerDomNumber

/-- Positive witness for `SimpleGraph.IsFort` on `cycleGraph 5`: `{0, 2, 3}` is a minimal
3-element fort. -/
theorem isFort_cycleGraph_five_witness : (cycleGraph 5).IsFort ({0, 2, 3} : Set (Fin 5)) := by
  refine ((cycleGraph 5).isFort_iff _).mpr ⟨by simp, fun x hx y hy hxy ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx hy
  simp only [cycleGraph_adj] at hxy
  fin_cases x <;> fin_cases y
  all_goals dsimp only at hx hy hxy ⊢
  all_goals first
    | (exfalso; revert hx; decide) | (exfalso; revert hy; decide) | (exfalso; revert hxy; decide)
    | exact ⟨2, by simp, by decide, by simp only [cycleGraph_adj]; decide⟩
    | exact ⟨0, by simp, by decide, by simp only [cycleGraph_adj]; decide⟩
    | exact ⟨3, by simp, by decide, by simp only [cycleGraph_adj]; decide⟩

/-- Negative witness for `SimpleGraph.IsFort` on `cycleGraph 5`: `{0, 1, 2}` is not a fort
because `3` has unique neighbor `2` in `{0, 1, 2}`. -/
theorem not_isFort_cycleGraph_five_witness :
    ¬ (cycleGraph 5).IsFort ({0, 1, 2} : Set (Fin 5)) := by
  intro h
  obtain ⟨z, hz, hne, hadj⟩ := h.exists_ne_adj (x := 3) (y := 2) (by decide) (by simp)
    (by simp [cycleGraph_adj])
  rcases hz with rfl | rfl | rfl
  · simp only [cycleGraph_adj] at hadj; revert hadj; decide
  · simp only [cycleGraph_adj] at hadj; revert hadj; decide
  · exact hne rfl

/-- The `5`-cycle `cycleGraph 5` contains no twin vertices. -/
theorem not_areTwinVertices_cycleGraph_five (x y : Fin 5) :
    ¬ (cycleGraph 5).AreTwinVertices x y := by
  intro htw; obtain ⟨hne, h⟩ := ((cycleGraph 5).areTwinVertices_iff x y).mp htw
  rcases h with hopen | hclosed
  · have h' : ∀ w : Fin 5, (cycleGraph 5).Adj x w ↔ (cycleGraph 5).Adj y w := fun w ↦ by
      simpa [mem_neighborSet] using Set.ext_iff.mp hopen w
    simp only [cycleGraph_adj] at h'
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hne | (exfalso; revert h'; decide)
  · have h' : ∀ w : Fin 5,
        (w = x ∨ (cycleGraph 5).Adj x w) ↔ (w = y ∨ (cycleGraph 5).Adj y w) := fun w ↦ by
      simpa [mem_closedNeighborSet] using Set.ext_iff.mp hclosed w
    simp only [cycleGraph_adj] at h'
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hne | (exfalso; revert h'; decide)

/-- The `5`-cycle `cycleGraph 5` has minimum fort number `3`. -/
theorem minFortNumber_cycleGraph_five : (cycleGraph 5).minFortNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := (cycleGraph 5).minFortNumber_le_of_isFort isFort_cycleGraph_five_witness
    have hcard : ({0, 2, 3} : Set (Fin 5)).ncard = 3 := by
      rw [show ({0, 2, 3} : Set (Fin 5)) = (({0, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) by
        ext; simp, Set.ncard_coe_finset]; decide
    omega
  · rw [three_le_minFortNumber_iff]
    exact ⟨fun v hv ↦ hv (v + 1) (by simp [cycleGraph_adj]),
      not_areTwinVertices_cycleGraph_five⟩

end Witnesses

end SimpleGraph
