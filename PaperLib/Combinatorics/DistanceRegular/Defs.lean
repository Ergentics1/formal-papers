module

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular

/-!
# Distance Spheres, Distance-Regular Graphs, and Antipodal Graphs

Foundational definitions, isomorphism-invariance and projection APIs, diameter-$3$ antipodal
structural lemmas, and concrete `[Nontrivial]` witnesses for distance spheres, distance-regular
graphs, and $a$-antipodal graphs of diameter $d$ on Mathlib's `SimpleGraph`.

## Main declarations

* `SimpleGraph.distSphereFinset`, `SimpleGraph.IsDistanceRegularGraph`,
  `SimpleGraph.IsDistanceRegularOfDiam`: distance spheres, distance-regularity via constant
  intersection numbers `p_{i,j}^d`, and regularity / common-neighbor constancy.
* `SimpleGraph.antipodalRelAt`, `SimpleGraph.antipodalFibre`,
  `SimpleGraph.antipodalFibreClasses`, `SimpleGraph.canonicalAntipodalFibreMap`,
  `SimpleGraph.IsAntipodalWith`: antipodal relation `x = y ∨ G.edist x y = d`, fibre classes,
  canonical quotient projection, and $a$-antipodality of diameter $d > 0$.
* `SimpleGraph.IsAntipodalWith.card_neighborFinset_inter_antipodalFibre_eq_one`,
  `SimpleGraph.IsAntipodalWith.card_eq_mul_add_one_of_isRegularOfDegree`,
  `SimpleGraph.IsAntipodalWith.card_distSphereFinset_two_eq`: structural and counting identities
  for diameter-$3$ antipodal distance-regular graphs.
* Concrete `[Nontrivial]` positive and negative witnesses on `⊤ : SimpleGraph Bool`,
  `⊤ : SimpleGraph (Fin 3)`, `cycleGraph 6`, and `pathGraph 3`.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

private lemma iso_ediam_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.ediam = G.ediam := by
  simp only [ediam_eq_iSup_iSup_edist]
  refine le_antisymm (iSup₂_le fun u v ↦ ?_) (iSup₂_le fun u v ↦ ?_)
  · rw [← f.apply_symm_apply u, ← f.apply_symm_apply v, f.edist_eq]; exact edist_le_ediam
  · rw [← f.edist_eq u v]; exact edist_le_ediam

/- Distance spheres and distance-regular graphs -/

section DistanceRegular

variable [Fintype V]

private lemma distSphereFinset_one (G : SimpleGraph V) (x : V) [Fintype (G.neighborSet x)] :
    G.distSphereFinset x 1 = G.neighborFinset x := by ext y; simp

lemma mem_distSphereFinset_comm {G : SimpleGraph V} {x y : V} {i : ℕ} :
    y ∈ G.distSphereFinset x i ↔ x ∈ G.distSphereFinset y i := by simp [edist_comm]

/-- A finite simple graph `G` is *distance-regular* if `V` is nonempty, `G` is connected, and for
all `i j d : ℕ` the intersection `(G.distSphereFinset x i ∩ G.distSphereFinset y j).card` depends
only on `(i, j, d)` for every pair `x, y : V` with `G.edist x y = d`. -/
def IsDistanceRegularGraph (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ G.Connected ∧ ∀ i j d : ℕ, ∃ p : ℕ, ∀ x y : V, G.edist x y = d →
    (by classical exact (G.distSphereFinset x i ∩ G.distSphereFinset y j).card) = p

lemma isDistanceRegularGraph_def (G : SimpleGraph V) :
    G.IsDistanceRegularGraph ↔
      Nonempty V ∧ G.Connected ∧ ∀ i j d : ℕ, ∃ p : ℕ, ∀ x y : V, G.edist x y = d →
        (by classical exact (G.distSphereFinset x i ∩ G.distSphereFinset y j).card) = p := Iff.rfl

@[simp, grind =] lemma isDistanceRegularGraph_iff [DecidableEq V] {G : SimpleGraph V} :
    G.IsDistanceRegularGraph ↔
      Nonempty V ∧ G.Connected ∧ ∀ i j d : ℕ, ∃ p : ℕ, ∀ x y : V, G.edist x y = d →
        (G.distSphereFinset x i ∩ G.distSphereFinset y j).card = p := by
  rw [isDistanceRegularGraph_def]; congr!

lemma IsDistanceRegularGraph.nonempty {G : SimpleGraph V} (h : G.IsDistanceRegularGraph) :
    Nonempty V := h.1

lemma IsDistanceRegularGraph.connected {G : SimpleGraph V} (h : G.IsDistanceRegularGraph) :
    G.Connected := h.2.1

lemma IsDistanceRegularGraph.exists_card_inter_distSphereFinset_eq [DecidableEq V]
    {G : SimpleGraph V} (h : G.IsDistanceRegularGraph) (i j d : ℕ) :
    ∃ p : ℕ, ∀ x y : V, G.edist x y = d →
      (G.distSphereFinset x i ∩ G.distSphereFinset y j).card = p :=
  (isDistanceRegularGraph_iff.mp h).2.2 i j d

/-- Distance-regularity is invariant under graph isomorphism. -/
lemma Iso.isDistanceRegularGraph_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : G.IsDistanceRegularGraph ↔ H.IsDistanceRegularGraph := by
  classical
  rw [SimpleGraph.isDistanceRegularGraph_iff, SimpleGraph.isDistanceRegularGraph_iff]
  refine and_congr f.toEquiv.nonempty_congr (and_congr f.connected_iff
    (forall₃_congr fun i j d ↦ exists_congr fun p ↦ ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩))
  · have hxy' : G.edist (f.symm x) (f.symm y) = d := by
      simpa [← f.edist_eq (f.symm x) (f.symm y)] using hxy
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, ← f.distSphereFinset_map,
      ← f.distSphereFinset_map, ← Finset.map_inter, Finset.card_map]
    exact h (f.symm x) (f.symm y) hxy'
  · have hxy' : H.edist (f x) (f y) = d := by simpa [f.edist_eq] using hxy
    rw [← Finset.card_map (f := f.toEquiv.toEmbedding), Finset.map_inter, f.distSphereFinset_map,
      f.distSphereFinset_map]
    exact h (f x) (f y) hxy'

/-- Every distance-regular graph is regular of some degree `k`, and every pair of adjacent
vertices shares a constant number `l` of common neighbors. -/
lemma IsDistanceRegularGraph.exists_isRegularOfDegree_and_card_commonNeighbors
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsDistanceRegularGraph) :
    ∃ k l : ℕ, G.IsRegularOfDegree k ∧
      ∀ x y : V, G.Adj x y → Fintype.card (G.commonNeighbors x y) = l := by
  classical
  obtain ⟨k, hk⟩ := h.exists_card_inter_distSphereFinset_eq 1 1 0
  obtain ⟨l, hl⟩ := h.exists_card_inter_distSphereFinset_eq 1 1 1
  refine ⟨k, l, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hxx := hk x x (by simp)
    rwa [distSphereFinset_one, Finset.inter_self, card_neighborFinset_eq_degree] at hxx
  · have hxy' := hl x y (by simpa using hxy)
    rw [distSphereFinset_one, distSphereFinset_one] at hxy'
    have heq : (G.commonNeighbors x y).toFinset = G.neighborFinset x ∩ G.neighborFinset y := by
      ext z; simp [mem_commonNeighbors]
    rw [← Set.toFinset_card, heq, hxy']

/-- A finite simple graph `G` is *distance-regular of diameter `d`* if it is distance-regular and
has extended diameter `G.ediam = d`. -/
def IsDistanceRegularOfDiam (G : SimpleGraph V) (d : ℕ) : Prop :=
  G.IsDistanceRegularGraph ∧ G.ediam = d

lemma isDistanceRegularOfDiam_def (G : SimpleGraph V) (d : ℕ) :
    G.IsDistanceRegularOfDiam d ↔ G.IsDistanceRegularGraph ∧ G.ediam = d := Iff.rfl

@[simp, grind =] lemma isDistanceRegularOfDiam_iff {G : SimpleGraph V} {d : ℕ} :
    G.IsDistanceRegularOfDiam d ↔ G.IsDistanceRegularGraph ∧ G.ediam = d := Iff.rfl

lemma IsDistanceRegularOfDiam.isDistanceRegularGraph {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDistanceRegularOfDiam d) : G.IsDistanceRegularGraph := h.1

lemma IsDistanceRegularOfDiam.ediam_eq {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDistanceRegularOfDiam d) : G.ediam = d := h.2

lemma IsDistanceRegularOfDiam.diam_eq {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDistanceRegularOfDiam d) : G.diam = d := by rw [diam, h.ediam_eq, ENat.toNat_natCast]

/-- `SimpleGraph.IsDistanceRegularOfDiam` is invariant under graph isomorphism. -/
lemma Iso.isDistanceRegularOfDiam_iff [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) {d : ℕ} :
    G.IsDistanceRegularOfDiam d ↔ H.IsDistanceRegularOfDiam d := by
  rw [SimpleGraph.isDistanceRegularOfDiam_iff, SimpleGraph.isDistanceRegularOfDiam_iff,
    f.isDistanceRegularGraph_iff, iso_ediam_eq f]

end DistanceRegular

/- Antipodal relation, fibre classes, and antipodal graphs -/

section Antipodal

/-- The antipodal relation at distance `d` on `G`: `x = y ∨ G.edist x y = d`. -/
def antipodalRelAt (G : SimpleGraph V) (d : ℕ) (x y : V) : Prop := x = y ∨ G.edist x y = d

lemma antipodalRelAt_def (G : SimpleGraph V) (d : ℕ) (x y : V) :
    G.antipodalRelAt d x y ↔ x = y ∨ G.edist x y = d := Iff.rfl

@[simp, grind =] lemma antipodalRelAt_iff {G : SimpleGraph V} {d : ℕ} {x y : V} :
    G.antipodalRelAt d x y ↔ x = y ∨ G.edist x y = d := Iff.rfl

lemma antipodalRelAt_refl (G : SimpleGraph V) (d : ℕ) (x : V) : G.antipodalRelAt d x x :=
  Or.inl rfl

lemma antipodalRelAt_symm {G : SimpleGraph V} {d : ℕ} {x y : V} (h : G.antipodalRelAt d x y) :
    G.antipodalRelAt d y x :=
  h.elim (fun hxy ↦ Or.inl hxy.symm) (fun hdist ↦ Or.inr (edist_comm.trans hdist))

lemma Iso.antipodalRelAt_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (d : ℕ)
    (x y : V) : H.antipodalRelAt d (f x) (f y) ↔ G.antipodalRelAt d x y := by
  simp [f.injective.eq_iff]

section FiniteAntipodal

variable [Fintype V]

/-- The antipodal fibre of `x` at distance `d` in `G`: all vertices `y` satisfying
`G.antipodalRelAt d x y`. -/
noncomputable def antipodalFibre (G : SimpleGraph V) (d : ℕ) (x : V) : Finset V :=
  @Finset.filter V (G.antipodalRelAt d x) (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma antipodalFibre_def (G : SimpleGraph V) (d : ℕ) (x : V) :
    G.antipodalFibre d x =
      @Finset.filter V (G.antipodalRelAt d x) (fun _ ↦ Classical.propDecidable _) Finset.univ :=
  rfl

@[simp, grind =] lemma mem_antipodalFibre_iff {G : SimpleGraph V} {d : ℕ} {x y : V} :
    y ∈ G.antipodalFibre d x ↔ G.antipodalRelAt d x y := by simp [antipodalFibre_def]

lemma self_mem_antipodalFibre (G : SimpleGraph V) (d : ℕ) (x : V) :
    x ∈ G.antipodalFibre d x := by simp

lemma mem_antipodalFibre_comm {G : SimpleGraph V} {d : ℕ} {x y : V} :
    y ∈ G.antipodalFibre d x ↔ x ∈ G.antipodalFibre d y :=
  ⟨fun h ↦ mem_antipodalFibre_iff.mpr (antipodalRelAt_symm (mem_antipodalFibre_iff.mp h)),
   fun h ↦ mem_antipodalFibre_iff.mpr (antipodalRelAt_symm (mem_antipodalFibre_iff.mp h))⟩

lemma notMem_distSphereFinset_self (G : SimpleGraph V) {d : ℕ} (hd : 0 < d) (x : V) :
    x ∉ G.distSphereFinset x d := by
  rw [mem_distSphereFinset, edist_self, eq_comm, Nat.cast_eq_zero]; exact hd.ne'

lemma antipodalFibre_eq_insert_distSphereFinset [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (x : V) : G.antipodalFibre d x = insert x (G.distSphereFinset x d) := by ext y; simp [eq_comm]

lemma card_antipodalFibre_eq_card_distSphereFinset_add_one (G : SimpleGraph V) {d : ℕ}
    (hd : 0 < d) (x : V) : (G.antipodalFibre d x).card = (G.distSphereFinset x d).card + 1 := by
  classical
  rw [antipodalFibre_eq_insert_distSphereFinset,
    Finset.card_insert_of_notMem (notMem_distSphereFinset_self G hd x)]

lemma Iso.antipodalFibre_map [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (d : ℕ) (x : V) :
    (G.antipodalFibre d x).map f.toEquiv.toEmbedding = H.antipodalFibre d (f x) := by
  ext y
  simp only [Finset.mem_map, mem_antipodalFibre_iff, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  refine ⟨?_, fun hy ↦ ⟨f.symm y, ?_, f.apply_symm_apply y⟩⟩
  · rintro ⟨a, ha, rfl⟩; exact (f.antipodalRelAt_iff d x a).mpr ha
  · have hrel : H.antipodalRelAt d (f x) (f (f.symm y)) := by simpa using hy
    exact (f.antipodalRelAt_iff d x (f.symm y)).mp hrel

/-- The finite collection of all antipodal fibre classes of `G` at distance `d`. -/
noncomputable def antipodalFibreClasses (G : SimpleGraph V) (d : ℕ) : Finset (Finset V) :=
  @Finset.image V (Finset V) (Classical.decEq _) (G.antipodalFibre d) Finset.univ

lemma antipodalFibreClasses_def (G : SimpleGraph V) (d : ℕ) :
    G.antipodalFibreClasses d =
      @Finset.image V (Finset V) (Classical.decEq _) (G.antipodalFibre d) Finset.univ := rfl

@[simp, grind =] lemma mem_antipodalFibreClasses_iff {G : SimpleGraph V} {d : ℕ} {C : Finset V} :
    C ∈ G.antipodalFibreClasses d ↔ ∃ x : V, G.antipodalFibre d x = C := by
  classical simp [antipodalFibreClasses_def]

lemma antipodalFibre_mem_antipodalFibreClasses (G : SimpleGraph V) (d : ℕ) (x : V) :
    G.antipodalFibre d x ∈ G.antipodalFibreClasses d :=
  mem_antipodalFibreClasses_iff.mpr ⟨x, rfl⟩

/-- The canonical quotient projection sending a vertex `x : V` to its antipodal fibre class
`G.antipodalFibre d x` in `G.antipodalFibreClasses d`. -/
noncomputable def canonicalAntipodalFibreMap (G : SimpleGraph V) (d : ℕ) (x : V) :
    G.antipodalFibreClasses d :=
  ⟨G.antipodalFibre d x, G.antipodalFibre_mem_antipodalFibreClasses d x⟩

lemma canonicalAntipodalFibreMap_def (G : SimpleGraph V) (d : ℕ) (x : V) :
    G.canonicalAntipodalFibreMap d x =
      ⟨G.antipodalFibre d x, G.antipodalFibre_mem_antipodalFibreClasses d x⟩ := rfl

@[simp] lemma canonicalAntipodalFibreMap_coe (G : SimpleGraph V) (d : ℕ) (x : V) :
    (G.canonicalAntipodalFibreMap d x : Finset V) = G.antipodalFibre d x := rfl

/-- A finite simple graph `G` is *$a$-antipodal of diameter $d$* if `V` is nonempty, `G.ediam = d`,
`0 < d`, `G.antipodalRelAt d` is an equivalence relation on `V`, and every antipodal fibre has
cardinality `a`. -/
def IsAntipodalWith (G : SimpleGraph V) (d a : ℕ) : Prop :=
  Nonempty V ∧ G.ediam = d ∧ 0 < d ∧ Equivalence (G.antipodalRelAt d) ∧
    ∀ x : V, (G.antipodalFibre d x).card = a

lemma isAntipodalWith_def (G : SimpleGraph V) (d a : ℕ) :
    G.IsAntipodalWith d a ↔
      Nonempty V ∧ G.ediam = d ∧ 0 < d ∧ Equivalence (G.antipodalRelAt d) ∧
        ∀ x : V, (G.antipodalFibre d x).card = a := Iff.rfl

@[simp, grind =] lemma isAntipodalWith_iff {G : SimpleGraph V} {d a : ℕ} :
    G.IsAntipodalWith d a ↔
      Nonempty V ∧ G.ediam = d ∧ 0 < d ∧ Equivalence (G.antipodalRelAt d) ∧
        ∀ x : V, (G.antipodalFibre d x).card = a := Iff.rfl

section IsAntipodalWithAPI

variable {G : SimpleGraph V} {d a : ℕ}

lemma IsAntipodalWith.nonempty (h : G.IsAntipodalWith d a) : Nonempty V := h.1

lemma IsAntipodalWith.ediam_eq (h : G.IsAntipodalWith d a) : G.ediam = d := h.2.1

lemma IsAntipodalWith.diam_pos (h : G.IsAntipodalWith d a) : 0 < d := h.2.2.1

/-- Every $a$-antipodal graph of positive finite diameter is connected. -/
lemma IsAntipodalWith.connected (h : G.IsAntipodalWith d a) : G.Connected := by
  have : Nonempty V := h.nonempty
  exact G.connected_of_ediam_ne_top (by rw [h.ediam_eq]; exact ENat.natCast_ne_top d)

lemma IsAntipodalWith.diam_eq (h : G.IsAntipodalWith d a) : G.diam = d := by
  rw [diam, h.ediam_eq, ENat.toNat_natCast]

lemma IsAntipodalWith.equivalence (h : G.IsAntipodalWith d a) :
    Equivalence (G.antipodalRelAt d) :=
  h.2.2.2.1

lemma IsAntipodalWith.card_antipodalFibre_eq (h : G.IsAntipodalWith d a) (x : V) :
    (G.antipodalFibre d x).card = a := h.2.2.2.2 x

/-- Every $a$-antipodal graph of positive diameter satisfies `2 ≤ a`. -/
lemma IsAntipodalWith.two_le (h : G.IsAntipodalWith d a) : 2 ≤ a := by
  classical
  have : Nonempty V := h.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_ne_top
    (by rw [h.ediam_eq]; exact ENat.natCast_ne_top d)
  rw [h.ediam_eq] at huv
  have hne : u ≠ v := fun heq ↦ h.diam_pos.ne' (by simpa [heq] using huv.symm)
  have hsub : {u, v} ⊆ G.antipodalFibre d u := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact self_mem_antipodalFibre G d w
    · exact mem_antipodalFibre_iff.mpr (Or.inr huv)
  calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ (G.antipodalFibre d u).card := Finset.card_le_card hsub
    _ = a := h.card_antipodalFibre_eq u

lemma IsAntipodalWith.antipodalRel_of_mem_antipodalFibre (h : G.IsAntipodalWith d a)
    {x y z : V} (hx : x ∈ G.antipodalFibre d z) (hy : y ∈ G.antipodalFibre d z) :
    G.antipodalRelAt d x y :=
  h.equivalence.trans (h.equivalence.symm (mem_antipodalFibre_iff.mp hx))
    (mem_antipodalFibre_iff.mp hy)

lemma IsAntipodalWith.not_antipodalRel_of_notMem_of_mem (h : G.IsAntipodalWith d a)
    {x y z : V} (hx : x ∉ G.antipodalFibre d z) (hy : y ∈ G.antipodalFibre d z) :
    ¬ G.antipodalRelAt d x y := fun hrel ↦
  hx (mem_antipodalFibre_iff.mpr (h.equivalence.trans (mem_antipodalFibre_iff.mp hy)
    (h.equivalence.symm hrel)))

lemma IsAntipodalWith.antipodalFibre_eq_of_mem (h : G.IsAntipodalWith d a) {x y : V}
    (hy : y ∈ G.antipodalFibre d x) : G.antipodalFibre d y = G.antipodalFibre d x := by
  ext z; simp only [mem_antipodalFibre_iff]
  exact ⟨fun hyz ↦ h.equivalence.trans (mem_antipodalFibre_iff.mp hy) hyz,
    fun hxz ↦ h.equivalence.trans (h.equivalence.symm (mem_antipodalFibre_iff.mp hy)) hxz⟩

lemma IsAntipodalWith.antipodalFibre_eq_iff (h : G.IsAntipodalWith d a) {x y : V} :
    G.antipodalFibre d x = G.antipodalFibre d y ↔ G.antipodalRelAt d x y :=
  ⟨fun heq ↦ mem_antipodalFibre_iff.mp (mem_antipodalFibre_comm.mp
    (heq ▸ self_mem_antipodalFibre G d x)),
   fun hrel ↦ (h.antipodalFibre_eq_of_mem (mem_antipodalFibre_iff.mpr hrel)).symm⟩

lemma IsAntipodalWith.disjoint_antipodalFibre_of_notMem (h : G.IsAntipodalWith d a) {x y : V}
    (hy : y ∉ G.antipodalFibre d x) : Disjoint (G.antipodalFibre d x) (G.antipodalFibre d y) :=
  Finset.disjoint_left.mpr fun _ hzx hzy ↦
    hy (mem_antipodalFibre_iff.mpr
      (h.antipodalRel_of_mem_antipodalFibre (mem_antipodalFibre_comm.mp hzx)
        (mem_antipodalFibre_comm.mp hzy)))

end IsAntipodalWithAPI

/-- `SimpleGraph.IsAntipodalWith` is invariant under graph isomorphism. -/
lemma Iso.isAntipodalWith_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {d a : ℕ} : G.IsAntipodalWith d a ↔ H.IsAntipodalWith d a := by
  rw [SimpleGraph.isAntipodalWith_iff, SimpleGraph.isAntipodalWith_iff,
    f.toEquiv.nonempty_congr, iso_ediam_eq f]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun heq ↦ ⟨antipodalRelAt_refl H d, antipodalRelAt_symm, fun {x y z} hxy hyz ↦ ?_⟩,
      fun heq ↦ ⟨antipodalRelAt_refl G d, antipodalRelAt_symm, fun {x y z} hxy hyz ↦ ?_⟩⟩
    · have h1 := (f.antipodalRelAt_iff d (f.symm x) (f.symm y)).mp
        (by simpa [f.apply_symm_apply] using hxy)
      have h2 := (f.antipodalRelAt_iff d (f.symm y) (f.symm z)).mp
        (by simpa [f.apply_symm_apply] using hyz)
      simpa [f.apply_symm_apply] using (f.antipodalRelAt_iff d (f.symm x) (f.symm z)).mpr
        (heq.trans h1 h2)
    · exact (f.antipodalRelAt_iff d x z).mp (heq.trans ((f.antipodalRelAt_iff d x y).mpr hxy)
        ((f.antipodalRelAt_iff d y z).mpr hyz))
  · refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · rw [← f.apply_symm_apply y, ← f.antipodalFibre_map d (f.symm y), Finset.card_map]
      exact h (f.symm y)
    · rw [← Finset.card_map (f := f.toEquiv.toEmbedding), f.antipodalFibre_map d x]; exact h (f x)

end FiniteAntipodal

end Antipodal

/- Structural lemmas for diameter-3 antipodal distance-regular graphs -/

section DiamThreeAntipodal

private lemma edist_ge_two_of_triangle (x : ℕ∞) (h : (3 : ℕ∞) ≤ x + 1) (hle : x ≤ 2) : x = 2 := by
  cases x with
  | top => simp at hle
  | coe n =>
    have hn1 : 3 ≤ n + 1 := Nat.cast_le.mp (by simpa using h)
    have hn2 : n ≤ 2 := Nat.cast_le.mp hle
    exact congrArg Nat.cast (by omega : n = 2)

private lemma exists_walk_three_decomposition {G : SimpleGraph V} {u v : V}
    (huv : G.edist u v = 3) :
    ∃ w₁ w₂ : V, G.Adj u w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ v ∧
      G.edist u w₂ = 2 ∧ G.edist w₁ v = 2 := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe huv
  cases p with
  | nil => simp at hp
  | @cons _ w₁ _ h01 p1 => cases p1 with
    | nil => simp at hp
    | @cons _ w₂ _ h12 p2 => cases p2 with
      | nil => simp at hp
      | @cons _ _ _ h23 p3 => cases p3 with
        | cons _ _ => simp at hp
        | nil =>
          have huw₂ : G.edist u w₂ = 2 := edist_ge_two_of_triangle _ (by
            simpa [huv, edist_eq_one_iff_adj.mpr h23] using
              G.edist_triangle (u := u) (v := w₂) (w := v))
            (by simpa using (Walk.cons h01 (Walk.cons h12 .nil)).edist_le)
          have hw₁v : G.edist w₁ v = 2 := edist_ge_two_of_triangle _ (by
            have htri := G.edist_triangle (u := u) (v := w₁) (w := v)
            rwa [huv, edist_eq_one_iff_adj.mpr h01, add_comm] at htri)
            (by simpa using (Walk.cons h12 (Walk.cons h23 .nil)).edist_le)
          exact ⟨w₁, w₂, h01, h12, h23, huw₂, hw₁v⟩

section DiamThreeHelpers

variable [Fintype V] {G : SimpleGraph V} {a : ℕ}

/-- In a diameter-`3` antipodal graph, the neighborhood of any vertex `x` in an antipodal fibre
`G.antipodalFibre 3 z` is disjoint from `G.antipodalFibre 3 z`. -/
lemma IsAntipodalWith.disjoint_neighborFinset_antipodalFibre_of_mem (ha : G.IsAntipodalWith 3 a)
    {x z : V} [Fintype (G.neighborSet x)] (hx : x ∈ G.antipodalFibre 3 z) :
    Disjoint (G.neighborFinset x) (G.antipodalFibre 3 z) := by
  refine Finset.disjoint_left.mpr fun w hwx hwz ↦ ?_
  have hadj : G.Adj x w := (mem_neighborFinset G x w).mp hwx
  rcases ha.antipodalRel_of_mem_antipodalFibre hx hwz with rfl | hdist
  · exact G.irrefl hadj
  · rw [edist_eq_one_iff_adj.mpr hadj] at hdist
    have hnat : (1 : ℕ) = 3 := Nat.cast_injective hdist; omega

/-- In a diameter-`3` antipodal graph, any vertex `y` outside `G.antipodalFibre 3 x` is at
distance `1` or `2` from `x`. -/
lemma IsAntipodalWith.edist_eq_one_or_two_of_notMem_antipodalFibre (ha : G.IsAntipodalWith 3 a)
    {x y : V} (hy : y ∉ G.antipodalFibre 3 x) : G.edist x y = 1 ∨ G.edist x y = 2 := by
  have hle : G.edist x y ≤ (3 : ℕ) := ha.ediam_eq ▸ edist_le_ediam
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 3) hle)
  have hrel : ¬ G.antipodalRelAt 3 x y := fun h ↦ hy (mem_antipodalFibre_iff.mpr h)
  rw [antipodalRelAt_iff, not_or] at hrel
  have hn0 : n ≠ 0 := by rintro rfl; exact hrel.1 (G.edist_eq_zero_iff.mp hn.symm)
  have hn3 : n ≠ 3 := by rintro rfl; exact hrel.2 hn.symm
  have hnle : n ≤ 3 := Nat.cast_le.mp (hn.symm ▸ hle)
  rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
  · exact Or.inl hn.symm
  · exact Or.inr hn.symm

/-- In a diameter-`3` antipodal graph, any vertex `w` has at most one neighbor in any antipodal
fibre `G.antipodalFibre 3 x`. -/
lemma IsAntipodalWith.card_neighborFinset_inter_antipodalFibre_le_one [DecidableEq V]
    (ha : G.IsAntipodalWith 3 a) (w x : V) [Fintype (G.neighborSet w)] :
    (G.neighborFinset w ∩ G.antipodalFibre 3 x).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [Finset.mem_inter, mem_neighborFinset] at hy₁ hy₂
  rcases ha.antipodalRel_of_mem_antipodalFibre hy₁.2 hy₂.2 with rfl | hdist
  · rfl
  · exfalso
    have htri := G.edist_triangle (u := y₁) (v := w) (w := y₂)
    have hd1 : G.edist y₁ w = 1 := by rw [edist_comm, edist_eq_one_iff_adj]; exact hy₁.1
    rw [hdist, hd1, edist_eq_one_iff_adj.mpr hy₂.1, ← Nat.cast_one, ← Nat.cast_add] at htri
    have hnat : 3 ≤ 1 + 1 := Nat.cast_le.mp htri; omega

/-- In a diameter-`3` antipodal distance-regular graph, every vertex `w ∉ G.antipodalFibre 3 x`
has exactly one neighbor in `G.antipodalFibre 3 x`. -/
lemma IsAntipodalWith.card_neighborFinset_inter_antipodalFibre_eq_one [DecidableEq V]
    (ha : G.IsAntipodalWith 3 a) (hdr : G.IsDistanceRegularOfDiam 3) {w x : V}
    [Fintype (G.neighborSet w)] (hw : w ∉ G.antipodalFibre 3 x) :
    (G.neighborFinset w ∩ G.antipodalFibre 3 x).card = 1 := by
  refine le_antisymm (ha.card_neighborFinset_inter_antipodalFibre_le_one w x) ?_
  rcases ha.edist_eq_one_or_two_of_notMem_antipodalFibre hw with hd1 | hd2
  · exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G w x).mpr (edist_eq_one_iff_adj.mp (edist_comm.trans hd1)),
        self_mem_antipodalFibre G 3 x⟩⟩
  · have : Nonempty V := ha.nonempty
    obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_ne_top
      (by rw [ha.ediam_eq]; exact ENat.natCast_ne_top 3)
    rw [ha.ediam_eq] at huv
    obtain ⟨w₁, _, huw₁, _, _, _, hw₁v⟩ := exists_walk_three_decomposition huv
    obtain ⟨p, hp⟩ := hdr.isDistanceRegularGraph.exists_card_inter_distSphereFinset_eq 3 1 2
    have hpos : 0 < p := by
      rw [← hp v w₁ (edist_comm.trans hw₁v)]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
        ⟨mem_distSphereFinset.mpr (edist_comm.trans huv),
          mem_distSphereFinset.mpr (edist_comm.trans (edist_eq_one_iff_adj.mpr huw₁))⟩⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp ((hp x w hd2).symm ▸ hpos)
    rw [Finset.mem_inter, mem_distSphereFinset, mem_distSphereFinset] at hy
    exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G w y).mpr (edist_eq_one_iff_adj.mp hy.2),
        mem_antipodalFibre_iff.mpr (Or.inr hy.1)⟩⟩

/-- In a diameter-`3` antipodal graph, every vertex `x` has some vertex `y` at distance `2`
sharing at least one common neighbor with `x`. -/
lemma IsAntipodalWith.exists_edist_eq_two_and_one_le_card_commonNeighbors [DecidableRel G.Adj]
    (ha : G.IsAntipodalWith 3 a) (x : V) :
    ∃ y : V, G.edist x y = 2 ∧ 1 ≤ Fintype.card (G.commonNeighbors x y) := by
  classical
  have hcard_ge : 2 ≤ (G.antipodalFibre 3 x).card := (ha.card_antipodalFibre_eq x).symm ▸ ha.two_le
  obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_ne hcard_ge x
  obtain ⟨w₁, w₂, hx1, h12, _, hxw₂, _⟩ := exists_walk_three_decomposition
    ((mem_antipodalFibre_iff.mp hz).resolve_left hzx.symm)
  exact ⟨w₂, hxw₂, Fintype.card_pos_iff.mpr ⟨⟨w₁, hx1, h12.symm⟩⟩⟩

/-- In a diameter-`3` $a$-antipodal graph, every distance sphere of radius `3` has cardinality
`a - 1`. -/
lemma IsAntipodalWith.card_distSphereFinset_three_eq (ha : G.IsAntipodalWith 3 a) (x : V) :
    (G.distSphereFinset x 3).card = a - 1 := by
  have h := card_antipodalFibre_eq_card_distSphereFinset_add_one G (d := 3) (by omega) x
  rw [ha.card_antipodalFibre_eq x] at h; omega

/-- Every regular diameter-`3` $a$-antipodal distance-regular graph of degree `k` has
`Fintype.card V = a * (k + 1)`. -/
lemma IsAntipodalWith.card_eq_mul_add_one_of_isRegularOfDegree [G.LocallyFinite] {k : ℕ}
    (ha : G.IsAntipodalWith 3 a) (hdr : G.IsDistanceRegularOfDiam 3)
    (hreg : G.IsRegularOfDegree k) : Fintype.card V = a * (k + 1) := by
  classical
  obtain ⟨x⟩ := ha.nonempty
  let F : Finset V := G.antipodalFibre 3 x
  have hFcard : F.card = a := ha.card_antipodalFibre_eq x
  have hsum1 : ∑ z ∈ F, (G.neighborFinset z).card = a * k := by
    rw [Finset.sum_congr rfl fun z _ ↦ (card_neighborFinset_eq_degree G z).trans (hreg.degree_eq z),
      Finset.sum_const, smul_eq_mul, hFcard]
  have hsum2 : ∑ w ∈ Finset.univ \ F, (G.neighborFinset w ∩ F).card = Fintype.card V - a := by
    rw [Finset.sum_congr rfl fun w hw ↦
        ha.card_neighborFinset_inter_antipodalFibre_eq_one hdr (Finset.mem_sdiff.mp hw).2,
      Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, hFcard]
  have hdbl : ∑ z ∈ F, (G.neighborFinset z).card =
      ∑ w ∈ Finset.univ \ F, (G.neighborFinset w ∩ F).card := by
    calc ∑ z ∈ F, (G.neighborFinset z).card
        = ∑ z ∈ F, ∑ w ∈ Finset.univ \ F, (if G.Adj z w then 1 else 0) :=
          Finset.sum_congr rfl fun z hz ↦ by
            rw [← Finset.card_filter]; congr 1; ext w
            have hdisj := Finset.disjoint_left.mp
              (ha.disjoint_neighborFinset_antipodalFibre_of_mem hz)
            simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
              true_and]
            exact ⟨fun hadj ↦ ⟨hdisj ((mem_neighborFinset G z w).mpr hadj), hadj⟩, fun hw ↦ hw.2⟩
      _ = ∑ w ∈ Finset.univ \ F, ∑ z ∈ F, (if G.Adj z w then 1 else 0) := Finset.sum_comm
      _ = ∑ w ∈ Finset.univ \ F, (G.neighborFinset w ∩ F).card :=
          Finset.sum_congr rfl fun w _ ↦ by
            rw [← Finset.card_filter]; congr 1; ext z
            simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, adj_comm]
            exact and_comm
  have hle : a ≤ Fintype.card V := hFcard ▸ Finset.card_le_univ F
  rw [hsum1, hsum2] at hdbl
  calc Fintype.card V = (Fintype.card V - a) + a := (Nat.sub_add_cancel hle).symm
    _ = a * k + a := by rw [← hdbl]
    _ = a * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]

/-- In a regular diameter-`3` $a$-antipodal distance-regular graph of degree `k`, every distance
sphere of radius `2` has cardinality `(a - 1) * k`. -/
lemma IsAntipodalWith.card_distSphereFinset_two_eq [G.LocallyFinite] {k : ℕ}
    (ha : G.IsAntipodalWith 3 a) (hdr : G.IsDistanceRegularOfDiam 3)
    (hreg : G.IsRegularOfDegree k) (x : V) : (G.distSphereFinset x 2).card = (a - 1) * k := by
  classical
  have huniv : Finset.univ = Finset.biUnion (Finset.range 4) (G.distSphereFinset x) := by
    ext y; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, mem_distSphereFinset,
      true_iff]
    have hle : G.edist x y ≤ (3 : ℕ) := ha.ediam_eq ▸ edist_le_ediam
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 3) hle)
    have hnle : n ≤ 3 := Nat.cast_le.mp (hn.symm ▸ hle)
    exact ⟨n, by omega, hn.symm⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range 4 : Set ℕ) (G.distSphereFinset x) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun y hyi hyj ↦ hij (Nat.cast_injective
      ((mem_distSphereFinset.mp hyi).symm.trans (mem_distSphereFinset.mp hyj)))
  have hpart : Fintype.card V = 1 + k + (G.distSphereFinset x 2).card + (a - 1) := by
    rw [← Finset.card_univ, huniv, Finset.card_biUnion hdisj,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      distSphereFinset_zero, Finset.card_singleton, distSphereFinset_one,
      card_neighborFinset_eq_degree, hreg.degree_eq x, ha.card_distSphereFinset_three_eq x]
  have hV := ha.card_eq_mul_add_one_of_isRegularOfDegree hdr hreg
  have h2a : 2 ≤ a := ha.two_le
  have hmul : a * (k + 1) = 1 + k + (a - 1) * k + (a - 1) := by
    calc a * (k + 1) = a * k + a := by rw [Nat.mul_add, Nat.mul_one]
      _ = ((a - 1) + 1) * k + ((a - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = 1 + k + (a - 1) * k + (a - 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  omega

end DiamThreeHelpers

end DiamThreeAntipodal

/- Concrete nontrivial positive and negative witnesses -/

section Witnesses

private lemma distSphereFinset_top_eq [Fintype V] [DecidableEq V] (x : V) (k : ℕ) :
    (⊤ : SimpleGraph V).distSphereFinset x k =
      if k = 0 then {x} else if k = 1 then {x}ᶜ else ∅ := by
  ext z; rcases k with _ | _ | k
  · simp [eq_comm]
  · simp [distSphereFinset_one, ne_comm]
  · have h0 : k + 1 + 1 ≠ 0 := by omega
    have h1 : k + 1 + 1 ≠ 1 := by omega
    simp only [mem_distSphereFinset, h0, h1, ↓reduceIte, Finset.notMem_empty, iff_false]
    by_cases hxz : x = z
    · subst hxz; rw [edist_self, eq_comm, Nat.cast_eq_zero]; omega
    · rw [edist_top_of_ne hxz]; intro h; have : 1 = k + 1 + 1 := Nat.cast_injective h; omega

/-- Every complete graph on a finite nontrivial vertex type is distance-regular. -/
theorem isDistanceRegularGraph_top [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).IsDistanceRegularGraph := by
  classical
  refine isDistanceRegularGraph_iff.mpr ⟨inferInstance, connected_top, fun i j d ↦ ?_⟩
  rcases d with _ | _ | d
  · refine ⟨if i = j then if i = 0 then 1 else if i = 1 then Fintype.card V - 1 else 0 else 0,
      fun x y hxy ↦ ?_⟩
    obtain rfl : x = y := edist_eq_zero_iff.mp hxy
    by_cases hij : i = j
    · subst hij; rw [Finset.inter_self, distSphereFinset_top_eq]
      rcases i with _ | _ | i <;> simp [Finset.card_compl]
    · simp only [hij, ↓reduceIte, Finset.card_eq_zero]
      ext z; simp only [Finset.mem_inter, mem_distSphereFinset, Finset.notMem_empty, iff_false,
        not_and]
      exact fun hi hj ↦ hij (Nat.cast_injective (hi.symm.trans hj))
  · refine ⟨if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 1
      else if i = 1 ∧ j = 1 then Fintype.card V - 2 else 0, fun x y hxy ↦ ?_⟩
    have hne : x ≠ y := (edist_eq_one_iff_adj.mp (by simpa using hxy :
      (⊤ : SimpleGraph V).edist x y = 1)).ne
    rw [distSphereFinset_top_eq x i, distSphereFinset_top_eq y j]
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | (simp [hne]; done)
            | (simp [Finset.singleton_inter_of_mem (by simp [hne] : x ∈ ({y}ᶜ : Finset V))]; done)
            | (simp only [Nat.succ_ne_zero, ↓reduceIte, false_and, and_false, and_self]
               rw [← Finset.compl_union, Finset.card_compl,
                 Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne)]; simp)
  · refine ⟨0, fun x y hxy ↦ ?_⟩
    have hle : (⊤ : SimpleGraph V).edist x y ≤ (1 : ℕ) := by
      simpa using (ediam_top (α := V) ▸ edist_le_ediam (G := (⊤ : SimpleGraph V)) (u := x) (v := y))
    have hnat : d + 1 + 1 ≤ 1 := Nat.cast_le.mp (hxy ▸ hle); omega

/-- Every complete graph on a finite nontrivial vertex type is distance-regular of diameter `1`. -/
theorem isDistanceRegularOfDiam_top [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).IsDistanceRegularOfDiam 1 := ⟨isDistanceRegularGraph_top, ediam_top⟩

/-- Every complete graph on a finite nontrivial vertex type is `(Fintype.card V)`-antipodal of
diameter `1`. -/
theorem isAntipodalWith_top [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).IsAntipodalWith 1 (Fintype.card V) := by
  refine ⟨inferInstance, ediam_top, Nat.one_pos, ⟨fun _ ↦ Or.inl rfl, antipodalRelAt_symm,
    fun {x _ z} _ _ ↦ by by_cases h : x = z <;> simp [h, edist_top_of_ne]⟩, fun x ↦ ?_⟩
  have huniv : (⊤ : SimpleGraph V).antipodalFibre 1 x = Finset.univ := by
    ext y; by_cases h : x = y <;> simp [h, edist_top_of_ne]
  rw [huniv, Finset.card_univ]

/-- Concrete witness on `Bool`: `(⊤ : SimpleGraph Bool)` is distance-regular of diameter `1`. -/
theorem isDistanceRegularOfDiam_top_bool : (⊤ : SimpleGraph Bool).IsDistanceRegularOfDiam 1 :=
  isDistanceRegularOfDiam_top

/-- Concrete witness on `Bool`: `(⊤ : SimpleGraph Bool)` is `2`-antipodal of diameter `1`. -/
theorem isAntipodalWith_top_bool : (⊤ : SimpleGraph Bool).IsAntipodalWith 1 2 := by
  simpa using isAntipodalWith_top (V := Bool)

/-- Negative witness on `Fin 3`: `(⊤ : SimpleGraph (Fin 3))` is not `a`-antipodal of diameter `3`
for any `a`. -/
theorem not_isAntipodalWith_three_top_fin_three (a : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsAntipodalWith 3 a := fun h ↦ by
  have hnat : 1 = 3 := Nat.cast_injective (ediam_top.symm.trans h.ediam_eq); omega

private def cycleSixShiftIso (c : Fin 6) : cycleGraph 6 ≃g cycleGraph 6 where
  toEquiv := Equiv.addRight c
  map_rel_iff' := by simp [cycleGraph_adj]

private def cycleSixNegIso : cycleGraph 6 ≃g cycleGraph 6 where
  toEquiv := Equiv.neg (Fin 6)
  map_rel_iff' {a b} := by
    simp only [Equiv.neg_apply, cycleGraph_adj, sub_neg_eq_add]
    rw [add_comm (-a) b, add_comm (-b) a, ← sub_eq_add_neg, ← sub_eq_add_neg, or_comm]

private lemma cycleGraphSix_edist_zero (k : Fin 6) :
    (cycleGraph 6).edist 0 k =
      if k = 0 then 0 else if k = 1 ∨ k = 5 then 1 else if k = 2 ∨ k = 4 then 2 else 3 := by
  have hadj : ∀ {u v : Fin 6}, (cycleGraph 6).Adj u v → (cycleGraph 6).edist u v = 1 :=
    fun h ↦ edist_eq_one_iff_adj.mpr h
  rcases k with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simpa using hadj (u := 0) (v := 1) (by decide)
  · simpa using (edist_eq_two_iff.mpr
      ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩ : (cycleGraph 6).edist 0 2 = 2)
  · have hle : (cycleGraph 6).edist 0 3 ≤ 3 := by
      have hw := (Walk.cons (by decide : (cycleGraph 6).Adj 0 1)
        (Walk.cons (by decide : (cycleGraph 6).Adj 1 2)
          (Walk.cons (by decide : (cycleGraph 6).Adj 2 3) .nil))).edist_le
      simpa [Walk.length] using hw
    have hgt : (2 : ℕ∞) < (cycleGraph 6).edist 0 3 :=
      two_lt_edist_iff.mpr ⟨by decide, by decide, Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        rw [mem_commonNeighbors] at hz; revert hz; fin_cases z <;> decide⟩
    have hge : (3 : ℕ∞) ≤ (cycleGraph 6).edist 0 3 := by
      cases hd : (cycleGraph 6).edist 0 3 with
      | top => simp
      | coe m => have hm : 2 < m := by exact_mod_cast (hd ▸ hgt)
                 exact_mod_cast (by omega : 3 ≤ m)
    simpa using le_antisymm hle hge
  · simpa using (edist_eq_two_iff.mpr
      ⟨by decide, by decide, ⟨5, by decide, by decide⟩⟩ : (cycleGraph 6).edist 0 4 = 2)
  · simpa using hadj (u := 0) (v := 5) (by decide)

private lemma cycleGraphSix_edist_eq (u v : Fin 6) :
    (cycleGraph 6).edist u v = (cycleGraph 6).edist 0 (v - u) := by
  simpa [cycleSixShiftIso, sub_eq_add_neg] using ((cycleSixShiftIso (-u)).edist_eq u v).symm

private lemma cycleGraphSix_ediam : (cycleGraph 6).ediam = 3 := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_)
    ((by simp [cycleGraphSix_edist_zero, -edist_cycleGraph] :
      (3 : ℕ∞) = (cycleGraph 6).edist 0 3) ▸ edist_le_ediam)
  rw [cycleGraphSix_edist_eq, cycleGraphSix_edist_zero]
  generalize (v - u : Fin 6) = k; fin_cases k <;> decide

private lemma cycleGraphSix_card_inter_congr (f : cycleGraph 6 ≃g cycleGraph 6)
    (u v : Fin 6) (i j : ℕ) :
    ((cycleGraph 6).distSphereFinset (f u) i ∩ (cycleGraph 6).distSphereFinset (f v) j).card =
      ((cycleGraph 6).distSphereFinset u i ∩ (cycleGraph 6).distSphereFinset v j).card := by
  rw [← f.distSphereFinset_map u i, ← f.distSphereFinset_map v j, ← Finset.map_inter,
    Finset.card_map]

private lemma cycleGraphSix_eq_or_neg (k : Fin 6) {d : ℕ} (hd : d ≤ 3)
    (hk : (cycleGraph 6).edist 0 k = d) : k = ⟨d, by omega⟩ ∨ -k = ⟨d, by omega⟩ := by
  rw [cycleGraphSix_edist_zero] at hk
  have hval : k.val = d ∨ (-k).val = d := by
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
      (revert hk; fin_cases k <;> decide)
  exact hval.imp Fin.ext Fin.ext

/-- Diameter-`3` positive witness: `cycleGraph 6` is distance-regular of diameter `3`. -/
theorem isDistanceRegularOfDiam_cycleGraph_six : (cycleGraph 6).IsDistanceRegularOfDiam 3 := by
  refine ⟨isDistanceRegularGraph_iff.mpr ⟨inferInstance, connected_cycleGraph_add_one,
    fun i j d ↦ ?_⟩, cycleGraphSix_ediam⟩
  by_cases hd : d ≤ 3
  · refine ⟨((cycleGraph 6).distSphereFinset 0 i ∩
      (cycleGraph 6).distSphereFinset ⟨d, by omega⟩ j).card, fun x y hxy ↦ ?_⟩
    have hshift := cycleGraphSix_card_inter_congr (cycleSixShiftIso (-x)) x y i j
    simp only [cycleSixShiftIso, RelIso.coe_fn_mk, Equiv.coe_addRight, add_neg_cancel,
      ← sub_eq_add_neg] at hshift
    rw [← hshift]
    have hd0 : (cycleGraph 6).edist 0 (y - x) = d := (cycleGraphSix_edist_eq x y).symm.trans hxy
    rcases cycleGraphSix_eq_or_neg (y - x) hd hd0 with h | h
    · rw [h]
    · simpa [cycleSixNegIso, h] using
        (cycleGraphSix_card_inter_congr cycleSixNegIso 0 (y - x) i j).symm
  · refine ⟨0, fun x y hxy ↦ ?_⟩
    have : d ≤ 3 := Nat.cast_le.mp (hxy ▸ le_trans edist_le_ediam cycleGraphSix_ediam.le); omega

/-- Diameter-`3` positive witness: `cycleGraph 6` is `2`-antipodal of diameter `3`. -/
theorem isAntipodalWith_cycleGraph_six : (cycleGraph 6).IsAntipodalWith 3 2 := by
  have hrel : ∀ u v : Fin 6, (cycleGraph 6).antipodalRelAt 3 u v ↔ v = u ∨ v = u + 3 := by
    intro u v; rw [antipodalRelAt_iff, cycleGraphSix_edist_eq]
    have hsplit : (cycleGraph 6).edist 0 (v - u) = (3 : ℕ) ↔ v - u = 3 := by
      rw [cycleGraphSix_edist_zero]; generalize (v - u : Fin 6) = k; fin_cases k <;> decide
    rw [hsplit, eq_comm, sub_eq_iff_eq_add']
  refine ⟨inferInstance, cycleGraphSix_ediam, by omega, ⟨fun _ ↦ Or.inl rfl, antipodalRelAt_symm,
    fun {x y z} hxy hyz ↦ by
      rw [hrel] at hxy hyz ⊢
      rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl <;> simp [add_assoc]⟩, fun x ↦ ?_⟩
  have hfib : (cycleGraph 6).antipodalFibre 3 x = {x, x + 3} := by
    ext y; rw [mem_antipodalFibre_iff, hrel]; simp
  rw [hfib, Finset.card_pair fun h ↦ by have := congrArg Fin.val h; omega]

/-- Negative witness on `Fin 3`: `pathGraph 3` is connected yet not distance-regular. -/
theorem not_isDistanceRegularGraph_pathGraph_three :
    ¬ (pathGraph 3).IsDistanceRegularGraph := by
  intro hdr
  obtain ⟨k, _, hreg, _⟩ := hdr.exists_isRegularOfDegree_and_card_commonNeighbors
  have h0 : (pathGraph 3).degree 0 = 1 := by rw [degree, neighborFinset_eq_filter]; decide
  have h1 : (pathGraph 3).degree 1 = 2 := by rw [degree, neighborFinset_eq_filter]; decide
  have h01 := (hreg.degree_eq 0).trans (hreg.degree_eq 1).symm; omega

/-- Negative witness on `Fin 3`: `pathGraph 3` is not `a`-antipodal of any diameter `d`. -/
theorem not_isAntipodalWith_pathGraph_three (d a : ℕ) : ¬ (pathGraph 3).IsAntipodalWith d a := by
  intro ha
  have h02 : (pathGraph 3).edist 0 2 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩
  have h1 : ∀ {u v : Fin 3}, (pathGraph 3).Adj u v → (pathGraph 3).edist u v ≤ 2 :=
    fun h ↦ le_trans (edist_eq_one_iff_adj.mpr h).le (by decide)
  have hed : (pathGraph 3).ediam = 2 := by
    refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) (h02 ▸ edist_le_ediam)
    fin_cases u <;> fin_cases v <;>
      first | (simp; done) | exact h02.le | (rw [edist_comm]; exact h02.le) | exact h1 (by decide)
  have hd : d = 2 := Nat.cast_injective (ha.ediam_eq.symm.trans hed); subst hd
  have hfib : (pathGraph 3).antipodalFibre 2 1 = {1} := by
    ext y; simp only [mem_antipodalFibre_iff, antipodalRelAt_iff, Finset.mem_singleton]
    fin_cases y
    · simp [edist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 1 0)]
    · simp
    · simp [edist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 1 2)]
  have hcard : a = 1 := by rw [← ha.card_antipodalFibre_eq 1, hfib, Finset.card_singleton]
  have h2le : 2 ≤ a := ha.two_le; omega

/-- Existence of a distance-regular graph on a finite `[Nontrivial]` vertex type. -/
theorem exists_isDistanceRegularGraph :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V),
      G.IsDistanceRegularGraph :=
  ⟨Bool, inferInstance, inferInstance, ⊤, isDistanceRegularGraph_top⟩

/-- Existence of a connected non-distance-regular graph on a finite `[Nontrivial]` type. -/
theorem exists_not_isDistanceRegularGraph :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V),
      G.Connected ∧ ¬ G.IsDistanceRegularGraph :=
  ⟨Fin 3, inferInstance, inferInstance, pathGraph 3, connected_pathGraph_add_one 2,
    not_isDistanceRegularGraph_pathGraph_three⟩

/-- Existence of a diameter-`3` antipodal distance-regular graph on a `[Nontrivial]` type. -/
theorem exists_isAntipodalWith_three :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V) (a : ℕ),
      G.IsDistanceRegularOfDiam 3 ∧ G.IsAntipodalWith 3 a :=
  ⟨Fin 6, inferInstance, inferInstance, cycleGraph 6, 2,
    isDistanceRegularOfDiam_cycleGraph_six, isAntipodalWith_cycleGraph_six⟩

/-- Existence of a connected finite `[Nontrivial]` graph that is not antipodal. -/
theorem exists_not_isAntipodalWith :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V),
      G.Connected ∧ ∀ d a : ℕ, ¬ G.IsAntipodalWith d a :=
  ⟨Fin 3, inferInstance, inferInstance, pathGraph 3, connected_pathGraph_add_one 2,
    not_isAntipodalWith_pathGraph_three⟩

end Witnesses

end SimpleGraph
