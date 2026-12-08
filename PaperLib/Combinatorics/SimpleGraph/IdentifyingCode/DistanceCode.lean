module

public import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Basic
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

/-!
# Radius-$t$ Identifying Codes, $t$-Identifiable Graphs, and $t$-Twins

Reusable foundations for radius-$t$ identifying codes, $t$-identifiable graphs, $t$-twins,
$t$-twin-free graphs, and the $t$-identifying code number on canonical `SimpleGraph` carriers:

1. **Radius-one metric ball bridge**: `SimpleGraph.metricBall_one_eq_closedNeighborSet`,
   identifying `G.metricBall x 1` with `G.closedNeighborSet x`, alongside evaluations on empty
   and complete graphs.
2. **Radius-$t$ identifying codes (`SimpleGraph.IsBallIdentifyingCode`)**: non-empty $t$-ball
   intersections distinguishing all pairs of distinct vertices, `_def` / `@[simp, grind =] _iff` /
   injective-code characterizations, subset monotonicity, `t = 0` and `t = 1` characterizations
   (bridging to `SimpleGraph.IsIdentifyingCode` and `SimpleGraph.IsDominatingSet`), isomorphism
   invariance, and the Karpovsky--Chakrabarty--Levitin cardinality lower bound
   `Fintype.card V + 1 ≤ 2 ^ S.card`.
3. **$t$-identifiability and $t$-twins (`SimpleGraph.IsBallIdentifiable`, `SimpleGraph.HasTTwins`,
   `SimpleGraph.IsTTwinFree`)**: full `_def` / `_iff` / negation / isomorphism APIs, `t = 1`
   closed-neighborhood twin characterizations (bridging to `SimpleGraph.IsClosedTwinFree`),
   universal characterizations `isBallIdentifyingCode_univ_iff`,
   `isBallIdentifiable_iff_isTTwinFree`, and `isBallIdentifiable_iff_not_hasTTwins` (valid for
   arbitrary possibly infinite or empty vertex types and all `t : ℕ`), and base cases (`t = 0`,
   subsingletons, `⊥`, and `⊤`).
4. **Radius-$t$ identifying code number (`SimpleGraph.ballIdentCodeNum`)**: infimum cardinality of
   finite $t$-identifying codes, existence of an optimal finite code under `IsBallIdentifiable`,
   upper and exponential lower bounds, `t = 0` and edgeless evaluations, and isomorphism invariance.
5. **Concrete witnesses**: positive and negative separation witnesses on `pathGraph 3`,
   `completeGraph (Fin 2)`, and `cycleGraph 4`.

## Main declarations

* `SimpleGraph.metricBall_one_eq_closedNeighborSet`
* `SimpleGraph.IsBallIdentifyingCode`, `SimpleGraph.isBallIdentifyingCode_iff_injective`,
  `SimpleGraph.isBallIdentifyingCode_one_iff`,
  `SimpleGraph.isBallIdentifyingCode_one_iff_isIdentifyingCode`,
  `SimpleGraph.Iso.isBallIdentifyingCode_image_iff`,
  `SimpleGraph.IsBallIdentifyingCode.card_add_one_le_two_pow`
* `SimpleGraph.IsBallIdentifiable`, `SimpleGraph.Iso.isBallIdentifiable_iff`,
  `SimpleGraph.isBallIdentifiable_one_iff_isClosedTwinFree`
* `SimpleGraph.HasTTwins`, `SimpleGraph.IsTTwinFree`, `SimpleGraph.hasTTwins_iff_not_isTTwinFree`,
  `SimpleGraph.isTTwinFree_iff_not_hasTTwins`, `SimpleGraph.Iso.hasTTwins_iff`,
  `SimpleGraph.Iso.isTTwinFree_iff`, `SimpleGraph.hasTTwins_one_iff_closedNeighborSet`,
  `SimpleGraph.isTTwinFree_one_iff_closedNeighborSet`,
  `SimpleGraph.isTTwinFree_one_iff_isClosedTwinFree`
* `SimpleGraph.isBallIdentifyingCode_univ_iff`, `SimpleGraph.isBallIdentifiable_iff_isTTwinFree`,
  `SimpleGraph.isBallIdentifiable_iff_not_hasTTwins`, `SimpleGraph.isTTwinFree_zero`,
  `SimpleGraph.isBallIdentifiable_zero`
* `SimpleGraph.ballIdentCodeNum`,
  `SimpleGraph.exists_isBallIdentifyingCode_card_eq_ballIdentCodeNum`,
  `SimpleGraph.ballIdentCodeNum_le_of_isBallIdentifyingCode`,
  `SimpleGraph.ballIdentCodeNum_le_card`, `SimpleGraph.Iso.ballIdentCodeNum_eq`,
  `SimpleGraph.card_add_one_le_two_pow_ballIdentCodeNum`
* `SimpleGraph.isBallIdentifyingCode_pathGraph_three`,
  `SimpleGraph.isBallIdentifiable_pathGraph_three`,
  `SimpleGraph.not_isBallIdentifyingCode_pathGraph_three_zero_one`,
  `SimpleGraph.ballIdentCodeNum_pathGraph_three_one`,
  `SimpleGraph.not_isBallIdentifiable_pathGraph_three_two`,
  `SimpleGraph.hasTTwins_completeGraph_fin_two`,
  `SimpleGraph.not_isBallIdentifiable_completeGraph_fin_two`,
  `SimpleGraph.isBallIdentifyingCode_cycleGraph_four_one`,
  `SimpleGraph.isBallIdentifiable_cycleGraph_four_one`,
  `SimpleGraph.ballIdentCodeNum_cycleGraph_four_one`,
  `SimpleGraph.not_isBallIdentifiable_cycleGraph_four_two`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Radius-One Metric Balls -/

section MetricBallBridge

variable {V W : Type*}

/-- The closed metric ball of radius `1` around `x` coincides with `G.closedNeighborSet x`. -/
@[simp]
theorem metricBall_one_eq_closedNeighborSet (G : SimpleGraph V) (x : V) :
    G.metricBall x 1 = G.closedNeighborSet x := by
  ext y
  rw [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq, mem_closedNeighborSet,
    or_comm, eq_comm]

/-- In the edgeless graph `⊥`, every closed metric ball is a singleton. -/
theorem metricBall_bot (x : V) (t : ℕ) : (⊥ : SimpleGraph V).metricBall x t = {x} := by
  ext y
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [mem_metricBall_iff, edist_bot_of_ne (Ne.symm hyx), hyx]

/-- In the complete graph `⊤`, every closed metric ball of positive radius is `Set.univ`. -/
theorem metricBall_top_of_pos (x : V) {t : ℕ} (ht : 0 < t) :
    (⊤ : SimpleGraph V).metricBall x t = Set.univ := by
  ext y
  simp only [mem_metricBall_iff, Set.mem_univ, iff_true]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [edist_top_of_ne hxy]
    exact_mod_cast ht

/-- Graph isomorphisms preserve equality of closed metric balls. -/
theorem Iso.metricBall_eq_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x y : V) (t : ℕ) :
    H.metricBall (e x) t = H.metricBall (e y) t ↔ G.metricBall x t = G.metricBall y t := by
  rw [← e.image_metricBall x t, ← e.image_metricBall y t]
  exact Set.image_eq_image e.injective

end MetricBallBridge

/-! ### 2. Radius-$t$ Identifying Codes -/

section BallIdentifyingCode

variable {V W : Type*}

/-- A vertex subset `S : Set V` is a **radius-$t$ identifying code** (or **$t$-identifying code**)
of `G` if every closed $t$-ball meets `S` and distinct vertices have distinct intersections
`G.metricBall x t ∩ S`. -/
def IsBallIdentifyingCode (G : SimpleGraph V) (t : ℕ) (S : Set V) : Prop :=
  (∀ x : V, (G.metricBall x t ∩ S).Nonempty) ∧
    ∀ x y : V, x ≠ y → G.metricBall x t ∩ S ≠ G.metricBall y t ∩ S

/-- Definitional expansion of `SimpleGraph.IsBallIdentifyingCode`. -/
lemma isBallIdentifyingCode_def (G : SimpleGraph V) (t : ℕ) (S : Set V) :
    G.IsBallIdentifyingCode t S =
      ((∀ x : V, (G.metricBall x t ∩ S).Nonempty) ∧
        ∀ x y : V, x ≠ y → G.metricBall x t ∩ S ≠ G.metricBall y t ∩ S) := rfl

/-- Logical characterization of `SimpleGraph.IsBallIdentifyingCode`. -/
@[simp, grind =]
lemma isBallIdentifyingCode_iff (G : SimpleGraph V) (t : ℕ) (S : Set V) :
    G.IsBallIdentifyingCode t S ↔
      (∀ x : V, (G.metricBall x t ∩ S).Nonempty) ∧
        ∀ x y : V, x ≠ y → G.metricBall x t ∩ S ≠ G.metricBall y t ∩ S := Iff.rfl

/-- Characterization of radius-$t$ identifying codes via injectivity of
`x ↦ G.metricBall x t ∩ S`. -/
theorem isBallIdentifyingCode_iff_injective (G : SimpleGraph V) (t : ℕ) (S : Set V) :
    G.IsBallIdentifyingCode t S ↔
      (∀ x : V, (G.metricBall x t ∩ S).Nonempty) ∧
        Function.Injective fun x : V ↦ G.metricBall x t ∩ S := by
  simp only [isBallIdentifyingCode_iff, Function.Injective]
  refine and_congr_right fun _ ↦ ⟨fun h x y heq ↦ ?_, fun h x y hne heq ↦ hne (h heq)⟩
  by_contra hne
  exact h x y hne heq

/-- Every vertex has a nonempty intersection of its closed $t$-ball with a radius-$t$ identifying
code. -/
theorem IsBallIdentifyingCode.nonempty_inter {G : SimpleGraph V} {t : ℕ} {S : Set V}
    (hS : G.IsBallIdentifyingCode t S) (x : V) : (G.metricBall x t ∩ S).Nonempty := hS.1 x

/-- The identifying-set map `x ↦ G.metricBall x t ∩ S` is injective for any radius-$t$
identifying code `S`. -/
theorem IsBallIdentifyingCode.injective {G : SimpleGraph V} {t : ℕ} {S : Set V}
    (hS : G.IsBallIdentifyingCode t S) : Function.Injective fun x : V ↦ G.metricBall x t ∩ S :=
  (G.isBallIdentifyingCode_iff_injective t S).mp hS |>.2

/-- Any superset of a radius-$t$ identifying code is again a radius-$t$ identifying code. -/
theorem IsBallIdentifyingCode.mono {G : SimpleGraph V} {t : ℕ} {S T : Set V}
    (hS : G.IsBallIdentifyingCode t S) (hST : S ⊆ T) : G.IsBallIdentifyingCode t T := by
  refine ⟨fun x ↦ (hS.1 x).mono (Set.inter_subset_inter_right _ hST), fun x y hne heq ↦ ?_⟩
  apply hS.2 x y hne
  have hTS : T ∩ S = S := Set.inter_eq_right.mpr hST
  calc G.metricBall x t ∩ S
      = (G.metricBall x t ∩ T) ∩ S := by rw [Set.inter_assoc, hTS]
    _ = (G.metricBall y t ∩ T) ∩ S := by rw [heq]
    _ = G.metricBall y t ∩ S := by rw [Set.inter_assoc, hTS]

/-- The empty set is a radius-$t$ identifying code if and only if the vertex type is empty. -/
theorem isBallIdentifyingCode_empty_iff (G : SimpleGraph V) (t : ℕ) :
    G.IsBallIdentifyingCode t ∅ ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩⟩
  obtain ⟨v, hv⟩ := h.1 x
  simp at hv

/-- A set `S` is a radius-$0$ identifying code of `G` if and only if `S = Set.univ`. -/
theorem isBallIdentifyingCode_zero_iff (G : SimpleGraph V) (S : Set V) :
    G.IsBallIdentifyingCode 0 S ↔ S = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun x ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := h.1 x
    simp only [metricBall_zero, Set.mem_inter_iff, Set.mem_singleton_iff] at hy
    exact hy.1 ▸ hy.2
  · rintro rfl
    refine ⟨fun x ↦ ⟨x, by simp⟩, fun x y hne ↦ ?_⟩
    simp [Set.singleton_eq_singleton_iff, hne]

private lemma isDominatingSet_iff_forall_closedNeighborSet_inter_nonempty
    (G : SimpleGraph V) (S : Set V) :
    G.IsDominatingSet S ↔ ∀ x : V, (G.closedNeighborSet x ∩ S).Nonempty := by
  rw [isDominatingSet_iff]
  refine ⟨fun h x ↦ ?_, fun h u ↦ ?_⟩
  · rcases h x with hx | ⟨v, hv, hadj⟩
    · exact ⟨x, G.self_mem_closedNeighborSet x, hx⟩
    · exact ⟨v, (G.mem_closedNeighborSet x v).mpr (Or.inr hadj), hv⟩
  · obtain ⟨v, hvN, hvS⟩ := h u
    rcases (G.mem_closedNeighborSet u v).mp hvN with rfl | hadj
    · exact Or.inl hvS
    · exact Or.inr ⟨v, hvS, hadj⟩

/-- A set `S` is a radius-$1$ identifying code of `G` if and only if `S` is a dominating set of `G`
such that distinct vertices have distinct intersections `G.closedNeighborSet x ∩ S`. -/
theorem isBallIdentifyingCode_one_iff (G : SimpleGraph V) (S : Set V) :
    G.IsBallIdentifyingCode 1 S ↔
      G.IsDominatingSet S ∧
        ∀ x y : V, x ≠ y → G.closedNeighborSet x ∩ S ≠ G.closedNeighborSet y ∩ S := by
  rw [isBallIdentifyingCode_iff, isDominatingSet_iff_forall_closedNeighborSet_inter_nonempty]
  simp only [metricBall_one_eq_closedNeighborSet]

/-- Radius-$1$ identifying codes coincide with `SimpleGraph.IsIdentifyingCode`. -/
theorem isBallIdentifyingCode_one_iff_isIdentifyingCode (G : SimpleGraph V) (S : Set V) :
    G.IsBallIdentifyingCode 1 S ↔ G.IsIdentifyingCode S := by
  rw [isBallIdentifyingCode_iff, isIdentifyingCode_iff]
  simp only [metricBall_one_eq_closedNeighborSet, identifyingSet_def, Function.Injective]
  refine and_congr_right fun _ ↦ ⟨fun h x y heq ↦ ?_, fun h x y hne heq ↦ hne (h heq)⟩
  by_contra hne
  exact h x y hne heq

/-- Every radius-$1$ identifying code of `G` is a dominating set of `G`. -/
theorem IsBallIdentifyingCode.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsBallIdentifyingCode 1 S) : G.IsDominatingSet S :=
  (G.isBallIdentifyingCode_one_iff S).mp hS |>.1

/-- Graph isomorphisms preserve and reflect radius-$t$ identifying codes. -/
theorem Iso.isBallIdentifyingCode_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℕ) (S : Set V) :
    H.IsBallIdentifyingCode t (e '' S) ↔ G.IsBallIdentifyingCode t S := by
  have hinter : ∀ x : V, H.metricBall (e x) t ∩ (e '' S) = e '' (G.metricBall x t ∩ S) :=
    fun x ↦ by rw [← e.image_metricBall x t, Set.image_inter e.injective]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun x y hne heq ↦ ?_⟩, fun h ↦ ⟨fun w ↦ ?_, fun u v hne heq ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := h.1 (e x)
    rw [hinter x] at hw
    obtain ⟨v, hv, _⟩ := hw
    exact ⟨v, hv⟩
  · apply h.2 (e x) (e y) (e.injective.ne hne)
    rw [hinter x, hinter y, heq]
  · obtain ⟨x, rfl⟩ := e.surjective w
    obtain ⟨v, hv⟩ := h.1 x
    rw [hinter x]
    exact ⟨e v, Set.mem_image_of_mem e hv⟩
  · obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    apply h.2 x y (fun hxy ↦ hne (congrArg e hxy))
    rw [hinter x, hinter y] at heq
    exact Set.image_eq_image e.injective |>.mp heq

/-- **Karpovsky--Chakrabarty--Levitin lower bound**: any finite radius-$t$ identifying code `S` in
a finite graph on `V` satisfies `Fintype.card V + 1 ≤ 2 ^ S.card`. -/
theorem IsBallIdentifyingCode.card_add_one_le_two_pow [Fintype V] {G : SimpleGraph V} {t : ℕ}
    {S : Finset V} (hS : G.IsBallIdentifyingCode t (S : Set V)) :
    Fintype.card V + 1 ≤ 2 ^ S.card := by
  classical
  let code : V → Finset V := fun x ↦ S.filter fun v ↦ v ∈ G.metricBall x t
  have hcode_coe : ∀ x : V, (code x : Set V) = G.metricBall x t ∩ (S : Set V) := fun x ↦ by
    ext v
    simp [code, and_comm]
  have hmaps : ∀ x ∈ (Finset.univ : Finset V), code x ∈ S.powerset.erase ∅ := by
    intro x _
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.filter_subset _ S)⟩
    obtain ⟨v, hv⟩ := hS.1 x
    exact Finset.nonempty_iff_ne_empty.mp ⟨v, Finset.mem_coe.mp (hcode_coe x ▸ hv)⟩
  have hinj : Set.InjOn code (Finset.univ : Finset V) := by
    intro x _ y _ hxy
    apply hS.injective
    dsimp only
    rw [← hcode_coe x, ← hcode_coe y, hxy]
  have hle := Finset.card_le_card_of_injOn code hmaps hinj
  have herase : (S.powerset.erase ∅).card + 1 = 2 ^ S.card := by
    rw [Finset.card_erase_add_one (Finset.empty_mem_powerset S), Finset.card_powerset]
  rw [Finset.card_univ] at hle
  omega

end BallIdentifyingCode

/-! ### 3. $t$-Identifiable Graphs and $t$-Twins -/

section BallIdentifiableAndTwins

variable {V W : Type*}

/-- A graph `G` is **radius-$t$ identifiable** (or **$t$-identifiable**) if it admits a
radius-$t$ identifying code. -/
def IsBallIdentifiable (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ S : Set V, G.IsBallIdentifyingCode t S

/-- Definitional expansion of `SimpleGraph.IsBallIdentifiable`. -/
lemma isBallIdentifiable_def (G : SimpleGraph V) (t : ℕ) :
    G.IsBallIdentifiable t = ∃ S : Set V, G.IsBallIdentifyingCode t S := rfl

/-- Logical characterization of `SimpleGraph.IsBallIdentifiable`. -/
@[simp, grind =]
lemma isBallIdentifiable_iff (G : SimpleGraph V) (t : ℕ) :
    G.IsBallIdentifiable t ↔ ∃ S : Set V, G.IsBallIdentifyingCode t S := Iff.rfl

/-- Graph isomorphisms preserve and reflect radius-$t$ identifiability. -/
theorem Iso.isBallIdentifiable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    G.IsBallIdentifiable t ↔ H.IsBallIdentifiable t := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨e '' S, (e.isBallIdentifyingCode_image_iff t S).mpr hS⟩,
    fun ⟨T, hT⟩ ↦ ⟨e.symm '' T, (e.symm.isBallIdentifyingCode_image_iff t T).mpr hT⟩⟩

/-- Radius-$1$ identifiability is equivalent to existence of a `SimpleGraph.IsIdentifyingCode`. -/
theorem isBallIdentifiable_one_iff_exists_isIdentifyingCode (G : SimpleGraph V) :
    G.IsBallIdentifiable 1 ↔ ∃ S : Set V, G.IsIdentifyingCode S := by
  simp only [isBallIdentifiable_iff, isBallIdentifyingCode_one_iff_isIdentifyingCode]

/-- Radius-$1$ identifiability is equivalent to `SimpleGraph.IsClosedTwinFree`. -/
theorem isBallIdentifiable_one_iff_isClosedTwinFree (G : SimpleGraph V) :
    G.IsBallIdentifiable 1 ↔ G.IsClosedTwinFree :=
  (G.isBallIdentifiable_one_iff_exists_isIdentifyingCode).trans
    G.exists_isIdentifyingCode_iff_isClosedTwinFree

/-- A graph `G` **has $t$-twins** if there exist two distinct vertices with identical closed
$t$-metric balls. -/
def HasTTwins (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ x y : V, x ≠ y ∧ G.metricBall x t = G.metricBall y t

/-- Definitional expansion of `SimpleGraph.HasTTwins`. -/
lemma hasTTwins_def (G : SimpleGraph V) (t : ℕ) :
    G.HasTTwins t = ∃ x y : V, x ≠ y ∧ G.metricBall x t = G.metricBall y t := rfl

/-- Logical characterization of `SimpleGraph.HasTTwins`. -/
@[simp, grind =]
lemma hasTTwins_iff (G : SimpleGraph V) (t : ℕ) :
    G.HasTTwins t ↔ ∃ x y : V, x ≠ y ∧ G.metricBall x t = G.metricBall y t := Iff.rfl

/-- A graph `G` is **$t$-twin-free** if equal closed $t$-metric balls force vertex equality. -/
def IsTTwinFree (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ ⦃x y : V⦄, G.metricBall x t = G.metricBall y t → x = y

/-- Definitional expansion of `SimpleGraph.IsTTwinFree`. -/
lemma isTTwinFree_def (G : SimpleGraph V) (t : ℕ) :
    G.IsTTwinFree t = ∀ ⦃x y : V⦄, G.metricBall x t = G.metricBall y t → x = y := rfl

/-- Logical characterization of `SimpleGraph.IsTTwinFree`. -/
@[simp, grind =]
lemma isTTwinFree_iff (G : SimpleGraph V) (t : ℕ) :
    G.IsTTwinFree t ↔ ∀ ⦃x y : V⦄, G.metricBall x t = G.metricBall y t → x = y := Iff.rfl

/-- Having $t$-twins is the negation of being $t$-twin-free. -/
theorem hasTTwins_iff_not_isTTwinFree (G : SimpleGraph V) (t : ℕ) :
    G.HasTTwins t ↔ ¬ G.IsTTwinFree t := by
  rw [hasTTwins_iff, isTTwinFree_iff]
  push Not
  exact ⟨fun ⟨x, y, hne, heq⟩ ↦ ⟨x, y, heq, hne⟩, fun ⟨x, y, heq, hne⟩ ↦ ⟨x, y, hne, heq⟩⟩

/-- Being $t$-twin-free is the negation of having $t$-twins. -/
theorem isTTwinFree_iff_not_hasTTwins (G : SimpleGraph V) (t : ℕ) :
    G.IsTTwinFree t ↔ ¬ G.HasTTwins t := by
  rw [hasTTwins_iff_not_isTTwinFree, not_not]

/-- Graph isomorphisms preserve and reflect $t$-twin-freeness. -/
theorem Iso.isTTwinFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    G.IsTTwinFree t ↔ H.IsTTwinFree t := by
  refine ⟨fun hG u v huv ↦ ?_, fun hH x y hxy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    exact congrArg e (hG ((e.metricBall_eq_iff x y t).mp huv))
  · exact e.injective (hH ((e.metricBall_eq_iff x y t).mpr hxy))

/-- Graph isomorphisms preserve and reflect having $t$-twins. -/
theorem Iso.hasTTwins_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    G.HasTTwins t ↔ H.HasTTwins t := by
  rw [hasTTwins_iff_not_isTTwinFree, hasTTwins_iff_not_isTTwinFree, e.isTTwinFree_iff]

/-- A graph has $1$-twins if and only if two distinct vertices share the same closed
neighborhood. -/
theorem hasTTwins_one_iff_closedNeighborSet (G : SimpleGraph V) :
    G.HasTTwins 1 ↔ ∃ x y : V, x ≠ y ∧ G.closedNeighborSet x = G.closedNeighborSet y := by
  simp only [hasTTwins_iff, metricBall_one_eq_closedNeighborSet]

/-- A graph is $1$-twin-free if and only if equal closed neighborhoods force vertex equality. -/
theorem isTTwinFree_one_iff_closedNeighborSet (G : SimpleGraph V) :
    G.IsTTwinFree 1 ↔ ∀ ⦃x y : V⦄, G.closedNeighborSet x = G.closedNeighborSet y → x = y := by
  simp only [isTTwinFree_iff, metricBall_one_eq_closedNeighborSet]

/-- Being $1$-twin-free coincides with `SimpleGraph.IsClosedTwinFree`. -/
theorem isTTwinFree_one_iff_isClosedTwinFree (G : SimpleGraph V) :
    G.IsTTwinFree 1 ↔ G.IsClosedTwinFree :=
  G.isTTwinFree_one_iff_closedNeighborSet

/-- Two distinct vertices with equal closed neighborhoods (true twins) are adjacent. -/
theorem adj_of_ne_of_closedNeighborSet_eq {G : SimpleGraph V} {x y : V} (hne : x ≠ y)
    (heq : G.closedNeighborSet x = G.closedNeighborSet y) : G.Adj x y := by
  have hx : x ∈ G.closedNeighborSet y := heq ▸ G.self_mem_closedNeighborSet x
  rcases (G.mem_closedNeighborSet y x).mp hx with rfl | hadj
  · exact absurd rfl hne
  · exact hadj.symm

/-- The full vertex set `Set.univ` is a radius-$t$ identifying code of `G` if and only if `G` is
$t$-twin-free. -/
theorem isBallIdentifyingCode_univ_iff (G : SimpleGraph V) (t : ℕ) :
    G.IsBallIdentifyingCode t Set.univ ↔ G.IsTTwinFree t := by
  simp only [isBallIdentifyingCode_iff, Set.inter_univ, isTTwinFree_iff]
  refine ⟨fun ⟨_, hsep⟩ x y heq ↦ ?_, fun htf ↦ ⟨fun x ↦ ⟨x, G.self_mem_metricBall x t⟩, ?_⟩⟩
  · by_contra hne
    exact hsep x y hne heq
  · exact fun x y hne heq ↦ hne (htf heq)

/-- Every radius-$t$ identifying code forces `G` to be $t$-twin-free. -/
theorem IsBallIdentifyingCode.isTTwinFree {G : SimpleGraph V} {t : ℕ} {S : Set V}
    (hS : G.IsBallIdentifyingCode t S) : G.IsTTwinFree t :=
  (G.isBallIdentifyingCode_univ_iff t).mp (hS.mono (Set.subset_univ S))

/-- A graph `G` is radius-$t$ identifiable if and only if it is $t$-twin-free. Works on arbitrary
(possibly infinite or empty) vertex types and all `t : ℕ`. -/
theorem isBallIdentifiable_iff_isTTwinFree (G : SimpleGraph V) (t : ℕ) :
    G.IsBallIdentifiable t ↔ G.IsTTwinFree t :=
  ⟨fun ⟨_, hS⟩ ↦ hS.isTTwinFree,
    fun htf ↦ ⟨Set.univ, (G.isBallIdentifyingCode_univ_iff t).mpr htf⟩⟩

/-- A graph `G` is radius-$t$ identifiable if and only if it has no $t$-twins. Works on arbitrary
(possibly infinite or empty) vertex types and all `t : ℕ`. -/
theorem isBallIdentifiable_iff_not_hasTTwins (G : SimpleGraph V) (t : ℕ) :
    G.IsBallIdentifiable t ↔ ¬ G.HasTTwins t := by
  rw [isBallIdentifiable_iff_isTTwinFree, isTTwinFree_iff_not_hasTTwins]

/-- Every graph is $0$-twin-free. -/
theorem isTTwinFree_zero (G : SimpleGraph V) : G.IsTTwinFree 0 := by
  intro x y heq
  simpa [metricBall_zero] using heq

/-- Every graph is radius-$0$ identifiable. -/
theorem isBallIdentifiable_zero (G : SimpleGraph V) : G.IsBallIdentifiable 0 :=
  (G.isBallIdentifiable_iff_isTTwinFree 0).mpr G.isTTwinFree_zero

/-- Every graph on a subsingleton vertex type is $t$-twin-free for every `t : ℕ`. -/
theorem isTTwinFree_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (t : ℕ) :
    G.IsTTwinFree t := fun _ _ _ ↦ Subsingleton.elim _ _

/-- Every graph on a subsingleton vertex type is radius-$t$ identifiable for every `t : ℕ`. -/
theorem isBallIdentifiable_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (t : ℕ) :
    G.IsBallIdentifiable t :=
  (G.isBallIdentifiable_iff_isTTwinFree t).mpr (G.isTTwinFree_of_subsingleton t)

/-- Every edgeless graph `⊥` is $t$-twin-free for every `t : ℕ`. -/
theorem isTTwinFree_bot (V : Type*) (t : ℕ) : (⊥ : SimpleGraph V).IsTTwinFree t := by
  intro x y heq
  simpa [metricBall_bot] using heq

/-- Every edgeless graph `⊥` is radius-$t$ identifiable for every `t : ℕ`. -/
theorem isBallIdentifiable_bot (V : Type*) (t : ℕ) : (⊥ : SimpleGraph V).IsBallIdentifiable t :=
  ((⊥ : SimpleGraph V).isBallIdentifiable_iff_isTTwinFree t).mpr (isTTwinFree_bot V t)

/-- Any complete graph on a nontrivial vertex type has $t$-twins for every `t > 0`. -/
theorem hasTTwins_top_of_nontrivial [Nontrivial V] {t : ℕ} (ht : 0 < t) :
    (⊤ : SimpleGraph V).HasTTwins t := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  exact ⟨x, y, hxy, by rw [metricBall_top_of_pos x ht, metricBall_top_of_pos y ht]⟩

/-- No complete graph on a nontrivial vertex type is radius-$t$ identifiable for any `t > 0`. -/
theorem not_isBallIdentifiable_top_of_nontrivial [Nontrivial V] {t : ℕ} (ht : 0 < t) :
    ¬ (⊤ : SimpleGraph V).IsBallIdentifiable t :=
  ((⊤ : SimpleGraph V).isBallIdentifiable_iff_not_hasTTwins t).not_left.mpr
    (hasTTwins_top_of_nontrivial ht)

end BallIdentifiableAndTwins

/-! ### 4. Radius-$t$ Identifying Code Number -/

section BallIdentCodeNum

variable {V W : Type*}

/-- The **radius-$t$ identifying code number** of a graph `G`: the minimum cardinality of a finite
radius-$t$ identifying code in `G` (taking the `ℕ` infimum `0` when no such finite code exists). -/
noncomputable def ballIdentCodeNum (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset V, G.IsBallIdentifyingCode t (S : Set V) ∧ S.card = k}

/-- Definitional expansion of `SimpleGraph.ballIdentCodeNum`. -/
lemma ballIdentCodeNum_def (G : SimpleGraph V) (t : ℕ) :
    G.ballIdentCodeNum t =
      sInf {k | ∃ S : Finset V, G.IsBallIdentifyingCode t (S : Set V) ∧ S.card = k} := rfl

/-- When `G` is not radius-$t$ identifiable, its `ℕ`-valued `ballIdentCodeNum` equals `0`. -/
theorem ballIdentCodeNum_eq_zero_of_not_isBallIdentifiable {G : SimpleGraph V} {t : ℕ}
    (h : ¬ G.IsBallIdentifiable t) : G.ballIdentCodeNum t = 0 := by
  rw [ballIdentCodeNum_def]
  have hempty :
      {k | ∃ S : Finset V, G.IsBallIdentifyingCode t (S : Set V) ∧ S.card = k} = ∅ := by
    ext k
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨S, hS, -⟩
    exact h ⟨(S : Set V), hS⟩
  rw [hempty, Nat.sInf_empty]

/-- Every finite radius-$t$ identifiable graph admits a finite radius-$t$ identifying code of
cardinality `G.ballIdentCodeNum t`. -/
theorem exists_isBallIdentifyingCode_card_eq_ballIdentCodeNum [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : G.IsBallIdentifiable t) :
    ∃ S : Finset V, G.IsBallIdentifyingCode t (S : Set V) ∧ S.card = G.ballIdentCodeNum t := by
  have := Fintype.ofFinite V
  have huniv : G.IsBallIdentifyingCode t ((Finset.univ : Finset V) : Set V) := by
    rw [Finset.coe_univ, isBallIdentifyingCode_univ_iff]
    exact (G.isBallIdentifiable_iff_isTTwinFree t).mp h
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsBallIdentifyingCode t (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, huniv, Finset.card_univ⟩

/-- Any finite radius-$t$ identifying code `S` yields `G.ballIdentCodeNum t ≤ S.card`. -/
theorem ballIdentCodeNum_le_of_isBallIdentifyingCode {G : SimpleGraph V} {t : ℕ}
    {S : Finset V} (hS : G.IsBallIdentifyingCode t (S : Set V)) :
    G.ballIdentCodeNum t ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- The radius-$t$ identifying code number is always at most `Fintype.card V`. -/
theorem ballIdentCodeNum_le_card [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    G.ballIdentCodeNum t ≤ Fintype.card V := by
  by_cases h : G.IsBallIdentifiable t
  · have huniv : G.IsBallIdentifyingCode t ((Finset.univ : Finset V) : Set V) := by
      rw [Finset.coe_univ, isBallIdentifyingCode_univ_iff]
      exact (G.isBallIdentifiable_iff_isTTwinFree t).mp h
    exact (G.ballIdentCodeNum_le_of_isBallIdentifyingCode huniv).trans_eq Finset.card_univ
  · rw [ballIdentCodeNum_eq_zero_of_not_isBallIdentifiable h]
    exact Nat.zero_le _

/-- Graph isomorphisms preserve the radius-$t$ identifying code number. -/
theorem Iso.ballIdentCodeNum_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℕ) : G.ballIdentCodeNum t = H.ballIdentCodeNum t := by
  rw [ballIdentCodeNum_def, ballIdentCodeNum_def]
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    simpa [Finset.coe_map] using (e.isBallIdentifyingCode_image_iff t (S : Set V)).mpr hS
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    simpa [Finset.coe_map] using (e.symm.isBallIdentifyingCode_image_iff t (T : Set W)).mpr hT

/-- Exponential lower bound on the radius-$t$ identifying code number of any finite radius-$t$
identifiable graph: `Fintype.card V + 1 ≤ 2 ^ G.ballIdentCodeNum t`. -/
theorem card_add_one_le_two_pow_ballIdentCodeNum [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (h : G.IsBallIdentifiable t) : Fintype.card V + 1 ≤ 2 ^ G.ballIdentCodeNum t := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isBallIdentifyingCode_card_eq_ballIdentCodeNum h
  exact hcard ▸ hS.card_add_one_le_two_pow

/-- Every nonempty finite radius-$t$ identifiable graph has `1 ≤ G.ballIdentCodeNum t`. -/
theorem one_le_ballIdentCodeNum_of_nonempty [Finite V] [Nonempty V] {G : SimpleGraph V} {t : ℕ}
    (h : G.IsBallIdentifiable t) : 1 ≤ G.ballIdentCodeNum t := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isBallIdentifyingCode_card_eq_ballIdentCodeNum h
  rw [← hcard]
  exact Nat.pos_of_ne_zero fun hc ↦ by
    have h0 : S = ∅ := Finset.card_eq_zero.mp hc
    rw [h0, Finset.coe_empty, isBallIdentifyingCode_empty_iff] at hS
    exact not_isEmpty_of_nonempty V hS

/-- Every nontrivial finite radius-$t$ identifiable graph has `2 ≤ G.ballIdentCodeNum t`. -/
theorem two_le_ballIdentCodeNum_of_nontrivial [Finite V] [Nontrivial V] {G : SimpleGraph V} {t : ℕ}
    (h : G.IsBallIdentifiable t) : 2 ≤ G.ballIdentCodeNum t := by
  have := Fintype.ofFinite V
  have hpow := G.card_add_one_le_two_pow_ballIdentCodeNum h
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  by_contra hlt
  have hle : G.ballIdentCodeNum t ≤ 1 := by omega
  have h2 : 2 ^ G.ballIdentCodeNum t ≤ 2 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hle
  omega

/-- At radius `0`, the identifying code number of every finite graph equals `Fintype.card V`. -/
theorem ballIdentCodeNum_zero [Fintype V] (G : SimpleGraph V) :
    G.ballIdentCodeNum 0 = Fintype.card V := by
  refine le_antisymm (G.ballIdentCodeNum_le_card 0) ?_
  obtain ⟨S, hS, hcard⟩ :=
    G.exists_isBallIdentifyingCode_card_eq_ballIdentCodeNum G.isBallIdentifiable_zero
  have huniv : (S : Set V) = Set.univ := (G.isBallIdentifyingCode_zero_iff (S : Set V)).mp hS
  rw [← Finset.coe_univ, Finset.coe_inj] at huniv
  rw [← hcard, huniv, Finset.card_univ]

/-- On an empty vertex type, the radius-$t$ identifying code number equals `0`. -/
theorem ballIdentCodeNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (t : ℕ) :
    G.ballIdentCodeNum t = 0 :=
  Nat.eq_zero_of_le_zero <|
    (G.ballIdentCodeNum_le_of_isBallIdentifyingCode (S := (∅ : Finset V))
      ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩).trans_eq Finset.card_empty

/-- In the edgeless graph `⊥`, the radius-$t$ identifying code number equals `Fintype.card V` for
every `t : ℕ`. -/
theorem ballIdentCodeNum_bot [Fintype V] (t : ℕ) :
    (⊥ : SimpleGraph V).ballIdentCodeNum t = Fintype.card V := by
  refine le_antisymm ((⊥ : SimpleGraph V).ballIdentCodeNum_le_card t) ?_
  obtain ⟨S, hS, hcard⟩ :=
    (⊥ : SimpleGraph V).exists_isBallIdentifyingCode_card_eq_ballIdentCodeNum
      (isBallIdentifiable_bot V t)
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨y, hy⟩ := hS.1 x
    rw [metricBall_bot] at hy
    rcases hy with ⟨hy1, hy2⟩
    rw [Set.mem_singleton_iff.mp hy1] at hy2
    exact Finset.mem_coe.mp hy2
  rw [← hcard, huniv, Finset.card_univ]

end BallIdentCodeNum

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma ne_of_mem_inter {V : Type*} {G : SimpleGraph V} {x y k : V} {S : Set V}
    (hx : k = x ∨ G.Adj x k) (hy : ¬ (k = y ∨ G.Adj y k)) (hk : k ∈ S) :
    G.closedNeighborSet x ∩ S ≠ G.closedNeighborSet y ∩ S := by
  intro heq
  have hmem := Set.ext_iff.mp heq k
  rw [Set.mem_inter_iff, Set.mem_inter_iff, mem_closedNeighborSet, mem_closedNeighborSet] at hmem
  exact hy (hmem.mp ⟨hx, hk⟩).1

/-- Positive nontrivial witness: `{0, 2}` is a radius-$1$ identifying code of `pathGraph 3`. -/
theorem isBallIdentifyingCode_pathGraph_three :
    (pathGraph 3).IsBallIdentifyingCode 1 ({0, 2} : Set (Fin 3)) := by
  rw [isBallIdentifyingCode_one_iff, isDominatingSet_iff]
  refine ⟨fun u ↦ ?_, fun x y hne ↦ ?_⟩
  · fin_cases u
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, by simp [pathGraph_adj]⟩
    · exact Or.inl (by simp)
  · fin_cases x <;> fin_cases y
    · exact absurd rfl hne
    · exact (ne_of_mem_inter (k := (2 : Fin 3)) (by decide) (by decide) (by simp)).symm
    · exact ne_of_mem_inter (k := (0 : Fin 3)) (by decide) (by decide) (by simp)
    · exact ne_of_mem_inter (k := (2 : Fin 3)) (by decide) (by decide) (by simp)
    · exact absurd rfl hne
    · exact ne_of_mem_inter (k := (0 : Fin 3)) (by decide) (by decide) (by simp)
    · exact (ne_of_mem_inter (k := (0 : Fin 3)) (by decide) (by decide) (by simp)).symm
    · exact (ne_of_mem_inter (k := (0 : Fin 3)) (by decide) (by decide) (by simp)).symm
    · exact absurd rfl hne

/-- Positive nontrivial witness: `pathGraph 3` is radius-$1$ identifiable. -/
theorem isBallIdentifiable_pathGraph_three : (pathGraph 3).IsBallIdentifiable 1 :=
  ⟨{0, 2}, isBallIdentifyingCode_pathGraph_three⟩

/-- Separation witness: `{0, 1}` is a dominating set of `pathGraph 3` that is not a
radius-$1$ identifying code (since `0` and `1` have the same intersection `{0, 1}`). -/
theorem not_isBallIdentifyingCode_pathGraph_three_zero_one :
    (pathGraph 3).IsDominatingSet ({0, 1} : Set (Fin 3)) ∧
      ¬ (pathGraph 3).IsBallIdentifyingCode 1 ({0, 1} : Set (Fin 3)) := by
  refine ⟨isDominatingSet_iff.mpr fun u ↦ ?_, fun h ↦ ?_⟩
  · fin_cases u
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨1, by simp, by simp [pathGraph_adj]⟩
  · apply h.2 0 1 (by decide)
    ext v
    fin_cases v <;> simp [mem_closedNeighborSet, pathGraph_adj]

/-- Exact evaluation: the radius-$1$ identifying code number of `pathGraph 3` equals `2`. -/
theorem ballIdentCodeNum_pathGraph_three_one : (pathGraph 3).ballIdentCodeNum 1 = 2 := by
  refine le_antisymm ?_
    (two_le_ballIdentCodeNum_of_nontrivial isBallIdentifiable_pathGraph_three)
  have hcode :
      (pathGraph 3).IsBallIdentifyingCode 1 (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using isBallIdentifyingCode_pathGraph_three
  exact ((pathGraph 3).ballIdentCodeNum_le_of_isBallIdentifyingCode hcode).trans_eq (by decide)

private lemma pathGraph_three_metricBall_two (x : Fin 3) :
    (pathGraph 3).metricBall x 2 = Set.univ := by
  have h01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (.inl rfl)
  have h12 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (.inl rfl)
  have h02 : (pathGraph 3).edist 0 2 ≤ 2 :=
    (Walk.cons h01 (Walk.cons h12 .nil)).edist_le
  ext y
  simp only [mem_metricBall_iff, Set.mem_univ, iff_true]
  fin_cases x <;> fin_cases y
  · simp
  · exact (edist_eq_one_iff_adj.mpr h01).le.trans (by norm_num)
  · exact h02
  · exact (edist_eq_one_iff_adj.mpr h01.symm).le.trans (by norm_num)
  · simp
  · exact (edist_eq_one_iff_adj.mpr h12).le.trans (by norm_num)
  · rw [edist_comm]; exact h02
  · exact (edist_eq_one_iff_adj.mpr h12.symm).le.trans (by norm_num)
  · simp

/-- Negative nontrivial witness: `pathGraph 3` is not radius-$2$ identifiable. -/
theorem not_isBallIdentifiable_pathGraph_three_two : ¬ (pathGraph 3).IsBallIdentifiable 2 := by
  rw [isBallIdentifiable_iff_not_hasTTwins, not_not]
  exact ⟨0, 2, by decide,
    by rw [pathGraph_three_metricBall_two 0, pathGraph_three_metricBall_two 2]⟩

/-- Positive twin witness: `completeGraph (Fin 2)` has $1$-twins. -/
theorem hasTTwins_completeGraph_fin_two : (completeGraph (Fin 2)).HasTTwins 1 := by
  rw [completeGraph_eq_top]
  exact hasTTwins_top_of_nontrivial (V := Fin 2) Nat.zero_lt_one

/-- Negative nontrivial witness: `completeGraph (Fin 2)` is not radius-$1$ identifiable. -/
theorem not_isBallIdentifiable_completeGraph_fin_two :
    ¬ (completeGraph (Fin 2)).IsBallIdentifiable 1 := by
  rw [completeGraph_eq_top]
  exact not_isBallIdentifiable_top_of_nontrivial (V := Fin 2) Nat.zero_lt_one

/-- Positive nontrivial witness: `{0, 1, 2}` is a radius-$1$ identifying code of
`cycleGraph 4`. -/
theorem isBallIdentifyingCode_cycleGraph_four_one :
    (cycleGraph 4).IsBallIdentifyingCode 1 ({0, 1, 2} : Set (Fin 4)) := by
  rw [isBallIdentifyingCode_one_iff, isDominatingSet_iff]
  refine ⟨fun u ↦ ?_, fun x y hne ↦ ?_⟩
  · fin_cases u
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, by decide⟩
  · fin_cases x <;> fin_cases y
    · exact absurd rfl hne
    · exact (ne_of_mem_inter (k := (2 : Fin 4)) (by decide) (by decide) (by simp)).symm
    · exact ne_of_mem_inter (k := (0 : Fin 4)) (by decide) (by decide) (by simp)
    · exact ne_of_mem_inter (k := (1 : Fin 4)) (by decide) (by decide) (by simp)
    · exact ne_of_mem_inter (k := (2 : Fin 4)) (by decide) (by decide) (by simp)
    · exact absurd rfl hne
    · exact ne_of_mem_inter (k := (0 : Fin 4)) (by decide) (by decide) (by simp)
    · exact ne_of_mem_inter (k := (1 : Fin 4)) (by decide) (by decide) (by simp)
    · exact (ne_of_mem_inter (k := (0 : Fin 4)) (by decide) (by decide) (by simp)).symm
    · exact (ne_of_mem_inter (k := (0 : Fin 4)) (by decide) (by decide) (by simp)).symm
    · exact absurd rfl hne
    · exact ne_of_mem_inter (k := (1 : Fin 4)) (by decide) (by decide) (by simp)
    · exact (ne_of_mem_inter (k := (1 : Fin 4)) (by decide) (by decide) (by simp)).symm
    · exact (ne_of_mem_inter (k := (1 : Fin 4)) (by decide) (by decide) (by simp)).symm
    · exact (ne_of_mem_inter (k := (1 : Fin 4)) (by decide) (by decide) (by simp)).symm
    · exact absurd rfl hne

/-- Positive nontrivial witness: `cycleGraph 4` is radius-$1$ identifiable. -/
theorem isBallIdentifiable_cycleGraph_four_one : (cycleGraph 4).IsBallIdentifiable 1 :=
  ⟨{0, 1, 2}, isBallIdentifyingCode_cycleGraph_four_one⟩

/-- Exact evaluation: the radius-$1$ identifying code number of `cycleGraph 4` equals `3`. -/
theorem ballIdentCodeNum_cycleGraph_four_one : (cycleGraph 4).ballIdentCodeNum 1 = 3 := by
  refine le_antisymm ?_ ?_
  · have hcode :
        (cycleGraph 4).IsBallIdentifyingCode 1
          (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using
        isBallIdentifyingCode_cycleGraph_four_one
    exact ((cycleGraph 4).ballIdentCodeNum_le_of_isBallIdentifyingCode hcode).trans_eq (by decide)
  · have hpow := (cycleGraph 4).card_add_one_le_two_pow_ballIdentCodeNum
      isBallIdentifiable_cycleGraph_four_one
    rw [Fintype.card_fin] at hpow
    by_contra hlt
    have hle : (cycleGraph 4).ballIdentCodeNum 1 ≤ 2 := by omega
    have h2 : 2 ^ (cycleGraph 4).ballIdentCodeNum 1 ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hle
    omega

private lemma cycleGraph_four_metricBall_two (x : Fin 4) :
    (cycleGraph 4).metricBall x 2 = Set.univ := by
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have h30 : (cycleGraph 4).Adj 3 0 := by decide
  have h02 : (cycleGraph 4).edist 0 2 ≤ 2 := (Walk.cons h01 (Walk.cons h12 .nil)).edist_le
  have h13 : (cycleGraph 4).edist 1 3 ≤ 2 := (Walk.cons h12 (Walk.cons h23 .nil)).edist_le
  ext y
  simp only [mem_metricBall_iff, Set.mem_univ, iff_true]
  fin_cases x <;> fin_cases y
  · simp
  · exact (edist_eq_one_iff_adj.mpr h01).le.trans (by norm_num)
  · exact h02
  · exact (edist_eq_one_iff_adj.mpr h30.symm).le.trans (by norm_num)
  · exact (edist_eq_one_iff_adj.mpr h01.symm).le.trans (by norm_num)
  · simp
  · exact (edist_eq_one_iff_adj.mpr h12).le.trans (by norm_num)
  · exact h13
  · rw [edist_comm]; exact h02
  · exact (edist_eq_one_iff_adj.mpr h12.symm).le.trans (by norm_num)
  · simp
  · exact (edist_eq_one_iff_adj.mpr h23).le.trans (by norm_num)
  · exact (edist_eq_one_iff_adj.mpr h30).le.trans (by norm_num)
  · rw [edist_comm]; exact h13
  · exact (edist_eq_one_iff_adj.mpr h23.symm).le.trans (by norm_num)
  · simp

/-- Negative nontrivial witness: `cycleGraph 4` is not radius-$2$ identifiable (showing also that
radius-$t$ identifiability is not monotone in the radius `t`). -/
theorem not_isBallIdentifiable_cycleGraph_four_two : ¬ (cycleGraph 4).IsBallIdentifiable 2 := by
  rw [isBallIdentifiable_iff_not_hasTTwins, not_not]
  exact ⟨0, 2, by decide,
    by rw [cycleGraph_four_metricBall_two 0, cycleGraph_four_metricBall_two 2]⟩

end Witnesses

end SimpleGraph
