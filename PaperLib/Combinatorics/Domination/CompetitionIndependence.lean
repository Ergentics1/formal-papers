module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.Domination.Independent

/-!
# Competition-Independence Games on Finite Simple Graphs

Foundations for the Competition-Independence game invariants $I_s(G)$ (Sweller starts) and $I_d(G)$
(Diminisher starts) introduced by Phillips and Slater (2001) on finite simple graphs under standard
Lean axioms, establishing minimax recurrences, isomorphism invariance, sandwich bounds
$i(G) \le I_s(G), I_d(G) \le \alpha(G)$, and equivalence with the alternating
maximal-independent-set construction game.

## Main declarations (in namespace `SimpleGraph`)

- **Competition-Independence numbers**: `compIndepSweller`, `compIndepDiminisher`,
  `compIndepSweller_of_isEmpty`, `compIndepDiminisher_of_isEmpty`, `compIndepSweller_eq_iSup`,
  `compIndepDiminisher_eq_iInf`, `compIndepSweller_def`, `compIndepDiminisher_def`,
  `compIndepSweller_eq_sup`, `compIndepDiminisher_eq_inf'`,
  `one_add_compIndepDiminisher_le_compIndepSweller`, `compIndepSweller_le_of_forall_move`,
  `compIndepDiminisher_le_one_add_compIndepSweller`, `le_compIndepDiminisher_of_forall_move`,
  `Iso.compIndepSweller_eq`, `Iso.compIndepDiminisher_eq`,
  `indepDominationNumber_le_compIndepSweller`, `compIndepSweller_le_indepNum`,
  `indepDominationNumber_le_compIndepDiminisher`, `compIndepDiminisher_le_indepNum`,
  `compIndepSweller_le_nat_card`, `compIndepDiminisher_le_nat_card`,
  `compIndepSweller_le_card`, `compIndepDiminisher_le_card`,
  `one_le_compIndepSweller_of_nonempty`, `one_le_compIndepDiminisher_of_nonempty`,
  `compIndepSweller_eq_zero_iff`, `compIndepDiminisher_eq_zero_iff`.
- **Alternating independent-set extension game**:
  `isIndepSet_insert_iff_notMem_setClosedNeighborSet`, `setClosedNeighborSet_insert`,
  `induceComplClosedNeighborDeleteIso`, `compIndepSwellerFrom`, `compIndepDiminisherFrom`,
  `compIndepSwellerFrom_def`, `compIndepDiminisherFrom_def`,
  `compIndepSwellerFrom_eq_of_isDominatingSet`, `compIndepDiminisherFrom_eq_of_isDominatingSet`,
  `compIndepSwellerFrom_le_of_forall_move`, `compIndepDiminisherFrom_le_of_exists_move`,
  `compIndepSwellerFrom_eq_ncard_add`, `compIndepDiminisherFrom_eq_ncard_add`,
  `compIndepSweller_eq_compIndepSwellerFrom_empty`,
  `compIndepDiminisher_eq_compIndepDiminisherFrom_empty`.
-/

public section

namespace SimpleGraph

/-! ### 1. Competition-Independence Numbers $I_s(G)$ and $I_d(G)$ -/

section CompIndepBasic
variable {V W : Type*}

private lemma nat_card_compl_closedNeighborSet_lt [Finite V] (G : SimpleGraph V) (u : V) :
    Nat.card {v : V // v ∉ G.closedNeighborSet u} < Nat.card V := by
  let _ := Fintype.ofFinite V; classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective fun hsurj ↦
    let ⟨x, hx⟩ := hsurj u; x.2 (by rw [hx]; exact G.self_mem_closedNeighborSet u)

private noncomputable def compIndepAux : Bool → ℕ → ∀ {U : Type*} [Finite U], SimpleGraph U → ℕ
  | _, 0, _, _, _ => 0
  | b, k + 1, U, _, G => by
    classical exact if Nonempty U then
      if b then ⨆ u : U, (1 + compIndepAux false k (G.deleteClosedNeighborhood u))
      else ⨅ u : U, (1 + compIndepAux true k (G.deleteClosedNeighborhood u))
    else 0

private lemma compIndepAux_of_isEmpty (b : Bool) (k : ℕ) {U : Type*} [Finite U] [IsEmpty U]
    (G : SimpleGraph U) : compIndepAux b k G = 0 := by
  cases k with | zero => rfl | succ _ => simp [compIndepAux, not_nonempty_iff.mpr ‹IsEmpty U›]

private lemma compIndepAux_eq_of_card_le :
    ∀ (k₁ : ℕ) (b : Bool) (k₂ : ℕ) {U : Type*} [Finite U] (G : SimpleGraph U),
      Nat.card U ≤ k₁ → Nat.card U ≤ k₂ → compIndepAux b k₁ G = compIndepAux b k₂ G
  | 0, b, k₂, U, _, G, hk₁, _ => by
    have : IsEmpty U := Nat.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk₁) |>.resolve_right
      (not_infinite_iff_finite.mpr ‹Finite U›)
    rw [compIndepAux_of_isEmpty, compIndepAux_of_isEmpty]
  | k₁ + 1, b, k₂, U, _, G, hk₁, hk₂ => by
    rcases isEmpty_or_nonempty U with _ | hNE
    · rw [compIndepAux_of_isEmpty, compIndepAux_of_isEmpty]
    · have hpos : 0 < Nat.card U := Nat.card_pos
      cases k₂ with
      | zero => omega
      | succ k₂ =>
        have hstep := fun u : U ↦ by
          have hlt := G.nat_card_compl_closedNeighborSet_lt u
          exact compIndepAux_eq_of_card_le k₁ (!b) k₂ (G.deleteClosedNeighborhood u)
            (by omega) (by omega)
        cases b
        · simp only [compIndepAux, hNE, ↓reduceIte, Bool.false_eq_true]
          exact iInf_congr fun u ↦ congrArg (1 + ·) (hstep u)
        · simp only [compIndepAux, hNE, ↓reduceIte]
          exact iSup_congr fun u ↦ congrArg (1 + ·) (hstep u)

private lemma compIndepAux_congr :
    ∀ (k : ℕ) (b : Bool) {U₁ U₂ : Type*} [Finite U₁] [Finite U₂] {G : SimpleGraph U₁}
      {H : SimpleGraph U₂}, (G ≃g H) → compIndepAux b k G = compIndepAux b k H
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k + 1, b, U₁, U₂, _, _, G, H, e => by
    rcases isEmpty_or_nonempty U₁ with _ | hNE
    · have : IsEmpty U₂ := e.toEquiv.symm.isEmpty
      rw [compIndepAux_of_isEmpty, compIndepAux_of_isEmpty]
    · have hNEW : Nonempty U₂ := e.toEquiv.nonempty_congr.mp hNE
      have hstep := fun u : U₁ ↦ compIndepAux_congr k (!b) (e.deleteClosedNeighborhood u)
      cases b
      · simp only [compIndepAux, hNE, hNEW, ↓reduceIte, Bool.false_eq_true, ← e.toEquiv.iInf_comp]
        exact iInf_congr fun u ↦ congrArg (1 + ·) (hstep u)
      · simp only [compIndepAux, hNE, hNEW, ↓reduceIte, ← e.toEquiv.iSup_comp]
        exact iSup_congr fun u ↦ congrArg (1 + ·) (hstep u)

/-- The **Sweller-first competition-independence number** $I_s(G)$ of a finite graph `G`: optimal
final maximal-independent-set size when Sweller (maximizer) moves first. -/
noncomputable def compIndepSweller [Finite V] (G : SimpleGraph V) : ℕ :=
  compIndepAux true (Nat.card V) G

/-- The **Diminisher-first competition-independence number** $I_d(G)$ of a finite graph `G`: optimal
final maximal-independent-set size when Diminisher (minimizer) moves first. -/
noncomputable def compIndepDiminisher [Finite V] (G : SimpleGraph V) : ℕ :=
  compIndepAux false (Nat.card V) G

@[simp] lemma compIndepSweller_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    G.compIndepSweller = 0 := by exact compIndepAux_of_isEmpty true (Nat.card V) G

@[simp] lemma compIndepDiminisher_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    G.compIndepDiminisher = 0 := by exact compIndepAux_of_isEmpty false (Nat.card V) G

/-- Minimax recurrence $I_s(G) = \max_{u \in V(G)} (1 + I_d(G - N[u]))$ on nonempty finite `G`. -/
theorem compIndepSweller_eq_iSup [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.compIndepSweller = ⨆ u : V, (1 + (G.deleteClosedNeighborhood u).compIndepDiminisher) := by
  rw [compIndepSweller, compIndepAux_eq_of_card_le (Nat.card V) true (Nat.card V + 1) G
    le_rfl (Nat.le_succ _)]
  simp only [compIndepAux, ‹Nonempty V›, ↓reduceIte]
  exact iSup_congr fun u ↦ congrArg (1 + ·) <| compIndepAux_eq_of_card_le (Nat.card V) false _
    (G.deleteClosedNeighborhood u) (G.nat_card_compl_closedNeighborSet_lt u).le le_rfl

/-- Minimax recurrence $I_d(G) = \min_{u \in V(G)} (1 + I_s(G - N[u]))$ on nonempty finite `G`. -/
theorem compIndepDiminisher_eq_iInf [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.compIndepDiminisher = ⨅ u : V, (1 + (G.deleteClosedNeighborhood u).compIndepSweller) := by
  rw [compIndepDiminisher, compIndepAux_eq_of_card_le (Nat.card V) false (Nat.card V + 1) G
    le_rfl (Nat.le_succ _)]
  simp only [compIndepAux, ‹Nonempty V›, ↓reduceIte, Bool.false_eq_true]
  exact iInf_congr fun u ↦ congrArg (1 + ·) <| compIndepAux_eq_of_card_le (Nat.card V) true _
    (G.deleteClosedNeighborhood u) (G.nat_card_compl_closedNeighborSet_lt u).le le_rfl

lemma compIndepSweller_def [Finite V] (G : SimpleGraph V) :
    G.compIndepSweller = ⨆ u : V, (1 + (G.deleteClosedNeighborhood u).compIndepDiminisher) := by
  rcases isEmpty_or_nonempty V with _ | _; · simp
  exact G.compIndepSweller_eq_iSup

lemma compIndepDiminisher_def [Finite V] (G : SimpleGraph V) :
    G.compIndepDiminisher = ⨅ u : V, (1 + (G.deleteClosedNeighborhood u).compIndepSweller) := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [G.compIndepDiminisher_of_isEmpty, iInf, Set.range_eq_empty, Nat.sInf_empty]
  · exact G.compIndepDiminisher_eq_iInf

/-- Finset supremum formulation of `SimpleGraph.compIndepSweller` on a `[Fintype V]` graph. -/
theorem compIndepSweller_eq_sup [Fintype V] (G : SimpleGraph V) :
    G.compIndepSweller =
      Finset.univ.sup fun u : V ↦ 1 + (G.deleteClosedNeighborhood u).compIndepDiminisher := by
  rcases isEmpty_or_nonempty V with _ | _; · simp
  rw [G.compIndepSweller_eq_iSup]
  let f : V → ℕ := fun u ↦ 1 + (G.deleteClosedNeighborhood u).compIndepDiminisher
  exact le_antisymm (ciSup_le fun u ↦ Finset.le_sup (f := f) (Finset.mem_univ u))
    (Finset.sup_le fun u _ ↦ le_ciSup (f := f) (Set.finite_range f).bddAbove u)

/-- Finset infimum formulation of `SimpleGraph.compIndepDiminisher` on nonempty `[Fintype V]`. -/
theorem compIndepDiminisher_eq_inf' [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.compIndepDiminisher = Finset.univ.inf' Finset.univ_nonempty
      fun u : V ↦ 1 + (G.deleteClosedNeighborhood u).compIndepSweller := by
  rw [G.compIndepDiminisher_eq_iInf]
  exact le_antisymm (Finset.le_inf' _ _ fun u _ ↦ ciInf_le (OrderBot.bddBelow _) u)
    (le_ciInf fun u ↦ Finset.inf'_le _ (Finset.mem_univ u))

/-- One-step lower bound for Sweller choosing `u`. -/
theorem one_add_compIndepDiminisher_le_compIndepSweller [Finite V] (G : SimpleGraph V) (u : V) :
    1 + (G.deleteClosedNeighborhood u).compIndepDiminisher ≤ G.compIndepSweller := by
  have : Nonempty V := ⟨u⟩; rw [G.compIndepSweller_eq_iSup]
  let f : V → ℕ := fun w ↦ 1 + (G.deleteClosedNeighborhood w).compIndepDiminisher
  exact le_ciSup (f := f) (Set.finite_range f).bddAbove u

/-- One-step upper bound for Sweller when every first move yields at most `k`. -/
theorem compIndepSweller_le_of_forall_move [Finite V] [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (h : ∀ u : V, 1 + (G.deleteClosedNeighborhood u).compIndepDiminisher ≤ k) :
    G.compIndepSweller ≤ k := by rw [G.compIndepSweller_eq_iSup]; exact ciSup_le h

/-- One-step upper bound for Diminisher choosing `u`. -/
theorem compIndepDiminisher_le_one_add_compIndepSweller [Finite V] (G : SimpleGraph V) (u : V) :
    G.compIndepDiminisher ≤ 1 + (G.deleteClosedNeighborhood u).compIndepSweller := by
  have : Nonempty V := ⟨u⟩; rw [G.compIndepDiminisher_eq_iInf]
  exact ciInf_le (OrderBot.bddBelow _) u

/-- One-step lower bound for Diminisher when every first move yields at least `k`. -/
theorem le_compIndepDiminisher_of_forall_move [Finite V] [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (h : ∀ u : V, k ≤ 1 + (G.deleteClosedNeighborhood u).compIndepSweller) :
    k ≤ G.compIndepDiminisher := by rw [G.compIndepDiminisher_eq_iInf]; exact le_ciInf h

/-- Graph isomorphism invariance of `SimpleGraph.compIndepSweller`. -/
theorem Iso.compIndepSweller_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.compIndepSweller = H.compIndepSweller := by
  rw [compIndepSweller, compIndepSweller, Nat.card_congr e.toEquiv]
  exact compIndepAux_congr (Nat.card W) true e

/-- Graph isomorphism invariance of `SimpleGraph.compIndepDiminisher`. -/
theorem Iso.compIndepDiminisher_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.compIndepDiminisher = H.compIndepDiminisher := by
  rw [compIndepDiminisher, compIndepDiminisher, Nat.card_congr e.toEquiv]
  exact compIndepAux_congr (Nat.card W) false e

/-- Adjoining `u ∉ I` preserves independence in `G` iff `I` is independent and `u` lies outside the
closed neighborhood `G.setClosedNeighborSet I`. -/
theorem isIndepSet_insert_iff_notMem_setClosedNeighborSet {G : SimpleGraph V} {I : Set V}
    {u : V} (hu : u ∉ I) :
    G.IsIndepSet (insert u I) ↔ G.IsIndepSet I ∧ u ∉ G.setClosedNeighborSet I := by
  refine ⟨fun h ↦ ⟨h.mono (Set.subset_insert u I), ?_⟩, fun ⟨hI, hnot⟩ x hx y hy hxy ↦ ?_⟩
  · rw [mem_setClosedNeighborSet]
    exact fun hmem ↦ hmem.elim hu fun ⟨v, hvI, hadj⟩ ↦
      h (Set.mem_insert_of_mem u hvI) (Set.mem_insert u I) (G.ne_of_adj hadj) hadj
  · rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
    · exact absurd rfl hxy
    · exact fun hadj ↦ hnot ((G.mem_setClosedNeighborSet I x).mpr (Or.inr ⟨y, hyI, hadj.symm⟩))
    · exact fun hadj ↦ hnot ((G.mem_setClosedNeighborSet I y).mpr (Or.inr ⟨x, hxI, hadj⟩))
    · exact hI hxI hyI hxy

private lemma indepDominationNumber_le_one_add_deleteClosedNeighborhood [Finite V]
    (G : SimpleGraph V) (u : V) :
    G.indepDominationNumber ≤ 1 + (G.deleteClosedNeighborhood u).indepDominationNumber := by
  classical
  obtain ⟨S₀, hS₀, hcard₀⟩ :=
    (G.deleteClosedNeighborhood u).exists_isIndepDominatingSet_card_eq_indepDominationNumber
  obtain ⟨hind₀, hdom₀⟩ := ((G.deleteClosedNeighborhood u).isIndepDominatingSet_iff _).mp hS₀
  let f : {v : V // v ∉ G.closedNeighborSet u} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hu_notMem : u ∉ S₀.map f := by
    simp only [Finset.mem_map, not_exists, not_and]; intro x _ hxu
    exact x.2 (by change x.1 = u at hxu; rw [hxu]; exact G.self_mem_closedNeighborSet u)
  have hindS : G.IsIndepSet ((insert u (S₀.map f) : Finset V) : Set V) := by
    rw [Finset.coe_insert, Finset.coe_map]
    exact (isIndepSet_insert_iff_notMem_setClosedNeighborSet
      (by simpa [Finset.mem_map] using hu_notMem)).mpr
      ⟨by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
          exact hind₀ hx hy (Subtype.coe_ne_coe.mp hxy),
        fun hmem ↦ (G.mem_setClosedNeighborSet _ u).mp hmem |>.elim
          (fun hu ↦ hu_notMem (Finset.mem_map.mpr hu))
          fun ⟨_, ⟨x, _, rfl⟩, hadj⟩ ↦ x.2 ((G.mem_closedNeighborSet u x.1).mpr (Or.inr hadj.symm))⟩
  have hdomS : G.IsDominatingSet ((insert u (S₀.map f) : Finset V) : Set V) :=
    isDominatingSet_iff.mpr fun w ↦ by
      rw [Finset.coe_insert, Finset.coe_map]
      by_cases hwu : w ∈ G.closedNeighborSet u
      · rw [mem_closedNeighborSet] at hwu
        rcases hwu with rfl | hadj
        · exact Or.inl (Set.mem_insert w _)
        · exact Or.inr ⟨u, Set.mem_insert u _, hadj.symm⟩
      · rcases isDominatingSet_iff.mp hdom₀ ⟨w, hwu⟩ with hwS₀ | ⟨x, hxS₀, hadj⟩
        · exact Or.inl (Set.mem_insert_of_mem u ⟨⟨w, hwu⟩, hwS₀, rfl⟩)
        · exact Or.inr ⟨x.1, Set.mem_insert_of_mem u ⟨x, hxS₀, rfl⟩, hadj⟩
  refine (G.indepDominationNumber_le_of_isIndepDominatingSet
    ((G.isIndepDominatingSet_iff _).mpr ⟨hindS, hdomS⟩)).trans_eq ?_
  rw [Finset.card_insert_of_notMem hu_notMem, Finset.card_map, hcard₀, Nat.add_comm]

private lemma one_add_indepNum_deleteClosedNeighborhood_le [Finite V] (G : SimpleGraph V) (u : V) :
    1 + (G.deleteClosedNeighborhood u).indepNum ≤ G.indepNum := by
  let _ := Fintype.ofFinite V; classical
  obtain ⟨t₀, ht₀, hcard₀⟩ := (G.deleteClosedNeighborhood u).exists_isNIndepSet_indepNum
  let f : {v : V // v ∉ G.closedNeighborSet u} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hu_notMem : u ∉ t₀.map f := by
    simp only [Finset.mem_map, not_exists, not_and]; intro x _ hxu
    exact x.2 (by change x.1 = u at hxu; rw [hxu]; exact G.self_mem_closedNeighborSet u)
  have hind : G.IsIndepSet ((insert u (t₀.map f) : Finset V) : Set V) := by
    rw [Finset.coe_insert, Finset.coe_map]
    exact (isIndepSet_insert_iff_notMem_setClosedNeighborSet
      (by simpa [Finset.mem_map] using hu_notMem)).mpr
      ⟨by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
          exact ht₀ hx hy (Subtype.coe_ne_coe.mp hxy),
        fun hmem ↦ (G.mem_setClosedNeighborSet _ u).mp hmem |>.elim
          (fun hu ↦ hu_notMem (Finset.mem_map.mpr hu))
          fun ⟨_, ⟨x, _, rfl⟩, hadj⟩ ↦ x.2 ((G.mem_closedNeighborSet u x.1).mpr (Or.inr hadj.symm))⟩
  simpa [Finset.card_insert_of_notMem hu_notMem, hcard₀, Nat.add_comm] using hind.card_le_indepNum

private lemma compIndep_sandwich_aux :
    ∀ (n : ℕ) {U : Type*} [Finite U] (G : SimpleGraph U), Nat.card U ≤ n →
      (G.indepDominationNumber ≤ G.compIndepSweller ∧ G.compIndepSweller ≤ G.indepNum) ∧
      (G.indepDominationNumber ≤ G.compIndepDiminisher ∧ G.compIndepDiminisher ≤ G.indepNum)
  | 0, U, _, G, hn => by
    have : IsEmpty U := Nat.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn) |>.resolve_right
      (not_infinite_iff_finite.mpr ‹Finite U›)
    simp
  | n + 1, U, _, G, hn => by
    rcases isEmpty_or_nonempty U with _ | hNE; · simp
    have ⟨u₀⟩ := hNE
    have ih := fun u : U ↦ compIndep_sandwich_aux n (G.deleteClosedNeighborhood u) <|
      Nat.le_of_lt_succ ((G.nat_card_compl_closedNeighborSet_lt u).trans_le hn)
    exact ⟨⟨(G.indepDominationNumber_le_one_add_deleteClosedNeighborhood u₀).trans <|
        (Nat.add_le_add_left (ih u₀).2.1 1).trans
          (G.one_add_compIndepDiminisher_le_compIndepSweller u₀),
      G.compIndepSweller_le_of_forall_move fun u ↦ (Nat.add_le_add_left (ih u).2.2 1).trans
        (G.one_add_indepNum_deleteClosedNeighborhood_le u)⟩,
      ⟨G.le_compIndepDiminisher_of_forall_move fun u ↦
        (G.indepDominationNumber_le_one_add_deleteClosedNeighborhood u).trans
          (Nat.add_le_add_left (ih u).1.1 1),
      (G.compIndepDiminisher_le_one_add_compIndepSweller u₀).trans <|
        (Nat.add_le_add_left (ih u₀).1.2 1).trans
          (G.one_add_indepNum_deleteClosedNeighborhood_le u₀)⟩⟩

/-- The independent domination number $i(G)$ is bounded above by $I_s(G)$. -/
theorem indepDominationNumber_le_compIndepSweller [Finite V] (G : SimpleGraph V) :
    G.indepDominationNumber ≤ G.compIndepSweller := by
  exact (compIndep_sandwich_aux (Nat.card V) G le_rfl).1.1

/-- The Sweller-first competition-independence number $I_s(G)$ is bounded above by $\alpha(G)$. -/
theorem compIndepSweller_le_indepNum [Finite V] (G : SimpleGraph V) :
    G.compIndepSweller ≤ G.indepNum := by
  exact (compIndep_sandwich_aux (Nat.card V) G le_rfl).1.2

/-- The independent domination number $i(G)$ is bounded above by $I_d(G)$. -/
theorem indepDominationNumber_le_compIndepDiminisher [Finite V] (G : SimpleGraph V) :
    G.indepDominationNumber ≤ G.compIndepDiminisher := by
  exact (compIndep_sandwich_aux (Nat.card V) G le_rfl).2.1

/-- The Diminisher-first competition-independence number $I_d(G)$ is at most $\alpha(G)$. -/
theorem compIndepDiminisher_le_indepNum [Finite V] (G : SimpleGraph V) :
    G.compIndepDiminisher ≤ G.indepNum := by
  exact (compIndep_sandwich_aux (Nat.card V) G le_rfl).2.2

/-- $I_s(G) \le |V(G)|$ on any finite graph. -/
theorem compIndepSweller_le_nat_card [Finite V] (G : SimpleGraph V) :
    G.compIndepSweller ≤ Nat.card V := by
  exact G.compIndepSweller_le_indepNum.trans
    (by rw [← cliqueNum_compl]; exact Gᶜ.cliqueNum_le_natCard)

/-- $I_d(G) \le |V(G)|$ on any finite graph. -/
theorem compIndepDiminisher_le_nat_card [Finite V] (G : SimpleGraph V) :
    G.compIndepDiminisher ≤ Nat.card V := by
  exact G.compIndepDiminisher_le_indepNum.trans
    (by rw [← cliqueNum_compl]; exact Gᶜ.cliqueNum_le_natCard)

/-- `[Fintype V]` specialization of `SimpleGraph.compIndepSweller_le_nat_card`. -/
theorem compIndepSweller_le_card [Fintype V] (G : SimpleGraph V) :
    G.compIndepSweller ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.compIndepSweller_le_nat_card

/-- `[Fintype V]` specialization of `SimpleGraph.compIndepDiminisher_le_nat_card`. -/
theorem compIndepDiminisher_le_card [Fintype V] (G : SimpleGraph V) :
    G.compIndepDiminisher ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.compIndepDiminisher_le_nat_card

lemma one_le_compIndepSweller_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.compIndepSweller := by
  exact G.one_le_indepDominationNumber_of_nonempty.trans G.indepDominationNumber_le_compIndepSweller

lemma one_le_compIndepDiminisher_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.compIndepDiminisher := by
  exact G.one_le_indepDominationNumber_of_nonempty.trans
    G.indepDominationNumber_le_compIndepDiminisher

@[grind =] lemma compIndepSweller_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.compIndepSweller = 0 ↔ IsEmpty V := by
  exact ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
      have := G.one_le_compIndepSweller_of_nonempty; omega,
    fun _ ↦ G.compIndepSweller_of_isEmpty⟩

@[grind =] lemma compIndepDiminisher_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.compIndepDiminisher = 0 ↔ IsEmpty V := by
  exact ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
      have := G.one_le_compIndepDiminisher_of_nonempty; omega,
    fun _ ↦ G.compIndepDiminisher_of_isEmpty⟩
end CompIndepBasic

/-! ### 2. Equivalence with the Alternating Maximal-Independent-Set Construction Game -/

section IndepGameEquiv
variable {V : Type*}

private abbrev IndepExt (G : SimpleGraph V) (I : Set V) : Type _ :=
  {u : V // u ∉ I ∧ G.IsIndepSet (insert u I)}

/-- Closed neighborhood of `insert u I` decomposes as `N_G[u] ∪ N_G[I]`. -/
@[simp] theorem setClosedNeighborSet_insert (G : SimpleGraph V) (u : V) (I : Set V) :
    G.setClosedNeighborSet (insert u I) = G.closedNeighborSet u ∪ G.setClosedNeighborSet I := by
  rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet,
    setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.biUnion_insert]

private lemma ncard_compl_setClosedNeighborSet_insert_lt [Finite V] (G : SimpleGraph V)
    {I : Set V} {u : V} (hu : u ∉ G.setClosedNeighborSet I) :
    (G.setClosedNeighborSet (insert u I))ᶜ.ncard < (G.setClosedNeighborSet I)ᶜ.ncard := by
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.compl_subset_compl.mpr ?_,
    fun heq ↦ ?_⟩) (Set.toFinite _)
  · rw [G.setClosedNeighborSet_insert u I]; exact Set.subset_union_right
  · have hu_mem : u ∈ (G.setClosedNeighborSet I)ᶜ := hu
    rw [← heq, Set.mem_compl_iff, G.setClosedNeighborSet_insert] at hu_mem
    exact hu_mem (Or.inl (G.self_mem_closedNeighborSet u))

/-- Canonical graph isomorphism identifying closed-neighborhood deletion on the residual induced
subgraph `G.induce (G.setClosedNeighborSet I)ᶜ` with
`G.induce (G.setClosedNeighborSet (insert u I))ᶜ`. -/
def induceComplClosedNeighborDeleteIso (G : SimpleGraph V) (I : Set V)
    (u : ((G.setClosedNeighborSet I)ᶜ : Set V)) :
    (G.induce (G.setClosedNeighborSet I)ᶜ).deleteClosedNeighborhood u ≃g
      G.induce (G.setClosedNeighborSet (insert u.1 I))ᶜ where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [Set.mem_compl_iff, G.setClosedNeighborSet_insert, Set.mem_union]
        exact fun h ↦ h.elim (fun hcu ↦ x.2 <| by
          rw [mem_closedNeighborSet] at hcu ⊢; exact hcu.imp (fun h ↦ Subtype.ext h) id) x.1.2⟩
      invFun := fun y ↦ ⟨⟨y.1, fun hcI ↦ y.2 <|
          (G.setClosedNeighborSet_insert u.1 I).symm.subset (Or.inr hcI)⟩,
        fun hcu ↦ y.2 <| (G.setClosedNeighborSet_insert u.1 I).symm.subset <| Or.inl <| by
          rw [mem_closedNeighborSet] at hcu ⊢; exact hcu.imp (congrArg Subtype.val) id⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

@[simp] lemma induceComplClosedNeighborDeleteIso_coe_apply (G : SimpleGraph V) (I : Set V)
    (u : ((G.setClosedNeighborSet I)ᶜ : Set V))
    (x : {v : ((G.setClosedNeighborSet I)ᶜ : Set V) //
      v ∉ (G.induce (G.setClosedNeighborSet I)ᶜ).closedNeighborSet u}) :
    (G.induceComplClosedNeighborDeleteIso I u x).1 = x.1.1 := by exact Eq.symm rfl

@[simp] lemma induceComplClosedNeighborDeleteIso_symm_coe_apply (G : SimpleGraph V) (I : Set V)
    (u : ((G.setClosedNeighborSet I)ᶜ : Set V))
    (y : ((G.setClosedNeighborSet (insert u.1 I))ᶜ : Set V)) :
    ((G.induceComplClosedNeighborDeleteIso I u).symm y).1.1 = y.1 := by exact Eq.symm rfl

private noncomputable def compIndepFromAux (G : SimpleGraph V) : Bool → ℕ → Set V → ℕ
  | _, 0, I => I.ncard
  | b, k + 1, I => by
    classical exact if Nonempty (G.IndepExt I) then
      if b then ⨆ u : G.IndepExt I, compIndepFromAux G false k (insert u.1 I)
      else ⨅ u : G.IndepExt I, compIndepFromAux G true k (insert u.1 I)
    else I.ncard

private lemma compIndepFromAux_of_isEmpty (G : SimpleGraph V) (b : Bool) (k : ℕ) {I : Set V}
    (hE : IsEmpty (G.IndepExt I)) : compIndepFromAux G b k I = I.ncard := by
  cases k with | zero => rfl | succ _ => simp [compIndepFromAux, not_nonempty_iff.mpr hE]

private lemma notMem_setClosedNeighborSet_of_move {G : SimpleGraph V} {I : Set V}
    (u : G.IndepExt I) : u.1 ∉ G.setClosedNeighborSet I :=
  ((isIndepSet_insert_iff_notMem_setClosedNeighborSet u.2.1).mp u.2.2).2

/-- Residual-state optimal final independent-set size in the alternating maximal-independent-set
construction game on `G` from already chosen set `I` when **Sweller** (maximizer) moves next. -/
noncomputable def compIndepSwellerFrom (G : SimpleGraph V) (I : Set V) : ℕ :=
  compIndepFromAux G true (Nat.card V - I.ncard) I

/-- Residual-state optimal final independent-set size in the alternating maximal-independent-set
construction game on `G` from already chosen set `I` when **Diminisher** (minimizer) moves next. -/
noncomputable def compIndepDiminisherFrom (G : SimpleGraph V) (I : Set V) : ℕ :=
  compIndepFromAux G false (Nat.card V - I.ncard) I

private lemma compIndepFrom_step [Finite V] (G : SimpleGraph V) {I : Set V}
    (hNE : Nonempty (G.IndepExt I)) :
    G.compIndepSwellerFrom I = (⨆ u : G.IndepExt I, G.compIndepDiminisherFrom (insert u.1 I)) ∧
      G.compIndepDiminisherFrom I =
        (⨅ u : G.IndepExt I, G.compIndepSwellerFrom (insert u.1 I)) := by
  have ⟨u₀⟩ := hNE
  have hle : I.ncard + 1 ≤ Nat.card V := by
    rw [← Set.ncard_insert_of_notMem u₀.2.1 (Set.toFinite I), ← Set.ncard_univ V]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hfuel : Nat.card V - I.ncard = (Nat.card V - (I.ncard + 1)) + 1 := by omega
  have hins : ∀ u : G.IndepExt I, Nat.card V - (I.ncard + 1) = Nat.card V - (insert u.1 I).ncard :=
    fun u ↦ by rw [Set.ncard_insert_of_notMem u.2.1 (Set.toFinite I)]
  rw [compIndepSwellerFrom, compIndepDiminisherFrom, hfuel]
  simp only [compIndepFromAux, hNE, ↓reduceIte, Bool.false_eq_true]
  exact ⟨iSup_congr fun u ↦ by rw [hins u]; rfl, iInf_congr fun u ↦ by rw [hins u]; rfl⟩

private lemma compIndepFromAux_of_not_isIndepSet (G : SimpleGraph V) (b : Bool)
    {I : Set V} (hI : ¬ G.IsIndepSet I) :
    compIndepFromAux G b (Nat.card V - I.ncard) I = I.ncard :=
  compIndepFromAux_of_isEmpty G b _ ⟨fun u ↦ hI (u.2.2.mono (Set.subset_insert u.1 I))⟩

/-- Terminal evaluation of `SimpleGraph.compIndepSwellerFrom` when `I` already dominates `G`. -/
theorem compIndepSwellerFrom_eq_of_isDominatingSet (G : SimpleGraph V) {I : Set V}
    (hI : G.IsDominatingSet I) : G.compIndepSwellerFrom I = I.ncard := by
  exact compIndepFromAux_of_isEmpty G true _ ⟨fun u ↦
    let ⟨_, hvI, hadj⟩ := (isDominatingSet_iff.mp hI u.1).resolve_left u.2.1
    u.2.2 (Set.mem_insert u.1 I) (Set.mem_insert_of_mem u.1 hvI) (G.ne_of_adj hadj) hadj⟩

/-- Terminal evaluation of `SimpleGraph.compIndepDiminisherFrom` when `I` already dominates `G`. -/
theorem compIndepDiminisherFrom_eq_of_isDominatingSet (G : SimpleGraph V) {I : Set V}
    (hI : G.IsDominatingSet I) : G.compIndepDiminisherFrom I = I.ncard := by
  exact compIndepFromAux_of_isEmpty G false _ ⟨fun u ↦
    let ⟨_, hvI, hadj⟩ := (isDominatingSet_iff.mp hI u.1).resolve_left u.2.1
    u.2.2 (Set.mem_insert u.1 I) (Set.mem_insert_of_mem u.1 hvI) (G.ne_of_adj hadj) hadj⟩

private lemma ncard_le_compIndepFromAux [Finite V] (G : SimpleGraph V) :
    ∀ (k : ℕ) (b : Bool) (I : Set V), I.ncard ≤ compIndepFromAux G b k I
  | 0, _, _ => le_rfl
  | k + 1, b, I => by
    rcases isEmpty_or_nonempty (G.IndepExt I) with hE | hNE
    · rw [compIndepFromAux_of_isEmpty G b (k + 1) hE]
    · have ⟨u₀⟩ := hNE
      have hsub := fun u : G.IndepExt I ↦
        (Set.ncard_le_ncard (Set.subset_insert u.1 I) (Set.toFinite _)).trans
          (ncard_le_compIndepFromAux G k (!b) (insert u.1 I))
      cases b
      · simp only [compIndepFromAux, hNE, ↓reduceIte, Bool.false_eq_true]; exact le_ciInf hsub
      · simp only [compIndepFromAux, hNE, ↓reduceIte]
        let g : G.IndepExt I → ℕ := fun u ↦ compIndepFromAux G false k (insert u.1 I)
        exact (hsub u₀).trans (le_ciSup (f := g) (Set.finite_range g).bddAbove u₀)

lemma compIndepSwellerFrom_def [Finite V] (G : SimpleGraph V) (I : Set V) :
    G.compIndepSwellerFrom I = max I.ncard
      (⨆ u : {u : V // u ∉ I ∧ G.IsIndepSet (insert u I)},
        G.compIndepDiminisherFrom (insert u.1 I)) := by
  rcases isEmpty_or_nonempty (G.IndepExt I) with hE | hNE
  · simp [compIndepSwellerFrom, compIndepFromAux_of_isEmpty G true _ hE]
  · have ⟨u₀⟩ := hNE; rw [(G.compIndepFrom_step hNE).1]
    let g : G.IndepExt I → ℕ := fun u ↦ G.compIndepDiminisherFrom (insert u.1 I)
    exact (max_eq_right <| ((Set.ncard_le_ncard (Set.subset_insert u₀.1 I) (Set.toFinite _)).trans
      (ncard_le_compIndepFromAux G _ false (insert u₀.1 I))).trans
      (le_ciSup (f := g) (Set.finite_range g).bddAbove u₀)).symm

lemma compIndepDiminisherFrom_def [Finite V] (G : SimpleGraph V) (I : Set V) :
    G.compIndepDiminisherFrom I =
      sInf ({k | IsEmpty {u : V // u ∉ I ∧ G.IsIndepSet (insert u I)} ∧ k = I.ncard} ∪
        Set.range fun u : {u : V // u ∉ I ∧ G.IsIndepSet (insert u I)} ↦
          G.compIndepSwellerFrom (insert u.1 I)) := by
  rcases isEmpty_or_nonempty (G.IndepExt I) with hE | hNE
  · have hset : ({k | IsEmpty (G.IndepExt I) ∧ k = I.ncard} ∪
        Set.range fun u : G.IndepExt I ↦ G.compIndepSwellerFrom (insert u.1 I)) = {I.ncard} := by
      ext k; simp [hE]
    rw [hset, csInf_singleton, compIndepDiminisherFrom, compIndepFromAux_of_isEmpty G false _ hE]
  · have hempty : {k | IsEmpty (G.IndepExt I) ∧ k = I.ncard} = ∅ := by ext k; simp
    rw [hempty, Set.empty_union, ← iInf, (G.compIndepFrom_step hNE).2]

/-- One-step upper bound for Sweller in the independent-set extension view. -/
theorem compIndepSwellerFrom_le_of_forall_move [Finite V] (G : SimpleGraph V) {I : Set V} {k : ℕ}
    (hdom : G.IsDominatingSet I → I.ncard ≤ k)
    (hmove : ∀ u, u ∉ G.setClosedNeighborSet I → G.compIndepDiminisherFrom (insert u I) ≤ k) :
    G.compIndepSwellerFrom I ≤ k := by
  by_cases hdomI : G.IsDominatingSet I
  · rw [G.compIndepSwellerFrom_eq_of_isDominatingSet hdomI]; exact hdom hdomI
  · obtain ⟨u₀, hu₀⟩ : ∃ u, u ∉ G.setClosedNeighborSet I := by
      rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall] at hdomI
      push Not at hdomI; exact hdomI
    by_cases hindI : G.IsIndepSet I
    · have hu₀_notMem : u₀ ∉ I := fun hm ↦ hu₀ ((G.mem_setClosedNeighborSet I u₀).mpr (Or.inl hm))
      have hNE : Nonempty (G.IndepExt I) := ⟨⟨u₀, hu₀_notMem,
        (isIndepSet_insert_iff_notMem_setClosedNeighborSet hu₀_notMem).mpr ⟨hindI, hu₀⟩⟩⟩
      rw [(G.compIndepFrom_step hNE).1]
      exact ciSup_le fun u ↦ hmove u.1 (notMem_setClosedNeighborSet_of_move u)
    · rw [compIndepSwellerFrom, G.compIndepFromAux_of_not_isIndepSet true hindI]
      have hval := hmove u₀ hu₀
      rw [compIndepDiminisherFrom, G.compIndepFromAux_of_not_isIndepSet false
        fun h ↦ hindI (h.mono (Set.subset_insert u₀ I))] at hval
      exact (Set.ncard_le_ncard (Set.subset_insert u₀ I) (Set.toFinite _)).trans hval

/-- One-step upper bound for Diminisher in the independent-set extension view. -/
theorem compIndepDiminisherFrom_le_of_exists_move [Finite V] (G : SimpleGraph V) {I : Set V}
    {k : ℕ} (h : ∃ u ∉ G.setClosedNeighborSet I, G.compIndepSwellerFrom (insert u I) ≤ k) :
    G.compIndepDiminisherFrom I ≤ k := by
  obtain ⟨u₀, hu₀, hle⟩ := h
  by_cases hindI : G.IsIndepSet I
  · have hu₀_notMem : u₀ ∉ I := fun hm ↦ hu₀ ((G.mem_setClosedNeighborSet I u₀).mpr (Or.inl hm))
    let m₀ : G.IndepExt I := ⟨u₀, hu₀_notMem,
      (isIndepSet_insert_iff_notMem_setClosedNeighborSet hu₀_notMem).mpr ⟨hindI, hu₀⟩⟩
    rw [(G.compIndepFrom_step ⟨m₀⟩).2]; exact (ciInf_le (OrderBot.bddBelow _) m₀).trans hle
  · rw [compIndepDiminisherFrom, G.compIndepFromAux_of_not_isIndepSet false hindI]
    rw [compIndepSwellerFrom, G.compIndepFromAux_of_not_isIndepSet true
      fun hm ↦ hindI (hm.mono (Set.subset_insert u₀ I))] at hle
    exact (Set.ncard_le_ncard (Set.subset_insert u₀ I) (Set.toFinite _)).trans hle

private lemma add_iSup_nat {α : Type*} [Finite α] [Nonempty α] (a : ℕ) (f : α → ℕ) :
    a + ⨆ x, f x = ⨆ x, (a + f x) := by
  refine le_antisymm ?_ (ciSup_le fun x ↦
    Nat.add_le_add_left (le_ciSup (f := f) (Set.finite_range f).bddAbove x) a)
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hge := le_ciSup (f := fun x ↦ a + f x) (Set.finite_range _).bddAbove x₀
  have hle : ⨆ x, f x ≤ (⨆ x, (a + f x)) - a := ciSup_le fun x ↦ by
    have := le_ciSup (f := fun y ↦ a + f y) (Set.finite_range _).bddAbove x; omega
  omega

private lemma add_iInf_nat {α : Type*} [Nonempty α] (a : ℕ) (f : α → ℕ) :
    a + ⨅ x, f x = ⨅ x, (a + f x) := by
  refine le_antisymm (le_ciInf fun x ↦ Nat.add_le_add_left (ciInf_le (OrderBot.bddBelow _) x) a) ?_
  have hge : a ≤ ⨅ x, (a + f x) := le_ciInf fun _ ↦ Nat.le_add_right a _
  have hle : (⨅ x, (a + f x)) - a ≤ ⨅ x, f x := le_ciInf fun x ↦ by
    have := ciInf_le (f := fun y ↦ a + f y) (OrderBot.bddBelow _) x; omega
  omega

private lemma compIndepFrom_bridge_aux [Finite V] (G : SimpleGraph V) :
    ∀ (n : ℕ) {I : Set V}, G.IsIndepSet I → (G.setClosedNeighborSet I)ᶜ.ncard = n →
      G.compIndepSwellerFrom I =
        I.ncard + (G.induce (G.setClosedNeighborSet I)ᶜ).compIndepSweller ∧
      G.compIndepDiminisherFrom I =
        I.ncard + (G.induce (G.setClosedNeighborSet I)ᶜ).compIndepDiminisher := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hI hn
    rcases isEmpty_or_nonempty ((G.setClosedNeighborSet I)ᶜ : Set V) with hE | hNE
    · have hdom : G.IsDominatingSet I := by
        rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall]
        intro u; by_contra hu; exact hE.false ⟨u, hu⟩
      rw [G.compIndepSwellerFrom_eq_of_isDominatingSet hdom,
        G.compIndepDiminisherFrom_eq_of_isDominatingSet hdom,
        compIndepSweller_of_isEmpty, compIndepDiminisher_of_isEmpty, Nat.add_zero]
      exact ⟨rfl, rfl⟩
    · let eMove : ((G.setClosedNeighborSet I)ᶜ : Set V) ≃ G.IndepExt I :=
        { toFun := fun u ↦ ⟨u.1, fun hm ↦ u.2 ((G.mem_setClosedNeighborSet I u.1).mpr (Or.inl hm)),
            (isIndepSet_insert_iff_notMem_setClosedNeighborSet
              fun hm ↦ u.2 ((G.mem_setClosedNeighborSet I u.1).mpr (Or.inl hm))).mpr ⟨hI, u.2⟩⟩
          invFun := fun u ↦ ⟨u.1, notMem_setClosedNeighborSet_of_move u⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hNEM : Nonempty (G.IndepExt I) := eMove.nonempty_congr.mp hNE
      have hstep : ∀ u : ((G.setClosedNeighborSet I)ᶜ : Set V),
          G.compIndepSwellerFrom (insert u.1 I) = I.ncard +
            (1 + ((G.induce (G.setClosedNeighborSet I)ᶜ).deleteClosedNeighborhood u
              |>.compIndepSweller)) ∧
          G.compIndepDiminisherFrom (insert u.1 I) = I.ncard +
            (1 + ((G.induce (G.setClosedNeighborSet I)ᶜ).deleteClosedNeighborhood u
              |>.compIndepDiminisher)) := fun u ↦ by
        have hu_notMem : u.1 ∉ I :=
          fun hm ↦ u.2 ((G.mem_setClosedNeighborSet I u.1).mpr (Or.inl hm))
        have hind_ins : G.IsIndepSet (insert u.1 I) :=
          (isIndepSet_insert_iff_notMem_setClosedNeighborSet hu_notMem).mpr ⟨hI, u.2⟩
        have hlt := hn ▸ G.ncard_compl_setClosedNeighborSet_insert_lt u.2
        obtain ⟨ihS, ihD⟩ := ih _ hlt hind_ins rfl
        have hncard := Set.ncard_insert_of_notMem hu_notMem (Set.toFinite _)
        have hisoS := Iso.compIndepSweller_eq (G.induceComplClosedNeighborDeleteIso I u)
        have hisoD := Iso.compIndepDiminisher_eq (G.induceComplClosedNeighborDeleteIso I u)
        exact ⟨by omega, by omega⟩
      refine ⟨?_, ?_⟩
      · rw [(G.compIndepFrom_step hNEM).1, ← eMove.iSup_comp,
          (G.induce (G.setClosedNeighborSet I)ᶜ).compIndepSweller_eq_iSup, add_iSup_nat]
        exact iSup_congr fun u ↦ (hstep u).2
      · rw [(G.compIndepFrom_step hNEM).2, ← eMove.iInf_comp,
          (G.induce (G.setClosedNeighborSet I)ᶜ).compIndepDiminisher_eq_iInf, add_iInf_nat]
        exact iInf_congr fun u ↦ (hstep u).1

/-- Exact bridge from `SimpleGraph.compIndepSwellerFrom` at `I` to `G - N[I]`. -/
theorem compIndepSwellerFrom_eq_ncard_add [Finite V] (G : SimpleGraph V) {I : Set V}
    (hI : G.IsIndepSet I) : G.compIndepSwellerFrom I =
      I.ncard + (G.induce (G.setClosedNeighborSet I)ᶜ).compIndepSweller := by
  exact (compIndepFrom_bridge_aux G _ hI rfl).1

/-- Exact bridge from `SimpleGraph.compIndepDiminisherFrom` at `I` to `G - N[I]`. -/
theorem compIndepDiminisherFrom_eq_ncard_add [Finite V] (G : SimpleGraph V) {I : Set V}
    (hI : G.IsIndepSet I) : G.compIndepDiminisherFrom I =
      I.ncard + (G.induce (G.setClosedNeighborSet I)ᶜ).compIndepDiminisher := by
  exact (compIndepFrom_bridge_aux G _ hI rfl).2

/-- Equivalence between `SimpleGraph.compIndepSweller` and the independent-set game from `∅`. -/
theorem compIndepSweller_eq_compIndepSwellerFrom_empty [Finite V] (G : SimpleGraph V) :
    G.compIndepSweller = G.compIndepSwellerFrom ∅ := by
  rw [G.compIndepSwellerFrom_eq_ncard_add (Set.pairwise_empty _), Set.ncard_empty, Nat.zero_add,
    setClosedNeighborSet_empty, Set.compl_empty]
  exact Iso.compIndepSweller_eq (⟨(Equiv.Set.univ V).symm, Iff.rfl⟩ : G ≃g G.induce Set.univ)

/-- Equivalence between `SimpleGraph.compIndepDiminisher` and the independent-set game from `∅`. -/
theorem compIndepDiminisher_eq_compIndepDiminisherFrom_empty [Finite V] (G : SimpleGraph V) :
    G.compIndepDiminisher = G.compIndepDiminisherFrom ∅ := by
  rw [G.compIndepDiminisherFrom_eq_ncard_add (Set.pairwise_empty _), Set.ncard_empty, Nat.zero_add,
    setClosedNeighborSet_empty, Set.compl_empty]
  exact Iso.compIndepDiminisher_eq (⟨(Equiv.Set.univ V).symm, Iff.rfl⟩ : G ≃g G.induce Set.univ)
end IndepGameEquiv
end SimpleGraph
