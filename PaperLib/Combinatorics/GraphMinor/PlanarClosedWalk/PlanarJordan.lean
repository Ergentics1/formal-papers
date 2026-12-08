module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarCycles

/-!
# Combinatorial Jordan Curve Theorem for Finite Planar Maps

This module proves the purely combinatorial Jordan Curve Theorem for finite genus-0 planar maps
(`SimpleGraph.RotationScheme.IsPlanarMap`) and derives its structural separation corollaries:

* `SimpleGraph.cycleOrderedPairs`, `SimpleGraph.cycleEdgeSet`: directed and undirected edges of a
  simple cycle `L : List V`.
* `SimpleGraph.RotationScheme.IsPlanarMap.exists_cycle_side`: every simple cycle `L` in a finite
  planar map `(G, R)` admits a 2-coloring `χ : G.Dart → Bool` constant on faces, symmetric across
  edges off `L`, flipping across edges of `L`, and taking `true` on forward darts of `L`.
* `SimpleGraph.IsCycleSide.eq_of_fst_eq_of_not_mem`, `SimpleGraph.IsCycleSide.eq_along_walk`,
  `SimpleGraph.IsCycleSide.rot_eq_iff`: exact side invariance off `L`, path propagation, and
  two-arc rotation split at every vertex of `L`.
* `SimpleGraph.RotationScheme.IsPlanarMap.not_same_side_crossing_paths`: no two internally
  vertex-disjoint paths off `L` connecting alternating quadruples on `L` can lie on the same side
  of `L`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Simple Cycle Edge Sets and Jordan Side Colorings -/

section CycleSides

variable {V : Type*}

/-- Directed vertex pairs `(L[i], L[(i+1) % L.length])` traversed forward along a list `L`. -/
def cycleOrderedPairs (L : List V) : Set (V × V) :=
  {p | ∃ (i : ℕ) (hi : i < L.length),
    p = (L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)))}

/-- Undirected edges `s(L[i], L[(i+1) % L.length])` of a cyclic list `L`. -/
def cycleEdgeSet (L : List V) : Set (Sym2 V) :=
  {e | ∃ p ∈ cycleOrderedPairs L, e = s(p.1, p.2)}

@[simp] lemma mem_cycleEdgeSet_iff {L : List V} {e : Sym2 V} :
    e ∈ cycleEdgeSet L ↔ ∃ p ∈ cycleOrderedPairs L, e = s(p.1, p.2) := Iff.rfl

private lemma predMod_succ {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    ((i + n - 1) % n + 1) % n = i := by
  by_cases h0 : i = 0
  · subst h0
    have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [zero_add, h1, Nat.sub_add_cancel hn, Nat.mod_self]
  · have hkeq : (i + n - 1) % n = i - 1 := by
      rw [show i + n - 1 = (i - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hkeq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]

private lemma mod_succ_inj {n i j : ℕ} (hi : i < n) (hj : j < n)
    (h : (i + 1) % n = (j + 1) % n) : i = j := by
  by_cases h1 : i + 1 < n <;> by_cases h2 : j + 1 < n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show j + 1 = n by omega, Nat.mod_self] at h; omega
  · rw [show i + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
  · omega

/-- In a simple cycle (`L.Nodup ∧ 3 ≤ L.length`), a directed pair and its reversal cannot both be
forward pairs of `L`. -/
lemma not_mem_cycleOrderedPairs_swap {L : List V} (hnd : L.Nodup) (hlen : 3 ≤ L.length)
    {u v : V} (huv : (u, v) ∈ cycleOrderedPairs L) :
    (v, u) ∉ cycleOrderedPairs L := by
  rintro ⟨j, hj, hp2⟩
  rcases huv with ⟨i, hi, hp1⟩
  have h1 : u = L[i]'hi := congrArg Prod.fst hp1
  have h2 : v = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp1
  have h3 : v = L[j]'hj := congrArg Prod.fst hp2
  have h4 : u = L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp2
  have hij : (i + 1) % L.length = j := hnd.getElem_inj_iff.mp (h2.symm.trans h3)
  have hji : (j + 1) % L.length = i := hnd.getElem_inj_iff.mp (h4.symm.trans h1)
  have hmod : (i + 2) % L.length = i % L.length := by
    calc (i + 2) % L.length = ((i + 1) % L.length + 1) % L.length := by
          rw [Nat.add_mod ((i + 1) % L.length) 1, Nat.mod_mod, ← Nat.add_mod]
      _ = (j + 1) % L.length := by rw [hij]
      _ = i := hji
      _ = i % L.length := (Nat.mod_eq_of_lt hi).symm
  have hdiv : L.length ∣ 2 := by
    have hEq := (Nat.modEq_iff_dvd' (by omega : i ≤ i + 2)).mp hmod.symm
    simpa [Nat.add_sub_cancel_left] using hEq
  have hle : L.length ≤ 2 := Nat.le_of_dvd (by omega) hdiv
  omega

/-- A dart's undirected edge belongs to `cycleEdgeSet L` iff the dart or its reversal is a forward
pair of `L`. -/
lemma dart_edge_mem_cycleEdgeSet_iff {G : SimpleGraph V} {L : List V} (d : G.Dart) :
    d.edge ∈ cycleEdgeSet L ↔
      d.toProd ∈ cycleOrderedPairs L ∨ d.symm.toProd ∈ cycleOrderedPairs L := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rwa [show d.toProd = (a, b) from Prod.ext h1 h2])
    · exact Or.inr (by rwa [show d.symm.toProd = (a, b) from Prod.ext h2 h1])
  · rintro (h | h)
    · exact ⟨d.toProd, h, rfl⟩
    · exact ⟨d.symm.toProd, h, d.edge_symm.symm⟩

/-- Every edge of a simple cycle `L` in `G` belongs to `G.edgeSet`. -/
lemma cycleEdgeSet_subset_edgeSet {G : SimpleGraph V} {L : List V}
    (hcl : G.IsClosedSeqWalk L) (hnd : L.Nodup) (hlen : 3 ≤ L.length) :
    cycleEdgeSet L ⊆ G.edgeSet := by
  rintro e ⟨⟨u, v⟩, ⟨i, hi, hp⟩, rfl⟩
  have hu : u = L[i]'hi := congrArg Prod.fst hp
  have hv : v = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp
  subst hu hv
  have hne : L[i]'hi ≠ L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
    intro h
    have heq : i = (i + 1) % L.length := hnd.getElem_inj_iff.mp h
    by_cases hlt : i + 1 < L.length
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · rw [show i + 1 = L.length by omega, Nat.mod_self] at heq; omega
  obtain ⟨hL, hc, hcl'⟩ := hcl
  change G.Adj _ _
  by_cases hlt : i + 1 < L.length
  · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod] at hne ⊢
    exact ((List.isChain_iff_getElem.mp hc) i hlt).resolve_left hne
  · have hiL : i = L.length - 1 := by omega
    have hmod : (i + 1) % L.length = 0 := by rw [hiL, Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod] at hne ⊢
    have hlast : L.getLast hL = L[i]'hi := by
      rw [List.getLast_eq_getElem hL]; congr 1; exact hiL.symm
    have hhead : L.head hL = L[0]'(by omega) := (List.getElem_zero _).symm
    rw [hhead, hlast] at hcl'
    exact (hcl'.symm).resolve_left hne

/-- Deleting an edge `e ∉ cycleEdgeSet L` preserves `IsClosedSeqWalk L` for any cycle `L`. -/
lemma isClosedSeqWalk_deleteEdges_of_not_mem_cycleEdgeSet {G : SimpleGraph V} {L : List V}
    (hcl : G.IsClosedSeqWalk L) (hlen : 3 ≤ L.length)
    {e : Sym2 V} (he : e ∉ cycleEdgeSet L) :
    (G.deleteEdges {e}).IsClosedSeqWalk L := by
  obtain ⟨hL, hc, hcl'⟩ := hcl
  refine ⟨hL, ?_, ?_⟩
  · rw [List.isChain_iff_getElem] at hc ⊢
    intro i hi
    rcases hc i hi with hEq | hadj
    · exact Or.inl hEq
    · refine Or.inr (deleteEdges_adj.mpr ⟨hadj, fun hse ↦ he ?_⟩)
      refine ⟨(L[i], L[i + 1]), ⟨i, by omega, ?_⟩, hse.symm⟩
      simp [Nat.mod_eq_of_lt hi]
  · rcases hcl' with hEq | hadj
    · exact Or.inl hEq
    · refine Or.inr (deleteEdges_adj.mpr ⟨hadj, fun hse ↦ he ?_⟩)
      refine ⟨(L.getLast hL, L.head hL), ⟨L.length - 1, by omega, ?_⟩,
        by rw [Sym2.eq_swap]; exact hse.symm⟩
      refine Prod.ext (List.getLast_eq_getElem hL) ?_
      have hmod : (L.length - 1 + 1) % L.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp [hmod, List.getElem_zero]

/-- All vertices of a closed sequential walk `L` lie in the same connected component of `G`. -/
lemma reachable_of_mem_isClosedSeqWalk {G : SimpleGraph V} {L : List V}
    (hcl : G.IsClosedSeqWalk L) {x y : V} (hx : x ∈ L) (hy : y ∈ L) : G.Reachable x y := by
  have hprefix : ∀ {M : List V} (hM : M ≠ []), M.IsChain G.WalkStep →
      ∀ z ∈ M, G.Reachable (M.head hM) z := by
    intro M
    induction M with
    | nil => intro h; exact (h rfl).elim
    | cons a rest ih =>
      intro _ hc z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Reachable.rfl
      · rcases rest with _ | ⟨b, ts⟩
        · simp at hz'
        · obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hc
          have hreach_ab : G.Reachable a b := hab.elim (fun h ↦ h ▸ Reachable.rfl) Adj.reachable
          exact hreach_ab.trans (ih (List.cons_ne_nil _ _) hrest z hz')
  exact (hprefix hcl.1 hcl.2.1 x hx).symm.trans (hprefix hcl.1 hcl.2.1 y hy)

/-- A Jordan side coloring of a simple cycle `L` in `(G, R)` is a 2-coloring `χ : G.Dart → Bool`
that is constant on facial cycles, symmetric across off-cycle edges, flips across cycle edges,
and equals `true` on forward darts of `L`. -/
def IsCycleSide {G : SimpleGraph V} (R : G.RotationScheme) (L : List V)
    (χ : G.Dart → Bool) : Prop :=
  (∀ d : G.Dart, χ (R.facePerm d) = χ d) ∧
  (∀ d : G.Dart, d.edge ∉ cycleEdgeSet L → χ d.symm = χ d) ∧
  (∀ d : G.Dart, d.edge ∈ cycleEdgeSet L → χ d.symm = !χ d) ∧
  (∀ d : G.Dart, d.toProd ∈ cycleOrderedPairs L → χ d = true)

/-- **Combinatorial Jordan Curve Theorem** for finite genus-0 planar maps:
every simple cycle `L` in a finite planar map `(G, R)` admits a Jordan side coloring `χ`. -/
theorem RotationScheme.IsPlanarMap.exists_cycle_side [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) {L : List V} (hcl : G.IsClosedSeqWalk L)
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) :
    ∃ χ : G.Dart → Bool, IsCycleSide R L χ := by
  classical
  suffices ∀ (n : ℕ) (H : SimpleGraph V) (RH : H.RotationScheme),
      RH.IsPlanarMap → H.IsClosedSeqWalk L →
      Nat.card (H.edgeSet \ cycleEdgeSet L : Set (Sym2 V)) = n →
      ∃ χ : H.Dart → Bool, IsCycleSide RH L χ by
    exact this _ G R hP hcl rfl
  intro n
  induction n with
  | zero =>
    intro H RH _ hHcl hdiff
    have hsub : H.edgeSet ⊆ cycleEdgeSet L := by
      intro e he
      by_contra hnot
      have hpos : 0 < Nat.card (H.edgeSet \ cycleEdgeSet L : Set (Sym2 V)) :=
        Nat.card_pos_iff.mpr ⟨⟨e, he, hnot⟩, Set.toFinite _⟩
      omega
    refine ⟨fun d ↦ decide (d.toProd ∈ cycleOrderedPairs L), ?_, ?_, ?_, ?_⟩
    · -- Base case: every vertex on `L` has degree 2 in `H`, so `RH.facePerm` preserves forwardness
      intro d
      have hedge : d.edge ∈ cycleEdgeSet L := hsub d.edge_mem
      have hd_cases := (dart_edge_mem_cycleEdgeSet_iff d).mp hedge
      have hdeg2 : ∀ {x y : V}, (x, y) ∈ cycleOrderedPairs L →
          ∀ {z : V}, H.Adj y z →
            (y, z) ∈ cycleOrderedPairs L ∨ z = x := by
        intro x y hxy z hyz
        have hze : s(y, z) ∈ cycleEdgeSet L := hsub hyz
        rcases (dart_edge_mem_cycleEdgeSet_iff (⟨(y, z), hyz⟩ : H.Dart)).mp hze with hfwd | hbwd
        · exact Or.inl hfwd
        · right
          rcases hxy with ⟨i, hi, hp1⟩
          rcases hbwd with ⟨j, hj, hp2⟩
          have h1 : x = L[i]'hi := congrArg Prod.fst hp1
          have h2 : y = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp1
          have h3 : z = L[j]'hj := congrArg Prod.fst hp2
          have h4 : y = L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp2
          have hij : i = j := mod_succ_inj hi hj (hnd.getElem_inj_iff.mp (h2.symm.trans h4))
          subst hij; exact h3.trans h1.symm
      have hnext_exists : ∀ {x y : V}, (x, y) ∈ cycleOrderedPairs L →
          ∃ z : V, H.Adj y z ∧ (y, z) ∈ cycleOrderedPairs L ∧ z ≠ x := by
        rintro x y ⟨i, hi, hp1⟩
        have h2 : y = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp1
        let j := (i + 1) % L.length
        have hj : j < L.length := Nat.mod_lt _ (by omega)
        let z := L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))
        have hyz_pair : (y, z) ∈ cycleOrderedPairs L := ⟨j, hj, Prod.ext h2 rfl⟩
        have hyz_adj : H.Adj y z :=
          cycleEdgeSet_subset_edgeSet hHcl hnd hlen ⟨(y, z), hyz_pair, rfl⟩
        have hne_zx : z ≠ x := fun hzx ↦
          not_mem_cycleOrderedPairs_swap hnd hlen ⟨i, hi, hp1⟩ (hzx ▸ hyz_pair)
        exact ⟨z, hyz_adj, hyz_pair, hne_zx⟩
      rcases hd_cases with hfwd | hbwd
      · -- `d` is forward: `d.symm` is backward, so the only other dart at `d.snd` is forward
        obtain ⟨z, hyz, _, hne_zx⟩ := hnext_exists hfwd
        have hrot_ne : RH.rot d.symm ≠ d.symm := fun hfix ↦ by
          have hsc := RH.sameCycle_of_fst_eq (d₁ := d.symm) (d₂ := ⟨(d.snd, z), hyz⟩) rfl
          have heq := hsc.eq_of_left hfix
          exact hne_zx (congrArg (fun q : H.Dart ↦ q.snd) heq).symm
        have hfst : (RH.facePerm d).fst = d.snd := RH.fst_facePerm d
        have hadj : H.Adj d.snd (RH.facePerm d).snd := by
          rw [← hfst]; exact (RH.facePerm d).adj
        rcases hdeg2 hfwd hadj with hres | heq_x
        · have hpair : (RH.facePerm d).toProd ∈ cycleOrderedPairs L := by
            rw [show (RH.facePerm d).toProd = (d.snd, (RH.facePerm d).snd) from Prod.ext hfst rfl]
            exact hres
          dsimp only; rw [decide_eq_true hpair, decide_eq_true hfwd]
        · exfalso
          exact hrot_ne (Dart.ext _ _ (Prod.ext hfst heq_x))
      · -- `d` is backward: `d.symm` is forward, so `RH.rot d.symm` must be backward
        rcases hbwd with ⟨i, hi, hp⟩
        have h1 : d.snd = L[i]'hi := congrArg Prod.fst hp
        let k := (i + L.length - 1) % L.length
        have hk : k < L.length := Nat.mod_lt _ (by omega)
        have hk1 : (k + 1) % L.length = i := predMod_succ (by omega) hi
        have hprev_fwd : (L[k]'hk, d.snd) ∈ cycleOrderedPairs L :=
          ⟨k, hk, Prod.ext rfl (by simp only [hk1]; exact h1)⟩
        have hprev_adj : H.Adj d.snd (L[k]'hk) :=
          (cycleEdgeSet_subset_edgeSet hHcl hnd hlen ⟨_, hprev_fwd, rfl⟩).symm
        have hne_prev : L[k]'hk ≠ d.fst := fun heq ↦
          not_mem_cycleOrderedPairs_swap hnd hlen hprev_fwd (heq.symm ▸ ⟨i, hi, hp⟩)
        have hrot_ne : RH.rot d.symm ≠ d.symm := fun hfix ↦ by
          have hsc := RH.sameCycle_of_fst_eq
            (d₁ := d.symm) (d₂ := ⟨(d.snd, L[k]'hk), hprev_adj⟩) rfl
          have heq := hsc.eq_of_left hfix
          exact hne_prev (congrArg (fun q : H.Dart ↦ q.snd) heq).symm
        have hfst : (RH.facePerm d).fst = d.snd := RH.fst_facePerm d
        have hnot_fwd : (RH.facePerm d).toProd ∉ cycleOrderedPairs L := by
          intro hrf
          rcases hrf with ⟨j, hj, hp2⟩
          have hj_fst : d.snd = L[j]'hj := hfst.symm.trans (congrArg Prod.fst hp2)
          have hij : i = j := hnd.getElem_inj_iff.mp (h1.symm.trans hj_fst)
          subst hij
          have hsnd_eq : (RH.facePerm d).snd = d.fst :=
            (congrArg Prod.snd hp2).trans (congrArg Prod.snd hp).symm
          exact hrot_ne (Dart.ext _ _ (Prod.ext hfst hsnd_eq))
        have hd_not_fwd : d.toProd ∉ cycleOrderedPairs L := fun hf ↦
          not_mem_cycleOrderedPairs_swap hnd hlen hf ⟨i, hi, hp⟩
        dsimp only; rw [decide_eq_false hnot_fwd, decide_eq_false hd_not_fwd]
    · intro d hnot; exact (hnot (hsub d.edge_mem)).elim
    · intro d _
      rcases (dart_edge_mem_cycleEdgeSet_iff d).mp (hsub d.edge_mem) with hf | hb
      · have hnb : d.symm.toProd ∉ cycleOrderedPairs L :=
          not_mem_cycleOrderedPairs_swap hnd hlen hf
        dsimp only; rw [decide_eq_false hnb, decide_eq_true hf]; rfl
      · have hnf : d.toProd ∉ cycleOrderedPairs L := fun hf ↦
          not_mem_cycleOrderedPairs_swap hnd hlen hf hb
        dsimp only; rw [decide_eq_true hb, decide_eq_false hnf]; rfl
    · intro d hf; exact decide_eq_true hf
  | succ n ih =>
    intro H RH hPH hHcl hdiff
    have hpos : 0 < Nat.card (H.edgeSet \ cycleEdgeSet L : Set (Sym2 V)) := by omega
    obtain ⟨⟨e₀, heH, heL⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    induction e₀ using Sym2.ind with
    | _ u v =>
      let d₁ : H.Dart := ⟨(u, v), heH⟩
      have hd₁_notL : d₁.edge ∉ cycleEdgeSet L := heL
      let H' := H.deleteEdges {d₁.edge}
      let RH' := RH.deleteEdgeDart d₁
      have hdel := hPH.deleteEdgeDart d₁
      have hPH' : RH'.IsPlanarMap := hdel.1
      have hH'cl : H'.IsClosedSeqWalk L :=
        isClosedSeqWalk_deleteEdges_of_not_mem_cycleEdgeSet hHcl hlen hd₁_notL
      have hdiff' : Nat.card (H'.edgeSet \ cycleEdgeSet L : Set (Sym2 V)) = n := by
        have hEq : H'.edgeSet \ cycleEdgeSet L = (H.edgeSet \ cycleEdgeSet L) \ {d₁.edge} := by
          ext x
          simp only [H', edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          tauto
        have hcard : ∀ S : Set (Sym2 V), Nat.card S = S.ncard := fun _ ↦ (Set.ncard_def _).symm
        rw [hcard, hEq]; rw [hcard] at hdiff
        have hmem : d₁.edge ∈ H.edgeSet \ cycleEdgeSet L := ⟨heH, heL⟩
        have h1 := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
        omega
      obtain ⟨χ', hχ'⟩ := ih H' RH' hPH' hH'cl hdiff'
      let eD := deleteEdgeDartEquiv H d₁.edge
      have hlift_rest : ∀ (φ : H'.Dart → Bool) (hφ : IsCycleSide RH' L φ) (c : Bool),
          let ψ : H.Dart → Bool := fun d ↦
            if h : d.edge ≠ d₁.edge then φ (eD.symm ⟨d, h⟩) else c
          (∀ d : H.Dart, d.edge ∉ cycleEdgeSet L → ψ d.symm = ψ d) ∧
          (∀ d : H.Dart, d.edge ∈ cycleEdgeSet L → ψ d.symm = !ψ d) ∧
          (∀ d : H.Dart, d.toProd ∈ cycleOrderedPairs L → ψ d = true) := by
        intro φ hφ c
        refine ⟨fun d hdL ↦ ?_, fun d hdL ↦ ?_, fun d hfwd ↦ ?_⟩
        · dsimp only
          by_cases hd : d.edge ≠ d₁.edge
          · have hds : d.symm.edge ≠ d₁.edge := by rwa [Dart.edge_symm]
            rw [dite_eq_left_of_eq_true (eq_true hds), dite_eq_left_of_eq_true (eq_true hd)]
            have hsym : eD.symm ⟨d.symm, hds⟩ = (eD.symm ⟨d, hd⟩).symm :=
              eD.injective (Subtype.ext (Dart.ext _ _ rfl))
            rw [hsym]; exact hφ.2.1 (eD.symm ⟨d, hd⟩) hdL
          · have hds : ¬ d.symm.edge ≠ d₁.edge := by rwa [Dart.edge_symm]
            rw [dite_eq_right_of_eq_false (eq_false hds), dite_eq_right_of_eq_false (eq_false hd)]
        · dsimp only
          have hd : d.edge ≠ d₁.edge := fun h ↦ hd₁_notL (h ▸ hdL)
          have hds : d.symm.edge ≠ d₁.edge := by rwa [Dart.edge_symm]
          rw [dite_eq_left_of_eq_true (eq_true hds), dite_eq_left_of_eq_true (eq_true hd)]
          have hsym : eD.symm ⟨d.symm, hds⟩ = (eD.symm ⟨d, hd⟩).symm :=
            eD.injective (Subtype.ext (Dart.ext _ _ rfl))
          rw [hsym]; exact hφ.2.2.1 (eD.symm ⟨d, hd⟩) hdL
        · dsimp only
          have hd : d.edge ≠ d₁.edge := fun h ↦ hd₁_notL (h ▸ ⟨d.toProd, hfwd, rfl⟩)
          rw [dite_eq_left_of_eq_true (eq_true hd)]
          exact hφ.2.2.2 (eD.symm ⟨d, hd⟩) hfwd
      by_cases hreach : H'.Reachable d₁.fst d₁.snd
      · -- Subcase A: `d₁` is not a bridge; `RH.rot d₁` and `RH.rot d₁.symm` share an `RH'`-face
        have hnotsc : ¬ RH.facePerm.SameCycle d₁ d₁.symm := mt hdel.2.mp (not_not.mpr hreach)
        have hrot1 : RH.rot d₁ ≠ d₁ := fun h ↦
          hnotsc (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact h⟩)
        have hrot2 : RH.rot d₁.symm ≠ d₁.symm := fun h ↦
          hnotsc ⟨1, by rw [zpow_one]; exact h⟩
        have hr1_ne : (RH.rot d₁).edge ≠ d₁.edge := fun h ↦ by
          rcases (dart_edge_eq_iff _ d₁).mp h with h1 | h2
          · exact hrot1 h1
          · exact d₁.fst_ne_snd
              ((RH.fst_rot d₁).symm.trans (congrArg (fun z : H.Dart ↦ z.fst) h2))
        have hr2_ne : (RH.rot d₁.symm).edge ≠ d₁.edge := fun h ↦ by
          rcases (dart_edge_eq_iff _ d₁).mp h with h1 | h2
          · exact d₁.snd_ne_fst
              ((RH.fst_rot d₁.symm).symm.trans (congrArg (fun z : H.Dart ↦ z.fst) h1))
          · exact hrot2 h2
        let r1' : H'.Dart := eD.symm ⟨RH.rot d₁, hr1_ne⟩
        let r2' : H'.Dart := eD.symm ⟨RH.rot d₁.symm, hr2_ne⟩
        have hfin2 : RH.HasFiniteFace d₁.symm := RH.hasFiniteFace_of_finite d₁.symm
        have hL2_ge3 : 3 ≤ RH.faceLen d₁.symm :=
          RH.three_le_faceLen_of_rot_ne hfin2 (by simpa using hrot1)
        have hpow_seg : ∀ k : ℕ, k < RH.faceLen d₁.symm - 1 →
            (eD ((RH'.facePerm ^ k) r1')).1 = (RH.facePerm ^ (k + 1)) d₁.symm := by
          intro k; induction k with
          | zero => intro _; simp [r1', eD]
          | succ k ihk =>
            intro hk
            have ih' := ihk (by omega)
            rw [pow_succ', Equiv.Perm.mul_apply]
            have hst := deleteEdgeDart_facePerm_step RH d₁ ((RH'.facePerm ^ k) r1')
            dsimp only at hst
            have hnext : RH.facePerm (eD ((RH'.facePerm ^ k) r1')).1 =
                (RH.facePerm ^ (k + 2)) d₁.symm := by
              rw [ih', ← Equiv.Perm.mul_apply, ← pow_succ']
            have hne : ((RH.facePerm ^ (k + 2)) d₁.symm).edge ≠ d₁.edge := fun hEq ↦ by
              rcases (dart_edge_eq_iff _ d₁).mp hEq with h1 | h2
              · exact hnotsc (Equiv.Perm.SameCycle.symm
                  ⟨((k + 2 : ℕ) : ℤ), by rw [zpow_natCast]; exact h1⟩)
              · exact RH.pow_ne_self_of_lt_faceLen hfin2 (by omega) (by omega) h2
            rw [hst.2.2 (hnext.symm ▸ hne), hnext]
        have hmid : (RH'.facePerm ^ (RH.faceLen d₁.symm - 1)) r1' = r2' := by
          apply eD.injective; apply Subtype.ext
          have hidx : RH.faceLen d₁.symm - 1 = (RH.faceLen d₁.symm - 2) + 1 := by omega
          rw [hidx, pow_succ', Equiv.Perm.mul_apply]
          have hprev := hpow_seg (RH.faceLen d₁.symm - 2) (by omega)
          have hst := deleteEdgeDart_facePerm_step RH d₁
            ((RH'.facePerm ^ (RH.faceLen d₁.symm - 2)) r1')
          dsimp only at hst
          have hval := hst.2.1 (by
            rw [hprev]
            have hsum : (RH.faceLen d₁.symm - 2 + 1) + 1 = RH.faceLen d₁.symm := by omega
            rw [← Equiv.Perm.mul_apply, ← pow_succ', hsum, RH.pow_faceLen_facePerm hfin2])
          simpa [r2', eD] using hval
        have hχ'_pow : ∀ (k : ℕ) (x : H'.Dart),
            χ' ((RH'.facePerm ^ k) x) = χ' x := fun k x ↦ by
          induction k with
          | zero => rfl
          | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, hχ'.1, ihk]
        have hc_eq : χ' r2' = χ' r1' := by rw [← hmid, hχ'_pow]
        let c₀ : Bool := χ' r1'
        let χ : H.Dart → Bool := fun d ↦
          if h : d.edge ≠ d₁.edge then χ' (eD.symm ⟨d, h⟩) else c₀
        obtain ⟨hR1, hR2, hR3⟩ := hlift_rest χ' hχ' c₀
        refine ⟨χ, ?_, hR1, hR2, hR3⟩
        intro d
        dsimp only [χ]
        by_cases hd : d.edge ≠ d₁.edge
        · rw [dite_eq_left_of_eq_true (eq_true hd)]
          let x : H'.Dart := eD.symm ⟨d, hd⟩
          have hx_val : (eD x).1 = d := by simp [x]
          have hst := deleteEdgeDart_facePerm_step RH d₁ x
          dsimp only at hst
          change (RH.facePerm (eD x).1 = d₁ → (eD (RH'.facePerm x)).1 = RH.rot d₁) ∧
            (RH.facePerm (eD x).1 = d₁.symm → (eD (RH'.facePerm x)).1 = RH.rot d₁.symm) ∧
            ((RH.facePerm (eD x).1).edge ≠ d₁.edge →
              (eD (RH'.facePerm x)).1 = RH.facePerm (eD x).1) at hst
          rw [hx_val] at hst
          by_cases hfd : (RH.facePerm d).edge ≠ d₁.edge
          · rw [dite_eq_left_of_eq_true (eq_true hfd)]
            have hnext : eD.symm ⟨RH.facePerm d, hfd⟩ = RH'.facePerm x :=
              eD.injective (Subtype.ext (by
                rw [Equiv.apply_symm_apply]; exact (hst.2.2 hfd).symm))
            rw [hnext, hχ'.1 x]
          · rw [dite_eq_right_of_eq_false (eq_false hfd)]
            push Not at hfd
            rcases (dart_edge_eq_iff _ d₁).mp hfd with h1 | h1
            · have hnext : RH'.facePerm x = r1' :=
                eD.injective (Subtype.ext (by simpa [r1'] using hst.1 h1))
              have hstep := hχ'.1 x; rw [hnext] at hstep; exact hstep
            · have hnext : RH'.facePerm x = r2' :=
                eD.injective (Subtype.ext (by simpa [r2'] using hst.2.1 h1))
              have hstep := hχ'.1 x; rw [hnext, hc_eq] at hstep; exact hstep
        · rw [dite_eq_right_of_eq_false (eq_false hd)]
          push Not at hd
          rcases (dart_edge_eq_iff d d₁).mp hd with rfl | rfl
          · have hfp : RH.facePerm d₁ = RH.rot d₁.symm := rfl
            rw [hfp, dite_eq_left_of_eq_true (eq_true hr2_ne)]; exact hc_eq
          · have hfp : RH.facePerm d₁.symm = RH.rot d₁ := rfl
            rw [hfp, dite_eq_left_of_eq_true (eq_true hr1_ne)]
      · -- Subcase B: `d₁` is a bridge of `H`. Flip `χ'` on the component disjoint from `L`
        let vL : V := L.head hH'cl.1
        have hvL_mem : vL ∈ L := List.head_mem hH'cl.1
        have hnot_both : ¬ (H'.Reachable d₁.fst vL ∧ H'.Reachable d₁.snd vL) :=
          fun ⟨h1, h2⟩ ↦ hreach (h1.trans h2.symm)
        have hex_orient : ∃ d₀ : H.Dart, d₀.edge = d₁.edge ∧ ¬ H'.Reachable d₀.snd vL := by
          by_cases h2 : H'.Reachable d₁.snd vL
          · exact ⟨d₁.symm, d₁.edge_symm, fun h1 ↦ hnot_both ⟨h1, h2⟩⟩
          · exact ⟨d₁, rfl, h2⟩
        obtain ⟨d₀, hd₀_edge, hd₀_notL⟩ := hex_orient
        have hnot_r0 : ¬ H'.Reachable d₀.fst d₀.snd := by
          rcases (dart_edge_eq_iff d₀ d₁).mp hd₀_edge with hEq | hEq
          · rw [hEq]; exact hreach
          · rw [hEq]; exact fun h ↦ hreach h.symm
        let c_fst : Bool :=
          if h : (RH.rot d₀).edge ≠ d₁.edge then χ' (eD.symm ⟨RH.rot d₀, h⟩) else true
        let flipSnd : Bool := if h : (RH.rot d₀.symm).edge ≠ d₁.edge then
          !(χ' (eD.symm ⟨RH.rot d₀.symm, h⟩) == c_fst) else false
        let χ'adj : H'.Dart → Bool := fun x ↦
          if H'.Reachable x.fst d₀.snd then (if flipSnd then !χ' x else χ' x) else χ' x
        have hreach_symm : ∀ x : H'.Dart,
            H'.Reachable x.symm.fst d₀.snd ↔ H'.Reachable x.fst d₀.snd :=
          fun x ↦ ⟨fun h ↦ x.adj.reachable.trans h, fun h ↦ x.adj.symm.reachable.trans h⟩
        have hreach_face : ∀ x : H'.Dart,
            H'.Reachable (RH'.facePerm x).fst d₀.snd ↔ H'.Reachable x.fst d₀.snd := fun x ↦ by
          rw [RH'.fst_facePerm]; exact hreach_symm x
        have hnotL_of_reach : ∀ x : H'.Dart,
            H'.Reachable x.fst d₀.snd → x.edge ∉ cycleEdgeSet L := by
          intro x hxr hxL
          rcases hxL with ⟨⟨a, b⟩, ⟨i, hi, hp⟩, heq⟩
          have ha_mem : a ∈ L :=
            (show a = L[i]'hi from congrArg Prod.fst hp) ▸ List.getElem_mem hi
          have hxa : x.fst = a ∨ x.fst = b :=
            Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left x.fst x.snd)
          have hreach_a : H'.Reachable x.fst a := by
            rcases hxa with h1 | h1
            · exact h1 ▸ Reachable.rfl
            · have hab_eq : x.snd = a := by
                rcases Sym2.eq_iff.mp heq with ⟨_, hb2⟩ | ⟨_, hb2⟩
                · exact (x.adj.ne (h1.trans hb2.symm)).elim
                · exact hb2
              exact hab_eq ▸ x.adj.reachable
          exact hd₀_notL (hxr.symm.trans (hreach_a.trans
            (reachable_of_mem_isClosedSeqWalk hH'cl ha_mem hvL_mem)))
        have hχ'adj : IsCycleSide RH' L χ'adj := by
          refine ⟨fun x ↦ ?_, fun x hxL ↦ ?_, fun x hxL ↦ ?_, fun x hfwd ↦ ?_⟩
          · simp only [χ'adj, hreach_face x, hχ'.1 x]
          · simp only [χ'adj, hreach_symm x, hχ'.2.1 x hxL]
          · have hnr : ¬ H'.Reachable x.fst d₀.snd := fun h ↦ hnotL_of_reach x h hxL
            have hnr' : ¬ H'.Reachable x.symm.fst d₀.snd := mt (hreach_symm x).mp hnr
            dsimp only [χ'adj]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnr'),
              ite_eq_right_of_eq_false _ _ (eq_false hnr)]
            exact hχ'.2.2.1 x hxL
          · have hnr : ¬ H'.Reachable x.fst d₀.snd := fun h ↦
              hnotL_of_reach x h ⟨x.toProd, hfwd, rfl⟩
            dsimp only [χ'adj]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnr)]
            exact hχ'.2.2.2 x hfwd
        have hc_r0 : ∀ h : (RH.rot d₀).edge ≠ d₁.edge,
            χ'adj (eD.symm ⟨RH.rot d₀, h⟩) = c_fst := fun h ↦ by
          have hnr : ¬ H'.Reachable (eD.symm ⟨RH.rot d₀, h⟩).fst d₀.snd := by
            rw [show (eD.symm ⟨RH.rot d₀, h⟩).fst = d₀.fst from RH.fst_rot d₀]; exact hnot_r0
          dsimp only [χ'adj, c_fst]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnr), dite_eq_left_of_eq_true (eq_true h)]
        have hc_r0s : ∀ h : (RH.rot d₀.symm).edge ≠ d₁.edge,
            χ'adj (eD.symm ⟨RH.rot d₀.symm, h⟩) = c_fst := fun h ↦ by
          have hr : H'.Reachable (eD.symm ⟨RH.rot d₀.symm, h⟩).fst d₀.snd := by
            rw [show (eD.symm ⟨RH.rot d₀.symm, h⟩).fst = d₀.snd from RH.fst_rot d₀.symm]
          have hfl : flipSnd = !(χ' (eD.symm ⟨RH.rot d₀.symm, h⟩) == c_fst) :=
            dite_eq_left_of_eq_true (eq_true h)
          dsimp only [χ'adj]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
          simp only [hfl]
          generalize χ' (eD.symm ⟨RH.rot d₀.symm, h⟩) = b1; generalize c_fst = b2
          cases b1 <;> cases b2 <;> rfl
        let χ : H.Dart → Bool := fun d ↦
          if h : d.edge ≠ d₁.edge then χ'adj (eD.symm ⟨d, h⟩) else c_fst
        have hstep_d₀ : ∀ (x : H'.Dart),
            (RH.facePerm (eD x).1 = d₀ → (eD (RH'.facePerm x)).1 = RH.rot d₀) ∧
            (RH.facePerm (eD x).1 = d₀.symm → (eD (RH'.facePerm x)).1 = RH.rot d₀.symm) ∧
            ((RH.facePerm (eD x).1).edge ≠ d₁.edge →
              (eD (RH'.facePerm x)).1 = RH.facePerm (eD x).1) := fun x ↦ by
          have hst := deleteEdgeDart_facePerm_step RH d₁ x
          dsimp only at hst
          rcases (dart_edge_eq_iff d₀ d₁).mp hd₀_edge with hEq | hEq
          · rw [hEq]; exact hst
          · rw [hEq]; exact ⟨hst.2.1, by simpa using hst.1, hst.2.2⟩
        obtain ⟨hR1, hR2, hR3⟩ := hlift_rest χ'adj hχ'adj c_fst
        refine ⟨χ, ?_, hR1, hR2, hR3⟩
        intro d
        dsimp only [χ]
        by_cases hd : d.edge ≠ d₁.edge
        · rw [dite_eq_left_of_eq_true (eq_true hd)]
          let x : H'.Dart := eD.symm ⟨d, hd⟩
          have hx_val : (eD x).1 = d := by simp [x]
          have hst := hstep_d₀ x
          rw [hx_val] at hst
          by_cases hfd : (RH.facePerm d).edge ≠ d₁.edge
          · rw [dite_eq_left_of_eq_true (eq_true hfd)]
            have hnext : eD.symm ⟨RH.facePerm d, hfd⟩ = RH'.facePerm x :=
              eD.injective (Subtype.ext (by
                rw [Equiv.apply_symm_apply]; exact (hst.2.2 hfd).symm))
            rw [hnext, hχ'adj.1 x]
          · rw [dite_eq_right_of_eq_false (eq_false hfd)]
            push Not at hfd
            have hfd0 : (RH.facePerm d).edge = d₀.edge := hfd.trans hd₀_edge.symm
            rcases (dart_edge_eq_iff _ d₀).mp hfd0 with h1 | h1
            · have hr0_ne : (RH.rot d₀).edge ≠ d₁.edge := by
                rw [← hst.1 h1]; exact (eD (RH'.facePerm x)).2
              have hnext : RH'.facePerm x = eD.symm ⟨RH.rot d₀, hr0_ne⟩ :=
                eD.injective (Subtype.ext (by simpa using hst.1 h1))
              have hstep := hχ'adj.1 x; rw [hnext, hc_r0 hr0_ne] at hstep; exact hstep
            · have hr0s_ne : (RH.rot d₀.symm).edge ≠ d₁.edge := by
                rw [← hst.2.1 h1]; exact (eD (RH'.facePerm x)).2
              have hnext : RH'.facePerm x = eD.symm ⟨RH.rot d₀.symm, hr0s_ne⟩ :=
                eD.injective (Subtype.ext (by simpa using hst.2.1 h1))
              have hstep := hχ'adj.1 x; rw [hnext, hc_r0s hr0s_ne] at hstep; exact hstep
        · rw [dite_eq_right_of_eq_false (eq_false hd)]
          push Not at hd
          have hd0 : d.edge = d₀.edge := hd.trans hd₀_edge.symm
          rcases (dart_edge_eq_iff d d₀).mp hd0 with hdeq | hdeq
          · subst hdeq
            by_cases hfd : (RH.facePerm d).edge ≠ d₁.edge
            · rw [dite_eq_left_of_eq_true (eq_true hfd)]; exact hc_r0s hfd
            · rw [dite_eq_right_of_eq_false (eq_false hfd)]
          · subst hdeq
            by_cases hfd : (RH.facePerm d₀.symm).edge ≠ d₁.edge
            · rw [dite_eq_left_of_eq_true (eq_true hfd)]; exact hc_r0 hfd
            · rw [dite_eq_right_of_eq_false (eq_false hfd)]

end CycleSides

/-! ### 2. Side Propagation, Rotation Splits, and Crossing-Path Separation -/

section JordanConsequences

variable {V : Type*}

lemma mem_of_mem_cycleEdgeSet {L : List V} {u v : V} (h : s(u, v) ∈ cycleEdgeSet L) :
    u ∈ L ∧ v ∈ L := by
  rcases h with ⟨⟨a, b⟩, ⟨i, hi, hp⟩, heq⟩
  have ha_eq : a = L[i]'hi := congrArg Prod.fst hp
  have hb_eq : b = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp
  have ha : a ∈ L := ha_eq ▸ List.getElem_mem hi
  have hb : b ∈ L := hb_eq ▸ List.getElem_mem (Nat.mod_lt _ (by omega))
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb⟩
  · exact ⟨hb, ha⟩

lemma mem_cycleOrderedPairs_reverse {L : List V} {u v : V} :
    (u, v) ∈ cycleOrderedPairs L.reverse ↔ (v, u) ∈ cycleOrderedPairs L := by
  have himp : ∀ {M : List V} {a b : V},
      (a, b) ∈ cycleOrderedPairs M → (b, a) ∈ cycleOrderedPairs M.reverse := by
    rintro M a b ⟨i, hi, hp⟩
    have ha : a = M[i]'hi := congrArg Prod.fst hp
    have hb : b = M[(i + 1) % M.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp
    let j := M.length - 1 - (i + 1) % M.length
    have hj : j < M.reverse.length := by
      simp only [List.length_reverse]
      have := Nat.mod_lt (i + 1) (show 0 < M.length by omega)
      omega
    refine ⟨j, hj, Prod.ext ?_ ?_⟩
    · dsimp only; rw [List.getElem_reverse]
      have hidx : M.length - 1 - j = (i + 1) % M.length := by
        have := Nat.mod_lt (i + 1) (show 0 < M.length by omega)
        omega
      simp only [hidx]; exact hb
    · dsimp only; rw [List.getElem_reverse]
      have hidx : M.length - 1 - (j + 1) % M.length = i := by
        by_cases hlt : i + 1 < M.length
        · have hm : (i + 1) % M.length = i + 1 := Nat.mod_eq_of_lt hlt
          have hj_eq : j = M.length - 2 - i := by dsimp [j]; rw [hm]; omega
          have hj1 : (j + 1) % M.length = M.length - 1 - i := by
            rw [hj_eq, Nat.mod_eq_of_lt (by omega)]; omega
          rw [hj1]; omega
        · have hiL : i = M.length - 1 := by omega
          have hm : (i + 1) % M.length = 0 := by
            rw [hiL, Nat.sub_add_cancel (by omega), Nat.mod_self]
          have hj_eq : j = M.length - 1 := by dsimp [j]; rw [hm]; omega
          have hj1 : (j + 1) % M.length = 0 := by
            rw [hj_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
          rw [hj1]; omega
      simp only [List.length_reverse, hidx]; exact ha
  exact ⟨fun h ↦ by simpa using himp h, himp⟩

lemma cycleEdgeSet_reverse (L : List V) : cycleEdgeSet L.reverse = cycleEdgeSet L := by
  ext e
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨(b, a), mem_cycleOrderedPairs_reverse.mp hab, Sym2.eq_swap⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨(b, a), mem_cycleOrderedPairs_reverse.mpr hab, Sym2.eq_swap⟩

lemma IsCycleSide.rot_eq_of_not_mem {G : SimpleGraph V} {R : G.RotationScheme} {L : List V}
    {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ) {d : G.Dart}
    (hd : d.edge ∉ cycleEdgeSet L) : χ (R.rot d) = χ d := by
  change χ (R.facePerm d.symm) = χ d
  rw [hχ.1, hχ.2.1 d hd]

lemma IsCycleSide.rot_eq_not_of_mem {G : SimpleGraph V} {R : G.RotationScheme} {L : List V}
    {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ) {d : G.Dart}
    (hd : d.edge ∈ cycleEdgeSet L) : χ (R.rot d) = !χ d := by
  change χ (R.facePerm d.symm) = !χ d
  rw [hχ.1, hχ.2.2.1 d hd]

lemma IsCycleSide.eq_false_of_bwd {G : SimpleGraph V} {R : G.RotationScheme} {L : List V}
    {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ) {d : G.Dart}
    (hb : d.symm.toProd ∈ cycleOrderedPairs L) : χ d = false := by
  have he : d.edge ∈ cycleEdgeSet L := (dart_edge_mem_cycleEdgeSet_iff d).mpr (Or.inr hb)
  have h1 := hχ.2.2.1 d he
  have h2 := hχ.2.2.2 d.symm hb
  rw [h2] at h1
  cases hc : χ d
  · rfl
  · rw [hc] at h1; exact Bool.noConfusion h1

lemma IsCycleSide.rot_eq_false_of_fwd {G : SimpleGraph V} {R : G.RotationScheme} {L : List V}
    {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ) {d : G.Dart}
    (hf : d.toProd ∈ cycleOrderedPairs L) : χ (R.rot d) = false := by
  have he : d.edge ∈ cycleEdgeSet L := (dart_edge_mem_cycleEdgeSet_iff d).mpr (Or.inl hf)
  rw [hχ.rot_eq_not_of_mem he, hχ.2.2.2 d hf]; rfl

lemma IsCycleSide.rot_eq_true_of_bwd {G : SimpleGraph V} {R : G.RotationScheme} {L : List V}
    {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ) {d : G.Dart}
    (hb : d.symm.toProd ∈ cycleOrderedPairs L) : χ (R.rot d) = true := by
  change χ (R.facePerm d.symm) = true
  rw [hχ.1, hχ.2.2.2 d.symm hb]

/-- Reversing the cycle orientation negates the Jordan side coloring. -/
lemma IsCycleSide.reverse {G : SimpleGraph V} {R : G.RotationScheme} {L : List V}
    {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ) :
    IsCycleSide R L.reverse (fun d ↦ !χ d) := by
  refine ⟨fun d ↦ by dsimp only; rw [hχ.1], fun d hd ↦ ?_, fun d hd ↦ ?_, fun d hf ↦ ?_⟩
  · dsimp only; rw [cycleEdgeSet_reverse] at hd; rw [hχ.2.1 d hd]
  · dsimp only; rw [cycleEdgeSet_reverse] at hd; rw [hχ.2.2.1 d hd]
  · dsimp only
    have hb : d.symm.toProd ∈ cycleOrderedPairs L := mem_cycleOrderedPairs_reverse.mp hf
    rw [hχ.eq_false_of_bwd hb]; rfl

/-- At any vertex `v ∉ L`, all outgoing darts have the same Jordan side color. -/
lemma IsCycleSide.eq_of_fst_eq_of_not_mem {G : SimpleGraph V} {R : G.RotationScheme} {L : List V}
    {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ) {d₁ d₂ : G.Dart}
    (hfst : d₁.fst = d₂.fst) (hnot : d₁.fst ∉ L) : χ d₁ = χ d₂ := by
  have hrot_inv : ∀ d : G.Dart, d.fst = d₁.fst → χ (R.rot d) = χ d := fun d hd ↦
    hχ.rot_eq_of_not_mem fun hmem ↦ hnot (hd ▸ (mem_of_mem_cycleEdgeSet hmem).1)
  have hzpow : ∀ (z : ℤ) (d : G.Dart), d.fst = d₁.fst →
      ((R.rot ^ z) d).fst = d₁.fst ∧ χ ((R.rot ^ z) d) = χ d := by
    intro z
    refine Int.induction_on z ?_ ?_ ?_
    · intro d hd; simp [hd]
    · intro n ih d hd
      obtain ⟨hf, hc⟩ := ih d hd
      have hstep : (R.rot ^ ((n : ℤ) + 1)) d = R.rot ((R.rot ^ (n : ℤ)) d) := by
        rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
      rw [hstep, R.fst_rot, hf, hrot_inv _ hf, hc]
      exact ⟨rfl, rfl⟩
    · intro n ih d hd
      obtain ⟨hf, hc⟩ := ih d hd
      have hstep : (R.rot ^ (-(n : ℤ) - 1)) d = R.rot⁻¹ ((R.rot ^ (-(n : ℤ))) d) := by
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rw [hstep]
      have hfst' : (R.rot⁻¹ ((R.rot ^ (-(n : ℤ))) d)).fst = d₁.fst := by
        have h1 := R.fst_rot (R.rot⁻¹ ((R.rot ^ (-(n : ℤ))) d))
        rw [Equiv.Perm.inv_def, R.rot.apply_symm_apply] at h1
        exact h1.symm.trans hf
      have hcol' : χ (R.rot⁻¹ ((R.rot ^ (-(n : ℤ))) d)) = χ ((R.rot ^ (-(n : ℤ))) d) := by
        have h1 := hrot_inv (R.rot⁻¹ ((R.rot ^ (-(n : ℤ))) d)) hfst'
        rw [Equiv.Perm.inv_def, R.rot.apply_symm_apply] at h1
        exact h1.symm
      exact ⟨hfst', hcol'.trans hc⟩
  obtain ⟨z, hz⟩ := R.sameCycle_of_fst_eq hfst
  rw [← hz]
  exact (hzpow z d₁ rfl).2.symm

/-- Along any non-trivial walk whose edges avoid `cycleEdgeSet L` and whose internal vertices avoid
`L`, the initial outgoing dart and the reversed final dart have the same Jordan side color. -/
lemma IsCycleSide.eq_last_dart_of_walk {G : SimpleGraph V} {R : G.RotationScheme} {L : List V}
    {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ) :
    ∀ {u v : V} (p : G.Walk u v) (hp : p.darts ≠ []),
      (∀ e ∈ p.edges, e ∉ cycleEdgeSet L) →
      (∀ x ∈ p.support.tail.dropLast, x ∉ L) →
      χ (p.darts.head hp) = χ (p.darts.getLast hp).symm
  | _, _, .nil, hp, _, _ => (hp rfl).elim
  | u, v, .cons huv .nil, _, hedges, _ => by
    simp only [Walk.darts_cons, Walk.darts_nil, List.head_cons, List.getLast_singleton]
    exact (hχ.2.1 ⟨(u, v), huv⟩ (hedges s(u, v) (by simp))).symm
  | u, w, .cons (v := v) huv (.cons (v := z) hvz q), _, hedges, hint => by
    let p' : G.Walk v w := .cons hvz q
    have hp' : p'.darts ≠ [] := by simp [p']
    have hedges' : ∀ e ∈ p'.edges, e ∉ cycleEdgeSet L := fun e he ↦
      hedges e (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he)
    have hint' : ∀ x ∈ p'.support.tail.dropLast, x ∉ L := fun x hx ↦
      hint x (by
        have hsub : p'.support.tail.dropLast =
            (Walk.cons huv p').support.tail.dropLast.tail := by
          simp [p', List.dropLast_cons_of_ne_nil]
        rw [hsub] at hx
        exact List.mem_of_mem_tail hx)
    have hv_notL : v ∉ L := hint v (by simp [List.dropLast_cons_of_ne_nil])
    have ih := hχ.eq_last_dart_of_walk p' hp' hedges' hint'
    have hstep1 : χ ⟨(u, v), huv⟩ = χ (⟨(u, v), huv⟩ : G.Dart).symm :=
      (hχ.2.1 ⟨(u, v), huv⟩ (hedges s(u, v) (by simp))).symm
    have hstep2 : χ (⟨(u, v), huv⟩ : G.Dart).symm = χ (p'.darts.head hp') :=
      hχ.eq_of_fst_eq_of_not_mem (by simp [p']) hv_notL
    have hlast : (Walk.cons huv p').darts.getLast (by simp [p']) = p'.darts.getLast hp' := by
      simp [List.getLast_cons hp']
    simpa [p', hlast] using hstep1.trans (hstep2.trans ih)

/-- At a vertex `v` of a simple cycle `L`, the only outgoing darts whose edge lies in
`cycleEdgeSet L` are the unique forward dart `d_fwd` and unique backward dart `d_bwd`. -/
lemma dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd {G : SimpleGraph V} {L : List V}
    (hnd : L.Nodup) {d_bwd d_fwd d : G.Dart}
    (hfst_b : d_bwd.fst = d_fwd.fst) (hfst : d.fst = d_fwd.fst)
    (hfwd : d_fwd.toProd ∈ cycleOrderedPairs L) (hbwd : d_bwd.symm.toProd ∈ cycleOrderedPairs L)
    (hmem : d.edge ∈ cycleEdgeSet L) :
    d = d_fwd ∨ d = d_bwd := by
  rcases (dart_edge_mem_cycleEdgeSet_iff d).mp hmem with h1 | h2
  · left
    rcases h1 with ⟨i, hi, hp1⟩
    rcases hfwd with ⟨j, hj, hp2⟩
    have hij : i = j := hnd.getElem_inj_iff.mp
      ((congrArg Prod.fst hp1).symm.trans (hfst.trans (congrArg Prod.fst hp2)))
    subst hij
    exact Dart.ext _ _ (Prod.ext hfst ((congrArg Prod.snd hp1).trans (congrArg Prod.snd hp2).symm))
  · right
    rcases h2 with ⟨i, hi, hp1⟩
    rcases hbwd with ⟨j, hj, hp2⟩
    have hmod_eq : (i + 1) % L.length = (j + 1) % L.length := hnd.getElem_inj_iff.mp
      ((congrArg Prod.snd hp1).symm.trans
        ((hfst.trans hfst_b.symm).trans (congrArg Prod.snd hp2)))
    have hij : i = j := mod_succ_inj hi hj hmod_eq
    subst hij
    exact Dart.ext _ _ (Prod.ext (hfst.trans hfst_b.symm)
      ((congrArg Prod.fst hp1).trans (congrArg Prod.fst hp2).symm))

/-- Exact cyclic-interval color characterization at a cycle vertex `v`: starting from `d_bwd`,
applying `R.rot` yields `true` on `(d_bwd, d_fwd]` and `false` on `(d_fwd, d_bwd]`. -/
lemma IsCycleSide.rot_arc_colors [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    {L : List V} (hnd : L.Nodup) (hlen : 3 ≤ L.length) {χ : G.Dart → Bool}
    (hχ : IsCycleSide R L χ) {d_bwd d_fwd : G.Dart}
    (hfst : d_bwd.fst = d_fwd.fst)
    (hfwd : d_fwd.toProd ∈ cycleOrderedPairs L)
    (hbwd : d_bwd.symm.toProd ∈ cycleOrderedPairs L) :
    ∃ (k₁ k₂ : ℕ), 0 < k₁ ∧ 0 < k₂ ∧
      (R.rot ^ k₁) d_bwd = d_fwd ∧ (R.rot ^ k₂) d_fwd = d_bwd ∧
      (∀ m, 1 ≤ m → m ≤ k₁ → χ ((R.rot ^ m) d_bwd) = true) ∧
      (∀ m, 1 ≤ m → m ≤ k₂ → χ ((R.rot ^ m) d_fwd) = false) ∧
      (∀ m, 1 ≤ m → m < k₁ →
        (R.rot ^ m) d_bwd ≠ d_bwd ∧ (R.rot ^ m) d_bwd ≠ d_fwd) ∧
      (∀ m, 1 ≤ m → m < k₂ →
        (R.rot ^ m) d_fwd ≠ d_bwd ∧ (R.rot ^ m) d_fwd ≠ d_fwd) ∧
      (∀ d : G.Dart, d.fst = d_fwd.fst →
        (∃ m, 1 ≤ m ∧ m ≤ k₁ ∧ (R.rot ^ m) d_bwd = d) ∨
        (∃ m, 1 ≤ m ∧ m ≤ k₂ ∧ (R.rot ^ m) d_fwd = d)) := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hne_bf : d_bwd ≠ d_fwd := fun h ↦ by
    have h1 : d_fwd.symm.toProd ∈ cycleOrderedPairs L := h ▸ hbwd
    exact not_mem_cycleOrderedPairs_swap hnd hlen hfwd h1
  have hfst_pow : ∀ (m : ℕ) (d : G.Dart), ((R.rot ^ m) d).fst = d.fst := fun m d ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_rot, ih]
  have hex_pos : ∀ {a b : G.Dart},
      a.fst = b.fst → a ≠ b → ∃ k > 0, (R.rot ^ k) a = b := by
    intro a b hab hne
    obtain ⟨m, hm⟩ := (R.sameCycle_of_fst_eq hab).exists_nat_pow_eq
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      subst this; exact hne (by simpa using hm)
    exact ⟨m, hm_pos, hm⟩
  have hex1 := hex_pos hfst hne_bf
  have hex2 := hex_pos hfst.symm hne_bf.symm
  let k₁ := Nat.find hex1
  let k₂ := Nat.find hex2
  have hk1 : 0 < k₁ ∧ (R.rot ^ k₁) d_bwd = d_fwd := Nat.find_spec hex1
  have hk2 : 0 < k₂ ∧ (R.rot ^ k₂) d_fwd = d_bwd := Nat.find_spec hex2
  have hmid1 : ∀ m, 1 ≤ m → m < k₁ →
      (R.rot ^ m) d_bwd ≠ d_bwd ∧ (R.rot ^ m) d_bwd ≠ d_fwd := by
    intro m hm1 hmlt
    refine ⟨fun hfix ↦ ?_, fun hhit ↦ Nat.find_min hex1 hmlt ⟨by omega, hhit⟩⟩
    have hsub : (R.rot ^ (k₁ - m)) d_bwd = d_fwd := by
      have h1 : (R.rot ^ (k₁ - m)) ((R.rot ^ m) d_bwd) = (R.rot ^ k₁) d_bwd := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hfix, hk1.2] at h1; exact h1
    exact Nat.find_min hex1 (show k₁ - m < k₁ by omega) ⟨by omega, hsub⟩
  have hmid2 : ∀ m, 1 ≤ m → m < k₂ →
      (R.rot ^ m) d_fwd ≠ d_bwd ∧ (R.rot ^ m) d_fwd ≠ d_fwd := by
    intro m hm1 hmlt
    refine ⟨fun hhit ↦ Nat.find_min hex2 hmlt ⟨by omega, hhit⟩, fun hfix ↦ ?_⟩
    have hsub : (R.rot ^ (k₂ - m)) d_fwd = d_bwd := by
      have h1 : (R.rot ^ (k₂ - m)) ((R.rot ^ m) d_fwd) = (R.rot ^ k₂) d_fwd := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hfix, hk2.2] at h1; exact h1
    exact Nat.find_min hex2 (show k₂ - m < k₂ by omega) ⟨by omega, hsub⟩
  have hcol1 : ∀ m, 1 ≤ m → m ≤ k₁ → χ ((R.rot ^ m) d_bwd) = true := by
    intro m hm1 hmle
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm1) with rfl | hm_pos
      · rw [pow_one]; exact hχ.rot_eq_true_of_bwd hbwd
      · have ⟨hnb, hnf⟩ := hmid1 m hm_pos (by omega)
        have hnotmem : ((R.rot ^ m) d_bwd).edge ∉ cycleEdgeSet L := fun hmem ↦ by
          rcases dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd hnd hfst
            ((hfst_pow m d_bwd).trans hfst) hfwd hbwd hmem with h | h
          · exact hnf h
          · exact hnb h
        rw [pow_succ', Equiv.Perm.mul_apply, hχ.rot_eq_of_not_mem hnotmem, ih hm_pos (by omega)]
  have hcol2 : ∀ m, 1 ≤ m → m ≤ k₂ → χ ((R.rot ^ m) d_fwd) = false := by
    intro m hm1 hmle
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm1) with rfl | hm_pos
      · rw [pow_one]; exact hχ.rot_eq_false_of_fwd hfwd
      · have ⟨hnb, hnf⟩ := hmid2 m hm_pos (by omega)
        have hnotmem : ((R.rot ^ m) d_fwd).edge ∉ cycleEdgeSet L := fun hmem ↦ by
          rcases dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd hnd hfst
            (hfst_pow m d_fwd) hfwd hbwd hmem with h | h
          · exact hnf h
          · exact hnb h
        rw [pow_succ', Equiv.Perm.mul_apply, hχ.rot_eq_of_not_mem hnotmem, ih hm_pos (by omega)]
  have hcov : ∀ d : G.Dart, d.fst = d_fwd.fst →
      (∃ m, 1 ≤ m ∧ m ≤ k₁ ∧ (R.rot ^ m) d_bwd = d) ∨
      (∃ m, 1 ≤ m ∧ m ≤ k₂ ∧ (R.rot ^ m) d_fwd = d) := by
    intro d hd
    have hex_d : ∃ m > 0, (R.rot ^ m) d_bwd = d := by
      by_cases hdb : d = d_bwd
      · refine ⟨k₂ + k₁, by omega, ?_⟩
        rw [pow_add, Equiv.Perm.mul_apply, hk1.2, hk2.2, hdb]
      · exact hex_pos (hfst.trans hd.symm) (Ne.symm hdb)
    let m := Nat.find hex_d
    have hm : 0 < m ∧ (R.rot ^ m) d_bwd = d := Nat.find_spec hex_d
    by_cases hle1 : m ≤ k₁
    · exact Or.inl ⟨m, hm.1, hle1, hm.2⟩
    · right
      have hm_le : m ≤ k₁ + k₂ := by
        by_contra hgt
        have hsub : (R.rot ^ (m - (k₁ + k₂))) d_bwd = d := by
          have hper : (R.rot ^ (k₁ + k₂)) d_bwd = d_bwd := by
            rw [add_comm, pow_add, Equiv.Perm.mul_apply, hk1.2, hk2.2]
          have h1 : (R.rot ^ (m - (k₁ + k₂))) ((R.rot ^ (k₁ + k₂)) d_bwd) =
              (R.rot ^ m) d_bwd := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hper, hm.2] at h1; exact h1
        exact Nat.find_min hex_d (show m - (k₁ + k₂) < m by omega) ⟨by omega, hsub⟩
      refine ⟨m - k₁, by omega, by omega, ?_⟩
      rw [← hk1.2, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hm.2]
  exact ⟨k₁, k₂, hk1.1, hk2.1, hk1.2, hk2.2, hcol1, hcol2, hmid1, hmid2, hcov⟩

/-- If two simple cycles `L₁, L₂` share the same backward and forward darts at a vertex `v`,
their Jordan side colorings agree on all outgoing darts at `v`. -/
lemma IsCycleSide.eq_at_vertex_of_same_darts [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    {L₁ L₂ : List V} (hnd₁ : L₁.Nodup) (hlen₁ : 3 ≤ L₁.length)
    (hnd₂ : L₂.Nodup) (hlen₂ : 3 ≤ L₂.length)
    {χ₁ χ₂ : G.Dart → Bool} (hχ₁ : IsCycleSide R L₁ χ₁) (hχ₂ : IsCycleSide R L₂ χ₂)
    {d_bwd d_fwd : G.Dart} (hfst : d_bwd.fst = d_fwd.fst)
    (hfwd₁ : d_fwd.toProd ∈ cycleOrderedPairs L₁)
    (hbwd₁ : d_bwd.symm.toProd ∈ cycleOrderedPairs L₁)
    (hfwd₂ : d_fwd.toProd ∈ cycleOrderedPairs L₂)
    (hbwd₂ : d_bwd.symm.toProd ∈ cycleOrderedPairs L₂)
    {d : G.Dart} (hd : d.fst = d_fwd.fst) : χ₁ d = χ₂ d := by
  obtain ⟨k₁, k₂, hk1_pos, hk2_pos, hk1_eq, hk2_eq,
      hcol1₁, hcol2₁, hmid1₁, hmid2₁, hcov₁⟩ :=
    hχ₁.rot_arc_colors hnd₁ hlen₁ hfst hfwd₁ hbwd₁
  obtain ⟨j₁, j₂, hj1_pos, hj2_pos, hj1_eq, hj2_eq,
      hcol1₂, hcol2₂, hmid1₂, hmid2₂, _⟩ :=
    hχ₂.rot_arc_colors hnd₂ hlen₂ hfst hfwd₂ hbwd₂
  have hkj1 : k₁ = j₁ := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      exact (hmid1₁ j₁ hj1_pos (by omega)).2 hj1_eq
    · by_contra hgt
      exact (hmid1₂ k₁ hk1_pos (by omega)).2 hk1_eq
  have hkj2 : k₂ = j₂ := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      exact (hmid2₁ j₂ hj2_pos (by omega)).1 hj2_eq
    · by_contra hgt
      exact (hmid2₂ k₂ hk2_pos (by omega)).1 hk2_eq
  rcases hcov₁ d hd with ⟨m, hm1, hmle, rfl⟩ | ⟨m, hm1, hmle, rfl⟩
  · rw [hcol1₁ m hm1 hmle, hcol1₂ m hm1 (by omega)]
  · rw [hcol2₁ m hm1 hmle, hcol2₂ m hm1 (by omega)]

/-- If `L₁` has `(d_bwd, d_fwd)` at `v`, `L₂` has `(d_bwd, dP)` at `v`, and `dP` lies strictly
on the `true` side of `L₁` (`χ₁ dP = true`, `dP ≠ d_fwd`), then `χ₂ d_fwd = false`. -/
lemma IsCycleSide.eq_false_of_inner_fwd [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    {L₁ L₂ : List V} (hnd₁ : L₁.Nodup) (hlen₁ : 3 ≤ L₁.length)
    (hnd₂ : L₂.Nodup) (hlen₂ : 3 ≤ L₂.length)
    {χ₁ χ₂ : G.Dart → Bool} (hχ₁ : IsCycleSide R L₁ χ₁) (hχ₂ : IsCycleSide R L₂ χ₂)
    {d_bwd d_fwd dP : G.Dart}
    (hfst_f : d_bwd.fst = d_fwd.fst) (hfst_P : d_bwd.fst = dP.fst)
    (hfwd₁ : d_fwd.toProd ∈ cycleOrderedPairs L₁)
    (hbwd₁ : d_bwd.symm.toProd ∈ cycleOrderedPairs L₁)
    (hfwd₂ : dP.toProd ∈ cycleOrderedPairs L₂)
    (hbwd₂ : d_bwd.symm.toProd ∈ cycleOrderedPairs L₂)
    (hcolP : χ₁ dP = true) (hne_f : dP ≠ d_fwd) :
    χ₂ d_fwd = false := by
  obtain ⟨k₁, k₂, hk1_pos, _, hk1_eq, _, _, hcol2₁, hmid1₁, _, hcov₁⟩ :=
    hχ₁.rot_arc_colors hnd₁ hlen₁ hfst_f hfwd₁ hbwd₁
  obtain ⟨j₁, j₂, _, hj2_pos, _, hj2_eq, _, hcol2₂, _, _, _⟩ :=
    hχ₂.rot_arc_colors hnd₂ hlen₂ hfst_P hfwd₂ hbwd₂
  have hm_ex : ∃ m, 1 ≤ m ∧ m < k₁ ∧ (R.rot ^ m) d_bwd = dP := by
    rcases hcov₁ dP (hfst_P.symm.trans hfst_f) with
        ⟨m, hm1, hmle, hmeq⟩ | ⟨m, hm1, hmle, hmeq⟩
    · refine ⟨m, hm1, ?_, hmeq⟩
      by_contra hge
      have hmk : m = k₁ := by omega
      subst hmk
      exact hne_f (hmeq.symm.trans hk1_eq)
    · exfalso
      have hf := hcol2₁ m hm1 hmle
      rw [hmeq, hcolP] at hf
      exact Bool.noConfusion hf
  obtain ⟨m, hm1, hmlt, hmeq⟩ := hm_ex
  have hstep : (R.rot ^ (k₁ - m)) dP = d_fwd := by
    rw [← hmeq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hk1_eq]
  have hle_j2 : k₁ - m ≤ j₂ := by
    by_contra hgt
    have hfix : (R.rot ^ (j₂ + m)) d_bwd = d_bwd := by
      rw [pow_add, Equiv.Perm.mul_apply, hmeq, hj2_eq]
    exact (hmid1₁ (j₂ + m) (by omega) (by omega)).1 hfix
  rw [← hstep]
  exact hcol2₂ (k₁ - m) (by omega) hle_j2

private lemma walk_support_dropLast_cons {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.darts ≠ []) :
    p.support.dropLast = u :: p.support.tail.dropLast := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons _ q => simp [List.dropLast_cons_of_ne_nil]

private lemma walk_head_darts_fst {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.darts ≠ []) : (p.darts.head hp).fst = u := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons _ _ => rfl

private lemma walk_head_darts_edge_mem {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.darts ≠ []) : (p.darts.head hp).edge ∈ p.edges := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons _ _ => simp

private lemma walk_snd_getLast_darts {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : p.darts ≠ []), (p.darts.getLast hp).snd = v
  | _, _, .nil, hp => (hp rfl).elim
  | _, _, .cons _ .nil, _ => rfl
  | _, _, .cons _ (.cons h q), _ => by
    simp only [Walk.darts_cons, List.getLast_cons (List.cons_ne_nil _ _)]
    exact walk_snd_getLast_darts (.cons h q) (List.cons_ne_nil _ _)

private lemma walk_mem_support_of_mem_edges {G : SimpleGraph V} :
    ∀ {u v a b : V} (p : G.Walk u v), s(a, b) ∈ p.edges → a ∈ p.support ∧ b ∈ p.support
  | _, _, _, _, .nil, h => by simp at h
  | u, _, a, b, .cons (v := w) _ q, h => by
    simp only [Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hq
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp, by simp [Walk.start_mem_support]⟩
      · exact ⟨by simp [Walk.start_mem_support], by simp⟩
    · have ⟨ha, hb⟩ := walk_mem_support_of_mem_edges q hq
      exact ⟨by simp [ha], by simp [hb]⟩

private lemma walk_mem_support_cases {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.darts ≠ []) (hz : z ∈ p.support) :
    z = u ∨ z = v ∨ z ∈ p.support.tail.dropLast := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons _ q =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact Or.inl rfl
    · have hqlast : q.support = q.support.dropLast ++ [v] := by
        have h1 := (List.dropLast_append_getLast (Walk.support_ne_nil q)).symm
        rwa [Walk.getLast_support q] at h1
      rw [hqlast, List.mem_append, List.mem_singleton] at hzq
      rcases hzq with hdl | rfl
      · exact Or.inr (Or.inr (by simpa using hdl))
      · exact Or.inr (Or.inl rfl)

private lemma walk_second_vertex {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.darts ≠ []) (Lrem : List V) (hLrem : Lrem ≠ [])
    (hhd : Lrem.head hLrem = v) :
    ((p.support.dropLast ++ Lrem)[1]'(by
      have h1 : 1 ≤ p.support.dropLast.length := by
        rw [walk_support_dropLast_cons p hp]; simp
      have h2 : 1 ≤ Lrem.length := List.length_pos_iff_ne_nil.mpr hLrem
      rw [List.length_append]; omega)) = (p.darts.head hp).snd := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons _ q =>
    cases q with
    | nil =>
      rw [List.getElem_append_right (by simp)]
      simpa [List.getElem_zero] using hhd
    | cons _ _ =>
      rw [List.getElem_append_left (by simp [List.dropLast_cons_of_ne_nil])]
      simp [List.dropLast_cons_of_ne_nil]

private lemma walk_support_eq_cons_tail {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support = u :: w.support.tail := by cases w <;> rfl

/-- Extract a contiguous sub-walk along a simple cycle `L` from index `a` to index `b` (`a < b`). -/
lemma exists_cycle_arc_walk {G : SimpleGraph V} {L : List V}
    (hcl : G.IsClosedSeqWalk L) (hnd : L.Nodup) (hlen : 3 ≤ L.length)
    {a b : ℕ} (hab : a < b) (hb : b < L.length) :
    ∃ p : G.Walk (L[a]'(by omega)) (L[b]'hb), ∃ hp : p.darts ≠ [],
      (p.darts.head hp).toProd = (L[a]'(by omega), L[a + 1]'(by omega)) ∧
      (∀ x ∈ p.support.tail, ∃ k, ∃ hk : k < L.length, a < k ∧ k ≤ b ∧ x = L[k]'hk) ∧
      (∀ e ∈ p.edges, ∃ k, ∃ hk : k + 1 < L.length,
        a ≤ k ∧ k < b ∧ e = s(L[k]'(by omega), L[k + 1]'hk)) := by
  have hadj_step : ∀ (k : ℕ) (hk : k + 1 < L.length),
      G.Adj (L[k]'(by omega)) (L[k + 1]'hk) := fun k hk ↦
    cycleEdgeSet_subset_edgeSet hcl hnd hlen
      ⟨(L[k]'(by omega), L[k + 1]'hk),
        ⟨k, by omega, Prod.ext rfl (by simp [Nat.mod_eq_of_lt hk])⟩, rfl⟩
  suffices ∀ (d : ℕ) (a : ℕ) (hb' : a + d + 1 < L.length),
      ∃ p : G.Walk (L[a]'(by omega)) (L[a + d + 1]'hb'), ∃ hp : p.darts ≠ [],
        (p.darts.head hp).toProd = (L[a]'(by omega), L[a + 1]'(by omega)) ∧
        (∀ x ∈ p.support.tail,
          ∃ k, ∃ hk : k < L.length, a < k ∧ k ≤ a + d + 1 ∧ x = L[k]'hk) ∧
        (∀ e ∈ p.edges, ∃ k, ∃ hk : k + 1 < L.length,
          a ≤ k ∧ k < a + d + 1 ∧ e = s(L[k]'(by omega), L[k + 1]'hk)) by
    obtain ⟨p, hp, hhd, hsup, hedge⟩ := this (b - a - 1) a (by omega)
    let p' : G.Walk (L[a]'(by omega)) (L[b]'hb) := p.copy rfl (by congr 1; omega)
    have hp' : p'.darts ≠ [] := by simpa [p'] using hp
    refine ⟨p', hp', by simpa [p'] using hhd, fun x hx ↦ ?_, fun e he ↦ ?_⟩
    · rw [Walk.support_copy] at hx
      obtain ⟨k, hk, hka, hkb, rfl⟩ := hsup x hx
      exact ⟨k, hk, hka, by omega, rfl⟩
    · rw [Walk.edges_copy] at he
      obtain ⟨k, hk, hka, hkb, rfl⟩ := hedge e he
      exact ⟨k, hk, hka, by omega, rfl⟩
  intro d
  induction d with
  | zero =>
    intro a hb'
    refine ⟨.cons (hadj_step a (by omega)) .nil, by simp, rfl, fun x hx ↦ ?_, fun e he ↦ ?_⟩
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hx
      exact ⟨a + 1, by omega, by omega, le_rfl, hx⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      exact ⟨a, by omega, le_rfl, by omega, he⟩
  | succ d ih =>
    intro a hb'
    obtain ⟨q, _, _, hq_sup, hq_edge⟩ := ih (a + 1) (by omega)
    let q' : G.Walk (L[a + 1]'(by omega)) (L[a + (d + 1) + 1]'hb') :=
      q.copy rfl (by congr 1; omega)
    refine ⟨.cons (hadj_step a (by omega)) q', by simp, rfl, fun x hx ↦ ?_, fun e he ↦ ?_⟩
    · simp only [Walk.support_cons, List.tail_cons, q', Walk.support_copy] at hx
      rw [walk_support_eq_cons_tail q, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨a + 1, by omega, by omega, by omega, rfl⟩
      · obtain ⟨k, hk, hka, hkb, rfl⟩ := hq_sup x hx'
        exact ⟨k, hk, by omega, by omega, rfl⟩
    · simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨a, by omega, le_rfl, by omega, rfl⟩
      · rw [Walk.edges_copy] at he'
        obtain ⟨k, hk, hka, hkb, rfl⟩ := hq_edge e he'
        exact ⟨k, hk, by omega, by omega, rfl⟩

/-- Helper: two internally vertex-disjoint paths off a simple cycle `L` between alternating
quadruples cannot both leave `L` on the `true` side of a Jordan side coloring `χ`. -/
private lemma not_true_side_crossing_paths [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (hPM : R.IsPlanarMap) {L : List V} (hcl : G.IsClosedSeqWalk L) (hnd : L.Nodup)
    (hlen : 3 ≤ L.length) {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ)
    {i₁ i₂ i₃ i₄ : ℕ} (hi12 : i₁ < i₂) (hi23 : i₂ < i₃) (hi34 : i₃ < i₄)
    (hi4 : i₄ < L.length)
    (P : G.Walk (L[i₁]'(by omega)) (L[i₃]'(by omega))) (hP_path : P.IsPath)
    (hP_ne : P.darts ≠ [])
    (hP_edges : ∀ e ∈ P.edges, e ∉ cycleEdgeSet L)
    (hP_int : ∀ x ∈ P.support.tail.dropLast, x ∉ L)
    (Q : G.Walk (L[i₂]'(by omega)) (L[i₄]'hi4)) (hQ_ne : Q.darts ≠ [])
    (hQ_edges : ∀ e ∈ Q.edges, e ∉ cycleEdgeSet L)
    (hQ_int : ∀ x ∈ Q.support.tail.dropLast, x ∉ L)
    (hdisj : ∀ x ∈ P.support.tail.dropLast, x ∉ Q.support)
    (hP_true : χ (P.darts.head hP_ne) = true)
    (hQ_true : χ (Q.darts.head hQ_ne) = true) : False := by
  let Lrem : List V := L.drop i₃ ++ L.take i₁
  have hLrem_len : Lrem.length = (L.length - i₃) + i₁ := by
    simp only [Lrem, List.length_append, List.length_drop, List.length_take]; omega
  have hLrem_get : ∀ (t : ℕ) (ht : t < Lrem.length),
      Lrem[t]'ht = L[(i₃ + t) % L.length]'(Nat.mod_lt _ (by omega)) := by
    intro t ht
    by_cases hlt : t < L.length - i₃
    · rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
      congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [List.getElem_append_right (by simp; omega), List.getElem_take]
      congr 1
      rw [List.length_drop, show i₃ + t = (t - (L.length - i₃)) + L.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hLrem_ne : Lrem ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hhd_rem : Lrem.head hLrem_ne = L[i₃]'(by omega) := by
    rw [← List.getElem_zero (List.length_pos_iff_ne_nil.mpr hLrem_ne), hLrem_get 0 (by omega)]
    simp [Nat.mod_eq_of_lt (show i₃ < L.length by omega)]
  have hPdl_cons : P.support.dropLast = L[i₁]'(by omega) :: P.support.tail.dropLast :=
    walk_support_dropLast_cons P hP_ne
  have hPdl_ne : P.support.dropLast ≠ [] := by rw [hPdl_cons]; exact List.cons_ne_nil _ _
  have hPdl_len : 1 ≤ P.support.dropLast.length := List.length_pos_iff_ne_nil.mpr hPdl_ne
  let L' : List V := P.support.dropLast ++ Lrem
  have hL'_len : L'.length = P.support.dropLast.length + Lrem.length := List.length_append
  have hL'_ge3 : 3 ≤ L'.length := by omega
  have hL'_ne : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmem_Lrem_iff : ∀ x,
      x ∈ Lrem ↔ ∃ k, ∃ hk : k < L.length, (i₃ ≤ k ∨ k < i₁) ∧ x = L[k]'hk := by
    intro x
    constructor
    · intro hx
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [hLrem_get t ht]
      refine ⟨(i₃ + t) % L.length, Nat.mod_lt _ (by omega), ?_, rfl⟩
      by_cases hlt : t < L.length - i₃
      · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · right
        rw [show i₃ + t = (t - (L.length - i₃)) + L.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    · rintro ⟨k, hk, hord, rfl⟩
      rcases hord with hge | hlt
      · have ht : k - i₃ < Lrem.length := by omega
        have hget := hLrem_get (k - i₃) ht
        have hmod : (i₃ + (k - i₃)) % L.length = k := by
          rw [Nat.add_sub_cancel' hge, Nat.mod_eq_of_lt hk]
        simp only [hmod] at hget
        rw [← hget]; exact List.getElem_mem ht
      · have ht : (L.length - i₃) + k < Lrem.length := by omega
        have hget := hLrem_get ((L.length - i₃) + k) ht
        have hmod : (i₃ + ((L.length - i₃) + k)) % L.length = k := by
          rw [show i₃ + ((L.length - i₃) + k) = k + L.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod] at hget
        rw [← hget]; exact List.getElem_mem ht
  have hL'_nd : L'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hP_path.support_nodup.sublist (List.dropLast_sublist _), ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      dsimp only at hab
      rw [hLrem_get a ha, hLrem_get b hb] at hab
      have hmod : (i₃ + a) % L.length = (i₃ + b) % L.length := hnd.getElem_inj_iff.mp hab
      have hval : ∀ t, t < Lrem.length → (i₃ + t) % L.length =
          if t < L.length - i₃ then i₃ + t else t - (L.length - i₃) := by
        intro t ht
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · rw [show i₃ + t = (t - (L.length - i₃)) + L.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hval a ha, hval b hb] at hmod
      apply Fin.ext; dsimp only; split_ifs at hmod <;> omega
    · intro x hxP y hyR hxy
      subst hxy
      obtain ⟨k, hk, hord, rfl⟩ := (hmem_Lrem_iff x).mp hyR
      rw [hPdl_cons] at hxP
      rcases List.mem_cons.mp hxP with heq | hxint
      · have hki : k = i₁ := hnd.getElem_inj_iff.mp heq
        omega
      · exact hP_int _ hxint (List.getElem_mem hk)
  have hL'_cl : G.IsClosedSeqWalk L' := by
    have hP_chain : P.support.IsChain G.WalkStep :=
      P.isChain_adj_support.imp fun _ _ h ↦ Or.inr h
    have hsup : P.support = P.support.dropLast ++ [L[i₃]'(by omega)] := by
      have h1 := (List.dropLast_append_getLast (Walk.support_ne_nil P)).symm
      rwa [Walk.getLast_support P] at h1
    rw [hsup] at hP_chain
    have hPdl_chain : P.support.dropLast.IsChain G.WalkStep :=
      (List.isChain_append.mp hP_chain).1
    have hP_link : G.WalkStep (P.support.dropLast.getLast hPdl_ne) (Lrem.head hLrem_ne) := by
      rw [hhd_rem]
      exact (List.isChain_append.mp hP_chain).2.2 _ (List.getLast?_eq_some_getLast hPdl_ne) _ rfl
    have hLrem_chain : Lrem.IsChain G.WalkStep := by
      rw [List.isChain_iff_getElem]
      intro t ht
      rw [hLrem_get t (by omega), hLrem_get (t + 1) ht]
      let k := (i₃ + t) % L.length
      have hk : k < L.length := Nat.mod_lt _ (by omega)
      have hk1 : (k + 1) % L.length = (i₃ + (t + 1)) % L.length := by
        dsimp [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hpair : (L[k]'hk, L[(i₃ + (t + 1)) % L.length]'(Nat.mod_lt _ (by omega))) ∈
          cycleOrderedPairs L := ⟨k, hk, Prod.ext rfl (by simp only [hk1])⟩
      exact Or.inr (cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hpair, rfl⟩)
    refine ⟨hL'_ne, ?_, ?_⟩
    · exact List.isChain_append.mpr ⟨hPdl_chain, hLrem_chain, fun a ha b hb ↦ by
        rw [List.getLast?_eq_some_getLast hPdl_ne, Option.mem_some_iff] at ha
        rw [List.head?_eq_some_head hLrem_ne, Option.mem_some_iff] at hb
        subst ha hb; exact hP_link⟩
    · have hhd : L'.head hL'_ne = L[i₁]'(by omega) := by simp [L', hPdl_cons]
      have hlast :
          L'.getLast hL'_ne = L[(i₁ + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
        rw [List.getLast_append_of_ne_nil _ hLrem_ne, List.getLast_eq_getElem hLrem_ne,
          hLrem_get (Lrem.length - 1) (by omega)]
        congr 1; rw [show i₃ + (Lrem.length - 1) = i₁ + L.length - 1 by omega]
      rw [hhd, hlast]
      let k := (i₁ + L.length - 1) % L.length
      have hk : k < L.length := Nat.mod_lt _ (by omega)
      have hk1 : (k + 1) % L.length = i₁ := predMod_succ (by omega) (by omega)
      have hpair : (L[k]'hk, L[i₁]'(by omega)) ∈ cycleOrderedPairs L :=
        ⟨k, hk, Prod.ext rfl (by simp only [hk1])⟩
      exact Or.inr (cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hpair, rfl⟩).symm
  obtain ⟨χ', hχ'⟩ := hPM.exists_cycle_side hL'_cl hL'_nd hL'_ge3
  have hd1_fwd_pair : (L[i₁]'(by omega), L[i₁ + 1]'(by omega)) ∈ cycleOrderedPairs L :=
    ⟨i₁, by omega,
      Prod.ext rfl (by simp [Nat.mod_eq_of_lt (show i₁ + 1 < L.length by omega)])⟩
  let d1_fwd : G.Dart := ⟨(L[i₁]'(by omega), L[i₁ + 1]'(by omega)),
    cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hd1_fwd_pair, rfl⟩⟩
  let k_prev1 := (i₁ + L.length - 1) % L.length
  have hk_prev1 : k_prev1 < L.length := Nat.mod_lt _ (by omega)
  have hk_prev1_succ : (k_prev1 + 1) % L.length = i₁ := predMod_succ (by omega) (by omega)
  have hd1_bwd_L : (L[k_prev1]'hk_prev1, L[i₁]'(by omega)) ∈ cycleOrderedPairs L :=
    ⟨k_prev1, hk_prev1, Prod.ext rfl (by simp only [hk_prev1_succ])⟩
  let d1_bwd : G.Dart := ⟨(L[i₁]'(by omega), L[k_prev1]'hk_prev1),
    (cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hd1_bwd_L, rfl⟩).symm⟩
  have hd1_bwd_L' : d1_bwd.symm.toProd ∈ cycleOrderedPairs L' := by
    refine ⟨L'.length - 1, by omega, Prod.ext ?_ ?_⟩
    · have hlast : L'[L'.length - 1]'(by omega) = L[k_prev1]'hk_prev1 := by
        rw [List.getElem_append_right (by omega), hLrem_get _ (by omega)]
        congr 1
        rw [show i₃ + (L'.length - 1 - P.support.dropLast.length) = i₁ + L.length - 1 by omega]
      exact hlast.symm
    · have hmod : (L'.length - 1 + 1) % L'.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hmod]
      rw [List.getElem_append_left (by omega)]
      simp [hPdl_cons]; rfl
  let dP1 : G.Dart := P.darts.head hP_ne
  have hdP1_fst : dP1.fst = L[i₁]'(by omega) := walk_head_darts_fst P hP_ne
  have hdP1_L' : dP1.toProd ∈ cycleOrderedPairs L' := by
    refine ⟨0, by omega, ?_⟩
    have hmod : (0 + 1) % L'.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    refine Prod.ext ?_ ?_
    · rw [List.getElem_append_left (by omega)]
      simpa [hPdl_cons] using hdP1_fst
    · exact (walk_second_vertex P hP_ne Lrem hLrem_ne hhd_rem).symm
  have hdP1_ne_fwd : dP1 ≠ d1_fwd := fun heq ↦
    hP_edges dP1.edge (walk_head_darts_edge_mem P hP_ne) (heq ▸ ⟨_, hd1_fwd_pair, rfl⟩)
  -- Step 1: `χ' d1_fwd = false` by `eq_false_of_inner_fwd` at `L[i₁]`
  have hχ'_d1_fwd : χ' d1_fwd = false :=
    hχ.eq_false_of_inner_fwd (d_bwd := d1_bwd) (d_fwd := d1_fwd) hnd hlen hL'_nd hL'_ge3 hχ'
      rfl hdP1_fst.symm hd1_fwd_pair hd1_bwd_L hdP1_L' hd1_bwd_L' hP_true hdP1_ne_fwd
  -- Step 2: Walk along `L` from `L[i₁]` to `L[i₂]` to get `χ' (Q.darts.head hQ_ne) = false`
  obtain ⟨arc, harc_ne, harc_hd, harc_sup, harc_edges⟩ :=
    exists_cycle_arc_walk hcl hnd hlen hi12 (by omega)
  have hnot_mem_L'_of_mid : ∀ (k : ℕ), i₁ < k → ∀ (hk3 : k < i₃), L[k]'(by omega) ∉ L' := by
    intro k hk1 hk3 hmem
    rcases List.mem_append.mp hmem with hP | hR
    · rw [hPdl_cons] at hP
      rcases List.mem_cons.mp hP with heq | hint
      · have : k = i₁ := hnd.getElem_inj_iff.mp heq
        omega
      · exact hP_int _ hint (List.getElem_mem (by omega))
    · obtain ⟨j, hj, hord, heq⟩ := (hmem_Lrem_iff _).mp hR
      have : k = j := hnd.getElem_inj_iff.mp heq
      omega
  have harc_avoid_edges : ∀ e ∈ arc.edges, e ∉ cycleEdgeSet L' := by
    intro e he hmem
    obtain ⟨k, _, hk1, hk2, rfl⟩ := harc_edges e he
    exact hnot_mem_L'_of_mid (k + 1) (by omega) (by omega) (mem_of_mem_cycleEdgeSet hmem).2
  have harc_avoid_int : ∀ x ∈ arc.support.tail.dropLast, x ∉ L' := by
    intro x hx
    obtain ⟨k, _, hk1, hk2, rfl⟩ := harc_sup x (List.dropLast_subset _ hx)
    exact hnot_mem_L'_of_mid k hk1 (by omega)
  have hχ'_arc := hχ'.eq_last_dart_of_walk arc harc_ne harc_avoid_edges harc_avoid_int
  have harc_hd_eq : arc.darts.head harc_ne = d1_fwd := Dart.ext _ _ harc_hd
  rw [harc_hd_eq, hχ'_d1_fwd] at hχ'_arc
  have hlast_arc_fst : (arc.darts.getLast harc_ne).symm.fst = L[i₂]'(by omega) :=
    walk_snd_getLast_darts arc harc_ne
  have hQ_hd_fst : (Q.darts.head hQ_ne).fst = L[i₂]'(by omega) := walk_head_darts_fst Q hQ_ne
  have hχ'_Q1 : χ' (Q.darts.head hQ_ne) = false := by
    have h1 := hχ'.eq_of_fst_eq_of_not_mem (hlast_arc_fst.trans hQ_hd_fst.symm)
      (hlast_arc_fst.symm ▸ hnot_mem_L'_of_mid i₂ hi12 hi23)
    exact h1.symm.trans hχ'_arc.symm
  -- Step 3: Walk along `Q` to `L[i₄]` to get `χ' (Q.darts.getLast hQ_ne).symm = false`
  have hQ_avoid_int : ∀ x ∈ Q.support.tail.dropLast, x ∉ L' := by
    intro x hx hmem
    rcases List.mem_append.mp hmem with hP | hR
    · rw [hPdl_cons] at hP
      rcases List.mem_cons.mp hP with rfl | hPint
      · exact hQ_int _ hx (List.getElem_mem (by omega))
      · exact hdisj x hPint (List.mem_of_mem_tail (List.dropLast_subset _ hx))
    · obtain ⟨k, hk, _, rfl⟩ := (hmem_Lrem_iff x).mp hR
      exact hQ_int _ hx (List.getElem_mem hk)
  have hQ_avoid_edges : ∀ e ∈ Q.edges, e ∉ cycleEdgeSet L' := by
    intro e he hmem
    rcases hmem with ⟨⟨a, b⟩, ⟨j, hj, hp⟩, rfl⟩
    have ha_eq : a = L'[j]'hj := congrArg Prod.fst hp
    have hb_eq : b = L'[(j + 1) % L'.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp
    have ha_mem : a ∈ L' := ha_eq ▸ List.getElem_mem hj
    have hb_mem : b ∈ L' := hb_eq ▸ List.getElem_mem (Nat.mod_lt _ (by omega))
    obtain ⟨ha_Q, hb_Q⟩ := walk_mem_support_of_mem_edges Q he
    have hmem_end : ∀ z ∈ Q.support, z ∈ L' → z = L[i₄]'hi4 := by
      intro z hzQ hzL'
      rcases walk_mem_support_cases Q hQ_ne hzQ with rfl | rfl | hint
      · exact (hnot_mem_L'_of_mid i₂ hi12 hi23 hzL').elim
      · rfl
      · exact (hQ_avoid_int z hint hzL').elim
    have ha4 : a = L[i₄]'hi4 := hmem_end a ha_Q ha_mem
    have hb4 : b = L[i₄]'hi4 := hmem_end b hb_Q hb_mem
    have hnotdiag : ¬ (s(a, b) : Sym2 V).IsDiag :=
      G.not_isDiag_of_mem_edgeSet (Q.edges_subset_edgeSet he)
    exact hnotdiag (Sym2.mk_isDiag_iff.mpr (ha4.trans hb4.symm))
  have hχ'_Q2 : χ' (Q.darts.getLast hQ_ne).symm = false :=
    (hχ'.eq_last_dart_of_walk Q hQ_ne hQ_avoid_edges hQ_avoid_int).symm.trans hχ'_Q1
  -- Step 4: At `L[i₄]`, `L` and `L'` share both `d4_bwd` and `d4_fwd`, so `χ' = χ` there
  have hd4_bwd_L : (L[i₄ - 1]'(by omega), L[i₄]'hi4) ∈ cycleOrderedPairs L :=
    ⟨i₄ - 1, by omega, Prod.ext rfl (by
      have : (i₄ - 1 + 1) % L.length = i₄ := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi4]
      simp only [this])⟩
  have hd4_fwd_L : (L[i₄]'hi4, L[(i₄ + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈
      cycleOrderedPairs L := ⟨i₄, hi4, rfl⟩
  let d4_bwd : G.Dart := ⟨(L[i₄]'hi4, L[i₄ - 1]'(by omega)),
    (cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hd4_bwd_L, rfl⟩).symm⟩
  let d4_fwd : G.Dart := ⟨(L[i₄]'hi4, L[(i₄ + 1) % L.length]'(Nat.mod_lt _ (by omega))),
    cycleEdgeSet_subset_edgeSet hcl hnd hlen ⟨_, hd4_fwd_L, rfl⟩⟩
  let idx4 := P.support.dropLast.length + (i₄ - i₃)
  have hidx4_lt : idx4 < L'.length := by omega
  have hL'_at_idx4 : L'[idx4]'hidx4_lt = L[i₄]'hi4 := by
    rw [List.getElem_append_right (by omega), hLrem_get _ (by omega)]
    simp only [show i₃ + (idx4 - P.support.dropLast.length) = i₄ by omega, Nat.mod_eq_of_lt hi4]
  have hd4_bwd_L' : d4_bwd.symm.toProd ∈ cycleOrderedPairs L' := by
    refine ⟨idx4 - 1, by omega, Prod.ext ?_ ?_⟩
    · rw [List.getElem_append_right (by omega), hLrem_get _ (by omega)]
      simp only [show i₃ + (idx4 - 1 - P.support.dropLast.length) = i₄ - 1 by omega,
        Nat.mod_eq_of_lt (show i₄ - 1 < L.length by omega)]
      rfl
    · have hmod : (idx4 - 1 + 1) % L'.length = idx4 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hidx4_lt]
      simp only [hmod, hL'_at_idx4]; rfl
  have hd4_fwd_L' : d4_fwd.toProd ∈ cycleOrderedPairs L' := by
    refine ⟨idx4, hidx4_lt, Prod.ext hL'_at_idx4.symm ?_⟩
    by_cases hnext : idx4 + 1 < L'.length
    · simp only [Nat.mod_eq_of_lt hnext]
      rw [List.getElem_append_right (by omega), hLrem_get _ (by omega)]
      simp only [show i₃ + (idx4 + 1 - P.support.dropLast.length) = i₄ + 1 by omega]; rfl
    · have hi4_last : i₄ = L.length - 1 := by omega
      have hi1_zero : i₁ = 0 := by omega
      have hmod1 : (idx4 + 1) % L'.length = 0 := by
        rw [show idx4 + 1 = L'.length by omega, Nat.mod_self]
      have hmod2 : (i₄ + 1) % L.length = 0 := by
        rw [hi4_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
      change L[(i₄ + 1) % L.length]'_ = L'[(idx4 + 1) % L'.length]'_
      simp only [hmod1, hmod2]
      rw [List.getElem_append_left (by omega)]
      simp [hPdl_cons, hi1_zero]
  have hQ2_fst : (Q.darts.getLast hQ_ne).symm.fst = d4_fwd.fst := walk_snd_getLast_darts Q hQ_ne
  have hcol_eq : χ (Q.darts.getLast hQ_ne).symm = χ' (Q.darts.getLast hQ_ne).symm :=
    hχ.eq_at_vertex_of_same_darts (d_bwd := d4_bwd) (d_fwd := d4_fwd) hnd hlen hL'_nd hL'_ge3 hχ'
      rfl hd4_fwd_L hd4_bwd_L hd4_fwd_L' hd4_bwd_L' hQ2_fst
  have hQ2_true : χ (Q.darts.getLast hQ_ne).symm = true :=
    (hχ.eq_last_dart_of_walk Q hQ_ne hQ_edges hQ_int).symm.trans hQ_true
  rw [hQ2_true, hχ'_Q2] at hcol_eq
  exact Bool.noConfusion hcol_eq

/-- **Non-Crossing Paths Theorem**: in a finite genus-0 planar map `(G, R)`, no two internally
vertex-disjoint paths off a simple cycle `L` between an alternating quadruple
`L[i₁], L[i₂], L[i₃], L[i₄]` can lie on the same side of `L`. -/
theorem RotationScheme.IsPlanarMap.not_same_side_crossing_paths [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hPM : R.IsPlanarMap) {L : List V} (hcl : G.IsClosedSeqWalk L)
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) {χ : G.Dart → Bool} (hχ : IsCycleSide R L χ)
    {i₁ i₂ i₃ i₄ : ℕ} (hi12 : i₁ < i₂) (hi23 : i₂ < i₃) (hi34 : i₃ < i₄)
    (hi4 : i₄ < L.length)
    (P : G.Walk (L[i₁]'(by omega)) (L[i₃]'(by omega))) (hP_path : P.IsPath)
    (hP_ne : P.darts ≠ [])
    (hP_edges : ∀ e ∈ P.edges, e ∉ cycleEdgeSet L)
    (hP_int : ∀ x ∈ P.support.tail.dropLast, x ∉ L)
    (Q : G.Walk (L[i₂]'(by omega)) (L[i₄]'hi4)) (hQ_path : Q.IsPath) (hQ_ne : Q.darts ≠ [])
    (hQ_edges : ∀ e ∈ Q.edges, e ∉ cycleEdgeSet L)
    (hQ_int : ∀ x ∈ Q.support.tail.dropLast, x ∉ L)
    (hdisj : ∀ x ∈ P.support.tail.dropLast, x ∉ Q.support) :
    χ (P.darts.head hP_ne) ≠ χ (Q.darts.head hQ_ne) := by
  intro hsame
  cases hcol : χ (P.darts.head hP_ne)
  · -- Both on `false` side: apply `not_true_side_crossing_paths` to reversed cycle and paths
    have hQ_false : χ (Q.darts.head hQ_ne) = false := hsame.symm.trans hcol
    let j₁ := L.length - 1 - i₄
    let j₂ := L.length - 1 - i₃
    let j₃ := L.length - 1 - i₂
    let j₄ := L.length - 1 - i₁
    have hj4 : j₄ < L.reverse.length := by simp only [List.length_reverse]; omega
    have hQrev_eq1 : L[i₄]'hi4 = L.reverse[j₁]'(by simp; omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hQrev_eq2 : L[i₂]'(by omega) = L.reverse[j₃]'(by simp; omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hPrev_eq1 : L[i₃]'(by omega) = L.reverse[j₂]'(by simp; omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hPrev_eq2 : L[i₁]'(by omega) = L.reverse[j₄]'hj4 := by
      rw [List.getElem_reverse]; congr 1; omega
    let Q' : G.Walk (L.reverse[j₁]'(by simp; omega)) (L.reverse[j₃]'(by simp; omega)) :=
      Q.reverse.copy hQrev_eq1 hQrev_eq2
    let P' : G.Walk (L.reverse[j₂]'(by simp; omega)) (L.reverse[j₄]'hj4) :=
      P.reverse.copy hPrev_eq1 hPrev_eq2
    have hQ'_ne : Q'.darts ≠ [] := by simp [Q', Walk.darts_reverse, hQ_ne]
    have hP'_ne : P'.darts ≠ [] := by simp [P', Walk.darts_reverse, hP_ne]
    have hrev_int : ∀ {u v : V} (w : G.Walk u v),
        w.reverse.support.tail.dropLast = w.support.tail.dropLast.reverse := fun w ↦ by
      rw [Walk.support_reverse, List.tail_reverse, List.dropLast_reverse, List.tail_dropLast]
    have hQ'_hd : (fun d ↦ !χ d) (Q'.darts.head hQ'_ne) = true := by
      have hhd : Q'.darts.head hQ'_ne = (Q.darts.getLast hQ_ne).symm := by
        simp only [Q', Walk.darts_copy, Walk.darts_reverse, List.head_reverse, List.getLast_map]
      dsimp only
      rw [hhd, ← hχ.eq_last_dart_of_walk Q hQ_ne hQ_edges hQ_int, hQ_false]; rfl
    have hP'_hd : (fun d ↦ !χ d) (P'.darts.head hP'_ne) = true := by
      have hhd : P'.darts.head hP'_ne = (P.darts.getLast hP_ne).symm := by
        simp only [P', Walk.darts_copy, Walk.darts_reverse, List.head_reverse, List.getLast_map]
      dsimp only
      rw [hhd, ← hχ.eq_last_dart_of_walk P hP_ne hP_edges hP_int, hcol]; rfl
    have hQ'_path : Q'.IsPath := by
      rw [Walk.isPath_def, Walk.support_copy]; exact hQ_path.reverse.support_nodup
    exact not_true_side_crossing_paths hPM hcl.reverse (List.nodup_reverse.mpr hnd)
      (by simpa using hlen) hχ.reverse (i₁ := j₁) (i₂ := j₂) (i₃ := j₃) (i₄ := j₄)
      (by omega) (by omega) (by omega) hj4 Q' hQ'_path hQ'_ne
      (fun e he ↦ by
        rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse] at he
        rw [cycleEdgeSet_reverse]; exact hQ_edges e he)
      (fun x hx ↦ by
        rw [Walk.support_copy, hrev_int, List.mem_reverse] at hx
        simpa using hQ_int x hx)
      P' hP'_ne
      (fun e he ↦ by
        rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse] at he
        rw [cycleEdgeSet_reverse]; exact hP_edges e he)
      (fun x hx ↦ by
        rw [Walk.support_copy, hrev_int, List.mem_reverse] at hx
        simpa using hP_int x hx)
      (fun x hxQ hxP ↦ by
        rw [Walk.support_copy, hrev_int, List.mem_reverse] at hxQ
        rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hxP
        have hx_notL : x ∉ L := hQ_int x hxQ
        rcases walk_mem_support_cases P hP_ne hxP with rfl | rfl | hx_intP
        · exact hx_notL (List.getElem_mem (by omega))
        · exact hx_notL (List.getElem_mem (by omega))
        · exact hdisj x hx_intP (List.mem_of_mem_tail (List.dropLast_subset _ hxQ)))
      hQ'_hd hP'_hd
  · exact not_true_side_crossing_paths hPM hcl hnd hlen hχ hi12 hi23 hi34 hi4
      P hP_path hP_ne hP_edges hP_int Q hQ_ne hQ_edges hQ_int hdisj hcol (hsame.symm.trans hcol)

end JordanConsequences

end SimpleGraph
