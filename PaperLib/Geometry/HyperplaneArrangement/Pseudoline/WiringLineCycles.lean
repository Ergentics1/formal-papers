module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.WiringRealization
public import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringGraph
public import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringCellulation

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# Line Cycles and Closed-Subset Multiplicity Bounds for Wiring Diagrams

This module assigns each geometric edge and dart of `PaperLib.LineArrangement.wiringGraph W` to
its ambient pseudoline in `Fin (n + 1)`, proves that `wiringGraph W` has no self-loops and that
every line `a : Fin (n + 1)` forms a single connected `2`-regular cycle of geometric edges on
the vertices of `W.lineEquiv a`, and deduces closed-subset forcing and multiplicity lower bounds
for `2`-cycles and `3`-cycles under standard Lean axioms.

## Main definitions

- `PaperLib.LineArrangement.geomEdgeLine`, `PaperLib.LineArrangement.dartLine`: pseudoline index
  assignment in `Fin (n + 1)` for geometric edges and darts of `wiringGraph W`.
- `PaperLib.LineArrangement.geomEdgeIncident`, `PaperLib.LineArrangement.geomEdgeOtherEnd`:
  endpoint incidence and opposite-endpoint involution for geometric edges.
- `PaperLib.LineArrangement.LineAdj`: symmetric adjacency along geometric edges lying on line `a`.

## Main results

- `PaperLib.LineArrangement.wiringSegSrc_ne_wiringSegTgt`,
  `PaperLib.LineArrangement.wiringSrc_ne_wiringTgt`: `wiringGraph W` has no self-loops.
- `PaperLib.LineArrangement.mem_lineEquiv_of_incident`: incident endpoints of a geometric edge on
  line `a` lie on `W.lineEquiv a`.
- `PaperLib.LineArrangement.card_incident_geomEdge_on_line`,
  `PaperLib.LineArrangement.card_incident_geomEdge_on_line_of_notMem`,
  `PaperLib.LineArrangement.lineAdj_connected`: exact `2`-regularity and connectivity of the
  cycle of geometric edges along every pseudoline `a : Fin (n + 1)`.
- `PaperLib.LineArrangement.mem_of_closed_line_edges`: every nonempty vertex subset closed under
  at least two `a`-edges per vertex contains all vertices on line `a`.
- `PaperLib.LineArrangement.exists_high_multiplicity_of_two_cycle_on_line`,
  `PaperLib.LineArrangement.exists_high_multiplicity_of_three_cycle_on_line`: multiplicity lower
  bounds at the remaining vertex of a closed `2`- or `3`-vertex cycle on line `a` whose other
  vertices have line multiplicity `2`.

## References

- B. Grünbaum, *Arrangements and Spreads*, CBMS Reg. Conf. Ser. Math. 10, AMS, 1972.
- I. N. Shnurnikov, *A $t_k$ inequality for arrangements of pseudolines*, Discrete Comput. Geom. 55
  (2016), 284–296, Section 2.
-/

public section

open LineArrangement TauCeti

namespace PaperLib.LineArrangement

/-- Local decidable equality on `W.VertexIndex` for finite vertex-link and cycle counting. -/
local instance instDecidableEqVertexIndex {n : ℕ} {W : WiringDiagram n} :
    DecidableEq W.VertexIndex :=
  inferInstanceAs (DecidableEq (Fin W.numEvents ⊕ ↥(Set.range W.slope)))

section LineAssignment

/-- Pseudoline index in `Fin (n + 1)` to which a geometric edge of `wiringGraph W` belongs:
affine wire segments map to `i.castSucc`, while segments on infinity map to `Fin.last n`. -/
@[expose] def geomEdgeLine {n : ℕ} (W : WiringDiagram n) : WiringGeomEdge W → Fin (n + 1)
  | .initSeg i => i.castSucc
  | .eventSeg _ i _ => i.castSucc
  | .infSeg _ => Fin.last n

/-- Line index of an initial wire segment `initSeg i`. -/
@[simp] theorem geomEdgeLine_initSeg {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    geomEdgeLine W (.initSeg i) = i.castSucc := rfl

/-- Line index of an event wire segment `eventSeg t i hi`. -/
@[simp] theorem geomEdgeLine_eventSeg {n : ℕ} (W : WiringDiagram n)
    (t : Fin W.numEvents) (i : Fin n) (hi : W.inEvent t i) :
    geomEdgeLine W (.eventSeg t i hi) = i.castSucc := rfl

/-- Line index of an infinity segment `infSeg k`. -/
@[simp] theorem geomEdgeLine_infSeg {n : ℕ} (W : WiringDiagram n)
    (k : Fin (slopeFinset W).card) :
    geomEdgeLine W (.infSeg k) = Fin.last n := rfl

/-- Pseudoline index in `Fin (n + 1)` to which a dart of `wiringGraph W` belongs. -/
@[expose] def dartLine {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) : Fin (n + 1) :=
  geomEdgeLine W d.1

/-- Line index of a dart `(g, b)`. -/
@[simp] theorem dartLine_mk {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W) (b : Bool) :
    dartLine W (g, b) = geomEdgeLine W g := rfl

/-- Reversing a dart preserves its pseudoline assignment. -/
@[simp] theorem dartLine_wiringRev {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) :
    dartLine W (wiringRev W d) = dartLine W d := rfl

end LineAssignment

section NoSelfLoopsAndIncidence

/-- Every geometric edge of `wiringGraph W` has distinct endpoints. -/
theorem wiringSegSrc_ne_wiringSegTgt {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W) :
    wiringSegSrc W g ≠ wiringSegTgt W g := by
  cases g with
  | initSeg i =>
    intro h
    cases h
  | eventSeg t i hi =>
    rw [wiringSegSrc_eventSeg]
    cases hnext : nextAfter W t (W.permAt (t.val + 1) i) with
    | none =>
      rw [wiringSegTgt_eventSeg_none W hi hnext]
      intro h
      cases h
    | some t' =>
      rw [wiringSegTgt_eventSeg_some W hi hnext]
      intro h
      have ht : t = t' := Sum.inl.inj h
      subst ht
      have hlt := ((nextAfter_eq_some_iff W t (W.permAt (t.val + 1) i) t).mp hnext).2.1
      exact Nat.lt_irrefl _ hlt
  | infSeg k =>
    intro h
    have hk : k = finRotate (slopeFinset W).card k :=
      (slopeFun_eq_iff W).mp (Sum.inr.inj h)
    have hval := congrArg Fin.val hk
    rw [Fin.coe_finRotate_eq_ite] at hval
    have hM := two_le_slopeCard W
    split_ifs at hval <;> omega

/-- Every dart of `wiringGraph W` has distinct source and target vertices. -/
theorem wiringSrc_ne_wiringTgt {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) :
    wiringSrc W d ≠ wiringTgt W d := by
  rcases d with ⟨g, _ | _⟩
  · exact (wiringSegSrc_ne_wiringSegTgt W g).symm
  · exact wiringSegSrc_ne_wiringSegTgt W g

/-- Incidence predicate asserting that vertex `v` is an endpoint of geometric edge `g`. -/
def geomEdgeIncident {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W)
    (v : W.VertexIndex) : Prop :=
  wiringSegSrc W g = v ∨ wiringSegTgt W g = v

/-- Logical characterization of `geomEdgeIncident`. -/
@[grind =]
theorem geomEdgeIncident_iff {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W)
    (v : W.VertexIndex) :
    geomEdgeIncident W g v ↔ wiringSegSrc W g = v ∨ wiringSegTgt W g = v :=
  Iff.rfl

/-- Every geometric edge is incident to its forward source endpoint. -/
@[simp] theorem geomEdgeIncident_src {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W) :
    geomEdgeIncident W g (wiringSegSrc W g) :=
  Or.inl rfl

/-- Every geometric edge is incident to its forward target endpoint. -/
@[simp] theorem geomEdgeIncident_tgt {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W) :
    geomEdgeIncident W g (wiringSegTgt W g) :=
  Or.inr rfl

/-- Decidability of geometric edge–vertex incidence in `wiringGraph W`. -/
instance instDecidableGeomEdgeIncident {n : ℕ} (W : WiringDiagram n)
    (g : WiringGeomEdge W) (v : W.VertexIndex) :
    Decidable (geomEdgeIncident W g v) :=
  decidable_of_iff (wiringSegSrc W g = v ∨ wiringSegTgt W g = v) (geomEdgeIncident_iff W g v).symm

/-- Opposite endpoint of geometric edge `g` relative to vertex `v`. -/
def geomEdgeOtherEnd {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W)
    (v : W.VertexIndex) : W.VertexIndex :=
  if wiringSegSrc W g = v then wiringSegTgt W g else wiringSegSrc W g

/-- Opposite endpoint from the forward source is the forward target. -/
@[simp] theorem geomEdgeOtherEnd_src {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W) :
    geomEdgeOtherEnd W g (wiringSegSrc W g) = wiringSegTgt W g := by
  simp [geomEdgeOtherEnd]

/-- Opposite endpoint from the forward target is the forward source. -/
@[simp] theorem geomEdgeOtherEnd_tgt {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W) :
    geomEdgeOtherEnd W g (wiringSegTgt W g) = wiringSegSrc W g := by
  simp [geomEdgeOtherEnd, wiringSegSrc_ne_wiringSegTgt W g]

/-- The opposite endpoint `geomEdgeOtherEnd W g v` is always distinct from `v`. -/
theorem geomEdgeOtherEnd_ne {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W)
    (v : W.VertexIndex) : geomEdgeOtherEnd W g v ≠ v := by
  dsimp only [geomEdgeOtherEnd]
  split_ifs with h
  · rw [← h]
    exact (wiringSegSrc_ne_wiringSegTgt W g).symm
  · exact h

/-- The opposite endpoint `geomEdgeOtherEnd W g v` is always incident to `g`. -/
theorem geomEdgeOtherEnd_mem {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W)
    (v : W.VertexIndex) : geomEdgeIncident W g (geomEdgeOtherEnd W g v) := by
  dsimp only [geomEdgeOtherEnd]
  split_ifs
  · exact geomEdgeIncident_tgt W g
  · exact geomEdgeIncident_src W g

/-- Applying `geomEdgeOtherEnd W g` twice to an incident vertex recovers that vertex. -/
theorem geomEdgeOtherEnd_invol {n : ℕ} (W : WiringDiagram n) {g : WiringGeomEdge W}
    {v : W.VertexIndex} (hv : geomEdgeIncident W g v) :
    geomEdgeOtherEnd W g (geomEdgeOtherEnd W g v) = v := by
  rcases (geomEdgeIncident_iff W g v).mp hv with rfl | rfl
  · rw [geomEdgeOtherEnd_src, geomEdgeOtherEnd_tgt]
  · rw [geomEdgeOtherEnd_tgt, geomEdgeOtherEnd_src]

/-- Symmetry of the opposite-endpoint relation between two incident vertices of `g`. -/
theorem geomEdgeOtherEnd_eq_iff_of_incident {n : ℕ} (W : WiringDiagram n)
    {g : WiringGeomEdge W} {u v : W.VertexIndex}
    (hu : geomEdgeIncident W g u) (hv : geomEdgeIncident W g v) :
    geomEdgeOtherEnd W g u = v ↔ geomEdgeOtherEnd W g v = u := by
  constructor <;> intro h
  · rw [← h, geomEdgeOtherEnd_invol W hu]
  · rw [← h, geomEdgeOtherEnd_invol W hv]

/-- If vertex `v` is incident to geometric edge `g`, then `v` lies on the pseudoline
`W.lineEquiv (geomEdgeLine W g)`. -/
theorem mem_lineEquiv_of_incident {n : ℕ} (W : WiringDiagram n)
    {g : WiringGeomEdge W} {v : W.VertexIndex} (hv : geomEdgeIncident W g v) :
    (W.vertexEquiv v).1 ∈ (W.lineEquiv (geomEdgeLine W g)).1 := by
  cases g with
  | initSeg i =>
    rw [geomEdgeLine_initSeg]
    rcases (geomEdgeIncident_iff W (.initSeg i) v).mp hv with h | h
    · rw [wiringSegSrc_initSeg] at h
      subst h
      exact (W.mem_vertexEquiv_iff _ i.castSucc).mpr (Or.inr ⟨i, rfl, rfl⟩)
    · rw [wiringSegTgt_initSeg] at h
      subst h
      exact (W.mem_vertexEquiv_iff _ i.castSucc).mpr ⟨i, rfl, firstEvent_inEvent W i⟩
  | eventSeg t i hi =>
    rw [geomEdgeLine_eventSeg]
    rcases (geomEdgeIncident_iff W (.eventSeg t i hi) v).mp hv with h | h
    · rw [wiringSegSrc_eventSeg] at h
      subst h
      exact (W.mem_vertexEquiv_iff _ i.castSucc).mpr ⟨i, rfl, hi⟩
    · cases hnext : nextAfter W t (W.permAt (t.val + 1) i) with
      | none =>
        rw [wiringSegTgt_eventSeg_none W hi hnext] at h
        subst h
        exact (W.mem_vertexEquiv_iff _ i.castSucc).mpr (Or.inr ⟨i, rfl, rfl⟩)
      | some t' =>
        rw [wiringSegTgt_eventSeg_some W hi hnext] at h
        subst h
        have ht_mem :=
          (mem_slotEvents_iff W (W.permAt (t.val + 1) i)).mpr
            ((inEvent_iff_permAt_succ W t i).mp hi)
        have hi' := (permAt_eq_of_nextAfter W ht_mem hnext).2.1
        rw [Equiv.symm_apply_apply] at hi'
        exact (W.mem_vertexEquiv_iff _ i.castSucc).mpr ⟨i, rfl, hi'⟩
  | infSeg k =>
    rw [geomEdgeLine_infSeg]
    rcases (geomEdgeIncident_iff W (.infSeg k) v).mp hv with h | h
    · rw [wiringSegSrc_infSeg] at h
      subst h
      exact (W.mem_vertexEquiv_iff _ (Fin.last n)).mpr (Or.inl rfl)
    · rw [wiringSegTgt_infSeg] at h
      subst h
      exact (W.mem_vertexEquiv_iff _ (Fin.last n)).mpr (Or.inl rfl)

/-- The geometric edge underlying a dart is incident to the dart's source vertex. -/
theorem incident_geomEdge_of_dart_src {n : ℕ} (W : WiringDiagram n)
    {d : WiringDart W} {v : W.VertexIndex} (h : (wiringGraph W).src d = v) :
    geomEdgeIncident W d.1 v := by
  rcases d with ⟨g, _ | _⟩
  · exact Or.inr h
  · exact Or.inl h

/-- The geometric edge underlying a dart is incident to the dart's target vertex. -/
theorem incident_geomEdge_of_dart_tgt {n : ℕ} (W : WiringDiagram n)
    {d : WiringDart W} {v : W.VertexIndex} (h : (wiringGraph W).tgt d = v) :
    geomEdgeIncident W d.1 v := by
  rcases d with ⟨g, _ | _⟩
  · exact Or.inl h
  · exact Or.inr h

end NoSelfLoopsAndIncidence

section LineCycles

private lemma card_subtype_eq_two_of_pair {α : Type*} {P : α → Prop} (x₁ x₂ : α)
    (hne : x₁ ≠ x₂) (h : ∀ x : α, P x ↔ x = x₁ ∨ x = x₂) :
    Nat.card {x : α // P x} = 2 := by
  classical
  let eqv : {x : α // P x} ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = x₁)
      invFun := fun
        | true => ⟨x₁, (h x₁).mpr (Or.inl rfl)⟩
        | false => ⟨x₂, (h x₂).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases (h x).mp hx with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun
        | true => by simp
        | false => by simp [hne.symm] }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma geomEdgeLine_wireIncomingGeomEdge {n : ℕ} (W : WiringDiagram n)
    (t : Fin W.numEvents) (i : Fin n) (hi : W.inEvent t i) :
    geomEdgeLine W (wireIncomingGeomEdge W t i hi) = i.castSucc := by
  cases hprev : prevInSlot W t (W.permAt t.val i) with
  | none => rw [wireIncomingGeomEdge_eq_initSeg W hi hprev, geomEdgeLine_initSeg]
  | some t' =>
    have ht_mem := (mem_slotEvents_iff W (W.permAt t.val i)).mpr ((W.inEvent_iff t i).mp hi)
    have hstep := (permAt_succ_eq_of_prevInSlot W ht_mem hprev).2.1
    rw [Equiv.symm_apply_apply] at hstep
    rw [wireIncomingGeomEdge_eq_eventSeg W hi hprev hstep, geomEdgeLine_eventSeg]

/-- Symmetric adjacency relation on `W.VertexIndex` along geometric edges belonging to line
`a : Fin (n + 1)`. -/
def LineAdj {n : ℕ} (W : WiringDiagram n) (a : Fin (n + 1)) (u v : W.VertexIndex) : Prop :=
  ∃ g : WiringGeomEdge W, geomEdgeLine W g = a ∧
    ((wiringSegSrc W g = u ∧ wiringSegTgt W g = v) ∨
      (wiringSegSrc W g = v ∧ wiringSegTgt W g = u))

/-- Logical characterization of `LineAdj`. -/
theorem lineAdj_iff {n : ℕ} (W : WiringDiagram n) (a : Fin (n + 1))
    (u v : W.VertexIndex) :
    LineAdj W a u v ↔
      ∃ g : WiringGeomEdge W, geomEdgeLine W g = a ∧
        ((wiringSegSrc W g = u ∧ wiringSegTgt W g = v) ∨
          (wiringSegSrc W g = v ∧ wiringSegTgt W g = u)) :=
  Iff.rfl

/-- Symmetry of `LineAdj W a`. -/
theorem LineAdj.symm {n : ℕ} (W : WiringDiagram n) {a : Fin (n + 1)}
    {u v : W.VertexIndex} (h : LineAdj W a u v) : LineAdj W a v u := by
  obtain ⟨g, hline, hdir⟩ := h
  exact ⟨g, hline, hdir.symm⟩

/-- Every vertex lying on line `a : Fin (n + 1)` is incident to exactly `2` geometric edges of
line `a`. -/
theorem card_incident_geomEdge_on_line {n : ℕ} (W : WiringDiagram n)
    {a : Fin (n + 1)} {v : W.VertexIndex}
    (hv : (W.vertexEquiv v).1 ∈ (W.lineEquiv a).1) :
    Nat.card {g : WiringGeomEdge W // geomEdgeLine W g = a ∧ geomEdgeIncident W g v} = 2 := by
  cases a using Fin.lastCases with
  | last =>
    rcases v with t | s
    · exfalso
      obtain ⟨i, hi, _⟩ := (W.mem_vertexEquiv_iff (Sum.inl t) (Fin.last n)).mp hv
      exact (Fin.castSucc_lt_last i).ne hi.symm
    · let k₀ : Fin (slopeFinset W).card := slopeIndex W s.1
      let k₁ : Fin (slopeFinset W).card := (finRotate (slopeFinset W).card).symm k₀
      have hk₀ : slopeFun W k₀ = s := slopeFun_slopeIndex W s.2
      have hk₁ : slopeFun W (finRotate (slopeFinset W).card k₁) = s := by
        dsimp only [k₁]
        rw [Equiv.apply_symm_apply, hk₀]
      let g₁ : WiringGeomEdge W := .infSeg k₀
      let g₂ : WiringGeomEdge W := .infSeg k₁
      have hne : g₁ ≠ g₂ := by
        intro h
        dsimp only [g₁, g₂] at h
        have hk_eq : k₀ = k₁ := WiringGeomEdge.infSeg.inj h
        have hrot : slopeFun W k₀ = slopeFun W (finRotate (slopeFinset W).card k₀) := by
          rw [hk₀, ← hk₁, ← hk_eq]
        exact wiringSegSrc_ne_wiringSegTgt W (.infSeg k₀) (congrArg Sum.inr hrot)
      refine card_subtype_eq_two_of_pair g₁ g₂ hne fun g ↦ ⟨fun ⟨hl, hi⟩ ↦ ?_, ?_⟩
      · cases g with
        | initSeg i =>
          rw [geomEdgeLine_initSeg] at hl
          exact False.elim ((Fin.castSucc_lt_last i).ne hl)
        | eventSeg _ i _ =>
          rw [geomEdgeLine_eventSeg] at hl
          exact False.elim ((Fin.castSucc_lt_last i).ne hl)
        | infSeg k =>
          rcases (geomEdgeIncident_iff W (.infSeg k) (Sum.inr s)).mp hi with hsrc | htgt
          · rw [wiringSegSrc_infSeg] at hsrc
            have hk : k = k₀ := (slopeFun_eq_iff W).mp (Sum.inr.inj hsrc |>.trans hk₀.symm)
            exact Or.inl (by simp [g₁, hk])
          · rw [wiringSegTgt_infSeg] at htgt
            have hk : k = k₁ := (finRotate _).injective
              ((slopeFun_eq_iff W).mp (Sum.inr.inj htgt |>.trans hk₁.symm))
            exact Or.inr (by simp [g₂, hk])
      · rintro (rfl | rfl)
        · refine ⟨geomEdgeLine_infSeg W k₀, Or.inl ?_⟩
          rw [wiringSegSrc_infSeg, hk₀]
        · refine ⟨geomEdgeLine_infSeg W k₁, Or.inr ?_⟩
          rw [wiringSegTgt_infSeg, hk₁]
  | cast i =>
    rcases v with t | s
    · have hi_ev : W.inEvent t i := by
        obtain ⟨j, hj, hj_ev⟩ := (W.mem_vertexEquiv_iff (Sum.inl t) i.castSucc).mp hv
        exact Fin.castSucc_injective n hj ▸ hj_ev
      let g₁ : WiringGeomEdge W := wireIncomingGeomEdge W t i hi_ev
      let g₂ : WiringGeomEdge W := .eventSeg t i hi_ev
      have hne : g₁ ≠ g₂ := fun h ↦ by
        dsimp only [g₁, g₂] at h
        exact wiringSegSrc_ne_wiringSegTgt W (.eventSeg t i hi_ev)
          (rfl.trans (h ▸ wireIncomingGeomEdge_tgt W t i hi_ev).symm)
      refine card_subtype_eq_two_of_pair g₁ g₂ hne fun g ↦ ⟨fun ⟨hl, hinc⟩ ↦ ?_, ?_⟩
      · cases g with
        | initSeg j =>
          rw [geomEdgeLine_initSeg] at hl
          obtain rfl := Fin.castSucc_injective n hl
          rcases (geomEdgeIncident_iff W (.initSeg j) (Sum.inl t)).mp hinc with h | h
          · rw [wiringSegSrc_initSeg] at h; cases h
          · rw [wiringSegTgt_initSeg] at h
            have hfirst : firstEvent W j = t := Sum.inl.inj h
            have hprev : prevInSlot W t (W.permAt t.val j) = none := by
              rw [prevInSlot_eq_none_iff, permAt_le_firstEvent W j hfirst.symm.le]
              exact fun u hu ↦ hfirst ▸ firstEvent_le_of_mem_slotEvents W j hu
            exact Or.inl (wireIncomingGeomEdge_eq_initSeg W hi_ev hprev).symm
        | eventSeg t' j hj =>
          rw [geomEdgeLine_eventSeg] at hl
          obtain rfl := Fin.castSucc_injective n hl
          rcases (geomEdgeIncident_iff W (.eventSeg t' j hj) (Sum.inl t)).mp hinc with h | h
          · rw [wiringSegSrc_eventSeg] at h
            obtain rfl := Sum.inl.inj h
            exact Or.inr rfl
          · cases hnext : nextAfter W t' (W.permAt (t'.val + 1) j) with
            | none =>
              rw [wiringSegTgt_eventSeg_none W hj hnext] at h; cases h
            | some t'' =>
              rw [wiringSegTgt_eventSeg_some W hj hnext] at h
              obtain rfl := Sum.inl.inj h
              have ht'_mem :=
                (mem_slotEvents_iff W (W.permAt (t'.val + 1) j)).mpr
                  ((inEvent_iff_permAt_succ W t' j).mp hj)
              have hstep := permAt_eq_of_nextAfter W ht'_mem hnext
              rw [Equiv.symm_apply_apply] at hstep
              have hprev : prevInSlot W t'' (W.permAt t''.val j) = some t' := by
                rw [hstep.1]
                exact hstep.2.2
              exact Or.inl (wireIncomingGeomEdge_eq_eventSeg W hi_ev hprev hj).symm
        | infSeg k =>
          rw [geomEdgeLine_infSeg] at hl
          exact False.elim ((Fin.castSucc_lt_last i).ne hl.symm)
      · rintro (rfl | rfl)
        · exact ⟨geomEdgeLine_wireIncomingGeomEdge W t i hi_ev,
            Or.inr (wireIncomingGeomEdge_tgt W t i hi_ev)⟩
        · exact ⟨geomEdgeLine_eventSeg W t i hi_ev, Or.inl rfl⟩
    · have hi_sl : W.slope i = s.1 := by
        rcases (W.mem_vertexEquiv_iff (Sum.inr s) i.castSucc).mp hv with hlast | ⟨j, hj, hj_sl⟩
        · exact False.elim ((Fin.castSucc_lt_last i).ne hlast)
        · exact Fin.castSucc_injective n hj ▸ hj_sl
      let g₁ : WiringGeomEdge W := .initSeg i
      let g₂ : WiringGeomEdge W := .eventSeg (lastEvent W i) i (lastEvent_inEvent W i)
      have hne : g₁ ≠ g₂ := fun h ↦ by
        dsimp only [g₁, g₂] at h
        cases h
      refine card_subtype_eq_two_of_pair g₁ g₂ hne fun g ↦ ⟨fun ⟨hl, hinc⟩ ↦ ?_, ?_⟩
      · cases g with
        | initSeg j =>
          rw [geomEdgeLine_initSeg] at hl
          obtain rfl := Fin.castSucc_injective n hl
          exact Or.inl rfl
        | eventSeg t j hj =>
          rw [geomEdgeLine_eventSeg] at hl
          obtain rfl := Fin.castSucc_injective n hl
          rcases (geomEdgeIncident_iff W (.eventSeg t j hj) (Sum.inr s)).mp hinc with h | h
          · rw [wiringSegSrc_eventSeg] at h; cases h
          · cases hnext : nextAfter W t (W.permAt (t.val + 1) j) with
            | some t' =>
              rw [wiringSegTgt_eventSeg_some W hj hnext] at h; cases h
            | none =>
              have ht : t = lastEvent W j := (nextAfter_eq_none_iff_eq_lastEvent W hj).mp hnext
              subst ht
              exact Or.inr rfl
        | infSeg k =>
          rw [geomEdgeLine_infSeg] at hl
          exact False.elim ((Fin.castSucc_lt_last i).ne hl.symm)
      · rintro (rfl | rfl)
        · refine ⟨geomEdgeLine_initSeg W i, Or.inl ?_⟩
          rw [wiringSegSrc_initSeg]
          exact congrArg Sum.inr (Subtype.ext hi_sl)
        · refine ⟨geomEdgeLine_eventSeg W (lastEvent W i) i (lastEvent_inEvent W i), Or.inr ?_⟩
          rw [wiringSegTgt_eventSeg_none W (lastEvent_inEvent W i) (nextAfter_lastEvent W i)]
          exact congrArg Sum.inr (Subtype.ext hi_sl)

/-- Every vertex not lying on line `a : Fin (n + 1)` is incident to `0` geometric edges of
line `a`. -/
theorem card_incident_geomEdge_on_line_of_notMem {n : ℕ} (W : WiringDiagram n)
    {a : Fin (n + 1)} {v : W.VertexIndex}
    (hv : (W.vertexEquiv v).1 ∉ (W.lineEquiv a).1) :
    Nat.card {g : WiringGeomEdge W // geomEdgeLine W g = a ∧ geomEdgeIncident W g v} = 0 := by
  have : IsEmpty {g : WiringGeomEdge W // geomEdgeLine W g = a ∧ geomEdgeIncident W g v} :=
    ⟨fun ⟨g, hl, hinc⟩ ↦ hv (hl ▸ mem_lineEquiv_of_incident W hinc)⟩
  exact Nat.card_of_isEmpty

private lemma reflTransGen_lineAdj_symm {n : ℕ} (W : WiringDiagram n) (a : Fin (n + 1))
    {u v : W.VertexIndex} (h : Relation.ReflTransGen (LineAdj W a) u v) :
    Relation.ReflTransGen (LineAdj W a) v u := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih => exact .trans (.single hbc.symm) ih

/-- Any two vertices lying on the same pseudoline `a : Fin (n + 1)` are connected by a path of
geometric edges belonging to line `a`. -/
theorem lineAdj_connected {n : ℕ} (W : WiringDiagram n) (a : Fin (n + 1))
    {u v : W.VertexIndex}
    (hu : (W.vertexEquiv u).1 ∈ (W.lineEquiv a).1)
    (hv : (W.vertexEquiv v).1 ∈ (W.lineEquiv a).1) :
    Relation.ReflTransGen (LineAdj W a) u v := by
  cases a using Fin.lastCases with
  | last =>
    let v₀ : W.VertexIndex := Sum.inr (slopeFun W ⟨0, by have := two_le_slopeCard W; omega⟩)
    have hreach : ∀ w : W.VertexIndex, (W.vertexEquiv w).1 ∈ (W.lineEquiv (Fin.last n)).1 →
        Relation.ReflTransGen (LineAdj W (Fin.last n)) v₀ w := by
      intro w hw
      rcases w with t | s
      · exfalso
        obtain ⟨i, hi, _⟩ := (W.mem_vertexEquiv_iff (Sum.inl t) (Fin.last n)).mp hw
        exact (Fin.castSucc_lt_last i).ne hi.symm
      · have hwalk : ∀ (m : ℕ) (hm : m < (slopeFinset W).card),
            Relation.ReflTransGen (LineAdj W (Fin.last n)) v₀
              (Sum.inr (slopeFun W ⟨m, hm⟩)) := by
          intro m
          induction m with
          | zero =>
            intro hm
            exact .refl
          | succ m ih =>
            intro hm
            have hm_lt : m < (slopeFinset W).card := by omega
            have hrot : finRotate (slopeFinset W).card ⟨m, hm_lt⟩ = ⟨m + 1, hm⟩ := by
              apply Fin.ext
              rw [Fin.coe_finRotate_eq_ite]
              dsimp only
              split_ifs <;> omega
            have hadj : LineAdj W (Fin.last n)
                (Sum.inr (slopeFun W ⟨m, hm_lt⟩)) (Sum.inr (slopeFun W ⟨m + 1, hm⟩)) := by
              refine ⟨.infSeg ⟨m, hm_lt⟩, geomEdgeLine_infSeg W _, Or.inl ⟨rfl, ?_⟩⟩
              rw [wiringSegTgt_infSeg, hrot]
            exact .tail (ih hm_lt) hadj
        let k := (slopeEquiv W).symm s
        have hk : slopeFun W k = s := (slopeEquiv W).apply_symm_apply s
        simpa [hk] using hwalk k.val k.isLt
    exact (reflTransGen_lineAdj_symm W (Fin.last n) (hreach u hu)).trans (hreach v hv)
  | cast i =>
    let v₀ : W.VertexIndex := Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩
    have hreach_inl : ∀ (k : ℕ) (t : Fin W.numEvents),
        t.val = k → W.inEvent t i →
          Relation.ReflTransGen (LineAdj W i.castSucc) v₀ (Sum.inl t) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro t ht_eq hi
        let g := wireIncomingGeomEdge W t i hi
        have hgl := geomEdgeLine_wireIncomingGeomEdge W t i hi
        have hgt := wireIncomingGeomEdge_tgt W t i hi
        cases hprev : prevInSlot W t (W.permAt t.val i) with
        | none =>
          have hg_eq : g = .initSeg i := wireIncomingGeomEdge_eq_initSeg W hi hprev
          have hgs : wiringSegSrc W g = v₀ := by rw [hg_eq, wiringSegSrc_initSeg]
          exact .single ⟨g, hgl, Or.inl ⟨hgs, hgt⟩⟩
        | some t' =>
          have hspec := (prevInSlot_eq_some_iff W t (W.permAt t.val i) t').mp hprev
          have ht_mem :=
            (mem_slotEvents_iff W (W.permAt t.val i)).mpr ((W.inEvent_iff t i).mp hi)
          have hstep := (permAt_succ_eq_of_prevInSlot W ht_mem hprev).2.1
          rw [Equiv.symm_apply_apply] at hstep
          have hg_eq : g = .eventSeg t' i hstep := wireIncomingGeomEdge_eq_eventSeg W hi hprev hstep
          have hgs : wiringSegSrc W g = Sum.inl t' := by rw [hg_eq, wiringSegSrc_eventSeg]
          have hp := ih t'.val (ht_eq ▸ hspec.2.1) t' rfl hstep
          exact .tail hp ⟨g, hgl, Or.inl ⟨hgs, hgt⟩⟩
    have hreach : ∀ w : W.VertexIndex, (W.vertexEquiv w).1 ∈ (W.lineEquiv i.castSucc).1 →
        Relation.ReflTransGen (LineAdj W i.castSucc) v₀ w := by
      intro w hw
      rcases w with t | s
      · obtain ⟨j, hj, hj_ev⟩ := (W.mem_vertexEquiv_iff (Sum.inl t) i.castSucc).mp hw
        exact hreach_inl t.val t rfl (Fin.castSucc_injective n hj ▸ hj_ev)
      · rcases (W.mem_vertexEquiv_iff (Sum.inr s) i.castSucc).mp hw with hlast | ⟨j, hj, hj_sl⟩
        · exact False.elim ((Fin.castSucc_lt_last i).ne hlast)
        · have hs : s = ⟨W.slope i, ⟨i, rfl⟩⟩ :=
            Subtype.ext ((Fin.castSucc_injective n hj ▸ hj_sl).symm)
          rw [hs]
    exact (reflTransGen_lineAdj_symm W i.castSucc (hreach u hu)).trans (hreach v hv)

/-- Closed-subset forcing on a pseudoline: if a nonempty finite vertex set `S` is closed under
all endpoints of a subset `E₀` of `a`-edges, and every vertex in `S` meets at least `2` edges of
`E₀`, then `S` contains every vertex on pseudoline `a`. -/
theorem mem_of_closed_line_edges {n : ℕ} (W : WiringDiagram n)
    (S : Finset W.VertexIndex) (E₀ : Finset (WiringGeomEdge W)) (a : Fin (n + 1))
    (hS_ne : S.Nonempty)
    (hE₀_line : ∀ g ∈ E₀, geomEdgeLine W g = a ∧ wiringSegSrc W g ∈ S ∧ wiringSegTgt W g ∈ S)
    (hS_two : ∀ v ∈ S, 2 ≤ (E₀.filter (fun g ↦ geomEdgeIncident W g v)).card)
    {w : W.VertexIndex} (hw : (W.vertexEquiv w).1 ∈ (W.lineEquiv a).1) :
    w ∈ S := by
  classical
  have hS_on_line : ∀ u ∈ S, (W.vertexEquiv u).1 ∈ (W.lineEquiv a).1 := by
    intro u hu
    have hpos : 0 < (E₀.filter (fun g ↦ geomEdgeIncident W g u)).card :=
      lt_of_lt_of_le (by decide) (hS_two u hu)
    obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hg
    exact (hE₀_line g hg.1).1 ▸ mem_lineEquiv_of_incident W hg.2
  have hclosed : ∀ u ∈ S, ∀ u' : W.VertexIndex, LineAdj W a u u' → u' ∈ S := by
    intro u hu u' ⟨g, hg_line, hdir⟩
    let E_all : Finset (WiringGeomEdge W) :=
      Finset.univ.filter (fun e ↦ geomEdgeLine W e = a ∧ geomEdgeIncident W e u)
    have hE_all_card : E_all.card = 2 := by
      have hcard_eq :
          E_all.card =
            Nat.card {e : WiringGeomEdge W // geomEdgeLine W e = a ∧ geomEdgeIncident W e u} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact hcard_eq.trans (card_incident_geomEdge_on_line W (hS_on_line u hu))
    have hsub : E₀.filter (fun e ↦ geomEdgeIncident W e u) ⊆ E_all := by
      intro e he
      rw [Finset.mem_filter] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (hE₀_line e he.1).1, he.2⟩
    have heq : E₀.filter (fun e ↦ geomEdgeIncident W e u) = E_all :=
      Finset.eq_of_subset_of_card_le hsub (hE_all_card ▸ hS_two u hu)
    have hg_all : g ∈ E_all := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg_line, ?_⟩
      rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact geomEdgeIncident_src W g
      · exact geomEdgeIncident_tgt W g
    have hg_E₀ : g ∈ E₀ := (Finset.mem_filter.mp (heq ▸ hg_all)).1
    rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact (hE₀_line g hg_E₀).2.2
    · exact (hE₀_line g hg_E₀).2.1
  obtain ⟨v₀, hv₀⟩ := hS_ne
  have hpath := lineAdj_connected W a (hS_on_line v₀ hv₀) hw
  clear hw
  induction hpath with
  | refl => exact hv₀
  | @tail b c _ hbc ih => exact hclosed b ih c hbc

end LineCycles

section MultiplicityLowerBounds

private lemma lineMultiplicity_eq_natCard {n : ℕ} (W : WiringDiagram n)
    (v : W.VertexIndex) :
    (wiringSurfaceModel W).lineMultiplicity v =
      Nat.card {c : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv c).1} := by
  classical
  refine ((wiringSurfaceModel W).lineMultiplicity_def v).trans ?_
  change (wiringGraph W).vertexDegree v / 2 = _
  refine (congrArg (· / 2) ((wiringGraph W).vertexDegree_def v)).trans ?_
  let eDart : {d : WiringDart W // (wiringGraph W).src d = v} ≃
      Σ c : {c : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv c).1},
        {g : WiringGeomEdge W // geomEdgeLine W g = c.1 ∧ geomEdgeIncident W g v} :=
    { toFun := fun ⟨d, hd⟩ ↦
        ⟨⟨geomEdgeLine W d.1, mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W hd)⟩,
          ⟨d.1, rfl, incident_geomEdge_of_dart_src W hd⟩⟩
      invFun := fun ⟨⟨_, _⟩, ⟨g, _, hinc⟩⟩ ↦
        if h : wiringSegSrc W g = v then ⟨(g, true), h⟩
        else ⟨(g, false), hinc.resolve_left h⟩
      left_inv := fun ⟨⟨g, b⟩, hd⟩ ↦ by
        cases b with
        | true =>
          exact Subtype.ext (congrArg Subtype.val (dite_eq_left hd))
        | false =>
          have hne : wiringSegSrc W g ≠ v := fun h ↦
            wiringSegSrc_ne_wiringSegTgt W g (h.trans hd.symm)
          exact Subtype.ext (congrArg Subtype.val (dite_eq_right hne))
      right_inv := by
        rintro ⟨⟨c, hc⟩, ⟨g, hgl, hinc⟩⟩
        dsimp only at hgl
        subst hgl
        by_cases h : wiringSegSrc W g = v
        · dsimp only
          rw [dite_eq_left h]
        · dsimp only
          rw [dite_eq_right h] }
  have hdeg : Nat.card {d : WiringDart W // (wiringGraph W).src d = v} =
      2 * Nat.card {c : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv c).1} := by
    rw [Nat.card_congr eDart, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : ∀ c : {c : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv c).1},
        Fintype.card {g : WiringGeomEdge W // geomEdgeLine W g = c.1 ∧ geomEdgeIncident W g v} =
          2 := fun c ↦ by
      rw [← Nat.card_eq_fintype_card]
      exact card_incident_geomEdge_on_line W c.2
    simp_rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    omega
  change Nat.card {d : WiringDart W // (wiringGraph W).src d = v} / 2 = _
  rw [hdeg, Nat.mul_div_right _ two_pos]

private lemma exists_vertex_on_two_lines {n : ℕ} (W : WiringDiagram n)
    {a c : Fin (n + 1)} (hca : c ≠ a) :
    ∃ u : W.VertexIndex,
      (W.vertexEquiv u).1 ∈ (W.lineEquiv c).1 ∧
        (W.vertexEquiv u).1 ∈ (W.lineEquiv a).1 := by
  have harr := W.isCrossingPseudolineArrangement.isTopologicalLineArrangement
  have hne : (W.lineEquiv c).1 ≠ (W.lineEquiv a).1 := fun h ↦
    hca (W.lineEquiv.injective (Subtype.ext h))
  obtain ⟨p, ⟨hpc, hpa⟩, -⟩ :=
    harr.existsUnique_inter (W.lineEquiv c).2 (W.lineEquiv a).2 hne
  have hp_vert : p ∈ vertices W.arrangement :=
    (mem_vertices_iff).mpr ⟨(W.lineEquiv c).1, (W.lineEquiv c).2,
      (W.lineEquiv a).1, (W.lineEquiv a).2, hne, hpc, hpa⟩
  refine ⟨W.vertexEquiv.symm ⟨p, hp_vert⟩, ?_, ?_⟩
  · simpa using hpc
  · simpa using hpa

private lemma endpoints_mem_pair_of_incident {n : ℕ} (W : WiringDiagram n)
    {v b : W.VertexIndex} (hvb : v ≠ b) {g : WiringGeomEdge W}
    (hv : geomEdgeIncident W g v) (hb : geomEdgeIncident W g b) :
    wiringSegSrc W g ∈ ({v, b} : Finset W.VertexIndex) ∧
      wiringSegTgt W g ∈ ({v, b} : Finset W.VertexIndex) := by
  rcases (geomEdgeIncident_iff W g v).mp hv with hvs | hvt <;>
    rcases (geomEdgeIncident_iff W g b).mp hb with hbs | hbt
  · exact False.elim (hvb (hvs.symm.trans hbs))
  · exact ⟨by simp [hvs], by simp [hbt]⟩
  · exact ⟨by simp [hbs], by simp [hvt]⟩
  · exact False.elim (hvb (hvt.symm.trans hbt))

/-- If two distinct geometric edges on line `a` connect the same pair of distinct vertices `v` and
`b`, and `v` has line multiplicity `2`, then `n ≤ (wiringSurfaceModel W).lineMultiplicity b`. -/
theorem exists_high_multiplicity_of_two_cycle_on_line {n : ℕ} (W : WiringDiagram n)
    {a : Fin (n + 1)} {v b : W.VertexIndex} (hvb : v ≠ b)
    {g₁ g₂ : WiringGeomEdge W} (hg_ne : g₁ ≠ g₂)
    (hg₁_line : geomEdgeLine W g₁ = a) (hg₂_line : geomEdgeLine W g₂ = a)
    (hg₁_v : geomEdgeIncident W g₁ v) (hg₁_b : geomEdgeIncident W g₁ b)
    (hg₂_v : geomEdgeIncident W g₂ v) (hg₂_b : geomEdgeIncident W g₂ b)
    (hmul : (wiringSurfaceModel W).lineMultiplicity v = 2) :
    n ≤ (wiringSurfaceModel W).lineMultiplicity b := by
  classical
  let S : Finset W.VertexIndex := {v, b}
  let E₀ : Finset (WiringGeomEdge W) := {g₁, g₂}
  have hS_ne : S.Nonempty := ⟨v, by simp [S]⟩
  have hE₀_line : ∀ g ∈ E₀,
      geomEdgeLine W g = a ∧ wiringSegSrc W g ∈ S ∧ wiringSegTgt W g ∈ S := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg2
    · exact ⟨hg₁_line, endpoints_mem_pair_of_incident W hvb hg₁_v hg₁_b⟩
    · obtain rfl := Finset.mem_singleton.mp hg2
      exact ⟨hg₂_line, endpoints_mem_pair_of_incident W hvb hg₂_v hg₂_b⟩
  have hS_two : ∀ x ∈ S, 2 ≤ (E₀.filter (fun g ↦ geomEdgeIncident W g x)).card := by
    intro x hx
    have hfilt : E₀.filter (fun g ↦ geomEdgeIncident W g x) = E₀ := by
      refine Finset.filter_true_of_mem fun g hg ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · rcases Finset.mem_insert.mp hg with rfl | hg2
        · exact hg₁_v
        · obtain rfl := Finset.mem_singleton.mp hg2
          exact hg₂_v
      · obtain rfl := Finset.mem_singleton.mp hx2
        rcases Finset.mem_insert.mp hg with rfl | hg2
        · exact hg₁_b
        · obtain rfl := Finset.mem_singleton.mp hg2
          exact hg₂_b
    rw [hfilt]
    exact (Finset.card_pair hg_ne).ge
  have hmem_S : ∀ w : W.VertexIndex, (W.vertexEquiv w).1 ∈ (W.lineEquiv a).1 → w ∈ S :=
    fun w hw ↦ mem_of_closed_line_edges W S E₀ a hS_ne hE₀_line hS_two hw
  let Lv : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun c ↦ (W.vertexEquiv v).1 ∈ (W.lineEquiv c).1)
  let Lb : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun c ↦ (W.vertexEquiv b).1 ∈ (W.lineEquiv c).1)
  have ha_v : a ∈ Lv := Finset.mem_filter.mpr
    ⟨Finset.mem_univ a, hg₁_line ▸ mem_lineEquiv_of_incident W hg₁_v⟩
  have ha_b : a ∈ Lb := Finset.mem_filter.mpr
    ⟨Finset.mem_univ a, hg₁_line ▸ mem_lineEquiv_of_incident W hg₁_b⟩
  have hsub : insert a (Finset.univ \ Lv) ⊆ Lb := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact ha_b
    · obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp hc'
      have hca : c ≠ a := fun h ↦ hnot (h ▸ ha_v)
      obtain ⟨u, huc, hua⟩ := exists_vertex_on_two_lines W hca
      have huS := hmem_S u hua
      rcases Finset.mem_insert.mp huS with rfl | hub
      · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ c, huc⟩))
      · obtain rfl := Finset.mem_singleton.mp hub
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, huc⟩
  have hLv_card : Lv.card = 2 := by
    have hc : Lv.card = Nat.card {c : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv c).1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hc.trans ((lineMultiplicity_eq_natCard W v).symm.trans hmul)
  have hLb_card : Lb.card = (wiringSurfaceModel W).lineMultiplicity b := by
    have hc : Lb.card = Nat.card {c : Fin (n + 1) // (W.vertexEquiv b).1 ∈ (W.lineEquiv c).1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hc.trans (lineMultiplicity_eq_natCard W b).symm
  have hsdiff : (Finset.univ \ Lv).card + Lv.card = n + 1 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_fin]
  have ha_not : a ∉ Finset.univ \ Lv := fun h ↦ (Finset.mem_sdiff.mp h).2 ha_v
  have hins : (insert a (Finset.univ \ Lv)).card = (Finset.univ \ Lv).card + 1 :=
    Finset.card_insert_of_notMem ha_not
  have hle := Finset.card_le_card hsub
  have h2 := W.two_le
  omega

/-- If a three-vertex set `{v₁, v₂, A}` is closed under a finite set `E₀` of geometric edges on
line `a` with at least `2` edges of `E₀` incident to each of `v₁`, `v₂`, and `A`, and both `v₁`
and `v₂` have line multiplicity `2`, then `n - 1 ≤ (wiringSurfaceModel W).lineMultiplicity A`. -/
theorem exists_high_multiplicity_of_three_cycle_on_line {n : ℕ} (W : WiringDiagram n)
    (a : Fin (n + 1)) (v₁ v₂ A : W.VertexIndex)
    (E₀ : Finset (WiringGeomEdge W))
    (hE₀_line : ∀ g ∈ E₀, geomEdgeLine W g = a ∧
      wiringSegSrc W g ∈ ({v₁, v₂, A} : Finset W.VertexIndex) ∧
      wiringSegTgt W g ∈ ({v₁, v₂, A} : Finset W.VertexIndex))
    (hv₁_two : 2 ≤ (E₀.filter (fun g ↦ geomEdgeIncident W g v₁)).card)
    (hv₂_two : 2 ≤ (E₀.filter (fun g ↦ geomEdgeIncident W g v₂)).card)
    (hA_two : 2 ≤ (E₀.filter (fun g ↦ geomEdgeIncident W g A)).card)
    (hmul₁ : (wiringSurfaceModel W).lineMultiplicity v₁ = 2)
    (hmul₂ : (wiringSurfaceModel W).lineMultiplicity v₂ = 2) :
    n - 1 ≤ (wiringSurfaceModel W).lineMultiplicity A := by
  classical
  let S : Finset W.VertexIndex := {v₁, v₂, A}
  have hS_ne : S.Nonempty := ⟨v₁, by simp [S]⟩
  have hS_two : ∀ x ∈ S, 2 ≤ (E₀.filter (fun g ↦ geomEdgeIncident W g x)).card := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hv₁_two
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact hv₂_two
      · obtain rfl := Finset.mem_singleton.mp hx''
        exact hA_two
  have hmem_S : ∀ w : W.VertexIndex, (W.vertexEquiv w).1 ∈ (W.lineEquiv a).1 → w ∈ S :=
    fun w hw ↦ mem_of_closed_line_edges W S E₀ a hS_ne hE₀_line hS_two hw
  have hon_line : ∀ x : W.VertexIndex,
      2 ≤ (E₀.filter (fun g ↦ geomEdgeIncident W g x)).card →
        (W.vertexEquiv x).1 ∈ (W.lineEquiv a).1 := by
    intro x hx
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) hx)
    rw [Finset.mem_filter] at hg
    exact (hE₀_line g hg.1).1 ▸ mem_lineEquiv_of_incident W hg.2
  let Lv₁ : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun c ↦ (W.vertexEquiv v₁).1 ∈ (W.lineEquiv c).1)
  let Lv₂ : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun c ↦ (W.vertexEquiv v₂).1 ∈ (W.lineEquiv c).1)
  let LA : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun c ↦ (W.vertexEquiv A).1 ∈ (W.lineEquiv c).1)
  have ha_v₁ : a ∈ Lv₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hon_line v₁ hv₁_two⟩
  have ha_v₂ : a ∈ Lv₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hon_line v₂ hv₂_two⟩
  have ha_A : a ∈ LA := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hon_line A hA_two⟩
  have hsub : insert a (Finset.univ \ (Lv₁ ∪ Lv₂)) ⊆ LA := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact ha_A
    · obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp hc'
      have hnot₁ : c ∉ Lv₁ := fun h ↦ hnot (Finset.mem_union_left _ h)
      have hnot₂ : c ∉ Lv₂ := fun h ↦ hnot (Finset.mem_union_right _ h)
      have hca : c ≠ a := fun h ↦ hnot₁ (h ▸ ha_v₁)
      obtain ⟨u, huc, hua⟩ := exists_vertex_on_two_lines W hca
      have huS := hmem_S u hua
      rcases Finset.mem_insert.mp huS with rfl | hu'
      · exact False.elim (hnot₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, huc⟩))
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · exact False.elim (hnot₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, huc⟩))
        · obtain rfl := Finset.mem_singleton.mp hu''
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, huc⟩
  have hLv₁_card : Lv₁.card = 2 := by
    have hc : Lv₁.card =
        Nat.card {c : Fin (n + 1) // (W.vertexEquiv v₁).1 ∈ (W.lineEquiv c).1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hc.trans ((lineMultiplicity_eq_natCard W v₁).symm.trans hmul₁)
  have hLv₂_card : Lv₂.card = 2 := by
    have hc : Lv₂.card =
        Nat.card {c : Fin (n + 1) // (W.vertexEquiv v₂).1 ∈ (W.lineEquiv c).1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hc.trans ((lineMultiplicity_eq_natCard W v₂).symm.trans hmul₂)
  have hLA_card : LA.card = (wiringSurfaceModel W).lineMultiplicity A := by
    have hc : LA.card =
        Nat.card {c : Fin (n + 1) // (W.vertexEquiv A).1 ∈ (W.lineEquiv c).1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hc.trans (lineMultiplicity_eq_natCard W A).symm
  have hinter_pos : 1 ≤ (Lv₁ ∩ Lv₂).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha_v₁, ha_v₂⟩⟩
  have hunion_add := Finset.card_union_add_card_inter Lv₁ Lv₂
  have hsdiff : (Finset.univ \ (Lv₁ ∪ Lv₂)).card + (Lv₁ ∪ Lv₂).card = n + 1 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_fin]
  have ha_not : a ∉ Finset.univ \ (Lv₁ ∪ Lv₂) :=
    fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ ha_v₁)
  have hins : (insert a (Finset.univ \ (Lv₁ ∪ Lv₂))).card =
      (Finset.univ \ (Lv₁ ∪ Lv₂)).card + 1 :=
    Finset.card_insert_of_notMem ha_not
  have hle := Finset.card_le_card hsub
  have h2 := W.two_le
  omega

example :
    Nat.card {g : WiringGeomEdge triangleWiringDiagram //
      geomEdgeLine triangleWiringDiagram g = 0 ∧
        geomEdgeIncident triangleWiringDiagram g
          (Sum.inl ⟨0, triangleWiringDiagram.pos_numEvents⟩)} = 2 := by
  let v0 : triangleWiringDiagram.VertexIndex :=
    Sum.inl ⟨0, triangleWiringDiagram.pos_numEvents⟩
  change Nat.card {g : WiringGeomEdge triangleWiringDiagram //
      geomEdgeLine triangleWiringDiagram g = 0 ∧
        geomEdgeIncident triangleWiringDiagram g v0} = 2
  have hm : (triangleWiringDiagram.vertexEquiv v0).1 ∈
      (triangleWiringDiagram.lineEquiv 0).1 := by
    rw [triangleWiringDiagram.mem_vertexEquiv_iff]
    dsimp only [v0]
    refine ⟨0, rfl, ?_⟩
    rw [WiringDiagram.inEvent_iff]
    decide
  exact card_incident_geomEdge_on_line triangleWiringDiagram hm

end MultiplicityLowerBounds

end PaperLib.LineArrangement

end
