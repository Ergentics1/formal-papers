module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Melchior
public import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringCellulation
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.WiringRealization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringFaceStructure

/-!
# Projective Arrangement Cellulations of Wiring Diagrams

This module proves that `PaperLib.LineArrangement.wiringSurfaceModel W` is a closed
non-orientable projective arrangement cellulation of Euler characteristic `1` realizing the
crossing pseudoline arrangement `W.arrangement` (`LineArrangement.HasProjectiveCellulation`), and
supplies a concrete non-vacuity witness on `LineArrangement.triangleWiringDiagram`.

## Main declarations

- `PaperLib.LineArrangement.boundaryDarts_wiringSurfaceModel`,
  `PaperLib.LineArrangement.not_isOrientable_wiringSurfaceModel`,
  `PaperLib.LineArrangement.sum_gapCloseEvents_length_eq`,
  `PaperLib.LineArrangement.eulerChar_wiringSurfaceModel`,
  `PaperLib.LineArrangement.isProjectiveArrangementCellulation_wiringSurfaceModel`: proof that
  `wiringSurfaceModel W` has empty boundary, is non-orientable, has Euler characteristic `1`, has
  every face of at least `3` sides, and has even vertex degrees at least `4`.
- `PaperLib.LineArrangement.lineMultiplicity_wiringSurfaceModel_eq_multiplicity`,
  `PaperLib.LineArrangement.hasProjectiveCellulation_wiringArrangement`: proof that
  `wiringSurfaceModel W` is a projective cellulation of `W.arrangement`.
- `PaperLib.LineArrangement.hasProjectiveCellulation_triangleWiringDiagram`: concrete
  `3`-pseudoline non-vacuity witness on `triangleWiringDiagram`.
-/

public section

open LineArrangement TauCeti

namespace PaperLib.LineArrangement

section ProjectiveSurfaceCellulation

/-- `wiringSurfaceModel W` has empty boundary (`boundaryDarts = ∅`). -/
@[simp]
theorem boundaryDarts_wiringSurfaceModel {n : ℕ} (W : WiringDiagram n) :
    (wiringSurfaceModel W).boundaryDarts = ∅ :=
  Set.eq_empty_of_forall_notMem fun e ↦
    (wiringSurfaceModel W).linkDegree_eq_two_iff_notMem_boundaryDarts.mp
      (linkDegree_wiringPolygonalComplex W e)

/-- `wiringSurfaceModel W` is non-orientable: `infWrapDart W` joins `.topFace` and `.bottomFace`
with the same orientation, while the left initial segments `.initSeg 0, ..., .initSeg (n - 1)`
propagate orientation compatibility from `.bottomFace` to `.topFace`. -/
theorem not_isOrientable_wiringSurfaceModel {n : ℕ} (W : WiringDiagram n) :
    ¬ (wiringSurfaceModel W).IsOrientable := by
  let S := wiringSurfaceModel W
  change ¬ S.IsOrientable
  rw [S.isOrientable_iff_forall_outgoing]
  rintro ⟨σ, hσ⟩
  have hcorner : ∀ (f : WiringFace W) (d : WiringDart W),
      d ∈ wiringFaceDarts W f → ∃ c : S.Corner, c.1 = f ∧ S.outgoing c = d := by
    intro f d hd
    obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp hd
    refine ⟨⟨f, ⟨i, hi⟩⟩, rfl, ?_⟩
    rw [S.outgoing_def]
    exact hid
  have hdiff : ∀ {f₁ f₂ : WiringFace W} {d : WiringDart W}, f₁ ≠ f₂ →
      d ∈ wiringFaceDarts W f₁ → d ∈ wiringFaceDarts W f₂ → σ f₁ ≠ σ f₂ := by
    intro f₁ f₂ d hne hd₁ hd₂
    obtain ⟨c₁, rfl, hc₁⟩ := hcorner f₁ d hd₁
    obtain ⟨c₂, rfl, hc₂⟩ := hcorner f₂ d hd₂
    have hcn : c₁ ≠ c₂ := fun h ↦ hne (congrArg Sigma.fst h)
    exact (hσ c₁ c₂ hcn).1 (hc₂.trans hc₁.symm)
  have hsame : ∀ {f₁ f₂ : WiringFace W} {d : WiringDart W}, f₁ ≠ f₂ →
      wiringRev W d ∈ wiringFaceDarts W f₁ → d ∈ wiringFaceDarts W f₂ → σ f₁ = σ f₂ := by
    intro f₁ f₂ d hne hd₁ hd₂
    obtain ⟨c₁, rfl, hc₁⟩ := hcorner f₁ (wiringRev W d) hd₁
    obtain ⟨c₂, rfl, hc₂⟩ := hcorner f₂ d hd₂
    have hcn : c₁ ≠ c₂ := fun h ↦ hne (congrArg Sigma.fst h)
    have hrev : S.graph.rev (S.outgoing c₁) = S.outgoing c₂ := by
      change wiringRev W (S.outgoing c₁) = S.outgoing c₂
      rw [hc₁, hc₂, wiringRev_invol W]
    exact (hσ c₁ c₂ hcn).2 hrev.symm
  have htop_ne_bot : σ .topFace ≠ σ .bottomFace :=
    hdiff (by simp) ((mem_wiringFaceDarts_infWrapDart W .topFace).mpr (Or.inl rfl))
      ((mem_wiringFaceDarts_infWrapDart W .bottomFace).mpr (Or.inr rfl))
  have htwo := W.two_le
  have hleft_const : ∀ (k : ℕ) (hk : k < n - 1),
      σ (.leftGap ⟨k, hk⟩) = σ .bottomFace := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hs0 : (.initSeg ⟨0, by omega⟩, false) ∈ wiringFaceDarts W .bottomFace := by
        rw [mem_wiringFaceDarts_initSeg_false]; simp
      have hs1 : (.initSeg ⟨0, by omega⟩, true) ∈
          wiringFaceDarts W (.leftGap ⟨0, hk⟩) := by
        rw [mem_wiringFaceDarts_initSeg_true]
        split_ifs with h
        · rfl
        · exfalso; exact h (by dsimp; omega)
      have hrev : wiringRev W (.initSeg ⟨0, by omega⟩, true) =
          (.initSeg ⟨0, by omega⟩, false) := by
        rw [wiringRev_apply, Bool.not_true]
      exact (hsame (by simp) (hrev ▸ hs0) hs1).symm
    | succ k ih =>
      intro hk
      have hk' : k < n - 1 := by omega
      have hs0 : (.initSeg ⟨k + 1, by omega⟩, false) ∈
          wiringFaceDarts W (.leftGap ⟨k, hk'⟩) := by
        rw [mem_wiringFaceDarts_initSeg_false]
        split_ifs with h
        · rfl
        · exfalso; exact h (by dsimp; omega)
      have hs1 : (.initSeg ⟨k + 1, by omega⟩, true) ∈
          wiringFaceDarts W (.leftGap ⟨k + 1, hk⟩) := by
        rw [mem_wiringFaceDarts_initSeg_true]
        split_ifs with h
        · rfl
        · exfalso; exact h (by dsimp; omega)
      have hrev : wiringRev W (.initSeg ⟨k + 1, by omega⟩, true) =
          (.initSeg ⟨k + 1, by omega⟩, false) := by
        rw [wiringRev_apply, Bool.not_true]
      exact (hsame (by simp [Fin.ext_iff]) (hrev ▸ hs0) hs1).symm.trans (ih hk')
  have hs_last0 : (.initSeg ⟨n - 1, by omega⟩, false) ∈
      wiringFaceDarts W (.leftGap ⟨n - 2, by omega⟩) := by
    rw [mem_wiringFaceDarts_initSeg_false]
    split_ifs with h
    · exact congrArg WiringFace.leftGap (Fin.ext (by dsimp; omega))
    · exfalso; exact h (by dsimp; omega)
  have hs_last1 : (.initSeg ⟨n - 1, by omega⟩, true) ∈ wiringFaceDarts W .topFace := by
    rw [mem_wiringFaceDarts_initSeg_true]
    split_ifs with h
    · exfalso; dsimp at h; omega
    · rfl
  have hrev_last : wiringRev W (.initSeg ⟨n - 1, by omega⟩, true) =
      (.initSeg ⟨n - 1, by omega⟩, false) := by
    rw [wiringRev_apply, Bool.not_true]
  have htop_eq_last := hsame (by simp) (hrev_last ▸ hs_last0) hs_last1
  exact htop_ne_bot (htop_eq_last.symm.trans (hleft_const (n - 2) (by omega)))

/-- Double-counting identity between gap-closing events across adjacent slot pairs and crossing
widths across all events of `W`. -/
theorem sum_gapCloseEvents_length_eq {n : ℕ} (W : WiringDiagram n) :
    (∑ j : Fin (n - 1), (gapCloseEvents W j).length) =
      ∑ t : Fin W.numEvents, (W.rightIdx t - W.leftIdx t) := by
  have hnodup : ∀ j : Fin (n - 1), (gapCloseEvents W j).Nodup :=
    fun j ↦ (List.nodup_finRange W.numEvents).filter _
  calc ∑ j : Fin (n - 1), (gapCloseEvents W j).length
      = ∑ j : Fin (n - 1), ∑ t : Fin W.numEvents,
          if t ∈ gapCloseEvents W j then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← List.toFinset_card_of_nodup (hnodup j)]
        have hfilt : (gapCloseEvents W j).toFinset =
            Finset.univ.filter (fun t ↦ t ∈ gapCloseEvents W j) := by
          ext t; simp
        rw [hfilt, Finset.card_filter]
    _ = ∑ t : Fin W.numEvents, ∑ j : Fin (n - 1),
          if t ∈ gapCloseEvents W j then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ t : Fin W.numEvents, (W.rightIdx t - W.leftIdx t) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hlt := W.lt_idx t
        have hr := W.rightIdx_lt t
        rw [Finset.sum_boole, Nat.cast_id]
        have hcard :
            (Finset.univ.filter (fun j : Fin (n - 1) ↦ t ∈ gapCloseEvents W j)).card =
              (Finset.Ico (W.leftIdx t) (W.rightIdx t)).card := by
          refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter, mem_gapCloseEvents_iff] at hj
            exact Finset.mem_Ico.mpr ⟨hj.2.1, hj.2.2⟩
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_Ico] at hm
            refine ⟨⟨m, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (mem_gapCloseEvents_iff W _).mpr
                ⟨hm.1, by dsimp; exact hm.2⟩⟩, rfl⟩
        exact hcard.trans (Nat.card_Ico _ _)

/-- `wiringSurfaceModel W` has Euler characteristic `1` (modeling $\mathbb{RP}^2$). -/
@[simp]
theorem eulerChar_wiringSurfaceModel {n : ℕ} (W : WiringDiagram n) :
    (wiringSurfaceModel W).eulerChar = 1 := by
  rw [(wiringSurfaceModel W).eulerChar_def]
  change (Nat.card (wiringGraph W).V : ℤ) -
    Nat.card (wiringGraph W).GeomEdge + Nat.card (WiringFace W) = 1
  rw [card_wiringGraph_V W, card_wiringGeomEdge W, card_wiringFace W,
    sum_gapCloseEvents_length_eq W]
  have hsum : (∑ t : Fin W.numEvents, (W.rightIdx t - W.leftIdx t + 1)) =
      (∑ t : Fin W.numEvents, (W.rightIdx t - W.leftIdx t)) + W.numEvents := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin]
  rw [hsum]
  push_cast
  ring

/-- `wiringSurfaceModel W` is a projective arrangement cellulation. -/
theorem isProjectiveArrangementCellulation_wiringSurfaceModel {n : ℕ} (W : WiringDiagram n) :
    (wiringSurfaceModel W).IsProjectiveArrangementCellulation := by
  rw [TauCeti.SurfaceModel.isProjectiveArrangementCellulation_iff]
  refine ⟨boundaryDarts_wiringSurfaceModel W, not_isOrientable_wiringSurfaceModel W,
    eulerChar_wiringSurfaceModel W, fun f ↦ three_le_wiringFaceDarts_length W f, fun v ↦ ?_⟩
  rcases v with t | s
  · have hdeg := vertexDegree_wiringGraph_inl W t
    have hlt := W.lt_idx t
    change 4 ≤ (wiringGraph W).vertexDegree (Sum.inl t) ∧
      Even ((wiringGraph W).vertexDegree (Sum.inl t))
    rw [hdeg]
    exact ⟨by omega, ⟨W.rightIdx t - W.leftIdx t + 1, by omega⟩⟩
  · have hdeg := vertexDegree_wiringGraph_inr W s
    obtain ⟨i, hi⟩ := s.2
    have hpos : 0 < Nat.card {i : Fin n // W.slope i = s.1} := by
      rw [Nat.card_pos_iff]
      exact ⟨⟨⟨i, hi⟩⟩, inferInstance⟩
    change 4 ≤ (wiringGraph W).vertexDegree (Sum.inr s) ∧
      Even ((wiringGraph W).vertexDegree (Sum.inr s))
    rw [hdeg]
    exact ⟨by omega, ⟨1 + Nat.card {i : Fin n // W.slope i = s.1}, by omega⟩⟩

/-- Vertex line multiplicities of `wiringSurfaceModel W` match arrangement multiplicities of
`W.arrangement` via `W.vertexEquiv`. -/
theorem lineMultiplicity_wiringSurfaceModel_eq_multiplicity {n : ℕ} (W : WiringDiagram n)
    (v : (wiringSurfaceModel W).graph.V) :
    (wiringSurfaceModel W).lineMultiplicity v =
      multiplicity W.arrangement (W.vertexEquiv v).1 := by
  have hcell := isProjectiveArrangementCellulation_wiringSurfaceModel W
  have h2 := (wiringSurfaceModel W).two_mul_lineMultiplicity hcell v
  have hmul : multiplicity W.arrangement (W.vertexEquiv v).1 =
      Nat.card {a : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv a).1} := by
    rw [multiplicity_def, ← Nat.card_coe_set_eq]
    let eqv : ↥{L ∈ W.arrangement | (W.vertexEquiv v).1 ∈ L} ≃
        {a : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv a).1} :=
      { toFun := fun ⟨L, hL, hx⟩ ↦
          ⟨W.lineEquiv.symm ⟨L, hL⟩, by simpa using hx⟩
        invFun := fun ⟨a, ha⟩ ↦
          ⟨(W.lineEquiv a).1, (W.lineEquiv a).2, ha⟩
        left_inv := fun ⟨L, hL, hx⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (W.lineEquiv.symm_apply_apply a) }
    exact Nat.card_congr eqv
  rw [hmul]
  rcases v with t | s
  · have hdeg : (wiringSurfaceModel W).graph.vertexDegree (Sum.inl t) =
        2 * (W.rightIdx t - W.leftIdx t + 1) := vertexDegree_wiringGraph_inl W t
    let eqv : {a : Fin (n + 1) // (W.vertexEquiv (Sum.inl t)).1 ∈ (W.lineEquiv a).1} ≃
        {i : Fin n // W.inEvent t i} :=
      { toFun := fun ⟨a, ha⟩ ↦
          if ha_last : a = Fin.last n then
            False.elim (by
              obtain ⟨i, hi, _⟩ := (W.mem_vertexEquiv_iff (Sum.inl t) a).mp ha
              exact (Fin.castSucc_lt_last i).ne (ha_last ▸ hi.symm))
          else
            ⟨⟨a.val, by
              have hne : a.val ≠ n := fun h ↦ ha_last (Fin.ext h)
              have := a.isLt
              omega⟩, by
              obtain ⟨j, hj, hj_ev⟩ := (W.mem_vertexEquiv_iff (Sum.inl t) a).mp ha
              have hj_eq : j = ⟨a.val, by
                  have hne : a.val ≠ n := fun h ↦ ha_last (Fin.ext h)
                  have := a.isLt
                  omega⟩ := Fin.ext (congrArg Fin.val hj).symm
              exact hj_eq ▸ hj_ev⟩
        invFun := fun ⟨i, hi⟩ ↦
          ⟨i.castSucc, (W.mem_vertexEquiv_iff (Sum.inl t) i.castSucc).mpr ⟨i, rfl, hi⟩⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          by_cases ha_last : a = Fin.last n
          · exfalso
            obtain ⟨i, hi, _⟩ := (W.mem_vertexEquiv_iff (Sum.inl t) a).mp ha
            exact (Fin.castSucc_lt_last i).ne (ha_last ▸ hi.symm)
          · simp [ha_last]
        right_inv := fun ⟨i, hi⟩ ↦ by
          simp [(Fin.castSucc_lt_last i).ne] }
    have hcard :
        Nat.card {a : Fin (n + 1) // (W.vertexEquiv (Sum.inl t)).1 ∈ (W.lineEquiv a).1} =
          W.rightIdx t - W.leftIdx t + 1 := by
      rw [Nat.card_congr eqv, Nat.card_congr (inEventSlotEquiv W t),
        Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · have hdeg : (wiringSurfaceModel W).graph.vertexDegree (Sum.inr s) =
        2 * (1 + Nat.card {i : Fin n // W.slope i = s.1}) := vertexDegree_wiringGraph_inr W s
    let eqv : {a : Fin (n + 1) // (W.vertexEquiv (Sum.inr s)).1 ∈ (W.lineEquiv a).1} ≃
        Unit ⊕ {i : Fin n // W.slope i = s.1} :=
      { toFun := fun ⟨a, ha⟩ ↦
          if ha_last : a = Fin.last n then Sum.inl ()
          else
            Sum.inr ⟨⟨a.val, by
              have hne : a.val ≠ n := fun h ↦ ha_last (Fin.ext h)
              have := a.isLt
              omega⟩, by
              rcases (W.mem_vertexEquiv_iff (Sum.inr s) a).mp ha with hlast | ⟨j, hj, hjs⟩
              · exact False.elim (ha_last hlast)
              · have hj_eq : j = ⟨a.val, by
                    have hne : a.val ≠ n := fun h ↦ ha_last (Fin.ext h)
                    have := a.isLt
                    omega⟩ := Fin.ext (congrArg Fin.val hj).symm
                exact hj_eq ▸ hjs⟩
        invFun := fun
          | Sum.inl () =>
            ⟨Fin.last n, (W.mem_vertexEquiv_iff (Sum.inr s) (Fin.last n)).mpr (Or.inl rfl)⟩
          | Sum.inr ⟨i, hi⟩ =>
            ⟨i.castSucc, (W.mem_vertexEquiv_iff (Sum.inr s) i.castSucc).mpr (Or.inr ⟨i, rfl, hi⟩)⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          by_cases ha_last : a = Fin.last n
          · simp [ha_last]
          · simp [ha_last]
        right_inv := fun
          | Sum.inl () => by simp
          | Sum.inr ⟨i, hi⟩ => by
            simp [(Fin.castSucc_lt_last i).ne] }
    have hcard :
        Nat.card {a : Fin (n + 1) // (W.vertexEquiv (Sum.inr s)).1 ∈ (W.lineEquiv a).1} =
          1 + Nat.card {i : Fin n // W.slope i = s.1} := by
      rw [Nat.card_congr eqv, Nat.card_sum, Nat.card_unique]
    omega

/-- Every projective wiring diagram arrangement `W.arrangement` admits the projective surface
cellulation `wiringSurfaceModel W` (`LineArrangement.HasProjectiveCellulation`). -/
theorem hasProjectiveCellulation_wiringArrangement {n : ℕ} (W : WiringDiagram n) :
    HasProjectiveCellulation W.arrangement (wiringSurfaceModel W) := by
  classical
  let φ : ↥(vertices W.arrangement) ≃ (wiringSurfaceModel W).graph.V := W.vertexEquiv.symm
  let ℓ : (wiringSurfaceModel W).graph.E → ↥W.arrangement :=
    fun d ↦ W.lineEquiv (geomEdgeLine W d.1)
  refine hasProjectiveCellulation_iff.mpr
    ⟨W.isCrossingPseudolineArrangement.isTopologicalLineArrangement,
      isProjectiveArrangementCellulation_wiringSurfaceModel W, φ, ℓ,
      isArrangementCellulationMap_iff.mpr ?_⟩
  refine ⟨fun _ ↦ rfl, wiringSrc_ne_wiringTgt W, fun d ↦ ?_, fun p L hpL ↦ ?_,
    fun L p q hpL hqL ↦ ?_, fun f i₁ i₂ h ↦ face_geomEdgeLine_inj W f (W.lineEquiv.injective h)⟩
  · change (W.vertexEquiv ((wiringGraph W).src d)).1 ∈ (W.lineEquiv (geomEdgeLine W d.1)).1
    exact mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W (d := d) rfl)
  · obtain ⟨v, rfl⟩ := W.vertexEquiv.surjective p
    obtain ⟨a, rfl⟩ := W.lineEquiv.surjective L
    have hv : φ (W.vertexEquiv v) = v := W.vertexEquiv.symm_apply_apply v
    rw [hv]
    let e : {d : (wiringSurfaceModel W).graph.E //
        (wiringSurfaceModel W).graph.src d = v ∧ ℓ d = W.lineEquiv a} ≃
        {g : WiringGeomEdge W // geomEdgeLine W g = a ∧ geomEdgeIncident W g v} :=
      { toFun := fun ⟨d, hsrc, hl⟩ ↦
          ⟨d.1, W.lineEquiv.injective hl, incident_geomEdge_of_dart_src W hsrc⟩
        invFun := fun ⟨g, hl, hinc⟩ ↦
          if h : wiringSegSrc W g = v then
            ⟨(g, true), h, congrArg W.lineEquiv hl⟩
          else
            ⟨(g, false), ((geomEdgeIncident_iff W g v).mp hinc).resolve_left h,
              congrArg W.lineEquiv hl⟩
        left_inv := fun ⟨⟨g, b⟩, hsrc, _⟩ ↦ by
          cases b
          · have hne : wiringSegSrc W g ≠ v := fun h ↦
              wiringSegSrc_ne_wiringSegTgt W g (h.trans hsrc.symm)
            simp [hne]
          · simp [show wiringSegSrc W g = v from hsrc]
        right_inv := fun ⟨g, hl, hinc⟩ ↦ by
          by_cases h : wiringSegSrc W g = v <;> simp [h] }
    exact (Nat.card_congr e).trans (card_incident_geomEdge_on_line W hpL)
  · obtain ⟨a, rfl⟩ := W.lineEquiv.surjective L
    obtain ⟨u, rfl⟩ := W.vertexEquiv.surjective p
    obtain ⟨v, rfl⟩ := W.vertexEquiv.surjective q
    have hu : φ (W.vertexEquiv u) = u := W.vertexEquiv.symm_apply_apply u
    have hv : φ (W.vertexEquiv v) = v := W.vertexEquiv.symm_apply_apply v
    rw [hu, hv]
    exact (lineAdj_connected W a hpL hqL).lift id fun x y hxy ↦ by
      obtain ⟨g, hg, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := (lineAdj_iff W a x y).mp hxy
      · exact ⟨(g, true), congrArg W.lineEquiv hg, hx, hy⟩
      · exact ⟨(g, false), congrArg W.lineEquiv hg, hy, hx⟩

/-- Non-vacuity witness: `triangleWiringDiagram.arrangement` admits the explicit projective
surface cellulation `wiringSurfaceModel triangleWiringDiagram`. -/
theorem hasProjectiveCellulation_triangleWiringDiagram :
    HasProjectiveCellulation triangleWiringDiagram.arrangement
      (wiringSurfaceModel triangleWiringDiagram) :=
  hasProjectiveCellulation_wiringArrangement triangleWiringDiagram

end ProjectiveSurfaceCellulation

end PaperLib.LineArrangement
