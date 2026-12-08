/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PlanarExtremal.Outerplanar
public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarSparsity
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Outerplanar Combinatorial Maps, Hamiltonicity, Triangulations, and Subcubic Structure

Develops the combinatorial genus-zero map theory of outerplanar simple graphs, bridging
`PaperLib.PlanarExtremal.IsOuterplanar` to combinatorial planar maps (`SimpleGraph.PlanarMap`),
Hamiltonian cycles, Fiorini's degree-configuration lemma for subcubic $2$-vertex-connected
outerplanar graphs, and intrinsic edge-count and common-neighbor characterizations of outerplanar
triangulations, internal edges, and outerplanar internal triangles.

## Main declarations

- `PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace`,
  `PaperLib.SimpleGraph.PlanarMap.ofIso_isOuterplanarFace_iff`,
  `PaperLib.SimpleGraph.IsOuterplanar.isWagnerPlanar_join`,
  `PaperLib.SimpleGraph.IsOuterplanar.exists_planarMap_isOuterplanarFace`
- `PaperLib.SimpleGraph.PlanarMap.not_sameFace_symm`,
  `PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace.exists_hamiltonian_enum`,
  `PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace.not_adj_of_chord_between`,
  `PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace.not_adj_crossing`,
  `PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace.cycleGraph_natCard_isContained`,
  `PaperLib.SimpleGraph.IsOuterplanar.cycleGraph_natCard_isContained_of_isVertexConnected_two`,
  `PaperLib.SimpleGraph.IsOuterplanar.exists_isHamiltonianCycle_of_isVertexConnected_two`,
  `PaperLib.SimpleGraph.IsOuterplanar.isHamiltonian_of_isVertexConnected_two`,
  `PaperLib.SimpleGraph.IsOuterplanar.exists_adj_degree_two_or_triangle_of_maxDegree_eq_three`
- `PaperLib.SimpleGraph.PlanarMap.IsBoundedTriangleMap`,
  `PaperLib.SimpleGraph.PlanarMap.IsInternalEdge`,
  `PaperLib.SimpleGraph.PlanarMap.IsOuterplanarInternalTriangle`,
  `PaperLib.SimpleGraph.IsOuterplanarTriangulation`,
  `PaperLib.SimpleGraph.IsOuterplanarInternalTriangle`,
  `PaperLib.SimpleGraph.HasOuterplanarInternalTriangle`,
  `PaperLib.SimpleGraph.IsOuterplanar.isVertexConnected_two_of_ncard_edgeSet`,
  `PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace.isBoundedTriangleMap_iff_ncard_edgeSet`,
  `PaperLib.SimpleGraph.isOuterplanarTriangulation_iff_ncard_edgeSet`,
  `PaperLib.SimpleGraph.isOuterplanarTriangulation_iff_card_edgeFinset`,
  `PaperLib.SimpleGraph.PlanarMap.IsBoundedTriangleMap.isInternalEdge_iff_ncard_commonNeighbors`,
  `PaperLib.SimpleGraph.IsOuterplanarTriangulation.isOuterplanarInternalTriangle_iff`,
  `PaperLib.SimpleGraph.IsOuterplanarTriangulation.six_le_card_of_hasOuterplanarInternalTriangle`
- `PaperLib.SimpleGraph.isOuterplanarTriangulation_completeGraph_fin_three`,
  `PaperLib.SimpleGraph.not_hasOuterplanarInternalTriangle_completeGraph_fin_three`,
  `PaperLib.SimpleGraph.isVertexConnected_two_cycleGraph_of_three_le`,
  `PaperLib.SimpleGraph.not_isOuterplanarTriangulation_cycleGraph_four`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Equiv Equiv.Perm Function Set

/-! ### 1. Outerplanar Combinatorial Maps and Chartrand--Harary Realization -/

section OuterplanarFace

variable {V W : Type*}

namespace PlanarMap

/-- A combinatorial planar map `M` together with a reference dart `d_out` is an **outerplanar
face** (`PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace`) when every vertex of `G` lies on the
face boundary cycle determined by `d_out`. -/
@[expose] def IsOuterplanarFace {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) : Prop :=
  ∀ v : V, onOuter M d_out v

/-- Definitional expansion of `PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace`. -/
theorem isOuterplanarFace_def {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) :
    IsOuterplanarFace M d_out = ∀ v : V, onOuter M d_out v := rfl

@[grind =]
theorem isOuterplanarFace_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} :
    IsOuterplanarFace M d_out ↔ ∀ v : V, onOuter M d_out v := Iff.rfl

/-- Changing the reference dart within the same face preserves
`PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace`. -/
theorem isOuterplanarFace_congr_sameFace {G : SimpleGraph V} {M : PlanarMap G}
    {d₁ d₂ : G.Dart} (h : M.SameFace d₁ d₂) :
    IsOuterplanarFace M d₁ ↔ IsOuterplanarFace M d₂ :=
  forall_congr' fun v ↦ onOuter_congr_sameFace h v

section

open _root_.SimpleGraph.PlanarMap

/-- Graph isomorphisms preserve and reflect `onOuter` along `PlanarMap.ofIso`. -/
@[simp]
theorem ofIso_onOuter_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (M : PlanarMap G)
    (d_out : G.Dart) (v : V) :
    onOuter (M.ofIso e) (dartEquivOfIso e d_out) (e v) ↔ onOuter M d_out v := by
  rw [onOuter_iff, onOuter_iff]
  constructor
  · rintro ⟨dH, hsf, hfst⟩
    obtain ⟨d, rfl⟩ := (dartEquivOfIso e).surjective dH
    rw [ofIso_sameFace_iff] at hsf
    rw [dartEquivOfIso_fst] at hfst
    exact ⟨d, hsf, e.injective hfst⟩
  · rintro ⟨d, hsf, rfl⟩
    exact ⟨dartEquivOfIso e d, (ofIso_sameFace_iff e M d_out d).mpr hsf, rfl⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace`
along `PlanarMap.ofIso`. -/
theorem ofIso_isOuterplanarFace_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (M : PlanarMap G) (d_out : G.Dart) :
    IsOuterplanarFace (M.ofIso e) (dartEquivOfIso e d_out) ↔ IsOuterplanarFace M d_out := by
  rw [isOuterplanarFace_iff, isOuterplanarFace_iff]
  exact ⟨fun h v ↦ (ofIso_onOuter_iff e M d_out v).mp (h (e v)),
    fun h w ↦ by obtain ⟨v, rfl⟩ := e.surjective w; exact (ofIso_onOuter_iff e M d_out v).mpr (h v)⟩

end

end PlanarMap

/-- If `G` is outerplanar, then its apex join `(⊤ : SimpleGraph Unit).join G` is Wagner-planar
(excluding $K_5$ and $K_{3,3}$ as graph minors). -/
theorem IsOuterplanar.isWagnerPlanar_join {G : SimpleGraph V}
    (hG : PlanarExtremal.IsOuterplanar G) :
    ((⊤ : SimpleGraph Unit).join G).IsWagnerPlanar :=
  isWagnerPlanar_of_not_isTopologicalMinor
    (PlanarExtremal.isOuterplanar_iff.mp hG).not_isTopologicalMinor_completeGraph_fin5
    (PlanarExtremal.isOuterplanar_iff.mp hG).not_isTopologicalMinor_completeBipartiteGraph_fin3

private lemma connected_join_compl_of_connected_induce {G : SimpleGraph V} {S : Set (Unit ⊕ V)}
    {T : Set V} (hconn : (G.induce T).Connected)
    (hmem : ∀ z : Unit ⊕ V, z ∈ S ↔ ∃ v ∈ T, z = Sum.inr v) :
    (((⊤ : SimpleGraph Unit).join G).induce S).Connected := by
  let φ : G.induce T →g ((⊤ : SimpleGraph Unit).join G).induce S :=
    ⟨fun x ↦ ⟨Sum.inr x.1, (hmem _).mpr ⟨x.1, x.2, rfl⟩⟩, fun {a b} (h : G.Adj a.1 b.1) ↦
      show ((⊤ : SimpleGraph Unit).join G).Adj (Sum.inr a.1) (Sum.inr b.1) from
        (join_adj_inr (G := (⊤ : SimpleGraph Unit)) (H := G)).mpr h⟩
  obtain ⟨x₀⟩ := hconn.nonempty
  rw [connected_iff]
  refine ⟨fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ?_, ⟨φ x₀⟩⟩
  obtain ⟨v₁, hv₁, rfl⟩ := (hmem z₁).mp hz₁
  obtain ⟨v₂, hv₂, rfl⟩ := (hmem z₂).mp hz₂
  exact ⟨((hconn.preconnected ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩).some).map φ⟩

private lemma isVertexConnected_three_join_unit [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) : ((⊤ : SimpleGraph Unit).join G).IsVertexConnected 3 := by
  cases nonempty_fintype V
  obtain ⟨hcard3, hdel1⟩ := (isVertexConnected_two_iff_card G).mp h2
  rw [isVertexConnected_three_iff_pair]
  refine ⟨by rw [Fintype.card_sum, Fintype.card_unique]; omega, fun a b ↦ ?_⟩
  rcases a with ⟨⟩ | va <;> rcases b with ⟨⟩ | vb
  · have hG_conn : (G.induce (Set.univ : Set V)).Connected := by
      obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hc := h2.connected (by decide)
      let ψ : G →g G.induce (Set.univ : Set V) := ⟨fun x ↦ ⟨x, trivial⟩, fun h ↦ h⟩
      exact (connected_iff _).mpr
        ⟨fun x y ↦ ⟨((hc.preconnected x.1 y.1).some).map ψ⟩, ⟨⟨v₀, trivial⟩⟩⟩
    refine connected_join_compl_of_connected_induce hG_conn fun z ↦ ?_
    rcases z with ⟨⟩ | vz <;> simp
  · refine connected_join_compl_of_connected_induce (hdel1 vb) fun z ↦ ?_
    rcases z with ⟨⟩ | vz <;> simp
  · refine connected_join_compl_of_connected_induce (hdel1 va) fun z ↦ ?_
    rcases z with ⟨⟩ | vz <;> simp
  · let s0 : ({Sum.inr va, Sum.inr vb}ᶜ : Set (Unit ⊕ V)) := ⟨Sum.inl (), by simp⟩
    rw [connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨s0⟩⟩
    have hreach : ∀ z : ({Sum.inr va, Sum.inr vb}ᶜ : Set (Unit ⊕ V)),
        (((⊤ : SimpleGraph Unit).join G).induce
          ({Sum.inr va, Sum.inr vb}ᶜ : Set (Unit ⊕ V))).Reachable s0 z := by
      rintro ⟨⟨⟩ | vz, hz⟩
      · exact .refl s0
      · exact (show (((⊤ : SimpleGraph Unit).join G).induce _).Adj s0 ⟨Sum.inr vz, hz⟩ from
          join_adj_inl_inr (G := (⊤ : SimpleGraph Unit)) (H := G) () vz).reachable
    exact (hreach x).symm.trans (hreach y)

/-- **Chartrand--Harary Combinatorial Map Realization**: every finite $2$-vertex-connected
outerplanar simple graph `G` admits a combinatorial planar map `M` and reference dart `d_out` such
that `PlanarMap.IsOuterplanarFace M d_out`. -/
theorem IsOuterplanar.exists_planarMap_isOuterplanarFace [Finite V] {G : SimpleGraph V}
    (hG : PlanarExtremal.IsOuterplanar G) (h2 : G.IsVertexConnected 2) :
    ∃ (M : PlanarMap G) (d_out : G.Dart), PlanarMap.IsOuterplanarFace M d_out := by
  cases nonempty_fintype V
  let J := (⊤ : SimpleGraph Unit).join G
  let star : Unit ⊕ V := Sum.inl ()
  have hJ3 : J.IsVertexConnected 3 := isVertexConnected_three_join_unit h2
  have hJ2 : J.IsVertexConnected 2 := by
    obtain ⟨h4, hpair⟩ := (isVertexConnected_three_iff_pair J).mp hJ3
    rw [isVertexConnected_two_iff_card]
    exact ⟨by omega, fun w ↦ (by simp : ({w, w}ᶜ : Set (Unit ⊕ V)) = {w}ᶜ) ▸ hpair w w⟩
  obtain ⟨MJ⟩ :=
    (IsOuterplanar.isWagnerPlanar_join hG).exists_planarMap_of_isVertexConnected_three hJ3
  obtain ⟨hcard3, _⟩ := (isVertexConnected_two_iff_card G).mp h2
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let e₀ : J.Dart := ⟨(star, Sum.inr v₀), join_adj_inl_inr () v₀⟩
  let MH : PlanarMap (J.induce ({star}ᶜ : Set (Unit ⊕ V))) := MJ.deleteVertex hJ2 star
  let hdisj₀ := MJ.facePerm_disjoint_of_fst_eq hJ2 (rfl : e₀.fst = star)
  let dH := dartLiftCompl star (MJ.facePerm e₀) hdisj₀.1 hdisj₀.2
  have houtH : PlanarMap.IsOuterplanarFace MH dH := by
    rw [PlanarMap.isOuterplanarFace_iff]
    rintro ⟨⟨⟩ | v, hv⟩
    · exact (hv rfl).elim
    · let ev : J.Dart := ⟨(star, Sum.inr v), join_adj_inl_inr () v⟩
      let hdisj_v := MJ.facePerm_disjoint_of_fst_eq hJ2 (rfl : ev.fst = star)
      let dv := dartLiftCompl star (MJ.facePerm ev) hdisj_v.1 hdisj_v.2
      rw [onOuter_iff]
      refine ⟨dv, (MJ.deleteVertex_mem_merged_iff hJ2 (rfl : e₀.fst = star) dv).mpr
        ⟨ev, rfl, by rw [dartInclCompl_dartLiftCompl]; exact MJ.sameFace_symm ⟨1, by simp⟩⟩, ?_⟩
      apply Subtype.ext; change (MJ.facePerm ev).fst = Sum.inr v; rw [MJ.facePerm_fst]
  let isoJG : J.induce ({star}ᶜ : Set (Unit ⊕ V)) ≃g G :=
    { toFun := fun x ↦ match hx : x.1 with | Sum.inl () => (x.2 hx).elim | Sum.inr v => v
      invFun := fun v ↦ ⟨Sum.inr v, Sum.inr_ne_inl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with ⟨⟩ | v
        · exact (hx rfl).elim
        · rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨⟨⟩ | vx, hx⟩
        · exact (hx rfl).elim
        · rcases y with ⟨⟨⟩ | vy, hy⟩
          · exact (hy rfl).elim
          · exact (join_adj_inr (G := (⊤ : SimpleGraph Unit)) (H := G)).symm }
  exact ⟨MH.ofIso isoJG, PlanarMap.dartEquivOfIso isoJG dH,
    (PlanarMap.ofIso_isOuterplanarFace_iff isoJG MH dH).mpr houtH⟩

end OuterplanarFace

/-! ### 2. Cyclic Enumeration, Chord Separation, and Hamiltonicity -/

section HamiltonianAndChords

variable {V : Type*}

/-- In any $2$-vertex-connected finite planar map, a dart and its reversal never lie on the same
face. -/
theorem PlanarMap.not_sameFace_symm [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    ¬ M.SameFace d d.symm := by
  intro hsf
  obtain ⟨m, hm3, _, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 d
  obtain ⟨j, hj⟩ := (hsame d.symm).mp hsf
  have hj1 : j = ⟨1, by omega⟩ := hc_inj <| by
    change ((M.facePerm ^ j.1) d).fst = (M.facePerm d).fst; rw [hj, M.facePerm_fst]; rfl
  have hfp1 : M.facePerm d = d.symm := by rw [hj1] at hj; simpa using hj
  have h20 : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj <| by
    change ((M.facePerm ^ 2) d).fst = d.fst; rw [pow_two, Perm.mul_apply, hfp1, M.facePerm_fst]; rfl
  have hval : (2 : ℕ) = 0 := congrArg Fin.val h20
  omega

private lemma minimalPeriod_eq_of_pow_eq_of_inj {X : Type*} [Finite X] {σ : Perm X} {d : X}
    {m : ℕ} (hm : 0 < m) (hper : (σ ^ m) d = d)
    (hinj : ∀ i j : ℕ, i < m → j < m → (σ ^ i) d = (σ ^ j) d → i = j) :
    Function.minimalPeriod σ d = m := by
  have hpt : Function.IsPeriodicPt σ m d := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hper
  have hle : Function.minimalPeriod σ d ≤ m := hpt.minimalPeriod_le hm
  have hpos : 0 < Function.minimalPeriod σ d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)
  by_contra hne
  have hper' : (σ ^ Function.minimalPeriod σ d) d = d := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have h0 := hinj (Function.minimalPeriod σ d) 0 (lt_of_le_of_ne hle hne) hm (by simpa using hper')
  omega

/-- **Outer-Face Hamiltonian Enumeration**: if `G` is a finite $2$-vertex-connected simple graph
and `PlanarMap.IsOuterplanarFace M d_out`, then `3 ≤ Nat.card V` and
`i ↦ ((M.facePerm ^ i.1) d_out).fst` defines an equivalence `e : Fin (Nat.card V) ≃ V` enumerating
the outer-face cycle. -/
theorem PlanarMap.IsOuterplanarFace.exists_hamiltonian_enum [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {M : PlanarMap G} {d_out : G.Dart}
    (hout : PlanarMap.IsOuterplanarFace M d_out) :
    ∃ e : Fin (Nat.card V) ≃ V,
      3 ≤ Nat.card V ∧
      Function.minimalPeriod M.facePerm d_out = Nat.card V ∧
      (M.facePerm ^ Nat.card V) d_out = d_out ∧
      (∀ i : Fin (Nat.card V), e i = ((M.facePerm ^ i.1) d_out).fst) ∧
      (∀ i : Fin (Nat.card V),
        G.Adj (e i) (e ⟨(i.1 + 1) % Nat.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) ∧
      (∀ d : G.Dart, M.SameFace d_out d ↔
        ∃ i : Fin (Nat.card V), (M.facePerm ^ i.1) d_out = d) := by
  have hfinD : Finite G.Dart := M.finite_dart
  obtain ⟨m, hm3, hper, hinj_dart, hc_inj, hc_adj, hsame⟩ := M.exists_faceCycle_enum h2 d_out
  have hc_surj : Surjective (fun i : Fin m ↦ ((M.facePerm ^ i.1) d_out).fst) := fun v ↦ by
    obtain ⟨d, hd_sf, rfl⟩ :=
      (onOuter_iff M d_out v).mp ((PlanarMap.isOuterplanarFace_iff.mp hout) v)
    obtain ⟨i, rfl⟩ := (hsame d).mp hd_sf; exact ⟨i, rfl⟩
  let e_m : Fin m ≃ V := Equiv.ofBijective _ ⟨hc_inj, hc_surj⟩
  have hm_eq : m = Nat.card V := by have hc := Nat.card_congr e_m; rwa [Nat.card_fin] at hc
  have hmin_eq : Function.minimalPeriod M.facePerm d_out = m :=
    minimalPeriod_eq_of_pow_eq_of_inj (by omega) hper hinj_dart
  subst hm_eq
  exact ⟨e_m, hm3, hmin_eq, hper, fun _ ↦ rfl, hc_adj, hsame⟩

private lemma enum_dart_snd_eq {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {e : Fin (Nat.card V) ≃ V} (hcard3 : 3 ≤ Nat.card V)
    (hper : (M.facePerm ^ Nat.card V) d_out = d_out)
    (he : ∀ i : Fin (Nat.card V), e i = ((M.facePerm ^ i.1) d_out).fst)
    (k : Fin (Nat.card V)) :
    ((M.facePerm ^ k.1) d_out).snd =
      e ⟨(k.1 + 1) % Nat.card V, Nat.mod_lt _ (by omega)⟩ := by
  rw [he, ← M.facePerm_fst ((M.facePerm ^ k.1) d_out), ← Perm.mul_apply, ← pow_succ']
  dsimp only
  by_cases hlt : k.1 + 1 < Nat.card V
  · rw [Nat.mod_eq_of_lt hlt]
  · have hk_eq : k.1 + 1 = Nat.card V := by omega
    rw [hk_eq, Nat.mod_self, pow_zero, Perm.one_apply, hper]

private lemma sameFace_dart_enum_iff {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {e : Fin (Nat.card V) ≃ V} (hcard3 : 3 ≤ Nat.card V)
    (hper : (M.facePerm ^ Nat.card V) d_out = d_out)
    (he : ∀ i : Fin (Nat.card V), e i = ((M.facePerm ^ i.1) d_out).fst)
    (hsame : ∀ d : G.Dart, M.SameFace d_out d ↔
      ∃ i : Fin (Nat.card V), (M.facePerm ^ i.1) d_out = d)
    {i j : Fin (Nat.card V)} (hadj : G.Adj (e i) (e j)) :
    M.SameFace d_out ⟨(e i, e j), hadj⟩ ↔ j.1 = (i.1 + 1) % Nat.card V := by
  rw [hsame]
  constructor
  · rintro ⟨k, hk⟩
    have hki : k = i := e.injective ((he k).trans (congrArg (fun d : G.Dart ↦ d.fst) hk))
    subst hki
    have hsnd : e ⟨(k.1 + 1) % Nat.card V, Nat.mod_lt _ (by omega)⟩ = e j :=
      (enum_dart_snd_eq hcard3 hper he k).symm.trans (congrArg (fun d : G.Dart ↦ d.snd) hk)
    exact (congrArg Fin.val (e.injective hsnd)).symm
  · intro hj_eq
    refine ⟨i, ?_⟩
    apply Dart.ext
    refine Prod.ext (he i).symm ?_
    rw [enum_dart_snd_eq hcard3 hper he i]; exact congrArg e (Fin.ext hj_eq.symm)

/-- **Chord-Arc Vertex Separation**: along the outer-face cyclic enumeration `e : Fin n ≃ V`
(`n = Nat.card V`), if `(e i, e j)` is an internal chord (`i.1 + 1 < j.1` and
`¬ (i.1 = 0 ∧ j.1 + 1 = n)`), then no vertex `e k` with `i.1 < k.1 < j.1` is adjacent in `G` to
any vertex `e l` with `l.1 < i.1 ∨ j.1 < l.1`. -/
theorem PlanarMap.IsOuterplanarFace.not_adj_of_chord_between [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart}
    (hout : PlanarMap.IsOuterplanarFace M d_out) (h2 : G.IsVertexConnected 2)
    {e : Fin (Nat.card V) ≃ V}
    (he : ∀ i : Fin (Nat.card V), e i = ((M.facePerm ^ i.1) d_out).fst)
    {i j k l : Fin (Nat.card V)} (hij_gap : i.1 + 1 < j.1)
    (hnot_wrap : ¬ (i.1 = 0 ∧ j.1 + 1 = Nat.card V)) (hchord : G.Adj (e i) (e j))
    (hk_in : i.1 < k.1 ∧ k.1 < j.1) (hl_out : l.1 < i.1 ∨ j.1 < l.1) :
    ¬ G.Adj (e k) (e l) := by
  obtain ⟨e₀, hcard3, _, hper, he₀, hadj_cyc, hsame⟩ := hout.exists_hamiltonian_enum h2
  obtain rfl : e = e₀ := Equiv.ext fun t ↦ (he t).trans (he₀ t).symm
  let b_u : G.Dart := (M.facePerm ^ i.1) d_out
  let b_w : G.Dart := (M.facePerm ^ j.1) d_out
  let d_ch : G.Dart := ⟨(e i, e j), hchord⟩
  have hbu_sf : M.SameFace d_out b_u := (hsame b_u).mpr ⟨i, rfl⟩
  have hbw_sf : M.SameFace d_out b_w := (hsame b_w).mpr ⟨j, rfl⟩
  have hnot_e : ¬ M.SameFace b_u d_ch := fun h ↦ by
    have h' := (sameFace_dart_enum_iff hcard3 hper he₀ hsame hchord).mp (hbu_sf.trans h)
    rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < Nat.card V)] at h'; omega
  have hnot_es : ¬ M.SameFace b_u d_ch.symm := fun h ↦ by
    have h' := (sameFace_dart_enum_iff hcard3 hper he₀ hsame hchord.symm).mp (hbu_sf.trans h)
    by_cases hlt : j.1 + 1 < Nat.card V
    · rw [Nat.mod_eq_of_lt hlt] at h'; omega
    · have hj_last : j.1 + 1 = Nat.card V := by omega
      rw [hj_last, Nat.mod_self] at h'; exact hnot_wrap ⟨h', hj_last⟩
  obtain ⟨cs⟩ := M.splitAlongChord h2 (hbu_sf.symm.trans hbw_sf) (he₀ i).symm (he₀ j).symm
    hnot_e hnot_es
  have hwalk_side : ∀ {A B : Set V}, A ∩ B = {e i, e j} →
      (∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) →
      ∀ {a b : Fin (Nat.card V)}, G.Adj (e a) (e b) → e a ∈ A ∧ e a ∉ B → b ≠ i → b ≠ j →
        e b ∈ A ∧ e b ∉ B := fun {A B} hint hsub {a b} hab ⟨haA, haB⟩ hbi hbj ↦ by
    have hbA : e b ∈ A := (hsub hab).elim And.right fun ⟨haB', _⟩ ↦ (haB haB').elim
    refine ⟨hbA, fun hbB ↦ ?_⟩
    rcases (hint ▸ ⟨hbA, hbB⟩ : e b ∈ ({e i, e j} : Set V)) with h1 | h2
    · exact hbi (e.injective h1)
    · exact hbj (e.injective h2)
  have harc_run : ∀ {A B : Set V} (hint : A ∩ B = {e i, e j})
      (hsub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
      (r s : ℕ) (hrs : r + s < Nat.card V), e ⟨r, by omega⟩ ∈ A ∧ e ⟨r, by omega⟩ ∉ B →
      (∀ u : ℕ, r < u → u ≤ r + s → u ≠ i.1 ∧ u ≠ j.1) →
      e ⟨r + s, hrs⟩ ∈ A ∧ e ⟨r + s, hrs⟩ ∉ B := by
    intro A B hint hsub r s; induction s with
    | zero => intro hrs h0 _; simpa using h0
    | succ s ih =>
      intro hrs h0 havoid
      have hprev := ih (by omega) h0 fun u h1 h2 ↦ havoid u h1 (by omega)
      have hadj_s : G.Adj (e ⟨r + s, by omega⟩) (e ⟨r + (s + 1), hrs⟩) := by
        have hc := hadj_cyc ⟨r + s, by omega⟩; dsimp only at hc
        have hfin : (⟨(r + s + 1) % Nat.card V, Nat.mod_lt _ (by omega)⟩ : Fin (Nat.card V)) =
            ⟨r + (s + 1), hrs⟩ := Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rwa [hfin] at hc
      obtain ⟨hne_i, hne_j⟩ := havoid (r + (s + 1)) (by omega) le_rfl
      exact hwalk_side hint hsub hadj_s hprev
        (fun h ↦ hne_i (congrArg Fin.val h)) (fun h ↦ hne_j (congrArg Fin.val h))
  have hsub₂ : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ cs.V₂ ∧ y ∈ cs.V₂) ∨ (x ∈ cs.V₁ ∧ y ∈ cs.V₁) :=
    fun _ _ h ↦ (cs.adj_subset h).symm
  have hint₂ : cs.V₂ ∩ cs.V₁ = {e i, e j} := Set.inter_comm cs.V₂ cs.V₁ ▸ cs.inter_eq
  have hk_mem : e k ∈ cs.V₁ ∧ e k ∉ cs.V₂ := by
    have hbu_snd : b_u.snd = e ⟨i.1 + 1, by omega⟩ := by
      dsimp [b_u]; rw [enum_dart_snd_eq hcard3 hper he₀ i]
      exact congrArg e (Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt (by omega)))
    have hr := harc_run cs.inter_eq cs.adj_subset (i.1 + 1) (k.1 - (i.1 + 1)) (by omega)
      (by simpa [hbu_snd] using cs.bu_snd_mem) (fun u _ _ ↦ ⟨by omega, by omega⟩)
    rwa [show (⟨i.1 + 1 + (k.1 - (i.1 + 1)), by omega⟩ : Fin (Nat.card V)) = k from
      Fin.ext (by dsimp only; omega)] at hr
  have hl_after : ∀ (t : ℕ), j.1 < t → (htn : t < Nat.card V) →
      e ⟨t, htn⟩ ∈ cs.V₂ ∧ e ⟨t, htn⟩ ∉ cs.V₁ := fun t htj htn ↦ by
    have hbw_snd : b_w.snd = e ⟨j.1 + 1, by omega⟩ := by
      dsimp [b_w]; rw [enum_dart_snd_eq hcard3 hper he₀ j]
      exact congrArg e (Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt (by omega)))
    have hr := harc_run hint₂ hsub₂ (j.1 + 1) (t - (j.1 + 1)) (by omega)
      (by simpa [hbw_snd] using cs.bw_snd_mem) (fun u _ _ ↦ ⟨by omega, by omega⟩)
    rwa [show (⟨j.1 + 1 + (t - (j.1 + 1)), by omega⟩ : Fin (Nat.card V)) = ⟨t, htn⟩ from
      Fin.ext (by dsimp only; omega)] at hr
  have hl_mem : e l ∈ cs.V₂ ∧ e l ∉ cs.V₁ := by
    rcases hl_out with hlt | hgt
    · have h0_mem : e ⟨0, by omega⟩ ∈ cs.V₂ ∧ e ⟨0, by omega⟩ ∉ cs.V₁ := by
        by_cases hj_lt : j.1 + 1 < Nat.card V
        · have hlast := hl_after (Nat.card V - 1) (by omega) (by omega)
          have hadj_wrap : G.Adj (e ⟨Nat.card V - 1, by omega⟩) (e ⟨0, by omega⟩) := by
            have hc := hadj_cyc ⟨Nat.card V - 1, by omega⟩; dsimp only at hc
            rw [show Nat.card V - 1 + 1 = Nat.card V by omega] at hc
            simpa [Nat.mod_self] using hc
          exact hwalk_side hint₂ hsub₂ hadj_wrap hlast
            (fun h ↦ by have hv : 0 = i.1 := congrArg Fin.val h; omega)
            (fun h ↦ by have hv : 0 = j.1 := congrArg Fin.val h; omega)
        · have hj_last : j.1 + 1 = Nat.card V := by omega
          have hbw_snd : b_w.snd = e ⟨0, by omega⟩ := by
            dsimp [b_w]; rw [enum_dart_snd_eq hcard3 hper he₀ j]
            exact congrArg e (Fin.ext (by dsimp only; rw [hj_last, Nat.mod_self]))
          simpa [hbw_snd] using cs.bw_snd_mem
      have hr := harc_run hint₂ hsub₂ 0 l.1 (by omega) h0_mem (fun u _ _ ↦ ⟨by omega, by omega⟩)
      rwa [show (⟨0 + l.1, by omega⟩ : Fin (Nat.card V)) = l from
        Fin.ext (by dsimp only; omega)] at hr
    · exact hl_after l.1 hgt l.2
  exact fun hkl ↦ (cs.adj_subset hkl).elim (fun ⟨_, hl1⟩ ↦ hl_mem.2 hl1)
    (fun ⟨hk2, _⟩ ↦ hk_mem.2 hk2)

/-- **Non-Crossing Chords**: along the outer-face cyclic enumeration `e : Fin (Nat.card V) ≃ V`,
if `a.1 < b.1`, `b.1 < p.1`, and `p.1 < q.1`, then `(e a, e p)` and `(e b, e q)` cannot both be
edges of `G`. -/
theorem PlanarMap.IsOuterplanarFace.not_adj_crossing [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart}
    (hout : PlanarMap.IsOuterplanarFace M d_out) (h2 : G.IsVertexConnected 2)
    {e : Fin (Nat.card V) ≃ V}
    (he : ∀ i : Fin (Nat.card V), e i = ((M.facePerm ^ i.1) d_out).fst)
    {a b p q : Fin (Nat.card V)} (hab : a.1 < b.1) (hbp : b.1 < p.1) (hpq : p.1 < q.1) :
    ¬ (G.Adj (e a) (e p) ∧ G.Adj (e b) (e q)) := fun ⟨hap, hbq⟩ ↦
  hout.not_adj_of_chord_between h2 he
    (by omega : a.1 + 1 < p.1) (by have hqn := q.2; omega) hap ⟨hab, hbp⟩ (Or.inr hpq) hbq

/-- Every finite $2$-vertex-connected simple graph admitting an outerplanar face contains a
spanning cycle `cycleGraph (Nat.card V) ⊑ G`. -/
theorem PlanarMap.IsOuterplanarFace.cycleGraph_natCard_isContained [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {M : PlanarMap G} {d_out : G.Dart}
    (hout : PlanarMap.IsOuterplanarFace M d_out) : cycleGraph (Nat.card V) ⊑ G := by
  obtain ⟨e, hcard3, _, _, _, hadj_cyc, _⟩ :=
    PlanarMap.IsOuterplanarFace.exists_hamiltonian_enum h2 hout
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Nat.card V = k + 3 := ⟨Nat.card V - 3, by omega⟩
  have hstep : ∀ i : Fin (k + 3),
      G.Adj (e (finCongr hk.symm i)) (e (finCongr hk.symm (i + 1))) := fun i ↦ by
    have hc := hadj_cyc (finCongr hk.symm i)
    have hmod : (finCongr hk.symm (i + 1)) =
        ⟨((finCongr hk.symm i).1 + 1) % Nat.card V, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; change ((i + 1 : Fin (k + 3)) : ℕ) = (i.1 + 1) % Nat.card V; rw [hk]
      by_cases hlt : i.1 + 1 < k + 3
      · rw [Fin.val_add_one_of_lt (Fin.lt_def.mpr (by simpa using hlt)), Nat.mod_eq_of_lt hlt]
      · have hi_eq : i = Fin.last (k + 2) := Fin.ext (by simp; omega)
        rw [hi_eq, Fin.last_add_one]; simp only [Fin.val_zero, Fin.val_last]
        rw [show k + 2 + 1 = k + 3 by omega, Nat.mod_self]
    rwa [hmod]
  refine hk ▸ ⟨⟨⟨fun i ↦ e (finCongr hk.symm i), fun {u v} huv ↦ ?_⟩,
    e.injective.comp (finCongr hk.symm).injective⟩⟩
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at huv
  exact huv.elim (fun h ↦ h ▸ (hstep v).symm) (fun h ↦ h ▸ hstep u)

/-- Every finite $2$-vertex-connected outerplanar simple graph contains a spanning cycle
`cycleGraph (Nat.card V) ⊑ G`. -/
theorem IsOuterplanar.cycleGraph_natCard_isContained_of_isVertexConnected_two [Finite V]
    {G : SimpleGraph V} (hG : PlanarExtremal.IsOuterplanar G) (h2 : G.IsVertexConnected 2) :
    cycleGraph (Nat.card V) ⊑ G :=
  let ⟨_, _, hout⟩ := IsOuterplanar.exists_planarMap_isOuterplanarFace hG h2
  PlanarMap.IsOuterplanarFace.cycleGraph_natCard_isContained h2 hout

/-- **Hamiltonicity of Finite $2$-Connected Outerplanar Graphs**: every finite $2$-vertex-connected
outerplanar simple graph is Hamiltonian (`G.IsHamiltonian`). -/
theorem IsOuterplanar.isHamiltonian_of_isVertexConnected_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : PlanarExtremal.IsOuterplanar G) (h2 : G.IsVertexConnected 2) :
    G.IsHamiltonian := by
  rw [isHamiltonian_iff_cycleGraph_isContained ((isVertexConnected_two_iff_card G).mp h2).1,
    ← Nat.card_eq_fintype_card]
  exact IsOuterplanar.cycleGraph_natCard_isContained_of_isVertexConnected_two hG h2

/-- Explicit Hamiltonian cycle walk extraction: every finite $2$-vertex-connected outerplanar
simple graph possesses a Hamiltonian cycle walk `p : G.Walk v₀ v₀`. -/
theorem IsOuterplanar.exists_isHamiltonianCycle_of_isVertexConnected_two [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : PlanarExtremal.IsOuterplanar G) (h2 : G.IsVertexConnected 2) :
    ∃ v₀ : V, ∃ p : G.Walk v₀ v₀, p.IsHamiltonianCycle := by
  cases nonempty_fintype V
  have hcard3 := ((isVertexConnected_two_iff_card G).mp h2).1
  exact (IsOuterplanar.isHamiltonian_of_isVertexConnected_two hG h2) (by omega)

end HamiltonianAndChords

/-! ### 3. Fiorini's Subcubic Outerplanar Structure Lemma -/

section FioriniSubcubic

variable {V : Type*}

/-- **Fiorini's Subcubic Outerplanar Structure Lemma**: every finite $2$-vertex-connected
outerplanar simple graph `G` with maximum degree `G.maxDegree = 3` contains either two adjacent
vertices of degree `2` or three mutually adjacent vertices of degrees `3`, `2`, and `3`. -/
theorem IsOuterplanar.exists_adj_degree_two_or_triangle_of_maxDegree_eq_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2)
    (hout : PlanarExtremal.IsOuterplanar G) (hΔ : G.maxDegree = 3) :
    (∃ u v : V, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2) ∨
      (∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧
        G.degree u = 3 ∧ G.degree w = 3 ∧ G.degree v = 2) := by
  classical
  obtain ⟨M, d_out, hM⟩ := IsOuterplanar.exists_planarMap_isOuterplanarFace hout h2
  obtain ⟨hcard3, _⟩ := (isVertexConnected_two_iff_card G).mp h2
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := G.exists_maximal_degree_vertex
  have hx₀_deg : G.degree x₀ = 3 := hx₀.symm.trans hΔ
  have hcard4 : 4 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]; have hlt := G.degree_lt_card_verts x₀; omega
  let chordSpan : ℕ → Prop := fun L ↦
    2 ≤ L ∧ L ≤ Nat.card V - 2 ∧
      ∃ d₀ : G.Dart, M.SameFace d_out d₀ ∧ G.Adj d₀.fst ((M.facePerm ^ L) d₀).fst
  have hex_span : ∃ L : ℕ, chordSpan L := by
    obtain ⟨d_x, hdx_sf, hdx_fst⟩ :=
      (onOuter_iff M d_out x₀).mp ((PlanarMap.isOuterplanarFace_iff.mp hM) x₀)
    have hMx : PlanarMap.IsOuterplanarFace M d_x :=
      (PlanarMap.isOuterplanarFace_congr_sameFace hdx_sf).mp hM
    obtain ⟨e0, _, _, _, he0, _, _⟩ := hMx.exists_hamiltonian_enum h2
    have he0_zero : e0 ⟨0, by omega⟩ = x₀ := by rw [he0]; simpa using hdx_fst
    let T : Finset V := {e0 ⟨1, by omega⟩, e0 ⟨Nat.card V - 1, by omega⟩}
    let S : Finset V := G.neighborFinset x₀ \ T
    have hS_pos : 0 < S.card := by
      have hT : T.card ≤ 2 := Finset.card_le_two
      have hnb : (G.neighborFinset x₀).card = 3 := by
        rw [G.card_neighborFinset_eq_degree, hx₀_deg]
      have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset x₀) T
      have h2 :=
        Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x₀) (s₂ := T))
      dsimp only [S]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hS_pos
    rw [Finset.mem_sdiff, G.mem_neighborFinset] at hy
    have hyT : y ≠ e0 ⟨1, by omega⟩ ∧ y ≠ e0 ⟨Nat.card V - 1, by omega⟩ := by
      simpa [T, not_or] using hy.2
    let idx := e0.symm y
    have hy_eq : e0 idx = y := e0.apply_symm_apply y
    have hne0 : idx.1 ≠ 0 := fun h0 ↦
      hy.1.ne (by rw [← he0_zero, ← hy_eq]; exact congrArg e0 (Fin.ext (by dsimp only; omega)))
    have hne1 : idx.1 ≠ 1 := fun h1 ↦
      hyT.1 (by rw [← hy_eq]; exact congrArg e0 (Fin.ext (by dsimp only; omega)))
    have hne_last : idx.1 ≠ Nat.card V - 1 := fun hl ↦
      hyT.2 (by rw [← hy_eq]; exact congrArg e0 (Fin.ext (by dsimp only; omega)))
    refine ⟨idx.1, by omega, by have hlt := idx.2; omega, d_x, hdx_sf, ?_⟩
    rw [hdx_fst, ← he0 idx, hy_eq]; exact hy.1
  let L₀ := Nat.find hex_span
  obtain ⟨hL2, hLn, d₀, hd₀_sf, hadj_L₀⟩ := Nat.find_spec hex_span
  have hL2' : 2 ≤ L₀ := hL2; have hLn' : L₀ ≤ Nat.card V - 2 := hLn
  have hM₀ : PlanarMap.IsOuterplanarFace M d₀ :=
    (PlanarMap.isOuterplanarFace_congr_sameFace hd₀_sf).mp hM
  obtain ⟨e, _, _, _, he, hadj_cyc, _⟩ := hM₀.exists_hamiltonian_enum h2
  have hadj_0L : G.Adj (e ⟨0, by omega⟩) (e ⟨L₀, by omega⟩) := by
    rw [he ⟨0, by omega⟩, he ⟨L₀, by omega⟩]; simpa using hadj_L₀
  have hno_short : ∀ (a b : ℕ) (hab : a < b) (hbL : b ≤ L₀), 2 ≤ b - a → b - a < L₀ →
      ¬ G.Adj (e ⟨a, by omega⟩) (e ⟨b, by omega⟩) := fun a b hab hbL h2ba hlt_ba hadj_ab ↦ by
    refine Nat.find_min hex_span hlt_ba ⟨h2ba, by omega, (M.facePerm ^ a) d₀,
      hd₀_sf.trans ⟨(a : ℤ), by rw [zpow_natCast]⟩, ?_⟩
    have hpow : (M.facePerm ^ (b - a)) ((M.facePerm ^ a) d₀) = (M.facePerm ^ b) d₀ := by
      rw [← Perm.mul_apply, ← pow_add, show (b - a) + a = b by omega]
    rw [hpow, ← he ⟨a, by omega⟩, ← he ⟨b, by omega⟩]; exact hadj_ab
  have hadj_consec : ∀ (k : ℕ) (hk : k + 1 < Nat.card V),
      G.Adj (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩) := fun k hk ↦ by
    have hc := hadj_cyc ⟨k, by omega⟩; dsimp only at hc
    have hfin : (⟨(k + 1) % Nat.card V, Nat.mod_lt _ (by omega)⟩ : Fin (Nat.card V)) =
        ⟨k + 1, hk⟩ := Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt hk)
    rwa [hfin] at hc
  have hdeg_int : ∀ (k : ℕ) (hk0 : 0 < k) (hkL : k < L₀),
      G.degree (e ⟨k, by omega⟩) = 2 := fun k hk0 hkL ↦ by
    have hnb_eq : G.neighborFinset (e ⟨k, by omega⟩) =
        {e ⟨k - 1, by omega⟩, e ⟨k + 1, by omega⟩} := by
      ext z; rw [G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hkz
        let m := e.symm z; have hm_eq : e m = z := e.apply_symm_apply z
        rw [← hm_eq] at hkz ⊢
        have hm_le : m.1 ≤ L₀ := by
          by_contra hgt
          exact hM₀.not_adj_of_chord_between h2 he (i := ⟨0, by omega⟩) (j := ⟨L₀, by omega⟩)
            (k := ⟨k, by omega⟩) (l := m) (by dsimp only; omega) (by dsimp only; omega) hadj_0L
            ⟨by dsimp only; omega, by dsimp only; omega⟩ (Or.inr (by dsimp only; omega)) hkz
        have hmk : m.1 ≠ k := fun h ↦ hkz.ne (congrArg e (Fin.ext (by dsimp only; omega)))
        by_cases hlt : m.1 < k
        · by_cases hm1 : m.1 = k - 1
          · left; exact congrArg e (Fin.ext (by dsimp only; omega))
          · exact (hno_short m.1 k hlt (by omega) (by omega) (by omega) hkz.symm).elim
        · by_cases hm1 : m.1 = k + 1
          · right; exact congrArg e (Fin.ext (by dsimp only; omega))
          · exact (hno_short k m.1 (by omega) hm_le (by omega) (by omega) hkz).elim
      · rintro (rfl | rfl)
        · have hc := hadj_consec (k - 1) (by omega)
          have hfin : (⟨k - 1 + 1, by omega⟩ : Fin (Nat.card V)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin] at hc; exact hc.symm
        · exact hadj_consec k (by omega)
    rw [← G.card_neighborFinset_eq_degree, hnb_eq, Finset.card_pair]
    exact fun heq ↦ by have hv : k - 1 = k + 1 := congrArg Fin.val (e.injective heq); omega
  by_cases hL3 : 3 ≤ L₀
  · exact Or.inl ⟨e ⟨1, by omega⟩, e ⟨2, by omega⟩, hadj_consec 1 (by omega),
      hdeg_int 1 (by omega) (by omega), hdeg_int 2 (by omega) (by omega)⟩
  · right
    have hL_eq : L₀ = 2 := by omega
    let u := e ⟨0, by omega⟩; let v := e ⟨1, by omega⟩; let w := e ⟨2, by omega⟩
    have hadj_uv : G.Adj u v := hadj_consec 0 (by omega)
    have hadj_vw : G.Adj v w := hadj_consec 1 (by omega)
    have hadj_uw : G.Adj u w := by
      have hfin : (⟨L₀, by omega⟩ : Fin (Nat.card V)) = ⟨2, by omega⟩ :=
        Fin.ext (by dsimp only; exact hL_eq)
      simpa [u, w, hfin] using hadj_0L
    have hadj_last0 : G.Adj (e ⟨Nat.card V - 1, by omega⟩) u := by
      have hc := hadj_cyc ⟨Nat.card V - 1, by omega⟩; dsimp only at hc
      rw [show Nat.card V - 1 + 1 = Nat.card V by omega] at hc
      simpa [u, Nat.mod_self] using hc
    have hdeg_three : ∀ (x a b c : V),
        G.Adj x a → G.Adj x b → G.Adj x c → a ≠ b → a ≠ c → b ≠ c → G.degree x = 3 :=
      fun x a b c hxa hxb hxc hab hac hbc ↦ by
        have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset x := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [G.mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc,
          G.card_neighborFinset_eq_degree] at hc
        have hle : G.degree x ≤ 3 := hΔ ▸ G.degree_le_maxDegree x; omega
    have hne_fin : ∀ (p q : ℕ) (hp : p < Nat.card V) (hq : q < Nat.card V),
        p ≠ q → e ⟨p, hp⟩ ≠ e ⟨q, hq⟩ := fun p q _ _ hpq heq ↦
      hpq (congrArg Fin.val (e.injective heq))
    exact ⟨u, v, w, hadj_uv, hadj_vw, hadj_uw,
      hdeg_three u v w (e ⟨Nat.card V - 1, by omega⟩) hadj_uv hadj_uw hadj_last0.symm
        (hne_fin 1 2 _ _ (by omega)) (hne_fin 1 (Nat.card V - 1) _ _ (by omega))
        (hne_fin 2 (Nat.card V - 1) _ _ (by omega)),
      hdeg_three w u v (e ⟨3, by omega⟩) hadj_uw.symm hadj_vw.symm (hadj_consec 2 (by omega))
        (hne_fin 0 1 _ _ (by omega)) (hne_fin 0 3 _ _ (by omega)) (hne_fin 1 3 _ _ (by omega)),
      hdeg_int 1 (by omega) (by omega)⟩

end FioriniSubcubic

/-! ### 4. Outerplanar Triangulations, Internal Edges, and Outerplanar Internal Triangles -/

section OuterplanarTriangulation

variable {V : Type*}

namespace PlanarMap

/-- A combinatorial planar map `M` with reference dart `d_out` is a **bounded-triangle outerplanar
map** (`PaperLib.SimpleGraph.PlanarMap.IsBoundedTriangleMap`) if
`PaperLib.SimpleGraph.PlanarMap.IsOuterplanarFace M d_out` and every face distinct from the outer
face has minimal period `3`. -/
@[expose] def IsBoundedTriangleMap {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) :
    Prop :=
  IsOuterplanarFace M d_out ∧
    ∀ d : G.Dart, ¬ M.SameFace d_out d → Function.minimalPeriod M.facePerm d = 3

/-- Definitional expansion of `PaperLib.SimpleGraph.PlanarMap.IsBoundedTriangleMap`. -/
theorem isBoundedTriangleMap_def {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) :
    IsBoundedTriangleMap M d_out = (IsOuterplanarFace M d_out ∧
      ∀ d : G.Dart, ¬ M.SameFace d_out d → Function.minimalPeriod M.facePerm d = 3) := rfl

@[grind =]
theorem isBoundedTriangleMap_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} :
    IsBoundedTriangleMap M d_out ↔ IsOuterplanarFace M d_out ∧
      ∀ d : G.Dart, ¬ M.SameFace d_out d → Function.minimalPeriod M.facePerm d = 3 := Iff.rfl

/-- An unordered pair `e : Sym2 V` is an **internal edge**
(`PaperLib.SimpleGraph.PlanarMap.IsInternalEdge`) of `(M, d_out)` if `e ∈ G.edgeSet` and no dart
on the outer face of `d_out` has underlying edge `e`. -/
@[expose] def IsInternalEdge {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∀ d : G.Dart, M.SameFace d_out d → s(d.fst, d.snd) ≠ e

/-- Definitional expansion of `PaperLib.SimpleGraph.PlanarMap.IsInternalEdge`. -/
theorem isInternalEdge_def {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (e : Sym2 V) :
    IsInternalEdge M d_out e =
      (e ∈ G.edgeSet ∧ ∀ d : G.Dart, M.SameFace d_out d → s(d.fst, d.snd) ≠ e) := rfl

@[grind =]
theorem isInternalEdge_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} {e : Sym2 V} :
    IsInternalEdge M d_out e ↔
      e ∈ G.edgeSet ∧ ∀ d : G.Dart, M.SameFace d_out d → s(d.fst, d.snd) ≠ e := Iff.rfl

/-- Dart-level characterization of `PaperLib.SimpleGraph.PlanarMap.IsInternalEdge` on `s(x, y)`:
`x` and `y` are adjacent in `G` and neither `(x → y)` nor `(y → x)` lies on the outer face. -/
theorem isInternalEdge_mk_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} {x y : V} :
    IsInternalEdge M d_out s(x, y) ↔ ∃ hxy : G.Adj x y,
      ¬ M.SameFace d_out ⟨(x, y), hxy⟩ ∧ ¬ M.SameFace d_out ⟨(y, x), hxy.symm⟩ := by
  rw [isInternalEdge_iff, mem_edgeSet]
  refine ⟨fun ⟨hxy, hall⟩ ↦ ⟨hxy, fun h1 ↦ hall _ h1 rfl, fun h2 ↦ hall _ h2 Sym2.eq_swap⟩,
    fun ⟨hxy, hn1, hn2⟩ ↦ ⟨hxy, fun d hd heq ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨hf, hs⟩ | ⟨hf, hs⟩
  · exact hn1 ((by apply Dart.ext; exact Prod.ext hf hs : d = ⟨(x, y), hxy⟩) ▸ hd)
  · exact hn2 ((by apply Dart.ext; exact Prod.ext hf hs : d = ⟨(y, x), hxy.symm⟩) ▸ hd)

/-- A finite vertex set `T : Finset V` is an **outerplanar internal triangle**
(`PaperLib.SimpleGraph.PlanarMap.IsOuterplanarInternalTriangle`) of `(M, d_out)` when `T` is the
vertex set of a bounded triangular face of `M` all three of whose edges are internal to
`(M, d_out)`. -/
@[expose] def IsOuterplanarInternalTriangle {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (T : Finset V) : Prop :=
  ∃ d : G.Dart, ¬ M.SameFace d_out d ∧ Function.minimalPeriod M.facePerm d = 3 ∧
    (T : Set V) = {d.fst, d.snd, (M.facePerm d).snd} ∧
    ∀ d' : G.Dart, M.SameFace d d' → IsInternalEdge M d_out s(d'.fst, d'.snd)

/-- Definitional expansion of
`PaperLib.SimpleGraph.PlanarMap.IsOuterplanarInternalTriangle`. -/
theorem isOuterplanarInternalTriangle_def {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (T : Finset V) : IsOuterplanarInternalTriangle M d_out T =
      (∃ d : G.Dart, ¬ M.SameFace d_out d ∧ Function.minimalPeriod M.facePerm d = 3 ∧
        (T : Set V) = {d.fst, d.snd, (M.facePerm d).snd} ∧
        ∀ d' : G.Dart, M.SameFace d d' → IsInternalEdge M d_out s(d'.fst, d'.snd)) := rfl

@[grind =]
theorem isOuterplanarInternalTriangle_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T : Finset V} : IsOuterplanarInternalTriangle M d_out T ↔
      ∃ d : G.Dart, ¬ M.SameFace d_out d ∧ Function.minimalPeriod M.facePerm d = 3 ∧
        (T : Set V) = {d.fst, d.snd, (M.facePerm d).snd} ∧
        ∀ d' : G.Dart, M.SameFace d d' → IsInternalEdge M d_out s(d'.fst, d'.snd) := Iff.rfl

end PlanarMap

/-- A simple graph `G` is an **outerplanar triangulation**
(`PaperLib.SimpleGraph.IsOuterplanarTriangulation`) when `G` is outerplanar, $2$-vertex-connected,
and admits a bounded-triangle outerplanar map `(M, d_out)`. -/
@[expose] def IsOuterplanarTriangulation (G : SimpleGraph V) : Prop :=
  PlanarExtremal.IsOuterplanar G ∧ G.IsVertexConnected 2 ∧
    ∃ (M : PlanarMap G) (d_out : G.Dart), PlanarMap.IsBoundedTriangleMap M d_out

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOuterplanarTriangulation`. -/
theorem isOuterplanarTriangulation_def (G : SimpleGraph V) :
    IsOuterplanarTriangulation G = (PlanarExtremal.IsOuterplanar G ∧ G.IsVertexConnected 2 ∧
      ∃ (M : PlanarMap G) (d_out : G.Dart), PlanarMap.IsBoundedTriangleMap M d_out) := rfl

@[grind =]
theorem isOuterplanarTriangulation_iff {G : SimpleGraph V} :
    IsOuterplanarTriangulation G ↔ PlanarExtremal.IsOuterplanar G ∧ G.IsVertexConnected 2 ∧
      ∃ (M : PlanarMap G) (d_out : G.Dart), PlanarMap.IsBoundedTriangleMap M d_out := Iff.rfl

/-- A finite vertex set `T : Finset V` is an **outerplanar internal triangle**
(`PaperLib.SimpleGraph.IsOuterplanarInternalTriangle`) of `G` if `T` is an outerplanar internal
triangle in some bounded-triangle outerplanar map `(M, d_out)` on `G`. -/
@[expose] def IsOuterplanarInternalTriangle (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∃ (M : PlanarMap G) (d_out : G.Dart),
    PlanarMap.IsBoundedTriangleMap M d_out ∧ PlanarMap.IsOuterplanarInternalTriangle M d_out T

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOuterplanarInternalTriangle`. -/
theorem isOuterplanarInternalTriangle_def (G : SimpleGraph V) (T : Finset V) :
    IsOuterplanarInternalTriangle G T = ∃ (M : PlanarMap G) (d_out : G.Dart),
      PlanarMap.IsBoundedTriangleMap M d_out ∧
        PlanarMap.IsOuterplanarInternalTriangle M d_out T := rfl

@[grind =]
theorem isOuterplanarInternalTriangle_iff {G : SimpleGraph V} {T : Finset V} :
    IsOuterplanarInternalTriangle G T ↔ ∃ (M : PlanarMap G) (d_out : G.Dart),
      PlanarMap.IsBoundedTriangleMap M d_out ∧
        PlanarMap.IsOuterplanarInternalTriangle M d_out T := Iff.rfl

/-- A simple graph `G` **has an outerplanar internal triangle**
(`PaperLib.SimpleGraph.HasOuterplanarInternalTriangle`) if some finite vertex subset `T : Finset V`
is an outerplanar internal triangle of `G`. -/
@[expose] def HasOuterplanarInternalTriangle (G : SimpleGraph V) : Prop :=
  ∃ T : Finset V, IsOuterplanarInternalTriangle G T

/-- Definitional expansion of `PaperLib.SimpleGraph.HasOuterplanarInternalTriangle`. -/
theorem hasOuterplanarInternalTriangle_def (G : SimpleGraph V) :
    HasOuterplanarInternalTriangle G = ∃ T : Finset V, IsOuterplanarInternalTriangle G T := rfl

@[grind =]
theorem hasOuterplanarInternalTriangle_iff {G : SimpleGraph V} :
    HasOuterplanarInternalTriangle G ↔ ∃ T : Finset V, IsOuterplanarInternalTriangle G T := Iff.rfl

private lemma orbitCount_dartSymmPerm_eq_ncard_edgeSet (G : SimpleGraph V) :
    TauCeti.orbitCount G.dartSymmPerm = G.edgeSet.ncard ∧
      Nat.card G.Dart = 2 * G.edgeSet.ncard := by
  have hzpow : ∀ (k : ℤ) (d : G.Dart),
      s(((G.dartSymmPerm ^ k) d).fst, ((G.dartSymmPerm ^ k) d).snd) = s(d.fst, d.snd) := fun k ↦
    Int.induction_on k (fun d ↦ by simp)
      (fun _ ih d ↦ by
        rw [zpow_add_one, Perm.mul_apply, ih, dartSymmPerm_apply]; exact Sym2.eq_swap)
      (fun _ ih d ↦ by
        rw [zpow_sub_one, Perm.mul_apply, ih]
        have hinv : G.dartSymmPerm⁻¹ d = d.symm := G.dartSymmPerm.injective (by simp)
        change s((G.dartSymmPerm⁻¹ d).fst, (G.dartSymmPerm⁻¹ d).snd) = s(d.fst, d.snd)
        rw [hinv]; exact Sym2.eq_swap)
  let φ : Quotient (SameCycle.setoid G.dartSymmPerm) → G.edgeSet :=
    Quotient.lift (fun d : G.Dart ↦ ⟨s(d.fst, d.snd), d.adj⟩) fun d₁ d₂ ⟨k, hk⟩ ↦
      Subtype.ext (by dsimp only; rw [← hk, hzpow])
  have hinj : Injective φ := fun q₁ q₂ h ↦ by
    induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hf, hs⟩ | ⟨hf, hs⟩
    · exact Quotient.sound ⟨0, by apply Dart.ext; exact Prod.ext hf hs⟩
    · exact Quotient.sound ⟨1, by apply Dart.ext; exact Prod.ext hs hf⟩
  have hsurj : Surjective φ := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v => exact ⟨Quotient.mk _ ⟨(u, v), he⟩, rfl⟩
  have horb : TauCeti.orbitCount G.dartSymmPerm = G.edgeSet.ncard := by
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩),
      Nat.card_coe_set_eq]
  have hdart := (G.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
  rw [horb] at hdart; exact ⟨horb, hdart.symm⟩

private lemma minimalPeriod_eq_of_sameCycle {X : Type*} {σ : Perm X} {x y : X}
    (h : σ.SameCycle x y) : Function.minimalPeriod σ x = Function.minimalPeriod σ y := by
  obtain ⟨k, rfl⟩ := h
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]; intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
  have hcomm : (σ ^ n) * (σ ^ k) = (σ ^ k) * (σ ^ n) := by
    rw [← zpow_natCast, ← zpow_add, add_comm, zpow_add]
  exact ⟨fun hx ↦ (Perm.congr_fun hcomm x).trans (by simpa using congrArg (σ ^ k) hx),
    fun hy ↦ (σ ^ k).injective ((Perm.congr_fun hcomm.symm x).trans hy)⟩

private lemma card_fiber_sameCycle_eq_minimalPeriod {X : Type*} [Fintype X]
    (σ : Perm X) [DecidableEq (Quotient (SameCycle.setoid σ))] (d : X) :
    (Finset.univ.filter (fun x : X ↦ Quotient.mk (SameCycle.setoid σ) x = ⟦d⟧)).card =
      Function.minimalPeriod σ d := by
  classical
  set m := Function.minimalPeriod σ d
  have hm_pos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)
  let img : Finset X := (Finset.range m).image (fun i ↦ (σ ^ i) d)
  have hfib_eq : Finset.univ.filter (fun x : X ↦ Quotient.mk (SameCycle.setoid σ) x = ⟦d⟧) =
      img := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, img, Finset.mem_image,
      Finset.mem_range]
    refine ⟨fun hq ↦ ?_, fun ⟨i, _, hxi⟩ ↦ hxi ▸ Quotient.sound
      (Perm.SameCycle.symm ⟨(i : ℤ), by rw [zpow_natCast]⟩)⟩
    obtain ⟨r, rfl⟩ := (Perm.SameCycle.symm (Quotient.exact hq)).exists_nat_pow_eq
    exact ⟨r % m, Nat.mod_lt r hm_pos, by
      simpa only [Perm.coe_pow, m] using
        Function.iterate_mod_minimalPeriod_eq (f := σ) (x := d) (n := r)⟩
  have hinj : Set.InjOn (fun i : ℕ ↦ (σ ^ i) d) (Finset.range m : Set ℕ) := by
    intro i hi j hj heq; simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hlt_false : ∀ a b : ℕ, a < b → b < m → (σ ^ a) d = (σ ^ b) d → False :=
      fun a b hab hbm hEq ↦ by
        have hba : (σ ^ (b - a)) d = d := (σ ^ a).injective <| by
          rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]; exact hEq.symm
        have hpt : Function.IsPeriodicPt σ (b - a) d := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hba
        have hle := hpt.minimalPeriod_le (by omega); omega
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hlt_false i j hlt hj heq).elim
    · rfl
    · exact (hlt_false j i hgt hi heq.symm).elim
  rw [hfib_eq, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Every finite outerplanar simple graph on at least `3` vertices achieving Euler's maximal edge
count `|E(G)| + 3 = 2 |V|` is automatically $2$-vertex-connected. -/
theorem IsOuterplanar.isVertexConnected_two_of_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (hG : PlanarExtremal.IsOuterplanar G) (hV : 3 ≤ Nat.card V)
    (hE : G.edgeSet.ncard + 3 = 2 * Nat.card V) :
    G.IsVertexConnected 2 := by
  classical
  cases nonempty_fintype V
  have hfc : 3 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  rw [isVertexConnected_two_iff_card]
  refine ⟨hfc, fun v ↦ ?_⟩
  by_contra hnot_conn
  let H := G.induce ({v}ᶜ : Set V)
  have hH_card : 2 ≤ Fintype.card ({v}ᶜ : Set V) := by
    have hsum : Fintype.card ({v} : Set V) + Fintype.card ({v}ᶜ : Set V) = Fintype.card V := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· ∈ ({v} : Set V)))
    have h1 : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
    omega
  obtain ⟨x₀⟩ : Nonempty ({v}ᶜ : Set V) := Fintype.card_pos_iff.mp (by omega)
  have hnot_pre : ¬ H.Preconnected := fun hpre ↦ hnot_conn ((connected_iff H).mpr ⟨hpre, ⟨x₀⟩⟩)
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a₀ b₀ : ({v}ᶜ : Set V), ¬ H.Reachable a₀ b₀ := by
    by_contra! hall; exact hnot_pre fun a b ↦ hall a b
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ({v}ᶜ : Set V), ¬ H.Reachable x₀ y₀ := by
    by_cases hxa : H.Reachable x₀ a₀
    · exact ⟨b₀, fun hxb ↦ hab₀ (hxa.symm.trans hxb)⟩
    · exact ⟨a₀, hxa⟩
  let A : Set V := {u : V | u = v ∨ ∃ hu : u ≠ v, H.Reachable x₀ ⟨u, hu⟩}
  let B : Set V := {u : V | u = v ∨ ¬ ∃ hu : u ≠ v, H.Reachable x₀ ⟨u, hu⟩}
  have hunion : A ∪ B = Set.univ := by
    ext u; simp only [mem_union, mem_univ, iff_true, A, B]
    exact (em (∃ hu : u ≠ v, H.Reachable x₀ ⟨u, hu⟩)).imp Or.inr Or.inr
  have hinter : A ∩ B = {v} := by
    ext u; simp only [mem_inter_iff, mem_singleton_iff, A, B]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hex ↦ h2.elim id fun hnot ↦ (hnot hex).elim,
      fun hu ↦ ⟨Or.inl hu, Or.inl hu⟩⟩
  have hA2 : 2 ≤ A.ncard := by
    have hsub : ({v, x₀.1} : Set V) ⊆ A := fun z hz ↦ by
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨x₀.2, .refl x₀⟩
    exact Set.ncard_pair (Ne.symm x₀.2) ▸ Set.ncard_le_ncard hsub A.toFinite
  have hB2 : 2 ≤ B.ncard := by
    have hsub : ({v, y₀.1} : Set V) ⊆ B := fun z hz ↦ by
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr fun ⟨_, hr⟩ ↦ hy₀ hr
    exact Set.ncard_pair (Ne.symm y₀.2) ▸ Set.ncard_le_ncard hsub B.toFinite
  have hAB_sum : A.ncard + B.ncard = Nat.card V + 1 := by
    have hu := Set.ncard_union_add_ncard_inter A B
    rw [hunion, hinter, Set.ncard_univ, Set.ncard_singleton] at hu; omega
  have hside : ∀ {p q : V}, G.Adj p q → (p ∈ A ∧ q ∈ A) ∨ (p ∈ B ∧ q ∈ B) := fun {p q} he ↦ by
    by_cases hp : p = v
    · exact (hunion ▸ trivial : q ∈ A ∪ B).imp (fun hqA ↦ ⟨Or.inl hp, hqA⟩)
        (fun hqB ↦ ⟨Or.inl hp, hqB⟩)
    · by_cases hq : q = v
      · exact (hunion ▸ trivial : p ∈ A ∪ B).imp (fun hpA ↦ ⟨hpA, Or.inl hq⟩)
          (fun hpB ↦ ⟨hpB, Or.inl hq⟩)
      · have hadjH : H.Adj ⟨p, hp⟩ ⟨q, hq⟩ := he
        by_cases hrp : H.Reachable x₀ ⟨p, hp⟩
        · exact Or.inl ⟨Or.inr ⟨hp, hrp⟩, Or.inr ⟨hq, hrp.trans hadjH.reachable⟩⟩
        · exact Or.inr ⟨Or.inr fun ⟨_, h⟩ ↦ hrp h,
            Or.inr fun ⟨_, h⟩ ↦ hrp (h.trans hadjH.symm.reachable)⟩
  have hedge_cover : G.edgeSet ⊆
      Sym2.map (Subtype.val : A → V) '' (G.induce A).edgeSet ∪
        Sym2.map (Subtype.val : B → V) '' (G.induce B).edgeSet := by
    intro e he; induction e using Sym2.ind with | _ p q =>
    exact (hside he).imp (fun ⟨hpA, hqA⟩ ↦ ⟨s(⟨p, hpA⟩, ⟨q, hqA⟩), he, rfl⟩)
      (fun ⟨hpB, hqB⟩ ↦ ⟨s(⟨p, hpB⟩, ⟨q, hqB⟩), he, rfl⟩)
  have hE_le : G.edgeSet.ncard ≤ (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard :=
    (Set.ncard_le_ncard hedge_cover).trans <| (Set.ncard_union_le _ _).trans <|
      Nat.add_le_add (Set.ncard_image_le (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))
  have hEA := (hG.induce A).ncard_edgeSet_add_three_le (by rwa [Nat.card_coe_set_eq])
  have hEB := (hG.induce B).ncard_edgeSet_add_three_le (by rwa [Nat.card_coe_set_eq])
  rw [Nat.card_coe_set_eq] at hEA hEB; omega

/-- An outerplanar face `(M, d_out)` on a finite $2$-vertex-connected simple graph `G` is a
bounded-triangle map if and only if `G.edgeSet.ncard + 3 = 2 * Nat.card V`. -/
theorem PlanarMap.IsOuterplanarFace.isBoundedTriangleMap_iff_ncard_edgeSet [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) {M : PlanarMap G} {d_out : G.Dart}
    (hout : PlanarMap.IsOuterplanarFace M d_out) :
    PlanarMap.IsBoundedTriangleMap M d_out ↔ G.edgeSet.ncard + 3 = 2 * Nat.card V := by
  classical
  cases nonempty_fintype V
  have hfinD : Finite G.Dart := M.finite_dart
  cases nonempty_fintype G.Dart
  let Q := Quotient (SameCycle.setoid M.facePerm)
  cases nonempty_fintype Q
  let q_out : Q := Quotient.mk _ d_out
  let orbLen : Q → ℕ := Quotient.lift (Function.minimalPeriod M.facePerm) fun _ _ hsc ↦
    minimalPeriod_eq_of_sameCycle hsc
  obtain ⟨_, hcard3, hmin_out, _, _, _, _⟩ :=
    PlanarMap.IsOuterplanarFace.exists_hamiltonian_enum h2 hout
  have hsum_dart : Fintype.card G.Dart = ∑ q : Q, orbLen q := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (SameCycle.setoid M.facePerm)) (s := Finset.univ) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_univ] at hfib
    refine hfib.trans (Finset.sum_congr rfl fun q _ ↦ ?_)
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    exact card_fiber_sameCycle_eq_minimalPeriod M.facePerm d
  have hsplit := (Finset.add_sum_erase Finset.univ orbLen (Finset.mem_univ q_out)).symm
  have horb_pos : 1 ≤ TauCeti.orbitCount M.facePerm := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨q_out⟩
  have hV_orb : TauCeti.orbitCount M.rot = Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact M.orbitCount_rot_eq_card fun w ↦ by
      have hdeg := h2.two_le_degree_of_two w
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree w]; omega)
      exact ⟨u, (G.mem_neighborFinset w u).mp hu⟩
  obtain ⟨hE_orb, hD_card⟩ := orbitCount_dartSymmPerm_eq_ncard_edgeSet G
  have heuler := M.euler_eq_two
  rw [TauCeti.orbitCount_mul_comm G.dartSymmPerm M.rot, hV_orb, hE_orb, hD_card] at heuler
  change (Nat.card V : ℤ) + G.edgeSet.ncard + TauCeti.orbitCount M.facePerm =
    (2 * G.edgeSet.ncard : ℕ) + 2 at heuler
  have hcard_erase : (Finset.univ.erase q_out).card = TauCeti.orbitCount M.facePerm - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ q_out), Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← TauCeti.orbitCount_def]
  have hq_out_len : orbLen q_out = Nat.card V := hmin_out
  rw [← Nat.card_eq_fintype_card, hD_card, hsplit, hq_out_len] at hsum_dart
  have horb_ge3 : ∀ q ∈ Finset.univ.erase q_out, 3 ≤ orbLen q := fun q _ ↦ by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    obtain ⟨m, hm3, hper, hinj_dart, _, _, _⟩ := M.exists_faceCycle_enum h2 d
    have hmin_eq := minimalPeriod_eq_of_pow_eq_of_inj (by omega) hper hinj_dart
    change 3 ≤ Function.minimalPeriod M.facePerm d; omega
  rw [PlanarMap.isBoundedTriangleMap_iff]
  refine ⟨fun ⟨_, htri⟩ ↦ ?_, fun hE ↦ ?_⟩
  · have hall3 : ∑ q ∈ Finset.univ.erase q_out, orbLen q =
        3 * (TauCeti.orbitCount M.facePerm - 1) := by
      rw [Finset.sum_congr rfl fun q hq ↦ ?_, Finset.sum_const, smul_eq_mul, hcard_erase, mul_comm]
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact htri d fun hsf ↦ (Finset.mem_erase.mp hq).1 (Quotient.sound hsf.symm)
    rw [hall3] at hsum_dart; omega
  · have hsum_eq3 : ∑ _q ∈ Finset.univ.erase q_out, (3 : ℕ) =
        ∑ q ∈ Finset.univ.erase q_out, orbLen q := by
      rw [Finset.sum_const, smul_eq_mul, hcard_erase]; omega
    have hall3 := (Finset.sum_eq_sum_iff_of_le horb_ge3).mp hsum_eq3
    exact ⟨hout, fun d hnot ↦ (hall3 (Quotient.mk _ d) (Finset.mem_erase.mpr
      ⟨fun heq ↦ hnot (Quotient.exact heq.symm), Finset.mem_univ _⟩)).symm⟩

/-- **Maximal Outerplanar Edge-Count Characterization**: a finite simple graph `G` is an
outerplanar triangulation if and only if `G` is outerplanar, `3 ≤ Nat.card V`, and
`G.edgeSet.ncard + 3 = 2 * Nat.card V`. -/
theorem isOuterplanarTriangulation_iff_ncard_edgeSet [Finite V] {G : SimpleGraph V} :
    IsOuterplanarTriangulation G ↔
      PlanarExtremal.IsOuterplanar G ∧ 3 ≤ Nat.card V ∧
        G.edgeSet.ncard + 3 = 2 * Nat.card V := by
  rw [isOuterplanarTriangulation_iff]
  refine ⟨fun ⟨hG, h2, M, d_out, hM⟩ ↦ ?_, fun ⟨hG, hcard3, hE⟩ ↦ ?_⟩
  · have hout := (PlanarMap.isBoundedTriangleMap_iff.mp hM).1
    obtain ⟨_, hcard3, _, _, _, _, _⟩ := PlanarMap.IsOuterplanarFace.exists_hamiltonian_enum h2 hout
    exact ⟨hG, hcard3,
      (PlanarMap.IsOuterplanarFace.isBoundedTriangleMap_iff_ncard_edgeSet h2 hout).mp hM⟩
  · have h2 := IsOuterplanar.isVertexConnected_two_of_ncard_edgeSet hG hcard3 hE
    obtain ⟨M, d_out, hout⟩ := IsOuterplanar.exists_planarMap_isOuterplanarFace hG h2
    exact ⟨hG, h2, M, d_out,
      (PlanarMap.IsOuterplanarFace.isBoundedTriangleMap_iff_ncard_edgeSet h2 hout).mpr hE⟩

/-- `Fintype` / `edgeFinset` version of
`PaperLib.SimpleGraph.isOuterplanarTriangulation_iff_ncard_edgeSet`. -/
theorem isOuterplanarTriangulation_iff_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : IsOuterplanarTriangulation G ↔
      PlanarExtremal.IsOuterplanar G ∧ 3 ≤ Fintype.card V ∧
        G.edgeFinset.card + 3 = 2 * Fintype.card V := by
  rw [isOuterplanarTriangulation_iff_ncard_edgeSet, ← Set.ncard_coe_finset, G.coe_edgeFinset,
    Nat.card_eq_fintype_card]

private lemma triangle_commonNeighbor_of_minimalPeriod_three {G : SimpleGraph V}
    {M : PlanarMap G} {d : G.Dart} (hper : Function.minimalPeriod M.facePerm d = 3) :
    (M.facePerm d).snd ∈ G.commonNeighbors d.fst d.snd ∧
      ((M.facePerm ^ 2) d).fst = (M.facePerm d).snd ∧ ((M.facePerm ^ 2) d).snd = d.fst := by
  have h3 : (M.facePerm ^ 3) d = d := by
    rw [← hper, Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have h2_fst : ((M.facePerm ^ 2) d).fst = (M.facePerm d).snd := by
    rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have h2_snd : ((M.facePerm ^ 2) d).snd = d.fst := by
    rw [← M.facePerm_fst ((M.facePerm ^ 2) d), ← Perm.mul_apply, ← pow_succ', h3]
  refine ⟨⟨?_, ?_⟩, h2_fst, h2_snd⟩
  · have hadj2 := ((M.facePerm ^ 2) d).adj; rw [h2_fst, h2_snd] at hadj2; exact hadj2.symm
  · have hadj1 := (M.facePerm d).adj; rwa [M.facePerm_fst] at hadj1

private lemma distinct_face_tips_of_internal_chord [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {M : PlanarMap G} {d_out : G.Dart}
    (hout : PlanarMap.IsOuterplanarFace M d_out) {x y : V} (hxy : G.Adj x y)
    (hnot_d : ¬ M.SameFace d_out ⟨(x, y), hxy⟩) (hnot_ds : ¬ M.SameFace d_out ⟨(y, x), hxy.symm⟩)
    (hper1 : Function.minimalPeriod M.facePerm ⟨(x, y), hxy⟩ = 3)
    (hper2 : Function.minimalPeriod M.facePerm ⟨(y, x), hxy.symm⟩ = 3) :
    let d : G.Dart := ⟨(x, y), hxy⟩
    (M.facePerm d).snd ∈ G.commonNeighbors x y ∧
      (M.facePerm d.symm).snd ∈ G.commonNeighbors x y ∧
      (M.facePerm d).snd ≠ (M.facePerm d.symm).snd := by
  intro d
  have hz1 : (M.facePerm d).snd ∈ G.commonNeighbors x y :=
    (triangle_commonNeighbor_of_minimalPeriod_three hper1).1
  have hz2 : (M.facePerm d.symm).snd ∈ G.commonNeighbors x y :=
    G.commonNeighbors_symm y x ▸ (triangle_commonNeighbor_of_minimalPeriod_three hper2).1
  obtain ⟨b_u, hbu_sf, hbu_fst⟩ :=
    (onOuter_iff M d_out x).mp ((PlanarMap.isOuterplanarFace_iff.mp hout) x)
  obtain ⟨b_w, hbw_sf, hbw_fst⟩ :=
    (onOuter_iff M d_out y).mp ((PlanarMap.isOuterplanarFace_iff.mp hout) y)
  obtain ⟨cs⟩ := M.splitAlongChord (e := d) h2 (hbu_sf.symm.trans hbw_sf) hbu_fst hbw_fst
    (fun h ↦ hnot_d (hbu_sf.trans h)) (fun h ↦ hnot_ds (hbu_sf.trans h))
  let e₁ : (G.induce cs.V₁).Dart := ⟨(⟨x, cs.e_fst_mem₁⟩, ⟨y, cs.e_snd_mem₁⟩), hxy⟩
  let e₂ : (G.induce cs.V₂).Dart := ⟨(⟨x, cs.e_fst_mem₂⟩, ⟨y, cs.e_snd_mem₂⟩), hxy⟩
  have h1 := (cs.inner₁_pow_eq e₁ (PlanarMap.not_sameFace_symm cs.conn₁ cs.M₁ e₁)).2 1
  have h2_eq := (cs.inner₂_pow_eq e₂.symm (PlanarMap.not_sameFace_symm cs.conn₂ cs.M₂ e₂.symm)).2 1
  simp only [pow_one] at h1 h2_eq
  have hz1_V₁ : (M.facePerm d).snd ∈ cs.V₁ := by
    have hsnd : ((dartIncl G cs.V₁) (cs.M₁.facePerm e₁)).snd = (M.facePerm d).snd :=
      congrArg (fun a : G.Dart ↦ a.snd) h1
    rw [← hsnd]; exact (cs.M₁.facePerm e₁).snd.2
  have hz2_V₂ : (M.facePerm d.symm).snd ∈ cs.V₂ := by
    have hsnd : ((dartIncl G cs.V₂) (cs.M₂.facePerm e₂.symm)).snd = (M.facePerm d.symm).snd :=
      congrArg (fun a : G.Dart ↦ a.snd) h2_eq
    rw [← hsnd]; exact (cs.M₂.facePerm e₂.symm).snd.2
  refine ⟨hz1, hz2, fun heq ↦ ?_⟩
  rcases (cs.inter_eq ▸ ⟨hz1_V₁, heq ▸ hz2_V₂⟩ : (M.facePerm d).snd ∈ ({x, y} : Set V)) with hx | hy
  · exact hz1.1.ne hx.symm
  · exact hz1.2.ne hy.symm

/-- **Internal Edge Common-Neighbor Characterization**: in any finite $2$-vertex-connected
bounded-triangle outerplanar map `(M, d_out)`, an unordered pair `s(x, y)` is an internal edge if
and only if `G.Adj x y` and `2 ≤ (G.commonNeighbors x y).ncard`. -/
theorem PlanarMap.IsBoundedTriangleMap.isInternalEdge_iff_ncard_commonNeighbors [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) {M : PlanarMap G} {d_out : G.Dart}
    (hM : PlanarMap.IsBoundedTriangleMap M d_out) {x y : V} :
    PlanarMap.IsInternalEdge M d_out s(x, y) ↔ G.Adj x y ∧ 2 ≤ (G.commonNeighbors x y).ncard := by
  obtain ⟨hout, htri⟩ := PlanarMap.isBoundedTriangleMap_iff.mp hM
  constructor
  · intro hint
    obtain ⟨hxy, hnot_d, hnot_ds⟩ := PlanarMap.isInternalEdge_mk_iff.mp hint
    obtain ⟨hz1, hz2, hne⟩ := distinct_face_tips_of_internal_chord h2 hout hxy hnot_d hnot_ds
      (htri _ hnot_d) (htri _ hnot_ds)
    have hsub : ({(M.facePerm ⟨(x, y), hxy⟩).snd,
        (M.facePerm ⟨(y, x), hxy.symm⟩).snd} : Set V) ⊆ G.commonNeighbors x y := by
      rintro w (rfl | rfl) <;> assumption
    exact ⟨hxy, Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub (G.commonNeighbors x y).toFinite⟩
  · rintro ⟨hxy, hcn2⟩
    by_contra hnot_int; rw [PlanarMap.isInternalEdge_iff] at hnot_int; push Not at hnot_int
    obtain ⟨d₀, hd₀_sf, hd₀_eq⟩ := hnot_int hxy
    have hcn_eq : G.commonNeighbors d₀.fst d₀.snd = G.commonNeighbors x y := by
      rcases Sym2.eq_iff.mp hd₀_eq with ⟨hf, hs⟩ | ⟨hf, hs⟩
      · rw [hf, hs]
      · rw [hf, hs, G.commonNeighbors_symm]
    rw [← hcn_eq] at hcn2
    obtain ⟨z₁, z₂, hz₁, hz₂, hz_ne⟩ :=
      (Set.one_lt_ncard_iff (G.commonNeighbors d₀.fst d₀.snd).toFinite).mp (by omega)
    have hM₀ : PlanarMap.IsOuterplanarFace M d₀ :=
      (PlanarMap.isOuterplanarFace_congr_sameFace hd₀_sf).mp hout
    obtain ⟨e, hcard3, _, _, he, _, _⟩ := hM₀.exists_hamiltonian_enum h2
    have he0 : e ⟨0, by omega⟩ = d₀.fst := by rw [he]; simp
    have he1 : e ⟨1, by omega⟩ = d₀.snd := by rw [he, pow_one, M.facePerm_fst]
    have hge2 : ∀ z ∈ G.commonNeighbors d₀.fst d₀.snd, 2 ≤ (e.symm z).1 := fun z hz ↦ by
      have hne0 : (e.symm z).1 ≠ 0 := fun h0 ↦
        hz.1.ne (by rw [← he0, ← e.apply_symm_apply z]; exact congrArg e (Fin.ext h0.symm))
      have hne1 : (e.symm z).1 ≠ 1 := fun h1 ↦
        hz.2.ne (by rw [← he1, ← e.apply_symm_apply z]; exact congrArg e (Fin.ext h1.symm))
      omega
    have hi₁ := hge2 z₁ hz₁; have hi₂ := hge2 z₂ hz₂
    rcases lt_or_gt_of_ne (fun h : (e.symm z₁).1 = (e.symm z₂).1 ↦
      hz_ne (e.symm.injective (Fin.ext h))) with hlt | hgt
    · exact hM₀.not_adj_crossing h2 he
        (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (p := e.symm z₁) (q := e.symm z₂)
        (by dsimp only; omega) (by dsimp only; omega) hlt
        ⟨by rw [he0, e.apply_symm_apply]; exact hz₁.1,
         by rw [he1, e.apply_symm_apply]; exact hz₂.2⟩
    · exact hM₀.not_adj_crossing h2 he
        (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (p := e.symm z₂) (q := e.symm z₁)
        (by dsimp only; omega) (by dsimp only; omega) hgt
        ⟨by rw [he0, e.apply_symm_apply]; exact hz₂.1,
         by rw [he1, e.apply_symm_apply]; exact hz₁.2⟩

/-- **Outerplanar Internal Triangle Clique Characterization**: in any finite outerplanar
triangulation `G`, a finite vertex subset `T : Finset V` is an outerplanar internal triangle if
and only if `T` is a $3$-clique each of whose three edges has at least `2` common neighbors in
`G`. -/
theorem IsOuterplanarTriangulation.isOuterplanarInternalTriangle_iff [Finite V] {G : SimpleGraph V}
    (hG : IsOuterplanarTriangulation G) {T : Finset V} :
    IsOuterplanarInternalTriangle G T ↔
      G.IsNClique 3 T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 ≤ (G.commonNeighbors x y).ncard := by
  classical
  obtain ⟨houtG, h2, M, d_out, hM⟩ := isOuterplanarTriangulation_iff.mp hG
  rw [PaperLib.SimpleGraph.isOuterplanarInternalTriangle_iff]
  constructor
  · rintro ⟨M', d_out', hM', hsep⟩
    obtain ⟨d, _, hper3, hT_eq, hall_int⟩ :=
      PlanarMap.isOuterplanarInternalTriangle_iff.mp hsep
    obtain ⟨hcn_d, h2_fst, h2_snd⟩ := triangle_commonNeighbor_of_minimalPeriod_three hper3
    set u := d.fst; set v := d.snd; set w := (M'.facePerm d).snd
    have hadj_uv : G.Adj u v := d.adj
    have hadj_vw : G.Adj v w := by have h := (M'.facePerm d).adj; rwa [M'.facePerm_fst] at h
    have hadj_wu : G.Adj u w := hcn_d.1
    have hmem_T : ∀ z : V, z ∈ T ↔ z = u ∨ z = v ∨ z = w := fun z ↦ by
      rw [← Finset.mem_coe, hT_eq]; rfl
    have hnot_mem_u : u ∉ ({v, w} : Set V) := by
      rintro (h1 | h2)
      · exact hadj_uv.ne h1
      · exact hadj_wu.ne h2
    have hcard_T : T.card = 3 := by
      rw [← Set.ncard_coe_finset, hT_eq, Set.ncard_insert_of_notMem hnot_mem_u,
        Set.ncard_pair hadj_vw.ne]
    have hclq : G.IsNClique 3 T := by
      rw [isNClique_iff]
      refine ⟨fun a ha b hb hab ↦ ?_, hcard_T⟩
      rcases (hmem_T a).mp ha with rfl | rfl | rfl <;>
        rcases (hmem_T b).mp hb with rfl | rfl | rfl
      all_goals first
        | exact (hab rfl).elim | exact hadj_uv | exact hadj_uv.symm
        | exact hadj_vw | exact hadj_vw.symm | exact hadj_wu | exact hadj_wu.symm
    refine ⟨hclq, fun x hx y hy hxy_ne ↦ ?_⟩
    have hint_uv : PlanarMap.IsInternalEdge M' d_out' s(u, v) := hall_int d (M'.sameFace_refl d)
    have hint_vw : PlanarMap.IsInternalEdge M' d_out' s(v, w) := by
      have h := hall_int (M'.facePerm d) ⟨1, by simp⟩; rwa [M'.facePerm_fst] at h
    have hint_wu : PlanarMap.IsInternalEdge M' d_out' s(w, u) := by
      have h := hall_int ((M'.facePerm ^ 2) d) ⟨2, by rw [zpow_ofNat]⟩; rwa [h2_fst, h2_snd] at h
    have hint_xy : PlanarMap.IsInternalEdge M' d_out' s(x, y) := by
      rcases (hmem_T x).mp hx with rfl | rfl | rfl <;>
        rcases (hmem_T y).mp hy with rfl | rfl | rfl
      all_goals first
        | exact (hxy_ne rfl).elim | exact hint_uv | exact Sym2.eq_swap ▸ hint_uv
        | exact hint_vw | exact Sym2.eq_swap ▸ hint_vw
        | exact hint_wu | exact Sym2.eq_swap ▸ hint_wu
    exact ((hM'.isInternalEdge_iff_ncard_commonNeighbors h2).mp hint_xy).2
  · rintro ⟨hclq, hcn_all⟩
    have hfinD : Finite G.Dart := M.finite_dart
    rw [isNClique_iff] at hclq
    obtain ⟨x, y, z, hxy_ne, hxz_ne, hyz_ne, rfl⟩ := Finset.card_eq_three.mp hclq.2
    have hxy : G.Adj x y := hclq.1 (by simp) (by simp) hxy_ne
    have hyz : G.Adj y z := hclq.1 (by simp) (by simp) hyz_ne
    have hxz : G.Adj x z := hclq.1 (by simp) (by simp) hxz_ne
    have hint_pair : ∀ a ∈ ({x, y, z} : Finset V), ∀ b ∈ ({x, y, z} : Finset V),
        a ≠ b → PlanarMap.IsInternalEdge M d_out s(a, b) := fun a ha b hb hab ↦
      (hM.isInternalEdge_iff_ncard_commonNeighbors h2).mpr
        ⟨hclq.1 ha hb hab, hcn_all a ha b hb hab⟩
    have hint_xy := hint_pair x (by simp) y (by simp) hxy_ne
    have hint_yz := hint_pair y (by simp) z (by simp) hyz_ne
    have hint_xz := hint_pair x (by simp) z (by simp) hxz_ne
    obtain ⟨_, hnot_d, hnot_ds⟩ := PlanarMap.isInternalEdge_mk_iff.mp hint_xy
    obtain ⟨hout, htri⟩ := PlanarMap.isBoundedTriangleMap_iff.mp hM
    have hper1 := htri ⟨(x, y), hxy⟩ hnot_d; have hper2 := htri ⟨(y, x), hxy.symm⟩ hnot_ds
    obtain ⟨hz1, hz2, hz12_ne⟩ :=
      distinct_face_tips_of_internal_chord h2 hout hxy hnot_d hnot_ds hper1 hper2
    let d₁ : G.Dart := ⟨(x, y), hxy⟩
    set z₁ := (M.facePerm d₁).snd; set z₂ := (M.facePerm d₁.symm).snd
    have hz_eq : z = z₁ ∨ z = z₂ := by
      by_contra hnot_or; push Not at hnot_or
      let aF : Fin 2 → V := ![x, y]; let bF : Fin 3 → V := ![z₁, z₂, z]
      refine houtG.free_completeBipartiteGraph_fin2_fin3 ⟨⟨⟨Sum.elim aF bF, ?_⟩, ?_⟩⟩
      · rintro (i | j) (i' | j') h
        · simp at h
        · fin_cases i <;> fin_cases j' <;> dsimp [aF, bF] <;>
            first | exact hz1.1 | exact hz2.1 | exact hxz | exact hz1.2 | exact hz2.2 | exact hyz
        · fin_cases j <;> fin_cases i' <;> dsimp [aF, bF] <;>
            first | exact hz1.1.symm | exact hz1.2.symm | exact hz2.1.symm
                  | exact hz2.2.symm | exact hxz.symm | exact hyz.symm
        · simp at h
      · rintro (i | j) (i' | j') h
        · fin_cases i <;> fin_cases i' <;> dsimp [aF] at h <;>
            first | rfl | exact (hxy_ne h).elim | exact (hxy_ne h.symm).elim
        · fin_cases i <;> fin_cases j' <;> dsimp [aF, bF] at h <;>
            first | exact (hz1.1.ne h).elim | exact (hz2.1.ne h).elim | exact (hxz_ne h).elim
                  | exact (hz1.2.ne h).elim | exact (hz2.2.ne h).elim | exact (hyz_ne h).elim
        · fin_cases j <;> fin_cases i' <;> dsimp [aF, bF] at h <;>
            first | exact (hz1.1.ne h.symm).elim | exact (hz1.2.ne h.symm).elim
                  | exact (hz2.1.ne h.symm).elim | exact (hz2.2.ne h.symm).elim
                  | exact (hxz_ne h.symm).elim | exact (hyz_ne h.symm).elim
        · fin_cases j <;> fin_cases j' <;> dsimp [bF] at h <;>
            first | rfl | exact (hz12_ne h).elim | exact (hz12_ne h.symm).elim
                  | exact (hnot_or.1 h).elim | exact (hnot_or.1 h.symm).elim
                  | exact (hnot_or.2 h).elim | exact (hnot_or.2 h.symm).elim
    have hface_edges : ∀ (d₀ : G.Dart), Function.minimalPeriod M.facePerm d₀ = 3 →
        PlanarMap.IsInternalEdge M d_out s(d₀.fst, d₀.snd) →
        PlanarMap.IsInternalEdge M d_out s(d₀.snd, (M.facePerm d₀).snd) →
        PlanarMap.IsInternalEdge M d_out s((M.facePerm d₀).snd, d₀.fst) →
        ∀ d' : G.Dart, M.SameFace d₀ d' →
          PlanarMap.IsInternalEdge M d_out s(d'.fst, d'.snd) := by
      intro d₀ hp3 hi1 hi2 hi3 d' hd'
      obtain ⟨r, rfl⟩ := hd'.exists_nat_pow_eq
      have hmod := Function.iterate_mod_minimalPeriod_eq (f := M.facePerm) (x := d₀) (n := r)
      rw [hp3] at hmod
      have hpow_eq : (M.facePerm ^ r) d₀ = (M.facePerm ^ (r % 3)) d₀ := by
        simpa only [Perm.coe_pow] using hmod.symm
      rw [hpow_eq]
      obtain ⟨_, h2_fst, h2_snd⟩ := triangle_commonNeighbor_of_minimalPeriod_three hp3
      rcases (show r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 by omega) with h0 | h1 | h2_rem
      · rw [h0]; simpa using hi1
      · rw [h1, pow_one, M.facePerm_fst]; exact hi2
      · rw [h2_rem, h2_fst, h2_snd]; exact hi3
    refine ⟨M, d_out, hM, PlanarMap.isOuterplanarInternalTriangle_iff.mpr ?_⟩
    rcases hz_eq with rfl | rfl
    · refine ⟨d₁, hnot_d, hper1, ?_,
        hface_edges d₁ hper1 hint_xy hint_yz (Sym2.eq_swap ▸ hint_xz)⟩
      ext w; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff]; rfl
    · refine ⟨d₁.symm, hnot_ds, hper2, ?_,
        hface_edges d₁.symm hper2 (Sym2.eq_swap ▸ hint_xy) hint_xz (Sym2.eq_swap ▸ hint_yz)⟩
      ext w; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff]
      change (w = x ∨ w = y ∨ w = z₂) ↔ (w = y ∨ w = x ∨ w = z₂); tauto

/-- Every finite outerplanar triangulation possessing an outerplanar internal triangle has at
least `6` vertices. -/
theorem IsOuterplanarTriangulation.six_le_card_of_hasOuterplanarInternalTriangle [Finite V]
    {G : SimpleGraph V} (hG : IsOuterplanarTriangulation G)
    (hsep : HasOuterplanarInternalTriangle G) : 6 ≤ Nat.card V := by
  classical
  cases nonempty_fintype V
  obtain ⟨T, hT⟩ := hasOuterplanarInternalTriangle_iff.mp hsep
  obtain ⟨hclq, hcn_all⟩ := hG.isOuterplanarInternalTriangle_iff.mp hT
  have hout : PlanarExtremal.IsOuterplanar G := (isOuterplanarTriangulation_iff.mp hG).1
  rw [isNClique_iff] at hclq
  obtain ⟨x, y, z, hxy_ne, hxz_ne, hyz_ne, rfl⟩ := Finset.card_eq_three.mp hclq.2
  have hxy : G.Adj x y := hclq.1 (by simp) (by simp) hxy_ne
  have hyz : G.Adj y z := hclq.1 (by simp) (by simp) hyz_ne
  have hxz : G.Adj x z := hclq.1 (by simp) (by simp) hxz_ne
  have hex_other : ∀ {a b c : V}, a ∈ ({x, y, z} : Finset V) → b ∈ ({x, y, z} : Finset V) →
      a ≠ b → ∃ u ∈ G.commonNeighbors a b, u ≠ c := fun {a b c} ha hb hab ↦ by
    obtain ⟨u₁, u₂, hu₁, hu₂, hu_ne⟩ := (Set.one_lt_ncard_iff (G.commonNeighbors a b).toFinite).mp
      (by have h2 := hcn_all a ha b hb hab; omega)
    exact if h1 : u₁ = c then ⟨u₂, hu₂, fun h2 ↦ hu_ne (h1.trans h2.symm)⟩ else ⟨u₁, hu₁, h1⟩
  obtain ⟨u₁, hu₁, hu₁_z⟩ := hex_other (c := z) (by simp) (by simp) hxy_ne
  obtain ⟨u₂, hu₂, hu₂_x⟩ := hex_other (c := x) (by simp) (by simp) hyz_ne
  obtain ⟨u₃, hu₃, hu₃_y⟩ := hex_other (c := y) (by simp) (by simp) hxz_ne.symm
  have hnot_k4 : ∀ w : V, ¬ (G.Adj x w ∧ G.Adj y w ∧ G.Adj z w) := fun w ⟨hxw, hyw, hzw⟩ ↦ by
    refine hout.cliqueFree_four {x, y, z, w} ⟨fun a ha b hb hab ↦ ?_, ?_⟩
    · rw [Finset.mem_coe] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first
        | exact (hab rfl).elim | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm
        | exact hxz | exact hxz.symm | exact hxw | exact hxw.symm
        | exact hyw | exact hyw.symm | exact hzw | exact hzw.symm
    · rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxz_ne, hxw.ne]),
        Finset.card_insert_of_notMem (by simp [hyz_ne, hyw.ne]), Finset.card_pair hzw.ne]
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hnot_k4 u₁ ⟨hu₁.1, hu₁.2, h ▸ hu₂.2⟩
  have hu₁₃ : u₁ ≠ u₃ := fun h ↦ hnot_k4 u₁ ⟨hu₁.1, hu₁.2, h ▸ hu₃.1⟩
  have hu₂₃ : u₂ ≠ u₃ := fun h ↦ hnot_k4 u₂ ⟨h ▸ hu₃.2, hu₂.1, hu₂.2⟩
  let S : Finset V := {x, y, z, u₁, u₂, u₃}
  have hS_card : S.card = 6 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxz_ne, hu₁.1.ne, hu₂_x.symm, hu₃.2.ne]),
      Finset.card_insert_of_notMem (by simp [hyz_ne, hu₁.2.ne, hu₂.1.ne, hu₃_y.symm]),
      Finset.card_insert_of_notMem (by simp [hu₁_z.symm, hu₂.2.ne, hu₃.1.ne]),
      Finset.card_insert_of_notMem (by simp [hu₁₂, hu₁₃]), Finset.card_pair hu₂₃]
  rw [Nat.card_eq_fintype_card, ← hS_card]; exact Finset.card_le_univ S

end OuterplanarTriangulation

/-! ### 5. Concrete Triangulation and Cycle Benchmarks -/

section Benchmarks

/-- The complete graph $K_3$ (`completeGraph (Fin 3)`) is an outerplanar triangulation. -/
theorem isOuterplanarTriangulation_completeGraph_fin_three :
    IsOuterplanarTriangulation (completeGraph (Fin 3)) := by
  rw [isOuterplanarTriangulation_iff_card_edgeFinset]
  exact ⟨PlanarExtremal.isOuterplanar_completeGraph_fin_three, by simp, by decide⟩

/-- The complete graph $K_3$ (`completeGraph (Fin 3)`) has no outerplanar internal triangles. -/
theorem not_hasOuterplanarInternalTriangle_completeGraph_fin_three :
    ¬ HasOuterplanarInternalTriangle (completeGraph (Fin 3)) := by
  intro hsep
  have h6 :=
    isOuterplanarTriangulation_completeGraph_fin_three.six_le_card_of_hasOuterplanarInternalTriangle
      hsep
  rw [Nat.card_fin] at h6; omega

/-- Every cycle graph `cycleGraph n` of order `3 ≤ n` is $2$-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsVertexConnected 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  rw [isVertexConnected_two_iff_card]
  refine ⟨by rw [Fintype.card_fin]; omega, fun v ↦ ?_⟩
  have hadd_ne : ∀ (t : ℕ) (ht : t < m + 3), 0 < t → v + ⟨t, ht⟩ ≠ v := fun t ht hpos hEq ↦ by
    have h0 : (⟨t, ht⟩ : Fin (m + 3)) = 0 := by simpa using congrArg (fun x ↦ x - v) hEq
    have hv : t = 0 := congrArg Fin.val h0; omega
  let base : ({v}ᶜ : Set (Fin (m + 3))) := ⟨v + ⟨1, by omega⟩, hadd_ne 1 (by omega) (by omega)⟩
  rw [connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨base⟩⟩
  have hreach_step : ∀ (k : ℕ) (hk_lt : k + 1 < m + 3),
      ((cycleGraph (m + 3)).induce ({v}ᶜ : Set (Fin (m + 3)))).Reachable
        base ⟨v + ⟨k + 1, hk_lt⟩, hadd_ne (k + 1) hk_lt (by omega)⟩ := by
    intro k; induction k with
    | zero => intro _; exact .refl base
    | succ k ih =>
      intro hk_lt; refine (ih (by omega)).trans ?_
      have hadj : ((cycleGraph (m + 3)).induce ({v}ᶜ : Set (Fin (m + 3)))).Adj
          ⟨v + ⟨k + 1, by omega⟩, hadd_ne (k + 1) (by omega) (by omega)⟩
          ⟨v + ⟨k + 2, hk_lt⟩, hadd_ne (k + 2) hk_lt (by omega)⟩ := by
        change (cycleGraph (m + 3)).Adj (v + ⟨k + 1, by omega⟩) (v + ⟨k + 2, hk_lt⟩)
        rw [cycleGraph_adj]; right
        have h1 : (⟨k + 2, hk_lt⟩ : Fin (m + 3)) = ⟨k + 1, by omega⟩ + 1 := by
          apply Fin.ext
          have hlt : (⟨k + 1, by omega⟩ : Fin (m + 3)) < Fin.last (m + 2) :=
            Fin.lt_def.mpr (by simpa using hk_lt)
          rw [Fin.val_add_one_of_lt hlt]
        rw [h1, ← add_assoc, add_sub_cancel_left]
      exact hadj.reachable
  have hreach_all : ∀ z : ({v}ᶜ : Set (Fin (m + 3))),
      ((cycleGraph (m + 3)).induce ({v}ᶜ : Set (Fin (m + 3)))).Reachable base z := by
    rintro ⟨u, huv⟩
    have hd_ne0 : (u - v).1 ≠ 0 := fun h0 ↦ huv (sub_eq_zero.mp (Fin.ext h0))
    obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, (u - v).1 = k + 1 := ⟨(u - v).1 - 1, by omega⟩
    have hk_lt : k + 1 < m + 3 := hk_eq ▸ (u - v).2
    have hu_eq : (⟨v + ⟨k + 1, hk_lt⟩, hadd_ne (k + 1) hk_lt (by omega)⟩ :
        ({v}ᶜ : Set (Fin (m + 3)))) = ⟨u, huv⟩ := by
      apply Subtype.ext; dsimp only
      rw [show (⟨k + 1, hk_lt⟩ : Fin (m + 3)) = u - v from Fin.ext hk_eq.symm, add_sub_cancel]
    exact hu_eq ▸ hreach_step k hk_lt
  exact (hreach_all x).symm.trans (hreach_all y)

/-- Although `cycleGraph 4` is $2$-vertex-connected, outerplanar, and Hamiltonian, it is not an
outerplanar triangulation (`4 + 3 ≠ 2 * 4`). -/
theorem not_isOuterplanarTriangulation_cycleGraph_four :
    ¬ IsOuterplanarTriangulation (cycleGraph 4) := by
  rw [isOuterplanarTriangulation_iff_card_edgeFinset]
  rintro ⟨_, _, hE⟩
  have hcard : (cycleGraph 4).edgeFinset.card = 4 := by decide
  rw [hcard, Fintype.card_fin] at hE; omega

end Benchmarks

end PaperLib.SimpleGraph
