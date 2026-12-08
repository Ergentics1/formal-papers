module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceGraph

import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.JordanCurve.Separation

/-!
# Enhanced Surface Graphs and Vertex-Crossing Primitive for Cubic Truncation

Develops the Step 1 infrastructure for cubic vertex truncation on any compact Hausdorff
2-manifold `S` (the inductive vertex truncation itself—Step 2, reducing all vertex degrees to
`{2, 3}`—is proved downstream in `PaperLib.Topology.SurfaceMappingClass.CubicSurfaceGraph` via
`exists_truncate_vertex` and `exists_cubic_surfaceGraph`):

- **Surface-graph predicates and degree lower bound**:
  - `EmbeddedSurfaceGraph.edge_zero_ne_one`: every edge has distinct endpoints (no self-loops),
  - `EmbeddedSurfaceGraph.CycleCover`: every point of the carrier lies on a Jordan curve in the
    carrier (implying degree `≥ 2` at every vertex via `two_le_card_incEdges_of_cycleCover`),
  - `EmbeddedSurfaceGraph.FaceInDisks`: every complementary face has closure inside a single chart
    ball `φ i '' ball 0 3`,
  - `EmbeddedSurfaceGraph.ChartEscape`: for every chart `i`, the carrier contains a Jordan curve
    disjoint from `φ i '' closedBall 0 3`.
- **Step 1 (`exists_enhanced_surfaceGraph`)**: constructs a finite planar open-embedding cover `φ`
  and a loopless embedded surface graph `G₀` on `S` satisfying `CycleCover`, `FaceInDisks φ`, and
  `ChartEscape φ`.
- **Vertex-crossing-curve primitive (`exists_vertex_crossing_curve`)**: surrounds any vertex `v`
  of an embedded surface graph by a small planar Jordan curve avoiding all other vertices and
  non-incident edges and crossing each incident edge in a unique interior point.
-/

@[expose] public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. Surface-Graph Predicates and Cycle-Cover Lemmas -/

section GraphPredicates

variable {S : Type*} [TopologicalSpace S]

namespace EmbeddedSurfaceGraph

/-- Every edge of an embedded surface graph has distinct endpoints (no loops). -/
theorem edge_zero_ne_one (G : EmbeddedSurfaceGraph S) (e : Fin G.numEdges) :
    G.edge e 0 ≠ G.edge e 1 :=
  fun h ↦ zero_ne_one (G.edge_injective e h)

/-- Cycle-cover property: every point of `G.carrier` lies on a Jordan curve in `G.carrier`. -/
def CycleCover (G : EmbeddedSurfaceGraph S) : Prop :=
  ∀ x ∈ G.carrier, ∃ C ⊆ G.carrier, IsJordanCurve C ∧ x ∈ C

/-- Face-in-disks property: the closure of every complementary face lies inside one chart ball. -/
def FaceInDisks {N : ℕ} (φ : Fin N → ℂ → S) (G : EmbeddedSurfaceGraph S) : Prop :=
  ∀ x ∈ G.carrierᶜ, ∃ i : Fin N,
    closure (connectedComponentIn G.carrierᶜ x) ⊆ φ i '' ball (0 : ℂ) 3

/-- Strong chart-escape property: for every chart `i`, `G.carrier` contains a Jordan curve
disjoint from `φ i '' closedBall 0 3`. -/
def ChartEscape {N : ℕ} (φ : Fin N → ℂ → S) (G : EmbeddedSurfaceGraph S) : Prop :=
  ∀ i : Fin N, ∃ C ⊆ G.carrier, IsJordanCurve C ∧ Disjoint C (φ i '' closedBall (0 : ℂ) 3)

/-- The finset of edges of `G` incident to a point `v : S`. -/
def incEdges [DecidableEq S] (G : EmbeddedSurfaceGraph S) (v : S) : Finset (Fin G.numEdges) :=
  Finset.univ.filter fun e ↦ G.edge e 0 = v ∨ G.edge e 1 = v

@[simp]
theorem mem_incEdges_iff [DecidableEq S] (G : EmbeddedSurfaceGraph S) (v : S)
    (e : Fin G.numEdges) :
    e ∈ G.incEdges v ↔ G.edge e 0 = v ∨ G.edge e 1 = v := by
  simp [incEdges]

/-- Orient an edge incident to `v` so that it starts at `v` (at parameter `0`). -/
def orientFrom [DecidableEq S] (G : EmbeddedSurfaceGraph S) (v : S) (e : Fin G.numEdges) :
    C(I, S) :=
  if G.edge e 0 = v then G.edge e
  else (G.edge e).comp
    ⟨unitInterval.symm, (continuous_const.sub continuous_subtype_val).subtype_mk _⟩

@[simp]
theorem orientFrom_zero [DecidableEq S] (G : EmbeddedSurfaceGraph S) {v : S} {e : Fin G.numEdges}
    (he : e ∈ G.incEdges v) : G.orientFrom v e 0 = v := by
  dsimp only [orientFrom]
  split_ifs with h
  · exact h
  · rcases (G.mem_incEdges_iff v e).mp he with h0 | h1
    · exact (h h0).elim
    · change G.edge e (unitInterval.symm 0) = v; simpa using h1

theorem orientFrom_injective [DecidableEq S] (G : EmbeddedSurfaceGraph S) (v : S)
    (e : Fin G.numEdges) : Function.Injective (G.orientFrom v e) := by
  dsimp only [orientFrom]
  split_ifs
  · exact G.edge_injective e
  · exact (G.edge_injective e).comp fun s t h ↦ by
      have h' : unitInterval.symm s = unitInterval.symm t := h
      simpa using congrArg unitInterval.symm h'

theorem range_orientFrom [DecidableEq S] (G : EmbeddedSurfaceGraph S) (v : S)
    (e : Fin G.numEdges) : range (G.orientFrom v e) = range (G.edge e) := by
  dsimp only [orientFrom]
  split_ifs
  · rfl
  · ext x; constructor
    · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨unitInterval.symm t,
        by change G.edge e (unitInterval.symm (unitInterval.symm t)) = _; simp⟩

theorem orientFrom_one_mem_erase [DecidableEq S] (G : EmbeddedSurfaceGraph S)
    {v : S} {e : Fin G.numEdges} (he : e ∈ G.incEdges v) :
    G.orientFrom v e 1 ∈ G.verts.erase v := by
  dsimp only [orientFrom]
  split_ifs with h
  · exact Finset.mem_erase.mpr ⟨(h ▸ G.edge_zero_ne_one e).symm, (G.edge_endpoints e).2⟩
  · rcases (G.mem_incEdges_iff v e).mp he with h0 | h1
    · exact (h h0).elim
    · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · change G.edge e (unitInterval.symm 1) ≠ v
        simpa [h1] using G.edge_zero_ne_one e
      · change G.edge e (unitInterval.symm 1) ∈ G.verts
        simpa using (G.edge_endpoints e).1

theorem orientFrom_mem_Ioo_iff [DecidableEq S] (G : EmbeddedSurfaceGraph S) (v : S)
    (e : Fin G.numEdges) {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    ∃ s ∈ Ioo (0 : I) 1, G.orientFrom v e t = G.edge e s := by
  dsimp only [orientFrom]
  split_ifs
  · exact ⟨t, ht, rfl⟩
  · refine ⟨unitInterval.symm t, ?_, rfl⟩
    have h0 : (0 : ℝ) < (t : ℝ) := ht.1
    have h1 : (t : ℝ) < 1 := ht.2
    exact ⟨show (0 : ℝ) < 1 - (t : ℝ) by linarith, show 1 - (t : ℝ) < 1 by linarith⟩

end EmbeddedSurfaceGraph

end GraphPredicates

section CycleCoverLemmas

private lemma circle_exp_inj_of_abs_sub_lt {x y : ℝ} (hlt : |x - y| < 2 * π)
    (h : Circle.exp x = Circle.exp y) : x = y := by
  have hval : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
    simpa [Circle.coe_exp] using congrArg Subtype.val h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hval
  have him : x = y + (k : ℝ) * (2 * π) := by
    simpa [mul_comm] using congrArg Complex.im hk
  have hdiff : x - y = (k : ℝ) * (2 * π) := by linarith
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |x - y| = |(k : ℝ)| * (2 * π) := by
      rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_pi_pos]
  rw [hk0, Int.cast_zero, zero_mul] at hdiff; linarith

private lemma injOn_Icc_strict_between {f : ℝ → ℝ} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (hcont : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    min (f a) (f b) < f m ∧ f m < max (f a) (f b) := by
  have hneL : f a ≠ f m := fun h ↦ ham.ne (hinj ⟨le_rfl, (ham.trans hmb).le⟩ ⟨ham.le, hmb.le⟩ h)
  have hneR : f b ≠ f m := fun h ↦ hmb.ne' (hinj ⟨(ham.trans hmb).le, le_rfl⟩ ⟨ham.le, hmb.le⟩ h)
  have hL_conn : IsConnected (f '' Icc a m) :=
    (isConnected_Icc ham.le).image _ (hcont.mono (Icc_subset_Icc_right hmb.le))
  have hR_conn : IsConnected (f '' Icc m b) :=
    (isConnected_Icc hmb.le).image _ (hcont.mono (Icc_subset_Icc_left ham.le))
  have hnot_lt : ¬ (f a < f m ∧ f b < f m) := by
    rintro ⟨h1, h2⟩
    set c := max (f a) (f b)
    obtain ⟨x₁, hx₁, hfx₁⟩ := hL_conn.Icc_subset (mem_image_of_mem f (left_mem_Icc.mpr ham.le))
      (mem_image_of_mem f (right_mem_Icc.mpr ham.le)) ⟨le_max_left _ _, (max_lt h1 h2).le⟩
    obtain ⟨x₂, hx₂, hfx₂⟩ := hR_conn.Icc_subset (mem_image_of_mem f (right_mem_Icc.mpr hmb.le))
      (mem_image_of_mem f (left_mem_Icc.mpr hmb.le)) ⟨le_max_right _ _, (max_lt h1 h2).le⟩
    have hx : x₁ = x₂ := hinj ⟨hx₁.1, hx₁.2.trans hmb.le⟩ ⟨ham.le.trans hx₂.1, hx₂.2⟩
      (hfx₁.trans hfx₂.symm)
    have hxm : x₁ = m := le_antisymm hx₁.2 (hx ▸ hx₂.1)
    linarith [max_lt h1 h2, hxm ▸ hfx₁]
  have hnot_gt : ¬ (f m < f a ∧ f m < f b) := by
    rintro ⟨h1, h2⟩
    set c := min (f a) (f b)
    obtain ⟨x₁, hx₁, hfx₁⟩ := hL_conn.Icc_subset (mem_image_of_mem f (right_mem_Icc.mpr ham.le))
      (mem_image_of_mem f (left_mem_Icc.mpr ham.le)) ⟨(lt_min h1 h2).le, min_le_left _ _⟩
    obtain ⟨x₂, hx₂, hfx₂⟩ := hR_conn.Icc_subset (mem_image_of_mem f (left_mem_Icc.mpr hmb.le))
      (mem_image_of_mem f (right_mem_Icc.mpr hmb.le)) ⟨(lt_min h1 h2).le, min_le_right _ _⟩
    have hx : x₁ = x₂ := hinj ⟨hx₁.1, hx₁.2.trans hmb.le⟩ ⟨ham.le.trans hx₂.1, hx₂.2⟩
      (hfx₁.trans hfx₂.symm)
    have hxm : x₁ = m := le_antisymm hx₁.2 (hx ▸ hx₂.1)
    linarith [lt_min h1 h2, hxm ▸ hfx₁]
  rcases lt_or_gt_of_ne hneL with h1 | h1 <;> rcases lt_or_gt_of_ne hneR with h2 | h2
  · exact (hnot_lt ⟨h1, h2⟩).elim
  · exact ⟨lt_of_le_of_lt (min_le_left _ _) h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
  · exact ⟨lt_of_le_of_lt (min_le_right _ _) h2, lt_of_lt_of_le h1 (le_max_left _ _)⟩
  · exact (hnot_gt ⟨h1, h2⟩).elim

/-- If a Jordan curve `C ⊆ G.carrier` in a Hausdorff space meets the open interior of an edge `e`,
then `C` contains the entire closed edge `range (G.edge e)`. -/
theorem range_edge_subset_of_mem_isJordanCurve {S : Type*} [TopologicalSpace S] [T2Space S]
    (G : EmbeddedSurfaceGraph S) {C : Set S} (hCG : C ⊆ G.carrier) (hC : IsJordanCurve C)
    (e : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) (hx₀ : G.edge e t₀ ∈ C) :
    range (G.edge e) ⊆ C := by
  classical
  let U : Set S := G.edge e '' Ioo (0 : I) 1
  let K : Set S := (G.verts : Set S) ∪ ⋃ (e' : Fin G.numEdges) (_ : e' ≠ e), range (G.edge e')
  have hK_closed : IsClosed K :=
    G.verts.finite_toSet.isClosed.union
      (isClosed_iUnion_of_finite fun e' ↦ isClosed_iUnion_of_finite fun _ ↦
        (isCompact_range (G.edge e').continuous).isClosed)
  have hGK : G.carrier ∩ Kᶜ = U := by
    ext x
    simp only [mem_inter_iff, EmbeddedSurfaceGraph.mem_carrier_iff, mem_compl_iff, K, U,
      mem_union, Finset.mem_coe, mem_iUnion, mem_image, mem_range]
    constructor
    · rintro ⟨hv | ⟨e', t, rfl⟩, hnot⟩
      · exact (hnot (Or.inl hv)).elim
      · by_cases hee : e' = e
        · subst hee
          exact ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm fun h0 ↦
              hnot (Or.inl (h0 ▸ (G.edge_endpoints e').1))),
            lt_of_le_of_ne t.2.2 (fun h1 ↦ hnot (Or.inl (h1 ▸ (G.edge_endpoints e').2)))⟩, rfl⟩
        · exact (hnot (Or.inr ⟨e', hee, t, rfl⟩)).elim
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Or.inr ⟨e, t, rfl⟩, ?_⟩
      rintro (hv | ⟨e', hee, s, hs⟩)
      · exact G.edge_open_disjoint_verts e t ht hv
      · exact G.edge_open_disjoint_edge e e' (Ne.symm hee) t ht s hs.symm
  let eHomeo : I ≃ₜ range (G.edge e) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun t ↦ (⟨G.edge e t, mem_range_self t⟩ : range (G.edge e)))
      ⟨fun _ _ h ↦ G.edge_injective e (congrArg Subtype.val h),
        fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩)
      ((G.edge e).continuous.subtype_mk _)
  obtain ⟨hCirc⟩ := isJordanCurve_iff.mp hC
  let A : Set (Ioo (0 : I) 1) := {t | G.edge e t.1 ∈ C}
  have hA_closed : IsClosed A :=
    (hC.isClosed.preimage (G.edge e).continuous).preimage continuous_subtype_val
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    let c₀ : Circle := hCirc ⟨G.edge e t.1, ht⟩
    let θ₀ : ℝ := Complex.arg (c₀ : ℂ)
    have hθ₀ : Circle.exp θ₀ = c₀ := Circle.exp_arg c₀
    let W_R : Set ℝ := {θ : ℝ | (hCirc.symm (Circle.exp θ) : S) ∈ Kᶜ}
    have hW_open : IsOpen W_R :=
      hK_closed.isOpen_compl.preimage
        (continuous_subtype_val.comp (hCirc.symm.continuous.comp Circle.exp.continuous))
    have hθ₀_mem : θ₀ ∈ W_R := by
      have h1 : (hCirc.symm (Circle.exp θ₀) : S) = G.edge e t.1 := by
        rw [hθ₀]; exact congrArg Subtype.val (hCirc.symm_apply_apply ⟨G.edge e t.1, ht⟩)
      change (hCirc.symm (Circle.exp θ₀) : S) ∈ Kᶜ
      rw [h1]; exact (hGK ▸ ⟨t.1, t.2, rfl⟩ : G.edge e t.1 ∈ G.carrier ∩ Kᶜ).2
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open θ₀ hθ₀_mem
    let ε : ℝ := min (δ / 2) (π / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
    have hmem_rng : ∀ θ ∈ Icc (θ₀ - ε) (θ₀ + ε),
        (hCirc.symm (Circle.exp θ) : S) ∈ range (G.edge e) := fun θ hθ ↦ by
      have hW : θ ∈ W_R := hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hle : ε ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hθ.1, hθ.2])
      obtain ⟨s, -, hs⟩ := (hGK ▸ ⟨hCG (hCirc.symm (Circle.exp θ)).2, hW⟩ :
        (hCirc.symm (Circle.exp θ) : S) ∈ U)
      exact ⟨s, hs⟩
    let g : ℝ → ℝ := fun θ ↦
      if h : (hCirc.symm (Circle.exp θ) : S) ∈ range (G.edge e) then
        (eHomeo.symm ⟨(hCirc.symm (Circle.exp θ) : S), h⟩ : ℝ)
      else 0
    have hg_eq : ∀ θ ∈ Icc (θ₀ - ε) (θ₀ + ε),
        ∃ u : I, (u : ℝ) = g θ ∧ G.edge e u = (hCirc.symm (Circle.exp θ) : S) := fun θ hθ ↦ by
      refine ⟨eHomeo.symm ⟨_, hmem_rng θ hθ⟩, ?_,
        congrArg Subtype.val (eHomeo.apply_symm_apply _)⟩
      dsimp only [g]; split_ifs with h
      · rfl
      · exact (h (hmem_rng θ hθ)).elim
    have hg_cont : ContinuousOn g (Icc (θ₀ - ε) (θ₀ + ε)) := by
      have hsub : Continuous (fun θ : Icc (θ₀ - ε) (θ₀ + ε) ↦
          (eHomeo.symm ⟨(hCirc.symm (Circle.exp θ.1) : S), hmem_rng θ.1 θ.2⟩ : ℝ)) :=
        continuous_subtype_val.comp (eHomeo.symm.continuous.comp
          ((continuous_subtype_val.comp (hCirc.symm.continuous.comp
            (Circle.exp.continuous.comp continuous_subtype_val))).subtype_mk
            (fun θ ↦ hmem_rng θ.1 θ.2)))
      rw [continuousOn_iff_continuous_domRestrict]
      exact hsub.congr fun θ ↦ by
        change _ = g θ.1; dsimp only [g]; split_ifs with h
        · rfl
        · exact (h (hmem_rng θ.1 θ.2)).elim
    have hg_inj : InjOn g (Icc (θ₀ - ε) (θ₀ + ε)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ h
      obtain ⟨u₁, hu₁, he₁⟩ := hg_eq θ₁ hθ₁
      obtain ⟨u₂, hu₂, he₂⟩ := hg_eq θ₂ hθ₂
      have hu : u₁ = u₂ := Subtype.ext (hu₁.trans (h.trans hu₂.symm))
      have hexp : Circle.exp θ₁ = Circle.exp θ₂ :=
        hCirc.symm.injective (Subtype.ext (he₁.symm.trans (hu ▸ he₂)))
      have habs : |θ₁ - θ₂| < 2 * π := by
        have hle : ε ≤ π / 2 := min_le_right _ _
        rw [abs_lt]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, Real.pi_pos]
      exact circle_exp_inj_of_abs_sub_lt habs hexp
    have hgM : g θ₀ = (t.1 : ℝ) := by
      obtain ⟨u, hu, heu⟩ := hg_eq θ₀ ⟨by linarith, by linarith⟩
      rw [hθ₀] at heu
      have h1 : G.edge e u = G.edge e t.1 :=
        heu.trans (congrArg Subtype.val (hCirc.symm_apply_apply ⟨G.edge e t.1, ht⟩))
      exact hu.symm.trans (congrArg Subtype.val (G.edge_injective e h1))
    obtain ⟨hlo, hhi⟩ := injOn_Icc_strict_between (a := θ₀ - ε) (m := θ₀) (b := θ₀ + ε)
      (by linarith) (by linarith) hg_cont hg_inj
    rw [hgM] at hlo hhi
    let V : Set (Ioo (0 : I) 1) :=
      {s | min (g (θ₀ - ε)) (g (θ₀ + ε)) < (s.1 : ℝ) ∧
        (s.1 : ℝ) < max (g (θ₀ - ε)) (g (θ₀ + ε))}
    refine ⟨V, fun s hs ↦ ?_,
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_subtype_val) continuous_const),
      ⟨hlo, hhi⟩⟩
    have hs' : min (g (θ₀ - ε)) (g (θ₀ + ε)) < (s.1 : ℝ) ∧
        (s.1 : ℝ) < max (g (θ₀ - ε)) (g (θ₀ + ε)) := hs
    have hconn : IsConnected (g '' Icc (θ₀ - ε) (θ₀ + ε)) :=
      (isConnected_Icc (by linarith)).image _ hg_cont
    have hs_mem : (s.1 : ℝ) ∈ g '' Icc (θ₀ - ε) (θ₀ + ε) := by
      rcases le_total (g (θ₀ - ε)) (g (θ₀ + ε)) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hs'
        exact hconn.Icc_subset (mem_image_of_mem g (left_mem_Icc.mpr (by linarith)))
          (mem_image_of_mem g (right_mem_Icc.mpr (by linarith))) ⟨hs'.1.le, hs'.2.le⟩
      · rw [min_eq_right hle, max_eq_left hle] at hs'
        exact hconn.Icc_subset (mem_image_of_mem g (right_mem_Icc.mpr (by linarith)))
          (mem_image_of_mem g (left_mem_Icc.mpr (by linarith))) ⟨hs'.1.le, hs'.2.le⟩
    obtain ⟨θ, hθ, hgθ⟩ := hs_mem
    obtain ⟨u, hu, heu⟩ := hg_eq θ hθ
    have hus : u = s.1 := Subtype.ext (hu.trans hgθ)
    change G.edge e s.1 ∈ C
    rw [← hus, heu]
    exact (hCirc.symm (Circle.exp θ)).2
  have hA_eq : A = univ := by
    have _ : ConnectedSpace (Ioo (0 : I) 1) :=
      Subtype.connectedSpace ⟨⟨t₀, ht₀⟩, isPreconnected_Ioo⟩
    exact IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨⟨t₀, ht₀⟩, hx₀⟩
  rintro _ ⟨s, rfl⟩
  have hmem_Ioo : ∀ u ∈ Ioo (0 : I) 1, G.edge e u ∈ C := fun u hu ↦
    show (⟨u, hu⟩ : Ioo (0 : I) 1) ∈ A from hA_eq ▸ mem_univ _
  by_cases hs0 : s = 0
  · subst hs0
    let seq : ℕ → I := fun n ↦
      ⟨1 / ((n : ℝ) + 2), by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        exact ⟨div_nonneg zero_le_one hn.le,
          (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩
    have htend : Filter.Tendsto (fun n : ℕ ↦ G.edge e (seq n)) Filter.atTop (𝓝 (G.edge e 0)) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      exact ((G.edge e).continuous.tendsto 0).comp (tendsto_subtype_rng.mpr h0)
    refine hC.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hmem_Ioo _ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity,
      (div_lt_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  · by_cases hs1 : s = 1
    · subst hs1
      let seq : ℕ → I := fun n ↦
        ⟨1 - 1 / ((n : ℝ) + 2), by
          have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hlt : 1 / ((n : ℝ) + 2) ≤ 1 :=
            (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact ⟨by linarith, by linarith [div_pos zero_lt_one hn]⟩⟩
      have htend : Filter.Tendsto (fun n : ℕ ↦ G.edge e (seq n)) Filter.atTop (𝓝 (G.edge e 1)) := by
        have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2))
            Filter.atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.sub hdiv
        exact ((G.edge e).continuous.tendsto 1).comp (tendsto_subtype_rng.mpr h0)
      refine hC.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hmem_Ioo _ ?_)
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : 1 / ((n : ℝ) + 2) < 1 :=
        (div_lt_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨show (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) by linarith,
        show 1 - 1 / ((n : ℝ) + 2) < 1 by linarith [div_pos zero_lt_one hn]⟩
    · exact hmem_Ioo s ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0), lt_of_le_of_ne s.2.2 hs1⟩

/-- If a Jordan curve `C ⊆ G.carrier` passes through a vertex `v ∈ G.verts`, then there exist
two distinct incident edges `e₁, e₂ ∈ G.incEdges v` such that `C` contains both `range (G.edge e₁)`
and `range (G.edge e₂)` and is disjoint from the open interior of every other edge
incident to `v`. -/
theorem exists_two_incEdges_of_mem_isJordanCurve {S : Type*} [TopologicalSpace S] [T2Space S]
    [DecidableEq S] (G : EmbeddedSurfaceGraph S) {C : Set S} (hCG : C ⊆ G.carrier)
    (hC : IsJordanCurve C) {v : S} (hv : v ∈ G.verts) (hvC : v ∈ C) :
    ∃ e₁ ∈ G.incEdges v, ∃ e₂ ∈ G.incEdges v, e₁ ≠ e₂ ∧
      range (G.edge e₁) ⊆ C ∧ range (G.edge e₂) ⊆ C ∧
      ∀ e ∈ G.incEdges v, e ≠ e₁ → e ≠ e₂ → Disjoint C (G.edge e '' Ioo (0 : I) 1) := by
  classical
  obtain ⟨hCirc⟩ := isJordanCurve_iff.mp hC
  let K_out : Set S := (G.verts.erase v : Set S) ∪
    ⋃ (e : Fin G.numEdges) (_ : e ∉ G.incEdges v), range (G.edge e)
  have hK_closed : IsClosed K_out :=
    (G.verts.erase v).finite_toSet.isClosed.union
      (isClosed_iUnion_of_finite fun e ↦ isClosed_iUnion_of_finite fun _ ↦
        (isCompact_range (G.edge e).continuous).isClosed)
  have hv_notK : v ∉ K_out := by
    intro h
    rcases h with hve | hu
    · exact (Finset.mem_erase.mp hve).1 rfl
    · simp only [mem_iUnion, mem_range] at hu
      obtain ⟨e, he, t, ht⟩ := hu
      by_cases ht0 : t = 0
      · exact he ((G.mem_incEdges_iff v e).mpr (Or.inl (ht0 ▸ ht)))
      · by_cases ht1 : t = 1
        · exact he ((G.mem_incEdges_iff v e).mpr (Or.inr (ht1 ▸ ht)))
        · exact G.edge_open_disjoint_verts e t
            ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩ (ht ▸ hv)
  let c₀ : Circle := hCirc ⟨v, hvC⟩
  let θ₀ : ℝ := Complex.arg (c₀ : ℂ)
  have hθ₀ : Circle.exp θ₀ = c₀ := Circle.exp_arg c₀
  let W : Set ℝ := {θ : ℝ | (hCirc.symm (Circle.exp θ) : S) ∈ K_outᶜ}
  have hW_open : IsOpen W :=
    hK_closed.isOpen_compl.preimage
      (continuous_subtype_val.comp (hCirc.symm.continuous.comp Circle.exp.continuous))
  have hθ₀_mem : θ₀ ∈ W := by
    have : (hCirc.symm (Circle.exp θ₀) : S) = v := by
      rw [hθ₀]; exact congrArg Subtype.val (hCirc.symm_apply_apply ⟨v, hvC⟩)
    simpa [W, this] using hv_notK
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open θ₀ hθ₀_mem
  let ε : ℝ := min (δ / 2) (π / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
  have hmem_inc : ∀ θ : ℝ, |θ - θ₀| ≤ ε → θ ≠ θ₀ →
      ∃ e ∈ G.incEdges v, (hCirc.symm (Circle.exp θ) : S) ∈ G.edge e '' Ioo (0 : I) 1 := by
    intro θ hle hne
    have hnotK : (hCirc.symm (Circle.exp θ) : S) ∉ K_out := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_le_of_lt hle (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)))
    have hnev : (hCirc.symm (Circle.exp θ) : S) ≠ v := by
      intro heq
      have hexp : Circle.exp θ = Circle.exp θ₀ := by
        rw [hθ₀]; exact hCirc.symm_apply_eq.mp (Subtype.ext heq)
      have habs : |θ - θ₀| < 2 * π :=
        (hle.trans (min_le_right _ _)).trans_lt (by linarith [Real.pi_pos])
      exact hne (circle_exp_inj_of_abs_sub_lt habs hexp)
    rcases (G.mem_carrier_iff _).mp (hCG (hCirc.symm (Circle.exp θ)).2) with hV | ⟨e, t, ht⟩
    · exact (hnotK (Or.inl (Finset.mem_erase.mpr ⟨hnev, hV⟩))).elim
    · have he_inc : e ∈ G.incEdges v := by
        by_contra hnot
        exact hnotK (Or.inr (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨hnot, ⟨t, ht⟩⟩⟩))
      refine ⟨e, he_inc, t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm fun ht0 ↦
          hnotK (Or.inl (Finset.mem_erase.mpr ⟨hnev, ht ▸ ht0 ▸ (G.edge_endpoints e).1⟩))),
        lt_of_le_of_ne t.2.2 (fun ht1 ↦
          hnotK (Or.inl (Finset.mem_erase.mpr ⟨hnev, ht ▸ ht1 ▸ (G.edge_endpoints e).2⟩)))⟩, ht⟩
  have hside : ∀ (a b : ℝ) (hab : a < b),
      (∀ θ ∈ Ioo a b, |θ - θ₀| ≤ ε ∧ θ ≠ θ₀) →
      ∃ e ∈ G.incEdges v, ∀ θ ∈ Ioo a b,
        (hCirc.symm (Circle.exp θ) : S) ∈ G.edge e '' Ioo (0 : I) 1 := by
    intro a b hab hIoo
    have hm_mem : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    obtain ⟨e, he_inc, hm_e⟩ := hmem_inc ((a + b) / 2) (hIoo _ hm_mem).1 (hIoo _ hm_mem).2
    refine ⟨e, he_inc, ?_⟩
    let B : Set (Ioo a b) := {θ | (hCirc.symm (Circle.exp θ.1) : S) ∈ range (G.edge e)}
    have hB_cl : IsClosed B :=
      ((isCompact_range (G.edge e).continuous).isClosed.preimage
        (continuous_subtype_val.comp (hCirc.symm.continuous.comp Circle.exp.continuous))).preimage
        continuous_subtype_val
    have hB_op : IsOpen B := by
      have heq : B = {θ : Ioo a b | (hCirc.symm (Circle.exp θ.1) : S) ∈
          (⋃ (e' : Fin G.numEdges) (_ : e' ≠ e), range (G.edge e'))ᶜ} := by
        ext θ
        simp only [B, mem_ofPred_eq, mem_compl_iff, mem_iUnion]
        obtain ⟨e', _, t', ht', hte'⟩ := hmem_inc θ.1 (hIoo θ.1 θ.2).1 (hIoo θ.1 θ.2).2
        constructor
        · rintro ⟨t, ht⟩ ⟨e'', hee'', t'', ht''⟩
          have he'e : e' = e := by
            by_contra hne'
            exact G.edge_open_disjoint_edge e' e hne' t' ht' t (hte'.trans ht.symm)
          subst he'e
          exact G.edge_open_disjoint_edge e' e'' (Ne.symm hee'') t' ht' t'' (hte'.trans ht''.symm)
        · intro hnot
          have he'e : e' = e := by
            by_contra hne'; exact hnot ⟨e', hne', t', hte'⟩
          exact ⟨t', he'e ▸ hte'⟩
      rw [heq]
      exact (isClosed_iUnion_of_finite fun e' ↦ isClosed_iUnion_of_finite fun _ ↦
        (isCompact_range (G.edge e').continuous).isClosed).isOpen_compl.preimage
        (continuous_subtype_val.comp (hCirc.symm.continuous.comp
          (Circle.exp.continuous.comp continuous_subtype_val)))
    have hB_eq : B = univ := by
      have _ : ConnectedSpace (Ioo a b) :=
        Subtype.connectedSpace ⟨⟨(a + b) / 2, hm_mem⟩, isPreconnected_Ioo⟩
      obtain ⟨t, -, ht⟩ := hm_e
      exact IsClopen.eq_univ ⟨hB_cl, hB_op⟩ ⟨⟨(a + b) / 2, hm_mem⟩, ⟨t, ht⟩⟩
    intro θ hθ
    obtain ⟨e', _, t', ht', hte'⟩ := hmem_inc θ (hIoo θ hθ).1 (hIoo θ hθ).2
    obtain ⟨t, ht⟩ : (⟨θ, hθ⟩ : Ioo a b) ∈ B := hB_eq ▸ mem_univ _
    have he'e : e' = e := by
      by_contra hne'
      exact G.edge_open_disjoint_edge e' e hne' t' ht' t (hte'.trans ht.symm)
    exact ⟨t', ht', he'e ▸ hte'⟩
  obtain ⟨e₁, he₁, hL⟩ := hside (θ₀ - ε) θ₀ (by linarith) fun θ hθ ↦
    ⟨by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2], ne_of_lt hθ.2⟩
  obtain ⟨e₂, he₂, hR⟩ := hside θ₀ (θ₀ + ε) (by linarith) fun θ hθ ↦
    ⟨by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2], ne_of_gt hθ.1⟩
  have hne₁₂ : e₁ ≠ e₂ := by
    intro heq; subst heq
    let γ := G.orientFrom v e₁
    have hγ_inj := G.orientFrom_injective v e₁
    have hγ0 := G.orientFrom_zero he₁
    let γHomeo : I ≃ₜ range γ :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
        (fun t ↦ (⟨γ t, mem_range_self t⟩ : range γ))
        ⟨fun _ _ h ↦ hγ_inj (congrArg Subtype.val h), fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩)
        (γ.continuous.subtype_mk _)
    have hmem_γ : ∀ θ ∈ Icc (θ₀ - ε / 2) (θ₀ + ε / 2),
        (hCirc.symm (Circle.exp θ) : S) ∈ range γ := fun θ hθ ↦ by
      rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
      · obtain ⟨t, -, ht⟩ := hL θ ⟨by linarith [hθ.1], hlt⟩
        rw [G.range_orientFrom]; exact ⟨t, ht⟩
      · refine ⟨0, ?_⟩
        rw [hγ0, hθ₀]
        exact (congrArg Subtype.val (hCirc.symm_apply_apply ⟨v, hvC⟩)).symm
      · obtain ⟨t, -, ht⟩ := hR θ ⟨hgt, by linarith [hθ.2]⟩
        rw [G.range_orientFrom]; exact ⟨t, ht⟩
    let p : ℝ → ℝ := fun θ ↦
      if h : (hCirc.symm (Circle.exp θ) : S) ∈ range γ then
        (γHomeo.symm ⟨(hCirc.symm (Circle.exp θ) : S), h⟩ : ℝ)
      else 0
    have hp_eq : ∀ θ ∈ Icc (θ₀ - ε / 2) (θ₀ + ε / 2),
        ∃ u : I, (u : ℝ) = p θ ∧ γ u = (hCirc.symm (Circle.exp θ) : S) := fun θ hθ ↦ by
      refine ⟨γHomeo.symm ⟨_, hmem_γ θ hθ⟩, ?_,
        congrArg Subtype.val (γHomeo.apply_symm_apply _)⟩
      dsimp only [p]; split_ifs with h
      · rfl
      · exact (h (hmem_γ θ hθ)).elim
    have hp_cont : ContinuousOn p (Icc (θ₀ - ε / 2) (θ₀ + ε / 2)) := by
      have hsub : Continuous (fun θ : Icc (θ₀ - ε / 2) (θ₀ + ε / 2) ↦
          (γHomeo.symm ⟨(hCirc.symm (Circle.exp θ.1) : S), hmem_γ θ.1 θ.2⟩ : ℝ)) :=
        continuous_subtype_val.comp (γHomeo.symm.continuous.comp
          ((continuous_subtype_val.comp (hCirc.symm.continuous.comp
            (Circle.exp.continuous.comp continuous_subtype_val))).subtype_mk
            (fun θ ↦ hmem_γ θ.1 θ.2)))
      rw [continuousOn_iff_continuous_domRestrict]
      exact hsub.congr fun θ ↦ by
        change _ = p θ.1; dsimp only [p]; split_ifs with h
        · rfl
        · exact (h (hmem_γ θ.1 θ.2)).elim
    have hp_inj : InjOn p (Icc (θ₀ - ε / 2) (θ₀ + ε / 2)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ h
      obtain ⟨u₁, hu₁, he₁'⟩ := hp_eq θ₁ hθ₁
      obtain ⟨u₂, hu₂, he₂'⟩ := hp_eq θ₂ hθ₂
      have hu : u₁ = u₂ := Subtype.ext (hu₁.trans (h.trans hu₂.symm))
      have hexp : Circle.exp θ₁ = Circle.exp θ₂ :=
        hCirc.symm.injective (Subtype.ext (he₁'.symm.trans (hu ▸ he₂')))
      have habs : |θ₁ - θ₂| < 2 * π := by
        have hle : ε ≤ π / 2 := min_le_right _ _
        rw [abs_lt]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, Real.pi_pos]
      exact circle_exp_inj_of_abs_sub_lt habs hexp
    have hpM : p θ₀ = 0 := by
      obtain ⟨u, hu, heu⟩ := hp_eq θ₀ ⟨by linarith, by linarith⟩
      rw [hθ₀] at heu
      have h1 : γ u = γ 0 :=
        heu.trans ((congrArg Subtype.val (hCirc.symm_apply_apply ⟨v, hvC⟩)).trans hγ0.symm)
      exact hu.symm.trans (congrArg Subtype.val (hγ_inj h1))
    obtain ⟨hlo, -⟩ := injOn_Icc_strict_between (a := θ₀ - ε / 2) (m := θ₀) (b := θ₀ + ε / 2)
      (by linarith) (by linarith) hp_cont hp_inj
    obtain ⟨uL, huL, -⟩ := hp_eq (θ₀ - ε / 2) ⟨le_rfl, by linarith⟩
    obtain ⟨uR, huR, -⟩ := hp_eq (θ₀ + ε / 2) ⟨by linarith, le_rfl⟩
    have hnn : 0 ≤ min (p (θ₀ - ε / 2)) (p (θ₀ + ε / 2)) :=
      le_min (huL ▸ uL.2.1) (huR ▸ uR.2.1)
    linarith
  have hsub₁ : range (G.edge e₁) ⊆ C := by
    obtain ⟨t, ht, hte⟩ := hL (θ₀ - ε / 2) ⟨by linarith, by linarith⟩
    exact range_edge_subset_of_mem_isJordanCurve G hCG hC e₁ ht
      (hte ▸ (hCirc.symm (Circle.exp (θ₀ - ε / 2))).2)
  have hsub₂ : range (G.edge e₂) ⊆ C := by
    obtain ⟨t, ht, hte⟩ := hR (θ₀ + ε / 2) ⟨by linarith, by linarith⟩
    exact range_edge_subset_of_mem_isJordanCurve G hCG hC e₂ ht
      (hte ▸ (hCirc.symm (Circle.exp (θ₀ + ε / 2))).2)
  refine ⟨e₁, he₁, e₂, he₂, hne₁₂, hsub₁, hsub₂, fun e he hne1 hne2 ↦ ?_⟩
  rw [Set.disjoint_left]
  rintro x hxC ⟨t, ht, rfl⟩
  have hsub_e : range (G.edge e) ⊆ C :=
    range_edge_subset_of_mem_isJordanCurve G hCG hC e ht hxC
  -- `γ_e(1/(n+2)) → v`, so their circle coords enter `Circle.exp '' (θ₀ - ε, θ₀ + ε)`.
  let γ := G.orientFrom v e
  have hγ_sub : range γ ⊆ C := (G.range_orientFrom v e).symm ▸ hsub_e
  have hγ0 : γ 0 = v := G.orientFrom_zero he
  let arcOpen : Set Circle := Circle.exp '' Ioo (θ₀ - ε) (θ₀ + ε)
  have harc_open : IsOpen arcOpen := by
    have heq : arcOpen = (Circle.exp '' Icc (θ₀ + ε) (θ₀ - ε + 2 * π))ᶜ := by
      ext z
      rw [mem_compl_iff, ← Circle.image_exp_Icc_add_two_pi (θ₀ + ε) (θ₀ - ε + 2 * π)]
      constructor
      · rintro ⟨θ, hθ, rfl⟩ ⟨φ, hφ, hfeq⟩
        have hval : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((φ : ℂ) * Complex.I) := by
          simpa [Circle.coe_exp] using congrArg Subtype.val hfeq.symm
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hval
        have him : θ = φ + (k : ℝ) * (2 * π) := by
          simpa [mul_comm] using congrArg Complex.im hk
        have hle : ε ≤ π / 2 := min_le_right _ _
        have hlo : θ₀ + ε + 2 * π ≤ φ := hφ.1
        have hhi : φ ≤ θ₀ - ε + 4 * π := by linarith [hφ.2]
        have hk_lt : (k : ℝ) < -1 := by nlinarith [Real.pi_pos, hθ.2]
        have hk_gt : -2 < (k : ℝ) := by nlinarith [Real.pi_pos, hθ.1]
        have hk1 : k < -1 := by exact_mod_cast hk_lt
        have hk2 : -2 < k := by exact_mod_cast hk_gt
        omega
      · intro hnot
        let α := Complex.arg (z : ℂ)
        have hz : Circle.exp α = z := Circle.exp_arg z
        have hle : ε ≤ π / 2 := min_le_right _ _
        let k : ℤ := ⌈(θ₀ - ε - α) / (2 * π)⌉
        let θ' : ℝ := α + (k : ℝ) * (2 * π)
        have hθ'_exp : Circle.exp θ' = z := by
          rw [← hz]; simp [θ', Circle.exp_add]
        have hge : (θ₀ - ε - α) / (2 * π) ≤ (k : ℝ) := Int.le_ceil _
        have hlt : (k : ℝ) < (θ₀ - ε - α) / (2 * π) + 1 := Int.ceil_lt_add_one _
        have h1 : θ₀ - ε ≤ θ' := by
          have := (div_le_iff₀ Real.two_pi_pos).mp hge; linarith
        have h2 : θ' < θ₀ - ε + 2 * π := by
          have := (lt_div_iff₀ Real.two_pi_pos).mp
            (by linarith : (k : ℝ) - 1 < (θ₀ - ε - α) / (2 * π))
          linarith
        by_cases hlt' : θ' < θ₀ + ε
        · by_cases heq : θ' = θ₀ - ε
          · exfalso
            refine hnot ⟨θ' + 4 * π,
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
            rw [← hθ'_exp, show θ' + 4 * π = θ' + 2 * π + 2 * π by ring]
            simp [Circle.exp_add, Circle.exp_two_pi]
          · exact ⟨θ', ⟨lt_of_le_of_ne h1 (Ne.symm heq), hlt'⟩, hθ'_exp⟩
        · exfalso; push Not at hlt'
          refine hnot ⟨θ' + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
          rw [← hθ'_exp]; simp [Circle.exp_add, Circle.exp_two_pi]
    rw [heq]
    exact (TauCeti.isClosed_circleExp_image_Icc _ _).isOpen_compl
  have hc0_mem : c₀ ∈ arcOpen := ⟨θ₀, ⟨by linarith, by linarith⟩, hθ₀⟩
  let seq : ℕ → I := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact ⟨div_nonneg zero_le_one hn.le,
        (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩
  have hseq_Ioo : ∀ n : ℕ, seq n ∈ Ioo (0 : I) 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity,
      (div_lt_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ hCirc ⟨γ (seq n), hγ_sub (mem_range_self _)⟩)
      Filter.atTop (𝓝 c₀) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hγt : Filter.Tendsto (fun n : ℕ ↦ γ (seq n)) Filter.atTop (𝓝 v) := by
      rw [← hγ0]; exact (γ.continuous.tendsto 0).comp (tendsto_subtype_rng.mpr h0)
    exact (hCirc.continuous.tendsto ⟨v, hvC⟩).comp (tendsto_subtype_rng.mpr hγt)
  have hev : ∀ᶠ n in Filter.atTop, hCirc ⟨γ (seq n), hγ_sub (mem_range_self _)⟩ ∈ arcOpen :=
    htend.eventually (harc_open.mem_nhds hc0_mem)
  obtain ⟨n, θ, hθ, hθeq⟩ := hev.exists
  have hS : (hCirc.symm (Circle.exp θ) : S) = γ (seq n) := by
    rw [hθeq]; exact congrArg Subtype.val (hCirc.symm_apply_apply _)
  obtain ⟨s, hs, hse⟩ := G.orientFrom_mem_Ioo_iff v e (hseq_Ioo n)
  rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
  · obtain ⟨s₁, hs₁, hse₁⟩ := hL θ ⟨hθ.1, hlt⟩
    exact G.edge_open_disjoint_edge e e₁ hne1 s hs s₁ (hse.symm.trans (hS.symm.trans hse₁.symm))
  · have hv_eq : γ (seq n) = γ 0 := by
      rw [← hS, hθ₀, hγ0]; exact congrArg Subtype.val (hCirc.symm_apply_apply ⟨v, hvC⟩)
    exact (hseq_Ioo n).1.ne' (G.orientFrom_injective v e hv_eq)
  · obtain ⟨s₂, hs₂, hse₂⟩ := hR θ ⟨hgt, hθ.2⟩
    exact G.edge_open_disjoint_edge e e₂ hne2 s hs s₂ (hse.symm.trans (hS.symm.trans hse₂.symm))

/-- If `G` satisfies `CycleCover`, then every vertex of `G` has degree at least 2. -/
theorem two_le_card_incEdges_of_cycleCover {S : Type*} [TopologicalSpace S] [T2Space S]
    [DecidableEq S] (G : EmbeddedSurfaceGraph S) (hcc : G.CycleCover)
    {v : S} (hv : v ∈ G.verts) : 2 ≤ (G.incEdges v).card := by
  obtain ⟨C, hCG, hC, hvC⟩ := hcc v ((G.mem_carrier_iff v).mpr (Or.inl hv))
  obtain ⟨e₁, he₁, e₂, he₂, hne, -⟩ := exists_two_incEdges_of_mem_isJordanCurve G hCG hC hv hvC
  calc 2 = ({e₁, e₂} : Finset (Fin G.numEdges)).card := (Finset.card_pair hne).symm
    _ ≤ (G.incEdges v).card := Finset.card_le_card (by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption)

end CycleCoverLemmas

/-! ### 2. Step 1: Enhanced Initial Surface Graph (Face-in-Disk + Chart-Escape + Cycle-Cover) -/

section EnhancedGraph

private lemma filledHull_subset_ball_of_sub {C : Set ℂ} (hC : IsJordanCurve C)
    {R : ℝ} (hR : 0 < R) (hCR : C ⊆ ball (0 : ℂ) R) : filledHull C ⊆ ball (0 : ℂ) R := by
  have henc : JordanStrictlyEncloses C (sphere (0 : ℂ) R) := by
    rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 hR.le]
    exact hCR
  have hsub := henc.filledHull_subset_jordanInside hC (isJordanCurve_sphere 0 hR)
  rwa [jordanInside_sphere 0 hR.le] at hsub

private lemma isOpenEmbedding_shift_scale {S : Type*} [TopologicalSpace S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    IsOpenEmbedding (fun z : ℂ ↦ φ (z₀ + (ε : ℂ) * z)) := by
  have hmul : IsOpenEmbedding (fun z : ℂ ↦ (ε : ℂ) * z) :=
    (Homeomorph.mulLeft₀ (ε : ℂ) (Complex.ofReal_ne_zero.mpr hε.ne')).isOpenEmbedding
  exact hφ.comp ((Homeomorph.addLeft z₀).isOpenEmbedding.comp hmul)

/-- **Step 1 (Enhanced Initial Surface Graph)**: every compact Hausdorff 2-manifold `S` admits
a finite planar open-embedding cover `φ : Fin N → ℂ → S` (whose unit balls cover `S`) and a
loopless finite embedded surface graph `G₀` satisfying `CycleCover`, `FaceInDisks φ`, and
`ChartEscape φ`. -/
theorem exists_enhanced_surfaceGraph
    {S E : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) :
    ∃ (N : ℕ) (φ : Fin N → ℂ → S) (G₀ : EmbeddedSurfaceGraph S),
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (⋃ i, φ i '' ball (0 : ℂ) 1 = univ) ∧
      G₀.CycleCover ∧ G₀.FaceInDisks φ ∧ G₀.ChartEscape φ := by
  classical
  obtain ⟨N, φ, hφ_open, hφ_cov⟩ := exists_finite_openEmbedding_cover_complex (S := S) hE
  have hstep1 : ∀ m : ℕ, m ≤ N →
      ∃ G : EmbeddedSurfaceGraph S,
        G.CycleCover ∧
        ∀ i : Fin N, i.val < m →
          ∃ Γ : Set ℂ, IsJordanCurve Γ ∧ Γ ⊆ openAnnulus 1 3 ∧
            closedBall (0 : ℂ) 1 ⊆ jordanInside Γ ∧ φ i '' Γ ⊆ G.carrier := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨EmbeddedSurfaceGraph.empty, fun x hx ↦ ?_, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
      simp at hx
    | succ m ih =>
      intro hmN
      obtain ⟨G, hcc, hG⟩ := ih (Nat.le_of_succ_le hmN)
      let i_m : Fin N := ⟨m, hmN⟩
      obtain ⟨Γ, hJ, hΓ_open, hΓ_in, hfin⟩ :=
        exists_jordanCurve_avoiding_surfaceGraph G (hφ_open i_m)
      obtain ⟨G', hG'⟩ := exists_extend_by_jordanCurve G (hφ_open i_m) hJ hfin
      refine ⟨G', ?_, fun i hi ↦ ?_⟩
      · intro x hx
        rw [hG'] at hx
        rcases hx with hxG | hxΓ
        · obtain ⟨C, hCG, hC, hxC⟩ := hcc x hxG
          exact ⟨C, hCG.trans (hG' ▸ subset_union_left), hC, hxC⟩
        · exact ⟨φ i_m '' Γ, hG' ▸ subset_union_right,
            hJ.image (hφ_open i_m).continuous.continuousOn (hφ_open i_m).injective.injOn, hxΓ⟩
      · by_cases hlt : i.val < m
        · obtain ⟨Γᵢ, hJᵢ, hoᵢ, hinᵢ, hsubᵢ⟩ := hG i hlt
          exact ⟨Γᵢ, hJᵢ, hoᵢ, hinᵢ, hsubᵢ.trans (hG' ▸ subset_union_left)⟩
        · have heq : i = i_m := Fin.ext (by dsimp [i_m]; omega)
          subst heq
          exact ⟨Γ, hJ, hΓ_open, hΓ_in, hG' ▸ subset_union_right⟩
  obtain ⟨G₁, hcc₁, hG₁⟩ := hstep1 N le_rfl
  have hfid₁ : G₁.FaceInDisks φ := by
    intro x hx
    have hx_cov : x ∈ ⋃ i : Fin N, φ i '' ball (0 : ℂ) 1 := hφ_cov ▸ mem_univ x
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx_cov
    obtain ⟨Γ, hJ, hΓ_open, hΓ_in, hΓ_sub⟩ := hG₁ i i.isLt
    refine ⟨i, ?_⟩
    let U : Set S := φ i '' jordanInside Γ
    have hU_open : IsOpen U := (hφ_open i).isOpenMap _ hJ.isOpen_jordanInside
    have hK_cl : IsClosed (φ i '' filledHull Γ) :=
      (hJ.isCompact_filledHull.image (hφ_open i).continuous).isClosed
    have hclU_sub : closure U ⊆ φ i '' filledHull Γ :=
      closure_minimal (image_mono (jordanInside_subset_filledHull Γ)) hK_cl
    have hfront_sub : frontier U ⊆ G₁.carrier := by
      intro y ⟨hycl, hynot⟩
      rw [hU_open.interior_eq] at hynot
      obtain ⟨w, hw_fill, rfl⟩ := hclU_sub hycl
      have hw_C : w ∈ Γ := by
        by_contra hnotC
        exact hynot ⟨w, mem_jordanInside_iff.mpr ⟨hw_fill, hnotC⟩, rfl⟩
      exact hΓ_sub ⟨w, hw_C, rfl⟩
    have hcomp_sub_U : connectedComponentIn G₁.carrierᶜ (φ i z) ⊆ U := by
      have hconn : IsPreconnected (connectedComponentIn G₁.carrierᶜ (φ i z)) :=
        isPreconnected_connectedComponentIn
      have hxU : φ i z ∈ U := ⟨z, hΓ_in (ball_subset_closedBall hz), rfl⟩
      have hsub_cl := isPreconnected_iff_subset_of_disjoint_closed.mp hconn
        (closure U) Uᶜ isClosed_closure hU_open.isClosed_compl
        (fun y _ ↦ by
          by_cases hyU : y ∈ U
          · exact Or.inl (subset_closure hyU)
          · exact Or.inr hyU)
        (by
          ext y
          simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
          intro hy_cc hycl hyU
          exact (connectedComponentIn_subset G₁.carrierᶜ (φ i z) hy_cc)
            (hfront_sub ⟨hycl, by rwa [hU_open.interior_eq]⟩))
      rcases hsub_cl with hle_cl | hle_compl
      · intro y hy
        by_contra hyU
        exact (connectedComponentIn_subset G₁.carrierᶜ (φ i z) hy)
          (hfront_sub ⟨hle_cl hy, by rwa [hU_open.interior_eq]⟩)
      · exact (hle_compl (mem_connectedComponentIn hx) hxU).elim
    have hfill_ball : filledHull Γ ⊆ ball (0 : ℂ) 3 :=
      filledHull_subset_ball_of_sub hJ (by norm_num) fun w hw ↦
        mem_ball_zero_iff.mpr (mem_openAnnulus_iff.mp (hΓ_open hw)).2
    exact (closure_minimal (hcomp_sub_U.trans (image_mono (jordanInside_subset_filledHull Γ)))
      hK_cl).trans (image_mono hfill_ball)
  have hstep2 : ∀ m : ℕ, m ≤ N →
      ∃ G : EmbeddedSurfaceGraph S,
        G₁.carrier ⊆ G.carrier ∧ G.CycleCover ∧
        ∀ i : Fin N, i.val < m →
          ∃ C ⊆ G.carrier, IsJordanCurve C ∧ Disjoint C (φ i '' closedBall (0 : ℂ) 3) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨G₁, subset_rfl, hcc₁, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      intro hmN
      obtain ⟨G, hsub1, hcc, hesc⟩ := ih (Nat.le_of_succ_le hmN)
      let i_m : Fin N := ⟨m, hmN⟩
      let ψ : ℂ → S := fun z ↦ φ i_m ((4 : ℂ) + ((1 / 16 : ℝ) : ℂ) * z)
      have hψ_open : IsOpenEmbedding ψ :=
        isOpenEmbedding_shift_scale (hφ_open i_m) (4 : ℂ) (by norm_num)
      obtain ⟨Γ, hJ, hΓ_open, -, hfin⟩ := exists_jordanCurve_avoiding_surfaceGraph G hψ_open
      obtain ⟨G', hG'⟩ := exists_extend_by_jordanCurve G hψ_open hJ hfin
      refine ⟨G', hsub1.trans (hG' ▸ subset_union_left), ?_, fun i hi ↦ ?_⟩
      · intro x hx
        rw [hG'] at hx
        rcases hx with hxG | hxΓ
        · obtain ⟨C, hCG, hC, hxC⟩ := hcc x hxG
          exact ⟨C, hCG.trans (hG' ▸ subset_union_left), hC, hxC⟩
        · exact ⟨ψ '' Γ, hG' ▸ subset_union_right,
            hJ.image hψ_open.continuous.continuousOn hψ_open.injective.injOn, hxΓ⟩
      · by_cases hlt : i.val < m
        · obtain ⟨C, hCG, hC, hdisj⟩ := hesc i hlt
          exact ⟨C, hCG.trans (hG' ▸ subset_union_left), hC, hdisj⟩
        · have heq : i = i_m := Fin.ext (by dsimp [i_m]; omega)
          subst heq
          refine ⟨ψ '' Γ, hG' ▸ subset_union_right,
            hJ.image hψ_open.continuous.continuousOn hψ_open.injective.injOn, ?_⟩
          rw [Set.disjoint_left]
          rintro _ ⟨z, hzΓ, rfl⟩ ⟨w, hw_cb, hweq⟩
          have hwz : w = (4 : ℂ) + ((1 / 16 : ℝ) : ℂ) * z := (hφ_open i_m).injective hweq
          have hzn : ‖z‖ < 3 := (mem_openAnnulus_iff.mp (hΓ_open hzΓ)).2
          have h4 : (4 : ℝ) = ‖(4 : ℂ)‖ := by norm_num
          have htri : ‖(4 : ℂ)‖ ≤ ‖w‖ + ‖((1 / 16 : ℝ) : ℂ) * z‖ := by
            have hsub : (4 : ℂ) = w - ((1 / 16 : ℝ) : ℂ) * z := by rw [hwz]; ring
            calc ‖(4 : ℂ)‖ = ‖w - ((1 / 16 : ℝ) : ℂ) * z‖ := by rw [hsub]
              _ ≤ ‖w‖ + ‖((1 / 16 : ℝ) : ℂ) * z‖ := norm_sub_le _ _
          have hwn : ‖w‖ ≤ 3 := mem_closedBall_zero_iff.mp hw_cb
          have hsc : ‖((1 / 16 : ℝ) : ℂ) * z‖ = (1 / 16 : ℝ) * ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          linarith
  obtain ⟨G₂, hsub12, hcc₂, hesc₂⟩ := hstep2 N le_rfl
  refine ⟨N, φ, G₂, hφ_open, hφ_cov, hcc₂, ?_, fun i ↦ hesc₂ i i.isLt⟩
  intro x hx
  obtain ⟨i, hi⟩ := hfid₁ x (fun hx1 ↦ hx (hsub12 hx1))
  exact ⟨i, (closure_mono (connectedComponentIn_mono x (compl_subset_compl.mpr hsub12))).trans hi⟩

end EnhancedGraph

/-! ### 3. Vertex-Crossing-Curve Primitive -/

section VertexCrossing

private lemma frontier_jordanInside_subset {S : Type*} [TopologicalSpace S] [T2Space S]
    {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) :
    closure (ψ '' jordanInside Γ) ⊆ ψ '' filledHull Γ ∧
      frontier (ψ '' jordanInside Γ) ⊆ ψ '' Γ := by
  have hU_open : IsOpen (ψ '' jordanInside Γ) := hψ.isOpenMap _ hΓ.isOpen_jordanInside
  have hK_cl : IsClosed (ψ '' filledHull Γ) :=
    (hΓ.isCompact_filledHull.image hψ.continuous).isClosed
  have hcl_sub : closure (ψ '' jordanInside Γ) ⊆ ψ '' filledHull Γ :=
    closure_minimal (image_mono (jordanInside_subset_filledHull Γ)) hK_cl
  refine ⟨hcl_sub, fun y ⟨hycl, hynot⟩ ↦ ?_⟩
  rw [hU_open.interior_eq] at hynot
  obtain ⟨w, hw_fill, rfl⟩ := hcl_sub hycl
  have hwΓ : w ∈ Γ := by
    by_contra hnot; exact hynot ⟨w, mem_jordanInside_iff.mpr ⟨hw_fill, hnot⟩, rfl⟩
  exact ⟨w, hwΓ, rfl⟩

private lemma subset_jordanInside_of_connected_disjoint {S : Type*} [TopologicalSpace S] [T2Space S]
    {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    {A : Set S} (hA_conn : IsConnected A) (hA_disj : Disjoint A (ψ '' Γ))
    {x₀ : S} (hx₀A : x₀ ∈ A) (hx₀_in : x₀ ∈ ψ '' jordanInside Γ) :
    A ⊆ ψ '' jordanInside Γ := by
  let U : Set S := ψ '' jordanInside Γ
  have hU_open : IsOpen U := hψ.isOpenMap _ hΓ.isOpen_jordanInside
  have ⟨_, hfront⟩ := frontier_jordanInside_subset hψ hΓ
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp hA_conn.isPreconnected
    (closure U) Uᶜ isClosed_closure hU_open.isClosed_compl
    (fun y _ ↦ by
      by_cases hyU : y ∈ U
      · exact Or.inl (subset_closure hyU)
      · exact Or.inr hyU)
    (by
      ext y; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hyA hycl hyU
      exact Set.disjoint_left.mp hA_disj hyA (hfront ⟨hycl, by rwa [hU_open.interior_eq]⟩))
  rcases hsub with hle_cl | hle_compl
  · intro y hyA; by_contra hyU
    exact Set.disjoint_left.mp hA_disj hyA (hfront ⟨hle_cl hyA, by rwa [hU_open.interior_eq]⟩)
  · exact (hle_compl hx₀A hx₀_in).elim

private lemma disjoint_filledHull_of_connected_disjoint {S : Type*} [TopologicalSpace S] [T2Space S]
    {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    {A : Set S} (hA_conn : IsConnected A) (hA_disj : Disjoint A (ψ '' Γ))
    {x₁ : S} (hx₁A : x₁ ∈ A) (hx₁_out : x₁ ∉ ψ '' filledHull Γ) :
    Disjoint A (ψ '' filledHull Γ) := by
  let U : Set S := ψ '' jordanInside Γ
  have hU_open : IsOpen U := hψ.isOpenMap _ hΓ.isOpen_jordanInside
  have ⟨hcl_sub, hfront⟩ := frontier_jordanInside_subset hψ hΓ
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp hA_conn.isPreconnected
    (closure U) Uᶜ isClosed_closure hU_open.isClosed_compl
    (fun y _ ↦ by
      by_cases hyU : y ∈ U
      · exact Or.inl (subset_closure hyU)
      · exact Or.inr hyU)
    (by
      ext y; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hyA hycl hyU
      exact Set.disjoint_left.mp hA_disj hyA (hfront ⟨hycl, by rwa [hU_open.interior_eq]⟩))
  rcases hsub with hle_cl | hle_compl
  · exact (hx₁_out (hcl_sub (hle_cl hx₁A))).elim
  · rw [Set.disjoint_left]; rintro y hyA ⟨w, hw_fill, rfl⟩
    by_cases hwΓ : w ∈ Γ
    · exact Set.disjoint_left.mp hA_disj hyA ⟨w, hwΓ, rfl⟩
    · exact hle_compl hyA ⟨w, mem_jordanInside_iff.mpr ⟨hw_fill, hwΓ⟩, rfl⟩

/-- **Vertex-crossing-curve primitive**: given an embedded surface graph `G`, `v ∈ G.verts`,
and an open planar chart `ψ : ℂ → S` centered at `ψ 0 = v`, there exist a scale `δ ∈ (0, 1]`,
a planar Jordan curve `Γ ⊆ ball 0 (1 / 2)` enclosing `0`, and a unique crossing time `m e ∈ (0, 1)`
for each edge `e ∈ G.incEdges v`, such that `ψ' z := ψ (δ * z)` separates `v` from all other
vertices and non-incident edges inside `ψ' '' closedBall 0 1`, while each incident edge starts
inside `ψ' '' jordanInside Γ`, crosses `ψ' '' Γ` once at `m e`, and stays outside
`ψ' '' filledHull Γ` thereafter. -/
theorem exists_vertex_crossing_curve
    {S : Type*} [TopologicalSpace S] [T2Space S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) {v : S} (hv : v ∈ G.verts)
    {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) (hψ0 : ψ 0 = v) :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1) (Γ : Set ℂ) (m : G.incEdges v → I),
      let ψ' : ℂ → S := fun z ↦ ψ ((δ : ℂ) * z)
      IsJordanCurve Γ ∧
      Γ ⊆ ball (0 : ℂ) (1 / 2) ∧
      (0 : ℂ) ∈ jordanInside Γ ∧
      (∀ w ∈ G.verts.erase v, w ∉ ψ' '' closedBall (0 : ℂ) 1) ∧
      (∀ e : Fin G.numEdges, e ∉ G.incEdges v →
        Disjoint (range (G.edge e)) (ψ' '' closedBall (0 : ℂ) 1)) ∧
      (∀ e : G.incEdges v, m e ∈ Ioo (0 : I) 1 ∧
        G.orientFrom v e.1 (m e) ∈ ψ' '' Γ ∧
        (∀ t : I, t < m e → G.orientFrom v e.1 t ∈ ψ' '' jordanInside Γ) ∧
        (∀ t : I, m e < t → G.orientFrom v e.1 t ∉ ψ' '' filledHull Γ)) := by
  classical
  let K_out : Set S := (G.verts.erase v : Set S) ∪
    ⋃ (e : Fin G.numEdges) (_ : e ∉ G.incEdges v), range (G.edge e)
  have hK_closed : IsClosed K_out :=
    (G.verts.erase v).finite_toSet.isClosed.union
      (isClosed_iUnion_of_finite fun e ↦ isClosed_iUnion_of_finite fun _ ↦
        (isCompact_range (G.edge e).continuous).isClosed)
  have hv_notK : v ∉ K_out := by
    intro h
    rcases h with hve | hu
    · exact (Finset.mem_erase.mp hve).1 rfl
    · simp only [mem_iUnion, mem_range] at hu
      obtain ⟨e, he, t, ht⟩ := hu
      by_cases ht0 : t = 0
      · exact he ((G.mem_incEdges_iff v e).mpr (Or.inl (ht0 ▸ ht)))
      · by_cases ht1 : t = 1
        · exact he ((G.mem_incEdges_iff v e).mpr (Or.inr (ht1 ▸ ht)))
        · exact G.edge_open_disjoint_verts e t
            ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩ (ht ▸ hv)
  have hopen_pre : IsOpen (ψ ⁻¹' K_outᶜ) := hK_closed.isOpen_compl.preimage hψ.continuous
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hopen_pre 0 (by simpa [hψ0] using hv_notK)
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  let ψ' : ℂ → S := fun z ↦ ψ ((δ : ℂ) * z)
  have hψ' : IsOpenEmbedding ψ' := by
    simpa [ψ'] using isOpenEmbedding_shift_scale hψ 0 hδ_pos
  have hψ'0 : ψ' 0 = v := by simp [ψ', hψ0]
  have hcb_disj : Disjoint (ψ' '' closedBall (0 : ℂ) 1) K_out := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmemK
    have hnorm : ‖(δ : ℂ) * z‖ < δ₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      have hle : δ ≤ δ₀ / 2 := min_le_left _ _
      nlinarith
    exact hδ₀_sub (mem_ball_zero_iff.mpr hnorm) hmemK
  have hv_avoid : ∀ w ∈ G.verts.erase v, w ∉ ψ' '' closedBall (0 : ℂ) 1 :=
    fun w hw hwψ ↦ Set.disjoint_left.mp hcb_disj hwψ (Or.inl hw)
  have he_avoid : ∀ e : Fin G.numEdges, e ∉ G.incEdges v →
      Disjoint (range (G.edge e)) (ψ' '' closedBall (0 : ℂ) 1) := by
    intro e he
    rw [Set.disjoint_left]
    intro x hxe hxψ
    exact Set.disjoint_left.mp hcb_disj hxψ (Or.inr (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, hxe⟩⟩))
  -- Enumerate incident edges `G.incEdges v ≃ Fin p`.
  let p : ℕ := (G.incEdges v).card
  let eEquiv : Fin p ≃ G.incEdges v := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let γ : Fin p → C(I, S) := fun k ↦ G.orientFrom v (eEquiv k).1
  have hγ0 : ∀ k, γ k 0 = v := fun k ↦ G.orientFrom_zero (eEquiv k).2
  have hγ1_out : ∀ k, γ k 1 ∉ ψ' '' closedBall (0 : ℂ) 1 :=
    fun k ↦ hv_avoid _ (G.orientFrom_one_mem_erase (eEquiv k).2)
  have hγ_inj : ∀ k, Function.Injective (γ k) := fun k ↦ G.orientFrom_injective v (eEquiv k).1
  have hγ_disj_open : ∀ k l : Fin p, k ≠ l → ∀ t₁ ∈ Ioo (0 : I) 1, ∀ t₂ : I,
      γ k t₁ ≠ γ l t₂ := by
    intro k l hkl t₁ ht₁ t₂ heq
    obtain ⟨s₁, hs₁, hse₁⟩ := G.orientFrom_mem_Ioo_iff v (eEquiv k).1 ht₁
    have hmem₂ : γ l t₂ ∈ range (G.edge (eEquiv l).1) := by
      rw [← G.range_orientFrom v (eEquiv l).1]; exact mem_range_self t₂
    obtain ⟨s₂, hs₂⟩ := hmem₂
    have hne_e : (eEquiv k).1 ≠ (eEquiv l).1 := fun h ↦ hkl (eEquiv.injective (Subtype.ext h))
    exact G.edge_open_disjoint_edge _ _ hne_e s₁ hs₁ s₂ (hse₁.symm.trans (heq.trans hs₂.symm))
  -- Step A: For each `k`, let `b k` be the first exit time of `γ k` from `ψ' '' ball 0 (1 / 2)`.
  have hball_open : IsOpen (ψ' '' ball (0 : ℂ) (1 / 2)) := hψ'.isOpenMap _ isOpen_ball
  let exitSet : Fin p → Set I := fun k ↦ {t : I | γ k t ∉ ψ' '' ball (0 : ℂ) (1 / 2)}
  have hexit_closed : ∀ k, IsClosed (exitSet k) :=
    fun k ↦ hball_open.isClosed_compl.preimage (γ k).continuous
  have hexit_ne : ∀ k, (exitSet k).Nonempty := fun k ↦ ⟨1, fun h ↦
    hγ1_out k ((image_mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))) h)⟩
  let b : Fin p → I := fun k ↦ sInf (exitSet k)
  have hb_mem : ∀ k, b k ∈ exitSet k := fun k ↦
    (hexit_closed k).csInf_mem (hexit_ne k) (OrderBot.bddBelow _)
  have hb_pos : ∀ k, (0 : I) < b k := fun k ↦ lt_of_le_of_ne (b k).2.1 (Ne.symm fun h0 ↦
    hb_mem k (by rw [h0, hγ0 k]; exact ⟨0, mem_ball_self (by norm_num), hψ'0⟩))
  have hb_lt1 : ∀ k, b k < 1 := fun k ↦ by
    -- `b k < 1` since `γ k 1 ∉ ψ' '' closedBall 0 1`, so `γ k t ∉ ψ' '' ball 0 (1/2)` near `1`.
    have hcl_cb : IsClosed (ψ' '' closedBall (0 : ℂ) (1 / 2)) :=
      ((isCompact_closedBall (0 : ℂ) (1 / 2)).image hψ'.continuous).isClosed
    have h1_not : γ k 1 ∉ ψ' '' closedBall (0 : ℂ) (1 / 2) := fun h ↦
      hγ1_out k (image_mono (closedBall_subset_closedBall (by norm_num)) h)
    have hnhds : (γ k) ⁻¹' (ψ' '' closedBall (0 : ℂ) (1 / 2))ᶜ ∈ 𝓝 (1 : I) :=
      (hcl_cb.isOpen_compl.preimage (γ k).continuous).mem_nhds h1_not
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    let t₀ : I := ⟨max 0 (1 - ε / 2), le_max_left _ _, max_le zero_le_one (by linarith)⟩
    have ht₀_lt : t₀ < 1 := by
      change max (0 : ℝ) (1 - ε / 2) < 1; exact max_lt zero_lt_one (by linarith)
    have ht₀_mem : t₀ ∈ exitSet k := by
      have hdist : dist t₀ (1 : I) < ε := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have h1 : (t₀ : ℝ) ≤ 1 := t₀.2.2
        have h2 : 1 - ε / 2 ≤ (t₀ : ℝ) := le_max_right _ _
        change -ε < (t₀ : ℝ) - 1 ∧ (t₀ : ℝ) - 1 < ε
        constructor <;> linarith
      intro hball
      exact hε_sub hdist (image_mono ball_subset_closedBall hball)
    exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) ht₀_mem) ht₀_lt
  have hlt_b_ball : ∀ k (t : I), t < b k → γ k t ∈ ψ' '' ball (0 : ℂ) (1 / 2) := fun k t ht ↦ by
    by_contra hnot
    exact not_le_of_gt ht (csInf_le (OrderBot.bddBelow _) hnot)
  have hb_sph : ∀ k, γ k (b k) ∈ ψ' '' sphere (0 : ℂ) (1 / 2) := fun k ↦ by
    have hcl_cb : IsClosed (ψ' '' closedBall (0 : ℂ) (1 / 2)) :=
      ((isCompact_closedBall (0 : ℂ) (1 / 2)).image hψ'.continuous).isClosed
    have hmem_cb : γ k (b k) ∈ ψ' '' closedBall (0 : ℂ) (1 / 2) := by
      let seq : ℕ → I := fun n ↦
        ⟨(b k : ℝ) * (1 - 1 / ((n : ℝ) + 2)), by
          have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have h1 : 1 / ((n : ℝ) + 2) ≤ 1 :=
            (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact ⟨mul_nonneg (b k).2.1 (by linarith),
            by nlinarith [(b k).2.1, (b k).2.2, div_pos zero_lt_one hn]⟩⟩
      have htend : Filter.Tendsto (fun n ↦ γ k (seq n)) Filter.atTop (𝓝 (γ k (b k))) := by
        have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2))
            Filter.atTop (𝓝 (1 : ℝ)) := by simpa using tendsto_const_nhds.sub hdiv
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (b k : ℝ) * (1 - (1 : ℝ) / ((n : ℝ) + 2)))
            Filter.atTop (𝓝 (b k : ℝ)) := by simpa using tendsto_const_nhds.mul h1
        exact ((γ k).continuous.tendsto (b k)).comp (tendsto_subtype_rng.mpr h0)
      refine hcl_cb.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
      refine image_mono ball_subset_closedBall (hlt_b_ball k (seq n) ?_)
      change (b k : ℝ) * (1 - 1 / ((n : ℝ) + 2)) < (b k : ℝ)
      have hb0 : (0 : ℝ) < (b k : ℝ) := hb_pos k
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      nlinarith [div_pos zero_lt_one hn]
    obtain ⟨w, hw_cb, hweq⟩ := hmem_cb
    have hnot_ball : w ∉ ball (0 : ℂ) (1 / 2) := fun hw ↦ hb_mem k ⟨w, hw, hweq⟩
    refine ⟨w, ?_, hweq⟩
    rw [mem_sphere_zero_iff_norm]
    rw [mem_closedBall_zero_iff] at hw_cb
    rw [mem_ball_zero_iff, not_lt] at hnot_ball
    exact le_antisymm hw_cb hnot_ball
  -- Step B: Choose `r₁ ∈ (0, 1 / 2)` so `closedBall 0 r₁` avoids the compact tail union `K_tail`.
  let K_tail : Set S := ⋃ k : Fin p, γ k '' Icc (b k) 1
  have hK_tail_cl : IsClosed K_tail :=
    isClosed_iUnion_of_finite fun k ↦ (isCompact_Icc.image (γ k).continuous).isClosed
  have hv_not_tail : v ∉ K_tail := by
    simp only [K_tail, mem_iUnion, mem_image, mem_Icc, not_exists, not_and]
    intro k t ht hteq
    exact (lt_of_lt_of_le (hb_pos k) ht.1).ne' (hγ_inj k (hteq.trans (hγ0 k).symm))
  have hopen_tail : IsOpen (ψ' ⁻¹' K_tailᶜ) := hK_tail_cl.isOpen_compl.preimage hψ'.continuous
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.isOpen_iff.mp hopen_tail 0 (by simpa [hψ'0] using hv_not_tail)
  let r₁ : ℝ := min (r₀ / 2) (1 / 4)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀_pos) (by norm_num)
  have hr₁_lt : r₁ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcb_r₁_disj : Disjoint (ψ' '' closedBall (0 : ℂ) r₁) K_tail := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    have hnorm : ‖z‖ < r₀ := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos))
    exact hr₀_sub (mem_ball_zero_iff.mpr hnorm) hmem
  -- Step C: For each `k`, let `a k` be the last time in `[0, b k]` inside `ψ' '' closedBall 0 r₁`.
  have hcb_r₁_cl : IsClosed (ψ' '' closedBall (0 : ℂ) r₁) :=
    ((isCompact_closedBall (0 : ℂ) r₁).image hψ'.continuous).isClosed
  let enterSet : Fin p → Set I := fun k ↦ Icc 0 (b k) ∩ (γ k) ⁻¹' (ψ' '' closedBall (0 : ℂ) r₁)
  have henter_closed : ∀ k, IsClosed (enterSet k) :=
    fun k ↦ isClosed_Icc.inter (hcb_r₁_cl.preimage (γ k).continuous)
  have henter_ne : ∀ k, (enterSet k).Nonempty := fun k ↦
    ⟨0, ⟨le_rfl, (b k).2.1⟩,
      mem_preimage.mpr (by rw [hγ0 k]; exact ⟨0, mem_closedBall_self hr₁_pos.le, hψ'0⟩)⟩
  let a : Fin p → I := fun k ↦ sSup (enterSet k)
  have ha_mem : ∀ k, a k ∈ enterSet k := fun k ↦
    (henter_closed k).csSup_mem (henter_ne k) (OrderTop.bddAbove _)
  have ha_pos : ∀ k, (0 : I) < a k := fun k ↦ by
    have hball_r₁_open : IsOpen (ψ' '' ball (0 : ℂ) r₁) := hψ'.isOpenMap _ isOpen_ball
    have hnhds : (γ k) ⁻¹' (ψ' '' ball (0 : ℂ) r₁) ∈ 𝓝 (0 : I) :=
      (hball_r₁_open.preimage (γ k).continuous).mem_nhds
        (mem_preimage.mpr (by rw [hγ0 k]; exact ⟨0, mem_ball_self hr₁_pos, hψ'0⟩))
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    let t₀ : I :=
      ⟨min (b k : ℝ) (min (ε / 2) 1),
        le_min (b k).2.1 (le_min (half_pos hε_pos).le zero_le_one),
      (min_le_right _ _).trans (min_le_right _ _)⟩
    have ht₀_pos : (0 : I) < t₀ := by
      change (0 : ℝ) < min (b k : ℝ) (min (ε / 2) 1)
      exact lt_min (hb_pos k) (lt_min (half_pos hε_pos) zero_lt_one)
    have ht₀_mem : t₀ ∈ enterSet k := by
      refine ⟨⟨t₀.2.1, show (t₀ : ℝ) ≤ (b k : ℝ) from min_le_left _ _⟩,
        image_mono ball_subset_closedBall (hε_sub ?_)⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(t₀ : ℝ) - 0| < ε
      rw [sub_zero, abs_of_nonneg t₀.2.1]
      exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε_pos)
    exact lt_of_lt_of_le ht₀_pos (le_csSup (OrderTop.bddAbove _) ht₀_mem)
  have ha_lt_b : ∀ k, a k < b k := fun k ↦ lt_of_le_of_ne (ha_mem k).1.2 (fun heq ↦ by
    obtain ⟨w₁, hw₁_cb, hw₁eq⟩ := (ha_mem k).2
    obtain ⟨w₂, hw₂_sph, hw₂eq⟩ := hb_sph k
    have hw : w₁ = w₂ := hψ'.injective (hw₁eq.trans ((heq ▸ hw₂eq).symm))
    have h1 : ‖w₁‖ ≤ r₁ := mem_closedBall_zero_iff.mp hw₁_cb
    have h2 : ‖w₁‖ = 1 / 2 := hw ▸ mem_sphere_zero_iff_norm.mp hw₂_sph
    linarith)
  have hgt_a_out : ∀ k (t : I), a k < t → t ≤ b k → γ k t ∉ ψ' '' closedBall (0 : ℂ) r₁ := by
    intro k t hgt hle hmem
    exact not_le_of_gt hgt (le_csSup (OrderTop.bddAbove _) ⟨⟨t.2.1, hle⟩, hmem⟩)
  have ha_sph : ∀ k, γ k (a k) ∈ ψ' '' sphere (0 : ℂ) r₁ := fun k ↦ by
    obtain ⟨w, hw_cb, hweq⟩ := (ha_mem k).2
    refine ⟨w, ?_, hweq⟩
    rw [mem_sphere_zero_iff_norm]
    have hle : ‖w‖ ≤ r₁ := mem_closedBall_zero_iff.mp hw_cb
    have hge : r₁ ≤ ‖w‖ := by
      by_contra hlt; push Not at hlt
      have hopen_b : IsOpen (ψ' '' ball (0 : ℂ) r₁) := hψ'.isOpenMap _ isOpen_ball
      have hnhds : (γ k) ⁻¹' (ψ' '' ball (0 : ℂ) r₁) ∈ 𝓝 (a k) :=
        (hopen_b.preimage (γ k).continuous).mem_nhds ⟨w, mem_ball_zero_iff.mpr hlt, hweq⟩
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      let t₀ : I := ⟨min (b k : ℝ) ((a k : ℝ) + ε / 2),
        le_min (b k).2.1 (by linarith [(a k).2.1]), (min_le_left _ _).trans (b k).2.2⟩
      have ha_lt_t₀ : a k < t₀ := by
        change (a k : ℝ) < min (b k : ℝ) ((a k : ℝ) + ε / 2)
        exact lt_min (ha_lt_b k) (by linarith)
      have ht₀_le : t₀ ≤ b k := show (t₀ : ℝ) ≤ (b k : ℝ) from min_le_left _ _
      have hdist : dist t₀ (a k) < ε := by
        rw [Subtype.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (show (a k : ℝ) ≤ (t₀ : ℝ) from ha_lt_t₀.le))]
        have : (t₀ : ℝ) ≤ (a k : ℝ) + ε / 2 := min_le_right _ _
        linarith
      exact hgt_a_out k t₀ ha_lt_t₀ ht₀_le (image_mono ball_subset_closedBall (hε_sub hdist))
    exact le_antisymm hle hge
  -- Step D: Lift `γ k` on `[0, b k]` via `Function.invFun ψ'` and define `α k`, `B`, `T`.
  have hmem_range_ab : ∀ k (t : I), t ≤ b k → γ k t ∈ range ψ' := fun k t hle ↦ by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · obtain ⟨w, -, hw⟩ := hb_sph k; exact ⟨w, hw⟩
    · obtain ⟨w, -, hw⟩ := hlt_b_ball k t hlt; exact ⟨w, hw⟩
  let lift : (k : Fin p) → Icc (0 : I) (b k) → ℂ := fun k t ↦ Function.invFun ψ' (γ k t.1)
  have hlift_spec : ∀ k (t : Icc (0 : I) (b k)), ψ' (lift k t) = γ k t.1 := fun k t ↦
    Function.invFun_eq (hmem_range_ab k t.1 t.2.2)
  have hlift_cont : ∀ k, Continuous (lift k) := fun k ↦
    hψ'.isInducing.continuous_iff.mpr (by
      have heq : ψ' ∘ lift k = fun t : Icc (0 : I) (b k) ↦ γ k t.1 := funext (hlift_spec k)
      rw [heq]; exact (γ k).continuous.comp continuous_subtype_val)
  let segMap : (k : Fin p) → C(I, Icc (0 : I) (b k)) := fun k ↦
    ⟨fun s ↦ ⟨⟨(1 - (s : ℝ)) * (a k : ℝ) + (s : ℝ) * (b k : ℝ),
        ⟨by have h1 : (0 : ℝ) ≤ (s : ℝ) := s.2.1; have h2 : (s : ℝ) ≤ 1 := s.2.2
            nlinarith [(a k).2.1, (b k).2.1],
         by have h1 : (0 : ℝ) ≤ (s : ℝ) := s.2.1; have h2 : (s : ℝ) ≤ 1 := s.2.2
            nlinarith [(a k).2.2, (b k).2.2]⟩⟩,
        ⟨by change (0 : ℝ) ≤ (1 - (s : ℝ)) * (a k : ℝ) + (s : ℝ) * (b k : ℝ)
            have h1 : (0 : ℝ) ≤ (s : ℝ) := s.2.1; have h2 : (s : ℝ) ≤ 1 := s.2.2
            nlinarith [(a k).2.1, (b k).2.1],
         by change (1 - (s : ℝ)) * (a k : ℝ) + (s : ℝ) * (b k : ℝ) ≤ (b k : ℝ)
            have h1 : (0 : ℝ) ≤ (s : ℝ) := s.2.1; have h2 : (s : ℝ) ≤ 1 := s.2.2
            have hab : (a k : ℝ) ≤ (b k : ℝ) := (ha_lt_b k).le
            nlinarith⟩⟩,
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).subtype_mk _ |>.subtype_mk _⟩
  let α : Fin p → C(I, ℂ) := fun k ↦
    ⟨fun s ↦ lift k (segMap k s), (hlift_cont k).comp (segMap k).continuous⟩
  have hα_ψ' : ∀ k s, ψ' (α k s) = γ k (segMap k s).1 := fun k s ↦ hlift_spec k (segMap k s)
  have hseg_val : ∀ k (s : I),
      ((segMap k s).1 : ℝ) = (1 - (s : ℝ)) * (a k : ℝ) + (s : ℝ) * (b k : ℝ) :=
    fun _ _ ↦ rfl
  have hseg_inj : ∀ k, Function.Injective (fun s : I ↦ (segMap k s).1) := fun k s₁ s₂ h ↦ by
    have hv' := congrArg Subtype.val h
    rw [hseg_val, hseg_val] at hv'
    have hab : (0 : ℝ) < (b k : ℝ) - (a k : ℝ) := sub_pos.mpr (ha_lt_b k)
    exact Subtype.ext (by nlinarith)
  have hseg_open : ∀ k {s : I},
      s ∈ Ioo (0 : I) 1 → a k < (segMap k s).1 ∧ (segMap k s).1 < b k := by
    intro k s hs
    have h0 : (0 : ℝ) < (s : ℝ) := hs.1; have h1 : (s : ℝ) < 1 := hs.2
    have hab : (a k : ℝ) < (b k : ℝ) := ha_lt_b k
    exact ⟨show (a k : ℝ) < _ by rw [hseg_val]; nlinarith,
      show _ < (b k : ℝ) by rw [hseg_val]; nlinarith⟩
  have hα_inj : ∀ k, Function.Injective (α k) := fun k s₁ s₂ h ↦
    hseg_inj k (hγ_inj k ((hα_ψ' k s₁).symm.trans (congrArg ψ' h |>.trans (hα_ψ' k s₂))))
  have hα_0 : ∀ k, α k 0 ∈ sphere (0 : ℂ) r₁ := fun k ↦ by
    have hseg0 : (segMap k 0).1 = a k := Subtype.ext (by rw [hseg_val]; simp)
    obtain ⟨w, hw_sph, hweq⟩ := ha_sph k
    have : α k 0 = w := hψ'.injective ((hα_ψ' k 0).trans ((congrArg (γ k) hseg0).trans hweq.symm))
    exact this ▸ hw_sph
  have hα_1 : ∀ k, α k 1 ∈ sphere (0 : ℂ) (1 / 2) := fun k ↦ by
    have hseg1 : (segMap k 1).1 = b k := Subtype.ext (by rw [hseg_val]; simp)
    obtain ⟨w, hw_sph, hweq⟩ := hb_sph k
    have : α k 1 = w := hψ'.injective ((hα_ψ' k 1).trans ((congrArg (γ k) hseg1).trans hweq.symm))
    exact this ▸ hw_sph
  have hα_open : ∀ k, ∀ s ∈ Ioo (0 : I) 1, α k s ∈ openAnnulus r₁ (1 / 2) := fun k s hs ↦ by
    obtain ⟨hgt, hlt⟩ := hseg_open k hs
    rw [mem_openAnnulus_iff]
    constructor
    · by_contra hle; push Not at hle
      exact hgt_a_out k (segMap k s).1 hgt hlt.le
        ⟨α k s, mem_closedBall_zero_iff.mpr hle, hα_ψ' k s⟩
    · obtain ⟨w, hw_ball, hweq⟩ := hlt_b_ball k (segMap k s).1 hlt
      have : α k s = w := hψ'.injective ((hα_ψ' k s).trans hweq.symm)
      exact this ▸ mem_ball_zero_iff.mp hw_ball
  have hα_disj : ∀ k l, k ≠ l → Disjoint (range (α k)) (range (α l)) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro _ ⟨s₁, rfl⟩ ⟨s₂, hs₂⟩
    have hseg_Ioo : (segMap k s₁).1 ∈ Ioo (0 : I) 1 := by
      have hab : (a k : ℝ) ≤ (b k : ℝ) := (ha_lt_b k).le
      have h1 : (a k : ℝ) ≤ ((segMap k s₁).1 : ℝ) := by
        rw [hseg_val]; nlinarith [s₁.2.1, s₁.2.2]
      have h2 : ((segMap k s₁).1 : ℝ) ≤ (b k : ℝ) := by
        rw [hseg_val]; nlinarith [s₁.2.1, s₁.2.2]
      exact ⟨lt_of_lt_of_le (ha_pos k) h1, lt_of_le_of_lt h2 (hb_lt1 k)⟩
    exact hγ_disj_open k l hkl _ hseg_Ioo _
      ((hα_ψ' k s₁).symm.trans ((congrArg ψ' hs₂.symm).trans (hα_ψ' l s₂)))
  -- Define `B` and `T` for `exists_jordanCurve_annulus_crossing_spanning`.
  let B : Set ℂ := sphere (0 : ℂ) r₁ ∪ ⋃ k : Fin p, lift k '' {t : Icc (0 : I) (b k) | t.1 ≤ a k}
  let T : Set ℂ := sphere (0 : ℂ) (1 / 2) ∪ (ψ' ⁻¹' K_tail ∩ closedBall (0 : ℂ) (1 / 2))
  have hB_comp : IsCompact B :=
    (isCompact_sphere (0 : ℂ) r₁).union
      (isCompact_iUnion fun k ↦ by
        have _ : CompactSpace (Icc (0 : I) (b k)) := isCompact_iff_compactSpace.mp isCompact_Icc
        exact (isCompact_univ.of_isClosed_subset
          (isClosed_le continuous_subtype_val continuous_const)
            (subset_univ _)).image (hlift_cont k))
  have hT_comp : IsCompact T :=
    (isCompact_sphere (0 : ℂ) (1 / 2)).union
      ((isCompact_closedBall (0 : ℂ) (1 / 2)).of_isClosed_subset
        ((hK_tail_cl.preimage hψ'.continuous).inter isClosed_closedBall) inter_subset_right)
  have hBT_disj : Disjoint B T := by
    rw [Set.disjoint_left]
    intro z hzB hzT
    rcases hzB with hzs | hzu
    · rcases hzT with hzs2 | ⟨hzK, _⟩
      · have h1 := mem_sphere_zero_iff_norm.mp hzs
        have h2 := mem_sphere_zero_iff_norm.mp hzs2
        linarith
      · exact Set.disjoint_left.mp hcb_r₁_disj
          ⟨z, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hzs).le, rfl⟩ hzK
    · simp only [mem_iUnion, mem_image, mem_ofPred_eq] at hzu
      obtain ⟨k, t, hta, rfl⟩ := hzu
      have ht_lt_b : t.1 < b k := lt_of_le_of_lt hta (ha_lt_b k)
      rcases hzT with hzs2 | ⟨hzK, _⟩
      · obtain ⟨w, hw_ball, hweq⟩ := hlt_b_ball k t.1 ht_lt_b
        have hw : lift k t = w := hψ'.injective ((hlift_spec k t).trans hweq.symm)
        have h1 : ‖lift k t‖ < 1 / 2 := hw ▸ mem_ball_zero_iff.mp hw_ball
        have h2 : ‖lift k t‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp hzs2
        linarith
      · change ψ' (lift k t) ∈ K_tail at hzK
        rw [hlift_spec k t] at hzK
        simp only [K_tail, mem_iUnion, mem_image, mem_Icc] at hzK
        obtain ⟨l, s, hs, hseq⟩ := hzK
        by_cases hkl : k = l
        · subst hkl
          have hts : t.1 = s := hγ_inj k hseq.symm
          have : b k ≤ t.1 := hts ▸ hs.1
          exact not_le_of_gt ht_lt_b this
        · by_cases ht0 : t.1 = 0
          · exact hv_not_tail (by
              rw [← hγ0 k, ← ht0, ← hseq]
              exact mem_iUnion.mpr ⟨l, s, hs, rfl⟩)
          · have ht_Ioo : t.1 ∈ Ioo (0 : I) 1 :=
              ⟨lt_of_le_of_ne t.1.2.1 (Ne.symm ht0), lt_trans ht_lt_b (hb_lt1 k)⟩
            exact hγ_disj_open k l hkl t.1 ht_Ioo s hseq.symm
  have hα_B : ∀ k, ∀ s ∈ Ioo (0 : I) 1, α k s ∉ B := by
    intro k s hs hmem
    obtain ⟨hgt, hlt⟩ := hseg_open k hs
    rcases hmem with hzs | hzu
    · exact (ne_of_gt (mem_openAnnulus_iff.mp (hα_open k s hs)).1) (mem_sphere_zero_iff_norm.mp hzs)
    · simp only [mem_iUnion, mem_image, mem_ofPred_eq] at hzu
      obtain ⟨l, t, hta, hteq⟩ := hzu
      have hS : γ k (segMap k s).1 = γ l t.1 :=
        (hα_ψ' k s).symm.trans ((congrArg ψ' hteq.symm).trans (hlift_spec l t))
      by_cases hkl : k = l
      · subst hkl
        have := hγ_inj k hS
        exact not_le_of_gt hgt (this ▸ hta)
      · exact hγ_disj_open k l hkl _ ⟨lt_trans (ha_pos k) hgt, lt_trans hlt (hb_lt1 k)⟩ t.1 hS
  have hα_T : ∀ k, ∀ s ∈ Ioo (0 : I) 1, α k s ∉ T := by
    intro k s hs hmem
    obtain ⟨hgt, hlt⟩ := hseg_open k hs
    rcases hmem with hzs | ⟨hzK, _⟩
    · exact (ne_of_lt (mem_openAnnulus_iff.mp (hα_open k s hs)).2) (mem_sphere_zero_iff_norm.mp hzs)
    · change ψ' (α k s) ∈ K_tail at hzK
      rw [hα_ψ' k s] at hzK
      simp only [K_tail, mem_iUnion, mem_image, mem_Icc] at hzK
      obtain ⟨l, t, ht, hteq⟩ := hzK
      by_cases hkl : k = l
      · subst hkl
        have := hγ_inj k hteq.symm
        exact not_le_of_gt hlt (this ▸ ht.1)
      · exact hγ_disj_open k l hkl _ ⟨lt_trans (ha_pos k) hgt, lt_trans hlt (hb_lt1 k)⟩ t hteq.symm
  -- Apply `exists_jordanCurve_annulus_crossing_spanning`!
  obtain ⟨Γ, hΓ_J, hΓ_open, hΓ_in, hΓ_disj, hΓ_cross⟩ :=
    exists_jordanCurve_annulus_crossing_spanning hr₁_pos hr₁_lt hB_comp hT_comp
      subset_union_left subset_union_left hBT_disj α hα_inj hα_0 hα_1 hα_open hα_disj hα_B hα_T
  have hΓ_ball : Γ ⊆ ball (0 : ℂ) (1 / 2) :=
    fun z hz ↦ mem_ball_zero_iff.mpr (mem_openAnnulus_iff.mp (hΓ_open hz)).2
  have hΓ_fill_ball : filledHull Γ ⊆ ball (0 : ℂ) (1 / 2) :=
    filledHull_subset_ball_of_sub hΓ_J (by norm_num) hΓ_ball
  let midS : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let mFun : Fin p → I := fun k ↦ (segMap k midS).1
  have hm_Ioo : ∀ k, mFun k ∈ Ioo (0 : I) 1 := fun k ↦ by
    have hm_mid : midS ∈ Ioo (0 : I) 1 :=
      ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    obtain ⟨hgt, hlt⟩ := hseg_open k hm_mid
    exact ⟨lt_trans (ha_pos k) hgt, lt_trans hlt (hb_lt1 k)⟩
  -- Each `γ k` crosses `ψ' '' Γ` only at `mFun k`.
  have hγ_cross : ∀ k, γ k (mFun k) ∈ ψ' '' Γ ∧
      (∀ t : I, t < mFun k → γ k t ∈ ψ' '' jordanInside Γ) ∧
      (∀ t : I, mFun k < t → γ k t ∉ ψ' '' filledHull Γ) := by
    intro k
    have hcross_ab : ∀ t : I, a k < t → t < b k → γ k t ∈ ψ' '' Γ → t = mFun k := by
      intro t hta htb ⟨z, hzΓ, hzeq⟩
      have hab : (0 : ℝ) < (b k : ℝ) - (a k : ℝ) := sub_pos.mpr (ha_lt_b k)
      have hta' : (a k : ℝ) ≤ (t : ℝ) := hta.le
      have htb' : (t : ℝ) ≤ (b k : ℝ) := htb.le
      let s : I := ⟨((t : ℝ) - (a k : ℝ)) / ((b k : ℝ) - (a k : ℝ)),
        div_nonneg (by linarith) hab.le, (div_le_one hab).mpr (by linarith)⟩
      have hseg_s : (segMap k s).1 = t := Subtype.ext (by
        rw [hseg_val]; dsimp [s]
        have hab_ne : (b k : ℝ) - (a k : ℝ) ≠ 0 := hab.ne'
        field_simp; ring)
      have hz_eq : z = α k s :=
        hψ'.injective (hzeq.trans ((congrArg (γ k) hseg_s).symm.trans (hα_ψ' k s).symm))
      have hmem_cross : z ∈ Γ ∩ ⋃ l, range (α l) :=
        ⟨hzΓ, mem_iUnion.mpr ⟨k, s, hz_eq.symm⟩⟩
      obtain ⟨l, hleq⟩ := hΓ_cross hmem_cross
      have hleq' : α l midS = z := hleq
      have hkl : l = k := by
        by_contra hne
        exact Set.disjoint_left.mp (hα_disj l k hne) ⟨midS, rfl⟩ ⟨s, hz_eq.symm.trans hleq'.symm⟩
      rw [hkl] at hleq'
      have hs_mid : s = midS := hα_inj k (hz_eq.symm.trans hleq'.symm)
      exact hseg_s.symm.trans (congrArg (fun u ↦ (segMap k u).1) hs_mid)
    have hdisj_lt : Disjoint (γ k '' Iio (mFun k)) (ψ' '' Γ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨z, hzΓ, hzeq⟩
      by_cases hta : t ≤ a k
      · have hz_eq : z = lift k ⟨t, ⟨t.2.1, hta.trans (ha_lt_b k).le⟩⟩ :=
          hψ'.injective (hzeq.trans (hlift_spec k ⟨t, ⟨t.2.1, hta.trans (ha_lt_b k).le⟩⟩).symm)
        have hzB : z ∈ B := Or.inr (mem_iUnion.mpr ⟨k, ⟨t, ⟨t.2.1, hta.trans (ha_lt_b k).le⟩⟩,
          hta, hz_eq.symm⟩)
        exact Set.disjoint_left.mp hΓ_disj hzΓ (Or.inl hzB)
      · push Not at hta
        have hm_lt_b : mFun k < b k := (hseg_open k ⟨show (0 : ℝ) < 1 / 2 by norm_num,
          show (1 / 2 : ℝ) < 1 by norm_num⟩).2
        exact ht.ne (congrArg Subtype.val (hcross_ab t hta (lt_trans ht hm_lt_b) ⟨z, hzΓ, hzeq⟩))
    have hdisj_gt : Disjoint (γ k '' Ioi (mFun k)) (ψ' '' Γ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨z, hzΓ, hzeq⟩
      by_cases htb : b k ≤ t
      · have hzT : z ∈ T := Or.inr ⟨by
          change ψ' z ∈ K_tail; rw [hzeq]
          exact mem_iUnion.mpr ⟨k, t, ⟨htb, t.2.2⟩, rfl⟩,
          ball_subset_closedBall (hΓ_ball hzΓ)⟩
        exact Set.disjoint_left.mp hΓ_disj hzΓ (Or.inr hzT)
      · push Not at htb
        have ha_lt_m : a k < mFun k := (hseg_open k ⟨show (0 : ℝ) < 1 / 2 by norm_num,
          show (1 / 2 : ℝ) < 1 by norm_num⟩).1
        exact ht.ne' (congrArg Subtype.val (hcross_ab t (lt_trans ha_lt_m ht) htb ⟨z, hzΓ, hzeq⟩))
    have hlt_in : ∀ t : I, t < mFun k → γ k t ∈ ψ' '' jordanInside Γ := by
      have hconn_Iio : IsConnected (Iio (mFun k)) := ⟨⟨0, (hm_Ioo k).1⟩, isPreconnected_Iio⟩
      have hconn : IsConnected (γ k '' Iio (mFun k)) :=
        hconn_Iio.image _ (γ k).continuous.continuousOn
      have hsub := subset_jordanInside_of_connected_disjoint hψ' hΓ_J hconn hdisj_lt
        (mem_image_of_mem (γ k) (hm_Ioo k).1)
        (by rw [hγ0 k]; exact ⟨0, hΓ_in (mem_closedBall_self hr₁_pos.le), hψ'0⟩)
      exact fun t ht ↦ hsub (mem_image_of_mem (γ k) ht)
    have hgt_out : ∀ t : I, mFun k < t → γ k t ∉ ψ' '' filledHull Γ := by
      have hconn_Ioi : IsConnected (Ioi (mFun k)) := ⟨⟨1, (hm_Ioo k).2⟩, isPreconnected_Ioi⟩
      have hconn : IsConnected (γ k '' Ioi (mFun k)) :=
        hconn_Ioi.image _ (γ k).continuous.continuousOn
      have h1_not : γ k 1 ∉ ψ' '' filledHull Γ := fun h ↦
        hγ1_out k (image_mono (hΓ_fill_ball.trans (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num)))) h)
      have hdisj := disjoint_filledHull_of_connected_disjoint hψ' hΓ_J hconn hdisj_gt
        (mem_image_of_mem (γ k) (hm_Ioo k).2) h1_not
      exact fun t ht ↦ Set.disjoint_left.mp hdisj (mem_image_of_mem (γ k) ht)
    refine ⟨?_, hlt_in, hgt_out⟩
    by_contra hnotΓ
    have hfull_disj : Disjoint (range (γ k)) (ψ' '' Γ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ hmem
      rcases lt_trichotomy t (mFun k) with hlt | rfl | hgt
      · exact Set.disjoint_left.mp hdisj_lt (mem_image_of_mem (γ k) hlt) hmem
      · exact hnotΓ hmem
      · exact Set.disjoint_left.mp hdisj_gt (mem_image_of_mem (γ k) hgt) hmem
    have hsub := subset_jordanInside_of_connected_disjoint hψ' hΓ_J
      (isConnected_range (γ k).continuous) hfull_disj (mem_range_self 0)
      (by rw [hγ0 k]; exact ⟨0, hΓ_in (mem_closedBall_self hr₁_pos.le), hψ'0⟩)
    exact hgt_out 1 (hm_Ioo k).2
      (image_mono (jordanInside_subset_filledHull Γ) (hsub (mem_range_self 1)))
  refine ⟨δ, hδ_pos, hδ_le1, Γ, fun e ↦ mFun (eEquiv.symm e),
    hΓ_J, hΓ_ball, hΓ_in (mem_closedBall_self hr₁_pos.le), hv_avoid, he_avoid, fun e ↦ ?_⟩
  have hγe : γ (eEquiv.symm e) = G.orientFrom v e.1 := by
    simp only [γ, Equiv.apply_symm_apply]
  have ⟨hcross_m, hlt_m, hgt_m⟩ := hγ_cross (eEquiv.symm e)
  rw [hγe] at hcross_m hlt_m hgt_m
  exact ⟨hm_Ioo (eEquiv.symm e), hcross_m, hlt_m, hgt_m⟩

end VertexCrossing

end TopologicalSpace
