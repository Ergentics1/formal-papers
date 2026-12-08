module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Crossing
public import PaperLib.Geometry.Projective.TopologicalLineArrangements.CrosscutSweep

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Topology.JordanCurve.Path

/-!
# Ordinary-Apex Triangles, Crosscut Rotations, and Jordan Triangles

This module develops the topological triangle infrastructure needed for the Csima–Sawyer bound
$6n \le 13 t_2$ on finite non-pencil crossing pseudoline arrangements in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$:

1. **Ordinary-apex triangles and global counting**: `IsApexTriangle`, `apexTriangleCount`,
   uniqueness of the base line for a given `(F, v)`, the local 4-quadrant bound around every
   ordinary vertex (via `TopologicalSpace.CrossesAt`), yielding
   $\sum_{L \in \mathcal{A}} a_2(L) \le 4 t_2(\mathcal{A})$ and
   $\sum_{L \in \mathcal{A}} t_2(L) = 2 t_2(\mathcal{A})$.
2. **Crosscut rotation**: `AntipodalCrosscutRealization.rotate` shifts the boundary cut angle
   modulo $\pi$ while preserving `curve`, `Γ`, and `eL`, allowing any chosen line to be placed at
   the minimum angle (`AntipodalCrosscutRealization.exists_cut_before`).
3. **Unified Jordan triangle lemma**: proves the topological bridge
   `isApexTriangle_of_jordanTriangle` pushing a planar Jordan curve forward under `R.Γ` to an
   ordinary-apex triangle, and constructs ordinary-apex triangles on the line at infinity at the
   start of a wiring-diagram sweep (`exists_apexTriangle_boundary_top`).

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete & Computational
  Geometry 9 (1993), 187–202, doi:10.1007/BF02189318.
- B. Grünbaum, *Arrangements and Spreads*, CBMS Regional Conference Series in Mathematics, vol. 10,
  American Mathematical Society, Providence, RI, 1972, Chapter 3, ISBN 978-0-8218-1659-2.
-/

public section

open Set Topology TauCeti LineArrangement
open scoped LinearAlgebra.Projectivization unitInterval

namespace PaperLib.LineArrangement

/-! ### 1. Ordinary-Apex Triangles and Global Counting -/

section ApexTriangleCounting

variable {X : Type*}

/-- The open complement of all lines in an arrangement `𝒜`. -/
def arrangementCompl (𝒜 : Set (Set X)) : Set X :=
  (⋃ L ∈ 𝒜, L)ᶜ

/-- Unfolding of `arrangementCompl`. -/
lemma arrangementCompl_def (𝒜 : Set (Set X)) :
    arrangementCompl 𝒜 = (⋃ L ∈ 𝒜, L)ᶜ := by rfl

/-- Membership in `arrangementCompl 𝒜`. -/
lemma mem_arrangementCompl_iff {𝒜 : Set (Set X)} {x : X} :
    x ∈ arrangementCompl 𝒜 ↔ ∀ L ∈ 𝒜, x ∉ L := by
  simp [arrangementCompl]

/-- The complement of the empty arrangement is the whole space. -/
@[simp]
lemma arrangementCompl_empty : arrangementCompl (∅ : Set (Set X)) = Set.univ := by
  simp [arrangementCompl]

/-- A connected component `F` of `arrangementCompl 𝒜` is an *ordinary-apex triangle* with ordinary
apex `v` and base line `L ∈ 𝒜` when `v ∉ L` lies in `closure F`, `frontier F` is contained in `L`
together with the two lines of `𝒜` through `v`, and `frontier F ∩ L` contains two distinct points
outside both lines through `v`. -/
def IsApexTriangle [TopologicalSpace X] (𝒜 : Set (Set X)) (F : Set X) (v : X) (L : Set X) : Prop :=
  L ∈ 𝒜 ∧ v ∈ vertices 𝒜 ∧ multiplicity 𝒜 v = 2 ∧ v ∉ L ∧
    (∃ x ∈ arrangementCompl 𝒜, F = connectedComponentIn (arrangementCompl 𝒜) x) ∧
    v ∈ closure F ∧
    frontier F ⊆ L ∪ (⋃ M ∈ {M ∈ 𝒜 | v ∈ M}, M) ∧
    ∃ q₁ q₂ : X, q₁ ∈ frontier F ∩ L ∧ q₂ ∈ frontier F ∩ L ∧ q₁ ≠ q₂ ∧
      ∀ M ∈ 𝒜, v ∈ M → q₁ ∉ M ∧ q₂ ∉ M

/-- The set of connected components of `arrangementCompl 𝒜` that are ordinary-apex triangles with
base line `L`. -/
def apexTrianglesOn [TopologicalSpace X] (𝒜 : Set (Set X)) (L : Set X) : Set (Set X) :=
  {F | ∃ v, IsApexTriangle 𝒜 F v L}

/-- The number `a₂(L)` of ordinary-apex triangles with base line `L`. -/
noncomputable def apexTriangleCount [TopologicalSpace X] (𝒜 : Set (Set X)) (L : Set X) : ℕ :=
  (apexTrianglesOn 𝒜 L).ncard

/-- The set of ordinary vertices of `𝒜` lying on `L`. -/
def ordinaryVerticesOn (𝒜 : Set (Set X)) (L : Set X) : Set X :=
  {v ∈ vertices 𝒜 | multiplicity 𝒜 v = 2 ∧ v ∈ L}

/-- The number `t₂(L)` of ordinary vertices of `𝒜` lying on `L`. -/
noncomputable def ordinaryCountOn (𝒜 : Set (Set X)) (L : Set X) : ℕ :=
  (ordinaryVerticesOn 𝒜 L).ncard

/-- Membership characterization for `apexTrianglesOn`. -/
lemma mem_apexTrianglesOn_iff [TopologicalSpace X] {𝒜 : Set (Set X)} {L F : Set X} :
    F ∈ apexTrianglesOn 𝒜 L ↔ ∃ v, IsApexTriangle 𝒜 F v L := by rfl

/-- Unfolding lemma for `apexTriangleCount`. -/
lemma apexTriangleCount_def [TopologicalSpace X] (𝒜 : Set (Set X)) (L : Set X) :
    apexTriangleCount 𝒜 L = (apexTrianglesOn 𝒜 L).ncard := by rfl

/-- Membership characterization for `ordinaryVerticesOn`. -/
lemma mem_ordinaryVerticesOn_iff {𝒜 : Set (Set X)} {L : Set X} {v : X} :
    v ∈ ordinaryVerticesOn 𝒜 L ↔ v ∈ vertices 𝒜 ∧ multiplicity 𝒜 v = 2 ∧ v ∈ L := by rfl

/-- Unfolding lemma for `ordinaryCountOn`. -/
lemma ordinaryCountOn_def (𝒜 : Set (Set X)) (L : Set X) :
    ordinaryCountOn 𝒜 L = (ordinaryVerticesOn 𝒜 L).ncard := by rfl

/-- A given component `F` and ordinary apex `v` determine the base line `L` uniquely. -/
theorem IsApexTriangle.unique_base [TopologicalSpace X] {𝒜 : Set (Set X)}
    (harr : IsLineArrangement 𝒜) {F : Set X} {v : X} {L₁ L₂ : Set X}
    (h₁ : IsApexTriangle 𝒜 F v L₁) (h₂ : IsApexTriangle 𝒜 F v L₂) : L₁ = L₂ := by
  by_contra hne
  obtain ⟨hL₁, -, -, -, -, -, -, q₁, q₂, ⟨hq₁F, hq₁L₁⟩, ⟨hq₂F, hq₂L₁⟩, hqne, hqmiss⟩ := h₁
  obtain ⟨hL₂, -, -, -, -, -, hfr₂, -⟩ := h₂
  have hq₁L₂ : q₁ ∈ L₂ := by
    rcases hfr₂ hq₁F with h | h
    · exact h
    · obtain ⟨M, ⟨hM, hvM⟩, hq₁M⟩ := mem_iUnion₂.mp h
      exact False.elim ((hqmiss M hM hvM).1 hq₁M)
  have hq₂L₂ : q₂ ∈ L₂ := by
    rcases hfr₂ hq₂F with h | h
    · exact h
    · obtain ⟨M, ⟨hM, hvM⟩, hq₂M⟩ := mem_iUnion₂.mp h
      exact False.elim ((hqmiss M hM hvM).2 hq₂M)
  obtain ⟨p, -, hpuniq⟩ := (isLineArrangement_iff.mp harr) L₁ hL₁ L₂ hL₂ hne
  exact hqne ((hpuniq q₁ ⟨hq₁L₁, hq₁L₂⟩).trans (hpuniq q₂ ⟨hq₂L₁, hq₂L₂⟩).symm)

private def touchingComps [TopologicalSpace X] (𝒜 : Set (Set X)) (v : X) : Set (Set X) :=
  {F | (∃ x ∈ arrangementCompl 𝒜, F = connectedComponentIn (arrangementCompl 𝒜) x) ∧
    v ∈ closure F}

private lemma touchingComps_finite_and_ncard_le_four [TopologicalSpace X] [T2Space X]
    {𝒜 : Set (Set X)} (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    {v : X} (_hv : v ∈ vertices 𝒜) (hmult : multiplicity 𝒜 v = 2) :
    (touchingComps 𝒜 v).Finite ∧ (touchingComps 𝒜 v).ncard ≤ 4 := by
  classical
  have hinc_card : ({M ∈ 𝒜 | v ∈ M}).ncard = 2 := by rwa [← multiplicity_def]
  obtain ⟨M₁, M₂, hMne, hMset⟩ := Set.ncard_eq_two.mp hinc_card
  have hM₁_mem : M₁ ∈ {M ∈ 𝒜 | v ∈ M} := by rw [hMset]; simp
  have hM₂_mem : M₂ ∈ {M ∈ 𝒜 | v ∈ M} := by rw [hMset]; simp
  have hcr : TopologicalSpace.CrossesAt M₁ M₂ v :=
    hcross.crossesAt hM₁_mem.1 hM₂_mem.1 hMne hM₁_mem.2 hM₂_mem.2
  obtain ⟨U, hU, hvU, φ, hφ0, hφ1, hφ2⟩ := TopologicalSpace.crossesAt_iff.mp hcr
  have hclosed_M : ∀ M ∈ 𝒜, IsClosed M := fun M hM ↦
    (hcross.isTopologicalLineArrangement.isPseudoline hM).isCompact.isClosed
  let K : Set X := ⋃ M ∈ (𝒜 \ {M₁, M₂}), M
  have hK_closed : IsClosed K :=
    hfin.sdiff.isClosed_biUnion fun M hM ↦ hclosed_M M hM.1
  have hv_notK : v ∉ K := by
    intro hvK
    obtain ⟨M, ⟨hM, hMnot⟩, hvM⟩ := mem_iUnion₂.mp hvK
    have hMin : M ∈ ({M ∈ 𝒜 | v ∈ M}) := ⟨hM, hvM⟩
    rw [hMset] at hMin
    exact hMnot hMin
  have hUK_open : IsOpen (U \ K) := hU.sdiff hK_closed
  let S : Set (Fin 2 → ℝ) := φ '' {q : ↥U | q.1 ∈ U \ K}
  have hS_open : IsOpen S := by
    rw [φ.isOpen_image]
    exact hUK_open.preimage continuous_subtype_val
  have h0S : (0 : Fin 2 → ℝ) ∈ S :=
    ⟨⟨v, hvU⟩, ⟨hvU, hv_notK⟩, hφ0⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hS_open 0 h0S
  let Q : Bool × Bool → Set (Fin 2 → ℝ) := fun b ↦
    {u | u ∈ Metric.ball (0 : Fin 2 → ℝ) r ∧
      (if b.1 then 0 < u 0 else u 0 < 0) ∧
      (if b.2 then 0 < u 1 else u 1 < 0)}
  have hQ_ne : ∀ b : Bool × Bool, (Q b).Nonempty := fun ⟨b₀, b₁⟩ ↦ by
    refine ⟨![if b₀ then r / 2 else -(r / 2), if b₁ then r / 2 else -(r / 2)], ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hr_pos, Fin.forall_fin_two]
      cases b₀ <;> cases b₁ <;> simp [abs_of_pos hr_pos] <;> linarith
    · cases b₀ <;> simp [half_pos hr_pos]
    · cases b₁ <;> simp [half_pos hr_pos]
  have hQ_conv : ∀ b : Bool × Bool, Convex ℝ (Q b) := fun ⟨b₀, b₁⟩ ↦ by
    intro u hu v' hv' a c ha hc hac
    refine ⟨(convex_ball (0 : Fin 2 → ℝ) r) hu.1 hv'.1 ha hc hac, ?_, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hc1 : c = 1 := by linarith
        cases b₀ <;> simpa [hc1] using hv'.2.1
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · have ha1 : a = 1 := by linarith
          cases b₀ <;> simpa [ha1] using hu.2.1
        · cases b₀
          · simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : u 0 < 0 := by simpa using hu.2.1
            have h2 : v' 0 < 0 := by simpa using hv'.2.1
            nlinarith
          · simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : 0 < u 0 := by simpa using hu.2.1
            have h2 : 0 < v' 0 := by simpa using hv'.2.1
            nlinarith
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hc1 : c = 1 := by linarith
        cases b₁ <;> simpa [hc1] using hv'.2.2
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · have ha1 : a = 1 := by linarith
          cases b₁ <;> simpa [ha1] using hu.2.2
        · cases b₁
          · simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : u 1 < 0 := by simpa using hu.2.2
            have h2 : v' 1 < 0 := by simpa using hv'.2.2
            nlinarith
          · simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : 0 < u 1 := by simpa using hu.2.2
            have h2 : 0 < v' 1 := by simpa using hv'.2.2
            nlinarith
  let W : Bool × Bool → Set X := fun b ↦ Subtype.val '' (φ.symm '' Q b)
  have hW_sub : ∀ b, W b ⊆ arrangementCompl 𝒜 := by
    intro b x hx
    obtain ⟨q, ⟨u, huQ, rfl⟩, rfl⟩ := hx
    rw [mem_arrangementCompl_iff]
    intro M hM hqM
    by_cases hM12 : M = M₁ ∨ M = M₂
    · rcases hM12 with rfl | rfl
      · have h0 := (hφ1 (φ.symm u)).mp hqM
        rw [φ.apply_symm_apply] at h0
        cases hb : b.2 <;> simp [Q, hb, h0] at huQ
      · have h0 := (hφ2 (φ.symm u)).mp hqM
        rw [φ.apply_symm_apply] at h0
        cases hb : b.1 <;> simp [Q, hb, h0] at huQ
    · have huS : u ∈ S := hball huQ.1
      obtain ⟨q', hq'UK, hq'u⟩ := huS
      have hqq' : φ.symm u = q' := by rw [← hq'u, φ.symm_apply_apply]
      rw [hqq'] at hqM
      refine hq'UK.2 (mem_iUnion₂.mpr ⟨M, ⟨hM, ?_⟩, hqM⟩)
      simp only [mem_insert_iff, mem_singleton_iff]
      exact hM12
  have hW_conn : ∀ b, IsConnected (W b) := fun b ↦
    (((hQ_conv b).isPathConnected (hQ_ne b)).isConnected.image _
      φ.symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn
  let rep : Bool × Bool → X := fun b ↦ (hW_conn b).nonempty.choose
  have hrep_mem : ∀ b, rep b ∈ W b := fun b ↦ (hW_conn b).nonempty.choose_spec
  let compOf : Bool × Bool → Set X := fun b ↦ connectedComponentIn (arrangementCompl 𝒜) (rep b)
  have hsub : touchingComps 𝒜 v ⊆ Set.range compOf := by
    intro F ⟨⟨x, hxC, hF⟩, hvcl⟩
    let V : Set X := Subtype.val '' (φ.symm '' Metric.ball (0 : Fin 2 → ℝ) r)
    have hV_open : IsOpen V := by
      have hpre : IsOpen (φ.symm '' Metric.ball (0 : Fin 2 → ℝ) r) := by
        rw [φ.symm.isOpen_image]; exact Metric.isOpen_ball
      exact hU.isOpenMap_subtype_val _ hpre
    have hvV : v ∈ V :=
      ⟨⟨v, hvU⟩, ⟨0, Metric.mem_ball_self hr_pos, by rw [← hφ0, φ.symm_apply_apply]⟩, rfl⟩
    obtain ⟨y, hyV, hyF⟩ := mem_closure_iff.mp hvcl V hV_open hvV
    have hyF' : y ∈ connectedComponentIn (arrangementCompl 𝒜) x := hF ▸ hyF
    have hyC : y ∈ arrangementCompl 𝒜 := connectedComponentIn_subset _ _ hyF'
    obtain ⟨q, ⟨u, huBall, rfl⟩, hyq⟩ := hyV
    have hu0 : u 0 ≠ 0 := fun h0 ↦ by
      have hqM2 : (φ.symm u).1 ∈ M₂ :=
        (hφ2 (φ.symm u)).mpr (by rw [φ.apply_symm_apply]; exact h0)
      exact (mem_arrangementCompl_iff.mp hyC) M₂ hM₂_mem.1 (hyq ▸ hqM2)
    have hu1 : u 1 ≠ 0 := fun h1 ↦ by
      have hqM1 : (φ.symm u).1 ∈ M₁ :=
        (hφ1 (φ.symm u)).mpr (by rw [φ.apply_symm_apply]; exact h1)
      exact (mem_arrangementCompl_iff.mp hyC) M₁ hM₁_mem.1 (hyq ▸ hqM1)
    let b : Bool × Bool := (decide (0 < u 0), decide (0 < u 1))
    have huQ : u ∈ Q b := by
      refine ⟨huBall, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hu0 with h | h
        · simp [b, not_lt.mpr h.le, h]
        · simp [b, h]
      · rcases lt_or_gt_of_ne hu1 with h | h
        · simp [b, not_lt.mpr h.le, h]
        · simp [b, h]
    have hyW : y ∈ W b := ⟨φ.symm u, ⟨u, huQ, rfl⟩, hyq⟩
    have hy_in_comp : y ∈ compOf b :=
      (hW_conn b).isPreconnected.subset_connectedComponentIn (hrep_mem b) (hW_sub b) hyW
    refine ⟨b, ?_⟩
    rw [hF]
    have h1 : connectedComponentIn (arrangementCompl 𝒜) x =
        connectedComponentIn (arrangementCompl 𝒜) y :=
      connectedComponentIn_eq hyF'
    have h2 : compOf b = connectedComponentIn (arrangementCompl 𝒜) y :=
      connectedComponentIn_eq hy_in_comp
    exact h2.trans h1.symm
  have hfin_range : (Set.range compOf).Finite := Set.finite_range compOf
  refine ⟨hfin_range.subset hsub, (Set.ncard_le_ncard hsub hfin_range).trans ?_⟩
  have hr_eq : Set.range compOf = ↑(Finset.univ.image compOf) := by ext F; simp
  rw [hr_eq, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by decide)

/-- Every line `L` has finitely many ordinary-apex triangles. -/
theorem finite_apexTrianglesOn [TopologicalSpace X] [T2Space X] {𝒜 : Set (Set X)} (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜) (L : Set X) :
    (apexTrianglesOn 𝒜 L).Finite := by
  have hline : IsLineArrangement 𝒜 := hcross.isLineArrangement
  have hsub : apexTrianglesOn 𝒜 L ⊆
      ⋃ v ∈ verticesOfMultiplicity 𝒜 2, touchingComps 𝒜 v := fun F ⟨v, hFv⟩ ↦
    mem_iUnion₂.mpr ⟨v, mem_verticesOfMultiplicity_iff.mpr ⟨hFv.2.1, hFv.2.2.1⟩,
      ⟨hFv.2.2.2.2.1, hFv.2.2.2.2.2.1⟩⟩
  have hVfin : (verticesOfMultiplicity 𝒜 2).Finite :=
    (finite_vertices hfin hline).subset (verticesOfMultiplicity_subset_vertices 𝒜 2)
  exact (hVfin.biUnion fun v hv ↦
    (touchingComps_finite_and_ncard_le_four hfin hcross
      (mem_verticesOfMultiplicity_iff.mp hv).1
      (mem_verticesOfMultiplicity_iff.mp hv).2).1).subset hsub

/-- **Global apex-triangle bound**: $\sum_{L \in \mathcal{A}} a_2(L) \le 4 t_2(\mathcal{A})$
for any finite crossing pseudoline arrangement on a $T_2$ space. -/
theorem sum_apexTriangleCount_le_four_mul_t2 [TopologicalSpace X] [T2Space X]
    {𝒜 : Set (Set X)} (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜) :
    ∑ L ∈ hfin.toFinset, apexTriangleCount 𝒜 L ≤ 4 * pointCountOfMultiplicity 𝒜 2 := by
  classical
  have hline : IsLineArrangement 𝒜 := hcross.isLineArrangement
  have hVfin : (verticesOfMultiplicity 𝒜 2).Finite :=
    (finite_vertices hfin hline).subset (verticesOfMultiplicity_subset_vertices 𝒜 2)
  let V2 : Finset X := hVfin.toFinset
  have hV2_card : V2.card = pointCountOfMultiplicity 𝒜 2 := by
    rw [pointCountOfMultiplicity_def, ← Set.ncard_coe_finset V2]
    congr 1; ext x; simp [V2]
  let AFin : Set X → Finset (Set X) := fun L ↦ (finite_apexTrianglesOn hfin hcross L).toFinset
  have hAFin_card : ∀ L, (AFin L).card = apexTriangleCount 𝒜 L := fun L ↦ by
    rw [apexTriangleCount, ← Set.ncard_coe_finset (AFin L)]
    congr 1; ext F; simp [AFin]
  let TFin : X → Finset (Set X) := fun v ↦
    if hv : v ∈ verticesOfMultiplicity 𝒜 2 then
      (touchingComps_finite_and_ncard_le_four hfin hcross
        (mem_verticesOfMultiplicity_iff.mp hv).1
        (mem_verticesOfMultiplicity_iff.mp hv).2).1.toFinset
    else ∅
  have hTFin_le : ∀ v ∈ V2, (TFin v).card ≤ 4 := fun v hv ↦ by
    have hv' : v ∈ verticesOfMultiplicity 𝒜 2 := hVfin.mem_toFinset.mp hv
    simp only [TFin, hv', ↓reduceDIte]
    have h4 := (touchingComps_finite_and_ncard_le_four hfin hcross
      (mem_verticesOfMultiplicity_iff.mp hv').1
      (mem_verticesOfMultiplicity_iff.mp hv').2).2
    have hcard_eq : ((touchingComps_finite_and_ncard_le_four hfin hcross
      (mem_verticesOfMultiplicity_iff.mp hv').1
      (mem_verticesOfMultiplicity_iff.mp hv').2).1.toFinset).card = (touchingComps 𝒜 v).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    omega
  let LHS : Finset (Set X × Set X) := hfin.toFinset.sigma AFin |>.map
    ⟨fun p ↦ (p.1, p.2), fun _ _ h ↦ Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)⟩
  let RHS : Finset (Option X × Set X) := V2.sigma TFin |>.map
    ⟨fun p ↦ (some p.1, p.2), fun _ _ h ↦
      Sigma.ext (Option.some.inj (Prod.mk.inj h).1) (heq_of_eq (Prod.mk.inj h).2)⟩
  have hLHS_card : LHS.card = ∑ L ∈ hfin.toFinset, apexTriangleCount 𝒜 L := by
    simp [LHS, Finset.card_sigma, hAFin_card]
  have hRHS_card : RHS.card ≤ 4 * pointCountOfMultiplicity 𝒜 2 := by
    rw [← hV2_card]
    simp only [RHS, Finset.card_map, Finset.card_sigma]
    calc ∑ v ∈ V2, (TFin v).card
        ≤ ∑ _v ∈ V2, 4 := Finset.sum_le_sum hTFin_le
      _ = V2.card * 4 := by simp
      _ = 4 * V2.card := mul_comm _ _
  let f : Set X × Set X → Option X × Set X := fun p ↦
    if h : ∃ v, IsApexTriangle 𝒜 p.2 v p.1 then (some h.choose, p.2) else (none, p.2)
  have hf_maps : ∀ p ∈ LHS, f p ∈ RHS := by
    intro p hp
    simp only [LHS, Finset.mem_map, Finset.mem_sigma] at hp
    obtain ⟨⟨L, F⟩, ⟨_, hF⟩, rfl⟩ := hp
    have hF' : ∃ v, IsApexTriangle 𝒜 F v L := (Set.Finite.mem_toFinset _).mp hF
    have hv_spec : IsApexTriangle 𝒜 F hF'.choose L := hF'.choose_spec
    have hf_eq : f (L, F) = (some hF'.choose, F) := by simp [f, hF']
    change f (L, F) ∈ RHS
    rw [hf_eq]
    simp only [RHS, Finset.mem_map, Finset.mem_sigma]
    have hv2 : hF'.choose ∈ verticesOfMultiplicity 𝒜 2 :=
      mem_verticesOfMultiplicity_iff.mpr ⟨hv_spec.2.1, hv_spec.2.2.1⟩
    refine ⟨⟨hF'.choose, F⟩, ⟨hVfin.mem_toFinset.mpr hv2, ?_⟩, rfl⟩
    simp only [TFin, hv2, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact ⟨hv_spec.2.2.2.2.1, hv_spec.2.2.2.2.2.1⟩
  have hf_inj : Set.InjOn f ↑LHS := by
    intro p₁ hp₁ p₂ hp₂ hfeq
    simp only [Finset.mem_coe, LHS, Finset.mem_map, Finset.mem_sigma] at hp₁ hp₂
    obtain ⟨⟨L₁, F₁⟩, ⟨_, hF₁⟩, rfl⟩ := hp₁
    obtain ⟨⟨L₂, F₂⟩, ⟨_, hF₂⟩, rfl⟩ := hp₂
    have h1 : ∃ v, IsApexTriangle 𝒜 F₁ v L₁ := (Set.Finite.mem_toFinset _).mp hF₁
    have h2 : ∃ v, IsApexTriangle 𝒜 F₂ v L₂ := (Set.Finite.mem_toFinset _).mp hF₂
    change f (L₁, F₁) = f (L₂, F₂) at hfeq
    simp only [f, h1, h2, ↓reduceDIte, Prod.mk.injEq, Option.some.injEq] at hfeq
    obtain ⟨hv_eq, hF_eq⟩ := hfeq
    subst hF_eq
    have h1' : IsApexTriangle 𝒜 F₁ h1.choose L₁ := h1.choose_spec
    have h2' : IsApexTriangle 𝒜 F₁ h1.choose L₂ := hv_eq ▸ h2.choose_spec
    exact Prod.ext (h1'.unique_base hline h2') rfl
  rw [← hLHS_card]
  exact (Finset.card_le_card_of_injOn f hf_maps hf_inj).trans hRHS_card

/-- Double-counting ordinary vertices across lines:
$\sum_{L \in \mathcal{A}} t_2(L) = 2 t_2(\mathcal{A})$. -/
theorem sum_ordinaryCountOn_eq_two_mul_t2
    {𝒜 : Set (Set X)} (hfin : 𝒜.Finite) (harr : IsLineArrangement 𝒜) :
    ∑ L ∈ hfin.toFinset, ordinaryCountOn 𝒜 L = 2 * pointCountOfMultiplicity 𝒜 2 := by
  classical
  have hVfin : (verticesOfMultiplicity 𝒜 2).Finite :=
    (finite_vertices hfin harr).subset (verticesOfMultiplicity_subset_vertices 𝒜 2)
  let V2 : Finset X := hVfin.toFinset
  have hV2_card : V2.card = pointCountOfMultiplicity 𝒜 2 := by
    rw [pointCountOfMultiplicity_def, ← Set.ncard_coe_finset V2]
    congr 1; ext x; simp [V2]
  have hord_eq : ∀ L ∈ hfin.toFinset,
      ordinaryCountOn 𝒜 L = (V2.filter fun v ↦ v ∈ L).card := fun L _ ↦ by
    rw [ordinaryCountOn, ← Set.ncard_coe_finset]
    congr 1; ext v
    simp only [Finset.mem_coe, Finset.mem_filter, V2, Set.Finite.mem_toFinset,
      mem_verticesOfMultiplicity_iff, ordinaryVerticesOn, mem_ofPred_eq, and_assoc]
  rw [Finset.sum_congr rfl hord_eq]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ v ∈ V2, (∑ L ∈ hfin.toFinset, if v ∈ L then 1 else 0) = 2 := fun v hv ↦ by
    have hv' := mem_verticesOfMultiplicity_iff.mp (hVfin.mem_toFinset.mp hv)
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    have hset : (↑(hfin.toFinset.filter fun L ↦ v ∈ L) : Set (Set X)) = {L ∈ 𝒜 | v ∈ L} := by
      ext L; simp
    rw [hset, ← multiplicity_def, hv'.2]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm, hV2_card]

end ApexTriangleCounting

/-! ### 2. Rotation of Antipodal Crosscut Realizations -/

section CrosscutRotation

private lemma circle_exp_sub_add_pi (φ θ : ℝ) :
    Circle.exp φ * Circle.exp (θ - φ + Real.pi) = -Circle.exp θ := by
  rw [← Circle.exp_add, show φ + (θ - φ + Real.pi) = θ + Real.pi by ring,
    Circle.exp_add]
  have hpi : Circle.exp Real.pi = (-1 : Circle) := Subtype.ext Complex.exp_pi_mul_I
  rw [hpi, mul_neg_one]

private lemma circle_exp_sub (φ θ : ℝ) :
    Circle.exp φ * Circle.exp (θ - φ) = Circle.exp θ := by
  rw [← Circle.exp_add, show φ + (θ - φ) = θ by ring]

/-- Rotate an `AntipodalCrosscutRealization` by angle `φ ∈ [0, π)` avoiding all boundary angles
`R.C.angle i`, keeping `curve`, `Φ`, and `eL` unchanged. -/
noncomputable def AntipodalCrosscutRealization.rotate
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (φ : ℝ) (hφ : φ ∈ Ico 0 Real.pi)
    (havoid : ∀ i : Fin n, R.C.angle i ≠ φ) :
    AntipodalCrosscutRealization L₀ hL₀ n := by
  let param' : Circle ≃ₜ ↥R.C.curve := (Homeomorph.mulLeft (Circle.exp φ)).trans R.C.param
  let angle' : Fin n → ℝ := fun i ↦
    if φ < R.C.angle i then R.C.angle i - φ else R.C.angle i - φ + Real.pi
  have hangle'_mem : ∀ i : Fin n, angle' i ∈ Ioo 0 Real.pi := fun i ↦ by
    have hi := R.C.angle_mem i
    have hne := havoid i
    dsimp only [angle']
    split_ifs with hlt
    · exact ⟨by linarith, by linarith [hφ.1, hi.2]⟩
    · have hgt : R.C.angle i < φ := lt_of_le_of_ne (not_lt.mp hlt) hne
      exact ⟨by linarith [hφ.2, hi.1], by linarith⟩
  have hstart : ∀ i : Fin n,
      (param' (Circle.exp (angle' i)) : ℂ) =
        if φ < R.C.angle i then (R.C.param (Circle.exp (R.C.angle i)) : ℂ)
        else (R.C.param (-Circle.exp (R.C.angle i)) : ℂ) := fun i ↦ by
    change (R.C.param (Circle.exp φ * Circle.exp (angle' i)) : ℂ) = _
    dsimp only [angle']
    split_ifs with hlt
    · rw [circle_exp_sub]
    · rw [circle_exp_sub_add_pi]
  have hend : ∀ i : Fin n,
      (param' (-Circle.exp (angle' i)) : ℂ) =
        if φ < R.C.angle i then (R.C.param (-Circle.exp (R.C.angle i)) : ℂ)
        else (R.C.param (Circle.exp (R.C.angle i)) : ℂ) := fun i ↦ by
    change (R.C.param (Circle.exp φ * -Circle.exp (angle' i)) : ℂ) = _
    rw [mul_neg]
    dsimp only [angle']
    split_ifs with hlt
    · rw [circle_exp_sub]
    · rw [circle_exp_sub_add_pi, neg_neg]
  let arc' : (i : Fin n) →
      Path (param' (Circle.exp (angle' i)) : ℂ) (param' (-Circle.exp (angle' i)) : ℂ) := fun i ↦
    if hlt : φ < R.C.angle i then
      (R.C.arc i).cast (by rw [hstart i]; simp [hlt]) (by rw [hend i]; simp [hlt])
    else
      (R.C.arc i).symm.cast (by rw [hstart i]; simp [hlt]) (by rw [hend i]; simp [hlt])
  have harc'_img : ∀ i : Fin n, arc' i '' Ioo (0 : I) 1 = R.C.arc i '' Ioo (0 : I) 1 := fun i ↦ by
    dsimp only [arc']
    split_ifs with hlt
    · rfl
    · ext z
      simp only [Path.cast_coe, mem_image, mem_Ioo, Path.symm_apply]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨unitInterval.symm t,
          ⟨Subtype.mk_lt_mk.mpr (by change 0 < 1 - (t : ℝ); linarith [Subtype.mk_lt_mk.mp ht1]),
           Subtype.mk_lt_mk.mpr (by change 1 - (t : ℝ) < 1; linarith [Subtype.mk_lt_mk.mp ht0])⟩,
          rfl⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨unitInterval.symm t,
          ⟨Subtype.mk_lt_mk.mpr (by change 0 < 1 - (t : ℝ); linarith [Subtype.mk_lt_mk.mp ht1]),
           Subtype.mk_lt_mk.mpr (by change 1 - (t : ℝ) < 1; linarith [Subtype.mk_lt_mk.mp ht0])⟩,
          ?_⟩
        exact congrArg (R.C.arc i) (unitInterval.symm_symm t)
  have hangle'_eq_iff : ∀ i j : Fin n,
      angle' i = angle' j ↔ R.C.angle i = R.C.angle j := fun i j ↦ by
    have hi := R.C.angle_mem i
    have hj := R.C.angle_mem j
    dsimp only [angle']
    split_ifs with h₁ h₂ h₂
    · constructor <;> intro h <;> linarith
    · have h₂' : R.C.angle j ≤ φ := not_lt.mp h₂
      constructor <;> intro h <;> linarith [hi.1, hi.2, hj.1, hj.2]
    · have h₁' : R.C.angle i ≤ φ := not_lt.mp h₁
      constructor <;> intro h <;> linarith [hi.1, hi.2, hj.1, hj.2]
    · constructor <;> intro h <;> linarith
  let C' : AntipodalCrosscut n :=
    { two_le := R.C.two_le
      curve := R.C.curve
      param := param'
      angle := angle'
      angle_mem := hangle'_mem
      arc := arc'
      arc_injective := fun i ↦ by
        dsimp only [arc']
        split_ifs
        · exact R.C.arc_injective i
        · exact (R.C.arc_injective i).comp (Function.Involutive.injective unitInterval.symm_symm)
      arc_interior := fun i t ht ↦ by
        have hmem : arc' i t ∈ arc' i '' Ioo (0 : I) 1 := ⟨t, ht, rfl⟩
        rw [harc'_img i] at hmem
        obtain ⟨s, hs, hse⟩ := hmem
        exact hse ▸ R.C.arc_interior i s hs
      disjoint_of_angle_eq := fun hij hang ↦ by
        rw [harc'_img, harc'_img]
        exact R.C.disjoint_of_angle_eq hij ((hangle'_eq_iff _ _).mp hang)
      existsUnique_of_angle_ne := fun hang ↦ by
        rw [harc'_img, harc'_img]
        exact R.C.existsUnique_of_angle_ne (fun h ↦ hang ((hangle'_eq_iff _ _).mpr h))
      exists_angle_ne := by
        obtain ⟨i, j, hij⟩ := R.C.exists_angle_ne
        exact ⟨i, j, fun h ↦ hij ((hangle'_eq_iff i j).mp h)⟩ }
  have hAff_eq : C'.affineVertices = R.C.affineVertices := by
    ext z
    simp only [AntipodalCrosscut.mem_affineVertices_iff]
    exact ⟨fun ⟨i, j, hij, hi, hj⟩ ↦ ⟨i, j, hij, harc'_img i ▸ hi, harc'_img j ▸ hj⟩,
      fun ⟨i, j, hij, hi, hj⟩ ↦ ⟨i, j, hij, (harc'_img i).symm ▸ hi, (harc'_img j).symm ▸ hj⟩⟩
  let fAngle : ↥(Set.range C'.angle) → ↥(Set.range R.C.angle) :=
    fun θ ↦ ⟨R.C.angle θ.2.choose, θ.2.choose, rfl⟩
  have hfAngle_apply : ∀ (θ : ↥(Set.range C'.angle)) (i : Fin n),
      C'.angle i = θ.1 → (fAngle θ).1 = R.C.angle i := fun θ i hi ↦
    (hangle'_eq_iff θ.2.choose i).mp (θ.2.choose_spec.trans hi.symm)
  let eAngle : ↥(Set.range C'.angle) ≃ ↥(Set.range R.C.angle) :=
    Equiv.ofBijective fAngle
      ⟨fun θ₁ θ₂ h ↦ Subtype.ext <| by
          rw [← θ₁.2.choose_spec, ← θ₂.2.choose_spec]
          exact (hangle'_eq_iff _ _).mpr (congrArg Subtype.val h),
       fun θ ↦ let ⟨i, hi⟩ := θ.2
         ⟨⟨C'.angle i, i, rfl⟩, Subtype.ext ((hfAngle_apply ⟨C'.angle i, i, rfl⟩ i rfl).trans hi)⟩⟩
  let eV' : C'.VertexIndex ≃ ↥(vertices 𝒜) :=
    ((Set.equivOfEq hAff_eq).sumCongr eAngle).trans R.eV
  exact
    { C := C'
      eL := R.eL
      eL_last := R.eL_last
      eV := eV'
      hinc := fun v a ↦ by
        rcases v with z | θ
        · change C'.MemVertex (.inl z) a ↔ (R.eV (.inl ⟨z.1, hAff_eq ▸ z.2⟩)).1 ∈ (R.eL a).1
          rw [← R.hinc]
          refine Fin.lastCases (by simp) (fun i ↦ ?_) a
          simp only [AntipodalCrosscut.memVertex_inl_castSucc]
          change z.1 ∈ arc' i '' Ioo (0 : I) 1 ↔ _
          rw [harc'_img i]
        · change C'.MemVertex (.inr θ) a ↔ (R.eV (.inr (eAngle θ))).1 ∈ (R.eL a).1
          rw [← R.hinc]
          refine Fin.lastCases (by simp) (fun i ↦ ?_) a
          simp only [AntipodalCrosscut.memVertex_inr_castSucc]
          let k := θ.2.choose
          have hθ : angle' k = θ.1 := θ.2.choose_spec
          change angle' i = θ.1 ↔ R.C.angle i = R.C.angle k
          exact (by rw [← hθ] : angle' i = θ.1 ↔ angle' i = angle' k).trans (hangle'_eq_iff i k)
      Φ := R.Φ
      continuous_Φ := R.continuous_Φ
      isOpenMap_Φ := R.isOpenMap_Φ
      Φ_param_mem := fun z ↦ R.Φ_param_mem (Circle.exp φ * z)
      Φ_param_surj := fun p hp ↦ by
        obtain ⟨z, hz⟩ := R.Φ_param_surj p hp
        exact ⟨(Circle.exp φ)⁻¹ * z, by
          change R.Φ (R.C.param (Circle.exp φ * ((Circle.exp φ)⁻¹ * z)) : ℂ) = p
          simpa [mul_inv_cancel_left] using hz⟩
      Φ_param_eq_iff := fun z₁ z₂ ↦ by
        change R.Φ (R.C.param (Circle.exp φ * z₁) : ℂ) = R.Φ (R.C.param (Circle.exp φ * z₂) : ℂ) ↔ _
        rw [R.Φ_param_eq_iff, ← mul_neg]
        constructor
        · rintro (h | h)
          · exact Or.inl (mul_left_cancel h)
          · exact Or.inr (mul_left_cancel h)
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
      Φ_bij_inside := R.Φ_bij_inside
      Φ_arc_char := fun i z ↦ by
        change z ∈ arc' i '' Ioo (0 : I) 1 ↔ _
        rw [harc'_img i]
        exact R.Φ_arc_char i z
      Φ_eV_inl := fun z ↦ R.Φ_eV_inl ⟨z.1, hAff_eq ▸ z.2⟩
      Φ_eV_inr := fun θ ↦ by
        change (R.eV (.inr (eAngle θ))).1 = R.Φ (param' (Circle.exp θ.1) : ℂ)
        rw [R.Φ_eV_inr]
        let i := θ.2.choose
        have hi : angle' i = θ.1 := θ.2.choose_spec
        change R.Φ (R.C.param (Circle.exp (R.C.angle i)) : ℂ) =
          R.Φ (param' (Circle.exp θ.1) : ℂ)
        rw [← hi, hstart i]
        split_ifs
        · rfl
        · exact (R.Φ_param_eq_iff _ _).mpr (Or.inr (neg_neg _).symm) }

/-- Explicit formula for boundary angles of `R.rotate φ`. -/
lemma AntipodalCrosscutRealization.rotate_angle
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (φ : ℝ) (hφ : φ ∈ Ico 0 Real.pi)
    (havoid : ∀ i : Fin n, R.C.angle i ≠ φ) (i : Fin n) :
    (R.rotate φ hφ havoid).C.angle i =
      if φ < R.C.angle i then R.C.angle i - φ else R.C.angle i - φ + Real.pi := by
  rfl

/-- `R.rotate φ` preserves `R.C.curve`, `R.Φ`, and `R.eL`. -/
lemma AntipodalCrosscutRealization.rotate_Φ
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (φ : ℝ) (hφ : φ ∈ Ico 0 Real.pi)
    (havoid : ∀ i : Fin n, R.C.angle i ≠ φ) :
    (R.rotate φ hφ havoid).Φ = R.Φ := by rfl

/-- `R.rotate φ` preserves `R.eL`. -/
lemma AntipodalCrosscutRealization.rotate_eL
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (φ : ℝ) (hφ : φ ∈ Ico 0 Real.pi)
    (havoid : ∀ i : Fin n, R.C.angle i ≠ φ) :
    (R.rotate φ hφ havoid).eL = R.eL := by rfl

/-- `R.rotate φ` shifts `C.param 1` to `R.C.param (Circle.exp φ)`. -/
lemma AntipodalCrosscutRealization.rotate_param_one
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (φ : ℝ) (hφ : φ ∈ Ico 0 Real.pi)
    (havoid : ∀ i : Fin n, R.C.angle i ≠ φ) :
    ((R.rotate φ hφ havoid).C.param 1 : ℂ) = (R.C.param (Circle.exp φ) : ℂ) := by
  change (R.C.param (Circle.exp φ * 1) : ℂ) = _
  rw [mul_one]

/-- Given any wire `i₀ : Fin n`, there exists a cut angle `φ ∈ [0, π)` avoiding all boundary
angles such that `i₀` has the minimum angle in `R.rotate φ`. -/
theorem AntipodalCrosscutRealization.exists_cut_before
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (i₀ : Fin n) :
    ∃ (φ : ℝ) (hφ : φ ∈ Ico 0 Real.pi) (havoid : ∀ i : Fin n, R.C.angle i ≠ φ),
      ∀ j : Fin n, R.C.angle j ≠ R.C.angle i₀ →
        (R.rotate φ hφ havoid).C.angle i₀ < (R.rotate φ hφ havoid).C.angle j := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ R.C.angle j < R.C.angle i₀
  by_cases hS : S.Nonempty
  · obtain ⟨jₘ, hjₘS, hjₘ_max⟩ := S.exists_max_image R.C.angle hS
    have hjₘ_lt : R.C.angle jₘ < R.C.angle i₀ := (Finset.mem_filter.mp hjₘS).2
    set φ : ℝ := (R.C.angle jₘ + R.C.angle i₀) / 2 with hφ_def
    have hφ_mem : φ ∈ Ico 0 Real.pi :=
      ⟨by linarith [hφ_def, (R.C.angle_mem jₘ).1, (R.C.angle_mem i₀).1],
       by linarith [hφ_def, (R.C.angle_mem jₘ).2, (R.C.angle_mem i₀).2]⟩
    have havoid : ∀ i : Fin n, R.C.angle i ≠ φ := fun i hi ↦ by
      have hilt : R.C.angle i < R.C.angle i₀ := by linarith [hφ_def]
      have hle := hjₘ_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hilt⟩)
      linarith [hφ_def]
    refine ⟨φ, hφ_mem, havoid, fun j hjne ↦ ?_⟩
    rw [R.rotate_angle, R.rotate_angle]
    have hi₀_gt : φ < R.C.angle i₀ := by linarith [hφ_def]
    simp only [hi₀_gt, ↓reduceIte]
    rcases lt_or_gt_of_ne hjne with hjlt | hjgt
    · have hjle := hjₘ_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩)
      have hjnot : ¬ φ < R.C.angle j := by linarith [hφ_def]
      simp only [hjnot, ↓reduceIte]
      linarith [(R.C.angle_mem j).1, (R.C.angle_mem i₀).2]
    · have hjgt' : φ < R.C.angle j := by linarith [hφ_def]
      simp only [hjgt', ↓reduceIte]
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hφ_mem : (0 : ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl, Real.pi_pos⟩
    have havoid : ∀ i : Fin n, R.C.angle i ≠ 0 := fun i ↦ (R.C.angle_mem i).1.ne'
    refine ⟨0, hφ_mem, havoid, fun j hjne ↦ ?_⟩
    rw [R.rotate_angle, R.rotate_angle]
    simp only [(R.C.angle_mem i₀).1, (R.C.angle_mem j).1, ↓reduceIte]
    have hnotlt : ¬ R.C.angle j < R.C.angle i₀ := fun hlt ↦ by
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [hS] at hjS; exact Finset.notMem_empty j hjS
    linarith [lt_of_le_of_ne (not_lt.mp hnotlt) hjne.symm]

end CrosscutRotation

/-! ### 3. Unified Jordan Triangle Lemma -/

section JordanTriangle

lemma isJordanCurve_triangle {a b c : ℂ} (γ₁ : Path a b) (γ₂ : Path b c) (γ₃ : Path a c)
    (h₁ : Function.Injective γ₁) (h₂ : Function.Injective γ₂) (h₃ : Function.Injective γ₃)
    (h₁₂ : range γ₁ ∩ range γ₂ = {b}) (h₁₃ : range γ₁ ∩ range γ₃ = {a})
    (h₂₃ : range γ₂ ∩ range γ₃ = {c}) :
    IsJordanCurve (range γ₁ ∪ range γ₂ ∪ range γ₃) := by
  have htrans_inj : Function.Injective (γ₁.trans γ₂) := by
    intro s t hst
    rw [Path.trans_apply, Path.trans_apply] at hst
    split_ifs at hst with hs ht ht
    · have h := congrArg Subtype.val (h₁ hst)
      exact Subtype.ext (by linarith)
    · have hmem : γ₂ ⟨2 * (t : ℝ) - 1, _⟩ ∈ range γ₁ ∩ range γ₂ :=
        ⟨⟨⟨2 * (s : ℝ), _⟩, hst⟩, ⟨⟨2 * (t : ℝ) - 1, _⟩, rfl⟩⟩
      rw [h₁₂, mem_singleton_iff] at hmem
      have ht0 := h₂ (hmem.trans γ₂.source.symm)
      have htv : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val ht0
      exact False.elim (ht (by linarith))
    · have hmem : γ₂ ⟨2 * (s : ℝ) - 1, _⟩ ∈ range γ₁ ∩ range γ₂ :=
        ⟨⟨⟨2 * (t : ℝ), _⟩, hst.symm⟩, ⟨⟨2 * (s : ℝ) - 1, _⟩, rfl⟩⟩
      rw [h₁₂, mem_singleton_iff] at hmem
      have hs0 := h₂ (hmem.trans γ₂.source.symm)
      have hsv : 2 * (s : ℝ) - 1 = 0 := congrArg Subtype.val hs0
      exact False.elim (hs (by linarith))
    · have h := congrArg Subtype.val (h₂ hst)
      exact Subtype.ext (by linarith)
  have hmeet : range (γ₁.trans γ₂) ∩ range γ₃ = {a, c} := by
    rw [Path.trans_range, union_inter_distrib_right, h₁₃, h₂₃]
    ext z; simp [or_comm]
  rw [← Path.trans_range]
  exact isJordanCurve_range_union_range_of_inter_eq_pair htrans_inj h₃ hmeet

/-- Reparametrized subpath of `γ` from `s₁` to `s₂`. -/
def subPath {x y : ℂ} (γ : Path x y) {s₁ s₂ : I} (_h : s₁ < s₂) :
    Path (γ s₁) (γ s₂) where
  toFun t := γ ⟨(1 - (t : ℝ)) * (s₁ : ℝ) + (t : ℝ) * (s₂ : ℝ),
    ⟨by nlinarith [t.2.1, t.2.2, s₁.2.1, s₂.2.1],
     by nlinarith [t.2.1, t.2.2, s₁.2.2, s₂.2.2]⟩⟩
  continuous_toFun := γ.continuous.comp <| Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _
  source' := by congr 1; ext; simp
  target' := by congr 1; ext; simp

lemma subPath_injective {x y : ℂ} {γ : Path x y} (hγ : Function.Injective γ)
    {s₁ s₂ : I} (h : s₁ < s₂) : Function.Injective (subPath γ h) := by
  intro t₁ t₂ ht
  have heq := congrArg Subtype.val (hγ ht)
  have hlt : (s₁ : ℝ) < (s₂ : ℝ) := Subtype.mk_lt_mk.mp h
  exact Subtype.ext (by nlinarith)

lemma range_subPath {x y : ℂ} (γ : Path x y) {s₁ s₂ : I} (h : s₁ < s₂) :
    range (subPath γ h) = γ '' Icc s₁ s₂ := by
  have hlt : (s₁ : ℝ) < (s₂ : ℝ) := Subtype.mk_lt_mk.mp h
  ext z; constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨(1 - (t : ℝ)) * s₁ + (t : ℝ) * s₂, _⟩, ⟨?_, ?_⟩, rfl⟩
    · exact Subtype.mk_le_mk.mpr (by nlinarith [t.2.1, t.2.2])
    · exact Subtype.mk_le_mk.mpr (by nlinarith [t.2.1, t.2.2])
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    have hs1 : (s₁ : ℝ) ≤ (s : ℝ) := Subtype.mk_le_mk.mp h1
    have hs2 : (s : ℝ) ≤ (s₂ : ℝ) := Subtype.mk_le_mk.mp h2
    have hden : 0 < (s₂ : ℝ) - (s₁ : ℝ) := by linarith
    let t : I := ⟨((s : ℝ) - s₁) / (s₂ - s₁),
      div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    refine ⟨t, congrArg γ (Subtype.ext ?_)⟩
    change (1 - ((s : ℝ) - s₁) / (s₂ - s₁)) * s₁ + ((s : ℝ) - s₁) / (s₂ - s₁) * s₂ = s
    field_simp [hden.ne']; ring

/-- Boundary arc along `C.curve` from angle `α` to angle `β`. -/
noncomputable def boundaryArc {n : ℕ} (C : AntipodalCrosscut n) (α β : ℝ) :
    Path (C.param (Circle.exp α) : ℂ) (C.param (Circle.exp β) : ℂ) where
  toFun t := (C.param (Circle.exp ((1 - (t : ℝ)) * α + (t : ℝ) * β)) : ℂ)
  continuous_toFun := continuous_subtype_val.comp <| C.param.continuous.comp <|
    Circle.exp.continuous.comp <|
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
  source' := by simp
  target' := by simp

lemma boundaryArc_injective {n : ℕ} (C : AntipodalCrosscut n) {α β : ℝ}
    (hlt : α < β) (hspan : β - α < 2 * Real.pi) :
    Function.Injective (boundaryArc C α β) := by
  intro t₁ t₂ h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (C.param.injective (Subtype.ext h))
  have hdiff : ((t₁ : ℝ) - t₂) * (β - α) = (m : ℝ) * (2 * Real.pi) := by linarith
  have hm0 : m = 0 := by
    have habs : |((t₁ : ℝ) - t₂) * (β - α)| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < β - α)]
      have ht : |(t₁ : ℝ) - t₂| ≤ 1 := abs_le.mpr ⟨by linarith [t₁.2.1, t₂.2.2],
        by linarith [t₁.2.2, t₂.2.1]⟩
      nlinarith
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs
    have hm1 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hlo : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp hm1).1
    have hhi : m < 1 := by exact_mod_cast (abs_lt.mp hm1).2
    omega
  subst hm0
  simp only [Int.cast_zero, zero_mul] at hdiff
  have hts : (t₁ : ℝ) - t₂ = 0 := (mul_eq_zero.mp hdiff).resolve_right (by linarith)
  exact Subtype.ext (by linarith)

lemma range_boundaryArc {n : ℕ} (C : AntipodalCrosscut n) {α β : ℝ} (hlt : α < β) :
    range (boundaryArc C α β) = (fun θ ↦ (C.param (Circle.exp θ) : ℂ)) '' Icc α β := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(1 - (t : ℝ)) * α + (t : ℝ) * β,
      ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩, rfl⟩
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    have hden : 0 < β - α := by linarith
    let t : I := ⟨(θ - α) / (β - α),
      div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    refine ⟨t, congrArg (fun x ↦ (C.param (Circle.exp x) : ℂ)) ?_⟩
    change (1 - (θ - α) / (β - α)) * α + (θ - α) / (β - α) * β = θ
    field_simp [hden.ne']; ring

lemma circle_exp_eq_of_mem_Ioo {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Ioo 0 Real.pi) (h₂ : θ₂ ∈ Ioo 0 Real.pi)
    (h : Circle.exp θ₁ = Circle.exp θ₂) : θ₁ = θ₂ := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
  have hpi := Real.pi_pos
  have hklo : (-1 : ℤ) < k := by
    exact_mod_cast (by nlinarith [h₁.1, h₁.2, h₂.1, h₂.2] : (-1 : ℝ) < k)
  have hkhi : k < 1 := by
    exact_mod_cast (by nlinarith [h₁.1, h₁.2, h₂.1, h₂.2] : (k : ℝ) < 1)
  have hk0 : k = 0 := by omega
  subst hk0; simpa using hk

lemma circle_exp_ne_neg_of_mem_Ioo {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Ioo 0 Real.pi) (h₂ : θ₂ ∈ Ioo 0 Real.pi) :
    Circle.exp θ₁ ≠ -Circle.exp θ₂ := by
  intro h
  have hpi : Circle.exp Real.pi = (-1 : Circle) := Subtype.ext Complex.exp_pi_mul_I
  have h' : Circle.exp θ₁ = Circle.exp (θ₂ + Real.pi) := by
    rw [Circle.exp_add, hpi, mul_neg_one]; exact h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h'
  have hpi_pos := Real.pi_pos
  have hklo : (-1 : ℤ) < k := by
    exact_mod_cast (by nlinarith [h₁.1, h₁.2, h₂.1, h₂.2] : (-1 : ℝ) < k)
  have hkhi : k < 1 := by
    exact_mod_cast (by nlinarith [h₁.1, h₁.2, h₂.1, h₂.2] : (k : ℝ) < 1)
  have hk0 : k = 0 := by omega
  subst hk0; simp at hk; linarith [h₁.2, h₂.1]

lemma circle_exp_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    Circle.exp θ ≠ 1 := by
  intro h
  have h' : Circle.exp θ = Circle.exp 0 := by simpa using h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h'
  have hpi_pos := Real.pi_pos
  have hklo : (-1 : ℤ) < k := by
    exact_mod_cast (by nlinarith [hθ.1, hθ.2] : (-1 : ℝ) < k)
  have hkhi : k < 1 := by
    exact_mod_cast (by nlinarith [hθ.1, hθ.2] : (k : ℝ) < 1)
  have hk0 : k = 0 := by omega
  subst hk0; simp at hk; linarith [hθ.1]

lemma circle_exp_ne_neg_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    Circle.exp θ ≠ -1 := by
  intro h
  have hpi : Circle.exp Real.pi = (-1 : Circle) := Subtype.ext Complex.exp_pi_mul_I
  have h' : Circle.exp θ = Circle.exp Real.pi := by rwa [hpi]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h'
  have hpi_pos := Real.pi_pos
  have hklo : (-1 : ℤ) < k := by
    exact_mod_cast (by nlinarith [hθ.1, hθ.2] : (-1 : ℝ) < k)
  have hkhi : k < 1 := by
    exact_mod_cast (by nlinarith [hθ.1, hθ.2] : (k : ℝ) < 1)
  have hk0 : k = 0 := by omega
  subst hk0; simp at hk; linarith [hθ.2]

lemma disjoint_jordanInside_of_connected_outside {J S : Set ℂ}
    (hJ : IsJordanCurve J) (hS : IsPreconnected S) (hSJ : Disjoint S J)
    {z₀ : ℂ} (hz₀S : z₀ ∈ S) (hz₀_out : z₀ ∉ filledHull J) :
    Disjoint S (jordanInside J) := by
  rcases hJ.subset_jordanInside_or_jordanOutside hS hSJ with hIn | hOut
  · exact False.elim (hz₀_out (jordanInside_subset_filledHull J (hIn hz₀S)))
  · exact (disjoint_jordanInside_jordanOutside J).symm.mono_left hOut

lemma jordanInside_subset_of_subset_filledHull {C J : Set ℂ}
    (hC : IsJordanCurve C) (hJ : IsJordanCurve J) (hsub : J ⊆ filledHull C) :
    jordanInside J ⊆ jordanInside C := by
  have hfh_self : filledHull (filledHull C) = filledHull C :=
    filledHull_eq_self
      (jordanOutside_def C ▸ hC.isConnected_jordanOutside.isPreconnected)
      (jordanOutside_def C ▸ hC.not_isBounded_jordanOutside)
  have hfh : filledHull J ⊆ filledHull C := hfh_self ▸ filledHull_mono hsub
  intro z hz
  refine (mem_jordanInside_iff).mpr ⟨hfh (jordanInside_subset_filledHull J hz), fun hzC ↦ ?_⟩
  have hcl : z ∈ closure (jordanOutside C) := by
    have : z ∈ frontier (jordanOutside C) := by rwa [hC.frontier_jordanOutside]
    exact this.1
  obtain ⟨w, hwJ, hwOut⟩ := mem_closure_iff.mp hcl (jordanInside J) hJ.isOpen_jordanInside hz
  rw [jordanOutside_def] at hwOut
  exact hwOut (hfh (jordanInside_subset_filledHull J hwJ))

/-- Core topological bridge: any planar Jordan curve `J ⊆ filledHull R.C.curve` whose interior
`T = jordanInside J` misses all crosscut arc interiors pushes forward under `R.Φ` to a connected
component `F = R.Φ '' T` of `arrangementCompl 𝒜` with `frontier F = R.Φ '' J`, yielding
`IsApexTriangle 𝒜 F v L_base`. -/
theorem isApexTriangle_of_jordanTriangle
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n)
    {J : Set ℂ} (hJ : IsJordanCurve J) (hJ_sub : J ⊆ filledHull R.C.curve)
    (hmiss : ∀ i : Fin n, Disjoint (jordanInside J) (R.C.arc i '' Ioo (0 : I) 1))
    {v : ℙ ℝ (Fin 3 → ℝ)} {L_base : Set (ℙ ℝ (Fin 3 → ℝ))}
    (hLbase : L_base ∈ 𝒜) (hv_mem : v ∈ vertices 𝒜) (hv_mult : multiplicity 𝒜 v = 2)
    (hv_notBase : v ∉ L_base) (hv_in : v ∈ R.Φ '' J)
    (hfr_sub : R.Φ '' J ⊆ L_base ∪ (⋃ M ∈ {M ∈ 𝒜 | v ∈ M}, M))
    (hq : ∃ q₁ q₂ : ℙ ℝ (Fin 3 → ℝ), q₁ ∈ R.Φ '' J ∩ L_base ∧ q₂ ∈ R.Φ '' J ∩ L_base ∧
      q₁ ≠ q₂ ∧ ∀ M ∈ 𝒜, v ∈ M → q₁ ∉ M ∧ q₂ ∉ M) :
    IsApexTriangle 𝒜 (R.Φ '' jordanInside J) v L_base ∧
      frontier (R.Φ '' jordanInside J) = R.Φ '' J := by
  let T : Set ℂ := jordanInside J
  let F : Set (ℙ ℝ (Fin 3 → ℝ)) := R.Φ '' T
  have hT_sub : T ⊆ jordanInside R.C.curve :=
    jordanInside_subset_of_subset_filledHull R.C.isJordanCurve_curve hJ hJ_sub
  have hF_sub_compl : F ⊆ arrangementCompl 𝒜 := by
    rintro _ ⟨z, hzT, rfl⟩
    rw [mem_arrangementCompl_iff]
    intro M hM hΦM
    let a : Fin (n + 1) := R.eL.symm ⟨M, hM⟩
    have hMa : (R.eL a).1 = M := congrArg Subtype.val (R.eL.apply_symm_apply ⟨M, hM⟩)
    revert hMa
    refine Fin.lastCases (fun hMa ↦ ?_) (fun i hMa ↦ ?_) a
    · have hML₀ : M = L₀ := by rw [← hMa, R.eL_last]
      exact R.Φ_bij_inside.mapsTo (hT_sub hzT) (hML₀ ▸ hΦM)
    · have hz_arc : z ∈ R.C.arc i '' Ioo (0 : I) 1 :=
        (R.Φ_arc_char i z).mpr ⟨hT_sub hzT, hMa.symm ▸ hΦM⟩
      exact disjoint_left.mp (hmiss i) hzT hz_arc
  have hF_open : IsOpen F := R.isOpenMap_Φ T hJ.isOpen_jordanInside
  have hF_conn : IsConnected F := hJ.isConnected_jordanInside.image R.Φ R.continuous_Φ.continuousOn
  have hcl_F : closure F = F ∪ R.Φ '' J := by
    have hcl_T : closure T = T ∪ J := by
      rw [hJ.closure_jordanInside, jordanInside_union_self]
    have hcomp : IsCompact (T ∪ J) := by
      rw [← hcl_T]
      exact hJ.isBounded_jordanInside.isCompact_closure
    have hclosed_img : IsClosed (R.Φ '' (T ∪ J)) :=
      (hcomp.image R.continuous_Φ).isClosed
    refine Subset.antisymm ?_ ?_
    · rw [← image_union]
      exact closure_minimal (image_mono subset_union_left) hclosed_img
    · rw [← image_union, ← hcl_T]
      exact image_closure_subset_closure_image R.continuous_Φ
  have hΦJ_disj_compl : Disjoint (R.Φ '' J) (arrangementCompl 𝒜) := by
    refine disjoint_left.mpr fun p hp hpC ↦ ?_
    rcases hfr_sub hp with hL | hM
    · exact (mem_arrangementCompl_iff.mp hpC) L_base hLbase hL
    · obtain ⟨M, ⟨hM_mem, -⟩, hpM⟩ := mem_iUnion₂.mp hM
      exact (mem_arrangementCompl_iff.mp hpC) M hM_mem hpM
  have hfr_eq : frontier F = R.Φ '' J := by
    rw [frontier, hF_open.interior_eq, hcl_F]
    ext p; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hF | hJ', hnotF⟩
      · exact False.elim (hnotF hF)
      · exact hJ'
    · intro hp
      exact ⟨Or.inr hp, fun hpF ↦ disjoint_left.mp hΦJ_disj_compl hp (hF_sub_compl hpF)⟩
  obtain ⟨x₀, hx₀F⟩ := hF_conn.nonempty
  have hF_comp : F = connectedComponentIn (arrangementCompl 𝒜) x₀ := by
    let K := connectedComponentIn (arrangementCompl 𝒜) x₀
    have hFK : F ⊆ K := hF_conn.isPreconnected.subset_connectedComponentIn hx₀F hF_sub_compl
    have hK_sub : K ⊆ arrangementCompl 𝒜 := connectedComponentIn_subset _ _
    have hK_conn : IsPreconnected K := isPreconnected_connectedComponentIn
    have hKF : K ⊆ F := by
      by_contra hnot
      have hne1 : (K ∩ F).Nonempty := ⟨x₀, hFK hx₀F, hx₀F⟩
      have hne2 : (K ∩ (closure F)ᶜ).Nonempty := by
        obtain ⟨y, hyK, hyNotF⟩ := not_subset.mp hnot
        refine ⟨y, hyK, fun hycl ↦ ?_⟩
        rw [hcl_F] at hycl
        rcases hycl with hyF | hyJ
        · exact hyNotF hyF
        · exact disjoint_left.mp hΦJ_disj_compl hyJ (hK_sub hyK)
      have hcov : K ⊆ F ∪ (closure F)ᶜ := fun y hyK ↦ by
        by_cases hycl : y ∈ closure F
        · rw [hcl_F] at hycl
          rcases hycl with hyF | hyJ
          · exact Or.inl hyF
          · exact False.elim (disjoint_left.mp hΦJ_disj_compl hyJ (hK_sub hyK))
        · exact Or.inr hycl
      obtain ⟨z, -, hzF, hzNot⟩ := hK_conn F (closure F)ᶜ hF_open isClosed_closure.isOpen_compl
        hcov hne1 hne2
      exact hzNot (subset_closure hzF)
    exact Subset.antisymm hFK hKF
  refine ⟨⟨hLbase, hv_mem, hv_mult, hv_notBase, ⟨x₀, hF_sub_compl hx₀F, hF_comp⟩, ?_, ?_, ?_⟩,
    hfr_eq⟩
  · rw [hcl_F]; exact Or.inr hv_in
  · rwa [hfr_eq]
  · rwa [hfr_eq]

lemma multiplicity_affine_eq_event_size
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness)
    (t : Fin S.W.numEvents) :
    multiplicity 𝒜 (R.Φ (S.evtVert t)) = S.W.rightIdx t - S.W.leftIdx t + 1 := by
  classical
  have hzI : S.evtVert t ∈ jordanInside R.C.curve :=
    R.C.affineVertices_subset_jordanInside (S.evtVert_mem t)
  have hset : {M ∈ 𝒜 | R.Φ (S.evtVert t) ∈ M} =
      (fun k : Fin n ↦ (R.eL (S.eSort k).castSucc).1) ''
        {k : Fin n | S.W.inEvent t k} := by
    ext M; constructor
    · rintro ⟨hM, hΦM⟩
      let a : Fin (n + 1) := R.eL.symm ⟨M, hM⟩
      have hMa : (R.eL a).1 = M := congrArg Subtype.val (R.eL.apply_symm_apply ⟨M, hM⟩)
      revert hMa
      refine Fin.lastCases (fun hMa ↦ ?_) (fun i hMa ↦ ?_) a
      · exfalso
        have hML₀ : M = L₀ := by rw [← hMa, R.eL_last]
        exact R.Φ_bij_inside.mapsTo hzI (hML₀ ▸ hΦM)
      · refine ⟨S.eSort.symm i, ?_, ?_⟩
        · rw [mem_ofPred_eq, S.inEvent_iff, S.eSort.apply_symm_apply, R.Φ_arc_char]
          exact ⟨hzI, hMa.symm ▸ hΦM⟩
        · dsimp only
          rw [S.eSort.apply_symm_apply, hMa]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(R.eL (S.eSort k).castSucc).2, ?_⟩
      exact ((R.Φ_arc_char (S.eSort k) (S.evtVert t)).mp ((S.inEvent_iff t k).mp hk)).2
  have hinj : Function.Injective (fun k : Fin n ↦ (R.eL (S.eSort k).castSucc).1) := fun k₁ k₂ h ↦
    S.eSort.injective (Fin.castSucc_injective n (R.eL.injective (Subtype.ext h)))
  rw [multiplicity_def, hset, Set.ncard_image_of_injective _ hinj]
  have hfin_eq : {k : Fin n | S.W.inEvent t k} =
      ↑(Finset.univ.filter fun k : Fin n ↦ S.W.inEvent t k) := by ext k; simp
  rw [hfin_eq, Set.ncard_coe_finset]
  let p := S.W.permAt t.val
  have hcard_eq : (Finset.univ.filter fun k : Fin n ↦ S.W.inEvent t k).card =
      (Finset.univ.filter fun s : Fin n ↦ S.W.leftIdx t ≤ s.val ∧ s.val ≤ S.W.rightIdx t).card := by
    refine Finset.card_bij (fun k _ ↦ p k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h; exact p.injective h
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨p.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, p.apply_symm_apply s⟩
      change S.W.leftIdx t ≤ (p (p.symm s)).val ∧ (p (p.symm s)).val ≤ S.W.rightIdx t
      simpa using hs
  rw [hcard_eq]
  have hcard_Icc :
      (Finset.univ.filter fun s : Fin n ↦ S.W.leftIdx t ≤ s.val ∧ s.val ≤ S.W.rightIdx t).card =
        (Finset.Icc (S.W.leftIdx t) (S.W.rightIdx t)).card := by
    refine Finset.card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact Finset.mem_Icc.mpr hs
    · intro s₁ _ s₂ _ h; exact Fin.ext h
    · intro m hm
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      exact ⟨⟨m, lt_of_le_of_lt h2 (S.W.rightIdx_lt t)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
  rw [hcard_Icc, Nat.card_Icc]
  have := S.W.lt_idx t
  omega

lemma mem_vertices_evtVert
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness)
    (t : Fin S.W.numEvents) :
    R.Φ (S.evtVert t) ∈ vertices 𝒜 := by
  have hz : S.evtVert t ∈ R.C.affineVertices := S.evtVert_mem t
  rw [← R.Φ_eV_inl ⟨S.evtVert t, hz⟩]
  exact (R.eV (.inl ⟨S.evtVert t, hz⟩)).2

/-- **Boundary Jordan triangle builder (start of sweep / upper semicircle)**:
Given a size-`2` crossing event `t` of two wires `i, j` with `angle (eSort i) < angle (eSort j)`,
no wire strictly between their angles, and no event strictly before `t` on `i` or `j`, the region
bounded by their initial arc segments and the upper boundary arc on `L₀` projects to an
ordinary-apex triangle `F` on `L₀`. -/
theorem exists_apexTriangle_boundary_top
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (harr : IsLineArrangement 𝒜)
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness)
    {t : Fin S.W.numEvents} {i j : Fin n}
    (hi : S.W.inEvent t i) (hj : S.W.inEvent t j)
    (hsize : S.W.rightIdx t = S.W.leftIdx t + 1)
    (hang_lt : R.C.angle (S.eSort i) < R.C.angle (S.eSort j))
    (hno_mid : ∀ k : Fin n, ¬ (R.C.angle (S.eSort i) < R.C.angle k ∧
      R.C.angle k < R.C.angle (S.eSort j)))
    (hfirst_i : ∀ t' : Fin S.W.numEvents, t' < t → ¬ S.W.inEvent t' i)
    (hfirst_j : ∀ t' : Fin S.W.numEvents, t' < t → ¬ S.W.inEvent t' j) :
    ∃ (T : Set ℂ), T ⊆ jordanInside R.C.curve ∧
      IsApexTriangle 𝒜 (R.Φ '' T) (R.Φ (S.evtVert t)) L₀ ∧
      (∀ θ ∈ Icc (R.C.angle (S.eSort i)) (R.C.angle (S.eSort j)),
        R.Φ (R.C.param (Circle.exp θ) : ℂ) ∈ frontier (R.Φ '' T)) ∧
      R.Φ (R.C.param 1 : ℂ) ∉ frontier (R.Φ '' T) ∧
      frontier T ∩ R.C.curve ⊆
        (fun θ ↦ (R.C.param (Circle.exp θ) : ℂ)) '' Ioo 0 Real.pi ∧
      (frontier T ∩ R.C.curve).Nonempty := by
  let ei := S.eSort i
  let ej := S.eSort j
  let α := R.C.angle ei
  let β := R.C.angle ej
  have hα := R.C.angle_mem ei
  have hβ := R.C.angle_mem ej
  obtain ⟨si, hsi_Ioo, hsi_eq⟩ := (S.inEvent_iff t i).mp hi
  obtain ⟨sj, hsj_Ioo, hsj_eq⟩ := (S.inEvent_iff t j).mp hj
  have hmiss_i : ∀ m : Fin n, m ≠ ei →
      Disjoint (R.C.arc ei '' Ioo (0 : I) si) (R.C.arc m '' Ioo (0 : I) 1) := by
    intro m hme
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hz₁
    have hs_Ioo : s ∈ Ioo (0 : I) 1 := ⟨hs.1, hs.2.trans hsi_Ioo.2⟩
    have haff : R.C.arc ei s ∈ R.C.affineVertices :=
      R.C.mem_affineVertices_iff.mpr ⟨ei, m, hme.symm, ⟨s, hs_Ioo, rfl⟩, hz₂⟩
    obtain ⟨t', ht'⟩ := S.evtVert_surj _ haff
    have ht'_i : S.W.inEvent t' i := (S.inEvent_iff t' i).mpr (ht'.symm ▸ ⟨s, hs_Ioo, rfl⟩)
    rcases lt_trichotomy t' t with hlt | rfl | hgt
    · exact hfirst_i t' hlt ht'_i
    · exact hs.2.ne (R.C.arc_injective ei (ht'.symm.trans hsi_eq.symm))
    · exact lt_asymm hs.2 (S.param_lt_of_lt i hgt hi ht'_i hsi_eq ht'.symm)
  have hmiss_j : ∀ m : Fin n, m ≠ ej →
      Disjoint (R.C.arc ej '' Ioo (0 : I) sj) (R.C.arc m '' Ioo (0 : I) 1) := by
    intro m hme
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hz₁
    have hs_Ioo : s ∈ Ioo (0 : I) 1 := ⟨hs.1, hs.2.trans hsj_Ioo.2⟩
    have haff : R.C.arc ej s ∈ R.C.affineVertices :=
      R.C.mem_affineVertices_iff.mpr ⟨ej, m, hme.symm, ⟨s, hs_Ioo, rfl⟩, hz₂⟩
    obtain ⟨t', ht'⟩ := S.evtVert_surj _ haff
    have ht'_j : S.W.inEvent t' j := (S.inEvent_iff t' j).mpr (ht'.symm ▸ ⟨s, hs_Ioo, rfl⟩)
    rcases lt_trichotomy t' t with hlt | rfl | hgt
    · exact hfirst_j t' hlt ht'_j
    · exact hs.2.ne (R.C.arc_injective ej (ht'.symm.trans hsj_eq.symm))
    · exact lt_asymm hs.2 (S.param_lt_of_lt j hgt hj ht'_j hsj_eq ht'.symm)
  let γ₁ : Path (R.C.arc ei 0) (S.evtVert t) :=
    (subPath (R.C.arc ei) hsi_Ioo.1).cast rfl hsi_eq.symm
  let γ₂ : Path (S.evtVert t) (R.C.arc ej 0) :=
    ((subPath (R.C.arc ej) hsj_Ioo.1).symm).cast hsj_eq.symm rfl
  let γ₃ : Path (R.C.arc ei 0) (R.C.arc ej 0) :=
    (boundaryArc R.C α β).cast (R.C.arc ei).source (R.C.arc ej).source
  have hγ₁_inj : Function.Injective γ₁ := subPath_injective (R.C.arc_injective ei) hsi_Ioo.1
  have hγ₂_inj : Function.Injective γ₂ :=
    (subPath_injective (R.C.arc_injective ej) hsj_Ioo.1).comp
      (Function.Involutive.injective unitInterval.symm_symm)
  have hγ₃_inj : Function.Injective γ₃ :=
    boundaryArc_injective R.C hang_lt (by linarith [hα.1, hβ.2])
  have hr₁ : range γ₁ = R.C.arc ei '' Icc 0 si := range_subPath (R.C.arc ei) hsi_Ioo.1
  have hr₂ : range γ₂ = R.C.arc ej '' Icc 0 sj := by
    change range ((subPath (R.C.arc ej) hsj_Ioo.1).symm) = _
    rw [Path.symm_range, range_subPath]
  have hr₃ : range γ₃ = (fun θ ↦ (R.C.param (Circle.exp θ) : ℂ)) '' Icc α β :=
    range_boundaryArc R.C hang_lt
  have hne_ij : ei ≠ ej := fun h ↦ hang_lt.ne (congrArg R.C.angle h)
  have h₁₂ : range γ₁ ∩ range γ₂ = {S.evtVert t} := by
    rw [hr₁, hr₂]; ext z; simp only [mem_inter_iff, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s₁, ⟨hs₁0, hs₁⟩, rfl⟩, ⟨s₂, ⟨hs₂0, hs₂⟩, hEq⟩⟩
      rcases eq_or_lt_of_le hs₁0 with rfl | hs10
      · exfalso
        have hcur : R.C.arc ej s₂ ∈ R.C.curve := by
          rw [hEq, (R.C.arc ei).source]; exact (R.C.param _).2
        rcases (R.C.arc_mem_curve_iff ej s₂).mp hcur with rfl | rfl
        · rw [(R.C.arc ei).source, (R.C.arc ej).source] at hEq
          have hEq' := circle_exp_eq_of_mem_Ioo hα hβ
            (R.C.param.injective (Subtype.ext hEq)).symm
          linarith
        · exact not_le_of_gt hsj_Ioo.2 hs₂
      · rcases eq_or_lt_of_le hs₁ with rfl | hs1_lt
        · exact hsi_eq
        · rcases eq_or_lt_of_le hs₂0 with rfl | hs20
          · exfalso
            have hcur : R.C.arc ei s₁ ∈ R.C.curve := by
              rw [← hEq, (R.C.arc ej).source]; exact (R.C.param _).2
            rcases (R.C.arc_mem_curve_iff ei s₁).mp hcur with rfl | rfl
            · exact hs10.ne rfl
            · exact not_le_of_gt hsi_Ioo.2 hs₁
          · exact False.elim (disjoint_left.mp (hmiss_i ej hne_ij.symm)
              ⟨s₁, ⟨hs10, hs1_lt⟩, rfl⟩ ⟨s₂, ⟨hs20, hs₂.trans_lt hsj_Ioo.2⟩, hEq⟩)
    · rintro rfl
      exact ⟨⟨si, ⟨si.2.1, le_rfl⟩, hsi_eq⟩, ⟨sj, ⟨sj.2.1, le_rfl⟩, hsj_eq⟩⟩
  have h₁₃ : range γ₁ ∩ range γ₃ = {R.C.arc ei 0} := by
    rw [hr₁, hr₃]; ext z; simp only [mem_inter_iff, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, ⟨_, hs⟩, rfl⟩, ⟨θ, _, hθ⟩⟩
      have hcur : R.C.arc ei s ∈ R.C.curve := hθ ▸ (R.C.param _).2
      rcases (R.C.arc_mem_curve_iff ei s).mp hcur with rfl | rfl
      · rfl
      · exact False.elim (not_le_of_gt hsi_Ioo.2 hs)
    · rintro rfl
      exact ⟨⟨0, ⟨le_rfl, si.2.1⟩, rfl⟩, ⟨α, ⟨le_rfl, hang_lt.le⟩, (R.C.arc ei).source.symm⟩⟩
  have h₂₃ : range γ₂ ∩ range γ₃ = {R.C.arc ej 0} := by
    rw [hr₂, hr₃]; ext z; simp only [mem_inter_iff, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, ⟨_, hs⟩, rfl⟩, ⟨θ, _, hθ⟩⟩
      have hcur : R.C.arc ej s ∈ R.C.curve := hθ ▸ (R.C.param _).2
      rcases (R.C.arc_mem_curve_iff ej s).mp hcur with rfl | rfl
      · rfl
      · exact False.elim (not_le_of_gt hsj_Ioo.2 hs)
    · rintro rfl
      exact ⟨⟨0, ⟨le_rfl, sj.2.1⟩, rfl⟩, ⟨β, ⟨hang_lt.le, le_rfl⟩, (R.C.arc ej).source.symm⟩⟩
  let J : Set ℂ := range γ₁ ∪ range γ₂ ∪ range γ₃
  have hJ : IsJordanCurve J := isJordanCurve_triangle γ₁ γ₂ γ₃ hγ₁_inj hγ₂_inj hγ₃_inj h₁₂ h₁₃ h₂₃
  have hJ_sub : J ⊆ filledHull R.C.curve := by
    rintro z ((hz | hz) | hz)
    · rw [hr₁] at hz; obtain ⟨s, ⟨hs0, hs⟩, rfl⟩ := hz
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · rw [(R.C.arc ei).source]; exact subset_filledHull (R.C.param _).2
      · exact jordanInside_subset_filledHull _
          (R.C.arc_interior ei s ⟨hs0', hs.trans_lt hsi_Ioo.2⟩)
    · rw [hr₂] at hz; obtain ⟨s, ⟨hs0, hs⟩, rfl⟩ := hz
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · rw [(R.C.arc ej).source]; exact subset_filledHull (R.C.param _).2
      · exact jordanInside_subset_filledHull _
          (R.C.arc_interior ej s ⟨hs0', hs.trans_lt hsj_Ioo.2⟩)
    · rw [hr₃] at hz; obtain ⟨θ, -, rfl⟩ := hz
      exact subset_filledHull (R.C.param _).2
  have hT_sub : jordanInside J ⊆ jordanInside R.C.curve :=
    jordanInside_subset_of_subset_filledHull R.C.isJordanCurve_curve hJ hJ_sub
  have hJ_curve : J ∩ R.C.curve = range γ₃ := by
    ext z; constructor
    · rintro ⟨((hz | hz) | hz), hcur⟩
      · rw [hr₁] at hz; obtain ⟨s, ⟨_, hs⟩, rfl⟩ := hz
        rcases (R.C.arc_mem_curve_iff ei s).mp hcur with rfl | rfl
        · rw [hr₃]; exact ⟨α, ⟨le_rfl, hang_lt.le⟩, (R.C.arc ei).source.symm⟩
        · exact False.elim (not_le_of_gt hsi_Ioo.2 hs)
      · rw [hr₂] at hz; obtain ⟨s, ⟨_, hs⟩, rfl⟩ := hz
        rcases (R.C.arc_mem_curve_iff ej s).mp hcur with rfl | rfl
        · rw [hr₃]; exact ⟨β, ⟨hang_lt.le, le_rfl⟩, (R.C.arc ej).source.symm⟩
        · exact False.elim (not_le_of_gt hsj_Ioo.2 hs)
      · exact hz
    · intro hz
      refine ⟨Or.inr hz, ?_⟩
      rw [hr₃] at hz; obtain ⟨θ, -, rfl⟩ := hz; exact (R.C.param _).2
  have h_end1_not_fh : ∀ m : Fin n, R.C.arc m 1 ∉ filledHull J := fun m hm ↦ by
    have hcur : R.C.arc m 1 ∈ R.C.curve := by rw [(R.C.arc m).target]; exact (R.C.param _).2
    have hnotT : R.C.arc m 1 ∉ jordanInside J := fun hT ↦
      disjoint_left.mp (disjoint_jordanInside_self R.C.curve) (hT_sub hT) hcur
    have hJmem : R.C.arc m 1 ∈ J ∩ R.C.curve := by
      rw [← jordanInside_union_self J] at hm
      exact ⟨hm.resolve_left hnotT, hcur⟩
    rw [hJ_curve, hr₃] at hJmem
    obtain ⟨θ, ⟨hθα, hθβ⟩, hθeq⟩ := hJmem
    rw [(R.C.arc m).target] at hθeq
    exact circle_exp_ne_neg_of_mem_Ioo ⟨hα.1.trans_le hθα, hθβ.trans_lt hβ.2⟩ (R.C.angle_mem m)
      (R.C.param.injective (Subtype.ext hθeq))
  have hmiss : ∀ m : Fin n, Disjoint (jordanInside J) (R.C.arc m '' Ioo (0 : I) 1) := by
    intro m
    by_cases hmei : m = ei
    · subst hmei
      refine disjoint_left.mpr fun z hzT ⟨s, hs, hsz⟩ ↦ ?_
      subst hsz
      by_cases hle : s ≤ si
      · exact (mem_jordanInside_iff.mp hzT).2 (Or.inl (Or.inl (hr₁ ▸ ⟨s, ⟨s.2.1, hle⟩, rfl⟩)))
      · have hgt : si < s := lt_of_not_ge hle
        have hS_conn : IsPreconnected (R.C.arc ei '' Ioc si 1) :=
          isPreconnected_Ioc.image _ (R.C.arc ei).continuous.continuousOn
        have hS_disj : Disjoint (R.C.arc ei '' Ioc si 1) J := by
          refine disjoint_left.mpr fun w hw hwJ ↦ ?_
          obtain ⟨u, ⟨hu_gt, hu_le1⟩, rfl⟩ := hw
          rcases hwJ with (h1 | h2) | h3
          · rw [hr₁] at h1; obtain ⟨u', ⟨_, hu'⟩, huEq⟩ := h1
            have := R.C.arc_injective ei huEq; subst this; exact not_le_of_gt hu_gt hu'
          · rw [hr₂] at h2; obtain ⟨u', ⟨hu'0, hu'⟩, huEq⟩ := h2
            rcases eq_or_lt_of_le hu_le1 with rfl | hu1
            · exact h_end1_not_fh ei (subset_filledHull (Or.inl (Or.inr
                (hr₂ ▸ ⟨u', ⟨hu'0, hu'⟩, huEq⟩))))
            · rcases eq_or_lt_of_le hu'0 with rfl | hu'0'
              · have hcur : R.C.arc ei u ∈ R.C.curve := by
                  rw [← huEq, (R.C.arc ej).source]; exact (R.C.param _).2
                exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve)
                  (R.C.arc_interior ei u ⟨hsi_Ioo.1.trans hu_gt, hu1⟩) hcur
              · have heq_v : R.C.arc ei u = S.evtVert t := by
                  have huniq := R.C.existsUnique_of_angle_ne hang_lt.ne
                  have h1 := huniq.choose_spec.2 (R.C.arc ei u)
                    ⟨⟨u, ⟨hsi_Ioo.1.trans hu_gt, hu1⟩, rfl⟩,
                     ⟨u', ⟨hu'0', hu'.trans_lt hsj_Ioo.2⟩, huEq⟩⟩
                  have h2 := huniq.choose_spec.2 (S.evtVert t)
                    ⟨⟨si, hsi_Ioo, hsi_eq⟩, ⟨sj, hsj_Ioo, hsj_eq⟩⟩
                  exact h1.trans h2.symm
                exact hu_gt.ne (R.C.arc_injective ei (hsi_eq.trans heq_v.symm))
          · have hcur : R.C.arc ei u ∈ R.C.curve := by
              rw [hr₃] at h3; obtain ⟨θ, -, hθ⟩ := h3; exact hθ ▸ (R.C.param _).2
            rcases (R.C.arc_mem_curve_iff ei u).mp hcur with rfl | rfl
            · exact not_lt_of_ge hsi_Ioo.1.le hu_gt
            · exact h_end1_not_fh ei (subset_filledHull (Or.inr h3))
        exact disjoint_left.mp
          (disjoint_jordanInside_of_connected_outside hJ hS_conn hS_disj
            ⟨1, ⟨hsi_Ioo.2, le_rfl⟩, rfl⟩ (h_end1_not_fh ei))
          ⟨s, ⟨hgt, s.2.2⟩, rfl⟩ hzT
    · by_cases hmej : m = ej
      · subst hmej
        refine disjoint_left.mpr fun z hzT ⟨s, hs, hsz⟩ ↦ ?_
        subst hsz
        by_cases hle : s ≤ sj
        · exact (mem_jordanInside_iff.mp hzT).2 (Or.inl (Or.inr (hr₂ ▸ ⟨s, ⟨s.2.1, hle⟩, rfl⟩)))
        · have hgt : sj < s := lt_of_not_ge hle
          have hS_conn : IsPreconnected (R.C.arc ej '' Ioc sj 1) :=
            isPreconnected_Ioc.image _ (R.C.arc ej).continuous.continuousOn
          have hS_disj : Disjoint (R.C.arc ej '' Ioc sj 1) J := by
            refine disjoint_left.mpr fun w hw hwJ ↦ ?_
            obtain ⟨u, ⟨hu_gt, hu_le1⟩, rfl⟩ := hw
            rcases hwJ with (h1 | h2) | h3
            · rw [hr₁] at h1; obtain ⟨u', ⟨hu'0, hu'⟩, huEq⟩ := h1
              rcases eq_or_lt_of_le hu_le1 with rfl | hu1
              · exact h_end1_not_fh ej (subset_filledHull (Or.inl (Or.inl
                  (hr₁ ▸ ⟨u', ⟨hu'0, hu'⟩, huEq⟩))))
              · rcases eq_or_lt_of_le hu'0 with rfl | hu'0'
                · have hcur : R.C.arc ej u ∈ R.C.curve := by
                    rw [← huEq, (R.C.arc ei).source]; exact (R.C.param _).2
                  exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve)
                    (R.C.arc_interior ej u ⟨hsj_Ioo.1.trans hu_gt, hu1⟩) hcur
                · have heq_v : R.C.arc ej u = S.evtVert t := by
                    have huniq := R.C.existsUnique_of_angle_ne hang_lt.ne
                    have h1 := huniq.choose_spec.2 (R.C.arc ej u)
                      ⟨⟨u', ⟨hu'0', hu'.trans_lt hsi_Ioo.2⟩, huEq⟩,
                       ⟨u, ⟨hsj_Ioo.1.trans hu_gt, hu1⟩, rfl⟩⟩
                    have h2 := huniq.choose_spec.2 (S.evtVert t)
                      ⟨⟨si, hsi_Ioo, hsi_eq⟩, ⟨sj, hsj_Ioo, hsj_eq⟩⟩
                    exact h1.trans h2.symm
                  exact hu_gt.ne (R.C.arc_injective ej (hsj_eq.trans heq_v.symm))
            · rw [hr₂] at h2; obtain ⟨u', ⟨_, hu'⟩, huEq⟩ := h2
              have := R.C.arc_injective ej huEq; subst this; exact not_le_of_gt hu_gt hu'
            · have hcur : R.C.arc ej u ∈ R.C.curve := by
                rw [hr₃] at h3; obtain ⟨θ, -, hθ⟩ := h3; exact hθ ▸ (R.C.param _).2
              rcases (R.C.arc_mem_curve_iff ej u).mp hcur with rfl | rfl
              · exact not_lt_of_ge hsj_Ioo.1.le hu_gt
              · exact h_end1_not_fh ej (subset_filledHull (Or.inr h3))
          exact disjoint_left.mp
            (disjoint_jordanInside_of_connected_outside hJ hS_conn hS_disj
              ⟨1, ⟨hsj_Ioo.2, le_rfl⟩, rfl⟩ (h_end1_not_fh ej))
            ⟨s, ⟨hgt, s.2.2⟩, rfl⟩ hzT
      · have hm_not_v : S.evtVert t ∉ R.C.arc m '' Ioo (0 : I) 1 := by
          intro hmv
          have hmt : S.W.inEvent t (S.eSort.symm m) :=
            (S.inEvent_iff t _).mpr (by rwa [S.eSort.apply_symm_apply])
          have hp_i : S.W.leftIdx t ≤ (S.W.permAt t.val i).val ∧
              (S.W.permAt t.val i).val ≤ S.W.rightIdx t := hi
          have hp_j : S.W.leftIdx t ≤ (S.W.permAt t.val j).val ∧
              (S.W.permAt t.val j).val ≤ S.W.rightIdx t := hj
          have hp_m : S.W.leftIdx t ≤ (S.W.permAt t.val (S.eSort.symm m)).val ∧
              (S.W.permAt t.val (S.eSort.symm m)).val ≤ S.W.rightIdx t := hmt
          have hne_i : S.eSort.symm m ≠ i := fun h ↦ hmei (by
            have := congrArg S.eSort h; simpa using this)
          have hne_j : S.eSort.symm m ≠ j := fun h ↦ hmej (by
            have := congrArg S.eSort h; simpa using this)
          have hpi_ne_pj : (S.W.permAt t.val i).val ≠ (S.W.permAt t.val j).val := fun h ↦
            hne_ij (congrArg S.eSort ((S.W.permAt t.val).injective (Fin.ext h)))
          have hpm_ne_pi : (S.W.permAt t.val (S.eSort.symm m)).val ≠ (S.W.permAt t.val i).val :=
            fun h ↦ hne_i ((S.W.permAt t.val).injective (Fin.ext h))
          have hpm_ne_pj : (S.W.permAt t.val (S.eSort.symm m)).val ≠ (S.W.permAt t.val j).val :=
            fun h ↦ hne_j ((S.W.permAt t.val).injective (Fin.ext h))
          omega
        have hS_conn : IsPreconnected (R.C.arc m '' Ioc (0 : I) 1) :=
          isPreconnected_Ioc.image _ (R.C.arc m).continuous.continuousOn
        have hS_disj : Disjoint (R.C.arc m '' Ioc (0 : I) 1) J := by
          refine disjoint_left.mpr fun w hw hwJ ↦ ?_
          obtain ⟨u, ⟨hu0, hu_le1⟩, rfl⟩ := hw
          rcases eq_or_lt_of_le hu_le1 with rfl | hu1
          · exact h_end1_not_fh m (subset_filledHull hwJ)
          · rcases hwJ with (h1 | h2) | h3
            · rw [hr₁] at h1; obtain ⟨u', ⟨hu'0, hu'⟩, huEq⟩ := h1
              rcases eq_or_lt_of_le hu'0 with rfl | hu'0'
              · have hcur : R.C.arc m u ∈ R.C.curve := by
                  rw [← huEq, (R.C.arc ei).source]; exact (R.C.param _).2
                exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve)
                  (R.C.arc_interior m u ⟨hu0, hu1⟩) hcur
              · rcases eq_or_lt_of_le hu' with rfl | hu'_lt
                · exact hm_not_v ⟨u, ⟨hu0, hu1⟩, huEq.symm.trans hsi_eq⟩
                · exact disjoint_left.mp (hmiss_i m hmei)
                    ⟨u', ⟨hu'0', hu'_lt⟩, huEq⟩ ⟨u, ⟨hu0, hu1⟩, rfl⟩
            · rw [hr₂] at h2; obtain ⟨u', ⟨hu'0, hu'⟩, huEq⟩ := h2
              rcases eq_or_lt_of_le hu'0 with rfl | hu'0'
              · have hcur : R.C.arc m u ∈ R.C.curve := by
                  rw [← huEq, (R.C.arc ej).source]; exact (R.C.param _).2
                exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve)
                  (R.C.arc_interior m u ⟨hu0, hu1⟩) hcur
              · rcases eq_or_lt_of_le hu' with rfl | hu'_lt
                · exact hm_not_v ⟨u, ⟨hu0, hu1⟩, huEq.symm.trans hsj_eq⟩
                · exact disjoint_left.mp (hmiss_j m hmej)
                    ⟨u', ⟨hu'0', hu'_lt⟩, huEq⟩ ⟨u, ⟨hu0, hu1⟩, rfl⟩
            · have hcur : R.C.arc m u ∈ R.C.curve := by
                rw [hr₃] at h3; obtain ⟨θ, -, hθ⟩ := h3; exact hθ ▸ (R.C.param _).2
              exact disjoint_left.mp (disjoint_jordanInside_self R.C.curve)
                (R.C.arc_interior m u ⟨hu0, hu1⟩) hcur
        exact (disjoint_jordanInside_of_connected_outside hJ hS_conn hS_disj
          ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ (h_end1_not_fh m)).symm.mono_right
          (image_mono Ioo_subset_Ioc_self)
  have hmult2 : multiplicity 𝒜 (R.Φ (S.evtVert t)) = 2 := by
    rw [multiplicity_affine_eq_event_size R S t, hsize]; omega
  have hv_mem : R.Φ (S.evtVert t) ∈ vertices 𝒜 := mem_vertices_evtVert R S t
  have hv_notL₀ : R.Φ (S.evtVert t) ∉ L₀ :=
    R.Φ_bij_inside.mapsTo (R.C.affineVertices_subset_jordanInside (S.evtVert_mem t))
  have hv_in_J : R.Φ (S.evtVert t) ∈ R.Φ '' J :=
    ⟨S.evtVert t, Or.inl (Or.inl (hr₁ ▸ ⟨si, ⟨si.2.1, le_rfl⟩, hsi_eq⟩)), rfl⟩
  have hv_ei : R.Φ (S.evtVert t) ∈ (R.eL ei.castSucc).1 :=
    ((R.Φ_arc_char ei (S.evtVert t)).mp ((S.inEvent_iff t i).mp hi)).2
  have hv_ej : R.Φ (S.evtVert t) ∈ (R.eL ej.castSucc).1 :=
    ((R.Φ_arc_char ej (S.evtVert t)).mp ((S.inEvent_iff t j).mp hj)).2
  have hfr_sub : R.Φ '' J ⊆ L₀ ∪ (⋃ M ∈ {M ∈ 𝒜 | R.Φ (S.evtVert t) ∈ M}, M) := by
    rintro _ ⟨z, ((hz | hz) | hz), rfl⟩
    · rw [hr₁] at hz; obtain ⟨s, ⟨hs0, hs⟩, rfl⟩ := hz
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · rw [(R.C.arc ei).source]; exact Or.inl (R.Φ_param_mem _)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(R.eL ei.castSucc).1,
          ⟨(R.eL ei.castSucc).2, hv_ei⟩,
          ((R.Φ_arc_char ei _).mp ⟨s, ⟨hs0', hs.trans_lt hsi_Ioo.2⟩, rfl⟩).2⟩)
    · rw [hr₂] at hz; obtain ⟨s, ⟨hs0, hs⟩, rfl⟩ := hz
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · rw [(R.C.arc ej).source]; exact Or.inl (R.Φ_param_mem _)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(R.eL ej.castSucc).1,
          ⟨(R.eL ej.castSucc).2, hv_ej⟩,
          ((R.Φ_arc_char ej _).mp ⟨s, ⟨hs0', hs.trans_lt hsj_Ioo.2⟩, rfl⟩).2⟩)
    · rw [hr₃] at hz; obtain ⟨θ, -, rfl⟩ := hz
      exact Or.inl (R.Φ_param_mem _)
  set θ₁ : ℝ := (2 * α + β) / 3 with hθ₁_def
  set θ₂ : ℝ := (α + 2 * β) / 3 with hθ₂_def
  have hθ₁_Ioo : θ₁ ∈ Ioo α β := ⟨by linarith [hang_lt], by linarith [hang_lt]⟩
  have hθ₂_Ioo : θ₂ ∈ Ioo α β := ⟨by linarith [hang_lt], by linarith [hang_lt]⟩
  have hq : ∃ q₁ q₂ : ℙ ℝ (Fin 3 → ℝ), q₁ ∈ R.Φ '' J ∩ L₀ ∧ q₂ ∈ R.Φ '' J ∩ L₀ ∧
      q₁ ≠ q₂ ∧ ∀ M ∈ 𝒜, R.Φ (S.evtVert t) ∈ M → q₁ ∉ M ∧ q₂ ∉ M := by
    refine ⟨R.Φ (R.C.param (Circle.exp θ₁) : ℂ), R.Φ (R.C.param (Circle.exp θ₂) : ℂ),
      ⟨⟨_, Or.inr (hr₃ ▸ ⟨θ₁, ⟨hθ₁_Ioo.1.le, hθ₁_Ioo.2.le⟩, rfl⟩), rfl⟩, R.Φ_param_mem _⟩,
      ⟨⟨_, Or.inr (hr₃ ▸ ⟨θ₂, ⟨hθ₂_Ioo.1.le, hθ₂_Ioo.2.le⟩, rfl⟩), rfl⟩, R.Φ_param_mem _⟩,
      ?_, ?_⟩
    · intro heq
      rw [R.Φ_param_eq_iff] at heq
      have h1_pi : θ₁ ∈ Ioo 0 Real.pi := ⟨hα.1.trans hθ₁_Ioo.1, hθ₁_Ioo.2.trans hβ.2⟩
      have h2_pi : θ₂ ∈ Ioo 0 Real.pi := ⟨hα.1.trans hθ₂_Ioo.1, hθ₂_Ioo.2.trans hβ.2⟩
      rcases heq with h1 | h2
      · have := circle_exp_eq_of_mem_Ioo h1_pi h2_pi h1; linarith [hang_lt]
      · exact circle_exp_ne_neg_of_mem_Ioo h1_pi h2_pi h2
    · intro M hM hvM
      have hM_not_θ : ∀ θ ∈ Ioo α β, R.Φ (R.C.param (Circle.exp θ) : ℂ) ∉ M := by
        intro θ hθ hmem
        let a : Fin (n + 1) := R.eL.symm ⟨M, hM⟩
        have hMa : (R.eL a).1 = M := congrArg Subtype.val (R.eL.apply_symm_apply ⟨M, hM⟩)
        revert hMa
        refine Fin.lastCases (fun hMa ↦ ?_) (fun m hMa ↦ ?_) a
        · exact hv_notL₀ (by rwa [← hMa, R.eL_last] at hvM)
        · have hML₀_ne : M ≠ L₀ := fun h ↦ hv_notL₀ (h ▸ hvM)
          have hmem_v : R.Φ (R.C.param (Circle.exp (R.C.angle m)) : ℂ) ∈ M := by
            rw [← R.Φ_eV_inr ⟨R.C.angle m, m, rfl⟩, ← hMa, ← R.hinc]; simp
          have huniq := isLineArrangement_iff.mp harr M hM L₀ hL₀ hML₀_ne
          have hpt_eq : R.Φ (R.C.param (Circle.exp (R.C.angle m)) : ℂ) =
              R.Φ (R.C.param (Circle.exp θ) : ℂ) :=
            (huniq.choose_spec.2 _ ⟨hmem_v, R.Φ_param_mem _⟩).trans
              (huniq.choose_spec.2 _ ⟨hmem, R.Φ_param_mem _⟩).symm
          rw [R.Φ_param_eq_iff] at hpt_eq
          have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨hα.1.trans hθ.1, hθ.2.trans hβ.2⟩
          rcases hpt_eq with h1 | h2
          · have hm_eq := circle_exp_eq_of_mem_Ioo (R.C.angle_mem m) hθ_pi h1
            exact hno_mid m (hm_eq ▸ hθ)
          · exact circle_exp_ne_neg_of_mem_Ioo (R.C.angle_mem m) hθ_pi h2
      exact ⟨hM_not_θ θ₁ hθ₁_Ioo, hM_not_θ θ₂ hθ₂_Ioo⟩
  obtain ⟨hApex, hfr⟩ := isApexTriangle_of_jordanTriangle R hJ hJ_sub hmiss hL₀ hv_mem hmult2
    hv_notL₀ hv_in_J hfr_sub hq
  refine ⟨jordanInside J, hT_sub, hApex, ?_, ?_, ?_, ?_⟩
  · intro θ hθ
    rw [hfr]; exact ⟨_, Or.inr (hr₃ ▸ ⟨θ, hθ, rfl⟩), rfl⟩
  · rw [hfr]
    rintro ⟨z, hzJ, hzEq⟩
    have hz_cur : z ∈ R.C.curve := by
      by_contra hnot
      have hzI : z ∈ jordanInside R.C.curve :=
        (mem_jordanInside_iff).mpr ⟨hJ_sub hzJ, hnot⟩
      exact R.Φ_bij_inside.mapsTo hzI (hzEq ▸ R.Φ_param_mem 1)
    have hz3 : z ∈ range γ₃ := by rw [← hJ_curve]; exact ⟨hzJ, hz_cur⟩
    rw [hr₃] at hz3; obtain ⟨θ, ⟨hθα, hθβ⟩, rfl⟩ := hz3
    rw [R.Φ_param_eq_iff] at hzEq
    have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨hα.1.trans_le hθα, hθβ.trans_lt hβ.2⟩
    rcases hzEq with h1 | h2
    · exact circle_exp_ne_one_of_mem_Ioo hθ_pi h1
    · exact circle_exp_ne_neg_one_of_mem_Ioo hθ_pi h2
  · rw [hJ.frontier_jordanInside, hJ_curve, hr₃]
    rintro _ ⟨θ, ⟨hθα, hθβ⟩, rfl⟩
    exact ⟨θ, ⟨hα.1.trans_le hθα, hθβ.trans_lt hβ.2⟩, rfl⟩
  · rw [hJ.frontier_jordanInside, hJ_curve, hr₃]
    exact ⟨_, ⟨α, ⟨le_rfl, hang_lt.le⟩, rfl⟩⟩

end JordanTriangle

end PaperLib.LineArrangement

end
