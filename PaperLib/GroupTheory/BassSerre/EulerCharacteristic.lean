module

public import PaperLib.GroupTheory.BassSerre.SubgroupTheorem
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

import PaperLib.GroupTheory.Coset.DoubleCoset.Commensurable
import PaperLib.GroupTheory.Coset.DoubleCoset.Involution
import PaperLib.GroupTheory.FreeGroup.SchreierRank
import PaperLib.GroupTheory.Quotient.Hopfian
import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Chiswell–Serre Rational Euler Characteristic and Virtual Free Rank on Graphs of Groups

For a finite graph of finite groups `𝔸` over a Serre graph `Γ` (and equivariantly for a `G`-tree
`T` with finite quotient `G \ T` and finite vertex and dart stabilizers), the Chiswell–Serre
rational Euler characteristic weights each vertex orbit positively and each geometric-edge orbit
negatively by the reciprocal of its stabilizer order in `ℚ`. This module establishes invariance of
`eulerChar` across quotient lifts, finite-index subgroup multiplicativity
`(T.restrictSubgroup H).eulerChar = (H.index : ℚ) * T.eulerChar`, finite generation of finite-index
subgroups of `π₁Tree`, the virtual free-rank formula
`(1 : ℚ) - (Group.rank K : ℚ) = (K.index : ℚ) * 𝔸.eulerChar` for finite-index torsion-free
subgroups `K ≤ π₁Tree 𝔸 T₀.darts`, and concrete negative (`-1 / 6` on `ZMod 2 ∗ ZMod 3`) and
positive (`1 / n > 0` on `ZMod n`) Euler characteristic witnesses.

## Main declarations

* `TauCeti.GraphOfGroups.eulerChar`, `TauCeti.GTree.cardGeomEdgeStabilizer`,
  `TauCeti.GTree.eulerChar`, `TauCeti.SerreGraph.QuotientLift.instFiniteQuotientVertexGroup`,
  `TauCeti.SerreGraph.QuotientLift.instFiniteQuotientEdgeGroup`,
  `TauCeti.SerreGraph.QuotientLift.eulerChar_quotientGraphOfGroups`:
  rational Euler characteristics of graphs of finite groups and `G`-trees and agreement across any
  `QuotientLift`.
* `TauCeti.GTree.instFiniteStabilizerRestrictVertex`,
  `TauCeti.GTree.instFiniteStabilizerRestrictDart`,
  `TauCeti.GTree.finite_quotientGraph_restrict_V`,
  `TauCeti.GTree.finite_quotientGraph_restrict_E`,
  `TauCeti.GTree.eulerChar_restrictSubgroup`:
  quotient-graph and stabilizer finiteness under finite-index restriction and Chiswell–Serre index
  multiplicativity.
* `TauCeti.GraphOfGroups.π₁Tree.instFGOfFiniteIndex`,
  `TauCeti.GraphOfGroups.π₁Tree.one_sub_rank_eq_index_mul_eulerChar`:
  finite generation and exact virtual free-rank formula for torsion-free finite-index subgroups of
  `π₁Tree`.
* `TauCeti.GraphOfGroups.eulerChar_segment_zmod_two_three`,
  `TauCeti.GTree.eulerChar_point_zmod`:
  concrete non-vacuity witnesses with negative (`-1 / 6 ≠ 0`) and positive (`(n : ℚ)⁻¹ > 0`)
  rational Euler characteristics.
-/

public section

universe u v w x

namespace TauCeti

/-! ### Chiswell–Serre rational Euler characteristic of graphs of groups and `G`-trees -/

namespace GraphOfGroups
section EulerCharacteristic
variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)

/-- **Chiswell–Serre Rational Euler Characteristic of a Graph of Groups**:
`∑ᶠ v : Γ.V, |A_v|⁻¹ - ∑ᶠ y : Γ.GeomEdge, |A_y|⁻¹ ∈ ℚ`. -/
@[nolint unusedArguments] noncomputable def eulerChar [Finite Γ.V] [Finite Γ.E]
    [∀ v, Finite (𝔸.vertexGroup v)] [∀ y, Finite (𝔸.edgeGroup y)] : ℚ :=
  (∑ᶠ v : Γ.V, (Nat.card (𝔸.vertexGroup v) : ℚ)⁻¹) -
    ∑ᶠ y : Γ.GeomEdge, (Nat.card (𝔸.edgeGroup y) : ℚ)⁻¹

/-- Definitional formula for `TauCeti.GraphOfGroups.eulerChar`. -/
theorem eulerChar_def [Finite Γ.V] [Finite Γ.E]
    [∀ v, Finite (𝔸.vertexGroup v)] [∀ y, Finite (𝔸.edgeGroup y)] : 𝔸.eulerChar =
      (∑ᶠ v : Γ.V, (Nat.card (𝔸.vertexGroup v) : ℚ)⁻¹) -
        ∑ᶠ y : Γ.GeomEdge, (Nat.card (𝔸.edgeGroup y) : ℚ)⁻¹ := (rfl)

end EulerCharacteristic
end GraphOfGroups

namespace GTree
section EulerCharacteristic
variable {G : Type w} [Group G] (T : GTree.{u, v} G)

private theorem cardStabilizerOnOrbit_rev_dart (d : (T.toSerreGraph.quotientGraph G).E) :
    TauCeti.cardStabilizerOnOrbit ((T.toSerreGraph.quotientGraph G).rev d) =
      TauCeti.cardStabilizerOnOrbit d :=
  Quotient.inductionOn' d fun e ↦ by
    change TauCeti.cardStabilizerOnOrbit (Quotient.mk'' (T.rev e)) =
      TauCeti.cardStabilizerOnOrbit (Quotient.mk'' e)
    rw [TauCeti.cardStabilizerOnOrbit_mk, TauCeti.cardStabilizerOnOrbit_mk,
      SerreGraph.IsGraphAction.stabilizer_rev]

/-- Representative-independent cardinality `|G_{e(y)}|` on
`(T.toSerreGraph.quotientGraph G).GeomEdge`. -/
noncomputable def cardGeomEdgeStabilizer : (T.toSerreGraph.quotientGraph G).GeomEdge → ℕ :=
  SerreGraph.GeomEdge.lift (T.toSerreGraph.quotientGraph G)
    (fun d : (T.toSerreGraph.quotientGraph G).E ↦ TauCeti.cardStabilizerOnOrbit d)
    (cardStabilizerOnOrbit_rev_dart T)

/-- Definitional unfolding of `TauCeti.GTree.cardGeomEdgeStabilizer`. -/
theorem cardGeomEdgeStabilizer_def (y : (T.toSerreGraph.quotientGraph G).GeomEdge) :
    T.cardGeomEdgeStabilizer y = SerreGraph.GeomEdge.lift (T.toSerreGraph.quotientGraph G)
      (fun d : (T.toSerreGraph.quotientGraph G).E ↦ TauCeti.cardStabilizerOnOrbit d)
      (fun d ↦ Quotient.inductionOn' d fun e ↦ by
        change TauCeti.cardStabilizerOnOrbit (Quotient.mk'' (T.rev e)) =
          TauCeti.cardStabilizerOnOrbit (Quotient.mk'' e)
        rw [TauCeti.cardStabilizerOnOrbit_mk, TauCeti.cardStabilizerOnOrbit_mk,
          SerreGraph.IsGraphAction.stabilizer_rev]) y := (rfl)

/-- On the quotient geometric edge of a dart `e : T.E`, `T.cardGeomEdgeStabilizer` equals
`Nat.card (MulAction.stabilizer G e)`. -/
@[simp, grind =] theorem cardGeomEdgeStabilizer_toGeomEdge (e : T.E) :
    T.cardGeomEdgeStabilizer
        ((T.toSerreGraph.quotientGraph G).toGeomEdge ((T.toSerreGraph.quotientHom G).mapE e)) =
      Nat.card (MulAction.stabilizer G e) :=
  (SerreGraph.GeomEdge.lift_toGeomEdge (T.toSerreGraph.quotientGraph G) _ _
    ((T.toSerreGraph.quotientHom G).mapE e)).trans
    (by rw [SerreGraph.quotientHom_mapE_def, TauCeti.cardStabilizerOnOrbit_mk])

/-- **Equivariant Rational Euler Characteristic of a `G`-Tree**:
`∑ᶠ v, |G_{x(v)}|⁻¹ - ∑ᶠ y, |G_{e(y)}|⁻¹ ∈ ℚ`. -/
@[nolint unusedArguments] noncomputable def eulerChar [Finite (T.toSerreGraph.quotientGraph G).V]
    [Finite (T.toSerreGraph.quotientGraph G).E] [∀ x : T.V, Finite (MulAction.stabilizer G x)]
    [∀ e : T.E, Finite (MulAction.stabilizer G e)] : ℚ :=
  (∑ᶠ v : (T.toSerreGraph.quotientGraph G).V, (TauCeti.cardStabilizerOnOrbit v : ℚ)⁻¹) -
    ∑ᶠ y : (T.toSerreGraph.quotientGraph G).GeomEdge, (T.cardGeomEdgeStabilizer y : ℚ)⁻¹

/-- Definitional formula for `TauCeti.GTree.eulerChar`. -/
theorem eulerChar_def [Finite (T.toSerreGraph.quotientGraph G).V]
    [Finite (T.toSerreGraph.quotientGraph G).E] [∀ x : T.V, Finite (MulAction.stabilizer G x)]
    [∀ e : T.E, Finite (MulAction.stabilizer G e)] : T.eulerChar =
      (∑ᶠ v : (T.toSerreGraph.quotientGraph G).V, (TauCeti.cardStabilizerOnOrbit v : ℚ)⁻¹) -
        ∑ᶠ y : (T.toSerreGraph.quotientGraph G).GeomEdge,
          (T.cardGeomEdgeStabilizer y : ℚ)⁻¹ := (rfl)

end EulerCharacteristic
end GTree

namespace SerreGraph.QuotientLift
section EulerCharacteristic
variable {G : Type w} [Group G] {T : GTree.{u, v} G}
  [Finite (T.toSerreGraph.quotientGraph G).V] [Finite (T.toSerreGraph.quotientGraph G).E]
  [∀ x : T.V, Finite (MulAction.stabilizer G x)] [∀ e : T.E, Finite (MulAction.stabilizer G e)]
  {T₀ : (T.toSerreGraph.quotientGraph G).SpanningTree} (L : QuotientLift T.toSerreGraph G T₀)

/-- Vertex groups of `L.quotientGraphOfGroups` inherit finiteness from vertex stabilizers of `T`. -/
instance instFiniteQuotientVertexGroup (v : (T.toSerreGraph.quotientGraph G).V) :
    Finite (L.quotientGraphOfGroups.vertexGroup v) := by
  rw [L.quotientGraphOfGroups_vertexGroup]; infer_instance

/-- Edge groups of `L.quotientGraphOfGroups` inherit finiteness from dart stabilizers of `T`. -/
instance instFiniteQuotientEdgeGroup (y : (T.toSerreGraph.quotientGraph G).GeomEdge) :
    Finite (L.quotientGraphOfGroups.edgeGroup y) := by
  obtain ⟨d, rfl⟩ := (T.toSerreGraph.quotientGraph G).toGeomEdge_surjective y
  rw [L.quotientGraphOfGroups_edgeGroup, L.edgeStabilizer_toGeomEdge]; infer_instance

/-- For any quotient lift `L`, `L.quotientGraphOfGroups.eulerChar = T.eulerChar`. -/
@[simp, grind =] theorem eulerChar_quotientGraphOfGroups :
    L.quotientGraphOfGroups.eulerChar = T.eulerChar := by
  rw [GraphOfGroups.eulerChar_def, GTree.eulerChar_def]; congr 1
  · refine finsum_congr fun v ↦ ?_; rw [L.quotientGraphOfGroups_vertexGroup]
    conv_rhs => rw [← L.mapV_liftV v, SerreGraph.quotientHom_mapV_def,
      TauCeti.cardStabilizerOnOrbit_mk]
  · refine finsum_congr fun y ↦ ?_
    obtain ⟨d, rfl⟩ := (T.toSerreGraph.quotientGraph G).toGeomEdge_surjective y
    rw [L.quotientGraphOfGroups_edgeGroup, L.edgeStabilizer_toGeomEdge]
    conv_rhs => rw [← L.mapE_liftDart d, T.cardGeomEdgeStabilizer_toGeomEdge]

end EulerCharacteristic
end SerreGraph.QuotientLift

/-! ### Finite-index subgroup multiplicativity -/

namespace GTree
section Multiplicativity
variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- Subgroup vertex stabilizers inherit finiteness from ambient `G`-stabilizers. -/
instance instFiniteStabilizerRestrictVertex [∀ x : T.V, Finite (MulAction.stabilizer G x)]
    (H : Subgroup G) (x : (T.restrictSubgroup H).V) : Finite (MulAction.stabilizer H x) :=
  let x₀ : T.V := x
  Finite.of_injective (fun g : MulAction.stabilizer H x ↦
    (⟨g.1.1, g.2⟩ : MulAction.stabilizer G x₀)) fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : MulAction.stabilizer G x₀ ↦ z.1) h))

/-- Subgroup dart stabilizers inherit finiteness from ambient `G`-stabilizers. -/
instance instFiniteStabilizerRestrictDart [∀ e : T.E, Finite (MulAction.stabilizer G e)]
    (H : Subgroup G) (e : (T.restrictSubgroup H).E) : Finite (MulAction.stabilizer H e) :=
  let e₀ : T.E := e
  Finite.of_injective (fun g : MulAction.stabilizer H e ↦
    (⟨g.1.1, g.2⟩ : MulAction.stabilizer G e₀)) fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : MulAction.stabilizer G e₀ ↦ z.1) h))

private theorem sum_inv_card_stabilizer_doubleCoset {X : Type*} [MulAction G X]
    (H : Subgroup G) [H.FiniteIndex] (x₀ : X) [Finite (MulAction.stabilizer G x₀)] :
    ∑ᶠ q : DoubleCoset.Quotient (H : Set G) (MulAction.stabilizer G x₀),
      (Nat.card (MulAction.stabilizer H (q.out • x₀)) : ℚ)⁻¹ =
      (H.index : ℚ) * (Nat.card (MulAction.stabilizer G x₀) : ℚ)⁻¹ := by
  classical
  let K := MulAction.stabilizer G x₀
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (MulAction.orbitRel.Quotient K (G ⧸ H)) :=
    Finite.of_surjective (Quotient.mk'' : G ⧸ H → _) Quotient.mk''_surjective
  let eDC := (PaperLib.DoubleCoset.quotientInvEquiv H K).trans
    (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H K)
  have : Finite (DoubleCoset.Quotient (H : Set G) K) := Finite.of_equiv _ eDC.symm
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient K (G ⧸ H)) := Fintype.ofFinite _
  let _ : Fintype (DoubleCoset.Quotient (H : Set G) K) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, eq_mul_inv_iff_mul_eq₀ (Nat.cast_pos.mpr Nat.card_pos).ne',
    Finset.sum_mul]
  have hterm : ∀ q : DoubleCoset.Quotient (H : Set G) K,
      (Nat.card (MulAction.stabilizer H (q.out • x₀)) : ℚ)⁻¹ * (Nat.card K : ℚ) =
        (Nat.card {c : G ⧸ H //
          (Quotient.mk'' c : MulAction.orbitRel.Quotient K (G ⧸ H)) = eDC q} : ℚ) := fun q ↦ by
    let g := q.out
    have heDC : eDC q = Quotient.mk'' ((g⁻¹ : G) : G ⧸ H) := by
      conv_lhs => rw [← DoubleCoset.out_eq' q]; simp [eDC, g]
    have hcard : Nat.card (MulAction.stabilizer H (g • x₀)) =
        Nat.card (MulAction.stabilizer K ((g⁻¹ : G) : G ⧸ H)) := by
      simpa only [inv_inv] using
        (TauCeti.card_stabilizer_coset_eq_card_stabilizer_inv_smul H x₀ g⁻¹).symm
    rw [hcard, heDC]
    have heq_sub : {c : G ⧸ H // (Quotient.mk'' c : MulAction.orbitRel.Quotient K (G ⧸ H)) =
        Quotient.mk'' ((g⁻¹ : G) : G ⧸ H)} ≃ MulAction.orbit K ((g⁻¹ : G) : G ⧸ H) :=
      Equiv.subtypeEquivRight fun _ ↦ by rw [Quotient.eq'', MulAction.orbitRel_apply]
    have horb : Nat.card (MulAction.stabilizer K ((g⁻¹ : G) : G ⧸ H)) *
        Nat.card {c : G ⧸ H // (Quotient.mk'' c : MulAction.orbitRel.Quotient K (G ⧸ H)) =
          Quotient.mk'' ((g⁻¹ : G) : G ⧸ H)} = Nat.card K := by
      rw [Nat.card_congr heq_sub, Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm,
        Subgroup.index_mul_card]
    have : Finite (MulAction.stabilizer K ((g⁻¹ : G) : G ⧸ H)) := Subtype.finite
    exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_pos.mpr Nat.card_pos).ne').mpr
      (by exact_mod_cast horb.symm)
  calc
    ∑ q : DoubleCoset.Quotient (H : Set G) K,
        (Nat.card (MulAction.stabilizer H (q.out • x₀)) : ℚ)⁻¹ * (Nat.card K : ℚ)
      = ∑ o : MulAction.orbitRel.Quotient K (G ⧸ H),
          (Nat.card {c : G ⧸ H //
            (Quotient.mk'' c : MulAction.orbitRel.Quotient K (G ⧸ H)) = o} : ℚ) :=
        (Finset.sum_congr rfl fun q _ ↦ hterm q).trans (Fintype.sum_equiv eDC _ _ fun _ ↦ rfl)
    _ = (Nat.card (G ⧸ H) : ℚ) := by
        norm_cast; rw [← Nat.card_sigma]
        exact Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk'' : G ⧸ H → _))
    _ = (H.index : ℚ) := by rw [← H.index_eq_card]

/-- If `T.toSerreGraph.quotientGraph G` has finitely many vertices and `H ≤ G` has finite index,
then `T.toSerreGraph.quotientGraph H` has finitely many vertices. -/
instance finite_quotientGraph_restrict_V [Finite (T.toSerreGraph.quotientGraph G).V]
    (H : Subgroup G) [H.FiniteIndex] : Finite (T.toSerreGraph.quotientGraph H).V := by
  have : ∀ w : (T.toSerreGraph.quotientGraph G).V,
      Finite {v : (T.toSerreGraph.quotientGraph H).V // (T.quotientSubgroupHom H).mapV v = w} :=
    fun w ↦ let ⟨x₀, hx₀⟩ := T.toSerreGraph.quotientHom_mapV_surjective G w
      let _ := PaperLib.DoubleCoset.instFiniteQuotientOfFiniteIndexLeft H
        (MulAction.stabilizer G x₀)
      hx₀ ▸ Finite.of_equiv _ (T.vertexFiberEquivDoubleCoset H x₀)
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv (T.quotientSubgroupHom H).mapV)

/-- Vertex finiteness of the quotient graph of `T.restrictSubgroup H`. -/
instance instFiniteQuotientGraphRestrictSubgroupV [Finite (T.toSerreGraph.quotientGraph G).V]
    (H : Subgroup G) [H.FiniteIndex] :
    Finite ((T.restrictSubgroup H).toSerreGraph.quotientGraph H).V :=
  T.finite_quotientGraph_restrict_V H

/-- If `T.toSerreGraph.quotientGraph G` has finitely many darts and `H ≤ G` has finite index,
then `T.toSerreGraph.quotientGraph H` has finitely many darts. -/
instance finite_quotientGraph_restrict_E [Finite (T.toSerreGraph.quotientGraph G).E]
    (H : Subgroup G) [H.FiniteIndex] : Finite (T.toSerreGraph.quotientGraph H).E := by
  have : ∀ f : (T.toSerreGraph.quotientGraph G).E,
      Finite {d : (T.toSerreGraph.quotientGraph H).E // (T.quotientSubgroupHom H).mapE d = f} := by
    intro f; obtain ⟨e₀, rfl⟩ := T.toSerreGraph.quotientHom_mapE_surjective G f
    have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    let cover : (G ⧸ H) → {d : (T.toSerreGraph.quotientGraph H).E //
        (T.quotientSubgroupHom H).mapE d = (T.toSerreGraph.quotientHom G).mapE e₀} :=
      fun c ↦ Quotient.liftOn' c
        (fun g ↦ ⟨(T.toSerreGraph.quotientHom H).mapE (g⁻¹ • e₀), by simp⟩)
        fun g₁ g₂ hrel ↦ Subtype.ext <| (T.toSerreGraph.quotientHom_mapE_eq_iff H).mpr
          ⟨⟨g₂⁻¹ * g₁, H.inv_mem_iff.mp ((show (g₂⁻¹ * g₁)⁻¹ = g₁⁻¹ * g₂ by group) ▸
            QuotientGroup.leftRel_apply.mp hrel)⟩,
            by change (g₂⁻¹ * g₁) • (g₁⁻¹ • e₀) = g₂⁻¹ • e₀; rw [mul_smul, smul_inv_smul]⟩
    refine Finite.of_surjective cover fun ⟨d, hd⟩ ↦ ?_
    obtain ⟨e, rfl⟩ := T.toSerreGraph.quotientHom_mapE_surjective H d
    rw [quotientSubgroupHom_mapE_mk, eq_comm, SerreGraph.quotientHom_mapE_eq_iff] at hd
    obtain ⟨g, rfl⟩ := hd; exact ⟨((g⁻¹ : G) : G ⧸ H), Subtype.ext (by simp [cover])⟩
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv (T.quotientSubgroupHom H).mapE)

/-- Dart finiteness of the quotient graph of `T.restrictSubgroup H`. -/
instance instFiniteQuotientGraphRestrictSubgroupE [Finite (T.toSerreGraph.quotientGraph G).E]
    (H : Subgroup G) [H.FiniteIndex] :
    Finite ((T.restrictSubgroup H).toSerreGraph.quotientGraph H).E :=
  T.finite_quotientGraph_restrict_E H

/-- **Chiswell–Serre Euler Characteristic Multiplicativity**:
`(T.restrictSubgroup H).eulerChar = (H.index : ℚ) * T.eulerChar` for `[H.FiniteIndex]`. -/
theorem eulerChar_restrictSubgroup [Finite (T.toSerreGraph.quotientGraph G).V]
    [Finite (T.toSerreGraph.quotientGraph G).E] [∀ x : T.V, Finite (MulAction.stabilizer G x)]
    [∀ e : T.E, Finite (MulAction.stabilizer G e)] (H : Subgroup G) [H.FiniteIndex] :
    (T.restrictSubgroup H).eulerChar = (H.index : ℚ) * T.eulerChar := by
  classical
  have : Finite (T.toSerreGraph.quotientGraph G).GeomEdge :=
    Finite.of_surjective _ (T.toSerreGraph.quotientGraph G).toGeomEdge_surjective
  have : Finite (T.toSerreGraph.quotientGraph H).GeomEdge :=
    Finite.of_surjective _ (T.toSerreGraph.quotientGraph H).toGeomEdge_surjective
  have : Finite ((T.restrictSubgroup H).toSerreGraph.quotientGraph H).GeomEdge :=
    Finite.of_surjective _
      ((T.restrictSubgroup H).toSerreGraph.quotientGraph H).toGeomEdge_surjective
  let _ : Fintype (T.toSerreGraph.quotientGraph G).V := Fintype.ofFinite _
  let _ : Fintype (T.toSerreGraph.quotientGraph H).V := Fintype.ofFinite _
  let _ : Fintype ((T.restrictSubgroup H).toSerreGraph.quotientGraph H).V := Fintype.ofFinite _
  let _ : Fintype (T.toSerreGraph.quotientGraph G).GeomEdge := Fintype.ofFinite _
  let _ : Fintype (T.toSerreGraph.quotientGraph H).GeomEdge := Fintype.ofFinite _
  let _ : Fintype ((T.restrictSubgroup H).toSerreGraph.quotientGraph H).GeomEdge :=
    Fintype.ofFinite _
  rw [(T.restrictSubgroup H).eulerChar_def, T.eulerChar_def, mul_sub]; congr 1
  · rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum,
      show (∑ v : ((T.restrictSubgroup H).toSerreGraph.quotientGraph H).V,
          (TauCeti.cardStabilizerOnOrbit v : ℚ)⁻¹) =
        ∑ v : (T.toSerreGraph.quotientGraph H).V, (TauCeti.cardStabilizerOnOrbit v : ℚ)⁻¹ from
        Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl,
      ← Fintype.sum_equiv (Equiv.sigmaFiberEquiv (T.quotientSubgroupHom H).mapV)
        (fun s ↦ (TauCeti.cardStabilizerOnOrbit s.2.1 : ℚ)⁻¹) _ (fun _ ↦ rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨x₀, rfl⟩ := T.toSerreGraph.quotientHom_mapV_surjective G w
    let _ : Fintype (DoubleCoset.Quotient (H : Set G) (MulAction.stabilizer G x₀)) :=
      Fintype.ofEquiv _ (T.vertexFiberEquivDoubleCoset H x₀).symm
    rw [show TauCeti.cardStabilizerOnOrbit ((T.toSerreGraph.quotientHom G).mapV x₀) =
        Nat.card (MulAction.stabilizer G x₀) by
        rw [SerreGraph.quotientHom_mapV_def, TauCeti.cardStabilizerOnOrbit_mk],
      ← sum_inv_card_stabilizer_doubleCoset H x₀, finsum_eq_sum_of_fintype]
    refine (Fintype.sum_equiv (T.vertexFiberEquivDoubleCoset H x₀) _ _ fun q ↦ ?_).symm
    conv_rhs => rw [← DoubleCoset.out_eq' q, vertexFiberEquivDoubleCoset_mk,
      SerreGraph.quotientHom_mapV_def, TauCeti.cardStabilizerOnOrbit_mk]
  · rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum,
      show (∑ y : ((T.restrictSubgroup H).toSerreGraph.quotientGraph H).GeomEdge,
          ((T.restrictSubgroup H).cardGeomEdgeStabilizer y : ℚ)⁻¹) =
        ∑ y : (T.toSerreGraph.quotientGraph H).GeomEdge,
          ((T.restrictSubgroup H).cardGeomEdgeStabilizer y : ℚ)⁻¹ from
        Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl,
      ← Fintype.sum_equiv (Equiv.sigmaFiberEquiv (T.quotientSubgroupHom H).mapGeomEdge)
        (fun s ↦ ((T.restrictSubgroup H).cardGeomEdgeStabilizer s.2.1 : ℚ)⁻¹) _ (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    obtain ⟨d₀, rfl⟩ := (T.toSerreGraph.quotientGraph G).toGeomEdge_surjective z
    obtain ⟨e₀, rfl⟩ := T.toSerreGraph.quotientHom_mapE_surjective G d₀
    let _ : Fintype (DoubleCoset.Quotient (H : Set G) (MulAction.stabilizer G e₀)) :=
      Fintype.ofEquiv _ (T.geomEdgeFiberEquivDoubleCoset H e₀).symm
    rw [T.cardGeomEdgeStabilizer_toGeomEdge e₀, ← sum_inv_card_stabilizer_doubleCoset H e₀,
      finsum_eq_sum_of_fintype]
    refine (Fintype.sum_equiv (T.geomEdgeFiberEquivDoubleCoset H e₀) _ _ fun q ↦ ?_).symm
    conv_rhs => rw [← DoubleCoset.out_eq' q, geomEdgeFiberEquivDoubleCoset_mk]
    exact congrArg (fun n : ℕ ↦ (n : ℚ)⁻¹)
      ((T.restrictSubgroup H).cardGeomEdgeStabilizer_toGeomEdge (q.out • e₀)).symm

end Multiplicativity
end GTree

/-! ### Spanning-tree edge count and virtual free rank for graphs of finite groups -/

section VirtualFreeRank

private def lastTreeDart {Γ : SerreGraph.{u, v}} {a : Γ.V} :
    ∀ {b : Γ.V}, Γ.Path a b → b ≠ a → Γ.E
  | _, .nil, h => (h rfl).elim
  | _, .cons _ f, _ => f.1

private theorem tree_path_step {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree) (r : Γ.V) {e : Γ.E}
    (he : e ∈ T.darts) :
    T.path r (Γ.tgt e) = (T.path r (Γ.src e)).cons (Γ.dart e) ∨
      T.path r (Γ.src e) = (T.path r (Γ.tgt e)).cons (Quiver.reverse (Γ.dart e)) := by
  by_cases hred : SerreGraph.Path.IsReduced Γ ((T.path r (Γ.src e)).cons (Γ.dart e))
  · refine Or.inl (T.eq_path hred ?_).symm
    simp only [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton, SerreGraph.dart_val]
    rintro d (hd | rfl); exacts [T.mem_of_mem_darts_path hd, he]
  · right; rcases hp : T.path r (Γ.src e) with _ | @⟨b, _, q, f⟩
    · exact (hred (hp ▸ SerreGraph.Path.isReduced_toPath Γ (Γ.dart e))).elim
    · have hprev : SerreGraph.Path.IsReduced Γ (q.cons f) := hp ▸ T.isReduced_path r (Γ.src e)
      have hf : e = Γ.rev f.1 := Classical.byContradiction fun hne ↦
        hred (hp ▸ (SerreGraph.Path.isReduced_cons_cons Γ q f (Γ.dart e)).mpr
          ⟨hprev, by rwa [Γ.dart_val]⟩)
      have hf' : f.1 = Γ.rev e := by simpa only [Γ.rev_rev] using congrArg Γ.rev hf.symm
      obtain rfl : b = Γ.tgt e := by rw [← f.2.1, hf', Γ.src_rev]
      exact congrArg₂ Quiver.Path.cons (T.eq_path hprev.of_cons fun d hd ↦
        T.mem_of_mem_darts_path (a := r) (b := Γ.src e)
          (by rw [hp, SerreGraph.Path.darts_cons]; exact List.mem_append_left _ hd))
        (Subtype.ext (by rw [Γ.reverse_val, Γ.dart_val, hf']))

private theorem card_orientation_inter_spanningTree {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree)
    {O : Set Γ.E} (hO : Γ.IsOrientation O) [Finite Γ.V] :
    Nat.card ↥(O ∩ T.darts) + 1 = Nat.card Γ.V := by
  classical
  obtain ⟨⟨r⟩, -⟩ := Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)
  let toO : ∀ d : Γ.E, d ∈ T.darts → ↥(O ∩ T.darts) := fun d hd ↦
    if hdO : d ∈ O then ⟨d, hdO, hd⟩ else ⟨Γ.rev d, (hO.mem_rev_iff Γ d).mpr hdO, T.rev_mem d hd⟩
  have hspec : ∀ (v : Γ.V) (hv : v ≠ r), let d := lastTreeDart (T.path r v) hv
      d ∈ T.darts ∧ (T.path r v).length = (T.path r (Γ.src d)).length + 1 ∧ Γ.tgt d = v := by
    intro v hv; rcases hp : T.path r v with _ | @⟨b, _, q, f⟩; · exact (hv rfl).elim
    have hq : q = T.path r b := T.eq_path (hp ▸ T.isReduced_path r v).of_cons fun x hx ↦
      T.mem_of_mem_darts_path (a := r) (b := v)
        (by rw [hp, SerreGraph.Path.darts_cons]; exact List.mem_append_left _ hx)
    have hdf : lastTreeDart (q.cons f) hv = f.1 := rfl
    exact ⟨hdf ▸ T.mem_of_mem_darts_path (a := r) (b := v)
        (by rw [hp, SerreGraph.Path.darts_cons]; exact List.mem_append_right _ (by simp)),
      by rw [Quiver.Path.length_cons, hdf, ← f.2.1.symm, hq], hdf ▸ f.2.2⟩
  let φ : {v : Γ.V // v ≠ r} → ↥(O ∩ T.darts) := fun v ↦
    toO (lastTreeDart (T.path r v.1) v.2) (hspec v.1 v.2).1
  have hfar : ∀ e : ↥(O ∩ T.darts),
      (if (T.path r (Γ.src e.1)).length < (T.path r (Γ.tgt e.1)).length
        then Γ.tgt e.1 else Γ.src e.1) ≠ r := fun e ↦ by
    rcases tree_path_step T r e.2.2 with h1 | h2
    · have hlt : (T.path r (Γ.src e.1)).length < (T.path r (Γ.tgt e.1)).length := by simp [h1]
      rw [ite_eq_left hlt]; intro htr; rw [htr, T.path_self] at hlt; exact Nat.not_lt_zero _ hlt
    · have hlt : (T.path r (Γ.tgt e.1)).length < (T.path r (Γ.src e.1)).length := by simp [h2]
      rw [ite_eq_right (Nat.not_lt.mpr hlt.le)]; intro hsr; rw [hsr, T.path_self] at hlt
      exact Nat.not_lt_zero _ hlt
  let ψ : ↥(O ∩ T.darts) → {v : Γ.V // v ≠ r} := fun e ↦ ⟨_, hfar e⟩
  let heq : ↥(O ∩ T.darts) ≃ {v : Γ.V // v ≠ r} :=
    { toFun := ψ, invFun := φ
      left_inv := fun e ↦ Subtype.ext <| by
        rcases tree_path_step T r e.2.2 with h1 | h2
        · have hψ : (ψ e).1 = Γ.tgt e.1 := ite_eq_left (by simp [h1])
          have hld : ∀ (w : Γ.V) (_ : w = Γ.tgt e.1) (hw : w ≠ r),
              lastTreeDart (T.path r w) hw = e.1 := by rintro _ rfl _; simp [h1, lastTreeDart]
          change (toO (lastTreeDart (T.path r (ψ e).1) (ψ e).2)
            (hspec (ψ e).1 (ψ e).2).1).1 = e.1
          simp [toO, hld (ψ e).1 hψ (ψ e).2, e.2.1]
        · have hψ : (ψ e).1 = Γ.src e.1 := ite_eq_right (Nat.not_lt.mpr (by simp [h2]))
          have hld : ∀ (w : Γ.V) (_ : w = Γ.src e.1) (hw : w ≠ r),
              lastTreeDart (T.path r w) hw = Γ.rev e.1 := by rintro _ rfl _; simp [h2, lastTreeDart]
          change (toO (lastTreeDart (T.path r (ψ e).1) (ψ e).2)
            (hspec (ψ e).1 (ψ e).2).1).1 = e.1
          simp [toO, hld (ψ e).1 hψ (ψ e).2, hO.rev_notMem_of_mem Γ e.1 e.2.1]
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        obtain ⟨_, hlen, htgt⟩ := hspec v hv
        set d := lastTreeDart (T.path r v) hv
        by_cases hdO : d ∈ O
        · have hφ : (φ ⟨v, hv⟩).1 = d := by simp [φ, toO, d, hdO]
          change (if (T.path r (Γ.src (φ ⟨v, hv⟩).1)).length <
              (T.path r (Γ.tgt (φ ⟨v, hv⟩).1)).length then _ else _) = v
          rw [hφ, htgt, ite_eq_left (by omega)]
        · have hφ : (φ ⟨v, hv⟩).1 = Γ.rev d := by simp [φ, toO, d, hdO]
          change (if (T.path r (Γ.src (φ ⟨v, hv⟩).1)).length <
              (T.path r (Γ.tgt (φ ⟨v, hv⟩).1)).length then _ else _) = v
          rw [hφ, Γ.src_rev, Γ.tgt_rev, htgt, ite_eq_right (by omega)] }
  have := Fintype.ofFinite Γ.V; rw [Nat.card_congr heq]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
    Fintype.card_congr (Equiv.optionSubtypeNe r)

private theorem eulerChar_free_gTree {G : Type w} [Group G] (T : GTree.{u, v} G)
    [Finite (T.toSerreGraph.quotientGraph G).V] [Finite (T.toSerreGraph.quotientGraph G).E]
    [∀ x : T.V, Finite (MulAction.stabilizer G x)] [∀ e : T.E, Finite (MulAction.stabilizer G e)]
    (hfree : ∀ (g : G) (x : T.V), g • x = x → g = 1) :
    IsFreeGroup G ∧ ∃ hFG : Group.FG G, (1 : ℚ) - (@Group.rank G _ hFG : ℚ) = T.eulerChar := by
  classical
  have hsubV : ∀ x : T.V, Subsingleton (MulAction.stabilizer G x) := fun x ↦
    ⟨fun a b ↦ Subtype.ext ((hfree a.1 x a.2).trans (hfree b.1 x b.2).symm)⟩
  have hsubE : ∀ e : T.E, Subsingleton (MulAction.stabilizer G e) := fun e ↦
    ⟨fun a b ↦ Subtype.ext <| (hfree a.1 _ (by rw [← T.src_smul, a.2])).trans
      (hfree b.1 _ (by rw [← T.src_smul, b.2])).symm⟩
  let Δ := T.toSerreGraph.quotientGraph G
  obtain ⟨T_G⟩ :=
    Δ.exists_spanningTree (T.toSerreGraph.quotientGraph_connected G T.isTree.connected)
  obtain ⟨L⟩ := SerreGraph.exists_quotientLift T.toSerreGraph G T_G
  obtain ⟨O, hO⟩ := SerreGraph.exists_isOrientation Δ
  let iso : G ≃* FreeGroup ↥(O \ T_G.darts) := L.freeGroupEquiv T.isTree hO hfree
  have : Finite ↥(O \ T_G.darts) := Set.toFinite _
  have hFG : Group.FG G := (FreeGroupBasis.ofRepr iso).fg_iff_finite.mpr inferInstance
  have hrank : @Group.rank G _ hFG = Nat.card ↥(O \ T_G.darts) :=
    @FreeGroupBasis.rank_eq_nat_card _ G _ (FreeGroupBasis.ofRepr iso) hFG
  refine ⟨(FreeGroupBasis.ofRepr iso).isFreeGroup, hFG, ?_⟩
  have : Finite Δ.GeomEdge := Finite.of_surjective _ Δ.toGeomEdge_surjective
  let _ : Fintype Δ.V := Fintype.ofFinite _
  let _ : Fintype Δ.GeomEdge := Fintype.ofFinite _
  rw [T.eulerChar_def, hrank, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hcardV : ∀ v : Δ.V, TauCeti.cardStabilizerOnOrbit v = 1 := fun v ↦
    Quotient.inductionOn' v fun x ↦
      (TauCeti.cardStabilizerOnOrbit_mk x).trans (@Nat.card_unique _ ⟨1⟩ (hsubV x))
  have hcardE : ∀ y : Δ.GeomEdge, T.cardGeomEdgeStabilizer y = 1 := fun y ↦ by
    obtain ⟨d, rfl⟩ := Δ.toGeomEdge_surjective y
    obtain ⟨e, rfl⟩ := T.toSerreGraph.quotientHom_mapE_surjective G d
    exact (T.cardGeomEdgeStabilizer_toGeomEdge e).trans (@Nat.card_unique _ ⟨1⟩ (hsubE e))
  simp only [hcardV, hcardE, Nat.cast_one, inv_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
  have htree := card_orientation_inter_spanningTree T_G hO
  have hO_card : Nat.card ↥O = Nat.card Δ.GeomEdge := Nat.card_congr hO.geomEdgeEquiv
  have hpart : Nat.card ↥(O \ T_G.darts) + Nat.card ↥(O ∩ T_G.darts) = Nat.card ↥O := by
    let splitO : ↥O ≃ ↥(O \ T_G.darts) ⊕ ↥(O ∩ T_G.darts) :=
      { toFun := fun x ↦ if hx : x.1 ∈ T_G.darts then .inr ⟨x.1, x.2, hx⟩ else .inl ⟨x.1, x.2, hx⟩
        invFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
        left_inv := fun x ↦ by by_cases hx : x.1 ∈ T_G.darts <;> simp [hx]
        right_inv := fun s ↦ by rcases s with ⟨_, _, hxT⟩ | ⟨_, _, hxT⟩ <;> simp [hxT] }
    let _ : Fintype ↥O := Fintype.ofFinite _
    let _ : Fintype ↥(O \ T_G.darts) := Fintype.ofFinite _
    let _ : Fintype ↥(O ∩ T_G.darts) := Fintype.ofFinite _
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sum] using Fintype.card_congr splitO.symm
  have : (Nat.card Δ.GeomEdge : ℚ) + 1 =
      (Nat.card Δ.V : ℚ) + (Nat.card ↥(O \ T_G.darts) : ℚ) := by
    exact_mod_cast (by omega : Nat.card Δ.GeomEdge + 1 = Nat.card Δ.V + Nat.card ↥(O \ T_G.darts))
  linarith

namespace GraphOfGroups.π₁Tree

/-- Over a finite Serre graph `Γ` with finitely generated vertex groups, every finite-index
subgroup `K ≤ π₁Tree 𝔸 T` is finitely generated. -/
instance instFGOfFiniteIndex {Γ : SerreGraph.{u, v}} [Finite Γ.V] [Finite Γ.E]
    {𝔸 : GraphOfGroups.{u, v, w, x} Γ} [∀ v, Group.FG (𝔸.vertexGroup v)] {T : Set Γ.E}
    (K : Subgroup (π₁Tree 𝔸 T)) [K.FiniteIndex] : Group.FG K := by
  have : Group.FG (FreeGroup Γ.E) :=
    (FreeGroupBasis.ofFreeGroup Γ.E).fg_iff_finite.mpr inferInstance
  have : Group.FG (π₁Tree 𝔸 T) := Group.fg_of_surjective mk_surjective
  infer_instance

/-- **Virtual Free-Rank Formula for Finite Graphs of Finite Groups**: over any spanning tree `T₀`
of a finite connected Serre graph `Γ` and any graph of finite groups `𝔸`, every finite-index
torsion-free subgroup `K ≤ π₁Tree 𝔸 T₀.darts` is a finitely generated free group satisfying
`(1 : ℚ) - (Group.rank K : ℚ) = (K.index : ℚ) * 𝔸.eulerChar`. -/
theorem one_sub_rank_eq_index_mul_eulerChar {Γ : SerreGraph.{u, v}} [Finite Γ.V] [Finite Γ.E]
    (T₀ : Γ.SpanningTree) (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    [∀ v, Finite (𝔸.vertexGroup v)] [∀ y, Finite (𝔸.edgeGroup y)]
    (K : Subgroup (π₁Tree 𝔸 T₀.darts)) [K.FiniteIndex] [IsMulTorsionFree K] :
    IsFreeGroup K ∧ Group.FG K ∧
      (1 : ℚ) - (Group.rank K : ℚ) = (K.index : ℚ) * 𝔸.eulerChar := by
  classical
  obtain ⟨⟨a⟩, hpre⟩ := Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T₀⟩)
  let e := T₀.π₁Equivπ₁Tree a 𝔸
  let K₀ : Subgroup (π₁ 𝔸 a) := K.comap e.toMonoidHom
  let isoK : K₀ ≃* K :=
    { toFun := fun z ↦ ⟨e z.1, z.2⟩, invFun := fun k ↦ ⟨e.symm k.1, by simp [K₀, k.2]⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun k ↦ Subtype.ext (e.apply_symm_apply k.1)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (map_mul e z₁.1 z₂.1) }
  have hidx : K₀.index = K.index := Subgroup.index_comap_of_surjective K e.surjective
  have : K₀.FiniteIndex := ⟨hidx ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  have : IsMulTorsionFree K₀ := IsMulTorsionFree.of_not_isOfFinOrder fun z hne hfin ↦
    hne (isoK.injective ((isoK.toMonoidHom.isOfFinOrder hfin).eq_one'.trans (map_one isoK).symm))
  let T_BS := 𝔸.bassSerreGTree a
  have horbV : ∀ z₁ z₂ : T_BS.V, MulAction.orbitRel (π₁ 𝔸 a) T_BS.V z₁ z₂ ↔
      (𝔸.bassSerrePathProj a).mapV z₁ = (𝔸.bassSerrePathProj a).mapV z₂ := fun z₁ z₂ ↦
    MulAction.orbitRel_apply.trans <| MulAction.mem_orbit_iff.trans <|
      (exists_congr fun γ ↦ Iff.of_eq (congrArg (· = z₁)
        (𝔸.bassSerreToAut_smul_vertex a γ z₂))).trans
        ((𝔸.orbit_bassSerreVertex_eq_iff a z₂ z₁).trans eq_comm)
  have horbE : ∀ d₁ d₂ : T_BS.E, MulAction.orbitRel (π₁ 𝔸 a) T_BS.E d₁ d₂ ↔
      (𝔸.bassSerrePathProj a).mapE d₁ = (𝔸.bassSerrePathProj a).mapE d₂ := fun d₁ d₂ ↦
    MulAction.orbitRel_apply.trans <| MulAction.mem_orbit_iff.trans <|
      (exists_congr fun γ ↦ Iff.of_eq (congrArg (· = d₁)
        (𝔸.bassSerreToAut_smul_dart a γ d₂))).trans
        ((𝔸.orbit_bassSerreDart_eq_iff a d₂ d₁).trans eq_comm)
  let eqV : (T_BS.toSerreGraph.quotientGraph (π₁ 𝔸 a)).V ≃ Γ.V := Equiv.ofBijective
    (Quotient.liftOn' · (𝔸.bassSerrePathProj a).mapV fun _ _ h ↦ (horbV _ _).mp h)
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ h ↦ Quotient.sound' ((horbV _ _).mpr h),
     fun v ↦ let ⟨z, hz⟩ := 𝔸.bassSerreProj_mapV_surjective a hpre v; ⟨Quotient.mk'' z, hz⟩⟩
  let eqE : (T_BS.toSerreGraph.quotientGraph (π₁ 𝔸 a)).E ≃ Γ.E := Equiv.ofBijective
    (Quotient.liftOn' · (𝔸.bassSerrePathProj a).mapE fun _ _ h ↦ (horbE _ _).mp h)
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ h ↦ Quotient.sound' ((horbE _ _).mpr h),
     fun d₀ ↦ let ⟨d, hd⟩ := 𝔸.bassSerreProj_mapE_surjective a hpre d₀; ⟨Quotient.mk'' d, hd⟩⟩
  have : Finite (T_BS.toSerreGraph.quotientGraph (π₁ 𝔸 a)).V := Finite.of_equiv _ eqV.symm
  have : Finite (T_BS.toSerreGraph.quotientGraph (π₁ 𝔸 a)).E := Finite.of_equiv _ eqE.symm
  have : ∀ x : T_BS.V, Finite (MulAction.stabilizer (π₁ 𝔸 a) x) := fun x ↦
    have hfin : Finite (@MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerrePathGraph a).V _
        (𝔸.instMulActionBassSerreVertex a) x) := by
      let x₀ : (𝔸.bassSerrePathGraph a).V := x; change Finite (MulAction.stabilizer (π₁ 𝔸 a) x₀)
      induction x₀ using 𝔸.bassSerreVertex_induction_on a with | @h v p =>
      exact Finite.of_equiv (𝔸.vertexGroup v) (𝔸.stabilizerVertexEquiv a p).toEquiv
    @Finite.of_equiv _ _ hfin (Equiv.subtypeEquivRight fun γ ↦
      (𝔸.mem_stabilizer_bassSerreGTree_vertex_iff a x γ).symm)
  have : ∀ d : T_BS.E, Finite (MulAction.stabilizer (π₁ 𝔸 a) d) := fun d ↦
    have hfin : Finite (@MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerrePathGraph a).E _
        (𝔸.instMulActionBassSerreDart a) d) := by
      let d₀ : (𝔸.bassSerrePathGraph a).E := d; change Finite (MulAction.stabilizer (π₁ 𝔸 a) d₀)
      induction d₀ using 𝔸.bassSerreDart_induction_on a with | h e₀ p =>
      exact Finite.of_equiv (𝔸.edgeGroup (Γ.toGeomEdge e₀)) (𝔸.stabilizerDartEquiv a e₀ p).toEquiv
    @Finite.of_equiv _ _ hfin (Equiv.subtypeEquivRight fun γ ↦
      (𝔸.mem_stabilizer_bassSerreGTree_dart_iff a d γ).symm)
  let Δ := T_BS.toSerreGraph.quotientGraph (π₁ 𝔸 a)
  have hrev : ∀ q : Δ.E, eqE (Δ.rev q) = Γ.rev (eqE q) := fun q ↦
    Quotient.inductionOn' q fun d ↦ (𝔸.bassSerrePathProj a).map_rev d
  let eqGE : Δ.GeomEdge ≃ Γ.GeomEdge :=
    { toFun := SerreGraph.GeomEdge.lift Δ (fun q ↦ Γ.toGeomEdge (eqE q)) fun q ↦ by
        rw [hrev, Γ.toGeomEdge_rev]
      invFun := SerreGraph.GeomEdge.lift Γ (fun d ↦ Δ.toGeomEdge (eqE.symm d)) fun d ↦ by
        have hs : eqE.symm (Γ.rev d) = Δ.rev (eqE.symm d) :=
          eqE.injective (by rw [eqE.apply_symm_apply, hrev, eqE.apply_symm_apply])
        rw [hs, Δ.toGeomEdge_rev]
      left_inv := fun y ↦ by
        obtain ⟨q, rfl⟩ := Δ.toGeomEdge_surjective y
        rw [SerreGraph.GeomEdge.lift_toGeomEdge, SerreGraph.GeomEdge.lift_toGeomEdge,
          eqE.symm_apply_apply]
      right_inv := fun z ↦ by
        obtain ⟨d, rfl⟩ := Γ.toGeomEdge_surjective z
        rw [SerreGraph.GeomEdge.lift_toGeomEdge, SerreGraph.GeomEdge.lift_toGeomEdge,
          eqE.apply_symm_apply] }
  have hχBS : T_BS.eulerChar = 𝔸.eulerChar := by
    have : Finite Γ.GeomEdge := Finite.of_surjective _ Γ.toGeomEdge_surjective
    have : Finite Δ.GeomEdge := Finite.of_equiv _ eqGE.symm
    let _ : Fintype Γ.V := Fintype.ofFinite _
    let _ : Fintype Δ.V := Fintype.ofFinite _
    let _ : Fintype Γ.GeomEdge := Fintype.ofFinite _
    let _ : Fintype Δ.GeomEdge := Fintype.ofFinite _
    rw [GTree.eulerChar_def, GraphOfGroups.eulerChar_def,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]; congr 1
    · refine Fintype.sum_equiv eqV _ _ fun q ↦ ?_
      induction q using Quotient.inductionOn' with | h x =>
      rw [TauCeti.cardStabilizerOnOrbit_mk]; congr 2
      rw [← Nat.card_congr (Equiv.subtypeEquivRight fun γ ↦
        (𝔸.mem_stabilizer_bassSerreGTree_vertex_iff a x γ).symm)]
      let x₀ : (𝔸.bassSerrePathGraph a).V := x
      change Nat.card (MulAction.stabilizer (π₁ 𝔸 a) x₀) =
        Nat.card (𝔸.vertexGroup ((𝔸.bassSerrePathProj a).mapV x₀))
      induction x₀ using 𝔸.bassSerreVertex_induction_on a with | @h v p =>
      rw [GraphOfGroups.bassSerreProj_mapV_mk]
      exact Nat.card_congr (𝔸.stabilizerVertexEquiv a p).symm.toEquiv
    · refine Fintype.sum_equiv eqGE _ _ fun y ↦ ?_
      obtain ⟨q, rfl⟩ := Δ.toGeomEdge_surjective y
      induction q using Quotient.inductionOn' with | h d =>
      have hmk : eqGE (Δ.toGeomEdge (Quotient.mk'' d)) =
          Γ.toGeomEdge ((𝔸.bassSerrePathProj a).mapE d) :=
        SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ _
      rw [hmk, ← SerreGraph.quotientHom_mapE_def, T_BS.cardGeomEdgeStabilizer_toGeomEdge]; congr 2
      rw [← Nat.card_congr (Equiv.subtypeEquivRight fun γ ↦
        (𝔸.mem_stabilizer_bassSerreGTree_dart_iff a d γ).symm)]
      let d₀ : (𝔸.bassSerrePathGraph a).E := d
      change Nat.card (MulAction.stabilizer (π₁ 𝔸 a) d₀) =
        Nat.card (𝔸.edgeGroup (Γ.toGeomEdge ((𝔸.bassSerrePathProj a).mapE d₀)))
      induction d₀ using 𝔸.bassSerreDart_induction_on a with | h e₀ p =>
      rw [GraphOfGroups.bassSerreProj_mapE_mk]
      exact Nat.card_congr (𝔸.stabilizerDartEquiv a e₀ p).symm.toEquiv
  obtain ⟨hFree₀, hFG₀, hrank₀⟩ := eulerChar_free_gTree (T_BS.restrictSubgroup K₀) fun z x hzx ↦ by
    let x₀ : T_BS.V := x
    let zStab : MulAction.stabilizer (π₁ 𝔸 a) x₀ := ⟨z.1, hzx⟩
    have hfinG : IsOfFinOrder (zStab : π₁ 𝔸 a) :=
      Submonoid.isOfFinOrder_coe.mpr (isOfFinOrder_of_finite zStab)
    exact (Submonoid.isOfFinOrder_coe.mp hfinG : IsOfFinOrder z).eq_one'
  refine ⟨((@IsFreeGroup.basis K₀ _ hFree₀).map isoK).isFreeGroup, inferInstance, ?_⟩
  rw [← @Group.rank_congr K₀ K _ _ hFG₀ _ isoK, hrank₀, T_BS.eulerChar_restrictSubgroup K₀, hidx,
    hχBS]

end GraphOfGroups.π₁Tree
end VirtualFreeRank

/-! ### Non-vacuity witnesses for rational Euler characteristics -/

section EulerCharWitnesses

namespace SerreGraph

/-- The vertex type of `SerreGraph.segment` (`Bool`) is finite. -/
instance instFiniteSegmentV : Finite SerreGraph.segment.V :=
  inferInstanceAs (Finite Bool)

/-- The dart type of `SerreGraph.segment` (`Bool`) is finite. -/
instance instFiniteSegmentE : Finite SerreGraph.segment.E :=
  inferInstanceAs (Finite Bool)

end SerreGraph

namespace GraphOfGroups

/-- Vertex groups of `GraphOfGroups.segment` are finite whenever both endpoint groups are finite. -/
instance instFiniteSegmentVertexGroup {A B : Type w} {C : Type x}
    [Group A] [Group B] [Group C] [Finite A] [Finite B] (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) (v : SerreGraph.segment.V) :
    Finite ((GraphOfGroups.segment f g hf hg).vertexGroup v) := by
  cases v; exacts [inferInstanceAs (Finite A), inferInstanceAs (Finite B)]

/-- Edge groups of `GraphOfGroups.segment` are finite whenever `C` is finite. -/
instance instFiniteSegmentEdgeGroup {A B : Type w} {C : Type x}
    [Group A] [Group B] [Group C] [Finite C] (f : C →* A) (g : C →* B)
    (hf : Function.Injective f) (hg : Function.Injective g) (y : SerreGraph.segment.GeomEdge) :
    Finite ((GraphOfGroups.segment f g hf hg).edgeGroup y) := inferInstanceAs (Finite C)

end GraphOfGroups

/-- Negative rational Euler characteristic witness:
`Multiplicative (ZMod 2) ∗ Multiplicative (ZMod 3)` over `SerreGraph.segment` has Euler
characteristic `1 / 2 + 1 / 3 - 1 = -1 / 6 ≠ 0`. -/
theorem GraphOfGroups.eulerChar_segment_zmod_two_three :
    (GraphOfGroups.segment (1 : PUnit →* Multiplicative (ZMod 2))
      (1 : PUnit →* Multiplicative (ZMod 3)) (Function.injective_of_subsingleton _)
      (Function.injective_of_subsingleton _)).eulerChar = -1 / 6 := by
  let 𝔸 := GraphOfGroups.segment (1 : PUnit →* Multiplicative (ZMod 2))
    (1 : PUnit →* Multiplicative (ZMod 3))
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
  rw [GraphOfGroups.eulerChar_def]
  have hV : (∑ᶠ v : SerreGraph.segment.V, (Nat.card (𝔸.vertexGroup v) : ℚ)⁻¹) =
      (2 : ℚ)⁻¹ + (3 : ℚ)⁻¹ := by
    let _ : Fintype SerreGraph.segment.V := inferInstanceAs (Fintype Bool)
    rw [finsum_eq_sum_of_fintype]
    change (∑ b : Bool, (Nat.card (𝔸.vertexGroup b) : ℚ)⁻¹) = _; rw [Fintype.sum_bool]
    have h3 : Nat.card (𝔸.vertexGroup true) = 3 := by
      change Nat.card (Multiplicative (ZMod 3)) = 3
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have h2 : Nat.card (𝔸.vertexGroup false) = 2 := by
      change Nat.card (Multiplicative (ZMod 2)) = 2
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    rw [h3, h2]; ring
  have hE : (∑ᶠ y : SerreGraph.segment.GeomEdge, (Nat.card (𝔸.edgeGroup y) : ℚ)⁻¹) = 1 := by
    let _ : Fintype SerreGraph.segment.GeomEdge := Fintype.ofSubsingleton default
    rw [finsum_eq_sum_of_fintype, Finset.univ_unique, Finset.sum_singleton]
    have hp : Nat.card (𝔸.edgeGroup default) = 1 := Nat.card_unique (α := PUnit)
    rw [hp]; norm_num
  rw [hV, hE]; norm_num

namespace GTree

/-- The quotient graph of `GTree.point.{0, 0} G` has at most one vertex. -/
instance instSubsingletonPointQuotientV (G : Type w) [Group G] :
    Subsingleton ((GTree.point.{0, 0} G).toSerreGraph.quotientGraph G).V :=
  ⟨fun v₁ v₂ ↦ Quotient.inductionOn₂' v₁ v₂ fun x y ↦
    congrArg Quotient.mk'' (Subsingleton.elim x y)⟩

/-- The quotient graph of `GTree.point.{0, 0} G` has finitely many vertices. -/
instance instFinitePointQuotientV (G : Type w) [Group G] :
    Finite ((GTree.point.{0, 0} G).toSerreGraph.quotientGraph G).V := Finite.of_subsingleton

/-- The quotient graph of `GTree.point.{0, 0} G` has no darts (`IsEmpty`). -/
instance instIsEmptyPointQuotientE (G : Type w) [Group G] :
    IsEmpty ((GTree.point.{0, 0} G).toSerreGraph.quotientGraph G).E :=
  ⟨fun d ↦ let ⟨e, _⟩ := (GTree.point.{0, 0} G).toSerreGraph.quotientHom_mapE_surjective G d
    (GTree.point.{0, 0} G).isTree.isAcyclic.src_ne_tgt e (Subsingleton.elim _ _)⟩

end GTree

/-- Positive rational Euler characteristic witness: a finite cyclic group `Multiplicative (ZMod n)`
(`[NeZero n]`) acting on `GTree.point` has equivariant Euler characteristic `(n : ℚ)⁻¹ > 0`. -/
theorem GTree.eulerChar_point_zmod (n : ℕ) [NeZero n] :
    have : ∀ x : (GTree.point.{0, 0} (Multiplicative (ZMod n))).V,
        Finite (MulAction.stabilizer (Multiplicative (ZMod n)) x) := fun _ ↦ Subtype.finite
    have : ∀ e : (GTree.point.{0, 0} (Multiplicative (ZMod n))).E,
        Finite (MulAction.stabilizer (Multiplicative (ZMod n)) e) := fun _ ↦ Subtype.finite
    have : Finite ((GTree.point.{0, 0} (Multiplicative (ZMod n))).toSerreGraph.quotientGraph
        (Multiplicative (ZMod n))).E := Finite.of_subsingleton
    (GTree.point.{0, 0} (Multiplicative (ZMod n))).eulerChar = (n : ℚ)⁻¹ ∧
      0 < (GTree.point.{0, 0} (Multiplicative (ZMod n))).eulerChar := by
  let G := Multiplicative (ZMod n); let T := GTree.point.{0, 0} G
  have : ∀ x : T.V, Finite (MulAction.stabilizer G x) := fun _ ↦ Subtype.finite
  have : ∀ e : T.E, Finite (MulAction.stabilizer G e) := fun _ ↦ Subtype.finite
  have : Finite (T.toSerreGraph.quotientGraph G).E := Finite.of_subsingleton
  have : IsEmpty (T.toSerreGraph.quotientGraph G).GeomEdge :=
    ⟨fun y ↦ let ⟨d, _⟩ := (T.toSerreGraph.quotientGraph G).toGeomEdge_surjective y; isEmptyElim d⟩
  let v₀ : T.V := Classical.arbitrary T.V
  let hU : Unique (T.toSerreGraph.quotientGraph G).V :=
    ⟨⟨(T.toSerreGraph.quotientHom G).mapV v₀⟩, fun v ↦ Subsingleton.elim v _⟩
  let _ : Fintype (T.toSerreGraph.quotientGraph G).V := Fintype.ofFinite _
  let _ : Fintype (T.toSerreGraph.quotientGraph G).GeomEdge := Fintype.ofIsEmpty
  have heq : T.eulerChar = (n : ℚ)⁻¹ := by
    rw [GTree.eulerChar_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      @Finset.univ_unique _ _ hU, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty,
      sub_zero]
    change (TauCeti.cardStabilizerOnOrbit ((T.toSerreGraph.quotientHom G).mapV v₀) : ℚ)⁻¹ = _
    rw [SerreGraph.quotientHom_mapV_def, TauCeti.cardStabilizerOnOrbit_mk,
      show MulAction.stabilizer G v₀ = ⊤ from eq_top_iff.mpr fun _ _ ↦ Subsingleton.elim _ _,
      Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
  exact ⟨heq, heq ▸ inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))⟩

end EulerCharWitnesses
end TauCeti
end
