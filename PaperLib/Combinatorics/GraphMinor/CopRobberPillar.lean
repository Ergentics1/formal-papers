module

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber
public import PaperLib.Combinatorics.SimpleGraph.HomDistinguishing

import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.Monotonicity
import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.OddomorphismPullback
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Homomorphism-Distinguishing Closure of Placement Cops-and-Robber Classes

This module connects the vertex-robber `q`-placement `k`-cops-and-robber game
(`PaperLib.Combinatorics.GraphMinor.PlacementCopRobber`) to homomorphism indistinguishability
and homomorphism-distinguishing closure (`PaperLib.Combinatorics.SimpleGraph.HomDistinguishing`):

1. **Degenerate and unit parameter regimes**:
   - `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin_zero_left` and
     `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin_zero_right`: for `k = 0` or
     `q = 0`, `(k, q)`-cop-win graphs coincide with empty-vertex graphs and form a
     homomorphism-distinguishing closed class.
   - `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin_one_left` and
     `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin_one_right`: for `(1, q)` with
     `1 ≤ q` and `(k, 1)` with `1 ≤ k`, `(k, q)`-cop-win graphs coincide with edgeless graphs and
     form a homomorphism-distinguishing closed class.
   - `SimpleGraph.isHomDistinguishingClosed_isMonVertexPlacementCopWin_zero_left`,
     `SimpleGraph.isHomDistinguishingClosed_isMonVertexPlacementCopWin_zero_right`,
     `SimpleGraph.isHomDistinguishingClosed_isMonVertexPlacementCopWin_one_left`, and
     `SimpleGraph.isHomDistinguishingClosed_isMonVertexPlacementCopWin_one_right`: the matching
     monotone boundary regimes.
2. **Obstructions and hypothesis-sharpness counterexamples**:
   - `SimpleGraph.not_isHomDistinguishingClosed_of_not_empty`: any graph class omitting the empty
     graph fails to be homomorphism-distinguishing closed.
   - `SimpleGraph.not_isHomDistinguishingClosed_nonempty_bot` and
     `SimpleGraph.not_isHomDistinguishingClosed_nonempty_isVertexPlacementCopWin`: excluding the
     empty vertex set from edgeless graphs or from `(k, q)`-cop-win graphs destroys
     homomorphism-distinguishing closure.
   - `SimpleGraph.not_isHomDistinguishingClosed_card_le_one`: even when the empty graph is
     retained, the order-bounded class `Nat.card U ≤ 1` fails to be homomorphism-distinguishing
     closed.
3. **Fluck–Seppelt–Spitzer theorem and consequences**:
   - `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin`: following Fluck, Seppelt,
     and Spitzer (CSL 2024) and Adler and Fluck (2024), for `1 ≤ k` and `1 ≤ q` the class of
     non-monotone `(k, q)`-cop-win finite simple graphs is homomorphism-distinguishing closed via
     Cai–Fürer–Immerman constructions, `ZMod 2` homomorphism-count linear algebra, oddomorphism
     pullback, and monotonicity of the placement cops-and-robber game.
   - Consequences extending closure to all `k, q : ℕ`
     (`SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin_all`), transferring closure
     across finite-graph equivalences
     (`SimpleGraph.isHomDistinguishingClosed_of_iff_isVertexPlacementCopWin`,
     `SimpleGraph.isHomDistinguishingClosed_of_iff_isVertexPlacementCopWin_all`), establishing
     closure for the simultaneous-move formulation
     (`SimpleGraph.isHomDistinguishingClosed_isSimVertexPlacementCopWin`), and providing
     cross-universe distinguishing witnesses
     (`SimpleGraph.distinguish_of_not_isVertexPlacementCopWin`,
     `SimpleGraph.exists_distinguish_completeGraph_fin3_of_two_le`).

## Main declarations

* `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin_zero_left`,
  `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin_zero_right`,
  `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin_one_left`,
  `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin_one_right`.
* `SimpleGraph.isHomDistinguishingClosed_isMonVertexPlacementCopWin_zero_left`,
  `SimpleGraph.isHomDistinguishingClosed_isMonVertexPlacementCopWin_zero_right`,
  `SimpleGraph.isHomDistinguishingClosed_isMonVertexPlacementCopWin_one_left`,
  `SimpleGraph.isHomDistinguishingClosed_isMonVertexPlacementCopWin_one_right`.
* `SimpleGraph.not_isHomDistinguishingClosed_of_not_empty`,
  `SimpleGraph.not_isHomDistinguishingClosed_nonempty_bot`,
  `SimpleGraph.not_isHomDistinguishingClosed_nonempty_isVertexPlacementCopWin`,
  `SimpleGraph.not_isHomDistinguishingClosed_card_le_one`.
* `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin`,
  `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin_all`,
  `SimpleGraph.isHomDistinguishingClosed_of_iff_isVertexPlacementCopWin`,
  `SimpleGraph.isHomDistinguishingClosed_of_iff_isVertexPlacementCopWin_all`,
  `SimpleGraph.isHomDistinguishingClosed_isSimVertexPlacementCopWin`,
  `SimpleGraph.distinguish_of_not_isVertexPlacementCopWin`,
  `SimpleGraph.exists_distinguish_completeGraph_fin3_of_two_le`.

-/

public section

namespace SimpleGraph

/-! ### 1. Boundary Regimes -/

section BoundaryRegimes

universe u

/-- For `k = 0` and any placement budget `q`, the class of `(0, q)`-cop-win graphs in the
non-monotone vertex-robber placement game is homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isVertexPlacementCopWin_zero_left {q : ℕ} :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsVertexPlacementCopWin G 0 q) :=
  isHomDistinguishingClosed_isEmpty.of_iff fun F ↦
    (isVertexPlacementCopWin_zero_left_iff F).symm

/-- For any cop cap `k` and `q = 0` placements, the class of `(k, 0)`-cop-win graphs in the
non-monotone vertex-robber placement game is homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isVertexPlacementCopWin_zero_right {k : ℕ} :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsVertexPlacementCopWin G k 0) :=
  isHomDistinguishingClosed_isEmpty.of_iff fun F ↦
    (isVertexPlacementCopWin_zero_right_iff F).symm

/-- For `k = 1` cop and `1 ≤ q` placements, the class of `(1, q)`-cop-win graphs in the
non-monotone vertex-robber placement game coincides with edgeless graphs and is
homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isVertexPlacementCopWin_one_left {q : ℕ} (hq : 1 ≤ q) :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsVertexPlacementCopWin G 1 q) :=
  isHomDistinguishingClosed_bot.of_iff fun F ↦
    (isVertexPlacementCopWin_one_left_iff hq F).symm

/-- For `1 ≤ k` cops and `q = 1` placement, the class of `(k, 1)`-cop-win graphs in the
non-monotone vertex-robber placement game coincides with edgeless graphs and is
homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isVertexPlacementCopWin_one_right {k : ℕ} (hk : 1 ≤ k) :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsVertexPlacementCopWin G k 1) :=
  isHomDistinguishingClosed_bot.of_iff fun F ↦
    (isVertexPlacementCopWin_one_right_iff hk F).symm

/-- For `k = 0` and any placement budget `q`, the class of monotone `(0, q)`-cop-win graphs is
homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isMonVertexPlacementCopWin_zero_left {q : ℕ} :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsMonVertexPlacementCopWin G 0 q) :=
  isHomDistinguishingClosed_isEmpty.of_iff fun F ↦
    (isMonVertexPlacementCopWin_zero_left_iff F).symm

/-- For any cop cap `k` and `q = 0` placements, the class of monotone `(k, 0)`-cop-win graphs is
homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isMonVertexPlacementCopWin_zero_right {k : ℕ} :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsMonVertexPlacementCopWin G k 0) :=
  isHomDistinguishingClosed_isEmpty.of_iff fun F ↦
    (isMonVertexPlacementCopWin_zero_right_iff F).symm

/-- For `k = 1` cop and `1 ≤ q` placements, the class of monotone `(1, q)`-cop-win graphs is
homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isMonVertexPlacementCopWin_one_left {q : ℕ} (hq : 1 ≤ q) :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsMonVertexPlacementCopWin G 1 q) :=
  isHomDistinguishingClosed_bot.of_iff fun F ↦
    (isMonVertexPlacementCopWin_one_left_iff hq F).symm

/-- For `1 ≤ k` cops and `q = 1` placement, the class of monotone `(k, 1)`-cop-win graphs is
homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isMonVertexPlacementCopWin_one_right {k : ℕ} (hk : 1 ≤ k) :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsMonVertexPlacementCopWin G k 1) :=
  isHomDistinguishingClosed_bot.of_iff fun F ↦
    (isMonVertexPlacementCopWin_one_right_iff hk F).symm

end BoundaryRegimes

/-! ### 2. Obstructions and Hypothesis-Sharpness Counterexamples -/

section Sharpness

universe u

/-- Any graph class `ℱ` that omits the empty simple graph `(⊥ : SimpleGraph (ULift.{u} Empty))`
fails to be homomorphism-distinguishing closed, because every target graph receives exactly one
homomorphism from the empty graph. -/
theorem not_isHomDistinguishingClosed_of_not_empty
    (ℱ : ∀ {U : Type u}, SimpleGraph U → Prop)
    (h : ¬ ℱ (⊥ : SimpleGraph (ULift.{u} Empty))) :
    ¬ IsHomDistinguishingClosed.{u} ℱ := by
  intro hclosed
  rw [isHomDistinguishingClosed_iff] at hclosed
  obtain ⟨_, _, _, _, G, H, -, hne⟩ := hclosed (⊥ : SimpleGraph (ULift.{u} Empty)) h
  exact hne (by rw [Nat.card_unique, Nat.card_unique])

/-- The class of nonempty edgeless graphs (`G = ⊥ ∧ Nonempty U`) is not homomorphism-distinguishing
closed, demonstrating that vacuous cop-win membership of the empty graph is essential in the unit
regimes `(1, q)` and `(k, 1)`. -/
theorem not_isHomDistinguishingClosed_nonempty_bot :
    ¬ IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ G = ⊥ ∧ Nonempty U) :=
  not_isHomDistinguishingClosed_of_not_empty _ fun ⟨_, ⟨x⟩⟩ ↦ isEmptyElim x

/-- Restricting `(k, q)`-cop-win graphs to nonempty vertex sets destroys homomorphism-distinguishing
closure for every pair of parameters `(k, q)`. -/
theorem not_isHomDistinguishingClosed_nonempty_isVertexPlacementCopWin (k q : ℕ) :
    ¬ IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ Nonempty U ∧ IsVertexPlacementCopWin G k q) :=
  not_isHomDistinguishingClosed_of_not_empty _ fun ⟨⟨x⟩, _⟩ ↦ isEmptyElim x

/-- Even when the empty graph is included, the class of graphs on at most one vertex
(`Nat.card U ≤ 1`) is not homomorphism-distinguishing closed: agreement on the `1`-vertex edgeless
graph forces equal vertex cardinalities and hence equal homomorphism counts from the `2`-vertex
edgeless graph. -/
theorem not_isHomDistinguishingClosed_card_le_one :
    ¬ IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (_ : SimpleGraph U) ↦ Nat.card U ≤ 1) := by
  intro hclosed
  rw [isHomDistinguishingClosed_iff] at hclosed
  let U₂ := ULift.{u} (Fin 2)
  let F₂ : SimpleGraph U₂ := ⊥
  have hnot : ¬ Nat.card U₂ ≤ 1 := by
    rw [Nat.card_ulift, Nat.card_fin]
    decide
  obtain ⟨V, W, _, _, G, H, hInd, hne⟩ := hclosed F₂ hnot
  let U₁ := ULift.{u} (Fin 1)
  let F₁ : SimpleGraph U₁ := ⊥
  have hcard₁ : Nat.card U₁ = 1 := by
    rw [Nat.card_ulift, Nat.card_fin]
  have hVW := hInd.eq_card_of_mem (F := F₁) hcard₁.le
  rw [card_bot_hom, card_bot_hom, hcard₁, pow_one, pow_one] at hVW
  apply hne
  rw [card_bot_hom, card_bot_hom, hVW]

end Sharpness

/-! ### 3. Fluck–Seppelt–Spitzer Theorem and Consequences -/

section FluckSeppeltSpitzer

universe u v

/-- **Fluck–Seppelt–Spitzer Theorem** (CSL 2024): for integers `k ≥ 1` and `q ≥ 1`, the class
of finite graphs on which `k` cops have a (not necessarily monotone) winning strategy in the
vertex-robber `q`-placement `k`-cops-and-robber game is homomorphism distinguishing closed. -/
theorem isHomDistinguishingClosed_isVertexPlacementCopWin
    {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsVertexPlacementCopWin G k q) := by
  classical
  rw [isHomDistinguishingClosed_iff]
  intro U _ F hnF
  have hcomp_not : ¬ ∀ C : F.ConnectedComponent, C.toSimpleGraph.IsVertexPlacementCopWin k q :=
    fun h ↦ hnF ((isVertexPlacementCopWin_iff_forall_connectedComponent F k q).mpr h)
  push Not at hcomp_not
  obtain ⟨C₀, hC₀⟩ := hcomp_not
  let F₀ : SimpleGraph C₀ := C₀.toSimpleGraph
  have hF₀_conn : F₀.Connected := C₀.connected_toSimpleGraph
  have hF₀_ne_bot : F₀ ≠ ⊥ := fun hbot ↦
    hC₀ (isVertexPlacementCopWin_of_eq_bot hk hq hbot)
  have hF₀_adj : ∃ u₀ w₀ : C₀, F₀.Adj u₀ w₀ := by
    by_contra! h
    apply hF₀_ne_bot
    ext a b
    exact iff_false_intro (h a b)
  obtain ⟨u₀, _, _⟩ := hF₀_adj
  let _ : Fintype C₀ := Fintype.ofFinite C₀
  let G₀ := PaperLib.SimpleGraph.cfiGraph F₀ (0 : C₀ → ZMod 2)
  let H₀ := PaperLib.SimpleGraph.cfiGraph F₀ (Pi.single u₀ (1 : ZMod 2))
  let N : ℕ := Nat.card U
  let K : SimpleGraph (Fin N) := completeGraph (Fin N)
  let V : Type u := PaperLib.SimpleGraph.CFIVertex F₀ (0 : C₀ → ZMod 2) ⊕ Fin N
  let W : Type u := PaperLib.SimpleGraph.CFIVertex F₀ (Pi.single u₀ (1 : ZMod 2)) ⊕ Fin N
  have _ : Finite V :=
    inferInstanceAs (Finite (PaperLib.SimpleGraph.CFIVertex F₀ (0 : C₀ → ZMod 2) ⊕ Fin N))
  have _ : Finite W :=
    inferInstanceAs
      (Finite (PaperLib.SimpleGraph.CFIVertex F₀ (Pi.single u₀ (1 : ZMod 2)) ⊕ Fin N))
  let G : SimpleGraph V := G₀ ⊕g K
  let H : SimpleGraph W := H₀ ⊕g K
  have hInd₀ : IsHomIndistinguishable
      (fun {X : Type u} (A : SimpleGraph X) ↦ A.IsVertexPlacementCopWin k q) G₀ H₀ := by
    refine isHomIndistinguishable_of_connectedComponent
      (fun A hA C ↦ hA.connectedComponent C) ?_
    intro X _ A _ hA
    by_contra hne
    obtain ⟨A', hle, φ, _, hodd⟩ :=
      exists_isOddomorphism_of_card_hom_cfiGraph_ne (Ne.symm hne)
    have hA'_win : A'.IsVertexPlacementCopWin k q := hA.anti hle
    have hA'_mon : A'.IsMonVertexPlacementCopWin k q :=
      (isVertexPlacementCopWin_iff_isMonVertexPlacementCopWin A' k q).mp hA'_win
    exact hC₀ (hA'_mon.isVertexPlacementCopWin_of_isOddomorphism hodd hF₀_conn)
  have hInd : IsHomIndistinguishable
      (fun {X : Type u} (A : SimpleGraph X) ↦ A.IsVertexPlacementCopWin k q) G H :=
    isHomIndistinguishable_sum_right K (fun A hA C ↦ hA.connectedComponent C) hInd₀
  have hlt : Nat.card (F →g H) < Nat.card (F →g G) := by
    refine card_hom_sum_right_lt_of_connectedComponents F K ?_ ?_ ?_
    · intro C
      exact card_hom_cfiGraph_le F₀ C.toSimpleGraph (Pi.single u₀ (1 : ZMod 2))
    · intro C
      let _ : Fintype U := Fintype.ofFinite U
      let _ : Fintype C := Fintype.ofFinite C
      have hcard_le : Fintype.card C ≤ N := by
        dsimp [N]
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective (fun x : C ↦ x.1) Subtype.coe_injective
      let f : C → Fin N := fun x ↦ Fin.castLE hcard_le (Fintype.equivFin C x)
      have hf : Function.Injective f :=
        (Fin.castLE_injective hcard_le).comp (Fintype.equivFin C).injective
      have _ : Nonempty (C.toSimpleGraph →g K) := ⟨⟨f, fun {a b} hab ↦ hf.ne hab.ne⟩⟩
      exact Nat.card_pos
    · exact ⟨C₀, card_hom_cfiGraph_lt_self F₀ u₀⟩
  exact ⟨V, W, inferInstance, inferInstance, G, H, hInd, hlt.ne.symm⟩

/-- For all natural numbers `k` and `q` (combining the degenerate `k = 0` and `q = 0` boundary
regimes with `SimpleGraph.isHomDistinguishingClosed_isVertexPlacementCopWin`), the class of
non-monotone `(k, q)`-cop-win graphs is homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isVertexPlacementCopWin_all (k q : ℕ) :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsVertexPlacementCopWin G k q) := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact isHomDistinguishingClosed_isVertexPlacementCopWin_zero_left
  · rcases eq_or_ne q 0 with rfl | hq
    · exact isHomDistinguishingClosed_isVertexPlacementCopWin_zero_right
    · exact isHomDistinguishingClosed_isVertexPlacementCopWin
        (Nat.one_le_iff_ne_zero.mpr hk) (Nat.one_le_iff_ne_zero.mpr hq)

/-- Any graph class `ℱ` that coincides on finite simple graphs with `IsVertexPlacementCopWin` at
parameters `1 ≤ k` and `1 ≤ q` is homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_of_iff_isVertexPlacementCopWin
    {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (ℱ : ∀ {U : Type u}, SimpleGraph U → Prop)
    (hℱ : ∀ {U : Type u} [Finite U] (G : SimpleGraph U),
      ℱ G ↔ IsVertexPlacementCopWin G k q) :
    IsHomDistinguishingClosed.{u} ℱ :=
  (isHomDistinguishingClosed_isVertexPlacementCopWin hk hq).of_iff fun F ↦ (hℱ F).symm

/-- Any graph class `ℱ` that coincides on finite simple graphs with `IsVertexPlacementCopWin` at
arbitrary parameters `k, q : ℕ` is homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_of_iff_isVertexPlacementCopWin_all (k q : ℕ)
    (ℱ : ∀ {U : Type u}, SimpleGraph U → Prop)
    (hℱ : ∀ {U : Type u} [Finite U] (G : SimpleGraph U),
      ℱ G ↔ IsVertexPlacementCopWin G k q) :
    IsHomDistinguishingClosed.{u} ℱ :=
  (isHomDistinguishingClosed_isVertexPlacementCopWin_all k q).of_iff fun F ↦ (hℱ F).symm

/-- For all `k, q : ℕ`, the simultaneous removal-and-placement `(k, q)`-cop-win class
(`SimpleGraph.IsSimVertexPlacementCopWin`) is homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isSimVertexPlacementCopWin (k q : ℕ) :
    IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ IsSimVertexPlacementCopWin G k q) :=
  isHomDistinguishingClosed_of_iff_isVertexPlacementCopWin_all k q _
    fun _ ↦ isSimVertexPlacementCopWin_iff

/-- Cross-universe distinguishing witness: for any `k, q : ℕ` and any finite simple graph `F` in
universe `v` on which `k` cops do not win the `q`-placement game, there exist finite simple graphs
`G` and `H` in universe `u` that agree on homomorphism counts from all `(k, q)`-cop-win graphs yet
have different homomorphism counts from `F`. -/
theorem distinguish_of_not_isVertexPlacementCopWin {k q : ℕ}
    {U : Type v} [Finite U] {F : SimpleGraph U}
    (hnF : ¬ IsVertexPlacementCopWin F k q) :
    ∃ (V W : Type u) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      IsHomIndistinguishable
        (fun {X : Type v} (A : SimpleGraph X) ↦ IsVertexPlacementCopWin A k q) G H ∧
      Nat.card (F →g G) ≠ Nat.card (F →g H) :=
  (isHomDistinguishingClosed_isVertexPlacementCopWin_all.{u} k q).distinguish_of_iso_invariant
    (fun e ↦ e.isVertexPlacementCopWin_iff) F hnF

/-- Concrete non-degenerate separation witness: for every placement budget `q ≥ 2`, there exist
finite simple graphs `G` and `H` in universe `u` that are homomorphism indistinguishable over all
`(2, q)`-cop-win graphs (in particular having equal `3`-vertex path homomorphism counts
`Nat.card (pathGraph 3 →g G) = Nat.card (pathGraph 3 →g H)`) while having different triangle
homomorphism counts `Nat.card (completeGraph (Fin 3) →g G) ≠ Nat.card (completeGraph (Fin 3) →g H)`.
-/
theorem exists_distinguish_completeGraph_fin3_of_two_le {q : ℕ} (hq : 2 ≤ q) :
    ∃ (V W : Type u) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      IsHomIndistinguishable
        (fun {X : Type v} (A : SimpleGraph X) ↦ IsVertexPlacementCopWin A 2 q) G H ∧
      Nat.card (pathGraph 3 →g G) = Nat.card (pathGraph 3 →g H) ∧
      Nat.card (completeGraph (Fin 3) →g G) ≠ Nat.card (completeGraph (Fin 3) →g H) := by
  obtain ⟨V, W, hV, hW, G, H, hInd, hne⟩ :=
    distinguish_of_not_isVertexPlacementCopWin.{u, 0} (k := 2) (q := q)
      not_isVertexPlacementCopWin_completeGraph_fin3
  have hP₃ : (pathGraph 3).IsVertexPlacementCopWin 2 q :=
    isVertexPlacementCopWin_pathGraph_three.mono_placements hq
  have hInd' : IsHomIndistinguishable
      (fun {X : Type v} (A : SimpleGraph X) ↦ IsVertexPlacementCopWin A 2 q) G H :=
    hInd.of_iso_invariant fun e ↦ e.isVertexPlacementCopWin_iff
  exact ⟨V, W, hV, hW, G, H, hInd', hInd.eq_card_of_mem hP₃, hne⟩

end FluckSeppeltSpitzer

end SimpleGraph
