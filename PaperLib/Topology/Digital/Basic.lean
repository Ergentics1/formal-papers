/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Digital.Continuity

/-!
# Digital Dominance, Normal Products, Digital Isomorphisms, and Digital Function Spaces

This module develops the unified structural layer of graph-based digital topology on top of
`PaperLib.Topology.Digital.GridAdjacency` (`SimpleGraph.digitalGridGraph`,
`SimpleGraph.digitalIntervalGraph`) and `PaperLib.Topology.Digital.Continuity`
(`SimpleGraph.DigitalContinuous`, `SimpleGraph.DigitalContinuousMap`,
`SimpleGraph.IsDigitalConnected`):

1. **Adjacency dominance and $u$-normal / strong products**:
   `PaperLib.SimpleGraph.Digital.DigitalDominates`, `PaperLib.SimpleGraph.Digital.npProd`,
   `PaperLib.SimpleGraph.Digital.npProd_adj_iff_encard`,
   `PaperLib.SimpleGraph.Digital.not_npProd_adj_infinite`,
   `PaperLib.SimpleGraph.Digital.strongPi`, `PaperLib.SimpleGraph.Digital.finConcatEquiv`,
   `PaperLib.SimpleGraph.Digital.kongAdjStrongProd_le_comap`,
   `PaperLib.SimpleGraph.Digital.kongAdjStrongProdIso`,
   `PaperLib.SimpleGraph.Digital.kongAdjInduceStrongProdIso`, and the counterexample
   `PaperLib.SimpleGraph.Digital.not_kongAdj_two_one_strongProd_eq` showing that non-maximal
   `c_1` grid products fail to equal the strong product.
2. **Digital isomorphisms (bundled and unbundled)**: `PaperLib.SimpleGraph.Digital.DigitalIso`,
   its canonical equivalence
   `PaperLib.SimpleGraph.Digital.DigitalIso.equivIso : DigitalIso κ μ ≃ (κ ≃g μ)`, and the
   unified unbundled predicate `PaperLib.SimpleGraph.Digital.IsDigitalIso` with metric and
   neighborhood preservation.
3. **Digital function spaces and exponential law**: `PaperLib.SimpleGraph.Digital.digitalFnGraph`
   on `SimpleGraph.DigitalContinuousMap κ μ`,
   `PaperLib.SimpleGraph.Digital.DigitalContinuousMap.uncurry` /
   `PaperLib.SimpleGraph.Digital.DigitalContinuousMap.curry`,
   `PaperLib.SimpleGraph.Digital.digitalFnCurryIso`,
   `PaperLib.SimpleGraph.Digital.digitalFnCurryDigitalIso`, and evaluation/composition continuity.
4. **Digital interval path spaces**: `PaperLib.SimpleGraph.Digital.DigitalIntervalPath`,
   `PaperLib.SimpleGraph.Digital.pathSpaceGraph`, `PaperLib.SimpleGraph.Digital.constPath`,
   `PaperLib.SimpleGraph.Digital.reversePath`, `PaperLib.SimpleGraph.Digital.padPathRight`,
   `PaperLib.SimpleGraph.Digital.concatPath`, `PaperLib.SimpleGraph.Digital.mapPath`, and
   `PaperLib.SimpleGraph.Digital.exists_intervalPath_iff_reachable` /
   `PaperLib.SimpleGraph.Digital.connected_iff_exists_intervalPath`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* G. T. Herman, *Geometry of Digital Spaces*, Birkhäuser, Boston, 1998,
  DOI `10.1007/978-1-4612-4136-2`.
* R. Klette and A. Rosenfeld, *Digital Geometry: Geometric Methods for Digital Picture Analysis*,
  Morgan Kaufmann, San Francisco, CA, 2004, ISBN `1-55860-861-3`.
* L. Boxer, "Digital Products, Wedges, and Covering Spaces", *J. Math. Imaging Vis.* **25**
  (2006), 159–171, DOI `10.1007/s10851-006-9698-5`.
* G. Lupton, J. Oprea, and N. A. Scoville, "Homotopy Theory in Digital Topology",
  *Discrete Comput. Geom.* **67** (2021), 112–165, DOI `10.1007/s00454-021-00336-x`.
-/

public section

namespace PaperLib.SimpleGraph.Digital

open _root_.SimpleGraph
open PaperLib.GrundyDomination (strongProd_adj)

/-! ### 1. Adjacency Dominance, Normal Products, and Maximal Kong Products -/

section DominanceAndNormalProduct

/-- Boxer's adjacency dominance relation $\kappa \ge_d \mu$ on a common vertex type `V`: every
$\kappa$-adjacent pair is also $\mu$-adjacent. -/
@[expose] def DigitalDominates {V : Type*} (κ μ : SimpleGraph V) : Prop :=
  ∀ ⦃a a' : V⦄, κ.Adj a a' → μ.Adj a a'

/-- Definitional unfolding of `PaperLib.SimpleGraph.Digital.DigitalDominates`. -/
theorem digitalDominates_def {V : Type*} (κ μ : SimpleGraph V) :
    DigitalDominates κ μ = (∀ ⦃a a' : V⦄, κ.Adj a a' → μ.Adj a a') := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.Digital.DigitalDominates`. -/
@[grind =] theorem digitalDominates_iff {V : Type*} {κ μ : SimpleGraph V} :
    DigitalDominates κ μ ↔ ∀ ⦃a a' : V⦄, κ.Adj a a' → μ.Adj a a' := Iff.rfl

/-- `DigitalDominates κ μ` is equivalent to subgraph inclusion `κ ≤ μ`. -/
theorem digitalDominates_iff_le {V : Type*} {κ μ : SimpleGraph V} :
    DigitalDominates κ μ ↔ κ ≤ μ := Iff.rfl

/-- Reflexivity of `PaperLib.SimpleGraph.Digital.DigitalDominates`. -/
theorem DigitalDominates.refl {V : Type*} (κ : SimpleGraph V) : DigitalDominates κ κ :=
  fun _ _ h ↦ h

/-- Transitivity of `PaperLib.SimpleGraph.Digital.DigitalDominates`. -/
theorem DigitalDominates.trans {V : Type*} {κ₁ κ₂ κ₃ : SimpleGraph V}
    (h₁₂ : DigitalDominates κ₁ κ₂) (h₂₃ : DigitalDominates κ₂ κ₃) : DigitalDominates κ₁ κ₃ :=
  fun _ _ h ↦ h₂₃ (h₁₂ h)

/-- Antisymmetry of `PaperLib.SimpleGraph.Digital.DigitalDominates`. -/
theorem DigitalDominates.antisymm {V : Type*} {κ μ : SimpleGraph V}
    (h₁ : DigitalDominates κ μ) (h₂ : DigitalDominates μ κ) : κ = μ := le_antisymm h₁ h₂

/-- On $\mathbb{Z}^r$, `digitalGridGraph r p₁` is dominated by `digitalGridGraph r p₂` whenever
`p₁ ≤ p₂`. -/
theorem digitalDominates_kongAdj_of_le {r p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    DigitalDominates (digitalGridGraph r p₁) (digitalGridGraph r p₂) := digitalGridGraph_mono h

/-- Boxer's generalized normal product $\mathrm{NP}_u(G)$ of an indexed family of simple graphs
`G : (i : ι) → SimpleGraph (V i)`: two distinct tuples `x` and `y` are adjacent iff each
coordinate satisfies `(G i).AdjOrEq (x i) (y i)` and the set `{i : ι | (G i).Adj (x i) (y i)}` is
finite with cardinality at most `u`. -/
@[expose] def npProd {ι : Type*} {V : ι → Type*} (u : ℕ) (G : (i : ι) → SimpleGraph (V i)) :
    SimpleGraph ((i : ι) → V i) where
  Adj x y := x ≠ y ∧ (∀ i, (G i).AdjOrEq (x i) (y i)) ∧
    {i : ι | (G i).Adj (x i) (y i)}.Finite ∧
    Set.ncard {i : ι | (G i).Adj (x i) (y i)} ≤ u
  symm := ⟨fun x y ⟨hne, hall, hfin, hcard⟩ ↦ ⟨hne.symm, fun i ↦ adjOrEq_symm (hall i), by
    have hset : {i : ι | (G i).Adj (y i) (x i)} = {i : ι | (G i).Adj (x i) (y i)} := by
      ext i; exact (G i).adj_comm _ _
    rw [hset]
    exact ⟨hfin, hcard⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.Digital.npProd`. -/
theorem npProd_def {ι : Type*} {V : ι → Type*} (u : ℕ) (G : (i : ι) → SimpleGraph (V i))
    (x y : (i : ι) → V i) :
    (npProd u G).Adj x y =
      (x ≠ y ∧ (∀ i, (G i).AdjOrEq (x i) (y i)) ∧
        {i : ι | (G i).Adj (x i) (y i)}.Finite ∧
        Set.ncard {i : ι | (G i).Adj (x i) (y i)} ≤ u) := rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.Digital.npProd`. -/
@[grind =] theorem npProd_adj {ι : Type*} {V : ι → Type*} {u : ℕ}
    {G : (i : ι) → SimpleGraph (V i)} {x y : (i : ι) → V i} :
    (npProd u G).Adj x y ↔
      x ≠ y ∧ (∀ i, (G i).AdjOrEq (x i) (y i)) ∧
        {i : ι | (G i).Adj (x i) (y i)}.Finite ∧
        Set.ncard {i : ι | (G i).Adj (x i) (y i)} ≤ u := Iff.rfl

/-- Extended-cardinality characterization of adjacency in `PaperLib.SimpleGraph.Digital.npProd`:
finiteness and `Set.ncard ≤ u` combine into `Set.encard ≤ u`. -/
theorem npProd_adj_iff_encard {ι : Type*} {V : ι → Type*} {u : ℕ}
    {G : (i : ι) → SimpleGraph (V i)} {x y : (i : ι) → V i} :
    (npProd u G).Adj x y ↔
      x ≠ y ∧ (∀ i, (G i).AdjOrEq (x i) (y i)) ∧
        Set.encard {i : ι | (G i).Adj (x i) (y i)} ≤ u := by
  constructor
  · rintro ⟨hne, hall, hfin, hcard⟩
    refine ⟨hne, hall, ?_⟩
    rw [← hfin.cast_ncard_eq]
    exact Nat.cast_le.mpr hcard
  · rintro ⟨hne, hall, henc⟩
    obtain ⟨hfin, n₀, hn₀, hn₀le⟩ := Set.encard_le_coe_iff.mp henc
    refine ⟨hne, hall, hfin, ?_⟩
    rw [Set.ncard_def, hn₀]
    exact hn₀le

/-- Whenever infinitely many coordinates are adjacent, `x` and `y` are not adjacent in
`PaperLib.SimpleGraph.Digital.npProd`. -/
theorem not_npProd_adj_of_infinite {ι : Type*} {V : ι → Type*} {u : ℕ}
    {G : (i : ι) → SimpleGraph (V i)} {x y : (i : ι) → V i}
    (h : {i : ι | (G i).Adj (x i) (y i)}.Infinite) : ¬ (npProd u G).Adj x y :=
  fun ⟨_, _, hfin, _⟩ ↦ h hfin

/-- On an infinite index type such as `ℕ`, tuples differing in infinitely many adjacent
coordinates are never adjacent in `PaperLib.SimpleGraph.Digital.npProd`. -/
theorem not_npProd_adj_infinite (u : ℕ) :
    ¬ (npProd u (fun _ : ℕ ↦ (⊤ : SimpleGraph Bool))).Adj (fun _ ↦ false) (fun _ ↦ true) := by
  refine not_npProd_adj_of_infinite ?_
  have huniv : {i : ℕ | (⊤ : SimpleGraph Bool).Adj false true} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ by simp
  exact huniv ▸ Set.infinite_univ

/-- The indexed strong (normal) product `strongPi G` of a family of simple graphs
`G : (i : ι) → SimpleGraph (V i)`: two distinct tuples are adjacent iff every coordinate is
adjacent or equal in its factor. -/
@[expose] def strongPi {ι : Type*} {V : ι → Type*} (G : (i : ι) → SimpleGraph (V i)) :
    SimpleGraph ((i : ι) → V i) where
  Adj x y := x ≠ y ∧ ∀ i, (G i).AdjOrEq (x i) (y i)
  symm := ⟨fun _ _ ⟨hne, hall⟩ ↦ ⟨hne.symm, fun i ↦ adjOrEq_symm (hall i)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.Digital.strongPi`. -/
theorem strongPi_def {ι : Type*} {V : ι → Type*} (G : (i : ι) → SimpleGraph (V i))
    (x y : (i : ι) → V i) : (strongPi G).Adj x y = (x ≠ y ∧ ∀ i, (G i).AdjOrEq (x i) (y i)) := rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.Digital.strongPi`. -/
@[grind =] theorem strongPi_adj {ι : Type*} {V : ι → Type*} {G : (i : ι) → SimpleGraph (V i)}
    {x y : (i : ι) → V i} :
    (strongPi G).Adj x y ↔ x ≠ y ∧ ∀ i, (G i).AdjOrEq (x i) (y i) := Iff.rfl

/-- Reflexive adjacency in `strongPi G` factors coordinatewise into `AdjOrEq` in each `G i`. -/
@[grind =] theorem strongPi_adjOrEq_iff {ι : Type*} {V : ι → Type*}
    {G : (i : ι) → SimpleGraph (V i)} {x y : (i : ι) → V i} :
    (strongPi G).AdjOrEq x y ↔ ∀ i, (G i).AdjOrEq (x i) (y i) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [adjOrEq_iff, strongPi_adj, hxy]

/-- Monotonicity of `npProd` in the parameter `u`. -/
theorem npProd_mono {ι : Type*} {V : ι → Type*} {u₁ u₂ : ℕ} (h : u₁ ≤ u₂)
    (G : (i : ι) → SimpleGraph (V i)) : npProd u₁ G ≤ npProd u₂ G :=
  fun _ _ ⟨hne, hall, hfin, hcard⟩ ↦ ⟨hne, hall, hfin, hcard.trans h⟩

/-- Every edge of `npProd u G` is an edge of `strongPi G`. -/
theorem npProd_le_strongPi {ι : Type*} {V : ι → Type*} (u : ℕ)
    (G : (i : ι) → SimpleGraph (V i)) : npProd u G ≤ strongPi G :=
  fun _ _ ⟨hne, hall, _⟩ ↦ ⟨hne, hall⟩

/-- On a finite index type `ι` with `Nat.card ι ≤ u`, `npProd u G` coincides with `strongPi G`. -/
theorem npProd_eq_strongPi_of_card_le {ι : Type*} [Finite ι] {V : ι → Type*} {u : ℕ}
    (G : (i : ι) → SimpleGraph (V i)) (h : Nat.card ι ≤ u) : npProd u G = strongPi G := by
  refine le_antisymm (npProd_le_strongPi u G) fun x y ⟨hne, hall⟩ ↦
    ⟨hne, hall, Set.toFinite _, ?_⟩
  exact ((Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (Set.ncard_univ ι)).trans h

/-- On `Fin n`, the maximal normal product `npProd n G` equals `strongPi G`. -/
@[simp] theorem npProd_fin_eq_strongPi {n : ℕ} {V : Fin n → Type*}
    (G : (i : Fin n) → SimpleGraph (V i)) : npProd n G = strongPi G :=
  npProd_eq_strongPi_of_card_le G (by simp)

/-- Graph isomorphism `strongPi (fun _ : Fin 2 ↦ κ) ≃g κ ⊠ κ` via `finTwoArrowEquiv`. -/
@[expose, simps!, simps toEquiv]
def strongPiFinTwoIso {A : Type*} (κ : SimpleGraph A) :
    strongPi (fun _ : Fin 2 ↦ κ) ≃g κ ⊠ κ where
  toEquiv := finTwoArrowEquiv A
  map_rel_iff' {x y} := by
    rw [strongProd_adj, strongPi_adj, ← (finTwoArrowEquiv A).injective.ne_iff, Fin.forall_fin_two]
    simp only [finTwoArrowEquiv_apply, adjOrEq_iff]; tauto

/-- Graph isomorphism `npProd 1 (fun _ : Fin 2 ↦ κ) ≃g κ □ κ` via `finTwoArrowEquiv`. -/
@[expose, simps!, simps toEquiv]
def npProdOneFinTwoIso {A : Type*} (κ : SimpleGraph A) :
    npProd 1 (fun _ : Fin 2 ↦ κ) ≃g κ □ κ where
  toEquiv := finTwoArrowEquiv A
  map_rel_iff' {x y} := by
    rw [boxProd_adj, npProd_adj, Fin.forall_fin_two]
    simp only [adjOrEq_iff]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h1, h0⟩)
      · change κ.Adj (x 0) (y 0) at h0; change x 1 = y 1 at h1
        refine ⟨fun h ↦ κ.ne_of_adj h0 (congrFun h 0), ⟨Or.inl h0, Or.inr h1⟩,
          Set.toFinite _, ?_⟩
        have hsub : {i : Fin 2 | κ.Adj (x i) (y i)} ⊆ {0} := by
          intro i hi; fin_cases i
          · simp
          · exfalso; have hi' : κ.Adj (x 1) (y 1) := hi; rw [← h1] at hi'
            exact κ.loopless.irrefl (x 1) hi'
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton 0)
      · change κ.Adj (x 1) (y 1) at h1; change x 0 = y 0 at h0
        refine ⟨fun h ↦ κ.ne_of_adj h1 (congrFun h 1), ⟨Or.inr h0, Or.inl h1⟩,
          Set.toFinite _, ?_⟩
        have hsub : {i : Fin 2 | κ.Adj (x i) (y i)} ⊆ {1} := by
          intro i hi; fin_cases i
          · exfalso; have hi' : κ.Adj (x 0) (y 0) := hi; rw [← h0] at hi'
            exact κ.loopless.irrefl (x 0) hi'
          · simp
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton 1)
    · rintro ⟨hne, ⟨h0, h1⟩, _, hcard⟩
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exfalso
        have huniv : {i : Fin 2 | κ.Adj (x i) (y i)} = Set.univ := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [huniv, Set.ncard_univ, Nat.card_fin] at hcard; omega
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h1, h0⟩
      · exfalso; apply hne; ext i; fin_cases i <;> assumption

/-- Canonical coordinate concatenation equivalence
`((Fin r₁ → α) × (Fin r₂ → α)) ≃ (Fin (r₁ + r₂) → α)`. -/
@[expose] def finConcatEquiv {α : Type*} (r₁ r₂ : ℕ) :
    ((Fin r₁ → α) × (Fin r₂ → α)) ≃ (Fin (r₁ + r₂) → α) where
  toFun p := Fin.addCases p.1 p.2
  invFun z := (fun i ↦ z (Fin.castAdd r₂ i), fun j ↦ z (Fin.natAdd r₁ j))
  left_inv p := Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp)
  right_inv z := by
    ext k
    exact Fin.addCases (m := r₁) (n := r₂)
      (motive := fun k ↦
        Fin.addCases (fun i ↦ z (Fin.castAdd r₂ i)) (fun j ↦ z (Fin.natAdd r₁ j)) k = z k)
      (fun i ↦ by simp) (fun j ↦ by simp) k

@[simp, grind =] theorem finConcatEquiv_apply {α : Type*} (r₁ r₂ : ℕ)
    (p : (Fin r₁ → α) × (Fin r₂ → α)) :
    finConcatEquiv r₁ r₂ p = Fin.addCases p.1 p.2 := rfl

/-- Evaluating `finConcatEquiv r₁ r₂ p` on a left coordinate `Fin.castAdd r₂ i` yields
`p.1 i`. -/
theorem finConcatEquiv_apply_castAdd {α : Type*} (r₁ r₂ : ℕ)
    (p : (Fin r₁ → α) × (Fin r₂ → α)) (i : Fin r₁) :
    finConcatEquiv r₁ r₂ p (Fin.castAdd r₂ i) = p.1 i := by simp

/-- Evaluating `finConcatEquiv r₁ r₂ p` on a right coordinate `Fin.natAdd r₁ j` yields
`p.2 j`. -/
theorem finConcatEquiv_apply_natAdd {α : Type*} (r₁ r₂ : ℕ)
    (p : (Fin r₁ → α) × (Fin r₂ → α)) (j : Fin r₂) :
    finConcatEquiv r₁ r₂ p (Fin.natAdd r₁ j) = p.2 j := by simp

@[simp, grind =] theorem finConcatEquiv_symm_apply {α : Type*} (r₁ r₂ : ℕ)
    (z : Fin (r₁ + r₂) → α) :
    (finConcatEquiv r₁ r₂).symm z =
      (fun i ↦ z (Fin.castAdd r₂ i), fun j ↦ z (Fin.natAdd r₁ j)) := rfl

/-- **Kong–Boxer general product inclusion**: for any parameters `p₁, p₂`, the strong product
`digitalGridGraph r₁ p₁ ⊠ digitalGridGraph r₂ p₂` embeds as a subgraph of
`(digitalGridGraph (r₁ + r₂) (p₁ + p₂)).comap (finConcatEquiv r₁ r₂)`. -/
theorem kongAdjStrongProd_le_comap (r₁ r₂ p₁ p₂ : ℕ) :
    digitalGridGraph r₁ p₁ ⊠ digitalGridGraph r₂ p₂ ≤
      (digitalGridGraph (r₁ + r₂) (p₁ + p₂)).comap (finConcatEquiv r₁ r₂) := by
  intro p q hpq
  rw [strongProd_adj] at hpq
  rcases hpq with ⟨hne, h1, h2⟩
  rw [comap_adj, digitalGridGraph_adj_iff_card]
  have h1_coords : (∀ i : Fin r₁, (p.1 i - q.1 i).natAbs ≤ 1) ∧
      (Finset.univ.filter fun i : Fin r₁ ↦ (p.1 i - q.1 i).natAbs = 1).card ≤ p₁ := by
    rcases h1 with heq | hadj
    · refine ⟨fun i ↦ by simp [heq], ?_⟩
      simp [heq]
    · exact (digitalGridGraph_adj_iff_card.mp hadj).2
  have h2_coords : (∀ j : Fin r₂, (p.2 j - q.2 j).natAbs ≤ 1) ∧
      (Finset.univ.filter fun j : Fin r₂ ↦ (p.2 j - q.2 j).natAbs = 1).card ≤ p₂ := by
    rcases h2 with heq | hadj
    · refine ⟨fun j ↦ by simp [heq], ?_⟩
      simp [heq]
    · exact (digitalGridGraph_adj_iff_card.mp hadj).2
  refine ⟨(finConcatEquiv r₁ r₂).injective.ne hne, fun k ↦ ?_, ?_⟩
  · exact Fin.addCases (m := r₁) (n := r₂)
      (motive := fun k ↦ (finConcatEquiv r₁ r₂ p k - finConcatEquiv r₁ r₂ q k).natAbs ≤ 1)
      (fun i ↦ by simpa using h1_coords.1 i)
      (fun j ↦ by simpa using h2_coords.1 j) k
  · simp only [Finset.card_filter, Fin.sum_univ_add,
      finConcatEquiv_apply_castAdd, finConcatEquiv_apply_natAdd]
    have hc1 := h1_coords.2
    have hc2 := h2_coords.2
    rw [Finset.card_filter] at hc1 hc2
    exact Nat.add_le_add hc1 hc2

/-- **Boxer–Karaca maximal Kong product isomorphism**: the strong product of the maximal Kong
grid graphs `digitalGridGraph r₁ r₁` and `digitalGridGraph r₂ r₂` is isomorphic via
`finConcatEquiv r₁ r₂` to
`digitalGridGraph (r₁ + r₂) (r₁ + r₂)`. -/
@[expose, simps!, simps toEquiv]
def kongAdjStrongProdIso (r₁ r₂ : ℕ) :
    (digitalGridGraph r₁ r₁ ⊠ digitalGridGraph r₂ r₂) ≃g digitalGridGraph (r₁ + r₂) (r₁ + r₂) where
  toEquiv := finConcatEquiv r₁ r₂
  map_rel_iff' {p q} := by
    rw [digitalGridGraph_self_adj, strongProd_adj, (finConcatEquiv r₁ r₂).injective.ne_iff]
    refine and_congr_right fun _ ↦ ?_
    have hsplit : (∀ k : Fin (r₁ + r₂),
        (finConcatEquiv r₁ r₂ p k - finConcatEquiv r₁ r₂ q k).natAbs ≤ 1) ↔
        (∀ i : Fin r₁, (p.1 i - q.1 i).natAbs ≤ 1) ∧
          (∀ j : Fin r₂, (p.2 j - q.2 j).natAbs ≤ 1) :=
      ⟨fun hk ↦ ⟨fun i ↦ by simpa using hk (Fin.castAdd r₂ i),
        fun j ↦ by simpa using hk (Fin.natAdd r₁ j)⟩,
      fun ⟨h1, h2⟩ k ↦ Fin.addCases (m := r₁) (n := r₂)
        (motive := fun k ↦ (finConcatEquiv r₁ r₂ p k - finConcatEquiv r₁ r₂ q k).natAbs ≤ 1)
        (fun i ↦ by simpa using h1 i) (fun j ↦ by simpa using h2 j) k⟩
    rw [hsplit, ← digitalGridGraph_self_adjOrEq_iff, ← digitalGridGraph_self_adjOrEq_iff,
      adjOrEq_iff, adjOrEq_iff]
    tauto

/-- Subset version of the Boxer–Karaca maximal Kong product isomorphism for induced digital images
`A ⊆ ℤ^{r₁}` and `B ⊆ ℤ^{r₂}` under maximal Kong adjacencies. -/
@[expose] def kongAdjInduceStrongProdIso {r₁ r₂ : ℕ} (A : Set (Fin r₁ → ℤ))
    (B : Set (Fin r₂ → ℤ)) :
    ((digitalGridGraph r₁ r₁).induce A ⊠ (digitalGridGraph r₂ r₂).induce B) ≃g
      (digitalGridGraph (r₁ + r₂) (r₁ + r₂)).induce (finConcatEquiv r₁ r₂ '' (A ×ˢ B)) where
  toEquiv :=
    { toFun := fun pq ↦
        ⟨finConcatEquiv r₁ r₂ (pq.1.1, pq.2.1), ⟨(pq.1.1, pq.2.1), ⟨pq.1.2, pq.2.2⟩, rfl⟩⟩
      invFun := fun z ↦
        have hz : (finConcatEquiv r₁ r₂).symm z.1 ∈ A ×ˢ B := by
          rcases z.2 with ⟨w, hw, hzw⟩
          rw [← hzw]; simpa only [Equiv.symm_apply_apply] using hw
        (⟨((finConcatEquiv r₁ r₂).symm z.1).1, hz.1⟩,
          ⟨((finConcatEquiv r₁ r₂).symm z.1).2, hz.2⟩)
      left_inv := fun pq ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
      right_inv := fun z ↦ Subtype.ext ((finConcatEquiv r₁ r₂).apply_symm_apply z.1) }
  map_rel_iff' {pq₁ pq₂} := by
    change (digitalGridGraph (r₁ + r₂) (r₁ + r₂)).Adj
        (kongAdjStrongProdIso r₁ r₂ (pq₁.1.1, pq₁.2.1))
        (kongAdjStrongProdIso r₁ r₂ (pq₂.1.1, pq₂.2.1)) ↔
      ((digitalGridGraph r₁ r₁).induce A ⊠ (digitalGridGraph r₂ r₂).induce B).Adj pq₁ pq₂
    rw [(kongAdjStrongProdIso r₁ r₂).map_rel_iff]
    simp only [strongProd_adj, ne_eq, Prod.ext_iff, Subtype.ext_iff, induce_adj]

@[simp] theorem kongAdjInduceStrongProdIso_coe_apply {r₁ r₂ : ℕ} (A : Set (Fin r₁ → ℤ))
    (B : Set (Fin r₂ → ℤ)) (pq : A × B) :
    ((kongAdjInduceStrongProdIso A B pq : finConcatEquiv r₁ r₂ '' (A ×ˢ B)) :
      Fin (r₁ + r₂) → ℤ) = finConcatEquiv r₁ r₂ (pq.1.1, pq.2.1) := rfl

private lemma mem_unitCube_fin_two_cases {x : Fin 2 → ℤ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℤ) 1) :
    x = ![0, 0] ∨ x = ![1, 0] ∨ x = ![0, 1] ∨ x = ![1, 1] := by
  have h0 : x 0 = 0 ∨ x 0 = 1 := by have := hx 0; rw [Set.mem_Icc] at this; omega
  have h1 : x 1 = 0 ∨ x 1 = 1 := by have := hx 1; rw [Set.mem_Icc] at this; omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]

/-- **Sharpness of the maximal-parameter hypothesis in the Kong product formula**: for
`(r₁, p₁) = (2, 1)` and `(r₂, p₂) = (1, 1)`, even on the finite connected unit cubes
`A = [0, 1]_ℤ^2` and `B = [0, 1]_ℤ^1`, the points `p = (![0, 0], ![0])` and `q = (![1, 1], ![0])`
are adjacent in `(digitalGridGraph 3 2).comap (finConcatEquiv 2 1)` (`c_{1 + 1}` on `ℤ^3`) yet
not adjacent in `digitalGridGraph 2 1 ⊠ digitalGridGraph 1 1`. -/
theorem not_kongAdj_two_one_strongProd_eq :
    let A : Set (Fin 2 → ℤ) := {x | ∀ i, x i ∈ Set.Icc 0 1}
    let B : Set (Fin 1 → ℤ) := {y | ∀ i, y i ∈ Set.Icc 0 1}
    let p : (Fin 2 → ℤ) × (Fin 1 → ℤ) := (![0, 0], ![0])
    let q : (Fin 2 → ℤ) × (Fin 1 → ℤ) := (![1, 1], ![0])
    ((digitalGridGraph 2 1).induce A).Connected ∧
      ((digitalGridGraph 1 1).induce B).Connected ∧
      p.1 ∈ A ∧ p.2 ∈ B ∧ q.1 ∈ A ∧ q.2 ∈ B ∧
      ((digitalGridGraph 3 2).comap (finConcatEquiv 2 1)).Adj p q ∧
      ¬ (digitalGridGraph 2 1 ⊠ digitalGridGraph 1 1).Adj p q ∧
      digitalGridGraph 2 1 ⊠ digitalGridGraph 1 1 ≠
        (digitalGridGraph 3 2).comap (finConcatEquiv 2 1) := by
  intro A B p q
  have hp1 : p.1 ∈ A := fun i ↦ by fin_cases i <;> simp [p]
  have hp2 : p.2 ∈ B := fun i ↦ by fin_cases i; simp [p]
  have hq1 : q.1 ∈ A := fun i ↦ by fin_cases i <;> simp [q]
  have hq2 : q.2 ∈ B := fun i ↦ by fin_cases i; simp [q]
  have hconnA : ((digitalGridGraph 2 1).induce A).Connected := by
    let v00 : A := ⟨![0, 0], hp1⟩
    let v10 : A := ⟨![1, 0], fun i ↦ by fin_cases i <;> simp⟩
    let v01 : A := ⟨![0, 1], fun i ↦ by fin_cases i <;> simp⟩
    let v11 : A := ⟨![1, 1], hq1⟩
    have hadj10 : ((digitalGridGraph 2 1).induce A).Adj v00 v10 := by
      rw [induce_adj, digitalGridGraph_one, intLatticeGraph_adj]
      change ∑ i : Fin 2, |![(0 : ℤ), 0] i - ![1, 0] i| = 1; decide
    have hadj01 : ((digitalGridGraph 2 1).induce A).Adj v00 v01 := by
      rw [induce_adj, digitalGridGraph_one, intLatticeGraph_adj]
      change ∑ i : Fin 2, |![(0 : ℤ), 0] i - ![0, 1] i| = 1; decide
    have hadj11 : ((digitalGridGraph 2 1).induce A).Adj v10 v11 := by
      rw [induce_adj, digitalGridGraph_one, intLatticeGraph_adj]
      change ∑ i : Fin 2, |![(1 : ℤ), 0] i - ![1, 1] i| = 1; decide
    have hreach : ∀ u : A, ((digitalGridGraph 2 1).induce A).Reachable v00 u := by
      intro u
      rcases mem_unitCube_fin_two_cases u.2 with hu | hu | hu | hu
      · have heq : u = v00 := Subtype.ext hu; rw [heq]
      · have heq : u = v10 := Subtype.ext hu; rw [heq]; exact hadj10.reachable
      · have heq : u = v01 := Subtype.ext hu; rw [heq]; exact hadj01.reachable
      · have heq : u = v11 := Subtype.ext hu
        rw [heq]; exact hadj10.reachable.trans hadj11.reachable
    exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨v00⟩ }
  have hconnB : ((digitalGridGraph 1 1).induce B).Connected := by
    let w0 : B := ⟨![0], hp2⟩
    let w1 : B := ⟨![1], fun i ↦ by fin_cases i; simp⟩
    have hadjw : ((digitalGridGraph 1 1).induce B).Adj w0 w1 := by
      rw [induce_adj, digitalGridGraph_one, intLatticeGraph_adj]
      change ∑ i : Fin 1, |![(0 : ℤ)] i - ![1] i| = 1; decide
    have hreachB : ∀ u : B, ((digitalGridGraph 1 1).induce B).Reachable w0 u := by
      intro u
      have hu0 : u.1 0 = 0 ∨ u.1 0 = 1 := by have := u.2 0; rw [Set.mem_Icc] at this; omega
      rcases hu0 with hu0 | hu0
      · have heq : u = w0 := Subtype.ext (by ext i; fin_cases i; exact hu0); rw [heq]
      · have heq : u = w1 := Subtype.ext (by ext i; fin_cases i; exact hu0)
        rw [heq]; exact hadjw.reachable
    exact { preconnected := fun u v ↦ (hreachB u).symm.trans (hreachB v), nonempty := ⟨w0⟩ }
  have hadjComap : ((digitalGridGraph 3 2).comap (finConcatEquiv 2 1)).Adj p q := by
    rw [comap_adj, digitalGridGraph_adj_iff_card]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hpq : p = q := (finConcatEquiv 2 1).injective h
      have h0 : (0 : ℤ) = 1 := by simpa [p, q] using congrFun (congrArg Prod.fst hpq) 0
      omega
    · change ∀ k : Fin 3,
        (finConcatEquiv (α := ℤ) 2 1 (![0, 0], ![0]) k -
          finConcatEquiv (α := ℤ) 2 1 (![1, 1], ![0]) k).natAbs ≤ 1
      decide
    · change (Finset.univ.filter fun k : Fin 3 ↦
        (finConcatEquiv (α := ℤ) 2 1 (![0, 0], ![0]) k -
          finConcatEquiv (α := ℤ) 2 1 (![1, 1], ![0]) k).natAbs = 1).card ≤ 2
      decide
  have hnotStrong : ¬ (digitalGridGraph 2 1 ⊠ digitalGridGraph 1 1).Adj p q := by
    rw [strongProd_adj]
    rintro ⟨_, h1, _⟩
    rcases h1 with heq | hadj
    · have h0 : (0 : ℤ) = 1 := by simpa [p, q] using congrFun heq 0
      omega
    · rw [digitalGridGraph_one, intLatticeGraph_adj] at hadj
      revert hadj
      change ¬ (∑ i : Fin 2, |![(0 : ℤ), 0] i - ![1, 1] i| = 1); decide
  refine ⟨hconnA, hconnB, hp1, hp2, hq1, hq2, hadjComap, hnotStrong, fun heq ↦ hnotStrong ?_⟩
  rwa [heq]

end DominanceAndNormalProduct

section DominanceAndPiContinuity

/-- Codomain weakening of `SimpleGraph.DigitalContinuous` along `DigitalDominates μ₁ μ₂`. -/
theorem digitalContinuous_of_digitalDominates_right {A B : Type*} {κ : SimpleGraph A}
    {μ₁ μ₂ : SimpleGraph B} (hdom : DigitalDominates μ₁ μ₂) {h : A → B}
    (hh : κ.DigitalContinuous μ₁ h) : κ.DigitalContinuous μ₂ h :=
  hh.mono_cod hdom

/-- Domain strengthening of `SimpleGraph.DigitalContinuous` along `DigitalDominates κ₁ κ₂`. -/
theorem digitalContinuous_of_digitalDominates_left {A B : Type*} {κ₁ κ₂ : SimpleGraph A}
    {μ : SimpleGraph B} (hdom : DigitalDominates κ₁ κ₂) {h : A → B}
    (hh : κ₂.DigitalContinuous μ h) : κ₁.DigitalContinuous μ h :=
  hh.mono_dom hdom

/-- Coordinatewise digital continuity into a strong Pi graph `strongPi G`. -/
theorem digitalContinuous_piMk {A ι : Type*} {V : ι → Type*} {κ : SimpleGraph A}
    {G : (i : ι) → SimpleGraph (V i)} {f : (i : ι) → A → V i}
    (hf : ∀ i, κ.DigitalContinuous (G i) (f i)) :
    κ.DigitalContinuous (strongPi G) (fun a i ↦ f i a) :=
  digitalContinuous_iff_adjOrEq.mpr fun _ _ ha ↦
    strongPi_adjOrEq_iff.mpr fun i ↦ (hf i).adjOrEq ha

/-- Evaluation at coordinate `i` is digitally continuous from `strongPi G` to `G i`. -/
theorem digitalContinuous_piEval {ι : Type*} {V : ι → Type*} (G : (i : ι) → SimpleGraph (V i))
    (i : ι) : (strongPi G).DigitalContinuous (G i) (fun x ↦ x i) :=
  digitalContinuous_iff_adjOrEq.mpr fun _ _ ha ↦ (strongPi_adj.mp ha).2 i

/-- Coordinatewise map `fun x i ↦ f i (x i)` is digitally continuous on `strongPi`. -/
theorem digitalContinuous_piMap {ι : Type*} {V W : ι → Type*}
    {G : (i : ι) → SimpleGraph (V i)} {H : (i : ι) → SimpleGraph (W i)}
    {f : (i : ι) → V i → W i} (hf : ∀ i, (G i).DigitalContinuous (H i) (f i)) :
    (strongPi G).DigitalContinuous (strongPi H) (fun x i ↦ f i (x i)) :=
  digitalContinuous_piMk fun i ↦ (hf i).comp (digitalContinuous_piEval G i)

end DominanceAndPiContinuity


/-! ### 2. Bundled and Unbundled Digital Isomorphisms -/

section DigitalIsomorphisms

/-- Bundled digital $(\kappa, \mu)$-isomorphism: a bijection `A ≃ B` that is digitally continuous
in both directions. -/
@[ext] structure DigitalIso {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    extends A ≃ B where
  /-- Forward bijection is digitally continuous. -/
  digitalContinuous_toFun : κ.DigitalContinuous μ toFun
  /-- Inverse bijection is digitally continuous. -/
  digitalContinuous_invFun : μ.DigitalContinuous κ invFun

/-- `EquivLike` instance on `PaperLib.SimpleGraph.Digital.DigitalIso κ μ`. -/
instance instEquivLikeDigitalIso {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B) :
    EquivLike (DigitalIso κ μ) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h)

/-- Pointwise extensionality for `DigitalIso`. -/
@[ext] theorem DigitalIso.ext_apply {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {e₁ e₂ : DigitalIso κ μ} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Coercion of the underlying `Equiv` of `e : DigitalIso κ μ` agrees with `⇑e`. -/
@[simp, grind =] theorem DigitalIso.coe_toEquiv {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalIso κ μ) : (e.toEquiv : A → B) = e := rfl

/-- Forward digital continuity of `e : DigitalIso κ μ`. -/
theorem DigitalIso.digitalContinuous {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    (e : DigitalIso κ μ) : κ.DigitalContinuous μ e := e.digitalContinuous_toFun

/-- Underlying bundled `DigitalContinuousMap κ μ` of `e : DigitalIso κ μ`. -/
@[expose] def DigitalIso.toDigitalContinuousMap {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalIso κ μ) : DigitalContinuousMap κ μ :=
  ⟨e, e.digitalContinuous⟩

/-- Evaluation of `DigitalIso.toDigitalContinuousMap`. -/
@[simp, grind =] theorem DigitalIso.coe_toDigitalContinuousMap {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalIso κ μ) : (e.toDigitalContinuousMap : A → B) = e := rfl

/-- Identity digital isomorphism on `(A, κ)`. -/
@[expose] def DigitalIso.refl {A : Type*} (κ : SimpleGraph A) : DigitalIso κ κ :=
  { Equiv.refl A with
    digitalContinuous_toFun := digitalContinuous_id κ
    digitalContinuous_invFun := digitalContinuous_id κ }

/-- Evaluation of `DigitalIso.refl`. -/
@[simp, grind =] theorem DigitalIso.refl_apply {A : Type*} (κ : SimpleGraph A) (a : A) :
    DigitalIso.refl κ a = a := rfl

/-- Inverse digital isomorphism `DigitalIso μ κ` of `e : DigitalIso κ μ`. -/
@[expose] def DigitalIso.symm {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    (e : DigitalIso κ μ) : DigitalIso μ κ :=
  { e.toEquiv.symm with
    digitalContinuous_toFun := e.digitalContinuous_invFun
    digitalContinuous_invFun := e.digitalContinuous_toFun }

/-- Evaluation of `DigitalIso.symm`. -/
@[grind =] theorem DigitalIso.symm_apply {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalIso κ μ) (b : B) : e.symm b = e.toEquiv.symm b := rfl

/-- Applying `e.symm` after `e` returns the input vertex. -/
@[simp] theorem DigitalIso.symm_apply_apply {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalIso κ μ) (a : A) : e.symm (e a) = a :=
  e.toEquiv.symm_apply_apply a

/-- Applying `e` after `e.symm` returns the input vertex. -/
@[simp] theorem DigitalIso.apply_symm_apply {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalIso κ μ) (b : B) : e (e.symm b) = b :=
  e.toEquiv.apply_symm_apply b

/-- Composition of digital isomorphisms. -/
@[expose] def DigitalIso.trans {A B C : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {ν : SimpleGraph C} (e₁ : DigitalIso κ μ) (e₂ : DigitalIso μ ν) : DigitalIso κ ν :=
  { e₁.toEquiv.trans e₂.toEquiv with
    digitalContinuous_toFun := e₂.digitalContinuous.comp e₁.digitalContinuous
    digitalContinuous_invFun := e₁.symm.digitalContinuous.comp e₂.symm.digitalContinuous }

/-- Evaluation of `DigitalIso.trans`. -/
@[simp, grind =] theorem DigitalIso.trans_apply {A B C : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {ν : SimpleGraph C} (e₁ : DigitalIso κ μ) (e₂ : DigitalIso μ ν) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- A digital isomorphism preserves and reflects strict adjacency `Adj`. -/
@[simp, grind =] theorem DigitalIso.map_adj_iff {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalIso κ μ) {a a' : A} : μ.Adj (e a) (e a') ↔ κ.Adj a a' := by
  refine ⟨fun h ↦ ?_, fun h ↦ (e.digitalContinuous h).resolve_left
    fun heq ↦ κ.ne_of_adj h (e.toEquiv.injective heq)⟩
  rcases e.symm.digitalContinuous h with heq | hadj
  · exact absurd (by simpa using congrArg e heq) (μ.ne_of_adj h)
  · simpa only [symm_apply_apply] using hadj

/-- Canonical equivalence between bundled digital isomorphisms `DigitalIso κ μ` and simple-graph
isomorphisms `κ ≃g μ`. -/
@[expose] def DigitalIso.equivIso {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B) :
    DigitalIso κ μ ≃ (κ ≃g μ) where
  toFun e := { toEquiv := e.toEquiv, map_rel_iff' := e.map_adj_iff }
  invFun e :=
    { toEquiv := e.toEquiv
      digitalContinuous_toFun := e.digitalContinuous
      digitalContinuous_invFun := e.digitalContinuous_symm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward coercion of `DigitalIso.equivIso`. -/
@[simp] theorem DigitalIso.coe_equivIso {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    (e : DigitalIso κ μ) : ((DigitalIso.equivIso κ μ e : κ ≃g μ) : A → B) = e := rfl

/-- Inverse coercion of `DigitalIso.equivIso`. -/
@[simp] theorem DigitalIso.coe_equivIso_symm {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    (e : κ ≃g μ) : ((DigitalIso.equivIso κ μ).symm e : A → B) = e := rfl

/-- Unbundled digital isomorphism predicate: `h : V → W` is a bijection that is digitally
continuous with digitally continuous two-sided inverse. -/
@[expose] def IsDigitalIso {V W : Type*} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (h : V → W) : Prop :=
  Function.Bijective h ∧ G₁.DigitalContinuous G₂ h ∧
    ∀ g : W → V, Function.LeftInverse g h → Function.RightInverse g h → G₂.DigitalContinuous G₁ g

/-- Definitional unfolding of `PaperLib.SimpleGraph.Digital.IsDigitalIso`. -/
lemma isDigitalIso_def {V W : Type*} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (h : V → W) :
    IsDigitalIso G₁ G₂ h =
      (Function.Bijective h ∧ G₁.DigitalContinuous G₂ h ∧
        ∀ g : W → V, Function.LeftInverse g h → Function.RightInverse g h →
          G₂.DigitalContinuous G₁ g) := rfl

/-- `IsDigitalIso G₁ G₂ h` holds iff `h` is a bijection preserving and reflecting adjacency. -/
theorem isDigitalIso_iff_bijective_and_adj_iff {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {h : V → W} :
    IsDigitalIso G₁ G₂ h ↔ Function.Bijective h ∧ ∀ x y : V, G₁.Adj x y ↔ G₂.Adj (h x) (h y) := by
  constructor
  · rintro ⟨hbij, hcont, hinv⟩
    obtain ⟨g, hgl, hgr⟩ := Function.bijective_iff_has_inverse.mp hbij
    have hg := hinv g hgl hgr
    refine ⟨hbij, fun x y ↦ ⟨fun hxy ↦ (hcont hxy).resolve_left
      fun heq ↦ G₁.ne_of_adj hxy (hbij.1 heq), fun hxy ↦ ?_⟩⟩
    have h' := hg hxy; rw [hgl x, hgl y] at h'
    exact h'.resolve_left fun heq ↦ G₂.ne_of_adj hxy (congrArg h heq)
  · rintro ⟨hbij, hadj⟩
    refine ⟨hbij, fun _ _ hxy ↦ Or.inr ((hadj _ _).mp hxy), fun g _ hgr w₁ w₂ hw ↦ ?_⟩
    rw [← hgr w₁, ← hgr w₂] at hw; exact Or.inr ((hadj _ _).mpr hw)

/-- `IsDigitalIso G₁ G₂ h` holds iff `h` is the underlying map of a graph isomorphism `G₁ ≃g G₂`. -/
theorem isDigitalIso_iff_exists_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {h : V → W} : IsDigitalIso G₁ G₂ h ↔ ∃ e : G₁ ≃g G₂, (e : V → W) = h := by
  rw [isDigitalIso_iff_bijective_and_adj_iff]
  exact ⟨fun ⟨hbij, hadj⟩ ↦
    ⟨{ toEquiv := Equiv.ofBijective h hbij, map_rel_iff' := (hadj _ _).symm }, rfl⟩,
    fun ⟨e, he⟩ ↦ he ▸ ⟨e.bijective, fun _ _ ↦ e.map_rel_iff.symm⟩⟩

/-- `IsDigitalIso G₁ G₂ h` holds iff `h` is the underlying map of a bundled `DigitalIso G₁ G₂`. -/
theorem isDigitalIso_iff_exists_digitalIso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {h : V → W} : IsDigitalIso G₁ G₂ h ↔ ∃ e : DigitalIso G₁ G₂, (e : V → W) = h := by
  rw [isDigitalIso_iff_exists_iso]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨(DigitalIso.equivIso G₁ G₂).symm e, he⟩,
    fun ⟨e, he⟩ ↦ ⟨DigitalIso.equivIso G₁ G₂ e, he⟩⟩

/-- Every graph isomorphism `e : G₁ ≃g G₂` satisfies `IsDigitalIso G₁ G₂ e`. -/
lemma isDigitalIso_of_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    IsDigitalIso G₁ G₂ e := isDigitalIso_iff_exists_iso.mpr ⟨e, rfl⟩

/-- The identity map is a digital isomorphism on any graph `G`. -/
@[simp, grind .] lemma isDigitalIso_id {V : Type*} (G : SimpleGraph V) : IsDigitalIso G G id :=
  isDigitalIso_of_iso Iso.refl

/-- Composition of unbundled digital isomorphisms is a digital isomorphism. -/
theorem IsDigitalIso.comp {V W U : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {G₃ : SimpleGraph U} {g : W → U} {f : V → W}
    (hg : IsDigitalIso G₂ G₃ g) (hf : IsDigitalIso G₁ G₂ f) : IsDigitalIso G₁ G₃ (g ∘ f) := by
  obtain ⟨eg, rfl⟩ := isDigitalIso_iff_exists_iso.mp hg
  obtain ⟨ef, rfl⟩ := isDigitalIso_iff_exists_iso.mp hf
  exact isDigitalIso_of_iso (ef.trans eg)

/-- Every unbundled digital isomorphism is digitally continuous. -/
lemma IsDigitalIso.digitalContinuous {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {h : V → W} (hh : IsDigitalIso G₁ G₂ h) : G₁.DigitalContinuous G₂ h := hh.2.1

/-- Every unbundled digital isomorphism preserves and reflects adjacency. -/
lemma IsDigitalIso.adj_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W}
    (hh : IsDigitalIso G₁ G₂ h) {x y : V} : G₁.Adj x y ↔ G₂.Adj (h x) (h y) :=
  (isDigitalIso_iff_bijective_and_adj_iff.mp hh).2 x y

/-- Every unbundled digital isomorphism preserves extended graph distance `SimpleGraph.edist`. -/
theorem IsDigitalIso.edist_eq {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W}
    (hh : IsDigitalIso G₁ G₂ h) (x y : V) : G₂.edist (h x) (h y) = G₁.edist x y := by
  obtain ⟨e, rfl⟩ := isDigitalIso_iff_exists_iso.mp hh
  exact e.edist_eq x y

/-- Every unbundled digital isomorphism carries radius-`r` digital neighborhoods onto radius-`r`
digital neighborhoods. -/
theorem IsDigitalIso.image_digitalNeighborhood {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {h : V → W} (hh : IsDigitalIso G₁ G₂ h) (x : V) (r : ℕ) :
    h '' G₁.digitalNeighborhood x r = G₂.digitalNeighborhood (h x) r := by
  ext w; simp only [Set.mem_image, mem_digitalNeighborhood_iff_edist]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [hh.edist_eq]
  · intro hw; obtain ⟨y, rfl⟩ := hh.1.2 w; exact ⟨y, by rwa [← hh.edist_eq], rfl⟩

end DigitalIsomorphisms

/-! ### 3. Digital Function Spaces and the Exponential Law -/

section FunctionSpace

/-- The Lupton–Oprea–Scoville digital function space graph $B^A$ on `DigitalContinuousMap κ μ`:
two distinct digitally continuous maps `f` and `g` are adjacent iff `κ.AdjOrEq a a'` implies
`μ.AdjOrEq (f a) (g a')` for all `a, a' : A`. -/
@[expose] def digitalFnGraph {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B) :
    SimpleGraph (DigitalContinuousMap κ μ) where
  Adj f g := f ≠ g ∧ ∀ a a' : A, κ.AdjOrEq a a' → μ.AdjOrEq (f a) (g a')
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, fun a a' ha ↦ adjOrEq_symm (h a' a (adjOrEq_symm ha))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.Digital.digitalFnGraph`. -/
theorem digitalFnGraph_def {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (f g : DigitalContinuousMap κ μ) :
    (digitalFnGraph κ μ).Adj f g =
      (f ≠ g ∧ ∀ a a' : A, κ.AdjOrEq a a' → μ.AdjOrEq (f a) (g a')) := rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.Digital.digitalFnGraph`. -/
@[grind =] theorem digitalFnGraph_adj {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {f g : DigitalContinuousMap κ μ} :
    (digitalFnGraph κ μ).Adj f g ↔
      f ≠ g ∧ ∀ a a' : A, κ.AdjOrEq a a' → μ.AdjOrEq (f a) (g a') := Iff.rfl

/-- Reflexive adjacency in `digitalFnGraph κ μ` holds iff `κ.AdjOrEq a a'` implies
`μ.AdjOrEq (f a) (g a')` for all `a, a' : A`. -/
@[grind =] theorem digitalFnGraph_adjOrEq_iff {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {f g : DigitalContinuousMap κ μ} :
    (digitalFnGraph κ μ).AdjOrEq f g ↔
      ∀ a a' : A, κ.AdjOrEq a a' → μ.AdjOrEq (f a) (g a') := by
  by_cases hfg : f = g
  · subst hfg
    simp only [adjOrEq_refl, true_iff]
    exact fun a a' ha ↦ f.map_adjOrEq ha
  · simp [adjOrEq_iff, digitalFnGraph_adj, hfg]

/-- The evaluation map `(f, a) ↦ f a` is digitally continuous from `digitalFnGraph κ μ ⊠ κ` to
`μ`. -/
theorem digitalContinuous_eval_digitalFnGraph {A B : Type*} (κ : SimpleGraph A)
    (μ : SimpleGraph B) : DigitalContinuous (digitalFnGraph κ μ ⊠ κ) μ (fun p ↦ p.1 p.2) := by
  refine digitalContinuous_iff_adjOrEq.mpr fun p q hpq ↦ ?_
  obtain ⟨_, hfg, ha⟩ := strongProd_adj.mp hpq
  exact digitalFnGraph_adjOrEq_iff.mp hfg.symm p.2 q.2 ha.symm

/-- Post-composition `f ↦ g.comp f` is digitally continuous between digital function spaces. -/
theorem digitalContinuous_postcomp_digitalFnGraph {A B C : Type*} (κ : SimpleGraph A)
    {μ₁ : SimpleGraph B} {μ₂ : SimpleGraph C} (g : DigitalContinuousMap μ₁ μ₂) :
    DigitalContinuous (digitalFnGraph κ μ₁) (digitalFnGraph κ μ₂) (fun f ↦ g.comp f) :=
  digitalContinuous_iff_adjOrEq.mpr fun _ _ hfg ↦
    digitalFnGraph_adjOrEq_iff.mpr fun a a' ha ↦ g.map_adjOrEq (hfg.2 a a' ha)

/-- Pre-composition `f ↦ f.comp h` is digitally continuous between digital function spaces. -/
theorem digitalContinuous_precomp_digitalFnGraph {A₁ A₂ B : Type*}
    {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂} (h : DigitalContinuousMap κ₁ κ₂)
    (μ : SimpleGraph B) :
    DigitalContinuous (digitalFnGraph κ₂ μ) (digitalFnGraph κ₁ μ) (fun f ↦ f.comp h) :=
  digitalContinuous_iff_adjOrEq.mpr fun _ _ hfg ↦
    digitalFnGraph_adjOrEq_iff.mpr fun a a' ha ↦ hfg.2 (h a) (h a') (h.map_adjOrEq ha)

/-- Congruence isomorphism `digitalFnGraph κ₁ μ₁ ≃g digitalFnGraph κ₂ μ₂` induced by graph
isomorphisms `eA : κ₁ ≃g κ₂` and `eB : μ₁ ≃g μ₂`. -/
@[expose] def digitalFnGraphCongr {A₁ A₂ B₁ B₂ : Type*} {κ₁ : SimpleGraph A₁}
    {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (eA : κ₁ ≃g κ₂) (eB : μ₁ ≃g μ₂) :
    digitalFnGraph κ₁ μ₁ ≃g digitalFnGraph κ₂ μ₂ where
  toEquiv :=
    { toFun := fun f ↦ ⟨fun a₂ ↦ eB (f (eA.symm a₂)),
        (Iso.digitalContinuous eB).comp
          (f.digitalContinuous.comp (Iso.digitalContinuous_symm eA))⟩
      invFun := fun g ↦ ⟨fun a₁ ↦ eB.symm (g (eA a₁)),
        (Iso.digitalContinuous_symm eB).comp
          (g.digitalContinuous.comp (Iso.digitalContinuous eA))⟩
      left_inv := fun f ↦ by ext a₁; simp
      right_inv := fun g ↦ by ext a₂; simp }
  map_rel_iff' {f g} := by
    have hOrEq : (digitalFnGraph κ₂ μ₂).AdjOrEq
        ⟨fun a₂ ↦ eB (f (eA.symm a₂)),
          (Iso.digitalContinuous eB).comp
            (f.digitalContinuous.comp (Iso.digitalContinuous_symm eA))⟩
        ⟨fun a₂ ↦ eB (g (eA.symm a₂)),
          (Iso.digitalContinuous eB).comp
            (g.digitalContinuous.comp (Iso.digitalContinuous_symm eA))⟩ ↔
        (digitalFnGraph κ₁ μ₁).AdjOrEq f g := by
      simp only [digitalFnGraph_adjOrEq_iff, DigitalContinuousMap.coe_mk]
      constructor
      · intro h a₁ a₁' ha₁
        have ha₂ : κ₂.AdjOrEq (eA a₁) (eA a₁') :=
          digitalContinuous_iff_forall_adjOrEq.mp (Iso.digitalContinuous eA) ha₁
        simpa using
          digitalContinuous_iff_forall_adjOrEq.mp (Iso.digitalContinuous_symm eB) (h _ _ ha₂)
      · intro h a₂ a₂' ha₂
        have ha₁ : κ₁.AdjOrEq (eA.symm a₂) (eA.symm a₂') :=
          digitalContinuous_iff_forall_adjOrEq.mp (Iso.digitalContinuous_symm eA) ha₂
        exact digitalContinuous_iff_forall_adjOrEq.mp (Iso.digitalContinuous eB) (h _ _ ha₁)
    by_cases hfg : f = g
    · subst hfg; simp
    · have hne2 : (⟨fun a₂ ↦ eB (f (eA.symm a₂)),
          (Iso.digitalContinuous eB).comp
            (f.digitalContinuous.comp (Iso.digitalContinuous_symm eA))⟩ :
          DigitalContinuousMap κ₂ μ₂) ≠
          ⟨fun a₂ ↦ eB (g (eA.symm a₂)),
            (Iso.digitalContinuous eB).comp
              (g.digitalContinuous.comp (Iso.digitalContinuous_symm eA))⟩ := by
        intro heq; apply hfg; ext a₁
        simpa using congrArg (fun m : DigitalContinuousMap κ₂ μ₂ ↦ eB.symm (m (eA a₁))) heq
      simp only [adjOrEq_iff, hfg, hne2, or_false] at hOrEq
      exact hOrEq

@[simp] theorem digitalFnGraphCongr_apply_apply {A₁ A₂ B₁ B₂ : Type*} {κ₁ : SimpleGraph A₁}
    {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (eA : κ₁ ≃g κ₂) (eB : μ₁ ≃g μ₂) (f : DigitalContinuousMap κ₁ μ₁) (a₂ : A₂) :
    digitalFnGraphCongr eA eB f a₂ = eB (f (eA.symm a₂)) := rfl

@[simp] theorem digitalFnGraphCongr_symm_apply_apply {A₁ A₂ B₁ B₂ : Type*} {κ₁ : SimpleGraph A₁}
    {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (eA : κ₁ ≃g κ₂) (eB : μ₁ ≃g μ₂) (g : DigitalContinuousMap κ₂ μ₂) (a₁ : A₁) :
    (digitalFnGraphCongr eA eB).symm g a₁ = eB.symm (g (eA a₁)) := rfl

/-- Uncurrying of a digitally continuous map `A → B^C` into `A × C → B`. -/
@[expose] def DigitalContinuousMap.uncurry {A B C : Type*} {κA : SimpleGraph A}
    {κC : SimpleGraph C} {μB : SimpleGraph B}
    (F : DigitalContinuousMap κA (digitalFnGraph κC μB)) :
    DigitalContinuousMap (κA ⊠ κC) μB where
  toFun p := F p.1 p.2
  digitalContinuous' := digitalContinuous_iff_adjOrEq.mpr fun p q hpq ↦ by
    obtain ⟨ha, hc⟩ := strongProd_adjOrEq_iff.mp (Or.inl hpq)
    exact digitalFnGraph_adjOrEq_iff.mp (F.map_adjOrEq ha) p.2 q.2 hc

@[simp, grind =] theorem DigitalContinuousMap.uncurry_apply {A B C : Type*}
    {κA : SimpleGraph A} {κC : SimpleGraph C} {μB : SimpleGraph B}
    (F : DigitalContinuousMap κA (digitalFnGraph κC μB)) (p : A × C) :
    DigitalContinuousMap.uncurry F p = F p.1 p.2 := rfl

/-- Currying of a digitally continuous map `A × C → B` out of `κA ⊠ κC` into `A → B^C`. -/
@[expose] def DigitalContinuousMap.curry {A B C : Type*} {κA : SimpleGraph A}
    {κC : SimpleGraph C} {μB : SimpleGraph B} (G : DigitalContinuousMap (κA ⊠ κC) μB) :
    DigitalContinuousMap κA (digitalFnGraph κC μB) where
  toFun a :=
    { toFun := fun c ↦ G (a, c)
      digitalContinuous' := digitalContinuous_iff_adjOrEq.mpr fun _ _ hc ↦
        G.map_adjOrEq (strongProd_adjOrEq_iff.mpr ⟨adjOrEq_refl κA a, Or.inl hc⟩) }
  digitalContinuous' := digitalContinuous_iff_adjOrEq.mpr fun _ _ ha ↦
    digitalFnGraph_adjOrEq_iff.mpr fun _ _ hc ↦
      G.map_adjOrEq (strongProd_adjOrEq_iff.mpr ⟨Or.inl ha, hc⟩)

@[simp, grind =] theorem DigitalContinuousMap.curry_apply_apply
    {A B C : Type*} {κA : SimpleGraph A} {κC : SimpleGraph C} {μB : SimpleGraph B}
    (G : DigitalContinuousMap (κA ⊠ κC) μB) (a : A) (c : C) :
    DigitalContinuousMap.curry G a c = G (a, c) := rfl

/-- **Digital exponential law** $(B^C)^A \cong B^{A \boxtimes C}$ as a graph isomorphism between
`digitalFnGraph κA (digitalFnGraph κC μB)` and `digitalFnGraph (κA ⊠ κC) μB`. -/
@[expose] def digitalFnCurryIso {A B C : Type*} (κA : SimpleGraph A) (κC : SimpleGraph C)
    (μB : SimpleGraph B) :
    digitalFnGraph κA (digitalFnGraph κC μB) ≃g digitalFnGraph (κA ⊠ κC) μB where
  toEquiv :=
    { toFun := DigitalContinuousMap.uncurry
      invFun := DigitalContinuousMap.curry
      left_inv := fun F ↦ by ext a c; rfl
      right_inv := fun G ↦ by ext ⟨a, c⟩; rfl }
  map_rel_iff' {F₁ F₂} := by
    have hOrEq : (digitalFnGraph (κA ⊠ κC) μB).AdjOrEq
        (DigitalContinuousMap.uncurry F₁) (DigitalContinuousMap.uncurry F₂) ↔
        (digitalFnGraph κA (digitalFnGraph κC μB)).AdjOrEq F₁ F₂ := by
      simp only [digitalFnGraph_adjOrEq_iff, Prod.forall, strongProd_adjOrEq_iff,
        DigitalContinuousMap.uncurry_apply]
      exact ⟨fun h a a' ha c c' hc ↦ h a c a' c' ⟨ha, hc⟩,
        fun h a c a' c' ⟨ha, hc⟩ ↦ h a a' ha c c' hc⟩
    by_cases hF : F₁ = F₂
    · subst hF; simp
    · have hneU :
          DigitalContinuousMap.uncurry F₁ ≠ DigitalContinuousMap.uncurry F₂ := fun h ↦ hF <| by
        ext a c; exact congrArg (fun m : DigitalContinuousMap (κA ⊠ κC) μB ↦ m (a, c)) h
      simp only [adjOrEq_iff, hF, hneU, or_false] at hOrEq
      exact hOrEq

@[simp, grind =] theorem digitalFnCurryIso_apply {A B C : Type*} (κA : SimpleGraph A)
    (κC : SimpleGraph C) (μB : SimpleGraph B)
    (F : DigitalContinuousMap κA (digitalFnGraph κC μB)) :
    digitalFnCurryIso κA κC μB F = DigitalContinuousMap.uncurry F := rfl

@[simp, grind =] theorem digitalFnCurryIso_symm_apply {A B C : Type*} (κA : SimpleGraph A)
    (κC : SimpleGraph C) (μB : SimpleGraph B) (G : DigitalContinuousMap (κA ⊠ κC) μB) :
    (digitalFnCurryIso κA κC μB).symm G = DigitalContinuousMap.curry G := rfl

/-- **Digital exponential law** $(B^C)^A \cong B^{A \boxtimes C}$ packaged as a `DigitalIso`. -/
@[expose] def digitalFnCurryDigitalIso {A B C : Type*} (κA : SimpleGraph A) (κC : SimpleGraph C)
    (μB : SimpleGraph B) :
    DigitalIso (digitalFnGraph κA (digitalFnGraph κC μB)) (digitalFnGraph (κA ⊠ κC) μB) :=
  (DigitalIso.equivIso _ _).symm (digitalFnCurryIso κA κC μB)

@[simp] theorem digitalFnCurryDigitalIso_apply {A B C : Type*} (κA : SimpleGraph A)
    (κC : SimpleGraph C) (μB : SimpleGraph B)
    (F : DigitalContinuousMap κA (digitalFnGraph κC μB)) :
    digitalFnCurryDigitalIso κA κC μB F = DigitalContinuousMap.uncurry F := rfl

@[simp] theorem digitalFnCurryDigitalIso_symm_apply {A B C : Type*} (κA : SimpleGraph A)
    (κC : SimpleGraph C) (μB : SimpleGraph B) (G : DigitalContinuousMap (κA ⊠ κC) μB) :
    (digitalFnCurryDigitalIso κA κC μB).symm G = DigitalContinuousMap.curry G := rfl

end FunctionSpace

/-! ### 4. Function-Space Functoriality and Digital Interval Path Spaces -/

section IntervalPathSpaces

variable {X Y Z W : Type*} {ρ : SimpleGraph X} {κ : SimpleGraph Y} {μ : SimpleGraph Z}
  {ν : SimpleGraph W}

/-- Point evaluation `α ↦ α y` is digitally continuous from `digitalFnGraph κ μ` to `μ`. -/
theorem digitalContinuous_fnEvalAt (κ : SimpleGraph Y) (μ : SimpleGraph Z) (y : Y) :
    (digitalFnGraph κ μ).DigitalContinuous μ (fun α ↦ α y) :=
  digitalContinuous_iff_adjOrEq.mpr fun _ _ h ↦ h.2 y y (κ.adjOrEq_refl y)

/-- Currying equivalence between `DigitalContinuousMap (ρ ⊠ κ) μ` and
`DigitalContinuousMap ρ (digitalFnGraph κ μ)`. -/
@[expose] def curryDigitalContinuousMapEquiv (ρ : SimpleGraph X) (κ : SimpleGraph Y)
    (μ : SimpleGraph Z) :
    DigitalContinuousMap (ρ ⊠ κ) μ ≃ DigitalContinuousMap ρ (digitalFnGraph κ μ) where
  toFun := DigitalContinuousMap.curry
  invFun := DigitalContinuousMap.uncurry
  left_inv _ := DigitalContinuousMap.ext fun ⟨_, _⟩ ↦ rfl
  right_inv _ := DigitalContinuousMap.ext fun _ ↦ DigitalContinuousMap.ext fun _ ↦ rfl

/-- `G : X × Y → Z` is `(ρ ⊠ κ, μ)`-digitally continuous iff it curries to a digitally continuous
map `X → DigitalContinuousMap κ μ`. -/
theorem digitalContinuous_strongProd_iff_exists_curry {G : X × Y → Z} :
    (ρ ⊠ κ).DigitalContinuous μ G ↔
      ∃ Φ : DigitalContinuousMap ρ (digitalFnGraph κ μ), ∀ x y, Φ x y = G (x, y) :=
  ⟨fun hG ↦ ⟨DigitalContinuousMap.curry ⟨G, hG⟩, fun _ _ ↦ rfl⟩,
    fun ⟨Φ, hΦ⟩ ↦ by
      have h : G = DigitalContinuousMap.uncurry Φ := funext fun ⟨x, y⟩ ↦ (hΦ x y).symm
      exact h ▸ (DigitalContinuousMap.uncurry Φ).digitalContinuous⟩

/-- A digital path of integer-interval length `m` in `(Y, κ)`. -/
abbrev DigitalIntervalPath (κ : SimpleGraph Y) (m : ℕ) : Type _ :=
  DigitalContinuousMap (digitalIntervalGraph 0 m) κ

/-- Strong digital function-space adjacency on the path space `DigitalIntervalPath κ m`. -/
abbrev pathSpaceGraph (κ : SimpleGraph Y) (m : ℕ) : SimpleGraph (DigitalIntervalPath κ m) :=
  digitalFnGraph (digitalIntervalGraph 0 m) κ

/-- Constant digital path of length `m` at `y : Y`. -/
@[expose] def constPath (κ : SimpleGraph Y) (m : ℕ) (y : Y) : DigitalIntervalPath κ m :=
  DigitalContinuousMap.const (digitalIntervalGraph 0 m) κ y

/-- Evaluation of `constPath`. -/
@[simp, grind =] theorem constPath_apply (κ : SimpleGraph Y) (m : ℕ) (y : Y)
    (t : Set.Icc (0 : ℤ) m) : constPath κ m y t = y := rfl

/-- Constant-path inclusion `y ↦ constPath κ m y` is `(κ, pathSpaceGraph κ m)`-digitally
continuous. -/
theorem digitalContinuous_constPath (κ : SimpleGraph Y) (m : ℕ) :
    κ.DigitalContinuous (pathSpaceGraph κ m) (constPath κ m) :=
  digitalContinuous_iff_adjOrEq.mpr fun _ _ h ↦
    digitalFnGraph_adjOrEq_iff.mpr fun _ _ _ ↦ Or.inl h

/-- Time-reversal `ᾱ(t) = α(m - t)` of a digital path `α : DigitalIntervalPath κ m`. -/
@[expose] def reversePath {m : ℕ} (α : DigitalIntervalPath κ m) : DigitalIntervalPath κ m :=
  α.comp ⟨reverseInterval m, (reverseIntervalIso m).digitalContinuous⟩

/-- Evaluation of `reversePath`. -/
@[simp] theorem reversePath_apply {m : ℕ} (α : DigitalIntervalPath κ m)
    (t : Set.Icc (0 : ℤ) m) : reversePath α t = α (reverseInterval m t) := rfl

/-- Left endpoint of `reversePath α` is `α (digitalIntervalEnd m)`. -/
theorem reversePath_zero {m : ℕ} (α : DigitalIntervalPath κ m) :
    reversePath α (digitalIntervalZero m) = α (digitalIntervalEnd m) := by
  simp

/-- Right endpoint of `reversePath α` is `α (digitalIntervalZero m)`. -/
theorem reversePath_end {m : ℕ} (α : DigitalIntervalPath κ m) :
    reversePath α (digitalIntervalEnd m) = α (digitalIntervalZero m) := by
  simp

/-- `reversePath` preserves `AdjOrEq` in `pathSpaceGraph κ m`. -/
theorem reversePath_adjOrEq {m : ℕ} {α β : DigitalIntervalPath κ m}
    (h : (pathSpaceGraph κ m).AdjOrEq α β) :
    (pathSpaceGraph κ m).AdjOrEq (reversePath α) (reversePath β) :=
  digitalFnGraph_adjOrEq_iff.mpr fun _ _ hts ↦
    (digitalFnGraph_adjOrEq_iff.mp h) _ _
      ((reverseIntervalIso m).digitalContinuous.map_adjOrEq hts)

/-- `reversePath` is digitally continuous on `pathSpaceGraph κ m`. -/
theorem digitalContinuous_reversePath (κ : SimpleGraph Y) (m : ℕ) :
    (pathSpaceGraph κ m).DigitalContinuous (pathSpaceGraph κ m) reversePath :=
  digitalContinuous_precomp_digitalFnGraph
    ⟨reverseInterval m, (reverseIntervalIso m).digitalContinuous⟩ κ

/-- Right-padded extension of `α : DigitalIntervalPath κ m` to length `m + k` stationary on
`[m, m + k]`. -/
@[expose] def padPathRight {m : ℕ} (α : DigitalIntervalPath κ m) (k : ℕ) :
    DigitalIntervalPath κ (m + k) :=
  α.comp ⟨clampIntervalRight m k, digitalContinuous_clampIntervalRight m k⟩

/-- Evaluation of `padPathRight`. -/
theorem padPathRight_apply {m : ℕ} (α : DigitalIntervalPath κ m) (k : ℕ)
    (t : Set.Icc (0 : ℤ) ↑(m + k)) : padPathRight α k t = α (clampIntervalRight m k t) := rfl

/-- Left endpoint of `padPathRight α k` is `α 0`. -/
theorem padPathRight_zero {m : ℕ} (α : DigitalIntervalPath κ m) (k : ℕ) :
    padPathRight α k (digitalIntervalZero (m + k)) = α (digitalIntervalZero m) := by
  refine congrArg α (Subtype.ext ?_); change min 0 (m : ℤ) = 0
  exact min_eq_left (Nat.cast_nonneg m)

/-- Right endpoint of `padPathRight α k` is `α m`. -/
theorem padPathRight_end {m : ℕ} (α : DigitalIntervalPath κ m) (k : ℕ) :
    padPathRight α k (digitalIntervalEnd (m + k)) = α (digitalIntervalEnd m) := by
  refine congrArg α (Subtype.ext ?_)
  change min (↑(m + k) : ℤ) (m : ℤ) = (m : ℤ)
  exact min_eq_right (by push_cast; omega)

/-- `padPathRight · k` is digitally continuous from `pathSpaceGraph κ m` to
`pathSpaceGraph κ (m + k)`. -/
theorem digitalContinuous_padPathRight (κ : SimpleGraph Y) (m k : ℕ) :
    (pathSpaceGraph κ m).DigitalContinuous (pathSpaceGraph κ (m + k)) (fun α ↦ padPathRight α k) :=
  digitalContinuous_precomp_digitalFnGraph
    ⟨clampIntervalRight m k, digitalContinuous_clampIntervalRight m k⟩ κ

/-- Concatenation `α * β : DigitalIntervalPath κ (m₁ + m₂)` of paths with `α(m₁) = β(0)`. -/
@[expose] def concatPath {m₁ m₂ : ℕ} (α : DigitalIntervalPath κ m₁) (β : DigitalIntervalPath κ m₂)
    (h : α (digitalIntervalEnd m₁) = β (digitalIntervalZero m₂)) :
    DigitalIntervalPath κ (m₁ + m₂) where
  toFun t :=
    if ht : t.1 ≤ (m₁ : ℤ) then α ⟨t.1, t.2.1, ht⟩
    else β ⟨t.1 - m₁, by omega, by have := t.2.2; push_cast at this; omega⟩
  digitalContinuous' := digitalContinuous_iff_adjOrEq.mpr fun t s hts ↦ by
    rw [digitalIntervalGraph_adj_iff_natAbs] at hts
    by_cases ht : t.1 ≤ (m₁ : ℤ) <;> by_cases hs : s.1 ≤ (m₁ : ℤ) <;>
      simp only [ht, hs, ↓reduceDIte]
    · exact α.map_adj (digitalIntervalGraph_adj_iff_natAbs.mpr hts)
    · have htm : (⟨t.1, t.2.1, ht⟩ : Set.Icc (0 : ℤ) m₁) = digitalIntervalEnd m₁ :=
        Subtype.ext (show t.1 = (m₁ : ℤ) by omega)
      have hs1 : (digitalIntervalGraph 0 m₂).Adj (digitalIntervalZero m₂)
          ⟨s.1 - m₁, by omega, by have := s.2.2; push_cast at this; omega⟩ := by
        rw [digitalIntervalGraph_adj_iff_natAbs]; change (0 - (s.1 - (m₁ : ℤ))).natAbs = 1; omega
      rw [htm, h]; exact β.map_adj hs1
    · have hsm : (⟨s.1, s.2.1, hs⟩ : Set.Icc (0 : ℤ) m₁) = digitalIntervalEnd m₁ :=
        Subtype.ext (show s.1 = (m₁ : ℤ) by omega)
      have ht1 : (digitalIntervalGraph 0 m₂).Adj
          ⟨t.1 - m₁, by omega, by have := t.2.2; push_cast at this; omega⟩
          (digitalIntervalZero m₂) := by
        rw [digitalIntervalGraph_adj_iff_natAbs]; change (t.1 - (m₁ : ℤ) - 0).natAbs = 1; omega
      rw [hsm, h]; exact β.map_adj ht1
    · refine β.map_adj (digitalIntervalGraph_adj_iff_natAbs.mpr ?_)
      change ((t.1 - (m₁ : ℤ)) - (s.1 - (m₁ : ℤ))).natAbs = 1
      rwa [sub_sub_sub_cancel_right]

/-- Evaluation of `concatPath` for `t ≤ m₁`. -/
theorem concatPath_apply_left {m₁ m₂ : ℕ} (α : DigitalIntervalPath κ m₁)
    (β : DigitalIntervalPath κ m₂) (h : α (digitalIntervalEnd m₁) = β (digitalIntervalZero m₂))
    {t : Set.Icc (0 : ℤ) ↑(m₁ + m₂)} (ht : t.1 ≤ m₁) :
    concatPath α β h t = α ⟨t.1, t.2.1, ht⟩ := by
  change dite _ _ _ = _; exact dite_eq_left_of_eq_true (eq_true ht)

/-- Evaluation of `concatPath` for `m₁ ≤ t`. -/
theorem concatPath_apply_right {m₁ m₂ : ℕ} (α : DigitalIntervalPath κ m₁)
    (β : DigitalIntervalPath κ m₂) (h : α (digitalIntervalEnd m₁) = β (digitalIntervalZero m₂))
    {t : Set.Icc (0 : ℤ) ↑(m₁ + m₂)} (ht : (m₁ : ℤ) ≤ t.1) :
    concatPath α β h t =
      β ⟨t.1 - m₁, by omega, by have := t.2.2; push_cast at this; omega⟩ := by
  by_cases hle : t.1 ≤ (m₁ : ℤ)
  · have heq : t.1 = m₁ := le_antisymm hle ht
    rw [concatPath_apply_left α β h hle]
    have h1 : (⟨t.1, t.2.1, hle⟩ : Set.Icc (0 : ℤ) m₁) = digitalIntervalEnd m₁ := Subtype.ext heq
    have h2 : (⟨t.1 - m₁, by omega, by have := t.2.2; push_cast at this; omega⟩ :
        Set.Icc (0 : ℤ) m₂) = digitalIntervalZero m₂ := Subtype.ext (by simp [heq])
    rw [h1, h2, h]
  · change dite _ _ _ = _; exact dite_eq_right_of_eq_false (eq_false hle)

/-- Left endpoint of `concatPath α β h` is `α 0`. -/
theorem concatPath_zero {m₁ m₂ : ℕ} (α : DigitalIntervalPath κ m₁)
    (β : DigitalIntervalPath κ m₂) (h : α (digitalIntervalEnd m₁) = β (digitalIntervalZero m₂)) :
    concatPath α β h (digitalIntervalZero (m₁ + m₂)) = α (digitalIntervalZero m₁) :=
  concatPath_apply_left α β h (Nat.cast_nonneg m₁)

/-- Right endpoint of `concatPath α β h` is `β m₂`. -/
theorem concatPath_end {m₁ m₂ : ℕ} (α : DigitalIntervalPath κ m₁)
    (β : DigitalIntervalPath κ m₂) (h : α (digitalIntervalEnd m₁) = β (digitalIntervalZero m₂)) :
    concatPath α β h (digitalIntervalEnd (m₁ + m₂)) = β (digitalIntervalEnd m₂) := by
  rw [concatPath_apply_right α β h (by change (m₁ : ℤ) ≤ ↑(m₁ + m₂); push_cast; omega)]
  congr 1; ext; change ↑(m₁ + m₂) - (m₁ : ℤ) = (m₂ : ℤ); push_cast; ring

/-- `concatPath` preserves `AdjOrEq` in the digital path space. -/
theorem concatPath_adjOrEq {m₁ m₂ : ℕ} {α₁ α₂ : DigitalIntervalPath κ m₁}
    {β₁ β₂ : DigitalIntervalPath κ m₂}
    (h₁ : α₁ (digitalIntervalEnd m₁) = β₁ (digitalIntervalZero m₂))
    (h₂ : α₂ (digitalIntervalEnd m₁) = β₂ (digitalIntervalZero m₂))
    (hα : (pathSpaceGraph κ m₁).AdjOrEq α₁ α₂) (hβ : (pathSpaceGraph κ m₂).AdjOrEq β₁ β₂) :
    (pathSpaceGraph κ (m₁ + m₂)).AdjOrEq (concatPath α₁ β₁ h₁) (concatPath α₂ β₂ h₂) := by
  rw [digitalFnGraph_adjOrEq_iff]; intro t s hts
  rw [digitalIntervalGraph_adjOrEq_iff_natAbs] at hts
  by_cases ht : t.1 ≤ (m₁ : ℤ) <;> by_cases hs : s.1 ≤ (m₁ : ℤ)
  · rw [concatPath_apply_left α₁ β₁ h₁ ht, concatPath_apply_left α₂ β₂ h₂ hs]
    exact (digitalFnGraph_adjOrEq_iff.mp hα) _ _ (digitalIntervalGraph_adjOrEq_iff_natAbs.mpr hts)
  · have htm : t.1 = m₁ := by omega
    rw [concatPath_apply_right α₁ β₁ h₁ htm.ge, concatPath_apply_right α₂ β₂ h₂ (by omega)]
    exact (digitalFnGraph_adjOrEq_iff.mp hβ) _ _ (digitalIntervalGraph_adjOrEq_iff_natAbs.mpr
      (by change ((t.1 - (m₁ : ℤ)) - (s.1 - (m₁ : ℤ))).natAbs ≤ 1; rwa [sub_sub_sub_cancel_right]))
  · have hsm : s.1 = m₁ := by omega
    rw [concatPath_apply_right α₁ β₁ h₁ (by omega), concatPath_apply_right α₂ β₂ h₂ hsm.ge]
    exact (digitalFnGraph_adjOrEq_iff.mp hβ) _ _ (digitalIntervalGraph_adjOrEq_iff_natAbs.mpr
      (by change ((t.1 - (m₁ : ℤ)) - (s.1 - (m₁ : ℤ))).natAbs ≤ 1; rwa [sub_sub_sub_cancel_right]))
  · rw [concatPath_apply_right α₁ β₁ h₁ (by omega), concatPath_apply_right α₂ β₂ h₂ (by omega)]
    exact (digitalFnGraph_adjOrEq_iff.mp hβ) _ _ (digitalIntervalGraph_adjOrEq_iff_natAbs.mpr
      (by change ((t.1 - (m₁ : ℤ)) - (s.1 - (m₁ : ℤ))).natAbs ≤ 1; rwa [sub_sub_sub_cancel_right]))

/-- Pointwise concatenation of two digitally continuous path families is digitally continuous. -/
theorem digitalContinuous_concatPath {m₁ m₂ : ℕ}
    {Φ : X → DigitalIntervalPath κ m₁} {Ψ : X → DigitalIntervalPath κ m₂}
    (hΦ : ρ.DigitalContinuous (pathSpaceGraph κ m₁) Φ)
    (hΨ : ρ.DigitalContinuous (pathSpaceGraph κ m₂) Ψ)
    (hjoin : ∀ x, Φ x (digitalIntervalEnd m₁) = Ψ x (digitalIntervalZero m₂)) :
    ρ.DigitalContinuous (pathSpaceGraph κ (m₁ + m₂))
      (fun x ↦ concatPath (Φ x) (Ψ x) (hjoin x)) :=
  digitalContinuous_iff_adjOrEq.mpr fun x₁ x₂ hx ↦
    concatPath_adjOrEq (hjoin x₁) (hjoin x₂) (hΦ.adjOrEq hx) (hΨ.adjOrEq hx)

/-- Pointwise reversal of a digitally continuous path family is digitally continuous. -/
theorem digitalContinuous_reversePath_comp {m : ℕ} {Φ : X → DigitalIntervalPath κ m}
    (hΦ : ρ.DigitalContinuous (pathSpaceGraph κ m) Φ) :
    ρ.DigitalContinuous (pathSpaceGraph κ m) (fun x ↦ reversePath (Φ x)) :=
  (digitalContinuous_reversePath κ m).comp hΦ

/-- Pushforward `α ↦ g.comp α` of digital paths along `g : DigitalContinuousMap κ μ`. -/
@[expose] def mapPath (g : DigitalContinuousMap κ μ) (m : ℕ) (α : DigitalIntervalPath κ m) :
    DigitalIntervalPath μ m := g.comp α

/-- `mapPath g m` is digitally continuous between path spaces. -/
theorem digitalContinuous_mapPath (g : DigitalContinuousMap κ μ) (m : ℕ) :
    (pathSpaceGraph κ m).DigitalContinuous (pathSpaceGraph μ m) (mapPath g m) :=
  digitalContinuous_postcomp_digitalFnGraph (digitalIntervalGraph 0 m) g

/-- Two vertices `u, v : Y` are joined by a `DigitalIntervalPath κ m` iff `κ.Reachable u v`. -/
theorem exists_intervalPath_iff_reachable {u v : Y} :
    (∃ m : ℕ, ∃ α : DigitalIntervalPath κ m,
      α (digitalIntervalZero m) = u ∧ α (digitalIntervalEnd m) = v) ↔ κ.Reachable u v := by
  refine ⟨fun ⟨m, α, hu, hv⟩ ↦ hu ▸ hv ▸ α.digitalContinuous.reachable
    (preconnected_digitalIntervalGraph 0 m (digitalIntervalZero m) (digitalIntervalEnd m)),
    fun hr ↦ by obtain ⟨w⟩ := hr; induction w with
  | @nil a => exact ⟨0, constPath κ 0 a, rfl, rfl⟩
  | @cons a b c hab w ih =>
    obtain ⟨m, β, hb, hc⟩ := ih
    let e : DigitalIntervalPath κ 1 :=
      { toFun := fun t ↦ if t.1 = 0 then a else b
        digitalContinuous' := digitalContinuous_iff_adjOrEq.mpr fun t s _ ↦ by
          by_cases ht : t.1 = 0 <;> by_cases hs : s.1 = 0 <;> simp only [ht, hs, ↓reduceIte]
          exacts [κ.adjOrEq_refl a, Or.inl hab, Or.inl hab.symm,
            κ.adjOrEq_refl b] }
    have hjoin : e (digitalIntervalEnd 1) = β (digitalIntervalZero m) := by
      change (if (1 : ℤ) = 0 then a else b) = _; simp [hb]
    exact ⟨1 + m, concatPath e β hjoin,
      (concatPath_zero e β hjoin).trans (by change (if (0 : ℤ) = 0 then a else b) = a; simp),
      (concatPath_end e β hjoin).trans hc⟩⟩

/-- Equivalence between `SimpleGraph.Connected`, `Nonempty ∧ IsDigitalConnected`, and existence
of connecting `DigitalIntervalPath`s. -/
theorem connected_iff_exists_intervalPath :
    κ.Connected ↔ Nonempty Y ∧ ∀ u v : Y, ∃ m : ℕ, ∃ α : DigitalIntervalPath κ m,
      α (digitalIntervalZero m) = u ∧ α (digitalIntervalEnd m) = v := by
  simp_rw [exists_intervalPath_iff_reachable]
  exact ⟨fun h ↦ ⟨h.nonempty, h.preconnected⟩,
    fun ⟨hne, hp⟩ ↦ { preconnected := hp, nonempty := hne }⟩

end IntervalPathSpaces

end PaperLib.SimpleGraph.Digital
